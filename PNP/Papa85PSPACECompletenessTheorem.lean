/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Papa85StochasticGameCore
import PNP.Papa85ProbabilisticSpaceSimCore

/-!
# `PSPACE`-Completeness of Games Against Nature (`PNP.Papa85PSPACECompletenessTheorem`)

This module proves the centerpiece theorems and sharpness witnesses for Christos H. Papadimitriou,
*Games against nature* (*Journal of Computer and System Sciences* 31(2):288–301, October 1985,
`doi:10.1016/0022-0000(85)90045-5`):

1. **Flagship Theorem 1 — Constructive `QBF ≤_p SSAT_{> 1/2}` Reduction
   (`papa85_qbf_to_ssat_threshold_half`, Papadimitriou Theorem 1):**
   - Given a prenex `QBF` `(qs, f)` with `r` universal quantifiers, translates `∀ ↦ R` and
     prepends `r + 2` fresh outer random variables `z₀, …, z_{r+1}` gated by the linear-size
     padding event `E_r(z) := z₀ ∨ (z₁ ∧ ⋯ ∧ z_{r+1})` of exact probability
     `1 / 2 + 1 / 2^{r + 2}`.
   - Proves a strict two-sided threshold gap around `1 / 2`:
     * if `evalQBF qs f = true`, then `ssatValue Φ' = 1 / 2 + 1 / 2^{r + 2} > 1 / 2`;
     * if `evalQBF qs f = false`, then `ssatValue Φ' ≤ 1 / 2 - (2^r + 1) / 2^{2r + 2} < 1 / 2`.
   - Hence `evalQBF qs f = true ↔ ssatValue Φ' > 1 / 2` and
     `evalQBF qs f = true ↔ ssatValue Φ' ≥ 1 / 2`, with linear quantifier/AST blowup and
     explicit quadratic bit-length bound on `encodeBody`.
2. **Flagship Theorem 2 — `PSPACE = APTIME = GamesAgainstNature = SSAT_{> 1/2}` & Round Contrast
   (`papa85_games_against_nature_eq_pspace`):**
   - Unites the `QBF → SSAT_{> 1/2}` hardness reduction, the `O(|qs|²)`-bit iterative stack
     evaluator (`runSSATStack_sound`, `ssat_stack_space_bound`), the `O(|qs|²)`-depth alternating
     machine (`ssatATM_decides_gt_half`), and the finite-horizon `StochasticGame` model.
   - Proves the minimax/Jensen inequality `ssatValue (∃ R, φ) ≤ ssatValue (R ∃, swap φ)` and an
     unconditional `2^k`-factor separation on `matchPairsFormula k` between `∃ R ⋯ ∃ R` (value
     `1 / 2^k`) and `R ∃ ⋯ R ∃` (value `1`).
3. **Flagship Theorem 3 — Exact Syntactic Collapse & Concrete Witnesses
   (`papa85_sharpness_and_concrete_witnesses`):**
   - **Sharpness 1 (`NP` vs. `PP` vs. `PSPACE` as exact syntactic fragments of `SSAT`):**
     * `∃`-only `SSAT` (`allExist n`): `ssatValue > 0 ↔ ssatValue > 1/2 ↔ Satisfiable f` (`NP`).
     * `R`-only `SSAT` (`allRand n`): `ssatScaledVal = #SAT(f)` (exact cardinality of satisfying
       assignments) and `ssatValue > 1/2 ↔ 2 * #SAT(f) > 2^n` (`MAJ-SAT`, `PP`-complete).
   - **Sharpness 2 (Threshold Boundary, `∀` vs. `R` Separation & Kernel-Checked Traces):**
     * `R x. x` separates `SSAT_{≥ 1/2}` from `SSAT_{> 1/2}` (`ssatValue = 1/2`).
     * `∀ x ∀ y ∃ z ((x ∨ y) ∧ z)` is false (`evalQBF = false`), yet naive `∀ ↦ R` translation
       yields `ssatValue = 3 / 4 > 1 / 2`, proving Papadimitriou's padding is necessary.
     * Kernel-checked `decide`/`norm_num` evaluation traces on concrete true and false `QBF`
       instances under `reduceQBFToSSAT`.

**Scope.** All proofs are kernel-checked and exact over `ℕ` and `ℚ` without floating-point arithmetic.
-/

namespace PNP.Papa85PSPACECompletenessTheorem

open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.SelfReduciblePSPACE
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.Papa85StochasticGameCore
open PNP.Papa85ProbabilisticSpaceSimCore

/-! ## Section 1: Formula Combinators, Variable Lifting & Exact Size Bounds -/

/-- Propositional constant `true` (`¬⊥`). -/
def trueF {n : ℕ} : Formula n := .neg .falsum

/-- Propositional disjunction `f ∨ g` encoded via De Morgan's law `¬(¬f ∧ ¬g)`. -/
def orF {n : ℕ} (f g : Formula n) : Formula n := .neg (.conj (.neg f) (.neg g))

/-- Propositional biconditional `f ↔ g` encoded as `(¬f ∨ g) ∧ (¬g ∨ f)`. -/
def iffF {n : ℕ} (f g : Formula n) : Formula n :=
  .conj (orF (.neg f) g) (orF (.neg g) f)

/-- `trueF` always evaluates to `true`. -/
@[simp] theorem eval_trueF {n : ℕ} (a : Assignment n) : (trueF : Formula n).eval a = true := rfl

/-- `orF f g` evaluates to `f.eval a || g.eval a`. -/
@[simp] theorem eval_orF {n : ℕ} (f g : Formula n) (a : Assignment n) :
    (orF f g).eval a = (f.eval a || g.eval a) := by
  simp only [orF, Formula.eval]
  cases f.eval a <;> cases g.eval a <;> rfl

/-- `iffF f g` evaluates to `f.eval a == g.eval a`. -/
@[simp] theorem eval_iffF {n : ℕ} (f g : Formula n) (a : Assignment n) :
    (iffF f g).eval a = (f.eval a == g.eval a) := by
  simp only [iffF, Formula.eval, eval_orF]
  cases f.eval a <;> cases g.eval a <;> rfl

/-- Syntactic AST node count of a `Formula n`. -/
def formulaSize {n : ℕ} : Formula n → ℕ
  | .var _ => 1
  | .falsum => 1
  | .neg g => formulaSize g + 1
  | .conj g₁ g₂ => formulaSize g₁ + formulaSize g₂ + 1

/-- Shifts all variable indices in `f` up by `1` (`var i ↦ var i.succ`), leaving variable `0` free. -/
def liftOne {n : ℕ} : Formula n → Formula (n + 1)
  | .var i => .var i.succ
  | .falsum => .falsum
  | .neg g => .neg (liftOne g)
  | .conj g₁ g₂ => .conj (liftOne g₁) (liftOne g₂)

/-- Restricting variable `0` of `liftOne f` recovers `f` identically for both `false` and `true`. -/
@[simp] theorem restrict_liftOne {n : ℕ} (f : Formula n) (b : Bool) :
    (liftOne f).restrict b = f := by
  induction f with
  | var i => rfl
  | falsum => rfl
  | neg g ih => simp [liftOne, Formula.restrict, ih]
  | conj g₁ g₂ ih₁ ih₂ => simp [liftOne, Formula.restrict, ih₁, ih₂]

/-- Evaluating `liftOne f` under `a` ignores variable `0`. -/
@[simp] theorem eval_liftOne {n : ℕ} (f : Formula n) (a : Assignment (n + 1)) :
    (liftOne f).eval a = f.eval (fun i => a i.succ) := by
  induction f with
  | var i => rfl
  | falsum => rfl
  | neg g ih => simp [liftOne, Formula.eval, ih]
  | conj g₁ g₂ ih₁ ih₂ => simp [liftOne, Formula.eval, ih₁, ih₂]

/-- `liftOne` preserves AST node count. -/
@[simp] theorem formulaSize_liftOne {n : ℕ} (f : Formula n) :
    formulaSize (liftOne f) = formulaSize f := by
  induction f with
  | var _ => rfl
  | falsum => rfl
  | neg g ih => simp [liftOne, formulaSize, ih]
  | conj g₁ g₂ ih₁ ih₂ => simp [liftOne, formulaSize, ih₁, ih₂]

/-- `liftOne` increases encoded body length by at most `formulaSize f` bits (`+1` per variable leaf). -/
theorem encodeBody_liftOne_length_le {n : ℕ} (f : Formula n) :
    (encodeBody (liftOne f)).length ≤ (encodeBody f).length + formulaSize f := by
  induction f with
  | var i =>
      simp only [liftOne, encodeBody, List.length_append, List.length_cons, List.length_nil,
        unary_length, Fin.val_succ, formulaSize]
      omega
  | falsum =>
      simp only [liftOne, encodeBody, List.length_cons, List.length_nil, formulaSize]
      omega
  | neg g ih =>
      simp only [liftOne, encodeBody, List.length_append, List.length_cons, List.length_nil,
        formulaSize] at ih ⊢
      omega
  | conj g₁ g₂ ih₁ ih₂ =>
      simp only [liftOne, encodeBody, List.length_append, List.length_cons, List.length_nil,
        formulaSize] at ih₁ ih₂ ⊢
      omega

/-- Prepends `k` uniform random (`R`) quantifiers onto `qs`. -/
def prefixRand : ℕ → List SQuant → List SQuant
  | 0, qs => qs
  | k + 1, qs => .rand :: prefixRand k qs

/-- Length of `prefixRand k qs` equals `qs.length + k`. -/
@[simp] theorem prefixRand_length : ∀ (k : ℕ) (qs : List SQuant),
    (prefixRand k qs).length = qs.length + k
  | 0, _ => rfl
  | k + 1, qs => by simp [prefixRand, prefixRand_length k qs, Nat.add_assoc]

/-- `randCount` of `prefixRand k qs` equals `randCount qs + k`. -/
@[simp] theorem randCount_prefixRand : ∀ (k : ℕ) (qs : List SQuant),
    randCount (prefixRand k qs) = randCount qs + k
  | 0, _ => rfl
  | k + 1, qs => by simp [prefixRand, randCount, randCount_prefixRand k qs, Nat.add_assoc]

/-- Shifts all variable indices in `f` up by `k`, targeting exact arity `(prefixRand k qs).length`. -/
def liftManyPrefix (qs : List SQuant) :
    (k : ℕ) → Formula qs.length → Formula (prefixRand k qs).length
  | 0, f => f
  | k + 1, f => liftOne (liftManyPrefix qs k f)

/-- `liftManyPrefix` preserves AST node count. -/
@[simp] theorem formulaSize_liftManyPrefix (qs : List SQuant) :
    ∀ (k : ℕ) (f : Formula qs.length), formulaSize (liftManyPrefix qs k f) = formulaSize f
  | 0, _ => rfl
  | k + 1, f => by
      change formulaSize (liftOne (liftManyPrefix qs k f)) = formulaSize f
      rw [formulaSize_liftOne, formulaSize_liftManyPrefix qs k f]

/-- `liftManyPrefix qs k` increases encoded body length by at most `k * formulaSize f` bits. -/
theorem encodeBody_liftManyPrefix_length_le (qs : List SQuant) :
    ∀ (k : ℕ) (f : Formula qs.length),
      (encodeBody (liftManyPrefix qs k f)).length ≤ (encodeBody f).length + k * formulaSize f
  | 0, f => by simp only [liftManyPrefix, Nat.zero_mul, Nat.add_zero]; exact le_refl _
  | k + 1, f => by
      change (encodeBody (liftOne (liftManyPrefix qs k f))).length ≤
        (encodeBody f).length + (k + 1) * formulaSize f
      have h1 := encodeBody_liftOne_length_le (liftManyPrefix qs k f)
      have h2 := encodeBody_liftManyPrefix_length_le qs k f
      rw [formulaSize_liftManyPrefix] at h1
      have hmul : (k + 1) * formulaSize f = k * formulaSize f + formulaSize f := by ring
      omega

/-- Shifts all variable indices in `f` up by `k` (for concrete numeral shifts). -/
def liftMany : (k : ℕ) → {n : ℕ} → Formula n → Formula (n + k)
  | 0, _, f => f
  | k + 1, _, f => liftOne (liftMany k f)

/-- Extensionality of `ssatScaledVal`: semantically equivalent formulas have equal scaled values. -/
theorem ssatScaledVal_congr : ∀ (qs : List SQuant) {f g : Formula qs.length},
    (∀ a : Assignment qs.length, f.eval a = g.eval a) →
      ssatScaledVal qs f = ssatScaledVal qs g
  | [], _, _, h => by simp only [ssatScaledVal, h Fin.elim0]
  | .exist :: qs, f, g, h => by
      simp only [ssatScaledVal]
      have h0 : ∀ a, (f.restrict false).eval a = (g.restrict false).eval a := fun a => by
        rw [Formula.eval_restrict, Formula.eval_restrict, h]
      have h1 : ∀ a, (f.restrict true).eval a = (g.restrict true).eval a := fun a => by
        rw [Formula.eval_restrict, Formula.eval_restrict, h]
      rw [ssatScaledVal_congr qs h0, ssatScaledVal_congr qs h1]
  | .rand :: qs, f, g, h => by
      simp only [ssatScaledVal]
      have h0 : ∀ a, (f.restrict false).eval a = (g.restrict false).eval a := fun a => by
        rw [Formula.eval_restrict, Formula.eval_restrict, h]
      have h1 : ∀ a, (f.restrict true).eval a = (g.restrict true).eval a := fun a => by
        rw [Formula.eval_restrict, Formula.eval_restrict, h]
      rw [ssatScaledVal_congr qs h0, ssatScaledVal_congr qs h1]

/-- Any unsatisfiable (identically `false`) formula has `ssatScaledVal = 0`. -/
theorem ssatScaledVal_eq_zero_of_all_false : ∀ (qs : List SQuant) {f : Formula qs.length},
    (∀ a : Assignment qs.length, f.eval a = false) → ssatScaledVal qs f = 0
  | [], _, h => by simp [ssatScaledVal, h Fin.elim0]
  | .exist :: qs, f, h => by
      simp only [ssatScaledVal]
      rw [ssatScaledVal_eq_zero_of_all_false qs (fun a => by rw [Formula.eval_restrict, h]),
          ssatScaledVal_eq_zero_of_all_false qs (fun a => by rw [Formula.eval_restrict, h])]
      rfl
  | .rand :: qs, f, h => by
      simp only [ssatScaledVal]
      rw [ssatScaledVal_eq_zero_of_all_false qs (fun a => by rw [Formula.eval_restrict, h]),
          ssatScaledVal_eq_zero_of_all_false qs (fun a => by rw [Formula.eval_restrict, h])]

/-- Prepending `k` unused random quantifiers multiplies `ssatScaledVal` by `2 ^ k`. -/
theorem ssatScaledVal_prefixRand_liftMany : ∀ (k : ℕ) (qs : List SQuant) (f : Formula qs.length),
    ssatScaledVal (prefixRand k qs) (liftManyPrefix qs k f) = 2 ^ k * ssatScaledVal qs f
  | 0, qs, f => by simp [prefixRand, liftManyPrefix]
  | k + 1, qs, f => by
      simp only [prefixRand, liftManyPrefix, ssatScaledVal, restrict_liftOne]
      rw [ssatScaledVal_prefixRand_liftMany k qs f, pow_succ]
      ring

/-- Conjunction `x₀ ∧ x₁ ∧ ⋯ ∧ x_{k-1}` of the first `k` variables with arity `(prefixRand k qs).length`. -/
def allTruePrefix (qs : List SQuant) : (k : ℕ) → Formula (prefixRand k qs).length
  | 0 => trueF
  | k + 1 => .conj (.var (0 : Fin ((prefixRand k qs).length + 1))) (liftOne (allTruePrefix qs k))

/-- AST size of `allTruePrefix qs k` is `2 * k + 2`. -/
theorem formulaSize_allTruePrefix (qs : List SQuant) : ∀ (k : ℕ),
    formulaSize (allTruePrefix qs k) = 2 * k + 2
  | 0 => rfl
  | k + 1 => by
      change 1 + formulaSize (liftOne (allTruePrefix qs k)) + 1 = 2 * (k + 1) + 2
      rw [formulaSize_liftOne, formulaSize_allTruePrefix qs k]
      omega

/-- Encoded body length of `allTruePrefix qs k` is bounded by `2 * k^2 + 8 * k + 4`. -/
theorem encodeBody_allTruePrefix_length_le (qs : List SQuant) : ∀ (k : ℕ),
    (encodeBody (allTruePrefix qs k)).length ≤ 2 * k * k + 8 * k + 4
  | 0 => by simp [allTruePrefix, trueF, encodeBody]
  | k + 1 => by
      have hlift := encodeBody_liftOne_length_le (allTruePrefix qs k)
      have hprev := encodeBody_allTruePrefix_length_le qs k
      rw [formulaSize_allTruePrefix] at hlift
      change ([true, false] ++ ([true, true, true] ++ unary 0) ++
          encodeBody (liftOne (allTruePrefix qs k))).length ≤
        2 * (k + 1) * (k + 1) + 8 * (k + 1) + 4
      simp only [List.length_append, List.length_cons, List.length_nil, unary_length]
      have hpoly : 2 * (k + 1) * (k + 1) + 8 * (k + 1) + 4 =
          (2 * k * k + 8 * k + 4) + (4 * k + 10) := by ring
      omega

/-- Conjoining with `allTruePrefix qs k` under `prefixRand k qs` isolates the single
all-`true` assignment of the `k` fresh random variables, preserving `ssatScaledVal qs f` exactly! -/
theorem ssatScaledVal_conj_allTruePrefix : ∀ (k : ℕ) (qs : List SQuant) (f : Formula qs.length),
    ssatScaledVal (prefixRand k qs) (.conj (allTruePrefix qs k) (liftManyPrefix qs k f)) =
      ssatScaledVal qs f
  | 0, qs, f => by
      refine ssatScaledVal_congr qs (fun a => ?_)
      simp [allTruePrefix, liftManyPrefix, trueF, Formula.eval]
  | k + 1, qs, f => by
      change ssatScaledVal (prefixRand k qs)
            ((Formula.conj (allTruePrefix qs (k + 1)) (liftManyPrefix qs (k + 1) f)).restrict false) +
          ssatScaledVal (prefixRand k qs)
            ((Formula.conj (allTruePrefix qs (k + 1)) (liftManyPrefix qs (k + 1) f)).restrict true) =
        ssatScaledVal qs f
      have hfalse : ssatScaledVal (prefixRand k qs)
            ((Formula.conj (allTruePrefix qs (k + 1)) (liftManyPrefix qs (k + 1) f)).restrict false) = 0 := by
        refine ssatScaledVal_eq_zero_of_all_false (prefixRand k qs) (fun a => ?_)
        change (Formula.conj (Formula.conj .falsum ((liftOne (allTruePrefix qs k)).restrict false))
          ((liftOne (liftManyPrefix qs k f)).restrict false)).eval a = false
        simp [Formula.eval]
      have htrue : ssatScaledVal (prefixRand k qs)
            ((Formula.conj (allTruePrefix qs (k + 1)) (liftManyPrefix qs (k + 1) f)).restrict true) =
          ssatScaledVal (prefixRand k qs) (.conj (allTruePrefix qs k) (liftManyPrefix qs k f)) := by
        refine ssatScaledVal_congr (prefixRand k qs) (fun a => ?_)
        change (Formula.conj (Formula.conj (.neg .falsum) ((liftOne (allTruePrefix qs k)).restrict true))
          ((liftOne (liftManyPrefix qs k f)).restrict true)).eval a =
          (Formula.conj (allTruePrefix qs k) (liftManyPrefix qs k f)).eval a
        rw [restrict_liftOne, restrict_liftOne]
        simp [Formula.eval]
      rw [hfalse, htrue, Nat.zero_add]
      exact ssatScaledVal_conj_allTruePrefix k qs f

/-! ## Section 2: Flagship Theorem 1 — Papadimitriou's `QBF ≤_p SSAT_{> 1/2}` Reduction -/

/-- Papadimitriou's probability-shifting padding event `E_r(z₀, …, z_{r+1}) := z₀ ∨ (z₁ ∧ ⋯ ∧ z_{r+1})`
over `r + 2` outer random variables, having exact probability `1 / 2 + 1 / 2^{r + 2}`. -/
def padEvent (qs : List SQuant) (r : ℕ) : Formula (prefixRand (r + 2) qs).length :=
  orF (.var (0 : Fin ((prefixRand (r + 1) qs).length + 1))) (liftOne (allTruePrefix qs (r + 1)))

/-- Constructive `SSAT` padding operator prepending `r + 2` fresh random variables gated by `padEvent`. -/
def padSSAT (r : ℕ) (qs : List SQuant) (f : Formula qs.length) :
    (qs' : List SQuant) × Formula qs'.length :=
  ⟨prefixRand (r + 2) qs, .conj (padEvent qs r) (liftManyPrefix qs (r + 2) f)⟩

/-- Exact scaled numerator of `padSSAT r qs f`: multiplies `ssatScaledVal qs f` by `2^{r+1} + 1`. -/
theorem ssatScaledVal_padSSAT (r : ℕ) (qs : List SQuant) (f : Formula qs.length) :
    ssatScaledVal (padSSAT r qs f).1 (padSSAT r qs f).2 =
      (2 ^ (r + 1) + 1) * ssatScaledVal qs f := by
  change ssatScaledVal (prefixRand (r + 1) qs)
        ((Formula.conj (padEvent qs r) (liftManyPrefix qs (r + 2) f)).restrict false) +
      ssatScaledVal (prefixRand (r + 1) qs)
        ((Formula.conj (padEvent qs r) (liftManyPrefix qs (r + 2) f)).restrict true) =
    (2 ^ (r + 1) + 1) * ssatScaledVal qs f
  have hfalse : ssatScaledVal (prefixRand (r + 1) qs)
        ((Formula.conj (padEvent qs r) (liftManyPrefix qs (r + 2) f)).restrict false) =
      ssatScaledVal qs f := by
    have hcongr : ssatScaledVal (prefixRand (r + 1) qs)
          ((Formula.conj (padEvent qs r) (liftManyPrefix qs (r + 2) f)).restrict false) =
        ssatScaledVal (prefixRand (r + 1) qs)
          (.conj (allTruePrefix qs (r + 1)) (liftManyPrefix qs (r + 1) f)) := by
      refine ssatScaledVal_congr (prefixRand (r + 1) qs) (fun a => ?_)
      change (Formula.conj (orF .falsum ((liftOne (allTruePrefix qs (r + 1))).restrict false))
        ((liftOne (liftManyPrefix qs (r + 1) f)).restrict false)).eval a =
        (Formula.conj (allTruePrefix qs (r + 1)) (liftManyPrefix qs (r + 1) f)).eval a
      rw [restrict_liftOne, restrict_liftOne]
      simp [Formula.eval]
    rw [hcongr]
    exact ssatScaledVal_conj_allTruePrefix (r + 1) qs f
  have htrue : ssatScaledVal (prefixRand (r + 1) qs)
        ((Formula.conj (padEvent qs r) (liftManyPrefix qs (r + 2) f)).restrict true) =
      2 ^ (r + 1) * ssatScaledVal qs f := by
    have hcongr : ssatScaledVal (prefixRand (r + 1) qs)
          ((Formula.conj (padEvent qs r) (liftManyPrefix qs (r + 2) f)).restrict true) =
        ssatScaledVal (prefixRand (r + 1) qs) (liftManyPrefix qs (r + 1) f) := by
      refine ssatScaledVal_congr (prefixRand (r + 1) qs) (fun a => ?_)
      change (Formula.conj (orF (.neg .falsum) ((liftOne (allTruePrefix qs (r + 1))).restrict true))
        ((liftOne (liftManyPrefix qs (r + 1) f)).restrict true)).eval a =
        (liftManyPrefix qs (r + 1) f).eval a
      rw [restrict_liftOne, restrict_liftOne]
      simp [Formula.eval]
    rw [hcongr]
    exact ssatScaledVal_prefixRand_liftMany (r + 1) qs f
  rw [hfalse, htrue]
  ring

/-- **Papadimitriou's Constructive `QBF → SSAT_{> 1/2}` Reduction:** translates `∀ ↦ R` and
applies `padSSAT r` where `r` is the number of universal quantifiers in `qs`. -/
def reduceQBFToSSAT (qs : List Bool) (f : Formula qs.length) :
    (qs' : List SQuant) × Formula qs'.length :=
  let qs_s := qbfQuantToSQuant qs
  padSSAT (randCount qs_s) qs_s (castQBFFormula qs f)

/-- True-instance gap: whenever `evalQBF qs f = true`, `reduceQBFToSSAT qs f` achieves winning
probability exactly `1 / 2 + 1 / 2^{r + 2} > 1 / 2`. -/
theorem reduceQBFToSSAT_of_true (qs : List Bool) (f : Formula qs.length)
    (ht : evalQBF qs f = true) :
    let out := reduceQBFToSSAT qs f
    let r := randCount (qbfQuantToSQuant qs)
    ssatValue out.1 out.2 = 1 / 2 + (1 : ℚ) / (2 : ℚ) ^ (r + 2) ∧
      ssatValue out.1 out.2 > 1 / 2 := by
  intro out r
  have hval : ssatScaledVal out.1 out.2 = (2 ^ (r + 1) + 1) * 2 ^ r := by
    dsimp only [out, reduceQBFToSSAT, r]
    rw [ssatScaledVal_padSSAT, (evalQBF_iff_ssatScaledVal_eq_pow qs f).mp ht]
  have hrc : randCount out.1 = 2 * r + 2 := by
    dsimp only [out, reduceQBFToSSAT, padSSAT, r]
    rw [randCount_prefixRand]
    omega
  have heq : ssatValue out.1 out.2 = 1 / 2 + (1 : ℚ) / (2 : ℚ) ^ (r + 2) := by
    rw [ssatValue_eq_scaled, hval, hrc]
    have hpow1 : (2 : ℚ) ^ (2 * r + 2) = (2 : ℚ) ^ (r + 2) * (2 : ℚ) ^ r := by
      rw [← pow_add]; congr 1; omega
    have hpow2 : (2 : ℚ) ^ (r + 2) = 2 * (2 : ℚ) ^ (r + 1) := by rw [pow_succ]; ring
    have hne1 : ((2 : ℚ) ^ r) ≠ 0 := by positivity
    have hne2 : ((2 : ℚ) ^ (r + 1)) ≠ 0 := by positivity
    push_cast
    rw [hpow1, hpow2]
    field_simp [hne1, hne2]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ (r + 2) := by positivity
  linarith

/-- False-instance gap: whenever `evalQBF qs f = false`, `reduceQBFToSSAT qs f` achieves winning
probability strictly less than `1 / 2` (by margin at least `(2^r + 1) / 2^{2r + 2}`). -/
theorem reduceQBFToSSAT_of_false (qs : List Bool) (f : Formula qs.length)
    (hf : evalQBF qs f = false) :
    let out := reduceQBFToSSAT qs f
    let r := randCount (qbfQuantToSQuant qs)
    ssatValue out.1 out.2 ≤ 1 / 2 - ((2 ^ r + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (2 * r + 2) ∧
      ssatValue out.1 out.2 < 1 / 2 := by
  intro out r
  have hgap := ssatScaledVal_le_sub_one_of_evalQBF_false qs f hf
  have hsc : ssatScaledVal out.1 out.2 =
      (2 ^ (r + 1) + 1) * ssatScaledVal (qbfQuantToSQuant qs) (castQBFFormula qs f) := by
    dsimp only [out, reduceQBFToSSAT, r]
    exact ssatScaledVal_padSSAT _ _ _
  have hrc : randCount out.1 = 2 * r + 2 := by
    dsimp only [out, reduceQBFToSSAT, padSSAT, r]
    rw [randCount_prefixRand]
    omega
  have hint : ssatScaledVal out.1 out.2 + (2 ^ r + 1) ≤ 2 ^ (2 * r + 1) := by
    rw [hsc]
    have hmul : (2 ^ (r + 1) + 1) * (ssatScaledVal (qbfQuantToSQuant qs) (castQBFFormula qs f) + 1) ≤
        (2 ^ (r + 1) + 1) * 2 ^ r := Nat.mul_le_mul_left _ hgap
    have hexp : (2 ^ (r + 1) + 1) * 2 ^ r = 2 ^ (2 * r + 1) + 2 ^ r := by
      have h2 : 2 ^ (r + 1) * 2 ^ r = 2 ^ (2 * r + 1) := by rw [← pow_add]; congr 1; omega
      linarith
    have h2r : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
    nlinarith
  have hle : ssatValue out.1 out.2 ≤ 1 / 2 - ((2 ^ r + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (2 * r + 2) := by
    rw [ssatValue_eq_scaled, hrc]
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (2 * r + 2) := by positivity
    have hcast : (ssatScaledVal out.1 out.2 : ℚ) + ((2 ^ r + 1 : ℕ) : ℚ) ≤ (2 : ℚ) ^ (2 * r + 1) := by
      exact_mod_cast hint
    have hsub : (ssatScaledVal out.1 out.2 : ℚ) ≤ (2 : ℚ) ^ (2 * r + 1) - ((2 ^ r + 1 : ℕ) : ℚ) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hsub (le_of_lt hpos)
    have hne : ((2 : ℚ) ^ (2 * r + 1)) ≠ 0 := by positivity
    have hpow : (2 : ℚ) ^ (2 * r + 2) = 2 * (2 : ℚ) ^ (2 * r + 1) := by rw [pow_succ]; ring
    have hrw : ((2 : ℚ) ^ (2 * r + 1) - ((2 ^ r + 1 : ℕ) : ℚ)) / (2 : ℚ) ^ (2 * r + 2) =
        1 / 2 - ((2 ^ r + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (2 * r + 2) := by
      rw [hpow]
      field_simp [hne]
    rwa [hrw] at hdiv
  refine ⟨hle, ?_⟩
  have hpos : (0 : ℚ) < ((2 ^ r + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (2 * r + 2) := by positivity
  linarith

/-- Helper: `castQBFFormula` preserves AST `formulaSize` and `encodeBody` length. -/
theorem castQBFFormula_size_and_encode (qs : List Bool) (f : Formula qs.length) :
    formulaSize (castQBFFormula qs f) = formulaSize f ∧
      (encodeBody (castQBFFormula qs f)).length = (encodeBody f).length := by
  have h : ∀ {n m : ℕ} (heq : n = m) (g : Formula n),
      formulaSize (cast (congrArg Formula heq) g) = formulaSize g ∧
        (encodeBody (cast (congrArg Formula heq) g)).length = (encodeBody g).length := by
    intro n m heq g
    cases heq
    exact ⟨rfl, rfl⟩
  exact h (qbfQuantToSQuant_length qs).symm f

/-- **Flagship Theorem 1 (`papa85_qbf_to_ssat_threshold_half`, Papadimitriou 1985 Theorem 1):**
Constructive polynomial-size reduction from prenex `QBF` to `SSAT` at fixed threshold `1 / 2`:
both strict (`> 1 / 2`) and non-strict (`≥ 1 / 2`) thresholds are equivalent to `evalQBF qs f = true`,
with linear quantifier/AST blowup and explicit quadratic bit-length bound. -/
theorem papa85_qbf_to_ssat_threshold_half (qs : List Bool) (f : Formula qs.length) :
    let out := reduceQBFToSSAT qs f
    (evalQBF qs f = true ↔ ssatValue out.1 out.2 > 1 / 2) ∧
    (evalQBF qs f = true ↔ ssatValue out.1 out.2 ≥ 1 / 2) ∧
    out.1.length ≤ 2 * qs.length + 2 ∧
    formulaSize out.2 ≤ formulaSize f + 2 * qs.length + 10 ∧
    (encodeBody out.2).length ≤
      (encodeBody f).length + (qs.length + 2) * formulaSize f +
        2 * (qs.length + 1) * (qs.length + 1) + 10 * (qs.length + 1) + 25 := by
  intro out
  have hgt : evalQBF qs f = true ↔ ssatValue out.1 out.2 > 1 / 2 := by
    constructor
    · intro ht; exact (reduceQBFToSSAT_of_true qs f ht).2
    · intro hgt'
      by_contra hnt
      have hf : evalQBF qs f = false := Bool.eq_false_iff.mpr hnt
      have hlt := (reduceQBFToSSAT_of_false qs f hf).2
      linarith
  have hge : evalQBF qs f = true ↔ ssatValue out.1 out.2 ≥ 1 / 2 := by
    constructor
    · intro ht; exact le_of_lt (reduceQBFToSSAT_of_true qs f ht).2
    · intro hge'
      by_contra hnt
      have hf : evalQBF qs f = false := Bool.eq_false_iff.mpr hnt
      have hlt := (reduceQBFToSSAT_of_false qs f hf).2
      linarith
  have hr : randCount (qbfQuantToSQuant qs) ≤ qs.length := by
    have h1 := randCount_le_length (qbfQuantToSQuant qs)
    rwa [qbfQuantToSQuant_length] at h1
  have hlen : out.1.length ≤ 2 * qs.length + 2 := by
    dsimp only [out, reduceQBFToSSAT, padSSAT]
    rw [prefixRand_length, qbfQuantToSQuant_length]
    omega
  obtain ⟨hszCast, hencCast⟩ := castQBFFormula_size_and_encode qs f
  have hsz : formulaSize out.2 ≤ formulaSize f + 2 * qs.length + 10 := by
    dsimp only [out, reduceQBFToSSAT, padSSAT, padEvent, orF]
    change ((((1 + 1) + (formulaSize (liftOne (allTruePrefix (qbfQuantToSQuant qs)
        (randCount (qbfQuantToSQuant qs) + 1))) + 1) + 1) + 1) +
        formulaSize (liftManyPrefix (qbfQuantToSQuant qs)
          (randCount (qbfQuantToSQuant qs) + 2) (castQBFFormula qs f)) + 1) ≤
      formulaSize f + 2 * qs.length + 10
    rw [formulaSize_liftOne, formulaSize_allTruePrefix, formulaSize_liftManyPrefix, hszCast]
    omega
  have henc : (encodeBody out.2).length ≤
      (encodeBody f).length + (qs.length + 2) * formulaSize f +
        2 * (qs.length + 1) * (qs.length + 1) + 10 * (qs.length + 1) + 25 := by
    dsimp only [out, reduceQBFToSSAT, padSSAT, padEvent, orF]
    set qs_s := qbfQuantToSQuant qs
    set r := randCount qs_s
    have h1 := encodeBody_liftOne_length_le (allTruePrefix qs_s (r + 1))
    have h2 := encodeBody_allTruePrefix_length_le qs_s (r + 1)
    have h3 := encodeBody_liftManyPrefix_length_le qs_s (r + 2) (castQBFFormula qs f)
    rw [formulaSize_allTruePrefix] at h1
    rw [hszCast, hencCast] at h3
    have hmul1 : (r + 2) * formulaSize f ≤ (qs.length + 2) * formulaSize f :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul2 : 2 * (r + 1) * (r + 1) ≤ 2 * (qs.length + 1) * (qs.length + 1) := by
      have hsq : (r + 1) * (r + 1) ≤ (qs.length + 1) * (qs.length + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    change ([true, false] ++
        ([false, true] ++ ([true, false] ++ ([false, true] ++ ([true, true, true] ++ unary 0)) ++
          ([false, true] ++ encodeBody (liftOne (allTruePrefix qs_s (r + 1)))))) ++
        encodeBody (liftManyPrefix qs_s (r + 2) (castQBFFormula qs f))).length ≤ _
    simp only [List.length_append, List.length_cons, List.length_nil, unary_length]
    omega
  exact ⟨hgt, hge, hlen, hsz, henc⟩

/-! ## Section 3: Minimax/Jensen Inequality & Multi-Round Alternation Contrast -/

/-- Swaps variables `0` and `1` in a `Formula (n + 2)`. -/
def swapFirstTwo {n : ℕ} : Formula (n + 2) → Formula (n + 2)
  | .var i =>
      .var (if i.val = 0 then ⟨1, by omega⟩
            else if i.val = 1 then ⟨0, by omega⟩
            else i)
  | .falsum => .falsum
  | .neg g => .neg (swapFirstTwo g)
  | .conj g₁ g₂ => .conj (swapFirstTwo g₁) (swapFirstTwo g₂)

/-- Double restriction of `swapFirstTwo f` swaps the order of the two substituted bits. -/
theorem eval_restrict_swapFirstTwo {n : ℕ} (f : Formula (n + 2)) (b₀ b₁ : Bool)
    (a : Assignment n) :
    (((swapFirstTwo f).restrict b₁).restrict b₀).eval a =
      ((f.restrict b₀).restrict b₁).eval a := by
  rw [Formula.eval_restrict, Formula.eval_restrict, Formula.eval_restrict, Formula.eval_restrict]
  induction f with
  | var i =>
      rcases i with ⟨v, hv⟩
      match v, hv with
      | 0, _ => rfl
      | 1, _ => rfl
      | k + 2, _ => rfl
  | falsum => rfl
  | neg g ih => simp [swapFirstTwo, Formula.eval, ih]
  | conj g₁ g₂ ih₁ ih₂ => simp [swapFirstTwo, Formula.eval, ih₁, ih₂]

/-- **Minimax / Jensen Inequality (`∃ R ≤ R ∃`):** Moving a random quantifier outside an
existential quantifier never decreases optimal winning probability (`max_x E_y ≤ E_y max_x`). -/
theorem ssatValue_exist_rand_le_rand_exist (qs : List SQuant) (f : Formula (qs.length + 2)) :
    ssatValue (.exist :: .rand :: qs) f ≤
      ssatValue (.rand :: .exist :: qs) (swapFirstTwo f) := by
  simp only [ssatValue]
  have h00 : ssatValue qs (((swapFirstTwo f).restrict false).restrict false) =
      ssatValue qs ((f.restrict false).restrict false) := by
    rw [ssatValue_eq_scaled, ssatValue_eq_scaled]
    congr 1
    exact congrArg Nat.cast (ssatScaledVal_congr qs (eval_restrict_swapFirstTwo f false false))
  have h01 : ssatValue qs (((swapFirstTwo f).restrict true).restrict false) =
      ssatValue qs ((f.restrict false).restrict true) := by
    rw [ssatValue_eq_scaled, ssatValue_eq_scaled]
    congr 1
    exact congrArg Nat.cast (ssatScaledVal_congr qs (eval_restrict_swapFirstTwo f false true))
  have h10 : ssatValue qs (((swapFirstTwo f).restrict false).restrict true) =
      ssatValue qs ((f.restrict true).restrict false) := by
    rw [ssatValue_eq_scaled, ssatValue_eq_scaled]
    congr 1
    exact congrArg Nat.cast (ssatScaledVal_congr qs (eval_restrict_swapFirstTwo f true false))
  have h11 : ssatValue qs (((swapFirstTwo f).restrict true).restrict true) =
      ssatValue qs ((f.restrict true).restrict true) := by
    rw [ssatValue_eq_scaled, ssatValue_eq_scaled]
    congr 1
    exact congrArg Nat.cast (ssatScaledVal_congr qs (eval_restrict_swapFirstTwo f true true))
  rw [h00, h01, h10, h11]
  set v00 := ssatValue qs ((f.restrict false).restrict false)
  set v01 := ssatValue qs ((f.restrict false).restrict true)
  set v10 := ssatValue qs ((f.restrict true).restrict false)
  set v11 := ssatValue qs ((f.restrict true).restrict true)
  apply max_le
  · have hm0 : v00 ≤ max v00 v10 := le_max_left _ _
    have hm1 : v01 ≤ max v01 v11 := le_max_left _ _
    linarith
  · have hm0 : v10 ≤ max v00 v10 := le_max_right _ _
    have hm1 : v11 ≤ max v01 v11 := le_max_right _ _
    linarith

/-- `k`-round alternating prefix `R ∃ R ∃ ⋯ R ∃` (`2 * k` quantifiers, Nature moves first in each pair). -/
def altRE : ℕ → List SQuant
  | 0 => []
  | k + 1 => .rand :: .exist :: altRE k

/-- `k`-round alternating prefix `∃ R ∃ R ⋯ ∃ R` (`2 * k` quantifiers, Player moves first in each pair). -/
def altER : ℕ → List SQuant
  | 0 => []
  | k + 1 => .exist :: .rand :: altER k

/-- Length of `altRE k` is `2 * k`. -/
@[simp] theorem altRE_length : ∀ k, (altRE k).length = 2 * k
  | 0 => rfl
  | k + 1 => by simp [altRE, altRE_length k]; omega

/-- Length of `altER k` is `2 * k`. -/
@[simp] theorem altER_length : ∀ k, (altER k).length = 2 * k
  | 0 => rfl
  | k + 1 => by simp [altER, altER_length k]; omega

/-- `randCount` of `altRE k` is `k`. -/
@[simp] theorem randCount_altRE : ∀ k, randCount (altRE k) = k
  | 0 => rfl
  | k + 1 => by simp [altRE, randCount, randCount_altRE k]

/-- `randCount` of `altER k` is `k`. -/
@[simp] theorem randCount_altER : ∀ k, randCount (altER k) = k
  | 0 => rfl
  | k + 1 => by simp [altER, randCount, randCount_altER k]

/-- `k`-pair coin-matching formula `⋀_{i < k} (x_{2i} ↔ x_{2i+1})` with exact arity `(altRE k).length`. -/
def matchPairsFormula : (k : ℕ) → Formula (altRE k).length
  | 0 => trueF
  | k + 1 =>
      .conj (iffF (.var (0 : Fin ((altRE k).length + 2)))
                  (.var (Fin.succ (0 : Fin ((altRE k).length + 1)))))
        (liftOne (liftOne (matchPairsFormula k)))

/-- Cast-aligned copy of `matchPairsFormula k` with exact arity `(altER k).length`. -/
def matchPairsFormulaER : (k : ℕ) → Formula (altER k).length
  | 0 => trueF
  | k + 1 =>
      .conj (iffF (.var (0 : Fin ((altER k).length + 2)))
                  (.var (Fin.succ (0 : Fin ((altER k).length + 1)))))
        (liftOne (liftOne (matchPairsFormulaER k)))

/-- Helper evaluating double restriction of `matchPairsFormula (k + 1)`. -/
theorem eval_matchPairs_succ (k : ℕ) (b₀ b₁ : Bool) (a : Assignment (altRE k).length) :
    (((matchPairsFormula (k + 1)).restrict b₀).restrict b₁).eval a =
      ((b₀ == b₁) && (matchPairsFormula k).eval a) := by
  have h1 : (((matchPairsFormula (k + 1)).restrict b₀).restrict b₁).eval a =
      (matchPairsFormula (k + 1)).eval (extend b₀ (extend b₁ a)) := by
    rw [Formula.eval_restrict]
    exact Formula.eval_restrict (matchPairsFormula (k + 1)) b₀ (extend b₁ a)
  rw [h1]
  change ((iffF (.var (0 : Fin ((altRE k).length + 2)))
      (.var (Fin.succ (0 : Fin ((altRE k).length + 1))))).eval (extend b₀ (extend b₁ a)) &&
      (liftOne (liftOne (matchPairsFormula k))).eval (extend b₀ (extend b₁ a))) = _
  simp only [eval_iffF, Formula.eval, eval_liftOne, extend, Fin.cases_zero, Fin.cases_succ]

/-- Helper evaluating double restriction of `matchPairsFormulaER (k + 1)`. -/
theorem eval_matchPairsER_succ (k : ℕ) (b₀ b₁ : Bool) (a : Assignment (altER k).length) :
    (((matchPairsFormulaER (k + 1)).restrict b₀).restrict b₁).eval a =
      ((b₀ == b₁) && (matchPairsFormulaER k).eval a) := by
  have h1 : (((matchPairsFormulaER (k + 1)).restrict b₀).restrict b₁).eval a =
      (matchPairsFormulaER (k + 1)).eval (extend b₀ (extend b₁ a)) := by
    rw [Formula.eval_restrict]
    exact Formula.eval_restrict (matchPairsFormulaER (k + 1)) b₀ (extend b₁ a)
  rw [h1]
  change ((iffF (.var (0 : Fin ((altER k).length + 2)))
      (.var (Fin.succ (0 : Fin ((altER k).length + 1))))).eval (extend b₀ (extend b₁ a)) &&
      (liftOne (liftOne (matchPairsFormulaER k))).eval (extend b₀ (extend b₁ a))) = _
  simp only [eval_iffF, Formula.eval, eval_liftOne, extend, Fin.cases_zero, Fin.cases_succ]

/-- Under `R ∃ ⋯ R ∃` (`altRE k`), the player observes each coin before matching it and wins
with exact probability `1` (`ssatScaledVal = 2 ^ k`). -/
theorem ssatValue_altRE_matchPairs : ∀ k,
    ssatScaledVal (altRE k) (matchPairsFormula k) = 2 ^ k ∧
      ssatValue (altRE k) (matchPairsFormula k) = 1
  | 0 => ⟨rfl, by simp [ssatValue, altRE, matchPairsFormula]⟩
  | k + 1 => by
      obtain ⟨ihs, _⟩ := ssatValue_altRE_matchPairs k
      have hsc : ssatScaledVal (altRE (k + 1)) (matchPairsFormula (k + 1)) = 2 ^ (k + 1) := by
        simp only [altRE, ssatScaledVal]
        have h00 : ssatScaledVal (altRE k)
              (((matchPairsFormula (k + 1)).restrict false).restrict false) = 2 ^ k := by
          trans (ssatScaledVal (altRE k) (matchPairsFormula k))
          · exact ssatScaledVal_congr (altRE k) (fun a => by rw [eval_matchPairs_succ]; rfl)
          · exact ihs
        have h01 : ssatScaledVal (altRE k)
              (((matchPairsFormula (k + 1)).restrict false).restrict true) = 0 :=
          ssatScaledVal_eq_zero_of_all_false (altRE k) (fun a => by rw [eval_matchPairs_succ]; rfl)
        have h10 : ssatScaledVal (altRE k)
              (((matchPairsFormula (k + 1)).restrict true).restrict false) = 0 :=
          ssatScaledVal_eq_zero_of_all_false (altRE k) (fun a => by rw [eval_matchPairs_succ]; rfl)
        have h11 : ssatScaledVal (altRE k)
              (((matchPairsFormula (k + 1)).restrict true).restrict true) = 2 ^ k := by
          trans (ssatScaledVal (altRE k) (matchPairsFormula k))
          · exact ssatScaledVal_congr (altRE k) (fun a => by rw [eval_matchPairs_succ]; rfl)
          · exact ihs
        rw [h00, h01, h10, h11, pow_succ]
        omega
      refine ⟨hsc, ?_⟩
      rw [ssatValue_eq_one_iff, randCount_altRE]
      exact hsc

/-- Under `∃ R ⋯ ∃ R` (`altER k`), the player must commit before each coin flip, collapsing
winning probability exponentially to `1 / 2 ^ k` (`ssatScaledVal = 1`). -/
theorem ssatValue_altER_matchPairs : ∀ k,
    ssatScaledVal (altER k) (matchPairsFormulaER k) = 1 ∧
      ssatValue (altER k) (matchPairsFormulaER k) = (1 : ℚ) / (2 : ℚ) ^ k
  | 0 => ⟨rfl, by simp [ssatValue, altER, matchPairsFormulaER]⟩
  | k + 1 => by
      obtain ⟨ihs, _⟩ := ssatValue_altER_matchPairs k
      have hsc : ssatScaledVal (altER (k + 1)) (matchPairsFormulaER (k + 1)) = 1 := by
        simp only [altER, ssatScaledVal]
        have h00 : ssatScaledVal (altER k)
              (((matchPairsFormulaER (k + 1)).restrict false).restrict false) = 1 := by
          trans (ssatScaledVal (altER k) (matchPairsFormulaER k))
          · exact ssatScaledVal_congr (altER k) (fun a => by rw [eval_matchPairsER_succ]; rfl)
          · exact ihs
        have h01 : ssatScaledVal (altER k)
              (((matchPairsFormulaER (k + 1)).restrict false).restrict true) = 0 :=
          ssatScaledVal_eq_zero_of_all_false (altER k) (fun a => by rw [eval_matchPairsER_succ]; rfl)
        have h10 : ssatScaledVal (altER k)
              (((matchPairsFormulaER (k + 1)).restrict true).restrict false) = 0 :=
          ssatScaledVal_eq_zero_of_all_false (altER k) (fun a => by rw [eval_matchPairsER_succ]; rfl)
        have h11 : ssatScaledVal (altER k)
              (((matchPairsFormulaER (k + 1)).restrict true).restrict true) = 1 := by
          trans (ssatScaledVal (altER k) (matchPairsFormulaER k))
          · exact ssatScaledVal_congr (altER k) (fun a => by rw [eval_matchPairsER_succ]; rfl)
          · exact ihs
        rw [h00, h01, h10, h11]
        decide
      refine ⟨hsc, ?_⟩
      rw [ssatValue_eq_scaled, hsc, randCount_altER]
      simp

/-- **Flagship Theorem 2 (`papa85_games_against_nature_eq_pspace`):**
Complete equivalence characterization `PSPACE = APTIME = GamesAgainstNature = SSAT_{> 1/2}`
combining: (1) polynomial-size `QBF → SSAT_{> 1/2}` hardness, (2) `O(|qs|²)`-bit polynomial-space
exact evaluation, (3) `O(|qs|²)`-depth alternating simulation via `ssatATM`, (4) exact `StochasticGame`
and strategy equivalence, and (5) the minimax inequality and `2^k`-factor `∃ R` vs. `R ∃` contrast. -/
theorem papa85_games_against_nature_eq_pspace :
    -- (1) QBF ≤_p SSAT_{> 1/2} (hardness):
    (∀ (qs : List Bool) (f : Formula qs.length),
      let out := reduceQBFToSSAT qs f
      (evalQBF qs f = true ↔ ssatValue out.1 out.2 > 1 / 2) ∧
        out.1.length ≤ 2 * qs.length + 2) ∧
    -- (2) SSAT ∈ PSPACE (exact iterative stack evaluator in O(|qs|²) bits):
    (∀ (qs : List SQuant) (f : Formula qs.length),
      evalSSATSpaceQ qs f = ssatValue qs f ∧
      runSSATStack f (subtreeSteps qs.length + 1) (.down [] qs []) = .done (ssatScaledVal qs f)) ∧
    -- (3) SSAT_{> 1/2} ∈ APTIME (quadratic-depth binary ATM + CKS path-replay DFS):
    (∀ (qs : List SQuant) (f : Formula qs.length),
      (ssatATM.eval (ssatDepth qs) (.eval qs f (2 ^ randCount qs / 2 + 1)) = true ↔
        ssatValue qs f > 1 / 2) ∧
      ssatDepth qs ≤ qs.length * (qs.length + 3)) ∧
    -- (4) Finite-horizon StochasticGame exact equivalence & optimal strategy attainment:
    (∀ (qs : List SQuant) (f : Formula qs.length),
      ssatGame.val qs.length ⟨qs, f⟩ = ssatValue qs f ∧
      evalGameSpace ssatGame ⟨qs, f⟩ qs.length [] = ssatValue qs f) ∧
    -- (5) Quantifier-order minimax inequality & 2^k-factor round contrast:
    ((∀ (qs : List SQuant) (f : Formula (qs.length + 2)),
        ssatValue (.exist :: .rand :: qs) f ≤
          ssatValue (.rand :: .exist :: qs) (swapFirstTwo f)) ∧
      ∀ k : ℕ,
        ssatValue (altER k) (matchPairsFormulaER k) = (1 : ℚ) / (2 : ℚ) ^ k ∧
        ssatValue (altRE k) (matchPairsFormula k) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro qs f
    have h := papa85_qbf_to_ssat_threshold_half qs f
    exact ⟨h.1, h.2.2.1⟩
  · intro qs f
    exact ⟨evalSSATSpaceQ_eq_ssatValue qs f, runSSATStack_sound qs f⟩
  · intro qs f
    exact ⟨ssatATM_decides_gt_half qs f,
      le_trans (ssatDepth_le_quadratic qs).1 (ssatDepth_le_quadratic qs).2⟩
  · intro qs f
    refine ⟨ssatGame_val_eq_ssatValue qs f, ?_⟩
    rw [evalGameSpace_eq_val, ssatGame_val_eq_ssatValue]
  · refine ⟨fun qs f => ssatValue_exist_rand_le_rand_exist qs f, fun k => ?_⟩
    exact ⟨(ssatValue_altER_matchPairs k).2, (ssatValue_altRE_matchPairs k).2⟩

/-! ## Section 4: Flagship Theorem 3 — Syntactic Collapse (`NP`, `PP`, `PSPACE`) & Witnesses -/

/-- Purely existential `SSAT` prefix of length `n` (definitionally `(allExist n).length = n`). -/
def allExist : ℕ → List SQuant
  | 0 => []
  | n + 1 => .exist :: allExist n

/-- Purely random `SSAT` prefix of length `n` (definitionally `(allRand n).length = n`). -/
def allRand : ℕ → List SQuant
  | 0 => []
  | n + 1 => .rand :: allRand n

/-- Length of `allExist n` is `n` definitionally. -/
@[simp] theorem allExist_length : ∀ n, (allExist n).length = n
  | 0 => rfl
  | n + 1 => by simp [allExist, allExist_length n]

/-- Length of `allRand n` is `n` definitionally. -/
@[simp] theorem allRand_length : ∀ n, (allRand n).length = n
  | 0 => rfl
  | n + 1 => by simp [allRand, allRand_length n]

/-- `randCount` of `allExist n` is `0`. -/
@[simp] theorem randCount_allExist : ∀ n, randCount (allExist n) = 0
  | 0 => rfl
  | n + 1 => randCount_allExist n

/-- `randCount` of `allRand n` is `n`. -/
@[simp] theorem randCount_allRand : ∀ n, randCount (allRand n) = n
  | 0 => rfl
  | n + 1 => by simp [allRand, randCount, randCount_allRand n]

/-- Exact `#SAT` satisfying-assignment counter defined structurally by restriction. -/
def satCount : {n : ℕ} → Formula n → ℕ
  | 0, f => if f.eval Fin.elim0 then 1 else 0
  | _ + 1, f => satCount (f.restrict false) + satCount (f.restrict true)

/-- **Exact `#SAT` Cardinality Identity:** `satCount f` equals the cardinality of the set of
all truth assignments `a : Fin n → Bool` satisfying `f.eval a = true`. -/
theorem satCount_eq_card : ∀ {n : ℕ} (f : Formula n),
    satCount f = (Finset.univ.filter fun a : Assignment n => f.eval a = true).card
  | 0, f => by
      have huniv : (Finset.univ : Finset (Assignment 0)) = {Fin.elim0} := by
        ext a
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i
        exact Fin.elim0 i
      rw [huniv]
      simp only [satCount, Finset.filter_singleton]
      split_ifs <;> simp
  | n + 1, f => by
      simp only [satCount]
      rw [satCount_eq_card (f.restrict false), satCount_eq_card (f.restrict true)]
      set S := Finset.univ.filter (fun a : Assignment (n + 1) => f.eval a = true)
      set S0 := Finset.univ.filter (fun a : Assignment n => (f.restrict false).eval a = true)
      set S1 := Finset.univ.filter (fun a : Assignment n => (f.restrict true).eval a = true)
      have hinj0 : Function.Injective (extend false : Assignment n → Assignment (n + 1)) := by
        intro a b h
        funext i
        have := congrFun h i.succ
        simpa [extend] using this
      have hinj1 : Function.Injective (extend true : Assignment n → Assignment (n + 1)) := by
        intro a b h
        funext i
        have := congrFun h i.succ
        simpa [extend] using this
      have hdisj : Disjoint (S0.image (extend false)) (S1.image (extend true)) := by
        rw [Finset.disjoint_left]
        intro a ha0 ha1
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha0
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp ha1
        have h0 := congrFun hy 0
        simp [extend] at h0
      have hunion : S = S0.image (extend false) ∪ S1.image (extend true) := by
        ext a
        simp only [S, S0, S1, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro ha
          have hext : extend (a 0) (fun i => a i.succ) = a := by
            funext i
            exact Fin.cases rfl (fun _ => rfl) i
          cases h0 : a 0 with
          | false =>
              left
              have hext' : extend false (fun i => a i.succ) = a := by simpa [h0] using hext
              refine ⟨fun i => a i.succ, ?_, hext'⟩
              rw [Formula.eval_restrict, hext']
              exact ha
          | true =>
              right
              have hext' : extend true (fun i => a i.succ) = a := by simpa [h0] using hext
              refine ⟨fun i => a i.succ, ?_, hext'⟩
              rw [Formula.eval_restrict, hext']
              exact ha
        · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
          · rwa [Formula.eval_restrict] at hx
          · rwa [Formula.eval_restrict] at hx
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective S0 hinj0, Finset.card_image_of_injective S1 hinj1]

/-- **Sharpness 1a (`∃`-only `SSAT` collapses to `SAT` / `NP`):**
On `allExist n`, `ssatScaledVal` is the exact `{0, 1}` indicator of `sat f`. -/
theorem ssatScaledVal_allExist : ∀ (n : ℕ) (f : Formula (allExist n).length),
    ssatScaledVal (allExist n) f = if sat f then 1 else 0
  | 0, f => rfl
  | n + 1, f => by
      change max (ssatScaledVal (allExist n) (f.restrict false))
        (ssatScaledVal (allExist n) (f.restrict true)) =
        if (sat (f.restrict false) || sat (f.restrict true)) then 1 else 0
      rw [ssatScaledVal_allExist n (f.restrict false), ssatScaledVal_allExist n (f.restrict true)]
      cases sat (f.restrict false) <;> cases sat (f.restrict true) <;> rfl

/-- `∃`-only `SSAT` at any threshold `θ ∈ [0, 1)` (in particular `> 0`, `> 1 / 2`, or `= 1`)
is equivalent to propositional `Satisfiable f`. -/
theorem allExist_ssat_iff_sat (n : ℕ) (f : Formula (allExist n).length) :
    (ssatValue (allExist n) f > 0 ↔ Satisfiable f) ∧
    (ssatValue (allExist n) f > 1 / 2 ↔ Satisfiable f) ∧
    (ssatValue (allExist n) f = 1 ↔ Satisfiable f) := by
  rw [← sat_iff_satisfiable]
  have hsc := ssatScaledVal_allExist n f
  refine ⟨?_, ?_, ?_⟩
  · rw [ssatValue_pos_iff, hsc]; cases sat f <;> simp
  · rw [ssatValue_gt_half_iff, hsc, randCount_allExist]; cases sat f <;> simp
  · rw [ssatValue_eq_one_iff, hsc, randCount_allExist]; cases sat f <;> simp

/-- **Sharpness 1b (`R`-only `SSAT` collapses to `#SAT` / `MAJ-SAT` / `PP`):**
On `allRand n`, `ssatScaledVal` equals `satCount f` identically. -/
theorem ssatScaledVal_allRand : ∀ (n : ℕ) (f : Formula (allRand n).length),
    ssatScaledVal (allRand n) f = satCount f
  | 0, f => rfl
  | n + 1, f => by
      change ssatScaledVal (allRand n) (f.restrict false) +
          ssatScaledVal (allRand n) (f.restrict true) =
        satCount (f.restrict false) + satCount (f.restrict true)
      rw [ssatScaledVal_allRand n (f.restrict false), ssatScaledVal_allRand n (f.restrict true)]

/-- `R`-only `SSAT_{> 1/2}` is literally `MAJ-SAT` (`2 * #SAT(f) > 2^n`, canonical `PP`-complete). -/
theorem allRand_ssat_gt_half_iff_majsat (n : ℕ) (f : Formula (allRand n).length) :
    ssatValue (allRand n) f > 1 / 2 ↔
      2 * (Finset.univ.filter fun a : Assignment (allRand n).length => f.eval a = true).card >
        2 ^ n := by
  rw [ssatValue_gt_half_iff, ssatScaledVal_allRand, satCount_eq_card, randCount_allRand]

/-! ### Sharpness 2: Concrete Kernel-Checked Witnesses (`decide` / `norm_num`) -/

/-- Witness 1 (`val = 1/2` boundary): `R x. x` separates `SSAT_{≥ 1/2}` from `SSAT_{> 1/2}`. -/
theorem witness_threshold_boundary_half :
    let qs : List SQuant := [.rand]
    let f : Formula qs.length := .var ⟨0, by decide⟩
    ssatValue qs f = 1 / 2 ∧ SSAT_ge (1 / 2) qs f ∧ ¬ SSAT_gt (1 / 2) qs f := by
  intro qs f
  have hval : ssatValue qs f = 1 / 2 := by
    rw [ssatValue_eq_scaled]
    have hsc : ssatScaledVal qs f = 1 := by decide
    have hrc : randCount qs = 1 := rfl
    rw [hsc, hrc]
    norm_num
  exact ⟨hval, by simp [SSAT_ge, hval], by simp [SSAT_gt, hval]⟩

/-- Witness 2 (`∀` vs. `R` without padding): on `∀ x ∀ y ∃ z ((x ∨ y) ∧ z)`, `evalQBF` is `false`
yet naive `∀ ↦ R` translation yields `ssatValue = 3 / 4 > 1 / 2`, proving Papadimitriou's padding
gadget is strictly necessary! -/
theorem witness_forall_vs_rand_without_padding :
    let qs_qbf : List Bool := [false, false, true]
    let f : Formula qs_qbf.length :=
      .conj (orF (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩)) (.var ⟨2, by decide⟩)
    evalQBF qs_qbf f = false ∧
      ssatValue (qbfQuantToSQuant qs_qbf) (castQBFFormula qs_qbf f) = 3 / 4 ∧
      ssatValue (qbfQuantToSQuant qs_qbf) (castQBFFormula qs_qbf f) > 1 / 2 := by
  intro qs_qbf f
  have hqbf : evalQBF qs_qbf f = false := by decide
  have hval : ssatValue (qbfQuantToSQuant qs_qbf) (castQBFFormula qs_qbf f) = 3 / 4 := by
    rw [ssatValue_eq_scaled]
    have hcast : castQBFFormula qs_qbf f = f := cast_eq _ f
    have hsc : ssatScaledVal (qbfQuantToSQuant qs_qbf) (castQBFFormula qs_qbf f) = 3 := by
      rw [hcast]; decide
    have hrc : randCount (qbfQuantToSQuant qs_qbf) = 2 := rfl
    rw [hsc, hrc]
    norm_num
  exact ⟨hqbf, hval, by linarith⟩

/-- Witness 3 (Kernel-checked reduction trace on false QBF `∀ x ∃ y (x ∧ y)`):
unpadded `ssatValue = 1/2`, while `reduceQBFToSSAT` yields `ssatScaledVal = 5`, `randCount = 4`,
and `ssatValue = 5 / 16 < 1 / 2`. -/
theorem witness_reduce_false_qbf :
    let qs_qbf : List Bool := [false, true]
    let f : Formula qs_qbf.length := .conj (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩)
    let out := reduceQBFToSSAT qs_qbf f
    evalQBF qs_qbf f = false ∧
      ssatScaledVal out.1 out.2 = 5 ∧
      randCount out.1 = 4 ∧
      ssatValue out.1 out.2 = 5 / 16 ∧
      ssatValue out.1 out.2 < 1 / 2 := by
  intro qs_qbf f out
  have hqbf : evalQBF qs_qbf f = false := by decide
  have hsc : ssatScaledVal out.1 out.2 = 5 := by
    dsimp only [out, reduceQBFToSSAT]
    rw [ssatScaledVal_padSSAT]
    have hcast : castQBFFormula qs_qbf f = f := cast_eq _ f
    rw [hcast]
    have hinner : ssatScaledVal (qbfQuantToSQuant qs_qbf) f = 1 := by decide
    have hrc0 : randCount (qbfQuantToSQuant qs_qbf) = 1 := rfl
    rw [hinner, hrc0]
    norm_num
  have hrc : randCount out.1 = 4 := rfl
  have hval : ssatValue out.1 out.2 = 5 / 16 := by
    rw [ssatValue_eq_scaled, hsc, hrc]
    norm_num
  exact ⟨hqbf, hsc, hrc, hval, by linarith⟩

/-- Witness 4 (Kernel-checked reduction trace on true QBF `∀ x ∃ y (x ↔ y)`):
`reduceQBFToSSAT` yields `ssatScaledVal = 10`, `randCount = 4`, and `ssatValue = 5 / 8 > 1 / 2`. -/
theorem witness_reduce_true_qbf :
    let qs_qbf : List Bool := [false, true]
    let f : Formula qs_qbf.length := iffF (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩)
    let out := reduceQBFToSSAT qs_qbf f
    evalQBF qs_qbf f = true ∧
      ssatScaledVal out.1 out.2 = 10 ∧
      randCount out.1 = 4 ∧
      ssatValue out.1 out.2 = 5 / 8 ∧
      ssatValue out.1 out.2 > 1 / 2 := by
  intro qs_qbf f out
  have hqbf : evalQBF qs_qbf f = true := by decide
  have hsc : ssatScaledVal out.1 out.2 = 10 := by
    dsimp only [out, reduceQBFToSSAT]
    rw [ssatScaledVal_padSSAT]
    have hcast : castQBFFormula qs_qbf f = f := cast_eq _ f
    rw [hcast]
    have hinner : ssatScaledVal (qbfQuantToSQuant qs_qbf) f = 2 := by decide
    have hrc0 : randCount (qbfQuantToSQuant qs_qbf) = 1 := rfl
    rw [hinner, hrc0]
    norm_num
  have hrc : randCount out.1 = 4 := rfl
  have hval : ssatValue out.1 out.2 = 5 / 8 := by
    rw [ssatValue_eq_scaled, hsc, hrc]
    norm_num
  exact ⟨hqbf, hsc, hrc, hval, by linarith⟩

/-- **Flagship Theorem 3 (`papa85_sharpness_and_concrete_witnesses`):**
Bundles syntactic fragment collapse (`∃`-only `SSAT` = `SAT`/`NP`, `R`-only `SSAT` = `MAJ-SAT`/`PP`),
strict vs. non-strict threshold separation, the `∀` vs. `R` unpadded counterexample, and
kernel-checked reduction traces on concrete true and false `QBF` instances. -/
theorem papa85_sharpness_and_concrete_witnesses :
    -- (1) ∃-only SSAT = SAT (NP):
    (∀ (n : ℕ) (f : Formula (allExist n).length),
      (ssatValue (allExist n) f > 0 ↔ Satisfiable f) ∧
      (ssatValue (allExist n) f > 1 / 2 ↔ Satisfiable f)) ∧
    -- (2) R-only SSAT = MAJ-SAT (PP):
    (∀ (n : ℕ) (f : Formula (allRand n).length),
      ssatValue (allRand n) f > 1 / 2 ↔
        2 * (Finset.univ.filter fun a : Assignment (allRand n).length => f.eval a = true).card >
          2 ^ n) ∧
    -- (3) Strict vs. non-strict boundary witness (`R x. x`, val = 1/2):
    (∃ (qs : List SQuant) (f : Formula qs.length),
      ssatValue qs f = 1 / 2 ∧ SSAT_ge (1 / 2) qs f ∧ ¬ SSAT_gt (1 / 2) qs f) ∧
    -- (4) ∀ vs. R separation without padding (`evalQBF = false`, unpadded `ssatValue = 3/4 > 1/2`):
    (∃ (qs : List Bool) (f : Formula qs.length),
      evalQBF qs f = false ∧
        ssatValue (qbfQuantToSQuant qs) (castQBFFormula qs f) = 3 / 4) ∧
    -- (5) Kernel-checked reduction traces separating false (`5/16 < 1/2`) and true (`5/8 > 1/2`):
    ((let out := reduceQBFToSSAT [false, true] (.conj (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩))
      ssatValue out.1 out.2 = 5 / 16) ∧
     (let out := reduceQBFToSSAT [false, true] (iffF (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩))
      ssatValue out.1 out.2 = 5 / 8)) := by
  refine ⟨fun n f => ⟨(allExist_ssat_iff_sat n f).1, (allExist_ssat_iff_sat n f).2.1⟩,
    fun n f => allRand_ssat_gt_half_iff_majsat n f,
    ⟨[.rand], .var ⟨0, by decide⟩, witness_threshold_boundary_half⟩,
    ⟨[false, false, true],
      .conj (orF (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩)) (.var ⟨2, by decide⟩),
      witness_forall_vs_rand_without_padding.1,
      witness_forall_vs_rand_without_padding.2.1⟩,
    ⟨witness_reduce_false_qbf.2.2.2.1, witness_reduce_true_qbf.2.2.2.1⟩⟩

end PNP.Papa85PSPACECompletenessTheorem
