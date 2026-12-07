/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CGW89FourCycleQuasirandomCore
import PNP.BoundedArithmeticCollapseCore
import PNP.VTC0AndVNC1KPTStudents

/-!
# Polynomial-Time `BinaryMachine` Constructivity of `P_box` (`ConstructiveProperty boxProp`)

This module proves unconditionally that the Chung–Graham–Wilson four-cycle / box-norm
quasirandomness predicate `boxProp` (`box(M_T) ≤ 3 N^{3/2}`, tested via the exact integer
inequality `box(M_T)^2 ≤ 9 N^3`) is constructive in the sense of Razborov and Rudich (1997):
`PNP.NaturalProofsBarrier.ConstructiveProperty boxProp`.

## Architecture

1. **Cobham `PV₁` Arithmetization (`Sections 1–6`):**
   - Extends the live `PV₁` arithmetic library (`PNP.BussS12Witnessing`,
     `PNP.BoundedArithmeticCollapseCore`) with Cobham multiplication (`mulFunc`, `eval_mulFunc`),
     bounded summation loops (`sumF`, `eval_sumF`), and bounded truncated subtraction
     (`monusF`, `eval_monusF`).
   - Recovers the truth-table length `N = |z| - 1`, slice exponent `n = log₂ N`, and
     grid dimensions `r = 2^{⌊n/2⌋}`, `c = 2^{⌈n/2⌉}` directly from the sentinel word
     encoding `encodeWordNZ T` (`eval_NF`, `eval_nF`, `eval_rF`, `eval_cF`).
   - Compiles the triple-nested `O(N^2)` four-cycle norm `boxT` and exact threshold comparison
     `boxDecider` into pure unrelativized Cobham `PV1Func false 1`, proving exact agreement
     `eval_boxDecider` across all binary truth tables `T`.
2. **Physical Clocked `BinaryMachine` Constructivity (`Section 7`):**
   - Bridges `boxDecider` through `pv1_wordNZ_to_bmPolyTimeFn`,
     `bmPolyTimeFn_singleton_iff_inBM_P`, and `inBM_P_to_constructiveProperty` to obtain
     `boxDecide_inBM_P : InBM_P boxDecide` and
     **`boxProp_constructive : ConstructiveProperty boxProp`** without hand-building any
     low-level transition table.
3. **Constructivity Contrast with Brute-Force Rectangle Discrepancy (`Section 8`):**
   - Contrasts `boxProp` (`r^2 · c ≤ N^2` signed-entry evaluations, polynomial time in `N`)
     against `ThresholdAndNaturalProofsFrontier.highDiscrepancyProp`, whose brute-force
     enumeration over `(allTruthTables (m / 2)) × (allTruthTables (m - m / 2))` checks
     `2^{2^{m/2} + 2^{m - m/2}}` rectangles (`2^{2√N}` on even slices), proved strictly
     superpolynomial in `N = 2^m` (`highDiscrepancyRectPairs_superpoly`).

## Prior-Art Credits & References

- **Prior-art credits (distinct non-duplicated Lean 4 work):**
  - `cslib-frontier` (`Smolensky/RankProperty` / `Razborov/{Natural,Useful}.lean`,
    `Computability/MCSP/PolynomialBarrier.lean` `isDeg` Reed–Muller test, and
    `Foundations/LinearAlgebra/Matrix/Grothendieck.lean`) formalizes independent
    natural-property and cut-norm frameworks; our constructive `P_box` witness is the first
    unconditional `ConstructiveProperty` natural-property witness within this repository.
  - `atlas-lean` (`GraphLimits/SidorenkoFourCycle`, `GraphLimits/WeakRegularity`,
    `GrothendieckInequality`) targets analytic graphon limits rather than finite truth-table
    constructivity.
- Alexander A. Razborov and Steven Rudich, *Natural proofs*, J. Comput. System Sci.
  55(1):24–35, 1997 (`doi:10.1006/jcss.1997.1494`).
- Fan R. K. Chung, Ronald L. Graham, and Richard M. Wilson, *Quasi-random graphs*,
  Combinatorica 9(4):345–362, 1989 (`doi:10.1007/BF02125347`).
-/

namespace PNP.CGW89BoxNormConstructiveMachine

open PNP.PV1BoundedArithmetic PNP.BussS12Witnessing PNP.BoundedArithmeticCollapseCore
open Finset

/-! ## Section 1: Arity-Generic `PV₁` Combinators -/

section Combinators

variable {k : Nat}

/-- Pointwise sum `f + g`. -/
def addF (f g : PV1Func false k) : PV1Func false k := .comp addFunc (vec2 f g)

/-- Evaluation of `addF`. -/
@[simp] theorem eval_addF (f g : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (addF f g) xs = evalPV1Pure f xs + evalPV1Pure g xs := by
  simp only [addF, evalPV1Pure_comp, evalPV1Pure_addFunc, vec2_zero, vec2_one]

/-- Pointwise successor `f + 1`. -/
def succF (f : PV1Func false k) : PV1Func false k := .comp succFunc (fun _ => f)

/-- Evaluation of `succF`. -/
@[simp] theorem eval_succF (f : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (succF f) xs = evalPV1Pure f xs + 1 := by
  simp only [succF, evalPV1Pure_comp, evalPV1Pure_succFunc]

/-- Pointwise predecessor `f - 1`. -/
def predF (f : PV1Func false k) : PV1Func false k := .comp predFunc (fun _ => f)

/-- Evaluation of `predF`. -/
@[simp] theorem eval_predF (f : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (predF f) xs = evalPV1Pure f xs - 1 := by
  simp only [predF, evalPV1Pure_comp, evalPV1Pure_predFunc]

/-- Pointwise halving `f / 2`. -/
def halfF (f : PV1Func false k) : PV1Func false k := .comp .half (fun _ => f)

/-- Evaluation of `halfF`. -/
@[simp] theorem eval_halfF (f : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (halfF f) xs = evalPV1Pure f xs / 2 := by
  simp only [halfF, evalPV1Pure_comp, evalPV1Pure_half]

/-- Pointwise bit length `|f|`. -/
def bitLenF (f : PV1Func false k) : PV1Func false k := .comp bitLenFunc (fun _ => f)

/-- Evaluation of `bitLenF`. -/
@[simp] theorem eval_bitLenF (f : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (bitLenF f) xs = bitLen (evalPV1Pure f xs) := by
  simp only [bitLenF, evalPV1Pure_comp, evalPV1Pure_bitLenFunc]

/-- Pointwise comparison indicator `[f ≤ g]`. -/
def leF (f g : PV1Func false k) : PV1Func false k := .comp .leB (vec2 f g)

/-- Evaluation of `leF`. -/
@[simp] theorem eval_leF (f g : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (leF f g) xs = if evalPV1Pure f xs ≤ evalPV1Pure g xs then 1 else 0 := rfl

/-- Pointwise equality indicator `[f = g]`. -/
def eqF (f g : PV1Func false k) : PV1Func false k := .comp .eqB (vec2 f g)

/-- Evaluation of `eqF`. -/
@[simp] theorem eval_eqF (f g : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (eqF f g) xs = if evalPV1Pure f xs = evalPV1Pure g xs then 1 else 0 := rfl

/-- Pointwise bit extraction `(f / 2 ^ g) % 2`. -/
def bitAtF (f g : PV1Func false k) : PV1Func false k := .comp bitAtFunc (vec2 f g)

/-- Evaluation of `bitAtF`. -/
@[simp] theorem eval_bitAtF (f g : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (bitAtF f g) xs = evalPV1Pure f xs / 2 ^ evalPV1Pure g xs % 2 := by
  simp only [bitAtF, evalPV1Pure_comp, evalPV1Pure_bitAtFunc, vec2_zero, vec2_one]

/-- Power of two `2 ^ min g |w|`, using `w` as a size witness. -/
def pow2F (w g : PV1Func false k) : PV1Func false k := .comp shlBoundedFunc (vec3 w (onePV1 k) g)

/-- Evaluation of `pow2F`. -/
@[simp] theorem eval_pow2F (w g : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (pow2F w g) xs = 2 ^ min (evalPV1Pure g xs) (bitLen (evalPV1Pure w xs)) := by
  simp only [pow2F, evalPV1Pure_comp, evalPV1Pure_shlBoundedFunc, vec3_zero, vec3_one, vec3_two,
    evalPV1Pure_onePV1, Nat.one_mul]

/-- Constant function with value `v`. -/
def constF : Nat → PV1Func false k
  | 0 => .zero k
  | v + 1 => succF (constF v)

/-- Evaluation of `constF`. -/
@[simp] theorem eval_constF (v : Nat) (xs : Fin k → Nat) : evalPV1Pure (constF v) xs = v := by
  induction v with
  | zero => rfl
  | succ v ih => rw [constF, eval_succF, ih]

/-- Weakening: ignore a new leading argument. -/
def liftF (f : PV1Func false k) : PV1Func false (k + 1) := .comp f (fun j => .proj j.succ)

/-- Evaluation of `liftF`. -/
@[simp] theorem eval_liftF (f : PV1Func false k) (v : Nat) (xs : Fin k → Nat) :
    evalPV1Pure (liftF f) (consEnv v xs) = evalPV1Pure f xs := by
  simp only [liftF, evalPV1Pure_comp, evalPV1Pure_proj, consEnv_succ]

end Combinators

/-! ## Section 2: Cobham Multiplication -/

/-- Auxiliary `lrn` computing `(y, x) ↦ x * y` by recursion on the notation of `y`. -/
def mulAux : PV1Func false 2 :=
  .lrn (.zero 1) (.comp .s0 (fun _ => .proj 1)) (addF (.comp .s0 (fun _ => .proj 1)) (.proj 2))
    (.comp .smash (vec2 (.comp .s1 (fun _ => .proj 0)) (.comp .s1 (fun _ => .proj 1))))

private theorem mul_lt_smash (x y : Nat) :
    x * y < 2 ^ (bitLen (2 * y + 1) * bitLen (2 * x + 1)) := by
  rw [bitLen_s1, bitLen_s1]
  calc x * y < 2 ^ bitLen x * 2 ^ bitLen y :=
        Nat.mul_lt_mul_of_lt_of_lt (lt_two_pow_bitLen x) (lt_two_pow_bitLen y)
    _ = 2 ^ (bitLen x + bitLen y) := (Nat.pow_add _ _ _).symm
    _ ≤ 2 ^ ((bitLen y + 1) * (bitLen x + 1)) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- `mulAux` computes `xs 1 * xs 0`. -/
theorem eval_mulAux (xs : Fin 2 → Nat) : evalPV1Pure mulAux xs = xs 1 * xs 0 := by
  rw [mulAux, evalPV1Pure_lrn]
  set x := xs 1 with hx
  have hgen : ∀ y : Nat, evalLRN 0 (fun _ prev => 2 * prev) (fun _ prev => 2 * prev + x)
      (fun cur => smash (2 * cur + 1) (2 * x + 1)) y = x * y := by
    intro y
    induction y using Nat.strongRecOn with
    | ind y ih =>
      cases y with
      | zero => rw [evalLRN, Nat.mul_zero]
      | succ c =>
        rw [evalLRN]
        rw [ih ((c + 1) / 2) (by omega)]
        have hraw : (if (c + 1) % 2 = 0 then 2 * (x * ((c + 1) / 2))
            else 2 * (x * ((c + 1) / 2)) + x) = x * (c + 1) := by
          split_ifs with h
          · rw [← Nat.mul_assoc, Nat.mul_comm 2 x, Nat.mul_assoc]; congr 1; omega
          · rw [← Nat.mul_assoc, Nat.mul_comm 2 x, Nat.mul_assoc, ← Nat.mul_succ]; congr 1; omega
        rw [hraw]
        exact Nat.min_eq_left (Nat.le_of_lt (mul_lt_smash x (c + 1)))
  convert hgen (xs 0) using 2
  · rfl
  · rfl
  · funext cur prev
    simp only [eval_addF, evalPV1Pure_comp, evalPV1Pure_s0, evalPV1Pure_proj]
    rfl
  · rfl

/-- Cobham multiplication `(x, y) ↦ x * y`. -/
def mulFunc : PV1Func false 2 := .comp mulAux (vec2 (.proj 1) (.proj 0))

/-- `mulFunc` computes `xs 0 * xs 1`. -/
theorem eval_mulFunc (xs : Fin 2 → Nat) : evalPV1Pure mulFunc xs = xs 0 * xs 1 := by
  rw [mulFunc, evalPV1Pure_comp, eval_mulAux]; rfl

section Mul

variable {k : Nat}

/-- Pointwise product `f * g`. -/
def mulF (f g : PV1Func false k) : PV1Func false k := .comp mulFunc (vec2 f g)

/-- Evaluation of `mulF`. -/
@[simp] theorem eval_mulF (f g : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (mulF f g) xs = evalPV1Pure f xs * evalPV1Pure g xs := by
  simp only [mulF, evalPV1Pure_comp, eval_mulFunc, vec2_zero, vec2_one]

end Mul

/-! ## Section 3: Bounded Summation Loops -/

section SumLoop

variable {k : Nat}

/-- Loop-body argument vector `(|cur| - 1, params)`. -/
def bodyArgs : Fin (k + 1) → PV1Func false (k + 2) :=
  Fin.cases (predF (bitLenF (.proj 0))) (fun j => .proj j.succ.succ)

/-- Evaluation of `bodyArgs`. -/
theorem eval_bodyArgs (cur prev : Nat) (ps : Fin k → Nat) :
    (fun j => evalPV1Pure (bodyArgs j) (consEnv cur (consEnv prev ps))) =
      consEnv (bitLen cur - 1) ps := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [bodyArgs, Fin.cases_zero, eval_predF, eval_bitLenF, evalPV1Pure_proj, consEnv_zero]
  · simp only [bodyArgs, Fin.cases_succ, evalPV1Pure_proj, consEnv_succ]

/-- One accumulation step `prev + g(|cur| - 1, params)`. -/
def sumStep (g : PV1Func false (k + 1)) : PV1Func false (k + 2) :=
  addF (.proj 1) (.comp g bodyArgs)

/-- Summation `u ↦ ∑_{i < |u|} g(i, params)` by recursion on notation, capped by
`|u| * S(params)`. -/
def sumCore (g : PV1Func false (k + 1)) (S : PV1Func false k) : PV1Func false (k + 1) :=
  .lrn (.zero k) (sumStep g) (sumStep g) (mulF (bitLenF (.proj 0)) (liftF S))

/-- `sumCore` computes the sum over the first `|u|` indices whenever `S` bounds every term. -/
theorem eval_sumCore (g : PV1Func false (k + 1)) (S : PV1Func false k) (ps : Fin k → Nat)
    (hS : ∀ i, evalPV1Pure g (consEnv i ps) ≤ evalPV1Pure S ps) (u : Nat) :
    evalPV1Pure (sumCore g S) (consEnv u ps) =
      ∑ i ∈ range (bitLen u), evalPV1Pure g (consEnv i ps) := by
  rw [sumCore, evalPV1Pure_lrn]
  simp only [tailEnv_consEnv, consEnv_zero]
  have hstep : (fun cur prev => evalPV1Pure (sumStep g) (consEnv cur (consEnv prev ps))) =
      fun cur prev => prev + evalPV1Pure g (consEnv (bitLen cur - 1) ps) := by
    funext cur prev
    simp only [sumStep, eval_addF, evalPV1Pure_proj, evalPV1Pure_comp, eval_bodyArgs]
    rfl
  have hbd : (fun cur => evalPV1Pure (mulF (bitLenF (.proj 0)) (liftF S)) (consEnv cur ps)) =
      fun cur => bitLen cur * evalPV1Pure S ps := by
    funext cur
    simp only [eval_mulF, eval_bitLenF, evalPV1Pure_proj, consEnv_zero, eval_liftF]
  rw [hstep, hbd]
  induction u using Nat.strongRecOn with
  | ind u ih =>
    cases u with
    | zero => rw [evalLRN, bitLen_zero, range_zero, sum_empty]; rfl
    | succ c =>
      rw [evalLRN, ih ((c + 1) / 2) (by omega)]
      have hbl : bitLen (c + 1) = bitLen ((c + 1) / 2) + 1 := bitLen_pos (by omega)
      have hsum : (∑ i ∈ range (bitLen ((c + 1) / 2)), evalPV1Pure g (consEnv i ps)) +
          evalPV1Pure g (consEnv (bitLen (c + 1) - 1) ps) =
          ∑ i ∈ range (bitLen (c + 1)), evalPV1Pure g (consEnv i ps) := by
        rw [hbl, sum_range_succ, Nat.add_sub_cancel]
      simp only [ite_self, hsum]
      refine Nat.min_eq_left ?_
      calc _ ≤ ∑ _i ∈ range (bitLen (c + 1)), evalPV1Pure S ps := sum_le_sum fun i _ => hS i
        _ = bitLen (c + 1) * evalPV1Pure S ps := by rw [sum_const, card_range]; rfl

/-- `bitLen (2 ^ m / 2) = m`. -/
theorem bitLen_two_pow_div_two (m : Nat) : bitLen (2 ^ m / 2) = m := by
  cases m with
  | zero => simp
  | succ j => rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega), bitLen_two_pow]

/-- Bounded summation `∑_{i < min K |W|} g(i, params)` with per-term cap `S`. -/
def sumF (W K : PV1Func false k) (g : PV1Func false (k + 1)) (S : PV1Func false k) :
    PV1Func false k :=
  .comp (sumCore g S) (Fin.cases (halfF (pow2F W K)) (fun j => .proj j))

/-- Evaluation of `sumF` when `K ≤ |W|` and `S` bounds every term. -/
theorem eval_sumF (W K : PV1Func false k) (g : PV1Func false (k + 1)) (S : PV1Func false k)
    (xs : Fin k → Nat) (hK : evalPV1Pure K xs ≤ bitLen (evalPV1Pure W xs))
    (hS : ∀ i, evalPV1Pure g (consEnv i xs) ≤ evalPV1Pure S xs) :
    evalPV1Pure (sumF W K g S) xs =
      ∑ i ∈ range (evalPV1Pure K xs), evalPV1Pure g (consEnv i xs) := by
  have hargs : (fun j => evalPV1Pure
      (Fin.cases (motive := fun _ => PV1Func false k) (halfF (pow2F W K)) (fun j => .proj j) j) xs) =
      consEnv (2 ^ evalPV1Pure K xs / 2) xs := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cases_zero, eval_halfF, eval_pow2F, Nat.min_eq_left hK, consEnv_zero]
    · simp only [Fin.cases_succ, evalPV1Pure_proj, consEnv_succ]
  rw [sumF, evalPV1Pure_comp, hargs, eval_sumCore g S xs hS, bitLen_two_pow_div_two]

/-- Truncated subtraction `a - b` computed as `∑_{i < a} [b ≤ i]` (requires `a ≤ |W|`). -/
def monusF (W a b : PV1Func false k) : PV1Func false k :=
  sumF W a (leF (liftF b) (.proj 0)) (constF 1)

private theorem sum_range_indicator_le (a b : Nat) :
    ∑ i ∈ range a, (if b ≤ i then 1 else 0) = a - b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, ih]
    split_ifs with h <;> omega

/-- Evaluation of `monusF`. -/
theorem eval_monusF (W a b : PV1Func false k) (xs : Fin k → Nat)
    (ha : evalPV1Pure a xs ≤ bitLen (evalPV1Pure W xs)) :
    evalPV1Pure (monusF W a b) xs = evalPV1Pure a xs - evalPV1Pure b xs := by
  rw [monusF, eval_sumF W a _ _ xs ha]
  · simp only [eval_leF, eval_liftF, evalPV1Pure_proj, consEnv_zero]
    exact sum_range_indicator_le _ _
  · intro i
    simp only [eval_leF, eval_liftF, evalPV1Pure_proj, consEnv_zero, eval_constF]
    split_ifs <;> omega

end SumLoop

/-! ## Section 4: Sentinel Word Encoding Facts -/

open PNP.HeytingRefutationLattice (encodeWordNZ decodeWordNZ decodeWordNZ_encodeWordNZ)
open PNP.CGW89FourCycleQuasirandomCore

/-- `0/1` value of a Boolean. -/
def bitNat (b : Bool) : Nat := if b then 1 else 0

/-- `bitNat` is injective. -/
theorem bitNat_eq_iff (a b : Bool) : bitNat a = bitNat b ↔ a = b := by
  cases a <;> cases b <;> simp [bitNat]

/-- Halving undoes appending a low bit. -/
theorem bitNat_add_two_mul_div_two (b : Bool) (x : Nat) : (bitNat b + 2 * x) / 2 = x := by
  unfold bitNat; split <;> omega

/-- Cons equation for the sentinel encoding. -/
theorem encodeWordNZ_cons (b : Bool) (w : List Bool) :
    encodeWordNZ (b :: w) = bitNat b + 2 * encodeWordNZ w := rfl

/-- The sentinel encoding is positive. -/
theorem encodeWordNZ_pos (w : List Bool) : 1 ≤ encodeWordNZ w := by
  induction w with
  | nil => exact Nat.le_refl 1
  | cons b w ih => rw [encodeWordNZ_cons]; omega

/-- `|encodeWordNZ w| = |w| + 1`. -/
theorem bitLen_encodeWordNZ (w : List Bool) : bitLen (encodeWordNZ w) = w.length + 1 := by
  induction w with
  | nil => exact bitLen_one
  | cons b w ih =>
    have hpos := encodeWordNZ_pos w
    rw [encodeWordNZ_cons, bitLen_pos (by omega), List.length_cons,
      bitNat_add_two_mul_div_two, ih]

/-- Bit `i < |w|` of the sentinel encoding is `w[i]`. -/
theorem encodeWordNZ_bit (w : List Bool) (i : Nat) (hi : i < w.length) :
    encodeWordNZ w / 2 ^ i % 2 = bitNat (w.getD i false) := by
  induction w generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons b w ih =>
    rw [encodeWordNZ_cons]
    cases i with
    | zero => cases b <;> simp [bitNat]
    | succ i =>
      rw [List.length_cons] at hi
      rw [List.getD_cons_succ, ← ih i (by omega), Nat.pow_succ, Nat.mul_comm (2 ^ i) 2,
        ← Nat.div_div_eq_div_mul, bitNat_add_two_mul_div_two]

/-- `|N| = log₂ N + 1` for `N ≠ 0`. -/
theorem bitLen_eq_log2_succ (N : Nat) (hN : N ≠ 0) : bitLen N = Nat.log2 N + 1 := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    rw [bitLen_pos hN, Nat.log2_def N]
    by_cases h2 : 2 ≤ N
    · simp only [h2, ↓reduceIte, ih (N / 2) (by omega) (by omega)]
    · simp only [h2, ↓reduceIte, show N / 2 = 0 by omega, bitLen_zero]

/-- `|N| - 1 = log₂ N`. -/
theorem bitLen_pred_eq_log2 (N : Nat) : bitLen N - 1 = Nat.log2 N := by
  by_cases hN : N = 0
  · subst hN; rw [bitLen_zero, Nat.log2_def]; simp
  · rw [bitLen_eq_log2_succ N hN, Nat.add_sub_cancel]

/-- `2 ^ log₂ N ≤ N` for `N ≠ 0`. -/
theorem two_pow_log2_le (N : Nat) (hN : N ≠ 0) : 2 ^ Nat.log2 N ≤ N := by
  rw [← bitLen_pred_eq_log2]; exact two_pow_bitLen_pred_le hN

/-! ## Section 5: Grid Dimensions Inside `PV₁` -/

section Dims

variable {k : Nat}

/-- Table length `N = |z| - 1`. -/
def NF (Z : PV1Func false k) : PV1Func false k := predF (bitLenF Z)

/-- Slice exponent `n = |N| - 1 = log₂ N`. -/
def nF (Z : PV1Func false k) : PV1Func false k := predF (bitLenF (NF Z))

/-- Row count `2 ^ ⌊n / 2⌋`. -/
def rF (Z : PV1Func false k) : PV1Func false k := pow2F Z (halfF (nF Z))

/-- Column count `2 ^ ⌈n / 2⌉`. -/
def cF (Z : PV1Func false k) : PV1Func false k := pow2F Z (halfF (succF (nF Z)))

variable {Z : PV1Func false k} {xs : Fin k → Nat} {T : List Bool}

/-- Evaluation of `NF` on an encoded table. -/
theorem eval_NF (hZ : evalPV1Pure Z xs = encodeWordNZ T) : evalPV1Pure (NF Z) xs = T.length := by
  simp only [NF, eval_predF, eval_bitLenF, hZ, bitLen_encodeWordNZ, Nat.add_sub_cancel]

/-- Evaluation of `nF` on an encoded table. -/
theorem eval_nF (hZ : evalPV1Pure Z xs = encodeWordNZ T) :
    evalPV1Pure (nF Z) xs = tableExp T := by
  simp only [nF, eval_predF, eval_bitLenF, eval_NF hZ, tableExp, bitLen_pred_eq_log2]

private theorem tableExp_le (T : List Bool) : tableExp T ≤ T.length := Nat.log2_le_self _

/-- Evaluation of `rF` on an encoded table. -/
theorem eval_rF (hZ : evalPV1Pure Z xs = encodeWordNZ T) :
    evalPV1Pure (rF Z) xs = numRows (tableExp T) := by
  have h := tableExp_le T
  simp only [rF, eval_pow2F, eval_halfF, eval_nF hZ, hZ, bitLen_encodeWordNZ, numRows, rowExp]
  rw [Nat.min_eq_left (by omega)]

/-- Evaluation of `cF` on an encoded table. -/
theorem eval_cF (hZ : evalPV1Pure Z xs = encodeWordNZ T) :
    evalPV1Pure (cF Z) xs = numCols (tableExp T) := by
  have h := tableExp_le T
  simp only [cF, eval_pow2F, eval_halfF, eval_succF, eval_nF hZ, hZ, bitLen_encodeWordNZ,
    numCols, colExp]
  rw [Nat.min_eq_left (by omega), show (tableExp T + 1) / 2 = tableExp T - tableExp T / 2 by omega]

end Dims

/-- Rows fit inside `|z| = N + 1`. -/
theorem numRows_le (T : List Bool) : numRows (tableExp T) ≤ T.length + 1 := by
  unfold tableExp
  by_cases hN : T.length = 0
  · simp [numRows, rowExp, hN]
  · have h := two_pow_log2_le T.length hN
    have : numRows (Nat.log2 T.length) ≤ 2 ^ Nat.log2 T.length :=
      Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)
    omega

/-- Columns fit inside `|z| = N + 1`. -/
theorem numCols_le (T : List Bool) : numCols (tableExp T) ≤ T.length + 1 := by
  unfold tableExp
  by_cases hN : T.length = 0
  · simp [numCols, colExp, hN]
  · have h := two_pow_log2_le T.length hN
    have : numCols (Nat.log2 T.length) ≤ 2 ^ Nat.log2 T.length :=
      Nat.pow_le_pow_right (by omega) (by unfold colExp; omega)
    omega

/-! ## Section 6: The Box-Norm Decider in `PV₁` -/

section Program

/-- Truth-table bit `T[idx]` read from the sentinel encoding `z` (`0` beyond `N`). -/
def entF {k : Nat} (Z idx : PV1Func false k) : PV1Func false k :=
  iteFn (leF (succF idx) (NF Z)) (bitAtF Z idx) (.zero k)

/-- Evaluation of `entF`. -/
theorem eval_entF {k : Nat} {Z idx : PV1Func false k} {xs : Fin k → Nat} {T : List Bool}
    (hZ : evalPV1Pure Z xs = encodeWordNZ T) :
    evalPV1Pure (entF Z idx) xs = bitNat (T.getD (evalPV1Pure idx xs) false) := by
  simp only [entF, evalPV1Pure_iteFn, eval_leF, eval_succF, eval_NF hZ, eval_bitAtF, hZ]
  by_cases h : evalPV1Pure idx xs + 1 ≤ T.length
  · simp only [h, ↓reduceIte, Nat.one_ne_zero]
    exact encodeWordNZ_bit T _ (by omega)
  · simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : T.length ≤ evalPV1Pure idx xs), Option.getD_none]
    rfl

/-- Index `x * c + y` in the level-3 environment `(y, x', x, z)`. -/
def idxA : PV1Func false 4 := addF (mulF (.proj 2) (cF (.proj 3))) (.proj 0)

/-- Index `x' * c + y` in the level-3 environment `(y, x', x, z)`. -/
def idxB : PV1Func false 4 := addF (mulF (.proj 1) (cF (.proj 3))) (.proj 0)

/-- Agreement indicator `[M(x, y) = M(x', y)]`. -/
def sameF : PV1Func false 4 := eqF (entF (.proj 3) idxA) (entF (.proj 3) idxB)

/-- Agreement summand. -/
def agreeBody : PV1Func false 4 := iteFn sameF (constF 1) (.zero 4)

/-- Disagreement summand. -/
def disBody : PV1Func false 4 := iteFn sameF (.zero 4) (constF 1)

variable (T : List Bool) (ρ : Fin 1 → Nat)

/-- Evaluation of `sameF` at `(y, x', x, z)`. -/
theorem eval_sameF (hρ : ρ 0 = encodeWordNZ T) (x x' y : Nat) :
    evalPV1Pure sameF (consEnv y (consEnv x' (consEnv x ρ))) =
      if entry T (numCols (tableExp T)) x y = entry T (numCols (tableExp T)) x' y then 1 else 0 := by
  have hZ : evalPV1Pure (.proj 3 : PV1Func false 4) (consEnv y (consEnv x' (consEnv x ρ))) =
      encodeWordNZ T := hρ
  simp only [sameF, eval_eqF, eval_entF hZ, idxA, idxB, eval_addF, eval_mulF, eval_cF hZ,
    bitNat_eq_iff, entry]
  rfl

/-- Evaluation of `agreeBody`. -/
theorem eval_agreeBody (hρ : ρ 0 = encodeWordNZ T) (x x' y : Nat) :
    evalPV1Pure agreeBody (consEnv y (consEnv x' (consEnv x ρ))) =
      if entry T (numCols (tableExp T)) x y = entry T (numCols (tableExp T)) x' y then 1 else 0 := by
  simp only [agreeBody, evalPV1Pure_iteFn, eval_sameF T ρ hρ, eval_constF, evalPV1Pure_zero]
  split_ifs <;> simp_all

/-- Evaluation of `disBody`. -/
theorem eval_disBody (hρ : ρ 0 = encodeWordNZ T) (x x' y : Nat) :
    evalPV1Pure disBody (consEnv y (consEnv x' (consEnv x ρ))) =
      if entry T (numCols (tableExp T)) x y = entry T (numCols (tableExp T)) x' y then 0 else 1 := by
  simp only [disBody, evalPV1Pure_iteFn, eval_sameF T ρ hρ, eval_constF, evalPV1Pure_zero]
  split_ifs <;> simp_all


/-- Agreement count at level `(x', x, z)`. -/
def agreeT : PV1Func false 3 := sumF (.proj 2) (cF (.proj 2)) agreeBody (constF 1)

/-- Disagreement count at level `(x', x, z)`. -/
def disT : PV1Func false 3 := sumF (.proj 2) (cF (.proj 2)) disBody (constF 1)

/-- Distance `|agree - disagree|` at level `(x', x, z)`. -/
def absDiffT : PV1Func false 3 :=
  addF (monusF (.proj 2) agreeT disT) (monusF (.proj 2) disT agreeT)

/-- Squared row correlation `|agree - disagree|^2` at level `(x', x, z)`. -/
def sqBody : PV1Func false 3 := mulF absDiffT absDiffT

/-- Agreement counts are at most `c`. -/
theorem agreeCount_le (T : List Bool) (c x x' : Nat) : agreeCount T c x x' ≤ c := by
  unfold agreeCount
  calc _ ≤ ∑ _y ∈ range c, 1 := sum_le_sum fun y _ => by split_ifs <;> omega
    _ = c := by simp

/-- Disagreement counts are at most `c`. -/
theorem disagreeCount_le (T : List Bool) (c x x' : Nat) : disagreeCount T c x x' ≤ c := by
  unfold disagreeCount
  calc _ ≤ ∑ _y ∈ range c, 1 := sum_le_sum fun y _ => by split_ifs <;> omega
    _ = c := by simp

section Levels

variable (T : List Bool) (ρ : Fin 1 → Nat) (hρ : ρ 0 = encodeWordNZ T)
include hρ

private theorem hZ2 (x x' : Nat) :
    evalPV1Pure (.proj 2 : PV1Func false 3) (consEnv x' (consEnv x ρ)) = encodeWordNZ T := hρ

/-- Evaluation of `agreeT`. -/
theorem eval_agreeT (x x' : Nat) :
    evalPV1Pure agreeT (consEnv x' (consEnv x ρ)) = agreeCount T (numCols (tableExp T)) x x' := by
  have hZ := hZ2 T ρ hρ x x'
  rw [agreeT, eval_sumF _ _ _ _ _ (by rw [eval_cF hZ, hZ, bitLen_encodeWordNZ]; exact numCols_le T)]
  · rw [eval_cF hZ, agreeCount]
    exact sum_congr rfl fun y _ => eval_agreeBody T ρ hρ x x' y
  · intro y
    rw [eval_agreeBody T ρ hρ x x' y, eval_constF]
    split_ifs <;> omega

/-- Evaluation of `disT`. -/
theorem eval_disT (x x' : Nat) :
    evalPV1Pure disT (consEnv x' (consEnv x ρ)) = disagreeCount T (numCols (tableExp T)) x x' := by
  have hZ := hZ2 T ρ hρ x x'
  rw [disT, eval_sumF _ _ _ _ _ (by rw [eval_cF hZ, hZ, bitLen_encodeWordNZ]; exact numCols_le T)]
  · rw [eval_cF hZ, disagreeCount]
    exact sum_congr rfl fun y _ => eval_disBody T ρ hρ x x' y
  · intro y
    rw [eval_disBody T ρ hρ x x' y, eval_constF]
    split_ifs <;> omega

/-- Evaluation of `sqBody`. -/
theorem eval_sqBody (x x' : Nat) :
    evalPV1Pure sqBody (consEnv x' (consEnv x ρ)) =
      absDiff (agreeCount T (numCols (tableExp T)) x x') (disagreeCount T (numCols (tableExp T)) x x') *
        absDiff (agreeCount T (numCols (tableExp T)) x x')
          (disagreeCount T (numCols (tableExp T)) x x') := by
  have hZ := hZ2 T ρ hρ x x'
  have hc := numCols_le T
  have ha := agreeCount_le T (numCols (tableExp T)) x x'
  have hd := disagreeCount_le T (numCols (tableExp T)) x x'
  simp only [sqBody, absDiffT, eval_mulF, eval_addF]
  rw [eval_monusF _ _ _ _ (by rw [eval_agreeT T ρ hρ, hZ, bitLen_encodeWordNZ]; omega),
    eval_monusF _ _ _ _ (by rw [eval_disT T ρ hρ, hZ, bitLen_encodeWordNZ]; omega),
    eval_agreeT T ρ hρ, eval_disT T ρ hρ]
  rfl

end Levels

/-- `|agree - disagree| ≤ c`. -/
theorem absDiff_le_numCols (x x' : Nat) :
    absDiff (agreeCount T (numCols (tableExp T)) x x') (disagreeCount T (numCols (tableExp T)) x x') ≤
      numCols (tableExp T) := by
  have ha := agreeCount_le T (numCols (tableExp T)) x x'
  have hd := disagreeCount_le T (numCols (tableExp T)) x x'
  unfold absDiff; omega

/-- Sum of squared row correlations of row `x` at level `(x, z)`. -/
def rowT : PV1Func false 2 :=
  sumF (.proj 1) (rF (.proj 1)) sqBody (mulF (cF (.proj 1)) (cF (.proj 1)))

/-- Full box-norm computation at level `(z)`. -/
def boxT : PV1Func false 1 :=
  sumF (.proj 0) (rF (.proj 0)) rowT (mulF (rF (.proj 0)) (mulF (cF (.proj 0)) (cF (.proj 0))))

/-- Evaluation of `rowT`. -/
theorem eval_rowT (T : List Bool) (ρ : Fin 1 → Nat) (hρ : ρ 0 = encodeWordNZ T) (x : Nat) :
    evalPV1Pure rowT (consEnv x ρ) =
      ∑ x' ∈ range (numRows (tableExp T)),
        absDiff (agreeCount T (numCols (tableExp T)) x x')
            (disagreeCount T (numCols (tableExp T)) x x') *
          absDiff (agreeCount T (numCols (tableExp T)) x x')
            (disagreeCount T (numCols (tableExp T)) x x') := by
  have hZ : evalPV1Pure (.proj 1 : PV1Func false 2) (consEnv x ρ) = encodeWordNZ T := hρ
  rw [rowT, eval_sumF _ _ _ _ _ (by rw [eval_rF hZ, hZ, bitLen_encodeWordNZ]; exact numRows_le T)]
  · rw [eval_rF hZ]
    exact sum_congr rfl fun x' _ => eval_sqBody T ρ hρ x x'
  · intro x'
    rw [eval_sqBody T ρ hρ x x', eval_mulF, eval_cF hZ]
    exact Nat.mul_le_mul (absDiff_le_numCols T x x') (absDiff_le_numCols T x x')

/-- `boxT` computes the box norm of the encoded table. -/
theorem eval_boxT (T : List Bool) :
    evalPV1Pure boxT (fun _ => encodeWordNZ T) = boxNorm T := by
  have hZ : evalPV1Pure (.proj 0 : PV1Func false 1) (fun _ => encodeWordNZ T) = encodeWordNZ T := rfl
  rw [boxT, eval_sumF _ _ _ _ _ (by rw [eval_rF hZ, hZ, bitLen_encodeWordNZ]; exact numRows_le T)]
  · rw [eval_rF hZ, boxNorm, boxNatRC]
    refine sum_congr rfl fun x _ => ?_
    rw [eval_rowT T _ rfl x]
  · intro x
    rw [eval_rowT T _ rfl x, eval_mulF, eval_mulF, eval_rF hZ, eval_cF hZ]
    calc _ ≤ ∑ _x' ∈ range (numRows (tableExp T)), numCols (tableExp T) * numCols (tableExp T) :=
          sum_le_sum fun x' _ => Nat.mul_le_mul (absDiff_le_numCols T x x')
            (absDiff_le_numCols T x x')
      _ = _ := by rw [sum_const, card_range]; rfl

/-- **The `P_box` decider** `z ↦ encodeWordNZ [box(M_T)^2 ≤ 9 N^3]` in Cobham `PV₁`. -/
def boxDecider : PV1Func false 1 :=
  addF (constF 2) (leF (mulF boxT boxT)
    (mulF (constF 9) (mulF (NF (.proj 0)) (mulF (NF (.proj 0)) (NF (.proj 0))))))

/-- `boxDecider` outputs the sentinel encoding of `[boxDecide T]`. -/
theorem eval_boxDecider (T : List Bool) :
    evalPV1Pure boxDecider (fun _ => encodeWordNZ T) = encodeWordNZ [boxDecide T] := by
  have hZ : evalPV1Pure (.proj 0 : PV1Func false 1) (fun _ => encodeWordNZ T) = encodeWordNZ T := rfl
  simp only [boxDecider, eval_addF, eval_constF, eval_leF, eval_mulF, eval_boxT, eval_NF hZ]
  rw [encodeWordNZ_cons, boxDecide]
  have h3 : T.length * (T.length * T.length) = T.length ^ 3 := by ring
  rw [h3]
  by_cases h : boxNorm T * boxNorm T ≤ 9 * T.length ^ 3
  · simp only [h, ↓reduceIte, decide_true, bitNat]; rfl
  · simp only [h, ↓reduceIte, decide_false, bitNat]; rfl

end Program

/-! ## Section 7: Constructivity of `P_box` -/

/-- `boxDecide` is decided in polynomial time by a physical clocked `BinaryMachine`. -/
theorem boxDecide_inBM_P : PNP.SecondOrderBoundedArith.InBM_P boxDecide :=
  (PNP.SecondOrderBoundedArith.bmPolyTimeFn_singleton_iff_inBM_P boxDecide).mp
    ((pv1_wordNZ_to_bmPolyTimeFn boxDecider).of_eq fun w => by
      rw [eval_boxDecider, decodeWordNZ_encodeWordNZ])

/-- **`ConstructiveProperty P_box`** (unconditional). -/
theorem boxProp_constructive : PNP.NaturalProofsBarrier.ConstructiveProperty boxProp :=
  PNP.VTC0AndVNC1KPTWitnessing.inBM_P_to_constructiveProperty boxDecide_inBM_P

/-! ## Section 8: Constructivity Contrast with Brute-Force Rectangle Enumeration -/

/-- Exact number of combinatorial-rectangle mask pairs enumerated by
`ThresholdAndNaturalProofsFrontier.highDiscrepancyProp` at slice `m`. -/
def highDiscrepancyRectPairs (m : Nat) : Nat :=
  (PNP.NaturalProofsBarrier.allTruthTables (m / 2)).length *
    (PNP.NaturalProofsBarrier.allTruthTables (m - m / 2)).length

/-- Closed-form rectangle-pair count `2 ^ (2 ^ (m / 2) + 2 ^ (m - m / 2))`. -/
theorem highDiscrepancyRectPairs_eq (m : Nat) :
    highDiscrepancyRectPairs m = 2 ^ (2 ^ (m / 2) + 2 ^ (m - m / 2)) := by
  unfold highDiscrepancyRectPairs
  rw [PNP.NaturalProofsBarrier.allTruthTables_length,
    PNP.NaturalProofsBarrier.allTruthTables_length, ← Nat.pow_add]

/-- On even slices `m = 2 * k` (`N = 2 ^ (2 * k)`), brute-force rectangle enumeration inspects
`2 ^ (2 * √N) = 2 ^ (2 * 2 ^ k)` rectangle pairs. -/
theorem highDiscrepancyRectPairs_even (k : Nat) :
    highDiscrepancyRectPairs (2 * k) = 2 ^ (2 * 2 ^ k) := by
  rw [highDiscrepancyRectPairs_eq]
  have h1 : 2 * k / 2 = k := by omega
  have h2 : 2 * k - k = k := by omega
  rw [h1, h2, ← Nat.two_mul]

/-- Brute-force rectangle enumeration in `highDiscrepancyProp` is superpolynomial in `N = 2 ^ m`:
for every polynomial `C * N ^ d`, `highDiscrepancyRectPairs (2 * k)` strictly exceeds
`C * (2 ^ (2 * k)) ^ d` for all sufficiently large `k`. -/
theorem highDiscrepancyRectPairs_superpoly (C d : Nat) :
    ∃ k₀ : Nat, ∀ k ≥ k₀, C * (2 ^ (2 * k)) ^ d < highDiscrepancyRectPairs (2 * k) := by
  have htwo : ∀ n : Nat, n < 2 ^ n := fun n => Nat.lt_two_pow_self
  refine ⟨C + 2 * d + 4, fun k hk => ?_⟩
  rw [highDiscrepancyRectPairs_even]
  have hC : C < 2 ^ C := htwo C
  have hexp : C + 2 * k * d < 2 * 2 ^ k := by
    have hpow_ge : ∀ t : Nat, t * t ≤ 2 ^ (t + 2) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hlin : 2 * t + 1 ≤ 2 ^ (t + 2) := by
          have h2 : ∀ u : Nat, 2 * u + 1 ≤ 2 ^ (u + 2) := by
            intro u; induction u with
            | zero => simp
            | succ u ihu =>
              have hge : 2 ≤ 2 ^ (u + 2) :=
                Nat.le_trans (by omega : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
              rw [show u + 1 + 2 = (u + 2) + 1 by omega, Nat.pow_succ]
              omega
          exact h2 t
        calc (t + 1) * (t + 1) = t * t + (2 * t + 1) := by ring
          _ ≤ 2 ^ (t + 2) + 2 ^ (t + 2) := Nat.add_le_add ih hlin
          _ = 2 ^ (t + 1 + 2) := by
              rw [show t + 1 + 2 = (t + 2) + 1 by omega, Nat.pow_succ]; ring
    have hge_k : k ≥ 4 := by omega
    have hsq : (k - 2) * (k - 2) ≤ 2 ^ k := by
      have := hpow_ge (k - 2)
      rwa [show k - 2 + 2 = k by omega] at this
    have hmul : C + 2 * k * d < 2 * ((k - 2) * (k - 2)) := by
      have h1 : C ≤ k - 4 := by omega
      have h2 : 2 * d ≤ k - 4 := by omega
      have h3 : 2 * k * d = k * (2 * d) := by ring
      rw [h3]
      have h4 : k * (2 * d) ≤ k * (k - 4) := Nat.mul_le_mul_left k h2
      have h5 : (k - 4) + k * (k - 4) < 2 * ((k - 2) * (k - 2)) := by
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hge_k
        have hs1 : u + 4 - 4 = u := by omega
        have hs2 : u + 4 - 2 = u + 2 := by omega
        rw [hs1, hs2]
        nlinarith
      omega
    omega
  calc C * (2 ^ (2 * k)) ^ d < 2 ^ C * (2 ^ (2 * k)) ^ d :=
        Nat.mul_lt_mul_of_pos_right hC (by positivity)
    _ = 2 ^ (C + 2 * k * d) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ < 2 ^ (2 * 2 ^ k) := Nat.pow_lt_pow_right (by omega) hexp

/-- By contrast, `boxNorm` sums only `r ^ 2 * c ≤ N ^ 2` signed-entry comparisons on a
`2 ^ m`-bit truth table (`N = 2 ^ m`). -/
theorem boxNorm_work_quad (m : Nat) :
    numRows m * numRows m * numCols m ≤ (2 ^ m) ^ 2 := by
  have hrc := numRows_mul_numCols m
  have hr : numRows m ≤ 2 ^ m := by
    rw [← hrc]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos (colExp m))
  calc numRows m * numRows m * numCols m = numRows m * (numRows m * numCols m) := by ring
    _ = numRows m * 2 ^ m := by rw [hrc]
    _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hr
    _ = (2 ^ m) ^ 2 := by ring

end PNP.CGW89BoxNormConstructiveMachine
