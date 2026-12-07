/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedArithmeticCollapseCore
import PNP.BussS12WitnessingCore
import PNP.BussS12Witnessing
import PNP.HeytingFPBinaryBridge

/-!
# `FP^{NP}` Algebra, Binary Search Optimization, and Buss's `S²₂` `Σ₂ᵇ`-Witnessing

This module establishes the witnessing correspondence between Buss's bounded arithmetic `S²₂`
and polynomial-time computation with an `NP` (`Σ₁ᵇ`) oracle (`FP^{NP}`), building on
`PNP.BoundedArithmeticCollapseCore`:

1. **Cobham `PV₁` with Bounded `NP` Oracle (`OraclePV1Func` / `FPNPFunc`):**
   - Extends pure Cobham `PV₁` (`PV1Func false`) with a unit-query gate `npOracle bound pred`
     deciding bounded existential queries `∃ w ≤ bound(xs), pred(w, xs) ≠ 0` in one oracle call.
   - Proves choice-free polynomial bit-length growth (`evalOPV1_poly_bitLen`), polynomial oracle
     query bounds (`oracleQueriesOPV1_poly`), and pure-fragment compilation to clocked
     `BinaryMachine` `FP` (`oracleFree_to_bmPolyTimeFn`).
2. **`O(|t|)` and `O(log |t|)` Binary-Search Optimization (`binSearchNPMax`, `binSearchNPLog`):**
   - Formalizes binary-search maximization finding the largest bounded witness `w ≤ bd`
     satisfying a `PV₁` predicate using `bitLen bd + 1` (`O(|bd|)`) oracle queries, and its
     logarithmic specialization `binSearchNPLog` using `O(log |t|)` queries.
3. **`Σ₂ᵇ` Witnessing Predicate & Buss's (1986) `S²₂` Witnessing Theorem:**
   - Defines `witnessBool2`, `witnessCheckOPV1`, `witBoundPoly2`, `trimWitnessFunc2`, and
     oracle-assisted `Σ₁ᵇ ∪ Π₁ᵇ` witness extractors (`sigma1bOrPi1bWitnessFunc`).
   - Proves `s22_sigma2b_witnessing_opv1` and `s22_sigma2b_witnessing_fpNP`: every
     `S²₂`-provable `∀x ∃y ≤ t(x) ∀z ≤ u(x, y), φ(x, y, z)` (`φ ∈ Σ₀ᵇ`) is witnessed by an
     explicit `FPNPFunc` (`FP^{NP}`), handling `Σ₂ᵇ-PIND` via `O(|t|)` trimmed oracle rounds.

## Scope Notes

- As in `PNP.BoundedArithmeticCollapseCore`, `S22Proof` formalizes the free-cut-free normal-form
  sequent calculus for `S²₂`.
- `s22_sigma2b_witnessing_opv1` and `s22_sigma2b_witnessing_fpNP` establish standard-model
  soundness (`Sat`) of the extracted `OraclePV1Func` algorithms rather than formalizing internal
  `PV₁^{Σ₁ᵇ}`-provability of the witnessing equations inside an oracle sequent calculus.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedArithmeticCollapseWitnessing

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.BoundedArithmeticCollapseCore
open PNP.HeytingRefutationLattice hiding Word
open PNP.WindowCollapseAndMetaComplexity hiding Word
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: `FP^{NP}` (`OraclePV1Func`), Binary Search, and `S²₂` `Σ₂ᵇ`-Witnessing -/

/-! ### Section 1A: Cobham `PV₁` with Bounded `NP` Oracle (`OraclePV1Func`) -/

/-- Bounded existential oracle query `npExists B pred xs`: returns `true` iff there exists
`w ≤ B` such that `evalPV1Pure pred (consEnv w xs) ≠ 0`. -/
def npExists {k : Nat} (B : Nat) (pred : PV1Func false (k + 1)) (xs : Fin k → Nat) : Bool :=
  (List.range (B + 1)).any (fun w => decide (evalPV1Pure pred (consEnv w xs) ≠ 0))

/-- Exact specification of `npExists`: `npExists B pred xs = true ↔ ∃ w ≤ B, pred(w, xs) ≠ 0`. -/
theorem npExists_iff {k : Nat} (B : Nat) (pred : PV1Func false (k + 1)) (xs : Fin k → Nat) :
    npExists B pred xs = true ↔ ∃ w : Nat, w ≤ B ∧ evalPV1Pure pred (consEnv w xs) ≠ 0 := by
  simp only [npExists, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw, hne⟩; exact ⟨w, by omega, hne⟩
  · rintro ⟨w, hw, hne⟩; exact ⟨w, by omega, hne⟩

/-- Cobham `PV₁` function algebra augmented with a bounded `NP` (`Σ₁ᵇ`) oracle gate `npOracle`
deciding `∃ w ≤ bound(xs), pred(w, xs) ≠ 0` in one oracle query (`FP^{NP}`). -/
inductive OraclePV1Func : Nat → Type
  | zero (k : Nat) : OraclePV1Func k
  | proj {k : Nat} (i : Fin k) : OraclePV1Func k
  | s0 : OraclePV1Func 1
  | s1 : OraclePV1Func 1
  | half : OraclePV1Func 1
  | smash : OraclePV1Func 2
  | cond : OraclePV1Func 3
  | eqB : OraclePV1Func 2
  | leB : OraclePV1Func 2
  | comp {m k : Nat} (g : OraclePV1Func m) (hs : Fin m → OraclePV1Func k) : OraclePV1Func k
  | lrn {k : Nat} (base : OraclePV1Func k) (step0 step1 : OraclePV1Func (k + 2))
      (bound : OraclePV1Func (k + 1)) : OraclePV1Func (k + 1)
  | npOracle {k : Nat} (bound : OraclePV1Func k) (pred : PV1Func false (k + 1)) :
      OraclePV1Func k

/-- Unary `FP^{NP}` function alias (`OraclePV1Func 1`). -/
abbrev FPNPFunc := OraclePV1Func 1

/-- Embed any pure Cobham `PV₁` function `PV1Func false k` into `OraclePV1Func k`. -/
def OraclePV1Func.ofPV1 : ∀ {k : Nat}, PV1Func false k → OraclePV1Func k
  | _, .zero k => .zero k
  | _, .proj i => .proj i
  | _, .s0 => .s0
  | _, .s1 => .s1
  | _, .half => .half
  | _, .smash => .smash
  | _, .cond => .cond
  | _, .eqB => .eqB
  | _, .leB => .leB
  | _, .comp g hs => .comp (.ofPV1 g) (fun j => .ofPV1 (hs j))
  | _, .lrn base step0 step1 bound =>
      .lrn (.ofPV1 base) (.ofPV1 step0) (.ofPV1 step1) (.ofPV1 bound)
  | _, .oracleF hb => by cases hb
  | _, .oracleG hb => by cases hb

private def allFinBool : ∀ {m : Nat}, (Fin m → Bool) → Bool
  | 0, _ => true
  | _ + 1, f => f 0 && allFinBool (fun i => f i.succ)

private theorem allFinBool_eq_true : ∀ {m : Nat} (f : Fin m → Bool),
    allFinBool f = true ↔ ∀ i : Fin m, f i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | _ + 1, f => by
      simp only [allFinBool, Bool.and_eq_true, allFinBool_eq_true]
      exact ⟨fun ⟨h0, hs⟩ i => Fin.cases h0 hs i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

/-- Boolean check that an `OraclePV1Func k` uses zero `npOracle` gates (lies inside pure `PV₁`). -/
def OraclePV1Func.isOracleFree : ∀ {k : Nat}, OraclePV1Func k → Bool
  | _, .zero _ | _, .proj _ | _, .s0 | _, .s1 | _, .half
  | _, .smash | _, .cond | _, .eqB | _, .leB => true
  | _, .comp g hs =>
      g.isOracleFree && allFinBool (fun j => (hs j).isOracleFree)
  | _, .lrn base step0 step1 bound =>
      base.isOracleFree && step0.isOracleFree && step1.isOracleFree && bound.isOracleFree
  | _, .npOracle _ _ => false

/-- Every embedded pure `PV₁` function is oracle-free. -/
theorem OraclePV1Func.isOracleFree_ofPV1 :
    ∀ {k : Nat} (f : PV1Func false k), (OraclePV1Func.ofPV1 f).isOracleFree = true
  | _, .zero _ | _, .proj _ | _, .s0 | _, .s1 | _, .half
  | _, .smash | _, .cond | _, .eqB | _, .leB => rfl
  | _, .comp g hs => by
      simp only [OraclePV1Func.ofPV1, OraclePV1Func.isOracleFree, Bool.and_eq_true,
        allFinBool_eq_true]
      exact ⟨isOracleFree_ofPV1 g, fun j => isOracleFree_ofPV1 (hs j)⟩
  | _, .lrn base step0 step1 bound => by
      simp only [OraclePV1Func.ofPV1, OraclePV1Func.isOracleFree, Bool.and_eq_true]
      exact ⟨⟨⟨isOracleFree_ofPV1 base, isOracleFree_ofPV1 step0⟩,
        isOracleFree_ofPV1 step1⟩, isOracleFree_ofPV1 bound⟩
  | _, .oracleF hb | _, .oracleG hb => by cases hb

/-- Extract an oracle-free `OraclePV1Func k` back into `PV1Func false k`. -/
def OraclePV1Func.toPV1 : ∀ {k : Nat} (f : OraclePV1Func k), f.isOracleFree = true → PV1Func false k
  | _, .zero k, _ => .zero k
  | _, .proj i, _ => .proj i
  | _, .s0, _ => .s0
  | _, .s1, _ => .s1
  | _, .half, _ => .half
  | _, .smash, _ => .smash
  | _, .cond, _ => .cond
  | _, .eqB, _ => .eqB
  | _, .leB, _ => .leB
  | _, .comp g hs, h =>
      have hg : g.isOracleFree = true := by
        simp only [OraclePV1Func.isOracleFree, Bool.and_eq_true] at h; exact h.1
      have hhs : ∀ j, (hs j).isOracleFree = true := fun j => by
        simp only [OraclePV1Func.isOracleFree, Bool.and_eq_true, allFinBool_eq_true] at h
        exact h.2 j
      .comp (g.toPV1 hg) (fun j => (hs j).toPV1 (hhs j))
  | _, .lrn base step0 step1 bound, h =>
      have hb : base.isOracleFree = true := by
        simp only [OraclePV1Func.isOracleFree, Bool.and_eq_true] at h; exact h.1.1.1
      have h0 : step0.isOracleFree = true := by
        simp only [OraclePV1Func.isOracleFree, Bool.and_eq_true] at h; exact h.1.1.2
      have h1 : step1.isOracleFree = true := by
        simp only [OraclePV1Func.isOracleFree, Bool.and_eq_true] at h; exact h.1.2
      have hbd : bound.isOracleFree = true := by
        simp only [OraclePV1Func.isOracleFree, Bool.and_eq_true] at h; exact h.2
      .lrn (base.toPV1 hb) (step0.toPV1 h0) (step1.toPV1 h1) (bound.toPV1 hbd)
  | _, .npOracle _ _, h => by cases h

/-- Standard-model evaluation of `OraclePV1Func k` over `Fin k → Nat`. -/
def evalOPV1 : ∀ {k : Nat}, OraclePV1Func k → (Fin k → Nat) → Nat
  | _, .zero _, _ => 0
  | _, .proj i, xs => xs i
  | _, .s0, xs => 2 * xs 0
  | _, .s1, xs => 2 * xs 0 + 1
  | _, .half, xs => xs 0 / 2
  | _, .smash, xs => smash (xs 0) (xs 1)
  | _, .cond, xs => if xs 0 = 0 then xs 2 else xs 1
  | _, .eqB, xs => if xs 0 = xs 1 then 1 else 0
  | _, .leB, xs => if xs 0 ≤ xs 1 then 1 else 0
  | _, .comp g hs, xs => evalOPV1 g (fun j => evalOPV1 (hs j) xs)
  | _, .lrn base step0 step1 bound, xs =>
      let rest := tailEnv xs
      evalLRN
        (evalOPV1 base rest)
        (fun cur prev => evalOPV1 step0 (consEnv cur (consEnv prev rest)))
        (fun cur prev => evalOPV1 step1 (consEnv cur (consEnv prev rest)))
        (fun cur => evalOPV1 bound (consEnv cur rest))
        (xs 0)
  | _, .npOracle bound pred, xs =>
      if npExists (evalOPV1 bound xs) pred xs then 1 else 0

/-- Evaluate a unary `FPNPFunc` (`OraclePV1Func 1`) on a natural number input `x`. -/
def evalFPNP (f : FPNPFunc) (x : Nat) : Nat :=
  evalOPV1 f (fun _ => x)

/-- Embedding a pure `PV1Func false k` via `ofPV1` preserves standard-model evaluation. -/
@[simp] theorem evalOPV1_ofPV1 : ∀ {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat),
    evalOPV1 (.ofPV1 f) xs = evalPV1Pure f xs
  | _, .zero _, _ | _, .proj _, _ | _, .s0, _ | _, .s1, _ | _, .half, _
  | _, .smash, _ | _, .cond, _ | _, .eqB, _ | _, .leB, _ => rfl
  | _, .comp g hs, xs => by
      simp only [OraclePV1Func.ofPV1, evalOPV1, evalPV1Pure, evalPV1]
      rw [show (fun j => evalOPV1 (.ofPV1 (hs j)) xs) =
        (fun j => evalPV1 defaultOracleFamily (hs j) xs) from
        funext fun j => evalOPV1_ofPV1 (hs j) xs]
      exact evalOPV1_ofPV1 g _
  | _, .lrn base step0 step1 bound, xs => by
      simp only [OraclePV1Func.ofPV1, evalOPV1, evalPV1Pure, evalPV1]
      rw [evalOPV1_ofPV1 base _,
        show (fun c p => evalOPV1 (.ofPV1 step0) (consEnv c (consEnv p (tailEnv xs)))) =
          (fun c p => evalPV1 defaultOracleFamily step0 (consEnv c (consEnv p (tailEnv xs)))) from
          funext fun _ => funext fun _ => evalOPV1_ofPV1 step0 _,
        show (fun c p => evalOPV1 (.ofPV1 step1) (consEnv c (consEnv p (tailEnv xs)))) =
          (fun c p => evalPV1 defaultOracleFamily step1 (consEnv c (consEnv p (tailEnv xs)))) from
          funext fun _ => funext fun _ => evalOPV1_ofPV1 step1 _,
        show (fun c => evalOPV1 (.ofPV1 bound) (consEnv c (tailEnv xs))) =
          (fun c => evalPV1 defaultOracleFamily bound (consEnv c (tailEnv xs))) from
          funext fun _ => evalOPV1_ofPV1 bound _]
      rfl
  | _, .oracleF hb, _ | _, .oracleG hb, _ => by cases hb

/-- Extracting an oracle-free `OraclePV1Func k` via `toPV1` preserves standard-model evaluation. -/
theorem evalOPV1_toPV1 : ∀ {k : Nat} (f : OraclePV1Func k) (hf : f.isOracleFree = true)
    (xs : Fin k → Nat), evalPV1Pure (f.toPV1 hf) xs = evalOPV1 f xs
  | _, .zero _, _, _ | _, .proj _, _, _ | _, .s0, _, _ | _, .s1, _, _ | _, .half, _, _
  | _, .smash, _, _ | _, .cond, _, _ | _, .eqB, _, _ | _, .leB, _, _ => rfl
  | _, .comp g hs, hf, xs => by
      simp only [OraclePV1Func.toPV1, evalPV1Pure, evalPV1, evalOPV1]
      rw [show (fun j => evalPV1 defaultOracleFamily ((hs j).toPV1 _) xs) =
        (fun j => evalOPV1 (hs j) xs) from funext fun j => evalOPV1_toPV1 (hs j) _ xs]
      exact evalOPV1_toPV1 g _ _
  | _, .lrn base step0 step1 bound, hf, xs => by
      dsimp only [OraclePV1Func.toPV1, evalPV1Pure, evalPV1, evalOPV1]
      change evalLRN (evalPV1Pure (base.toPV1 _) (tailEnv xs))
        (fun c p => evalPV1Pure (step0.toPV1 _) (consEnv c (consEnv p (tailEnv xs))))
        (fun c p => evalPV1Pure (step1.toPV1 _) (consEnv c (consEnv p (tailEnv xs))))
        (fun c => evalPV1Pure (bound.toPV1 _) (consEnv c (tailEnv xs))) (xs 0) = _
      rw [evalOPV1_toPV1 base _ _,
        show (fun c p => evalPV1Pure (step0.toPV1 _) (consEnv c (consEnv p (tailEnv xs)))) =
          (fun c p => evalOPV1 step0 (consEnv c (consEnv p (tailEnv xs)))) from
          funext fun _ => funext fun _ => evalOPV1_toPV1 step0 _ _,
        show (fun c p => evalPV1Pure (step1.toPV1 _) (consEnv c (consEnv p (tailEnv xs)))) =
          (fun c p => evalOPV1 step1 (consEnv c (consEnv p (tailEnv xs)))) from
          funext fun _ => funext fun _ => evalOPV1_toPV1 step1 _ _,
        show (fun c => evalPV1Pure (bound.toPV1 _) (consEnv c (tailEnv xs))) =
          (fun c => evalOPV1 bound (consEnv c (tailEnv xs))) from
          funext fun _ => evalOPV1_toPV1 bound _ _]
  | _, .npOracle _ _, hf, _ => by cases hf

/-- Every oracle-free unary `FPNPFunc` compiles directly into a physical clocked 3-symbol
`BinaryMachine` transducer (`BMPolyTimeFn`) under `natToBits` coding. -/
theorem oracleFree_to_bmPolyTimeFn (f : FPNPFunc) (hf : f.isOracleFree = true) :
    BMPolyTimeFn (fun w : Word => natToBits (evalOPV1 f (fun _ => bitsToNat w))) :=
  (pv1_unary_to_bmPolyTimeFn (f.toPV1 hf)).of_eq fun w => by
    rw [evalOPV1_toPV1 f hf]

/-- Constructive polynomial bit-length envelope `lenPolyOPV1 f` for any `f : OraclePV1Func k`. -/
def lenPolyOPV1 : ∀ {k : Nat}, OraclePV1Func k → PolyBound
  | _, .zero _ => PolyBound.const 0
  | _, .proj _ | _, .s0 | _, .s1 | _, .half | _, .cond => PolyBound.id
  | _, .smash => ⟨1, 2, Nat.le_refl 1⟩
  | _, .eqB | _, .leB | _, .npOracle _ _ => PolyBound.const 1
  | _, .comp g hs => (lenPolyOPV1 g).comp (maxPolyFin (fun j => lenPolyOPV1 (hs j)))
  | _, .lrn base _ _ bound => (lenPolyOPV1 base).max (lenPolyOPV1 bound)

private theorem sq_succ_bound_opv1 (m : Nat) : m * m + 1 ≤ (m + 1) ^ 2 := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega

/-- **Polynomial Bit-Length Growth of `FP^{NP}` (`evalOPV1_poly_bitLen`, choice-free):**
Every `OraclePV1Func k` satisfies `bitLen (evalOPV1 f xs) ≤ (lenPolyOPV1 f).eval (maxBitLen xs)`. -/
theorem evalOPV1_poly_bitLen : ∀ {k : Nat} (f : OraclePV1Func k) (xs : Fin k → Nat),
    bitLen (evalOPV1 f xs) ≤ (lenPolyOPV1 f).eval (maxBitLen xs)
  | _, .zero _, _ => by
      simp only [evalOPV1, bitLen_zero, lenPolyOPV1, PolyBound.eval_const]; omega
  | _, .proj i, xs => by
      simp only [evalOPV1, lenPolyOPV1, PolyBound.eval_id]
      exact Nat.le_trans (bitLen_le_maxBitLen xs i) (Nat.le_succ _)
  | _, .s0, xs => by
      simp only [evalOPV1, lenPolyOPV1, PolyBound.eval_id]
      exact Nat.le_trans (bitLen_s0_le _) (Nat.add_le_add_right (bitLen_le_maxBitLen xs 0) 1)
  | _, .s1, xs => by
      simp only [evalOPV1, bitLen_s1, lenPolyOPV1, PolyBound.eval_id]
      exact Nat.add_le_add_right (bitLen_le_maxBitLen xs 0) 1
  | _, .half, xs => by
      simp only [evalOPV1, bitLen_div_two, lenPolyOPV1, PolyBound.eval_id]
      have := bitLen_le_maxBitLen xs 0; omega
  | _, .smash, xs => by
      simp only [evalOPV1, bitLen_smash, lenPolyOPV1, PolyBound.eval, Nat.one_mul]
      have hmul := Nat.mul_le_mul (bitLen_le_maxBitLen xs 0) (bitLen_le_maxBitLen xs 1)
      have hsq := sq_succ_bound_opv1 (maxBitLen xs); omega
  | _, .cond, xs => by
      simp only [evalOPV1, lenPolyOPV1, PolyBound.eval_id]; split_ifs
      · exact Nat.le_trans (bitLen_le_maxBitLen xs 2) (Nat.le_succ _)
      · exact Nat.le_trans (bitLen_le_maxBitLen xs 1) (Nat.le_succ _)
  | _, .eqB, xs | _, .leB, xs | _, .npOracle _ _, xs => by
      simp only [evalOPV1, lenPolyOPV1, PolyBound.eval_const]
      split_ifs <;> simp only [bitLen_one, bitLen_zero] <;> omega
  | _, .comp g hs, xs => by
      simp only [evalOPV1, lenPolyOPV1]
      have hys : maxBitLen (fun j => evalOPV1 (hs j) xs) ≤
          (maxPolyFin (fun j => lenPolyOPV1 (hs j))).eval (maxBitLen xs) :=
        maxBitLen_le fun j => Nat.le_trans (evalOPV1_poly_bitLen (hs j) xs)
          (le_eval_maxPolyFin (fun j => lenPolyOPV1 (hs j)) j _)
      exact Nat.le_trans (evalOPV1_poly_bitLen g _)
        (Nat.le_trans ((lenPolyOPV1 g).eval_mono hys) (PolyBound.le_eval_comp _ _ _))
  | _, .lrn base step0 step1 bound, xs => by
      simp only [evalOPV1, lenPolyOPV1]
      let M := maxBitLen xs
      have hrest := maxBitLen_tailEnv_le xs
      cases hx : xs 0 with
      | zero =>
          rw [evalLRN]
          exact Nat.le_trans (evalOPV1_poly_bitLen base _)
            (Nat.le_trans ((lenPolyOPV1 base).eval_mono hrest) (PolyBound.le_eval_max_left _ _ M))
      | succ m =>
          rw [evalLRN]
          have hcurM : maxBitLen (consEnv (m + 1) (tailEnv xs)) ≤ M := by
            rw [maxBitLen_consEnv]
            exact Nat.max_le.mpr ⟨hx ▸ bitLen_le_maxBitLen xs 0, hrest⟩
          exact Nat.le_trans (bitLen_min_le_right _ _)
            (Nat.le_trans (evalOPV1_poly_bitLen bound _)
              (Nat.le_trans ((lenPolyOPV1 bound).eval_mono hcurM)
                (PolyBound.le_eval_max_right _ _ M)))

/-- Exact recursion counter for the `lrn` oracle query accounting. -/
def oracleQueriesLRN (baseQ : Nat)
    (step0Q step1Q : Nat → Nat → Nat) (boundQ : Nat → Nat)
    (step0V step1V : Nat → Nat → Nat) (baseV : Nat) (boundV : Nat → Nat) : Nat → Nat
  | 0 => baseQ
  | x + 1 =>
      let cur := x + 1
      let prevQ := oracleQueriesLRN baseQ step0Q step1Q boundQ step0V step1V baseV boundV (cur / 2)
      let prevV := evalLRN baseV step0V step1V boundV (cur / 2)
      prevQ + (if cur % 2 = 0 then step0Q cur prevV else step1Q cur prevV) + boundQ cur

private def sumFinNat : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFinNat (fun i => f i.succ)

/-- Exact number of unit-cost `npOracle` calls made during evaluation of `f : OraclePV1Func k`
on input vector `xs`. -/
def oracleQueriesOPV1 : ∀ {k : Nat}, OraclePV1Func k → (Fin k → Nat) → Nat
  | _, .zero _, _ | _, .proj _, _ | _, .s0, _ | _, .s1, _ | _, .half, _
  | _, .smash, _ | _, .cond, _ | _, .eqB, _ | _, .leB, _ => 0
  | _, .comp g hs, xs =>
      oracleQueriesOPV1 g (fun j => evalOPV1 (hs j) xs) +
        sumFinNat (fun j => oracleQueriesOPV1 (hs j) xs)
  | _, .lrn base step0 step1 bound, xs =>
      let rest := tailEnv xs
      oracleQueriesLRN
        (oracleQueriesOPV1 base rest)
        (fun c p => oracleQueriesOPV1 step0 (consEnv c (consEnv p rest)))
        (fun c p => oracleQueriesOPV1 step1 (consEnv c (consEnv p rest)))
        (fun c => oracleQueriesOPV1 bound (consEnv c rest))
        (fun c p => evalOPV1 step0 (consEnv c (consEnv p rest)))
        (fun c p => evalOPV1 step1 (consEnv c (consEnv p rest)))
        (evalOPV1 base rest)
        (fun c => evalOPV1 bound (consEnv c rest))
        (xs 0)
  | _, .npOracle bound _, xs => oracleQueriesOPV1 bound xs + 1

private theorem sumFinNat_le_sumPolyFin : ∀ {m : Nat} (f : Fin m → Nat) (ps : Fin m → PolyBound)
    (M : Nat), (∀ j, f j ≤ (ps j).eval M) → sumFinNat f ≤ (sumPolyFin ps).eval M
  | 0, _, _, _, _ => by simp [sumFinNat, sumPolyFin]
  | _ + 1, f, ps, M, hf => by
      simp only [sumFinNat, sumPolyFin]
      have ih := sumFinNat_le_sumPolyFin (fun i => f i.succ) (fun i => ps i.succ) M
        (fun i => hf i.succ)
      exact Nat.le_trans (Nat.add_le_add (hf 0) ih) (PolyBound.le_eval_add _ _ M)

/-- Constructive polynomial bound `queryPolyOPV1 f` on the total number of `npOracle` queries
executed by `f : OraclePV1Func k`. -/
def queryPolyOPV1 : ∀ {k : Nat}, OraclePV1Func k → PolyBound
  | _, .zero _ | _, .proj _ | _, .s0 | _, .s1 | _, .half
  | _, .smash | _, .cond | _, .eqB | _, .leB => PolyBound.const 0
  | _, .comp g hs =>
      ((queryPolyOPV1 g).comp (maxPolyFin (fun j => lenPolyOPV1 (hs j)))).add
        (sumPolyFin (fun j => queryPolyOPV1 (hs j)))
  | _, .lrn base step0 step1 bound =>
      let stBound := ((lenPolyOPV1 base).max (lenPolyOPV1 bound)).max PolyBound.id
      let perStep :=
        (((queryPolyOPV1 step0).max (queryPolyOPV1 step1)).comp stBound).add
          ((queryPolyOPV1 bound).comp PolyBound.id)
      (queryPolyOPV1 base).add (PolyBound.id.mul perStep)
  | _, .npOracle bound _ => (queryPolyOPV1 bound).add (PolyBound.const 1)

private theorem oracleQueriesLRN_bound {k : Nat} (base : OraclePV1Func k)
    (step0 step1 : OraclePV1Func (k + 2)) (bound : OraclePV1Func (k + 1)) (rest : Fin k → Nat)
    (ihbase : oracleQueriesOPV1 base rest ≤ (queryPolyOPV1 base).eval (maxBitLen rest))
    (ih0 : ∀ zs, oracleQueriesOPV1 step0 zs ≤ (queryPolyOPV1 step0).eval (maxBitLen zs))
    (ih1 : ∀ zs, oracleQueriesOPV1 step1 zs ≤ (queryPolyOPV1 step1).eval (maxBitLen zs))
    (ihbd : ∀ zs, oracleQueriesOPV1 bound zs ≤ (queryPolyOPV1 bound).eval (maxBitLen zs)) :
    ∀ x : Nat,
      let M := maxBitLen rest
      let stBound := ((lenPolyOPV1 base).max (lenPolyOPV1 bound)).max PolyBound.id
      let perStep :=
        (((queryPolyOPV1 step0).max (queryPolyOPV1 step1)).comp stBound).add
          ((queryPolyOPV1 bound).comp PolyBound.id)
      bitLen (evalLRN (evalOPV1 base rest)
          (fun c p => evalOPV1 step0 (consEnv c (consEnv p rest)))
          (fun c p => evalOPV1 step1 (consEnv c (consEnv p rest)))
          (fun c => evalOPV1 bound (consEnv c rest)) x) ≤
          ((lenPolyOPV1 base).max (lenPolyOPV1 bound)).eval (Nat.max (bitLen x) M) ∧
        oracleQueriesLRN (oracleQueriesOPV1 base rest)
          (fun c p => oracleQueriesOPV1 step0 (consEnv c (consEnv p rest)))
          (fun c p => oracleQueriesOPV1 step1 (consEnv c (consEnv p rest)))
          (fun c => oracleQueriesOPV1 bound (consEnv c rest))
          (fun c p => evalOPV1 step0 (consEnv c (consEnv p rest)))
          (fun c p => evalOPV1 step1 (consEnv c (consEnv p rest)))
          (evalOPV1 base rest)
          (fun c => evalOPV1 bound (consEnv c rest)) x ≤
          (queryPolyOPV1 base).eval M + bitLen x * perStep.eval (Nat.max (bitLen x) M) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
      intro
      cases x with
      | zero =>
          rw [evalLRN, oracleQueriesLRN]
          refine ⟨Nat.le_trans (evalOPV1_poly_bitLen base rest)
            (Nat.le_trans ((lenPolyOPV1 base).eval_mono (Nat.le_max_right _ _))
              (PolyBound.le_eval_max_left _ _ _)), ?_⟩
          rw [bitLen_zero, Nat.zero_mul, Nat.add_zero]
          exact ihbase
      | succ m =>
          have ihprev := ih ((m + 1) / 2) (by omega)
          have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          let M := maxBitLen rest; let Nprev := Nat.max (bitLen ((m + 1) / 2)) M
          let Ncur := Nat.max (bitLen (m + 1)) M
          have hN : Nprev ≤ Ncur := Nat.max_le.mpr
            ⟨Nat.le_trans (bitLen_mono (by omega)) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
          have hcurEnv : maxBitLen (consEnv (m + 1) rest) = Ncur := maxBitLen_consEnv _ _
          have hval : bitLen (evalLRN (evalOPV1 base rest)
              (fun c p => evalOPV1 step0 (consEnv c (consEnv p rest)))
              (fun c p => evalOPV1 step1 (consEnv c (consEnv p rest)))
              (fun c => evalOPV1 bound (consEnv c rest)) (m + 1)) ≤
              ((lenPolyOPV1 base).max (lenPolyOPV1 bound)).eval Ncur := by
            rw [evalLRN]
            exact Nat.le_trans (bitLen_min_le_right _ _) (Nat.le_trans
              (evalOPV1_poly_bitLen bound (consEnv (m + 1) rest))
              (by rw [hcurEnv]; exact PolyBound.le_eval_max_right _ _ _))
          refine ⟨hval, ?_⟩
          rw [oracleQueriesLRN]
          set prevV := evalLRN (evalOPV1 base rest)
            (fun c p => evalOPV1 step0 (consEnv c (consEnv p rest)))
            (fun c p => evalOPV1 step1 (consEnv c (consEnv p rest)))
            (fun c => evalOPV1 bound (consEnv c rest)) ((m + 1) / 2)
          let stBound := ((lenPolyOPV1 base).max (lenPolyOPV1 bound)).max PolyBound.id
          let perStep :=
            (((queryPolyOPV1 step0).max (queryPolyOPV1 step1)).comp stBound).add
              ((queryPolyOPV1 bound).comp PolyBound.id)
          have hprevM : maxBitLen (consEnv (m + 1) (consEnv prevV rest)) ≤ stBound.eval Ncur := by
            rw [maxBitLen_consEnv, maxBitLen_consEnv]
            exact Nat.max_le.mpr
              ⟨Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _)
                  (by rw [PolyBound.eval_id]; exact Nat.le_succ _)) (PolyBound.le_eval_max_right _ _ _),
                Nat.max_le.mpr
                  ⟨Nat.le_trans (Nat.le_trans ihprev.1 (PolyBound.eval_mono _ hN))
                      (PolyBound.le_eval_max_left _ _ _),
                    Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _)
                      (by rw [PolyBound.eval_id]; exact Nat.le_succ _))
                      (PolyBound.le_eval_max_right _ _ _)⟩⟩
          have hstepQ : (if (m + 1) % 2 = 0
                then oracleQueriesOPV1 step0 (consEnv (m + 1) (consEnv prevV rest))
                else oracleQueriesOPV1 step1 (consEnv (m + 1) (consEnv prevV rest))) ≤
              (((queryPolyOPV1 step0).max (queryPolyOPV1 step1)).comp stBound).eval Ncur := by
            split_ifs
            · exact Nat.le_trans (ih0 _) (Nat.le_trans ((queryPolyOPV1 step0).eval_mono hprevM)
                (Nat.le_trans (PolyBound.le_eval_max_left _ _ _) (PolyBound.le_eval_comp _ _ _)))
            · exact Nat.le_trans (ih1 _) (Nat.le_trans ((queryPolyOPV1 step1).eval_mono hprevM)
                (Nat.le_trans (PolyBound.le_eval_max_right _ _ _) (PolyBound.le_eval_comp _ _ _)))
          have hbdQ : oracleQueriesOPV1 bound (consEnv (m + 1) rest) ≤
              ((queryPolyOPV1 bound).comp PolyBound.id).eval Ncur :=
            Nat.le_trans (ihbd _) (Nat.le_trans ((queryPolyOPV1 bound).eval_mono
              (by rw [hcurEnv, PolyBound.eval_id]; exact Nat.le_succ _)) (PolyBound.le_eval_comp _ _ _))
          have hper : _ + oracleQueriesOPV1 bound (consEnv (m + 1) rest) ≤ perStep.eval Ncur :=
            Nat.le_trans (Nat.add_le_add hstepQ hbdQ) (PolyBound.le_eval_add _ _ Ncur)
          have hprevQ := Nat.le_trans ihprev.2
            (Nat.add_le_add_left (Nat.mul_le_mul_left _ (perStep.eval_mono hN)) _)
          have hstepSum :
              ((queryPolyOPV1 base).eval M + bitLen ((m + 1) / 2) * perStep.eval Ncur) +
                perStep.eval Ncur = (queryPolyOPV1 base).eval M + bitLen (m + 1) * perStep.eval Ncur := by
            rw [Nat.add_assoc, show bitLen ((m + 1) / 2) * perStep.eval Ncur + perStep.eval Ncur =
              (bitLen ((m + 1) / 2) + 1) * perStep.eval Ncur from by rw [Nat.add_mul, Nat.one_mul], ← hbit]
          rw [Nat.add_assoc]
          exact Nat.le_trans (Nat.add_le_add hprevQ hper) (Nat.le_of_eq hstepSum)

/-- **Polynomial Oracle Query Bound (`oracleQueriesOPV1_poly`, choice-free):**
Every `OraclePV1Func k` makes at most `(queryPolyOPV1 f).eval (maxBitLen xs)` `npOracle` calls. -/
theorem oracleQueriesOPV1_poly : ∀ {k : Nat} (f : OraclePV1Func k) (xs : Fin k → Nat),
    oracleQueriesOPV1 f xs ≤ (queryPolyOPV1 f).eval (maxBitLen xs)
  | _, .zero _, _ | _, .proj _, _ | _, .s0, _ | _, .s1, _ | _, .half, _
  | _, .smash, _ | _, .cond, _ | _, .eqB, _ | _, .leB, _ => by
      rw [oracleQueriesOPV1]; exact Nat.zero_le _
  | _, .comp g hs, xs => by
      simp only [oracleQueriesOPV1, queryPolyOPV1]
      have hys : maxBitLen (fun j => evalOPV1 (hs j) xs) ≤
          (maxPolyFin (fun j => lenPolyOPV1 (hs j))).eval (maxBitLen xs) :=
        maxBitLen_le fun j => Nat.le_trans (evalOPV1_poly_bitLen (hs j) xs)
          (le_eval_maxPolyFin (fun j => lenPolyOPV1 (hs j)) j _)
      have hg : oracleQueriesOPV1 g (fun j => evalOPV1 (hs j) xs) ≤
          ((queryPolyOPV1 g).comp (maxPolyFin (fun j => lenPolyOPV1 (hs j)))).eval
            (maxBitLen xs) :=
        Nat.le_trans (oracleQueriesOPV1_poly g _)
          (Nat.le_trans ((queryPolyOPV1 g).eval_mono hys) (PolyBound.le_eval_comp _ _ _))
      have hhs : sumFinNat (fun j => oracleQueriesOPV1 (hs j) xs) ≤
          (sumPolyFin (fun j => queryPolyOPV1 (hs j))).eval (maxBitLen xs) :=
        sumFinNat_le_sumPolyFin (fun j => oracleQueriesOPV1 (hs j) xs)
          (fun j => queryPolyOPV1 (hs j)) (maxBitLen xs)
          (fun j => oracleQueriesOPV1_poly (hs j) xs)
      exact Nat.le_trans (Nat.add_le_add hg hhs) (PolyBound.le_eval_add _ _ _)
  | _, .lrn base step0 step1 bound, xs => by
      simp only [oracleQueriesOPV1, queryPolyOPV1]
      have hrest : maxBitLen (tailEnv xs) ≤ maxBitLen xs := maxBitLen_tailEnv_le xs
      have hlrn := (oracleQueriesLRN_bound base step0 step1 bound (tailEnv xs)
        (oracleQueriesOPV1_poly base (tailEnv xs))
        (fun zs => oracleQueriesOPV1_poly step0 zs)
        (fun zs => oracleQueriesOPV1_poly step1 zs)
        (fun zs => oracleQueriesOPV1_poly bound zs) (xs 0)).2
      have hN : Nat.max (bitLen (xs 0)) (maxBitLen (tailEnv xs)) = maxBitLen xs :=
        (maxBitLen_consEnv (xs 0) (tailEnv xs)).symm
      rw [hN] at hlrn
      let stBound := ((lenPolyOPV1 base).max (lenPolyOPV1 bound)).max PolyBound.id
      let perStep :=
        (((queryPolyOPV1 step0).max (queryPolyOPV1 step1)).comp stBound).add
          ((queryPolyOPV1 bound).comp PolyBound.id)
      have hbQ : (queryPolyOPV1 base).eval (maxBitLen (tailEnv xs)) ≤
          (queryPolyOPV1 base).eval (maxBitLen xs) :=
        (queryPolyOPV1 base).eval_mono hrest
      have hlen : bitLen (xs 0) ≤ PolyBound.id.eval (maxBitLen xs) := by
        rw [PolyBound.eval_id]; exact Nat.le_trans (bitLen_le_maxBitLen xs 0) (Nat.le_succ _)
      have hmul : bitLen (xs 0) * perStep.eval (maxBitLen xs) ≤
          (PolyBound.id.mul perStep).eval (maxBitLen xs) := by
        rw [PolyBound.eval_mul]; exact Nat.mul_le_mul_right _ hlen
      exact Nat.le_trans hlrn (Nat.le_trans (Nat.add_le_add hbQ hmul) (PolyBound.le_eval_add _ _ _))
  | _, .npOracle bound _, xs => by
      simp only [oracleQueriesOPV1, queryPolyOPV1]
      have hbd := oracleQueriesOPV1_poly bound xs
      have h1 : 1 ≤ (PolyBound.const 1).eval (maxBitLen xs) := by
        simp [PolyBound.eval_const]
      exact Nat.le_trans (Nat.add_le_add hbd h1) (PolyBound.le_eval_add _ _ _)

private theorem sumFinNat_eq_zero : ∀ {m : Nat} (f : Fin m → Nat),
    (∀ i, f i = 0) → sumFinNat f = 0
  | 0, _, _ => rfl
  | _ + 1, f, hf => by
      rw [sumFinNat, hf 0, sumFinNat_eq_zero (fun i => f i.succ) (fun i => hf i.succ)]

private theorem oracleQueriesLRN_zero (step0V step1V : Nat → Nat → Nat)
    (baseV : Nat) (boundV : Nat → Nat) (x : Nat) :
    oracleQueriesLRN 0 (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0)
      step0V step1V baseV boundV x = 0 := by
  induction x using Nat.strongRecOn with
  | ind c ih =>
      cases c with
      | zero => rw [oracleQueriesLRN]
      | succ m =>
          rw [oracleQueriesLRN]; simp only [ite_self]
          rw [ih ((m + 1) / 2) (by omega)]

/-- Every lifted pure `PV₁` function executes `0` `npOracle` queries. -/
@[simp] theorem oracleQueriesOPV1_ofPV1 : ∀ {k : Nat} (f : PV1Func false k)
    (xs : Fin k → Nat), oracleQueriesOPV1 (.ofPV1 f) xs = 0
  | _, .zero _, _ | _, .proj _, _ | _, .s0, _ | _, .s1, _ | _, .half, _
  | _, .smash, _ | _, .cond, _ | _, .eqB, _ | _, .leB, _ => rfl
  | _, .comp g hs, xs => by
      simp only [OraclePV1Func.ofPV1, oracleQueriesOPV1]
      rw [oracleQueriesOPV1_ofPV1 g _, Nat.zero_add]
      exact sumFinNat_eq_zero _ (fun j => oracleQueriesOPV1_ofPV1 (hs j) xs)
  | _, .lrn base step0 step1 bound, xs => by
      simp only [OraclePV1Func.ofPV1, oracleQueriesOPV1]
      rw [oracleQueriesOPV1_ofPV1 base _]
      simp_rw [oracleQueriesOPV1_ofPV1 step0 _, oracleQueriesOPV1_ofPV1 step1 _,
        oracleQueriesOPV1_ofPV1 bound _]
      exact oracleQueriesLRN_zero _ _ _ _ (xs 0)

/-! ### Section 1B: `FP^{NP}` Combinators, `O(|t|)` / `O(log |t|)` Binary Search, and `witnessBool2` -/

/-- Pairing combinator in `OraclePV1Func`. -/
def pairOPV1 {k : Nat} (f g : OraclePV1Func k) : OraclePV1Func k :=
  .comp (.ofPV1 pairPV1Func) (vec2 f g)

/-- First projection combinator in `OraclePV1Func`. -/
def fstOPV1 {k : Nat} (f : OraclePV1Func k) : OraclePV1Func k :=
  .comp (.ofPV1 fstPV1Func) (fun _ => f)

/-- Second projection combinator in `OraclePV1Func`. -/
def sndOPV1 {k : Nat} (f : OraclePV1Func k) : OraclePV1Func k :=
  .comp (.ofPV1 sndPV1Func) (fun _ => f)

/-- Conditional combinator `iteOPV1 c t e`: returns `t` if `c ≠ 0` and `e` if `c = 0`. -/
def iteOPV1 {k : Nat} (c t e : OraclePV1Func k) : OraclePV1Func k :=
  .comp .cond (vec3 c t e)

/-- Constant `1` combinator in `OraclePV1Func`. -/
def oneOPV1 (k : Nat) : OraclePV1Func k := .ofPV1 (onePV1 k)

/-- Boolean negation combinator in `OraclePV1Func` (`0 ↔ 1`). -/
def notBoolOPV1 {k : Nat} (f : OraclePV1Func k) : OraclePV1Func k :=
  iteOPV1 f (.zero k) (oneOPV1 k)

/-- Boolean conjunction combinator in `OraclePV1Func`. -/
def andBoolOPV1 {k : Nat} (f g : OraclePV1Func k) : OraclePV1Func k :=
  iteOPV1 f g (.zero k)

/-- Boolean disjunction combinator in `OraclePV1Func`. -/
def orBoolOPV1 {k : Nat} (f g : OraclePV1Func k) : OraclePV1Func k :=
  iteOPV1 f (oneOPV1 k) g

/-- Evaluation of `pairOPV1`. -/
@[simp] theorem evalOPV1_pairOPV1 {k : Nat} (f g : OraclePV1Func k) (xs : Fin k → Nat) :
    evalOPV1 (pairOPV1 f g) xs = pairNat (evalOPV1 f xs) (evalOPV1 g xs) := by
  simp only [pairOPV1, evalOPV1, evalOPV1_ofPV1, evalPV1Pure_pairPV1Func, vec2_zero, vec2_one]

/-- Evaluation of `fstOPV1`. -/
@[simp] theorem evalOPV1_fstOPV1 {k : Nat} (f : OraclePV1Func k) (xs : Fin k → Nat) :
    evalOPV1 (fstOPV1 f) xs = fstNat (evalOPV1 f xs) := by
  simp only [fstOPV1, evalOPV1, evalOPV1_ofPV1, evalPV1Pure_fstPV1Func]

/-- Evaluation of `sndOPV1`. -/
@[simp] theorem evalOPV1_sndOPV1 {k : Nat} (f : OraclePV1Func k) (xs : Fin k → Nat) :
    evalOPV1 (sndOPV1 f) xs = sndNat (evalOPV1 f xs) := by
  simp only [sndOPV1, evalOPV1, evalOPV1_ofPV1, evalPV1Pure_sndPV1Func]

/-- Evaluation of `iteOPV1`. -/
@[simp] theorem evalOPV1_iteOPV1 {k : Nat} (c t e : OraclePV1Func k) (xs : Fin k → Nat) :
    evalOPV1 (iteOPV1 c t e) xs =
      if evalOPV1 c xs = 0 then evalOPV1 e xs else evalOPV1 t xs := rfl

/-- Evaluation of `oneOPV1`. -/
@[simp] theorem evalOPV1_oneOPV1 (k : Nat) (xs : Fin k → Nat) :
    evalOPV1 (oneOPV1 k) xs = 1 := by
  simp only [oneOPV1, evalOPV1_ofPV1, evalPV1Pure_onePV1]

/-- Evaluation of `notBoolOPV1`. -/
theorem evalOPV1_notBoolOPV1 {k : Nat} (f : OraclePV1Func k) (xs : Fin k → Nat) (b : Bool)
    (hb : evalOPV1 f xs = if b then 1 else 0) :
    evalOPV1 (notBoolOPV1 f) xs = if !b then 1 else 0 := by
  simp only [notBoolOPV1, evalOPV1_iteOPV1, evalOPV1, evalOPV1_oneOPV1, hb]
  cases b <;> rfl

/-- Evaluation of `andBoolOPV1`. -/
theorem evalOPV1_andBoolOPV1 {k : Nat} (f g : OraclePV1Func k) (xs : Fin k → Nat)
    (b₁ b₂ : Bool) (h₁ : evalOPV1 f xs = if b₁ then 1 else 0)
    (h₂ : evalOPV1 g xs = if b₂ then 1 else 0) :
    evalOPV1 (andBoolOPV1 f g) xs = if b₁ && b₂ then 1 else 0 := by
  simp only [andBoolOPV1, evalOPV1_iteOPV1, evalOPV1, h₁, h₂]
  cases b₁ <;> cases b₂ <;> rfl

/-- Evaluation of `orBoolOPV1`. -/
theorem evalOPV1_orBoolOPV1 {k : Nat} (f g : OraclePV1Func k) (xs : Fin k → Nat)
    (b₁ b₂ : Bool) (h₁ : evalOPV1 f xs = if b₁ then 1 else 0)
    (h₂ : evalOPV1 g xs = if b₂ then 1 else 0) :
    evalOPV1 (orBoolOPV1 f g) xs = if b₁ || b₂ then 1 else 0 := by
  simp only [orBoolOPV1, evalOPV1_iteOPV1, evalOPV1, evalOPV1_oneOPV1, h₁, h₂]
  cases b₁ <;> cases b₂ <;> rfl

/-- Composition with head replacement `Fin.cases g0 (fun i => .proj i.succ)` in `OraclePV1Func`. -/
theorem evalOPV1_comp_cons_succ {k : Nat} (f : OraclePV1Func (k + 1))
    (g0 : OraclePV1Func (k + 1)) (w : Nat) (xs : Fin k → Nat) :
    evalOPV1 (.comp f (Fin.cases g0 (fun i => .proj i.succ))) (consEnv w xs) =
      evalOPV1 f (consEnv (evalOPV1 g0 (consEnv w xs)) xs) := by
  simp only [evalOPV1]
  congr 1; funext i; cases i using Fin.cases <;> rfl

/-- Composition replacing index `0` in `f` with `g0` while keeping tail coordinates. -/
theorem evalOPV1_comp_cons {m k : Nat} (f : OraclePV1Func (k + 1))
    (g0 : OraclePV1Func m) (gs : Fin k → OraclePV1Func m) (xs : Fin m → Nat) :
    evalOPV1 (.comp f (Fin.cases g0 gs)) xs =
      evalOPV1 f (consEnv (evalOPV1 g0 xs) (fun j => evalOPV1 (gs j) xs)) := by
  simp only [evalOPV1]
  congr 1; funext i; cases i using Fin.cases <;> rfl

private theorem evalOPV1_ite_bool {k : Nat} {c t e : OraclePV1Func k} {xs : Fin k → Nat}
    {b : Bool} (hc : evalOPV1 c xs = if b then 1 else 0) :
    evalOPV1 (iteOPV1 c t e) xs = if b then evalOPV1 t xs else evalOPV1 e xs := by
  cases b <;> simp [evalOPV1_iteOPV1, hc]

private theorem evalOPV1_comp_cons_tail1 {k : Nat} (g : OraclePV1Func (k + 2))
    (a0 a1 : OraclePV1Func (k + 1)) (w : Nat) (ρ : Fin k → Nat) :
    evalOPV1 (.comp g (Fin.cases a0 (Fin.cases a1 (fun i => .proj i.succ)))) (consEnv w ρ) =
      evalOPV1 g (consEnv (evalOPV1 a0 (consEnv w ρ))
        (consEnv (evalOPV1 a1 (consEnv w ρ)) ρ)) := by
  rw [evalOPV1]; congr 1; funext j; cases j using Fin.cases with
  | zero => simp only [Fin.cases_zero]; rfl
  | succ i =>
      cases i using Fin.cases with
      | zero => simp only [Fin.cases_succ, Fin.cases_zero]; rfl
      | succ _ => simp only [Fin.cases_succ]; rfl

private theorem evalOPV1_comp_cons_succ3 {k : Nat} (g : OraclePV1Func (k + 1))
    (a0 : OraclePV1Func (k + 3)) (c0 c1 c2 : Nat) (ρ : Fin k → Nat) :
    evalOPV1 (.comp g (Fin.cases a0 (fun i => .proj i.succ.succ.succ)))
      (consEnv c0 (consEnv c1 (consEnv c2 ρ))) =
      evalOPV1 g (consEnv (evalOPV1 a0 (consEnv c0 (consEnv c1 (consEnv c2 ρ)))) ρ) := by
  rw [evalOPV1]; congr 1; funext j; cases j using Fin.cases with
  | zero => simp only [Fin.cases_zero]; rfl
  | succ _ => simp only [Fin.cases_succ]; rfl

private theorem evalOPV1_comp_cons_tail3 {k : Nat} (g : OraclePV1Func (k + 2))
    (a0 a1 : OraclePV1Func (k + 3)) (c0 c1 c2 : Nat) (ρ : Fin k → Nat) :
    evalOPV1 (.comp g (Fin.cases a0 (Fin.cases a1 (fun i => .proj i.succ.succ.succ))))
      (consEnv c0 (consEnv c1 (consEnv c2 ρ))) =
      evalOPV1 g (consEnv (evalOPV1 a0 (consEnv c0 (consEnv c1 (consEnv c2 ρ))))
        (consEnv (evalOPV1 a1 (consEnv c0 (consEnv c1 (consEnv c2 ρ)))) ρ)) := by
  rw [evalOPV1]; congr 1; funext j; cases j using Fin.cases with
  | zero => simp only [Fin.cases_zero]; rfl
  | succ i =>
      cases i using Fin.cases with
      | zero => simp only [Fin.cases_succ, Fin.cases_zero]; rfl
      | succ _ => simp only [Fin.cases_succ]; rfl

/-- Auxiliary `lrn` builder for fixed-width sequences inside `OraclePV1Func`. -/
def buildSeqArrLoopOPV1 {k : Nat} (widthMask : PV1Func false k)
    (entryFn : OraclePV1Func (k + 1)) : OraclePV1Func (k + 1) :=
  let wmLift : OraclePV1Func (k + 2) := .ofPV1 (.comp widthMask (fun i => .proj i.succ.succ))
  let entryCur : OraclePV1Func (k + 2) :=
    .comp entryFn
      (Fin.cases (.ofPV1 (.comp bitLenFunc (fun _ => .proj 0))) (fun i => .proj i.succ.succ))
  let step : OraclePV1Func (k + 2) :=
    .comp (.ofPV1 padAppendPV1Func) (vec3 wmLift (.proj 1) entryCur)
  let base : OraclePV1Func k :=
    .comp (.ofPV1 modPow2Func)
      (vec2 (.comp entryFn (Fin.cases (.zero k) (fun i => .proj i)))
        (.ofPV1 (.comp bitLenFunc (fun _ => widthMask))))
  let arrPoly : PolyBound :=
    (PolyBound.id.add (PolyBound.const 1)).mul (lenPoly widthMask)
  .lrn base step step (.ofPV1 (polyBoundFunc (k + 1) arrPoly))

/-- Fixed-width polynomial-size sequence builder inside `OraclePV1Func`. -/
def buildSeqOPV1Func {k : Nat} (lenTerm : OraclePV1Func k) (widthMask : PV1Func false k)
    (entryFn : OraclePV1Func (k + 1)) : OraclePV1Func k :=
  let arr := .comp (buildSeqArrLoopOPV1 widthMask entryFn) (Fin.cases lenTerm (fun i => .proj i))
  pairOPV1 (pairOPV1 (.ofPV1 widthMask) lenTerm) arr

private theorem evalOPV1_buildSeqArrLoop_spec {k : Nat} (widthMask : PV1Func false k)
    (entryFn : OraclePV1Func (k + 1)) (xs : Fin k → Nat) :
    ∀ cur : Nat,
      let wm := evalPV1Pure widthMask xs
      let B := bitLen wm
      let arr := evalOPV1 (buildSeqArrLoopOPV1 widthMask entryFn) (consEnv cur xs)
      bitLen arr ≤ (bitLen cur + 1) * B ∧
      (∀ y : Nat, y ≤ bitLen cur →
        bitLen (evalOPV1 entryFn (consEnv y xs)) ≤ B →
        (arr / 2 ^ ((bitLen cur - y) * B)) % 2 ^ B = evalOPV1 entryFn (consEnv y xs)) := by
  intro cur
  dsimp only
  set wm := evalPV1Pure widthMask xs
  set B := bitLen wm
  have hwm_bl : B ≤ (lenPoly widthMask).eval (maxBitLen xs) := pv1_poly_bitLen widthMask xs
  have hloop_eq : ∀ c : Nat,
      evalOPV1 (buildSeqArrLoopOPV1 widthMask entryFn) (consEnv c xs) =
        evalLRN (evalOPV1 entryFn (consEnv 0 xs) % 2 ^ B)
          (fun m p => padAppendNat wm p (evalOPV1 entryFn (consEnv (bitLen m) xs)))
          (fun m p => padAppendNat wm p (evalOPV1 entryFn (consEnv (bitLen m) xs)))
          (fun m => evalPV1Pure (polyBoundFunc (k + 1)
            ((PolyBound.id.add (PolyBound.const 1)).mul (lenPoly widthMask))) (consEnv m xs)) c := by
    intro c
    have hbaseEq : evalOPV1 (.comp (.ofPV1 modPow2Func)
        (vec2 (.comp entryFn (Fin.cases (.zero k) (fun i => .proj i)))
          (.ofPV1 (.comp bitLenFunc (fun _ => widthMask))))) xs =
        evalOPV1 entryFn (consEnv 0 xs) % 2 ^ B := by
      have harg : (fun i : Fin 2 => evalOPV1 (vec2
          (.comp entryFn (Fin.cases (.zero k) (fun i => .proj i)))
          (.ofPV1 (.comp bitLenFunc (fun _ => widthMask))) i) xs) =
          vec2 (evalOPV1 entryFn (consEnv 0 xs)) B := by
        funext i; cases i using Fin.cases with
        | zero =>
            simp only [vec2_zero]
            rw [evalOPV1_comp_cons]
            congr 1
        | succ j =>
            have hj : j = 0 := Subsingleton.elim _ _; subst hj
            change evalOPV1 (vec2 _ _ 1) xs = vec2 _ _ 1
            simp only [vec2_one, evalOPV1_ofPV1, evalPV1Pure_comp, evalPV1Pure_bitLenFunc]; rfl
      rw [evalOPV1, harg, evalOPV1_ofPV1, evalPV1Pure_modPow2Func, vec2_zero, vec2_one]
    have hstepEq : ∀ m p, evalOPV1 (.comp (.ofPV1 padAppendPV1Func)
        (vec3 (.ofPV1 (.comp widthMask (fun i => .proj i.succ.succ))) (.proj 1)
          (.comp entryFn (Fin.cases (.ofPV1 (.comp bitLenFunc (fun _ => .proj 0)))
            (fun i => .proj i.succ.succ))))) (consEnv m (consEnv p xs)) =
        padAppendNat wm p (evalOPV1 entryFn (consEnv (bitLen m) xs)) := fun m p => by
      have harg : (fun i : Fin 3 => evalOPV1 (vec3
          (.ofPV1 (.comp widthMask (fun i => .proj i.succ.succ))) (.proj 1)
          (.comp entryFn (Fin.cases (.ofPV1 (.comp bitLenFunc (fun _ => .proj 0)))
            (fun i => .proj i.succ.succ))) i) (consEnv m (consEnv p xs))) =
          vec3 wm p (evalOPV1 entryFn (consEnv (bitLen m) xs)) := by
        funext i; cases i using Fin.cases with
        | zero => simp only [vec3_zero, evalOPV1_ofPV1]; rfl
        | succ i =>
            cases i using Fin.cases with
            | zero => change evalOPV1 (vec3 _ _ _ 1) _ = vec3 _ _ _ 1; simp only [vec3_one]; rfl
            | succ j =>
                have hj : j = 0 := Subsingleton.elim _ _; subst hj
                change evalOPV1 (vec3 _ _ _ 2) _ = vec3 _ _ _ 2
                simp only [vec3_two]
                rw [evalOPV1_comp_cons]
                congr 1; funext q; cases q using Fin.cases with
                | zero =>
                    simp [evalOPV1_ofPV1, evalPV1Pure_comp, evalPV1Pure_bitLenFunc,
                      evalPV1Pure_proj]
                | succ q' => rfl
      rw [evalOPV1, harg, evalOPV1_ofPV1, evalPV1Pure_padAppendPV1Func,
        vec3_zero, vec3_one, vec3_two]
    have hboundEq : ∀ m, evalOPV1 (.ofPV1 (polyBoundFunc (k + 1)
        ((PolyBound.id.add (PolyBound.const 1)).mul (lenPoly widthMask)))) (consEnv m xs) =
        evalPV1Pure (polyBoundFunc (k + 1)
          ((PolyBound.id.add (PolyBound.const 1)).mul (lenPoly widthMask))) (consEnv m xs) :=
      fun m => evalOPV1_ofPV1 _ _
    rw [buildSeqArrLoopOPV1, evalOPV1]
    simp only [tailEnv_consEnv, consEnv_zero]
    rw [hbaseEq]
    simp_rw [hstepEq, hboundEq]
  rw [hloop_eq cur]
  induction cur using Nat.strongRecOn with
  | ind c ih =>
      cases c with
      | zero =>
          rw [evalLRN, bitLen_zero, Nat.zero_add, Nat.one_mul]
          have hmodlt : evalOPV1 entryFn (consEnv 0 xs) % 2 ^ B < 2 ^ B :=
            Nat.mod_lt _ (Nat.two_pow_pos B)
          refine ⟨bitLen_le_iff_lt_two_pow.mpr hmodlt, fun y hy hfit => ?_⟩
          have hy0 : y = 0 := by omega
          subst hy0
          simp only [Nat.sub_zero, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
          have hlt := bitLen_le_iff_lt_two_pow.mp hfit
          rw [Nat.mod_eq_of_lt hmodlt, Nat.mod_eq_of_lt hlt]
      | succ m =>
          have hih := ih ((m + 1) / 2) (by omega)
          have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 :=
            bitLen_pos (Nat.succ_ne_zero m)
          rw [evalLRN]; simp only [ite_self]
          set prev := evalLRN (evalOPV1 entryFn (consEnv 0 xs) % 2 ^ B)
            (fun m p => padAppendNat wm p (evalOPV1 entryFn (consEnv (bitLen m) xs)))
            (fun m p => padAppendNat wm p (evalOPV1 entryFn (consEnv (bitLen m) xs)))
            (fun m => evalPV1Pure (polyBoundFunc (k + 1)
              ((PolyBound.id.add (PolyBound.const 1)).mul (lenPoly widthMask))) (consEnv m xs))
            ((m + 1) / 2)
          have hlen_raw : bitLen (padAppendNat wm prev
              (evalOPV1 entryFn (consEnv (bitLen (m + 1)) xs))) ≤
              (bitLen (m + 1) + 1) * B := by
            have h1 := bitLen_padAppendNat_le wm prev
              (evalOPV1 entryFn (consEnv (bitLen (m + 1)) xs))
            have h2 := hih.1
            have h3 : (bitLen ((m + 1) / 2) + 1) * B + B = (bitLen (m + 1) + 1) * B := by
              rw [hbit]; simp only [Nat.add_mul, Nat.one_mul]
            omega
          have hbd_dom : padAppendNat wm prev
              (evalOPV1 entryFn (consEnv (bitLen (m + 1)) xs)) ≤
              evalPV1Pure (polyBoundFunc (k + 1)
                ((PolyBound.id.add (PolyBound.const 1)).mul (lenPoly widthMask)))
                (consEnv (m + 1) xs) := by
            apply le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily
            apply Nat.le_trans hlen_raw
            have hM1 : bitLen (m + 1) + 1 ≤
                (PolyBound.id.add (PolyBound.const 1)).eval (maxBitLen (consEnv (m + 1) xs)) := by
              have hb1 : bitLen (m + 1) ≤ PolyBound.id.eval (maxBitLen (consEnv (m + 1) xs)) := by
                rw [PolyBound.eval_id, maxBitLen_consEnv]; exact Nat.le_succ_of_le (Nat.le_max_left _ _)
              have hb2 : 1 ≤ (PolyBound.const 1).eval (maxBitLen (consEnv (m + 1) xs)) := by
                rw [PolyBound.eval_const]; omega
              exact Nat.le_trans (Nat.add_le_add hb1 hb2) (PolyBound.le_eval_add _ _ _)
            have hM2 : B ≤ (lenPoly widthMask).eval (maxBitLen (consEnv (m + 1) xs)) :=
              Nat.le_trans hwm_bl ((lenPoly widthMask).eval_mono
                (by rw [maxBitLen_consEnv]; exact Nat.le_max_right _ _))
            rw [PolyBound.eval_mul]; exact Nat.mul_le_mul hM1 hM2
          simp only [Nat.min_def, hbd_dom, ↓reduceIte]
          refine ⟨hlen_raw, fun y hy hfit => ?_⟩
          rcases Decidable.em (y = bitLen (m + 1)) with rfl | hne
          · simp only [Nat.sub_self, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
            exact (seqGetNat_padAppend_step wm prev _ hfit).1
          · have hylt : y ≤ bitLen ((m + 1) / 2) := by omega
            have hsub : bitLen (m + 1) - y = (bitLen ((m + 1) / 2) - y) + 1 := by omega
            rw [hsub, Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm _ (2 ^ B),
              ← Nat.div_div_eq_div_mul]
            have hdiv : padAppendNat wm prev
                (evalOPV1 entryFn (consEnv (bitLen (m + 1)) xs)) / 2 ^ B = prev := by
              have hmodlt := Nat.mod_lt (evalOPV1 entryFn (consEnv (bitLen (m + 1)) xs))
                (Nat.two_pow_pos B)
              change (prev * 2 ^ B + evalOPV1 entryFn (consEnv (bitLen (m + 1)) xs) % 2 ^ B) /
                2 ^ B = prev
              rw [Nat.mul_comm prev (2 ^ B), Nat.mul_add_div (Nat.two_pow_pos B),
                Nat.div_eq_of_lt hmodlt, Nat.add_zero]
            rw [hdiv]
            exact hih.2 y hylt hfit

/-- Indexing into `buildSeqOPV1Func` recovers `entryFn (y, xs)` for every `y ≤ |lenTerm xs|`. -/
theorem seqGetNat_buildSeqOPV1Func {k : Nat} (lenTerm : OraclePV1Func k)
    (widthMask : PV1Func false k) (entryFn : OraclePV1Func (k + 1)) (xs : Fin k → Nat) (y : Nat)
    (hy : y ≤ bitLen (evalOPV1 lenTerm xs))
    (hfit : bitLen (evalOPV1 entryFn (consEnv y xs)) ≤ bitLen (evalPV1Pure widthMask xs)) :
    seqGetNat (evalOPV1 (buildSeqOPV1Func lenTerm widthMask entryFn) xs) y =
      evalOPV1 entryFn (consEnv y xs) := by
  simp only [buildSeqOPV1Func, evalOPV1_pairOPV1, evalOPV1_ofPV1, seqGetNat, fstNat_pairNat,
    sndNat_pairNat]
  have harg : evalOPV1 (.comp (buildSeqArrLoopOPV1 widthMask entryFn)
      (Fin.cases lenTerm (fun i => .proj i))) xs =
      evalOPV1 (buildSeqArrLoopOPV1 widthMask entryFn) (consEnv (evalOPV1 lenTerm xs) xs) := by
    rw [evalOPV1_comp_cons]; rfl
  rw [harg]
  exact (evalOPV1_buildSeqArrLoop_spec widthMask entryFn xs (evalOPV1 lenTerm xs)).2 y hy hfit

/-- Choice-free computable largest witness `w ≤ B` satisfying `p w = true` (`0` if none). -/
def maxWitness (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if p (n + 1) then n + 1 else maxWitness p n

private theorem maxWitness_le (p : Nat → Bool) : ∀ B : Nat, maxWitness p B ≤ B
  | 0 => Nat.le_refl 0
  | n + 1 => by
      dsimp only [maxWitness]; split_ifs
      · exact Nat.le_refl _
      · exact Nat.le_succ_of_le (maxWitness_le p n)

private theorem maxWitness_spec (p : Nat → Bool) :
    ∀ {B w : Nat}, w ≤ B → p w = true →
      p (maxWitness p B) = true ∧ w ≤ maxWitness p B
  | 0, w, hw, hp => by
      have hw0 : w = 0 := by omega
      subst hw0; exact ⟨hp, Nat.le_refl 0⟩
  | n + 1, w, hw, hp => by
      dsimp only [maxWitness]
      cases hn : p (n + 1) with
      | true => simp [hn, hw]
      | false =>
          have hwn : w ≤ n := by
            rcases Nat.lt_or_eq_of_le hw with hlt | rfl
            · omega
            · rw [hp] at hn; cases hn
          have ih := maxWitness_spec p hwn hp
          simpa [hn] using ih

private abbrev halvePow (x y : Nat) : Nat := 2 ^ (bitLen x - bitLen y)

private theorem bitLen_two_pow : ∀ m : Nat, bitLen (2 ^ m) = m + 1
  | 0 => by simp [bitLen_one]
  | m + 1 => by
      rw [bitLen_pos (Nat.ne_of_gt (Nat.two_pow_pos (m + 1)))]
      rw [Nat.pow_succ, Nat.mul_div_left _ (by omega : 0 < 2), bitLen_two_pow m]

/-- Binary-search maximization `binSearchNPMaxVar pred` in `OraclePV1Func (k + 1)` over input
`(B, xs)`: finds `maxWitness (fun w => decide (evalPV1Pure pred (consEnv w xs) ≠ 0)) B` in at
most `bitLen B` calls to `npOracle` (`O(|B|)` oracle queries). -/
def binSearchNPMaxVar {k : Nat} (pred : PV1Func false (k + 1)) : OraclePV1Func (k + 1) :=
  let s4 : PV1Func false (k + 4) := .comp halvePowFunc (vec2 (.proj 3) (.proj 1))
  let cand4 : PV1Func false (k + 4) := .comp addFunc (vec2 (.proj 2) s4)
  let inRange : PV1Func false (k + 4) := .comp .leB (vec2 cand4 (.proj 0))
  let pred4 : PV1Func false (k + 4) :=
    .comp pred (Fin.cases (.proj 0) (fun j => .proj j.succ.succ.succ.succ))
  let qOracle : OraclePV1Func (k + 3) := .npOracle (.proj 2) (andBoolFn inRange pred4)
  let s3 : OraclePV1Func (k + 3) := .comp (.ofPV1 halvePowFunc) (vec2 (.proj 2) (.proj 0))
  let cand3 : OraclePV1Func (k + 3) := .comp (.ofPV1 addFunc) (vec2 (.proj 1) s3)
  let step : OraclePV1Func (k + 3) := iteOPV1 qOracle cand3 (.proj 1)
  let loop : OraclePV1Func (k + 2) := .lrn (.zero (k + 1)) step step (.proj 1)
  let topPow : OraclePV1Func (k + 1) :=
    .comp (.ofPV1 halvePowFunc) (vec2 (.proj 0) (oneOPV1 (k + 1)))
  iteOPV1 (.proj 0) (.comp loop (Fin.cases topPow (fun i => .proj i))) (.zero (k + 1))

/-- Binary-search maximization `binSearchNPMax bd pred`: finds the largest `w ≤ evalOPV1 bd xs`
satisfying `pred(w, xs) ≠ 0` using at most `oracleQueriesOPV1 bd xs + bitLen (evalOPV1 bd xs) + 1`
(`O(|bd|)`) oracle calls. -/
def binSearchNPMax {k : Nat} (bd : OraclePV1Func k) (pred : PV1Func false (k + 1)) :
    OraclePV1Func k :=
  .comp (binSearchNPMaxVar pred) (Fin.cases bd (fun i => .proj i))

/-- `O(log |t|)` binary-search optimization `binSearchNPLog t pred`: optimizes a sharp index
`d ≤ bitLen (evalOPV1 t xs)` satisfying `pred(d, xs) ≠ 0` using at most
`oracleQueriesOPV1 t xs + bitLen (bitLen (evalOPV1 t xs)) + 1` (`O(log |t|)`) `npOracle` calls. -/
def binSearchNPLog {k : Nat} (t : OraclePV1Func k) (pred : PV1Func false (k + 1)) :
    OraclePV1Func k :=
  binSearchNPMax (.comp (.ofPV1 bitLenFunc) (fun _ => t)) pred

private theorem evalOPV1_binSearchNPMaxVar {k : Nat} (pred : PV1Func false (k + 1))
    (B : Nat) (xs : Fin k → Nat)
    (hex : ∃ w : Nat, w ≤ B ∧ evalPV1Pure pred (consEnv w xs) ≠ 0) :
    let wMax := evalOPV1 (binSearchNPMaxVar pred) (consEnv B xs)
    wMax ≤ B ∧ evalPV1Pure pred (consEnv wMax xs) ≠ 0 ∧
      (∀ w : Nat, w ≤ B → evalPV1Pure pred (consEnv w xs) ≠ 0 → w ≤ wMax) := by
  let p : Nat → Bool := fun w => decide (evalPV1Pure pred (consEnv w xs) ≠ 0)
  let wStar := maxWitness p B
  have hwStar_le : wStar ≤ B := maxWitness_le p B
  obtain ⟨w0, hw0_le, hw0_ok⟩ := hex
  obtain ⟨hwStar_ok, hwStar_max⟩ := maxWitness_spec p hw0_le (decide_eq_true hw0_ok)
  have hwStar_ne : evalPV1Pure pred (consEnv wStar xs) ≠ 0 := of_decide_eq_true hwStar_ok
  cases B with
  | zero =>
      have hw0 : wStar = 0 := by omega
      have hz0 : evalOPV1 (binSearchNPMaxVar pred) (consEnv 0 xs) = 0 := by
        rw [binSearchNPMaxVar, evalOPV1_iteOPV1]
        change (if (0 : Nat) = 0 then _ else _) = 0
        simp only [↓reduceIte]; rfl
      rw [hz0]
      refine ⟨Nat.zero_le 0, ?_, fun w hw hne => by
        have hwz : w = 0 := by omega
        subst hwz; exact Nat.le_refl 0⟩
      rw [← hw0]; exact hwStar_ne
  | succ b =>
      let Bv := b + 1
      let m := bitLen Bv
      have hm_pos : 1 ≤ m := by
        dsimp only [m]; rw [bitLen_pos (Nat.succ_ne_zero b)]; omega
      have hBv_lt : Bv < 2 ^ m := bitLen_le_iff_lt_two_pow.mp (Nat.le_refl m)
      have hloop : ∀ (j : Nat) (hj : j ≤ m),
          let c := if j = 0 then 0 else 2 ^ (j - 1)
          let lo := evalOPV1 (.lrn (.zero (k + 1))
            (iteOPV1 (.npOracle (.proj 2) (andBoolFn
              (.comp .leB (vec2 (.comp addFunc (vec2 (.proj 2)
                (.comp halvePowFunc (vec2 (.proj 3) (.proj 1))))) (.proj 0)))
              (.comp pred (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ.succ)))))
              (.comp (.ofPV1 addFunc) (vec2 (.proj 1)
                (.comp (.ofPV1 halvePowFunc) (vec2 (.proj 2) (.proj 0)))))
              (.proj 1))
            (iteOPV1 (.npOracle (.proj 2) (andBoolFn
              (.comp .leB (vec2 (.comp addFunc (vec2 (.proj 2)
                (.comp halvePowFunc (vec2 (.proj 3) (.proj 1))))) (.proj 0)))
              (.comp pred (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ.succ)))))
              (.comp (.ofPV1 addFunc) (vec2 (.proj 1)
                (.comp (.ofPV1 halvePowFunc) (vec2 (.proj 2) (.proj 0)))))
              (.proj 1))
            (.proj 1)) (consEnv c (consEnv Bv xs))
          lo ≤ wStar ∧ wStar < lo + 2 ^ (m - j) := by
        intro j
        induction j with
        | zero =>
            intro _
            dsimp only; simp only [↓reduceIte]
            rw [evalOPV1, tailEnv_consEnv, consEnv_zero, evalLRN, Nat.sub_zero]
            have h0 : evalOPV1 (.zero (k + 1)) (consEnv Bv xs) = 0 := rfl
            rw [h0]; exact ⟨Nat.zero_le _, by omega⟩
        | succ r ih =>
            intro hr
            have ih' := ih (by omega)
            have hc_pos : 2 ^ r ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos r)
            have hc_div : 2 ^ r / 2 = if r = 0 then 0 else 2 ^ (r - 1) := by
              cases r with
              | zero => rfl
              | succ r' =>
                  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.pow_succ,
                    Nat.mul_div_left _ (by omega : 0 < 2)]
            dsimp only; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
            rw [evalOPV1, tailEnv_consEnv, consEnv_zero]
            have hsucc : ∃ q : Nat, 2 ^ r = q + 1 := ⟨2 ^ r - 1, by omega⟩
            rcases hsucc with ⟨q, hq⟩
            rw [hq, evalLRN, ← hq, hc_div]
            simp only [ite_self]
            have hz0 : evalOPV1 (.zero (k + 1)) (consEnv Bv xs) = 0 := rfl
            rw [hz0]
            set prev := evalLRN 0
              (fun cur prev => evalOPV1 (iteOPV1 (.npOracle (.proj 2) (andBoolFn
                (.comp .leB (vec2 (.comp addFunc (vec2 (.proj 2)
                  (.comp halvePowFunc (vec2 (.proj 3) (.proj 1))))) (.proj 0)))
                (.comp pred (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ.succ)))))
                (.comp (.ofPV1 addFunc) (vec2 (.proj 1)
                  (.comp (.ofPV1 halvePowFunc) (vec2 (.proj 2) (.proj 0)))))
                (.proj 1)) (consEnv cur (consEnv prev (consEnv Bv xs))))
              (fun cur prev => evalOPV1 (iteOPV1 (.npOracle (.proj 2) (andBoolFn
                (.comp .leB (vec2 (.comp addFunc (vec2 (.proj 2)
                  (.comp halvePowFunc (vec2 (.proj 3) (.proj 1))))) (.proj 0)))
                (.comp pred (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ.succ)))))
                (.comp (.ofPV1 addFunc) (vec2 (.proj 1)
                  (.comp (.ofPV1 halvePowFunc) (vec2 (.proj 2) (.proj 0)))))
                (.proj 1)) (consEnv cur (consEnv prev (consEnv Bv xs))))
              (fun cur => evalOPV1 (.proj 1) (consEnv cur (consEnv Bv xs)))
              (if r = 0 then 0 else 2 ^ (r - 1))
            have hprev_eq : prev ≤ wStar ∧ wStar < prev + 2 ^ (m - r) := by
              dsimp only at ih'
              rw [evalOPV1, tailEnv_consEnv, consEnv_zero, hz0] at ih'
              exact ih'
            have hs_val : halvePow Bv (2 ^ r) = 2 ^ (m - (r + 1)) := by
              simp only [halvePow, bitLen_two_pow]; rfl
            have hs_eq : evalOPV1 (.comp (.ofPV1 halvePowFunc) (vec2 (.proj 2) (.proj 0)))
                (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) = 2 ^ (m - (r + 1)) := by
              rw [evalOPV1, evalOPV1_ofPV1, evalPV1Pure_halvePowFunc]
              change halvePow Bv (2 ^ r) = 2 ^ (m - (r + 1))
              exact hs_val
            have hpow_split : 2 ^ (m - r) = 2 * 2 ^ (m - (r + 1)) := by
              have hsub : m - r = (m - (r + 1)) + 1 := by omega
              rw [hsub, Nat.pow_succ, Nat.mul_comm]
            have hcand_eq : evalOPV1 (.comp (.ofPV1 addFunc) (vec2 (.proj 1)
                (.comp (.ofPV1 halvePowFunc) (vec2 (.proj 2) (.proj 0)))))
                (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) = prev + 2 ^ (m - (r + 1)) := by
              rw [evalOPV1, evalOPV1_ofPV1, evalPV1Pure_addFunc]
              have h0 : evalOPV1 (vec2 (.proj 1)
                  (.comp (.ofPV1 halvePowFunc) (vec2 (.proj 2) (.proj 0))) 0)
                  (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) = prev := rfl
              have h1 : evalOPV1 (vec2 (.proj 1)
                  (.comp (.ofPV1 halvePowFunc) (vec2 (.proj 2) (.proj 0))) 1)
                  (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) = 2 ^ (m - (r + 1)) := by
                change evalOPV1 (.comp (.ofPV1 halvePowFunc) (vec2 (.proj 2) (.proj 0)))
                  (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) = _
                exact hs_eq
              change evalOPV1 (vec2 _ _ 0) _ + evalOPV1 (vec2 _ _ 1) _ = _
              rw [h0, h1]
            let qPred : PV1Func false (k + 4) := andBoolFn
              (.comp .leB (vec2 (.comp addFunc (vec2 (.proj 2)
                (.comp halvePowFunc (vec2 (.proj 3) (.proj 1))))) (.proj 0)))
              (.comp pred (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ.succ)))
            have hq_iff : (npExists Bv qPred
                (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) = true) ↔
                prev + 2 ^ (m - (r + 1)) ≤ wStar := by
              rw [npExists_iff]
              have hand_ne : ∀ (f g : PV1Func false (k + 4)) (zs : Fin (k + 4) → Nat),
                  evalPV1Pure (andBoolFn f g) zs ≠ 0 ↔
                    evalPV1Pure f zs ≠ 0 ∧ evalPV1Pure g zs ≠ 0 := fun f g zs => by
                rw [andBoolFn, evalPV1Pure_iteFn, evalPV1Pure_zero]
                split_ifs with h <;> simp [h]
              have hin_ne : ∀ w : Nat,
                  evalPV1Pure (.comp .leB (vec2 (.comp addFunc (vec2 (.proj 2)
                    (.comp halvePowFunc (vec2 (.proj 3) (.proj 1))))) (.proj 0)))
                    (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs)))) ≠ 0 ↔
                    prev + 2 ^ (m - (r + 1)) ≤ w := fun w => by
                simp only [evalPV1Pure_comp, evalPV1Pure_leB, evalPV1Pure_addFunc,
                  evalPV1Pure_halvePowFunc, evalPV1Pure_proj, vec2_zero, vec2_one]
                change (if prev + 2 ^ (bitLen Bv - bitLen (2 ^ r)) ≤ w then 1 else 0) ≠ 0 ↔ _
                have h2 : 2 ^ (bitLen Bv - bitLen (2 ^ r)) = 2 ^ (m - (r + 1)) := hs_val
                rw [h2]
                split_ifs with h <;> simp [h]
              have hpr_eq : ∀ w : Nat,
                  evalPV1Pure (.comp pred (Fin.cases (.proj 0)
                    (fun i => .proj i.succ.succ.succ.succ)))
                    (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs)))) =
                    evalPV1Pure pred (consEnv w xs) := fun w => by
                rw [evalPV1Pure_comp]; congr 1; funext i; cases i using Fin.cases <;> rfl
              constructor
              · rintro ⟨w, hw_le, hne⟩
                dsimp only [qPred] at hne
                rw [hand_ne, hin_ne, hpr_eq] at hne
                have hwm := maxWitness_spec p hw_le (decide_eq_true hne.2)
                exact Nat.le_trans hne.1 hwm.2
              · intro hle
                refine ⟨wStar, hwStar_le, ?_⟩
                dsimp only [qPred]
                rw [hand_ne, hin_ne, hpr_eq]
                exact ⟨hle, hwStar_ne⟩
            rw [evalOPV1_iteOPV1]
            have hq_eval : evalOPV1 (.npOracle (.proj 2) qPred)
                (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) =
                if npExists Bv qPred
                  (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) then 1 else 0 := rfl
            have hproj1 : evalOPV1 (.proj 1) (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) =
                prev := rfl
            have hbound1 : evalOPV1 (.proj 1) (consEnv (2 ^ r) (consEnv Bv xs)) = Bv := rfl
            dsimp only [qPred] at hq_eval
            rw [hq_eval, hcand_eq, hproj1, hbound1]
            cases hnp : npExists Bv qPred (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) with
            | true =>
                simp only [↓reduceIte, Nat.one_ne_zero]
                have hle := hq_iff.mp hnp
                have hmin_le : prev + 2 ^ (m - (r + 1)) ≤ Bv := Nat.le_trans hle hwStar_le
                simp only [Nat.min_def, hmin_le, ↓reduceIte]
                exact ⟨hle, by omega⟩
            | false =>
                have hcond : (if (if false = true then (1 : Nat) else 0) = 0
                    then prev else prev + 2 ^ (m - (r + 1))) = prev := rfl
                rw [hcond]
                have hnot : ¬ (prev + 2 ^ (m - (r + 1)) ≤ wStar) := by
                  intro hle; rw [hq_iff.mpr hle] at hnp; cases hnp
                have hmin_le : prev ≤ Bv := Nat.le_trans hprev_eq.1 hwStar_le
                simp only [Nat.min_def, hmin_le, ↓reduceIte]
                exact ⟨hprev_eq.1, by omega⟩
      have hfinal := hloop m (Nat.le_refl m)
      have hm_ne : m ≠ 0 := by omega
      have htop : evalOPV1 (.comp (.ofPV1 halvePowFunc) (vec2 (.proj 0) (oneOPV1 (k + 1))))
          (consEnv Bv xs) = 2 ^ (m - 1) := by
        simp only [evalOPV1, evalOPV1_ofPV1, evalPV1Pure_halvePowFunc, evalOPV1_oneOPV1,
          vec2_zero, vec2_one, consEnv, halvePow, bitLen_one]
        rfl
      have hwMax_eq : evalOPV1 (binSearchNPMaxVar pred) (consEnv Bv xs) = wStar := by
        rw [binSearchNPMaxVar, evalOPV1_iteOPV1]
        change (if consEnv Bv xs 0 = 0 then _ else _) = wStar
        simp only [consEnv_zero, Nat.succ_ne_zero, ↓reduceIte]
        rw [evalOPV1_comp_cons, htop]
        have hf : ∀ y : Fin (k + 1), evalOPV1 (.proj y) (consEnv Bv xs) = consEnv Bv xs y :=
          fun _ => rfl
        rw [show (fun j : Fin (k + 1) => evalOPV1 (.proj j) (consEnv Bv xs)) = consEnv Bv xs from
          funext hf]
        dsimp only at hfinal ⊢
        simp only [hm_ne, ↓reduceIte] at hfinal
        rw [Nat.sub_self, Nat.pow_zero] at hfinal
        exact Nat.le_antisymm hfinal.1 (Nat.lt_succ_iff.mp hfinal.2)
      rw [hwMax_eq]
      exact ⟨hwStar_le, hwStar_ne, fun w hw hne =>
        (maxWitness_spec p hw (decide_eq_true hne)).2⟩

/-- Exact optimization specification for `binSearchNPMax`: finds the largest `w ≤ evalOPV1 bd xs`
satisfying `evalPV1Pure pred (consEnv w xs) ≠ 0`. -/
theorem evalOPV1_binSearchNPMax {k : Nat} (bd : OraclePV1Func k) (pred : PV1Func false (k + 1))
    (xs : Fin k → Nat) (hex : ∃ w : Nat, w ≤ evalOPV1 bd xs ∧ evalPV1Pure pred (consEnv w xs) ≠ 0) :
    let wMax := evalOPV1 (binSearchNPMax bd pred) xs
    wMax ≤ evalOPV1 bd xs ∧ evalPV1Pure pred (consEnv wMax xs) ≠ 0 ∧
      (∀ w : Nat, w ≤ evalOPV1 bd xs → evalPV1Pure pred (consEnv w xs) ≠ 0 → w ≤ wMax) := by
  dsimp only [binSearchNPMax]
  rw [evalOPV1_comp_cons]
  have htail : (fun j : Fin k => evalOPV1 (.proj j) xs) = xs := funext fun _ => rfl
  rw [htail]
  exact evalOPV1_binSearchNPMaxVar pred (evalOPV1 bd xs) xs hex

private theorem oracleQueriesLRN_const_step (baseQ qStep : Nat)
    (step0V step1V : Nat → Nat → Nat) (baseV : Nat) (boundV : Nat → Nat) :
    ∀ x : Nat,
      oracleQueriesLRN baseQ (fun _ _ => qStep) (fun _ _ => qStep) (fun _ => 0)
        step0V step1V baseV boundV x = baseQ + bitLen x * qStep
  | 0 => by simp [oracleQueriesLRN, bitLen_zero]
  | m + 1 => by
      have ih := oracleQueriesLRN_const_step baseQ qStep step0V step1V baseV boundV ((m + 1) / 2)
      have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
      rw [oracleQueriesLRN]; simp only [ite_self]
      rw [ih, hbit, Nat.add_mul, Nat.one_mul]; omega

private theorem sumFinNat_vec2 {α : Type} (f : α → Nat) (a b : α) :
    sumFinNat (fun j : Fin 2 => f (vec2 a b j)) = f a + f b := by
  rw [sumFinNat, sumFinNat, sumFinNat]
  change f a + (f b + 0) = f a + f b
  rw [Nat.add_zero]

private theorem oracleQueriesOPV1_iteOPV1 {k : Nat} (c t e : OraclePV1Func k)
    (xs : Fin k → Nat) :
    oracleQueriesOPV1 (iteOPV1 c t e) xs =
      oracleQueriesOPV1 c xs + (oracleQueriesOPV1 t xs + oracleQueriesOPV1 e xs) := by
  simp only [iteOPV1, oracleQueriesOPV1, sumFinNat, vec3_zero]
  change 0 + (oracleQueriesOPV1 c xs + (oracleQueriesOPV1 (vec3 c t e 1) xs +
    (oracleQueriesOPV1 (vec3 c t e 2) xs + 0))) = _
  simp only [vec3_one, vec3_two]; omega

/-- `binSearchNPMax` uses at most `oracleQueriesOPV1 bd xs + bitLen (evalOPV1 bd xs) + 1`
oracle calls (`O(|bd|)` queries), and `binSearchNPLog` uses at most
`oracleQueriesOPV1 t xs + bitLen (bitLen (evalOPV1 t xs)) + 1` (`O(log |t|)` queries). -/
theorem oracleQueries_binSearchNP {k : Nat} (bd : OraclePV1Func k) (pred : PV1Func false (k + 1))
    (xs : Fin k → Nat) :
    oracleQueriesOPV1 (binSearchNPMax bd pred) xs ≤
      oracleQueriesOPV1 bd xs + bitLen (evalOPV1 bd xs) + 1 ∧
    oracleQueriesOPV1 (binSearchNPLog bd pred) xs ≤
      oracleQueriesOPV1 bd xs + bitLen (bitLen (evalOPV1 bd xs)) + 1 := by
  have hvar : ∀ (B : Nat),
      oracleQueriesOPV1 (binSearchNPMaxVar pred) (consEnv B xs) ≤ bitLen B + 1 := by
    intro B
    let s4 : PV1Func false (k + 4) := .comp halvePowFunc (vec2 (.proj 3) (.proj 1))
    let cand4 : PV1Func false (k + 4) := .comp addFunc (vec2 (.proj 2) s4)
    let inRange : PV1Func false (k + 4) := .comp .leB (vec2 cand4 (.proj 0))
    let pred4 : PV1Func false (k + 4) :=
      .comp pred (Fin.cases (.proj 0) (fun j => .proj j.succ.succ.succ.succ))
    let qOracle : OraclePV1Func (k + 3) := .npOracle (.proj 2) (andBoolFn inRange pred4)
    let s3 : OraclePV1Func (k + 3) := .comp (.ofPV1 halvePowFunc) (vec2 (.proj 2) (.proj 0))
    let cand3 : OraclePV1Func (k + 3) := .comp (.ofPV1 addFunc) (vec2 (.proj 1) s3)
    let step : OraclePV1Func (k + 3) := iteOPV1 qOracle cand3 (.proj 1)
    let topPow : OraclePV1Func (k + 1) :=
      .comp (.ofPV1 halvePowFunc) (vec2 (.proj 0) (oneOPV1 (k + 1)))
    have hs3_q : ∀ c p, oracleQueriesOPV1 s3 (consEnv c (consEnv p (consEnv B xs))) = 0 :=
      fun c p => by
        dsimp only [s3]; rw [oracleQueriesOPV1, oracleQueriesOPV1_ofPV1, Nat.zero_add,
          sumFinNat_vec2 (fun t => oracleQueriesOPV1 t (consEnv c (consEnv p (consEnv B xs))))]; rfl
    have hcand3_q : ∀ c p, oracleQueriesOPV1 cand3 (consEnv c (consEnv p (consEnv B xs))) = 0 :=
      fun c p => by
        dsimp only [cand3]; rw [oracleQueriesOPV1, oracleQueriesOPV1_ofPV1, Nat.zero_add,
          sumFinNat_vec2 (fun t => oracleQueriesOPV1 t (consEnv c (consEnv p (consEnv B xs)))), hs3_q]; rfl
    have hstepQ : ∀ c p, oracleQueriesOPV1 step (consEnv c (consEnv p (consEnv B xs))) = 1 :=
      fun c p => by dsimp only [step]; rw [oracleQueriesOPV1_iteOPV1, hcand3_q]; rfl
    have htopQ : oracleQueriesOPV1 topPow (consEnv B xs) = 0 := by
      dsimp only [topPow]
      rw [oracleQueriesOPV1, oracleQueriesOPV1_ofPV1, Nat.zero_add,
        sumFinNat_vec2 (fun t => oracleQueriesOPV1 t (consEnv B xs)), oneOPV1, oracleQueriesOPV1_ofPV1]
      rfl
    have htop0 : sumFinNat (fun j : Fin (k + 2) =>
        oracleQueriesOPV1 (Fin.cases topPow (fun i => .proj i) j) (consEnv B xs)) = 0 := by
      rw [sumFinNat]
      have h0 : oracleQueriesOPV1 (Fin.cases topPow (fun i => .proj i) 0) (consEnv B xs) = 0 := htopQ
      have htl : sumFinNat (fun i : Fin (k + 1) =>
          oracleQueriesOPV1 (Fin.cases topPow (fun j => .proj j) i.succ) (consEnv B xs)) = 0 :=
        sumFinNat_eq_zero _ (fun _ => rfl)
      rw [h0, htl]
    let stepV : Nat → Nat → Nat := fun c p => evalOPV1 step (consEnv c (consEnv p (consEnv B xs)))
    have hlrn : oracleQueriesLRN (oracleQueriesOPV1 (.zero (k + 1)) (consEnv B xs))
        (fun c p => oracleQueriesOPV1 step (consEnv c (consEnv p (consEnv B xs))))
        (fun c p => oracleQueriesOPV1 step (consEnv c (consEnv p (consEnv B xs))))
        (fun c => oracleQueriesOPV1 (.proj 1) (consEnv c (consEnv B xs)))
        stepV stepV (evalOPV1 (.zero (k + 1)) (consEnv B xs))
        (fun c => evalOPV1 (.proj 1) (consEnv c (consEnv B xs))) (halvePow B 1) = bitLen (halvePow B 1) := by
      rw [show (fun c p => oracleQueriesOPV1 step (consEnv c (consEnv p (consEnv B xs)))) =
          (fun _ _ => 1) from funext fun c => funext fun p => hstepQ c p,
        show (fun c => oracleQueriesOPV1 (.proj 1) (consEnv c (consEnv B xs))) = (fun _ => 0) from rfl,
        oracleQueriesLRN_const_step]
      simp [oracleQueriesOPV1]
    have htopV : evalOPV1 topPow (consEnv B xs) = halvePow B 1 := by
      simp [topPow, oneOPV1, evalOPV1, evalOPV1_ofPV1, evalPV1Pure_halvePowFunc,
        evalPV1Pure_onePV1, vec2, halvePow]
    have hmain : oracleQueriesOPV1 (.comp (.lrn (.zero (k + 1)) step step (.proj 1))
        (Fin.cases topPow (fun i => .proj i))) (consEnv B xs) = bitLen (halvePow B 1) := by
      rw [oracleQueriesOPV1, show (fun j : Fin (k + 2) =>
          evalOPV1 (Fin.cases topPow (fun i => .proj i) j) (consEnv B xs)) =
          consEnv (halvePow B 1) (consEnv B xs) from funext fun j => by
        cases j using Fin.cases with | zero => exact htopV | succ _ => rfl]
      rw [oracleQueriesOPV1, tailEnv_consEnv, consEnv_zero, hlrn, htop0, Nat.add_zero]
    have hite : oracleQueriesOPV1 (binSearchNPMaxVar pred) (consEnv B xs) = bitLen (halvePow B 1) := by
      dsimp only [binSearchNPMaxVar]; rw [oracleQueriesOPV1_iteOPV1, hmain]; simp [oracleQueriesOPV1]
    rw [hite]; simp only [halvePow, bitLen_one, bitLen_two_pow]; omega
  have hmax : ∀ (g : OraclePV1Func k),
      oracleQueriesOPV1 (binSearchNPMax g pred) xs ≤
        oracleQueriesOPV1 g xs + bitLen (evalOPV1 g xs) + 1 := fun g => by
    simp only [binSearchNPMax, oracleQueriesOPV1]
    have hsum : sumFinNat (fun j : Fin (k + 1) =>
        oracleQueriesOPV1 (Fin.cases g (fun i => .proj i) j) xs) = oracleQueriesOPV1 g xs := by
      rw [sumFinNat]
      have htl : sumFinNat (fun i : Fin k =>
          oracleQueriesOPV1 (Fin.cases g (fun j => .proj j) i.succ) xs) = 0 :=
        sumFinNat_eq_zero _ (fun _ => rfl)
      rw [htl, Nat.add_zero]; rfl
    rw [show (fun j : Fin (k + 1) => evalOPV1 (Fin.cases g (fun i => .proj i) j) xs) =
        consEnv (evalOPV1 g xs) xs from funext fun j => by cases j using Fin.cases <;> rfl, hsum]
    exact Nat.le_trans (Nat.add_le_add_right (hvar (evalOPV1 g xs)) _) (by omega)
  refine ⟨hmax bd, ?_⟩
  have hlog := hmax (.comp (.ofPV1 bitLenFunc) (fun _ => bd))
  have hq : oracleQueriesOPV1 (.comp (.ofPV1 bitLenFunc) (fun _ => bd)) xs =
      oracleQueriesOPV1 bd xs := by
    rw [oracleQueriesOPV1, oracleQueriesOPV1_ofPV1, Nat.zero_add, sumFinNat, sumFinNat]; omega
  rwa [hq, show evalOPV1 (.comp (.ofPV1 bitLenFunc) (fun _ => bd)) xs =
    bitLen (evalOPV1 bd xs) from by simp [evalOPV1, evalOPV1_ofPV1, evalPV1Pure_bitLenFunc]] at hlog

/-! ### Section 1C: `Σ₂ᵇ` Witnessing Predicate `witnessBool2` and Witness Trimming -/

/-- Decidable `Π₁ᵇ` evaluator via `dualNeg` and `evalSigma1bBool`. -/
def evalPi1bBool {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx) : Bool :=
  !(evalSigma1bBool ρ (dualNeg φ))

/-- Uniform Boolean evaluator for formulas in `Σ₁ᵇ ∪ Π₁ᵇ`. -/
def evalSigma1bOrPi1bBool {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx) : Bool :=
  if IsSigma1b φ then evalSigma1bBool ρ φ
  else if IsPi1b φ then evalPi1bBool ρ φ
  else false

private theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (h.mpr rfl) Bool.false_ne_true
  · exact absurd (h.mp rfl) Bool.false_ne_true
  · rfl

private theorem consEnv_liftRen_eq {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (y : Nat) (ρ : Fin ctx₂ → Nat) :
    (fun i => consEnv y ρ (liftRen r i)) = consEnv y (fun i => ρ (r i)) := by
  funext i; cases i using Fin.cases <;> rfl

private theorem evalSigma1bBool_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (ρ : Fin ctx₂ → Nat) {φ : BussForm ctx₁} (h1 : IsSigma1b φ = true) :
    evalSigma1bBool ρ (φ.rename r) = evalSigma1bBool (fun i => ρ (r i)) φ :=
  bool_eq_of_iff (by
    rw [evalSigma1bBool_iff_sat ρ (by simp [h1]), evalSigma1bBool_iff_sat _ h1]
    exact sat_rename r ρ φ)

private theorem evalSigma1bBool_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (ρ : Fin ctx₂ → Nat) {φ : BussForm ctx₁} (h1 : IsSigma1b φ = true) :
    evalSigma1bBool ρ (φ.subst σ) = evalSigma1bBool (fun i => evalTermPure ρ (σ i)) φ :=
  bool_eq_of_iff (by
    rw [evalSigma1bBool_iff_sat ρ (by simp [h1]), evalSigma1bBool_iff_sat _ h1]
    exact sat_subst σ ρ φ)

private theorem evalPi1bBool_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (ρ : Fin ctx₂ → Nat) {φ : BussForm ctx₁} (hp : IsPi1b φ = true) :
    evalPi1bBool ρ (φ.rename r) = evalPi1bBool (fun i => ρ (r i)) φ := by
  simp only [evalPi1bBool, ← dualNeg_rename]
  rw [evalSigma1bBool_rename r ρ (isSigma1b_dualNeg φ hp)]

private theorem evalPi1bBool_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (ρ : Fin ctx₂ → Nat) {φ : BussForm ctx₁} (hp : IsPi1b φ = true) :
    evalPi1bBool ρ (φ.subst σ) = evalPi1bBool (fun i => evalTermPure ρ (σ i)) φ := by
  simp only [evalPi1bBool, ← dualNeg_subst]
  rw [evalSigma1bBool_subst σ ρ (isSigma1b_dualNeg φ hp)]

private theorem evalSigma1bOrPi1bBool_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (ρ : Fin ctx₂ → Nat) (φ : BussForm ctx₁) :
    evalSigma1bOrPi1bBool ρ (φ.rename r) = evalSigma1bOrPi1bBool (fun i => ρ (r i)) φ := by
  simp only [evalSigma1bOrPi1bBool, isSigma1b_rename, isPi1b_rename]
  split_ifs with h1 h2
  · exact evalSigma1bBool_rename r ρ h1
  · exact evalPi1bBool_rename r ρ h2
  · rfl

private theorem evalSigma1bOrPi1bBool_subst {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (ρ : Fin ctx₂ → Nat) (φ : BussForm ctx₁) :
    evalSigma1bOrPi1bBool ρ (φ.subst σ) =
      evalSigma1bOrPi1bBool (fun i => evalTermPure ρ (σ i)) φ := by
  simp only [evalSigma1bOrPi1bBool, isSigma1b_subst, isPi1b_subst]
  split_ifs with h1 h2
  · exact evalSigma1bBool_subst σ ρ h1
  · exact evalPi1bBool_subst σ ρ h2
  · rfl

/-- Exact equivalence `evalSigma1bOrPi1bBool ρ φ = true ↔ Sat ρ φ` for every `φ ∈ Σ₁ᵇ ∪ Π₁ᵇ`. -/
theorem evalSigma1bOrPi1bBool_iff_sat {ctx : Nat} (ρ : Fin ctx → Nat) {φ : BussForm ctx}
    (h : IsSigma1bOrPi1b φ = true) : evalSigma1bOrPi1bBool ρ φ = true ↔ Sat ρ φ := by
  simp only [evalSigma1bOrPi1bBool]
  split_ifs with h1 h2
  · exact evalSigma1bBool_iff_sat ρ h1
  · exact (sat_pi1b_iff_evalBool ρ h2).symm
  · rcases Bool.or_eq_true_iff.mp h with hs | hp
    · exact False.elim (h1 hs)
    · exact False.elim (h2 hp)

/-- Witnessing predicate `witnessBool2 ρ w φ` for `Σ₂ᵇ` formulas (`IsSigma2b φ = true`): agrees
with `witnessBool` on `Σ₁ᵇ` formulas and checks bounded universal `Π₁ᵇ` subformulas via
`evalPi1bBool`. -/
def witnessBool2 : ∀ {ctx : Nat}, (Fin ctx → Nat) → Nat → BussForm ctx → Bool
  | _, _, _, .bot => false
  | _, _, _, .top => true
  | _, ρ, _, .eq t₁ t₂ => decide (evalTermPure ρ t₁ = evalTermPure ρ t₂)
  | _, ρ, _, .le t₁ t₂ => decide (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂)
  | _, ρ, _, .neg φ =>
      if IsSigma1bOrPi1b φ then !(evalSigma1bOrPi1bBool ρ φ) else false
  | _, ρ, w, .conj φ ψ => witnessBool2 ρ (fstNat w) φ && witnessBool2 ρ (sndNat w) ψ
  | _, ρ, w, .disj φ ψ => witnessBool2 ρ (fstNat w) φ || witnessBool2 ρ (sndNat w) ψ
  | _, ρ, w, .impl φ ψ =>
      if IsSigma1bOrPi1b φ then !(evalSigma1bOrPi1bBool ρ φ) || witnessBool2 ρ w ψ else false
  | _, ρ, w, .exB t φ =>
      decide (fstNat w ≤ evalTermPure ρ t) && witnessBool2 (consEnv (fstNat w) ρ) (sndNat w) φ
  | _, ρ, _, .allB t φ =>
      if IsPi1b φ then evalPi1bBool ρ (.allB t φ) else false
  | _, ρ, w, .exSharp t φ =>
      decide (fstNat w ≤ bitLen (evalTermPure ρ t)) &&
        witnessBool2 (consEnv (fstNat w) ρ) (sndNat w) φ
  | _, ρ, w, .allSharp t φ =>
      (List.range (bitLen (evalTermPure ρ t) + 1)).all
        (fun y => witnessBool2 (consEnv y ρ) (seqGetNat w y) φ)

/-- For every `Σ₁ᵇ` formula `φ`, `witnessBool2` coincides with `witnessBool`. -/
theorem witnessBool2_eq_witnessBool_of_isSigma1b :
    ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (w : Nat) {φ : BussForm ctx},
      IsSigma1b φ = true → witnessBool2 ρ w φ = witnessBool ρ w φ
  | _, _, _, .bot, _ | _, _, _, .top, _ | _, _, _, .eq _ _, _ | _, _, _, .le _ _, _ => rfl
  | _, ρ, _, .neg φ, h1 => by
      have h0 : IsSigma0b φ = true := h1
      have hs : IsSigma1b φ = true := isSigma1b_of_isSigma0b h0
      have hsp : IsSigma1bOrPi1b φ = true := isSigma1bOrPi1b_of_isSigma1b hs
      simp only [witnessBool2, hsp, ↓reduceIte, evalSigma1bOrPi1bBool, hs, witnessBool]
      congr 1
      exact bool_eq_of_iff (by rw [evalSigma1bBool_iff_sat ρ hs, evalSigma0b_iff_sat ρ h0])
  | _, ρ, w, .conj φ ψ, h1 => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [witnessBool2, witnessBool,
        witnessBool2_eq_witnessBool_of_isSigma1b ρ (fstNat w) h1.1,
        witnessBool2_eq_witnessBool_of_isSigma1b ρ (sndNat w) h1.2]
  | _, ρ, w, .disj φ ψ, h1 => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [witnessBool2, witnessBool,
        witnessBool2_eq_witnessBool_of_isSigma1b ρ (fstNat w) h1.1,
        witnessBool2_eq_witnessBool_of_isSigma1b ρ (sndNat w) h1.2]
  | _, ρ, w, .impl φ ψ, h1 => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      have h0 : IsSigma0b φ = true := h1.1
      have hs : IsSigma1b φ = true := isSigma1b_of_isSigma0b h0
      have hsp : IsSigma1bOrPi1b φ = true := isSigma1bOrPi1b_of_isSigma1b hs
      simp only [witnessBool2, hsp, ↓reduceIte, evalSigma1bOrPi1bBool, hs, witnessBool,
        witnessBool2_eq_witnessBool_of_isSigma1b ρ w h1.2]
      congr 2
      exact bool_eq_of_iff (by rw [evalSigma1bBool_iff_sat ρ hs, evalSigma0b_iff_sat ρ h0])
  | _, ρ, w, .exB t φ, h1 => by
      simp only [witnessBool2, witnessBool,
        witnessBool2_eq_witnessBool_of_isSigma1b (consEnv (fstNat w) ρ) (sndNat w) h1]
  | _, ρ, w, .exSharp t φ, h1 => by
      simp only [witnessBool2, witnessBool,
        witnessBool2_eq_witnessBool_of_isSigma1b (consEnv (fstNat w) ρ) (sndNat w) h1]
  | _, ρ, w, .allSharp t φ, h1 => by
      simp only [witnessBool2, witnessBool]
      congr 1; funext y
      exact witnessBool2_eq_witnessBool_of_isSigma1b (consEnv y ρ) (seqGetNat w y) h1
  | _, _, _, .allB _ _, h1 => by cases h1

/-- Soundness of `witnessBool2`: for every `Σ₂ᵇ` formula `φ`, `witnessBool2 ρ w φ = true` implies
`Sat ρ φ` in the standard model. -/
theorem witnessBool2_implies_sat {ctx : Nat} (ρ : Fin ctx → Nat) (w : Nat) {φ : BussForm ctx} :
    IsSigma2b φ = true → witnessBool2 ρ w φ = true → Sat ρ φ := by
  induction φ generalizing w with
  | bot => intro _ hw; cases hw
  | top => intro _ _; trivial
  | eq _ _ => intro _ hw; dsimp only [Sat]; exact of_decide_eq_true hw
  | le _ _ => intro _ hw; dsimp only [Sat]; exact of_decide_eq_true hw
  | neg φ _ =>
      intro h2 hw
      have hsp : IsSigma1bOrPi1b φ = true := h2
      simp only [witnessBool2, hsp, ↓reduceIte, Bool.not_eq_true'] at hw
      intro hsat
      have ht := (evalSigma1bOrPi1bBool_iff_sat ρ hsp).mpr hsat
      rw [hw] at ht; cases ht
  | conj φ ψ ih1 ih2 =>
      intro h2 hw
      simp only [IsSigma2b, Bool.and_eq_true] at h2
      simp only [witnessBool2, Bool.and_eq_true] at hw
      exact ⟨ih1 ρ (fstNat w) h2.1 hw.1, ih2 ρ (sndNat w) h2.2 hw.2⟩
  | disj φ ψ ih1 ih2 =>
      intro h2 hw
      simp only [IsSigma2b, Bool.and_eq_true] at h2
      simp only [witnessBool2, Bool.or_eq_true] at hw
      rcases hw with h | h
      · exact Or.inl (ih1 ρ (fstNat w) h2.1 h)
      · exact Or.inr (ih2 ρ (sndNat w) h2.2 h)
  | impl φ ψ _ ih2 =>
      intro h2 hw
      simp only [IsSigma2b, Bool.and_eq_true] at h2
      have hsp : IsSigma1bOrPi1b φ = true := h2.1
      simp only [witnessBool2, hsp, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hw
      intro hsat
      rcases hw with hf | ht
      · have htrue := (evalSigma1bOrPi1bBool_iff_sat ρ hsp).mpr hsat
        rw [hf] at htrue; cases htrue
      · exact ih2 ρ w h2.2 ht
  | exB t φ ih =>
      intro h2 hw
      simp only [witnessBool2, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact ⟨fstNat w, hw.1, ih (consEnv (fstNat w) ρ) (sndNat w) h2 hw.2⟩
  | allB t φ _ =>
      intro h2 hw
      have hp : IsPi1b φ = true := h2
      simp only [witnessBool2, hp, ↓reduceIte] at hw
      exact (sat_pi1b_iff_evalBool ρ hp).mpr hw
  | exSharp t φ ih =>
      intro h2 hw
      simp only [witnessBool2, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact ⟨fstNat w, hw.1, ih (consEnv (fstNat w) ρ) (sndNat w) h2 hw.2⟩
  | allSharp t φ ih =>
      intro h2 hw
      simp only [witnessBool2, List.all_eq_true, List.mem_range] at hw
      intro y hy
      exact ih (consEnv y ρ) (seqGetNat w y) h2 (hw y (by omega))

/-- Unconditional variable-renaming invariance of `witnessBool2`. -/
theorem witnessBool2_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat)
    (w : Nat) (φ : BussForm ctx₁),
    witnessBool2 ρ w (φ.rename r) = witnessBool2 (fun i => ρ (r i)) w φ
  | _, _, _, _, _, .bot | _, _, _, _, _, .top => rfl
  | _, _, r, ρ, _, .eq t₁ t₂ => by
      simp only [BussForm.rename, witnessBool2, evalTermPure, evalTerm_rename]; rfl
  | _, _, r, ρ, _, .le t₁ t₂ => by
      simp only [BussForm.rename, witnessBool2, evalTermPure, evalTerm_rename]; rfl
  | _, _, r, ρ, _, .neg φ => by
      simp only [BussForm.rename, witnessBool2, IsSigma1bOrPi1b, isSigma1b_rename, isPi1b_rename]
      rw [evalSigma1bOrPi1bBool_rename]; rfl
  | _, _, r, ρ, w, .conj φ ψ =>
      congrArg₂ Bool.and (witnessBool2_rename r ρ (fstNat w) φ)
        (witnessBool2_rename r ρ (sndNat w) ψ)
  | _, _, r, ρ, w, .disj φ ψ =>
      congrArg₂ Bool.or (witnessBool2_rename r ρ (fstNat w) φ)
        (witnessBool2_rename r ρ (sndNat w) ψ)
  | _, _, r, ρ, w, .impl φ ψ => by
      simp only [BussForm.rename, witnessBool2, IsSigma1bOrPi1b, isSigma1b_rename, isPi1b_rename]
      rw [evalSigma1bOrPi1bBool_rename, witnessBool2_rename]; rfl
  | _, _, r, ρ, w, .exB t φ => by
      simp only [BussForm.rename, witnessBool2, evalTermPure, evalTerm_rename]
      rw [witnessBool2_rename, consEnv_liftRen_eq]; rfl
  | _, _, r, ρ, _, .allB t φ => by
      simp only [BussForm.rename, witnessBool2, isPi1b_rename]
      split_ifs with hp
      · exact evalPi1bBool_rename r ρ (φ := .allB t φ) hp
      · rfl
  | _, _, r, ρ, w, .exSharp t φ => by
      simp only [BussForm.rename, witnessBool2, evalTermPure, evalTerm_rename]
      rw [witnessBool2_rename, consEnv_liftRen_eq]; rfl
  | _, _, r, ρ, w, .allSharp t φ => by
      simp only [BussForm.rename, witnessBool2, evalTermPure, evalTerm_rename]
      congr 1; funext y
      rw [witnessBool2_rename, consEnv_liftRen_eq]

private theorem consEnv_liftSubst_eq {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (y : Nat) (ρ : Fin ctx₂ → Nat) :
    (fun i => evalTermPure (consEnv y ρ) (liftSubst σ i)) =
      consEnv y (fun i => evalTermPure ρ (σ i)) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => exact evalTerm_rename defaultOracleFamily Fin.succ (consEnv y ρ) (σ j)

/-- Unconditional term-substitution invariance of `witnessBool2`. -/
theorem witnessBool2_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (ρ : Fin ctx₂ → Nat) (w : Nat) (φ : BussForm ctx₁),
    witnessBool2 ρ w (φ.subst σ) = witnessBool2 (fun i => evalTermPure ρ (σ i)) w φ
  | _, _, _, _, _, .bot | _, _, _, _, _, .top => rfl
  | _, _, σ, ρ, _, .eq t₁ t₂ => by
      simp only [BussForm.subst, witnessBool2, evalTermPure, evalTerm_subst]; rfl
  | _, _, σ, ρ, _, .le t₁ t₂ => by
      simp only [BussForm.subst, witnessBool2, evalTermPure, evalTerm_subst]; rfl
  | _, _, σ, ρ, _, .neg φ => by
      simp only [BussForm.subst, witnessBool2, IsSigma1bOrPi1b, isSigma1b_subst, isPi1b_subst]
      rw [evalSigma1bOrPi1bBool_subst]; rfl
  | _, _, σ, ρ, w, .conj φ ψ =>
      congrArg₂ Bool.and (witnessBool2_subst σ ρ (fstNat w) φ)
        (witnessBool2_subst σ ρ (sndNat w) ψ)
  | _, _, σ, ρ, w, .disj φ ψ =>
      congrArg₂ Bool.or (witnessBool2_subst σ ρ (fstNat w) φ)
        (witnessBool2_subst σ ρ (sndNat w) ψ)
  | _, _, σ, ρ, w, .impl φ ψ => by
      simp only [BussForm.subst, witnessBool2, IsSigma1bOrPi1b, isSigma1b_subst, isPi1b_subst]
      rw [evalSigma1bOrPi1bBool_subst, witnessBool2_subst]; rfl
  | _, _, σ, ρ, w, .exB t φ => by
      simp only [BussForm.subst, witnessBool2, evalTermPure, evalTerm_subst]
      rw [witnessBool2_subst, consEnv_liftSubst_eq]; rfl
  | _, _, σ, ρ, _, .allB t φ => by
      simp only [BussForm.subst, witnessBool2, isPi1b_subst]
      split_ifs with hp
      · exact evalPi1bBool_subst σ ρ (φ := .allB t φ) hp
      · rfl
  | _, _, σ, ρ, w, .exSharp t φ => by
      simp only [BussForm.subst, witnessBool2, evalTermPure, evalTerm_subst]
      rw [witnessBool2_subst, consEnv_liftSubst_eq]; rfl
  | _, _, σ, ρ, w, .allSharp t φ => by
      simp only [BussForm.subst, witnessBool2, evalTermPure, evalTerm_subst]
      congr 1; funext y
      rw [witnessBool2_subst, consEnv_liftSubst_eq]; rfl

/-- Conjunctive `Σ₂ᵇ` context witnessing predicate `witnessAll2 ρ w Γ`. -/
def witnessAll2 {ctx : Nat} (ρ : Fin ctx → Nat) : Nat → List (BussForm ctx) → Bool
  | _, [] => true
  | w, φ :: Γ => witnessBool2 ρ (fstNat w) φ && witnessAll2 ρ (sndNat w) Γ

/-- Disjunctive `Σ₂ᵇ` succedent witnessing predicate `witnessAny2 ρ w Δ`. -/
def witnessAny2 {ctx : Nat} (ρ : Fin ctx → Nat) : Nat → List (BussForm ctx) → Bool
  | _, [] => false
  | w, φ :: Δ => witnessBool2 ρ (fstNat w) φ || witnessAny2 ρ (sndNat w) Δ

/-- `witnessAll2` commutes with formula renaming. -/
theorem witnessAll2_map_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat)
    (w : Nat) (Γ : List (BussForm ctx₁)) :
    witnessAll2 ρ w (Γ.map (·.rename r)) = witnessAll2 (fun i => ρ (r i)) w Γ := by
  induction Γ generalizing w with
  | nil => rfl
  | cons φ Γ ih => simp only [List.map_cons, witnessAll2, witnessBool2_rename, ih]

/-- `witnessAny2` commutes with formula renaming. -/
theorem witnessAny2_map_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat)
    (w : Nat) (Δ : List (BussForm ctx₁)) :
    witnessAny2 ρ w (Δ.map (·.rename r)) = witnessAny2 (fun i => ρ (r i)) w Δ := by
  induction Δ generalizing w with
  | nil => rfl
  | cons φ Δ ih => simp only [List.map_cons, witnessAny2, witnessBool2_rename, ih]


/-! ### Section 1D: `S²₂` `Σ₂ᵇ`-Witnessing into `FP^{NP}` (`s22_sigma2b_witnessing_opv1`) -/

/-- Evaluating `.proj i` recovers `xs i`. -/
@[simp] theorem evalOPV1_proj {k : Nat} (i : Fin k) (xs : Fin k → Nat) :
    evalOPV1 (.proj i) xs = xs i := rfl

/-- Context-shifting combinator `shiftOPV1 f` ignoring the newly prepended head variable. -/
def shiftOPV1 {k : Nat} (f : OraclePV1Func k) : OraclePV1Func (k + 1) :=
  .comp f (fun i => .proj i.succ)

/-- Evaluating `shiftOPV1 f` at `consEnv w ρ` equals `evalOPV1 f ρ`. -/
@[simp] theorem evalOPV1_shiftOPV1 {k : Nat} (f : OraclePV1Func k) (w : Nat) (ρ : Fin k → Nat) :
    evalOPV1 (shiftOPV1 f) (consEnv w ρ) = evalOPV1 f ρ := rfl

/-- Bounded `NP` oracle query deciding any `Σ₁ᵇ` formula `φ` inside `OraclePV1Func`. -/
def sigma1bOracleFunc {ctx : Nat} (φ : BussForm ctx) : OraclePV1Func ctx :=
  .npOracle (.ofPV1 (polyBoundFunc ctx (witBoundPoly φ))) (witnessCheckFunc φ)

/-- Negated bounded `NP` oracle query deciding any `Π₁ᵇ` formula `φ` inside `OraclePV1Func`. -/
def pi1bOracleFunc {ctx : Nat} (φ : BussForm ctx) : OraclePV1Func ctx :=
  notBoolOPV1 (sigma1bOracleFunc (dualNeg φ))

/-- Uniform `NP`-oracle query deciding any `φ ∈ Σ₁ᵇ ∪ Π₁ᵇ` inside `OraclePV1Func`. -/
def sigma1bOrPi1bOracleFunc {ctx : Nat} (φ : BussForm ctx) : OraclePV1Func ctx :=
  if IsSigma1b φ then sigma1bOracleFunc φ
  else if IsPi1b φ then pi1bOracleFunc φ
  else .zero ctx

/-- Correctness of `sigma1bOracleFunc` for every `Σ₁ᵇ` formula `φ`. -/
theorem evalOPV1_sigma1bOracleFunc {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat)
    (h1 : IsSigma1b φ = true) :
    evalOPV1 (sigma1bOracleFunc φ) ρ = if evalSigma1bBool ρ φ then 1 else 0 := by
  simp only [sigma1bOracleFunc, evalOPV1, evalOPV1_ofPV1]
  have hiff : npExists (evalPV1Pure (polyBoundFunc ctx (witBoundPoly φ)) ρ)
      (witnessCheckFunc φ) ρ = true ↔ evalSigma1bBool ρ φ = true := by
    rw [npExists_iff, evalSigma1bBool_iff_sat ρ h1]
    constructor
    · rintro ⟨w, _, hw⟩
      rw [evalPV1Pure_witnessCheckFunc φ h1 ρ w] at hw
      cases hb : witnessBool ρ w φ with
      | false => rw [hb] at hw; exact False.elim (hw rfl)
      | true => exact witnessBool_implies_sat ρ w h1 hb
    · intro hsat
      obtain ⟨w, hwlt, hw⟩ := sat_implies_bounded_witnessBool φ ρ h1 hsat
      refine ⟨w, Nat.le_trans (Nat.le_of_lt hwlt)
        (two_pow_le_evalPV1_polyBoundFunc defaultOracleFamily ctx (witBoundPoly φ) ρ), ?_⟩
      rw [evalPV1Pure_witnessCheckFunc φ h1 ρ w, hw]
      exact Nat.one_ne_zero
  cases hnp : npExists (evalPV1Pure (polyBoundFunc ctx (witBoundPoly φ)) ρ)
      (witnessCheckFunc φ) ρ with
  | true => simp [hiff.mp hnp]
  | false =>
      have hf : evalSigma1bBool ρ φ = false := by
        cases hv : evalSigma1bBool ρ φ with
        | false => rfl
        | true => rw [hiff.mpr hv] at hnp; cases hnp
      simp [hf]

/-- Correctness of `pi1bOracleFunc` for every `Π₁ᵇ` formula `φ`. -/
theorem evalOPV1_pi1bOracleFunc {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat)
    (hp : IsPi1b φ = true) :
    evalOPV1 (pi1bOracleFunc φ) ρ = if evalPi1bBool ρ φ then 1 else 0 := by
  simp only [pi1bOracleFunc, evalPi1bBool]
  exact evalOPV1_notBoolOPV1 _ ρ _
    (evalOPV1_sigma1bOracleFunc (dualNeg φ) ρ (isSigma1b_dualNeg φ hp))

/-- Correctness of `sigma1bOrPi1bOracleFunc` for every `φ ∈ Σ₁ᵇ ∪ Π₁ᵇ`. -/
theorem evalOPV1_sigma1bOrPi1bOracleFunc {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat)
    (h : IsSigma1bOrPi1b φ = true) :
    evalOPV1 (sigma1bOrPi1bOracleFunc φ) ρ = if evalSigma1bOrPi1bBool ρ φ then 1 else 0 := by
  dsimp only [sigma1bOrPi1bOracleFunc, evalSigma1bOrPi1bBool]
  by_cases h1 : IsSigma1b φ = true
  · simp only [h1, ↓reduceIte]
    exact evalOPV1_sigma1bOracleFunc φ ρ h1
  · by_cases h2 : IsPi1b φ = true
    · simp only [h1, h2, ↓reduceIte]
      exact evalOPV1_pi1bOracleFunc φ ρ h2
    · rcases Bool.or_eq_true_iff.mp h with hs | hp
      · exact False.elim (h1 hs)
      · exact False.elim (h2 hp)

/-- Bounded `allSharp` check helper over `y = 0, ..., bitLen c` in `OraclePV1Func`. -/
private def allSharpCheckOPV1 {ctx : Nat} (t : PV1Term false ctx)
    (checkBody : OraclePV1Func (ctx + 2)) : OraclePV1Func (ctx + 1) :=
  let base : OraclePV1Func (ctx + 1) :=
    .comp checkBody (Fin.cases (.ofPV1 (.comp seqGetPV1Func (vec2 (.proj 0) (.zero (ctx + 1)))))
      (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
  let yFn : OraclePV1Func (ctx + 3) := .ofPV1 (.comp bitLenFunc (fun _ => .proj 0))
  let entFn : OraclePV1Func (ctx + 3) :=
    .ofPV1 (.comp seqGetPV1Func (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0))))
  let callBody : OraclePV1Func (ctx + 3) :=
    .comp checkBody (Fin.cases entFn (Fin.cases yFn (fun i => .proj i.succ.succ.succ)))
  let step : OraclePV1Func (ctx + 3) := andBoolOPV1 (.proj 1) callBody
  let loop : OraclePV1Func (ctx + 2) := .lrn base step step (oneOPV1 (ctx + 2))
  .comp loop (Fin.cases (.ofPV1 (.comp t.toFunc (fun i => .proj i.succ))) (fun i => .proj i))

private theorem evalOPV1_allSharpCheckOPV1 {ctx : Nat} (t : PV1Term false ctx)
    (checkBody : OraclePV1Func (ctx + 2)) (pred : (Fin ctx → Nat) → Nat → Nat → Bool)
    (hbody : ∀ y v (ρ : Fin ctx → Nat),
      evalOPV1 checkBody (consEnv v (consEnv y ρ)) = if pred ρ y v then 1 else 0)
    (w : Nat) (ρ : Fin ctx → Nat) :
    evalOPV1 (allSharpCheckOPV1 t checkBody) (consEnv w ρ) =
      if (List.range (bitLen (evalTermPure ρ t) + 1)).all
          (fun y => pred ρ y (seqGetNat w y)) then 1 else 0 := by
  let base : OraclePV1Func (ctx + 1) :=
    .comp checkBody (Fin.cases (.ofPV1 (.comp seqGetPV1Func (vec2 (.proj 0) (.zero (ctx + 1)))))
      (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
  let yFn : OraclePV1Func (ctx + 3) := .ofPV1 (.comp bitLenFunc (fun _ => .proj 0))
  let entFn : OraclePV1Func (ctx + 3) :=
    .ofPV1 (.comp seqGetPV1Func (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0))))
  let callBody : OraclePV1Func (ctx + 3) :=
    .comp checkBody (Fin.cases entFn (Fin.cases yFn (fun i => .proj i.succ.succ.succ)))
  let step : OraclePV1Func (ctx + 3) := andBoolOPV1 (.proj 1) callBody
  dsimp only [allSharpCheckOPV1]
  rw [evalOPV1_comp_cons]
  have ht : evalOPV1 (.ofPV1 (.comp t.toFunc (fun i => .proj i.succ))) (consEnv w ρ) =
      evalTermPure ρ t := by
    rw [evalOPV1_ofPV1]; change evalPV1Pure t.toFunc ρ = _; exact evalPV1Pure_termToFunc ρ t
  have htail : (fun i : Fin (ctx + 1) => evalOPV1 (.proj i) (consEnv w ρ)) = consEnv w ρ := rfl
  rw [ht, htail]
  have hloop : ∀ c : Nat,
      evalOPV1 (.lrn base step step (oneOPV1 (ctx + 2))) (consEnv c (consEnv w ρ)) =
        if (List.range (bitLen c + 1)).all (fun y => pred ρ y (seqGetNat w y)) then 1 else 0 := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
        cases c with
        | zero =>
            rw [evalOPV1, tailEnv_consEnv, consEnv_zero, evalLRN, bitLen_zero]
            have hbase : evalOPV1 base (consEnv w ρ) =
                if pred ρ 0 (seqGetNat w 0) then 1 else 0 := by
              dsimp only [base]; rw [evalOPV1_comp_cons_tail1, evalOPV1_ofPV1]
              simp only [evalPV1Pure_comp, evalPV1Pure_seqGetPV1Func, vec2_zero, vec2_one,
                evalPV1Pure_proj, evalPV1Pure_zero, consEnv_zero]
              exact hbody 0 (seqGetNat w 0) ρ
            rw [hbase]; simp [List.range_succ]
        | succ m =>
            have hih := ih ((m + 1) / 2) (by omega)
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            rw [evalOPV1, tailEnv_consEnv, consEnv_zero, evalLRN]; simp only [ite_self]
            have hprev_eq : evalLRN (evalOPV1 base (consEnv w ρ))
                (fun cur prev => evalOPV1 step (consEnv cur (consEnv prev (consEnv w ρ))))
                (fun cur prev => evalOPV1 step (consEnv cur (consEnv prev (consEnv w ρ))))
                (fun cur => evalOPV1 (oneOPV1 (ctx + 2)) (consEnv cur (consEnv w ρ)))
                ((m + 1) / 2) =
                if (List.range (bitLen ((m + 1) / 2) + 1)).all
                    (fun y => pred ρ y (seqGetNat w y)) then 1 else 0 := by
              rw [evalOPV1, tailEnv_consEnv, consEnv_zero] at hih; exact hih
            rw [hprev_eq]
            set bPrev := (List.range (bitLen ((m + 1) / 2) + 1)).all
              (fun y => pred ρ y (seqGetNat w y))
            have hcall : evalOPV1 callBody
                (consEnv (m + 1) (consEnv (if bPrev then 1 else 0) (consEnv w ρ))) =
                if pred ρ (bitLen (m + 1)) (seqGetNat w (bitLen (m + 1))) then 1 else 0 := by
              dsimp only [callBody, entFn, yFn]
              rw [evalOPV1_comp_cons_tail3, evalOPV1_ofPV1, evalOPV1_ofPV1]
              simp only [evalPV1Pure_comp, evalPV1Pure_seqGetPV1Func, evalPV1Pure_bitLenFunc,
                evalPV1Pure_proj, vec2_zero, vec2_one, consEnv_zero, consEnv_succ]
              exact hbody (bitLen (m + 1)) (seqGetNat w (bitLen (m + 1))) ρ
            have hstep : evalOPV1 step
                (consEnv (m + 1) (consEnv (if bPrev then 1 else 0) (consEnv w ρ))) =
                if bPrev && pred ρ (bitLen (m + 1)) (seqGetNat w (bitLen (m + 1))) then 1 else 0 :=
              evalOPV1_andBoolOPV1 _ _ _ bPrev (pred ρ (bitLen (m + 1)) (seqGetNat w (bitLen (m + 1))))
                rfl hcall
            have hbd1 : evalOPV1 (oneOPV1 (ctx + 2))
                (consEnv (m + 1) (consEnv w ρ)) = 1 := evalOPV1_oneOPV1 _ _
            rw [hstep, hbd1]
            have hlist : (List.range (bitLen (m + 1) + 1)).all
                (fun y => pred ρ y (seqGetNat w y)) =
                (bPrev && pred ρ (bitLen (m + 1)) (seqGetNat w (bitLen (m + 1)))) := by
              conv_lhs =>
                rw [hbit, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
              congr 1; rw [← hbit]
            rw [hlist]
            cases (bPrev && pred ρ (bitLen (m + 1)) (seqGetNat w (bitLen (m + 1)))) <;> rfl
  exact hloop (evalTermPure ρ t)

/-- `OraclePV1Func` checker `witnessCheckOPV1 φ` computing `if witnessBool2 ρ w φ then 1 else 0`
for every `Σ₂ᵇ` formula `φ`. -/
def witnessCheckOPV1 : ∀ {ctx : Nat}, BussForm ctx → OraclePV1Func (ctx + 1)
  | ctx, .bot => .zero (ctx + 1)
  | ctx, .top => oneOPV1 (ctx + 1)
  | _, .eq t₁ t₂ =>
      .ofPV1 (.comp .eqB (vec2 (.comp t₁.toFunc (fun i => .proj i.succ))
        (.comp t₂.toFunc (fun i => .proj i.succ))))
  | _, .le t₁ t₂ =>
      .ofPV1 (.comp .leB (vec2 (.comp t₁.toFunc (fun i => .proj i.succ))
        (.comp t₂.toFunc (fun i => .proj i.succ))))
  | _, .neg φ => notBoolOPV1 (shiftOPV1 (sigma1bOrPi1bOracleFunc φ))
  | _, .conj φ ψ =>
      andBoolOPV1
        (.comp (witnessCheckOPV1 φ) (Fin.cases (fstOPV1 (.proj 0)) (fun i => .proj i.succ)))
        (.comp (witnessCheckOPV1 ψ) (Fin.cases (sndOPV1 (.proj 0)) (fun i => .proj i.succ)))
  | _, .disj φ ψ =>
      orBoolOPV1
        (.comp (witnessCheckOPV1 φ) (Fin.cases (fstOPV1 (.proj 0)) (fun i => .proj i.succ)))
        (.comp (witnessCheckOPV1 ψ) (Fin.cases (sndOPV1 (.proj 0)) (fun i => .proj i.succ)))
  | _, .impl φ ψ =>
      orBoolOPV1 (notBoolOPV1 (shiftOPV1 (sigma1bOrPi1bOracleFunc φ))) (witnessCheckOPV1 ψ)
  | _, .exB t φ =>
      andBoolOPV1
        (.ofPV1 (.comp .leB (vec2 (fstFn (.proj 0)) (.comp t.toFunc (fun i => .proj i.succ)))))
        (.comp (witnessCheckOPV1 φ)
          (Fin.cases (sndOPV1 (.proj 0)) (Fin.cases (fstOPV1 (.proj 0)) (fun i => .proj i.succ))))
  | _, .allB t φ => shiftOPV1 (pi1bOracleFunc (.allB t φ))
  | _, .exSharp t φ =>
      andBoolOPV1
        (.ofPV1 (.comp .leB (vec2 (fstFn (.proj 0))
          (.comp bitLenFunc (fun _ => .comp t.toFunc (fun i => .proj i.succ))))))
        (.comp (witnessCheckOPV1 φ)
          (Fin.cases (sndOPV1 (.proj 0)) (Fin.cases (fstOPV1 (.proj 0)) (fun i => .proj i.succ))))
  | _, .allSharp t φ => allSharpCheckOPV1 t (witnessCheckOPV1 φ)

/-- Exact correctness of `witnessCheckOPV1` for every `Σ₂ᵇ` formula `φ`. -/
theorem evalOPV1_witnessCheckOPV1 : ∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat) (w : Nat),
    IsSigma2b φ = true →
    evalOPV1 (witnessCheckOPV1 φ) (consEnv w ρ) = if witnessBool2 ρ w φ then 1 else 0
  | _, .bot, _, _, _ => rfl
  | _, .top, ρ, w, _ => evalOPV1_oneOPV1 _ (consEnv w ρ)
  | _, .eq t₁ t₂, ρ, w, _ => by
      simp only [witnessCheckOPV1, witnessBool2, evalOPV1_ofPV1, evalPV1Pure_comp,
        evalPV1Pure_eqB, vec2_zero, vec2_one]
      change (if evalPV1Pure t₁.toFunc ρ = evalPV1Pure t₂.toFunc ρ then 1 else 0) = _
      simp only [evalPV1Pure_termToFunc]
      by_cases h : evalTermPure ρ t₁ = evalTermPure ρ t₂ <;> simp [h]
  | _, .le t₁ t₂, ρ, w, _ => by
      simp only [witnessCheckOPV1, witnessBool2, evalOPV1_ofPV1, evalPV1Pure_comp,
        evalPV1Pure_leB, vec2_zero, vec2_one]
      change (if evalPV1Pure t₁.toFunc ρ ≤ evalPV1Pure t₂.toFunc ρ then 1 else 0) = _
      simp only [evalPV1Pure_termToFunc]
      by_cases h : evalTermPure ρ t₁ ≤ evalTermPure ρ t₂ <;> simp [h]
  | _, .neg φ, ρ, w, h2 => by
      have hsp : IsSigma1bOrPi1b φ = true := h2
      simp only [witnessCheckOPV1, witnessBool2, hsp, ↓reduceIte]
      exact evalOPV1_notBoolOPV1 _ (consEnv w ρ) _
        (by rw [evalOPV1_shiftOPV1]; exact evalOPV1_sigma1bOrPi1bOracleFunc φ ρ hsp)
  | _, .conj φ ψ, ρ, w, h2 => by
      simp only [IsSigma2b, Bool.and_eq_true] at h2
      simp only [witnessCheckOPV1, witnessBool2]
      refine evalOPV1_andBoolOPV1 _ _ _ _ _ ?_ ?_
      · rw [evalOPV1_comp_cons_succ, evalOPV1_fstOPV1, evalOPV1_proj, consEnv_zero]
        exact evalOPV1_witnessCheckOPV1 φ ρ (fstNat w) h2.1
      · rw [evalOPV1_comp_cons_succ, evalOPV1_sndOPV1, evalOPV1_proj, consEnv_zero]
        exact evalOPV1_witnessCheckOPV1 ψ ρ (sndNat w) h2.2
  | _, .disj φ ψ, ρ, w, h2 => by
      simp only [IsSigma2b, Bool.and_eq_true] at h2
      simp only [witnessCheckOPV1, witnessBool2]
      refine evalOPV1_orBoolOPV1 _ _ _ _ _ ?_ ?_
      · rw [evalOPV1_comp_cons_succ, evalOPV1_fstOPV1, evalOPV1_proj, consEnv_zero]
        exact evalOPV1_witnessCheckOPV1 φ ρ (fstNat w) h2.1
      · rw [evalOPV1_comp_cons_succ, evalOPV1_sndOPV1, evalOPV1_proj, consEnv_zero]
        exact evalOPV1_witnessCheckOPV1 ψ ρ (sndNat w) h2.2
  | _, .impl φ ψ, ρ, w, h2 => by
      simp only [IsSigma2b, Bool.and_eq_true] at h2
      have hsp : IsSigma1bOrPi1b φ = true := h2.1
      simp only [witnessCheckOPV1, witnessBool2, hsp, ↓reduceIte]
      refine evalOPV1_orBoolOPV1 _ _ _ _ _ ?_ (evalOPV1_witnessCheckOPV1 ψ ρ w h2.2)
      exact evalOPV1_notBoolOPV1 _ _ _
        (by rw [evalOPV1_shiftOPV1]; exact evalOPV1_sigma1bOrPi1bOracleFunc φ ρ hsp)
  | _, .exB t φ, ρ, w, h2 => by
      simp only [witnessCheckOPV1, witnessBool2]
      refine evalOPV1_andBoolOPV1 _ _ _ _ _ ?_ ?_
      · simp only [evalOPV1_ofPV1, evalPV1Pure_comp, evalPV1Pure_leB, evalPV1Pure_fstFn,
          evalPV1Pure_proj, vec2_zero, vec2_one, consEnv_zero]
        change (if fstNat w ≤ evalPV1Pure t.toFunc ρ then 1 else 0) = _
        rw [evalPV1Pure_termToFunc]
        by_cases h : fstNat w ≤ evalTermPure ρ t <;> simp [h]
      · rw [evalOPV1_comp_cons_tail1, evalOPV1_sndOPV1, evalOPV1_fstOPV1, evalOPV1_proj, consEnv_zero]
        exact evalOPV1_witnessCheckOPV1 φ (consEnv (fstNat w) ρ) (sndNat w) h2
  | _, .allB t φ, ρ, w, h2 => by
      have hp : IsPi1b φ = true := h2
      simp only [witnessCheckOPV1, witnessBool2, hp, ↓reduceIte, evalOPV1_shiftOPV1]
      exact evalOPV1_pi1bOracleFunc (.allB t φ) ρ hp
  | _, .exSharp t φ, ρ, w, h2 => by
      simp only [witnessCheckOPV1, witnessBool2]
      refine evalOPV1_andBoolOPV1 _ _ _ _ _ ?_ ?_
      · simp only [evalOPV1_ofPV1, evalPV1Pure_comp, evalPV1Pure_leB, evalPV1Pure_fstFn,
          evalPV1Pure_bitLenFunc, evalPV1Pure_proj, vec2_zero, vec2_one, consEnv_zero]
        change (if fstNat w ≤ bitLen (evalPV1Pure t.toFunc ρ) then 1 else 0) = _
        rw [evalPV1Pure_termToFunc]
        by_cases h : fstNat w ≤ bitLen (evalTermPure ρ t) <;> simp [h]
      · rw [evalOPV1_comp_cons_tail1, evalOPV1_sndOPV1, evalOPV1_fstOPV1, evalOPV1_proj, consEnv_zero]
        exact evalOPV1_witnessCheckOPV1 φ (consEnv (fstNat w) ρ) (sndNat w) h2
  | _, .allSharp t φ, ρ, w, h2 => by
      simp only [witnessCheckOPV1, witnessBool2]
      exact evalOPV1_allSharpCheckOPV1 t (witnessCheckOPV1 φ)
        (fun ρ' y v => witnessBool2 (consEnv y ρ') v φ)
        (fun y v ρ' => evalOPV1_witnessCheckOPV1 φ (consEnv y ρ') v h2) w ρ

/-- `Σ₂ᵇ` witness bit-length polynomial bound `witBoundPoly2 φ`. -/
def witBoundPoly2 : ∀ {ctx : Nat}, BussForm ctx → PolyBound
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ | _, .neg _ | _, .allB _ _ => PolyBound.const 0
  | _, .conj φ ψ | _, .disj φ ψ =>
      ((witBoundPoly2 φ).max (witBoundPoly2 ψ)).add ((witBoundPoly2 φ).max (witBoundPoly2 ψ))
        |>.add (PolyBound.const 1)
  | _, .impl _ ψ => witBoundPoly2 ψ
  | _, .exB t φ | _, .exSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (witBoundPoly2 φ).comp envP
      let m := (lenPoly t.toFunc).max inner
      (m.add m).add (PolyBound.const 1)
  | ctx, .allSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (witBoundPoly2 φ).comp envP
      let wmPoly := lenPoly (polyBoundFunc (b := false) ctx inner)
      let hdr := ((wmPoly.max (lenPoly t.toFunc)).add (wmPoly.max (lenPoly t.toFunc))).add
        (PolyBound.const 1)
      let arr := ((lenPoly t.toFunc).add (PolyBound.const 1)).mul wmPoly
      let m := hdr.max arr
      (m.add m).add (PolyBound.const 1)

/-- Pure `PV₁` `Σ₂ᵇ` witness trimmer `trimWitnessFunc2 φ` keeping bit-length bounded by
`(witBoundPoly2 φ).eval (maxBitLen ρ)` while preserving `witnessBool2 ρ · φ`. -/
def trimWitnessFunc2 : ∀ {ctx : Nat}, BussForm ctx → PV1Func false (ctx + 1)
  | ctx, .bot | ctx, .top | ctx, .eq _ _ | ctx, .le _ _ | ctx, .neg _ | ctx, .allB _ _ =>
      .zero (ctx + 1)
  | _, .conj φ ψ | _, .disj φ ψ =>
      pairFn
        (.comp (trimWitnessFunc2 φ) (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (trimWitnessFunc2 ψ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))
  | _, .impl _ ψ => trimWitnessFunc2 ψ
  | _, .exB t φ =>
      let yFn := minFn (fstFn (.proj 0)) (.comp t.toFunc (fun i => .proj i.succ))
      let vFn := .comp (trimWitnessFunc2 φ)
        (Fin.cases (sndFn (.proj 0)) (Fin.cases yFn (fun i => .proj i.succ)))
      pairFn yFn vFn
  | _, .exSharp t φ =>
      let yFn := minFn (fstFn (.proj 0))
        (.comp bitLenFunc (fun _ => .comp t.toFunc (fun i => .proj i.succ)))
      let vFn := .comp (trimWitnessFunc2 φ)
        (Fin.cases (sndFn (.proj 0)) (Fin.cases yFn (fun i => .proj i.succ)))
      pairFn yFn vFn
  | ctx, .allSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (witBoundPoly2 φ).comp envP
      let widthMask : PV1Func false (ctx + 1) :=
        .comp (polyBoundFunc ctx inner) (fun i => .proj i.succ)
      let lenTerm : PV1Func false (ctx + 1) := .comp t.toFunc (fun i => .proj i.succ)
      let entryFn : PV1Func false (ctx + 2) :=
        .comp (trimWitnessFunc2 φ)
          (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 1) (.proj 0)))
            (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      buildSeqPV1Func lenTerm widthMask entryFn

private theorem trimPairEx_spec {ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (ih : ∀ (ρ' : Fin (ctx + 1) → Nat) (w' : Nat),
      bitLen (evalPV1Pure (trimWitnessFunc2 φ) (consEnv w' ρ')) ≤
        (witBoundPoly2 φ).eval (maxBitLen ρ') ∧
      (witnessBool2 ρ' w' φ = true →
        witnessBool2 ρ' (evalPV1Pure (trimWitnessFunc2 φ) (consEnv w' ρ')) φ = true))
    (bd : PV1Func false (ctx + 1)) (ρ : Fin ctx → Nat) (bnd w : Nat)
    (hbd : evalPV1Pure bd (consEnv w ρ) = bnd)
    (hbnd : bitLen bnd ≤ (lenPoly t.toFunc).eval (maxBitLen ρ)) :
    let yFn := minFn (fstFn (.proj 0)) bd
    let fn := pairFn yFn (.comp (trimWitnessFunc2 φ)
      (Fin.cases (sndFn (.proj 0)) (Fin.cases yFn (fun i => .proj i.succ))))
    let out := evalPV1Pure fn (consEnv w ρ)
    bitLen out ≤ ((((lenPoly t.toFunc).max ((witBoundPoly2 φ).comp
        ((lenPoly t.toFunc).max PolyBound.id))).add
      ((lenPoly t.toFunc).max ((witBoundPoly2 φ).comp
        ((lenPoly t.toFunc).max PolyBound.id)))).add (PolyBound.const 1)).eval (maxBitLen ρ) ∧
    ((fstNat w ≤ bnd ∧ witnessBool2 (consEnv (fstNat w) ρ) (sndNat w) φ = true) →
      fstNat out ≤ bnd ∧ witnessBool2 (consEnv (fstNat out) ρ) (sndNat out) φ = true) := by
  intro yFn fn out
  let y := min (fstNat w) bnd
  have hy_val : evalPV1Pure yFn (consEnv w ρ) = y := by
    simp only [yFn, evalPV1Pure_minFn, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero, hbd, y]
  have hy_bl : bitLen y ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := by
    have h1 : bitLen y ≤ bitLen bnd := bitLen_mono (Nat.min_le_right _ _)
    exact Nat.le_trans h1 hbnd
  have hmb : maxBitLen (consEnv y ρ) ≤ ((lenPoly t.toFunc).max PolyBound.id).eval (maxBitLen ρ) := by
    rw [maxBitLen_consEnv]
    exact Nat.max_le.mpr ⟨Nat.le_trans hy_bl (PolyBound.le_eval_max_left _ _ _),
      Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
        (PolyBound.le_eval_max_right _ _ _)⟩
  have hvSpec := ih (consEnv y ρ) (sndNat w)
  have hv_bl : bitLen (evalPV1Pure (trimWitnessFunc2 φ) (consEnv (sndNat w) (consEnv y ρ))) ≤
      ((witBoundPoly2 φ).comp ((lenPoly t.toFunc).max PolyBound.id)).eval (maxBitLen ρ) :=
    Nat.le_trans hvSpec.1 (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
  have hout : out = pairNat y (evalPV1Pure (trimWitnessFunc2 φ) (consEnv (sndNat w) (consEnv y ρ))) := by
    simp only [out, fn, evalPV1Pure_pairFn, hy_val, evalPV1Pure_comp_cons, evalPV1Pure_sndFn,
      evalPV1Pure_proj, consEnv_zero]
    congr 1; congr 1; congr 1; funext i; cases i using Fin.cases with
    | zero => exact hy_val
    | succ _ => rfl
  rw [hout]
  refine ⟨pair_bitLen_poly_bound hy_bl hv_bl, ?_⟩
  rintro ⟨hw1, hw2⟩
  simp only [fstNat_pairNat, sndNat_pairNat]
  have hyeq : y = fstNat w := Nat.min_eq_left hw1
  rw [hyeq]
  exact ⟨hw1, by rw [← hyeq]; exact hvSpec.2 (by rw [hyeq]; exact hw2)⟩

private theorem buildSeq_maxBitLen_fit {ctx : Nat} (t : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) (ρ : Fin ctx → Nat) {y z : Nat}
    (hy : y ≤ bitLen (evalTermPure ρ t))
    (hz : bitLen z ≤ (witBoundPoly2 φ).eval (maxBitLen (consEnv y ρ))) :
    let envP := (lenPoly t.toFunc).max PolyBound.id
    bitLen z ≤ bitLen (evalPV1Pure (polyBoundFunc ctx ((witBoundPoly2 φ).comp envP)) ρ) := by
  intro envP
  apply bitLen_mono; apply le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily
  refine Nat.le_trans hz ?_
  have hmb : maxBitLen (consEnv y ρ) ≤ envP.eval (maxBitLen ρ) := by
    rw [maxBitLen_consEnv]
    exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans (bitLen_le_self y) hy)
        (Nat.le_trans (by rw [← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen _ ρ)
          (PolyBound.le_eval_max_left _ _ _)),
      Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
        (PolyBound.le_eval_max_right _ _ _)⟩
  exact Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _)

/-- Specification of `trimWitnessFunc2`: enforces `(witBoundPoly2 φ).eval (maxBitLen ρ)` and
preserves `witnessBool2 ρ · φ`. -/
theorem trimWitnessFunc2_spec {ctx : Nat} (φ : BussForm ctx) :
    ∀ (ρ : Fin ctx → Nat) (w : Nat),
      bitLen (evalPV1Pure (trimWitnessFunc2 φ) (consEnv w ρ)) ≤ (witBoundPoly2 φ).eval (maxBitLen ρ) ∧
      (witnessBool2 ρ w φ = true →
        witnessBool2 ρ (evalPV1Pure (trimWitnessFunc2 φ) (consEnv w ρ)) φ = true) := by
  induction φ with
  | bot | top | eq _ _ | le _ _ | neg _ | allB _ _ =>
      intro ρ w
      simp only [trimWitnessFunc2, evalPV1Pure_zero, bitLen_zero, witBoundPoly2, PolyBound.eval_const]
      exact ⟨Nat.zero_le _, fun h => h⟩
  | conj φ ψ ih1 ih2 =>
      intro ρ w
      have h1 := ih1 ρ (fstNat w); have h2 := ih2 ρ (sndNat w)
      simp only [trimWitnessFunc2, evalPV1Pure_pairFn, evalPV1Pure_comp_cons_succ,
        evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero, witnessBool2,
        fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
      exact ⟨pair_bitLen_poly_bound h1.1 h2.1, fun hw => ⟨h1.2 hw.1, h2.2 hw.2⟩⟩
  | disj φ ψ ih1 ih2 =>
      intro ρ w
      have h1 := ih1 ρ (fstNat w); have h2 := ih2 ρ (sndNat w)
      simp only [trimWitnessFunc2, evalPV1Pure_pairFn, evalPV1Pure_comp_cons_succ,
        evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero, witnessBool2,
        fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true]
      exact ⟨pair_bitLen_poly_bound h1.1 h2.1, fun hw => hw.elim (Or.inl ∘ h1.2) (Or.inr ∘ h2.2)⟩
  | impl φ ψ ih1 ih2 =>
      intro ρ w; have h2 := ih2 ρ w
      refine ⟨h2.1, fun hw => ?_⟩
      simp only [witnessBool2] at hw ⊢
      by_cases hsp : IsSigma1bOrPi1b φ = true
      · simp only [hsp, ↓reduceIte, Bool.or_eq_true] at hw ⊢
        exact hw.elim Or.inl (Or.inr ∘ h2.2)
      · simp only [hsp, ↓reduceIte] at hw; cases hw
  | exB t φ ih =>
      intro ρ w
      have hsp := trimPairEx_spec t φ ih (.comp t.toFunc (fun i => .proj i.succ)) ρ
        (evalTermPure ρ t) w (by rw [← evalPV1Pure_termToFunc]; rfl)
        (by rw [← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen t.toFunc ρ)
      refine ⟨hsp.1, fun hw => ?_⟩
      simp only [witnessBool2, Bool.and_eq_true, decide_eq_true_eq] at hw ⊢; exact hsp.2 hw
  | exSharp t φ ih =>
      intro ρ w
      have hsp := trimPairEx_spec t φ ih
        (.comp bitLenFunc (fun _ => .comp t.toFunc (fun i => .proj i.succ))) ρ
        (bitLen (evalTermPure ρ t)) w
        (by simp only [evalPV1Pure_comp, evalPV1Pure_bitLenFunc, ← evalPV1Pure_termToFunc]; rfl)
        (Nat.le_trans (bitLen_le_self _)
          (by rw [← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen t.toFunc ρ))
      refine ⟨hsp.1, fun hw => ?_⟩
      simp only [witnessBool2, Bool.and_eq_true, decide_eq_true_eq] at hw ⊢; exact hsp.2 hw
  | @allSharp ctx' t φ ih =>
      intro ρ w
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (witBoundPoly2 φ).comp envP
      let widthMask : PV1Func false (ctx' + 1) :=
        .comp (polyBoundFunc (b := false) ctx' inner) (fun i => .proj i.succ)
      let lenTerm : PV1Func false (ctx' + 1) := .comp t.toFunc (fun i => .proj i.succ)
      let entryFn : PV1Func false (ctx' + 2) := .comp (trimWitnessFunc2 φ)
        (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 1) (.proj 0)))
          (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      have hlen : evalPV1Pure lenTerm (consEnv w ρ) = evalTermPure ρ t := evalPV1Pure_termToFunc ρ t
      have hwm : evalPV1Pure widthMask (consEnv w ρ) = evalPV1Pure (polyBoundFunc ctx' inner) ρ := rfl
      have hB : bitLen (evalPV1Pure widthMask (consEnv w ρ)) ≤
          (lenPoly (polyBoundFunc (b := false) ctx' inner)).eval (maxBitLen ρ) := by
        rw [hwm]; exact pv1_poly_bitLen _ ρ
      have hL : bitLen (evalPV1Pure lenTerm (consEnv w ρ)) ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := by
        rw [hlen, ← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen t.toFunc ρ
      constructor
      · have hseq := bitLen_buildSeqPV1Func_le lenTerm widthMask entryFn (consEnv w ρ)
        dsimp only at hseq; simp only [trimWitnessFunc2, witBoundPoly2]
        set B := bitLen (evalPV1Pure widthMask (consEnv w ρ))
        set L := bitLen (evalPV1Pure lenTerm (consEnv w ρ))
        set wmPoly := lenPoly (polyBoundFunc (b := false) ctx' inner)
        let hdrPoly := ((wmPoly.max (lenPoly t.toFunc)).add (wmPoly.max (lenPoly t.toFunc))).add
          (PolyBound.const 1)
        let mPoly := hdrPoly.max (((lenPoly t.toFunc).add (PolyBound.const 1)).mul wmPoly)
        have hm : max B L ≤ (wmPoly.max (lenPoly t.toFunc)).eval (maxBitLen ρ) :=
          Nat.max_le.mpr ⟨Nat.le_trans hB (PolyBound.le_eval_max_left _ _ _),
            Nat.le_trans hL (PolyBound.le_eval_max_right _ _ _)⟩
        have h1hdr := PolyBound.le_eval_add (wmPoly.max (lenPoly t.toFunc) |>.add
          (wmPoly.max (lenPoly t.toFunc))) (PolyBound.const 1) (maxBitLen ρ)
        have h2hdr := PolyBound.le_eval_add (wmPoly.max (lenPoly t.toFunc))
          (wmPoly.max (lenPoly t.toFunc)) (maxBitLen ρ)
        simp only [PolyBound.eval_const] at h1hdr
        have hhdr : 2 * max B L + 1 ≤ hdrPoly.eval (maxBitLen ρ) := by dsimp only [hdrPoly]; omega
        have hL1 : L + 1 ≤ ((lenPoly t.toFunc).add (PolyBound.const 1)).eval (maxBitLen ρ) := by
          have h1 := PolyBound.le_eval_add (lenPoly t.toFunc) (PolyBound.const 1) (maxBitLen ρ)
          simp only [PolyBound.eval_const] at h1; omega
        have hm2 : max (2 * max B L + 1) ((L + 1) * B) ≤ mPoly.eval (maxBitLen ρ) :=
          Nat.max_le.mpr ⟨Nat.le_trans hhdr (PolyBound.le_eval_max_left _ _ _),
            Nat.le_trans (by rw [PolyBound.eval_mul]; exact Nat.mul_le_mul hL1 hB)
              (PolyBound.le_eval_max_right _ _ _)⟩
        have h1m := PolyBound.le_eval_add (mPoly.add mPoly) (PolyBound.const 1) (maxBitLen ρ)
        have h2m := PolyBound.le_eval_add mPoly mPoly (maxBitLen ρ)
        simp only [PolyBound.eval_const] at h1m
        change bitLen (evalPV1Pure (buildSeqPV1Func lenTerm widthMask entryFn) (consEnv w ρ)) ≤
          ((mPoly.add mPoly).add (PolyBound.const 1)).eval (maxBitLen ρ)
        exact Nat.le_trans hseq (by omega)
      · intro hw; simp only [witnessBool2, List.all_eq_true, List.mem_range] at hw ⊢
        intro y hy; have hyLe : y ≤ bitLen (evalTermPure ρ t) := by omega
        have hent : ∀ z, evalPV1Pure entryFn (consEnv z (consEnv w ρ)) =
            evalPV1Pure (trimWitnessFunc2 φ) (consEnv (seqGetNat w z) (consEnv z ρ)) := fun z => by
          dsimp only [entryFn]; rw [evalPV1Pure_comp]; congr 1; funext j; cases j using Fin.cases with
          | zero =>
              simp [evalPV1Pure_comp, evalPV1Pure_seqGetPV1Func, vec2_zero, vec2_one,
                evalPV1Pure_proj, consEnv]; rfl
          | succ q => cases q using Fin.cases <;> rfl
        have hfit : bitLen (evalPV1Pure entryFn (consEnv y (consEnv w ρ))) ≤
            bitLen (evalPV1Pure widthMask (consEnv w ρ)) := by
          rw [hent y, hwm]
          exact buildSeq_maxBitLen_fit t φ ρ hyLe (ih (consEnv y ρ) (seqGetNat w y)).1
        dsimp only [trimWitnessFunc2]
        rw [seqGetNat_buildSeqPV1Func lenTerm widthMask entryFn (consEnv w ρ) y
          (by rw [hlen]; exact hyLe) hfit, hent y]
        exact (ih (consEnv y ρ) (seqGetNat w y)).2 (hw y hy)

/-- Polynomial bit-length bound for `witnessAny2 ρ · Δ`. -/
def anyWitBoundPoly2 : ∀ {ctx : Nat}, List (BussForm ctx) → PolyBound
  | _, [] => PolyBound.const 0
  | _, φ :: Δ =>
      ((witBoundPoly2 φ).max (anyWitBoundPoly2 Δ)).add
        ((witBoundPoly2 φ).max (anyWitBoundPoly2 Δ)) |>.add (PolyBound.const 1)

/-- Pure `PV₁` `Σ₂ᵇ` succedent trimmer preserving `witnessAny2 ρ · Δ` while enforcing
`(anyWitBoundPoly2 Δ).eval (maxBitLen ρ)`. -/
def trimAnyFunc2 : ∀ {ctx : Nat}, List (BussForm ctx) → PV1Func false (ctx + 1)
  | ctx, [] => .zero (ctx + 1)
  | _, φ :: Δ =>
      pairFn
        (.comp (trimWitnessFunc2 φ) (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (trimAnyFunc2 Δ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))

/-- Specification of `trimAnyFunc2`. -/
theorem trimAnyFunc2_spec : ∀ {ctx : Nat} (Δ : List (BussForm ctx)) (ρ : Fin ctx → Nat) (w : Nat),
    bitLen (evalPV1Pure (trimAnyFunc2 Δ) (consEnv w ρ)) ≤ (anyWitBoundPoly2 Δ).eval (maxBitLen ρ) ∧
    (witnessAny2 ρ w Δ = true →
      witnessAny2 ρ (evalPV1Pure (trimAnyFunc2 Δ) (consEnv w ρ)) Δ = true)
  | _, [], ρ, _ => by
      simp only [trimAnyFunc2, evalPV1Pure_zero, bitLen_zero, anyWitBoundPoly2,
        PolyBound.eval_const]
      exact ⟨Nat.zero_le _, fun h => h⟩
  | _, φ :: Δ, ρ, w => by
      have heval : evalPV1Pure (trimAnyFunc2 (φ :: Δ)) (consEnv w ρ) =
          pairNat (evalPV1Pure (trimWitnessFunc2 φ) (consEnv (fstNat w) ρ))
            (evalPV1Pure (trimAnyFunc2 Δ) (consEnv (sndNat w) ρ)) := by
        simp only [trimAnyFunc2, evalPV1Pure_pairFn, evalPV1Pure_comp_cons_succ,
          evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero]
      rw [heval]
      have h1 := trimWitnessFunc2_spec φ ρ (fstNat w)
      have h2 := trimAnyFunc2_spec Δ ρ (sndNat w)
      refine ⟨by simp only [anyWitBoundPoly2]; exact pair_bitLen_poly_bound h1.1 h2.1, fun hw => ?_⟩
      simp only [witnessAny2, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at hw ⊢
      rcases hw with h | h
      · exact Or.inl (h1.2 h)
      · exact Or.inr (h2.2 h)

/-- Extract the witness component of `φ ∈ Γ` from a `witnessAll2` tuple (`OraclePV1Func`). -/
theorem exists_extractMemOPV1 {ctx : Nat} {φ : BussForm ctx} {Γ : List (BussForm ctx)}
    (hmem : φ ∈ Γ) :
    ∃ f : OraclePV1Func (ctx + 1),
      ∀ (ρ : Fin ctx → Nat) (w : Nat),
        witnessAll2 ρ w Γ = true → witnessBool2 ρ (evalOPV1 f (consEnv w ρ)) φ = true := by
  induction Γ with
  | nil => cases hmem
  | cons γ Γ ih =>
      rcases List.mem_cons.mp hmem with rfl | htail
      · refine ⟨fstOPV1 (.proj 0), fun ρ w hw => ?_⟩
        simp only [witnessAll2, Bool.and_eq_true] at hw
        simp only [evalOPV1_fstOPV1, evalOPV1_proj, consEnv_zero]
        exact hw.1
      · obtain ⟨f, hf⟩ := ih htail
        refine ⟨.comp f (Fin.cases (sndOPV1 (.proj 0)) (fun i => .proj i.succ)), fun ρ w hw => ?_⟩
        simp only [witnessAll2, Bool.and_eq_true] at hw
        rw [evalOPV1_comp_cons_succ, evalOPV1_sndOPV1, evalOPV1_proj, consEnv_zero]
        exact hf ρ (sndNat w) hw.2

/-- Inject a witness for `φ` into a `witnessAny2` tuple whenever `φ ∈ Δ` (`OraclePV1Func`). -/
theorem exists_injectMemOPV1 {ctx : Nat} {φ : BussForm ctx} {Δ : List (BussForm ctx)}
    (hmem : φ ∈ Δ) :
    ∃ f : OraclePV1Func (ctx + 1),
      ∀ (ρ : Fin ctx → Nat) (w : Nat),
        witnessBool2 ρ w φ = true → witnessAny2 ρ (evalOPV1 f (consEnv w ρ)) Δ = true := by
  induction Δ with
  | nil => cases hmem
  | cons δ Δ ih =>
      rcases List.mem_cons.mp hmem with rfl | htail
      · refine ⟨pairOPV1 (.proj 0) (.zero _), fun ρ w hw => ?_⟩
        simp only [evalOPV1_pairOPV1, evalOPV1_proj, consEnv_zero, witnessAny2, fstNat_pairNat,
          Bool.or_eq_true]
        exact Or.inl hw
      · obtain ⟨f, hf⟩ := ih htail
        refine ⟨pairOPV1 (.zero _) f, fun ρ w hw => ?_⟩
        simp only [evalOPV1_pairOPV1, witnessAny2, sndNat_pairNat, Bool.or_eq_true]
        exact Or.inr (hf ρ w hw)

private def pi1WitnessFunc : ∀ {ctx : Nat}, BussForm ctx → OraclePV1Func ctx
  | ctx, .bot | ctx, .top | ctx, .eq _ _ | ctx, .le _ _ | ctx, .neg _
  | ctx, .exB _ _ | ctx, .allB _ _ =>
      .zero ctx
  | _, .conj φ ψ => pairOPV1 (pi1WitnessFunc φ) (pi1WitnessFunc ψ)
  | ctx, .disj φ ψ =>
      iteOPV1 (pi1bOracleFunc φ)
        (pairOPV1 (pi1WitnessFunc φ) (.zero ctx))
        (pairOPV1 (.zero ctx) (pi1WitnessFunc ψ))
  | ctx, .impl φ ψ => iteOPV1 (sigma1bOracleFunc φ) (pi1WitnessFunc ψ) (.zero ctx)
  | ctx, .exSharp t φ =>
      let yCur : OraclePV1Func (ctx + 2) := .ofPV1 (.comp bitLenFunc (fun _ => .proj 0))
      let condOk : OraclePV1Func (ctx + 2) :=
        .comp (pi1bOracleFunc φ) (Fin.cases yCur (fun i => .proj i.succ.succ))
      let step : OraclePV1Func (ctx + 2) := iteOPV1 condOk yCur (.proj 1)
      let bd : OraclePV1Func (ctx + 1) :=
        .ofPV1 (.comp t.toFunc (fun i => .proj i.succ))
      let yLoop : OraclePV1Func ctx :=
        .comp (.lrn (.zero ctx) step step bd) (Fin.cases (.ofPV1 t.toFunc) (fun i => .proj i))
      pairOPV1 yLoop (.comp (pi1WitnessFunc φ) (Fin.cases yLoop (fun i => .proj i)))
  | ctx, .allSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (witBoundPoly2 φ).comp envP
      let widthMask : PV1Func false ctx := polyBoundFunc ctx inner
      let entryFn : OraclePV1Func (ctx + 1) :=
        .comp (.ofPV1 (trimWitnessFunc2 φ)) (Fin.cases (pi1WitnessFunc φ) (fun i => .proj i))
      buildSeqOPV1Func (.ofPV1 t.toFunc) widthMask entryFn

private theorem evalOPV1_pi1WitnessFunc : ∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat),
    IsPi1b φ = true → Sat ρ φ → witnessBool2 ρ (evalOPV1 (pi1WitnessFunc φ) ρ) φ = true
  | _, .bot, _, _, hs => False.elim hs
  | _, .top, _, _, _ => rfl
  | _, .eq _ _, _, _, hs => decide_eq_true hs
  | _, .le _ _, _, _, hs => decide_eq_true hs
  | _, .neg φ, ρ, hp, hs => by
      have h1 : IsSigma1b φ = true := hp
      have hsp : IsSigma1bOrPi1b φ = true := isSigma1bOrPi1b_of_isSigma1b h1
      simp only [witnessBool2, hsp, ↓reduceIte, Bool.not_eq_true']
      cases hv : evalSigma1bOrPi1bBool ρ φ with
      | false => rfl
      | true => exact False.elim (hs ((evalSigma1bOrPi1bBool_iff_sat ρ hsp).mp hv))
  | _, .conj φ ψ, ρ, hp, hs => by
      simp only [IsPi1b, Bool.and_eq_true] at hp
      simp only [pi1WitnessFunc, evalOPV1_pairOPV1, witnessBool2, fstNat_pairNat, sndNat_pairNat,
        Bool.and_eq_true]
      exact ⟨evalOPV1_pi1WitnessFunc φ ρ hp.1 hs.1, evalOPV1_pi1WitnessFunc ψ ρ hp.2 hs.2⟩
  | _, .disj φ ψ, ρ, hp, hs => by
      simp only [IsPi1b, Bool.and_eq_true] at hp
      simp only [pi1WitnessFunc]
      rw [evalOPV1_ite_bool (evalOPV1_pi1bOracleFunc φ ρ hp.1)]
      cases hv : evalPi1bBool ρ φ with
      | true =>
          simp only [↓reduceIte, evalOPV1_pairOPV1, witnessBool2, fstNat_pairNat, Bool.or_eq_true]
          exact Or.inl (evalOPV1_pi1WitnessFunc φ ρ hp.1 ((sat_pi1b_iff_evalBool ρ hp.1).mpr hv))
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalOPV1_pairOPV1, witnessBool2,
            sndNat_pairNat, Bool.or_eq_true]
          rcases hs with hs1 | hs2
          · have ht := (sat_pi1b_iff_evalBool ρ hp.1).mp hs1
            change evalPi1bBool ρ φ = true at ht; rw [hv] at ht; cases ht
          · exact Or.inr (evalOPV1_pi1WitnessFunc ψ ρ hp.2 hs2)
  | _, .impl φ ψ, ρ, hp, hs => by
      simp only [IsPi1b, Bool.and_eq_true] at hp
      have hsp : IsSigma1bOrPi1b φ = true := isSigma1bOrPi1b_of_isSigma1b hp.1
      simp only [pi1WitnessFunc, witnessBool2, hsp, ↓reduceIte]
      rw [evalOPV1_ite_bool (evalOPV1_sigma1bOracleFunc φ ρ hp.1)]
      have heq : evalSigma1bOrPi1bBool ρ φ = evalSigma1bBool ρ φ := by simp [evalSigma1bOrPi1bBool, hp.1]
      cases hv : evalSigma1bBool ρ φ with
      | false => simp [heq, hv]
      | true =>
          simp only [↓reduceIte, heq, hv, Bool.not_true, Bool.false_or]
          exact evalOPV1_pi1WitnessFunc ψ ρ hp.2 (hs ((evalSigma1bBool_iff_sat ρ hp.1).mp hv))
  | _, .allB t φ, ρ, hp, hs => by
      have hp1 : IsPi1b φ = true := hp
      simp only [witnessBool2, hp1, ↓reduceIte]
      exact (sat_pi1b_iff_evalBool ρ (φ := .allB t φ) hp1).mp hs
  | _, .exB _ _, _, hp, _ => by cases hp
  | ctx', .exSharp t φ, ρ, hp, hs => by
      have hp1 : IsPi1b φ = true := hp; rcases hs with ⟨z, hz, hsz⟩
      let yCur : OraclePV1Func (ctx' + 2) := .ofPV1 (.comp bitLenFunc (fun _ => .proj 0))
      let condOk : OraclePV1Func (ctx' + 2) := .comp (pi1bOracleFunc φ) (Fin.cases yCur (fun i => .proj i.succ.succ))
      let step : OraclePV1Func (ctx' + 2) := iteOPV1 condOk yCur (.proj 1)
      let bd : OraclePV1Func (ctx' + 1) := .ofPV1 (.comp t.toFunc (fun i => .proj i.succ))
      let yLoop : OraclePV1Func ctx' := .comp (.lrn (.zero ctx') step step bd)
        (Fin.cases (.ofPV1 t.toFunc) (fun i => .proj i))
      have hloop : ∀ c : Nat, c ≤ evalTermPure ρ t →
          let yVal := evalOPV1 (.lrn (.zero ctx') step step bd) (consEnv c ρ)
          yVal ≤ bitLen c ∧ ((∃ y, y ≤ bitLen c ∧ Sat (consEnv y ρ) φ) → Sat (consEnv yVal ρ) φ) := by
        intro c hc
        induction c using Nat.strongRecOn with
        | ind c ih =>
            cases c with
            | zero =>
                rw [evalOPV1, tailEnv_consEnv, consEnv_zero, evalLRN, bitLen_zero]
                exact ⟨Nat.zero_le 0, fun ⟨y, hy, hsy⟩ => by
                  have hy0 : y = 0 := by omega
                  subst hy0
                  rw [show evalOPV1 (.zero ctx') ρ = 0 from rfl]; exact hsy⟩
            | succ m =>
                have hih := ih ((m + 1) / 2) (by omega) (by omega)
                have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
                rw [evalOPV1, tailEnv_consEnv, consEnv_zero, evalLRN]; dsimp only; simp only [ite_self]
                set prev := evalLRN (evalOPV1 (.zero ctx') ρ) _ _ _ ((m + 1) / 2)
                have hprev : prev ≤ bitLen ((m + 1) / 2) ∧
                    ((∃ y, y ≤ bitLen ((m + 1) / 2) ∧ Sat (consEnv y ρ) φ) → Sat (consEnv prev ρ) φ) := by
                  rw [evalOPV1, tailEnv_consEnv, consEnv_zero] at hih; exact hih
                have hcond : evalOPV1 condOk (consEnv (m + 1) (consEnv prev ρ)) =
                    if evalPi1bBool (consEnv (bitLen (m + 1)) ρ) φ then 1 else 0 := by
                  dsimp only [condOk, yCur]; rw [evalOPV1]
                  rw [show (fun j : Fin (ctx' + 1) =>
                      evalOPV1 (Fin.cases (.ofPV1 (.comp bitLenFunc (fun _ => .proj 0)))
                        (fun i => .proj i.succ.succ) j) (consEnv (m + 1) (consEnv prev ρ))) =
                      consEnv (bitLen (m + 1)) ρ from funext fun j => by
                    cases j using Fin.cases with
                    | zero =>
                        simp [evalOPV1_ofPV1, evalPV1Pure_comp, evalPV1Pure_bitLenFunc,
                          evalPV1Pure_proj, consEnv_zero]
                    | succ _ => rfl]
                  exact evalOPV1_pi1bOracleFunc φ (consEnv (bitLen (m + 1)) ρ) hp1
                have hyC : evalOPV1 yCur (consEnv (m + 1) (consEnv prev ρ)) = bitLen (m + 1) := by
                  simp [yCur, evalOPV1_ofPV1, evalPV1Pure_comp, evalPV1Pure_bitLenFunc,
                    evalPV1Pure_proj, consEnv_zero]
                have hbdV : evalOPV1 bd (consEnv (m + 1) ρ) = evalTermPure ρ t := by
                  dsimp only [bd]; rw [evalOPV1_ofPV1]
                  change evalPV1Pure t.toFunc ρ = _; exact evalPV1Pure_termToFunc ρ t
                dsimp only [step]
                rw [evalOPV1_ite_bool hcond, hyC, hbdV,
                  show evalOPV1 (.proj 1) (consEnv (m + 1) (consEnv prev ρ)) = prev from rfl]
                cases hb : evalPi1bBool (consEnv (bitLen (m + 1)) ρ) φ with
                | true =>
                    simp only [↓reduceIte, Nat.min_def, Nat.le_trans (bitLen_le_self (m + 1)) hc]
                    exact ⟨Nat.le_refl _, fun _ => (sat_pi1b_iff_evalBool _ hp1).mpr hb⟩
                | false =>
                    have hle : prev ≤ evalTermPure ρ t :=
                      Nat.le_trans hprev.1 (Nat.le_trans (by omega) (Nat.le_trans (bitLen_le_self (m + 1)) hc))
                    simp only [Bool.false_eq_true, ↓reduceIte, Nat.min_def, hle]
                    refine ⟨by omega, fun ⟨y, hy, hsy⟩ => ?_⟩
                    rcases Decidable.em (y = bitLen (m + 1)) with rfl | hne
                    · have ht := (sat_pi1b_iff_evalBool _ hp1).mp hsy
                      change evalPi1bBool (consEnv (bitLen (m + 1)) ρ) φ = true at ht; rw [hb] at ht; cases ht
                    · exact hprev.2 ⟨y, by omega, hsy⟩
      have hres := hloop (evalTermPure ρ t) (Nat.le_refl _)
      have hyL : evalOPV1 yLoop ρ = evalOPV1 (.lrn (.zero ctx') step step bd) (consEnv (evalTermPure ρ t) ρ) := by
        dsimp only [yLoop]; rw [evalOPV1_comp_cons]; congr 1; funext j; cases j using Fin.cases with
        | zero => rw [evalOPV1_ofPV1, evalPV1Pure_termToFunc]; rfl
        | succ _ => rfl
      have hcall : evalOPV1 (pi1WitnessFunc (.exSharp t φ)) ρ =
          pairNat (evalOPV1 yLoop ρ) (evalOPV1 (pi1WitnessFunc φ) (consEnv (evalOPV1 yLoop ρ) ρ)) := by
        simp only [pi1WitnessFunc, evalOPV1_pairOPV1]; congr 1; rw [evalOPV1]; congr 1
        funext j; cases j using Fin.cases <;> rfl
      rw [hcall, hyL]; simp only [witnessBool2, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hres.1, evalOPV1_pi1WitnessFunc φ _ hp1 (hres.2 ⟨z, hz, hsz⟩)⟩
  | ctx', .allSharp t φ, ρ, hp, hs => by
      have hp1 : IsPi1b φ = true := hp
      simp only [pi1WitnessFunc, witnessBool2, List.all_eq_true, List.mem_range]; intro y hy
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let widthMask : PV1Func false ctx' := polyBoundFunc ctx' ((witBoundPoly2 φ).comp envP)
      let entryFn : OraclePV1Func (ctx' + 1) :=
        .comp (.ofPV1 (trimWitnessFunc2 φ)) (Fin.cases (pi1WitnessFunc φ) (fun i => .proj i))
      have hyLe : y ≤ bitLen (evalTermPure ρ t) := by omega
      have hent : ∀ z, evalOPV1 entryFn (consEnv z ρ) =
          evalPV1Pure (trimWitnessFunc2 φ) (consEnv (evalOPV1 (pi1WitnessFunc φ) (consEnv z ρ)) (consEnv z ρ)) :=
        fun z => by
          dsimp only [entryFn]; rw [evalOPV1, evalOPV1_ofPV1]; congr 1
          funext j; cases j using Fin.cases <;> rfl
      have hfit : bitLen (evalOPV1 entryFn (consEnv y ρ)) ≤ bitLen (evalPV1Pure widthMask ρ) := by
        rw [hent y]; exact buildSeq_maxBitLen_fit t φ ρ hyLe (trimWitnessFunc2_spec φ (consEnv y ρ) _).1
      rw [seqGetNat_buildSeqOPV1Func (.ofPV1 t.toFunc) widthMask entryFn ρ y
        (by rw [evalOPV1_ofPV1, evalPV1Pure_termToFunc]; exact hyLe) hfit, hent y]
      exact (trimWitnessFunc2_spec φ (consEnv y ρ) _).2 (evalOPV1_pi1WitnessFunc φ (consEnv y ρ) hp1 (hs y hyLe))


/-- Bounded `NP`-oracle witness extractor for every formula in `Σ₁ᵇ ∪ Π₁ᵇ`: uses `binSearchNPMax`
when `IsSigma1b φ = true` and `pi1WitnessFunc` when `IsPi1b φ = true`. -/
def sigma1bOrPi1bWitnessFunc {ctx : Nat} (φ : BussForm ctx) : OraclePV1Func ctx :=
  if IsSigma1b φ then
    binSearchNPMax (.ofPV1 (polyBoundFunc ctx (witBoundPoly φ))) (witnessCheckFunc φ)
  else if IsPi1b φ then pi1WitnessFunc φ
  else .zero ctx

/-- Exact witnessing correctness of `sigma1bOrPi1bWitnessFunc` for every `φ ∈ Σ₁ᵇ ∪ Π₁ᵇ`. -/
theorem evalOPV1_sigma1bOrPi1bWitnessFunc {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat)
    (h : IsSigma1bOrPi1b φ = true) (hsat : Sat ρ φ) :
    witnessBool2 ρ (evalOPV1 (sigma1bOrPi1bWitnessFunc φ) ρ) φ = true := by
  dsimp only [sigma1bOrPi1bWitnessFunc]
  by_cases h1 : IsSigma1b φ = true
  · simp only [h1, ↓reduceIte]
    obtain ⟨w0, hw0lt, hw0⟩ := sat_implies_bounded_witnessBool φ ρ h1 hsat
    have hex : ∃ w : Nat,
        w ≤ evalOPV1 (.ofPV1 (polyBoundFunc ctx (witBoundPoly φ))) ρ ∧
          evalPV1Pure (witnessCheckFunc φ) (consEnv w ρ) ≠ 0 := by
      refine ⟨w0, ?_, ?_⟩
      · rw [evalOPV1_ofPV1]
        exact Nat.le_trans (Nat.le_of_lt hw0lt)
          (two_pow_le_evalPV1_polyBoundFunc defaultOracleFamily ctx (witBoundPoly φ) ρ)
      · rw [evalPV1Pure_witnessCheckFunc φ h1 ρ w0, hw0]; exact Nat.one_ne_zero
    have hbin := evalOPV1_binSearchNPMax (.ofPV1 (polyBoundFunc ctx (witBoundPoly φ)))
      (witnessCheckFunc φ) ρ hex
    have hne := hbin.2.1
    rw [evalPV1Pure_witnessCheckFunc φ h1 ρ] at hne
    cases hw : witnessBool ρ _ φ with
    | false => rw [hw] at hne; exact False.elim (hne rfl)
    | true => rwa [witnessBool2_eq_witnessBool_of_isSigma1b ρ _ h1]
  · by_cases h2 : IsPi1b φ = true
    · simp only [h1, h2, ↓reduceIte]
      exact evalOPV1_pi1WitnessFunc φ ρ h2 hsat
    · rcases Bool.or_eq_true_iff.mp h with hs | hp
      · exact False.elim (h1 hs)
      · exact False.elim (h2 hp)

/-- Succedent checker `witnessAny2CheckOPV1 Δ` computing `if witnessAny2 ρ w Δ then 1 else 0`. -/
def witnessAny2CheckOPV1 : ∀ {ctx : Nat}, List (BussForm ctx) → OraclePV1Func (ctx + 1)
  | ctx, [] => .zero (ctx + 1)
  | _, φ :: Δ =>
      orBoolOPV1
        (.comp (witnessCheckOPV1 φ) (Fin.cases (fstOPV1 (.proj 0)) (fun i => .proj i.succ)))
        (.comp (witnessAny2CheckOPV1 Δ) (Fin.cases (sndOPV1 (.proj 0)) (fun i => .proj i.succ)))

/-- Correctness of `witnessAny2CheckOPV1` for every `AllSigma2b` succedent `Δ`. -/
theorem evalOPV1_witnessAny2CheckOPV1 : ∀ {ctx : Nat} (Δ : List (BussForm ctx)),
    AllSigma2b Δ → ∀ (ρ : Fin ctx → Nat) (w : Nat),
    evalOPV1 (witnessAny2CheckOPV1 Δ) (consEnv w ρ) = if witnessAny2 ρ w Δ then 1 else 0
  | _, [], _, _, _ => by simp [witnessAny2CheckOPV1, witnessAny2, evalOPV1]
  | _, φ :: Δ, hΔ, ρ, w => by
      simp only [witnessAny2CheckOPV1, witnessAny2]
      have hφ : IsSigma2b φ = true := hΔ φ (List.mem_cons_self)
      have hΔ' : AllSigma2b Δ := fun δ hmem => hΔ δ (List.mem_cons_of_mem φ hmem)
      refine evalOPV1_orBoolOPV1 _ _ _ _ _ ?_ ?_
      · rw [evalOPV1_comp_cons_succ, evalOPV1_fstOPV1, evalOPV1_proj, consEnv_zero]
        exact evalOPV1_witnessCheckOPV1 φ ρ (fstNat w) hφ
      · rw [evalOPV1_comp_cons_succ, evalOPV1_sndOPV1, evalOPV1_proj, consEnv_zero]
        exact evalOPV1_witnessAny2CheckOPV1 Δ hΔ' ρ (sndNat w)

private theorem exists_projAllOPV1 {ctx : Nat} {Γ₁ Γ₂ : List (BussForm ctx)}
    (hsub : ∀ γ ∈ Γ₁, γ ∈ Γ₂) :
    ∃ f : OraclePV1Func (ctx + 1),
      ∀ (ρ : Fin ctx → Nat) (w : Nat),
        witnessAll2 ρ w Γ₂ = true → witnessAll2 ρ (evalOPV1 f (consEnv w ρ)) Γ₁ = true := by
  induction Γ₁ with
  | nil => exact ⟨.zero (ctx + 1), fun _ _ _ => rfl⟩
  | cons γ Γ₁ ih =>
      obtain ⟨f0, hf0⟩ := exists_extractMemOPV1 (hsub γ List.mem_cons_self)
      obtain ⟨f1, hf1⟩ := ih (fun δ hmem => hsub δ (List.mem_cons_of_mem γ hmem))
      refine ⟨pairOPV1 f0 f1, fun ρ w hw => ?_⟩
      simp only [evalOPV1_pairOPV1, witnessAll2, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
      exact ⟨hf0 ρ w hw, hf1 ρ w hw⟩

private theorem exists_liftAnyOPV1 {ctx : Nat} {Δ₁ Δ₂ : List (BussForm ctx)}
    (hΔ₁ : AllSigma2b Δ₁) (hsub : ∀ δ ∈ Δ₁, δ ∈ Δ₂) :
    ∃ f : OraclePV1Func (ctx + 1),
      ∀ (ρ : Fin ctx → Nat) (w : Nat),
        witnessAny2 ρ w Δ₁ = true → witnessAny2 ρ (evalOPV1 f (consEnv w ρ)) Δ₂ = true := by
  induction Δ₁ with
  | nil => exact ⟨.zero (ctx + 1), fun _ _ hw => by cases hw⟩
  | cons δ Δ₁ ih =>
      have hδ : IsSigma2b δ = true := hΔ₁ δ List.mem_cons_self
      have hΔ' : AllSigma2b Δ₁ := fun γ hmem => hΔ₁ γ (List.mem_cons_of_mem δ hmem)
      obtain ⟨f0, hf0⟩ := exists_injectMemOPV1 (hsub δ List.mem_cons_self)
      obtain ⟨f1, hf1⟩ := ih hΔ' (fun γ hmem => hsub γ (List.mem_cons_of_mem δ hmem))
      let chk : OraclePV1Func (ctx + 1) :=
        .comp (witnessCheckOPV1 δ) (Fin.cases (fstOPV1 (.proj 0)) (fun i => .proj i.succ))
      let br0 : OraclePV1Func (ctx + 1) :=
        .comp f0 (Fin.cases (fstOPV1 (.proj 0)) (fun i => .proj i.succ))
      let br1 : OraclePV1Func (ctx + 1) :=
        .comp f1 (Fin.cases (sndOPV1 (.proj 0)) (fun i => .proj i.succ))
      refine ⟨iteOPV1 chk br0 br1, fun ρ w hw => ?_⟩
      simp only [witnessAny2, Bool.or_eq_true] at hw
      have hc : evalOPV1 chk (consEnv w ρ) = if witnessBool2 ρ (fstNat w) δ then 1 else 0 := by
        dsimp only [chk]; rw [evalOPV1_comp_cons_succ, evalOPV1_fstOPV1, evalOPV1_proj, consEnv_zero]
        exact evalOPV1_witnessCheckOPV1 δ ρ (fstNat w) hδ
      rw [evalOPV1_ite_bool hc]
      cases hb : witnessBool2 ρ (fstNat w) δ with
      | true =>
          simp only [↓reduceIte]; dsimp only [br0]
          rw [evalOPV1_comp_cons_succ, evalOPV1_fstOPV1, evalOPV1_proj, consEnv_zero]
          exact hf0 ρ (fstNat w) hb
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [br1]
          rw [evalOPV1_comp_cons_succ, evalOPV1_sndOPV1, evalOPV1_proj, consEnv_zero]
          rcases hw with h | h
          · rw [hb] at h; cases h
          · exact hf1 ρ (sndNat w) h

private theorem consEnv_one {k : Nat} (a b : Nat) (ρ : Fin k → Nat) :
    consEnv a (consEnv b ρ) (1 : Fin (k + 2)) = b := by
  have h : (1 : Fin (k + 2)) = Fin.succ 0 :=
    Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ k)))
  rw [h, consEnv_succ, consEnv_zero]

private theorem consEnv_two {k : Nat} (a b c : Nat) (ρ : Fin k → Nat) :
    consEnv a (consEnv b (consEnv c ρ)) (2 : Fin (k + 3)) = c := by
  have h : (2 : Fin (k + 3)) = Fin.succ (Fin.succ 0) :=
    Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ k))))
  rw [h, consEnv_succ, consEnv_succ, consEnv_zero]

private def allSharpFailBdPoly {ctx : Nat} (Δ : List (BussForm ctx)) : PolyBound :=
  (((PolyBound.const 1).max (anyWitBoundPoly2 Δ)).add
    ((PolyBound.const 1).max (anyWitBoundPoly2 Δ))).add (PolyBound.const 1)

private def allSharpFailLoop {ctx : Nat} (φ : BussForm (ctx + 1)) (Δ : List (BussForm ctx))
    (f : OraclePV1Func (ctx + 2)) : OraclePV1Func (ctx + 2) :=
  let stepCall0 : OraclePV1Func (ctx + 1) :=
    .comp f (Fin.cases (pairOPV1 (.zero (ctx + 1)) (.proj 0))
      (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
  let chk0 := .comp (witnessCheckOPV1 φ)
    (Fin.cases (fstOPV1 stepCall0) (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
  let base := iteOPV1 chk0 (.zero (ctx + 1))
    (pairOPV1 (oneOPV1 (ctx + 1))
      (.comp (.ofPV1 (trimAnyFunc2 Δ)) (Fin.cases (sndOPV1 stepCall0) (fun i => .proj i.succ))))
  let yC : OraclePV1Func (ctx + 3) := .ofPV1 (.comp bitLenFunc (fun _ => .proj 0))
  let stepCall : OraclePV1Func (ctx + 3) :=
    .comp f (Fin.cases (pairOPV1 (.zero (ctx + 3)) (.proj 2))
      (Fin.cases yC (fun i => .proj i.succ.succ.succ)))
  let chkS := .comp (witnessCheckOPV1 φ)
    (Fin.cases (fstOPV1 stepCall) (Fin.cases yC (fun i => .proj i.succ.succ.succ)))
  let step := iteOPV1 (fstOPV1 (.proj 1)) (.proj 1)
    (iteOPV1 chkS (.proj 1)
      (pairOPV1 (oneOPV1 (ctx + 3))
        (.comp (.ofPV1 (trimAnyFunc2 Δ))
          (Fin.cases (sndOPV1 stepCall) (fun i => .proj i.succ.succ.succ)))))
  .lrn base step step (.ofPV1 (polyBoundFunc (ctx + 2) (allSharpFailBdPoly Δ)))

private theorem allSharpFailLoop_spec {ctx : Nat} (φ : BussForm (ctx + 1))
    (t : PV1Term false ctx) (Γ Δ : List (BussForm ctx)) (hφ : IsSigma2b φ = true)
    (f : OraclePV1Func (ctx + 2))
    (hf : ∀ ρ y w, y ≤ bitLen (evalTermPure ρ t) → witnessAll2 ρ w Γ = true →
      witnessAny2 (consEnv y ρ)
        (evalOPV1 f (consEnv (pairNat 0 w) (consEnv y ρ)))
        (φ :: Δ.map (·.rename Fin.succ)) = true)
    (ρ : Fin ctx → Nat) (w : Nat) (hw : witnessAll2 ρ w Γ = true) :
    ∀ c : Nat, c ≤ evalTermPure ρ t →
      let val := evalOPV1 (allSharpFailLoop φ Δ f) (consEnv c (consEnv w ρ))
      bitLen val ≤ (allSharpFailBdPoly Δ).eval (maxBitLen ρ) ∧
      (fstNat val ≠ 0 → witnessAny2 ρ (sndNat val) Δ = true) ∧
      (fstNat val = 0 → ∀ y, y ≤ bitLen c →
        witnessBool2 (consEnv y ρ)
          (fstNat (evalOPV1 f (consEnv (pairNat 0 w) (consEnv y ρ)))) φ = true) := by
  intro c hc
  induction c using Nat.strongRecOn with
  | ind c ih =>
      have hbd1 : bitLen 1 ≤ (PolyBound.const 1).eval (maxBitLen ρ) := by
        simp [bitLen_one, PolyBound.eval_const]
      have hbd_le : ∀ z, bitLen z ≤ (allSharpFailBdPoly Δ).eval (maxBitLen ρ) →
          z ≤ evalOPV1 (.ofPV1 (polyBoundFunc (ctx + 2) (allSharpFailBdPoly Δ)))
            (consEnv c (consEnv w ρ)) := fun z hz => by
        rw [evalOPV1_ofPV1]
        apply le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily
        exact Nat.le_trans hz (PolyBound.eval_mono _
          (Nat.le_trans (maxBitLen_tailEnv_le (consEnv w ρ))
            (maxBitLen_tailEnv_le (consEnv c (consEnv w ρ)))))
      cases c with
      | zero =>
          dsimp only [allSharpFailLoop]
          rw [evalOPV1, tailEnv_consEnv, consEnv_zero, evalLRN, bitLen_zero]
          let stepCall0 : OraclePV1Func (ctx + 1) :=
            .comp f (Fin.cases (pairOPV1 (.zero (ctx + 1)) (.proj 0))
              (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
          have hc0 : evalOPV1 stepCall0 (consEnv w ρ) =
              evalOPV1 f (consEnv (pairNat 0 w) (consEnv 0 ρ)) := by
            dsimp only [stepCall0]; rw [evalOPV1_comp_cons_tail1, evalOPV1_pairOPV1, evalOPV1_proj]
            rfl
          have hchk : evalOPV1 (.comp (witnessCheckOPV1 φ)
              (Fin.cases (fstOPV1 stepCall0) (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ))))
              (consEnv w ρ) =
              if witnessBool2 (consEnv 0 ρ)
                  (fstNat (evalOPV1 f (consEnv (pairNat 0 w) (consEnv 0 ρ)))) φ then 1 else 0 := by
            rw [evalOPV1_comp_cons_tail1, evalOPV1_fstOPV1, hc0]
            exact evalOPV1_witnessCheckOPV1 φ (consEnv 0 ρ) _ hφ
          rw [evalOPV1_ite_bool hchk]
          cases hb : witnessBool2 (consEnv 0 ρ)
              (fstNat (evalOPV1 f (consEnv (pairNat 0 w) (consEnv 0 ρ)))) φ with
          | true =>
              simp only [↓reduceIte]
              have hzv : evalOPV1 (.zero (ctx + 1)) (consEnv w ρ) = 0 := rfl
              rw [hzv, bitLen_zero]
              refine ⟨Nat.zero_le _, fun hne => False.elim (hne (by simp [fstNat])), fun _ y hy => by
                have hy0 : y = 0 := by omega
                subst hy0; exact hb⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [evalOPV1_pairOPV1, evalOPV1_oneOPV1, evalOPV1_comp_cons_succ,
                evalOPV1_ofPV1, evalOPV1_sndOPV1, hc0]
              have htr := trimAnyFunc2_spec Δ ρ
                (sndNat (evalOPV1 f (consEnv (pairNat 0 w) (consEnv 0 ρ))))
              refine ⟨pair_bitLen_poly_bound hbd1 htr.1, fun _ => ?_,
                fun h0 => by simp [fstNat_pairNat] at h0⟩
              simp only [sndNat_pairNat]; apply htr.2
              have hres := hf ρ 0 w (Nat.zero_le _) hw
              simp only [witnessAny2, witnessAny2_map_rename, Bool.or_eq_true] at hres
              rcases hres with h | h
              · rw [hb] at h; cases h
              · exact h
      | succ m =>
          have hih := ih ((m + 1) / 2) (by omega) (by omega)
          have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          dsimp only [allSharpFailLoop]
          rw [evalOPV1, tailEnv_consEnv, consEnv_zero, evalLRN]; simp only [ite_self]
          set prev := evalLRN _ _ _ _ ((m + 1) / 2)
          have hprev : bitLen prev ≤ (allSharpFailBdPoly Δ).eval (maxBitLen ρ) ∧
              (fstNat prev ≠ 0 → witnessAny2 ρ (sndNat prev) Δ = true) ∧
              (fstNat prev = 0 → ∀ y, y ≤ bitLen ((m + 1) / 2) →
                witnessBool2 (consEnv y ρ)
                  (fstNat (evalOPV1 f (consEnv (pairNat 0 w) (consEnv y ρ)))) φ = true) := by
            dsimp only [allSharpFailLoop] at hih
            rw [evalOPV1, tailEnv_consEnv, consEnv_zero] at hih; exact hih
          have hfst : evalOPV1 (fstOPV1 (.proj 1))
              (consEnv (m + 1) (consEnv prev (consEnv w ρ))) = fstNat prev := by
            rw [evalOPV1_fstOPV1, evalOPV1_proj, consEnv_one]
          cases hpf : fstNat prev with
          | succ q =>
              rw [evalOPV1_iteOPV1, hfst, hpf]
              simp only [Nat.succ_ne_zero, ↓reduceIte]
              rw [evalOPV1_proj, consEnv_one]
              simp only [Nat.min_def, hbd_le prev hprev.1, ↓reduceIte]
              refine ⟨hprev.1, hprev.2.1, fun h0 => by rw [hpf] at h0; cases h0⟩
          | zero =>
              let yC : OraclePV1Func (ctx + 3) := .ofPV1 (.comp bitLenFunc (fun _ => .proj 0))
              let stepCall : OraclePV1Func (ctx + 3) :=
                .comp f (Fin.cases (pairOPV1 (.zero (ctx + 3)) (.proj 2))
                  (Fin.cases yC (fun i => .proj i.succ.succ.succ)))
              let chkS : OraclePV1Func (ctx + 3) := .comp (witnessCheckOPV1 φ)
                (Fin.cases (fstOPV1 stepCall) (Fin.cases yC (fun i => .proj i.succ.succ.succ)))
              let stepElse : OraclePV1Func (ctx + 3) :=
                pairOPV1 (oneOPV1 (ctx + 3)) (.comp (.ofPV1 (trimAnyFunc2 Δ))
                  (Fin.cases (sndOPV1 stepCall) (fun i => .proj i.succ.succ.succ)))
              rw [evalOPV1_iteOPV1, hfst, hpf]; simp only [↓reduceIte]
              have hcm : evalOPV1 stepCall (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                  evalOPV1 f (consEnv (pairNat 0 w) (consEnv (bitLen (m + 1)) ρ)) := by
                dsimp only [stepCall]; rw [evalOPV1_comp_cons_tail3, evalOPV1_pairOPV1, evalOPV1_proj,
                  consEnv_two]
                simp only [yC, evalOPV1_ofPV1, evalPV1Pure_comp, evalPV1Pure_bitLenFunc,
                  evalPV1Pure_proj, consEnv_zero]
                rfl
              have hchk : evalOPV1 chkS (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                  if witnessBool2 (consEnv (bitLen (m + 1)) ρ)
                      (fstNat (evalOPV1 f (consEnv (pairNat 0 w) (consEnv (bitLen (m + 1)) ρ))))
                      φ then 1 else 0 := by
                dsimp only [chkS]; rw [evalOPV1_comp_cons_tail3, evalOPV1_fstOPV1, hcm]
                simp only [yC, evalOPV1_ofPV1, evalPV1Pure_comp, evalPV1Pure_bitLenFunc,
                  evalPV1Pure_proj, consEnv_zero]
                exact evalOPV1_witnessCheckOPV1 φ (consEnv (bitLen (m + 1)) ρ) _ hφ
              rw [evalOPV1_ite_bool hchk]
              cases hb : witnessBool2 (consEnv (bitLen (m + 1)) ρ)
                  (fstNat (evalOPV1 f (consEnv (pairNat 0 w) (consEnv (bitLen (m + 1)) ρ)))) φ with
              | true =>
                  simp only [↓reduceIte]; rw [evalOPV1_proj, consEnv_one]
                  simp only [Nat.min_def, hbd_le prev hprev.1, ↓reduceIte]
                  refine ⟨hprev.1, hprev.2.1, fun _ y hy => ?_⟩
                  rcases Decidable.em (y = bitLen (m + 1)) with rfl | hne
                  · exact hb
                  · exact hprev.2.2 hpf y (by omega)
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [evalOPV1_pairOPV1, evalOPV1_oneOPV1, evalOPV1_comp_cons_succ3,
                    evalOPV1_ofPV1, evalOPV1_sndOPV1, hcm]
                  have htr := trimAnyFunc2_spec Δ ρ
                    (sndNat (evalOPV1 f (consEnv (pairNat 0 w) (consEnv (bitLen (m + 1)) ρ))))
                  have hbl := pair_bitLen_poly_bound hbd1 htr.1
                  simp only [Nat.min_def, hbd_le _ hbl, ↓reduceIte]
                  refine ⟨hbl, fun _ => ?_, fun h0 => by simp [fstNat_pairNat] at h0⟩
                  simp only [sndNat_pairNat]; apply htr.2
                  have hhf := hf ρ (bitLen (m + 1)) w (bitLen_mono hc) hw
                  simpa only [witnessAny2, hb, Bool.false_or, witnessAny2_map_rename,
                    show (fun i : Fin ctx => consEnv (bitLen (m + 1)) ρ i.succ) = ρ from
                      funext fun _ => rfl] using hhf

private theorem consEnv_substOne {ctx : Nat} (ρ : Fin ctx → Nat) (u : PV1Term false ctx) :
    (fun i : Fin (ctx + 1) => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
  funext i; cases i using Fin.cases <;> rfl

private theorem consEnv_substZeroInPlace {ctx : Nat} (ρ : Fin ctx → Nat) (a : Nat)
    (u : PV1Term false (ctx + 1)) :
    (fun i : Fin (ctx + 1) => evalTermPure (consEnv a ρ) (substZeroInPlace u i)) =
      consEnv (evalTermPure (consEnv a ρ) u) ρ := by
  funext i; cases i using Fin.cases <;> rfl

private def s22PindBdPoly {ctx : Nat} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx)
    (Δ : List (BussForm ctx)) : PolyBound :=
  let envP := (lenPoly t.toFunc).max PolyBound.id
  let valP := ((witBoundPoly2 φ).comp envP).max (anyWitBoundPoly2 Δ)
  (((PolyBound.const 1).max valP).add ((PolyBound.const 1).max valP)).add (PolyBound.const 1)

private def s22PindLoop {ctx : Nat} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx)
    (Δ : List (BussForm ctx)) (f1 : OraclePV1Func (ctx + 1))
    (f2 : OraclePV1Func (ctx + 2)) : OraclePV1Func (ctx + 2) :=
  let chkΔ1 := .comp (witnessAny2CheckOPV1 Δ) (Fin.cases (sndOPV1 f1) (fun i => .proj i.succ))
  let brΔ1 := pairOPV1 (oneOPV1 (ctx + 1))
    (.comp (.ofPV1 (trimAnyFunc2 Δ)) (Fin.cases (sndOPV1 f1) (fun i => .proj i.succ)))
  let brφ1 := pairOPV1 (.zero (ctx + 1))
    (.comp (.ofPV1 (trimWitnessFunc2 φ))
      (Fin.cases (fstOPV1 f1) (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ))))
  let base := iteOPV1 chkΔ1 brΔ1 brφ1
  let call2 : OraclePV1Func (ctx + 3) :=
    .comp f2 (Fin.cases (pairOPV1 (sndOPV1 (.proj 1)) (.proj 2))
      (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ)))
  let chkΔ2 := .comp (witnessAny2CheckOPV1 Δ)
    (Fin.cases (sndOPV1 call2) (fun i => .proj i.succ.succ.succ))
  let brΔ2 := pairOPV1 (oneOPV1 (ctx + 3))
    (.comp (.ofPV1 (trimAnyFunc2 Δ)) (Fin.cases (sndOPV1 call2) (fun i => .proj i.succ.succ.succ)))
  let brφ2 := pairOPV1 (.zero (ctx + 3))
    (.comp (.ofPV1 (trimWitnessFunc2 φ))
      (Fin.cases (fstOPV1 call2) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ))))
  let step := iteOPV1 (fstOPV1 (.proj 1)) (.proj 1) (iteOPV1 chkΔ2 brΔ2 brφ2)
  .lrn base step step (.ofPV1 (polyBoundFunc (ctx + 2) (s22PindBdPoly φ t Δ)))

private theorem s22PindLoop_spec {ctx : Nat} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx)
    (Γ Δ : List (BussForm ctx)) (hΔ : AllSigma2b Δ)
    (f1 : OraclePV1Func (ctx + 1)) (f2 : OraclePV1Func (ctx + 2))
    (hf1 : ∀ ρ w, witnessAll2 ρ w Γ = true →
      witnessAny2 ρ (evalOPV1 f1 (consEnv w ρ)) (φ.subst (substOne zeroTerm) :: Δ) = true)
    (hf2 : ∀ ρ c w, witnessAll2 (consEnv c ρ) w
        (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)) = true →
      witnessAny2 (consEnv c ρ) (evalOPV1 f2 (consEnv w (consEnv c ρ)))
        (φ :: Δ.map (·.rename Fin.succ)) = true)
    (ρ : Fin ctx → Nat) (w : Nat) (hw : witnessAll2 ρ w Γ = true) :
    ∀ c : Nat, c ≤ evalTermPure ρ t →
      let val := evalOPV1 (s22PindLoop φ t Δ f1 f2) (consEnv c (consEnv w ρ))
      bitLen val ≤ (s22PindBdPoly φ t Δ).eval (maxBitLen ρ) ∧
      (fstNat val = 0 → witnessBool2 (consEnv c ρ) (sndNat val) φ = true) ∧
      (fstNat val ≠ 0 → witnessAny2 ρ (sndNat val) Δ = true) := by
  intro c hc
  induction c using Nat.strongRecOn with
  | ind c ih =>
      have hbd1 : bitLen 1 ≤ (PolyBound.const 1).eval (maxBitLen ρ) := by
        simp [bitLen_one, PolyBound.eval_const]
      have hzero_bl : bitLen 0 ≤ (PolyBound.const 1).eval (maxBitLen ρ) := by
        rw [bitLen_zero]; exact Nat.zero_le _
      have henvP : maxBitLen (consEnv c ρ) ≤ ((lenPoly t.toFunc).max PolyBound.id).eval (maxBitLen ρ) := by
        rw [maxBitLen_consEnv]
        exact Nat.max_le.mpr ⟨Nat.le_trans (bitLen_mono hc)
            (Nat.le_trans (by rw [← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen _ ρ)
              (PolyBound.le_eval_max_left _ _ _)),
          Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _) (PolyBound.le_eval_max_right _ _ _)⟩
      have hbd_le : ∀ z, bitLen z ≤ (s22PindBdPoly φ t Δ).eval (maxBitLen ρ) →
          z ≤ evalOPV1 (.ofPV1 (polyBoundFunc (ctx + 2) (s22PindBdPoly φ t Δ))) (consEnv c (consEnv w ρ)) :=
        fun z hz => by
          rw [evalOPV1_ofPV1]; apply le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily
          exact Nat.le_trans hz (PolyBound.eval_mono _
            (Nat.le_trans (maxBitLen_tailEnv_le (consEnv w ρ)) (maxBitLen_tailEnv_le (consEnv c (consEnv w ρ)))))
      have hphi_bd : ∀ z, bitLen z ≤ (witBoundPoly2 φ).eval (maxBitLen (consEnv c ρ)) →
          bitLen z ≤ (((witBoundPoly2 φ).comp ((lenPoly t.toFunc).max PolyBound.id)).max
            (anyWitBoundPoly2 Δ)).eval (maxBitLen ρ) := fun z hz =>
        Nat.le_trans hz (Nat.le_trans (PolyBound.eval_mono _ henvP)
          (Nat.le_trans (PolyBound.le_eval_comp _ _ _) (PolyBound.le_eval_max_left _ _ _)))
      have hdel_bd : ∀ z, bitLen z ≤ (anyWitBoundPoly2 Δ).eval (maxBitLen ρ) →
          bitLen z ≤ (((witBoundPoly2 φ).comp ((lenPoly t.toFunc).max PolyBound.id)).max
            (anyWitBoundPoly2 Δ)).eval (maxBitLen ρ) := fun z hz =>
        Nat.le_trans hz (PolyBound.le_eval_max_right _ _ _)
      cases c with
      | zero =>
          dsimp only [s22PindLoop]
          rw [evalOPV1, tailEnv_consEnv, consEnv_zero, evalLRN]
          have hchk : evalOPV1 (.comp (witnessAny2CheckOPV1 Δ)
              (Fin.cases (sndOPV1 f1) (fun i => .proj i.succ))) (consEnv w ρ) =
              if witnessAny2 ρ (sndNat (evalOPV1 f1 (consEnv w ρ))) Δ then 1 else 0 := by
            rw [evalOPV1_comp_cons_succ, evalOPV1_sndOPV1]
            exact evalOPV1_witnessAny2CheckOPV1 Δ hΔ ρ _
          have hres1 := hf1 ρ w hw
          simp only [witnessAny2, Bool.or_eq_true] at hres1
          rw [evalOPV1_ite_bool hchk]
          cases hb : witnessAny2 ρ (sndNat (evalOPV1 f1 (consEnv w ρ))) Δ with
          | true =>
              simp only [↓reduceIte, evalOPV1_pairOPV1, evalOPV1_oneOPV1, evalOPV1_comp_cons_succ,
                evalOPV1_ofPV1, evalOPV1_sndOPV1, fstNat_pairNat, sndNat_pairNat]
              have htr := trimAnyFunc2_spec Δ ρ (sndNat (evalOPV1 f1 (consEnv w ρ)))
              exact ⟨pair_bitLen_poly_bound hbd1 (hdel_bd _ htr.1),
                fun h0 => False.elim (Nat.one_ne_zero h0), fun _ => htr.2 hb⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [evalOPV1_pairOPV1, show evalOPV1 (.zero (ctx + 1)) (consEnv w ρ) = 0 from rfl,
                evalOPV1_comp_cons_tail1, evalOPV1_ofPV1, evalOPV1_fstOPV1]
              have htr := trimWitnessFunc2_spec φ (consEnv 0 ρ)
                (fstNat (evalOPV1 f1 (consEnv w ρ)))
              refine ⟨pair_bitLen_poly_bound hzero_bl (hphi_bd _ htr.1), fun _ => ?_,
                fun hne => False.elim (hne (fstNat_pairNat _ _))⟩
              simp only [sndNat_pairNat]; apply htr.2
              rcases hres1 with h | h
              · rw [witnessBool2_subst, consEnv_substOne,
                  show evalTermPure ρ zeroTerm = 0 from rfl] at h
                exact h
              · rw [hb] at h; cases h
      | succ m =>
          have hih := ih ((m + 1) / 2) (by omega) (by omega)
          dsimp only [s22PindLoop]
          rw [evalOPV1, tailEnv_consEnv, consEnv_zero, evalLRN]; simp only [ite_self]
          set prev := evalLRN _ _ _ _ ((m + 1) / 2)
          have hprev : bitLen prev ≤ (s22PindBdPoly φ t Δ).eval (maxBitLen ρ) ∧
              (fstNat prev = 0 → witnessBool2 (consEnv ((m + 1) / 2) ρ) (sndNat prev) φ = true) ∧
              (fstNat prev ≠ 0 → witnessAny2 ρ (sndNat prev) Δ = true) := by
            dsimp only [s22PindLoop] at hih
            rw [evalOPV1, tailEnv_consEnv, consEnv_zero] at hih; exact hih
          have hfst : evalOPV1 (fstOPV1 (.proj 1))
              (consEnv (m + 1) (consEnv prev (consEnv w ρ))) = fstNat prev := by
            rw [evalOPV1_fstOPV1, evalOPV1_proj, consEnv_one]
          cases hpf : fstNat prev with
          | succ q =>
              rw [evalOPV1_iteOPV1, hfst, hpf]
              simp only [Nat.succ_ne_zero, ↓reduceIte]
              rw [evalOPV1_proj, consEnv_one]
              simp only [Nat.min_def, hbd_le prev hprev.1, ↓reduceIte]
              refine ⟨hprev.1, ?_, hprev.2.2⟩
              intro h0; rw [hpf] at h0; cases h0
          | zero =>
              let call2 : OraclePV1Func (ctx + 3) :=
                .comp f2 (Fin.cases (pairOPV1 (sndOPV1 (.proj 1)) (.proj 2))
                  (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ)))
              let chkΔ2 : OraclePV1Func (ctx + 3) := .comp (witnessAny2CheckOPV1 Δ)
                (Fin.cases (sndOPV1 call2) (fun i => .proj i.succ.succ.succ))
              rw [evalOPV1_iteOPV1, hfst, hpf]; simp only [↓reduceIte]
              have hcm : evalOPV1 call2 (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                  evalOPV1 f2 (consEnv (pairNat (sndNat prev) w) (consEnv (m + 1) ρ)) := by
                dsimp only [call2]; rw [evalOPV1_comp_cons_tail3, evalOPV1_pairOPV1,
                  evalOPV1_sndOPV1, evalOPV1_proj, evalOPV1_proj, consEnv_one, consEnv_two]
                rfl
              have hres2 : witnessAny2 (consEnv (m + 1) ρ)
                  (evalOPV1 f2 (consEnv (pairNat (sndNat prev) w) (consEnv (m + 1) ρ)))
                  (φ :: Δ.map (·.rename Fin.succ)) = true := by
                apply hf2 ρ (m + 1)
                simp only [witnessAll2, fstNat_pairNat, sndNat_pairNat, witnessAll2_map_rename,
                  Bool.and_eq_true]
                refine ⟨?_, hw⟩
                rw [witnessBool2_subst, consEnv_substZeroInPlace]; exact hprev.2.1 hpf
              simp only [witnessAny2, witnessAny2_map_rename, Bool.or_eq_true] at hres2
              have hchk : evalOPV1 chkΔ2 (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                  if witnessAny2 ρ (sndNat (evalOPV1 f2
                    (consEnv (pairNat (sndNat prev) w) (consEnv (m + 1) ρ)))) Δ then 1 else 0 := by
                dsimp only [chkΔ2]; rw [evalOPV1_comp_cons_succ3, evalOPV1_sndOPV1, hcm]
                exact evalOPV1_witnessAny2CheckOPV1 Δ hΔ ρ _
              rw [evalOPV1_ite_bool hchk]
              cases hb : witnessAny2 ρ (sndNat (evalOPV1 f2
                  (consEnv (pairNat (sndNat prev) w) (consEnv (m + 1) ρ)))) Δ with
              | true =>
                  simp only [↓reduceIte]
                  rw [evalOPV1_pairOPV1, evalOPV1_oneOPV1, evalOPV1_comp_cons_succ3,
                    evalOPV1_ofPV1, evalOPV1_sndOPV1, hcm]
                  have htr := trimAnyFunc2_spec Δ ρ (sndNat (evalOPV1 f2
                    (consEnv (pairNat (sndNat prev) w) (consEnv (m + 1) ρ))))
                  have hbl := pair_bitLen_poly_bound hbd1 (hdel_bd _ htr.1)
                  simp only [Nat.min_def, hbd_le _ hbl, ↓reduceIte, fstNat_pairNat, sndNat_pairNat]
                  exact ⟨hbl, fun h0 => False.elim (Nat.one_ne_zero h0), fun _ => htr.2 hb⟩
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [evalOPV1_pairOPV1,
                    show evalOPV1 (.zero (ctx + 3))
                      (consEnv (m + 1) (consEnv prev (consEnv w ρ))) = 0 from rfl,
                    evalOPV1_comp_cons_tail3, evalOPV1_ofPV1, evalOPV1_fstOPV1, hcm,
                    evalOPV1_proj, consEnv_zero]
                  have htr := trimWitnessFunc2_spec φ (consEnv (m + 1) ρ)
                    (fstNat (evalOPV1 f2 (consEnv (pairNat (sndNat prev) w) (consEnv (m + 1) ρ))))
                  have hbl := pair_bitLen_poly_bound hzero_bl (hphi_bd _ htr.1)
                  simp only [Nat.min_def, hbd_le _ hbl, ↓reduceIte, fstNat_pairNat, sndNat_pairNat]
                  refine ⟨hbl, fun _ => ?_, fun hne => False.elim (hne (by simp [fstNat]))⟩
                  exact htr.2 (hres2.resolve_right (by simp [hb]))

private theorem witnessLeBranch_ok {ctx : Nat} (lhs rhs : PV1Term false ctx)
    (Δ : List (BussForm ctx)) (fFail fOk : OraclePV1Func (ctx + 1))
    (ρ : Fin ctx → Nat) (w : Nat)
    (hfFail : evalTermPure ρ rhs < evalTermPure ρ lhs →
      witnessAny2 ρ (evalOPV1 fFail (consEnv w ρ)) Δ = true)
    (hfOk : evalTermPure ρ lhs ≤ evalTermPure ρ rhs →
      witnessAny2 ρ (evalOPV1 fOk (consEnv w ρ)) Δ = true) :
    let leCond := .ofPV1 (.comp .leB (vec2 (.comp lhs.toFunc (fun i => .proj i.succ))
      (.comp rhs.toFunc (fun i => .proj i.succ))))
    witnessAny2 ρ (evalOPV1 (iteOPV1 leCond fOk fFail) (consEnv w ρ)) Δ = true := by
  intro leCond
  rw [evalOPV1_iteOPV1]
  have hc : evalOPV1 leCond (consEnv w ρ) =
      if evalTermPure ρ lhs ≤ evalTermPure ρ rhs then 1 else 0 := by
    simp only [leCond, evalOPV1_ofPV1, evalPV1Pure_comp, evalPV1Pure_leB, vec2_zero, vec2_one]
    change (if evalPV1Pure lhs.toFunc ρ ≤ evalPV1Pure rhs.toFunc ρ then 1 else 0) = _
    simp only [evalPV1Pure_termToFunc]
  rw [hc]
  by_cases hle : evalTermPure ρ lhs ≤ evalTermPure ρ rhs
  · simp only [hle, ↓reduceIte, Nat.one_ne_zero]; exact hfOk hle
  · have hcond0 : (if (if evalTermPure ρ lhs ≤ evalTermPure ρ rhs then (1 : Nat) else 0) = 0
        then evalOPV1 fFail (consEnv w ρ) else evalOPV1 fOk (consEnv w ρ)) =
        evalOPV1 fFail (consEnv w ρ) := by simp [hle]
    rw [hcond0]; exact hfFail (Nat.lt_of_not_le hle)

private theorem s22Witness_sigma0bAx {ctx : Nat} (Γ Δ : List (BussForm ctx)) (φ : BussForm ctx)
    (hmem : φ ∈ Δ) (h0 : IsSigma0b φ = true) (hs : ∀ ρ : Fin ctx → Nat, evalSigma0b ρ φ = true) :
    ∃ f : OraclePV1Func (ctx + 1), ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll2 ρ w Γ = true → witnessAny2 ρ (evalOPV1 f (consEnv w ρ)) Δ = true := by
  obtain ⟨fI, hfI⟩ := exists_injectMemOPV1 hmem
  refine ⟨.comp fI (Fin.cases (.ofPV1 (.comp (sigma0bWitnessFunc φ)
      (fun i => .proj i.succ))) (fun i => .proj i.succ)), fun ρ w _ => ?_⟩
  rw [evalOPV1_comp_cons_succ, evalOPV1_ofPV1]; apply hfI ρ
  rw [witnessBool2_eq_witnessBool_of_isSigma1b ρ _ (isSigma1b_of_isSigma0b h0)]
  exact witnessBool_sigma0bWitnessFunc φ h0 ρ (hs ρ)

private theorem s22Witness_exL {ctx : Nat} (bd : PV1Term false (ctx + 1))
    (φ : BussForm (ctx + 1)) (Γ Δ : List (BussForm ctx)) (head : BussForm ctx)
    (f : OraclePV1Func (ctx + 2))
    (hf : ∀ (ρ : Fin (ctx + 1) → Nat) (w : Nat),
      witnessAll2 ρ w (.le (.var 0) bd :: φ :: Γ.map (·.rename Fin.succ)) = true →
      witnessAny2 ρ (evalOPV1 f (consEnv w ρ)) (Δ.map (·.rename Fin.succ)) = true)
    (hHead : ∀ (ρ : Fin ctx → Nat) (w0 : Nat), witnessBool2 ρ w0 head = true →
      evalTermPure (consEnv (fstNat w0) ρ) (.var 0) ≤ evalTermPure (consEnv (fstNat w0) ρ) bd ∧
        witnessBool2 (consEnv (fstNat w0) ρ) (sndNat w0) φ = true) :
    ∃ g : OraclePV1Func (ctx + 1), ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll2 ρ w (head :: Γ) = true → witnessAny2 ρ (evalOPV1 g (consEnv w ρ)) Δ = true := by
  refine ⟨.comp f (Fin.cases
      (pairOPV1 (.zero (ctx + 1)) (pairOPV1 (sndOPV1 (fstOPV1 (.proj 0))) (sndOPV1 (.proj 0))))
      (Fin.cases (fstOPV1 (fstOPV1 (.proj 0))) (fun i => .proj i.succ))), fun ρ w hw => ?_⟩
  simp only [witnessAll2, Bool.and_eq_true] at hw
  obtain ⟨hle, hφ⟩ := hHead ρ (fstNat w) hw.1
  rw [evalOPV1_comp_cons_tail1]
  simp only [evalOPV1_pairOPV1, evalOPV1_fstOPV1, evalOPV1_sndOPV1, evalOPV1_proj, consEnv_zero,
    show evalOPV1 (.zero (ctx + 1)) (consEnv w ρ) = 0 from rfl]
  simpa only [witnessAny2_map_rename,
    show (fun i : Fin ctx => consEnv (fstNat (fstNat w)) ρ i.succ) = ρ from funext fun _ => rfl]
    using hf (consEnv (fstNat (fstNat w)) ρ) (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w)))
      (by simp [witnessAll2, witnessBool2, hle, hφ, witnessAll2_map_rename, hw.2])

private theorem s22Witness_exR {ctx : Nat} (rhs u : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) (exForm : BussForm ctx) (Γ Δ : List (BussForm ctx))
    (hΔ : AllSigma2b Δ) (f1 f2 : OraclePV1Func (ctx + 1))
    (hf1 : ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll2 ρ w Γ = true → witnessAny2 ρ (evalOPV1 f1 (consEnv w ρ)) (.le u rhs :: Δ) = true)
    (hf2 : ∀ (ρ : Fin ctx → Nat) (w : Nat), witnessAll2 ρ w Γ = true →
      witnessAny2 ρ (evalOPV1 f2 (consEnv w ρ)) (φ.subst (substOne u) :: Δ) = true)
    (hEx : ∀ (ρ : Fin ctx → Nat) (y : Nat), evalTermPure ρ u ≤ evalTermPure ρ rhs →
      witnessBool2 (consEnv (evalTermPure ρ u) ρ) y φ = true →
      witnessBool2 ρ (pairNat (evalTermPure ρ u) y) exForm = true) :
    ∃ g : OraclePV1Func (ctx + 1), ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll2 ρ w Γ = true → witnessAny2 ρ (evalOPV1 g (consEnv w ρ)) (exForm :: Δ) = true := by
  let chk : OraclePV1Func (ctx + 1) :=
    .comp (witnessAny2CheckOPV1 Δ) (Fin.cases (sndOPV1 f2) (fun i => .proj i.succ))
  let fOk : OraclePV1Func (ctx + 1) := iteOPV1 chk (pairOPV1 (.zero _) (sndOPV1 f2))
    (pairOPV1 (pairOPV1 (shiftOPV1 (.ofPV1 u.toFunc)) (fstOPV1 f2)) (.zero _))
  let leCond : OraclePV1Func (ctx + 1) := .ofPV1 (.comp .leB
    (vec2 (.comp u.toFunc (fun i => .proj i.succ)) (.comp rhs.toFunc (fun i => .proj i.succ))))
  refine ⟨iteOPV1 leCond fOk (pairOPV1 (.zero _) (sndOPV1 f1)), fun ρ w hw => ?_⟩
  refine witnessLeBranch_ok u rhs (exForm :: Δ) _ fOk ρ w (fun hlt => ?_) (fun hule => ?_)
  · have h1 := hf1 ρ w hw
    simp only [witnessAny2, witnessBool2, decide_eq_true_eq, Bool.or_eq_true] at h1
    simp [evalOPV1_pairOPV1, witnessAny2, sndNat_pairNat, h1.resolve_left (by omega)]
  · have hc : evalOPV1 chk (consEnv w ρ) =
        if witnessAny2 ρ (sndNat (evalOPV1 f2 (consEnv w ρ))) Δ then 1 else 0 := by
      dsimp only [chk]; rw [evalOPV1_comp_cons_succ, evalOPV1_sndOPV1]
      exact evalOPV1_witnessAny2CheckOPV1 Δ hΔ ρ _
    have h2 := hf2 ρ w hw
    simp only [witnessAny2, Bool.or_eq_true] at h2
    rw [evalOPV1_ite_bool hc]
    cases hb : witnessAny2 ρ (sndNat (evalOPV1 f2 (consEnv w ρ))) Δ with
    | true => simp [evalOPV1_pairOPV1, witnessAny2, sndNat_pairNat, hb]
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hφ := h2.resolve_right (by simp [hb])
        rw [witnessBool2_subst, consEnv_substOne] at hφ
        simp only [evalOPV1_pairOPV1, evalOPV1_shiftOPV1, evalOPV1_ofPV1,
          evalPV1Pure_termToFunc, evalOPV1_fstOPV1, show evalOPV1 (.zero (ctx + 1)) (consEnv w ρ) = 0 from rfl,
          witnessAny2, fstNat_pairNat, Bool.or_eq_true]
        exact Or.inl (hEx ρ _ hule hφ)

private theorem s22Witness_allSharpR {ctx : Nat} (t : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) (Γ Δ : List (BussForm ctx)) (hφ : IsSigma2b φ = true)
    (_ : AllSigma2b Δ) (f : OraclePV1Func (ctx + 2))
    (hf : ∀ (ρ : Fin (ctx + 1) → Nat) (w : Nat),
      witnessAll2 ρ w (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ)) = true →
      witnessAny2 ρ (evalOPV1 f (consEnv w ρ)) (φ :: Δ.map (·.rename Fin.succ)) = true) :
    ∃ g : OraclePV1Func (ctx + 1), ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll2 ρ w Γ = true → witnessAny2 ρ (evalOPV1 g (consEnv w ρ)) (.allSharp t φ :: Δ) = true := by
  let fail : OraclePV1Func (ctx + 1) := .comp (allSharpFailLoop φ Δ f)
    (Fin.cases (.ofPV1 (.comp t.toFunc (fun i => .proj i.succ))) (fun i => .proj i))
  let envP := (lenPoly t.toFunc).max PolyBound.id
  let widthMask : PV1Func false (ctx + 1) :=
    .comp (polyBoundFunc ctx ((witBoundPoly2 φ).comp envP)) (fun i => .proj i.succ)
  let stepCall : OraclePV1Func (ctx + 2) :=
    .comp f (Fin.cases (pairOPV1 (.zero (ctx + 2)) (.proj 1)) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
  let entryFn : OraclePV1Func (ctx + 2) :=
    .comp (.ofPV1 (trimWitnessFunc2 φ))
      (Fin.cases (fstOPV1 stepCall) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
  let seqArr := buildSeqOPV1Func (.ofPV1 (.comp t.toFunc (fun i => .proj i.succ))) widthMask entryFn
  refine ⟨iteOPV1 (fstOPV1 fail) (pairOPV1 (.zero _) (sndOPV1 fail)) (pairOPV1 seqArr (.zero _)),
    fun ρ w hw => ?_⟩
  have hfail_eq : evalOPV1 fail (consEnv w ρ) =
      evalOPV1 (allSharpFailLoop φ Δ f) (consEnv (evalTermPure ρ t) (consEnv w ρ)) := by
    dsimp only [fail]; rw [evalOPV1_comp_cons]; congr 1; funext j; cases j using Fin.cases with
    | zero => rw [evalOPV1_ofPV1]; change evalPV1Pure t.toFunc ρ = _; exact evalPV1Pure_termToFunc ρ t
    | succ _ => rfl
  have hspec := allSharpFailLoop_spec φ t Γ Δ hφ f
    (fun ρ' y w' hy hw' => hf (consEnv y ρ') (pairNat 0 w') (by
      have hle : evalTermPure (consEnv y ρ') (PV1Term.var 0) ≤
          bitLen (evalTermPure (consEnv y ρ') (PV1Term.rename Fin.succ t)) := by
        change y ≤ bitLen (evalTerm defaultOracleFamily (consEnv y ρ') (t.rename Fin.succ))
        rw [evalTerm_rename]; exact hy
      simp [witnessAll2, witnessBool2, hle, witnessAll2_map_rename, hw']))
    ρ w hw (evalTermPure ρ t) (Nat.le_refl _)
  cases hpf : fstNat (evalOPV1 (allSharpFailLoop φ Δ f) (consEnv (evalTermPure ρ t) (consEnv w ρ))) with
  | succ q =>
      rw [evalOPV1_iteOPV1, evalOPV1_fstOPV1, hfail_eq, hpf]
      simp only [Nat.succ_ne_zero, ↓reduceIte, evalOPV1_pairOPV1, evalOPV1_sndOPV1, hfail_eq,
        witnessAny2, sndNat_pairNat, Bool.or_eq_true]
      exact Or.inr (hspec.2.1 (by rw [hpf]; exact Nat.succ_ne_zero q))
  | zero =>
      rw [evalOPV1_iteOPV1, evalOPV1_fstOPV1, hfail_eq, hpf]
      simp only [↓reduceIte, evalOPV1_pairOPV1, witnessAny2, witnessBool2, fstNat_pairNat,
        List.all_eq_true, List.mem_range, Bool.or_eq_true]
      left; intro y hy; have hyLe : y ≤ bitLen (evalTermPure ρ t) := by omega
      have hent : ∀ z, evalOPV1 entryFn (consEnv z (consEnv w ρ)) =
          evalPV1Pure (trimWitnessFunc2 φ) (consEnv (fstNat (evalOPV1 f
            (consEnv (pairNat 0 w) (consEnv z ρ)))) (consEnv z ρ)) := fun z => by
        dsimp only [entryFn, stepCall]; rw [evalOPV1, evalOPV1_ofPV1]
        congr 1; funext j; cases j using Fin.cases with
        | zero =>
            simp only [Fin.cases_zero, evalOPV1_fstOPV1]; rw [evalOPV1]; congr 1; congr 1
            funext q; cases q using Fin.cases with
            | zero => simp only [evalOPV1_pairOPV1, Fin.cases_zero]; rfl
            | succ u =>
                cases u using Fin.cases with
                | zero => simp only [Fin.cases_succ, Fin.cases_zero]; rfl
                | succ _ => simp only [Fin.cases_succ]; rfl
        | succ u =>
            cases u using Fin.cases with
            | zero => simp only [Fin.cases_succ, Fin.cases_zero]; rfl
            | succ _ => simp only [Fin.cases_succ]; rfl
      have hfit : bitLen (evalOPV1 entryFn (consEnv y (consEnv w ρ))) ≤
          bitLen (evalPV1Pure widthMask (consEnv w ρ)) := by
        rw [hent y]; exact buildSeq_maxBitLen_fit t φ ρ hyLe (trimWitnessFunc2_spec φ (consEnv y ρ) _).1
      have hlen : evalOPV1 (.ofPV1 (.comp t.toFunc (fun i => .proj i.succ))) (consEnv w ρ) = evalTermPure ρ t := by
        rw [evalOPV1_ofPV1]; change evalPV1Pure t.toFunc ρ = _; exact evalPV1Pure_termToFunc ρ t
      rw [seqGetNat_buildSeqOPV1Func (.ofPV1 (.comp t.toFunc (fun i => .proj i.succ)))
        widthMask entryFn (consEnv w ρ) y (by rw [hlen]; exact hyLe) hfit, hent y]
      exact (trimWitnessFunc2_spec φ (consEnv y ρ) _).2 (hspec.2.2 hpf y hyLe)

/-- **Buss's (1986) `S²₂` `Σ₂ᵇ`-Witnessing into `FP^{NP}` (`OraclePV1Func`, choice-free):**
Every sequent `S22Proof Γ Δ` induces an explicit `OraclePV1Func (ctx + 1)` algorithm mapping any
`witnessAll2` witness for `Γ` to a `witnessAny2` witness for `Δ` using only bounded `npOracle`
queries. -/
theorem s22_sigma2b_witnessing_opv1 : ∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)},
    S22Proof Γ Δ →
    ∃ f : OraclePV1Func (ctx + 1),
      ∀ (ρ : Fin ctx → Nat) (w : Nat),
        witnessAll2 ρ w Γ = true → witnessAny2 ρ (evalOPV1 f (consEnv w ρ)) Δ = true := by
  intro ctx Γ Δ π
  induction π with
  | ax h1 h2 _ =>
      obtain ⟨fE, hfE⟩ := exists_extractMemOPV1 h1
      obtain ⟨fI, hfI⟩ := exists_injectMemOPV1 h2
      refine ⟨.comp fI (Fin.cases fE (fun i => .proj i.succ)), fun ρ w hw => ?_⟩
      rw [evalOPV1_comp_cons_succ]; exact hfI ρ _ (hfE ρ w hw)
  | @basicAx ctx' Γ Δ φ hax hmem =>
      exact s22Witness_sigma0bAx Γ Δ φ hmem (bussBasicAx_isSigma0b hax) (fun ρ => bussBasicAx_sound ρ hax)
  | @arithAx ctx' Γ Δ φ hax hmem =>
      exact s22Witness_sigma0bAx Γ Δ φ hmem (arithBasicAx_isSigma0b hax) (fun ρ => arithBasicAx_sound ρ hax)
  | botL h =>
      obtain ⟨fE, hfE⟩ := exists_extractMemOPV1 h
      refine ⟨.zero _, fun ρ w hw => False.elim (Bool.false_ne_true (hfE ρ w hw))⟩
  | topR h =>
      obtain ⟨fI, hfI⟩ := exists_injectMemOPV1 h
      exact ⟨.comp fI (Fin.cases (.zero _) (fun i => .proj i.succ)), fun ρ w _ => by
        rw [evalOPV1_comp_cons_succ]; exact hfI ρ 0 rfl⟩
  | weaken h1 h2 hΔ _ ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨gAll, hgAll⟩ := exists_projAllOPV1 h1
      obtain ⟨gAny, hgAny⟩ := exists_liftAnyOPV1 hΔ h2
      refine ⟨.comp gAny (Fin.cases (.comp f (Fin.cases gAll (fun i => .proj i.succ)))
        (fun i => .proj i.succ)), fun ρ w hw => ?_⟩
      rw [evalOPV1_comp_cons_succ, evalOPV1_comp_cons_succ]
      exact hgAny ρ _ (hf ρ _ (hgAll ρ w hw))
  | eqRefl t h =>
      obtain ⟨fI, hfI⟩ := exists_injectMemOPV1 h
      refine ⟨.comp fI (Fin.cases (.zero _) (fun i => .proj i.succ)), fun ρ w _ => ?_⟩
      rw [evalOPV1_comp_cons_succ]; exact hfI ρ 0 (decide_eq_true rfl)
  | eqSubst t₁ t₂ φ _ =>
      refine ⟨pairOPV1 (fstOPV1 (sndOPV1 (.proj 0))) (.zero _), fun ρ w hw => ?_⟩
      simp only [witnessAll2, Bool.and_eq_true] at hw
      have heq : evalTermPure ρ t₁ = evalTermPure ρ t₂ := of_decide_eq_true hw.1
      have hsub := hw.2.1
      rw [witnessBool2_subst, consEnv_substOne, heq] at hsub
      simp only [evalOPV1_pairOPV1, evalOPV1_fstOPV1, evalOPV1_sndOPV1, evalOPV1_proj,
        consEnv_zero, witnessAny2, fstNat_pairNat, Bool.or_eq_true]
      left; rwa [witnessBool2_subst, consEnv_substOne]
  | @negL ctx' Γ Δ φ hsp _ ih =>
      obtain ⟨f, hf⟩ := ih
      refine ⟨sndOPV1 (.comp f (Fin.cases (sndOPV1 (.proj 0)) (fun i => .proj i.succ))),
        fun ρ w hw => ?_⟩
      simp only [witnessAll2, Bool.and_eq_true] at hw
      have hneg : evalSigma1bOrPi1bBool ρ φ = false := by
        simpa only [witnessBool2, hsp, ↓reduceIte, Bool.not_eq_true'] using hw.1
      have hres := hf ρ (sndNat w) hw.2
      simp only [witnessAny2, Bool.or_eq_true] at hres
      rw [evalOPV1_sndOPV1, evalOPV1_comp_cons_succ, evalOPV1_sndOPV1, evalOPV1_proj, consEnv_zero]
      rcases hres with hφ | hΔ
      · have h2φ : IsSigma2b φ = true := by
          rcases Bool.or_eq_true_iff.mp hsp with h1 | h2
          · exact isSigma2b_of_isSigma1b h1
          · exact isSigma2b_of_isPi1b h2
        have ht := (evalSigma1bOrPi1bBool_iff_sat ρ hsp).mpr (witnessBool2_implies_sat ρ _ h2φ hφ)
        rw [hneg] at ht; cases ht
      · exact hΔ
  | @negR ctx' Γ Δ φ hsp _ ih =>
      obtain ⟨f, hf⟩ := ih
      let chk := shiftOPV1 (sigma1bOrPi1bOracleFunc φ)
      let wφ := shiftOPV1 (sigma1bOrPi1bWitnessFunc φ)
      let fCall : OraclePV1Func (ctx' + 1) :=
        .comp f (Fin.cases (pairOPV1 wφ (.proj 0)) (fun i => .proj i.succ))
      refine ⟨iteOPV1 chk (pairOPV1 (.zero _) fCall) (pairOPV1 (.zero _) (.zero _)),
        fun ρ w hw => ?_⟩
      have hchk : evalOPV1 chk (consEnv w ρ) = if evalSigma1bOrPi1bBool ρ φ then 1 else 0 := by
        rw [evalOPV1_shiftOPV1]; exact evalOPV1_sigma1bOrPi1bOracleFunc φ ρ hsp
      rw [evalOPV1_ite_bool hchk]
      cases hb : evalSigma1bOrPi1bBool ρ φ with
      | false =>
          simp [evalOPV1_pairOPV1, witnessAny2, witnessBool2, hsp, hb]
      | true =>
          simp only [↓reduceIte, evalOPV1_pairOPV1, witnessAny2, sndNat_pairNat, Bool.or_eq_true]
          right; dsimp only [fCall]
          rw [evalOPV1_comp_cons_succ, evalOPV1_pairOPV1, evalOPV1_shiftOPV1, evalOPV1_proj, consEnv_zero]
          exact hf ρ _ (by simp [witnessAll2, evalOPV1_sigma1bOrPi1bWitnessFunc φ ρ hsp
            ((evalSigma1bOrPi1bBool_iff_sat ρ hsp).mp hb), hw])
  | @conjL ctx' Γ Δ φ ψ _ ih =>
      obtain ⟨f, hf⟩ := ih
      let wNew : OraclePV1Func (ctx' + 1) :=
        pairOPV1 (fstOPV1 (fstOPV1 (.proj 0))) (pairOPV1 (sndOPV1 (fstOPV1 (.proj 0))) (sndOPV1 (.proj 0)))
      refine ⟨.comp f (Fin.cases wNew (fun i => .proj i.succ)), fun ρ w hw => ?_⟩
      simp only [witnessAll2, witnessBool2, Bool.and_eq_true] at hw
      rw [evalOPV1_comp_cons_succ]; apply hf ρ
      simp only [wNew, evalOPV1_pairOPV1, evalOPV1_fstOPV1, evalOPV1_sndOPV1, evalOPV1_proj,
        consEnv_zero, witnessAll2, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
      exact ⟨hw.1.1, hw.1.2, hw.2⟩
  | @conjR ctx' Γ Δ φ ψ hΔ _ _ ih1 ih2 =>
      obtain ⟨f1, hf1⟩ := ih1; obtain ⟨f2, hf2⟩ := ih2
      let chk1 : OraclePV1Func (ctx' + 1) :=
        .comp (witnessAny2CheckOPV1 Δ) (Fin.cases (sndOPV1 f1) (fun i => .proj i.succ))
      let chk2 : OraclePV1Func (ctx' + 1) :=
        .comp (witnessAny2CheckOPV1 Δ) (Fin.cases (sndOPV1 f2) (fun i => .proj i.succ))
      let outBoth : OraclePV1Func (ctx' + 1) := pairOPV1 (pairOPV1 (fstOPV1 f1) (fstOPV1 f2)) (.zero _)
      refine ⟨iteOPV1 chk1 (pairOPV1 (.zero _) (sndOPV1 f1))
        (iteOPV1 chk2 (pairOPV1 (.zero _) (sndOPV1 f2)) outBoth), fun ρ w hw => ?_⟩
      have hr1 := hf1 ρ w hw; have hr2 := hf2 ρ w hw
      simp only [witnessAny2, Bool.or_eq_true] at hr1 hr2
      have hc1 : evalOPV1 chk1 (consEnv w ρ) =
          if witnessAny2 ρ (sndNat (evalOPV1 f1 (consEnv w ρ))) Δ then 1 else 0 := by
        dsimp only [chk1]; rw [evalOPV1_comp_cons_succ, evalOPV1_sndOPV1]
        exact evalOPV1_witnessAny2CheckOPV1 Δ hΔ ρ _
      rw [evalOPV1_ite_bool hc1]
      cases hb1 : witnessAny2 ρ (sndNat (evalOPV1 f1 (consEnv w ρ))) Δ with
      | true => simp [evalOPV1_pairOPV1, witnessAny2, sndNat_pairNat, hb1]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hf_l : witnessBool2 ρ (fstNat (evalOPV1 f1 (consEnv w ρ))) φ = true :=
            hr1.elim id (fun h => by rw [hb1] at h; cases h)
          have hc2 : evalOPV1 chk2 (consEnv w ρ) =
              if witnessAny2 ρ (sndNat (evalOPV1 f2 (consEnv w ρ))) Δ then 1 else 0 := by
            dsimp only [chk2]; rw [evalOPV1_comp_cons_succ, evalOPV1_sndOPV1]
            exact evalOPV1_witnessAny2CheckOPV1 Δ hΔ ρ _
          rw [evalOPV1_ite_bool hc2]
          cases hb2 : witnessAny2 ρ (sndNat (evalOPV1 f2 (consEnv w ρ))) Δ with
          | true => simp [evalOPV1_pairOPV1, witnessAny2, sndNat_pairNat, hb2]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hf_r : witnessBool2 ρ (fstNat (evalOPV1 f2 (consEnv w ρ))) ψ = true :=
                hr2.elim id (fun h => by rw [hb2] at h; cases h)
              simp [outBoth, evalOPV1_pairOPV1, evalOPV1_fstOPV1, witnessAny2, witnessBool2,
                fstNat_pairNat, hf_l, hf_r]
  | @disjL ctx' Γ Δ φ ψ h1 _ _ _ ih1 ih2 =>
      obtain ⟨f1, hf1⟩ := ih1; obtain ⟨f2, hf2⟩ := ih2
      let chkφ : OraclePV1Func (ctx' + 1) :=
        .comp (witnessCheckOPV1 φ) (Fin.cases (fstOPV1 (fstOPV1 (.proj 0))) (fun i => .proj i.succ))
      let call1 : OraclePV1Func (ctx' + 1) :=
        .comp f1 (Fin.cases (pairOPV1 (fstOPV1 (fstOPV1 (.proj 0))) (sndOPV1 (.proj 0))) (fun i => .proj i.succ))
      let call2 : OraclePV1Func (ctx' + 1) :=
        .comp f2 (Fin.cases (pairOPV1 (sndOPV1 (fstOPV1 (.proj 0))) (sndOPV1 (.proj 0))) (fun i => .proj i.succ))
      refine ⟨iteOPV1 chkφ call1 call2, fun ρ w hw => ?_⟩
      simp only [witnessAll2, witnessBool2, Bool.and_eq_true, Bool.or_eq_true] at hw
      have hchk : evalOPV1 chkφ (consEnv w ρ) = if witnessBool2 ρ (fstNat (fstNat w)) φ then 1 else 0 := by
        dsimp only [chkφ]; rw [evalOPV1_comp_cons_succ, evalOPV1_fstOPV1, evalOPV1_fstOPV1, evalOPV1_proj,
          consEnv_zero]; exact evalOPV1_witnessCheckOPV1 φ ρ (fstNat (fstNat w)) h1
      rw [evalOPV1_ite_bool hchk]
      cases hb : witnessBool2 ρ (fstNat (fstNat w)) φ with
      | true =>
          simp only [↓reduceIte]; dsimp only [call1]; rw [evalOPV1_comp_cons_succ]; apply hf1 ρ
          simp [evalOPV1_pairOPV1, evalOPV1_fstOPV1, evalOPV1_sndOPV1, evalOPV1_proj, consEnv_zero,
            witnessAll2, fstNat_pairNat, sndNat_pairNat, hb, hw.2]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hψ : witnessBool2 ρ (sndNat (fstNat w)) ψ = true :=
            hw.1.elim (fun h => by rw [hb] at h; cases h) id
          dsimp only [call2]; rw [evalOPV1_comp_cons_succ]; apply hf2 ρ
          simp [evalOPV1_pairOPV1, evalOPV1_fstOPV1, evalOPV1_sndOPV1, evalOPV1_proj, consEnv_zero,
            witnessAll2, fstNat_pairNat, sndNat_pairNat, hψ, hw.2]
  | disjR _ ih =>
      obtain ⟨f, hf⟩ := ih
      refine ⟨pairOPV1 (pairOPV1 (fstOPV1 f) (fstOPV1 (sndOPV1 f))) (sndOPV1 (sndOPV1 f)), fun ρ w hw => ?_⟩
      have hres := hf ρ w hw; simp only [witnessAny2, Bool.or_eq_true] at hres
      simp only [evalOPV1_pairOPV1, evalOPV1_fstOPV1, evalOPV1_sndOPV1, witnessAny2, witnessBool2,
        fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true]
      exact hres.elim (Or.inl ∘ Or.inl) (fun h => h.elim (Or.inl ∘ Or.inr) Or.inr)
  | @implL ctx' Γ Δ φ ψ hsp _ _ ih1 ih2 =>
      obtain ⟨f1, hf1⟩ := ih1; obtain ⟨f2, hf2⟩ := ih2
      let chk := shiftOPV1 (sigma1bOrPi1bOracleFunc φ)
      let c1 := sndOPV1 (.comp f1 (Fin.cases (sndOPV1 (.proj 0)) (fun i => .proj i.succ)))
      refine ⟨iteOPV1 chk f2 c1, fun ρ w hw => ?_⟩
      simp only [witnessAll2, witnessBool2, hsp, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hw
      have hchk : evalOPV1 chk (consEnv w ρ) = if evalSigma1bOrPi1bBool ρ φ then 1 else 0 := by
        rw [evalOPV1_shiftOPV1]; exact evalOPV1_sigma1bOrPi1bOracleFunc φ ρ hsp
      rw [evalOPV1_ite_bool hchk]
      cases hb : evalSigma1bOrPi1bBool ρ φ with
      | true =>
          simp only [↓reduceIte]
          exact hf2 ρ w (by simp [witnessAll2, hw.1.elim (fun h => by rw [hb] at h; cases h) id, hw.2])
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [c1]
          rw [evalOPV1_sndOPV1, evalOPV1_comp_cons_succ, evalOPV1_sndOPV1, evalOPV1_proj, consEnv_zero]
          have hres := hf1 ρ (sndNat w) hw.2; simp only [witnessAny2, Bool.or_eq_true] at hres
          rcases hres with hφ | hΔ
          · have h2φ : IsSigma2b φ = true :=
              (Bool.or_eq_true_iff.mp hsp).elim isSigma2b_of_isSigma1b isSigma2b_of_isPi1b
            have ht := (evalSigma1bOrPi1bBool_iff_sat ρ hsp).mpr (witnessBool2_implies_sat ρ _ h2φ hφ)
            rw [hb] at ht; cases ht
          · exact hΔ
  | @implR ctx' Γ Δ φ ψ hsp _ ih =>
      obtain ⟨f, hf⟩ := ih
      let chk := shiftOPV1 (sigma1bOrPi1bOracleFunc φ)
      let wφ := shiftOPV1 (sigma1bOrPi1bWitnessFunc φ)
      let fCall : OraclePV1Func (ctx' + 1) :=
        .comp f (Fin.cases (pairOPV1 wφ (.proj 0)) (fun i => .proj i.succ))
      refine ⟨iteOPV1 chk fCall (pairOPV1 (.zero _) (.zero _)), fun ρ w hw => ?_⟩
      have hchk : evalOPV1 chk (consEnv w ρ) = if evalSigma1bOrPi1bBool ρ φ then 1 else 0 := by
        rw [evalOPV1_shiftOPV1]; exact evalOPV1_sigma1bOrPi1bOracleFunc φ ρ hsp
      rw [evalOPV1_ite_bool hchk]
      cases hb : evalSigma1bOrPi1bBool ρ φ with
      | false => simp [evalOPV1_pairOPV1, witnessAny2, witnessBool2, hsp, hb]
      | true =>
          simp only [↓reduceIte]; dsimp only [fCall]
          rw [evalOPV1_comp_cons_succ, evalOPV1_pairOPV1, evalOPV1_shiftOPV1, evalOPV1_proj, consEnv_zero]
          have hres := hf ρ (pairNat (evalOPV1 (sigma1bOrPi1bWitnessFunc φ) ρ) w)
            (by simp [witnessAll2, evalOPV1_sigma1bOrPi1bWitnessFunc φ ρ hsp
              ((evalSigma1bOrPi1bBool_iff_sat ρ hsp).mp hb), hw])
          simpa [witnessAny2, witnessBool2, hsp, hb] using hres
  | @cut ctx' Γ Δ A hA _ _ ih1 ih2 =>
      obtain ⟨f1, hf1⟩ := ih1; obtain ⟨f2, hf2⟩ := ih2
      let chkΔ : OraclePV1Func (ctx' + 1) :=
        .comp (witnessCheckOPV1 A) (Fin.cases (fstOPV1 f1) (fun i => .proj i.succ))
      let c2 : OraclePV1Func (ctx' + 1) :=
        .comp f2 (Fin.cases (pairOPV1 (fstOPV1 f1) (.proj 0)) (fun i => .proj i.succ))
      refine ⟨iteOPV1 chkΔ c2 (sndOPV1 f1), fun ρ w hw => ?_⟩
      have hr1 := hf1 ρ w hw; simp only [witnessAny2, Bool.or_eq_true] at hr1
      have hc : evalOPV1 chkΔ (consEnv w ρ) =
          if witnessBool2 ρ (fstNat (evalOPV1 f1 (consEnv w ρ))) A then 1 else 0 := by
        dsimp only [chkΔ]; rw [evalOPV1_comp_cons_succ, evalOPV1_fstOPV1]
        exact evalOPV1_witnessCheckOPV1 A ρ _ hA
      rw [evalOPV1_ite_bool hc]
      cases hb : witnessBool2 ρ (fstNat (evalOPV1 f1 (consEnv w ρ))) A with
      | true =>
          simp only [↓reduceIte]; dsimp only [c2]
          rw [evalOPV1_comp_cons_succ, evalOPV1_pairOPV1, evalOPV1_fstOPV1, evalOPV1_proj, consEnv_zero]
          exact hf2 ρ _ (by simp [witnessAll2, hb, hw])
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalOPV1_sndOPV1]
          rcases hr1 with h | h
          · rw [hb] at h; cases h
          · exact h
  | @exBL ctx' Γ Δ t φ _ ih =>
      obtain ⟨f, hf⟩ := ih
      exact s22Witness_exL (t.rename Fin.succ) φ Γ Δ (.exB t φ) f hf (fun ρ w0 hw0 => by
        simp only [witnessBool2, Bool.and_eq_true, decide_eq_true_eq] at hw0
        change fstNat w0 ≤ evalTerm defaultOracleFamily (consEnv (fstNat w0) ρ) (t.rename Fin.succ) ∧ _
        rw [evalTerm_rename]; exact hw0)
  | @exBR ctx' Γ Δ t φ u hΔ _ _ ih1 ih2 =>
      obtain ⟨f1, hf1⟩ := ih1
      obtain ⟨f2, hf2⟩ := ih2
      exact s22Witness_exR t u φ (.exB t φ) Γ Δ hΔ f1 f2 hf1 hf2 (fun _ _ hule hφ => by
        simp [witnessBool2, hule, hφ])
  | @allBL ctx' Γ Δ t φ u hp hΔ _ _ ih1 ih2 =>
      obtain ⟨f1, hf1⟩ := ih1
      obtain ⟨f2, hf2⟩ := ih2
      let wφ : OraclePV1Func (ctx' + 1) :=
        shiftOPV1 (sigma1bOrPi1bWitnessFunc (φ.subst (substOne u)))
      let fOk : OraclePV1Func (ctx' + 1) :=
        .comp f2 (Fin.cases (pairOPV1 wφ (sndOPV1 (.proj 0))) (fun i => .proj i.succ))
      let fFail : OraclePV1Func (ctx' + 1) :=
        sndOPV1 (.comp f1 (Fin.cases (sndOPV1 (.proj 0)) (fun i => .proj i.succ)))
      let leCond : OraclePV1Func (ctx' + 1) := .ofPV1 (.comp .leB
        (vec2 (.comp u.toFunc (fun i => .proj i.succ)) (.comp t.toFunc (fun i => .proj i.succ))))
      refine ⟨iteOPV1 leCond fOk fFail, fun ρ w hw => ?_⟩
      simp only [witnessAll2, Bool.and_eq_true] at hw
      refine witnessLeBranch_ok u t Δ fFail fOk ρ w (fun hlt => ?_) (fun hule => ?_)
      · have h1 := hf1 ρ (sndNat w) hw.2
        simp only [witnessAny2, witnessBool2, decide_eq_true_eq, Bool.or_eq_true] at h1
        rcases h1 with hbad | hΔ'
        · omega
        · simpa [fFail, evalOPV1_sndOPV1, evalOPV1_comp_cons_succ, evalOPV1_proj, consEnv_zero] using hΔ'
      · have hsat : Sat ρ (.allB t φ) := by
          have hw1 := hw.1
          simp only [witnessBool2, hp, ↓reduceIte, evalPi1bBool] at hw1
          exact (sat_pi1b_iff_evalBool ρ (φ := .allB t φ) hp).mpr hw1
        have hsub : Sat ρ (φ.subst (substOne u)) := by
          rw [sat_subst, consEnv_substOne]; exact hsat (evalTermPure ρ u) hule
        have hsp : IsSigma1bOrPi1b (φ.subst (substOne u)) = true :=
          isSigma1bOrPi1b_of_isPi1b (by simp [hp])
        dsimp only [fOk]; rw [evalOPV1_comp_cons_succ, evalOPV1_pairOPV1, evalOPV1_shiftOPV1]
        exact hf2 ρ _ (by simp [witnessAll2, fstNat_pairNat, sndNat_pairNat,
          evalOPV1_sigma1bOrPi1bWitnessFunc _ ρ hsp hsub, hw.2])
  | @allBR ctx' Γ Δ t φ hp _ _ ih =>
      obtain ⟨f, hf⟩ := ih
      let chk := shiftOPV1 (pi1bOracleFunc (.allB t φ))
      let wEx := shiftOPV1 (sigma1bOrPi1bWitnessFunc (.exB t (dualNeg φ)))
      let fCall := sndOPV1 (.comp f (Fin.cases (pairOPV1 (.zero _) (.proj 0))
        (Fin.cases (fstOPV1 wEx) (fun i => .proj i.succ))))
      refine ⟨iteOPV1 chk (pairOPV1 (.zero _) (.zero _)) (pairOPV1 (.zero _) fCall), fun ρ w hw => ?_⟩
      have hchk : evalOPV1 chk (consEnv w ρ) = if evalPi1bBool ρ (.allB t φ) then 1 else 0 := by
        rw [evalOPV1_shiftOPV1]; exact evalOPV1_pi1bOracleFunc (.allB t φ) ρ hp
      rw [evalOPV1_ite_bool hchk]
      cases hb : evalPi1bBool ρ (.allB t φ) with
      | true => simp [evalOPV1_pairOPV1, witnessAny2, witnessBool2, hp, hb]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalOPV1_pairOPV1, witnessAny2,
            sndNat_pairNat, Bool.or_eq_true]
          have hs1 : evalSigma1bBool ρ (.exB t (dualNeg φ)) = true := by
            simp only [evalPi1bBool, dualNeg, Bool.not_eq_false'] at hb; exact hb
          have h1 : IsSigma1b (.exB t (dualNeg φ)) = true := isSigma1b_dualNeg φ hp
          have hwEx := evalOPV1_sigma1bOrPi1bWitnessFunc (.exB t (dualNeg φ)) ρ
            (isSigma1bOrPi1b_of_isSigma1b h1) ((evalSigma1bBool_iff_sat ρ h1).mp hs1)
          simp only [witnessBool2, Bool.and_eq_true, decide_eq_true_eq] at hwEx
          let y0 := fstNat (evalOPV1 (sigma1bOrPi1bWitnessFunc (.exB t (dualNeg φ))) ρ)
          have hneg : ¬ Sat (consEnv y0 ρ) φ :=
            (sat_dualNeg_iff φ (consEnv y0 ρ) hp).mp (witnessBool2_implies_sat (consEnv y0 ρ) _
              (isSigma2b_of_isSigma1b (isSigma1b_dualNeg φ hp)) hwEx.2)
          have hle : evalTermPure (consEnv y0 ρ) (.var 0) ≤
              evalTermPure (consEnv y0 ρ) (t.rename Fin.succ) := by
            change y0 ≤ evalTerm defaultOracleFamily (consEnv y0 ρ) (t.rename Fin.succ)
            rw [evalTerm_rename]; exact hwEx.1
          dsimp only [fCall]
          rw [evalOPV1_sndOPV1, evalOPV1_comp_cons_tail1, evalOPV1_pairOPV1, evalOPV1_fstOPV1,
            evalOPV1_shiftOPV1, evalOPV1_proj, consEnv_zero,
            show evalOPV1 (.zero (ctx' + 1)) (consEnv w ρ) = 0 from rfl]
          have hres := hf (consEnv y0 ρ) (pairNat 0 w)
            (by simp [witnessAll2, witnessBool2, hle, witnessAll2_map_rename, hw])
          simp only [witnessAny2, witnessAny2_map_rename, Bool.or_eq_true] at hres
          rcases hres with hbad | hΔ'
          · exact False.elim (hneg (witnessBool2_implies_sat (consEnv y0 ρ) _
              (isSigma2b_of_isPi1b hp) hbad))
          · right; exact hΔ'
  | @exSharpL ctx' Γ Δ t φ _ ih =>
      obtain ⟨f, hf⟩ := ih
      exact s22Witness_exL (bitLenTerm (t.rename Fin.succ)) φ Γ Δ (.exSharp t φ) f hf
        (fun ρ w0 hw0 => by
          simp only [witnessBool2, Bool.and_eq_true, decide_eq_true_eq] at hw0
          rw [evalTermPure_bitLenTerm]
          change fstNat w0 ≤
            bitLen (evalTerm defaultOracleFamily (consEnv (fstNat w0) ρ) (t.rename Fin.succ)) ∧ _
          rw [evalTerm_rename]; exact hw0)
  | @exSharpR ctx' Γ Δ t φ u hΔ _ _ ih1 ih2 =>
      obtain ⟨f1, hf1⟩ := ih1
      obtain ⟨f2, hf2⟩ := ih2
      exact s22Witness_exR (bitLenTerm t) u φ (.exSharp t φ) Γ Δ hΔ f1 f2 hf1 hf2
        (fun _ _ hule hφ => by simp [witnessBool2, ← evalTermPure_bitLenTerm, hule, hφ])
  | @allSharpL ctx' Γ Δ t φ u hΔ _ _ ih1 ih2 =>
      obtain ⟨f1, hf1⟩ := ih1
      obtain ⟨f2, hf2⟩ := ih2
      let wElem : OraclePV1Func (ctx' + 1) :=
        .ofPV1 (.comp seqGetPV1Func (vec2 (fstFn (.proj 0)) (.comp u.toFunc (fun i => .proj i.succ))))
      let fOk : OraclePV1Func (ctx' + 1) :=
        .comp f2 (Fin.cases (pairOPV1 wElem (sndOPV1 (.proj 0))) (fun i => .proj i.succ))
      let fFail : OraclePV1Func (ctx' + 1) :=
        sndOPV1 (.comp f1 (Fin.cases (sndOPV1 (.proj 0)) (fun i => .proj i.succ)))
      let leCond : OraclePV1Func (ctx' + 1) := .ofPV1 (.comp .leB
        (vec2 (.comp u.toFunc (fun i => .proj i.succ)) (.comp (bitLenTerm t).toFunc (fun i => .proj i.succ))))
      refine ⟨iteOPV1 leCond fOk fFail, fun ρ w hw => ?_⟩
      simp only [witnessAll2, Bool.and_eq_true] at hw
      refine witnessLeBranch_ok u (bitLenTerm t) Δ fFail fOk ρ w (fun hlt => ?_) (fun hule => ?_)
      · have h1 := hf1 ρ (sndNat w) hw.2
        simp only [witnessAny2, witnessBool2, decide_eq_true_eq, Bool.or_eq_true] at h1
        rw [evalTermPure_bitLenTerm] at h1 hlt
        rcases h1 with hbad | hΔ'
        · omega
        · simpa [fFail, evalOPV1_sndOPV1, evalOPV1_comp_cons_succ, evalOPV1_proj, consEnv_zero] using hΔ'
      · rw [evalTermPure_bitLenTerm] at hule
        have hw1 := hw.1
        simp only [witnessBool2, List.all_eq_true, List.mem_range] at hw1
        have hElem := hw1 (evalTermPure ρ u) (by omega)
        rw [← consEnv_substOne ρ u, ← witnessBool2_subst] at hElem
        dsimp only [fOk]
        rw [evalOPV1_comp_cons_succ, evalOPV1_pairOPV1, evalOPV1_sndOPV1, evalOPV1_proj, consEnv_zero]
        have hwE : evalOPV1 wElem (consEnv w ρ) = seqGetNat (fstNat w) (evalTermPure ρ u) := by
          simp only [wElem, evalOPV1_ofPV1, evalPV1Pure_comp, evalPV1Pure_seqGetPV1Func,
            evalPV1Pure_fstFn, vec2_zero, vec2_one, evalPV1Pure_termToFunc]; rfl
        rw [hwE]; exact hf2 ρ _ (by simp [witnessAll2, hElem, hw.2])
  | @allSharpR ctx' Γ Δ t φ hφ hΔ _ ih =>
      obtain ⟨f, hf⟩ := ih
      exact s22Witness_allSharpR t φ Γ Δ hφ hΔ f hf
  | @pind ctx' Γ Δ φ t _ hΔ _ _ ih1 ih2 =>
      obtain ⟨f1, hf1⟩ := ih1
      obtain ⟨f2, hf2⟩ := ih2
      let res : OraclePV1Func (ctx' + 1) := .comp (s22PindLoop φ t Δ f1 f2)
        (Fin.cases (.ofPV1 (.comp t.toFunc (fun i => .proj i.succ))) (fun i => .proj i))
      refine ⟨iteOPV1 (fstOPV1 res) (pairOPV1 (.zero _) (sndOPV1 res))
        (pairOPV1 (sndOPV1 res) (.zero _)), fun ρ w hw => ?_⟩
      have hres_eq : evalOPV1 res (consEnv w ρ) =
          evalOPV1 (s22PindLoop φ t Δ f1 f2) (consEnv (evalTermPure ρ t) (consEnv w ρ)) := by
        dsimp only [res]; rw [evalOPV1_comp_cons]; congr 1; funext j; cases j using Fin.cases with
        | zero => rw [evalOPV1_ofPV1]; change evalPV1Pure t.toFunc ρ = _; exact evalPV1Pure_termToFunc ρ t
        | succ _ => rfl
      have hspec := s22PindLoop_spec φ t Γ Δ hΔ f1 f2 hf1
        (fun ρ' c w' hw' => hf2 (consEnv c ρ') w' hw') ρ w hw (evalTermPure ρ t) (Nat.le_refl _)
      cases hpf : fstNat (evalOPV1 (s22PindLoop φ t Δ f1 f2) (consEnv (evalTermPure ρ t) (consEnv w ρ))) with
      | zero =>
          rw [evalOPV1_iteOPV1, evalOPV1_fstOPV1, hres_eq, hpf]
          simp only [↓reduceIte, evalOPV1_pairOPV1, evalOPV1_sndOPV1, hres_eq,
            witnessAny2, fstNat_pairNat, Bool.or_eq_true]
          left; rw [witnessBool2_subst, consEnv_substOne]; exact hspec.2.1 hpf
      | succ q =>
          rw [evalOPV1_iteOPV1, evalOPV1_fstOPV1, hres_eq, hpf]
          simp only [Nat.succ_ne_zero, ↓reduceIte, evalOPV1_pairOPV1, evalOPV1_sndOPV1, hres_eq,
            witnessAny2, sndNat_pairNat, Bool.or_eq_true]
          exact Or.inr (hspec.2.2 (by rw [hpf]; exact Nat.succ_ne_zero q))
/-- **Buss's (1986) `S²₂` `Σ₂ᵇ`-Witnessing into `FP^{NP}` (`s22_sigma2b_witnessing_fpNP`):**
Every `S²₂`-provable `∀ x, ∃ y ≤ bd1(x), ∀ z ≤ bd2(y, x), φ(z, y, x)` (`φ ∈ Σ₀ᵇ`) is witnessed
by an explicit `FPNPFunc` (`OraclePV1Func 1`) function `f` executing polynomially many bounded
`NP` oracle queries `(queryPolyOPV1 f).eval (bitLen x)` and returning outputs of polynomial
bit-length `(lenPolyOPV1 f).eval (bitLen x)`. -/
theorem s22_sigma2b_witnessing_fpNP {bd1 : PV1Term false 1} {bd2 : PV1Term false 2}
    {φ : BussForm 3} (h0 : IsSigma0b φ = true)
    (hprf : S22Proof [] [.exB bd1 (.allB bd2 φ)]) :
    ∃ f : FPNPFunc,
      (∀ x : Nat,
        evalFPNP f x ≤ evalTermPure (fun _ => x) bd1 ∧
        ∀ z : Nat, z ≤ evalTermPure (consEnv (evalFPNP f x) (fun _ => x)) bd2 →
          Sat (consEnv z (consEnv (evalFPNP f x) (fun _ => x))) φ) ∧
      (∀ x : Nat, oracleQueriesOPV1 f (fun _ => x) ≤ (queryPolyOPV1 f).eval (bitLen x)) ∧
      (∀ x : Nat, bitLen (evalFPNP f x) ≤ (lenPolyOPV1 f).eval (bitLen x)) := by
  obtain ⟨g, hg⟩ := s22_sigma2b_witnessing_opv1 hprf
  let f : FPNPFunc := fstOPV1 (fstOPV1 (.comp g (Fin.cases (.zero 1) (fun i => .proj i))))
  refine ⟨f, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have hres := hg (fun _ => x) 0 rfl
    have hfg : evalFPNP f x = fstNat (fstNat (evalOPV1 g (consEnv 0 (fun _ => x)))) := by
      simp only [f, evalFPNP, evalOPV1_fstOPV1]
      congr 1; congr 1; rw [evalOPV1_comp_cons]; rfl
    rw [hfg]
    have hpiφ : IsPi1b φ = true := isPi1b_of_isSigma0b h0
    have hpi : IsPi1b (.allB bd2 φ) = true := hpiφ
    simp only [witnessAny2, witnessBool2, hpiφ, ↓reduceIte, Bool.or_false,
      Bool.and_eq_true, decide_eq_true_eq, evalPi1bBool] at hres
    exact ⟨hres.1, (sat_pi1b_iff_evalBool (consEnv _ (fun _ => x)) hpi).mpr hres.2⟩
  · simpa [maxBitLen] using oracleQueriesOPV1_poly f (fun _ => x)
  · dsimp only [evalFPNP]; simpa [maxBitLen] using evalOPV1_poly_bitLen f (fun _ => x)

/-- General `Σ₂ᵇ`-witnessing extraction in `FP^{NP}` for arbitrary `S²₂`-provable `Σ₂ᵇ`
unary formulas `ψ : BussForm 1`. -/
theorem s22_sigma2b_witnessing_general_fpNP {ψ : BussForm 1} (h2 : IsSigma2b ψ = true)
    (hprf : S22Proof [] [ψ]) :
    ∃ f : FPNPFunc,
      (∀ x : Nat, witnessBool2 (fun _ => x) (evalFPNP f x) ψ = true ∧ Sat (fun _ => x) ψ) ∧
      (∀ x : Nat, oracleQueriesOPV1 f (fun _ => x) ≤ (queryPolyOPV1 f).eval (bitLen x)) := by
  obtain ⟨g, hg⟩ := s22_sigma2b_witnessing_opv1 hprf
  let f : FPNPFunc := fstOPV1 (.comp g (Fin.cases (.zero 1) (fun i => .proj i)))
  refine ⟨f, fun x => ?_, fun x => by simpa [maxBitLen] using oracleQueriesOPV1_poly f (fun _ => x)⟩
  have hres := hg (fun _ => x) 0 rfl
  have hfg : evalFPNP f x = fstNat (evalOPV1 g (consEnv 0 (fun _ => x))) := by
    simp only [f, evalFPNP, evalOPV1_fstOPV1]; congr 1; rw [evalOPV1_comp_cons]; rfl
  rw [hfg]; simp only [witnessAny2, Bool.or_false] at hres
  exact ⟨hres, witnessBool2_implies_sat (fun _ => x) _ h2 hres⟩

end PNP.BoundedArithmeticCollapseWitnessing
