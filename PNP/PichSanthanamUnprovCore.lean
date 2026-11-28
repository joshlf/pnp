/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PV1BoundedArithmetic
import PNP.KPTStudentTeacherCore
import PNP.BoundedArithmeticCollapseKPT
import PNP.APC1ApproxCountingCore
import PNP.APC1RandomizedComplexity
import PNP.RazborovUnprovabilityCore
import PNP.ProofComplexityGeneratorsCore

/-!
# Pich–Santhanam & Krajíček–Oliveira Unprovability Core: Fixed-Function Lower Bounds, `KPT` Learning, and `APC₁`

This module develops the bounded-arithmetic witnessing and learning-from-provability core of
Pich (*Circuit lower bounds in bounded arithmetics*, APAL 166, 2015), Krajíček and Oliveira
(*Unprovability of circuit upper bounds in Cook's theory PV*, LMCS 13, 2017), and Pich and
Santhanam (*Why are proof complexity lower bounds hard?*, FOCS 2019; *Strong co-nondeterministic
circuit lower bounds for NP cannot be proved feasibly*, STOC 2021).

Whereas `PNP.RazborovUnprovabilityCore` treats generic truth-table hardness criteria (`tableLBForm`)
and relativized locality in `S¹₂` and `S²₂`, the present module formalizes **fixed-function**
worst-case, `NP`-verifier (`SAT`, `MCSP`, `Range`), circuit upper-bound, and average-case circuit
lower-bound statements directly over `PV₁` and `APC₁` (`PV₁ + dWPHP`), wired to concrete stack-`NAND`
circuit codes (`evalCircuitPV1`), `OracleCircuit` truth tables, and clocked `BinaryMachine`
transducers.

## Main Results

1. **Concrete Fixed-Function Lower-Bound, Upper-Bound, and Average-Case Statements (Section 1):**
   - Explicit `PV₁` verifiers for circuit satisfiability (`satVerPV1`), the Minimum Circuit Size
     Problem (`mcspVerPV1`, verified by Cobham limited recursion on notation over truth tables), and
     generator range membership (`rangeVerPV1`), plus the constant-`1` circuit code `oneCircuitCode`.
   - Fixed-function worst-case (`lbTargetQF`), `NP`-language (`npLbTargetQF`), Krajíček–Oliveira
     circuit upper-bound (`ubTargetQF`, `circuitUBForm`), and cover-refuting / surjection-certified
     average-case (`avgLbCoverTargetQF`, `avgLbOntoForm`, `avgLbProbForm`) lower-bound formulas
     across `PV₁`, `S¹₂(Π₁ᵇ)`, `APC₁` (`APC1Proof`), and `PV1APC1Proof`, together with syntactic
     `APC₁` derivations (`apc1_avgLbOnto_refutes_cover` and `apc1_avgLbOnto_implies_circuitLB`) via
     Jeřábek's counting sandwich.
2. **Pich–Santhanam & Krajíček–Oliveira `KPT` Interactive Learning / Reconstruction (Section 2):**
   - Packaging `O(1)`-round `PV₁` / clocked `BinaryMachine` interactive learners and counterexample
     finders (`PV1LearningStudent`, `PV1EQCircuitLearner`).
   - `pv1_lb_extracts_counterexample_student`: `PV₁` proofs of fixed-function worst-case lower
     bounds extract deterministic polynomial-time refuters winning `CircuitRefuterGame`.
   - `pv1_np_lb_extracts_kpt_learning_student` and `pv1_range_lb_extracts_kpt_avoid_student`:
     `PV₁` (`PV1KPTProof`) proofs of fixed `NP` circuit lower bounds (`SAT`, `MCSP`, `Range`)
     extract `O(1)`-round Students that refute small circuits against honest witness Teachers,
     autonomously refute self-certifying `(C, W)` pairs in polynomial time without external
     queries, and extract interactive range-avoidance solvers on `Range(g)` at `oneCircuitCode`.
   - `krajicek_oliveira_pv1_ub_extracts_eq_learner` and
     `krajicek_oliveira_unprovability_of_circuit_ub`: `PV₁` / `S¹₂(Π₁ᵇ)` proofs of circuit upper
     bounds extract `O(1)`-round equivalence-query learners, so small-circuit functions that resist
     constant-round polynomial-time equivalence-query learning have `PV₁`-unprovable upper bounds.
3. **Lifted `APC₁` (`PV₁ + dWPHP`) Randomized & `KPT` Witnessing (Section 3):**
   - Explicit `rWPHP` witness density (`rwphp_good_count_ge_half`) and structural
     witness extraction over `PV₁ + PIND + dWPHP` (`PV1DWPHPProof` and `PV1DWPHPKPTProof`),
     extracting polynomial-time randomized `PV₁` (`BMPolyTimeFn`) refuters and `O(1)`-round
     randomized `KPT` learning students on flat uniform coin cubes with exact counting success
     probability `≥ 2 ^ (-D)` (`apc1_dwphp_randomized_witnessing`,
     `apc1_dwphp_kpt_student_witnessing`), exponential amplification to `1 - 2 ^ (-t)`, and
     standard-model Nisan–Wigderson approximate-counting bridges.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PichSanthanamUnprov

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination
open PNP.KPTStudentTeacherAndT12PLS (PV1KPTProof PV1StudentStrategy kpt_pv1_extracts_bm_student
  kpt_pv1_student_teacher_witnessing decodeNatVec natToBits evalQFPure evalQF_pure_irrel
  evalTerm_pure_irrel liftRen2 evalQF_weakenTarget2 pindFailPointTerm
  evalQF_pindFailPointTerm substWitEigen evalQF_substWitEigen)
open PNP.BoundedArithmeticCollapseKPT
open PNP.APC1ApproxCounting
open PNP.RazborovUnprovability

@[simp] private theorem kpt_evalTermPure_eq {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term false ctx) :
    PNP.KPTStudentTeacherAndT12PLS.evalTermPure ρ t = evalTermPure ρ t := rfl

/-! ## Section 1: Concrete Verifiers and Fixed-Function Lower/Upper-Bound Statements in `PV₁` & `APC₁` -/

/-- Stack-`NAND` circuit code `5` (binary `101`): pushes `¬ x₀`, advances the wire address to `1`,
and pushes `NAND(x₀, ¬ x₀) = 1`, computing the constant-`1` Boolean function on every input. -/
def oneCircuitCode : Nat := 5

/-- `oneCircuitCode` evaluates to `1` on every natural-number input `x`. -/
theorem evalCircuitNat_oneCircuitCode (x : Nat) : evalCircuitNat oneCircuitCode x = 1 := by
  have h5 : circState x 5 = circStep 1 (circState x 2) := circState_bit x 5 (by decide)
  have h2 : circState x 2 = circStep 0 (circState x 1) := circState_bit x 2 (by decide)
  have h1 : circState x 1 = circStep 1 (circState x 0) := circState_bit x 1 (by decide)
  unfold evalCircuitNat oneCircuitCode
  rw [h5, h2, h1, circState_zero]
  simp only [circStep, nandBit, bitAt, Nat.pow_zero, Nat.div_one, Nat.pow_one,
    Nat.one_ne_zero, Nat.zero_add, ↓reduceIte]
  split_ifs <;> omega

/-- Pure `PV₁` equality test `(x, y) ↦ if x = y then 1 else 0`, wrapping `.eqB`. -/
def eqBitPV1 : PV1Func false 2 := .eqB

/-- `eqBitPV1` outputs `1` when its arguments are equal and `0` otherwise. -/
theorem evalPV1Pure_eqBitPV1 (xs : Fin 2 → Nat) :
    evalPV1Pure eqBitPV1 xs = if xs 0 = xs 1 then 1 else 0 := rfl

/-- Explicit `PV₁` verifier for circuit satisfiability (`SAT`): `(C, x) ↦ evalCircuitNat C x`. -/
abbrev satVerPV1 : PV1Func false 2 := evalCircuitPV1

/-- Correctness of `satVerPV1`: `verFn satVerPV1 C x` equals `evalCircuitNat C x`. -/
theorem verFn_satVerPV1 (C x : Nat) : verFn satVerPV1 C x = evalCircuitNat C x := by
  simp only [verFn, satVerPV1, evalPV1Pure_evalCircuitPV1, vec2_zero, vec2_one]

/-- Step function for the Cobham `.lrn` truth-table agreement loop on `(cur, prev, T, C)`:
at recursion prefix `cur`, checks `prev ≠ 0` and `evalCircuitNat C |cur / 2| = bitAt T |cur / 2|`. -/
def mcspStepPV1 : PV1Func false 4 :=
  let z : PV1Func false 4 := .comp bitLenFunc (fun _ => .comp .half (fun _ => .proj 0))
  let cVal : PV1Func false 4 := .comp evalCircuitPV1 (vec2 (.proj 3) z)
  let tVal : PV1Func false 4 :=
    .comp modPow2Func (vec2 (.comp shrFunc (vec2 (.proj 2) z)) (onePV1 4))
  iteFn (.proj 1) (iteFn (.comp eqBitPV1 (vec2 cVal tVal)) (onePV1 4) (.zero 4)) (.zero 4)

/-- `mcspStepPV1` evaluates to `1` iff the prefix flag `prev` is nonzero and `C` agrees with bit
`|cur / 2|` of `T`. -/
theorem evalPV1Pure_mcspStepPV1 (cur prev T C : Nat) :
    evalPV1Pure mcspStepPV1 (consEnv cur (consEnv prev (vec2 T C))) =
      if prev ≠ 0 ∧ evalCircuitNat C (bitLen (cur / 2)) = bitAt T (bitLen (cur / 2))
      then 1 else 0 := by
  have h0 : consEnv cur (consEnv prev (vec2 T C)) 0 = cur := rfl
  have h1 : consEnv cur (consEnv prev (vec2 T C)) 1 = prev := rfl
  have h2 : consEnv cur (consEnv prev (vec2 T C)) 2 = T := rfl
  have h3 : consEnv cur (consEnv prev (vec2 T C)) 3 = C := rfl
  simp only [mcspStepPV1, evalPV1Pure_iteFn, evalPV1Pure_comp, evalPV1Pure_eqBitPV1,
    evalPV1Pure_evalCircuitPV1, evalPV1Pure_modPow2Func, evalPV1Pure_shrFunc,
    evalPV1Pure_bitLenFunc, evalPV1Pure_half, evalPV1Pure_onePV1, evalPV1Pure_zero,
    evalPV1Pure_proj, vec2_zero, vec2_one, h0, h1, h2, h3, Nat.pow_one, bitAt]
  by_cases hp : prev = 0
  · simp [hp]
  · by_cases he : evalCircuitNat C (bitLen (cur / 2)) = T / 2 ^ bitLen (cur / 2) % 2 <;>
      simp [hp, he]

/-- Cobham `.lrn` truth-table checker `(mask, T, C) ↦ 1` iff `evalCircuitNat C z = bitAt T z`
for all `z < bitLen mask`. -/
def mcspLoopPV1 : PV1Func false 3 :=
  .lrn (onePV1 2) mcspStepPV1 mcspStepPV1 (onePV1 3)

private theorem evalLRN_mcspLoop (T C : Nat) : ∀ mask : Nat,
    evalLRN (evalPV1Pure (onePV1 2) (vec2 T C))
      (fun cur prev => evalPV1Pure mcspStepPV1 (consEnv cur (consEnv prev (vec2 T C))))
      (fun cur prev => evalPV1Pure mcspStepPV1 (consEnv cur (consEnv prev (vec2 T C))))
      (fun cur => evalPV1Pure (onePV1 3) (consEnv cur (vec2 T C))) mask =
      if ∀ z : Nat, z < bitLen mask → evalCircuitNat C z = bitAt T z then 1 else 0 := by
  intro mask
  induction mask using Nat.strongRecOn with
  | ind mask ih =>
      cases mask with
      | zero =>
          rw [evalLRN, evalPV1Pure_onePV1, bitLen_zero]
          have hvac : ∀ z < 0, evalCircuitNat C z = bitAt T z :=
            fun _ h => absurd h (Nat.not_lt_zero _)
          exact (ite_eq_left_iff.mpr fun h => absurd hvac h).symm
      | succ m =>
          have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
          let prev := if ∀ z < bitLen ((m + 1) / 2), evalCircuitNat C z = bitAt T z then 1 else 0
          have hraw : evalPV1Pure mcspStepPV1 (consEnv (m + 1) (consEnv prev (vec2 T C))) =
              if ∀ z < bitLen ((m + 1) / 2) + 1, evalCircuitNat C z = bitAt T z then 1 else 0 := by
            rw [evalPV1Pure_mcspStepPV1]
            by_cases hall : ∀ z < bitLen ((m + 1) / 2), evalCircuitNat C z = bitAt T z
            · have hp : prev ≠ 0 := by
                have hp1 : prev = 1 := ite_eq_left_iff.mpr fun h => absurd hall h
                rw [hp1]; exact Nat.one_ne_zero
              by_cases htop : evalCircuitNat C (bitLen ((m + 1) / 2)) = bitAt T (bitLen ((m + 1) / 2))
              · have hfull : ∀ z < bitLen ((m + 1) / 2) + 1, evalCircuitNat C z = bitAt T z := by
                  intro z hz
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | rfl
                  · exact hall z hlt
                  · exact htop
                rw [ite_eq_left_iff.mpr fun h => absurd ⟨hp, htop⟩ h,
                  ite_eq_left_iff.mpr fun h => absurd hfull h]
              · have hnfull : ¬ ∀ z < bitLen ((m + 1) / 2) + 1, evalCircuitNat C z = bitAt T z :=
                  fun hf => htop (hf _ (Nat.lt_succ_self _))
                rw [ite_eq_right_iff.mpr fun h => absurd h.2 htop,
                  ite_eq_right_iff.mpr fun h => absurd h hnfull]
            · have hp : ¬ prev ≠ 0 := by
                have hp0 : prev = 0 := ite_eq_right_iff.mpr fun h => absurd h hall
                rw [hp0]; exact not_not.mpr rfl
              have hnfull : ¬ ∀ z < bitLen ((m + 1) / 2) + 1, evalCircuitNat C z = bitAt T z :=
                fun hf => hall fun z hz => hf z (Nat.lt_succ_of_lt hz)
              rw [ite_eq_right_iff.mpr fun h => absurd h.1 hp,
                ite_eq_right_iff.mpr fun h => absurd h hnfull]
          rw [evalLRN, ih ((m + 1) / 2) (by omega), bitLen_pos hne]
          change Nat.min (if (m + 1) % 2 = 0 then
              evalPV1Pure mcspStepPV1 (consEnv (m + 1) (consEnv prev (vec2 T C)))
            else evalPV1Pure mcspStepPV1 (consEnv (m + 1) (consEnv prev (vec2 T C))))
            (evalPV1Pure (onePV1 3) (consEnv (m + 1) (vec2 T C))) = _
          rw [ite_self, hraw, evalPV1Pure_onePV1]
          apply Nat.min_eq_left
          split_ifs <;> omega

/-- Exact specification of `mcspLoopPV1`: it outputs `1` iff `C` computes the first `bitLen mask`
bits of the truth table `T`, and `0` otherwise. -/
theorem evalPV1Pure_mcspLoopPV1 (mask T C : Nat) :
    evalPV1Pure mcspLoopPV1 (consEnv mask (vec2 T C)) =
      if ∀ z : Nat, z < bitLen mask → evalCircuitNat C z = bitAt T z then 1 else 0 := by
  rw [mcspLoopPV1, evalPV1Pure_lrn]
  have htail : tailEnv (consEnv mask (vec2 T C)) = vec2 T C := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => rw [Subsingleton.elim j 0]; rfl
  rw [htail, consEnv_zero]
  exact evalLRN_mcspLoop T C mask

/-- **Genuine `PV₁` `NP`-verifier for `MCSP` (`mcspVerPV1`):** on instance `inst = pairNat mask T`
(presenting table length `K = bitLen mask` in unary via `mask`, e.g. `mask = onesWord (2 ^ m)`,
and truth table `T`) and witness circuit code `C`, verifies
`∀ z < bitLen mask, evalCircuitNat C z = bitAt T z` (with circuit size `C ≤ witBd` checked by the
enclosing `NP` witness bound). -/
def mcspVerPV1 : PV1Func false 2 :=
  .comp mcspLoopPV1
    (Fin.cases (fstFn (.proj 0)) (Fin.cases (sndFn (.proj 0)) (fun _ => .proj 1)))

/-- **Adequacy of `mcspVerPV1`:** `verFn mcspVerPV1 (pairNat mask T) C ≠ 0` holds if and only if
the circuit coded by `C` computes all `bitLen mask` entries of the truth table `T`. -/
theorem verFn_mcspVerPV1_iff (mask T C : Nat) :
    verFn mcspVerPV1 (pairNat mask T) C ≠ 0 ↔
      ∀ z : Nat, z < bitLen mask → evalCircuitNat C z = bitAt T z := by
  have henv : (fun i : Fin 3 =>
      evalPV1Pure
        (Fin.cases (fstFn (.proj 0)) (Fin.cases (sndFn (.proj 0)) (fun _ => .proj 1)) i)
        (vec2 (pairNat mask T) C)) = consEnv mask (vec2 T C) := by
    funext i; cases i using Fin.cases with
    | zero =>
        change evalPV1Pure (fstFn (.proj 0)) (vec2 (pairNat mask T) C) = mask
        simp [evalPV1Pure_fstFn, evalPV1Pure_proj, vec2_zero, fstNat_pairNat]
    | succ j =>
        cases j using Fin.cases with
        | zero =>
            change evalPV1Pure (sndFn (.proj 0)) (vec2 (pairNat mask T) C) = T
            simp [evalPV1Pure_sndFn, evalPV1Pure_proj, vec2_zero, sndNat_pairNat]
        | succ k =>
            rw [Subsingleton.elim k 0]
            change evalPV1Pure (.proj 1) (vec2 (pairNat mask T) C) = C
            simp [evalPV1Pure_proj, vec2_one]
  simp only [verFn, mcspVerPV1, evalPV1Pure_comp, henv, evalPV1Pure_mcspLoopPV1]
  by_cases h : ∀ z < bitLen mask, evalCircuitNat C z = bitAt T z <;> simp [h]

/-- **Genuine `PV₁` `NP`-verifier for generator range membership `Range(g)`:** given a unary `PV₁`
generator `g`, accepts `(y, x)` iff `g(x) = y`. -/
def rangeVerPV1 (g : PV1Func false 1) : PV1Func false 2 :=
  .comp eqBitPV1 (vec2 (.comp g (fun _ => .proj 1)) (.proj 0))

/-- **Adequacy of `rangeVerPV1`:** `verFn (rangeVerPV1 g) y x ≠ 0` iff `g(x) = y`. -/
theorem verFn_rangeVerPV1_iff (g : PV1Func false 1) (y x : Nat) :
    verFn (rangeVerPV1 g) y x ≠ 0 ↔ evalPV1Pure g (fun _ => x) = y := by
  simp only [verFn, rangeVerPV1, evalPV1Pure_comp, evalPV1Pure_eqBitPV1, evalPV1Pure_proj,
    vec2_zero, vec2_one]
  by_cases h : evalPV1Pure g (fun _ => x) = y <;> simp [h]

/-! ### Fixed-Function Lower-Bound, Upper-Bound, and Average-Case Formulas -/

/-- Quantifier-free `PV₁` matrix `lbTargetQF f sizeBd` in context `(x, u)` (`u = pairNat N C`)
stating the fixed-function worst-case circuit lower bound: if `C ≤ sizeBd(N)`, then `x ≤ N` and
`evalCircuitNat C x ≠ f(x)`. -/
def lbTargetQF (f sizeBd : PV1Func false 1) : PV1QFFormula false 2 :=
  .impl (.le (sndT (.var 1)) (app1T sizeBd (fstT (.var 1))))
    (.conj (.le (.var 0) (fstT (.var 1)))
      (.neg (.eq (circT (sndT (.var 1)) (.var 0)) (app1T f (.var 0)))))

/-- Semantic reading of `lbTargetQF`: on `u = pairNat N C`, `x` witnesses `lbTargetQF` iff
`C ≤ sizeBd(N)` implies `x ≤ N` and `C(x) ≠ f(x)`. -/
theorem evalQFPure_lbTargetQF_iff (f sizeBd : PV1Func false 1) (x N C : Nat) :
    evalQFPure (consEnv x (fun _ => pairNat N C)) (lbTargetQF f sizeBd) = true ↔
      (C ≤ evalPV1Pure sizeBd (fun _ => N) →
        x ≤ N ∧ evalCircuitNat C x ≠ evalPV1Pure f (fun _ => x)) := by
  simp only [lbTargetQF, evalQFPure, evalQF_pure_irrel, evalQF, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    evalTerm_pure_irrel, kpt_evalTermPure_eq, evalTermPure_sndT, evalTermPure_fstT,
    evalTermPure_app1T, evalTermPure_circT, evalTermPure_var, consEnv_zero, consEnv_const_one,
    fstNat_pairNat, sndNat_pairNat]
  constructor
  · intro h hC
    rcases h with hgt | hok
    · exact absurd hC hgt
    · exact hok
  · intro h
    by_cases hC : C ≤ evalPV1Pure sizeBd (fun _ => N)
    · exact Or.inr (h hC)
    · exact Or.inl hC

/-- Quantifier-free `PV₁` `KPT` matrix `npLbTargetQF ver witBd sizeBd` in context `(z, y, u)`
(`u = pairNat N C`, `y = pairNat x w`, `z` = challenge witness) stating the fixed `NP`-language
circuit lower bound for `L_ver = {x | ∃ w ≤ witBd(N), ver(x, w) ≠ 0}`: if `C ≤ sizeBd(N)`, then
`x ≤ N` and either `C` makes a false positive at `x` (`z ≤ witBd(N) → ver(x, z) = 0`) or `C`
makes a false negative at `x` (`w ≤ witBd(N) ∧ ver(x, w) ≠ 0`). -/
def npLbTargetQF (ver : PV1Func false 2) (witBd sizeBd : PV1Func false 1) :
    PV1QFFormula false 3 :=
  let u : PV1Term false 3 := .var 2
  let y : PV1Term false 3 := .var 1
  let z : PV1Term false 3 := .var 0
  let N : PV1Term false 3 := fstT u
  let C : PV1Term false 3 := sndT u
  let x : PV1Term false 3 := fstT y
  let w : PV1Term false 3 := sndT y
  .impl (.le C (app1T sizeBd N))
    (.conj (.le x N)
      (.disj
        (.conj (.neg (.eq (circT C x) zeroTerm))
          (.impl (.le z (app1T witBd N)) (.eq (app2T ver x z) zeroTerm)))
        (.conj (.eq (circT C x) zeroTerm)
          (.conj (.le w (app1T witBd N)) (.neg (.eq (app2T ver x w) zeroTerm))))))

/-- Pointwise evaluation characterization of `npLbTargetQF`. -/
theorem evalQFPure_npLbTargetQF_iff (ver : PV1Func false 2) (witBd sizeBd : PV1Func false 1)
    (z y N C : Nat) :
    evalQFPure (consEnv z (consEnv y (fun _ => pairNat N C)))
        (npLbTargetQF ver witBd sizeBd) = true ↔
      (C ≤ evalPV1Pure sizeBd (fun _ => N) →
        fstNat y ≤ N ∧
          ((evalCircuitNat C (fstNat y) ≠ 0 ∧
              (z ≤ evalPV1Pure witBd (fun _ => N) → verFn ver (fstNat y) z = 0)) ∨
            (evalCircuitNat C (fstNat y) = 0 ∧ sndNat y ≤ evalPV1Pure witBd (fun _ => N) ∧
              verFn ver (fstNat y) (sndNat y) ≠ 0))) := by
  have hz0 : evalTermPure (consEnv z (consEnv y (fun _ => pairNat N C)))
      (zeroTerm : PV1Term false 3) = 0 := rfl
  simp only [npLbTargetQF, evalQFPure, evalQF_pure_irrel, evalQF, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    evalTerm_pure_irrel, kpt_evalTermPure_eq, evalTermPure_sndT, evalTermPure_fstT,
    evalTermPure_app1T, evalTermPure_app2T, evalTermPure_circT, evalTermPure_var, consEnv_zero,
    consEnv_consEnv_one, consEnv_consEnv_const_two, fstNat_pairNat, sndNat_pairNat,
    hz0, verFn]
  constructor
  · intro h hC
    rcases h with hnc | ⟨hx, hdisj⟩
    · exact absurd hC hnc
    · refine ⟨hx, ?_⟩
      rcases hdisj with ⟨hne, himp⟩ | hfn
      · exact Or.inl ⟨hne, fun hz => himp.resolve_left (not_not.mpr hz)⟩
      · exact Or.inr hfn
  · intro h
    by_cases hC : C ≤ evalPV1Pure sizeBd (fun _ => N)
    · obtain ⟨hx, hdisj⟩ := h hC
      refine Or.inr ⟨hx, ?_⟩
      rcases hdisj with ⟨hne, hzimp⟩ | hfn
      · refine Or.inl ⟨hne, ?_⟩
        by_cases hz : z ≤ evalPV1Pure witBd (fun _ => N)
        · exact Or.inr (hzimp hz)
        · exact Or.inl hz
      · exact Or.inr hfn
    · exact Or.inl hC

/-- Semantic reading of `npLbTargetQF`: universal validity in `z` at `(y, pairNat N C)` is
equivalent to a genuine `NPCircuitError` at `(fstNat y, sndNat y)`. -/
theorem forall_evalQFPure_npLbTargetQF_iff (ver : PV1Func false 2)
    (witBd sizeBd : PV1Func false 1) (y N C : Nat) :
    (∀ z : Nat, evalQFPure (consEnv z (consEnv y (fun _ => pairNat N C)))
        (npLbTargetQF ver witBd sizeBd) = true) ↔
      (C ≤ evalPV1Pure sizeBd (fun _ => N) →
        fstNat y ≤ N ∧
          NPCircuitError (verFn ver) (evalPV1Pure witBd (fun _ => N)) C (fstNat y) (sndNat y)) := by
  constructor
  · intro hall hC
    have h0 := (evalQFPure_npLbTargetQF_iff ver witBd sizeBd 0 y N C).mp (hall 0) hC
    refine ⟨h0.1, npCircuitError_of_forall_challenges (verFn ver) _ C _ _ fun z hz => ?_⟩
    rcases ((evalQFPure_npLbTargetQF_iff ver witBd sizeBd z y N C).mp (hall z) hC).2 with
        ⟨hne, hzimp⟩ | hfn
    · exact Or.inl ⟨hne, hzimp hz⟩
    · exact Or.inr hfn
  · intro herr z
    refine (evalQFPure_npLbTargetQF_iff ver witBd sizeBd z y N C).mpr fun hC => ?_
    obtain ⟨hx, he⟩ := herr hC
    refine ⟨hx, ?_⟩
    rcases he with ⟨hne, hno⟩ | hfn
    · exact Or.inl ⟨hne, fun hz => hno z hz⟩
    · exact Or.inr hfn

/-- Quantifier-free `PV₁` `KPT` matrix `ubTargetQF f sizeBd` (Krajíček–Oliveira 2017) in context
`(x, C, N)`: `C ≤ sizeBd(N) ∧ (x ≤ N → evalCircuitNat C x = f(x))`. Its `∀ N ∃ C ∀ x` closure
states that `f` has circuits of code at most `sizeBd(N)` on `[0, N]`. -/
def ubTargetQF (f sizeBd : PV1Func false 1) : PV1QFFormula false 3 :=
  .conj (.le (.var 1) (app1T sizeBd (.var 2)))
    (.impl (.le (.var 0) (.var 2))
      (.eq (circT (.var 1) (.var 0)) (app1T f (.var 0))))

/-- Semantic reading of `ubTargetQF`: `evalQFPure` holds at `(x, C, N)` iff `C ≤ sizeBd(N)` and
`x ≤ N → C(x) = f(x)`. -/
theorem evalQFPure_ubTargetQF_iff (f sizeBd : PV1Func false 1) (x C N : Nat) :
    evalQFPure (consEnv x (consEnv C (fun _ => N))) (ubTargetQF f sizeBd) = true ↔
      C ≤ evalPV1Pure sizeBd (fun _ => N) ∧
        (x ≤ N → evalCircuitNat C x = evalPV1Pure f (fun _ => x)) := by
  simp only [ubTargetQF, evalQFPure, evalQF_pure_irrel, evalQF, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    evalTerm_pure_irrel, kpt_evalTermPure_eq, evalTermPure_app1T, evalTermPure_circT,
    evalTermPure_var, consEnv_zero, consEnv_consEnv_one, consEnv_consEnv_const_two]
  exact and_congr_right fun _ =>
    ⟨fun h hx => h.resolve_left (not_not.mpr hx),
      fun h => by by_cases hx : x ≤ N; exact Or.inr (h hx); exact Or.inl hx⟩

/-- Bounded-arithmetic `Σ₂ᵇ` sentence `circuitUBForm f sizeBd` (Krajíček–Oliveira 2017) in free
variable `N`: `∃ C ≤ sizeBd(N), ∀ x ≤ N, evalCircuitNat C x = f(x)`. -/
def circuitUBForm (f sizeBd : PV1Func false 1) : BussForm 1 :=
  .exB (app1T sizeBd (.var 0))
    (.allB (.var 1) (.eq (circT (.var 1) (.var 0)) (app1T f (.var 0))))

/-- The matrix of `circuitUBForm` is quantifier-free (`IsSigma0b`), so `circuitUBForm` is a
valid `S12KPTProof` (`∃∀`) formula. -/
theorem circuitUBMatrix_isSigma0b (f : PV1Func false 1) :
    IsSigma0b (BussForm.eq (circT (.var 1) (.var 0)) (app1T f (.var 0)) : BussForm 3) = true :=
  rfl

/-- Standard-model reading of `circuitUBForm f sizeBd`. -/
theorem sat_circuitUBForm_iff (f sizeBd : PV1Func false 1) (N : Nat) :
    Sat (fun _ => N) (circuitUBForm f sizeBd) ↔
      ∃ C : Nat, C ≤ evalPV1Pure sizeBd (fun _ => N) ∧
        ∀ x : Nat, x ≤ N → evalCircuitNat C x = evalPV1Pure f (fun _ => x) := by
  simp only [circuitUBForm, Sat, evalTermPure_app1T, evalTermPure_circT, evalTermPure_var,
    consEnv_zero, consEnv_consEnv_one, consEnv_const_one]

/-- **Fixed-function average-case lower-bound `KPT` matrix (`avgLbCoverTargetQF`)** in context
`(u_idx, x, p)` where `p = pairNat (pairNat N C) E`: if `C ≤ sizeBd(N)`, then `x ≤ N`,
`evalCircuitNat C x ≠ f(x)`, and for every error-pool index `u_idx < errCap(N)` the candidate
error enumerator `enumFn(E, u_idx)` misses `x`. When `errCap = 0` this reduces to `lbTargetQF`;
for positive `errCap(N)` it expresses in open `PV₁` that `{x ≤ N : C(x) ≠ f(x)}` cannot be
covered by `[0, errCap(N))` under `enumFn(E, ·)`. -/
def avgLbCoverTargetQF (f sizeBd errCap : PV1Func false 1) (enumFn : PV1Func false 2) :
    PV1QFFormula false 3 :=
  let p : PV1Term false 3 := .var 2
  let x : PV1Term false 3 := .var 1
  let uIdx : PV1Term false 3 := .var 0
  let N : PV1Term false 3 := fstT (fstT p)
  let C : PV1Term false 3 := sndT (fstT p)
  let E : PV1Term false 3 := sndT p
  .impl (.le C (app1T sizeBd N))
    (.conj (.le x N)
      (.conj (.neg (.eq (circT C x) (app1T f x)))
        (.impl (.neg (.le (app1T errCap N) uIdx))
          (.neg (.eq (app2T enumFn E uIdx) x)))))

/-- Pointwise evaluation characterization of `avgLbCoverTargetQF`. -/
theorem evalQFPure_avgLbCoverTargetQF_iff (f sizeBd errCap : PV1Func false 1)
    (enumFn : PV1Func false 2) (u x N C E : Nat) :
    evalQFPure (consEnv u (consEnv x (fun _ => pairNat (pairNat N C) E)))
        (avgLbCoverTargetQF f sizeBd errCap enumFn) = true ↔
      (C ≤ evalPV1Pure sizeBd (fun _ => N) →
        x ≤ N ∧ evalCircuitNat C x ≠ evalPV1Pure f (fun _ => x) ∧
          (u < evalPV1Pure errCap (fun _ => N) → evalPV1Pure enumFn (vec2 E u) ≠ x)) := by
  simp only [avgLbCoverTargetQF, evalQFPure, evalQF_pure_irrel, evalQF, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq,
    decide_eq_false_iff_not, evalTerm_pure_irrel, kpt_evalTermPure_eq, evalTermPure_sndT,
    evalTermPure_fstT, evalTermPure_app1T, evalTermPure_app2T, evalTermPure_circT,
    evalTermPure_var, consEnv_zero, consEnv_consEnv_one, consEnv_consEnv_const_two,
    fstNat_pairNat, sndNat_pairNat]
  constructor
  · intro h hC
    rcases h with hnc | ⟨hx, hne, himp⟩
    · exact absurd hC hnc
    · refine ⟨hx, hne, fun hlt => ?_⟩
      rcases himp with hge | hneq
      · omega
      · exact hneq
  · intro h
    by_cases hC : C ≤ evalPV1Pure sizeBd (fun _ => N)
    · obtain ⟨hx, hne, hu⟩ := h hC
      refine Or.inr ⟨hx, hne, ?_⟩
      by_cases hlt : u < evalPV1Pure errCap (fun _ => N)
      · exact Or.inr (hu hlt)
      · exact Or.inl (by omega)
    · exact Or.inl hC

/-- Semantic reading of `avgLbCoverTargetQF`: universal validity in `u` at
`(x, pairNat (pairNat N C) E)` certifies that `x ≤ N` is a genuine error of `C` against `f`
outside the `errCap(N)`-image of `enumFn(E, ·)`. -/
theorem forall_evalQFPure_avgLbCoverTargetQF_iff (f sizeBd errCap : PV1Func false 1)
    (enumFn : PV1Func false 2) (x N C E : Nat) :
    (∀ u : Nat, evalQFPure (consEnv u (consEnv x (fun _ => pairNat (pairNat N C) E)))
        (avgLbCoverTargetQF f sizeBd errCap enumFn) = true) ↔
      (C ≤ evalPV1Pure sizeBd (fun _ => N) →
        x ≤ N ∧ evalCircuitNat C x ≠ evalPV1Pure f (fun _ => x) ∧
          ∀ u : Nat, u < evalPV1Pure errCap (fun _ => N) →
            evalPV1Pure enumFn (vec2 E u) ≠ x) := by
  constructor
  · intro hall hC
    have h0 := (evalQFPure_avgLbCoverTargetQF_iff f sizeBd errCap enumFn 0 x N C E).mp (hall 0) hC
    exact ⟨h0.1, h0.2.1, fun u hu =>
      ((evalQFPure_avgLbCoverTargetQF_iff f sizeBd errCap enumFn u x N C E).mp (hall u) hC).2.2 hu⟩
  · intro h u
    exact (evalQFPure_avgLbCoverTargetQF_iff f sizeBd errCap enumFn u x N C E).mpr fun hC =>
      let ⟨hx, hne, hall⟩ := h hC
      ⟨hx, hne, hall u⟩

/-- Disagreement formula `disagreeForm f` in context `(x, u)` (`u = pairNat N C`):
`evalCircuitNat C x ≠ f(x)`. -/
def disagreeForm (f : PV1Func false 1) : BussForm 2 :=
  .neg (.eq (circT (sndT (.var 1)) (.var 0)) (app1T f (.var 0)))

/-- **Surjection-certified average-case lower-bound formula in `APC₁` (`avgLbOntoForm`):**
in free variable `u = pairNat N C`, asserts that whenever `C ≤ sizeBd(N)`, the `PV₁` term `g₂`
maps `{x ≤ N : C(x) ≠ f(x)}` onto `[0, errMin(N))` (`|{x ≤ N : C(x) ≠ f(x)}| ≥ errMin(N)`). -/
def avgLbOntoForm (f sizeBd errMin : PV1Func false 1) (g₂ : PV1Term false 2) : BussForm 1 :=
  .impl (.le (sndT (.var 0)) (app1T sizeBd (fstT (.var 0))))
    (ontoForm (app1T errMin (fstT (.var 0))) (fstT (.var 0)) (disagreeForm f) g₂)

/-- **Syntactic `APC₁` counting-sandwich consequence (`apc1_avgLbOnto_refutes_cover`):**
inside `APC1Proof`, if `C ≤ sizeBd(N)`, `errCap(N) ≠ 0`, `2 · errCap(N) ≤ errMin(N)`, and `g₂`
certifies `avgLbOntoForm f sizeBd errMin g₂` (`|Disagree(C, f)| ≥ errMin(N)`), then `APC₁`
syntactically refutes *every* `PV₁`-term cover `coverForm (errCap(N)) N (disagreeForm f) g₁`
claiming `|Disagree(C, f)| ≤ errCap(N)`. -/
theorem apc1_avgLbOnto_refutes_cover (f sizeBd errCap errMin : PV1Func false 1)
    (g₁ g₂ : PV1Term false 2) :
    APC1Proof
      [.le (sndT (.var 0)) (app1T sizeBd (fstT (.var 0))),
       .neg (.eq (app1T errCap (fstT (.var 0))) zeroTerm),
       .le (s0Term (app1T errCap (fstT (.var 0)))) (app1T errMin (fstT (.var 0))),
       avgLbOntoForm f sizeBd errMin g₂,
       coverForm (app1T errCap (fstT (.var 0))) (fstT (.var 0)) (disagreeForm f) g₁]
      [] := by
  refine fullS12Ax_implL_mem (φ := .le (sndT (.var 0)) (app1T sizeBd (fstT (.var 0))))
    (ψ := ontoForm (app1T errMin (fstT (.var 0))) (fstT (.var 0)) (disagreeForm f) g₂)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (.ax List.mem_cons_self List.mem_cons_self) ?_
  exact apc1_counting_sandwich
    (app1T errCap (fstT (.var 0))) (app1T errMin (fstT (.var 0))) (fstT (.var 0))
    (disagreeForm f) g₁ g₂
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    List.mem_cons_self

/-- **Syntactic `APC₁` derivation of worst-case lower bound from `avgLbOntoForm`
(`apc1_avgLbOnto_implies_circuitLB`, `[propext, Quot.sound]`):**
inside `APC1Proof`, whenever `errMin(N) ≠ 0`, the surjection-certified average-case lower bound
`avgLbOntoForm f sizeBd errMin g₂` syntactically entails the worst-case lower bound
`circuitLBForm f sizeBd` (by instantiating the onto certificate at `y := 0 < errMin(N)`). -/
theorem apc1_avgLbOnto_implies_circuitLB (f sizeBd errMin : PV1Func false 1)
    (g₂ : PV1Term false 2) :
    APC1Proof
      [.neg (.eq (app1T errMin (fstT (.var 0))) zeroTerm),
       avgLbOntoForm f sizeBd errMin g₂]
      [circuitLBForm f sizeBd] := by
  let N : PV1Term false 1 := fstT (.var 0)
  let C : PV1Term false 1 := sndT (.var 0)
  let b : PV1Term false 1 := app1T errMin N
  refine .cut (.le C (app1T sizeBd N)) ?_ ?_
  · refine fullS12Ax_exBR_mem (t := N) (φ := circuitLBBody f sizeBd) zeroTerm
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (apc1_basic (.leZero N) List.mem_cons_self) ?_
    have hsub0 : (circuitLBBody f sizeBd).subst (substOne zeroTerm) =
        .impl (.le C (app1T sizeBd N))
          (.neg (.eq ((circT (sndT (.var 1)) (.var 0)).subst (substOne zeroTerm))
            (app1T f zeroTerm))) := rfl
    rw [hsub0]
    exact .implR (.ax List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self))
  · refine fullS12Ax_implL_mem (φ := .le C (app1T sizeBd N))
      (ψ := ontoForm b N (disagreeForm f) g₂)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (.ax List.mem_cons_self List.mem_cons_self) ?_
    refine fullS12Ax_allBL_mem (t := b) (φ := ontoMatrix b N (disagreeForm f) g₂) zeroTerm
      List.mem_cons_self (apc1_basic (.leZero b) List.mem_cons_self) ?_
    have hmat0 : (ontoMatrix b N (disagreeForm f) g₂).subst (substOne zeroTerm) =
        .impl (ltForm zeroTerm b)
          (.exB N (.conj (disagreeForm f) (.eq g₂ zeroTerm))) := by
      have hb : (b.rename Fin.succ).subst (substOne zeroTerm) = b :=
        pv1Term_substOne_rename_succ zeroTerm b
      have hN : (N.rename Fin.succ).subst (substOne zeroTerm) = N :=
        pv1Term_substOne_rename_succ zeroTerm N
      have hphi : ((disagreeForm f).rename (liftRen Fin.succ)).subst
          (liftSubst (substOne zeroTerm)) = disagreeForm f := by
        rw [bussForm_subst_rename]
        have heq : (fun i : Fin 2 => liftSubst (substOne (zeroTerm : PV1Term false 1))
            (liftRen Fin.succ i)) = PV1Term.var := by
          funext i; cases i using Fin.cases with
          | zero => rfl
          | succ j => rw [Subsingleton.elim j 0]; rfl
        rw [heq]; exact bussForm_subst_var _
      have hg2 : (g₂.rename (liftRen Fin.succ)).subst (liftSubst (substOne zeroTerm)) = g₂ := by
        rw [pv1Term_subst_rename]
        have heq : (fun i : Fin 2 => liftSubst (substOne (zeroTerm : PV1Term false 1))
            (liftRen Fin.succ i)) = PV1Term.var := by
          funext i; cases i using Fin.cases with
          | zero => rfl
          | succ j => rw [Subsingleton.elim j 0]; rfl
        rw [heq]; exact pv1Term_subst_var g₂
      have hz : (PV1Term.var (b := false) (Fin.succ (0 : Fin 2))).subst
          (liftSubst (substOne (zeroTerm : PV1Term false 1))) = (zeroTerm : PV1Term false 2) := by
        change (zeroTerm : PV1Term false 1).rename Fin.succ = zeroTerm
        exact congrArg (PV1Term.app (.zero 0)) (funext fun i => Fin.elim0 i)
      show BussForm.impl (.neg (.le ((b.rename Fin.succ).subst (substOne zeroTerm)) zeroTerm))
        (.exB ((N.rename Fin.succ).subst (substOne zeroTerm))
          (.conj (((disagreeForm f).rename (liftRen Fin.succ)).subst
              (liftSubst (substOne zeroTerm)))
            (.eq ((g₂.rename (liftRen Fin.succ)).subst (liftSubst (substOne zeroTerm)))
              ((PV1Term.var (Fin.succ (0 : Fin 2))).subst
                (liftSubst (substOne (zeroTerm : PV1Term false 1))))))) = _
      rw [hb, hN, hphi, hg2, hz]
    rw [hmat0]
    refine fullS12Ax_implL_mem (φ := ltForm zeroTerm b)
      (ψ := .exB N (.conj (disagreeForm f) (.eq g₂ zeroTerm)))
      List.mem_cons_self ?_ ?_
    · refine .negR (fullS12Ax_negL_mem (φ := .eq b zeroTerm)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))) ?_)
      exact .cut (.impl (.conj (.le b zeroTerm) (.le zeroTerm b)) (.eq b zeroTerm))
        (apc1_basic (.leAntisym b zeroTerm) List.mem_cons_self)
        (.implL (.conjR (.ax List.mem_cons_self List.mem_cons_self)
            (apc1_basic (.leZero b) List.mem_cons_self))
          (.ax List.mem_cons_self List.mem_cons_self))
    · refine .exBL (fullS12Ax_conjL_mem (φ := disagreeForm f) (ψ := .eq g₂ zeroTerm)
        (List.mem_cons_of_mem _ List.mem_cons_self) ?_)
      have hR : (circuitLBForm f sizeBd).rename Fin.succ ∈
          [circuitLBForm f sizeBd].map (·.rename Fin.succ) :=
        List.mem_cons_self
      refine fullS12Ax_exBR_mem (t := N.rename Fin.succ)
        (φ := (circuitLBBody f sizeBd).rename (liftRen Fin.succ)) (.var 0) hR
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self) ?_
      rw [bussForm_rename_liftRen_substOne_var]
      exact .implR (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)

/-- Lift a pure `PV₁` term (`b = false`) to a relativized `PV₁(α)` term (`b = true`). -/
def liftTermRel {ctx : Nat} (t : PV1Term false ctx) : PV1Term true ctx :=
  .app t.toFunc.liftRel PV1Term.var

/-- `liftTermRel` evaluates to `evalTermPure` under every oracle family `α`. -/
theorem evalTerm_liftTermRel (α : OracleFamily) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term false ctx) :
    evalTerm α ρ (liftTermRel t) = evalTermPure ρ t := by
  change evalPV1 α t.toFunc.liftRel ρ = _
  rw [evalPV1_liftRel]
  exact evalPV1Pure_termToFunc ρ t

/-- Probabilistic counting lower-bound formula `avgLbProbForm` in `PV1APC1Proof` (`APC₁(α)`):
in context `u = pairNat a C` (`a` setting input bit-length `n = |a|`), asserts that whenever
`C ≤ sizeBd(a)`, the fraction of `n`-bit inputs `x < 2 ^ |a|` on which `C(x) ≠ f(x)` is at least
`num / den` via Jeřábek's `dWPHP` surjection-counting atom `.countGe true false`. -/
def avgLbProbForm (f sizeBd : PV1Func false 1) (num den : Nat) : PV1ProbFormula 1 :=
  let a : PV1Term true 1 := liftTermRel (fstT (.var 0))
  let C : PV1Term true 1 := liftTermRel (sndT (.var 0))
  let sz : PV1Term true 1 := liftTermRel (app1T sizeBd (fstT (.var 0)))
  let disag : PV1QFFormula true 2 :=
    .neg (.eq (liftTermRel (circT (sndT (.var 1)) (.var 0)))
      (liftTermRel (app1T f (.var 0))))
  .impl (.qf (.le C sz)) (.countGe true false a disag num den)

/-! ## Section 2: Pich–Santhanam (2019) & Krajíček–Oliveira (2017) `KPT` Interactive Learning -/

/-- **Constant-round `PV₁` interactive learning / counterexample Student (`PV1LearningStudent`):**
a `k`-round `PV₁` Student strategy in context `ctx` whose every round function is compiled to a
physical polynomial-time clocked `BinaryMachine` transducer (`BMPolyTimeFn`) and that wins both
against all static Teacher tuples and interactively against every adaptive Teacher. -/
structure PV1LearningStudent (ctx : Nat) (target : PV1QFFormula false (ctx + 2)) where
  -- Constant upper bound on the number of Student–Teacher interaction rounds.
  rounds : Nat
  -- Underlying `PV₁` Student strategy tree.
  strategy : PV1StudentStrategy false ctx rounds
  -- Wins against every static `rounds`-tuple of Teacher answers.
  wins_tuple : ∀ (ρ : Fin ctx → Nat) (zs : Fin rounds → Nat),
    strategy.WinsOnTuple defaultOracleFamily ρ target zs
  -- Halts with a winning `(i, y)` against every adaptive Teacher `T`.
  wins_adaptive : ∀ (ρ : Fin ctx → Nat) (T : List Nat → Nat → Nat),
    ∃ (i : Fin rounds) (y z : Nat),
      strategy.runAdaptive defaultOracleFamily ρ target T [] = some (i, y) ∧
      evalQFPure (consEnv z (consEnv y ρ)) target = true
  -- Every round move is computable in deterministic polynomial time on `BinaryMachine`.
  bm_polytime : ∀ i : Fin rounds,
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn
      (fun w => natToBits (evalPV1Pure (strategy.roundFunc i) (decodeNatVec w)))

/-- Constructive extraction of a `PV1LearningStudent` from any pure `PV1KPTProof`. -/
theorem extract_pv1LearningStudent {ctx : Nat} {target : PV1QFFormula false (ctx + 2)}
    (π : PV1KPTProof false [] [] [] target) :
    Nonempty (PV1LearningStudent ctx target) := by
  obtain ⟨k, S, hTup, hAd, hBM⟩ := kpt_pv1_extracts_bm_student π
  exact ⟨⟨k, S, hTup, hAd, hBM⟩⟩

/-- Compile a `k`-round `PV1StudentStrategy` against an internal `PV₁` Teacher
`teach : PV1Func false (ctx + 1)` into a **single pure `PV₁` term** returning a winning candidate
`y` (`[propext, Quot.sound]`). At each round, checks `target(teach(y, ρ), y, ρ)`; if true, outputs
`y`, else substitutes `z := teach(y, ρ)` into the remaining strategy and recurses. -/
def compileAutonomousStudent :
    ∀ {ctx k : Nat}, PV1StudentStrategy false ctx k → PV1QFFormula false (ctx + 2) →
      PV1Func false (ctx + 1) → PV1Term false ctx
  | _, 0, .nil, _, _ => zeroTerm
  | ctx, _ + 1, .cons move next, target, teach =>
      let zTerm : PV1Term false ctx := .app teach (Fin.cases move PV1Term.var)
      let okQF : PV1QFFormula false ctx :=
        target.subst (Fin.cases zTerm (Fin.cases move PV1Term.var))
      let restTerm : PV1Term false ctx :=
        compileAutonomousStudent (next.subst (substOne zTerm)) target teach
      condTerm (.app okQF.toFunc PV1Term.var) move restTerm

/-- **Exact `PV₁` autonomous compilation theorem (`evalTermPure_compileAutonomousStudent`,
`[propext, Quot.sound]`):**
for every winning `PV1StudentStrategy` `S` and every `PV₁` Teacher `teach : PV1Func false (ctx + 1)`,
the single `PV₁` term `compileAutonomousStudent S target teach` evaluates in deterministic
polynomial time (zero external queries) to a candidate `y` defeating `teach` on `target`. -/
theorem evalTermPure_compileAutonomousStudent :
    ∀ {ctx k : Nat} (S : PV1StudentStrategy false ctx k) (ρ : Fin ctx → Nat)
      (target : PV1QFFormula false (ctx + 2)) (teach : PV1Func false (ctx + 1)),
      (∀ zs : Fin k → Nat, S.WinsOnTuple defaultOracleFamily ρ target zs) →
      let y := evalTermPure ρ (compileAutonomousStudent S target teach)
      let z := evalPV1Pure teach (consEnv y ρ)
      evalQFPure (consEnv z (consEnv y ρ)) target = true
  | _, 0, .nil, _, _, _, h => False.elim (h (fun i => Fin.elim0 i))
  | _, _ + 1, .cons move next, ρ, target, teach, h => by
      let zTerm : PV1Term false _ := .app teach (Fin.cases move PV1Term.var)
      let okQF : PV1QFFormula false _ :=
        target.subst (Fin.cases zTerm (Fin.cases move PV1Term.var))
      let restTerm := compileAutonomousStudent (next.subst (substOne zTerm)) target teach
      have hzEval : evalTermPure ρ zTerm = evalPV1Pure teach (consEnv (evalTermPure ρ move) ρ) := by
        simp only [zTerm, evalTermPure, evalTerm_pure_irrel, evalTerm, evalPV1Pure]
        congr 1; funext i; cases i using Fin.cases <;> rfl
      have hokEval : evalQFPure ρ okQF =
          evalQFPure (consEnv (evalTermPure ρ zTerm) (consEnv (evalTermPure ρ move) ρ)) target := by
        simp only [okQF, evalQFPure, ← evalQF_pure_irrel defaultOracleFamily, evalQF_subst]
        congr 1; funext i; cases i using Fin.cases with
        | zero => exact evalTerm_pure_irrel defaultOracleFamily ρ zTerm
        | succ j =>
            cases j using Fin.cases with
            | zero => exact evalTerm_pure_irrel defaultOracleFamily ρ move
            | succ _ => rfl
      have hcond : evalTermPure ρ (compileAutonomousStudent (.cons move next) target teach) =
          if evalQFPure ρ okQF then evalTermPure ρ move else evalTermPure ρ restTerm := by
        unfold compileAutonomousStudent evalTermPure condTerm
        have henv : (fun j => evalTerm defaultOracleFamily ρ (PV1Term.var (b := false) j)) = ρ :=
          rfl
        simp only [evalTerm, evalPV1, vec3, Fin.val_zero, Fin.val_one, Fin.val_two,
          ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, henv, evalPV1_qfToFunc,
          evalQF_pure_irrel]
        cases evalQFPure ρ okQF <;> rfl
      cases hok : evalQFPure ρ okQF with
      | true =>
          dsimp only
          rw [hcond, hok]
          simp only [↓reduceIte]
          rw [← hzEval, ← hokEval]
          exact hok
      | false =>
          dsimp only
          rw [hcond, hok]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsub : ∀ zs' : Fin _ → Nat,
              (next.subst (substOne zTerm)).WinsOnTuple defaultOracleFamily ρ target zs' := by
            intro zs'
            have hσ : (fun i => evalTerm defaultOracleFamily ρ (substOne zTerm i)) =
                consEnv (evalTermPure ρ zTerm) ρ := by
              funext i; cases i using Fin.cases with
              | zero => exact evalTerm_pure_irrel defaultOracleFamily ρ zTerm
              | succ _ => rfl
            refine PV1StudentStrategy.winsOnTuple_subst defaultOracleFamily (substOne zTerm) next ρ
              (target.rename (liftRen2 Fin.succ)) target zs' ?_ ?_
            · intro z y; rw [hσ, evalQF_weakenTarget2]
            · rw [hσ]
              rcases h (consEnv (evalTermPure ρ zTerm) zs') with h0 | htail
              · rw [consEnv_zero, evalTerm_pure_irrel, kpt_evalTermPure_eq,
                  evalQF_pure_irrel, ← hokEval, hok] at h0
                cases h0
              · exact htail
          exact evalTermPure_compileAutonomousStudent (next.subst (substOne zTerm)) ρ target teach
            hsub

/-- Exact Teacher transcript witness lemma for `PV1StudentStrategy.runAdaptive`. -/
theorem runAdaptive_transcript_witness :
    ∀ {ctx r : Nat} (St : PV1StudentStrategy false ctx r) (ρ : Fin ctx → Nat)
      (tgt : PV1QFFormula false (ctx + 2)) (T : List Nat → Nat → Nat) (hist : List Nat)
      (idx : Fin r) (yout : Nat),
      St.runAdaptive defaultOracleFamily ρ tgt T hist = some (idx, yout) →
      ∃ tr : List Nat, evalQFPure (consEnv (T tr yout) (consEnv yout ρ)) tgt = true
  | _, 0, .nil, _, _, _, _, idx, _, _ => Fin.elim0 idx
  | _, _ + 1, .cons mv nxt, ρ, tgt, T, hist, _, _, h => by
      simp only [PV1StudentStrategy.runAdaptive] at h
      let ym := evalTerm defaultOracleFamily ρ mv
      let zm := T hist ym
      cases hok : evalQF defaultOracleFamily (consEnv zm (consEnv ym ρ)) tgt with
      | true =>
          simp only [ym, zm, hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          exact ⟨hist, by rwa [evalQF_pure_irrel] at hok⟩
      | false =>
          simp only [ym, zm, hok, Bool.false_eq_true, ↓reduceIte] at h
          cases hr : nxt.runAdaptive defaultOracleFamily (consEnv zm ρ)
              (tgt.rename (liftRen2 Fin.succ)) T (hist ++ [ym, zm]) with
          | none => rw [hr] at h; cases h
          | some jy =>
              rw [hr] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              obtain ⟨tr, htr⟩ := runAdaptive_transcript_witness nxt (consEnv zm ρ)
                (tgt.rename (liftRen2 Fin.succ)) T (hist ++ [ym, zm]) jy.1 jy.2 hr
              refine ⟨tr, ?_⟩
              rw [← evalQF_pure_irrel defaultOracleFamily] at htr ⊢
              rwa [evalQF_weakenTarget2] at htr

/-- **Theorem 2A (`pv1_lb_extracts_counterexample_student`):**
any `PV₁` proof (`PV1SeqProof false [] [] (lbTargetQF f sizeBd)`) of a fixed-function worst-case
circuit lower bound extracts a `PV₁` counterexample finder `r : PV1Func false 1` computed by a
polynomial-time clocked `BinaryMachine` transducer (`BMPolyTimeFn`) that refutes every circuit
code `C ≤ sizeBd(N)` and wins `CircuitRefuterGame`. -/
theorem pv1_lb_extracts_counterexample_student {f sizeBd : PV1Func false 1}
    (π : PV1SeqProof false [] [] (lbTargetQF f sizeBd)) :
    ∃ (r : PV1Func false 1)
      (G : CircuitRefuterGame (fun x => evalPV1Pure f (fun _ => x))
        (fun N => evalPV1Pure sizeBd (fun _ => N))),
      IsCircuitRefuter (fun x => evalPV1Pure f (fun _ => x))
        (fun N => evalPV1Pure sizeBd (fun _ => N))
        (fun N C => evalPV1Pure r (fun _ => pairNat N C)) ∧
      (∀ N C : Nat, G.candidates N C = [evalPV1Pure r (fun _ => pairNat N C)]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn
        (fun w : List Bool => natToBits
          (evalPV1Pure r (fun _ => PNP.HeytingRefutationLattice.bitsToNat w))) := by
  obtain ⟨t, ht⟩ := pv1_herbrand_witnessing π
  have hr : IsCircuitRefuter (fun x => evalPV1Pure f (fun _ => x))
      (fun N => evalPV1Pure sizeBd (fun _ => N))
      (fun N C => evalPV1Pure t.toFunc (fun _ => pairNat N C)) := by
    intro N C hC
    have h := ht defaultOracleFamily (fun _ => pairNat N C)
      (fun _ hm => nomatch hm) (fun _ hm => nomatch hm)
    rw [evalTerm_pure_irrel, kpt_evalTermPure_eq, evalQF_pure_irrel] at h
    have h' := (evalQFPure_lbTargetQF_iff f sizeBd _ N C).mp h hC
    simpa only [evalPV1Pure_termToFunc] using h'
  exact ⟨t.toFunc, ⟨_, hr.toList⟩, hr, fun _ _ => rfl, pv1_unary_to_bmPolyTimeFn t.toFunc⟩

/-- Honest `NP`-witness Teacher for `(ver, witBd)` at bound `N`: given any Student proposal
`y = pairNat x w`, if `x` has a valid `NP`-witness `z ≤ witBd(N)` (`ver(x, z) ≠ 0`), returns
such a witness `z`. -/
def IsHonestNPWitnessTeacher (ver : PV1Func false 2) (witBd : PV1Func false 1) (N : Nat)
    (T : List Nat → Nat → Nat) : Prop :=
  ∀ (hist : List Nat) (y : Nat),
    (∃ z : Nat, z ≤ evalPV1Pure witBd (fun _ => N) ∧ verFn ver (fstNat y) z ≠ 0) →
    T hist y ≤ evalPV1Pure witBd (fun _ => N) ∧ verFn ver (fstNat y) (T hist y) ≠ 0

/-- **Theorem 2B (`pv1_np_lb_extracts_kpt_learning_student`, Pich–Santhanam 2019):**
any `PV₁` proof (`PV1KPTProof false [] [] [] (npLbTargetQF ver witBd sizeBd)`) of a fixed
`NP`-language circuit lower bound extracts a constant-round `PV1LearningStudent` (`BMPolyTimeFn`
at every round) such that:
1. **Interactive `KPT` Refutation:** against every adaptive `IsHonestNPWitnessTeacher`, the Student
   halts in `< rounds` steps with a genuine `NPCircuitError` against every circuit `C ≤ sizeBd(N)`;
2. **Autonomous Self-Certifying Pair Refutation (Krajíček–Oliveira 2017 / Pich 2015):** for *every*
   `PV₁` witness-finder `witFinder` (mapping `(x, pairNat N C)` to a candidate witness), a **single
   autonomous `PV₁` (`BMPolyTimeFn`) function** `autoRef` outputs `(x*, w*)` with `x* ≤ N` where
   either `C(x*) = 0` and `w*` is a verified `NP` witness (`ver(x*, w*) ≠ 0`), or `C(x*) ≠ 0` and
   `min (witFinder(x*, N, C)) (witBd N)` fails to witness `x*`. -/
theorem pv1_np_lb_extracts_kpt_learning_student {ver : PV1Func false 2}
    {witBd sizeBd : PV1Func false 1}
    (π : PV1KPTProof false [] [] [] (npLbTargetQF ver witBd sizeBd)) :
    ∃ L : PV1LearningStudent 1 (npLbTargetQF ver witBd sizeBd),
      (∀ (N C : Nat), C ≤ evalPV1Pure sizeBd (fun _ => N) →
        ∀ T : List Nat → Nat → Nat, IsHonestNPWitnessTeacher ver witBd N T →
          ∃ (i : Fin L.rounds) (y : Nat),
            L.strategy.runAdaptive defaultOracleFamily (fun _ => pairNat N C)
              (npLbTargetQF ver witBd sizeBd) T [] = some (i, y) ∧
            fstNat y ≤ N ∧
            NPCircuitError (verFn ver) (evalPV1Pure witBd (fun _ => N)) C (fstNat y) (sndNat y)) ∧
      (∀ witFinder : PV1Func false 2,
        ∃ autoRef : PV1Func false 1,
          PNP.HeytingFPBinaryBridge.BMPolyTimeFn
            (fun w : List Bool => natToBits
              (evalPV1Pure autoRef (fun _ => PNP.HeytingRefutationLattice.bitsToNat w))) ∧
          ∀ (N C : Nat), C ≤ evalPV1Pure sizeBd (fun _ => N) →
            let y := evalPV1Pure autoRef (fun _ => pairNat N C)
            let z := Nat.min (evalPV1Pure witFinder (vec2 (fstNat y) (pairNat N C)))
              (evalPV1Pure witBd (fun _ => N))
            fstNat y ≤ N ∧
              ((evalCircuitNat C (fstNat y) ≠ 0 ∧ verFn ver (fstNat y) z = 0) ∨
                (evalCircuitNat C (fstNat y) = 0 ∧ sndNat y ≤ evalPV1Pure witBd (fun _ => N) ∧
                  verFn ver (fstNat y) (sndNat y) ≠ 0))) := by
  obtain ⟨k, S, hTup, hAd, hBM⟩ := kpt_pv1_extracts_bm_student π
  refine ⟨⟨k, S, hTup, hAd, hBM⟩, ?_, ?_⟩
  · intro N C hC T hHon
    obtain ⟨i, y, _, hrun, _⟩ := hAd (fun _ => pairNat N C) T
    obtain ⟨tr, htr⟩ := runAdaptive_transcript_witness S (fun _ => pairNat N C) _ T [] i y hrun
    obtain ⟨hx, hdisj⟩ := (evalQFPure_npLbTargetQF_iff ver witBd sizeBd (T tr y) y N C).mp htr hC
    refine ⟨i, y, hrun, hx, ?_⟩
    rcases hdisj with ⟨hne, hzimp⟩ | hfn
    · refine Or.inl ⟨hne, fun z hz => ?_⟩
      by_cases hzv : verFn ver (fstNat y) z = 0
      · exact hzv
      · obtain ⟨hzLe, hzNe⟩ := hHon tr y ⟨z, hz, hzv⟩
        exact absurd (hzimp hzLe) hzNe
    · exact Or.inr hfn
  · intro witFinder
    let rawZ : PV1Func false 2 := .comp witFinder (vec2 (fstFn (.proj 0)) (.proj 1))
    let wBd : PV1Func false 2 := .comp witBd (fun _ => fstFn (.proj 1))
    let teachFn : PV1Func false 2 :=
      iteFn (.comp .leB (vec2 rawZ wBd)) rawZ wBd
    let autoTerm : PV1Term false 1 :=
      compileAutonomousStudent S (npLbTargetQF ver witBd sizeBd) teachFn
    refine ⟨autoTerm.toFunc, pv1_unary_to_bmPolyTimeFn autoTerm.toFunc, fun N C hC => ?_⟩
    have hwin := evalTermPure_compileAutonomousStudent S (fun _ => pairNat N C)
      (npLbTargetQF ver witBd sizeBd) teachFn (hTup (fun _ => pairNat N C))
    have hyEq : evalPV1Pure autoTerm.toFunc (fun _ => pairNat N C) =
        evalTermPure (fun _ => pairNat N C) autoTerm :=
      evalPV1Pure_termToFunc (fun _ => pairNat N C) autoTerm
    have hzEq : ∀ y : Nat,
        evalPV1Pure teachFn (consEnv y (fun _ => pairNat N C)) =
          Nat.min (evalPV1Pure witFinder (vec2 (fstNat y) (pairNat N C)))
            (evalPV1Pure witBd (fun _ => N)) := by
      intro y
      have hr : evalPV1Pure rawZ (consEnv y (fun _ => pairNat N C)) =
          evalPV1Pure witFinder (vec2 (fstNat y) (pairNat N C)) := by
        simp only [rawZ, evalPV1Pure_comp]
        congr 1; funext j; unfold vec2
        split_ifs
        · simp [evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero]
        · simp [evalPV1Pure_proj, consEnv_const_one]
      have hb : evalPV1Pure wBd (consEnv y (fun _ => pairNat N C)) =
          evalPV1Pure witBd (fun _ => N) := by
        simp only [wBd, evalPV1Pure_comp, evalPV1Pure_fstFn, evalPV1Pure_proj,
          consEnv_const_one, fstNat_pairNat]
      simp only [teachFn, evalPV1Pure_iteFn, evalPV1Pure_comp, evalPV1Pure_leB,
        vec2_zero, vec2_one, hr, hb]
      by_cases hle : evalPV1Pure witFinder (vec2 (fstNat y) (pairNat N C)) ≤
          evalPV1Pure witBd (fun _ => N)
      · simp [hle, Nat.min_eq_left hle]
      · have hge : evalPV1Pure witBd (fun _ => N) ≤
            evalPV1Pure witFinder (vec2 (fstNat y) (pairNat N C)) := by omega
        simp [hle, Nat.min_eq_right hge]
    dsimp only at hwin ⊢
    rw [hyEq]
    set y := evalTermPure (fun _ => pairNat N C) autoTerm
    have hok := (evalQFPure_npLbTargetQF_iff ver witBd sizeBd
      (evalPV1Pure teachFn (consEnv y (fun _ => pairNat N C))) y N C).mp hwin hC
    rw [hzEq y] at hok
    refine ⟨hok.1, ?_⟩
    rcases hok.2 with ⟨hne, hzimp⟩ | hfn
    · exact Or.inl ⟨hne, hzimp (Nat.min_le_right _ _)⟩
    · exact Or.inr hfn

/-- **Corollary 2B.1 (`pv1_range_lb_extracts_kpt_avoid_student`):**
instantiating `pv1_np_lb_extracts_kpt_learning_student` on `Range(g)` (`rangeVerPV1 g`) at the
constant-`1` circuit `oneCircuitCode` (`5`): if `PV₁` proves `Range(g)` is not computed by circuits
of code `≤ sizeBd(N)` (where `5 ≤ sizeBd(N)`), then the extracted `O(1)`-round `PV₁` Student, run
against any inverter for `g` on `[0, witBd(N)]`, outputs a **genuine range-avoidance (`AVOID`)
solution** `x* ≤ N` with `∀ z ≤ witBd(N), g(z) ≠ x*`. -/
theorem pv1_range_lb_extracts_kpt_avoid_student (g witBd sizeBd : PV1Func false 1)
    (π : PV1KPTProof false [] [] [] (npLbTargetQF (rangeVerPV1 g) witBd sizeBd)) :
    ∃ L : PV1LearningStudent 1 (npLbTargetQF (rangeVerPV1 g) witBd sizeBd),
      ∀ (N : Nat), oneCircuitCode ≤ evalPV1Pure sizeBd (fun _ => N) →
        ∀ inv : List Nat → Nat → Nat,
          (∀ (hist : List Nat) (y : Nat),
            (∃ z : Nat, z ≤ evalPV1Pure witBd (fun _ => N) ∧
              evalPV1Pure g (fun _ => z) = fstNat y) →
            inv hist y ≤ evalPV1Pure witBd (fun _ => N) ∧
              evalPV1Pure g (fun _ => inv hist y) = fstNat y) →
          ∃ (i : Fin L.rounds) (y : Nat),
            L.strategy.runAdaptive defaultOracleFamily (fun _ => pairNat N oneCircuitCode)
              (npLbTargetQF (rangeVerPV1 g) witBd sizeBd) inv [] = some (i, y) ∧
            fstNat y ≤ N ∧
            ∀ z : Nat, z ≤ evalPV1Pure witBd (fun _ => N) →
              evalPV1Pure g (fun _ => z) ≠ fstNat y := by
  obtain ⟨L, hInt, _⟩ := pv1_np_lb_extracts_kpt_learning_student π
  refine ⟨L, fun N h5 inv hinv => ?_⟩
  have hHon : IsHonestNPWitnessTeacher (rangeVerPV1 g) witBd N inv := by
    intro hist y ⟨z, hz, hv⟩
    have hgz := (verFn_rangeVerPV1_iff g (fstNat y) z).mp hv
    obtain ⟨hile, higeq⟩ := hinv hist y ⟨z, hz, hgz⟩
    exact ⟨hile, (verFn_rangeVerPV1_iff g (fstNat y) (inv hist y)).mpr higeq⟩
  obtain ⟨i, y, hrun, hx, herr⟩ := hInt N oneCircuitCode h5 inv hHon
  refine ⟨i, y, hrun, hx, fun z hz heq => ?_⟩
  rcases herr with ⟨_, hno⟩ | ⟨hc0, _⟩
  · exact (verFn_rangeVerPV1_iff g (fstNat y) z).mpr heq (hno z hz)
  · rw [evalCircuitNat_oneCircuitCode] at hc0
    exact Nat.one_ne_zero hc0

/-- **Theorem 2C (`pv1_avgLb_extracts_kpt_avoiding_refuter`):**
any `PV₁` `KPT` proof of the fixed-function average-case lower-bound target
`avgLbCoverTargetQF f sizeBd errCap enumFn` extracts a constant-round `PV1LearningStudent`
(`BMPolyTimeFn` at every round) that, against any honest index-lookup Teacher for `enumFn(E, ·)`,
outputs a counterexample `x ≤ N` with `C(x) ≠ f(x)` outside the `errCap(N)`-cover `enumFn(E, ·)`. -/
theorem pv1_avgLb_extracts_kpt_avoiding_refuter {f sizeBd errCap : PV1Func false 1}
    {enumFn : PV1Func false 2}
    (π : PV1KPTProof false [] [] [] (avgLbCoverTargetQF f sizeBd errCap enumFn)) :
    ∃ L : PV1LearningStudent 1 (avgLbCoverTargetQF f sizeBd errCap enumFn),
      ∀ (N C E : Nat), C ≤ evalPV1Pure sizeBd (fun _ => N) →
        ∀ T : List Nat → Nat → Nat,
          (∀ (hist : List Nat) (x : Nat),
            (∃ u : Nat, u < evalPV1Pure errCap (fun _ => N) ∧
              evalPV1Pure enumFn (vec2 E u) = x) →
            T hist x < evalPV1Pure errCap (fun _ => N) ∧
              evalPV1Pure enumFn (vec2 E (T hist x)) = x) →
          ∃ (i : Fin L.rounds) (x : Nat),
            L.strategy.runAdaptive defaultOracleFamily
              (fun _ => pairNat (pairNat N C) E)
              (avgLbCoverTargetQF f sizeBd errCap enumFn) T [] = some (i, x) ∧
            x ≤ N ∧ evalCircuitNat C x ≠ evalPV1Pure f (fun _ => x) ∧
            ∀ u : Nat, u < evalPV1Pure errCap (fun _ => N) →
              evalPV1Pure enumFn (vec2 E u) ≠ x := by
  obtain ⟨k, S, hTup, hAd, hBM⟩ := kpt_pv1_extracts_bm_student π
  refine ⟨⟨k, S, hTup, hAd, hBM⟩, fun N C E hC T hHon => ?_⟩
  obtain ⟨i, x, _, hrun, _⟩ := hAd (fun _ => pairNat (pairNat N C) E) T
  obtain ⟨tr, htr⟩ :=
    runAdaptive_transcript_witness S (fun _ => pairNat (pairNat N C) E) _ T [] i x hrun
  obtain ⟨hx, hne, huimp⟩ :=
    (evalQFPure_avgLbCoverTargetQF_iff f sizeBd errCap enumFn (T tr x) x N C E).mp htr hC
  refine ⟨i, x, hrun, hx, hne, fun u hu heq => ?_⟩
  obtain ⟨hTlt, hTeq⟩ := hHon tr x ⟨u, hu, heq⟩
  exact huimp hTlt hTeq

/-! ### Krajíček–Oliveira (2017): Equivalence-Query Circuit Learning from `PV₁` Upper-Bound Proofs -/

/-- Honest Equivalence-Query Teacher for target `f` on `[0, N]`: given any hypothesis circuit code
`C`, if `C` errs against `f` on some `x ≤ N`, returns such a counterexample `x ≤ N`. -/
def IsHonestEQTeacher (f : Nat → Nat) (N : Nat) (T : List Nat → Nat → Nat) : Prop :=
  ∀ (hist : List Nat) (C : Nat),
    (∃ x : Nat, x ≤ N ∧ evalCircuitNat C x ≠ f x) →
    T hist C ≤ N ∧ evalCircuitNat C (T hist C) ≠ f (T hist C)

/-- **Constant-round polynomial-time Equivalence-Query Circuit Learner (`PV1EQCircuitLearner`,
Krajíček–Oliveira 2017):** an `O(1)`-round `PV₁` (`BMPolyTimeFn`) Student that learns a circuit
code `C ≤ sizeBd(N)` computing `f` on `[0, N]` from fewer than `rounds` counterexample queries. -/
structure PV1EQCircuitLearner (f sizeBd : PV1Func false 1) where
  -- Constant bound on the number of equivalence queries.
  rounds : Nat
  -- Underlying `PV₁` hypothesis-proposing strategy.
  strategy : PV1StudentStrategy false 1 rounds
  -- Every round hypothesis generator runs in polynomial time on `BinaryMachine`.
  bm_polytime : ∀ i : Fin rounds,
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn
      (fun w => natToBits (evalPV1Pure (strategy.roundFunc i) (decodeNatVec w)))
  -- Against every honest equivalence-query Teacher on `[0, N]`, outputs an exact size-bounded
  -- circuit `C ≤ sizeBd(N)` computing `f` across `[0, N]`.
  learns_circuit : ∀ (N : Nat) (T : List Nat → Nat → Nat),
    IsHonestEQTeacher (fun x => evalPV1Pure f (fun _ => x)) N T →
    ∃ (i : Fin rounds) (C : Nat),
      strategy.runAdaptive defaultOracleFamily (fun _ => N) (ubTargetQF f sizeBd) T [] =
        some (i, C) ∧
      C ≤ evalPV1Pure sizeBd (fun _ => N) ∧
      ∀ x : Nat, x ≤ N → evalCircuitNat C x = evalPV1Pure f (fun _ => x)

/-- **Theorem 2D (`krajicek_oliveira_pv1_ub_extracts_eq_learner`, Krajíček–Oliveira 2017):**
any `PV₁` proof (`PV1KPTProof false [] [] [] (ubTargetQF f sizeBd)`) of a circuit upper bound for
`f` extracts a constant-round polynomial-time Equivalence-Query Circuit Learner
(`PV1EQCircuitLearner f sizeBd`). -/
theorem krajicek_oliveira_pv1_ub_extracts_eq_learner {f sizeBd : PV1Func false 1}
    (π : PV1KPTProof false [] [] [] (ubTargetQF f sizeBd)) :
    Nonempty (PV1EQCircuitLearner f sizeBd) := by
  obtain ⟨k, S, _, hAd, hBM⟩ := kpt_pv1_extracts_bm_student π
  refine ⟨⟨k, S, hBM, fun N T hHon => ?_⟩⟩
  obtain ⟨i, C, _, hrun, _⟩ := hAd (fun _ => N) T
  obtain ⟨tr, htr⟩ := runAdaptive_transcript_witness S (fun _ => N) _ T [] i C hrun
  obtain ⟨hCle, hximp⟩ := (evalQFPure_ubTargetQF_iff f sizeBd (T tr C) C N).mp htr
  refine ⟨i, C, hrun, hCle, fun x hx => ?_⟩
  by_cases heq : evalCircuitNat C x = evalPV1Pure f (fun _ => x)
  · exact heq
  · obtain ⟨hTle, hTne⟩ := hHon tr C ⟨x, hx, heq⟩
    exact absurd (hximp hTle) hTne

/-- **`S¹₂(Π₁ᵇ)` variant (`krajicek_oliveira_s12kpt_ub_extracts_eq_learner`):**
any `S12KPTProof [] [circuitUBForm f sizeBd]` extracts a constant-round `PV₁` (`BMPolyTimeFn`)
Equivalence-Query Learner via `s12_kpt_student_witnessing`. -/
theorem krajicek_oliveira_s12kpt_ub_extracts_eq_learner {f sizeBd : PV1Func false 1}
    (π : S12KPTProof [] [circuitUBForm f sizeBd]) :
    ∃ (K : Nat) (stepFn : PV1Func false 2) (g : List Bool → List Bool),
      1 ≤ K ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn g ∧
      (∀ hist N : Nat, PNP.HeytingRefutationLattice.bitsToNat (g (natToBits (pairNat hist N))) =
        evalPV1Pure stepFn (vec2 hist N)) ∧
      ∀ (N : Nat) (T : List (Nat × Nat) → Nat → Nat),
        IsHonestCoNPTeacher (app1T sizeBd (.var 0)) (.var 1)
          (.eq (circT (.var 1) (.var 0)) (app1T f (.var 0))) N T →
        let C := (runKPTStudentRec stepFn (.var 1)
          (.eq (circT (.var 1) (.var 0)) (app1T f (.var 0))) T N K []).1
        C ≤ evalPV1Pure sizeBd (fun _ => N) ∧
        ∀ x : Nat, x ≤ N → evalCircuitNat C x = evalPV1Pure f (fun _ => x) := by
  obtain ⟨K, stepFn, g, hK, hbm, hg, _, hhon⟩ :=
    s12_kpt_student_witnessing (circuitUBMatrix_isSigma0b f) π
  refine ⟨K, stepFn, g, hK, hbm, hg, fun N T hT => ?_⟩
  obtain ⟨hCle, hall⟩ := hhon N T hT
  simp only [evalTermPure_app1T, evalTermPure_var, consEnv_const_one] at hCle hall
  refine ⟨hCle, fun x hx => ?_⟩
  have hx' := hall x hx
  simpa only [Sat, evalTermPure_circT, evalTermPure_app1T, evalTermPure_var,
    consEnv_zero, consEnv_consEnv_one] using hx'

/-- **Krajíček–Oliveira (2017) Unprovability of Circuit Upper Bounds in `PV₁`
(`krajicek_oliveira_unprovability_of_circuit_ub`):**
even if `f` genuinely admits small circuits (`∀ N, ∃ C ≤ sizeBd(N), ∀ x ≤ N, C(x) = f(x)`),
whenever `f` resists constant-round polynomial-time equivalence-query learning
(`IsEmpty (PV1EQCircuitLearner f sizeBd)`), `PV₁` cannot prove `ubTargetQF f sizeBd`. -/
theorem krajicek_oliveira_unprovability_of_circuit_ub {f sizeBd : PV1Func false 1}
    (hNoLearn : IsEmpty (PV1EQCircuitLearner f sizeBd)) :
    ¬ PV1KPTProof false [] [] [] (ubTargetQF f sizeBd) := fun π =>
  let ⟨L⟩ := krajicek_oliveira_pv1_ub_extracts_eq_learner π
  hNoLearn.false L

/-! ## Section 3: `APC₁` (`PV₁ + dWPHP`) Randomized & `KPT` Witnessing and Approximate Counting -/

/-- Lift any pure `PV₁` function (`PV1Func false k`) polymorphically to `PV1Func b k` (`b : Bool`). -/
def liftBoolPV1 {b : Bool} {k : Nat} (f : PV1Func false k) : PV1Func b k :=
  match b with
  | false => f
  | true => f.liftRel

/-- `liftBoolPV1 f` evaluates identically to `evalPV1Pure f` under every oracle family `α`. -/
@[simp] theorem evalPV1_liftBoolPV1 (α : OracleFamily) {b : Bool} {k : Nat}
    (f : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1 α (liftBoolPV1 (b := b) f) xs = evalPV1Pure f xs := by
  cases b
  · exact evalPV1_pure_irrel α defaultOracleFamily f xs
  · exact evalPV1_liftRel α f xs

/-- Bit-width `|a(ρ)| + 1` of the large `dWPHP` domain `{0, 1}^{|a| + 1}`, represented as a
`PV1Term b (ctx + 1)` in environment `consEnv coins ρ` (ignoring `var 0 = coins`). -/
def dwphpBitWidthTerm {b : Bool} {ctx : Nat} (a : PV1Term b ctx) : PV1Term b (ctx + 1) :=
  .app (liftBoolPV1 succFunc)
    (fun _ => .app (liftBoolPV1 bitLenFunc) (fun _ => a.rename Fin.succ))

/-- Evaluating `dwphpBitWidthTerm a` at `consEnv coins ρ` returns `bitLen (evalTerm α ρ a) + 1`. -/
@[simp] theorem evalTerm_dwphpBitWidthTerm (α : OracleFamily) {b : Bool} {ctx : Nat}
    (coins : Nat) (ρ : Fin ctx → Nat) (a : PV1Term b ctx) :
    evalTerm α (consEnv coins ρ) (dwphpBitWidthTerm a) = bitLen (evalTerm α ρ a) + 1 := by
  simp only [dwphpBitWidthTerm, evalTerm, evalPV1_liftBoolPV1, evalPV1Pure_succFunc,
    evalPV1Pure_bitLenFunc, evalTerm_weaken]

/-- Low `(|a(ρ)| + 1)` bits `coins % 2 ^ (|a(ρ)| + 1)` peeled from `var 0 = coins`. -/
def lowCoinsTerm {b : Bool} {ctx : Nat} (a : PV1Term b ctx) : PV1Term b (ctx + 1) :=
  .app (liftBoolPV1 modPow2Func) (vec2 (.var 0) (dwphpBitWidthTerm a))

/-- Evaluating `lowCoinsTerm a` at `consEnv coins ρ` returns `coins % 2 ^ (|a(ρ)| + 1)`. -/
@[simp] theorem evalTerm_lowCoinsTerm (α : OracleFamily) {b : Bool} {ctx : Nat}
    (coins : Nat) (ρ : Fin ctx → Nat) (a : PV1Term b ctx) :
    evalTerm α (consEnv coins ρ) (lowCoinsTerm a) =
      coins % 2 ^ (bitLen (evalTerm α ρ a) + 1) := by
  have harg : (fun j => evalTerm α (consEnv coins ρ) (vec2 (.var 0) (dwphpBitWidthTerm a) j)) =
      vec2 coins (bitLen (evalTerm α ρ a) + 1) := by
    funext j; cases j using Fin.cases with
    | zero => rfl
    | succ j' => rw [Subsingleton.elim j' 0]; exact evalTerm_dwphpBitWidthTerm α coins ρ a
  simp only [lowCoinsTerm, evalTerm, evalPV1_liftBoolPV1, harg, evalPV1Pure_modPow2Func,
    vec2_zero, vec2_one]

/-- Remaining high bits `coins / 2 ^ (|a(ρ)| + 1)` after peeling `lowCoinsTerm a`. -/
def restCoinsTerm {b : Bool} {ctx : Nat} (a : PV1Term b ctx) : PV1Term b (ctx + 1) :=
  .app (liftBoolPV1 shrFunc) (vec2 (.var 0) (dwphpBitWidthTerm a))

/-- Evaluating `restCoinsTerm a` at `consEnv coins ρ` returns `coins / 2 ^ (|a(ρ)| + 1)`. -/
@[simp] theorem evalTerm_restCoinsTerm (α : OracleFamily) {b : Bool} {ctx : Nat}
    (coins : Nat) (ρ : Fin ctx → Nat) (a : PV1Term b ctx) :
    evalTerm α (consEnv coins ρ) (restCoinsTerm a) =
      coins / 2 ^ (bitLen (evalTerm α ρ a) + 1) := by
  have harg : (fun j => evalTerm α (consEnv coins ρ) (vec2 (.var 0) (dwphpBitWidthTerm a) j)) =
      vec2 coins (bitLen (evalTerm α ρ a) + 1) := by
    funext j; cases j using Fin.cases with
    | zero => rfl
    | succ j' => rw [Subsingleton.elim j' 0]; exact evalTerm_dwphpBitWidthTerm α coins ρ a
  simp only [restCoinsTerm, evalTerm, evalPV1_liftBoolPV1, harg, evalPV1Pure_shrFunc,
    vec2_zero, vec2_one]

/-- Coin-splitting substitution mapping `(restCoins, y_dwp, ρ)` to `(coins / 2^k, coins % 2^k, ρ)`. -/
def coinSplitSubst {b : Bool} {ctx : Nat} (a : PV1Term b ctx) :
    Fin ((ctx + 1) + 1) → PV1Term b (ctx + 1) :=
  Fin.cases (restCoinsTerm a) (Fin.cases (lowCoinsTerm a) (fun i => .var i.succ))

/-- Evaluating `coinSplitSubst a` at `consEnv coins ρ` produces
`consEnv (coins / 2 ^ k) (consEnv (coins % 2 ^ k) ρ)` for `k = bitLen (evalTerm α ρ a) + 1`. -/
theorem evalTerm_coinSplitSubst (α : OracleFamily) {b : Bool} {ctx : Nat}
    (coins : Nat) (ρ : Fin ctx → Nat) (a : PV1Term b ctx) :
    (fun j => evalTerm α (consEnv coins ρ) (coinSplitSubst a j)) =
      consEnv (coins / 2 ^ (bitLen (evalTerm α ρ a) + 1))
        (consEnv (coins % 2 ^ (bitLen (evalTerm α ρ a) + 1)) ρ) := by
  funext j
  cases j using Fin.cases with
  | zero => exact evalTerm_restCoinsTerm α coins ρ a
  | succ j' =>
      cases j' using Fin.cases with
      | zero => exact evalTerm_lowCoinsTerm α coins ρ a
      | succ i => rfl

/-- Decidable `Bool` test for whether `y` is a valid retraction-`dWPHP` witness on `{0, 1}^{n + 1}`
for `Ffn : {0, 1}^n → {0, 1}^{n + 1}` and candidate retraction `ufn : {0, 1}^{n + 1} → {0, 1}^n`. -/
def isRWPHPWit (n : Nat) (Ffn ufn : Nat → Nat) (y : Nat) : Bool :=
  decide (y < 2 ^ (n + 1) ∧ (ufn y < 2 ^ n → Ffn (ufn y) ≠ y))

private theorem list_filter_add_not_length {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: xs => by
      have ih := list_filter_add_not_length p xs
      cases hp : p x <;> simp only [List.filter_cons, hp, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem list_nodup_sub_length_le {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, l₂, hnd, hsub => by
      have hnd_c := List.nodup_cons.mp hnd
      have ih := list_nodup_sub_length_le hnd_c.2
        (l₂ := l₂.filter (fun z => !decide (z = a))) fun x hx =>
          List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem a hx), by
            have hne : x ≠ a := fun heq => hnd_c.1 (heq ▸ hx)
            rw [decide_eq_false hne]; rfl⟩
      have hlt : ∀ {m : List α}, a ∈ m →
          (m.filter (fun z => !decide (z = a))).length < m.length := by
        intro m hm; induction m with
        | nil => nomatch hm
        | cons b bs ihM =>
            simp only [List.filter_cons, List.length_cons]
            cases hdec : decide (b = a) with
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                exact Nat.lt_succ_of_le (List.length_filter_le _ bs)
            | false =>
                have hne : b ≠ a := of_decide_eq_false hdec
                have ha' := (List.mem_cons.mp hm).resolve_left (fun he => hne he.symm)
                have hlt' := ihM ha'
                simp only [Bool.not_false, ↓reduceIte, List.length_cons]; omega
      have hltA := hlt (hsub a List.mem_cons_self)
      simp only [List.length_cons]; omega

/-- **`dWPHP` Witness Density Lemma (`rwphp_good_count_ge_half`):**
for every `n : Nat` and functions `Ffn, ufn : Nat → Nat`, at least half (`2 ^ n` out of `2 ^ (n + 1)`)
of all `y ∈ [0, 2 ^ (n + 1))` satisfy `isRWPHPWit n Ffn ufn y = true`. -/
theorem rwphp_good_count_ge_half (n : Nat) (Ffn ufn : Nat → Nat) :
    2 ^ n ≤ ((List.range (2 ^ (n + 1))).filter (isRWPHPWit n Ffn ufn)).length := by
  let U := List.range (2 ^ (n + 1))
  let good := U.filter (isRWPHPWit n Ffn ufn)
  let bad := U.filter (fun y => !isRWPHPWit n Ffn ufn y)
  have hsum : good.length + bad.length = 2 ^ (n + 1) := by
    simpa only [U, List.length_range] using list_filter_add_not_length (isRWPHPWit n Ffn ufn) U
  have hbad_spec : ∀ y ∈ bad, ufn y < 2 ^ n ∧ Ffn (ufn y) = y := by
    intro y hy
    obtain ⟨hmem, hnot⟩ := List.mem_filter.mp hy
    have hylt : y < 2 ^ (n + 1) := List.mem_range.mp hmem
    have hfalse : isRWPHPWit n Ffn ufn y = false := by
      cases h : isRWPHPWit n Ffn ufn y
      · rfl
      · rw [h] at hnot; cases hnot
    have hn : ¬ (y < 2 ^ (n + 1) ∧ (ufn y < 2 ^ n → Ffn (ufn y) ≠ y)) := of_decide_eq_false hfalse
    rcases Nat.lt_or_ge (ufn y) (2 ^ n) with hu | hge
    · cases hdec : decide (Ffn (ufn y) = y) with
      | true => exact ⟨hu, of_decide_eq_true hdec⟩
      | false => exact absurd ⟨hylt, fun _ => of_decide_eq_false hdec⟩ hn
    · exact absurd ⟨hylt, fun hlt => absurd hlt (Nat.not_lt.mpr hge)⟩ hn
  have hmap_nd : (bad.map ufn).Nodup := by
    refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
    intro y₁ hy₁ y₂ hy₂ heq
    rw [← (hbad_spec y₁ hy₁).2, ← (hbad_spec y₂ hy₂).2, heq]
  have hbad_le : bad.length ≤ 2 ^ n := by
    have h1 := list_nodup_sub_length_le hmap_nd (l₂ := List.range (2 ^ n)) fun z hz => by
      rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
      exact List.mem_range.mpr (hbad_spec y hy).1
    simpa only [List.length_map, List.length_range] using h1
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  change 2 ^ n ≤ good.length
  omega

private theorem mod_div_pack (k y rest : Nat) (hy : y < 2 ^ k) :
    (y + 2 ^ k * rest) % 2 ^ k = y ∧ (y + 2 ^ k * rest) / 2 ^ k = rest := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h1 : (y + 2 ^ k * rest) % 2 ^ k = y := by
    rw [Nat.mul_comm (2 ^ k) rest, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  have h2 : (y + 2 ^ k * rest) / 2 ^ k = rest := by
    rw [Nat.mul_comm (2 ^ k) rest, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hy,
      Nat.zero_add]
  exact ⟨h1, h2⟩

private theorem coin_split_count_bound {k M_bits D : Nat}
    (goodY : Nat → Bool) (goodPair : Nat → Nat → Bool) (goodSeed : Nat → Bool)
    (hY : 2 ^ k ≤ 2 * ((List.range (2 ^ k)).filter goodY).length)
    (hRest : ∀ y : Nat, y < 2 ^ k → goodY y = true →
      2 ^ M_bits ≤ 2 ^ D * ((List.range (2 ^ M_bits)).filter (goodPair y)).length)
    (hSeed : ∀ (y rest : Nat), y < 2 ^ k → rest < 2 ^ M_bits →
      goodY y = true → goodPair y rest = true →
      goodSeed (y + 2 ^ k * rest) = true) :
    2 ^ (k + M_bits) ≤ 2 ^ (D + 1) * ((List.range (2 ^ (k + M_bits))).filter goodSeed).length := by
  let ys := (List.range (2 ^ k)).filter goodY
  let rests : Nat → List Nat := fun y => (List.range (2 ^ M_bits)).filter (goodPair y)
  let seeds : List Nat := ys.flatMap (fun y => (rests y).map (fun r => y + 2 ^ k * r))
  have hnd_gen : ∀ {l : List Nat}, l.Nodup → (∀ y ∈ l, y < 2 ^ k) →
      (l.flatMap (fun y => (rests y).map (fun r => y + 2 ^ k * r))).Nodup := by
    intro l hndL hltL; induction l with
    | nil => exact List.nodup_nil
    | cons y ys' ih =>
        obtain ⟨hy_not, hnd_ys⟩ := List.nodup_cons.mp hndL
        have hylt : y < 2 ^ k := hltL y List.mem_cons_self
        have hhead : ((rests y).map (fun r => y + 2 ^ k * r)).Nodup :=
          (List.nodup_range.filter _).map fun r₁ r₂ heq => by
            rw [← (mod_div_pack k y r₁ hylt).2, ← (mod_div_pack k y r₂ hylt).2, heq]
        have htail := ih hnd_ys (fun y' hy' => hltL y' (List.mem_cons_of_mem y hy'))
        rw [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨hhead, htail, fun z₁ hz₁ z₂ hz₂ heq => ?_⟩
        rcases List.mem_map.mp hz₁ with ⟨r₁, _, rfl⟩
        rcases List.mem_flatMap.mp hz₂ with ⟨y', hy', hmap⟩
        rcases List.mem_map.mp hmap with ⟨r₂, _, rfl⟩
        have hy'lt : y' < 2 ^ k := hltL y' (List.mem_cons_of_mem y hy')
        have hy_eq : y = y' := by
          rw [← (mod_div_pack k y r₁ hylt).1, ← (mod_div_pack k y' r₂ hy'lt).1, heq]
        exact hy_not (hy_eq ▸ hy')
  have hnd : seeds.Nodup :=
    hnd_gen (List.nodup_range.filter _) (fun y hy => List.mem_range.mp (List.mem_filter.mp hy).1)
  have hsub : seeds.length ≤ ((List.range (2 ^ (k + M_bits))).filter goodSeed).length := by
    refine list_nodup_sub_length_le hnd fun z hz => ?_
    rcases List.mem_flatMap.mp hz with ⟨y, hy, hmap⟩
    rcases List.mem_map.mp hmap with ⟨r, hr, rfl⟩
    obtain ⟨hy_r, hy_ok⟩ := List.mem_filter.mp hy
    obtain ⟨hr_r, hr_ok⟩ := List.mem_filter.mp hr
    have hylt : y < 2 ^ k := List.mem_range.mp hy_r
    have hrlt : r < 2 ^ M_bits := List.mem_range.mp hr_r
    have hzlt : y + 2 ^ k * r < 2 ^ (k + M_bits) := by
      rw [Nat.pow_add]
      have h1 : 2 ^ k * (r + 1) ≤ 2 ^ k * 2 ^ M_bits := Nat.mul_le_mul_left _ hrlt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hzlt, hSeed y r hylt hrlt hy_ok hr_ok⟩
  have hsum_gen : ∀ {l : List Nat},
      (∀ y ∈ l, 2 ^ M_bits ≤ 2 ^ D * (rests y).length) →
      l.length * 2 ^ M_bits ≤
        2 ^ D * (l.flatMap (fun y => (rests y).map (fun r => y + 2 ^ k * r))).length := by
    intro l hL; induction l with
    | nil => simp
    | cons y ys' ih =>
        simp only [List.length_cons, List.flatMap_cons, List.length_append, List.length_map,
          Nat.add_mul, Nat.one_mul, Nat.mul_add]
        have h1 := hL y List.mem_cons_self
        have h2 := ih (fun y' hy' => hL y' (List.mem_cons_of_mem y hy'))
        omega
  have hsum := hsum_gen fun y hy =>
    hRest y (List.mem_range.mp (List.mem_filter.mp hy).1) (List.mem_filter.mp hy).2
  have hpow : 2 ^ (k + M_bits) = 2 ^ k * 2 ^ M_bits := Nat.pow_add 2 k M_bits
  have hmulY : 2 ^ k * 2 ^ M_bits ≤ (2 * ys.length) * 2 ^ M_bits := Nat.mul_le_mul_right _ hY
  have hd1 : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [Nat.pow_succ, Nat.mul_comm]
  calc 2 ^ (k + M_bits)
      = 2 ^ k * 2 ^ M_bits := hpow
    _ ≤ (2 * ys.length) * 2 ^ M_bits := hmulY
    _ = 2 * (ys.length * 2 ^ M_bits) := Nat.mul_assoc 2 _ _
    _ ≤ 2 * (2 ^ D * seeds.length) := Nat.mul_le_mul_left 2 hsum
    _ = 2 ^ (D + 1) * seeds.length := by rw [hd1, Nat.mul_assoc]
    _ ≤ 2 ^ (D + 1) * ((List.range (2 ^ (k + M_bits))).filter goodSeed).length :=
        Nat.mul_le_mul_left _ hsub

private theorem bernoulli_pow_succ (m n : Nat) :
    m ^ (n + 1) + (n + 1) * m ^ n ≤ (m + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc m ^ (n + 2) + (n + 2) * m ^ (n + 1)
          = m ^ (n + 1) * m + (n + 1) * m ^ n * m + m ^ (n + 1) := by ring
        _ ≤ m ^ (n + 1) * m + (n + 1) * m ^ n * m + m ^ (n + 1) + (n + 1) * m ^ n :=
            Nat.le_add_right _ _
        _ = (m ^ (n + 1) + (n + 1) * m ^ n) * (m + 1) := by ring
        _ ≤ (m + 1) ^ (n + 1) * (m + 1) := Nat.mul_le_mul_right _ ih
        _ = (m + 1) ^ (n + 2) := rfl

/-- Elementary `(1 - 2^(-D))^(t · 2^D) ≤ 2^(-t)` amplification inequality in pure `Nat` arithmetic
(`[propext, Quot.sound]`): `2 ^ t * (2 ^ D - 1) ^ (t * 2 ^ D) ≤ (2 ^ D) ^ (t * 2 ^ D)`. -/
theorem exp_decay_pow_bound (D t : Nat) :
    2 ^ t * (2 ^ D - 1) ^ (t * 2 ^ D) ≤ (2 ^ D) ^ (t * 2 ^ D) := by
  have hpos : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  set m := 2 ^ D - 1
  have hm : 2 ^ D = m + 1 := by omega
  have hbase : 2 * m ^ (m + 1) ≤ (m + 1) ^ (m + 1) := by
    have hb := bernoulli_pow_succ m m
    have heq : m ^ (m + 1) + (m + 1) * m ^ m = 2 * m ^ (m + 1) + m ^ m := by
      rw [Nat.pow_succ]; ring
    rw [heq] at hb; omega
  rw [hm]
  calc 2 ^ t * m ^ (t * (m + 1))
      = 2 ^ t * (m ^ (m + 1)) ^ t := by rw [Nat.mul_comm t (m + 1), Nat.pow_mul]
    _ = (2 * m ^ (m + 1)) ^ t := (Nat.mul_pow 2 _ t).symm
    _ ≤ ((m + 1) ^ (m + 1)) ^ t := Nat.pow_le_pow_left hbase t
    _ = (m + 1) ^ (t * (m + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm (m + 1) t]

/-! ### `PV1DWPHPProof`: `APC₁ = PV₁ + dWPHP` Sequent Calculus & Randomized `PV₁` Witnessing -/

/-- Gentzen sequent calculus `PV1DWPHPProof` for Jeřábek's `APC₁ = PV₁ + dWPHP(PV₁)` (`b = false`)
and relativized `APC₁(α) = PV₁(α) + dWPHP(PV₁(α))` (`b = true`), extending `PV1SeqProof` (`PV₁` +
open `PIND`) with the retraction dual weak pigeonhole elimination rule `dwphpElim` over a `Σ₁ᵇ`
search target `∃ y, target(y, x̄)`. -/
inductive PV1DWPHPProof (b : Bool) :
    ∀ {ctx : Nat}, List (PV1QFFormula b ctx) → List (PV1QFFormula b ctx) →
      PV1QFFormula b (ctx + 1) → Prop
  | ax {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ : PV1QFFormula b ctx} :
      φ ∈ Γ → φ ∈ Δ → PV1DWPHPProof b Γ Δ target
  | eqAx {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ : PV1QFFormula b ctx} :
      PV1EqAx b ctx φ → PV1DWPHPProof b Γ (φ :: Δ) target
  | botL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)} :
      .bot ∈ Γ → PV1DWPHPProof b Γ Δ target
  | topR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)} :
      .top ∈ Δ → PV1DWPHPProof b Γ Δ target
  | negL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ : PV1QFFormula b ctx} :
      PV1DWPHPProof b Γ (φ :: Δ) target → PV1DWPHPProof b (.neg φ :: Γ) Δ target
  | negR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ : PV1QFFormula b ctx} :
      PV1DWPHPProof b (φ :: Γ) Δ target → PV1DWPHPProof b Γ (.neg φ :: Δ) target
  | conjL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ ψ : PV1QFFormula b ctx} :
      PV1DWPHPProof b (φ :: ψ :: Γ) Δ target → PV1DWPHPProof b (.conj φ ψ :: Γ) Δ target
  | conjR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ ψ : PV1QFFormula b ctx} :
      PV1DWPHPProof b Γ (φ :: Δ) target → PV1DWPHPProof b Γ (ψ :: Δ) target →
      PV1DWPHPProof b Γ (.conj φ ψ :: Δ) target
  | disjL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ ψ : PV1QFFormula b ctx} :
      PV1DWPHPProof b (φ :: Γ) Δ target → PV1DWPHPProof b (ψ :: Γ) Δ target →
      PV1DWPHPProof b (.disj φ ψ :: Γ) Δ target
  | disjR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ ψ : PV1QFFormula b ctx} :
      PV1DWPHPProof b Γ (φ :: ψ :: Δ) target → PV1DWPHPProof b Γ (.disj φ ψ :: Δ) target
  | implL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ ψ : PV1QFFormula b ctx} :
      PV1DWPHPProof b Γ (φ :: Δ) target → PV1DWPHPProof b (ψ :: Γ) Δ target →
      PV1DWPHPProof b (.impl φ ψ :: Γ) Δ target
  | implR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ ψ : PV1QFFormula b ctx} :
      PV1DWPHPProof b (φ :: Γ) (ψ :: Δ) target → PV1DWPHPProof b Γ (.impl φ ψ :: Δ) target
  | cut {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      (A : PV1QFFormula b ctx) :
      PV1DWPHPProof b Γ (A :: Δ) target → PV1DWPHPProof b (A :: Γ) Δ target →
      PV1DWPHPProof b Γ Δ target
  | eqRefl {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      (t : PV1Term b ctx) :
      PV1DWPHPProof b Γ (.eq t t :: Δ) target
  | eqSubst {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      (t₁ t₂ : PV1Term b ctx) (φ : PV1QFFormula b (ctx + 1)) :
      PV1DWPHPProof b (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂) :: Δ) target
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (PV1QFFormula b ctx)}
      {target : PV1QFFormula b (ctx + 1)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      PV1DWPHPProof b Γ₁ Δ₁ target → PV1DWPHPProof b Γ₂ Δ₂ target
  | exR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      (t : PV1Term b ctx) :
      PV1DWPHPProof b Γ (target.subst (substOne t) :: Δ) target →
      PV1DWPHPProof b Γ Δ target
  | pind {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      (φ : PV1QFFormula b (ctx + 1)) (t : PV1Term b ctx) :
      PV1DWPHPProof b Γ (φ.subst (substOne zeroTerm) :: Δ) target →
      PV1DWPHPProof b (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) (target.rename (liftRen Fin.succ)) →
      PV1DWPHPProof b Γ (φ.subst (substOne t) :: Δ) target
  | dwphpElim {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      (a : PV1Term b ctx) (F u : PV1Term b (ctx + 1)) :
      PV1DWPHPProof b
        (inLargeDom (.var 0) (a.rename Fin.succ) ::
         .impl (inSmallDom u (a.rename Fin.succ))
           (.neg (.eq (F.subst (substZeroInPlace u)) (.var 0))) ::
         Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ))
        (target.rename (liftRen Fin.succ)) →
      PV1DWPHPProof b Γ Δ target

/-- Embed any `PV1SeqProof b Γ Δ target` conservatively into `PV1DWPHPProof b Γ Δ target`. -/
theorem PV1DWPHPProof.ofPV1Seq {b : Bool} {ctx : Nat}
    {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
    (π : PV1SeqProof b Γ Δ target) : PV1DWPHPProof b Γ Δ target := by
  induction π with
  | ax h1 h2 => exact .ax h1 h2
  | eqAx h => exact .eqAx h
  | botL h => exact .botL h
  | topR h => exact .topR h
  | negL _ ih => exact .negL ih
  | negR _ ih => exact .negR ih
  | conjL _ ih => exact .conjL ih
  | conjR _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL _ _ ih1 ih2 => exact .implL ih1 ih2
  | implR _ ih => exact .implR ih
  | cut A _ _ ih1 ih2 => exact .cut A ih1 ih2
  | eqRefl t => exact .eqRefl t
  | eqSubst t₁ t₂ φ => exact .eqSubst t₁ t₂ φ
  | weaken hΓ hΔ _ ih => exact .weaken hΓ hΔ ih
  | exR t _ ih => exact .exR t ih
  | pind φ t _ _ ihB ihS => exact .pind φ t ihB ihS

private theorem qf_subst_rename_id_local {b : Bool} {ctx₁ ctx₂ : Nat}
    (r : Fin ctx₁ → Fin ctx₂) (σ : Fin ctx₂ → PV1Term b ctx₁)
    (hid : ∀ i : Fin ctx₁, σ (r i) = .var i) :
    ∀ q : PV1QFFormula b ctx₁, (q.rename r).subst σ = q := by
  have ht : ∀ t : PV1Term b ctx₁, (t.rename r).subst σ = t := by
    intro t; induction t with
    | var i => exact hid i
    | app f args ih =>
        simp only [PV1Term.rename, PV1Term.subst]
        congr 1; funext j; exact ih j
  intro q; induction q with
  | bot | top => rfl
  | eq t₁ t₂ => exact congrArg₂ PV1QFFormula.eq (ht t₁) (ht t₂)
  | le t₁ t₂ => exact congrArg₂ PV1QFFormula.le (ht t₁) (ht t₂)
  | neg q ih => exact congrArg PV1QFFormula.neg ih
  | conj q₁ q₂ ih₁ ih₂ => exact congrArg₂ PV1QFFormula.conj ih₁ ih₂
  | disj q₁ q₂ ih₁ ih₂ => exact congrArg₂ PV1QFFormula.disj ih₁ ih₂
  | impl q₁ q₂ ih₁ ih₂ => exact congrArg₂ PV1QFFormula.impl ih₁ ih₂

/-- Relativized `PV1DWPHPProof true` derives `pv1RwphpBody` (`rwPHP(α)`), strictly separating
`PV1DWPHPProof` (`APC₁(α)`) from `PV1SeqProof` (`pv1_unprovable_rwphp`). -/
theorem pv1DWPHP_proves_rwphp : PV1DWPHPProof true [] [] pv1RwphpBody := by
  let a0 : PV1Term true 1 := .var 0
  let F : PV1Term true 2 := oracleFTerm (.var 1) (.var 0)
  let u : PV1Term true 2 := oracleGTerm (.var 1) (.var 0)
  refine .dwphpElim a0 F u (.exR (.var 0) ?_)
  have hsub : (pv1RwphpBody.rename (liftRen Fin.succ)).subst (substOne (.var 0)) = pv1RwphpBody :=
    qf_subst_rename_id_local (liftRen Fin.succ) (substOne (.var 0))
      (fun i => by cases i using Fin.cases <;> rfl) pv1RwphpBody
  have hFu : F.subst (substZeroInPlace u) =
      oracleFTerm (.var 1) (oracleGTerm (.var 1) (.var 0)) := by
    simp only [F, u, oracleFTerm, oracleGTerm, PV1Term.subst]
    congr 1; funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with | zero => rfl | succ k => exact Fin.elim0 k
  have ha : a0.rename Fin.succ = (.var 1 : PV1Term true 2) := rfl
  rw [hsub, hFu, ha]
  refine .conjR (.ax List.mem_cons_self List.mem_cons_self) ?_
  refine .weaken (Γ₁ := [.impl (inSmallDom u (.var 1))
      (.neg (.eq (oracleFTerm (.var 1) (oracleGTerm (.var 1) (.var 0))) (.var 0)))])
    (Δ₁ := [.neg (.eq (oracleFTerm (.var 1) (oracleGTerm (.var 1) (.var 0))) (.var 0))])
    (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h) ?_
  exact .implL (.eqAx (.oracleGDom rfl (.var 1) (.var 0)))
    (.ax List.mem_cons_self List.mem_cons_self)

private theorem all_range_good {N D : Nat} {P : Nat → Bool} (h : ∀ x, P x = true) :
    2 ^ N ≤ 2 ^ D * ((List.range (2 ^ N)).filter P).length := by
  have hf : (List.range (2 ^ N)).filter P = List.range (2 ^ N) :=
    List.filter_eq_self.mpr fun x _ => h x
  rw [hf, List.length_range]
  have hd : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ N) hd

private theorem filter_mono_pow_bound {N D₁ D : Nat} {P Q : Nat → Bool}
    (hD : D₁ ≤ D) (himp : ∀ x, P x = true → Q x = true)
    (h : 2 ^ N ≤ 2 ^ D₁ * ((List.range (2 ^ N)).filter P).length) :
    2 ^ N ≤ 2 ^ D * ((List.range (2 ^ N)).filter Q).length := by
  have hsub : ((List.range (2 ^ N)).filter P).length ≤
      ((List.range (2 ^ N)).filter Q).length :=
    list_nodup_sub_length_le (List.nodup_range.filter _) fun x hx =>
      let ⟨hr, hp⟩ := List.mem_filter.mp hx
      List.mem_filter.mpr ⟨hr, himp x hp⟩
  exact Nat.le_trans h (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.le_succ 1) hD) hsub)

private theorem forall_cons_dwp {α : Type} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := fun _ hx =>
  (List.mem_cons.mp hx).elim (· ▸ ha) (hl _)

private theorem tail_all_dwp {α : Type} {P : α → Prop} {a : α} {l : List α}
    (h : ∀ x ∈ a :: l, P x) : ∀ x ∈ l, P x :=
  fun x hx => h x (List.mem_cons_of_mem a hx)

/-- **Theorem 3A (`apc1_dwphp_randomized_witnessing`, Jeřábek 2004/2007):**
every `PV1DWPHPProof b Γ Δ target` constructively extracts:
- a constant `dWPHP` nesting depth `D : Nat`,
- a polynomial coin-budget `B : PolyBound`, and
- a single randomized `PV₁` witness term `w : PV1Term b (ctx + 1)` (`var 0 = coins`,
  `var i.succ = ρ i`),
such that on every oracle model `α`, environment `ρ` satisfying `Γ` and falsifying `Δ`, and coin
length `N_bits ≥ B.eval (maxBitLen ρ)`, at least a `2 ^ (-D)` fraction of `N_bits`-bit seeds
`coins ∈ [0, 2 ^ N_bits)` produce a genuine witness `y = evalTerm α (consEnv coins ρ) w` with
`evalQF α (consEnv y ρ) target = true`. -/
theorem apc1_dwphp_randomized_witnessing {b : Bool} {ctx : Nat}
    {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
    (π : PV1DWPHPProof b Γ Δ target) :
    ∃ (D : Nat) (B : PolyBound) (w : PV1Term b (ctx + 1)),
      ∀ (α : OracleFamily) (ρ : Fin ctx → Nat),
        (∀ γ ∈ Γ, evalQF α ρ γ = true) →
        (∀ δ ∈ Δ, evalQF α ρ δ = false) →
        ∀ N_bits : Nat, B.eval (maxBitLen ρ) ≤ N_bits →
          2 ^ N_bits ≤ 2 ^ D *
            ((List.range (2 ^ N_bits)).filter
              (fun coins => evalQF α (consEnv (evalTerm α (consEnv coins ρ) w) ρ) target)).length := by
  induction π with
  | ax h1 h2 =>
      exact ⟨0, .const 0, zeroTerm, fun α ρ hΓ hΔ _ _ => by
        have h := (hΓ _ h1).symm.trans (hΔ _ h2); cases h⟩
  | eqAx hax =>
      exact ⟨0, .const 0, zeroTerm, fun α ρ _ hΔ _ _ => by
        have h := (pv1EqAx_sound α ρ hax).symm.trans (hΔ _ List.mem_cons_self); cases h⟩
  | botL h =>
      exact ⟨0, .const 0, zeroTerm, fun α ρ hΓ _ _ _ => by have h' := hΓ _ h; cases h'⟩
  | topR h =>
      exact ⟨0, .const 0, zeroTerm, fun α ρ _ hΔ _ _ => by have h' := hΔ _ h; cases h'⟩
  | negL _ ih =>
      rcases ih with ⟨D, B, w, hw⟩
      exact ⟨D, B, w, fun α ρ hΓ hΔ N hN => hw α ρ (tail_all_dwp hΓ)
        (forall_cons_dwp (by
          have hn := hΓ _ List.mem_cons_self; simp only [evalQF, Bool.not_eq_true'] at hn; exact hn)
          hΔ) N hN⟩
  | negR _ ih =>
      rcases ih with ⟨D, B, w, hw⟩
      exact ⟨D, B, w, fun α ρ hΓ hΔ N hN => hw α ρ
        (forall_cons_dwp (by
          have hn := hΔ _ List.mem_cons_self; simp only [evalQF, Bool.not_eq_false'] at hn; exact hn)
          hΓ) (tail_all_dwp hΔ) N hN⟩
  | conjL _ ih =>
      rcases ih with ⟨D, B, w, hw⟩
      exact ⟨D, B, w, fun α ρ hΓ hΔ N hN =>
        let hc := (Bool.and_eq_true _ _).mp (hΓ _ List.mem_cons_self)
        hw α ρ (forall_cons_dwp hc.1 (forall_cons_dwp hc.2 (tail_all_dwp hΓ))) hΔ N hN⟩
  | @conjR _ _ _ tgt φ ψ _ _ ih1 ih2 =>
      rcases ih1 with ⟨D₁, B₁, w₁, hw₁⟩; rcases ih2 with ⟨D₂, B₂, w₂, hw₂⟩
      let tgtC := tgt.rename (liftRen Fin.succ)
      refine ⟨Nat.max D₁ D₂, B₁.max B₂, combineWitnessTerm tgtC w₁ w₂, fun α ρ hΓ hΔ N hN => ?_⟩
      rcases Bool.and_eq_false_iff.mp (hΔ _ List.mem_cons_self) with h1 | h2
      · refine filter_mono_pow_bound (Nat.le_max_left D₁ D₂) (fun coins hc => ?_)
          (hw₁ α ρ hΓ (forall_cons_dwp h1 (tail_all_dwp hΔ)) N
            (Nat.le_trans (PolyBound.le_eval_max_left B₁ B₂ _) hN))
        have hcomb := evalQF_combineWitnessTerm α (consEnv coins ρ) tgtC w₁ w₂
          (Or.inl (by simpa only [tgtC, evalQF_weakenTarget] using hc))
        simpa only [tgtC, evalQF_weakenTarget] using hcomb
      · refine filter_mono_pow_bound (Nat.le_max_right D₁ D₂) (fun coins hc => ?_)
          (hw₂ α ρ hΓ (forall_cons_dwp h2 (tail_all_dwp hΔ)) N
            (Nat.le_trans (PolyBound.le_eval_max_right B₁ B₂ _) hN))
        have hcomb := evalQF_combineWitnessTerm α (consEnv coins ρ) tgtC w₁ w₂
          (Or.inr (by simpa only [tgtC, evalQF_weakenTarget] using hc))
        simpa only [tgtC, evalQF_weakenTarget] using hcomb
  | @disjL _ _ _ tgt φ ψ _ _ ih1 ih2 =>
      rcases ih1 with ⟨D₁, B₁, w₁, hw₁⟩; rcases ih2 with ⟨D₂, B₂, w₂, hw₂⟩
      let tgtC := tgt.rename (liftRen Fin.succ)
      refine ⟨Nat.max D₁ D₂, B₁.max B₂, combineWitnessTerm tgtC w₁ w₂, fun α ρ hΓ hΔ N hN => ?_⟩
      rcases (Bool.or_eq_true _ _).mp (hΓ _ List.mem_cons_self) with h1 | h2
      · refine filter_mono_pow_bound (Nat.le_max_left D₁ D₂) (fun coins hc => ?_)
          (hw₁ α ρ (forall_cons_dwp h1 (tail_all_dwp hΓ)) hΔ N
            (Nat.le_trans (PolyBound.le_eval_max_left B₁ B₂ _) hN))
        simpa only [tgtC, evalQF_weakenTarget] using
          evalQF_combineWitnessTerm α (consEnv coins ρ) tgtC w₁ w₂
            (Or.inl (by simpa only [tgtC, evalQF_weakenTarget] using hc))
      · refine filter_mono_pow_bound (Nat.le_max_right D₁ D₂) (fun coins hc => ?_)
          (hw₂ α ρ (forall_cons_dwp h2 (tail_all_dwp hΓ)) hΔ N
            (Nat.le_trans (PolyBound.le_eval_max_right B₁ B₂ _) hN))
        simpa only [tgtC, evalQF_weakenTarget] using
          evalQF_combineWitnessTerm α (consEnv coins ρ) tgtC w₁ w₂
            (Or.inr (by simpa only [tgtC, evalQF_weakenTarget] using hc))
  | disjR _ ih =>
      rcases ih with ⟨D, B, w, hw⟩
      exact ⟨D, B, w, fun α ρ hΓ hΔ N hN =>
        let hd := Bool.or_eq_false_iff.mp (hΔ _ List.mem_cons_self)
        hw α ρ hΓ (forall_cons_dwp hd.1 (forall_cons_dwp hd.2 (tail_all_dwp hΔ))) N hN⟩
  | @implL _ _ _ tgt φ ψ _ _ ih1 ih2 =>
      rcases ih1 with ⟨D₁, B₁, w₁, hw₁⟩; rcases ih2 with ⟨D₂, B₂, w₂, hw₂⟩
      let tgtC := tgt.rename (liftRen Fin.succ)
      refine ⟨Nat.max D₁ D₂, B₁.max B₂, combineWitnessTerm tgtC w₁ w₂, fun α ρ hΓ hΔ N hN => ?_⟩
      have hi := hΓ _ List.mem_cons_self
      simp only [evalQF, Bool.or_eq_true, Bool.not_eq_true'] at hi
      rcases hi with h1 | h2
      · refine filter_mono_pow_bound (Nat.le_max_left D₁ D₂) (fun coins hc => ?_)
          (hw₁ α ρ (tail_all_dwp hΓ) (forall_cons_dwp h1 hΔ) N
            (Nat.le_trans (PolyBound.le_eval_max_left B₁ B₂ _) hN))
        simpa only [tgtC, evalQF_weakenTarget] using
          evalQF_combineWitnessTerm α (consEnv coins ρ) tgtC w₁ w₂
            (Or.inl (by simpa only [tgtC, evalQF_weakenTarget] using hc))
      · refine filter_mono_pow_bound (Nat.le_max_right D₁ D₂) (fun coins hc => ?_)
          (hw₂ α ρ (forall_cons_dwp h2 (tail_all_dwp hΓ)) hΔ N
            (Nat.le_trans (PolyBound.le_eval_max_right B₁ B₂ _) hN))
        simpa only [tgtC, evalQF_weakenTarget] using
          evalQF_combineWitnessTerm α (consEnv coins ρ) tgtC w₁ w₂
            (Or.inr (by simpa only [tgtC, evalQF_weakenTarget] using hc))
  | implR _ ih =>
      rcases ih with ⟨D, B, w, hw⟩
      refine ⟨D, B, w, fun α ρ hΓ hΔ N hN => ?_⟩
      have hi := hΔ _ List.mem_cons_self
      simp only [evalQF, Bool.or_eq_false_iff, Bool.not_eq_false'] at hi
      exact hw α ρ (forall_cons_dwp hi.1 hΓ) (forall_cons_dwp hi.2 (tail_all_dwp hΔ)) N hN
  | @cut _ _ _ tgt A _ _ ih1 ih2 =>
      rcases ih1 with ⟨D₁, B₁, w₁, hw₁⟩; rcases ih2 with ⟨D₂, B₂, w₂, hw₂⟩
      let tgtC := tgt.rename (liftRen Fin.succ)
      refine ⟨Nat.max D₁ D₂, B₁.max B₂, combineWitnessTerm tgtC w₁ w₂, fun α ρ hΓ hΔ N hN => ?_⟩
      cases hA : evalQF α ρ A with
      | false =>
          refine filter_mono_pow_bound (Nat.le_max_left D₁ D₂) (fun coins hc => ?_)
            (hw₁ α ρ hΓ (forall_cons_dwp hA hΔ) N
              (Nat.le_trans (PolyBound.le_eval_max_left B₁ B₂ _) hN))
          simpa only [tgtC, evalQF_weakenTarget] using
            evalQF_combineWitnessTerm α (consEnv coins ρ) tgtC w₁ w₂
              (Or.inl (by simpa only [tgtC, evalQF_weakenTarget] using hc))
      | true =>
          refine filter_mono_pow_bound (Nat.le_max_right D₁ D₂) (fun coins hc => ?_)
            (hw₂ α ρ (forall_cons_dwp hA hΓ) hΔ N
              (Nat.le_trans (PolyBound.le_eval_max_right B₁ B₂ _) hN))
          simpa only [tgtC, evalQF_weakenTarget] using
            evalQF_combineWitnessTerm α (consEnv coins ρ) tgtC w₁ w₂
              (Or.inr (by simpa only [tgtC, evalQF_weakenTarget] using hc))
  | eqRefl _ =>
      exact ⟨0, .const 0, zeroTerm, fun α ρ _ hΔ _ _ => by
        have hf := hΔ _ List.mem_cons_self; simp only [evalQF, decide_true] at hf; cases hf⟩
  | eqSubst t₁ t₂ φ =>
      exact ⟨0, .const 0, zeroTerm, fun α ρ hΓ hΔ _ _ => by
        have heq := decide_eq_true_eq.mp (hΓ _ List.mem_cons_self)
        have h1 := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have h2 := hΔ _ List.mem_cons_self
        rw [evalQF_substOne, heq] at h1; rw [evalQF_substOne, h1] at h2; cases h2⟩
  | weaken hΓ hΔ _ ih =>
      rcases ih with ⟨D, B, w, hw⟩
      exact ⟨D, B, w, fun α ρ h1 h2 N hN =>
        hw α ρ (fun γ h => h1 γ (hΓ γ h)) (fun δ h => h2 δ (hΔ δ h)) N hN⟩
  | @exR _ _ _ tgt t _ ih =>
      rcases ih with ⟨D, B, w, hw⟩
      let tgtC := tgt.rename (liftRen Fin.succ)
      let t' := t.rename Fin.succ
      refine ⟨D, B, combineWitnessTerm tgtC t' w, fun α ρ hΓ hΔ N hN => ?_⟩
      cases ht : evalQF α (consEnv (evalTerm α ρ t) ρ) tgt with
      | true =>
          refine all_range_good fun coins => ?_
          simpa only [tgtC, evalQF_weakenTarget] using
            evalQF_combineWitnessTerm α (consEnv coins ρ) tgtC t' w
              (Or.inl (by simpa only [t', tgtC, evalTerm_weaken, evalQF_weakenTarget] using ht))
      | false =>
          refine filter_mono_pow_bound (Nat.le_refl D) (fun coins hc => ?_)
            (hw α ρ hΓ (forall_cons_dwp (by rw [evalQF_substOne]; exact ht) hΔ) N hN)
          simpa only [tgtC, evalQF_weakenTarget] using
            evalQF_combineWitnessTerm α (consEnv coins ρ) tgtC t' w
              (Or.inr (by simpa only [tgtC, evalQF_weakenTarget] using hc))
  | @pind _ _ _ tgt φ t _ _ ihBase ihStep =>
      rcases ihBase with ⟨D₀, B₀, w₀, hw₀⟩; rcases ihStep with ⟨D₁, B₁, w₁, hw₁⟩
      let aStar := pindFailPointTerm φ t
      let envP := PolyBound.id.max (lenPoly aStar.toFunc)
      let B := B₀.max (B₁.comp envP)
      let tgtC := tgt.rename (liftRen Fin.succ)
      let w₁Inst := w₁.subst (liftSubst (substOne aStar))
      refine ⟨Nat.max D₀ D₁, B, combineWitnessTerm tgtC w₀ w₁Inst, fun α ρ hΓ hΔ N hN => ?_⟩
      cases h0 : evalQF α (consEnv 0 ρ) φ with
      | false =>
          refine filter_mono_pow_bound (Nat.le_max_left D₀ D₁) (fun coins hc => ?_)
            (hw₀ α ρ hΓ (forall_cons_dwp (by rw [evalQF_substOne, evalTerm_zeroTerm]; exact h0)
              (tail_all_dwp hΔ)) N (Nat.le_trans (PolyBound.le_eval_max_left B₀ _ _) hN))
          simpa only [tgtC, evalQF_weakenTarget] using
            evalQF_combineWitnessTerm α (consEnv coins ρ) tgtC w₀ w₁Inst
              (Or.inl (by simpa only [tgtC, evalQF_weakenTarget] using hc))
      | true =>
          have ht : evalQF α (consEnv (evalTerm α ρ t) ρ) φ = false := by
            simpa only [evalQF_substOne] using hΔ _ List.mem_cons_self
          obtain ⟨hdiv, hfail⟩ := evalQF_pindFailPointTerm α ρ φ t h0 ht
          set xStar := evalTerm α ρ aStar
          have hxBit : maxBitLen (consEnv xStar ρ) ≤ envP.eval (maxBitLen ρ) := by
            rw [maxBitLen_consEnv]
            have h1 : bitLen xStar ≤ (lenPoly aStar.toFunc).eval (maxBitLen ρ) := by
              dsimp only [xStar]; rw [← evalPV1_termToFunc]; exact pv1_rel_poly_bitLen α aStar.toFunc ρ
            have h2 : maxBitLen ρ ≤ PolyBound.id.eval (maxBitLen ρ) := by
              simp only [PolyBound.eval_id]; exact Nat.le_succ _
            exact Nat.max_le.mpr ⟨Nat.le_trans h1 (PolyBound.le_eval_max_right _ _ _),
              Nat.le_trans h2 (PolyBound.le_eval_max_left _ _ _)⟩
          have hN₁ : B₁.eval (maxBitLen (consEnv xStar ρ)) ≤ N :=
            Nat.le_trans (B₁.eval_mono hxBit)
              (Nat.le_trans (PolyBound.le_eval_comp B₁ envP _)
                (Nat.le_trans (PolyBound.le_eval_max_right B₀ _ _) hN))
          have hstep := hw₁ α (consEnv xStar ρ)
            (forall_cons_dwp (by rw [evalQF_substZeroInPlace, evalTerm_halfTerm]; exact hdiv)
              (fun _ h => let ⟨γ₀, hγ₀, he⟩ := List.mem_map.mp h
                he ▸ by rw [evalQF_weaken]; exact hΓ γ₀ hγ₀))
            (forall_cons_dwp hfail
              (fun _ h => let ⟨δ₀, hδ₀, he⟩ := List.mem_map.mp h
                he ▸ by rw [evalQF_weaken]; exact hΔ δ₀ (List.mem_cons_of_mem _ hδ₀))) N hN₁
          refine filter_mono_pow_bound (Nat.le_max_right D₀ D₁) (fun coins hc => ?_) hstep
          have hwEq : evalTerm α (consEnv coins ρ) w₁Inst =
              evalTerm α (consEnv coins (consEnv xStar ρ)) w₁ := by
            simp only [w₁Inst, evalTerm_subst]
            congr 1; funext j; cases j using Fin.cases with
            | zero => rfl
            | succ j' =>
                cases j' using Fin.cases with
                | zero => exact evalTerm_weaken α coins ρ aStar
                | succ _ => rfl
          have hc' : evalQF α (consEnv (evalTerm α (consEnv coins ρ) w₁Inst) ρ) tgt = true := by
            rw [hwEq]; simpa only [evalQF_weakenTarget] using hc
          simpa only [tgtC, evalQF_weakenTarget] using
            evalQF_combineWitnessTerm α (consEnv coins ρ) tgtC w₀ w₁Inst
              (Or.inr (by simpa only [tgtC, evalQF_weakenTarget] using hc'))
  | @dwphpElim _ _ _ tgt a F u _ ih =>
      rcases ih with ⟨D₁, B₁, w₁, hw₁⟩
      let aLenP := (lenPoly a.toFunc).add (.const 1)
      let envP := PolyBound.id.max aLenP
      let B := aLenP.add (B₁.comp envP)
      let w := w₁.subst (coinSplitSubst a)
      refine ⟨D₁ + 1, B, w, fun α ρ hΓ hΔ N hN => ?_⟩
      let av := evalTerm α ρ a
      let n := bitLen av
      let k := n + 1
      have hk_le_P : k ≤ aLenP.eval (maxBitLen ρ) := by
        have haB : n ≤ (lenPoly a.toFunc).eval (maxBitLen ρ) := by
          dsimp only [n, av]; rw [← evalPV1_termToFunc]; exact pv1_rel_poly_bitLen α a.toFunc ρ
        have h1 : 1 ≤ (PolyBound.const 1).eval (maxBitLen ρ) := (PolyBound.const 1).eval_pos _
        exact Nat.le_trans (Nat.add_le_add haB h1) (PolyBound.le_eval_add _ _ _)
      have hsumB : aLenP.eval (maxBitLen ρ) + (B₁.comp envP).eval (maxBitLen ρ) ≤ N := by
        -- Wait: PolyBound.le_eval_add goes `p₁.eval M + p₂.eval M ≤ (p₁.add p₂).eval M`!
        exact Nat.le_trans (PolyBound.le_eval_add aLenP (B₁.comp envP) (maxBitLen ρ)) hN
      have hk_le_N : k ≤ N := by omega
      let M_bits := N - k
      have hN_eq : N = k + M_bits := by omega
      let Ffn : Nat → Nat := fun x => evalTerm α (consEnv x ρ) F
      let ufn : Nat → Nat := fun y => evalTerm α (consEnv y ρ) u
      have hgoodY : 2 ^ k ≤ 2 * ((List.range (2 ^ k)).filter (isRWPHPWit n Ffn ufn)).length := by
        have hg := rwphp_good_count_ge_half n Ffn ufn
        dsimp only [k]
        have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      rw [hN_eq]
      refine coin_split_count_bound (isRWPHPWit n Ffn ufn)
        (fun y rest => evalQF α (consEnv (evalTerm α (consEnv rest (consEnv y ρ)) w₁) (consEnv y ρ))
          (tgt.rename (liftRen Fin.succ)))
        (fun coins => evalQF α (consEnv (evalTerm α (consEnv coins ρ) w) ρ) tgt)
        hgoodY (fun y hylt hyok => ?_) (fun y rest hylt _ _ hpok => ?_)
      · obtain ⟨hyDom, hyImp⟩ := of_decide_eq_true hyok
        have hyBit : maxBitLen (consEnv y ρ) ≤ envP.eval (maxBitLen ρ) := by
          rw [maxBitLen_consEnv]
          have hyb : bitLen y ≤ k := bitLen_le_iff_lt_two_pow.mpr hylt
          have h1 : bitLen y ≤ aLenP.eval (maxBitLen ρ) := Nat.le_trans hyb hk_le_P
          have h2 : maxBitLen ρ ≤ PolyBound.id.eval (maxBitLen ρ) := by
            simp only [PolyBound.eval_id]; exact Nat.le_succ _
          exact Nat.max_le.mpr ⟨Nat.le_trans h1 (PolyBound.le_eval_max_right _ _ _),
            Nat.le_trans h2 (PolyBound.le_eval_max_left _ _ _)⟩
        have hM : B₁.eval (maxBitLen (consEnv y ρ)) ≤ M_bits := by
          have hc := Nat.le_trans (B₁.eval_mono hyBit) (PolyBound.le_eval_comp B₁ envP _)
          omega
        have hLarge : evalQF α (consEnv y ρ) (inLargeDom (.var 0) (a.rename Fin.succ)) = true :=
          (evalQF_inLargeDom_iff α (consEnv y ρ) (.var 0) (a.rename Fin.succ)).mpr
            (by simpa only [evalTerm, consEnv_zero, evalTerm_weaken] using hyDom)
        have hRet : evalQF α (consEnv y ρ)
            (.impl (inSmallDom u (a.rename Fin.succ))
              (.neg (.eq (F.subst (substZeroInPlace u)) (.var 0)))) = true := by
          simp only [evalQF, Bool.or_eq_true, Bool.not_eq_true']
          by_cases hu : evalQF α (consEnv y ρ) (inSmallDom u (a.rename Fin.succ)) = true
          · right
            have hult : ufn y < 2 ^ n := by
              have h := (evalQF_inSmallDom_iff α (consEnv y ρ) u (a.rename Fin.succ)).mp hu
              simpa only [evalTerm_weaken] using h
            have hne : Ffn (ufn y) ≠ y := hyImp hult
            have hsubF : evalTerm α (consEnv y ρ) (F.subst (substZeroInPlace u)) = Ffn (ufn y) := by
              rw [evalTerm_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
            rw [hsubF]; simp only [evalTerm, consEnv_zero]; exact decide_eq_false hne
          · left; cases h : evalQF α (consEnv y ρ) (inSmallDom u (a.rename Fin.succ))
            · rfl
            · exact absurd h hu
        exact hw₁ α (consEnv y ρ)
          (forall_cons_dwp hLarge (forall_cons_dwp hRet
            (fun _ h => let ⟨γ₀, hγ₀, he⟩ := List.mem_map.mp h
              he ▸ by rw [evalQF_weaken]; exact hΓ γ₀ hγ₀)))
          (fun _ h => let ⟨δ₀, hδ₀, he⟩ := List.mem_map.mp h
            he ▸ by rw [evalQF_weaken]; exact hΔ δ₀ hδ₀)
          M_bits hM
      · have hpack := mod_div_pack k y rest hylt
        have hw_eval : evalTerm α (consEnv (y + 2 ^ k * rest) ρ) w =
            evalTerm α (consEnv rest (consEnv y ρ)) w₁ := by
          dsimp only [w]
          rw [evalTerm_subst, evalTerm_coinSplitSubst]
          change evalTerm α (consEnv ((y + 2 ^ k * rest) / 2 ^ k)
            (consEnv ((y + 2 ^ k * rest) % 2 ^ k) ρ)) w₁ = _
          rw [hpack.1, hpack.2]
        rw [hw_eval]
        simpa only [evalQF_weakenTarget] using hpok

/-- Standard-model soundness of `PV1DWPHPProof`, derived directly from
`apc1_dwphp_randomized_witnessing`. -/
theorem pv1DWPHP_sound {b : Bool} {ctx : Nat}
    {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
    (π : PV1DWPHPProof b Γ Δ target) (α : OracleFamily) (ρ : Fin ctx → Nat)
    (hΓ : ∀ γ ∈ Γ, evalQF α ρ γ = true) (hΔ : ∀ δ ∈ Δ, evalQF α ρ δ = false) :
    ∃ y : Nat, evalQF α (consEnv y ρ) target = true := by
  obtain ⟨D, B, w, hw⟩ := apc1_dwphp_randomized_witnessing π
  let N := B.eval (maxBitLen ρ)
  have hcnt := hw α ρ hΓ hΔ N (Nat.le_refl N)
  have hpos : 0 < 2 ^ N := Nat.two_pow_pos N
  cases hL : (List.range (2 ^ N)).filter
      (fun coins => evalQF α (consEnv (evalTerm α (consEnv coins ρ) w) ρ) target) with
  | nil => rw [hL, List.length_nil, Nat.mul_zero] at hcnt; omega
  | cons c cs =>
      have hc : c ∈ (List.range (2 ^ N)).filter
          (fun coins => evalQF α (consEnv (evalTerm α (consEnv coins ρ) w) ρ) target) := by
        rw [hL]; exact List.mem_cons_self
      exact ⟨evalTerm α (consEnv c ρ) w, (List.mem_filter.mp hc).2⟩

/-- `q`-trial independent `PV₁` witness amplifier: peels `|sliceRef(ρ)| + 1` bits per trial from
`var 0 = coins` (`q` times) and combines candidate witnesses via `combineWitnessTerm`. -/
def amplifyWitnessTerm {b : Bool} {ctx : Nat} (sliceRef : PV1Term b ctx)
    (target : PV1QFFormula b (ctx + 1)) (w : PV1Term b (ctx + 1)) : Nat → PV1Term b (ctx + 1)
  | 0 => zeroTerm
  | q + 1 =>
      let headWit := w.subst (Fin.cases (lowCoinsTerm sliceRef) (fun i => .var i.succ))
      let tailWit := (amplifyWitnessTerm sliceRef target w q).subst
        (Fin.cases (restCoinsTerm sliceRef) (fun i => .var i.succ))
      combineWitnessTerm (target.rename (liftRen Fin.succ)) headWit tailWit

private theorem bad_split_count_le {k R_bits : Nat}
    (badHead badTail badSeed : Nat → Bool)
    (hImp : ∀ y r : Nat, y < 2 ^ k → r < 2 ^ R_bits →
      badSeed (y + 2 ^ k * r) = true → badHead y = true ∧ badTail r = true) :
    ((List.range (2 ^ (k + R_bits))).filter badSeed).length ≤
      ((List.range (2 ^ k)).filter badHead).length *
      ((List.range (2 ^ R_bits)).filter badTail).length := by
  let ys := (List.range (2 ^ k)).filter badHead
  let rs := (List.range (2 ^ R_bits)).filter badTail
  let pairs := ys.flatMap (fun y => rs.map (fun r => y + 2 ^ k * r))
  have hlen : pairs.length = ys.length * rs.length := by
    have hgen : ∀ l : List Nat,
        (l.flatMap (fun y => rs.map (fun r => y + 2 ^ k * r))).length = l.length * rs.length := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ih => simp [List.flatMap_cons, List.length_append, ih, Nat.add_mul]; omega
    exact hgen ys
  rw [← hlen]
  refine list_nodup_sub_length_le (List.nodup_range.filter _) fun z hz => ?_
  obtain ⟨hzr, hzb⟩ := List.mem_filter.mp hz
  have hzlt : z < 2 ^ (k + R_bits) := List.mem_range.mp hzr
  have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k
  let y := z % 2 ^ k
  let r := z / 2 ^ k
  have hylt : y < 2 ^ k := Nat.mod_lt z hkpos
  have hzeq : z = y + 2 ^ k * r := by
    dsimp only [y, r]; have hd := Nat.div_add_mod z (2 ^ k); omega
  have hrlt : r < 2 ^ R_bits := by
    rw [Nat.pow_add] at hzlt
    rcases Nat.lt_or_ge r (2 ^ R_bits) with hr | hge
    · exact hr
    · have hmul : 2 ^ k * 2 ^ R_bits ≤ 2 ^ k * r := Nat.mul_le_mul_left _ hge
      omega
  obtain ⟨hyB, hrB⟩ := hImp y r hylt hrlt (hzeq ▸ hzb)
  rw [hzeq]
  exact List.mem_flatMap.mpr ⟨y, List.mem_filter.mpr ⟨List.mem_range.mpr hylt, hyB⟩,
    List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨List.mem_range.mpr hrlt, hrB⟩, rfl⟩⟩

/-- **Theorem 3B (`apc1_dwphp_witnessing_amplified`):**
for every error parameter `t : Nat`, any `PV1DWPHPProof b Γ Δ target` constructively compiles into a
single `PV₁` term `w_amp : PV1Term b (ctx + 1)` and polynomial coin-budget `B_amp : PolyBound`
whose failure density on `N_bits ≥ B_amp.eval (maxBitLen ρ)` is at most `2 ^ (-t)`:
`2 ^ t * failCount ≤ 2 ^ N_bits` (equivalently `2 ^ t * goodCount ≥ (2 ^ t - 1) * 2 ^ N_bits`).
When `b = false`, `w_amp.toFunc` compiles directly to a clocked polynomial-time `BinaryMachine`
transducer (`BMPolyTimeFn`). -/
theorem apc1_dwphp_witnessing_amplified {b : Bool} {ctx : Nat}
    {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
    (π : PV1DWPHPProof b Γ Δ target) (t : Nat) :
    ∃ (B_amp : PolyBound) (w_amp : PV1Term b (ctx + 1)),
      ∀ (α : OracleFamily) (ρ : Fin ctx → Nat),
        (∀ γ ∈ Γ, evalQF α ρ γ = true) →
        (∀ δ ∈ Δ, evalQF α ρ δ = false) →
        ∀ N_bits : Nat, B_amp.eval (maxBitLen ρ) ≤ N_bits →
          2 ^ t *
            ((List.range (2 ^ N_bits)).filter
              (fun coins => !evalQF α (consEnv (evalTerm α (consEnv coins ρ) w_amp) ρ) target)).length ≤
            2 ^ N_bits := by
  obtain ⟨D, B, w, hw⟩ := apc1_dwphp_randomized_witnessing π
  let q := t * 2 ^ D
  let sliceRef : PV1Term b ctx := .app (polyBoundFunc ctx B) PV1Term.var
  let swPoly : PolyBound := (lenPoly sliceRef.toFunc).add (.const 1)
  let B_amp : PolyBound := (PolyBound.const q).mul swPoly
  let w_amp := amplifyWitnessTerm sliceRef target w q
  refine ⟨B_amp, w_amp, fun α ρ hΓ hΔ N_bits hN => ?_⟩
  let sw := bitLen (evalTerm α ρ sliceRef) + 1
  have hB_le_sw : B.eval (maxBitLen ρ) ≤ sw := by
    have hpow : 2 ^ (B.eval (maxBitLen ρ)) ≤ evalTerm α ρ sliceRef := by
      simpa only [sliceRef, evalTerm] using two_pow_le_evalPV1_polyBoundFunc α ctx B ρ
    have hlt : evalTerm α ρ sliceRef < 2 ^ bitLen (evalTerm α ρ sliceRef) := lt_two_pow_bitLen _
    have h2 : 2 ^ (B.eval (maxBitLen ρ)) < 2 ^ bitLen (evalTerm α ρ sliceRef) :=
      Nat.lt_of_le_of_lt hpow hlt
    rcases Nat.lt_or_ge (bitLen (evalTerm α ρ sliceRef)) (B.eval (maxBitLen ρ)) with hlt' | hge'
    · have hle2 : 2 ^ bitLen (evalTerm α ρ sliceRef) ≤ 2 ^ B.eval (maxBitLen ρ) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt hlt')
      omega
    · dsimp only [sw]; omega
  have hsw_le : sw ≤ swPoly.eval (maxBitLen ρ) := by
    have h1 : bitLen (evalTerm α ρ sliceRef) ≤ (lenPoly sliceRef.toFunc).eval (maxBitLen ρ) := by
      rw [← evalPV1_termToFunc]; exact pv1_rel_poly_bitLen α sliceRef.toFunc ρ
    exact Nat.le_trans (Nat.add_le_add h1 ((PolyBound.const 1).eval_pos _))
      (PolyBound.le_eval_add _ _ _)
  have hqsw_le : q * sw ≤ N_bits := by
    have hqc : q ≤ (PolyBound.const q).eval (maxBitLen ρ) := by
      rw [PolyBound.eval_const]; omega
    have hm : q * sw ≤ B_amp.eval (maxBitLen ρ) := by
      dsimp only [B_amp]; rw [PolyBound.eval_mul]
      exact Nat.mul_le_mul hqc hsw_le
    exact Nat.le_trans hm hN
  let R_bits := N_bits - q * sw
  have hN_eq : N_bits = q * sw + R_bits := by omega
  have hhead_bad : 2 ^ D *
      ((List.range (2 ^ sw)).filter
        (fun y => !evalQF α (consEnv (evalTerm α (consEnv y ρ) w) ρ) target)).length ≤
      (2 ^ D - 1) * 2 ^ sw := by
    have hgood := hw α ρ hΓ hΔ sw hB_le_sw
    have hpart := list_filter_add_not_length
      (fun y => evalQF α (consEnv (evalTerm α (consEnv y ρ) w) ρ) target) (List.range (2 ^ sw))
    rw [List.length_range] at hpart
    have hposD : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    have htot : 2 ^ D * 2 ^ sw =
        2 ^ D * ((List.range (2 ^ sw)).filter
          (fun y => evalQF α (consEnv (evalTerm α (consEnv y ρ) w) ρ) target)).length +
        2 ^ D * ((List.range (2 ^ sw)).filter
          (fun y => !evalQF α (consEnv (evalTerm α (consEnv y ρ) w) ρ) target)).length := by
      rw [← Nat.mul_add, hpart]
    have hsubD : (2 ^ D - 1) * 2 ^ sw + 2 ^ sw = 2 ^ D * 2 ^ sw := by
      calc (2 ^ D - 1) * 2 ^ sw + 2 ^ sw = ((2 ^ D - 1) + 1) * 2 ^ sw := by rw [Nat.add_mul, Nat.one_mul]
        _ = 2 ^ D * 2 ^ sw := by rw [Nat.sub_add_cancel hposD]
    omega
  have hiter : ∀ m : Nat,
      (2 ^ D) ^ m *
        ((List.range (2 ^ (m * sw + R_bits))).filter
          (fun coins => !evalQF α (consEnv
            (evalTerm α (consEnv coins ρ) (amplifyWitnessTerm sliceRef target w m)) ρ)
            target)).length ≤
      (2 ^ D - 1) ^ m * 2 ^ (m * sw + R_bits) := by
    intro m; induction m with
    | zero =>
        simp only [Nat.pow_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
        exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])
    | succ m ih =>
        have hexp : (m + 1) * sw + R_bits = sw + (m * sw + R_bits) := by ring
        rw [hexp]
        have hsp := bad_split_count_le (k := sw) (R_bits := m * sw + R_bits)
          (fun y => !evalQF α (consEnv (evalTerm α (consEnv y ρ) w) ρ) target)
          (fun r => !evalQF α (consEnv
            (evalTerm α (consEnv r ρ) (amplifyWitnessTerm sliceRef target w m)) ρ) target)
          (fun coins => !evalQF α (consEnv
            (evalTerm α (consEnv coins ρ) (amplifyWitnessTerm sliceRef target w (m + 1))) ρ) target)
          (fun y r hylt _ hbad => by
            have hpack := mod_div_pack sw y r hylt
            let headWit := w.subst (Fin.cases (lowCoinsTerm sliceRef) (fun i => .var i.succ))
            let tailWit := (amplifyWitnessTerm sliceRef target w m).subst
              (Fin.cases (restCoinsTerm sliceRef) (fun i => .var i.succ))
            have hhEq : evalTerm α (consEnv (y + 2 ^ sw * r) ρ) headWit =
                evalTerm α (consEnv y ρ) w := by
              simp only [headWit, evalTerm_subst]
              congr 1; funext j; cases j using Fin.cases with
              | zero => exact (evalTerm_lowCoinsTerm α _ ρ sliceRef).trans hpack.1
              | succ _ => rfl
            have htEq : evalTerm α (consEnv (y + 2 ^ sw * r) ρ) tailWit =
                evalTerm α (consEnv r ρ) (amplifyWitnessTerm sliceRef target w m) := by
              simp only [tailWit, evalTerm_subst]
              congr 1; funext j; cases j using Fin.cases with
              | zero => exact (evalTerm_restCoinsTerm α _ ρ sliceRef).trans hpack.2
              | succ _ => rfl
            refine ⟨?_, ?_⟩
            · cases hy : evalQF α (consEnv (evalTerm α (consEnv y ρ) w) ρ) target with
              | false => rfl
              | true =>
                  have hok := evalQF_combineWitnessTerm α (consEnv (y + 2 ^ sw * r) ρ)
                    (target.rename (liftRen Fin.succ)) headWit tailWit
                    (Or.inl (by rw [evalQF_weakenTarget, hhEq]; exact hy))
                  rw [evalQF_weakenTarget] at hok
                  change (!evalQF α (consEnv (evalTerm α (consEnv (y + 2 ^ sw * r) ρ)
                    (combineWitnessTerm (target.rename (liftRen Fin.succ)) headWit tailWit)) ρ)
                    target) = true at hbad
                  rw [hok] at hbad; cases hbad
            · cases hr : evalQF α (consEnv (evalTerm α (consEnv r ρ)
                  (amplifyWitnessTerm sliceRef target w m)) ρ) target with
              | false => rfl
              | true =>
                  have hok := evalQF_combineWitnessTerm α (consEnv (y + 2 ^ sw * r) ρ)
                    (target.rename (liftRen Fin.succ)) headWit tailWit
                    (Or.inr (by rw [evalQF_weakenTarget, htEq]; exact hr))
                  rw [evalQF_weakenTarget] at hok
                  change (!evalQF α (consEnv (evalTerm α (consEnv (y + 2 ^ sw * r) ρ)
                    (combineWitnessTerm (target.rename (liftRen Fin.succ)) headWit tailWit)) ρ)
                    target) = true at hbad
                  rw [hok] at hbad; cases hbad)
        calc (2 ^ D) ^ (m + 1) * _
            ≤ (2 ^ D) ^ (m + 1) * (_ * _) := Nat.mul_le_mul_left _ hsp
          _ = (2 ^ D * _) * ((2 ^ D) ^ m * _) := by rw [Nat.pow_succ]; ring
          _ ≤ ((2 ^ D - 1) * 2 ^ sw) * ((2 ^ D - 1) ^ m * 2 ^ (m * sw + R_bits)) :=
              Nat.mul_le_mul hhead_bad ih
          _ = (2 ^ D - 1) ^ (m + 1) * 2 ^ (sw + (m * sw + R_bits)) := by
              rw [Nat.pow_succ (2 ^ D - 1) m, Nat.pow_add 2 sw _]; ring
  have hq := hiter q
  rw [← hN_eq] at hq
  have hexpD := exp_decay_pow_bound D t
  have hmul : (2 ^ D) ^ q *
      (2 ^ t * ((List.range (2 ^ N_bits)).filter
        (fun coins => !evalQF α (consEnv (evalTerm α (consEnv coins ρ) w_amp) ρ) target)).length) ≤
      (2 ^ D) ^ q * 2 ^ N_bits := by
    calc (2 ^ D) ^ q * (2 ^ t * _)
        = 2 ^ t * ((2 ^ D) ^ q * _) := by ring
      _ ≤ 2 ^ t * ((2 ^ D - 1) ^ q * 2 ^ N_bits) := Nat.mul_le_mul_left (2 ^ t) hq
      _ = (2 ^ t * (2 ^ D - 1) ^ (t * 2 ^ D)) * 2 ^ N_bits := by dsimp only [q]; ring
      _ ≤ (2 ^ D) ^ q * 2 ^ N_bits := Nat.mul_le_mul_right _ hexpD
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (Nat.two_pow_pos D))

/-- **Corollary 3B.1 (`apc1_lb_extracts_randomized_refuter`, Jeřábek / Pich 2015):**
if `APC₁` (`PV1DWPHPProof false [] [] (lbTargetQF f sizeBd)`) proves a fixed-function worst-case
circuit lower bound for `f`, then for every error exponent `t : Nat` there exist a polynomial coin
budget `B_amp : PolyBound` and a pure `PV₁` randomized refuter `refFn : PV1Func false 2`
(`BMPolyTimeFn` on `BinaryMachine`) that, on every `(N, C)` with `C ≤ sizeBd(N)` and every
`N_bits ≥ B_amp.eval (bitLen (pairNat N C))`, outputs a genuine counterexample `x ≤ N` with
`C(x) ≠ f(x)` on all but at most a `2 ^ (-t)` fraction of `N_bits`-bit random seeds. -/
theorem apc1_lb_extracts_randomized_refuter {f sizeBd : PV1Func false 1}
    (π : PV1DWPHPProof false [] [] (lbTargetQF f sizeBd)) (t : Nat) :
    ∃ (B_amp : PolyBound) (refFn : PV1Func false 2),
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn
        (fun w => natToBits (evalPV1Pure refFn (decodeNatVec w))) ∧
      ∀ (N C N_bits : Nat), C ≤ evalPV1Pure sizeBd (fun _ => N) →
        B_amp.eval (bitLen (pairNat N C)) ≤ N_bits →
        2 ^ t *
          ((List.range (2 ^ N_bits)).filter (fun coins =>
            let x := evalPV1Pure refFn (consEnv coins (fun _ => pairNat N C))
            !decide (x ≤ N ∧ evalCircuitNat C x ≠ evalPV1Pure f (fun _ => x)))).length ≤
          2 ^ N_bits := by
  obtain ⟨B_amp, w_amp, hw⟩ := apc1_dwphp_witnessing_amplified π t
  refine ⟨B_amp, w_amp.toFunc, KPTStudentTeacherAndT12PLS.pv1_to_bmPolyTimeFn w_amp.toFunc,
    fun N C N_bits hC hN => ?_⟩
  have hmax : maxBitLen (fun _ : Fin 1 => pairNat N C) = bitLen (pairNat N C) := by
    simp only [maxBitLen, Nat.max_zero]
  have hcnt := hw defaultOracleFamily (fun _ => pairNat N C)
    (fun _ h => nomatch h) (fun _ h => nomatch h) N_bits (hmax ▸ hN)
  have hfilt : (List.range (2 ^ N_bits)).filter (fun coins =>
      let x := evalPV1Pure w_amp.toFunc (consEnv coins (fun _ => pairNat N C))
      !decide (x ≤ N ∧ evalCircuitNat C x ≠ evalPV1Pure f (fun _ => x))) =
      (List.range (2 ^ N_bits)).filter (fun coins =>
        !evalQF defaultOracleFamily
          (consEnv (evalTerm defaultOracleFamily (consEnv coins (fun _ => pairNat N C)) w_amp)
            (fun _ => pairNat N C))
          (lbTargetQF f sizeBd)) := by
    refine List.filter_congr fun coins _ => ?_
    have hev : evalPV1Pure w_amp.toFunc (consEnv coins (fun _ => pairNat N C)) =
        evalTerm defaultOracleFamily (consEnv coins (fun _ => pairNat N C)) w_amp :=
      evalPV1_termToFunc defaultOracleFamily _ w_amp
    set x := evalTerm defaultOracleFamily (consEnv coins (fun _ => pairNat N C)) w_amp
    have hqfEq : evalQF defaultOracleFamily (consEnv x (fun _ => pairNat N C))
        (lbTargetQF f sizeBd) = evalQFPure (consEnv x (fun _ => pairNat N C))
        (lbTargetQF f sizeBd) := rfl
    dsimp only; rw [hev, hqfEq]
    cases h1 : decide (x ≤ N ∧ evalCircuitNat C x ≠ evalPV1Pure f (fun _ => x)) <;>
      cases h2 : evalQFPure (consEnv x (fun _ => pairNat N C)) (lbTargetQF f sizeBd)
    · rfl
    · exfalso; exact of_decide_eq_false h1 ((evalQFPure_lbTargetQF_iff f sizeBd x N C).mp h2 hC)
    · exfalso
      have hok : evalQFPure (consEnv x (fun _ => pairNat N C)) (lbTargetQF f sizeBd) = true :=
        (evalQFPure_lbTargetQF_iff f sizeBd x N C).mpr fun _ => of_decide_eq_true h1
      rw [h2] at hok; cases hok
    · rfl
  rw [hfilt]; exact hcnt

/-! ### `PV1DWPHPKPTProof`: Interactive `KPT` Learning / Reconstruction from `APC₁` Proofs -/

/-- Gentzen sequent calculus `PV1DWPHPKPTProof` extending `PV1KPTProof` (`PV₁` + open `PIND` +
`exR` / `allR` for `∀x̄ ∃y ∀z, target(z, y, x̄)`) with Jeřábek's retraction `dWPHP` elimination
rule `dwphpElim`, formalizing interactive `KPT` witnessing inside `APC₁ = PV₁ + dWPHP`
(Pich 2015, Krajíček–Oliveira 2017, Pich–Santhanam 2019). -/
inductive PV1DWPHPKPTProof (b : Bool) :
    ∀ {ctx : Nat}, List (PV1QFFormula b ctx) → List (PV1QFFormula b ctx) →
      List (PV1Term b ctx) → PV1QFFormula b (ctx + 2) → Prop
  | ax {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ : PV1QFFormula b ctx} :
      φ ∈ Γ → φ ∈ Δ → PV1DWPHPKPTProof b Γ Δ Θ target
  | eqAx {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ : PV1QFFormula b ctx} :
      PV1EqAx b ctx φ → PV1DWPHPKPTProof b Γ (φ :: Δ) Θ target
  | botL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} :
      .bot ∈ Γ → PV1DWPHPKPTProof b Γ Δ Θ target
  | topR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} :
      .top ∈ Δ → PV1DWPHPKPTProof b Γ Δ Θ target
  | negL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ : PV1QFFormula b ctx} :
      PV1DWPHPKPTProof b Γ (φ :: Δ) Θ target → PV1DWPHPKPTProof b (.neg φ :: Γ) Δ Θ target
  | negR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ : PV1QFFormula b ctx} :
      PV1DWPHPKPTProof b (φ :: Γ) Δ Θ target → PV1DWPHPKPTProof b Γ (.neg φ :: Δ) Θ target
  | conjL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ ψ : PV1QFFormula b ctx} :
      PV1DWPHPKPTProof b (φ :: ψ :: Γ) Δ Θ target → PV1DWPHPKPTProof b (.conj φ ψ :: Γ) Δ Θ target
  | conjR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ ψ : PV1QFFormula b ctx} :
      PV1DWPHPKPTProof b Γ (φ :: Δ) Θ target → PV1DWPHPKPTProof b Γ (ψ :: Δ) Θ target →
      PV1DWPHPKPTProof b Γ (.conj φ ψ :: Δ) Θ target
  | disjL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ ψ : PV1QFFormula b ctx} :
      PV1DWPHPKPTProof b (φ :: Γ) Δ Θ target → PV1DWPHPKPTProof b (ψ :: Γ) Δ Θ target →
      PV1DWPHPKPTProof b (.disj φ ψ :: Γ) Δ Θ target
  | disjR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ ψ : PV1QFFormula b ctx} :
      PV1DWPHPKPTProof b Γ (φ :: ψ :: Δ) Θ target → PV1DWPHPKPTProof b Γ (.disj φ ψ :: Δ) Θ target
  | implL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ ψ : PV1QFFormula b ctx} :
      PV1DWPHPKPTProof b Γ (φ :: Δ) Θ target → PV1DWPHPKPTProof b (ψ :: Γ) Δ Θ target →
      PV1DWPHPKPTProof b (.impl φ ψ :: Γ) Δ Θ target
  | implR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ ψ : PV1QFFormula b ctx} :
      PV1DWPHPKPTProof b (φ :: Γ) (ψ :: Δ) Θ target → PV1DWPHPKPTProof b Γ (.impl φ ψ :: Δ) Θ target
  | cut {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} (A : PV1QFFormula b ctx) :
      PV1DWPHPKPTProof b Γ (A :: Δ) Θ target → PV1DWPHPKPTProof b (A :: Γ) Δ Θ target →
      PV1DWPHPKPTProof b Γ Δ Θ target
  | eqRefl {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} (t : PV1Term b ctx) :
      PV1DWPHPKPTProof b Γ (.eq t t :: Δ) Θ target
  | eqSubst {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} (t₁ t₂ : PV1Term b ctx) (φ : PV1QFFormula b (ctx + 1)) :
      PV1DWPHPKPTProof b (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ)
        (φ.subst (substOne t₂) :: Δ) Θ target
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (PV1QFFormula b ctx)} {Θ₁ Θ₂ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) → (∀ t ∈ Θ₁, t ∈ Θ₂) →
      PV1DWPHPKPTProof b Γ₁ Δ₁ Θ₁ target → PV1DWPHPKPTProof b Γ₂ Δ₂ Θ₂ target
  | pind {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} (φ : PV1QFFormula b (ctx + 1)) (t : PV1Term b ctx) :
      PV1DWPHPKPTProof b Γ (φ.subst (substOne zeroTerm) :: Δ) Θ target →
      PV1DWPHPKPTProof b (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) (Θ.map (·.rename Fin.succ))
        (target.rename (liftRen2 Fin.succ)) →
      PV1DWPHPKPTProof b Γ (φ.subst (substOne t) :: Δ) Θ target
  | exR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} (t : PV1Term b ctx) :
      PV1DWPHPKPTProof b Γ Δ (t :: Θ) target →
      PV1DWPHPKPTProof b Γ Δ Θ target
  | allR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} (t : PV1Term b ctx) :
      PV1DWPHPKPTProof b (Γ.map (·.rename Fin.succ))
        (target.subst (substWitEigen t) :: Δ.map (·.rename Fin.succ))
        (Θ.map (·.rename Fin.succ))
        (target.rename (liftRen2 Fin.succ)) →
      PV1DWPHPKPTProof b Γ Δ (t :: Θ) target
  | dwphpElim {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)}
      (a : PV1Term b ctx) (F u : PV1Term b (ctx + 1)) :
      PV1DWPHPKPTProof b
        (inLargeDom (.var 0) (a.rename Fin.succ) ::
         .impl (inSmallDom u (a.rename Fin.succ))
           (.neg (.eq (F.subst (substZeroInPlace u)) (.var 0))) ::
         Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ))
        (Θ.map (·.rename Fin.succ))
        (target.rename (liftRen2 Fin.succ)) →
      PV1DWPHPKPTProof b Γ Δ Θ target

/-- Embed any `PV1KPTProof b Γ Δ Θ target` conservatively into `PV1DWPHPKPTProof b Γ Δ Θ target`. -/
theorem PV1DWPHPKPTProof.ofPV1KPT {b : Bool} {ctx : Nat}
    {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
    {target : PV1QFFormula b (ctx + 2)}
    (π : PV1KPTProof b Γ Δ Θ target) : PV1DWPHPKPTProof b Γ Δ Θ target := by
  induction π with
  | ax h1 h2 => exact .ax h1 h2
  | eqAx h => exact .eqAx h
  | botL h => exact .botL h
  | topR h => exact .topR h
  | negL _ ih => exact .negL ih
  | negR _ ih => exact .negR ih
  | conjL _ ih => exact .conjL ih
  | conjR _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL _ _ ih1 ih2 => exact .implL ih1 ih2
  | implR _ ih => exact .implR ih
  | cut A _ _ ih1 ih2 => exact .cut A ih1 ih2
  | eqRefl t => exact .eqRefl t
  | eqSubst t₁ t₂ φ => exact .eqSubst t₁ t₂ φ
  | weaken hΓ hΔ hΘ _ ih => exact .weaken hΓ hΔ hΘ ih
  | pind φ t _ _ ihB ihS => exact .pind φ t ihB ihS
  | exR t _ ih => exact .exR t ih
  | allR t _ ih => exact .allR t ih

private theorem evalTerm_condFormula_local (α : OracleFamily) {b : Bool} {ctx : Nat}
    (ρ : Fin ctx → Nat) (c : PV1QFFormula b ctx) (m₁ m₂ : PV1Term b ctx) :
    evalTerm α ρ (condTerm (.app c.toFunc PV1Term.var) m₁ m₂) =
      if evalQF α ρ c then evalTerm α ρ m₁ else evalTerm α ρ m₂ := by
  have henv : (fun j : Fin ctx => evalTerm α ρ (PV1Term.var (b := b) j)) = ρ := rfl
  simp only [condTerm, evalTerm, evalPV1, vec3, Fin.val_zero, Fin.val_one, Fin.val_two,
    ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, henv, evalPV1_qfToFunc]
  cases evalQF α ρ c <;> rfl

private theorem runAdaptive_isSome_pad (α : OracleFamily) {b : Bool} :
    ∀ {ctx k : Nat} (d : Nat) (S : PV1StudentStrategy b ctx k) (ρ : Fin ctx → Nat)
      (target : PV1QFFormula b (ctx + 2)) (T : List Nat → Nat → Nat) (hist : List Nat),
      (S.runAdaptive α ρ target T hist).isSome = true →
      ((S.pad d).runAdaptive α ρ target T hist).isSome = true
  | _, 0, _, .nil, _, _, _, _, h => by cases h
  | _, _ + 1, d, .cons move next, ρ, target, T, hist, h => by
      simp only [PV1StudentStrategy.pad, PV1StudentStrategy.runAdaptive] at h ⊢
      cases hq : evalQF α (consEnv (T hist (evalTerm α ρ move))
          (consEnv (evalTerm α ρ move) ρ)) target with
      | true => simp only [hq, ↓reduceIte]; rfl
      | false =>
          simp only [hq, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hr : next.runAdaptive α (consEnv (T hist (evalTerm α ρ move)) ρ)
              (target.rename (liftRen2 Fin.succ)) T
              (hist ++ [evalTerm α ρ move, T hist (evalTerm α ρ move)]) with
          | none => rw [hr] at h; cases h
          | some _ =>
              have hpad := runAdaptive_isSome_pad α d next _ _ T _ (by rw [hr]; rfl)
              cases hpr : (next.pad d).runAdaptive α (consEnv (T hist (evalTerm α ρ move)) ρ)
                  (target.rename (liftRen2 Fin.succ)) T
                  (hist ++ [evalTerm α ρ move, T hist (evalTerm α ρ move)]) with
              | none => rw [hpr] at hpad; cases hpad
              | some _ => rfl

private theorem runAdaptive_isSome_ite (α : OracleFamily) {b : Bool} :
    ∀ {ctx k : Nat} (c : PV1QFFormula b ctx) (S₁ S₂ : PV1StudentStrategy b ctx k)
      (ρ : Fin ctx → Nat) (target : PV1QFFormula b (ctx + 2))
      (T : List Nat → Nat → Nat) (hist : List Nat),
      (evalQF α ρ c = true → (S₁.runAdaptive α ρ target T hist).isSome = true) →
      (evalQF α ρ c = false → (S₂.runAdaptive α ρ target T hist).isSome = true) →
      ((PV1StudentStrategy.ite c S₁ S₂).runAdaptive α ρ target T hist).isSome = true
  | _, 0, c, .nil, .nil, ρ, _, _, _, h1, h2 => by
      cases hc : evalQF α ρ c
      · exact h2 hc
      · exact h1 hc
  | _, _ + 1, c, .cons m₁ n₁, .cons m₂ n₂, ρ, target, T, hist, h1, h2 => by
      cases hc : evalQF α ρ c with
      | true =>
          have hs1 := h1 hc
          simp only [PV1StudentStrategy.ite, PV1StudentStrategy.runAdaptive,
            evalTerm_condFormula_local, hc, ↓reduceIte] at hs1 ⊢
          cases hq1 : evalQF α (consEnv (T hist (evalTerm α ρ m₁))
              (consEnv (evalTerm α ρ m₁) ρ)) target with
          | true => simp only [hq1, ↓reduceIte]; rfl
          | false =>
              simp only [hq1, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
              cases hr1 : n₁.runAdaptive α (consEnv (T hist (evalTerm α ρ m₁)) ρ)
                  (target.rename (liftRen2 Fin.succ)) T
                  (hist ++ [evalTerm α ρ m₁, T hist (evalTerm α ρ m₁)]) with
              | none => rw [hr1] at hs1; cases hs1
              | some _ =>
                  have hrec := runAdaptive_isSome_ite α (c.rename Fin.succ) n₁ n₂
                    (consEnv (T hist (evalTerm α ρ m₁)) ρ) (target.rename (liftRen2 Fin.succ)) T
                    (hist ++ [evalTerm α ρ m₁, T hist (evalTerm α ρ m₁)])
                    (fun _ => by rw [hr1]; rfl)
                    (fun hf => by rw [evalQF_weaken, hc] at hf; cases hf)
                  cases hri : (PV1StudentStrategy.ite (c.rename Fin.succ) n₁ n₂).runAdaptive α
                      (consEnv (T hist (evalTerm α ρ m₁)) ρ) (target.rename (liftRen2 Fin.succ)) T
                      (hist ++ [evalTerm α ρ m₁, T hist (evalTerm α ρ m₁)]) with
                  | none => rw [hri] at hrec; cases hrec
                  | some _ => rfl
      | false =>
          have hs2 := h2 hc
          simp only [PV1StudentStrategy.ite, PV1StudentStrategy.runAdaptive,
            evalTerm_condFormula_local, hc, Bool.false_eq_true, ↓reduceIte] at hs2 ⊢
          cases hq2 : evalQF α (consEnv (T hist (evalTerm α ρ m₂))
              (consEnv (evalTerm α ρ m₂) ρ)) target with
          | true => simp only [hq2, ↓reduceIte]; rfl
          | false =>
              simp only [hq2, Bool.false_eq_true, ↓reduceIte] at hs2 ⊢
              cases hr2 : n₂.runAdaptive α (consEnv (T hist (evalTerm α ρ m₂)) ρ)
                  (target.rename (liftRen2 Fin.succ)) T
                  (hist ++ [evalTerm α ρ m₂, T hist (evalTerm α ρ m₂)]) with
              | none => rw [hr2] at hs2; cases hs2
              | some _ =>
                  have hrec := runAdaptive_isSome_ite α (c.rename Fin.succ) n₁ n₂
                    (consEnv (T hist (evalTerm α ρ m₂)) ρ) (target.rename (liftRen2 Fin.succ)) T
                    (hist ++ [evalTerm α ρ m₂, T hist (evalTerm α ρ m₂)])
                    (fun ht => by rw [evalQF_weaken, hc] at ht; cases ht)
                    (fun _ => by rw [hr2]; rfl)
                  cases hri : (PV1StudentStrategy.ite (c.rename Fin.succ) n₁ n₂).runAdaptive α
                      (consEnv (T hist (evalTerm α ρ m₂)) ρ) (target.rename (liftRen2 Fin.succ)) T
                      (hist ++ [evalTerm α ρ m₂, T hist (evalTerm α ρ m₂)]) with
                  | none => rw [hri] at hrec; cases hrec
                  | some _ => rfl

private theorem runAdaptive_isSome_cast {b : Bool} {ctx k₁ k₂ : Nat} (heq : k₁ = k₂)
    (α : OracleFamily) (S : PV1StudentStrategy b ctx k₁) (ρ : Fin ctx → Nat)
    (target : PV1QFFormula b (ctx + 2)) (T : List Nat → Nat → Nat) (hist : List Nat)
    (h : (S.runAdaptive α ρ target T hist).isSome = true) :
    ((heq ▸ S).runAdaptive α ρ target T hist).isSome = true := by
  subst heq; exact h

private theorem runAdaptive_isSome_branch (α : OracleFamily) {b : Bool} {ctx k₁ k₂ : Nat}
    (c : PV1QFFormula b ctx) (S₁ : PV1StudentStrategy b ctx k₁) (S₂ : PV1StudentStrategy b ctx k₂)
    (ρ : Fin ctx → Nat) (target : PV1QFFormula b (ctx + 2))
    (T : List Nat → Nat → Nat) (hist : List Nat)
    (h1 : evalQF α ρ c = true → (S₁.runAdaptive α ρ target T hist).isSome = true)
    (h2 : evalQF α ρ c = false → (S₂.runAdaptive α ρ target T hist).isSome = true) :
    ((PV1StudentStrategy.branch c S₁ S₂).runAdaptive α ρ target T hist).isSome = true := by
  refine runAdaptive_isSome_ite α c _ _ ρ target T hist ?_ ?_
  · intro hc
    exact runAdaptive_isSome_cast (Nat.sub_add_cancel (Nat.le_max_left k₁ k₂)) α _ ρ target T hist
      (runAdaptive_isSome_pad α _ S₁ ρ target T hist (h1 hc))
  · intro hc
    exact runAdaptive_isSome_cast (Nat.sub_add_cancel (Nat.le_max_right k₁ k₂)) α _ ρ target T hist
      (runAdaptive_isSome_pad α _ S₂ ρ target T hist (h2 hc))

private theorem runAdaptive_subst_eq (α : OracleFamily) {b : Bool} :
    ∀ {ctx₁ ctx₂ k : Nat} (σ : Fin ctx₁ → PV1Term b ctx₂) (S : PV1StudentStrategy b ctx₁ k)
      (ρ : Fin ctx₂ → Nat) (target₁ : PV1QFFormula b (ctx₁ + 2))
      (target₂ : PV1QFFormula b (ctx₂ + 2)) (T : List Nat → Nat → Nat) (hist : List Nat),
      (∀ z y, evalQF α (consEnv z (consEnv y (fun i => evalTerm α ρ (σ i)))) target₁ =
        evalQF α (consEnv z (consEnv y ρ)) target₂) →
      (S.subst σ).runAdaptive α ρ target₂ T hist =
        S.runAdaptive α (fun i => evalTerm α ρ (σ i)) target₁ T hist
  | _, _, 0, _, .nil, _, _, _, _, _, _ => rfl
  | _, _, _ + 1, σ, .cons move next, ρ, target₁, target₂, T, hist, hEq => by
      simp only [PV1StudentStrategy.subst, PV1StudentStrategy.runAdaptive, evalTerm_subst,
        ← hEq (T hist (evalTerm α (fun i => evalTerm α ρ (σ i)) move))
          (evalTerm α (fun i => evalTerm α ρ (σ i)) move)]
      cases hq : evalQF α
          (consEnv (T hist (evalTerm α (fun i => evalTerm α ρ (σ i)) move))
            (consEnv (evalTerm α (fun i => evalTerm α ρ (σ i)) move)
              (fun i => evalTerm α ρ (σ i)))) target₁ with
      | true => simp only [hq, ↓reduceIte]
      | false =>
          simp only [hq, Bool.false_eq_true, ↓reduceIte]
          have hlift : (fun i => evalTerm α
              (consEnv (T hist (evalTerm α (fun i => evalTerm α ρ (σ i)) move)) ρ)
              (liftSubst σ i)) =
              consEnv (T hist (evalTerm α (fun i => evalTerm α ρ (σ i)) move))
                (fun i => evalTerm α ρ (σ i)) := by
            funext i; cases i using Fin.cases with
            | zero => rfl
            | succ j => exact evalTerm_weaken α _ ρ (σ j)
          have hrec := runAdaptive_subst_eq α (liftSubst σ) next
            (consEnv (T hist (evalTerm α (fun i => evalTerm α ρ (σ i)) move)) ρ)
            (target₁.rename (liftRen2 Fin.succ)) (target₂.rename (liftRen2 Fin.succ))
            T (hist ++ [evalTerm α (fun i => evalTerm α ρ (σ i)) move,
              T hist (evalTerm α (fun i => evalTerm α ρ (σ i)) move)])
            (fun z y => by rw [hlift, evalQF_weakenTarget2, evalQF_weakenTarget2, hEq])
          rw [hrec, hlift]

private def swap01Subst {b : Bool} {ctx : Nat} :
    Fin ((ctx + 1) + 1) → PV1Term b ((ctx + 1) + 1) :=
  Fin.cases (.var 1) (Fin.cases (.var 0) (fun i => .var i.succ.succ))

/-- **Theorem 3C (`apc1_dwphp_kpt_student_witnessing`, Pich 2015 / Krajíček–Oliveira 2017 /
Pich–Santhanam 2019):**
every `PV1DWPHPKPTProof b Γ Δ Θ target` constructively extracts:
- a constant `dWPHP` depth `D : Nat`,
- a constant round bound `k : Nat`,
- a polynomial coin-budget `B : PolyBound`, and
- a randomized `k`-round `PV₁` Student strategy `S : PV1StudentStrategy b (ctx + 1) k`
  (`var 0 = coins`, `var i.succ = ρ i`),
such that against every `tBits`-bounded adaptive Teacher `T : List Nat → Nat → Nat`
(`∀ h y, bitLen (T h y) ≤ tBits`) and every coin length `N_bits ≥ B.eval (max (maxBitLen ρ) tBits)`,
at least a `2 ^ (-D)` fraction of `N_bits`-bit seeds make `S.runAdaptive` halt with a winning
proposal `some (i, y)`. -/
theorem apc1_dwphp_kpt_student_witnessing {b : Bool} {ctx : Nat}
    {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
    {target : PV1QFFormula b (ctx + 2)}
    (π : PV1DWPHPKPTProof b Γ Δ Θ target) :
    ∃ (D k : Nat) (B : PolyBound) (S : PV1StudentStrategy b (ctx + 1) k),
      ∀ (α : OracleFamily) (ρ : Fin ctx → Nat),
        (∀ γ ∈ Γ, evalQF α ρ γ = true) →
        (∀ δ ∈ Δ, evalQF α ρ δ = false) →
        ∀ (tBits : Nat) (T : List Nat → Nat → Nat) (hist : List Nat),
          (∀ h y, bitLen (T h y) ≤ tBits) →
          ∀ N_bits : Nat, B.eval (Nat.max (maxBitLen ρ) tBits) ≤ N_bits →
            2 ^ N_bits ≤ 2 ^ D *
              ((List.range (2 ^ N_bits)).filter (fun coins =>
                (S.runAdaptive α (consEnv coins ρ) (target.rename (liftRen2 Fin.succ))
                  T hist).isSome)).length := by
  induction π with
  | ax h1 h2 =>
      exact ⟨0, 0, .const 0, .nil, fun α ρ hΓ hΔ _ _ _ _ _ _ => by
        have h := (hΓ _ h1).symm.trans (hΔ _ h2); cases h⟩
  | eqAx hax =>
      exact ⟨0, 0, .const 0, .nil, fun α ρ _ hΔ _ _ _ _ _ _ => by
        have h := (pv1EqAx_sound α ρ hax).symm.trans (hΔ _ List.mem_cons_self); cases h⟩
  | botL h =>
      exact ⟨0, 0, .const 0, .nil, fun α ρ hΓ _ _ _ _ _ _ _ => by have h' := hΓ _ h; cases h'⟩
  | topR h =>
      exact ⟨0, 0, .const 0, .nil, fun α ρ _ hΔ _ _ _ _ _ _ => by have h' := hΔ _ h; cases h'⟩
  | negL _ ih =>
      rcases ih with ⟨D, k, B, S, hS⟩
      exact ⟨D, k, B, S, fun α ρ hΓ hΔ tB T hist hT N hN =>
        hS α ρ (tail_all_dwp hΓ)
          (forall_cons_dwp (by
            have hn := hΓ _ List.mem_cons_self; simp only [evalQF, Bool.not_eq_true'] at hn; exact hn)
            hΔ) tB T hist hT N hN⟩
  | negR _ ih =>
      rcases ih with ⟨D, k, B, S, hS⟩
      exact ⟨D, k, B, S, fun α ρ hΓ hΔ tB T hist hT N hN =>
        hS α ρ (forall_cons_dwp (by
            have hn := hΔ _ List.mem_cons_self; simp only [evalQF, Bool.not_eq_false'] at hn; exact hn)
            hΓ) (tail_all_dwp hΔ) tB T hist hT N hN⟩
  | conjL _ ih =>
      rcases ih with ⟨D, k, B, S, hS⟩
      exact ⟨D, k, B, S, fun α ρ hΓ hΔ tB T hist hT N hN =>
        let hc := (Bool.and_eq_true _ _).mp (hΓ _ List.mem_cons_self)
        hS α ρ (forall_cons_dwp hc.1 (forall_cons_dwp hc.2 (tail_all_dwp hΓ))) hΔ tB T hist hT N hN⟩
  | @conjR _ _ _ _ tgt φ ψ _ _ ih1 ih2 =>
      rcases ih1 with ⟨D₁, k₁, B₁, S₁, hS₁⟩; rcases ih2 with ⟨D₂, k₂, B₂, S₂, hS₂⟩
      let φC := φ.rename Fin.succ
      refine ⟨Nat.max D₁ D₂, Nat.max k₂ k₁, B₁.max B₂, PV1StudentStrategy.branch φC S₂ S₁,
        fun α ρ hΓ hΔ tB T hist hT N hN => ?_⟩
      cases hφ : evalQF α ρ φ with
      | false =>
          refine filter_mono_pow_bound (Nat.le_max_left D₁ D₂) (fun coins hc => ?_)
            (hS₁ α ρ hΓ (forall_cons_dwp hφ (tail_all_dwp hΔ)) tB T hist hT N
              (Nat.le_trans (PolyBound.le_eval_max_left B₁ B₂ _) hN))
          exact runAdaptive_isSome_branch α φC S₂ S₁ (consEnv coins ρ) _ T hist
            (fun ht => by rw [evalQF_weaken, hφ] at ht; cases ht) (fun _ => hc)
      | true =>
          have hψ : evalQF α ρ ψ = false := by
            have h := hΔ _ List.mem_cons_self; simp only [evalQF, hφ, Bool.true_and] at h; exact h
          refine filter_mono_pow_bound (Nat.le_max_right D₁ D₂) (fun coins hc => ?_)
            (hS₂ α ρ hΓ (forall_cons_dwp hψ (tail_all_dwp hΔ)) tB T hist hT N
              (Nat.le_trans (PolyBound.le_eval_max_right B₁ B₂ _) hN))
          exact runAdaptive_isSome_branch α φC S₂ S₁ (consEnv coins ρ) _ T hist
            (fun _ => hc) (fun hf => by rw [evalQF_weaken, hφ] at hf; cases hf)
  | @disjL _ _ _ _ tgt φ ψ _ _ ih1 ih2 =>
      rcases ih1 with ⟨D₁, k₁, B₁, S₁, hS₁⟩; rcases ih2 with ⟨D₂, k₂, B₂, S₂, hS₂⟩
      let φC := φ.rename Fin.succ
      refine ⟨Nat.max D₁ D₂, Nat.max k₁ k₂, B₁.max B₂, PV1StudentStrategy.branch φC S₁ S₂,
        fun α ρ hΓ hΔ tB T hist hT N hN => ?_⟩
      cases hφ : evalQF α ρ φ with
      | true =>
          refine filter_mono_pow_bound (Nat.le_max_left D₁ D₂) (fun coins hc => ?_)
            (hS₁ α ρ (forall_cons_dwp hφ (tail_all_dwp hΓ)) hΔ tB T hist hT N
              (Nat.le_trans (PolyBound.le_eval_max_left B₁ B₂ _) hN))
          exact runAdaptive_isSome_branch α φC S₁ S₂ (consEnv coins ρ) _ T hist
            (fun _ => hc) (fun hf => by rw [evalQF_weaken, hφ] at hf; cases hf)
      | false =>
          have hψ : evalQF α ρ ψ = true := by
            have h := hΓ _ List.mem_cons_self; simp only [evalQF, hφ, Bool.false_or] at h; exact h
          refine filter_mono_pow_bound (Nat.le_max_right D₁ D₂) (fun coins hc => ?_)
            (hS₂ α ρ (forall_cons_dwp hψ (tail_all_dwp hΓ)) hΔ tB T hist hT N
              (Nat.le_trans (PolyBound.le_eval_max_right B₁ B₂ _) hN))
          exact runAdaptive_isSome_branch α φC S₁ S₂ (consEnv coins ρ) _ T hist
            (fun ht => by rw [evalQF_weaken, hφ] at ht; cases ht) (fun _ => hc)
  | disjR _ ih =>
      rcases ih with ⟨D, k, B, S, hS⟩
      exact ⟨D, k, B, S, fun α ρ hΓ hΔ tB T hist hT N hN =>
        let hd := Bool.or_eq_false_iff.mp (hΔ _ List.mem_cons_self)
        hS α ρ hΓ (forall_cons_dwp hd.1 (forall_cons_dwp hd.2 (tail_all_dwp hΔ))) tB T hist hT N hN⟩
  | @implL _ _ _ _ tgt φ ψ _ _ ih1 ih2 =>
      rcases ih1 with ⟨D₁, k₁, B₁, S₁, hS₁⟩; rcases ih2 with ⟨D₂, k₂, B₂, S₂, hS₂⟩
      let φC := φ.rename Fin.succ
      refine ⟨Nat.max D₁ D₂, Nat.max k₂ k₁, B₁.max B₂, PV1StudentStrategy.branch φC S₂ S₁,
        fun α ρ hΓ hΔ tB T hist hT N hN => ?_⟩
      cases hφ : evalQF α ρ φ with
      | true =>
          have hψ : evalQF α ρ ψ = true := by
            have h := hΓ _ List.mem_cons_self
            simp only [evalQF, hφ, Bool.not_true, Bool.false_or] at h; exact h
          refine filter_mono_pow_bound (Nat.le_max_right D₁ D₂) (fun coins hc => ?_)
            (hS₂ α ρ (forall_cons_dwp hψ (tail_all_dwp hΓ)) hΔ tB T hist hT N
              (Nat.le_trans (PolyBound.le_eval_max_right B₁ B₂ _) hN))
          exact runAdaptive_isSome_branch α φC S₂ S₁ (consEnv coins ρ) _ T hist
            (fun _ => hc) (fun hf => by rw [evalQF_weaken, hφ] at hf; cases hf)
      | false =>
          refine filter_mono_pow_bound (Nat.le_max_left D₁ D₂) (fun coins hc => ?_)
            (hS₁ α ρ (tail_all_dwp hΓ) (forall_cons_dwp hφ hΔ) tB T hist hT N
              (Nat.le_trans (PolyBound.le_eval_max_left B₁ B₂ _) hN))
          exact runAdaptive_isSome_branch α φC S₂ S₁ (consEnv coins ρ) _ T hist
            (fun ht => by rw [evalQF_weaken, hφ] at ht; cases ht) (fun _ => hc)
  | implR _ ih =>
      rcases ih with ⟨D, k, B, S, hS⟩
      refine ⟨D, k, B, S, fun α ρ hΓ hΔ tB T hist hT N hN => ?_⟩
      have hi := hΔ _ List.mem_cons_self
      simp only [evalQF, Bool.or_eq_false_iff, Bool.not_eq_false'] at hi
      exact hS α ρ (forall_cons_dwp hi.1 hΓ) (forall_cons_dwp hi.2 (tail_all_dwp hΔ))
        tB T hist hT N hN
  | @cut _ _ _ _ tgt A _ _ ih1 ih2 =>
      rcases ih1 with ⟨D₁, k₁, B₁, S₁, hS₁⟩; rcases ih2 with ⟨D₂, k₂, B₂, S₂, hS₂⟩
      let AC := A.rename Fin.succ
      refine ⟨Nat.max D₁ D₂, Nat.max k₂ k₁, B₁.max B₂, PV1StudentStrategy.branch AC S₂ S₁,
        fun α ρ hΓ hΔ tB T hist hT N hN => ?_⟩
      cases hA : evalQF α ρ A with
      | true =>
          refine filter_mono_pow_bound (Nat.le_max_right D₁ D₂) (fun coins hc => ?_)
            (hS₂ α ρ (forall_cons_dwp hA hΓ) hΔ tB T hist hT N
              (Nat.le_trans (PolyBound.le_eval_max_right B₁ B₂ _) hN))
          exact runAdaptive_isSome_branch α AC S₂ S₁ (consEnv coins ρ) _ T hist
            (fun _ => hc) (fun hf => by rw [evalQF_weaken, hA] at hf; cases hf)
      | false =>
          refine filter_mono_pow_bound (Nat.le_max_left D₁ D₂) (fun coins hc => ?_)
            (hS₁ α ρ hΓ (forall_cons_dwp hA hΔ) tB T hist hT N
              (Nat.le_trans (PolyBound.le_eval_max_left B₁ B₂ _) hN))
          exact runAdaptive_isSome_branch α AC S₂ S₁ (consEnv coins ρ) _ T hist
            (fun ht => by rw [evalQF_weaken, hA] at ht; cases ht) (fun _ => hc)
  | eqRefl _ =>
      exact ⟨0, 0, .const 0, .nil, fun α ρ _ hΔ _ _ _ _ _ _ => by
        have hf := hΔ _ List.mem_cons_self; simp only [evalQF, decide_true] at hf; cases hf⟩
  | eqSubst t₁ t₂ φ =>
      exact ⟨0, 0, .const 0, .nil, fun α ρ hΓ hΔ _ _ _ _ _ _ => by
        have heq := decide_eq_true_eq.mp (hΓ _ List.mem_cons_self)
        have h1 := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have h2 := hΔ _ List.mem_cons_self
        rw [evalQF_substOne, heq] at h1; rw [evalQF_substOne, h1] at h2; cases h2⟩
  | weaken hΓ hΔ _ _ ih =>
      rcases ih with ⟨D, k, B, S, hS⟩
      exact ⟨D, k, B, S, fun α ρ h1 h2 tB T hist hT N hN =>
        hS α ρ (fun γ h => h1 γ (hΓ γ h)) (fun δ h => h2 δ (hΔ δ h)) tB T hist hT N hN⟩
  | @pind _ _ _ _ tgt φ t _ _ ihBase ihStep =>
      rcases ihBase with ⟨D₀, k₀, B₀, S₀, hS₀⟩; rcases ihStep with ⟨D₁, k₁, B₁, S₁, hS₁⟩
      let aStar := pindFailPointTerm φ t
      let envP := PolyBound.id.max (lenPoly aStar.toFunc)
      let B := B₀.max (B₁.comp envP)
      let c0 := (φ.subst (substOne zeroTerm)).rename Fin.succ
      let S₁Inst := S₁.subst (liftSubst (substOne aStar))
      refine ⟨Nat.max D₀ D₁, Nat.max k₁ k₀, B, PV1StudentStrategy.branch c0 S₁Inst S₀,
        fun α ρ hΓ hΔ tB T hist hT N hN => ?_⟩
      cases h0 : evalQF α (consEnv 0 ρ) φ with
      | false =>
          have hc0 : evalQF α ρ (φ.subst (substOne zeroTerm)) = false := by
            rw [evalQF_substOne, evalTerm_zeroTerm]; exact h0
          refine filter_mono_pow_bound (Nat.le_max_left D₀ D₁) (fun coins hc => ?_)
            (hS₀ α ρ hΓ (forall_cons_dwp hc0 (tail_all_dwp hΔ)) tB T hist hT N
              (Nat.le_trans (PolyBound.le_eval_max_left B₀ _ _) hN))
          exact runAdaptive_isSome_branch α c0 S₁Inst S₀ (consEnv coins ρ) _ T hist
            (fun ht => by rw [evalQF_weaken, hc0] at ht; cases ht) (fun _ => hc)
      | true =>
          have hc0 : evalQF α ρ (φ.subst (substOne zeroTerm)) = true := by
            rw [evalQF_substOne, evalTerm_zeroTerm]; exact h0
          have ht : evalQF α (consEnv (evalTerm α ρ t) ρ) φ = false := by
            simpa only [evalQF_substOne] using hΔ _ List.mem_cons_self
          obtain ⟨hdiv, hfail⟩ := evalQF_pindFailPointTerm α ρ φ t h0 ht
          set xStar := evalTerm α ρ aStar
          have hxBit : Nat.max (maxBitLen (consEnv xStar ρ)) tB ≤
              envP.eval (Nat.max (maxBitLen ρ) tB) := by
            let M := Nat.max (maxBitLen ρ) tB
            have hM1 : maxBitLen ρ ≤ M := Nat.le_max_left _ _
            have hM2 : tB ≤ M := Nat.le_max_right _ _
            have h1 : bitLen xStar ≤ envP.eval M := by
              have hb : bitLen xStar ≤ (lenPoly aStar.toFunc).eval (maxBitLen ρ) := by
                dsimp only [xStar]; rw [← evalPV1_termToFunc]
                exact pv1_rel_poly_bitLen α aStar.toFunc ρ
              exact Nat.le_trans hb (Nat.le_trans ((lenPoly aStar.toFunc).eval_mono hM1)
                (PolyBound.le_eval_max_right _ _ M))
            have h2 : M ≤ envP.eval M :=
              Nat.le_trans (by simp only [PolyBound.eval_id]; exact Nat.le_succ M)
                (PolyBound.le_eval_max_left _ _ M)
            rw [maxBitLen_consEnv]
            exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h1, Nat.le_trans hM1 h2⟩, Nat.le_trans hM2 h2⟩
          have hN₁ : B₁.eval (Nat.max (maxBitLen (consEnv xStar ρ)) tB) ≤ N :=
            Nat.le_trans (B₁.eval_mono hxBit)
              (Nat.le_trans (PolyBound.le_eval_comp B₁ envP _)
                (Nat.le_trans (PolyBound.le_eval_max_right B₀ _ _) hN))
          have hstep := hS₁ α (consEnv xStar ρ)
            (forall_cons_dwp (by rw [evalQF_substZeroInPlace, evalTerm_halfTerm]; exact hdiv)
              (fun _ h => let ⟨γ₀, hγ₀, he⟩ := List.mem_map.mp h
                he ▸ by rw [evalQF_weaken]; exact hΓ γ₀ hγ₀))
            (forall_cons_dwp hfail
              (fun _ h => let ⟨δ₀, hδ₀, he⟩ := List.mem_map.mp h
                he ▸ by rw [evalQF_weaken]; exact hΔ δ₀ (List.mem_cons_of_mem _ hδ₀)))
            tB T hist hT N hN₁
          refine filter_mono_pow_bound (Nat.le_max_right D₀ D₁) (fun coins hc => ?_) hstep
          refine runAdaptive_isSome_branch α c0 S₁Inst S₀ (consEnv coins ρ) _ T hist
            (fun _ => ?_) (fun hf => by rw [evalQF_weaken, hc0] at hf; cases hf)
          have henv : (fun i => evalTerm α (consEnv coins ρ) (liftSubst (substOne aStar) i)) =
              consEnv coins (consEnv xStar ρ) := by
            funext i; cases i using Fin.cases with
            | zero => rfl
            | succ j' =>
                cases j' using Fin.cases with
                | zero => exact evalTerm_weaken α coins ρ aStar
                | succ _ => rfl
          have hsubEq := runAdaptive_subst_eq α (liftSubst (substOne aStar)) S₁
            (consEnv coins ρ) ((tgt.rename (liftRen2 Fin.succ)).rename (liftRen2 Fin.succ))
            (tgt.rename (liftRen2 Fin.succ)) T hist
            (fun z y => by
              rw [henv, evalQF_weakenTarget2, evalQF_weakenTarget2, evalQF_weakenTarget2])
          rw [hsubEq, henv]; exact hc
  | exR _ _ ih => exact ih
  | @allR _ _ _ _ tgt t _ ih =>
      rcases ih with ⟨D, k, B, S, hS⟩
      refine ⟨D, k + 1, B, .cons (t.rename Fin.succ) (S.subst swap01Subst),
        fun α ρ hΓ hΔ tB T hist hT N hN => ?_⟩
      let y₀ := evalTerm α ρ t
      let z₀ := T hist y₀
      cases h0 : evalQF α (consEnv z₀ (consEnv y₀ ρ)) tgt with
      | true =>
          refine all_range_good fun coins => ?_
          have hm : evalTerm α (consEnv coins ρ) (t.rename Fin.succ) = y₀ :=
            evalTerm_weaken α coins ρ t
          simp only [PV1StudentStrategy.runAdaptive, hm, z₀, evalQF_weakenTarget2, h0, ↓reduceIte]
          rfl
      | false =>
          have hmax_le : Nat.max (maxBitLen (consEnv z₀ ρ)) tB ≤ Nat.max (maxBitLen ρ) tB := by
            rw [maxBitLen_consEnv]
            exact Nat.max_le.mpr ⟨Nat.max_le.mpr
              ⟨Nat.le_trans (hT hist y₀) (Nat.le_max_right _ _), Nat.le_max_left _ _⟩,
              Nat.le_max_right _ _⟩
          have hN' : B.eval (Nat.max (maxBitLen (consEnv z₀ ρ)) tB) ≤ N :=
            Nat.le_trans (B.eval_mono hmax_le) hN
          have hstep := hS α (consEnv z₀ ρ)
            (fun _ h => let ⟨γ₀, hγ₀, he⟩ := List.mem_map.mp h
              he ▸ by rw [evalQF_weaken]; exact hΓ γ₀ hγ₀)
            (forall_cons_dwp (by rw [evalQF_substWitEigen]; exact h0)
              (fun _ h => let ⟨δ₀, hδ₀, he⟩ := List.mem_map.mp h
                he ▸ by rw [evalQF_weaken]; exact hΔ δ₀ hδ₀))
            tB T (hist ++ [y₀, z₀]) hT N hN'
          refine filter_mono_pow_bound (Nat.le_refl D) (fun coins hc => ?_) hstep
          have hm : evalTerm α (consEnv coins ρ) (t.rename Fin.succ) = y₀ :=
            evalTerm_weaken α coins ρ t
          have hsw : (fun i => evalTerm α (consEnv z₀ (consEnv coins ρ)) (swap01Subst (b := b) i)) =
              consEnv coins (consEnv z₀ ρ) := by
            funext i; cases i using Fin.cases with
            | zero => rfl
            | succ j => cases j using Fin.cases <;> rfl
          have hsubEq := runAdaptive_subst_eq α swap01Subst S (consEnv z₀ (consEnv coins ρ))
            ((tgt.rename (liftRen2 Fin.succ)).rename (liftRen2 Fin.succ))
            ((tgt.rename (liftRen2 Fin.succ)).rename (liftRen2 Fin.succ))
            T (hist ++ [y₀, z₀])
            (fun z y => by
              rw [hsw, evalQF_weakenTarget2, evalQF_weakenTarget2,
                evalQF_weakenTarget2, evalQF_weakenTarget2])
          simp only [PV1StudentStrategy.runAdaptive, hm, z₀, evalQF_weakenTarget2, h0,
            Bool.false_eq_true, ↓reduceIte, hsubEq, hsw]
          cases hr : S.runAdaptive α (consEnv coins (consEnv z₀ ρ))
              ((tgt.rename (liftRen2 Fin.succ)).rename (liftRen2 Fin.succ))
              T (hist ++ [y₀, z₀]) with
          | none => rw [hr] at hc; cases hc
          | some _ => rfl
  | @dwphpElim _ _ _ _ tgt a F u _ ih =>
      rcases ih with ⟨D₁, k, B₁, S₁, hS₁⟩
      let aLenP := (lenPoly a.toFunc).add (.const 1)
      let envP := PolyBound.id.max aLenP
      let B := aLenP.add (B₁.comp envP)
      let S := S₁.subst (coinSplitSubst a)
      refine ⟨D₁ + 1, k, B, S, fun α ρ hΓ hΔ tB T hist hT N hN => ?_⟩
      let M := Nat.max (maxBitLen ρ) tB
      have hM1 : maxBitLen ρ ≤ M := Nat.le_max_left _ _
      have hM2 : tB ≤ M := Nat.le_max_right _ _
      let av := evalTerm α ρ a
      let n := bitLen av
      let kw := n + 1
      have hkw_le_P : kw ≤ aLenP.eval M := by
        have haB : n ≤ (lenPoly a.toFunc).eval M := by
          have hb : n ≤ (lenPoly a.toFunc).eval (maxBitLen ρ) := by
            dsimp only [n, av]; rw [← evalPV1_termToFunc]; exact pv1_rel_poly_bitLen α a.toFunc ρ
          exact Nat.le_trans hb ((lenPoly a.toFunc).eval_mono hM1)
        exact Nat.le_trans (Nat.add_le_add haB ((PolyBound.const 1).eval_pos M))
          (PolyBound.le_eval_add _ _ M)
      have hsumB : aLenP.eval M + (B₁.comp envP).eval M ≤ N :=
        Nat.le_trans (PolyBound.le_eval_add aLenP (B₁.comp envP) M) hN
      have hkw_le_N : kw ≤ N := by omega
      let M_bits := N - kw
      have hN_eq : N = kw + M_bits := by omega
      let Ffn : Nat → Nat := fun x => evalTerm α (consEnv x ρ) F
      let ufn : Nat → Nat := fun y => evalTerm α (consEnv y ρ) u
      have hgoodY : 2 ^ kw ≤ 2 * ((List.range (2 ^ kw)).filter (isRWPHPWit n Ffn ufn)).length := by
        have hg := rwphp_good_count_ge_half n Ffn ufn
        dsimp only [kw]
        have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      rw [hN_eq]
      refine coin_split_count_bound (isRWPHPWit n Ffn ufn)
        (fun y rest => (S₁.runAdaptive α (consEnv rest (consEnv y ρ))
          ((tgt.rename (liftRen2 Fin.succ)).rename (liftRen2 Fin.succ)) T hist).isSome)
        (fun coins => (S.runAdaptive α (consEnv coins ρ) (tgt.rename (liftRen2 Fin.succ))
          T hist).isSome)
        hgoodY (fun y hylt hyok => ?_) (fun y rest hylt _ _ hpok => ?_)
      · obtain ⟨hyDom, hyImp⟩ := of_decide_eq_true hyok
        have hyBit : Nat.max (maxBitLen (consEnv y ρ)) tB ≤ envP.eval M := by
          rw [maxBitLen_consEnv]
          have hyb : bitLen y ≤ aLenP.eval M :=
            Nat.le_trans (bitLen_le_iff_lt_two_pow.mpr hylt) hkw_le_P
          have hMe : M ≤ envP.eval M :=
            Nat.le_trans (by simp only [PolyBound.eval_id]; exact Nat.le_succ M)
              (PolyBound.le_eval_max_left _ _ M)
          exact Nat.max_le.mpr ⟨Nat.max_le.mpr
            ⟨Nat.le_trans hyb (PolyBound.le_eval_max_right _ _ M), Nat.le_trans hM1 hMe⟩,
            Nat.le_trans hM2 hMe⟩
        have hMb : B₁.eval (Nat.max (maxBitLen (consEnv y ρ)) tB) ≤ M_bits := by
          have hc := Nat.le_trans (B₁.eval_mono hyBit) (PolyBound.le_eval_comp B₁ envP M)
          omega
        have hLarge : evalQF α (consEnv y ρ) (inLargeDom (.var 0) (a.rename Fin.succ)) = true :=
          (evalQF_inLargeDom_iff α (consEnv y ρ) (.var 0) (a.rename Fin.succ)).mpr
            (by simpa only [evalTerm, consEnv_zero, evalTerm_weaken] using hyDom)
        have hRet : evalQF α (consEnv y ρ)
            (.impl (inSmallDom u (a.rename Fin.succ))
              (.neg (.eq (F.subst (substZeroInPlace u)) (.var 0)))) = true := by
          simp only [evalQF, Bool.or_eq_true, Bool.not_eq_true']
          by_cases hu : evalQF α (consEnv y ρ) (inSmallDom u (a.rename Fin.succ)) = true
          · right
            have hult : ufn y < 2 ^ n := by
              have h := (evalQF_inSmallDom_iff α (consEnv y ρ) u (a.rename Fin.succ)).mp hu
              simpa only [evalTerm_weaken] using h
            have hne : Ffn (ufn y) ≠ y := hyImp hult
            have hsubF : evalTerm α (consEnv y ρ) (F.subst (substZeroInPlace u)) = Ffn (ufn y) := by
              rw [evalTerm_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
            rw [hsubF]; simp only [evalTerm, consEnv_zero]; exact decide_eq_false hne
          · left; cases h : evalQF α (consEnv y ρ) (inSmallDom u (a.rename Fin.succ))
            · rfl
            · exact absurd h hu
        exact hS₁ α (consEnv y ρ)
          (forall_cons_dwp hLarge (forall_cons_dwp hRet
            (fun _ h => let ⟨γ₀, hγ₀, he⟩ := List.mem_map.mp h
              he ▸ by rw [evalQF_weaken]; exact hΓ γ₀ hγ₀)))
          (fun _ h => let ⟨δ₀, hδ₀, he⟩ := List.mem_map.mp h
            he ▸ by rw [evalQF_weaken]; exact hΔ δ₀ hδ₀)
          tB T hist hT M_bits hMb
      · have hpack := mod_div_pack kw y rest hylt
        have hcs : (fun j => evalTerm α (consEnv (y + 2 ^ kw * rest) ρ) (coinSplitSubst a j)) =
            consEnv rest (consEnv y ρ) := by
          rw [evalTerm_coinSplitSubst]
          change consEnv ((y + 2 ^ kw * rest) / 2 ^ kw)
            (consEnv ((y + 2 ^ kw * rest) % 2 ^ kw) ρ) = _
          rw [hpack.1, hpack.2]
        have hsubEq := runAdaptive_subst_eq α (coinSplitSubst a) S₁
          (consEnv (y + 2 ^ kw * rest) ρ)
          ((tgt.rename (liftRen2 Fin.succ)).rename (liftRen2 Fin.succ))
          (tgt.rename (liftRen2 Fin.succ)) T hist
          (fun z y' => by
            rw [hcs, evalQF_weakenTarget2, evalQF_weakenTarget2, evalQF_weakenTarget2])
        dsimp only [S]
        rw [hsubEq, hcs]; exact hpok

/-- **Randomized Constant-Round `APC₁` Interactive Learning / Counterexample Student
(`APC1LearningStudent`):**
an `O(1)`-round randomized `PV₁` Student strategy (`var 0 = coins`) whose every round move compiles
to a clocked polynomial-time `BinaryMachine` transducer (`BMPolyTimeFn`) and that succeeds on at
least a `2 ^ (-depth)` fraction of `N_bits`-bit coin seeds against every `tBits`-bounded adaptive
Teacher `T`. -/
structure APC1LearningStudent (ctx : Nat) (target : PV1QFFormula false (ctx + 2)) where
  -- Constant `dWPHP` nesting depth governing success probability `≥ 2 ^ (-depth)`.
  depth : Nat
  -- Constant upper bound on Student–Teacher interaction rounds.
  rounds : Nat
  -- Polynomial coin-seed bit-budget.
  coinBudget : PolyBound
  -- Underlying `PV₁` Student strategy in context `ctx + 1` (`var 0 = coins`).
  strategy : PV1StudentStrategy false (ctx + 1) rounds
  -- Every round move runs in polynomial time on `BinaryMachine`.
  bm_polytime : ∀ i : Fin rounds,
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn
      (fun w => natToBits (evalPV1Pure (strategy.roundFunc i) (decodeNatVec w)))
  -- Wins interactively on at least `2 ^ (N_bits - depth)` coin seeds against every `tBits`-bounded
  -- adaptive Teacher `T`.
  wins_dense : ∀ (ρ : Fin ctx → Nat) (tBits : Nat) (T : List Nat → Nat → Nat),
    (∀ h y, bitLen (T h y) ≤ tBits) →
    ∀ N_bits : Nat, coinBudget.eval (Nat.max (maxBitLen ρ) tBits) ≤ N_bits →
      2 ^ N_bits ≤ 2 ^ depth *
        ((List.range (2 ^ N_bits)).filter (fun coins =>
          (strategy.runAdaptive defaultOracleFamily (consEnv coins ρ)
            (target.rename (liftRen2 Fin.succ)) T []).isSome)).length

/-- Constructive extraction of an `APC1LearningStudent` from any pure `PV1DWPHPKPTProof`. -/
theorem extract_apc1LearningStudent {ctx : Nat} {target : PV1QFFormula false (ctx + 2)}
    (π : PV1DWPHPKPTProof false [] [] [] target) :
    Nonempty (APC1LearningStudent ctx target) := by
  obtain ⟨D, k, B, S, hS⟩ := apc1_dwphp_kpt_student_witnessing π
  exact ⟨⟨D, k, B, S,
    fun i => KPTStudentTeacherAndT12PLS.pv1_to_bmPolyTimeFn (S.roundFunc i),
    fun ρ tB T hT N hN => hS defaultOracleFamily ρ
      (fun _ h => nomatch h) (fun _ h => nomatch h) tB T [] hT N hN⟩⟩

/-- **Theorem 3D (`apc1_np_lb_extracts_randomized_kpt_student`, Pich 2015 / Pich–Santhanam 2019):**
any `APC₁` proof (`PV1DWPHPKPTProof false [] [] [] (npLbTargetQF ver witBd sizeBd)`) of a
fixed-`NP`-language circuit lower bound extracts a constant-round randomized `APC1LearningStudent`
that, against every bounded honest `NP`-witness Teacher `T` (`T hist y ≤ witBd(N)`), outputs a
genuine `NPCircuitError ver witBd N C` counterexample on at least a `2 ^ (-L.depth)` fraction of
polynomially-sized random coin seeds. -/
theorem apc1_np_lb_extracts_randomized_kpt_student {ver : PV1Func false 2}
    {witBd sizeBd : PV1Func false 1}
    (π : PV1DWPHPKPTProof false [] [] [] (npLbTargetQF ver witBd sizeBd)) :
    ∃ L : APC1LearningStudent 1 (npLbTargetQF ver witBd sizeBd),
      ∀ (N C : Nat), C ≤ evalPV1Pure sizeBd (fun _ => N) →
        ∀ T : List Nat → Nat → Nat,
          (∀ h y, T h y ≤ evalPV1Pure witBd (fun _ => N)) →
          IsHonestNPWitnessTeacher ver witBd N T →
          ∀ N_bits : Nat,
            L.coinBudget.eval (Nat.max (bitLen (pairNat N C))
              (bitLen (evalPV1Pure witBd (fun _ => N)))) ≤ N_bits →
            2 ^ N_bits ≤ 2 ^ L.depth *
              ((List.range (2 ^ N_bits)).filter (fun coins =>
                match L.strategy.runAdaptive defaultOracleFamily
                  (consEnv coins (fun _ => pairNat N C))
                  ((npLbTargetQF ver witBd sizeBd).rename (liftRen2 Fin.succ)) T [] with
                | none => false
                | some (_, y) =>
                    decide (fstNat y ≤ N ∧
                      ((evalCircuitNat C (fstNat y) ≠ 0 ∧
                          ∀ z, z ≤ evalPV1Pure witBd (fun _ => N) → verFn ver (fstNat y) z = 0) ∨
                        (evalCircuitNat C (fstNat y) = 0 ∧
                          sndNat y ≤ evalPV1Pure witBd (fun _ => N) ∧
                          verFn ver (fstNat y) (sndNat y) ≠ 0))))).length := by
  let ⟨L⟩ := extract_apc1LearningStudent π
  refine ⟨L, fun N C hC T hTbd hHon N_bits hN => ?_⟩
  let wB := bitLen (evalPV1Pure witBd (fun _ => N))
  have hmax : maxBitLen (fun _ : Fin 1 => pairNat N C) = bitLen (pairNat N C) := by
    simp only [maxBitLen, Nat.max_zero]
  have hTd : ∀ h y, bitLen (T h y) ≤ wB := fun h y => bitLen_mono (hTbd h y)
  have hd := L.wins_dense (fun _ => pairNat N C) wB T hTd N_bits (by rwa [hmax])
  refine filter_mono_pow_bound (Nat.le_refl L.depth) (fun coins hc => ?_) hd
  cases hr : L.strategy.runAdaptive defaultOracleFamily
      (consEnv coins (fun _ => pairNat N C))
      ((npLbTargetQF ver witBd sizeBd).rename (liftRen2 Fin.succ)) T [] with
  | none => rw [hr] at hc; cases hc
  | some iy =>
      obtain ⟨tr, htr⟩ := runAdaptive_transcript_witness L.strategy
        (consEnv coins (fun _ => pairNat N C)) _ T [] iy.1 iy.2 hr
      rw [← evalQF_pure_irrel defaultOracleFamily, evalQF_weakenTarget2,
        evalQF_pure_irrel defaultOracleFamily] at htr
      obtain ⟨hx, herr⟩ :=
        (evalQFPure_npLbTargetQF_iff ver witBd sizeBd (T tr iy.2) iy.2 N C).mp htr hC
      dsimp only
      refine decide_eq_true ⟨hx, ?_⟩
      rcases herr with ⟨hne, hzimp⟩ | hfn
      · left; refine ⟨hne, fun z hz => ?_⟩
        by_cases hv : verFn ver (fstNat iy.2) z = 0
        · exact hv
        · obtain ⟨hTle, hTnz⟩ := hHon tr iy.2 ⟨z, hz, hv⟩
          exact absurd (hzimp hTle) hTnz
      · exact Or.inr hfn

/-- **Theorem 3E (`apc1_avgLb_extracts_randomized_avoiding_refuter`):**
any `APC₁` `KPT` proof of the fixed-function average-case lower-bound target
`avgLbCoverTargetQF f sizeBd errCap enumFn` extracts an `APC1LearningStudent` outputting a
counterexample `x ≤ N` with `C(x) ≠ f(x)` outside the `errCap(N)`-cover `enumFn(E, ·)` on at least
a `2 ^ (-L.depth)` fraction of random coin seeds. -/
theorem apc1_avgLb_extracts_randomized_avoiding_refuter {f sizeBd errCap : PV1Func false 1}
    {enumFn : PV1Func false 2}
    (π : PV1DWPHPKPTProof false [] [] [] (avgLbCoverTargetQF f sizeBd errCap enumFn)) :
    ∃ L : APC1LearningStudent 1 (avgLbCoverTargetQF f sizeBd errCap enumFn),
      ∀ (N C E : Nat), C ≤ evalPV1Pure sizeBd (fun _ => N) →
        ∀ T : List Nat → Nat → Nat,
          (∀ h x, T h x ≤ evalPV1Pure errCap (fun _ => N)) →
          (∀ (hist : List Nat) (x : Nat),
            (∃ u : Nat, u < evalPV1Pure errCap (fun _ => N) ∧
              evalPV1Pure enumFn (vec2 E u) = x) →
            T hist x < evalPV1Pure errCap (fun _ => N) ∧
              evalPV1Pure enumFn (vec2 E (T hist x)) = x) →
          ∀ N_bits : Nat,
            L.coinBudget.eval (Nat.max (bitLen (pairNat (pairNat N C) E))
              (bitLen (evalPV1Pure errCap (fun _ => N)))) ≤ N_bits →
            2 ^ N_bits ≤ 2 ^ L.depth *
              ((List.range (2 ^ N_bits)).filter (fun coins =>
                match L.strategy.runAdaptive defaultOracleFamily
                  (consEnv coins (fun _ => pairNat (pairNat N C) E))
                  ((avgLbCoverTargetQF f sizeBd errCap enumFn).rename (liftRen2 Fin.succ))
                  T [] with
                | none => false
                | some (_, x) =>
                    decide (x ≤ N ∧ evalCircuitNat C x ≠ evalPV1Pure f (fun _ => x) ∧
                      ∀ u < evalPV1Pure errCap (fun _ => N),
                        evalPV1Pure enumFn (vec2 E u) ≠ x))).length := by
  let ⟨L⟩ := extract_apc1LearningStudent π
  refine ⟨L, fun N C E hC T hTbd hHon N_bits hN => ?_⟩
  let eB := bitLen (evalPV1Pure errCap (fun _ => N))
  have hmax : maxBitLen (fun _ : Fin 1 => pairNat (pairNat N C) E) =
      bitLen (pairNat (pairNat N C) E) := by simp only [maxBitLen, Nat.max_zero]
  have hd := L.wins_dense (fun _ => pairNat (pairNat N C) E) eB T
    (fun h x => bitLen_mono (hTbd h x)) N_bits (by rwa [hmax])
  refine filter_mono_pow_bound (Nat.le_refl L.depth) (fun coins hc => ?_) hd
  cases hr : L.strategy.runAdaptive defaultOracleFamily
      (consEnv coins (fun _ => pairNat (pairNat N C) E))
      ((avgLbCoverTargetQF f sizeBd errCap enumFn).rename (liftRen2 Fin.succ)) T [] with
  | none => rw [hr] at hc; cases hc
  | some ix =>
      obtain ⟨tr, htr⟩ := runAdaptive_transcript_witness L.strategy
        (consEnv coins (fun _ => pairNat (pairNat N C) E)) _ T [] ix.1 ix.2 hr
      rw [← evalQF_pure_irrel defaultOracleFamily, evalQF_weakenTarget2,
        evalQF_pure_irrel defaultOracleFamily] at htr
      obtain ⟨hx, hne, huimp⟩ :=
        (evalQFPure_avgLbCoverTargetQF_iff f sizeBd errCap enumFn (T tr ix.2) ix.2 N C E).mp htr hC
      dsimp only
      refine decide_eq_true ⟨hx, hne, fun u hu heq => ?_⟩
      obtain ⟨hTlt, hTeq⟩ := hHon tr ix.2 ⟨u, hu, heq⟩
      exact huimp hTlt hTeq

/-- **Theorem 3F (`krajicek_oliveira_apc1_ub_extracts_randomized_eq_learner`,
Krajíček–Oliveira 2017):**
any `APC₁` proof (`PV1DWPHPKPTProof false [] [] [] (ubTargetQF f sizeBd)`) of a circuit upper bound
extracts a constant-round randomized polynomial-time Equivalence-Query Circuit Learner (`BMPolyTimeFn`
at every round) succeeding on at least a `2 ^ (-L.depth)` fraction of random coin seeds against
every bounded honest Equivalence-Query Teacher (`T h C ≤ N`). -/
theorem krajicek_oliveira_apc1_ub_extracts_randomized_eq_learner {f sizeBd : PV1Func false 1}
    (π : PV1DWPHPKPTProof false [] [] [] (ubTargetQF f sizeBd)) :
    ∃ L : APC1LearningStudent 1 (ubTargetQF f sizeBd),
      ∀ (N : Nat) (T : List Nat → Nat → Nat),
        (∀ h C, T h C ≤ N) →
        IsHonestEQTeacher (fun x => evalPV1Pure f (fun _ => x)) N T →
        ∀ N_bits : Nat, L.coinBudget.eval (bitLen N) ≤ N_bits →
          2 ^ N_bits ≤ 2 ^ L.depth *
            ((List.range (2 ^ N_bits)).filter (fun coins =>
              match L.strategy.runAdaptive defaultOracleFamily
                (consEnv coins (fun _ => N))
                ((ubTargetQF f sizeBd).rename (liftRen2 Fin.succ)) T [] with
              | none => false
              | some (_, C) =>
                  decide (C ≤ evalPV1Pure sizeBd (fun _ => N) ∧
                    ∀ x ≤ N, evalCircuitNat C x = evalPV1Pure f (fun _ => x)))).length := by
  let ⟨L⟩ := extract_apc1LearningStudent π
  refine ⟨L, fun N T hTbd hHon N_bits hN => ?_⟩
  have hmax : Nat.max (maxBitLen (fun _ : Fin 1 => N)) (bitLen N) = bitLen N := by
    simp only [maxBitLen, Nat.max_zero, Nat.max_self]
  have hd := L.wins_dense (fun _ => N) (bitLen N) T
    (fun h C => bitLen_mono (hTbd h C)) N_bits (by rwa [hmax])
  refine filter_mono_pow_bound (Nat.le_refl L.depth) (fun coins hc => ?_) hd
  cases hr : L.strategy.runAdaptive defaultOracleFamily
      (consEnv coins (fun _ => N))
      ((ubTargetQF f sizeBd).rename (liftRen2 Fin.succ)) T [] with
  | none => rw [hr] at hc; cases hc
  | some iC =>
      obtain ⟨tr, htr⟩ := runAdaptive_transcript_witness L.strategy
        (consEnv coins (fun _ => N)) _ T [] iC.1 iC.2 hr
      rw [← evalQF_pure_irrel defaultOracleFamily, evalQF_weakenTarget2,
        evalQF_pure_irrel defaultOracleFamily] at htr
      obtain ⟨hCle, hximp⟩ := (evalQFPure_ubTargetQF_iff f sizeBd (T tr iC.2) iC.2 N).mp htr
      dsimp only
      refine decide_eq_true ⟨hCle, fun x hx => ?_⟩
      by_cases heq : evalCircuitNat iC.2 x = evalPV1Pure f (fun _ => x)
      · exact heq
      · obtain ⟨hTle, hTne⟩ := hHon tr iC.2 ⟨x, hx, heq⟩
        exact absurd (hximp hTle) hTne

/-- **Exact Bridge Between `avgLbProbForm` (`PV1APC1Proof`) and `APC1RandomizedComplexity.ProbGe`
(`avgLbProbForm_iff_probGe`):**
in the standard model (`evalProbStdB`), `avgLbProbForm f sizeBd num den` holds at `pairNat a C`
if and only if `C ≤ sizeBd(a)` implies `num ≤ den` and `ProbGe` (`SurjLower` surjection-counting
certificate) holds for the disagreement event `C(x) ≠ f(x)` over `{0, 1}^{|a|}`. -/
theorem avgLbProbForm_iff_probGe (f sizeBd : PV1Func false 1) (num den a C : Nat) :
    evalProbStdB defaultOracleFamily (fun _ => pairNat a C)
      (avgLbProbForm f sizeBd num den) = true ↔
      (C ≤ evalPV1Pure sizeBd (fun _ => a) →
        num ≤ den ∧
        PNP.APC1RandomizedComplexity.ProbGe
          (fun x : PNP.ProbabilisticBoundedArithmeticAPX1.BitWord (bitLen a) =>
            decide (evalCircuitNat C x.val ≠ evalPV1Pure f (fun _ => x.val))) num den) := by
  let ρ : Fin 1 → Nat := fun _ => pairNat a C
  have ha : evalTerm defaultOracleFamily ρ (liftTermRel (fstT (.var 0))) = a := by
    rw [evalTerm_liftTermRel]; simp [ρ, evalTermPure_fstT, evalTermPure_var, fstNat_pairNat]
  have hC : evalTerm defaultOracleFamily ρ (liftTermRel (sndT (.var 0))) = C := by
    rw [evalTerm_liftTermRel]; simp [ρ, evalTermPure_sndT, evalTermPure_var, sndNat_pairNat]
  have hsz : evalTerm defaultOracleFamily ρ (liftTermRel (app1T sizeBd (fstT (.var 0)))) =
      evalPV1Pure sizeBd (fun _ => a) := by
    rw [evalTerm_liftTermRel]
    simp [ρ, evalTermPure_app1T, evalTermPure_fstT, evalTermPure_var, fstNat_pairNat]
  let D : PNP.ProbabilisticBoundedArithmeticAPX1.BitWord (bitLen a) → Bool := fun x =>
    decide (evalCircuitNat C x.val ≠ evalPV1Pure f (fun _ => x.val))
  have hcard_eq : (PNP.APC1RandomizedComplexity.acceptSet D).card =
      PNP.ProbabilisticBoundedArithmeticAPX1.countPred
        (fun x : PNP.ProbabilisticBoundedArithmeticAPX1.BitWord (bitLen a) =>
          evalQF defaultOracleFamily (consEnv x.val ρ)
            (.neg (.eq (liftTermRel (circT (sndT (.var 1)) (.var 0)))
              (liftTermRel (app1T f (.var 0)))))) := by
    let P : PNP.ProbabilisticBoundedArithmeticAPX1.BitWord (bitLen a) → Bool := fun x =>
      evalQF defaultOracleFamily (consEnv x.val ρ)
        (.neg (.eq (liftTermRel (circT (sndT (.var 1)) (.var 0)))
          (liftTermRel (app1T f (.var 0)))))
    have hPD : ∀ x : PNP.ProbabilisticBoundedArithmeticAPX1.BitWord (bitLen a), P x = D x :=
      fun x => by
        dsimp only [P, D]
        simp only [evalQF, evalTerm_liftTermRel, evalTermPure_circT, evalTermPure_sndT,
          evalTermPure_app1T, evalTermPure_var, consEnv_zero, consEnv_const_one, ρ, sndNat_pairNat]
        by_cases heq : evalCircuitNat C x.val = evalPV1Pure f (fun _ => x.val) <;> simp [heq]
    have hset : PNP.APC1RandomizedComplexity.acceptSet D =
        ((List.finRange (2 ^ bitLen a)).filter P).toFinset := by
      ext x
      simp only [PNP.APC1RandomizedComplexity.acceptSet, Finset.mem_filter, Finset.mem_univ,
        true_and, List.mem_toFinset, List.mem_filter, List.mem_finRange, hPD]
    rw [hset, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    rfl
  change evalProbStdB defaultOracleFamily ρ (avgLbProbForm f sizeBd num den) = true ↔
    (C ≤ evalPV1Pure sizeBd (fun _ => a) →
      num ≤ den ∧ PNP.APC1RandomizedComplexity.ProbGe D num den)
  have hle_eq : evalQF defaultOracleFamily ρ
      (.le (liftTermRel (sndT (.var 0))) (liftTermRel (app1T sizeBd (fstT (.var 0))))) =
      decide (C ≤ evalPV1Pure sizeBd (fun _ => a)) := by
    simp only [evalQF, hC, hsz]
  have hn : domExp false (evalTerm defaultOracleFamily ρ (liftTermRel (fstT (.var 0)))) =
      bitLen a := congrArg bitLen ha
  simp only [avgLbProbForm, evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte,
    Bool.or_eq_true, Bool.not_eq_true', hle_eq, decide_eq_false_iff_not,
    decide_eq_true_eq, PNP.APC1RandomizedComplexity.probGe_iff, Fintype.card_fin]
  generalize hd : domExp false (evalTerm defaultOracleFamily ρ (liftTermRel (fstT (.var 0)))) = n
  rw [hn] at hd; subst hd
  rw [← hcard_eq]
  constructor
  · intro h hCle
    rcases h with hnot | ⟨hnd, hmul⟩
    · exact absurd hCle hnot
    · exact ⟨hnd, by rw [Nat.mul_comm den _]; exact hmul⟩
  · intro himp
    by_cases hCle : C ≤ evalPV1Pure sizeBd (fun _ => a)
    · obtain ⟨hnd, hmul⟩ := himp hCle
      exact Or.inr ⟨hnd, by rw [Nat.mul_comm _ den]; exact hmul⟩
    · exact Or.inl hCle

/-! ## Section 4: Core Unprovability & Learning-from-Provability Synthesis -/

/-- **Pich–Santhanam & Krajíček–Oliveira Core Synthesis (`pich_santhanam_unprov_core_synthesis`):**
unifies all foundational fixed-function specification, `KPT` learning-from-provability, and `APC₁`
(`PV₁ + dWPHP`) randomized witnessing results of this module into one theorem:
1. Exact `PV₁` `.lrn` `NP`-verifier for `MCSP` (`verFn_mcspVerPV1_iff`).
2. Syntactic `APC₁` average-case counting refutation (`apc1_avgLbOnto_refutes_cover`) and
   implication to worst-case lower bounds (`apc1_avgLbOnto_implies_circuitLB`).
3. Deterministic `PV₁` (`BMPolyTimeFn`) counterexample extraction (`pv1_lb_extracts_counterexample_student`),
   `O(1)`-round `NP` `KPT` learning (`extract_pv1LearningStudent`), and Krajíček–Oliveira circuit
   upper-bound Equivalence-Query learning (`krajicek_oliveira_pv1_ub_extracts_eq_learner`).
4. Choice-free `dWPHP` witness density (`rwphp_good_count_ge_half`), `APC₁` (`PV1DWPHPProof`)
   randomized `PV₁` witnessing with `1 - 2 ^ (-t)` internal amplification
   (`apc1_dwphp_witnessing_amplified`), and `APC₁` (`PV1DWPHPKPTProof`) randomized `O(1)`-round
   `KPT` Student extraction (`extract_apc1LearningStudent`). -/
theorem pich_santhanam_unprov_core_synthesis :
    (∀ mask T C : Nat, verFn mcspVerPV1 (pairNat mask T) C ≠ 0 ↔
      ∀ z < bitLen mask, evalCircuitNat C z = bitAt T z) ∧
    (∀ (f sizeBd errCap errMin : PV1Func false 1) (g₁ g₂ : PV1Term false 2),
      APC1Proof
        [.le (sndT (.var 0)) (app1T sizeBd (fstT (.var 0))),
         .neg (.eq (app1T errCap (fstT (.var 0))) zeroTerm),
         .le (s0Term (app1T errCap (fstT (.var 0)))) (app1T errMin (fstT (.var 0))),
         avgLbOntoForm f sizeBd errMin g₂,
         coverForm (app1T errCap (fstT (.var 0))) (fstT (.var 0)) (disagreeForm f) g₁]
        []) ∧
    (∀ (f sizeBd : PV1Func false 1),
      PV1SeqProof false [] [] (lbTargetQF f sizeBd) →
      ∃ r : PV1Func false 1,
        IsCircuitRefuter (fun x => evalPV1Pure f (fun _ => x))
          (fun N => evalPV1Pure sizeBd (fun _ => N))
          (fun N C => evalPV1Pure r (fun _ => pairNat N C))) ∧
    (∀ {ctx : Nat} {target : PV1QFFormula false (ctx + 2)},
      PV1KPTProof false [] [] [] target → Nonempty (PV1LearningStudent ctx target)) ∧
    (∀ {f sizeBd : PV1Func false 1},
      PV1KPTProof false [] [] [] (ubTargetQF f sizeBd) →
      Nonempty (PV1EQCircuitLearner f sizeBd)) ∧
    (∀ (n : Nat) (Ffn ufn : Nat → Nat),
      2 ^ n ≤ ((List.range (2 ^ (n + 1))).filter (isRWPHPWit n Ffn ufn)).length) ∧
    (∀ {b : Bool} {ctx : Nat} {target : PV1QFFormula b (ctx + 1)},
      PV1DWPHPProof b [] [] target → ∀ t : Nat,
      ∃ (B_amp : PolyBound) (w_amp : PV1Term b (ctx + 1)),
        ∀ (α : OracleFamily) (ρ : Fin ctx → Nat) (N_bits : Nat),
          B_amp.eval (maxBitLen ρ) ≤ N_bits →
          2 ^ t *
            ((List.range (2 ^ N_bits)).filter
              (fun coins => !evalQF α (consEnv (evalTerm α (consEnv coins ρ) w_amp) ρ) target)).length ≤
            2 ^ N_bits) ∧
    (∀ {ctx : Nat} {target : PV1QFFormula false (ctx + 2)},
      PV1DWPHPKPTProof false [] [] [] target → Nonempty (APC1LearningStudent ctx target)) := by
  refine ⟨verFn_mcspVerPV1_iff, apc1_avgLbOnto_refutes_cover, ?_,
    fun π => extract_pv1LearningStudent π,
    fun π => krajicek_oliveira_pv1_ub_extracts_eq_learner π,
    rwphp_good_count_ge_half, ?_,
    fun π => extract_apc1LearningStudent π⟩
  · intro f sizeBd π
    obtain ⟨r, _, hr, _, _⟩ := pv1_lb_extracts_counterexample_student π
    exact ⟨r, hr⟩
  · intro b ctx target π t
    obtain ⟨B_amp, w_amp, hw⟩ := apc1_dwphp_witnessing_amplified π t
    exact ⟨B_amp, w_amp, fun α ρ N_bits hN =>
      hw α ρ (fun _ h => nomatch h) (fun _ h => nomatch h) N_bits hN⟩

end PNP.PichSanthanamUnprov
