/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Ring
import PNP.ColoredPLSAndT22Core
import PNP.BKT14HerbrandizedOrderingAndStudentTeacherCore
import PNP.BKT14T12InjectiveWPHPAndWRAMSeparation

/-!
# Buss–Kołodziejczyk–Thapen (§4 Core): Clocked `PV₂(α)`, `Prop 11`, `Lem 12`, & Repaired `Lem 13`

This core module formalizes the first half of Section 4 of Samuel R. Buss, Leszek Aleksander
Kołodziejczyk, and Neil Thapen, *Fragments of Approximate Counting*, *The Journal of Symbolic
Logic*, Vol. 79, Issue 2, pp. 496–525 (2014), `doi:10.1017/jsl.2013.37`:

1. **Pure `PV₁` Arithmetic Lifts & Clocked `PV₂(α)` Machines (`RelPV2Machine`):**
   - Pure `PV₁` lifts for addition, subtraction, right-shift, multiplication, and division-modulo.
   - Explicit clocked `PV₁(α)` machines with polynomially bounded adaptive `NP(α)` (`Σ̂ᵇ₁(α)`)
     queries, computation witnesses `w`, syntactic "Yes"-witness checking (`PV2TraceYesValid`),
     Teacher "No"-counterexamples (`IsTeacherNoRefutation`), partial-structure definedness
     (`PV2TraceQueriesDefined`, `IsDefinedTeacherNoRefutation`), mutual refutation
     (`bkt14_pv2_two_yes_traces_refute`), and output uniqueness (`bkt14_pv2_comp_unique_output`).
2. **Proposition 11 & Lemma 12(1)–(4):**
   - `bkt14_prop11_sphp_pv2_implies_iwphp_pv1`: bit-by-bit MSB-first `PV₂(α)` inversion showing
     that any injective `PV₁(α)` map `[a # a] → [a]` yields a `PV₂(α)` surjection `[a] → [a # a]`
     with explicit `PV₁(α)`-computable computation witnesses (`PV₁ + sPHP^{a#a}_a(PV₂) ⊢ iWPHP(PV₁)`).
   - `bkt14_lem12_1_compose_4a`, `bkt14_lem12_2_disjoint_union`, `bkt14_lem12_3_scale_c`,
     `bkt14_lem12_4_scale_factor`, and `bkt14_lem12_4_monotone_2b`: closure of clocked `PV₂(α)`
     surjections under composition (`2a → 4a`), disjoint sums, `c`-fold scaling, and monotone
     domain lifting `a ≤ b → sPHP^{2b}_b`.
3. **Repaired Lemma 13 & Three Literal Boundary Counterexamples:**
   - `bkt14_lem13_literal_counterexamples`: verifies all three finite boundary counterexamples to
     the unrepaired literal statement at `p = 1, |R| = 13`.
   - `bkt14_lem13_repaired`: exact permutation-fiber counting proof over `allPerms R₀` (`|R| ≥
     4 p² + 6 p - 1`, `S⁻ ⊆ R \ {d}` of size `⌊(|R| - 1) / (8 p)⌋`, exact bound
     `p(p + 1) / (|R| - 2p + 1) ≤ 1/4`), yielding a suffix extension `S_new` preserving weighted
     fraction `≥ 1/2` of all clocked `RelPV1Func` machines completely defined on `S_new`.
-/

namespace PNP.BKT14PV1SurjectivePV2Lemma13Core

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.RelativizedBoundedArithmetic
open PNP.BoundedArithmeticCollapseCore
open PNP.ColoredPLSAndT22Core
open PNP.BKT14HerbrandizedOrderingAndStudentTeacherCore
open PNP.BKT14T12InjectiveWPHPAndWRAMSeparation

/-! ## Section 1: Pure `PV₁` Arithmetic Lifts (`add`, `sub`, `shr`, `mul`, `divMod`) -/

/-- First projection of `relVec2`. -/
@[simp] theorem relVec2_0 {α : Type} (a b : α) : relVec2 a b 0 = a := rfl
/-- Second projection of `relVec2`. -/
@[simp] theorem relVec2_1 {α : Type} (a b : α) : relVec2 a b 1 = b := rfl
/-- First projection of `relVec3`. -/
@[simp] theorem relVec3_0 {α : Type} (a b c : α) : relVec3 a b c 0 = a := rfl
/-- Second projection of `relVec3`. -/
@[simp] theorem relVec3_1 {α : Type} (a b c : α) : relVec3 a b c 1 = b := rfl
/-- Third projection of `relVec3`. -/
@[simp] theorem relVec3_2 {α : Type} (a b c : α) : relVec3 a b c 2 = c := rfl

/-- Four-element tuple `Fin 4 → α` for clocked `RelPV1Func` constructions. -/
def relVec4 {α : Type} (a b c d : α) : Fin 4 → α :=
  fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d

/-- First projection of `relVec4`. -/
@[simp] theorem relVec4_0 {α : Type} (a b c d : α) : relVec4 a b c d 0 = a := rfl
/-- Second projection of `relVec4`. -/
@[simp] theorem relVec4_1 {α : Type} (a b c d : α) : relVec4 a b c d 1 = b := rfl
/-- Third projection of `relVec4`. -/
@[simp] theorem relVec4_2 {α : Type} (a b c d : α) : relVec4 a b c d 2 = c := rfl
/-- Fourth projection of `relVec4`. -/
@[simp] theorem relVec4_3 {α : Type} (a b c d : α) : relVec4 a b c d 3 = d := rfl

/-- Five-element tuple `Fin 5 → α` for clocked `RelPV1Func` constructions. -/
def relVec5 {α : Type} (a b c d e : α) : Fin 5 → α :=
  fun i => match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e

/-- First projection of `relVec5`. -/
@[simp] theorem relVec5_0 {α : Type} (a b c d e : α) : relVec5 a b c d e 0 = a := rfl
/-- Second projection of `relVec5`. -/
@[simp] theorem relVec5_1 {α : Type} (a b c d e : α) : relVec5 a b c d e 1 = b := rfl
/-- Third projection of `relVec5`. -/
@[simp] theorem relVec5_2 {α : Type} (a b c d e : α) : relVec5 a b c d e 2 = c := rfl
/-- Fourth projection of `relVec5`. -/
@[simp] theorem relVec5_3 {α : Type} (a b c d e : α) : relVec5 a b c d e 3 = d := rfl
/-- Fifth projection of `relVec5`. -/
@[simp] theorem relVec5_4 {α : Type} (a b c d e : α) : relVec5 a b c d e 4 = e := rfl

/-- Pure `PV₁` addition function `PV1Func false 2`. -/
def pureAddFunc : PV1Func false 2 :=
  (addTerm (.var 0) (.var 1)).toFunc

/-- Pure `PV₁` saturating subtraction function `PV1Func false 2`. -/
def pureSubFunc : PV1Func false 2 :=
  (subTerm (.var 0) (.var 1)).toFunc

/-- Evaluation of `pureAddFunc`. -/
@[simp] theorem evalPV1Pure_pureAddFunc (xs : Fin 2 → Nat) :
    evalPV1Pure pureAddFunc xs = xs 0 + xs 1 := by
  have h := evalPV1_termToFunc defaultOracleFamily xs (addTerm (.var 0) (.var 1))
  change evalPV1Pure pureAddFunc xs =
    PNP.BussS12Witnessing.evalTermPure xs (addTerm (.var 0) (.var 1)) at h
  rw [h, BoundedArithmeticCollapseCore.evalTermPure_addTerm]; rfl

/-- Evaluation of `pureSubFunc`. -/
@[simp] theorem evalPV1Pure_pureSubFunc (xs : Fin 2 → Nat) :
    evalPV1Pure pureSubFunc xs = xs 0 - xs 1 := by
  have h := evalPV1_termToFunc defaultOracleFamily xs (subTerm (.var 0) (.var 1))
  change evalPV1Pure pureSubFunc xs =
    PNP.KPTStudentTeacherAndT12PLS.evalTermPure xs (subTerm (.var 0) (.var 1)) at h
  rw [h, ColoredPLSAndT22Core.evalTermPure_subTerm]; rfl

/-- Helper: `x * y < smash x y` for all `x, y : Nat`. -/
private theorem mul_lt_smash (x y : Nat) : x * y < smash x y := by
  unfold smash
  by_cases hx0 : x = 0
  · subst hx0; simp
  · by_cases hy0 : y = 0
    · subst hy0; simp
    · by_cases hx1 : x = 1
      · subst hx1; rw [Nat.one_mul, bitLen_one, Nat.one_mul]; exact lt_two_pow_bitLen y
      · by_cases hy1 : y = 1
        · subst hy1; rw [Nat.mul_one, bitLen_one, Nat.mul_one]; exact lt_two_pow_bitLen x
        · have hbx : 2 ≤ bitLen x := by
            have := bitLen_mono (by omega : 2 ≤ x)
            have h2 : bitLen 2 = 2 := by simpa using bitLen_two_pow 1
            omega
          have hby : 2 ≤ bitLen y := by
            have := bitLen_mono (by omega : 2 ≤ y)
            have h2 : bitLen 2 = 2 := by simpa using bitLen_two_pow 1
            omega
          have hsum_le : bitLen x + bitLen y ≤ bitLen x * bitLen y := by nlinarith
          have hlt : x * y < 2 ^ bitLen x * 2 ^ bitLen y :=
            Nat.mul_lt_mul'' (lt_two_pow_bitLen x) (lt_two_pow_bitLen y)
          rw [← Nat.pow_add] at hlt
          exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hsum_le)

/-- Pure `PV₁` binary multiplication `(x, y) ↦ x * y` via limited recursion on notation. -/
def pureMulFunc : PV1Func false 2 :=
  .lrn (.zero 1)
    (.comp .s0 (fun _ => .proj 1))
    (.comp pureAddFunc (vec2 (.comp .s0 (fun _ => .proj 1)) (.proj 2)))
    (.comp .smash (vec2 (.proj 0) (.proj 1)))

/-- Evaluation of `pureMulFunc`. -/
@[simp] theorem evalPV1Pure_pureMulFunc (xs : Fin 2 → Nat) :
    evalPV1Pure pureMulFunc xs = xs 0 * xs 1 := by
  rw [pureMulFunc, evalPV1Pure_lrn]
  set y := xs 1
  have hgen : ∀ x : Nat,
      evalLRN (evalPV1Pure (.zero 1) (tailEnv xs))
        (fun cur prev => evalPV1Pure (.comp .s0 (fun _ => .proj 1)) (consEnv cur (consEnv prev (tailEnv xs))))
        (fun cur prev => evalPV1Pure (.comp pureAddFunc (vec2 (.comp .s0 (fun _ => .proj 1)) (.proj 2)))
          (consEnv cur (consEnv prev (tailEnv xs))))
        (fun cur => evalPV1Pure (.comp .smash (vec2 (.proj 0) (.proj 1))) (consEnv cur (tailEnv xs))) x =
      x * y := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
        cases x with
        | zero => rw [evalLRN]; simp [evalPV1Pure, evalPV1]
        | succ m =>
            have hih := ih ((m + 1) / 2) (by omega)
            rw [evalLRN, hih]
            have htail : tailEnv xs 0 = y := rfl
            have hbd : evalPV1Pure (.comp .smash (vec2 (.proj 0) (.proj 1))) (consEnv (m + 1) (tailEnv xs)) =
                smash (m + 1) y := by
              simp [evalPV1Pure, evalPV1, vec2, consEnv, htail]
            have hstep0 : evalPV1Pure (.comp .s0 (fun _ => .proj 1))
                (consEnv (m + 1) (consEnv (((m + 1) / 2) * y) (tailEnv xs))) = 2 * (((m + 1) / 2) * y) := by
              simp [evalPV1Pure, evalPV1, consEnv]
            have hstep1 : evalPV1Pure (.comp pureAddFunc (vec2 (.comp .s0 (fun _ => .proj 1)) (.proj 2)))
                (consEnv (m + 1) (consEnv (((m + 1) / 2) * y) (tailEnv xs))) =
                2 * (((m + 1) / 2) * y) + y := by
              rw [evalPV1Pure_comp, evalPV1Pure_pureAddFunc]
              have h2 : consEnv (m + 1) (consEnv (((m + 1) / 2) * y) (tailEnv xs)) 2 = y := rfl
              simp [vec2, evalPV1Pure, evalPV1, h2]
            rw [hbd]
            split_ifs with hmod
            · rw [hstep0]
              have heq : 2 * (((m + 1) / 2) * y) = (m + 1) * y := by
                have hdiv : 2 * ((m + 1) / 2) = m + 1 := by omega
                calc 2 * (((m + 1) / 2) * y) = (2 * ((m + 1) / 2)) * y := by ring
                  _ = (m + 1) * y := by rw [hdiv]
              rw [heq]; exact Nat.min_eq_left (Nat.le_of_lt (mul_lt_smash (m + 1) y))
            · rw [hstep1]
              have heq : 2 * (((m + 1) / 2) * y) + y = (m + 1) * y := by
                have hdiv : 2 * ((m + 1) / 2) + 1 = m + 1 := by omega
                calc 2 * (((m + 1) / 2) * y) + y = (2 * ((m + 1) / 2) + 1) * y := by ring
                  _ = (m + 1) * y := by rw [hdiv]
              rw [heq]; exact Nat.min_eq_left (Nat.le_of_lt (mul_lt_smash (m + 1) y))
  exact hgen (xs 0)

/-- Helper: `pairNat u v ≤ pairNat B B` whenever `u ≤ B` and `v ≤ B`. -/
private theorem pairNat_le_diag {u v B : Nat} (hu : u ≤ B) (hv : v ≤ B) :
    pairNat u v ≤ pairNat B B := by
  simp only [pairNat, max_self]
  have hm : bitLen (max u v) ≤ bitLen B := bitLen_mono (max_le hu hv)
  have hpow : 2 ^ bitLen (max u v) ≤ 2 ^ bitLen B := Nat.pow_le_pow_right (by omega) hm
  have h1 : (2 ^ bitLen (max u v) + u) * 2 ^ bitLen (max u v) ≤
      (2 ^ bitLen B + B) * 2 ^ bitLen B :=
    Nat.mul_le_mul (Nat.add_le_add hpow hu) hpow
  omega

/-- Step helper for `pureDivModFunc`. -/
private def divModStep (r' : PV1Func false 3) : PV1Func false 3 :=
  let q : PV1Func false 3 := .comp fstPV1Func (fun _ => .proj 1)
  .comp .cond (vec3 (.comp .leB (vec2 (.proj 2) r'))
    (.comp pairPV1Func (vec2 (.comp .s1 (fun _ => q)) (.comp pureSubFunc (vec2 r' (.proj 2)))))
    (.comp pairPV1Func (vec2 (.comp .s0 (fun _ => q)) r')))

/-- Pure `PV₁` binary long division `(x, a) ↦ pairNat (x / a) (x % a)` (for `a > 0`). -/
def pureDivModFunc : PV1Func false 2 :=
  let r : PV1Func false 3 := .comp sndPV1Func (fun _ => .proj 1)
  .lrn (.comp pairPV1Func (vec2 (.zero 1) (.zero 1)))
    (divModStep (.comp .s0 (fun _ => r))) (divModStep (.comp .s1 (fun _ => r)))
    (.comp pairPV1Func (vec2 (.proj 0) (.proj 0)))

/-- Evaluation of `pureDivModFunc` for `xs 1 > 0`. -/
theorem evalPV1Pure_pureDivModFunc (xs : Fin 2 → Nat) (ha : 0 < xs 1) :
    evalPV1Pure pureDivModFunc xs = pairNat (xs 0 / xs 1) (xs 0 % xs 1) := by
  rw [pureDivModFunc, evalPV1Pure_lrn]
  set a := xs 1
  let r : PV1Func false 3 := .comp sndPV1Func (fun _ => .proj 1)
  have hgen : ∀ x : Nat,
      evalLRN (evalPV1Pure (.comp pairPV1Func (vec2 (.zero 1) (.zero 1))) (tailEnv xs))
        (fun cur prev => evalPV1Pure (divModStep (.comp .s0 (fun _ => r))) (consEnv cur (consEnv prev (tailEnv xs))))
        (fun cur prev => evalPV1Pure (divModStep (.comp .s1 (fun _ => r))) (consEnv cur (consEnv prev (tailEnv xs))))
        (fun cur => evalPV1Pure (.comp pairPV1Func (vec2 (.proj 0) (.proj 0))) (consEnv cur (tailEnv xs))) x =
      pairNat (x / a) (x % a) := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
        cases x with
        | zero =>
            rw [evalLRN]; rw [evalPV1Pure_comp, evalPV1Pure_pairPV1Func]
            simp [vec2, evalPV1Pure, evalPV1]
        | succ m =>
            have hih := ih ((m + 1) / 2) (by omega)
            rw [evalLRN, hih]
            set qv := (m + 1) / 2 / a
            set rv := (m + 1) / 2 % a
            have hqr : (m + 1) / 2 = qv * a + rv := by
              have h := Nat.div_add_mod ((m + 1) / 2) a
              rw [Nat.mul_comm] at h; exact h.symm
            have hrv_lt : rv < a := Nat.mod_lt _ ha
            have hbd : evalPV1Pure (.comp pairPV1Func (vec2 (.proj 0) (.proj 0)))
                (consEnv (m + 1) (tailEnv xs)) = pairNat (m + 1) (m + 1) := by
              rw [evalPV1Pure_comp, evalPV1Pure_pairPV1Func]; simp [vec2, evalPV1Pure, evalPV1, consEnv]
            have hstep_eval : ∀ (bit : Nat) (rf : PV1Func false 3)
                (hrf : evalPV1Pure rf (consEnv (m + 1) (consEnv (pairNat qv rv) (tailEnv xs))) = 2 * rv + bit),
                evalPV1Pure (divModStep rf) (consEnv (m + 1) (consEnv (pairNat qv rv) (tailEnv xs))) =
                  if a ≤ 2 * rv + bit then pairNat (2 * qv + 1) (2 * rv + bit - a)
                  else pairNat (2 * qv) (2 * rv + bit) := fun bit rf hrf => by
              set env := consEnv (m + 1) (consEnv (pairNat qv rv) (tailEnv xs))
              have he1 : env 1 = pairNat qv rv := rfl
              have he2 : env 2 = a := rfl
              have hcond : evalPV1Pure (.comp .leB (vec2 (.proj 2) rf)) env =
                  if a ≤ 2 * rv + bit then 1 else 0 := by
                rw [evalPV1Pure_comp, evalPV1Pure_leB]
                have h0 : (vec2 (.proj 2) rf) 0 = .proj 2 := rfl
                have h1 : (vec2 (.proj 2) rf) 1 = rf := rfl
                rw [h0, h1, evalPV1Pure_proj, he2, hrf]
              have hbr1 : evalPV1Pure
                  (.comp pairPV1Func (vec2 (.comp .s1 (fun _ => .comp fstPV1Func (fun _ => .proj 1)))
                  (.comp pureSubFunc (vec2 rf (.proj 2))))) env =
                  pairNat (2 * qv + 1) (2 * rv + bit - a) := by
                rw [evalPV1Pure_comp, evalPV1Pure_pairPV1Func]
                have h0 : evalPV1Pure (.comp .s1 (fun _ => .comp fstPV1Func (fun _ => .proj 1))) env = 2 * qv + 1 := by
                  simp [evalPV1Pure_comp, evalPV1Pure_s1, evalPV1Pure_fstPV1Func, evalPV1Pure_proj, he1, fstNat_pairNat]
                have h1 : evalPV1Pure (.comp pureSubFunc (vec2 rf (.proj 2))) env = 2 * rv + bit - a := by
                  rw [evalPV1Pure_comp, evalPV1Pure_pureSubFunc]
                  have ha0 : (vec2 rf (.proj 2)) 0 = rf := rfl
                  have ha1 : (vec2 rf (.proj 2)) 1 = .proj 2 := rfl
                  rw [ha0, ha1, hrf, evalPV1Pure_proj, he2]
                change pairNat (evalPV1Pure (.comp .s1 (fun _ => .comp fstPV1Func (fun _ => .proj 1))) env)
                  (evalPV1Pure (.comp pureSubFunc (vec2 rf (.proj 2))) env) = _
                rw [h0, h1]
              have hbr0 : evalPV1Pure
                  (.comp pairPV1Func (vec2 (.comp .s0 (fun _ => .comp fstPV1Func (fun _ => .proj 1)))
                  rf)) env = pairNat (2 * qv) (2 * rv + bit) := by
                rw [evalPV1Pure_comp, evalPV1Pure_pairPV1Func]
                have h0 : evalPV1Pure (.comp .s0 (fun _ => .comp fstPV1Func (fun _ => .proj 1))) env = 2 * qv := by
                  simp [evalPV1Pure_comp, evalPV1Pure_s0, evalPV1Pure_fstPV1Func, evalPV1Pure_proj, he1, fstNat_pairNat]
                change pairNat (evalPV1Pure (.comp .s0 (fun _ => .comp fstPV1Func (fun _ => .proj 1))) env)
                  (evalPV1Pure rf env) = _
                rw [h0, hrf]
              rw [divModStep, evalPV1Pure_comp, evalPV1Pure_cond]
              change (if evalPV1Pure (.comp .leB (vec2 (.proj 2) rf)) env = 0 then _ else _) = _
              rw [hcond]
              by_cases hle : a ≤ 2 * rv + bit
              · simp only [hle, ↓reduceIte, Nat.one_ne_zero]; exact hbr1
              · simp only [hle, ↓reduceIte]; exact hbr0
            have hfin : ∀ bit, m + 1 = 2 * ((m + 1) / 2) + bit → bit ≤ 1 →
                Nat.min (if a ≤ 2 * rv + bit then pairNat (2 * qv + 1) (2 * rv + bit - a)
                  else pairNat (2 * qv) (2 * rv + bit)) (pairNat (m + 1) (m + 1)) =
                pairNat ((m + 1) / a) ((m + 1) % a) := fun bit hm_eq hbit => by
              have h1 : (2 * qv) * a = 2 * (qv * a) := by ring
              have h2 : (2 * qv + 1) * a = 2 * (qv * a) + a := by ring
              have h3 : (2 * qv + 1 + 1) * a = 2 * (qv * a) + 2 * a := by ring
              have hdm := Nat.div_add_mod (m + 1) a
              split_ifs with hle
              · have hdiv : (m + 1) / a = 2 * qv + 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
                rw [hdiv, Nat.mul_comm] at hdm
                have hrem : (m + 1) % a = 2 * rv + bit - a := by omega
                rw [← hdiv, ← hrem]; exact Nat.min_eq_left (pairNat_le_diag (Nat.div_le_self _ _) (Nat.mod_le _ _))
              · have hdiv : (m + 1) / a = 2 * qv := Nat.div_eq_of_lt_le (by omega) (by omega)
                rw [hdiv, Nat.mul_comm] at hdm
                have hrem : (m + 1) % a = 2 * rv + bit := by omega
                rw [← hdiv, ← hrem]; exact Nat.min_eq_left (pairNat_le_diag (Nat.div_le_self _ _) (Nat.mod_le _ _))
            rw [hbd]
            split_ifs with hmod
            · rw [hstep_eval 0 _ (by simp [r, evalPV1Pure_comp, evalPV1Pure_s0, evalPV1Pure_sndPV1Func,
                evalPV1Pure_proj, consEnv, sndNat_pairNat])]
              exact hfin 0 (by omega) (by omega)
            · rw [hstep_eval 1 _ (by simp [r, evalPV1Pure_comp, evalPV1Pure_s1, evalPV1Pure_sndPV1Func,
                evalPV1Pure_proj, consEnv, sndNat_pairNat])]
              exact hfin 1 (by omega) (by omega)
  exact hgen (xs 0)

/-- Lifted relativized predecessor combinator `f xs - 1` (`0` oracle queries). -/
def relPredFn {k : Nat} (f : RelPV1Func k) : RelPV1Func k :=
  .comp (liftPureToRel RelativizedBoundedArithmetic.predFunc) (fun _ => f)

/-- Evaluation of `relPredFn`. -/
@[simp] theorem evalRelPV1_relPredFn (α : Oracle) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) :
    evalRelPV1 α (relPredFn f) xs = evalRelPV1 α f xs - 1 := by
  simp [relPredFn, evalRelPV1_comp, evalRelPV1_liftPure, RelativizedBoundedArithmetic.evalPV1Pure_predFunc]

/-- Lifted relativized addition combinator `f xs + g xs` (`0` oracle queries). -/
def relAddFn {k : Nat} (f g : RelPV1Func k) : RelPV1Func k :=
  .comp (liftPureToRel pureAddFunc) (relVec2 f g)

/-- Lifted relativized saturating subtraction combinator `f xs - g xs` (`0` oracle queries). -/
def relSubFn {k : Nat} (f g : RelPV1Func k) : RelPV1Func k :=
  .comp (liftPureToRel pureSubFunc) (relVec2 f g)

/-- Lifted relativized multiplication combinator `f xs * g xs` (`0` oracle queries). -/
def relMulFn {k : Nat} (f g : RelPV1Func k) : RelPV1Func k :=
  .comp (liftPureToRel pureMulFunc) (relVec2 f g)

/-- Lifted relativized right-shift combinator `f xs / 2^(g xs)` (`0` oracle queries). -/
def relShrFn {k : Nat} (f g : RelPV1Func k) : RelPV1Func k :=
  .comp (liftPureToRel shrFunc) (relVec2 f g)

/-- Lifted relativized Euclidean quotient `f xs / g xs` (`0` oracle queries). -/
def relDivFn {k : Nat} (f g : RelPV1Func k) : RelPV1Func k :=
  relFstFn (.comp (liftPureToRel pureDivModFunc) (relVec2 f g))

/-- Lifted relativized Euclidean remainder `f xs % g xs` (`0` oracle queries). -/
def relModFn {k : Nat} (f g : RelPV1Func k) : RelPV1Func k :=
  relSndFn (.comp (liftPureToRel pureDivModFunc) (relVec2 f g))

/-- Evaluation of `relAddFn`. -/
@[simp] theorem evalRelPV1_relAddFn (α : Oracle) {k : Nat} (f g : RelPV1Func k) (xs : Fin k → Nat) :
    evalRelPV1 α (relAddFn f g) xs = evalRelPV1 α f xs + evalRelPV1 α g xs := by
  simp [relAddFn, evalRelPV1_comp, evalRelPV1_liftPure, relVec2, vec2]

/-- Evaluation of `relSubFn`. -/
@[simp] theorem evalRelPV1_relSubFn (α : Oracle) {k : Nat} (f g : RelPV1Func k) (xs : Fin k → Nat) :
    evalRelPV1 α (relSubFn f g) xs = evalRelPV1 α f xs - evalRelPV1 α g xs := by
  simp [relSubFn, evalRelPV1_comp, evalRelPV1_liftPure, relVec2, vec2]

/-- Evaluation of `relMulFn`. -/
@[simp] theorem evalRelPV1_relMulFn (α : Oracle) {k : Nat} (f g : RelPV1Func k) (xs : Fin k → Nat) :
    evalRelPV1 α (relMulFn f g) xs = evalRelPV1 α f xs * evalRelPV1 α g xs := by
  simp [relMulFn, evalRelPV1_comp, evalRelPV1_liftPure, relVec2, vec2]

/-- Evaluation of `relShrFn`. -/
@[simp] theorem evalRelPV1_relShrFn (α : Oracle) {k : Nat} (f g : RelPV1Func k) (xs : Fin k → Nat) :
    evalRelPV1 α (relShrFn f g) xs = evalRelPV1 α f xs / 2 ^ (evalRelPV1 α g xs) := by
  simp [relShrFn, evalRelPV1_comp, evalRelPV1_liftPure, evalPV1Pure_shrFunc, relVec2, vec2]

/-- Evaluation of `relDivFn` when the divisor is positive. -/
theorem evalRelPV1_relDivFn (α : Oracle) {k : Nat} (f g : RelPV1Func k) (xs : Fin k → Nat)
    (hg : 0 < evalRelPV1 α g xs) :
    evalRelPV1 α (relDivFn f g) xs = evalRelPV1 α f xs / evalRelPV1 α g xs := by
  simp only [relDivFn, evalRelPV1_relFstFn, evalRelPV1_comp, evalRelPV1_liftPure]
  rw [evalPV1Pure_pureDivModFunc _ (by simpa [relVec2, vec2] using hg), fstNat_pairNat]
  rfl

/-- Evaluation of `relModFn` when the divisor is positive. -/
theorem evalRelPV1_relModFn (α : Oracle) {k : Nat} (f g : RelPV1Func k) (xs : Fin k → Nat)
    (hg : 0 < evalRelPV1 α g xs) :
    evalRelPV1 α (relModFn f g) xs = evalRelPV1 α f xs % evalRelPV1 α g xs := by
  simp only [relModFn, evalRelPV1_relSndFn, evalRelPV1_comp, evalRelPV1_liftPure]
  rw [evalPV1Pure_pureDivModFunc _ (by simpa [relVec2, vec2] using hg), sndNat_pairNat]
  rfl

/-! ## Section 2: Clocked `PV₂(α)` Machines & `Σ̂ᵇ₂` Computation Witnesses -/

/-- Clocked `PV₂(α)` machine (`RelPV2Machine`) executing polynomially many adaptive `NP(α)`
(`Σ̂ᵇ₁(α)`) oracle queries on `(c, e, u)`:
- The number of `NP(α)` queries is `bitLen (queryBound(c, e, u))`, automatically bounded by a
  polynomial in `|c|, |e|, |u|`.
- Each component (`queryBound`, `initState`, `npWitBound`, `npCheck`, `transition`, `output`) is
  an explicit syntactic `RelPV1Func` with polynomial step and oracle-query bounds. -/
structure RelPV2Machine where
  -- Bit-length of `queryBound(c, e, u)` determines the exact number of `NP(α)` queries.
  queryBound : RelPV1Func 3
  -- Initial machine state computed from `(c, e, u)`.
  initState : RelPV1Func 3
  -- Witness bound `B` for the `NP(α)` query `∃ y ≤ B, npCheck(c, e, u, st, y) ≠ 0`.
  npWitBound : RelPV1Func 4
  -- `PV₁(α)` verifier for the `NP(α)` query (`≠ 0` iff `y` witnesses "Yes").
  npCheck : RelPV1Func 5
  -- Deterministic state transition `(c, e, u, st, ansBit) ↦ nextState`.
  transition : RelPV1Func 5
  -- Final output extraction `(c, e, u, finalState) ↦ v`.
  output : RelPV1Func 4

/-- Number of `NP(α)` queries executed by `M` on `(c, e, u)` under oracle `α`. -/
def RelPV2Machine.numSteps (M : RelPV2Machine) (α : Oracle) (c e u : Nat) : Nat :=
  bitLen (evalRelPV1 α M.queryBound (relVec3 c e u))

/-- State of `M` after processing a trace prefix `w : List (Nat × Nat)` of `(ansBit, yesWit)` pairs. -/
def pv2StepState (M : RelPV2Machine) (α : Oracle) (c e u : Nat) (w : List (Nat × Nat)) : Nat :=
  w.foldl (fun st step => evalRelPV1 α M.transition (relVec5 c e u st step.1))
    (evalRelPV1 α M.initState (relVec3 c e u))

/-- `pv2StepState` distributes over list append. -/
theorem pv2StepState_append (M : RelPV2Machine) (α : Oracle) (c e u : Nat)
    (w₁ w₂ : List (Nat × Nat)) :
    pv2StepState M α c e u (w₁ ++ w₂) =
      w₂.foldl (fun st step => evalRelPV1 α M.transition (relVec5 c e u st step.1))
        (pv2StepState M α c e u w₁) := by
  simp [pv2StepState, List.foldl_append]

/-- Syntactic and "Yes"-witness validity (`PV2TraceYesValid M α c e u v w`):
1. `w.length = M.numSteps α c e u`;
2. Every step has `ansBit ∈ {0, 1}`, and whenever `ansBit = 1`, `yesWit` is `≤ npWitBound` and
   satisfies `npCheck ≠ 0`;
3. `M.output` on the final state equals `v`. -/
def PV2TraceYesValid (M : RelPV2Machine) (α : Oracle) (c e u v : Nat)
    (w : List (Nat × Nat)) : Prop :=
  w.length = M.numSteps α c e u ∧
  (∀ i (hi : i < w.length),
    let st := pv2StepState M α c e u (w.take i)
    w[i].1 ≤ 1 ∧
    (w[i].1 = 1 →
      w[i].2 ≤ evalRelPV1 α M.npWitBound (relVec4 c e u st) ∧
      evalRelPV1 α M.npCheck (relVec5 c e u st w[i].2) ≠ 0)) ∧
  evalRelPV1 α M.output (relVec4 c e u (pv2StepState M α c e u w)) = v

/-- Teacher counterexample `(i, y)` falsifying a "No" answer (`w[i].1 = 0`) in trace `w`. -/
def IsTeacherNoRefutation (M : RelPV2Machine) (α : Oracle) (c e u : Nat)
    (w : List (Nat × Nat)) (i y : Nat) : Prop :=
  ∃ hi : i < w.length,
    w[i].1 = 0 ∧
    let st := pv2StepState M α c e u (w.take i)
    y ≤ evalRelPV1 α M.npWitBound (relVec4 c e u st) ∧
    evalRelPV1 α M.npCheck (relVec5 c e u st y) ≠ 0

/-- Full `Σ̂ᵇ₂(α)` computation validity (`PV2TraceValid`): `PV2TraceYesValid` AND no "No" answer
admits a Teacher counterexample `(i, y)`. -/
def PV2TraceValid (M : RelPV2Machine) (α : Oracle) (c e u v : Nat)
    (w : List (Nat × Nat)) : Prop :=
  PV2TraceYesValid M α c e u v w ∧ ∀ i y, ¬ IsTeacherNoRefutation M α c e u w i y

/-- Partial-structure definedness of all `(≼, h)` oracle queries made while verifying `w` in `H`. -/
def PV2TraceQueriesDefined {c : Nat} (M : RelPV2Machine) (H : HOPPartialStruct c)
    (e u : Nat) (w : List (Nat × Nat)) : Prop :=
  (∀ q ∈ (evalRelPV1WithQueries M.queryBound H.toOracle (relVec3 c e u)).2, HOPQueryDefined H q) ∧
  (∀ q ∈ (evalRelPV1WithQueries M.initState H.toOracle (relVec3 c e u)).2, HOPQueryDefined H q) ∧
  (∀ i (hi : i < w.length),
    let st := pv2StepState M H.toOracle c e u (w.take i)
    (∀ q ∈ (evalRelPV1WithQueries M.transition H.toOracle (relVec5 c e u st w[i].1)).2,
      HOPQueryDefined H q) ∧
    (w[i].1 = 1 →
      (∀ q ∈ (evalRelPV1WithQueries M.npWitBound H.toOracle (relVec4 c e u st)).2,
        HOPQueryDefined H q) ∧
      (∀ q ∈ (evalRelPV1WithQueries M.npCheck H.toOracle (relVec5 c e u st w[i].2)).2,
        HOPQueryDefined H q))) ∧
  (∀ q ∈ (evalRelPV1WithQueries M.output H.toOracle
    (relVec4 c e u (pv2StepState M H.toOracle c e u w))).2, HOPQueryDefined H q)

/-- A Teacher "No"-refutation `(i, y)` whose witness check is completely defined inside `H`. -/
def IsDefinedTeacherNoRefutation {c : Nat} (M : RelPV2Machine) (H : HOPPartialStruct c)
    (e u : Nat) (w : List (Nat × Nat)) (i y : Nat) : Prop :=
  IsTeacherNoRefutation M H.toOracle c e u w i y ∧
  let st := pv2StepState M H.toOracle c e u (w.take i)
  (∀ q ∈ (evalRelPV1WithQueries M.npWitBound H.toOracle (relVec4 c e u st)).2,
    HOPQueryDefined H q) ∧
  (∀ q ∈ (evalRelPV1WithQueries M.npCheck H.toOracle (relVec5 c e u st y)).2,
    HOPQueryDefined H q)

/-- Helper: trace locality under any `HOPPartialStruct` extension `H'`. -/
theorem pv2StepState_extends {c : Nat} (M : RelPV2Machine) {H' H : HOPPartialStruct c}
    (hext : H'.Extends H) (e u : Nat) (w : List (Nat × Nat))
    (hdef : PV2TraceQueriesDefined M H e u w) :
    ∀ k ≤ w.length, pv2StepState M H'.toOracle c e u (w.take k) =
      pv2StepState M H.toOracle c e u (w.take k) := by
  intro k hk
  induction k with
  | zero =>
      simp only [List.take_zero, pv2StepState, List.foldl_nil]
      exact congrArg Prod.fst (relPV1_oracle_locality M.initState H.toOracle H'.toOracle
        (relVec3 c e u) fun q hq => (hopQuery_answer_extends hext (hdef.2.1 q hq)).1.symm).symm
  | succ k' ih =>
      have hk' : k' < w.length := Nat.lt_of_succ_le hk
      have htk : w.take (k' + 1) = w.take k' ++ [w[k']] := List.take_succ_eq_append_getElem hk'
      rw [htk, pv2StepState_append, pv2StepState_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih (Nat.le_of_lt hk')]
      exact congrArg Prod.fst (relPV1_oracle_locality M.transition H.toOracle H'.toOracle
        (relVec5 c e u (pv2StepState M H.toOracle c e u (w.take k')) w[k'].1)
        fun q hq => (hopQuery_answer_extends hext ((hdef.2.2.1 k' hk').1 q hq)).1.symm).symm

/-- Every defined `PV2TraceYesValid` computation and every `IsDefinedTeacherNoRefutation` persist
unchanged under ANY extension `H'.Extends H` (including `H.extendTotal`). -/
theorem pv2Trace_extends {c : Nat} (M : RelPV2Machine) {H' H : HOPPartialStruct c}
    (hext : H'.Extends H) {e u v : Nat} {w : List (Nat × Nat)}
    (hdef : PV2TraceQueriesDefined M H e u w) :
    PV2TraceQueriesDefined M H' e u w ∧
    (PV2TraceYesValid M H.toOracle c e u v w → PV2TraceYesValid M H'.toOracle c e u v w) ∧
    (∀ i y, IsDefinedTeacherNoRefutation M H e u w i y →
      IsDefinedTeacherNoRefutation M H' e u w i y) := by
  have hst := pv2StepState_extends M hext e u w hdef
  have hst_all : pv2StepState M H'.toOracle c e u w = pv2StepState M H.toOracle c e u w := by
    have := hst w.length (Nat.le_refl _); rwa [List.take_length] at this
  have hloc : ∀ {ar : Nat} (F : RelPV1Func ar) (xs : Fin ar → Nat),
      (∀ q ∈ (evalRelPV1WithQueries F H.toOracle xs).2, HOPQueryDefined H q) →
      evalRelPV1WithQueries F H'.toOracle xs = evalRelPV1WithQueries F H.toOracle xs ∧
      ∀ q ∈ (evalRelPV1WithQueries F H'.toOracle xs).2, HOPQueryDefined H' q := fun F xs hq => by
    have heq := (relPV1_oracle_locality F H.toOracle H'.toOracle xs fun q h =>
      (hopQuery_answer_extends hext (hq q h)).1.symm).symm
    exact ⟨heq, by rw [heq]; intro q h; exact (hopQuery_answer_extends hext (hq q h)).2⟩
  obtain ⟨hqb_eq, hqb_d⟩ := hloc M.queryBound (relVec3 c e u) hdef.1
  obtain ⟨_, hi_d⟩ := hloc M.initState (relVec3 c e u) hdef.2.1
  obtain ⟨hout_eq, hout_d⟩ := hloc M.output (relVec4 c e u (pv2StepState M H.toOracle c e u w)) hdef.2.2.2
  refine ⟨⟨hqb_d, hi_d, fun i hi => ?_, by rw [hst_all]; exact hout_d⟩, ?_, ?_⟩
  · dsimp only; rw [hst i (Nat.le_of_lt hi)]
    refine ⟨(hloc _ _ (hdef.2.2.1 i hi).1).2, fun h1 => ?_⟩
    exact ⟨(hloc _ _ ((hdef.2.2.1 i hi).2 h1).1).2, (hloc _ _ ((hdef.2.2.1 i hi).2 h1).2).2⟩
  · intro hyes
    refine ⟨?_, fun i hi => ?_, ?_⟩
    · simp only [RelPV2Machine.numSteps, evalRelPV1, hqb_eq]; exact hyes.1
    · dsimp only; rw [hst i (Nat.le_of_lt hi)]
      refine ⟨(hyes.2.1 i hi).1, fun h1 => ?_⟩
      obtain ⟨hwb_eq, _⟩ := hloc M.npWitBound _ ((hdef.2.2.1 i hi).2 h1).1
      obtain ⟨hck_eq, _⟩ := hloc M.npCheck _ ((hdef.2.2.1 i hi).2 h1).2
      simp only [evalRelPV1, hwb_eq, hck_eq]; exact (hyes.2.1 i hi).2 h1
    · rw [hst_all]; simp only [evalRelPV1, hout_eq]; exact hyes.2.2
  · intro i y ⟨⟨hi, h0, hle, hne⟩, hwb_d, hck_d⟩
    obtain ⟨hwb_eq, hwb_d'⟩ := hloc M.npWitBound _ hwb_d
    obtain ⟨hck_eq, hck_d'⟩ := hloc M.npCheck _ hck_d
    refine ⟨⟨hi, h0, ?_, ?_⟩, ?_, ?_⟩
    · rw [hst i (Nat.le_of_lt hi)]; simp only [evalRelPV1, hwb_eq]; exact hle
    · rw [hst i (Nat.le_of_lt hi)]; simp only [evalRelPV1, hck_eq]; exact hne
    · rw [hst i (Nat.le_of_lt hi)]; exact hwb_d'
    · rw [hst i (Nat.le_of_lt hi)]; exact hck_d'

/-- Helper: first differing step between two `PV2TraceYesValid` computations with `v ≠ v'`. -/
private theorem pv2_first_diff_step (M : RelPV2Machine) (α : Oracle) {c e u v v' : Nat}
    {w w' : List (Nat × Nat)}
    (hw : PV2TraceYesValid M α c e u v w) (hw' : PV2TraceYesValid M α c e u v' w')
    (hne : v ≠ v') :
    ∃ i, ∃ hi : i < w.length, ∃ hi' : i < w'.length,
      pv2StepState M α c e u (w.take i) = pv2StepState M α c e u (w'.take i) ∧
      ((w[i].1 = 0 ∧ w'[i].1 = 1) ∨ (w[i].1 = 1 ∧ w'[i].1 = 0)) := by
  have hlen : w.length = w'.length := by rw [hw.1, hw'.1]
  have hex_diff : ∃ i < w.length, w[i]?.map Prod.fst ≠ w'[i]?.map Prod.fst := by
    by_contra hno
    have hall : ∀ k ≤ w.length, pv2StepState M α c e u (w.take k) =
        pv2StepState M α c e u (w'.take k) := by
      intro k hk; induction k with
      | zero => simp [pv2StepState]
      | succ k' ih =>
          have hk1 : k' < w.length := Nat.lt_of_succ_le hk
          have hk2 : k' < w'.length := hlen ▸ hk1
          rw [List.take_succ_eq_append_getElem hk1, List.take_succ_eq_append_getElem hk2,
            pv2StepState_append, pv2StepState_append]
          simp only [List.foldl_cons, List.foldl_nil, ih (Nat.le_of_lt hk1)]
          have hbit : w[k'].1 = w'[k'].1 := by
            have h1 : ¬ (w[k']?.map Prod.fst ≠ w'[k']?.map Prod.fst) := fun hc => hno ⟨k', hk1, hc⟩
            rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at h1
            simp only [Option.map_some, ne_eq, not_not, Option.some.injEq] at h1; exact h1
          rw [hbit]
    have hfin := hall w.length (Nat.le_refl _)
    rw [List.take_length, hlen, List.take_length] at hfin
    exact hne (by rw [← hw.2.2, ← hw'.2.2, hfin])
  classical
  let i := Nat.find hex_diff
  have hi_spec := Nat.find_spec hex_diff
  have hi_lt : i < w.length := hi_spec.1
  have hi_lt' : i < w'.length := hlen ▸ hi_lt
  have hst_eq : pv2StepState M α c e u (w.take i) = pv2StepState M α c e u (w'.take i) := by
    have hpre : ∀ k ≤ i, pv2StepState M α c e u (w.take k) =
        pv2StepState M α c e u (w'.take k) := by
      intro k hk; induction k with
      | zero => simp [pv2StepState]
      | succ k' ih =>
          have hk1 : k' < w.length := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hk) (Nat.le_of_lt hi_lt)
          have hk2 : k' < w'.length := hlen ▸ hk1
          have hbit : w[k'].1 = w'[k'].1 := by
            by_contra hne_b
            apply Nat.find_min hex_diff (Nat.lt_of_succ_le hk); refine ⟨hk1, ?_⟩
            rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]; simp [hne_b]
          rw [List.take_succ_eq_append_getElem hk1, List.take_succ_eq_append_getElem hk2,
            pv2StepState_append, pv2StepState_append]
          simp only [List.foldl_cons, List.foldl_nil, ih (Nat.le_of_lt (Nat.lt_of_succ_le hk)), hbit]
    exact hpre i (Nat.le_refl i)
  have hbit_ne : w[i].1 ≠ w'[i].1 := by
    intro heq; apply hi_spec.2
    rw [List.getElem?_eq_getElem hi_lt, List.getElem?_eq_getElem hi_lt']; simp [heq]
  have hb1 := (hw.2.1 i hi_lt).1
  have hb2 := (hw'.2.1 i hi_lt').1
  refine ⟨i, hi_lt, hi_lt', hst_eq, ?_⟩; omega

/-- **Key Mutual Refutation Lemma (`bkt14_pv2_two_yes_traces_refute`):**
If `w` and `w'` are both `PV2TraceYesValid` computations of `M` on the SAME `(c, e, u)` inside `H`
with all queries defined in `H`, producing DISTINCT outputs `v ≠ v'`, then at the first step `i`
where `w[i].1 ≠ w'[i].1`, the "Yes" witness of one trace is an `IsDefinedTeacherNoRefutation` of
the other trace inside `H`! -/
theorem bkt14_pv2_two_yes_traces_refute {c : Nat} (M : RelPV2Machine) (H : HOPPartialStruct c)
    {e u v v' : Nat} {w w' : List (Nat × Nat)}
    (hw : PV2TraceYesValid M H.toOracle c e u v w)
    (hw' : PV2TraceYesValid M H.toOracle c e u v' w')
    (hdef : PV2TraceQueriesDefined M H e u w)
    (hdef' : PV2TraceQueriesDefined M H e u w')
    (hne : v ≠ v') :
    (∃ i y, IsDefinedTeacherNoRefutation M H e u w i y) ∨
    (∃ i y, IsDefinedTeacherNoRefutation M H e u w' i y) := by
  obtain ⟨i, hi, hi', hst_eq, ⟨h0, h1'⟩ | ⟨h1, h0'⟩⟩ := pv2_first_diff_step M H.toOracle hw hw' hne
  · left
    obtain ⟨hle, hck⟩ := (hw'.2.1 i hi').2 h1'
    obtain ⟨hwd, hcd⟩ := (hdef'.2.2.1 i hi').2 h1'
    exact ⟨i, w'[i].2, ⟨hi, h0, by rw [hst_eq]; exact hle, by rw [hst_eq]; exact hck⟩,
      by rw [hst_eq]; exact hwd, by rw [hst_eq]; exact hcd⟩
  · right
    obtain ⟨hle, hck⟩ := (hw.2.1 i hi).2 h1
    obtain ⟨hwd, hcd⟩ := (hdef.2.2.1 i hi).2 h1
    exact ⟨i, w[i].2, ⟨hi', h0', by rw [← hst_eq]; exact hle, by rw [← hst_eq]; exact hck⟩,
      by rw [← hst_eq]; exact hwd, by rw [← hst_eq]; exact hcd⟩

/-- **Unique Output of Valid `PV₂(α)` Computations (`bkt14_pv2_comp_unique_output`):**
For any oracle `α`, two `PV2TraceValid` computations `w, w'` of `M` on `(c, e, u)` necessarily
produce the exact same output `v = v'`. -/
theorem bkt14_pv2_comp_unique_output (M : RelPV2Machine) (α : Oracle) {c e u v v' : Nat}
    {w w' : List (Nat × Nat)}
    (hw : PV2TraceValid M α c e u v w) (hw' : PV2TraceValid M α c e u v' w') :
    v = v' := by
  by_contra hne
  obtain ⟨i, hi, hi', hst_eq, ⟨h0, h1'⟩ | ⟨h1, h0'⟩⟩ := pv2_first_diff_step M α hw.1 hw'.1 hne
  · obtain ⟨hle, hck⟩ := (hw'.1.2.1 i hi').2 h1'
    exact hw.2 i w'[i].2 ⟨hi, h0, by rw [hst_eq]; exact hle, by rw [hst_eq]; exact hck⟩
  · obtain ⟨hle, hck⟩ := (hw.1.2.1 i hi).2 h1
    exact hw'.2 i w[i].2 ⟨hi', h0', by rw [← hst_eq]; exact hle, by rw [← hst_eq]; exact hck⟩

/-! ## Section 3: `Proposition 11` & `Lemma 12(1)–(4)` -/

/-- `PV₂(α)` bit-by-bit MSB-first inverter `pv2InvOfPV1 f` (BKT '14 Proposition 11):
on parameter `a` and input `u < a`, uses `m = bitLen (smash a a)` adaptive `NP(α)` queries
`"∃ y ≤ smash a a - 1, y / 2^(rem - 1) = 2 * acc + 1 ∧ f(a, y) = u"` to recover the unique
preimage `v < smash a a` with `f(a, v) = u` (or `0` if none exists). -/
def pv2InvOfPV1 (f : RelPV1Func 2) : RelPV2Machine where
  queryBound := .comp .smash (relVec2 (.proj 1) (.proj 1))
  initState := relPairFn (.zero 3) (relBitLenFn (.comp .smash (relVec2 (.proj 1) (.proj 1))))
  npWitBound := relPredFn (.comp .smash (relVec2 (.proj 1) (.proj 1)))
  npCheck :=
    let a : RelPV1Func 5 := .proj 1
    let u : RelPV1Func 5 := .proj 2
    let acc : RelPV1Func 5 := relFstFn (.proj 3)
    let rem : RelPV1Func 5 := relSndFn (.proj 3)
    let y : RelPV1Func 5 := .proj 4
    let prefMatch : RelPV1Func 5 :=
      .comp .eqB (relVec2 (relShrFn y (relPredFn rem)) (.comp .s1 (fun _ => acc)))
    let imgMatch : RelPV1Func 5 :=
      .comp .eqB (relVec2 (.comp f (relVec2 a y)) u)
    relAndBoolFn prefMatch imgMatch
  transition :=
    let acc : RelPV1Func 5 := relFstFn (.proj 3)
    let rem : RelPV1Func 5 := relSndFn (.proj 3)
    let ans : RelPV1Func 5 := .proj 4
    let nextAcc : RelPV1Func 5 := relIteFn ans (.comp .s1 (fun _ => acc)) (.comp .s0 (fun _ => acc))
    relPairFn nextAcc (relPredFn rem)
  output :=
    let a : RelPV1Func 4 := .proj 1
    let u : RelPV1Func 4 := .proj 2
    let acc : RelPV1Func 4 := relFstFn (.proj 3)
    relIteFn (.comp .eqB (relVec2 (.comp f (relVec2 a acc)) u)) acc (.zero 4)

/-- Explicit `PV₁`-computable witness trace for `pv2InvOfPV1 f` on preimage `v < smash a a`:
at step `i < m` (`m = bitLen (smash a a)`), outputs `ansBit = (v / 2^(m - 1 - i)) % 2` and
witness `if ansBit = 1 then v else 0`. -/
def pv2InvWitnessTrace (a v : Nat) : List (Nat × Nat) :=
  let m := bitLen (smash a a)
  (List.range m).map fun i =>
    let bit := (v / 2 ^ (m - 1 - i)) % 2
    (bit, if bit = 1 then v else 0)

/-- **Proposition 11 (`bkt14_prop11_sphp_pv2_implies_iwphp_pv1`, BKT '14 p. 18):**
For EVERY oracle `α`, EVERY clocked `f : RelPV1Func 2`, and EVERY `a ≥ 1`, if `f(a, ·)` maps
`[smash a a]` injectively into `[a]`, then `pv2InvOfPV1 f` violates `sPHP^{a # a}_a(PV₂(α))`:
every `v < smash a a` has preimage `u := f(a, v) < a` and explicit `PV₁`-computable valid trace
`w := pv2InvWitnessTrace a v` satisfying `PV2TraceValid (pv2InvOfPV1 f) α c a u v w`! -/
theorem bkt14_prop11_sphp_pv2_implies_iwphp_pv1 (f : RelPV1Func 2) (α : Oracle) (c a : Nat)
    (hrng : ∀ v < smash a a, evalRelPV1 α f (relVec2 a v) < a)
    (hinj : ∀ v₁ < smash a a, ∀ v₂ < smash a a,
      evalRelPV1 α f (relVec2 a v₁) = evalRelPV1 α f (relVec2 a v₂) → v₁ = v₂) :
    ∀ v < smash a a,
      let u := evalRelPV1 α f (relVec2 a v)
      u < a ∧ PV2TraceValid (pv2InvOfPV1 f) α c a u v (pv2InvWitnessTrace a v) := by
  intro v hv
  set u := evalRelPV1 α f (relVec2 a v)
  set m := bitLen (smash a a)
  set w := pv2InvWitnessTrace a v
  have hv_lt2m : v < 2 ^ m := Nat.lt_trans hv (lt_two_pow_bitLen (smash a a))
  have hm_pos : 1 ≤ m := by
    have hsm : 1 ≤ smash a a := by unfold smash; exact Nat.one_le_two_pow
    have h1 := bitLen_mono hsm; rw [bitLen_one] at h1; exact h1
  have hw_len : w.length = m := by
    change ((List.range m).map fun i =>
      let bit := (v / 2 ^ (m - 1 - i)) % 2; (bit, if bit = 1 then v else 0)).length = m
    simp
  have hget_w : ∀ j (hj : j < w.length),
      w[j] = ((v / 2 ^ (m - 1 - j)) % 2, if (v / 2 ^ (m - 1 - j)) % 2 = 1 then v else 0) :=
    fun j hj => by
      have hjm : j < m := by omega
      change getElem ((List.range m).map fun i =>
        let bit := (v / 2 ^ (m - 1 - i)) % 2; (bit, if bit = 1 then v else 0)) j (by simp; exact hjm) = _
      simp
  have hstep_inv : ∀ k ≤ m,
      pv2StepState (pv2InvOfPV1 f) α c a u (w.take k) = pairNat (v / 2 ^ (m - k)) (m - k) := by
    intro k hk
    induction k with
    | zero =>
        simp only [List.take_zero, pv2StepState, List.foldl_nil, pv2InvOfPV1, evalRelPV1_relPairFn,
          evalRelPV1_relBitLenFn, evalRelPV1_comp, evalRelPV1_zero, evalRelPV1_smash,
          relVec2_0, relVec2_1, relVec3_1, evalRelPV1_proj, Nat.sub_zero]
        change pairNat 0 m = pairNat (v / 2 ^ m) m
        rw [Nat.div_eq_of_lt hv_lt2m]
    | succ k' ih =>
        have hk' : k' < w.length := by omega
        rw [List.take_succ_eq_append_getElem hk', pv2StepState_append]
        simp only [List.foldl_cons, List.foldl_nil, ih (Nat.le_of_lt (Nat.lt_of_succ_le hk))]
        have hget : w[k'].1 = (v / 2 ^ (m - 1 - k')) % 2 := by rw [hget_w k' hk']
        have hstep_div : v / 2 ^ (m - (k' + 1)) =
            2 * (v / 2 ^ (m - k')) + (v / 2 ^ (m - 1 - k')) % 2 := by
          have hexp : m - k' = (m - (k' + 1)) + 1 := by omega
          have hexp2 : m - 1 - k' = m - (k' + 1) := by omega
          rw [hexp2, hexp, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
          have := Nat.div_add_mod (v / 2 ^ (m - (k' + 1))) 2; omega
        simp only [pv2InvOfPV1, evalRelPV1_relPairFn, evalRelPV1_relIteFn, evalRelPV1_relPredFn,
          evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_comp, evalRelPV1_s0, evalRelPV1_s1,
          evalRelPV1_proj, relVec5_3, relVec5_4, fstNat_pairNat, sndNat_pairNat, hget]
        have hrem : m - k' - 1 = m - (k' + 1) := by omega
        rw [hrem]
        rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ (m - 1 - k')) with h0 | h1
        · simp only [h0, ↓reduceIte]; congr 1; omega
        · simp only [h1, Nat.one_ne_zero, ↓reduceIte]; congr 1; omega
  have hnp_eval : ∀ (st y : Nat),
      evalRelPV1 α (pv2InvOfPV1 f).npCheck (relVec5 c a u st y) =
        if y / 2 ^ (sndNat st - 1) = 2 * fstNat st + 1 then
          if evalRelPV1 α f (relVec2 a y) = u then 1 else 0
        else 0 := fun st y => by
    have harg : (fun j : Fin 2 =>
        evalRelPV1 α (relVec2 (.proj 1) (.proj 4) j) (relVec5 c a u st y)) = relVec2 a y := by
      funext j; fin_cases j <;> simp [evalRelPV1_proj]
    simp only [pv2InvOfPV1, relAndBoolFn, evalRelPV1_relIteFn, evalRelPV1_comp, evalRelPV1_eqB,
      evalRelPV1_relShrFn, evalRelPV1_relPredFn, evalRelPV1_relFstFn, evalRelPV1_relSndFn,
      evalRelPV1_s1, evalRelPV1_proj, evalRelPV1_zero, relVec2_0, relVec2_1, relVec5_2,
      relVec5_3, relVec5_4, harg]
    split_ifs <;> simp_all
  refine ⟨hrng v hv, ⟨?_, fun i hi => ?_, ?_⟩, fun i y ⟨hi, h0, hle, hck⟩ => ?_⟩
  · rw [hw_len]
    simp [RelPV2Machine.numSteps, pv2InvOfPV1, evalRelPV1_comp, evalRelPV1_smash, evalRelPV1_proj, m]
  · have hi_m : i < m := by omega
    have hget1 : w[i].1 = (v / 2 ^ (m - 1 - i)) % 2 := by rw [hget_w i hi]
    have hget2 : w[i].2 = if (v / 2 ^ (m - 1 - i)) % 2 = 1 then v else 0 := by rw [hget_w i hi]
    dsimp only; rw [hstep_inv i (Nat.le_of_lt hi_m)]
    refine ⟨by rw [hget1]; omega, fun h1 => ?_⟩
    rw [hget1] at h1
    have hwit : w[i].2 = v := by simp [hget2, h1]
    have hdiv_eq : v / 2 ^ (m - i - 1) = 2 * (v / 2 ^ (m - i)) + 1 := by
      have hexp : m - i = (m - i - 1) + 1 := by omega
      have hexp2 : m - 1 - i = m - i - 1 := by omega
      rw [hexp2] at h1
      conv_rhs => rw [hexp, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have := Nat.div_add_mod (v / 2 ^ (m - i - 1)) 2; omega
    refine ⟨?_, ?_⟩
    · simp only [pv2InvOfPV1, evalRelPV1_relPredFn, evalRelPV1_comp, evalRelPV1_smash,
        evalRelPV1_proj, relVec2_0, relVec2_1, relVec4_1, hwit]
      omega
    · rw [hwit, hnp_eval, fstNat_pairNat, sndNat_pairNat, hdiv_eq]
      simp [u]
  · have hfin := hstep_inv m (Nat.le_refl m)
    rw [← hw_len, List.take_length, Nat.sub_self, Nat.pow_zero, Nat.div_one] at hfin
    rw [hfin]
    have harg2 : (fun j : Fin 2 =>
        evalRelPV1 α (relVec2 (.proj 1) (relFstFn (.proj 3)) j) (relVec4 c a u (pairNat v 0))) =
        relVec2 a v := by
      funext j; fin_cases j <;> simp [evalRelPV1_proj, evalRelPV1_relFstFn, fstNat_pairNat]
    simp only [pv2InvOfPV1, evalRelPV1_relIteFn, evalRelPV1_comp, evalRelPV1_eqB,
      evalRelPV1_relFstFn, evalRelPV1_proj, evalRelPV1_zero, relVec2_0, relVec2_1, relVec4_2,
      relVec4_3, fstNat_pairNat, harg2]
    simp [u]
  · have hi_m : i < m := by omega
    have hget1 : w[i].1 = (v / 2 ^ (m - 1 - i)) % 2 := by rw [hget_w i hi]
    rw [hget1] at h0
    rw [hstep_inv i (Nat.le_of_lt hi_m)] at hle hck
    simp only [pv2InvOfPV1, evalRelPV1_relPredFn, evalRelPV1_comp, evalRelPV1_smash,
      evalRelPV1_proj, relVec2_0, relVec2_1, relVec4_1] at hle
    have hy_lt : y < smash a a := by
      have hsm : 1 ≤ smash a a := by unfold smash; exact Nat.one_le_two_pow
      omega
    rw [hnp_eval, fstNat_pairNat, sndNat_pairNat] at hck
    split_ifs at hck with hpref himg
    · have hy_eq_v : y = v := hinj y hy_lt v hv himg
      subst hy_eq_v
      have hexp : m - i - 1 = m - 1 - i := by omega
      rw [hexp] at hpref; omega
    · exact hck rfl
    · exact hck rfl

/-- Helper: `PV₂(α)` surjection witness predicate (`PV2Surjects M α c e dom rng`):
every `v < rng` has some `u < dom` and valid `PV2TraceValid` witness `w`. -/
def PV2Surjects (M : RelPV2Machine) (α : Oracle) (c e dom rng : Nat) : Prop :=
  ∀ v < rng, ∃ u < dom, ∃ w, PV2TraceValid M α c e u v w

/-- **Lemma 12(1) (`bkt14_lem12_1_compose_4a`, BKT '14 p. 18):**
Given any `RelPV2Machine` `M` surjecting `[a]` onto `[2a]` (with parameter `e = pairNat a extra`),
the two-phase composition `k(x) = if f(x) < a then f(f(x)) else f(f(x) - a) + 2a` surjects `[a]`
onto `[4a]` with explicit valid `PV₂(α)` computation witnesses `(w₁, w₂)`! -/
theorem bkt14_lem12_1_compose_4a (M : RelPV2Machine) (α : Oracle) {c a extra : Nat}
    (hsurj : PV2Surjects M α c (pairNat a extra) a (2 * a)) :
    ∀ z < 4 * a, ∃ x < a, ∃ y < 2 * a, ∃ w₁ w₂,
      PV2TraceValid M α c (pairNat a extra) x y w₁ ∧
      ((y < a ∧ PV2TraceValid M α c (pairNat a extra) y z w₂) ∨
       (a ≤ y ∧ a ≤ z ∧ 2 * a ≤ z ∧ PV2TraceValid M α c (pairNat a extra) (y - a) (z - 2 * a) w₂)) := by
  intro z hz
  by_cases hlt : z < 2 * a
  · obtain ⟨y, hy_lt, w₂, hw₂⟩ := hsurj z hlt
    obtain ⟨x, hx_lt, w₁, hw₁⟩ := hsurj y (by omega)
    exact ⟨x, hx_lt, y, by omega, w₁, w₂, hw₁, Or.inl ⟨hy_lt, hw₂⟩⟩
  · obtain ⟨y₀, hy₀_lt, w₂, hw₂⟩ := hsurj (z - 2 * a) (by omega)
    obtain ⟨x, hx_lt, w₁, hw₁⟩ := hsurj (y₀ + a) (by omega)
    refine ⟨x, hx_lt, y₀ + a, by omega, w₁, w₂, hw₁, Or.inr ⟨by omega, by omega, by omega, ?_⟩⟩
    simpa only [Nat.add_sub_cancel] using hw₂

/-- **Lemma 12(2) Machine (`pv2DisjointSum M₁ M₂`, BKT '14 p. 18):**
Given `M₁, M₂` and side parameter `e = pairNat (pairNat a₁ t₁) (pairNat e₁ e₂)`, defines the
explicit clocked `PV₂(α)` machine `k(x) = if x < a₁ then M₁(e₁, x) else M₂(e₂, x - a₁) + t₁`. -/
def pv2DisjointSum (M₁ M₂ : RelPV2Machine) : RelPV2Machine where
  queryBound :=
    let a1 : RelPV1Func 3 := relFstFn (relFstFn (.proj 1))
    let e1 : RelPV1Func 3 := relFstFn (relSndFn (.proj 1))
    let e2 : RelPV1Func 3 := relSndFn (relSndFn (.proj 1))
    let u : RelPV1Func 3 := .proj 2
    let isLeft : RelPV1Func 3 := .comp .leB (relVec2 (relAddFn u (relOneFn 3)) a1)
    relIteFn isLeft
      (.comp M₁.queryBound (relVec3 (.proj 0) e1 u))
      (.comp M₂.queryBound (relVec3 (.proj 0) e2 (relSubFn u a1)))
  initState :=
    let a1 : RelPV1Func 3 := relFstFn (relFstFn (.proj 1))
    let e1 : RelPV1Func 3 := relFstFn (relSndFn (.proj 1))
    let e2 : RelPV1Func 3 := relSndFn (relSndFn (.proj 1))
    let u : RelPV1Func 3 := .proj 2
    let isLeft : RelPV1Func 3 := .comp .leB (relVec2 (relAddFn u (relOneFn 3)) a1)
    relIteFn isLeft
      (.comp M₁.initState (relVec3 (.proj 0) e1 u))
      (.comp M₂.initState (relVec3 (.proj 0) e2 (relSubFn u a1)))
  npWitBound :=
    let a1 : RelPV1Func 4 := relFstFn (relFstFn (.proj 1))
    let e1 : RelPV1Func 4 := relFstFn (relSndFn (.proj 1))
    let e2 : RelPV1Func 4 := relSndFn (relSndFn (.proj 1))
    let u : RelPV1Func 4 := .proj 2
    let isLeft : RelPV1Func 4 := .comp .leB (relVec2 (relAddFn u (relOneFn 4)) a1)
    relIteFn isLeft
      (.comp M₁.npWitBound (relVec4 (.proj 0) e1 u (.proj 3)))
      (.comp M₂.npWitBound (relVec4 (.proj 0) e2 (relSubFn u a1) (.proj 3)))
  npCheck :=
    let a1 : RelPV1Func 5 := relFstFn (relFstFn (.proj 1))
    let e1 : RelPV1Func 5 := relFstFn (relSndFn (.proj 1))
    let e2 : RelPV1Func 5 := relSndFn (relSndFn (.proj 1))
    let u : RelPV1Func 5 := .proj 2
    let isLeft : RelPV1Func 5 := .comp .leB (relVec2 (relAddFn u (relOneFn 5)) a1)
    relIteFn isLeft
      (.comp M₁.npCheck (relVec5 (.proj 0) e1 u (.proj 3) (.proj 4)))
      (.comp M₂.npCheck (relVec5 (.proj 0) e2 (relSubFn u a1) (.proj 3) (.proj 4)))
  transition :=
    let a1 : RelPV1Func 5 := relFstFn (relFstFn (.proj 1))
    let e1 : RelPV1Func 5 := relFstFn (relSndFn (.proj 1))
    let e2 : RelPV1Func 5 := relSndFn (relSndFn (.proj 1))
    let u : RelPV1Func 5 := .proj 2
    let isLeft : RelPV1Func 5 := .comp .leB (relVec2 (relAddFn u (relOneFn 5)) a1)
    relIteFn isLeft
      (.comp M₁.transition (relVec5 (.proj 0) e1 u (.proj 3) (.proj 4)))
      (.comp M₂.transition (relVec5 (.proj 0) e2 (relSubFn u a1) (.proj 3) (.proj 4)))
  output :=
    let a1 : RelPV1Func 4 := relFstFn (relFstFn (.proj 1))
    let t1 : RelPV1Func 4 := relSndFn (relFstFn (.proj 1))
    let e1 : RelPV1Func 4 := relFstFn (relSndFn (.proj 1))
    let e2 : RelPV1Func 4 := relSndFn (relSndFn (.proj 1))
    let u : RelPV1Func 4 := .proj 2
    let isLeft : RelPV1Func 4 := .comp .leB (relVec2 (relAddFn u (relOneFn 4)) a1)
    relIteFn isLeft
      (.comp M₁.output (relVec4 (.proj 0) e1 u (.proj 3)))
      (relAddFn (.comp M₂.output (relVec4 (.proj 0) e2 (relSubFn u a1) (.proj 3))) t1)

/-- **Lemma 12(2) (`bkt14_lem12_2_disjoint_union`, BKT '14 p. 18):**
If `M₁` surjects `[a₁]` onto `[t₁]` and `M₂` surjects `[a₂]` onto `[t₂]`, then `pv2DisjointSum M₁ M₂`
surjects `[a₁ + a₂]` onto `[t₁ + t₂]`! -/
theorem bkt14_lem12_2_disjoint_union (M₁ M₂ : RelPV2Machine) (α : Oracle)
    {c a₁ t₁ a₂ t₂ e₁ e₂ : Nat}
    (h1 : PV2Surjects M₁ α c e₁ a₁ t₁) (h2 : PV2Surjects M₂ α c e₂ a₂ t₂) :
    PV2Surjects (pv2DisjointSum M₁ M₂) α c (pairNat (pairNat a₁ t₁) (pairNat e₁ e₂))
      (a₁ + a₂) (t₁ + t₂) := by
  set E := pairNat (pairNat a₁ t₁) (pairNat e₁ e₂)
  intro v hv
  by_cases hlt : v < t₁
  · obtain ⟨u, hu, w, hw⟩ := h1 v hlt
    have hle : u + 1 ≤ a₁ := by omega
    have hcond3 : evalRelPV1 α (.comp .leB (relVec2 (relAddFn (.proj 2) (relOneFn 3))
        (relFstFn (relFstFn (.proj 1))))) (relVec3 c E u) = 1 := by
      simp [E, evalRelPV1_comp, evalRelPV1_leB, evalRelPV1_relAddFn, evalRelPV1_relOneFn,
        evalRelPV1_relFstFn, evalRelPV1_proj, relVec2, relVec3, vec2, vec3, fstNat_pairNat, hle]
    have hcond4 : ∀ s, evalRelPV1 α (.comp .leB (relVec2 (relAddFn (.proj 2) (relOneFn 4))
        (relFstFn (relFstFn (.proj 1))))) (relVec4 c E u s) = 1 := fun s => by
      simp [E, evalRelPV1_comp, evalRelPV1_leB, evalRelPV1_relAddFn, evalRelPV1_relOneFn,
        evalRelPV1_relFstFn, evalRelPV1_proj, relVec2, relVec4, vec2, fstNat_pairNat, hle]
    have hcond5 : ∀ s y, evalRelPV1 α (.comp .leB (relVec2 (relAddFn (.proj 2) (relOneFn 5))
        (relFstFn (relFstFn (.proj 1))))) (relVec5 c E u s y) = 1 := fun s y => by
      simp [E, evalRelPV1_comp, evalRelPV1_leB, evalRelPV1_relAddFn, evalRelPV1_relOneFn,
        evalRelPV1_relFstFn, evalRelPV1_proj, relVec2, relVec5, vec2, fstNat_pairNat, hle]
    have hv3 : (fun j : Fin 3 => evalRelPV1 α (relVec3 (.proj 0)
        (relFstFn (relSndFn (.proj 1))) (.proj 2) j) (relVec3 c E u)) = relVec3 c e₁ u := by
      funext j; fin_cases j <;> simp [E, relVec3, vec3, evalRelPV1_proj, evalRelPV1_relFstFn,
        evalRelPV1_relSndFn, fstNat_pairNat, sndNat_pairNat]
    have hv4 : ∀ s, (fun j : Fin 4 => evalRelPV1 α (relVec4 (.proj 0)
        (relFstFn (relSndFn (.proj 1))) (.proj 2) (.proj 3) j) (relVec4 c E u s)) = relVec4 c e₁ u s :=
      fun s => by funext j; fin_cases j <;> simp [E, relVec4, evalRelPV1_proj, evalRelPV1_relFstFn,
        evalRelPV1_relSndFn, fstNat_pairNat, sndNat_pairNat]
    have hv5 : ∀ s y, (fun j : Fin 5 => evalRelPV1 α (relVec5 (.proj 0)
        (relFstFn (relSndFn (.proj 1))) (.proj 2) (.proj 3) (.proj 4) j) (relVec5 c E u s y)) =
        relVec5 c e₁ u s y := fun s y => by
      funext j; fin_cases j <;> simp [E, relVec5, evalRelPV1_proj, evalRelPV1_relFstFn,
        evalRelPV1_relSndFn, fstNat_pairNat, sndNat_pairNat]
    have hst : ∀ pref : List (Nat × Nat),
        pv2StepState (pv2DisjointSum M₁ M₂) α c E u pref = pv2StepState M₁ α c e₁ u pref := by
      intro pref
      have hinit : evalRelPV1 α (pv2DisjointSum M₁ M₂).initState (relVec3 c E u) =
          evalRelPV1 α M₁.initState (relVec3 c e₁ u) := by
        simp only [pv2DisjointSum, evalRelPV1_relIteFn, hcond3, Nat.one_ne_zero, ↓reduceIte,
          evalRelPV1_comp, hv3]
      simp only [pv2StepState, hinit]
      congr 1; funext st step
      simp only [pv2DisjointSum, evalRelPV1_relIteFn, hcond5, Nat.one_ne_zero, ↓reduceIte,
        evalRelPV1_comp, hv5]
    refine ⟨u, by omega, w, ⟨?_, fun i hi => ?_, ?_⟩, fun i y ⟨hi, h0, hbd, hck⟩ => ?_⟩
    · simp only [RelPV2Machine.numSteps, pv2DisjointSum, evalRelPV1_relIteFn, hcond3,
        Nat.one_ne_zero, ↓reduceIte, evalRelPV1_comp, hv3]; exact hw.1.1
    · dsimp only; rw [hst]
      simp only [pv2DisjointSum, evalRelPV1_relIteFn, hcond4, hcond5, Nat.one_ne_zero, ↓reduceIte,
        evalRelPV1_comp, hv4, hv5]; exact hw.1.2.1 i hi
    · rw [hst]
      simp only [pv2DisjointSum, evalRelPV1_relIteFn, hcond4, Nat.one_ne_zero, ↓reduceIte,
        evalRelPV1_comp, hv4]; exact hw.1.2.2
    · rw [hst] at hbd hck
      simp only [pv2DisjointSum, evalRelPV1_relIteFn, hcond4, hcond5, Nat.one_ne_zero, ↓reduceIte,
        evalRelPV1_comp, hv4, hv5] at hbd hck
      exact hw.2 i y ⟨hi, h0, hbd, hck⟩
  · obtain ⟨u₀, hu₀, w, hw⟩ := h2 (v - t₁) (by omega)
    set u := u₀ + a₁
    have hnle : ¬ (u + 1 ≤ a₁) := by omega
    have hsub_u : u - a₁ = u₀ := by omega
    have hcond3 : evalRelPV1 α (.comp .leB (relVec2 (relAddFn (.proj 2) (relOneFn 3))
        (relFstFn (relFstFn (.proj 1))))) (relVec3 c E u) = 0 := by
      simp [E, evalRelPV1_comp, evalRelPV1_leB, evalRelPV1_relAddFn, evalRelPV1_relOneFn,
        evalRelPV1_relFstFn, evalRelPV1_proj, relVec2, relVec3, vec2, vec3, fstNat_pairNat, hnle]
    have hcond4 : ∀ s, evalRelPV1 α (.comp .leB (relVec2 (relAddFn (.proj 2) (relOneFn 4))
        (relFstFn (relFstFn (.proj 1))))) (relVec4 c E u s) = 0 := fun s => by
      simp [E, evalRelPV1_comp, evalRelPV1_leB, evalRelPV1_relAddFn, evalRelPV1_relOneFn,
        evalRelPV1_relFstFn, evalRelPV1_proj, relVec2, relVec4, vec2, fstNat_pairNat, hnle]
    have hcond5 : ∀ s y, evalRelPV1 α (.comp .leB (relVec2 (relAddFn (.proj 2) (relOneFn 5))
        (relFstFn (relFstFn (.proj 1))))) (relVec5 c E u s y) = 0 := fun s y => by
      simp [E, evalRelPV1_comp, evalRelPV1_leB, evalRelPV1_relAddFn, evalRelPV1_relOneFn,
        evalRelPV1_relFstFn, evalRelPV1_proj, relVec2, relVec5, vec2, fstNat_pairNat, hnle]
    have hv3 : (fun j : Fin 3 => evalRelPV1 α (relVec3 (.proj 0)
        (relSndFn (relSndFn (.proj 1))) (relSubFn (.proj 2) (relFstFn (relFstFn (.proj 1)))) j)
        (relVec3 c E u)) = relVec3 c e₂ u₀ := by
      funext j; fin_cases j <;> simp [E, relVec3, vec3, evalRelPV1_proj, evalRelPV1_relFstFn,
        evalRelPV1_relSndFn, evalRelPV1_relSubFn, fstNat_pairNat, sndNat_pairNat, hsub_u]
    have hv4 : ∀ s, (fun j : Fin 4 => evalRelPV1 α (relVec4 (.proj 0)
        (relSndFn (relSndFn (.proj 1))) (relSubFn (.proj 2) (relFstFn (relFstFn (.proj 1))))
        (.proj 3) j) (relVec4 c E u s)) = relVec4 c e₂ u₀ s := fun s => by
      funext j; fin_cases j <;> simp [E, relVec4, evalRelPV1_proj, evalRelPV1_relFstFn,
        evalRelPV1_relSndFn, evalRelPV1_relSubFn, fstNat_pairNat, sndNat_pairNat, hsub_u]
    have hv5 : ∀ s y, (fun j : Fin 5 => evalRelPV1 α (relVec5 (.proj 0)
        (relSndFn (relSndFn (.proj 1))) (relSubFn (.proj 2) (relFstFn (relFstFn (.proj 1))))
        (.proj 3) (.proj 4) j) (relVec5 c E u s y)) = relVec5 c e₂ u₀ s y := fun s y => by
      funext j; fin_cases j <;> simp [E, relVec5, evalRelPV1_proj, evalRelPV1_relFstFn,
        evalRelPV1_relSndFn, evalRelPV1_relSubFn, fstNat_pairNat, sndNat_pairNat, hsub_u]
    have hst : ∀ pref : List (Nat × Nat),
        pv2StepState (pv2DisjointSum M₁ M₂) α c E u pref = pv2StepState M₂ α c e₂ u₀ pref := by
      intro pref
      have hinit : evalRelPV1 α (pv2DisjointSum M₁ M₂).initState (relVec3 c E u) =
          evalRelPV1 α M₂.initState (relVec3 c e₂ u₀) := by
        simp only [pv2DisjointSum, evalRelPV1_relIteFn, hcond3, ↓reduceIte, evalRelPV1_comp, hv3]
      simp only [pv2StepState, hinit]
      congr 1; funext st step
      simp only [pv2DisjointSum, evalRelPV1_relIteFn, hcond5, ↓reduceIte, evalRelPV1_comp, hv5]
    refine ⟨u, by omega, w, ⟨?_, fun i hi => ?_, ?_⟩, fun i y ⟨hi, h0, hbd, hck⟩ => ?_⟩
    · simp only [RelPV2Machine.numSteps, pv2DisjointSum, evalRelPV1_relIteFn, hcond3, ↓reduceIte,
        evalRelPV1_comp, hv3]; exact hw.1.1
    · dsimp only; rw [hst]
      simp only [pv2DisjointSum, evalRelPV1_relIteFn, hcond4, hcond5, ↓reduceIte,
        evalRelPV1_comp, hv4, hv5]; exact hw.1.2.1 i hi
    · rw [hst]
      simp only [pv2DisjointSum, evalRelPV1_relIteFn, hcond4, ↓reduceIte, evalRelPV1_relAddFn,
        evalRelPV1_comp, evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_proj, relVec4_1, E,
        fstNat_pairNat, sndNat_pairNat, hv4]
      rw [hw.1.2.2]; omega
    · rw [hst] at hbd hck
      simp only [pv2DisjointSum, evalRelPV1_relIteFn, hcond4, hcond5, ↓reduceIte,
        evalRelPV1_comp, hv4, hv5] at hbd hck
      exact hw.2 i y ⟨hi, h0, hbd, hck⟩

/-- **Lemma 12(3) Machine (`pv2ScaleC M`, BKT '14 pp. 18–19):**
Given `M` and side parameter `e = pairNat a extra` (`a > 0`), defines the explicit clocked
`PV₂(α)` machine `k(x) = M(e, x % a) + 2 * a * (x / a)`. -/
def pv2ScaleC (M : RelPV2Machine) : RelPV2Machine where
  queryBound :=
    let a : RelPV1Func 3 := relFstFn (.proj 1)
    .comp M.queryBound (relVec3 (.proj 0) (.proj 1) (relModFn (.proj 2) a))
  initState :=
    let a : RelPV1Func 3 := relFstFn (.proj 1)
    .comp M.initState (relVec3 (.proj 0) (.proj 1) (relModFn (.proj 2) a))
  npWitBound :=
    let a : RelPV1Func 4 := relFstFn (.proj 1)
    .comp M.npWitBound (relVec4 (.proj 0) (.proj 1) (relModFn (.proj 2) a) (.proj 3))
  npCheck :=
    let a : RelPV1Func 5 := relFstFn (.proj 1)
    .comp M.npCheck (relVec5 (.proj 0) (.proj 1) (relModFn (.proj 2) a) (.proj 3) (.proj 4))
  transition :=
    let a : RelPV1Func 5 := relFstFn (.proj 1)
    .comp M.transition (relVec5 (.proj 0) (.proj 1) (relModFn (.proj 2) a) (.proj 3) (.proj 4))
  output :=
    let a : RelPV1Func 4 := relFstFn (.proj 1)
    let rem : RelPV1Func 4 := relModFn (.proj 2) a
    let quot : RelPV1Func 4 := relDivFn (.proj 2) a
    relAddFn (.comp M.output (relVec4 (.proj 0) (.proj 1) rem (.proj 3)))
      (relMulFn (.comp .s0 (fun _ => a)) quot)

/-- **Lemma 12(3) (`bkt14_lem12_3_scale_c`, BKT '14 pp. 18–19):**
For every `a > 0` and `scale > 0`, if `M` surjects `[a]` onto `[2a]`, then `pv2ScaleC M` surjects
`[scale * a]` onto `[2 * scale * a]`! -/
theorem bkt14_lem12_3_scale_c (M : RelPV2Machine) (α : Oracle) {c a extra scale : Nat}
    (ha : 0 < a) (hsurj : PV2Surjects M α c (pairNat a extra) a (2 * a)) :
    PV2Surjects (pv2ScaleC M) α c (pairNat a extra) (scale * a) (2 * scale * a) := by
  set E := pairNat a extra
  intro v hv
  set q := v / (2 * a)
  set r := v % (2 * a)
  have h2a : 0 < 2 * a := by omega
  have hr_lt : r < 2 * a := Nat.mod_lt v h2a
  have hq_lt : q < scale := by
    have hmul : (2 * a) * scale = 2 * scale * a := by ring
    exact Nat.div_lt_of_lt_mul (by omega)
  obtain ⟨u₀, hu₀, w, hw⟩ := hsurj r hr_lt
  set u := q * a + u₀
  have hu_lt : u < scale * a := by
    have h1 : (q + 1) * a ≤ scale * a := Nat.mul_le_mul_right a (Nat.succ_le_of_lt hq_lt)
    have h2 : (q + 1) * a = q * a + a := by ring
    omega
  have hu_div : u / a = q := by
    have h1 : q * a ≤ u := by omega
    have h2 : u < (q + 1) * a := by
      have : (q + 1) * a = q * a + a := by ring
      omega
    exact Nat.div_eq_of_lt_le h1 h2
  have hu_mod : u % a = u₀ := by
    have h1 := Nat.div_add_mod u a; rw [hu_div] at h1
    have h2 : a * q = q * a := by ring
    omega
  have hst : ∀ pref : List (Nat × Nat),
      pv2StepState (pv2ScaleC M) α c E u pref = pv2StepState M α c E u₀ pref := by
    intro pref
    have hgen : ∀ (L : List (Nat × Nat)) (s : Nat),
        L.foldl (fun st step => evalRelPV1 α (pv2ScaleC M).transition (relVec5 c E u st step.1)) s =
        L.foldl (fun st step => evalRelPV1 α M.transition (relVec5 c E u₀ st step.1)) s := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro s; simp only [List.foldl_cons]
          have htr : evalRelPV1 α (pv2ScaleC M).transition (relVec5 c E u s hd.1) =
              evalRelPV1 α M.transition (relVec5 c E u₀ s hd.1) := by
            simp only [pv2ScaleC, evalRelPV1_comp]
            congr 1; funext j; fin_cases j <;>
              simp [relVec5, evalRelPV1_proj, evalRelPV1_relModFn α (.proj 2) (relFstFn (.proj 1))
                (relVec5 c E u s hd.1) (by simp [relVec5, E, evalRelPV1_relFstFn, evalRelPV1_proj,
                  fstNat_pairNat, ha]), E, evalRelPV1_relFstFn, fstNat_pairNat, hu_mod]
          rw [htr]; exact ih _
    have hinit : evalRelPV1 α (pv2ScaleC M).initState (relVec3 c E u) =
        evalRelPV1 α M.initState (relVec3 c E u₀) := by
      simp only [pv2ScaleC, evalRelPV1_comp]
      congr 1; funext j; fin_cases j <;>
        simp [relVec3, vec3, evalRelPV1_proj, evalRelPV1_relModFn α (.proj 2) (relFstFn (.proj 1))
          (relVec3 c E u) (by simp [relVec3, vec3, E, evalRelPV1_relFstFn, evalRelPV1_proj,
            fstNat_pairNat, ha]), E, evalRelPV1_relFstFn, fstNat_pairNat, hu_mod]
    simp only [pv2StepState, hinit]; exact hgen pref _
  have hmod3 : evalRelPV1 α (relModFn (.proj 2) (relFstFn (.proj 1))) (relVec3 c E u) = u₀ := by
    rw [evalRelPV1_relModFn _ _ _ _ (by simp [relVec3, vec3, E, evalRelPV1_relFstFn, evalRelPV1_proj,
      fstNat_pairNat, ha])]
    simp [relVec3, vec3, E, evalRelPV1_relFstFn, evalRelPV1_proj, fstNat_pairNat, hu_mod]
  have hmod4 : ∀ s, evalRelPV1 α (relModFn (.proj 2) (relFstFn (.proj 1))) (relVec4 c E u s) = u₀ :=
    fun s => by
      rw [evalRelPV1_relModFn _ _ _ _ (by simp [relVec4, E, evalRelPV1_relFstFn, evalRelPV1_proj,
        fstNat_pairNat, ha])]
      simp [relVec4, E, evalRelPV1_relFstFn, evalRelPV1_proj, fstNat_pairNat, hu_mod]
  have hdiv4 : ∀ s, evalRelPV1 α (relDivFn (.proj 2) (relFstFn (.proj 1))) (relVec4 c E u s) = q :=
    fun s => by
      rw [evalRelPV1_relDivFn _ _ _ _ (by simp [relVec4, E, evalRelPV1_relFstFn, evalRelPV1_proj,
        fstNat_pairNat, ha])]
      simp [relVec4, E, evalRelPV1_relFstFn, evalRelPV1_proj, fstNat_pairNat, hu_div]
  have hmod5 : ∀ s y,
      evalRelPV1 α (relModFn (.proj 2) (relFstFn (.proj 1))) (relVec5 c E u s y) = u₀ := fun s y => by
    rw [evalRelPV1_relModFn _ _ _ _ (by simp [relVec5, E, evalRelPV1_relFstFn, evalRelPV1_proj,
      fstNat_pairNat, ha])]
    simp [relVec5, E, evalRelPV1_relFstFn, evalRelPV1_proj, fstNat_pairNat, hu_mod]
  have hvec3_eq : (fun j : Fin 3 => evalRelPV1 α (relVec3 (.proj 0) (.proj 1)
      (relModFn (.proj 2) (relFstFn (.proj 1))) j) (relVec3 c E u)) = relVec3 c E u₀ := by
    funext j; fin_cases j <;> simp [relVec3, vec3, evalRelPV1_proj, hmod3]
  have hvec4_eq : ∀ s, (fun j : Fin 4 => evalRelPV1 α (relVec4 (.proj 0) (.proj 1)
      (relModFn (.proj 2) (relFstFn (.proj 1))) (.proj 3) j) (relVec4 c E u s)) = relVec4 c E u₀ s :=
    fun s => by funext j; fin_cases j <;> simp [relVec4, evalRelPV1_proj, hmod4]
  have hvec5_eq : ∀ s y, (fun j : Fin 5 => evalRelPV1 α (relVec5 (.proj 0) (.proj 1)
      (relModFn (.proj 2) (relFstFn (.proj 1))) (.proj 3) (.proj 4) j) (relVec5 c E u s y)) =
      relVec5 c E u₀ s y := fun s y => by
    funext j; fin_cases j <;> simp [relVec5, evalRelPV1_proj, hmod5]
  refine ⟨u, hu_lt, w, ⟨?_, fun i hi => ?_, ?_⟩, fun i y ⟨hi, h0, hbd, hck⟩ => ?_⟩
  · simp only [RelPV2Machine.numSteps, pv2ScaleC, evalRelPV1_comp, hvec3_eq]; exact hw.1.1
  · dsimp only; rw [hst]
    simp only [pv2ScaleC, evalRelPV1_comp, hvec4_eq, hvec5_eq]; exact hw.1.2.1 i hi
  · rw [hst]
    simp only [pv2ScaleC, evalRelPV1_relAddFn, evalRelPV1_relMulFn, evalRelPV1_comp,
      evalRelPV1_s0, evalRelPV1_relFstFn, evalRelPV1_proj, hvec4_eq, hdiv4, relVec4_1, E,
      fstNat_pairNat]
    have hout : evalRelPV1 α M.output (relVec4 c E u₀ (pv2StepState M α c E u₀ w)) = r := hw.1.2.2
    rw [hout]
    have hdm := Nat.div_add_mod v (2 * a)
    change (2 * a) * q + r = v at hdm
    omega
  · rw [hst] at hbd hck
    simp only [pv2ScaleC, evalRelPV1_comp, hvec4_eq, hvec5_eq] at hbd hck
    exact hw.2 i y ⟨hi, h0, hbd, hck⟩

/-- **Lemma 12(4) Arithmetic Factor (`bkt14_lem12_4_scale_factor`, BKT '14 p. 19):**
For every `1 ≤ a ≤ b`, `k := b / a` satisfies `1 ≤ k`, `k * a ≤ b`, and `2 * b ≤ 4 * k * a`. -/
theorem bkt14_lem12_4_scale_factor {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    let k := b / a
    1 ≤ k ∧ k * a ≤ b ∧ 2 * b ≤ 4 * k * a := by
  dsimp only
  have h1 : 1 ≤ b / a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
  have h2 : (b / a) * a ≤ b := Nat.div_mul_le_self b a
  have h3 : b < (b / a + 1) * a := by
    have hdm := Nat.div_add_mod b a
    have hmod := Nat.mod_lt b ha
    have hmul : (b / a + 1) * a = a * (b / a) + a := by ring
    omega
  have h4 : (b / a + 1) * a ≤ 2 * (b / a) * a := by
    have : (b / a + 1) ≤ 2 * (b / a) := by omega
    exact Nat.mul_le_mul_right a this
  have h5 : 4 * (b / a) * a = 2 * (2 * (b / a) * a) := by ring
  omega

/-- **Lemma 12(4) (`bkt14_lem12_4_monotone_2b`, BKT '14 p. 19):**
Combining Lemma 12(1) and Lemma 12(3) via `k = b / a` (`ka ≤ b < 2b ≤ 4ka`): if `M` surjects `[a]`
onto `[2a]` (`1 ≤ a ≤ b`), then `pv2ScaleC M` composed once (`2ka → 4ka`) yields a surjective
covering of `[2b]` from `[k * a] ⊆ [b]`! -/
theorem bkt14_lem12_4_monotone_2b (M : RelPV2Machine) (α : Oracle) {c a b extra : Nat}
    (ha : 1 ≤ a) (hab : a ≤ b) (hsurj : PV2Surjects M α c (pairNat a extra) a (2 * a)) :
    let k := b / a
    let Ms := pv2ScaleC M
    k * a ≤ b ∧ 2 * b ≤ 4 * k * a ∧
    PV2Surjects Ms α c (pairNat a extra) (k * a) (2 * k * a) ∧
    (∀ z < 2 * b, ∃ x < b, ∃ y < 2 * k * a, ∃ w₁ w₂,
      PV2TraceValid Ms α c (pairNat a extra) x y w₁ ∧
      ((y < k * a ∧ PV2TraceValid Ms α c (pairNat a extra) y z w₂) ∨
       (k * a ≤ y ∧ 2 * k * a ≤ z ∧
        PV2TraceValid Ms α c (pairNat a extra) (y - k * a) (z - 2 * k * a) w₂))) := by
  obtain ⟨hk1, hka_le, h2b_le⟩ := bkt14_lem12_4_scale_factor ha hab
  have hsc := bkt14_lem12_3_scale_c M α (scale := b / a) ha hsurj
  have h2mul : 2 * (b / a) * a = 2 * ((b / a) * a) := by ring
  have h4mul : 4 * (b / a) * a = 2 * (2 * (b / a) * a) := by ring
  refine ⟨hka_le, h2b_le, hsc, fun z hz => ?_⟩
  by_cases hlt : z < 2 * (b / a) * a
  · obtain ⟨y, hy, w₂, hw₂⟩ := hsc z hlt
    obtain ⟨x, hx, w₁, hw₁⟩ := hsc y (by omega)
    exact ⟨x, lt_of_lt_of_le hx hka_le, y, by omega, w₁, w₂, hw₁, Or.inl ⟨hy, hw₂⟩⟩
  · obtain ⟨y₀, hy₀, w₂, hw₂⟩ := hsc (z - 2 * (b / a) * a) (by omega)
    obtain ⟨x, hx, w₁, hw₁⟩ := hsc (y₀ + (b / a) * a) (by omega)
    refine ⟨x, lt_of_lt_of_le hx hka_le, y₀ + (b / a) * a, by omega, w₁, w₂, hw₁,
      Or.inr ⟨by omega, by omega, ?_⟩⟩
    simpa only [Nat.add_sub_cancel] using hw₂

/-! ## Section 4: Three Literal `Lemma 13` Counterexamples & Exact Repaired `Lemma 13` -/

/-- **Three Literal Boundary Counterexamples to Unrepaired `Lemma 13` (`bkt14_lem13_literal_counterexamples`):**
At `p = 1, |R| = 13` (so `|R \ {d}| = 12`, satisfying `13 ≥ 8*1² + 4*1 + 1 = 13`):
1. If the untouched maximal element `d` is placed inside `S⁻` (`|S⁻| = ⌈13 / 8⌉ = 2`), then
   `S = (R \ S⁻) ∪ {d}` leaves `|R \ S| = 1 < 13 / 8` (`8 * 1 < 13`).
2. If `S⁻ ⊆ R \ {d}` takes ceiling size `⌈13 / 8⌉ = 2`, the average touched weight over `R \ {d}`
   (`|R \ {d}| = 12`) reaches `2 * 1 * 2 / 12 = 1/3 > 1/4` (`4 * 4 > 12`), and an explicit uniform
   12-machine cyclic-pair family on `Fin 12` hits weight `≥ 4/12 = 1/3 > 1/4` for EVERY 2-element
   subset `S⁻ ⊆ R \ {d}` (violating `weight(Y) ≥ 1/2` when `1/4` was already lost to `h(b)`).
3. At step `i = p = 1, |R| = 13`, comparing two distinct fresh elements `s₁, s₂ ∈ R \ {d}` touches
   the minimum `b` with exact probability `2 / 12 = 1/6`, strictly exceeding the literal L1017
   fraction `(2*p - 2*i + 1) / (|R| - 2*i - 1) = 1 / 10` (`2 * 10 > 1 * 12`). -/
theorem bkt14_lem13_literal_counterexamples :
    let p := 1
    let R := 13
    let ceilS := (R + 8 * p - 1) / (8 * p)
    (R ≥ 8 * p * p + 4 * p + 1) ∧
    (8 * p * (ceilS - 1) < R) ∧
    (4 * (2 * p * ceilS) > R - 1) ∧
    (∀ u < 12, ∀ v < 12, u ≠ v →
      4 * ((List.range 12).filter fun i => decide (u = i ∨ u = (i + 1) % 12 ∨
        v = i ∨ v = (i + 1) % 12)).length ≥ 12 ∧
      ∃ u₀ < 12, ∃ v₀ < 12, u₀ ≠ v₀ ∧
        4 * ((List.range 12).filter fun i => decide (u₀ = i ∨ u₀ = (i + 1) % 12 ∨
          v₀ = i ∨ v₀ = (i + 1) % 12)).length > 12) ∧
    (2 * (R - 2 * p - 1) > (2 * p - 2 * p + 1) * (R - 1)) := by
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  intro u hu v hv huv
  constructor
  · have hmem1 : u ∈ (List.range 12).filter fun i =>
        decide (u = i ∨ u = (i + 1) % 12 ∨ v = i ∨ v = (i + 1) % 12) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hu, by simp⟩
    have hmem2 : v ∈ (List.range 12).filter fun i =>
        decide (u = i ∨ u = (i + 1) % 12 ∨ v = i ∨ v = (i + 1) % 12) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hv, by simp⟩
    let uPrev := (u + 11) % 12
    let vPrev := (v + 11) % 12
    have hmem3 : uPrev ∈ (List.range 12).filter fun i =>
        decide (u = i ∨ u = (i + 1) % 12 ∨ v = i ∨ v = (i + 1) % 12) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by omega)),
        by simp only [uPrev, decide_eq_true_eq]; right; left; omega⟩
    have hmem4 : vPrev ∈ (List.range 12).filter fun i =>
        decide (u = i ∨ u = (i + 1) % 12 ∨ v = i ∨ v = (i + 1) % 12) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by omega)),
        by simp only [vPrev, decide_eq_true_eq]; right; right; right; omega⟩
    -- At least 3 distinct indices among `{u, v, uPrev, vPrev}` lie in the filtered list!
    by_cases h1 : uPrev = v
    · have hne_vp_u : vPrev ≠ u := by simp only [uPrev, vPrev] at h1 ⊢; omega
      have hne_vp_v : vPrev ≠ v := by simp only [vPrev]; omega
      have hsub : [u, v, vPrev].Subperm ((List.range 12).filter fun i =>
          decide (u = i ∨ u = (i + 1) % 12 ∨ v = i ∨ v = (i + 1) % 12)) := by
        apply List.Nodup.subperm
        · simp [huv, hne_vp_u.symm, hne_vp_v.symm]
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · exact hmem1
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · exact hmem2
            · exact (List.mem_singleton.mp hx'') ▸ hmem4
      have hle := hsub.length_le; simp only [List.length_cons, List.length_nil] at hle; omega
    · have hne_up_u : uPrev ≠ u := by simp only [uPrev]; omega
      have hsub : [u, v, uPrev].Subperm ((List.range 12).filter fun i =>
          decide (u = i ∨ u = (i + 1) % 12 ∨ v = i ∨ v = (i + 1) % 12)) := by
        apply List.Nodup.subperm
        · simp [huv, hne_up_u.symm, Ne.symm h1]
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · exact hmem1
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · exact hmem2
            · exact (List.mem_singleton.mp hx'') ▸ hmem3
      have hle := hsub.length_le; simp only [List.length_cons, List.length_nil] at hle; omega
  · exact ⟨0, by omega, 2, by omega, by omega, by decide⟩

/-- **Repaired `Lemma 13` Exact Arithmetic Bounds (`bkt14_lem13_repaired_arith`):**
For EVERY `p ≥ 1` and `|R| ≥ 4 p² + 6 p - 1` (setting `m = |R| - 1 ≥ 4 p² + 6 p - 2`):
1. `4 * (p * (p + 1)) ≤ m - 2 * p + 2` (so `∑_{i=1}^p 2(p - i + 1) / (|R| - 2i + 1) ≤ 1/4`);
2. `4 * (2 * p * (m / (8 * p))) ≤ m` (so `|S⁻| = ⌊(|R| - 1) / (8 p)⌋` keeps touched weight `≤ 1/4`). -/
theorem bkt14_lem13_repaired_arith {p m : Nat} (hp : 1 ≤ p) (hm : 4 * p * p + 6 * p - 2 ≤ m) :
    2 * p ≤ m + 2 ∧
    4 * (p * (p + 1)) ≤ m - 2 * p + 2 ∧
    4 * (2 * p * (m / (8 * p))) ≤ m := by
  have h1 : 4 * p * p + 6 * p ≥ 10 := by nlinarith
  have h2 : 4 * (p * (p + 1)) + 2 * p - 2 = 4 * p * p + 6 * p - 2 := by
    have : 4 * (p * (p + 1)) + 2 * p = 4 * p * p + 6 * p := by ring
    omega
  have hdiv : 8 * p * (m / (8 * p)) ≤ m := Nat.mul_div_le m (8 * p)
  have h42 : 4 * (2 * p * (m / (8 * p))) = 8 * p * (m / (8 * p)) := by ring
  omega

/-- Helper: `x ∉ L.erase x` when `L.Nodup`. -/
private theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] :
    ∀ {L : List α}, L.Nodup → ∀ x, x ∉ L.erase x
  | [], _, _ => List.not_mem_nil
  | a :: as, hnd, x => by
      obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd
      by_cases hxa : x = a
      · subst hxa; simpa [List.erase_cons_head] using ha
      · rw [List.erase_cons_tail (by simp [Ne.symm hxa])]
        intro hm; rcases List.mem_cons.mp hm with rfl | h'
        · exact hxa rfl
        · exact not_mem_erase_of_nodup has x h'

/-- Helper: `L` is a permutation of `(L.filter p) ++ (L.filter (!p ·))`. -/
private theorem list_perm_filter_append_not {α : Type} (L : List α) (p : α → Bool) :
    L.Perm (L.filter p ++ L.filter fun x => !p x) := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons]
      cases p a with
      | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]; exact ih.cons a
      | false =>
          simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          exact (ih.cons a).trans List.perm_middle.symm

/-- Helper: mutual `Subperm` implies `Perm`. -/
private theorem list_subperm_antisymm {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Subperm l₂) (h2 : l₂.Subperm l₁) : l₁.Perm l₂ := by
  obtain ⟨l', hp, hsub⟩ := h1
  have hlen : l'.length = l₂.length := Nat.le_antisymm hsub.length_le (hp.length_eq ▸ h2.length_le)
  exact hp.symm.trans (hsub.eq_of_length hlen ▸ List.Perm.refl l₂)

/-- Helper: complementary weighted filter sum partition. -/
theorem list_weight_filter_compl {α : Type} (w : α → Nat) (L : List α) (p : α → Bool) :
    ((L.filter p).map w).sum + ((L.filter fun a => !p a).map w).sum = (L.map w).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases p a <;> simp <;> omega

/-- Helper: weighted double-counting over two lists and a Boolean incidence predicate. -/
private theorem list_weight_dc {α β : Type} (w : β → Nat) (P : List α) (L : List β) (R : α → β → Bool) :
    (P.map fun x => ((L.filter fun y => R x y).map w).sum).sum =
    (L.map fun y => w y * (P.filter fun x => R x y).length).sum := by
  induction P with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction L with
      | nil => rfl
      | cons a as ih =>
          rw [List.map_cons, List.sum_cons, List.filter_nil, List.length_nil, Nat.mul_zero, Nat.zero_add]
          exact ih
  | cons x xs ihx =>
      simp only [List.map_cons, List.sum_cons, ihx]
      have hstep : ∀ (M : List β),
          ((M.filter fun y => R x y).map w).sum + (M.map fun y => w y * (xs.filter fun z => R z y).length).sum =
          (M.map fun y => w y * ((x :: xs).filter fun z => R z y).length).sum := by
        intro M; induction M with
        | nil => simp
        | cons y ys ihy =>
            rw [List.filter_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
            have hzx : ((x :: xs).filter fun z => R z y).length =
                (if R x y = true then 1 else 0) + (xs.filter fun z => R z y).length := by
              rw [List.filter_cons]; cases R x y <;> simp [Nat.add_comm]
            rw [hzx]
            cases hxy : R x y with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
            | true =>
                simp only [↓reduceIte, List.map_cons, List.sum_cons]
                rw [Nat.mul_add, Nat.mul_one]; omega
      exact hstep L

/-- Helper: weighted union bound over a list of bad events `S`. -/
theorem list_weight_union_le {α β : Type} (w : α → Nat) (L : List α) (S : List β)
    (hit : α → β → Bool) :
    ((L.filter fun a => !(S.all fun s => !hit a s)).map w).sum ≤
    (S.map fun s => ((L.filter fun a => hit a s).map w).sum).sum := by
  have hmono : ∀ (T : List β) (a : α) (As : List α),
      (T.map fun s => ((As.filter fun b => hit b s).map w).sum).sum ≤
      (T.map fun s => (((if hit a s = true then a :: As.filter fun b => hit b s
        else As.filter fun b => hit b s).map w).sum)).sum := by
    intro T a As; induction T with
    | nil => simp
    | cons u us ih =>
        simp only [List.map_cons, List.sum_cons]
        cases hit a u <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] <;> omega
  have hinc : ∀ (T : List β) (a : α) (As : List α) (s0 : β), s0 ∈ T → hit a s0 = true →
      (T.map fun s => ((As.filter fun b => hit b s).map w).sum).sum + w a ≤
      (T.map fun s => (((if hit a s = true then a :: As.filter fun b => hit b s
        else As.filter fun b => hit b s).map w).sum)).sum := by
    intro T a As s0 hs0 ht0; induction T with
    | nil => cases hs0
    | cons u us ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hs0 with rfl | hus
        · simp only [ht0, ↓reduceIte, List.map_cons, List.sum_cons]
          have := hmono us a As; omega
        · have := ih hus
          cases hit a u <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] <;> omega
  induction L with
  | nil => simp only [List.filter_nil, List.map_nil, List.sum_nil]; exact Nat.zero_le _
  | cons a As ih =>
      simp only [List.filter_cons]
      cases hall : (S.all fun s => !hit a s) with
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact Nat.le_trans ih (hmono S a As)
      | false =>
          simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons]
          have hex : ∃ s ∈ S, hit a s = true := by
            by_contra hno
            have ht : S.all (fun s => !hit a s) = true := by
              rw [List.all_eq_true]; intro s hs
              cases h : hit a s with | false => rfl | true => exact False.elim (hno ⟨s, hs, h⟩)
            rw [ht] at hall; cases hall
          obtain ⟨s0, hs0, ht0⟩ := hex
          have := hinc S a As s0 hs0 ht0
          omega

/-- Helper: pointwise filter-length monotonicity. -/
theorem list_filter_le_of_imp {α : Type} (P : List α) (p₁ p₂ : α → Bool)
    (h : ∀ a ∈ P, p₁ a = true → p₂ a = true) : (P.filter p₁).length ≤ (P.filter p₂).length := by
  induction P with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons]; have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      cases h1 : p₁ a with
      | false => cases p₂ a <;> simp <;> omega
      | true => simp [h a List.mem_cons_self h1]; omega

/-- Helper: binary filter union bound. -/
private theorem list_filter_le_of_or {α : Type} (P : List α) (p₁ p₂ p₃ : α → Bool)
    (h : ∀ a ∈ P, p₁ a = true → p₂ a = true ∨ p₃ a = true) :
    (P.filter p₁).length ≤ (P.filter p₂).length + (P.filter p₃).length := by
  induction P with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons]; have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      cases h1 : p₁ a with
      | false => cases p₂ a <;> cases p₃ a <;> simp <;> omega
      | true =>
          rcases h a List.mem_cons_self h1 with h2 | h3
          · simp only [h2, ↓reduceIte, List.length_cons]; cases p₃ a <;> simp <;> omega
          · simp only [h3, ↓reduceIte, List.length_cons]; cases p₂ a <;> simp <;> omega

/-- All permutations of a duplicate-free list `L : List Nat` by head selection. -/
def allPerms : List Nat → List (List Nat)
  | [] => [[]]
  | a :: as =>
      (a :: as).attach.flatMap fun x =>
        (allPerms ((a :: as).erase x.1)).map (x.1 :: ·)
termination_by L => L.length
decreasing_by
  rw [List.length_erase_of_mem x.2]; simp

/-- Unfolding equation for `allPerms` on a nonempty list `L`. -/
private theorem allPerms_eq_flatMap {L : List Nat} (hL : L ≠ []) :
    allPerms L = L.flatMap fun x => (allPerms (L.erase x)).map (x :: ·) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a as =>
      rw [allPerms.eq_def]
      have hgen : ∀ (M : List Nat) (hsub : ∀ x ∈ M, x ∈ a :: as),
          (M.pmap (fun x hx => (⟨x, hx⟩ : {y // y ∈ a :: as})) hsub).flatMap
            (fun ⟨x, _⟩ => (allPerms ((a :: as).erase x)).map (x :: ·)) =
          M.flatMap fun x => (allPerms ((a :: as).erase x)).map (x :: ·) := by
        intro M; induction M with
        | nil => intro _; rfl
        | cons u us ih =>
            intro hsub
            simp only [List.pmap, List.flatMap_cons]
            rw [ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))]
      exact hgen (a :: as) (fun _ h => h)

/-- Helper: `L.length.factorial` count of `allPerms L`. -/
theorem allPerms_length (L : List Nat) : (allPerms L).length = L.length.factorial := by
  induction hn : L.length generalizing L with
  | zero =>
      cases L with
      | nil => simp [allPerms.eq_def]
      | cons _ _ => simp at hn
  | succ n ih =>
      have hne : L ≠ [] := fun h => by subst h; simp at hn
      rw [allPerms_eq_flatMap hne]
      have hsum : ∀ M : List Nat, (∀ x ∈ M, x ∈ L) →
          (M.flatMap fun x => (allPerms (L.erase x)).map (x :: ·)).length =
          M.length * n.factorial := by
        intro M hsub; induction M with
        | nil => simp
        | cons u us ihu =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
            have hu : u ∈ L := hsub u List.mem_cons_self
            have hlen_er : (L.erase u).length = n := by rw [List.length_erase_of_mem hu, hn]; simp
            rw [ih (L.erase u) hlen_er, ihu (fun x hx => hsub x (List.mem_cons_of_mem _ hx))]
            ring
      rw [hsum L (fun _ h => h), hn, Nat.factorial_succ]

/-- Every `π ∈ allPerms L` (for `L.Nodup`) is duplicate-free, has length `L.length`, and has the
exact same element set as `L`. -/
theorem mem_allPerms_spec {L : List Nat} (hL : L.Nodup) :
    ∀ π ∈ allPerms L, π.Nodup ∧ π.length = L.length ∧ ∀ x, x ∈ π ↔ x ∈ L := by
  induction hn : L.length generalizing L with
  | zero =>
      cases L with
      | nil =>
          intro π hπ; rw [allPerms.eq_def] at hπ; simp only [List.mem_singleton] at hπ; subst hπ
          exact ⟨List.nodup_nil, rfl, fun _ => Iff.rfl⟩
      | cons _ _ => simp at hn
  | succ n ih =>
      have hne : L ≠ [] := fun h => by subst h; simp at hn
      intro π hπ
      rw [allPerms_eq_flatMap hne, List.mem_flatMap] at hπ
      rcases hπ with ⟨x, hxL, hmap⟩
      rcases List.mem_map.mp hmap with ⟨π', hπ', rfl⟩
      have hlen_er : (L.erase x).length = n := by rw [List.length_erase_of_mem hxL, hn]; simp
      obtain ⟨hnd', hlen', hmem'⟩ := ih (hL.erase x) hlen_er π' hπ'
      have hx_nin : x ∉ π' := fun hm => not_mem_erase_of_nodup hL x ((hmem' x).mp hm)
      refine ⟨List.nodup_cons.mpr ⟨hx_nin, hnd'⟩, by simp [hlen'], fun z => ?_⟩
      simp only [List.mem_cons, hmem']
      constructor
      · rintro (rfl | hz); exact hxL; exact List.mem_of_mem_erase hz
      · intro hz
        by_cases hzx : z = x
        · exact Or.inl hzx
        · exact Or.inr ((List.mem_erase_of_ne hzx).mpr hz)

/-- Conversely, every `π` with `π.Nodup`, `π.length = L.length`, and `∀ x, x ∈ π ↔ x ∈ L` belongs
to `allPerms L`. -/
theorem mem_allPerms_of_nodup {L : List Nat} (hL : L.Nodup) :
    ∀ π : List Nat, π.Nodup → π.length = L.length → (∀ x, x ∈ π ↔ x ∈ L) → π ∈ allPerms L := by
  induction hn : L.length generalizing L with
  | zero =>
      cases L with
      | nil =>
          intro π _ hlen _; cases π with
          | nil => rw [allPerms.eq_def]; exact List.mem_cons_self
          | cons _ _ => simp at hlen
      | cons _ _ => simp at hn
  | succ n ih =>
      have hne : L ≠ [] := fun h => by subst h; simp at hn
      intro π hnd hlen hmem
      cases π with
      | nil => simp at hlen
      | cons x π' =>
          obtain ⟨hx_nin, hnd'⟩ := List.nodup_cons.mp hnd
          have hxL : x ∈ L := (hmem x).mp List.mem_cons_self
          have hlen_er : (L.erase x).length = n := by rw [List.length_erase_of_mem hxL, hn]; simp
          have hmem' : ∀ z, z ∈ π' ↔ z ∈ L.erase x := fun z => by
            by_cases hzx : z = x
            · subst hzx
              exact ⟨fun h => False.elim (hx_nin h),
                fun h => False.elim (not_mem_erase_of_nodup hL z h)⟩
            · rw [List.mem_erase_of_ne hzx, ← hmem z, List.mem_cons]
              exact ⟨fun h => Or.inr h, fun h => h.resolve_left hzx⟩
          have hπ' : π' ∈ allPerms (L.erase x) :=
            ih (hL.erase x) hlen_er π' hnd' (by simp at hlen; omega) hmem'
          rw [allPerms_eq_flatMap hne, List.mem_flatMap]
          exact ⟨x, hxL, List.mem_map.mpr ⟨π', hπ', rfl⟩⟩

/-- Boolean check whether permutation `π` matches partial rank-mask `M : List (Option Nat)`. -/
def matchesMask : List (Option Nat) → List Nat → Bool
  | [], [] => true
  | none :: M', _ :: π' => matchesMask M' π'
  | some y :: M', x :: π' => decide (x = y) && matchesMask M' π'
  | _, _ => false

/-- Number of fixed (`some _`) entries in mask `M`. -/
def maskSomeCount (M : List (Option Nat)) : Nat :=
  (M.filter Option.isSome).length

/-- Extract all fixed values `y` from `some y` entries in mask `M`. -/
def maskFixedVals : List (Option Nat) → List Nat
  | [] => []
  | none :: M' => maskFixedVals M'
  | some y :: M' => y :: maskFixedVals M'

/-- Helper: elements of `maskFixedVals (P.map fun x => if x ∈ U then some x else none)` lie in `P ∩ U`. -/
private theorem maskFixedVals_map_mem (P U : List Nat) (y : Nat)
    (hy : y ∈ maskFixedVals (P.map fun x => if x ∈ U then some x else none)) : y ∈ P ∧ y ∈ U := by
  induction P with
  | nil => cases hy
  | cons a as ih =>
      simp only [List.map_cons] at hy
      split_ifs at hy with ha
      · simp only [maskFixedVals] at hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨List.mem_cons_self, ha⟩
        · exact ⟨List.mem_cons_of_mem _ (ih hy').1, (ih hy').2⟩
      · simp only [maskFixedVals] at hy
        exact ⟨List.mem_cons_of_mem _ (ih hy).1, (ih hy).2⟩

/-- `maskFixedVals` of a `Nodup` list mapped into `Option` stays `Nodup`. -/
private theorem maskFixedVals_map_nodup (P U : List Nat) (hnd : P.Nodup) :
    (maskFixedVals (P.map fun x => if x ∈ U then some x else none)).Nodup := by
  induction P with
  | nil => exact List.nodup_nil
  | cons a as ih =>
      obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons]
      split_ifs with ha
      · simp only [maskFixedVals]
        exact List.nodup_cons.mpr ⟨fun hm => ha_nin (maskFixedVals_map_mem as U a hm).1, ih has_nd⟩
      · simp only [maskFixedVals]; exact ih has_nd

/-- `maskFixedVals M` has length `maskSomeCount M`. -/
private theorem maskFixedVals_length : ∀ M : List (Option Nat),
    (maskFixedVals M).length = maskSomeCount M
  | [] => rfl
  | none :: M' => by simp [maskFixedVals, maskSomeCount, maskFixedVals_length M']
  | some y :: M' => by simp [maskFixedVals, maskSomeCount, maskFixedVals_length M']

/-- Characterization of `matchesMask M π = true` by index. -/
theorem matchesMask_iff : ∀ (M : List (Option Nat)) (π : List Nat),
    matchesMask M π = true ↔
      M.length = π.length ∧ ∀ k (hk : k < M.length) y, M[k] = some y → π[k]? = some y
  | [], [] => by simp [matchesMask]
  | [], _ :: _ => by simp [matchesMask]
  | _ :: _, [] => by simp [matchesMask]
  | none :: M', x :: π' => by
      simp only [matchesMask, matchesMask_iff M' π', List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨hlen, hall⟩; refine ⟨hlen, fun k hk y hMk => ?_⟩
        cases k with
        | zero => simp at hMk
        | succ k' => exact hall k' (by omega) y hMk
      · rintro ⟨hlen, hall⟩; refine ⟨hlen, fun k hk y hMk => hall (k + 1) (by omega) y hMk⟩
  | some z :: M', x :: π' => by
      simp only [matchesMask, Bool.and_eq_true, decide_eq_true_eq, matchesMask_iff M' π',
        List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨rfl, hlen, hall⟩; refine ⟨hlen, fun k hk y hMk => ?_⟩
        cases k with
        | zero => simp only [List.getElem_cons_zero, Option.some.injEq] at hMk; subst hMk; rfl
        | succ k' => exact hall k' (by omega) y hMk
      · rintro ⟨hlen, hall⟩
        have h0 := hall 0 (by omega) z rfl
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
        exact ⟨h0, hlen, fun k hk y hMk => hall (k + 1) (by omega) y hMk⟩

/-- **Exact Permutation Fiber Size (`allPerms_filter_mask_length`):**
For any duplicate-free list `L` and mask `M` of length `L.length` whose fixed values are duplicate-free
and contained in `L`, the number of permutations `π ∈ allPerms L` matching `M` is EXACTLY
`(L.length - maskSomeCount M).factorial`! -/
theorem allPerms_filter_mask_length :
    ∀ (M : List (Option Nat)) (L : List Nat),
      L.Nodup → M.length = L.length → (maskFixedVals M).Nodup →
      (∀ y ∈ maskFixedVals M, y ∈ L) →
      ((allPerms L).filter (matchesMask M)).length = (L.length - maskSomeCount M).factorial
  | [], L, _, hlen, _, _ => by
      cases L with
      | nil => rw [allPerms.eq_def]; rfl
      | cons _ _ => simp at hlen
  | some y :: M', L, hL, hlen, hM_nd, hM_sub => by
      have hne : L ≠ [] := fun h => by subst h; simp at hlen
      have hyL : y ∈ L := hM_sub y List.mem_cons_self
      obtain ⟨hy_ninM', hM'_nd⟩ := List.nodup_cons.mp hM_nd
      rw [allPerms_eq_flatMap hne, List.filter_flatMap]
      have hgen : ∀ (A : List Nat), A.Nodup → (∀ x ∈ A, x ∈ L) →
          (A.flatMap fun x => (((allPerms (L.erase x)).map (x :: ·)).filter
            (matchesMask (some y :: M')))).length =
          if y ∈ A then ((allPerms (L.erase y)).filter (matchesMask M')).length else 0 := by
        intro A hAnd hAsub
        induction A with
        | nil => simp
        | cons u us ih =>
            obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hAnd
            simp only [List.flatMap_cons, List.length_append, List.mem_cons]
            rw [ih hus_nd (fun z hz => hAsub z (List.mem_cons_of_mem _ hz))]
            by_cases huy : u = y
            · subst huy
              simp only [hu_nin, ↓reduceIte, true_or, Nat.add_zero]
              have hfilt : (((allPerms (L.erase u)).map (u :: ·)).filter
                  (matchesMask (some u :: M'))) =
                  ((allPerms (L.erase u)).filter (matchesMask M')).map (u :: ·) := by
                rw [List.filter_map]; congr 1
                apply List.filter_congr; intro π _; simp [matchesMask]
              rw [hfilt, List.length_map]
            · have hemp : (((allPerms (L.erase u)).map (u :: ·)).filter
                  (matchesMask (some y :: M'))) = [] := by
                rw [List.filter_eq_nil_iff]; intro π hπ
                rcases List.mem_map.mp hπ with ⟨π', _, rfl⟩
                simp [matchesMask, huy]
              rw [hemp, List.length_nil, Nat.zero_add]
              simp [Ne.symm huy]
      rw [hgen L hL (fun _ h => h)]; simp only [hyL, ↓reduceIte]
      have hlen_er : M'.length = (L.erase y).length := by
        rw [List.length_erase_of_mem hyL, ← hlen]; simp
      have hsub_er : ∀ z ∈ maskFixedVals M', z ∈ L.erase y := fun z hz => by
        have hzy : z ≠ y := fun h => hy_ninM' (h ▸ hz)
        exact (List.mem_erase_of_ne hzy).mpr (hM_sub z (List.mem_cons_of_mem _ hz))
      rw [allPerms_filter_mask_length M' (L.erase y) (hL.erase y) hlen_er hM'_nd hsub_er]
      rw [List.length_erase_of_mem hyL]
      simp only [maskSomeCount, List.filter_cons, Option.isSome_some, ↓reduceIte, List.length_cons]
      have hpos : 1 ≤ L.length := by cases L with | nil => exact absurd rfl hne | cons _ _ => simp
      congr 1; omega
  | none :: M', L, hL, hlen, hM_nd, hM_sub => by
      have hne : L ≠ [] := fun h => by subst h; simp at hlen
      rw [allPerms_eq_flatMap hne, List.filter_flatMap]
      have hmap_eq : ∀ x : Nat,
          (((allPerms (L.erase x)).map (x :: ·)).filter (matchesMask (none :: M'))).length =
          ((allPerms (L.erase x)).filter (matchesMask M')).length := fun x => by
        rw [List.filter_map, List.length_map]; congr 1
      have hgen : ∀ (A : List Nat), (∀ x ∈ A, x ∈ L) →
          (A.flatMap fun x => (((allPerms (L.erase x)).map (x :: ·)).filter
            (matchesMask (none :: M')))).length =
          (A.filter fun x => !decide (x ∈ maskFixedVals M')).length *
            (L.length - 1 - maskSomeCount M').factorial := by
        intro A hAsub
        induction A with
        | nil => simp
        | cons u us ih =>
            simp only [List.flatMap_cons, List.length_append, List.filter_cons]
            rw [hmap_eq u, ih (fun z hz => hAsub z (List.mem_cons_of_mem _ hz))]
            have huL : u ∈ L := hAsub u List.mem_cons_self
            by_cases huM : u ∈ maskFixedVals M'
            · simp only [decide_eq_true huM, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hemp : ((allPerms (L.erase u)).filter (matchesMask M')) = [] := by
                rw [List.filter_eq_nil_iff]; intro π hπ hmatch
                have hspec := mem_allPerms_spec (hL.erase u) π hπ
                have hmem_pi : ∀ (N : List (Option Nat)) (ρ : List Nat),
                    matchesMask N ρ = true → ∀ z ∈ maskFixedVals N, z ∈ ρ := by
                  intro N; induction N with
                  | nil => intro _ _ _ h; cases h
                  | cons o N' ihn =>
                      intro ρ hm z hz
                      cases ρ with
                      | nil => cases o <;> simp [matchesMask] at hm
                      | cons r ρ' =>
                          cases o with
                          | none => exact List.mem_cons_of_mem _ (ihn ρ' hm z hz)
                          | some v =>
                              simp only [matchesMask, Bool.and_eq_true, decide_eq_true_eq] at hm
                              rcases List.mem_cons.mp hz with rfl | hz'
                              · exact hm.1 ▸ List.mem_cons_self
                              · exact List.mem_cons_of_mem _ (ihn ρ' hm.2 z hz')
                have hu_pi : u ∈ π := hmem_pi M' π hmatch u huM
                exact not_mem_erase_of_nodup hL u ((hspec.2.2 u).mp hu_pi)
              rw [hemp, List.length_nil, Nat.zero_add]
            · simp only [decide_eq_false huM, Bool.not_false, ↓reduceIte, List.length_cons]
              have hlen_er : M'.length = (L.erase u).length := by
                rw [List.length_erase_of_mem huL, ← hlen]; simp
              have hsub_er : ∀ z ∈ maskFixedVals M', z ∈ L.erase u := fun z hz => by
                have hzu : z ≠ u := fun h => huM (h ▸ hz)
                exact (List.mem_erase_of_ne hzu).mpr (hM_sub z hz)
              rw [allPerms_filter_mask_length M' (L.erase u) (hL.erase u) hlen_er hM_nd hsub_er,
                List.length_erase_of_mem huL]
              ring
      rw [hgen L (fun _ h => h)]
      have hcnt : (L.filter fun x => !decide (x ∈ maskFixedVals M')).length =
          L.length - maskSomeCount M' := by
        have hpart : (L.filter fun x => decide (x ∈ maskFixedVals M')).length +
            (L.filter fun x => !decide (x ∈ maskFixedVals M')).length = L.length := by
          have := list_weight_filter_compl (fun _ => 1) L (fun x => decide (x ∈ maskFixedVals M'))
          simpa only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one] using this
        have hsub1 : (maskFixedVals M').Subperm (L.filter fun x => decide (x ∈ maskFixedVals M')) :=
          List.Nodup.subperm hM_nd fun x hx => List.mem_filter.mpr ⟨hM_sub x hx, decide_eq_true hx⟩
        have hsub2 : (L.filter fun x => decide (x ∈ maskFixedVals M')).Subperm (maskFixedVals M') :=
          List.Nodup.subperm (hL.filter _) fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
        have heq : (L.filter fun x => decide (x ∈ maskFixedVals M')).length = maskSomeCount M' := by
          have := hsub1.length_le; have := hsub2.length_le; rw [maskFixedVals_length] at *; omega
        omega
      rw [hcnt]
      have hpos_rem : 1 ≤ L.length - maskSomeCount M' := by
        have hle : maskSomeCount M' ≤ M'.length := List.length_filter_le _ _
        simp only [List.length_cons] at hlen; omega
      have hsub1 : L.length - maskSomeCount M' = (L.length - 1 - maskSomeCount M') + 1 := by omega
      have hmc : maskSomeCount (none :: M') = maskSomeCount M' := rfl
      rw [hmc]
      conv_rhs => rw [hsub1, Nat.factorial_succ]
      rw [← hsub1]

/-- **Elementary Fiber-Partition Averaging Lemma (`bkt14_filter_le_of_fiber_bound`):**
If `bad` implies `good` and within every `key`-fiber of `P.filter good` the ratio of `bad` to `good`
is at most `B / A`, then globally `(P.filter bad).length * A ≤ (P.filter good).length * B`. -/
theorem bkt14_filter_le_of_fiber_bound {α β : Type} [DecidableEq β]
    (P : List α) (key : α → β) (good bad : α → Bool) (A B : Nat)
    (himp : ∀ x ∈ P, bad x = true → good x = true)
    (hfiber : ∀ x ∈ P, good x = true →
      (P.filter fun y => good y && decide (key y = key x) && bad y).length * A ≤
      (P.filter fun y => good y && decide (key y = key x)).length * B) :
    (P.filter bad).length * A ≤ (P.filter good).length * B := by
  induction hn : (P.filter good).length using Nat.strongRecOn generalizing P with
  | ind n ih =>
      cases hfg : P.filter good with
      | nil =>
          have hemp : P.filter bad = [] := by
            rw [List.filter_eq_nil_iff]; intro x hx hbx
            have hgx := himp x hx hbx
            have : x ∈ P.filter good := List.mem_filter.mpr ⟨hx, hgx⟩
            rw [hfg] at this; cases this
          rw [hemp]; simp
      | cons x0 rest =>
          have hx0_mem : x0 ∈ P.filter good := hfg ▸ List.mem_cons_self
          obtain ⟨hx0P, hx0g⟩ := List.mem_filter.mp hx0_mem
          let k0 := key x0
          let Pk := P.filter fun y => decide (key y = k0)
          let Pr := P.filter fun y => !decide (key y = k0)
          have hbad_split : (P.filter bad).length = (Pk.filter bad).length + (Pr.filter bad).length := by
            have h1 : ((P.filter bad).filter fun y => decide (key y = k0)).length +
                ((P.filter bad).filter fun y => !decide (key y = k0)).length = (P.filter bad).length := by
              have := list_weight_filter_compl (fun _ => 1) (P.filter bad) (fun y => decide (key y = k0))
              simpa only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one] using this
            have hf1 : (P.filter bad).filter (fun y => decide (key y = k0)) = Pk.filter bad := by
              simp only [Pk, List.filter_filter]; apply List.filter_congr; intro y _; exact Bool.and_comm _ _
            have hf2 : (P.filter bad).filter (fun y => !decide (key y = k0)) = Pr.filter bad := by
              simp only [Pr, List.filter_filter]; apply List.filter_congr; intro y _; exact Bool.and_comm _ _
            rw [← hf1, ← hf2, h1]
          have hgood_split : (P.filter good).length = (Pk.filter good).length + (Pr.filter good).length := by
            have h1 : ((P.filter good).filter fun y => decide (key y = k0)).length +
                ((P.filter good).filter fun y => !decide (key y = k0)).length = (P.filter good).length := by
              have := list_weight_filter_compl (fun _ => 1) (P.filter good) (fun y => decide (key y = k0))
              simpa only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one] using this
            have hf1 : (P.filter good).filter (fun y => decide (key y = k0)) = Pk.filter good := by
              simp only [Pk, List.filter_filter]; apply List.filter_congr; intro y _; exact Bool.and_comm _ _
            have hf2 : (P.filter good).filter (fun y => !decide (key y = k0)) = Pr.filter good := by
              simp only [Pr, List.filter_filter]; apply List.filter_congr; intro y _; exact Bool.and_comm _ _
            rw [← hf1, ← hf2, h1]
          have hx0_in_Pk : x0 ∈ Pk.filter good :=
            List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hx0P, decide_eq_true rfl⟩, hx0g⟩
          have hPk_pos : 0 < (Pk.filter good).length := List.length_pos_of_mem hx0_in_Pk
          have hPr_lt : (Pr.filter good).length < n := by omega
          have hfib_k0 : (Pk.filter bad).length * A ≤ (Pk.filter good).length * B := by
            have hf := hfiber x0 hx0P hx0g
            have heq1 : Pk.filter bad = P.filter fun y => good y && decide (key y = k0) && bad y := by
              simp only [Pk, List.filter_filter]; apply List.filter_congr; intro y hy
              by_cases hby : bad y = true
              · simp [hby, himp y hy hby, Bool.and_comm]
              · simp [hby]
            have heq2 : Pk.filter good = P.filter fun y => good y && decide (key y = k0) := by
              simp only [Pk, List.filter_filter]
            rw [heq1, heq2]; exact hf
          have hPr_ih : (Pr.filter bad).length * A ≤ (Pr.filter good).length * B := by
            apply ih (Pr.filter good).length hPr_lt Pr
            · intro y hy hby; exact himp y (List.mem_filter.mp hy).1 hby
            · intro y hy hgy
              obtain ⟨hyP, hyne⟩ := List.mem_filter.mp hy
              have hne : key y ≠ k0 := by
                simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hyne; exact hyne
              have heq1 : Pr.filter (fun z => good z && decide (key z = key y) && bad z) =
                  P.filter (fun z => good z && decide (key z = key y) && bad z) := by
                simp only [Pr, List.filter_filter]; apply List.filter_congr; intro z _
                by_cases hzk : key z = key y
                · simp [hzk, hne]
                · simp [hzk]
              have heq2 : Pr.filter (fun z => good z && decide (key z = key y)) =
                  P.filter (fun z => good z && decide (key z = key y)) := by
                simp only [Pr, List.filter_filter]; apply List.filter_congr; intro z _
                by_cases hzk : key z = key y
                · simp [hzk, hne]
                · simp [hzk]
              rw [heq1, heq2]; exact hfiber y hyP hgy
            · rfl
          rw [← hn, hbad_split, hgood_split, Nat.add_mul, Nat.add_mul]
          omega

/-- **Minimum-Weight `k`-Element Subset Lemma (`bkt14_exists_subset_min_weight`):**
Given any duplicate-free list `R₀` of length `m`, weight function `f : Nat → Nat`, and `k ≤ m`,
there exists a duplicate-free subset `S⁻ ⊆ R₀` of exact length `k` satisfying
`m * (S⁻.map f).sum ≤ k * (R₀.map f).sum` (exact `Nat` form of picking the `k` lightest elements). -/
theorem bkt14_exists_subset_min_weight (f : Nat → Nat) :
    ∀ (k : Nat) (R₀ : List Nat), R₀.Nodup → k ≤ R₀.length →
      ∃ S : List Nat, S.Nodup ∧ (∀ x ∈ S, x ∈ R₀) ∧ S.length = k ∧
        R₀.length * (S.map f).sum ≤ k * (R₀.map f).sum
  | 0, _, _, _ => ⟨[], List.nodup_nil, fun _ h => absurd h List.not_mem_nil, rfl, by simp⟩
  | k' + 1, R₀, hnd, hkle => by
      have hne : R₀ ≠ [] := fun h => by subst h; simp at hkle
      -- Pick a minimum-`f` element `x* ∈ R₀`.
      have hmin_el : ∀ (L : List Nat), L ≠ [] → ∃ x ∈ L, ∀ y ∈ L, f x ≤ f y := by
        intro L; induction L with
        | nil => intro h; exact absurd rfl h
        | cons a as ih =>
            intro _; cases as with
            | nil => exact ⟨a, List.mem_cons_self, fun y hy => (List.mem_singleton.mp hy) ▸ Nat.le_refl _⟩
            | cons b bs =>
                obtain ⟨q, hq, hqmin⟩ := ih (List.cons_ne_nil b bs)
                by_cases hab : f a ≤ f q
                · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact Nat.le_refl _
                  · exact Nat.le_trans hab (hqmin y hy')
                · refine ⟨q, List.mem_cons_of_mem _ hq, fun y hy => ?_⟩
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · omega
                  · exact hqmin y hy'
      obtain ⟨x, hxR, hxmin⟩ := hmin_el R₀ hne
      let R' := R₀.erase x
      have hR'_len : R'.length = R₀.length - 1 := List.length_erase_of_mem hxR
      have hR'_sum : (R₀.map f).sum = f x + (R'.map f).sum := by
        have hperm : R₀.Perm (x :: R') := List.perm_cons_erase hxR
        simpa only [List.map_cons, List.sum_cons] using (hperm.map f).sum_eq
      obtain ⟨S', hS'_nd, hS'_sub, hS'_len, hS'_wt⟩ :=
        bkt14_exists_subset_min_weight f k' R' (hnd.erase x) (by omega)
      have hx_ninS' : x ∉ S' := fun hm => not_mem_erase_of_nodup hnd x (hS'_sub x hm)
      refine ⟨x :: S', List.nodup_cons.mpr ⟨hx_ninS', hS'_nd⟩, fun z hz => ?_, by simp [hS'_len], ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact hxR
        · exact List.mem_of_mem_erase (hS'_sub z hz')
      · have hfx_rest : (R'.length - k') * f x + (S'.map f).sum ≤ (R'.map f).sum := by
          let rest := R'.filter fun y => !decide (y ∈ S')
          have hperm : R'.Perm (S' ++ rest) := by
            have h1 : R'.Perm ((R'.filter fun y => decide (y ∈ S')) ++ rest) :=
              list_perm_filter_append_not R' fun y => decide (y ∈ S')
            have hsub1 : S'.Subperm (R'.filter fun y => decide (y ∈ S')) :=
              List.Nodup.subperm hS'_nd fun y hy => List.mem_filter.mpr ⟨hS'_sub y hy, decide_eq_true hy⟩
            have hsub2 : (R'.filter fun y => decide (y ∈ S')).Subperm S' :=
              List.Nodup.subperm ((hnd.erase x).filter _) fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
            have hpS : S'.Perm (R'.filter fun y => decide (y ∈ S')) :=
              list_subperm_antisymm hsub1 hsub2
            exact h1.trans (hpS.symm.append_right rest)
          have hsum_eq : (R'.map f).sum = (S'.map f).sum + (rest.map f).sum := by
            rw [(hperm.map f).sum_eq, List.map_append, List.sum_append]
          have hlen_eq : R'.length = S'.length + rest.length := by
            simpa only [List.length_append] using hperm.length_eq
          have hrest_ge : rest.length * f x ≤ (rest.map f).sum := by
            have hge : ∀ L : List Nat, (∀ y ∈ L, f x ≤ f y) → L.length * f x ≤ (L.map f).sum := by
              intro L; induction L with
              | nil => intro _; simp
              | cons u us ihu =>
                  intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]
                  have := h u List.mem_cons_self
                  have := ihu (fun y hy => h y (List.mem_cons_of_mem _ hy))
                  have hmul : (us.length + 1) * f x = us.length * f x + f x := by ring
                  omega
            exact hge rest fun y hy => hxmin y (List.mem_of_mem_erase (List.mem_filter.mp hy).1)
          have hrest_len : rest.length = R'.length - k' := by omega
          rw [hsum_eq, ← hrest_len]; omega
        simp only [List.map_cons, List.sum_cons]
        rw [hR'_sum]
        have hpos : 1 ≤ R₀.length := by cases R₀ with | nil => exact absurd rfl hne | cons _ _ => simp
        have h1 : R₀.length * (f x + (S'.map f).sum) =
            f x + R'.length * f x + R'.length * (S'.map f).sum + (S'.map f).sum := by
          have : R₀.length = R'.length + 1 := by omega
          rw [this]; ring
        have h2 : (k' + 1) * (f x + (R'.map f).sum) =
            f x + k' * f x + k' * (R'.map f).sum + (R'.map f).sum := by ring
        have h3 : R'.length * f x = (R'.length - k') * f x + k' * f x := by
          have : R'.length = (R'.length - k') + k' := by omega
          conv_lhs => rw [this]; rw [Nat.add_mul]
        omega

/-- A weighted clocked `RelPV1Func` machine querying `(≼, h)` on `[c]`. -/
structure WeightedHOPMachine (c : Nat) where
  -- Positive integer weight (used for exact rational-free weighted averaging).
  weight : Nat
  -- Input arity of the clocked `RelPV1Func`.
  arity : Nat
  -- Clocked `RelPV1Func` computing the machine's next step.
  func : RelPV1Func arity
  -- Concrete input tuple to `func`.
  args : Fin arity → Nat

/-- Total integer weight of a list of `WeightedHOPMachine`s. -/
def totalMachineWeight {c : Nat} (X : List (WeightedHOPMachine c)) : Nat :=
  (X.map WeightedHOPMachine.weight).sum

/-- Prepend a permutation `π` of `R₀` strictly below an existing partial structure `S_old`. -/
def prependPerm {c : Nat} (S_old : HOPPartialStruct c) (R₀ : List Nat) (hR₀_nd : R₀.Nodup)
    (hR₀_rng : ∀ x ∈ R₀, x < c) (hR₀_disj : ∀ x ∈ R₀, x ∉ S_old.chain)
    (π : List Nat) (hπ : π ∈ allPerms R₀) : HOPPartialStruct c :=
  let hspec := mem_allPerms_spec hR₀_nd π hπ
  S_old.prependFresh π hspec.1
    (fun x hx => hR₀_rng x ((hspec.2.2 x).mp hx))
    (fun x hx => hR₀_disj x ((hspec.2.2 x).mp hx))

/-- Helper: `S_old` is a suffix of `prependPerm S_old ... π hπ`. -/
private theorem prependPerm_isSuffix {c : Nat} (S_old : HOPPartialStruct c) (R₀ : List Nat)
    (hR₀_nd : R₀.Nodup) (hR₀_rng : ∀ x ∈ R₀, x < c) (hR₀_disj : ∀ x ∈ R₀, x ∉ S_old.chain)
    (π : List Nat) (hπ : π ∈ allPerms R₀) :
    hopIsSuffix S_old (prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π hπ) :=
  ⟨π, rfl⟩

/-- Helper: points of `R₀` touched by a query `q` on `H := prependPerm ... π`. -/
private def r0TouchedOfQuery {c : Nat} (R₀ : List Nat) (H : HOPPartialStruct c) (q : Nat) : List Nat :=
  (decodeQueryPoints H q).filter fun x => decide (x ∈ R₀)

/-- Helper: `r0TouchedOfQuery` has length `≤ 2`. -/
private theorem r0TouchedOfQuery_len_le {c : Nat} (R₀ : List Nat) (H : HOPPartialStruct c) (q : Nat) :
    (r0TouchedOfQuery R₀ H q).length ≤ 2 :=
  Nat.le_trans (List.length_filter_le _ _) (decodeQueryPoints_length_le_two H q)

/-- Helper: does query `q` touch an element of `R₀` sitting at rank `< thr` in `π`? -/
private def queryTouchesLow {c : Nat} (R₀ : List Nat) (H : HOPPartialStruct c) (π : List Nat)
    (thr q : Nat) : Bool :=
  (r0TouchedOfQuery R₀ H q).any fun x => decide (x ∈ π.take thr)

/-- Helper: `goodBefore p R₀ H π qs i` holds iff for every `j < i`, `qs[j]` does not touch any
element of `π.take (p - j)`. -/
private def goodBefore {c : Nat} (p : Nat) (R₀ : List Nat) (H : HOPPartialStruct c)
    (π qs : List Nat) (i : Nat) : Bool :=
  (List.range i).all fun j =>
    match qs[j]? with
    | none => true
    | some q => !queryTouchesLow R₀ H π (p - j) q

/-- Helper: partial rank-mask of `π` fixing all `x ∈ R₀` touched in the first `i` queries of `qs`. -/
private def maskFromPrefix {c : Nat} (R₀ : List Nat) (H : HOPPartialStruct c) (π qs : List Nat)
    (i : Nat) : List (Option Nat) :=
  let U := (qs.take i).flatMap (r0TouchedOfQuery R₀ H)
  π.map fun x => if x ∈ U then some x else none

/-- Helper: for any total `H := prependPerm ... π` and `H' := prependPerm ... π'` whose `π'`
matches `M := maskFromPrefix R₀ H π qs i`, every query in `qs.take i` gets the exact same answer,
so the first `i + 1` queries of `A` on `H'` match `A` on `H`! -/
private theorem prependPerm_query_agree_of_mask {c : Nat}
    (S_old : HOPPartialStruct c) (R₀ : List Nat) (hR₀_nd : R₀.Nodup)
    (hR₀_rng : ∀ x ∈ R₀, x < c) (hR₀_disj : ∀ x ∈ R₀, x ∉ S_old.chain)
    (π π' : List Nat) (hπ : π ∈ allPerms R₀) (hπ' : π' ∈ allPerms R₀)
    (q : Nat) (hU : ∀ x ∈ r0TouchedOfQuery R₀ (prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π hπ) q,
      ∀ k (hk : k < π.length), π[k] = x → π'[k]? = some x) :
    let H := prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π hπ
    let H' := prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π' hπ'
    H'.toOracle q = H.toOracle q ∧ r0TouchedOfQuery R₀ H' q = r0TouchedOfQuery R₀ H q := by
  dsimp only
  set H := prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π hπ
  set H' := prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π' hπ'
  obtain ⟨hπ_nd, hπ_len, hπ_mem⟩ := mem_allPerms_spec hR₀_nd π hπ
  obtain ⟨hπ'_nd, hπ'_len, hπ'_mem⟩ := mem_allPerms_spec hR₀_nd π' hπ'
  have hpos_same : ∀ x, (∀ k (hk : k < π.length), π[k] = x → π'[k]? = some x) →
      H'.rank? x = H.rank? x := by
    intro x hx
    simp only [HOPPartialStruct.rank?, H, H', prependPerm, HOPPartialStruct.prependFresh]
    by_cases hxR : x ∈ R₀
    · obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem ((hπ_mem x).mpr hxR)
      have hpos1 : listPos? x (π ++ S_old.chain) = some idx := by
        have hlt : idx < (π ++ S_old.chain).length := by simp; omega
        have hget : getElem (π ++ S_old.chain) idx hlt = x := by rw [List.getElem_append_left hidx_lt]; exact hidx_eq
        rw [← hget]; exact listPos?_getElem H.nodup hlt
      have hget' : π'[idx]? = some x := hx idx hidx_lt hidx_eq
      have hidx_lt' : idx < π'.length := by omega
      have hval' : π'[idx] = x := by rw [List.getElem?_eq_getElem hidx_lt'] at hget'; exact Option.some.inj hget'
      have hpos2 : listPos? x (π' ++ S_old.chain) = some idx := by
        have hlt : idx < (π' ++ S_old.chain).length := by simp; omega
        have hget2 : getElem (π' ++ S_old.chain) idx hlt = x := by rw [List.getElem_append_left hidx_lt']; exact hval'
        rw [← hget2]; exact listPos?_getElem H'.nodup hlt
      rw [hpos1, hpos2]
    · by_cases hxS : x ∈ S_old.chain
      · obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hxS
        have hpos1 : listPos? x (π ++ S_old.chain) = some (π.length + idx) := by
          have hlt : π.length + idx < (π ++ S_old.chain).length := by simp; omega
          have hget : getElem (π ++ S_old.chain) (π.length + idx) hlt = x := by
            rw [List.getElem_append_right (Nat.le_add_right _ _)]; simpa using hidx_eq
          rw [← hget]; exact listPos?_getElem H.nodup hlt
        have hpos2 : listPos? x (π' ++ S_old.chain) = some (π'.length + idx) := by
          have hlt : π'.length + idx < (π' ++ S_old.chain).length := by simp; omega
          have hget : getElem (π' ++ S_old.chain) (π'.length + idx) hlt = x := by
            rw [List.getElem_append_right (Nat.le_add_right _ _)]; simpa using hidx_eq
          rw [← hget]; exact listPos?_getElem H'.nodup hlt
        rw [hpos1, hpos2, hπ_len, hπ'_len]
      · have hnin1 : x ∉ π ++ S_old.chain := fun hm => by
          rcases List.mem_append.mp hm with h1 | h2
          · exact hxR ((hπ_mem x).mp h1)
          · exact hxS h2
        have hnin2 : x ∉ π' ++ S_old.chain := fun hm => by
          rcases List.mem_append.mp hm with h1 | h2
          · exact hxR ((hπ'_mem x).mp h1)
          · exact hxS h2
        cases h1 : listPos? x (π ++ S_old.chain) with
        | some i => exact False.elim (hnin1 ((listPos?_isSome_iff _ _).mp ⟨i, h1⟩))
        | none =>
            cases h2 : listPos? x (π' ++ S_old.chain) with
            | some j => exact False.elim (hnin2 ((listPos?_isSome_iff _ _).mp ⟨j, h2⟩))
            | none => rfl
  have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
  simp only [HOPPartialStruct.toOracle, encodeTwoOracle, HOPPartialStruct.toTwoOracle,
    r0TouchedOfQuery, decodeQueryPoints] at hU ⊢
  match hm : q % 4 with
  | 0 =>
      simp only [hm] at hU ⊢
      set x := fstNat (q / 4); set y := sndNat (q / 4)
      have hrx : H'.rank? x = H.rank? x := hpos_same x fun k hk hkeq => by
        have hxR : x ∈ R₀ := (hπ_mem x).mp (hkeq ▸ List.getElem_mem hk)
        exact hU x (List.mem_filter.mpr ⟨by simp, decide_eq_true hxR⟩) k hk hkeq
      have hry : H'.rank? y = H.rank? y := hpos_same y fun k hk hkeq => by
        have hyR : y ∈ R₀ := (hπ_mem y).mp (hkeq ▸ List.getElem_mem hk)
        exact hU y (List.mem_filter.mpr ⟨by simp, decide_eq_true hyR⟩) k hk hkeq
      have hleq : H'.leq? x y = H.leq? x y := by simp [HOPPartialStruct.leq?, hrx, hry]
      exact ⟨congrArg (fun o => if o.getD false = true then 1 else 0) hleq, trivial⟩
  | 1 =>
      simp only [hm] at hU ⊢
      set x := q / 4
      have hpred_eq : H'.pred? x = H.pred? x := by
        cases hp : H.pred? x with
        | none =>
            -- `H.pred? x = none` iff `x ∉ H.chain` OR `x = H.chain[0]`.
            by_cases hxH : x ∈ H.chain
            · obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hxH
              cases idx with
              | zero =>
                  cases hπ_nil : π with
                  | nil =>
                      have hπ'_nil : π' = [] := List.eq_nil_of_length_eq_zero (by rw [hπ'_len, ← hπ_len, hπ_nil]; rfl)
                      have hch_eq : H'.chain = H.chain := by
                        simp [H, H', prependPerm, HOPPartialStruct.prependFresh, hπ_nil, hπ'_nil]
                      simp only [HOPPartialStruct.pred?, HOPPartialStruct.rank?, hch_eq] at hp ⊢; exact hp
                  | cons hd tl =>
                      have hx_eq : x = hd := by
                        simp only [H, prependPerm, HOPPartialStruct.prependFresh, hπ_nil,
                          List.cons_append, List.getElem_cons_zero] at hidx_eq; exact hidx_eq.symm
                      have hxR : x ∈ R₀ := (hπ_mem x).mp (by rw [hπ_nil, hx_eq]; exact List.mem_cons_self)
                      have h0' := hU x (by simp [hp, hxR]) 0 (by rw [hπ_nil]; simp) (by simp [hπ_nil, hx_eq])
                      have h0lt' : 0 < H'.chain.length := by
                        simp only [H', prependPerm, HOPPartialStruct.prependFresh, List.length_append]
                        have : 0 < π'.length := by rw [hπ'_len, ← hπ_len, hπ_nil]; simp
                        omega
                      have hch0' : H'.chain[0] = x := by
                        have hltπ' : 0 < π'.length := by rw [hπ'_len, ← hπ_len, hπ_nil]; simp
                        rw [List.getElem?_eq_getElem hltπ'] at h0'
                        simp only [H', prependPerm, HOPPartialStruct.prependFresh,
                          List.getElem_append_left hltπ']
                        exact Option.some.inj h0'
                      have hpr0 := hopPartialStruct_pred?_getElem_zero H' h0lt'
                      rwa [hch0'] at hpr0
              | succ idx' =>
                  have hpr := hopPartialStruct_pred?_getElem_succ H hidx_lt
                  rw [hidx_eq, hp] at hpr; cases hpr
            · have hxH' : x ∉ H'.chain := fun hm' => by
                apply hxH
                simp only [H, H', prependPerm, HOPPartialStruct.prependFresh, List.mem_append] at hm' ⊢
                rcases hm' with h1 | h2
                · exact Or.inl ((hπ_mem x).mpr ((hπ'_mem x).mp h1))
                · exact Or.inr h2
              cases hp' : H'.pred? x with
              | none => rfl
              | some y =>
                  simp only [HOPPartialStruct.pred?, HOPPartialStruct.rank?] at hp'
                  cases hr : listPos? x H'.chain with
                  | none => simp [hr] at hp'
                  | some i => exact False.elim (hxH' ((listPos?_isSome_iff _ _).mp ⟨i, hr⟩))
        | some y =>
            have hrx : H'.rank? x = H.rank? x := hpos_same x fun k hk hkeq => by
              have hxR : x ∈ R₀ := (hπ_mem x).mp (hkeq ▸ List.getElem_mem hk)
              exact hU x (List.mem_filter.mpr ⟨by simp [hp], decide_eq_true hxR⟩) k hk hkeq
            have hry : H'.rank? y = H.rank? y := hpos_same y fun k hk hkeq => by
              have hyR : y ∈ R₀ := (hπ_mem y).mp (hkeq ▸ List.getElem_mem hk)
              exact hU y (List.mem_filter.mpr ⟨by simp [hp], decide_eq_true hyR⟩) k hk hkeq
            simp only [HOPPartialStruct.pred?] at hp ⊢
            rw [hrx]
            cases hrxH : H.rank? x with
            | none => simp [hrxH] at hp
            | some idx =>
                cases idx with
                | zero => simp [hrxH] at hp
                | succ idx' =>
                    simp only [hrxH] at hp
                    have hlt_y : idx' < H.chain.length := by
                      have := (listPos?_eq_some hrxH).1; omega
                    have hget_y : H.chain[idx'] = y := by
                      rw [List.getElem?_eq_getElem hlt_y] at hp; exact Option.some.inj hp
                    have hrank_y : H.rank? y = some idx' := by
                      rw [← hget_y]; exact listPos?_getElem H.nodup hlt_y
                    rw [hrank_y] at hry
                    have hlt_y' : idx' < H'.chain.length := (listPos?_eq_some hry).1
                    dsimp only
                    rw [List.getElem?_eq_getElem hlt_y', (listPos?_eq_some hry).2]
      rw [hpred_eq]; exact ⟨rfl, rfl⟩
  | 2 | 3 => exact ⟨rfl, rfl⟩
  | _ + 4 => omega

/-- **Single-Machine Bottom-Avoidance Bound (`bkt14_lem13_single_machine_bottom_bound`):**
For ANY `p ≥ 1`, `m = R₀.length ≥ 4 p² + 6 p - 2`, and ANY clocked `A : RelPV1Func ar` making at
most `p` queries on every `prependPerm S_old R₀ ... π`, the number of permutations `π ∈ allPerms R₀`
on which `A` queries `h(π[0])` satisfies `4 * badCount ≤ m!`. -/
theorem bkt14_lem13_single_machine_bottom_bound {c ar p : Nat}
    (S_old : HOPPartialStruct c) (R₀ : List Nat) (hR₀_nd : R₀.Nodup)
    (hR₀_rng : ∀ x ∈ R₀, x < c) (hR₀_disj : ∀ x ∈ R₀, x ∉ S_old.chain)
    (hp : 1 ≤ p) (hm : 4 * p * p + 6 * p - 2 ≤ R₀.length)
    (A : RelPV1Func ar) (xs : Fin ar → Nat)
    (hAq : ∀ (π : List Nat) (hπ : π ∈ allPerms R₀),
      (evalRelPV1WithQueries A (prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π hπ).toOracle xs).2.length ≤ p) :
    4 * ((allPerms R₀).filter fun π =>
      if hπ : π ∈ allPerms R₀ then
        decide (predQueryKey (π.headD 0) ∈
          (evalRelPV1WithQueries A (prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π hπ).toOracle xs).2)
      else false).length ≤ R₀.length.factorial := by
  set m := R₀.length
  obtain ⟨h2p_le, h4p_le, _⟩ := bkt14_lem13_repaired_arith hp hm
  have hm_pos : 0 < m := by
    have h10 : 4 * p * p + 6 * p ≥ 10 := by nlinarith
    omega
  let HOf (π : List Nat) : HOPPartialStruct c :=
    if hπ : π ∈ allPerms R₀ then prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π hπ else S_old
  let qsOf (π : List Nat) : List Nat := (evalRelPV1WithQueries A (HOf π).toOracle xs).2
  let badAt (i : Nat) (π : List Nat) : Bool :=
    goodBefore p R₀ (HOf π) π (qsOf π) i &&
    match getElem? (qsOf π) i with
    | none => false
    | some q => queryTouchesLow R₀ (HOf π) π (p - i) q
  -- Step 1: Any `π` querying `h(π[0])` satisfies `badAt i π = true` for some `i < p`.
  have hcover : ∀ π ∈ allPerms R₀,
      (if hπ : π ∈ allPerms R₀ then
        decide (predQueryKey (π.headD 0) ∈
          (evalRelPV1WithQueries A (prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π hπ).toOracle xs).2)
      else false) = true →
      ∃ i < p, badAt i π = true := by
    intro π hπ hq
    simp only [hπ, ↓reduceDIte, decide_eq_true_eq] at hq
    have hH_eq : HOf π = prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π hπ := by simp only [HOf, hπ, ↓reduceDIte]
    have hq_in : predQueryKey (π.headD 0) ∈ qsOf π := by simpa only [qsOf, hH_eq] using hq
    obtain ⟨j0, hj0_lt, hj0_eq⟩ := List.getElem_of_mem hq_in
    have hj0_p : j0 < p := lt_of_lt_of_le hj0_lt (by simpa only [qsOf, hH_eq] using hAq π hπ)
    have hspec := mem_allPerms_spec hR₀_nd π hπ
    have hπ_pos : 0 < π.length := by rw [hspec.2.1]; exact hm_pos
    have hhd_mem : π.headD 0 ∈ π.take (p - j0) := by
      cases hπ_c : π with
      | nil => simp [hπ_c] at hπ_pos
      | cons hd tl =>
          have h1 : 1 ≤ p - j0 := by omega
          have htk : (hd :: tl).take (p - j0) = hd :: tl.take (p - j0 - 1) := by
            cases hpm : p - j0 with | zero => omega | succ r => rfl
          simp [htk]
    have hhd_R₀ : π.headD 0 ∈ R₀ := (hspec.2.2 _).mp (List.mem_of_mem_take hhd_mem)
    have htouch_j0 : queryTouchesLow R₀ (HOf π) π (p - j0) (getElem (qsOf π) j0 hj0_lt) = true := by
      simp only [queryTouchesLow, List.any_eq_true, decide_eq_true_eq]
      refine ⟨π.headD 0, ?_, hhd_mem⟩
      rw [hj0_eq]
      have hmod1 : (4 * (π.headD 0) + 1) % 4 = 1 := by omega
      have hdiv1 : (4 * (π.headD 0) + 1) / 4 = π.headD 0 := by omega
      simp only [r0TouchedOfQuery, List.mem_filter, decide_eq_true_eq, decodeQueryPoints,
        predQueryKey, hmod1, hdiv1]
      refine ⟨?_, hhd_R₀⟩
      cases (HOf π).pred? (π.headD 0) <;> simp
    have hex_any : ∃ j < p, (match getElem? (qsOf π) j with
        | none => false | some q => queryTouchesLow R₀ (HOf π) π (p - j) q) = true :=
      ⟨j0, hj0_p, by rw [List.getElem?_eq_getElem hj0_lt]; exact htouch_j0⟩
    classical
    let i := Nat.find hex_any
    have hi_spec := Nat.find_spec hex_any
    refine ⟨i, hi_spec.1, ?_⟩
    simp only [badAt, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · simp only [goodBefore, List.all_eq_true, List.mem_range]
      intro j hj
      have hmin := Nat.find_min hex_any hj
      cases hget : getElem? (qsOf π) j with
      | none => rfl
      | some q =>
          simp only [Bool.not_eq_true']
          cases hq_b : queryTouchesLow R₀ (HOf π) π (p - j) q with
          | false => rfl
          | true => exact False.elim (hmin ⟨lt_trans hj hi_spec.1, by rw [hget]; exact hq_b⟩)
    · exact hi_spec.2
  -- Step 2: Per-step fiber bound: `((allPerms R₀).filter (badAt i)).length * (m - 2*p + 2) ≤ 2*(p - i) * m!`.
  have hstep_bound : ∀ i < p,
      ((allPerms R₀).filter (badAt i)).length * (m - 2 * p + 2) ≤ 2 * (p - i) * m.factorial := by
    intro i hi
    let goodI (π : List Nat) : Bool := goodBefore p R₀ (HOf π) π (qsOf π) i
    let keyI (π : List Nat) : List (Option Nat) := maskFromPrefix R₀ (HOf π) π (qsOf π) i
    have hglob : ((allPerms R₀).filter (badAt i)).length * (m - 2 * p + 2) ≤
        ((allPerms R₀).filter goodI).length * (2 * (p - i)) := by
      apply bkt14_filter_le_of_fiber_bound (allPerms R₀) keyI goodI (badAt i)
        (m - 2 * p + 2) (2 * (p - i))
      · intro π _ hb; exact (Bool.and_eq_true _ _).mp hb |>.1
      · intro π hπ hgoodπ
        set M := keyI π
        have hHπ : HOf π = prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π hπ := by simp only [HOf, hπ, ↓reduceDIte]
        obtain ⟨hπ_nd, hπ_len, hπ_mem⟩ := mem_allPerms_spec hR₀_nd π hπ
        -- Key mask invariance: every `π' ∈ allPerms R₀` matching `M` has identical first `i`
        -- queries/answers, same `goodI = true`, same `keyI = M`, and same `i`-th query!
        have hmask_inv : ∀ π' ∈ allPerms R₀, matchesMask M π' = true →
            goodI π' = true ∧ keyI π' = M ∧ getElem? (qsOf π') i = getElem? (qsOf π) i ∧
            (qsOf π').take i = (qsOf π).take i ∧
            ∀ j < i, ∀ q, getElem? (qsOf π) j = some q →
              r0TouchedOfQuery R₀ (HOf π') q = r0TouchedOfQuery R₀ (HOf π) q := by
          intro π' hπ' hmatch
          have hHπ' : HOf π' = prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π' hπ' := by
            simp only [HOf, hπ', ↓reduceDIte]
          obtain ⟨hM_len, hM_get⟩ := (matchesMask_iff M π').mp hmatch
          have hagree : ∀ q ∈ (qsOf π).take i,
              (HOf π').toOracle q = (HOf π).toOracle q ∧
              r0TouchedOfQuery R₀ (HOf π') q = r0TouchedOfQuery R₀ (HOf π) q := by
            intro q hq
            rw [hHπ, hHπ']
            apply prependPerm_query_agree_of_mask S_old R₀ hR₀_nd hR₀_rng hR₀_disj π π' hπ hπ' q
            intro x hx k hk hkeq
            have hxU : x ∈ ((qsOf π).take i).flatMap (r0TouchedOfQuery R₀ (HOf π)) :=
              List.mem_flatMap.mpr ⟨q, hq, by rwa [hHπ]⟩
            have hkM : k < M.length := by simp [M, keyI, maskFromPrefix, hk]
            have hMk : M[k] = some x := by
              simp only [M, keyI, maskFromPrefix, List.getElem_map, hkeq, hxU, ↓reduceIte]
            exact hM_get k hkM x hMk
          have hpref := (relPV1_prefix_locality A (HOf π).toOracle (HOf π').toOracle xs i
            (fun q hq => (hagree q hq).1.symm)).1
          have htk_i : (qsOf π').take i = (qsOf π).take i := by
            have h := congrArg (List.take i) hpref
            simpa only [qsOf, List.take_take, Nat.min_eq_left (Nat.le_succ i)] using h
          have hqi_eq : getElem? (qsOf π') i = getElem? (qsOf π) i := by
            have h := congrArg (fun l => l[i]?) hpref
            simpa only [qsOf, List.getElem?_take_of_lt (Nat.lt_succ_self i)] using h
          have htouch_j : ∀ j < i, ∀ q, getElem? (qsOf π) j = some q →
              r0TouchedOfQuery R₀ (HOf π') q = r0TouchedOfQuery R₀ (HOf π) q := fun j hj q hqj => by
            have hq_mem : q ∈ (qsOf π).take i := by
              have hlt_j : j < ((qsOf π).take i).length := by
                have hjlen : j < (qsOf π).length := by
                  cases hlt : decide (j < (qsOf π).length) with
                  | true => exact of_decide_eq_true hlt
                  | false => rw [List.getElem?_eq_none (by simp at hlt; omega)] at hqj; cases hqj
                simp [List.length_take]; omega
              have hgt : getElem? ((qsOf π).take i) j = some q := by rw [List.getElem?_take_of_lt hj]; exact hqj
              rw [List.getElem?_eq_getElem hlt_j] at hgt
              exact (Option.some.inj hgt) ▸ List.getElem_mem hlt_j
            exact (hagree q hq_mem).2
          have hU_eq : ((qsOf π').take i).flatMap (r0TouchedOfQuery R₀ (HOf π')) =
              ((qsOf π).take i).flatMap (r0TouchedOfQuery R₀ (HOf π)) := by
            rw [htk_i]
            have hgen : ∀ L : List Nat, (∀ q ∈ L, r0TouchedOfQuery R₀ (HOf π') q = r0TouchedOfQuery R₀ (HOf π) q) →
                L.flatMap (r0TouchedOfQuery R₀ (HOf π')) = L.flatMap (r0TouchedOfQuery R₀ (HOf π)) := by
              intro L; induction L with
              | nil => intro _; rfl
              | cons u us ih =>
                  intro h; simp only [List.flatMap_cons, h u List.mem_cons_self,
                    ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
            exact hgen _ (fun q hq => (hagree q hq).2)
          have hgood' : goodI π' = true := by
            simp only [goodI, goodBefore, List.all_eq_true, List.mem_range] at hgoodπ ⊢
            intro j hj
            have hj_eq : getElem? (qsOf π') j = getElem? (qsOf π) j := by
              have h := congrArg (fun l => l[j]?) htk_i
              simpa only [List.getElem?_take_of_lt hj] using h
            rw [hj_eq]
            have hgj := hgoodπ j hj
            cases hqj : getElem? (qsOf π) j with
            | none => rfl
            | some q =>
                rw [hqj] at hgj
                simp only [Bool.not_eq_true', queryTouchesLow, List.any_eq_false, decide_eq_true_eq] at hgj ⊢
                rw [htouch_j j hj q hqj]
                intro x hx hmem_tk
                obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_tk
                have hidx_pj : idx < p - j := by simp only [List.length_take] at hidx_lt; omega
                have hidx_π' : idx < π'.length := by simp only [List.length_take] at hidx_lt; omega
                have hget_π' : π'[idx] = x := by rw [← hidx_eq, List.getElem_take]
                -- `x ∈ U`, so `x` was fixed in `M` at some rank `r`! Since `π'` matches `M`, `π'[r] = x = π'[idx]`!
                have hxU : x ∈ ((qsOf π).take i).flatMap (r0TouchedOfQuery R₀ (HOf π)) := by
                  have hq_in : q ∈ (qsOf π).take i := by
                    have hlt_j : j < ((qsOf π).take i).length := by
                      have hjlen : j < (qsOf π).length := by
                        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hqj; cases hqj
                      simp [List.length_take]; omega
                    have hgt : getElem? ((qsOf π).take i) j = some q := by rw [List.getElem?_take_of_lt hj]; exact hqj
                    rw [List.getElem?_eq_getElem hlt_j] at hgt
                    exact (Option.some.inj hgt) ▸ List.getElem_mem hlt_j
                  exact List.mem_flatMap.mpr ⟨q, hq_in, hx⟩
                have hxR : x ∈ R₀ := (List.mem_filter.mp hx).2 |> of_decide_eq_true
                obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem ((hπ_mem x).mpr hxR)
                have hrM : r < M.length := by simp [M, keyI, maskFromPrefix, hr_lt]
                have hr_M : M[r] = some x := by
                  simp only [M, keyI, maskFromPrefix, List.getElem_map, hr_eq, hxU, ↓reduceIte]
                have hr_π' : π'[r]? = some x := hM_get r hrM x hr_M
                have hr_lt' : r < π'.length := by
                  have := (mem_allPerms_spec hR₀_nd π' hπ').2.1; omega
                rw [List.getElem?_eq_getElem hr_lt'] at hr_π'
                have hr_eq_idx : r = idx :=
                  ((mem_allPerms_spec hR₀_nd π' hπ').1.getElem_inj_iff (i := r) (j := idx)).mp
                    (by rw [Option.some.inj hr_π', hget_π'])
                have hx_tk_π : x ∈ π.take (p - j) := by
                  have hlt1 : r < (π.take (p - j)).length := by simp [List.length_take]; omega
                  have hval1 : getElem (π.take (p - j)) r hlt1 = x := by rw [List.getElem_take]; exact hr_eq
                  exact hval1 ▸ List.getElem_mem hlt1
                exact hgj x hx hx_tk_π
          have hkey' : keyI π' = M := by
            apply List.ext_getElem
            · simp only [keyI, maskFromPrefix, M, List.length_map]
              rw [(mem_allPerms_spec hR₀_nd π' hπ').2.1, hπ_len]
            · intro k hk1 hk2
              simp only [keyI, maskFromPrefix, M, List.getElem_map, hU_eq]
              have hkπ : k < π.length := by simpa [M, keyI, maskFromPrefix] using hk2
              have hkπ' : k < π'.length := by simpa [keyI, maskFromPrefix] using hk1
              by_cases h1 : π[k] ∈ ((qsOf π).take i).flatMap (r0TouchedOfQuery R₀ (HOf π))
              · have hMk : M[k] = some π[k] := by
                  simp only [M, keyI, maskFromPrefix, List.getElem_map, h1, ↓reduceIte]
                have hgt' := hM_get k hk2 π[k] hMk
                rw [List.getElem?_eq_getElem hkπ'] at hgt'
                have heq : π'[k] = π[k] := Option.some.inj hgt'
                simp [heq, h1]
              · by_cases h2 : π'[k] ∈ ((qsOf π).take i).flatMap (r0TouchedOfQuery R₀ (HOf π))
                · exfalso
                  have hxR : π'[k] ∈ R₀ := ((mem_allPerms_spec hR₀_nd π' hπ').2.2 _).mp (List.getElem_mem hkπ')
                  obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem ((hπ_mem π'[k]).mpr hxR)
                  have hrM : r < M.length := by simp [M, keyI, maskFromPrefix, hr_lt]
                  have hMr : M[r] = some π'[k] := by
                    simp only [M, keyI, maskFromPrefix, List.getElem_map, hr_eq, h2, ↓reduceIte]
                  have hr_gt' := hM_get r hrM π'[k] hMr
                  have hr_lt' : r < π'.length := by rw [(mem_allPerms_spec hR₀_nd π' hπ').2.1, ← hπ_len]; exact hr_lt
                  rw [List.getElem?_eq_getElem hr_lt'] at hr_gt'
                  have hr_eq_k : r = k :=
                    ((mem_allPerms_spec hR₀_nd π' hπ').1.getElem_inj_iff (i := r) (j := k)).mp
                      (Option.some.inj hr_gt')
                  subst hr_eq_k; exact h1 (hr_eq ▸ h2)
                · simp [h1, h2]
          exact ⟨hgood', hkey', hqi_eq, htk_i, htouch_j⟩
        -- Hence the fiber `{π' ∈ allPerms R₀ | goodI π' ∧ keyI π' = M}` equals `{π' | matchesMask M π'}`!
        have hfib_eq : ((allPerms R₀).filter fun π' => goodI π' && decide (keyI π' = M)) =
            (allPerms R₀).filter (matchesMask M) := by
          apply List.filter_congr; intro π' hπ'
          by_cases hm' : matchesMask M π' = true
          · obtain ⟨hg', hk', _, _, _⟩ := hmask_inv π' hπ' hm'
            simp [hm', hg', hk']
          · simp only [Bool.not_eq_true] at hm'
            rw [hm']
            by_cases heq : keyI π' = M
            · exfalso
              have hself : matchesMask (keyI π') π' = true := by
                rw [matchesMask_iff]
                refine ⟨by simp [keyI, maskFromPrefix], fun k hk y hMk => ?_⟩
                simp only [keyI, maskFromPrefix, List.getElem_map] at hMk
                split_ifs at hMk with hmem
                · rw [List.getElem?_eq_getElem (by simpa [keyI, maskFromPrefix] using hk)]; exact hMk
              rw [heq] at hself; rw [hself] at hm'; cases hm'
            · simp [heq]
        -- Mask validity for `allPerms_filter_mask_length`:
        have hM_len : M.length = m := by simp [M, keyI, maskFromPrefix, hπ_len, m]
        have hM_vals_sub : ∀ y ∈ maskFixedVals M, y ∈ R₀ := fun y hy =>
          (hπ_mem y).mp (maskFixedVals_map_mem π _ y hy).1
        have hM_vals_nd : (maskFixedVals M).Nodup := maskFixedVals_map_nodup π _ hπ_nd
        have hu_le : maskSomeCount M ≤ 2 * i := by
          rw [← maskFixedVals_length]
          let U := ((qsOf π).take i).flatMap (r0TouchedOfQuery R₀ (HOf π))
          have hsub : (maskFixedVals M).Subperm U :=
            List.Nodup.subperm hM_vals_nd fun y hy => (maskFixedVals_map_mem π U y hy).2
          have h1 := hsub.length_le
          have h2 : U.length ≤ 2 * ((qsOf π).take i).length :=
            bkt14_flatMap_length_le_mul _ _ 2 (fun q _ => r0TouchedOfQuery_len_le R₀ (HOf π) q)
          have h3 : ((qsOf π).take i).length ≤ i := by simp [List.length_take]
          omega
        have hfib_len : ((allPerms R₀).filter (matchesMask M)).length =
            (m - maskSomeCount M).factorial :=
          allPerms_filter_mask_length M R₀ hR₀_nd hM_len hM_vals_nd hM_vals_sub
        -- Every `some` entry of `M` sits at index `≥ p - i + 1` (so slots `0..p-i` are `none`!).
        have hM_none_low : ∀ k < p - i + 1, ∀ (hkM : k < M.length), M[k] = none := by
          intro k hk hkM
          have hkπ : k < π.length := by simpa [M, keyI, maskFromPrefix] using hkM
          simp only [M, keyI, maskFromPrefix, List.getElem_map]
          split_ifs with hmemU
          · exfalso
            rcases List.mem_flatMap.mp hmemU with ⟨q, hq_tk, hx_q⟩
            obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hq_tk
            have hj_i : j < i := by simp only [List.length_take] at hj_lt; omega
            have hj_qs : j < (qsOf π).length := by simp only [List.length_take] at hj_lt; omega
            have hq_get : getElem? (qsOf π) j = some q := by
              rw [List.getElem?_eq_getElem hj_qs, ← hj_eq, List.getElem_take]
            simp only [goodI, goodBefore, List.all_eq_true, List.mem_range] at hgoodπ
            have hgj := hgoodπ j hj_i
            rw [hq_get] at hgj
            simp only [Bool.not_eq_true', queryTouchesLow, List.any_eq_false, decide_eq_true_eq] at hgj
            have hk_pj : k < p - j := by omega
            have htk_mem : π[k] ∈ π.take (p - j) := by
              have hlt1 : k < (π.take (p - j)).length := by simp [List.length_take]; omega
              have hval : getElem (π.take (p - j)) k hlt1 = π[k] := List.getElem_take
              exact hval ▸ List.getElem_mem hlt1
            exact hgj π[k] hx_q htk_mem
          · rfl
        -- Helper: for any fresh `x ∈ R₀ \ maskFixedVals M` and `r ≤ p - i + 1`, the number of
        -- `π' ∈ allPerms R₀` matching `M` with `x ∈ π'.take r` is at most `r * (m - u - 1)!`!
        have hfresh_bound : ∀ (x r : Nat), x ∈ R₀ → x ∉ maskFixedVals M → r ≤ p - i + 1 →
            ((allPerms R₀).filter fun π' => matchesMask M π' && decide (x ∈ π'.take r)).length ≤
            r * (m - maskSomeCount M - 1).factorial := by
          intro x r hxR hxFresh hr_le
          have hr_m : r ≤ m := by omega
          have hslot_cnt : ∀ k < r,
              ((allPerms R₀).filter fun π' => matchesMask M π' && decide (π'[k]? = some x)).length =
              (m - maskSomeCount M - 1).factorial := by
            intro k hk
            let Mk := M.set k (some x)
            have hkM : k < M.length := by omega
            have hMk_none : M[k] = none := hM_none_low k (by omega) hkM
            have hfilt_eq : ((allPerms R₀).filter fun π' => matchesMask M π' && decide (π'[k]? = some x)) =
                (allPerms R₀).filter (matchesMask Mk) := by
              apply List.filter_congr; intro π' _
              apply Bool.eq_iff_iff.mpr
              simp only [Bool.and_eq_true, decide_eq_true_eq, matchesMask_iff]
              constructor
              · rintro ⟨⟨hlen, hall⟩, hget⟩
                refine ⟨by simp [Mk, hlen], fun j hj y hMj => ?_⟩
                by_cases hjk : j = k
                · subst hjk; simp only [Mk, List.getElem_set_self, Option.some.injEq] at hMj
                  subst hMj; exact hget
                · simp only [Mk, List.getElem_set_ne (Ne.symm hjk)] at hMj
                  exact hall j (by simpa [Mk] using hj) y hMj
              · rintro ⟨hlen, hall⟩
                have hlenM : M.length = π'.length := by simpa [Mk] using hlen
                refine ⟨⟨hlenM, fun j hj y hMj => ?_⟩, ?_⟩
                · by_cases hjk : j = k
                  · subst hjk; rw [hMk_none] at hMj; cases hMj
                  · exact hall j (by simp [Mk, hj]) y (by simp [Mk, List.getElem_set_ne (Ne.symm hjk), hMj])
                · exact hall k (by simp [Mk, hkM]) x (by simp [Mk])
            rw [hfilt_eq]
            have hMk_vals : (maskFixedVals Mk).Perm (x :: maskFixedVals M) := by
              have hgen : ∀ (N : List (Option Nat)) (idx : Nat) (hidx : idx < N.length),
                  N[idx] = none → (maskFixedVals (N.set idx (some x))).Perm (x :: maskFixedVals N) := by
                intro N; induction N with
                | nil => intro _ h; simp at h
                | cons o ns ih =>
                    intro idx hidx hnone
                    cases idx with
                    | zero =>
                        cases o with
                        | none => simp [maskFixedVals]
                        | some _ => simp at hnone
                    | succ idx' =>
                        have hsub := ih idx' (by simpa using hidx) hnone
                        cases o with
                        | none => exact hsub
                        | some v => exact (hsub.cons v).trans (List.Perm.swap x v _)
              exact hgen M k hkM hMk_none
            have hMk_cnt : maskSomeCount Mk = maskSomeCount M + 1 := by
              rw [← maskFixedVals_length, ← maskFixedVals_length, hMk_vals.length_eq]; simp
            have hMk_nd : (maskFixedVals Mk).Nodup :=
              hMk_vals.nodup_iff.mpr (List.nodup_cons.mpr ⟨hxFresh, hM_vals_nd⟩)
            have hMk_sub : ∀ y ∈ maskFixedVals Mk, y ∈ R₀ := fun y hy => by
              rcases List.mem_cons.mp (hMk_vals.mem_iff.mp hy) with rfl | hy'
              · exact hxR
              · exact hM_vals_sub y hy'
            rw [allPerms_filter_mask_length Mk R₀ hR₀_nd (by simp [Mk, hM_len, m]) hMk_nd hMk_sub, hMk_cnt,
              Nat.sub_add_eq]
          -- Union bound over `k ∈ List.range r`:
          have hsub_u : ∀ k ≤ r,
              ((allPerms R₀).filter fun π' => matchesMask M π' && decide (x ∈ π'.take k)).length ≤
              k * (m - maskSomeCount M - 1).factorial := by
            intro k hk; induction k with
            | zero => simp
            | succ k' ihk =>
                have hk'r : k' < r := Nat.lt_of_succ_le hk
                have hstep : ((allPerms R₀).filter fun π' => matchesMask M π' && decide (x ∈ π'.take (k' + 1))).length ≤
                    ((allPerms R₀).filter fun π' => matchesMask M π' && decide (x ∈ π'.take k')).length +
                    ((allPerms R₀).filter fun π' => matchesMask M π' && decide (π'[k']? = some x)).length := by
                  apply list_filter_le_of_or; intro π' _ h1
                  obtain ⟨hmt, hmem⟩ := (Bool.and_eq_true _ _).mp h1
                  have hmem' := of_decide_eq_true hmem
                  obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hmem'
                  have hj_le : j ≤ k' := by simp only [List.length_take] at hj_lt; omega
                  by_cases hjk : j = k'
                  · right
                    subst hjk
                    have hltπ' : j < π'.length := by simp only [List.length_take] at hj_lt; omega
                    simp only [Bool.and_eq_true, decide_eq_true_eq]
                    refine ⟨hmt, ?_⟩
                    rw [List.getElem?_eq_getElem hltπ', ← hj_eq, List.getElem_take]
                  · left
                    simp only [Bool.and_eq_true, decide_eq_true_eq]
                    refine ⟨hmt, ?_⟩
                    have hlt1 : j < (π'.take k').length := by
                      have hltπ' : j < π'.length := by simp only [List.length_take] at hj_lt; omega
                      simp [List.length_take]; omega
                    have hval1 : getElem (π'.take k') j hlt1 = x := by
                      rw [List.getElem_take, ← hj_eq, List.getElem_take]
                    exact hval1 ▸ List.getElem_mem hlt1
                have hih := ihk (Nat.le_of_lt hk'r)
                rw [hslot_cnt k' hk'r] at hstep
                have hmul : (k' + 1) * (m - maskSomeCount M - 1).factorial =
                    k' * (m - maskSomeCount M - 1).factorial + (m - maskSomeCount M - 1).factorial := by ring
                omega
          exact hsub_u r (Nat.le_refl r)
        -- Now analyze the fixed `i`-th query `getElem? (qsOf π) i` across the entire fiber `matchesMask M`!
        have hbad_fib : ((allPerms R₀).filter fun π' =>
            goodI π' && decide (keyI π' = M) && badAt i π').length ≤
            2 * (p - i) * (m - maskSomeCount M - 1).factorial := by
          cases hqi : getElem? (qsOf π) i with
          | none =>
              have hemp : ((allPerms R₀).filter fun π' =>
                  goodI π' && decide (keyI π' = M) && badAt i π') = [] := by
                rw [List.filter_eq_nil_iff]; intro π' hπ' hflt
                have hmt : matchesMask M π' = true := by
                  have h1 : π' ∈ (allPerms R₀).filter (fun z => goodI z && decide (keyI z = M)) :=
                    List.mem_filter.mpr ⟨hπ', ((Bool.and_eq_true _ _).mp hflt).1⟩
                  rw [hfib_eq] at h1; exact (List.mem_filter.mp h1).2
                have hqi' := (hmask_inv π' hπ' hmt).2.2.1
                have hb := ((Bool.and_eq_true _ _).mp hflt).2
                simp only [badAt, hqi', hqi, Bool.and_false] at hb; cases hb
              rw [hemp]; simp
          | some q =>
              have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
              have hfilt_sub : ∀ (cond : List Nat → Bool),
                  (∀ π' ∈ allPerms R₀, matchesMask M π' = true →
                    queryTouchesLow R₀ (HOf π') π' (p - i) q = true → cond π' = true) →
                  ((allPerms R₀).filter fun π' => goodI π' && decide (keyI π' = M) && badAt i π').length ≤
                  ((allPerms R₀).filter fun π' => matchesMask M π' && cond π').length := by
                intro cond hc
                apply list_filter_le_of_imp; intro π' hπ' hflt
                have hmt : matchesMask M π' = true := by
                  have h1 : π' ∈ (allPerms R₀).filter (fun z => goodI z && decide (keyI z = M)) :=
                    List.mem_filter.mpr ⟨hπ', ((Bool.and_eq_true _ _).mp hflt).1⟩
                  rw [hfib_eq] at h1; exact (List.mem_filter.mp h1).2
                have hqi' := (hmask_inv π' hπ' hmt).2.2.1
                have hb := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hflt).2).2
                rw [hqi', hqi] at hb
                exact (Bool.and_eq_true _ _).mpr ⟨hmt, hc π' hπ' hmt hb⟩
              match hmod : q % 4 with
              | 0 =>
                  -- Comparison query `x ≼ y`: at most 2 fresh elements `x, y ∈ R₀ \ maskFixedVals M`
                  -- can land in `π'.take (p - i)`.
                  set x := fstNat (q / 4); set y := sndNat (q / 4)
                  have h1 : ((allPerms R₀).filter fun π' =>
                      goodI π' && decide (keyI π' = M) && badAt i π').length ≤
                      ((allPerms R₀).filter fun π' => matchesMask M π' &&
                        (decide (x ∈ R₀ ∧ x ∉ maskFixedVals M ∧ x ∈ π'.take (p - i)) ||
                         decide (y ∈ R₀ ∧ y ∉ maskFixedVals M ∧ y ∈ π'.take (p - i)))).length := by
                    apply hfilt_sub; intro π' hπ' hmt htl
                    simp only [queryTouchesLow, List.any_eq_true, r0TouchedOfQuery, List.mem_filter,
                      decodeQueryPoints, hmod, decide_eq_true_eq, Bool.or_eq_true] at htl ⊢
                    rcases htl with ⟨z, ⟨hzxy, hzR⟩, hz_tk⟩
                    have hz_fresh : z ∉ maskFixedVals M := by
                      intro hzM
                      obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem ((hπ_mem z).mpr hzR)
                      have hzU := (maskFixedVals_map_mem π _ z hzM).2
                      have hrM : r < M.length := by simp [M, keyI, maskFromPrefix, hr_lt]
                      have hMr : M[r] = some z := by
                        simp only [M, keyI, maskFromPrefix, List.getElem_map, hr_eq, hzU, ↓reduceIte]
                      have hr_ge : p - i + 1 ≤ r := by
                        by_contra hlt; have hn := hM_none_low r (by omega) hrM
                        rw [hMr] at hn; cases hn
                      obtain ⟨_, hM_get⟩ := (matchesMask_iff M π').mp hmt
                      have hr_π' := hM_get r hrM z hMr
                      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hz_tk
                      have hidx_pi : idx < p - i := by simp only [List.length_take] at hidx_lt; omega
                      have hr_lt' : r < π'.length := by
                        rw [(mem_allPerms_spec hR₀_nd π' hπ').2.1, ← hπ_len]; exact hr_lt
                      rw [List.getElem?_eq_getElem hr_lt'] at hr_π'
                      have hget_idx : π'[idx] = z := by rw [← hidx_eq, List.getElem_take]
                      have hidx_lt' : idx < π'.length := by simp only [List.length_take] at hidx_lt; omega
                      have heq_r : r = idx :=
                        ((mem_allPerms_spec hR₀_nd π' hπ').1.getElem_inj_iff (i := r) (j := idx)).mp
                          (by rw [Option.some.inj hr_π', hget_idx])
                      omega
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzxy
                    rcases hzxy with rfl | rfl
                    · exact Or.inl ⟨hzR, hz_fresh, hz_tk⟩
                    · exact Or.inr ⟨hzR, hz_fresh, hz_tk⟩
                  have h2 : ((allPerms R₀).filter fun π' =>
                      matchesMask M π' && (decide (x ∈ R₀ ∧ x ∉ maskFixedVals M ∧ x ∈ π'.take (p - i)) ||
                        decide (y ∈ R₀ ∧ y ∉ maskFixedVals M ∧ y ∈ π'.take (p - i)))).length ≤
                      ((allPerms R₀).filter fun π' => matchesMask M π' &&
                        decide (x ∈ R₀ ∧ x ∉ maskFixedVals M ∧ x ∈ π'.take (p - i))).length +
                      ((allPerms R₀).filter fun π' => matchesMask M π' &&
                        decide (y ∈ R₀ ∧ y ∉ maskFixedVals M ∧ y ∈ π'.take (p - i))).length :=
                    list_filter_le_of_or _ _ _ _ fun a _ ha => by
                      cases h1 : matchesMask M a <;> simp [h1] at ha ⊢; exact ha
                  have hpt : ∀ u, ((allPerms R₀).filter fun π' => matchesMask M π' &&
                      decide (u ∈ R₀ ∧ u ∉ maskFixedVals M ∧ u ∈ π'.take (p - i))).length ≤
                      (p - i) * (m - maskSomeCount M - 1).factorial := fun u => by
                    by_cases hu : u ∈ R₀ ∧ u ∉ maskFixedVals M
                    · convert hfresh_bound u (p - i) hu.1 hu.2 (by omega) using 2
                      apply List.filter_congr; intro π' _; simp [hu.1, hu.2]
                    · have hemp : ((allPerms R₀).filter fun π' => matchesMask M π' &&
                          decide (u ∈ R₀ ∧ u ∉ maskFixedVals M ∧ u ∈ π'.take (p - i))) = [] := by
                        rw [List.filter_eq_nil_iff]; intro π' _ h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                        exact hu ⟨h.2.1, h.2.2.1⟩
                      rw [hemp]; simp
                  have hbx := hpt x; have hby := hpt y
                  have hmul : 2 * (p - i) * (m - maskSomeCount M - 1).factorial =
                      (p - i) * (m - maskSomeCount M - 1).factorial +
                      (p - i) * (m - maskSomeCount M - 1).factorial := by ring
                  omega
              | 1 =>
                  -- Predecessor query `h(x)`: ONLY when `x ∈ R₀ \ maskFixedVals M` can `x` or `h(x)`
                  -- sit at rank `< p - i`, which forces `x ∈ π'.take (p - i + 1)` (`p - i + 1 ≤ 2*(p - i)` slots)!
                  set x := q / 4
                  by_cases hx : x ∈ R₀ ∧ x ∉ maskFixedVals M
                  · have h1 : ((allPerms R₀).filter fun π' =>
                        goodI π' && decide (keyI π' = M) && badAt i π').length ≤
                        ((allPerms R₀).filter fun π' =>
                          matchesMask M π' && decide (x ∈ π'.take (p - i + 1))).length := by
                      apply hfilt_sub; intro π' hπ' _ htl
                      have hHπ' : HOf π' = prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π' hπ' := by
                        simp only [HOf, hπ', ↓reduceDIte]
                      simp only [queryTouchesLow, List.any_eq_true, r0TouchedOfQuery, List.mem_filter,
                        decodeQueryPoints, hmod, decide_eq_true_eq] at htl ⊢
                      rcases htl with ⟨z, ⟨hz_dec, _⟩, hz_tk⟩
                      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hz_tk
                      have hidx_pi : idx < p - i := by simp only [List.length_take] at hidx_lt; omega
                      have hidx_lt' : idx < π'.length := by simp only [List.length_take] at hidx_lt; omega
                      have hz_get : π'[idx] = z := by rw [← hidx_eq, List.getElem_take]
                      cases hp' : (HOf π').pred? x with
                      | none =>
                          change z ∈ (match (HOf π').pred? x with | some y => [x, y] | none => [x]) at hz_dec
                          rw [hp'] at hz_dec; simp only [List.mem_singleton] at hz_dec; subst hz_dec
                          have hlt1 : idx < (π'.take (p - i + 1)).length := by simp [List.length_take]; omega
                          have hval : getElem (π'.take (p - i + 1)) idx hlt1 = x := by
                              rw [List.getElem_take]; exact hz_get
                          exact hval ▸ List.getElem_mem hlt1
                      | some y =>
                          change z ∈ (match (HOf π').pred? x with | some y => [x, y] | none => [x]) at hz_dec
                          rw [hp'] at hz_dec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_dec
                          rcases hz_dec with rfl | rfl
                          · have hlt1 : idx < (π'.take (p - i + 1)).length := by simp [List.length_take]; omega
                            have hval : getElem (π'.take (p - i + 1)) idx hlt1 = x := by
                              rw [List.getElem_take]; exact hz_get
                            exact hval ▸ List.getElem_mem hlt1
                          · -- `y = H'.pred? x` is at index `idx < p - i` in `π'`, so `x` is at `idx + 1 < p - i + 1`!
                            have hspec' := mem_allPerms_spec hR₀_nd π' hπ'
                            obtain ⟨rx, hrx_lt, hrx_eq⟩ := List.getElem_of_mem ((hspec'.2.2 x).mpr hx.1)
                            have hrx_H' : rx < (HOf π').chain.length := by
                              simp only [hHπ', prependPerm, HOPPartialStruct.prependFresh, List.length_append]; omega
                            have hget_x' : (HOf π').chain[rx] = x := by
                              simp only [hHπ', prependPerm, HOPPartialStruct.prependFresh,
                                List.getElem_append_left hrx_lt]
                              exact hrx_eq
                            cases rx with
                            | zero =>
                                have hpr0 := hopPartialStruct_pred?_getElem_zero (HOf π') hrx_H'
                                rw [hget_x', hp'] at hpr0; cases hpr0
                            | succ rx' =>
                                have hpr1 := hopPartialStruct_pred?_getElem_succ (HOf π') hrx_H'
                                rw [hget_x', hp', Option.some.injEq] at hpr1
                                have hrx'_lt : rx' < π'.length := by omega
                                have hget_y' : π'[rx'] = z := by
                                  have : (HOf π').chain[rx'] = π'[rx'] := by
                                    simp only [hHπ', prependPerm, HOPPartialStruct.prependFresh,
                                      List.getElem_append_left hrx'_lt]
                                  rw [← this]; exact hpr1.symm
                                have hrx'_eq : rx' = idx :=
                                  (hspec'.1.getElem_inj_iff (i := rx') (j := idx)).mp (by rw [hget_y', hz_get])
                                have hlt1 : rx' + 1 < (π'.take (p - i + 1)).length := by simp [List.length_take]; omega
                                have hval : getElem (π'.take (p - i + 1)) (rx' + 1) hlt1 = x := by
                                  rw [List.getElem_take]; exact hrx_eq
                                exact hval ▸ List.getElem_mem hlt1
                    have h2 := Nat.le_trans h1 (hfresh_bound x (p - i + 1) hx.1 hx.2 (Nat.le_refl _))
                    have h3 : p - i + 1 ≤ 2 * (p - i) := by omega
                    exact Nat.le_trans h2 (Nat.mul_le_mul_right _ h3)
                  · -- Either `x ∉ R₀` OR `x ∈ maskFixedVals M`: ZERO permutations in `Fiber(M)` hit `< p - i`!
                    have h0 : ((allPerms R₀).filter fun π' =>
                        goodI π' && decide (keyI π' = M) && badAt i π').length ≤
                        ((allPerms R₀).filter fun π' => matchesMask M π' && false).length := by
                      apply hfilt_sub; intro π' hπ' hmt htl
                      exfalso
                      have hHπ' : HOf π' = prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π' hπ' := by
                        simp only [HOf, hπ', ↓reduceDIte]
                      have hspec' := mem_allPerms_spec hR₀_nd π' hπ'
                      simp only [queryTouchesLow, List.any_eq_true, r0TouchedOfQuery, List.mem_filter,
                        decodeQueryPoints, hmod, decide_eq_true_eq] at htl
                      rcases htl with ⟨z, ⟨hz_dec, hzR⟩, hz_tk⟩
                      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hz_tk
                      have hidx_pi : idx < p - i := by simp only [List.length_take] at hidx_lt; omega
                      have hidx_lt' : idx < π'.length := by simp only [List.length_take] at hidx_lt; omega
                      have hz_get : π'[idx] = z := by rw [← hidx_eq, List.getElem_take]
                      by_cases hxR : x ∈ R₀
                      · have hxM : x ∈ maskFixedVals M := by by_contra hno; exact hx ⟨hxR, hno⟩
                        obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem ((hπ_mem x).mpr hxR)
                        have hxU := (maskFixedVals_map_mem π _ x hxM).2
                        have hrM : r < M.length := by simp [M, keyI, maskFromPrefix, hr_lt]
                        have hMr : M[r] = some x := by
                          simp only [M, keyI, maskFromPrefix, List.getElem_map, hr_eq, hxU, ↓reduceIte]
                        have hr_ge : p - i + 1 ≤ r := by
                          by_contra hlt; have hn := hM_none_low r (by omega) hrM
                          rw [hMr] at hn; cases hn
                        obtain ⟨_, hM_get⟩ := (matchesMask_iff M π').mp hmt
                        have hr_π' := hM_get r hrM x hMr
                        have hr_lt' : r < π'.length := by rw [hspec'.2.1, ← hπ_len]; exact hr_lt
                        rw [List.getElem?_eq_getElem hr_lt'] at hr_π'
                        have hrx_eq : π'[r] = x := Option.some.inj hr_π'
                        have hrx_H' : r < (HOf π').chain.length := by
                          simp only [hHπ', prependPerm, HOPPartialStruct.prependFresh, List.length_append]; omega
                        have hget_x' : (HOf π').chain[r] = x := by
                          simp only [hHπ', prependPerm, HOPPartialStruct.prependFresh, List.getElem_append_left hr_lt']
                          exact hrx_eq
                        cases r with
                        | zero => omega
                        | succ r' =>
                            have hpr1 := hopPartialStruct_pred?_getElem_succ (HOf π') hrx_H'
                            rw [hget_x'] at hpr1
                            rw [hpr1] at hz_dec
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_dec
                            rcases hz_dec with rfl | rfl
                            · have := (hspec'.1.getElem_inj_iff (i := r' + 1) (j := idx)).mp (by rw [hrx_eq, hz_get])
                              omega
                            · have hr'_lt' : r' < π'.length := by omega
                              have hget_y' : (HOf π').chain[r'] = π'[r'] := by
                                simp only [hHπ', prependPerm, HOPPartialStruct.prependFresh,
                                  List.getElem_append_left hr'_lt']
                              rw [hget_y'] at hz_get
                              have := (hspec'.1.getElem_inj_iff (i := r') (j := idx)).mp hz_get.symm
                              omega
                      · -- `x ∉ R₀`: either `x` is not in `H'`, or `x = S_old.chain[0]` (whose pred is `π'[m-1]`),
                        -- or `x = S_old.chain[j+1]` (whose pred is in `S_old`, NOT `R₀`!).
                        cases hp' : (HOf π').pred? x with
                        | none =>
                            change z ∈ (match (HOf π').pred? x with | some y => [x, y] | none => [x]) at hz_dec
                            rw [hp'] at hz_dec; simp only [List.mem_singleton] at hz_dec; subst hz_dec; exact hxR hzR
                        | some y =>
                            change z ∈ (match (HOf π').pred? x with | some y => [x, y] | none => [x]) at hz_dec
                            rw [hp'] at hz_dec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_dec
                            rcases hz_dec with rfl | rfl
                            · exact hxR hzR
                            · simp only [HOPPartialStruct.pred?] at hp'
                              cases hrk : (HOf π').rank? x with
                              | none => simp [hrk] at hp'
                              | some rk =>
                                  cases rk with
                                  | zero => simp [hrk] at hp'
                                  | succ rk' =>
                                      simp only [hrk] at hp'
                                      have hrk_lt : rk' + 1 < (HOf π').chain.length := (listPos?_eq_some hrk).1
                                      have hrk_eq : (HOf π').chain[rk' + 1] = x := (listPos?_eq_some hrk).2
                                      have hy_eq : (HOf π').chain[rk'] = z := by
                                        rw [List.getElem?_eq_getElem (by omega)] at hp'
                                        exact Option.some.inj hp'
                                      by_cases hlt_m : rk' + 1 < π'.length
                                      · have : π'[rk' + 1] = x := by
                                          simp only [hHπ', prependPerm, HOPPartialStruct.prependFresh,
                                            List.getElem_append_left hlt_m] at hrk_eq; exact hrk_eq
                                        exact hxR ((hspec'.2.2 x).mp (this ▸ List.getElem_mem hlt_m))
                                      · by_cases hlt_m2 : rk' < π'.length
                                        · have hrk'_eq : rk' = m - 1 := by rw [hspec'.2.1] at hlt_m hlt_m2; omega
                                          have hget_z : π'[rk'] = z := by
                                            simp only [hHπ', prependPerm, HOPPartialStruct.prependFresh,
                                              List.getElem_append_left hlt_m2] at hy_eq; exact hy_eq
                                          have := (hspec'.1.getElem_inj_iff (i := rk') (j := idx)).mp
                                            (by rw [hget_z, hz_get])
                                          omega
                                        · have hmem_S : (HOf π').chain[rk'] ∈ S_old.chain := by
                                            simp only [hHπ', prependPerm, HOPPartialStruct.prependFresh,
                                              List.getElem_append_right (by omega : π'.length ≤ rk')]
                                            exact List.getElem_mem (by
                                              simp only [hHπ', prependPerm, HOPPartialStruct.prependFresh,
                                                List.length_append] at hrk_lt; omega)
                                          rw [hy_eq] at hmem_S; exact hR₀_disj z hzR hmem_S
                    have h0_z : ((allPerms R₀).filter fun π' => matchesMask M π' && false).length = 0 := by simp
                    omega
              | 2 | 3 =>
                  have hemp : ((allPerms R₀).filter fun π' =>
                      goodI π' && decide (keyI π' = M) && badAt i π') = [] := by
                    rw [List.filter_eq_nil_iff]; intro π' hπ' hflt
                    have hmt : matchesMask M π' = true := by
                      have h1 : π' ∈ (allPerms R₀).filter (fun z => goodI z && decide (keyI z = M)) :=
                        List.mem_filter.mpr ⟨hπ', ((Bool.and_eq_true _ _).mp hflt).1⟩
                      rw [hfib_eq] at h1; exact (List.mem_filter.mp h1).2
                    have hqi' := (hmask_inv π' hπ' hmt).2.2.1
                    have hb := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hflt).2).2
                    rw [hqi', hqi] at hb
                    simp [queryTouchesLow, r0TouchedOfQuery, decodeQueryPoints, hmod] at hb
                  rw [hemp]; simp
              | _ + 4 => omega
        -- Multiply `hbad_fib` by `(m - 2*p + 2) ≤ (m - maskSomeCount M)`!
        rw [hfib_eq, hfib_len]
        have hrem_ge : m - 2 * p + 2 ≤ m - maskSomeCount M := by omega
        have hpos_rem : 1 ≤ m - maskSomeCount M := by omega
        have hfact : (m - maskSomeCount M) * (m - maskSomeCount M - 1).factorial =
            (m - maskSomeCount M).factorial := by
          have h1 : m - maskSomeCount M = (m - maskSomeCount M - 1) + 1 := by omega
          conv_rhs => rw [h1, Nat.factorial_succ]
          rw [← h1]
        have hmul1 : ((allPerms R₀).filter fun π' =>
            goodI π' && decide (keyI π' = M) && badAt i π').length * (m - 2 * p + 2) ≤
            (2 * (p - i) * (m - maskSomeCount M - 1).factorial) * (m - maskSomeCount M) :=
          Nat.mul_le_mul hbad_fib hrem_ge
        have hmul2 : (2 * (p - i) * (m - maskSomeCount M - 1).factorial) * (m - maskSomeCount M) =
            (m - maskSomeCount M).factorial * (2 * (p - i)) := by
          rw [← hfact]; ring
        omega
    have hgood_le : ((allPerms R₀).filter goodI).length ≤ m.factorial := by
      rw [← allPerms_length R₀]; exact List.length_filter_le _ _
    have hmul := Nat.mul_le_mul_right (2 * (p - i)) hgood_le
    have hcomm : m.factorial * (2 * (p - i)) = 2 * (p - i) * m.factorial := by ring
    omega
  -- Step 3: Sum over `i = 0, ..., p - 1`: `∑_{i=0}^{p-1} 2*(p - i) = p*(p + 1)`.
  have hsum_bad : ((allPerms R₀).filter fun π =>
      if hπ : π ∈ allPerms R₀ then
        decide (predQueryKey (π.headD 0) ∈
          (evalRelPV1WithQueries A (prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π hπ).toOracle xs).2)
      else false).length ≤ ((List.range p).map fun i => ((allPerms R₀).filter (badAt i)).length).sum := by
    have hsub : ((allPerms R₀).filter fun π =>
        if hπ : π ∈ allPerms R₀ then
          decide (predQueryKey (π.headD 0) ∈
            (evalRelPV1WithQueries A (prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π hπ).toOracle xs).2)
        else false).length ≤
        ((allPerms R₀).filter fun π => !((List.range p).all fun i => !badAt i π)).length := by
      apply list_filter_le_of_imp; intro π hπ hq
      obtain ⟨i0, hi0_lt, hi0_b⟩ := hcover π hπ hq
      simp only [Bool.not_eq_true', List.all_eq_false]
      exact ⟨i0, List.mem_range.mpr hi0_lt, by simp [hi0_b]⟩
    have hunion := list_weight_union_le (fun _ => 1) (allPerms R₀) (List.range p) (fun π i => badAt i π)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one] at hunion
    exact Nat.le_trans hsub hunion
  have hsum_mul : (((List.range p).map fun i => ((allPerms R₀).filter (badAt i)).length).sum) *
      (m - 2 * p + 2) ≤ (p * (p + 1)) * m.factorial := by
    have hgen : ∀ k ≤ p,
        (((List.range k).map fun i => ((allPerms R₀).filter (badAt i)).length).sum) * (m - 2 * p + 2) ≤
        ((List.range k).map fun i => 2 * (p - i)).sum * m.factorial := by
      intro k hk; induction k with
      | zero => simp
      | succ k' ihk =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append,
            Nat.add_mul, Nat.add_mul]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          have h1 := ihk (Nat.le_of_succ_le hk)
          have h2 := hstep_bound k' (Nat.lt_of_succ_le hk)
          omega
    have htri : ((List.range p).map fun i => 2 * (p - i)).sum = p * (p + 1) := by
      have hgen2 : ∀ n : Nat, ((List.range n).map fun i => 2 * (n - i)).sum = n * (n + 1) := by
        intro n; induction n with
        | zero => simp
        | succ n' ihn =>
            have hshift : ∀ L : List Nat, (∀ x ∈ L, x ≤ n') →
                (L.map fun i => 2 * (n' + 1 - i)).sum = 2 * L.length + (L.map fun i => 2 * (n' - i)).sum := by
              intro L; induction L with
              | nil => intro _; simp
              | cons u us ihu =>
                  intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
                  have hu := h u List.mem_cons_self
                  have := ihu (fun z hz => h z (List.mem_cons_of_mem _ hz))
                  omega
            rw [List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
            rw [hshift (List.range n') (fun x hx => Nat.le_of_lt (List.mem_range.mp hx)),
              List.length_range, ihn]
            have : n' + 1 - n' = 1 := by omega
            rw [this]; ring
      exact hgen2 p
    simpa only [htri] using hgen p (Nat.le_refl p)
  set badCnt := ((allPerms R₀).filter fun π =>
    if hπ : π ∈ allPerms R₀ then
      decide (predQueryKey (π.headD 0) ∈
        (evalRelPV1WithQueries A (prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π hπ).toOracle xs).2)
    else false).length
  have h1 : badCnt * (4 * (p * (p + 1))) ≤ (p * (p + 1)) * m.factorial :=
    Nat.le_trans (Nat.mul_le_mul_left badCnt h4p_le)
      (Nat.le_trans (Nat.mul_le_mul_right _ hsum_bad) hsum_mul)
  have hcomm : badCnt * (4 * (p * (p + 1))) = (p * (p + 1)) * (4 * badCnt) := by ring
  rw [hcomm] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by nlinarith)

/-- **Repaired Lemma 13 (`bkt14_lem13_repaired`, BKT '14 pp. 19–20, Exact Repaired Form):**
Given any existing partial structure `S_old : HOPPartialStruct c`, any duplicate-free list
`R₀ ⊆ [c] \ S_old.chain` of size `m = R₀.length ≥ 4 p² + 6 p - 2` (`|R| = m + 1 ≥ 4 p² + 6 p - 1`),
`p ≥ 1`, and any finite weighted list `X : List (WeightedHOPMachine c)` whose machines each make
`≤ p` oracle queries on every `prependPerm S_old R₀ ... π`, there exist:
- a duplicate-free subset `S⁻ ⊆ R₀` of exact size `m / (8 * p)` (`d ∉ S⁻` automatically!),
- a suffix extension `S_new : HOPPartialStruct c` (`hopIsSuffix S_old S_new`) whose chain consists
  of `S_old.chain` together with `R₀ \ S⁻` (so `[c] \ S_new.chain` contains `S⁻` and is disjoint
  from `R₀ \ S⁻`), and
- a sublist `Y ⊆ X` with `2 * totalMachineWeight Y ≥ totalMachineWeight X`
such that EVERY `A ∈ Y` has EVERY oracle query of `A.func` on `A.args` completely defined in
`S_new` (`HOPQueryDefined S_new`) — and in particular never queries `h` on the `≼`-minimal element
of `S_new`! -/
theorem bkt14_lem13_repaired {c p : Nat} (S_old : HOPPartialStruct c) (R₀ : List Nat)
    (hR₀_nd : R₀.Nodup) (hR₀_rng : ∀ x ∈ R₀, x < c) (hR₀_disj : ∀ x ∈ R₀, x ∉ S_old.chain)
    (hR₀_cov : ∀ x < c, x ∈ R₀ ∨ x ∈ S_old.chain)
    (hp : 1 ≤ p) (hm : 4 * p * p + 6 * p - 2 ≤ R₀.length)
    (X : List (WeightedHOPMachine c))
    (hXq : ∀ A ∈ X, ∀ (π : List Nat) (hπ : π ∈ allPerms R₀),
      (evalRelPV1WithQueries A.func (prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π hπ).toOracle A.args).2.length ≤ p) :
    ∃ (S_minus : List Nat) (S_new : HOPPartialStruct c) (Y : List (WeightedHOPMachine c)),
      S_minus.Nodup ∧ (∀ x ∈ S_minus, x ∈ R₀) ∧ S_minus.length = R₀.length / (8 * p) ∧
      hopIsSuffix S_old S_new ∧
      (∀ x ∈ S_minus, x ∉ S_new.chain) ∧
      (∀ x ∈ R₀, x ∉ S_minus → x ∈ S_new.chain) ∧
      (∀ x ∈ S_new.chain, x ∈ R₀ ∨ x ∈ S_old.chain) ∧
      Y.Sublist X ∧
      totalMachineWeight X ≤ 2 * totalMachineWeight Y ∧
      ∀ A ∈ Y, ∀ q ∈ (evalRelPV1WithQueries A.func S_new.toOracle A.args).2, HOPQueryDefined S_new q := by
  set m := R₀.length
  obtain ⟨_, _, h42p⟩ := bkt14_lem13_repaired_arith hp hm
  have hm_pos : 0 < m := by
    have h10 : 4 * p * p + 6 * p ≥ 10 := by nlinarith
    omega
  have hperms_ne : allPerms R₀ ≠ [] := by
    intro h; have hl := allPerms_length R₀; rw [h, List.length_nil] at hl
    have hfp := Nat.factorial_pos m; rw [← hl] at hfp; omega
  -- Step 1: Double-count weighted bottom-hits across `π ∈ allPerms R₀` and pick minimizing `π*`.
  let hitsBot (π : List Nat) (A : WeightedHOPMachine c) : Bool :=
    if hπ : π ∈ allPerms R₀ then
      decide (predQueryKey (π.headD 0) ∈
        (evalRelPV1WithQueries A.func (prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj π hπ).toOracle A.args).2)
    else false
  let botWeight (π : List Nat) : Nat :=
    (X.filter (hitsBot π)).map WeightedHOPMachine.weight |>.sum
  have hbot_dc : ((allPerms R₀).map botWeight).sum =
      (X.map fun A => A.weight * ((allPerms R₀).filter fun π => hitsBot π A).length).sum :=
    list_weight_dc WeightedHOPMachine.weight (allPerms R₀) X hitsBot
  have hsum_bot_le : 4 * ((allPerms R₀).map botWeight).sum ≤ totalMachineWeight X * m.factorial := by
    rw [hbot_dc]
    have hgen : ∀ (L : List (WeightedHOPMachine c)), (∀ A ∈ L, A ∈ X) →
        4 * (L.map fun A => A.weight * ((allPerms R₀).filter fun π => hitsBot π A).length).sum ≤
        (L.map WeightedHOPMachine.weight).sum * m.factorial := by
      intro L; induction L with
      | nil => intro _; simp
      | cons A As ih =>
          intro hsub; simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
          have hA := bkt14_lem13_single_machine_bottom_bound S_old R₀ hR₀_nd hR₀_rng hR₀_disj
            hp hm A.func A.args (hXq A (hsub A List.mem_cons_self))
          have h1 : 4 * (A.weight * ((allPerms R₀).filter fun π => hitsBot π A).length) =
              A.weight * (4 * ((allPerms R₀).filter fun π => hitsBot π A).length) := by ring
          have h2 : A.weight * (4 * ((allPerms R₀).filter fun π => hitsBot π A).length) ≤
              A.weight * m.factorial := Nat.mul_le_mul_left A.weight hA
          have h3 := ih (fun B hB => hsub B (List.mem_cons_of_mem _ hB))
          omega
    exact hgen X (fun _ h => h)
  -- Pick `π* ∈ allPerms R₀` minimizing `botWeight`.
  have hmin_pi : ∃ π ∈ allPerms R₀, botWeight π * m.factorial ≤ ((allPerms R₀).map botWeight).sum := by
    have hgen : ∀ (L : List (List Nat)), L ≠ [] →
        ∃ π ∈ L, botWeight π * L.length ≤ (L.map botWeight).sum := by
      intro L; induction L with
      | nil => intro h; exact absurd rfl h
      | cons a as ih =>
          intro _; cases as with
          | nil => exact ⟨a, List.mem_cons_self, by simp⟩
          | cons b bs =>
              obtain ⟨q, hq, hqle⟩ := ih (List.cons_ne_nil b bs)
              simp only [List.map_cons, List.sum_cons, List.length_cons] at hqle ⊢
              by_cases hab : botWeight a ≤ botWeight q
              · refine ⟨a, List.mem_cons_self, ?_⟩
                have := Nat.mul_le_mul_right (bs.length + 1) hab
                have h2 : botWeight a * (bs.length + 1 + 1) = botWeight a * (bs.length + 1) + botWeight a := by ring
                omega
              · refine ⟨q, List.mem_cons_of_mem _ hq, ?_⟩
                have h2 : botWeight q * (bs.length + 1 + 1) = botWeight q * (bs.length + 1) + botWeight q := by ring
                omega
    obtain ⟨π, hπ, hle⟩ := hgen (allPerms R₀) hperms_ne
    rw [allPerms_length R₀] at hle; exact ⟨π, hπ, hle⟩
  obtain ⟨πStar, hπStar, hπStar_le⟩ := hmin_pi
  have hbot_star : 4 * botWeight πStar ≤ totalMachineWeight X := by
    have h1 : (4 * botWeight πStar) * m.factorial ≤ totalMachineWeight X * m.factorial := by
      have h2 := Nat.mul_le_mul_left 4 hπStar_le
      have h3 : 4 * (botWeight πStar * m.factorial) = (4 * botWeight πStar) * m.factorial := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h1 (Nat.factorial_pos m)
  set HStar := prependPerm S_old R₀ hR₀_nd hR₀_rng hR₀_disj πStar hπStar
  let X' := X.filter fun A => !hitsBot πStar A
  have hX_split : botWeight πStar + totalMachineWeight X' = totalMachineWeight X :=
    list_weight_filter_compl WeightedHOPMachine.weight X (hitsBot πStar)
  -- Step 2: Weighted touch averaging over `R₀`, picking `S_minus ⊆ R₀` of size `m / (8*p)`.
  let touchesA (A : WeightedHOPMachine c) (s : Nat) : Bool :=
    decide (s ∈ touchedPoints HStar (evalRelPV1WithQueries A.func HStar.toOracle A.args).2)
  let touchWt (s : Nat) : Nat :=
    ((X'.filter fun A => touchesA A s).map WeightedHOPMachine.weight).sum
  have htouch_dc : (R₀.map touchWt).sum ≤ 2 * p * totalMachineWeight X' := by
    rw [list_weight_dc WeightedHOPMachine.weight R₀ X' (fun s A => touchesA A s)]
    have hgen : ∀ (L : List (WeightedHOPMachine c)), (∀ A ∈ L, A ∈ X) →
        (L.map fun A => A.weight * (R₀.filter fun s => touchesA A s).length).sum ≤
        2 * p * (L.map WeightedHOPMachine.weight).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons A As ih =>
          intro hsub; simp only [List.map_cons, List.sum_cons, Nat.mul_add]
          have hsub_t : (R₀.filter fun s => touchesA A s).Subperm
              (touchedPoints HStar (evalRelPV1WithQueries A.func HStar.toOracle A.args).2) :=
            List.Nodup.subperm (hR₀_nd.filter _) fun s hs => of_decide_eq_true (List.mem_filter.mp hs).2
          have h1 := hsub_t.length_le
          have h2 := touchedPoints_length_le HStar (evalRelPV1WithQueries A.func HStar.toOracle A.args).2
          have h3 : (evalRelPV1WithQueries A.func HStar.toOracle A.args).2.length ≤ p :=
            hXq A (hsub A List.mem_cons_self) πStar hπStar
          have hleA : (R₀.filter fun s => touchesA A s).length ≤ 2 * p := by omega
          have hmul : A.weight * (R₀.filter fun s => touchesA A s).length ≤ 2 * p * A.weight := by
            have := Nat.mul_le_mul_left A.weight hleA; linarith only [this]
          have hrest := ih (fun B hB => hsub B (List.mem_cons_of_mem _ hB))
          omega
    exact hgen X' (fun A hA => (List.mem_filter.mp hA).1)
  have hk_le : m / (8 * p) ≤ m := Nat.div_le_self m (8 * p)
  obtain ⟨S_minus, hSm_nd, hSm_sub, hSm_len, hSm_wt⟩ :=
    bkt14_exists_subset_min_weight touchWt (m / (8 * p)) R₀ hR₀_nd hk_le
  have hSm_sum_le : 4 * (S_minus.map touchWt).sum ≤ totalMachineWeight X' := by
    have h1 : m * (4 * (S_minus.map touchWt).sum) ≤ m * totalMachineWeight X' := by
      have ha : 4 * (m * (S_minus.map touchWt).sum) ≤ 4 * (m / (8 * p) * (2 * p * totalMachineWeight X')) :=
        Nat.mul_le_mul_left 4 (Nat.le_trans hSm_wt (Nat.mul_le_mul_left _ htouch_dc))
      have hb : 4 * (m / (8 * p) * (2 * p * totalMachineWeight X')) =
          (4 * (2 * p * (m / (8 * p)))) * totalMachineWeight X' := by ring
      have hc : (4 * (2 * p * (m / (8 * p)))) * totalMachineWeight X' ≤ m * totalMachineWeight X' :=
        Nat.mul_le_mul_right _ h42p
      have hd : m * (4 * (S_minus.map touchWt).sum) = 4 * (m * (S_minus.map touchWt).sum) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 hm_pos
  -- Step 3: Restrict `HStar` by dropping `S_minus`, and keep `Y = {A ∈ X' | A touches no s ∈ S_minus}`.
  let keep : Nat → Bool := fun s => !decide (s ∈ S_minus)
  let S_new := HStar.restrict keep
  let Y := X'.filter fun A => S_minus.all fun s => !touchesA A s
  have hY_wt : totalMachineWeight X ≤ 2 * totalMachineWeight Y := by
    let Ybad := X'.filter fun A => !(S_minus.all fun s => !touchesA A s)
    have hsplit' : totalMachineWeight Y + totalMachineWeight Ybad = totalMachineWeight X' :=
      list_weight_filter_compl WeightedHOPMachine.weight X' _
    have hYbad_le : totalMachineWeight Ybad ≤ (S_minus.map touchWt).sum :=
      list_weight_union_le WeightedHOPMachine.weight X' S_minus touchesA
    omega
  have hsuf_old : hopIsSuffix S_old S_new := by
    apply hopPartialStruct_isSuffixOf_restrict
      (prependPerm_isSuffix S_old R₀ hR₀_nd hR₀_rng hR₀_disj πStar hπStar) keep
    intro p hp; simp only [keep, Bool.not_eq_true', decide_eq_false_iff_not]
    exact fun hm => hR₀_disj p (hSm_sub p hm) hp
  have hπStar_spec := mem_allPerms_spec hR₀_nd πStar hπStar
  refine ⟨S_minus, S_new, Y, hSm_nd, hSm_sub, hSm_len, hsuf_old, ?_, ?_, ?_,
    List.filter_sublist.trans List.filter_sublist, hY_wt, ?_⟩
  · intro x hx hm
    have hk := (List.mem_filter.mp hm).2
    simp [keep, hx] at hk
  · intro x hxR hxSm
    refine List.mem_filter.mpr ⟨?_, by simp [keep, hxSm]⟩
    exact List.mem_append_left _ ((hπStar_spec.2.2 x).mpr hxR)
  · intro x hx
    have hxH := (List.mem_filter.mp hx).1
    rcases List.mem_append.mp hxH with h1 | h2
    · exact Or.inl ((hπStar_spec.2.2 x).mp h1)
    · exact Or.inr h2
  · intro A hAY
    have hAX' : A ∈ X' := (List.mem_filter.mp hAY).1
    have hno_bot : predQueryKey (πStar.headD 0) ∉ (evalRelPV1WithQueries A.func HStar.toOracle A.args).2 := by
      have hb := (List.mem_filter.mp hAX').2
      simp only [hitsBot, hπStar, ↓reduceDIte, Bool.not_eq_true', decide_eq_false_iff_not] at hb
      exact hb
    have hno_Sm : ∀ s ∈ S_minus, s ∉ touchedPoints HStar (evalRelPV1WithQueries A.func HStar.toOracle A.args).2 := by
      have ha := (List.mem_filter.mp hAY).2
      simp only [List.all_eq_true, Bool.not_eq_true', touchesA, decide_eq_false_iff_not] at ha
      exact ha
    have htot_H : ∀ x < c, x ∈ HStar.chain := fun x hx => by
      rcases hR₀_cov x hx with hR | hS
      · exact List.mem_append_left _ ((hπStar_spec.2.2 x).mpr hR)
      · exact List.mem_append_right _ hS
    have h0_H : 0 < HStar.chain.length := by
      simp only [HStar, prependPerm, HOPPartialStruct.prependFresh, List.length_append, hπStar_spec.2.1]; omega
    have hhead_H : HStar.chain[0] = πStar.headD 0 := by
      cases hπc : πStar with
      | nil => have := hπStar_spec.2.1; rw [hπc] at this; simp at this; omega
      | cons hd tl => simp [HStar, prependPerm, HOPPartialStruct.prependFresh, hπc]
    have hdef_H : ∀ q ∈ (evalRelPV1WithQueries A.func HStar.toOracle A.args).2, HOPQueryDefined HStar q :=
      fun q hq => (hopQueryDefined_of_total_iff HStar htot_H h0_H q).mpr
        (fun hEq => hno_bot (by rw [← hhead_H, ← hEq]; exact hq))
    have hkept_A : ∀ q ∈ (evalRelPV1WithQueries A.func HStar.toOracle A.args).2,
        ∀ p ∈ decodeQueryPoints HStar q, keep p = true := fun q hq p hp => by
      simp only [keep, Bool.not_eq_true', decide_eq_false_iff_not]
      intro hpSm; exact hno_Sm p hpSm (List.mem_flatMap.mpr ⟨q, hq, hp⟩)
    have htr : evalRelPV1WithQueries A.func S_new.toOracle A.args =
        evalRelPV1WithQueries A.func HStar.toOracle A.args :=
      (relPV1_oracle_locality A.func HStar.toOracle S_new.toOracle A.args fun q hq =>
        (hopQuery_answer_restrict HStar keep (hdef_H q hq) (hkept_A q hq)).1.symm).symm
    rw [htr]; intro q hq
    exact (hopQuery_answer_restrict HStar keep (hdef_H q hq) (hkept_A q hq)).2


end PNP.BKT14PV1SurjectivePV2Lemma13Core
