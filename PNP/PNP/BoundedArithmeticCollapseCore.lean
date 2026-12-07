/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussS12WitnessingCore
import PNP.BussS12Witnessing

/-!
# Bounded-Arithmetic Core: Binary Arithmetic, Hierarchy Classes, `T¹₂`, `S²₂`, and `T¹₂ ⊆ S²₂`

This module provides the foundational bounded-arithmetic machinery used by
`PNP.BoundedArithmeticCollapseTheorem`:

1. **Pure `PV₁` Binary Arithmetic, `ArithBasicAx`, and Bounded Quantifier Hierarchy:**
   - Pure Cobham `PV₁` binary predecessor (`predFunc`), addition (`addFunc`), and interval-halving
     step (`halvePowFunc`), together with quantifier-free `BASIC` axioms (`ArithBasicAx`).
   - Syntactic bounded hierarchy predicates `IsPi1b`, `IsSigma2b`, `IsPi2b`, `IsSigmaKb`, `IsPiKb`,
     monotonicity (`isSigmaKb_piKb_mono`), syntactic `Π₁ᵇ ↔ ¬Σ₁ᵇ` dualization (`dualNeg`), and
     choice-free `Σ₁ᵇ` / `Π₁ᵇ` Boolean decidability (`evalSigma1bBool`, `sat_dualNeg_iff`).
2. **Syntactic `T¹₂` / `S²₂` Calculi and Buss's (1986) `T¹₂ ⊆ S²₂` Inclusion:**
   - Defines Gentzen sequent calculi `T12Proof` (`S¹₂` + `ArithBasicAx` + linear `Σ₁ᵇ-IND`) and
     `S22Proof` (`S¹₂` + `ArithBasicAx` + `(Σ₁ᵇ ∪ Π₁ᵇ)` negation/implication + `Π₁ᵇ` bounded
     universal rules + `Σ₂ᵇ`-cut + `Σ₂ᵇ-PIND`).
   - Proves `s12_to_t12`, `s12_to_s22`, `s22_sound`, `t12_embeds_into_s22` (deriving `Σ₁ᵇ-IND`
     from `Σ₂ᵇ-PIND` on Buss's binary-search interval-halving predicate `halvingPred`), and
     `t12_sound`.

## Scope Notes

- `T12Proof` and `S22Proof` formalize free-cut-free sequent calculi directly (`Σ₁ᵇ`-cut in `T¹₂`
  and `Σ₂ᵇ`-cut in `S²₂`); Gentzen free-cut elimination from arbitrary unbounded cuts is assumed
  as the normal-form presentation of both calculi.
- Quantifier-free `BASIC` axioms `ArithBasicAx` extend `BussBasicAx` for binary addition,
  successor, minimum selection, and power-of-two halving (each proved `IsSigma0b = true` and sound
  in `Nat`).
-/

namespace PNP.BoundedArithmeticCollapseCore

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.CoNPQuestionsAndKPT

/-! ## Section 1: Pure `PV₁` Binary Arithmetic, `ArithBasicAx`, and Bounded Quantifier Hierarchy -/

/-! ### Cobham `PV₁` Binary Predecessor, Addition, and Power-of-Two Halving -/

/-- Pure Cobham `PV₁` binary predecessor function `x ↦ x - 1` via `lrn`. -/
def predFunc : PV1Func false 1 :=
  .lrn (.zero 0)
    (.comp .s1 (fun _ => .proj 1))
    (.comp .s0 (fun _ => .comp .half (fun _ => .proj 0)))
    (.proj 0)

/-- Syntactic predecessor term `pred(t) = t - 1`. -/
def predTerm {ctx : Nat} (t : PV1Term false ctx) : PV1Term false ctx :=
  .app predFunc (fun _ => t)

/-- `predFunc` computes `xs 0 - 1` on every unary input. -/
theorem evalPV1Pure_predFunc (xs : Fin 1 → Nat) :
    evalPV1Pure predFunc xs = xs 0 - 1 := by
  rw [predFunc, evalPV1Pure_lrn]
  have hbase : evalPV1Pure (.zero 0) (tailEnv xs) = 0 := rfl
  have hs0 : (fun cur prev => evalPV1Pure (.comp .s1 (fun _ => .proj 1))
      (consEnv cur (consEnv prev (tailEnv xs)))) = (fun _ prev => 2 * prev + 1) := rfl
  have hs1 : (fun cur prev => evalPV1Pure (.comp .s0 (fun _ => .comp .half (fun _ => .proj 0)))
      (consEnv cur (consEnv prev (tailEnv xs)))) = (fun cur _ => 2 * (cur / 2)) := rfl
  have hbd : (fun cur => evalPV1Pure (.proj 0) (consEnv cur (tailEnv xs))) = (fun cur => cur) := rfl
  rw [hbase, hs0, hs1, hbd]
  have hgen : ∀ x : Nat,
      evalLRN 0 (fun _ prev => 2 * prev + 1) (fun cur _ => 2 * (cur / 2)) (fun cur => cur) x =
        x - 1 := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
        cases x with
        | zero => rw [evalLRN]
        | succ m =>
            rw [evalLRN]
            have hih := ih ((m + 1) / 2) (by omega)
            change Nat.min
              (if (m + 1) % 2 = 0 then
                2 * evalLRN 0 (fun _ prev => 2 * prev + 1) (fun cur _ => 2 * (cur / 2))
                  (fun cur => cur) ((m + 1) / 2) + 1
              else 2 * ((m + 1) / 2)) (m + 1) = m
            by_cases hm : (m + 1) % 2 = 0
            · simp only [hm, ↓reduceIte, hih]
              have hdiv : 1 ≤ (m + 1) / 2 := by omega
              have heq : 2 * ((m + 1) / 2 - 1) + 1 = m := by omega
              rw [heq]; exact Nat.min_eq_left (by omega)
            · simp only [hm, ↓reduceIte]
              have heq : 2 * ((m + 1) / 2) = m := by omega
              rw [heq]; exact Nat.min_eq_left (by omega)
  exact hgen (xs 0)

/-- Evaluating `predTerm t` yields `evalTermPure ρ t - 1`. -/
@[simp] theorem evalTermPure_predTerm {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (predTerm t) = evalTermPure ρ t - 1 :=
  evalPV1Pure_predFunc _

/-- Syntactic successor term `succ(t) = t + 1`. -/
def succTerm {ctx : Nat} (t : PV1Term false ctx) : PV1Term false ctx :=
  .app succFunc (fun _ => t)

/-- Evaluating `succTerm t` yields `evalTermPure ρ t + 1`. -/
@[simp] theorem evalTermPure_succTerm {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (succTerm t) = evalTermPure ρ t + 1 :=
  evalPV1Pure_succFunc _

/-- Extract bit `i` (`(x / 2 ^ i) % 2`) as `0` or `1` in Cobham `PV₁`. -/
def bitAtFunc : PV1Func false 2 :=
  .comp modPow2Func (vec2 (.comp shrFunc (vec2 (.proj 0) (.proj 1))) (onePV1 2))

/-- `bitAtFunc` computes `(xs 0 / 2 ^ xs 1) % 2`. -/
theorem evalPV1Pure_bitAtFunc (xs : Fin 2 → Nat) :
    evalPV1Pure bitAtFunc xs = (xs 0 / 2 ^ xs 1) % 2 := by
  simp only [bitAtFunc, evalPV1Pure_comp, evalPV1Pure_modPow2Func, evalPV1Pure_shrFunc,
    evalPV1Pure_onePV1, evalPV1Pure_proj, vec2_zero, vec2_one, Nat.pow_one]

/-- First pass of `addFunc`: accumulates `(carry, revSum)` along bit indices `0..|cur|`. -/
def addRevLoop : PV1Func false 3 :=
  let bitX0 : PV1Func false 2 := .comp modPow2Func (vec2 (.proj 0) (onePV1 2))
  let bitY0 : PV1Func false 2 := .comp modPow2Func (vec2 (.proj 1) (onePV1 2))
  let sum0 : PV1Func false 2 :=
    iteFn (.comp .eqB (vec2 bitX0 bitY0)) (.zero 2) (onePV1 2)
  let carry0 : PV1Func false 2 := andBoolFn bitX0 bitY0
  let base : PV1Func false 2 := pairFn carry0 sum0
  let pos : PV1Func false 4 := .comp bitLenFunc (fun _ => .proj 0)
  let bx : PV1Func false 4 := .comp bitAtFunc (vec2 (.proj 2) pos)
  let by_ : PV1Func false 4 := .comp bitAtFunc (vec2 (.proj 3) pos)
  let cPrev : PV1Func false 4 := fstFn (.proj 1)
  let revPrev : PV1Func false 4 := sndFn (.proj 1)
  let bEq : PV1Func false 4 := .comp .eqB (vec2 bx by_)
  let sumBit : PV1Func false 4 :=
    iteFn cPrev (iteFn bEq (onePV1 4) (.zero 4)) (iteFn bEq (.zero 4) (onePV1 4))
  let cNext : PV1Func false 4 :=
    iteFn cPrev (orBoolFn bx by_) (andBoolFn bx by_)
  let revNext : PV1Func false 4 :=
    iteFn sumBit (.comp .s1 (fun _ => revPrev)) (.comp .s0 (fun _ => revPrev))
  let step : PV1Func false 4 := pairFn cNext revNext
  .lrn base step step (polyBoundFunc 3 ⟨3, 1, by omega⟩)

/-- Second pass of `addFunc`: reverses `bitLen cur + 1` low bits of `revSum` back to MSB-first order. -/
def revBitsLoop : PV1Func false 2 :=
  let base : PV1Func false 1 := .comp modPow2Func (vec2 (.proj 0) (onePV1 1))
  let pos : PV1Func false 3 := .comp bitLenFunc (fun _ => .proj 0)
  let bit : PV1Func false 3 := .comp bitAtFunc (vec2 (.proj 2) pos)
  let step : PV1Func false 3 :=
    iteFn bit (.comp .s1 (fun _ => .proj 1)) (.comp .s0 (fun _ => .proj 1))
  .lrn base step step (polyBoundFunc 2 ⟨2, 1, by omega⟩)

/-- Pure Cobham `PV₁` binary addition function `(x, y) ↦ x + y`. -/
def addFunc : PV1Func false 2 :=
  let maxXY : PV1Func false 2 := max2Func
  let revSum : PV1Func false 2 := sndFn (.comp addRevLoop (vec3 maxXY (.proj 0) (.proj 1)))
  .comp revBitsLoop (vec2 maxXY revSum)

/-- Syntactic addition term `t₁ + t₂` in pure `PV₁`. -/
def addTerm {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PV1Term false ctx :=
  .app addFunc (vec2 t₁ t₂)

private theorem eq_of_bits_lt_two_pow : ∀ {n a b : Nat},
    a < 2 ^ n → b < 2 ^ n →
    (∀ j, j < n → (a / 2 ^ j) % 2 = (b / 2 ^ j) % 2) → a = b := by
  intro n
  induction n with
  | zero => intro a b ha hb _; simp at ha hb; omega
  | succ n ih =>
      intro a b ha hb hbits
      have h0 : a % 2 = b % 2 := by
        simpa only [Nat.pow_zero, Nat.div_one] using hbits 0 (Nat.zero_lt_succ n)
      have hdiv : a / 2 = b / 2 := by
        apply ih (by rw [Nat.pow_succ] at ha; omega) (by rw [Nat.pow_succ] at hb; omega)
        intro j hj
        have h := hbits (j + 1) (Nat.succ_lt_succ hj)
        rwa [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul,
          ← Nat.div_div_eq_div_mul] at h
      omega

private theorem lt_two_cases {x : Nat} (hx : x < 2) : x = 0 ∨ x = 1 := by omega

private theorem le_one_cases {x : Nat} (hx : x ≤ 1) : x = 0 ∨ x = 1 := by omega

private theorem natMin_eq_left {a b : Nat} (h : a ≤ b) : Nat.min a b = a := Nat.min_eq_left h

private theorem cons2_1 (a b x y : Nat) : consEnv a (consEnv b (vec2 x y)) 1 = b := rfl

private theorem cons2_2 (a b x y : Nat) : consEnv a (consEnv b (vec2 x y)) 2 = x := rfl

private theorem cons2_3 (a b x y : Nat) : consEnv a (consEnv b (vec2 x y)) 3 = y := rfl

private theorem cons1_1 (a b r : Nat) : consEnv a (consEnv b (fun (_ : Fin 1) => r)) 1 = b := rfl

private theorem cons1_2 (a b r : Nat) : consEnv a (consEnv b (fun (_ : Fin 1) => r)) 2 = r := rfl

private theorem mod_two_pow_succ (x i : Nat) :
    x % 2 ^ (i + 1) = x % 2 ^ i + ((x / 2 ^ i) % 2) * 2 ^ i := by
  have h1 : x = 2 ^ i * (x / 2 ^ i) + x % 2 ^ i := (Nat.div_add_mod x (2 ^ i)).symm
  have h2 : x / 2 ^ i = 2 * ((x / 2 ^ i) / 2) + (x / 2 ^ i) % 2 := (Nat.div_add_mod _ 2).symm
  have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ _ _
  have hdiv2 : (x / 2 ^ i) % 2 < 2 := Nat.mod_lt _ Nat.zero_lt_two
  have hmod_lt : x % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have hmul : x % 2 ^ i + ((x / 2 ^ i) % 2) * 2 ^ i < 2 ^ (i + 1) := by
    rcases lt_two_cases hdiv2 with hv | hv <;> simp [hv, hpow] <;> omega
  conv_lhs => rw [h1, h2]
  rw [Nat.mul_add, ← Nat.mul_assoc, ← hpow, Nat.mul_comm ((x / 2 ^ i) % 2) (2 ^ i)]
  have heq : 2 ^ (i + 1) * (x / 2 ^ i / 2) + 2 ^ i * (x / 2 ^ i % 2) + x % 2 ^ i =
      (x % 2 ^ i + 2 ^ i * (x / 2 ^ i % 2)) + 2 ^ (i + 1) * (x / 2 ^ i / 2) := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  simpa [Nat.mul_comm] using hmul

private theorem addRevLoop_exact (x y : Nat) :
    ∀ cur : Nat,
      let st := evalPV1Pure addRevLoop (vec3 cur x y)
      let c := fstNat st
      let r := sndNat st
      c ≤ 1 ∧
      bitLen r ≤ bitLen cur + 1 ∧
      ∃ low : Nat,
        low < 2 ^ (bitLen cur + 1) ∧
        x % 2 ^ (bitLen cur + 1) + y % 2 ^ (bitLen cur + 1) = low + c * 2 ^ (bitLen cur + 1) ∧
        (∀ k, k ≤ bitLen cur → (r / 2 ^ (bitLen cur - k)) % 2 = (low / 2 ^ k) % 2) := by
  intro cur
  rw [addRevLoop, evalPV1Pure_lrn]
  have h0 : (vec3 cur x y) 0 = cur := rfl
  have htail : tailEnv (vec3 cur x y) = vec2 x y := by
    funext j; cases j using Fin.cases with
    | zero => rfl
    | succ i => rw [Subsingleton.elim i 0]; rfl
  rw [h0, htail]
  set bx0 := x % 2
  set by0 := y % 2
  have hbx0 : bx0 < 2 := Nat.mod_lt _ Nat.zero_lt_two
  have hby0 : by0 < 2 := Nat.mod_lt _ Nat.zero_lt_two
  let baseV : Nat := pairNat (if bx0 = 0 then 0 else by0) (if bx0 = by0 then 0 else 1)
  have hbase_eq : evalPV1Pure
      (pairFn
        (andBoolFn (.comp modPow2Func (vec2 (.proj 0) (onePV1 2)))
          (.comp modPow2Func (vec2 (.proj 1) (onePV1 2))))
        (iteFn (.comp .eqB (vec2 (.comp modPow2Func (vec2 (.proj 0) (onePV1 2)))
            (.comp modPow2Func (vec2 (.proj 1) (onePV1 2)))))
          (.zero 2) (onePV1 2))) (vec2 x y) = baseV := by
    simp only [evalPV1Pure_pairFn, andBoolFn, evalPV1Pure_iteFn, evalPV1Pure_comp,
      evalPV1Pure_modPow2Func, evalPV1Pure_eqB, evalPV1Pure_onePV1, evalPV1Pure_zero,
      evalPV1Pure_proj, vec2_zero, vec2_one, Nat.pow_one]
    dsimp only [baseV]
    exact congrArg₂ pairNat
      (by rcases lt_two_cases hbx0 with h1 | h1 <;> simp [bx0, by0, h1])
      (by by_cases he : x % 2 = y % 2 <;> simp [bx0, by0, he])
  rw [hbase_eq]
  let stepFn : Nat → Nat → Nat := fun c' p' =>
    let i := bitLen c'
    let bx := (x / 2 ^ i) % 2
    let by_ := (y / 2 ^ i) % 2
    let cp := fstNat p'
    let rp := sndNat p'
    let sb := if cp = 0 then (if bx = by_ then 0 else 1) else (if bx = by_ then 1 else 0)
    let cn := if cp = 0 then (if bx = 0 then 0 else by_) else (if bx = 0 then by_ else 1)
    pairNat cn (2 * rp + sb)
  have hstep_eq : (fun c' p' => evalPV1Pure
      (pairFn
        (iteFn (fstFn (.proj 1))
          (orBoolFn (.comp bitAtFunc (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0))))
            (.comp bitAtFunc (vec2 (.proj 3) (.comp bitLenFunc (fun _ => .proj 0)))))
          (andBoolFn (.comp bitAtFunc (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0))))
            (.comp bitAtFunc (vec2 (.proj 3) (.comp bitLenFunc (fun _ => .proj 0))))))
        (iteFn
          (iteFn (fstFn (.proj 1))
            (iteFn (.comp .eqB (vec2 (.comp bitAtFunc (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0))))
                (.comp bitAtFunc (vec2 (.proj 3) (.comp bitLenFunc (fun _ => .proj 0))))))
              (onePV1 4) (.zero 4))
            (iteFn (.comp .eqB (vec2 (.comp bitAtFunc (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0))))
                (.comp bitAtFunc (vec2 (.proj 3) (.comp bitLenFunc (fun _ => .proj 0))))))
              (.zero 4) (onePV1 4)))
          (.comp .s1 (fun _ => sndFn (.proj 1)))
          (.comp .s0 (fun _ => sndFn (.proj 1)))))
      (consEnv c' (consEnv p' (vec2 x y)))) = stepFn := by
    funext c' p'
    simp only [evalPV1Pure_pairFn, evalPV1Pure_iteFn, orBoolFn, andBoolFn,
      evalPV1Pure_comp, evalPV1Pure_bitAtFunc, evalPV1Pure_bitLenFunc, evalPV1Pure_fstFn,
      evalPV1Pure_sndFn, evalPV1Pure_eqB, evalPV1Pure_onePV1, evalPV1Pure_zero, evalPV1Pure_s0,
      evalPV1Pure_s1, evalPV1Pure_proj, vec2_zero, vec2_one, consEnv_zero,
      cons2_1, cons2_2, cons2_3]
    have hbx : (x / 2 ^ bitLen c') % 2 < 2 := Nat.mod_lt _ Nat.zero_lt_two
    have hby : (y / 2 ^ bitLen c') % 2 < 2 := Nat.mod_lt _ Nat.zero_lt_two
    dsimp only [stepFn]
    exact congrArg₂ pairNat
      (by
        by_cases hc0 : fstNat p' = 0 <;>
        rcases lt_two_cases hbx with h1 | h1 <;>
        rcases lt_two_cases hby with h2 | h2 <;>
        simp [hc0, h1, h2])
      (by
        by_cases hc0 : fstNat p' = 0 <;>
        by_cases he : (x / 2 ^ bitLen c') % 2 = (y / 2 ^ bitLen c') % 2 <;>
        simp [hc0, he])
  rw [hstep_eq]
  have hgen : ∀ cCur : Nat,
      let st := evalLRN baseV stepFn stepFn
        (fun cur' => evalPV1Pure (polyBoundFunc 3 ⟨3, 1, by omega⟩) (consEnv cur' (vec2 x y))) cCur
      let c := fstNat st
      let r := sndNat st
      c ≤ 1 ∧
      bitLen r ≤ bitLen cCur + 1 ∧
      ∃ low : Nat,
        low < 2 ^ (bitLen cCur + 1) ∧
        x % 2 ^ (bitLen cCur + 1) + y % 2 ^ (bitLen cCur + 1) =
          low + c * 2 ^ (bitLen cCur + 1) ∧
        (∀ k, k ≤ bitLen cCur → (r / 2 ^ (bitLen cCur - k)) % 2 = (low / 2 ^ k) % 2) := by
    intro cCur
    induction cCur using Nat.strongRecOn with
    | ind cCur ih =>
        cases cCur with
        | zero =>
            rw [evalLRN]
            dsimp only [baseV]
            rw [fstNat_pairNat, sndNat_pairNat, bitLen_zero, Nat.zero_add, Nat.pow_one]
            refine ⟨?_, ?_, ?_⟩
            · rcases lt_two_cases hbx0 with h1 | h1 <;>
              rcases lt_two_cases hby0 with h2 | h2 <;>
              simp [bx0, by0, h1, h2]
            · by_cases he : bx0 = by0 <;> simp [he, bitLen_zero, bitLen_one]
            · refine ⟨if bx0 = by0 then 0 else 1, ?_, ?_, ?_⟩
              · by_cases he : bx0 = by0 <;> simp [he]
              · rcases lt_two_cases hbx0 with h1 | h1 <;>
                rcases lt_two_cases hby0 with h2 | h2 <;>
                simp [bx0, by0, h1, h2]
              · intro k hk
                have hk0 : k = 0 := by omega
                subst hk0
                simp only [Nat.sub_zero, Nat.pow_zero, Nat.div_one]
        | succ m =>
            have hih := ih ((m + 1) / 2) (by omega)
            set prev := evalLRN baseV stepFn stepFn
              (fun cur' => evalPV1Pure (polyBoundFunc 3 ⟨3, 1, by omega⟩)
                (consEnv cur' (vec2 x y))) ((m + 1) / 2)
            obtain ⟨hcp, hrp, low, hlow_lt, hlow_eq, hlow_bits⟩ := hih
            set i := bitLen (m + 1)
            have hbit : i = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            set bx := (x / 2 ^ i) % 2
            set by_ := (y / 2 ^ i) % 2
            set cp := fstNat prev
            set rp := sndNat prev
            set sb := if cp = 0 then (if bx = by_ then 0 else 1) else (if bx = by_ then 1 else 0)
            set cn := if cp = 0 then (if bx = 0 then 0 else by_) else (if bx = 0 then by_ else 1)
            have hbx : bx < 2 := Nat.mod_lt _ Nat.zero_lt_two
            have hby : by_ < 2 := Nat.mod_lt _ Nat.zero_lt_two
            have hcn : cn ≤ 1 := by
              dsimp only [cn]
              by_cases hc : cp = 0 <;>
              rcases lt_two_cases hbx with h1 | h1 <;>
              rcases lt_two_cases hby with h2 | h2 <;>
              simp [hc, h1, h2]
            have hsb : sb < 2 := by
              dsimp only [sb]
              by_cases hc : cp = 0 <;> by_cases he : bx = by_ <;> simp [hc, he]
            have hrn_bl : bitLen (2 * rp + sb) ≤ i + 1 := by
              rcases lt_two_cases hsb with hsb' | hsb'
              · rw [hsb', Nat.add_zero]
                exact Nat.le_trans (bitLen_s0_le rp) (by omega)
              · rw [hsb', bitLen_s1]; omega
            have hst_bd : stepFn (m + 1) prev ≤
                evalPV1Pure (polyBoundFunc 3 ⟨3, 1, by omega⟩) (consEnv (m + 1) (vec2 x y)) := by
              apply le_evalPV1_polyBoundFunc_of_bitLen
              have hpbl : bitLen (stepFn (m + 1) prev) =
                  2 * max (bitLen cn) (bitLen (2 * rp + sb)) + 1 :=
                bitLen_pairNat_eq_max cn (2 * rp + sb)
              have hcn_bl : bitLen cn ≤ 1 := by
                rcases le_one_cases hcn with hc0 | hc1
                · simp [hc0, bitLen_zero]
                · simp [hc1, bitLen_one]
              have hm1 : 1 ≤ bitLen (m + 1) := by change 1 ≤ i; rw [hbit]; omega
              have hmb : bitLen (m + 1) ≤ maxBitLen (consEnv (m + 1) (vec2 x y)) := by
                rw [maxBitLen_consEnv]; exact Nat.le_max_left _ _
              have hev : (⟨3, 1, by omega⟩ : PolyBound).eval
                  (maxBitLen (consEnv (m + 1) (vec2 x y))) =
                  3 * (maxBitLen (consEnv (m + 1) (vec2 x y)) + 1) := by
                simp [PolyBound.eval]
              rw [hpbl, hev]; omega
            rw [evalLRN]
            simp only [ite_self]
            have hmin_eq :
                Nat.min
                  (stepFn (m + 1)
                    (evalLRN baseV stepFn stepFn
                      (fun cur' => evalPV1Pure (polyBoundFunc 3 ⟨3, 1, by omega⟩)
                        (consEnv cur' (vec2 x y))) ((m + 1) / 2)))
                  (evalPV1Pure (polyBoundFunc 3 ⟨3, 1, by omega⟩) (consEnv (m + 1) (vec2 x y))) =
                pairNat cn (2 * rp + sb) := by
              change Nat.min (stepFn (m + 1) prev) _ = _
              rw [natMin_eq_left hst_bd]
            rw [hmin_eq, fstNat_pairNat, sndNat_pairNat]
            refine ⟨hcn, hrn_bl, ?_⟩
            refine ⟨low + sb * 2 ^ i, ?_, ?_, ?_⟩
            · have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
              have hi_eq : bitLen ((m + 1) / 2) + 1 = i := hbit.symm
              rw [hi_eq] at hlow_lt
              rcases lt_two_cases hsb with hsb' | hsb' <;>
                simp [hsb', hpow] <;> omega
            · have hxp : x % 2 ^ (i + 1) = x % 2 ^ i + bx * 2 ^ i := mod_two_pow_succ x i
              have hyp : y % 2 ^ (i + 1) = y % 2 ^ i + by_ * 2 ^ i := mod_two_pow_succ y i
              have hi_eq : bitLen ((m + 1) / 2) + 1 = i := hbit.symm
              rw [hi_eq] at hlow_eq
              rw [hxp, hyp]
              have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
              rw [hpow]
              dsimp only [sb, cn, cp, bx, by_] at hlow_eq ⊢
              rcases le_one_cases hcp with hcp' | hcp' <;>
              rcases lt_two_cases hbx with h1 | h1 <;>
              rcases lt_two_cases hby with h2 | h2 <;>
              simp [bx, by_, cp] at hcp' h1 h2 <;>
              simp [hcp', h1, h2] at hlow_eq ⊢ <;> omega
            · intro k hk
              have hdiv_lt : low / 2 ^ i = 0 := by
                apply Nat.div_eq_of_lt
                have hi_eq : bitLen ((m + 1) / 2) + 1 = i := hbit.symm
                rwa [hi_eq] at hlow_lt
              rcases Nat.eq_or_lt_of_le hk with rfl | hk_lt
              · simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one]
                have hmod_r : (2 * rp + sb) % 2 = sb := by omega
                have hmod_l : (low + sb * 2 ^ i) / 2 ^ i % 2 = sb := by
                  rw [Nat.mul_comm sb (2 ^ i), Nat.add_comm low (2 ^ i * sb),
                    Nat.mul_add_div (Nat.two_pow_pos i), hdiv_lt, Nat.add_zero]
                  omega
                rw [hmod_r, hmod_l]
              · have hk_le : k ≤ bitLen ((m + 1) / 2) := by rw [hbit] at hk_lt; omega
                have hsub : i - k = (bitLen ((m + 1) / 2) - k) + 1 := by rw [hbit]; omega
                rw [hsub, Nat.pow_succ, Nat.mul_comm (2 ^ _) 2, ← Nat.div_div_eq_div_mul]
                have hdiv_r : (2 * rp + sb) / 2 = rp := by omega
                rw [hdiv_r, hlow_bits k hk_le]
                have hi_sub : i = k + (i - k) := by omega
                have hpow_split : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
                  conv_lhs => rw [hi_sub, Nat.pow_add]
                have hpow_ge2 : 2 ^ (i - k) = 2 * 2 ^ (i - k - 1) := by
                  conv_lhs => rw [show i - k = (i - k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
                have hdiv_l : (low + sb * 2 ^ i) / 2 ^ k = low / 2 ^ k + sb * 2 ^ (i - k) := by
                  rw [hpow_split, ← Nat.mul_assoc, Nat.mul_comm sb (2 ^ k), Nat.mul_assoc,
                    Nat.add_comm low _, Nat.mul_add_div (Nat.two_pow_pos k), Nat.add_comm]
                rw [hdiv_l, hpow_ge2, Nat.mul_left_comm sb 2 (2 ^ (i - k - 1)), Nat.mul_comm 2 _,
                  Nat.add_mul_mod_self_right]
  exact hgen cur

private theorem revBitsLoop_exact (cur r : Nat) :
    let out := evalPV1Pure revBitsLoop (vec2 cur r)
    out < 2 ^ (bitLen cur + 1) ∧
    ∀ j, j ≤ bitLen cur → (out / 2 ^ j) % 2 = (r / 2 ^ (bitLen cur - j)) % 2 := by
  dsimp only
  rw [revBitsLoop, evalPV1Pure_lrn]
  have h0 : (vec2 cur r) 0 = cur := rfl
  have htail : tailEnv (vec2 cur r) = (fun (_ : Fin 1) => r) := by
    funext i; rw [Subsingleton.elim i 0]; rfl
  rw [h0, htail]
  have hbase_eq :
      evalPV1Pure (.comp modPow2Func (vec2 (.proj 0) (onePV1 1))) (fun (_ : Fin 1) => r) =
        r % 2 := by
    simp only [evalPV1Pure_comp, evalPV1Pure_modPow2Func, evalPV1Pure_onePV1, evalPV1Pure_proj,
      vec2_zero, vec2_one, Nat.pow_one]
  have hstep_eq : (fun c' p' => evalPV1Pure
      (iteFn (.comp bitAtFunc (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0))))
        (.comp .s1 (fun _ => .proj 1)) (.comp .s0 (fun _ => .proj 1)))
      (consEnv c' (consEnv p' (fun (_ : Fin 1) => r)))) =
      (fun c' p' => 2 * p' + (r / 2 ^ bitLen c') % 2) := by
    funext c' p'
    simp only [evalPV1Pure_iteFn, evalPV1Pure_comp, evalPV1Pure_bitAtFunc, evalPV1Pure_bitLenFunc,
      evalPV1Pure_s0, evalPV1Pure_s1, evalPV1Pure_proj, vec2_zero, vec2_one, consEnv_zero,
      cons1_1, cons1_2]
    have hbit : (r / 2 ^ bitLen c') % 2 < 2 := Nat.mod_lt _ Nat.zero_lt_two
    rcases lt_two_cases hbit with hv | hv <;> simp [hv]
  rw [hbase_eq, hstep_eq]
  have hgen : ∀ cCur : Nat,
      let out := evalLRN (r % 2) (fun c' p' => 2 * p' + (r / 2 ^ bitLen c') % 2)
        (fun c' p' => 2 * p' + (r / 2 ^ bitLen c') % 2)
        (fun cur' => evalPV1Pure (polyBoundFunc 2 ⟨2, 1, by omega⟩)
          (consEnv cur' (fun (_ : Fin 1) => r))) cCur
      out < 2 ^ (bitLen cCur + 1) ∧
      ∀ j, j ≤ bitLen cCur → (out / 2 ^ j) % 2 = (r / 2 ^ (bitLen cCur - j)) % 2 := by
    intro cCur
    dsimp only
    induction cCur using Nat.strongRecOn with
    | ind cCur ih =>
        cases cCur with
        | zero =>
            rw [evalLRN, bitLen_zero, Nat.zero_add, Nat.pow_one]
            refine ⟨Nat.mod_lt r Nat.zero_lt_two, fun j hj => ?_⟩
            have hj0 : j = 0 := by omega
            subst hj0
            simp only [Nat.sub_zero, Nat.pow_zero, Nat.div_one, Nat.mod_mod]
        | succ m =>
            have hih := ih ((m + 1) / 2) (by omega)
            set prev := evalLRN (r % 2) (fun c' p' => 2 * p' + (r / 2 ^ bitLen c') % 2)
              (fun c' p' => 2 * p' + (r / 2 ^ bitLen c') % 2)
              (fun cur' => evalPV1Pure (polyBoundFunc 2 ⟨2, 1, by omega⟩)
                (consEnv cur' (fun (_ : Fin 1) => r))) ((m + 1) / 2)
            obtain ⟨hp_lt, hp_bits⟩ := hih
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            set b := (r / 2 ^ bitLen (m + 1)) % 2
            have hb_lt : b < 2 := Nat.mod_lt _ Nat.zero_lt_two
            have hval_lt : 2 * prev + b < 2 ^ (bitLen (m + 1) + 1) := by
              rw [Nat.pow_succ] at hp_lt
              rw [hbit, Nat.pow_succ, Nat.pow_succ]
              omega
            have hval_bd : 2 * prev + b ≤
                evalPV1Pure (polyBoundFunc 2 ⟨2, 1, by omega⟩)
                  (consEnv (m + 1) (fun (_ : Fin 1) => r)) := by
              apply le_evalPV1_polyBoundFunc_of_bitLen
              have hbl : bitLen (2 * prev + b) ≤ bitLen (m + 1) + 1 := by
                rcases lt_two_cases hb_lt with hbv | hbv
                · rw [hbv, Nat.add_zero]
                  have hblp : bitLen prev ≤ bitLen ((m + 1) / 2) + 1 :=
                    bitLen_le_iff_lt_two_pow.mpr hp_lt
                  exact Nat.le_trans (bitLen_s0_le prev) (by omega)
                · rw [hbv, bitLen_s1]
                  have hblp : bitLen prev ≤ bitLen ((m + 1) / 2) + 1 :=
                    bitLen_le_iff_lt_two_pow.mpr hp_lt
                  omega
              have hmb : bitLen (m + 1) ≤
                  maxBitLen (consEnv (m + 1) (fun (_ : Fin 1) => r)) := by
                rw [maxBitLen_consEnv]; exact Nat.le_max_left _ _
              have hev : (⟨2, 1, by omega⟩ : PolyBound).eval
                  (maxBitLen (consEnv (m + 1) (fun (_ : Fin 1) => r))) =
                  2 * (maxBitLen (consEnv (m + 1) (fun (_ : Fin 1) => r)) + 1) := by
                simp [PolyBound.eval]
              rw [hev]; omega
            rw [evalLRN]
            simp only [ite_self]
            change Nat.min (2 * prev + b) _ < _ ∧ _
            rw [natMin_eq_left hval_bd]
            refine ⟨hval_lt, fun j hj => ?_⟩
            cases j with
            | zero =>
                simp only [Nat.sub_zero, Nat.pow_zero, Nat.div_one]
                have hmod : (2 * prev + b) % 2 = b := by omega
                rw [hmod]
            | succ j' =>
                have hj'_le : j' ≤ bitLen ((m + 1) / 2) := by rw [hbit] at hj; omega
                have hsub : bitLen (m + 1) - (j' + 1) = bitLen ((m + 1) / 2) - j' := by
                  rw [hbit]; omega
                rw [hsub, Nat.pow_succ, Nat.mul_comm (2 ^ j') 2, ← Nat.div_div_eq_div_mul]
                have hdiv2 : (2 * prev + b) / 2 = prev := by omega
                rw [hdiv2, hp_bits j' hj'_le]
  exact hgen cur

/-- `addFunc` computes `xs 0 + xs 1` on every binary pair. -/
theorem evalPV1Pure_addFunc (xs : Fin 2 → Nat) :
    evalPV1Pure addFunc xs = xs 0 + xs 1 := by
  set x := xs 0
  set y := xs 1
  set M := max x y
  set L := bitLen M
  have heval : evalPV1Pure addFunc xs =
      evalPV1Pure revBitsLoop (vec2 M (sndNat (evalPV1Pure addRevLoop (vec3 M x y)))) := by
    rw [addFunc, evalPV1Pure_comp]
    congr 1
    funext j; cases j using Fin.cases with
    | zero => exact evalPV1Pure_max2 xs
    | succ i =>
        rw [Subsingleton.elim i 0]
        change evalPV1Pure (sndFn (.comp addRevLoop (vec3 max2Func (.proj 0) (.proj 1)))) xs = _
        rw [evalPV1Pure_sndFn, evalPV1Pure_comp]
        congr 2
        funext k; cases k using Fin.cases with
        | zero => exact evalPV1Pure_max2 xs
        | succ m =>
            cases m using Fin.cases with
            | zero => rfl
            | succ n => rw [Subsingleton.elim n 0]; rfl
  rw [heval]
  obtain ⟨hc, _, low, hlow_lt, hlow_eq, hlow_bits⟩ := addRevLoop_exact x y M
  have hx_lt : x < 2 ^ L := bitLen_le_iff_lt_two_pow.mp (bitLen_mono (Nat.le_max_left x y))
  have hy_lt : y < 2 ^ L := bitLen_le_iff_lt_two_pow.mp (bitLen_mono (Nat.le_max_right x y))
  have hpowL : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
  have hxm : x % 2 ^ (L + 1) = x := Nat.mod_eq_of_lt (by omega)
  have hym : y % 2 ^ (L + 1) = y := Nat.mod_eq_of_lt (by omega)
  have hc0 : fstNat (evalPV1Pure addRevLoop (vec3 M x y)) = 0 := by
    rw [hxm, hym] at hlow_eq
    rcases le_one_cases hc with h0 | h1
    · exact h0
    · rw [h1, Nat.one_mul, hpowL] at hlow_eq
      omega
  have hlow_eq_xy : low = x + y := by
    rw [hxm, hym, hc0, Nat.zero_mul, Nat.add_zero] at hlow_eq
    exact hlow_eq.symm
  obtain ⟨hout_lt, hout_bits⟩ :=
    revBitsLoop_exact M (sndNat (evalPV1Pure addRevLoop (vec3 M x y)))
  apply eq_of_bits_lt_two_pow hout_lt (by omega : x + y < 2 ^ (L + 1))
  intro j hj
  have hj_le : j ≤ L := by omega
  rw [hout_bits j hj_le, hlow_bits j hj_le, hlow_eq_xy]

/-- Evaluating `addTerm t₁ t₂` yields `evalTermPure ρ t₁ + evalTermPure ρ t₂`. -/
@[simp] theorem evalTermPure_addTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t₁ t₂ : PV1Term false ctx) :
    evalTermPure ρ (addTerm t₁ t₂) = evalTermPure ρ t₁ + evalTermPure ρ t₂ := by
  change evalPV1Pure addFunc (fun j => evalTermPure ρ (vec2 t₁ t₂ j)) =
    evalTermPure ρ t₁ + evalTermPure ρ t₂
  rw [evalPV1Pure_addFunc]; rfl

/-- Binary-search halving step function `(t, d) ↦ max 1 (2 ^ |t| / 2 ^ |d|) = 2 ^ (|t| - |d|)`
implemented in pure Cobham `PV₁`. -/
def halvePowFunc : PV1Func false 2 :=
  .comp max2Func (vec2 (onePV1 2)
    (.comp shrFunc (vec2 (.comp .smash (vec2 (onePV1 2) (.proj 0)))
      (.comp bitLenFunc (fun _ => .proj 1)))))

/-- Syntactic interval-halving step term `halvePow(t, d) = 2 ^ (|t| - |d|)`. -/
def halvePowTerm {ctx : Nat} (t d : PV1Term false ctx) : PV1Term false ctx :=
  .app halvePowFunc (vec2 t d)

/-- `halvePowFunc` computes `2 ^ (bitLen (xs 0) - bitLen (xs 1))` on every binary pair. -/
theorem evalPV1Pure_halvePowFunc (xs : Fin 2 → Nat) :
    evalPV1Pure halvePowFunc xs = 2 ^ (bitLen (xs 0) - bitLen (xs 1)) := by
  simp only [halvePowFunc, evalPV1Pure_comp, evalPV1Pure_max2, evalPV1Pure_onePV1,
    evalPV1Pure_shrFunc, evalPV1Pure_smash, evalPV1Pure_bitLenFunc, evalPV1Pure_proj,
    vec2_zero, vec2_one, smash, bitLen_one, Nat.one_mul]
  rcases Nat.lt_or_ge (bitLen (xs 0)) (bitLen (xs 1)) with hlt | hle
  · have hlt_pow : 2 ^ bitLen (xs 0) < 2 ^ bitLen (xs 1) :=
      Nat.pow_lt_pow_right Nat.one_lt_two hlt
    have hdiv0 : 2 ^ bitLen (xs 0) / 2 ^ bitLen (xs 1) = 0 := Nat.div_eq_of_lt hlt_pow
    rw [hdiv0, Nat.max_eq_left (Nat.zero_le 1), show bitLen (xs 0) - bitLen (xs 1) = 0 by omega,
      Nat.pow_zero]
  · have hsub : bitLen (xs 0) = bitLen (xs 1) + (bitLen (xs 0) - bitLen (xs 1)) := by omega
    have hdiv : 2 ^ bitLen (xs 0) / 2 ^ bitLen (xs 1) =
        2 ^ (bitLen (xs 0) - bitLen (xs 1)) := by
      conv_lhs => rw [hsub, Nat.pow_add]
      exact Nat.mul_div_right _ (Nat.two_pow_pos _)
    rw [hdiv]
    exact Nat.max_eq_right Nat.one_le_two_pow

/-- Evaluating `halvePowTerm t d` yields `2 ^ (bitLen (evalTermPure ρ t) - bitLen (evalTermPure ρ d))`. -/
@[simp] theorem evalTermPure_halvePowTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t d : PV1Term false ctx) :
    evalTermPure ρ (halvePowTerm t d) =
      2 ^ (bitLen (evalTermPure ρ t) - bitLen (evalTermPure ρ d)) := by
  change evalPV1Pure halvePowFunc (fun j => evalTermPure ρ (vec2 t d j)) =
    2 ^ (bitLen (evalTermPure ρ t) - bitLen (evalTermPure ρ d))
  rw [evalPV1Pure_halvePowFunc]; rfl

private theorem evalTermPure_zeroTerm {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalTermPure ρ (zeroTerm (b := false)) = 0 :=
  evalTerm_zeroTerm defaultOracleFamily ρ

private theorem evalTermPure_oneTerm {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalTermPure ρ (oneTerm (b := false)) = 1 :=
  evalTerm_oneTerm defaultOracleFamily ρ

private theorem evalTermPure_s0Term {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (s0Term t) = 2 * evalTermPure ρ t :=
  evalTerm_s0Term defaultOracleFamily ρ t

private theorem evalTermPure_halfTerm {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (halfTerm t) = evalTermPure ρ t / 2 :=
  evalTerm_halfTerm defaultOracleFamily ρ t

private theorem evalTermPure_minTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t₁ t₂ : PV1Term false ctx) :
    evalTermPure ρ (minTerm t₁ t₂) = Nat.min (evalTermPure ρ t₁) (evalTermPure ρ t₂) :=
  evalTerm_minTerm defaultOracleFamily ρ t₁ t₂

/-! ### Quantifier-Free Arithmetic `BASIC` Axioms (`ArithBasicAx`) -/

/-- Standard Buss `BASIC` quantifier-free axioms extending `BussBasicAx` for binary successor,
addition, minimum elimination, strict-order trichotomy, and binary-search halving powers
`halvePowTerm`. Every constructor is syntactically sharply bounded (`IsSigma0b = true`) and
holds in `Nat`. -/
inductive ArithBasicAx (ctx : Nat) : BussForm ctx → Prop
  | addZeroRight (t : PV1Term false ctx) :
      ArithBasicAx ctx (.eq (addTerm t zeroTerm) t)
  | addZeroLeft (t : PV1Term false ctx) :
      ArithBasicAx ctx (.eq (addTerm zeroTerm t) t)
  | addOneSucc (t : PV1Term false ctx) :
      ArithBasicAx ctx (.eq (addTerm t oneTerm) (succTerm t))
  | addComm (a b : PV1Term false ctx) :
      ArithBasicAx ctx (.eq (addTerm a b) (addTerm b a))
  | addAssoc (a b c : PV1Term false ctx) :
      ArithBasicAx ctx (.eq (addTerm (addTerm a b) c) (addTerm a (addTerm b c)))
  | addS0Self (a : PV1Term false ctx) :
      ArithBasicAx ctx (.eq (addTerm a a) (s0Term a))
  | addMonoLeft (a b c : PV1Term false ctx) :
      ArithBasicAx ctx (.impl (.le a b) (.le (addTerm a c) (addTerm b c)))
  | addLeLeft (a b : PV1Term false ctx) :
      ArithBasicAx ctx (.le a (addTerm a b))
  | addPosGt (a b : PV1Term false ctx) :
      ArithBasicAx ctx (.impl (.le oneTerm a) (.le (succTerm b) (addTerm a b)))
  | succLe (b : PV1Term false ctx) :
      ArithBasicAx ctx (.le b (succTerm b))
  | succGtSelf (b : PV1Term false ctx) :
      ArithBasicAx ctx (.neg (.le (succTerm b) b))
  | succNotLeZero (b : PV1Term false ctx) :
      ArithBasicAx ctx (.neg (.le (succTerm b) zeroTerm))
  | ltSucc (a b : PV1Term false ctx) :
      ArithBasicAx ctx (.disj (.le a b) (.le (succTerm b) a))
  | halfZero :
      ArithBasicAx ctx (.eq (halfTerm zeroTerm) zeroTerm)
  | minEqLeft (a b : PV1Term false ctx) :
      ArithBasicAx ctx (.impl (.le a b) (.eq (minTerm a b) a))
  | minEqRight (a b : PV1Term false ctx) :
      ArithBasicAx ctx (.impl (.le b a) (.eq (minTerm a b) b))
  | halvePowZero (t : PV1Term false ctx) :
      ArithBasicAx ctx (.le (succTerm t) (halvePowTerm t zeroTerm))
  | halvePowSelf (t : PV1Term false ctx) :
      ArithBasicAx ctx (.eq (halvePowTerm t t) oneTerm)
  | halvePowStep (t d : PV1Term false ctx) :
      ArithBasicAx ctx (.impl (.neg (.eq d zeroTerm))
        (.disj
          (.conj (.eq (halvePowTerm t (halfTerm d)) oneTerm)
                 (.eq (halvePowTerm t d) oneTerm))
          (.eq (halvePowTerm t (halfTerm d)) (s0Term (halvePowTerm t d)))))

/-- Every `ArithBasicAx` formula is sharply bounded (`IsSigma0b = true`). -/
theorem arithBasicAx_isSigma0b {ctx : Nat} {φ : BussForm ctx} (h : ArithBasicAx ctx φ) :
    IsSigma0b φ = true := by
  cases h <;> rfl

/-- Standard-model soundness of every `ArithBasicAx` axiom (`evalSigma0b ρ φ = true`). -/
theorem arithBasicAx_sound {ctx : Nat} (ρ : Fin ctx → Nat) {φ : BussForm ctx}
    (h : ArithBasicAx ctx φ) : evalSigma0b ρ φ = true := by
  cases h with
  | addZeroRight t =>
      simp only [evalSigma0b, evalTermPure_addTerm, evalTermPure_zeroTerm, Nat.add_zero,
        decide_eq_true_eq]
  | addZeroLeft t =>
      simp only [evalSigma0b, evalTermPure_addTerm, evalTermPure_zeroTerm, Nat.zero_add,
        decide_eq_true_eq]
  | addOneSucc t =>
      simp only [evalSigma0b, evalTermPure_addTerm, evalTermPure_succTerm, evalTermPure_oneTerm,
        decide_eq_true_eq]
  | addComm a b =>
      simp only [evalSigma0b, evalTermPure_addTerm, decide_eq_true_eq]
      exact Nat.add_comm _ _
  | addAssoc a b c =>
      simp only [evalSigma0b, evalTermPure_addTerm, decide_eq_true_eq]
      exact Nat.add_assoc _ _ _
  | addS0Self a =>
      simp only [evalSigma0b, evalTermPure_addTerm, evalTermPure_s0Term, decide_eq_true_eq]
      omega
  | addMonoLeft a b c =>
      simp only [evalSigma0b, evalTermPure_addTerm, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      rcases Nat.le_total (evalTermPure ρ a) (evalTermPure ρ b) with hle | hge
      · exact Or.inr (Nat.add_le_add_right hle _)
      · by_cases heq : evalTermPure ρ a = evalTermPure ρ b
        · exact Or.inr (heq ▸ Nat.le_refl _)
        · exact Or.inl (by omega)
  | addLeLeft a b =>
      simp only [evalSigma0b, evalTermPure_addTerm, decide_eq_true_eq]
      exact Nat.le_add_right _ _
  | addPosGt a b =>
      simp only [evalSigma0b, evalTermPure_oneTerm, evalTermPure_succTerm, evalTermPure_addTerm,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      by_cases h1 : 1 ≤ evalTermPure ρ a
      · exact Or.inr (by omega)
      · exact Or.inl h1
  | succLe b =>
      simp only [evalSigma0b, evalTermPure_succTerm, decide_eq_true_eq]
      exact Nat.le_succ _
  | succGtSelf b =>
      simp only [evalSigma0b, evalTermPure_succTerm, Bool.not_eq_true', decide_eq_false_iff_not]
      omega
  | succNotLeZero b =>
      simp only [evalSigma0b, evalTermPure_succTerm, evalTermPure_zeroTerm, Bool.not_eq_true',
        decide_eq_false_iff_not]
      omega
  | ltSucc a b =>
      simp only [evalSigma0b, evalTermPure_succTerm, Bool.or_eq_true, decide_eq_true_eq]
      omega
  | halfZero =>
      simp only [evalSigma0b, evalTermPure_halfTerm, evalTermPure_zeroTerm, decide_eq_true_eq]
  | minEqLeft a b =>
      simp only [evalSigma0b, evalTermPure_minTerm, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      by_cases hle : evalTermPure ρ a ≤ evalTermPure ρ b
      · exact Or.inr (Nat.min_eq_left hle)
      · exact Or.inl hle
  | minEqRight a b =>
      simp only [evalSigma0b, evalTermPure_minTerm, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      by_cases hle : evalTermPure ρ b ≤ evalTermPure ρ a
      · exact Or.inr (Nat.min_eq_right hle)
      · exact Or.inl hle
  | halvePowZero t =>
      simp only [evalSigma0b, evalTermPure_succTerm, evalTermPure_halvePowTerm,
        evalTermPure_zeroTerm, bitLen_zero, Nat.sub_zero, decide_eq_true_eq]
      exact lt_two_pow_bitLen _
  | halvePowSelf t =>
      simp only [evalSigma0b, evalTermPure_halvePowTerm, evalTermPure_oneTerm, Nat.sub_self,
        Nat.pow_zero, decide_eq_true_eq]
  | halvePowStep t d =>
      simp only [evalSigma0b, evalTermPure_halvePowTerm, evalTermPure_zeroTerm,
        evalTermPure_halfTerm, evalTermPure_oneTerm, evalTermPure_s0Term, Bool.or_eq_true,
        Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq]
      rcases Nat.eq_zero_or_pos (evalTermPure ρ d) with hd0 | hdpos
      · left; simp [hd0]
      · right
        have hbit : bitLen (evalTermPure ρ d) = bitLen (evalTermPure ρ d / 2) + 1 :=
          bitLen_pos (Nat.ne_of_gt hdpos)
        rcases Nat.lt_or_ge (bitLen (evalTermPure ρ d / 2)) (bitLen (evalTermPure ρ t)) with hlt | hge
        · right
          have hsub : bitLen (evalTermPure ρ t) - bitLen (evalTermPure ρ d / 2) =
              (bitLen (evalTermPure ρ t) - bitLen (evalTermPure ρ d)) + 1 := by omega
          rw [hsub, Nat.pow_succ, Nat.mul_comm]
        · left
          rw [show bitLen (evalTermPure ρ t) - bitLen (evalTermPure ρ d / 2) = 0 by omega,
            show bitLen (evalTermPure ρ t) - bitLen (evalTermPure ρ d) = 0 by omega,
            Nat.pow_zero]
          exact ⟨rfl, rfl⟩

/-! ### Syntactic Bounded Quantifier Hierarchy (`IsPi1b`, `IsSigma2b`, `IsPi2b`, `IsSigmaKb`, `IsPiKb`) -/

/-- Dual `Π₁ᵇ` bounded-arithmetic formulas: closed under `Σ₀ᵇ`, negations of `Σ₁ᵇ`, `∧`, `∨`,
`Σ₁ᵇ → Π₁ᵇ`, bounded universal quantification `∀y ≤ t`, and sharply bounded quantifiers. -/
def IsPi1b : ∀ {ctx : Nat}, BussForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => IsSigma1b φ
  | _, .conj φ ψ | _, .disj φ ψ => IsPi1b φ && IsPi1b ψ
  | _, .impl φ ψ => IsSigma1b φ && IsPi1b ψ
  | _, .allB _ φ | _, .exSharp _ φ | _, .allSharp _ φ => IsPi1b φ
  | _, .exB _ _ => false

/-- Buss `Σ₂ᵇ` bounded-arithmetic formulas: closed under `Σ₁ᵇ`, `Π₁ᵇ`, negations of `Σ₁ᵇ ∪ Π₁ᵇ`,
`∧`, `∨`, `(Σ₁ᵇ ∪ Π₁ᵇ) → Σ₂ᵇ`, `∃y ≤ t`, `∃y ≤ |t|`, `∀y ≤ |t|`, and `∀y ≤ t` over `Π₁ᵇ`. -/
def IsSigma2b : ∀ {ctx : Nat}, BussForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => IsSigma1b φ || IsPi1b φ
  | _, .conj φ ψ | _, .disj φ ψ => IsSigma2b φ && IsSigma2b ψ
  | _, .impl φ ψ => (IsSigma1b φ || IsPi1b φ) && IsSigma2b ψ
  | _, .exB _ φ | _, .exSharp _ φ | _, .allSharp _ φ => IsSigma2b φ
  | _, .allB _ φ => IsPi1b φ

/-- Buss `Π₂ᵇ` bounded-arithmetic formulas (dual to `Σ₂ᵇ`). -/
def IsPi2b : ∀ {ctx : Nat}, BussForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => IsSigma2b φ
  | _, .conj φ ψ | _, .disj φ ψ => IsPi2b φ && IsPi2b ψ
  | _, .impl φ ψ => IsSigma2b φ && IsPi2b ψ
  | _, .allB _ φ | _, .exSharp _ φ | _, .allSharp _ φ => IsPi2b φ
  | _, .exB _ φ => IsSigma1b φ

mutual
  /-- General `k`-th existential bounded hierarchy class `Σₖᵇ` (`k = 0` is `Σ₀ᵇ`, `k = 1` is
  `Σ₁ᵇ`, `k = 2` is `Σ₂ᵇ`). -/
  def IsSigmaKb : Nat → {ctx : Nat} → BussForm ctx → Bool
    | 0, _, φ => IsSigma0b φ
    | 1, _, φ => IsSigma1b φ
    | 2, _, φ => IsSigma2b φ
    | _ + 3, _, .bot => true
    | _ + 3, _, .top => true
    | _ + 3, _, .eq _ _ => true
    | _ + 3, _, .le _ _ => true
    | k + 3, _, .neg φ => IsSigmaKb (k + 2) φ || IsPiKb (k + 2) φ
    | k + 3, _, .conj φ ψ => IsSigmaKb (k + 3) φ && IsSigmaKb (k + 3) ψ
    | k + 3, _, .disj φ ψ => IsSigmaKb (k + 3) φ && IsSigmaKb (k + 3) ψ
    | k + 3, _, .impl φ ψ => (IsSigmaKb (k + 2) φ || IsPiKb (k + 2) φ) && IsSigmaKb (k + 3) ψ
    | k + 3, _, .exB _ φ => IsSigmaKb (k + 3) φ
    | k + 3, _, .allB _ φ => IsPiKb (k + 2) φ
    | k + 3, _, .exSharp _ φ => IsSigmaKb (k + 3) φ
    | k + 3, _, .allSharp _ φ => IsSigmaKb (k + 3) φ

  /-- General `k`-th universal bounded hierarchy class `Πₖᵇ` (`k = 0` is `Σ₀ᵇ`, `k = 1` is
  `Π₁ᵇ`, `k = 2` is `Π₂ᵇ`). -/
  def IsPiKb : Nat → {ctx : Nat} → BussForm ctx → Bool
    | 0, _, φ => IsSigma0b φ
    | 1, _, φ => IsPi1b φ
    | 2, _, φ => IsPi2b φ
    | _ + 3, _, .bot => true
    | _ + 3, _, .top => true
    | _ + 3, _, .eq _ _ => true
    | _ + 3, _, .le _ _ => true
    | k + 3, _, .neg φ => IsSigmaKb (k + 2) φ || IsPiKb (k + 2) φ
    | k + 3, _, .conj φ ψ => IsPiKb (k + 3) φ && IsPiKb (k + 3) ψ
    | k + 3, _, .disj φ ψ => IsPiKb (k + 3) φ && IsPiKb (k + 3) ψ
    | k + 3, _, .impl φ ψ => (IsSigmaKb (k + 2) φ || IsPiKb (k + 2) φ) && IsPiKb (k + 3) ψ
    | k + 3, _, .exB _ φ => IsSigmaKb (k + 2) φ
    | k + 3, _, .allB _ φ => IsPiKb (k + 3) φ
    | k + 3, _, .exSharp _ φ => IsPiKb (k + 3) φ
    | k + 3, _, .allSharp _ φ => IsPiKb (k + 3) φ
end

/-- Base equality `IsSigmaKb 0 = IsSigma0b`. -/
@[simp] theorem isSigmaKb_zero {ctx : Nat} (φ : BussForm ctx) : IsSigmaKb 0 φ = IsSigma0b φ := by
  rw [IsSigmaKb]

/-- Base equality `IsPiKb 0 = IsSigma0b`. -/
@[simp] theorem isPiKb_zero {ctx : Nat} (φ : BussForm ctx) : IsPiKb 0 φ = IsSigma0b φ := by
  rw [IsPiKb]

/-- Level-1 equality `IsSigmaKb 1 = IsSigma1b`. -/
@[simp] theorem isSigmaKb_one {ctx : Nat} (φ : BussForm ctx) : IsSigmaKb 1 φ = IsSigma1b φ := by
  rw [IsSigmaKb]

/-- Level-1 equality `IsPiKb 1 = IsPi1b`. -/
@[simp] theorem isPiKb_one {ctx : Nat} (φ : BussForm ctx) : IsPiKb 1 φ = IsPi1b φ := by
  rw [IsPiKb]

/-- Level-2 equality `IsSigmaKb 2 = IsSigma2b`. -/
@[simp] theorem isSigmaKb_two {ctx : Nat} (φ : BussForm ctx) : IsSigmaKb 2 φ = IsSigma2b φ := by
  rw [IsSigmaKb]

/-- Level-2 equality `IsPiKb 2 = IsPi2b`. -/
@[simp] theorem isPiKb_two {ctx : Nat} (φ : BussForm ctx) : IsPiKb 2 φ = IsPi2b φ := by
  rw [IsPiKb]

/-- Every `Σ₀ᵇ` formula belongs to `Π₁ᵇ`. -/
theorem isPi1b_of_isSigma0b {ctx : Nat} {φ : BussForm ctx} :
    IsSigma0b φ = true → IsPi1b φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg _ _ => intro h; exact isSigma1b_of_isSigma0b h
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 =>
      intro h
      simp only [IsSigma0b, Bool.and_eq_true] at h
      simp only [IsPi1b, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | impl _ _ _ ih2 =>
      intro h
      simp only [IsSigma0b, Bool.and_eq_true] at h
      simp only [IsPi1b, Bool.and_eq_true]
      exact ⟨isSigma1b_of_isSigma0b h.1, ih2 h.2⟩
  | exSharp _ _ ih | allSharp _ _ ih => exact ih
  | exB _ _ _ | allB _ _ _ => intro h; cases h

/-- Every `Σ₁ᵇ` formula belongs to `Σ₂ᵇ`. -/
theorem isSigma2b_of_isSigma1b {ctx : Nat} {φ : BussForm ctx} :
    IsSigma1b φ = true → IsSigma2b φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg _ _ =>
      intro h
      simp only [IsSigma1b] at h
      simp only [IsSigma2b, Bool.or_eq_true]
      exact Or.inl (isSigma1b_of_isSigma0b h)
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 =>
      intro h
      simp only [IsSigma1b, Bool.and_eq_true] at h
      simp only [IsSigma2b, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | impl _ _ _ ih2 =>
      intro h
      simp only [IsSigma1b, Bool.and_eq_true] at h
      simp only [IsSigma2b, Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨Or.inl (isSigma1b_of_isSigma0b h.1), ih2 h.2⟩
  | exB _ _ ih | exSharp _ _ ih | allSharp _ _ ih => exact ih
  | allB _ _ _ => intro h; cases h

/-- Every `Π₁ᵇ` formula belongs to `Σ₂ᵇ`. -/
theorem isSigma2b_of_isPi1b {ctx : Nat} {φ : BussForm ctx} :
    IsPi1b φ = true → IsSigma2b φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg _ _ =>
      intro h
      simp only [IsPi1b] at h
      simp only [IsSigma2b, Bool.or_eq_true]
      exact Or.inl h
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 =>
      intro h
      simp only [IsPi1b, Bool.and_eq_true] at h
      simp only [IsSigma2b, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | impl _ _ _ ih2 =>
      intro h
      simp only [IsPi1b, Bool.and_eq_true] at h
      simp only [IsSigma2b, Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨Or.inl h.1, ih2 h.2⟩
  | allB _ _ _ => intro h; exact h
  | exSharp _ _ ih | allSharp _ _ ih => exact ih
  | exB _ _ _ => intro h; cases h

/-- Every `Σ₀ᵇ` formula belongs to `Σ₂ᵇ`. -/
theorem isSigma2b_of_isSigma0b {ctx : Nat} {φ : BussForm ctx}
    (h : IsSigma0b φ = true) : IsSigma2b φ = true :=
  isSigma2b_of_isSigma1b (isSigma1b_of_isSigma0b h)

/-- Every `Π₁ᵇ` formula belongs to `Π₂ᵇ`. -/
theorem isPi2b_of_isPi1b {ctx : Nat} {φ : BussForm ctx} :
    IsPi1b φ = true → IsPi2b φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg _ _ => intro h; exact isSigma2b_of_isSigma1b h
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 =>
      intro h
      simp only [IsPi1b, Bool.and_eq_true] at h
      simp only [IsPi2b, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | impl _ _ _ ih2 =>
      intro h
      simp only [IsPi1b, Bool.and_eq_true] at h
      simp only [IsPi2b, Bool.and_eq_true]
      exact ⟨isSigma2b_of_isSigma1b h.1, ih2 h.2⟩
  | allB _ _ ih | exSharp _ _ ih | allSharp _ _ ih => exact ih
  | exB _ _ _ => intro h; cases h

/-- Every `Σ₁ᵇ` formula belongs to `Π₂ᵇ`. -/
theorem isPi2b_of_isSigma1b {ctx : Nat} {φ : BussForm ctx} :
    IsSigma1b φ = true → IsPi2b φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg _ _ => intro h; exact isSigma2b_of_isSigma0b h
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 =>
      intro h
      simp only [IsSigma1b, Bool.and_eq_true] at h
      simp only [IsPi2b, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | impl _ _ _ ih2 =>
      intro h
      simp only [IsSigma1b, Bool.and_eq_true] at h
      simp only [IsPi2b, Bool.and_eq_true]
      exact ⟨isSigma2b_of_isSigma0b h.1, ih2 h.2⟩
  | exB _ _ _ => intro h; exact h
  | exSharp _ _ ih | allSharp _ _ ih => exact ih
  | allB _ _ _ => intro h; cases h

/-- `IsPi1b` is invariant under variable renaming. -/
@[simp] theorem isPi1b_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (φ : BussForm ctx₁),
    IsPi1b (φ.rename r) = IsPi1b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .exB _ _ => rfl
  | _, _, r, .neg φ => isSigma1b_rename r φ
  | _, _, r, .conj φ ψ | _, _, r, .disj φ ψ =>
      congrArg₂ Bool.and (isPi1b_rename r φ) (isPi1b_rename r ψ)
  | _, _, r, .impl φ ψ =>
      congrArg₂ Bool.and (isSigma1b_rename r φ) (isPi1b_rename r ψ)
  | _, _, r, .allB _ φ | _, _, r, .exSharp _ φ | _, _, r, .allSharp _ φ =>
      isPi1b_rename (liftRen r) φ

/-- `IsPi1b` is invariant under term substitution. -/
@[simp] theorem isPi1b_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (φ : BussForm ctx₁), IsPi1b (φ.subst σ) = IsPi1b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .exB _ _ => rfl
  | _, _, σ, .neg φ => isSigma1b_subst σ φ
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ =>
      congrArg₂ Bool.and (isPi1b_subst σ φ) (isPi1b_subst σ ψ)
  | _, _, σ, .impl φ ψ =>
      congrArg₂ Bool.and (isSigma1b_subst σ φ) (isPi1b_subst σ ψ)
  | _, _, σ, .allB _ φ | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ =>
      isPi1b_subst (liftSubst σ) φ

/-- `IsSigma2b` is invariant under variable renaming. -/
@[simp] theorem isSigma2b_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (φ : BussForm ctx₁),
    IsSigma2b (φ.rename r) = IsSigma2b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _ => rfl
  | _, _, r, .neg φ => congrArg₂ Bool.or (isSigma1b_rename r φ) (isPi1b_rename r φ)
  | _, _, r, .conj φ ψ | _, _, r, .disj φ ψ =>
      congrArg₂ Bool.and (isSigma2b_rename r φ) (isSigma2b_rename r ψ)
  | _, _, r, .impl φ ψ =>
      congrArg₂ Bool.and (congrArg₂ Bool.or (isSigma1b_rename r φ) (isPi1b_rename r φ))
        (isSigma2b_rename r ψ)
  | _, _, r, .exB _ φ | _, _, r, .exSharp _ φ | _, _, r, .allSharp _ φ =>
      isSigma2b_rename (liftRen r) φ
  | _, _, r, .allB _ φ => isPi1b_rename (liftRen r) φ

/-- `IsSigma2b` is invariant under term substitution. -/
@[simp] theorem isSigma2b_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (φ : BussForm ctx₁), IsSigma2b (φ.subst σ) = IsSigma2b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _ => rfl
  | _, _, σ, .neg φ => congrArg₂ Bool.or (isSigma1b_subst σ φ) (isPi1b_subst σ φ)
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ =>
      congrArg₂ Bool.and (isSigma2b_subst σ φ) (isSigma2b_subst σ ψ)
  | _, _, σ, .impl φ ψ =>
      congrArg₂ Bool.and (congrArg₂ Bool.or (isSigma1b_subst σ φ) (isPi1b_subst σ φ))
        (isSigma2b_subst σ ψ)
  | _, _, σ, .exB _ φ | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ =>
      isSigma2b_subst (liftSubst σ) φ
  | _, _, σ, .allB _ φ => isPi1b_subst (liftSubst σ) φ

private theorem isSigma2b_pi2b_to_kb3 {ctx : Nat} (φ : BussForm ctx) :
    (IsSigma2b φ = true → IsSigmaKb 3 φ = true ∧ IsPiKb 3 φ = true) ∧
    (IsPi2b φ = true → IsSigmaKb 3 φ = true ∧ IsPiKb 3 φ = true) := by
  induction φ with
  | bot | top | eq _ _ | le _ _ =>
      exact ⟨fun _ => by simp only [IsSigmaKb, IsPiKb]; exact ⟨trivial, trivial⟩,
             fun _ => by simp only [IsSigmaKb, IsPiKb]; exact ⟨trivial, trivial⟩⟩
  | neg φ _ =>
      constructor
      · intro h
        simp only [IsSigma2b, Bool.or_eq_true] at h
        simp only [IsSigmaKb, IsPiKb, Nat.zero_add, isSigmaKb_two, isPiKb_two, Bool.or_eq_true]
        rcases h with hs | hp
        · exact ⟨Or.inr (isPi2b_of_isSigma1b hs), Or.inl (isSigma2b_of_isSigma1b hs)⟩
        · exact ⟨Or.inr (isPi2b_of_isPi1b hp), Or.inl (isSigma2b_of_isPi1b hp)⟩
      · intro h
        simp only [IsPi2b] at h
        simp only [IsSigmaKb, IsPiKb, Nat.zero_add, isSigmaKb_two, isPiKb_two, Bool.or_eq_true]
        exact ⟨Or.inl h, Or.inl h⟩
  | conj φ ψ ih1 ih2 | disj φ ψ ih1 ih2 =>
      constructor
      · intro h
        simp only [IsSigma2b, Bool.and_eq_true] at h
        simp only [IsSigmaKb, IsPiKb, Bool.and_eq_true]
        exact ⟨⟨(ih1.1 h.1).1, (ih2.1 h.2).1⟩, ⟨(ih1.1 h.1).2, (ih2.1 h.2).2⟩⟩
      · intro h
        simp only [IsPi2b, Bool.and_eq_true] at h
        simp only [IsSigmaKb, IsPiKb, Bool.and_eq_true]
        exact ⟨⟨(ih1.2 h.1).1, (ih2.2 h.2).1⟩, ⟨(ih1.2 h.1).2, (ih2.2 h.2).2⟩⟩
  | impl φ ψ _ ih2 =>
      constructor
      · intro h
        simp only [IsSigma2b, Bool.and_eq_true, Bool.or_eq_true] at h
        simp only [IsSigmaKb, IsPiKb, Nat.zero_add, isSigmaKb_two, isPiKb_two,
          Bool.and_eq_true, Bool.or_eq_true]
        refine ⟨⟨?_, (ih2.1 h.2).1⟩, ⟨?_, (ih2.1 h.2).2⟩⟩
        · rcases h.1 with hs | hp
          · exact Or.inl (isSigma2b_of_isSigma1b hs)
          · exact Or.inl (isSigma2b_of_isPi1b hp)
        · rcases h.1 with hs | hp
          · exact Or.inl (isSigma2b_of_isSigma1b hs)
          · exact Or.inl (isSigma2b_of_isPi1b hp)
      · intro h
        simp only [IsPi2b, Bool.and_eq_true] at h
        simp only [IsSigmaKb, IsPiKb, Nat.zero_add, isSigmaKb_two, isPiKb_two,
          Bool.and_eq_true, Bool.or_eq_true]
        exact ⟨⟨Or.inl h.1, (ih2.2 h.2).1⟩, ⟨Or.inl h.1, (ih2.2 h.2).2⟩⟩
  | exB _ φ ih =>
      constructor
      · intro h
        simp only [IsSigma2b] at h
        simp only [IsSigmaKb, IsPiKb, Nat.zero_add, isSigmaKb_two]
        exact ⟨(ih.1 h).1, h⟩
      · intro h
        simp only [IsPi2b] at h
        simp only [IsSigmaKb, IsPiKb, Nat.zero_add, isSigmaKb_two]
        have hs2 : IsSigma2b φ = true := isSigma2b_of_isSigma1b h
        exact ⟨(ih.1 hs2).1, hs2⟩
  | allB _ φ ih =>
      constructor
      · intro h
        simp only [IsSigma2b] at h
        simp only [IsSigmaKb, IsPiKb, Nat.zero_add, isPiKb_two]
        have hp2 : IsPi2b φ = true := isPi2b_of_isPi1b h
        exact ⟨hp2, (ih.2 hp2).2⟩
      · intro h
        simp only [IsPi2b] at h
        simp only [IsSigmaKb, IsPiKb, Nat.zero_add, isPiKb_two]
        exact ⟨h, (ih.2 h).2⟩
  | exSharp _ φ ih | allSharp _ φ ih =>
      constructor
      · intro h
        simp only [IsSigma2b] at h
        simp only [IsSigmaKb, IsPiKb]
        exact ⟨(ih.1 h).1, (ih.1 h).2⟩
      · intro h
        simp only [IsPi2b] at h
        simp only [IsSigmaKb, IsPiKb]
        exact ⟨(ih.2 h).1, (ih.2 h).2⟩

/-- Monotonicity of the bounded quantifier hierarchy: `Σₖᵇ ∪ Πₖᵇ ⊆ Σₖ₊₁ᵇ ∩ Πₖ₊₁ᵇ`. -/
theorem isSigmaKb_piKb_mono : ∀ (k : Nat) {ctx : Nat} (φ : BussForm ctx),
    (IsSigmaKb k φ = true → IsSigmaKb (k + 1) φ = true ∧ IsPiKb (k + 1) φ = true) ∧
    (IsPiKb k φ = true → IsSigmaKb (k + 1) φ = true ∧ IsPiKb (k + 1) φ = true)
  | 0, _, φ => by
      simp only [isSigmaKb_zero, isPiKb_zero, Nat.zero_add, isSigmaKb_one, isPiKb_one]
      exact ⟨fun h => ⟨isSigma1b_of_isSigma0b h, isPi1b_of_isSigma0b h⟩,
             fun h => ⟨isSigma1b_of_isSigma0b h, isPi1b_of_isSigma0b h⟩⟩
  | 1, _, φ => by
      change (IsSigmaKb 1 φ = true → IsSigmaKb 2 φ = true ∧ IsPiKb 2 φ = true) ∧
        (IsPiKb 1 φ = true → IsSigmaKb 2 φ = true ∧ IsPiKb 2 φ = true)
      simp only [isSigmaKb_one, isPiKb_one, isSigmaKb_two, isPiKb_two]
      exact ⟨fun h => ⟨isSigma2b_of_isSigma1b h, isPi2b_of_isSigma1b h⟩,
             fun h => ⟨isSigma2b_of_isPi1b h, isPi2b_of_isPi1b h⟩⟩
  | 2, _, φ => by
      change (IsSigmaKb 2 φ = true → IsSigmaKb 3 φ = true ∧ IsPiKb 3 φ = true) ∧
        (IsPiKb 2 φ = true → IsSigmaKb 3 φ = true ∧ IsPiKb 3 φ = true)
      simpa only [isSigmaKb_two, isPiKb_two] using isSigma2b_pi2b_to_kb3 φ
  | k + 3, ctx, φ => by
      have ihk := fun {c : Nat} (ψ : BussForm c) => isSigmaKb_piKb_mono (k + 2) ψ
      induction φ with
      | bot | top | eq _ _ | le _ _ =>
          exact ⟨fun _ => by simp only [IsSigmaKb, IsPiKb]; exact ⟨trivial, trivial⟩,
                 fun _ => by simp only [IsSigmaKb, IsPiKb]; exact ⟨trivial, trivial⟩⟩
      | neg φ _ =>
          constructor
          · intro h
            simp only [IsSigmaKb, IsPiKb, Bool.or_eq_true] at h ⊢
            rcases h with hs | hp
            · have h1 := (ihk φ).1 hs
              exact ⟨Or.inl h1.1, Or.inl h1.1⟩
            · have h1 := (ihk φ).2 hp
              exact ⟨Or.inl h1.1, Or.inl h1.1⟩
          · intro h
            simp only [IsSigmaKb, IsPiKb, Bool.or_eq_true] at h ⊢
            rcases h with hs | hp
            · have h1 := (ihk φ).1 hs
              exact ⟨Or.inl h1.1, Or.inl h1.1⟩
            · have h1 := (ihk φ).2 hp
              exact ⟨Or.inl h1.1, Or.inl h1.1⟩
      | conj φ ψ ih1 ih2 | disj φ ψ ih1 ih2 =>
          constructor
          · intro h
            simp only [IsSigmaKb, IsPiKb, Bool.and_eq_true] at h ⊢
            exact ⟨⟨(ih1.1 h.1).1, (ih2.1 h.2).1⟩, ⟨(ih1.1 h.1).2, (ih2.1 h.2).2⟩⟩
          · intro h
            simp only [IsSigmaKb, IsPiKb, Bool.and_eq_true] at h ⊢
            exact ⟨⟨(ih1.2 h.1).1, (ih2.2 h.2).1⟩, ⟨(ih1.2 h.1).2, (ih2.2 h.2).2⟩⟩
      | impl φ ψ _ ih2 =>
          constructor
          · intro h
            simp only [IsSigmaKb, IsPiKb, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
            have h1 : IsSigmaKb (k + 3) φ = true := by
              rcases h.1 with hs | hp
              · exact ((ihk φ).1 hs).1
              · exact ((ihk φ).2 hp).1
            exact ⟨⟨Or.inl h1, (ih2.1 h.2).1⟩, ⟨Or.inl h1, (ih2.1 h.2).2⟩⟩
          · intro h
            simp only [IsSigmaKb, IsPiKb, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
            have h1 : IsSigmaKb (k + 3) φ = true := by
              rcases h.1 with hs | hp
              · exact ((ihk φ).1 hs).1
              · exact ((ihk φ).2 hp).1
            exact ⟨⟨Or.inl h1, (ih2.2 h.2).1⟩, ⟨Or.inl h1, (ih2.2 h.2).2⟩⟩
      | exB _ φ ih =>
          constructor
          · intro h
            simp only [IsSigmaKb, IsPiKb] at h ⊢
            exact ⟨(ih.1 h).1, h⟩
          · intro h
            simp only [IsSigmaKb, IsPiKb] at h ⊢
            have hk : IsSigmaKb (k + 3) φ = true := ((ihk φ).1 h).1
            exact ⟨(ih.1 hk).1, hk⟩
      | allB _ φ ih =>
          constructor
          · intro h
            simp only [IsSigmaKb, IsPiKb] at h ⊢
            have hk : IsPiKb (k + 3) φ = true := ((ihk φ).2 h).2
            exact ⟨hk, (ih.2 hk).2⟩
          · intro h
            simp only [IsSigmaKb, IsPiKb] at h ⊢
            exact ⟨h, (ih.2 h).2⟩
      | exSharp _ φ ih | allSharp _ φ ih =>
          constructor
          · intro h
            simp only [IsSigmaKb, IsPiKb] at h ⊢
            exact ⟨(ih.1 h).1, (ih.1 h).2⟩
          · intro h
            simp only [IsSigmaKb, IsPiKb] at h ⊢
            exact ⟨(ih.2 h).1, (ih.2 h).2⟩

/-! ### `Π₁ᵇ ↔ ¬Σ₁ᵇ` Syntactic Dualization and Choice-Free Bounded `Σ₁ᵇ` Decidability -/

/-- Syntactic De Morgan dual negation `dualNeg` mapping any `Π₁ᵇ` formula into an equivalent
`Σ₁ᵇ` negation. -/
def dualNeg : ∀ {ctx : Nat}, BussForm ctx → BussForm ctx
  | _, .bot => .top
  | _, .top => .bot
  | _, .eq t₁ t₂ => .neg (.eq t₁ t₂)
  | _, .le t₁ t₂ => .neg (.le t₁ t₂)
  | _, .neg φ => φ
  | _, .conj φ ψ => .disj (dualNeg φ) (dualNeg ψ)
  | _, .disj φ ψ => .conj (dualNeg φ) (dualNeg ψ)
  | _, .impl φ ψ => .conj φ (dualNeg ψ)
  | _, .exB _ _ => .bot
  | _, .allB t φ => .exB t (dualNeg φ)
  | _, .exSharp t φ => .allSharp t (dualNeg φ)
  | _, .allSharp t φ => .exSharp t (dualNeg φ)

/-- For every `Π₁ᵇ` formula `φ`, `dualNeg φ` is syntactically `Σ₁ᵇ`. -/
theorem isSigma1b_dualNeg {ctx : Nat} : ∀ (φ : BussForm ctx),
    IsPi1b φ = true → IsSigma1b (dualNeg φ) = true
  | .bot, _ | .top, _ | .eq _ _, _ | .le _ _, _ => rfl
  | .neg φ, h => h
  | .conj φ ψ, h => by
      simp only [IsPi1b, Bool.and_eq_true] at h
      simp only [dualNeg, IsSigma1b, Bool.and_eq_true]
      exact ⟨isSigma1b_dualNeg φ h.1, isSigma1b_dualNeg ψ h.2⟩
  | .disj φ ψ, h => by
      simp only [IsPi1b, Bool.and_eq_true] at h
      simp only [dualNeg, IsSigma1b, Bool.and_eq_true]
      exact ⟨isSigma1b_dualNeg φ h.1, isSigma1b_dualNeg ψ h.2⟩
  | .impl φ ψ, h => by
      simp only [IsPi1b, Bool.and_eq_true] at h
      simp only [dualNeg, IsSigma1b, Bool.and_eq_true]
      exact ⟨h.1, isSigma1b_dualNeg ψ h.2⟩
  | .exB _ _, h => by cases h
  | .allB _ φ, h | .exSharp _ φ, h | .allSharp _ φ, h => isSigma1b_dualNeg φ h

/-- `dualNeg` commutes with variable renaming. -/
theorem dualNeg_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (φ : BussForm ctx₁),
    (dualNeg φ).rename r = dualNeg (φ.rename r)
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .neg _ | _, _, _, .exB _ _ => rfl
  | _, _, r, .conj φ ψ => congrArg₂ BussForm.disj (dualNeg_rename r φ) (dualNeg_rename r ψ)
  | _, _, r, .disj φ ψ => congrArg₂ BussForm.conj (dualNeg_rename r φ) (dualNeg_rename r ψ)
  | _, _, r, .impl _ ψ => congrArg₂ BussForm.conj rfl (dualNeg_rename r ψ)
  | _, _, r, .allB _ φ => congrArg (BussForm.exB _) (dualNeg_rename (liftRen r) φ)
  | _, _, r, .exSharp _ φ => congrArg (BussForm.allSharp _) (dualNeg_rename (liftRen r) φ)
  | _, _, r, .allSharp _ φ => congrArg (BussForm.exSharp _) (dualNeg_rename (liftRen r) φ)

/-- `dualNeg` commutes with term substitution. -/
theorem dualNeg_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (φ : BussForm ctx₁), (dualNeg φ).subst σ = dualNeg (φ.subst σ)
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .neg _ | _, _, _, .exB _ _ => rfl
  | _, _, σ, .conj φ ψ => congrArg₂ BussForm.disj (dualNeg_subst σ φ) (dualNeg_subst σ ψ)
  | _, _, σ, .disj φ ψ => congrArg₂ BussForm.conj (dualNeg_subst σ φ) (dualNeg_subst σ ψ)
  | _, _, σ, .impl _ ψ => congrArg₂ BussForm.conj rfl (dualNeg_subst σ ψ)
  | _, _, σ, .allB _ φ => congrArg (BussForm.exB _) (dualNeg_subst (liftSubst σ) φ)
  | _, _, σ, .exSharp _ φ => congrArg (BussForm.allSharp _) (dualNeg_subst (liftSubst σ) φ)
  | _, _, σ, .allSharp _ φ => congrArg (BussForm.exSharp _) (dualNeg_subst (liftSubst σ) φ)

private def firstBoundedTrue (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if p n then n else firstBoundedTrue p n

private theorem firstBoundedTrue_spec (p : Nat → Bool) :
    ∀ n w, w < n → p w = true → firstBoundedTrue p n < n ∧ p (firstBoundedTrue p n) = true
  | 0, _, hw, _ => absurd hw (Nat.not_lt_zero _)
  | n + 1, w, hw, hp => by
      dsimp only [firstBoundedTrue]
      cases hn : p n with
      | true => exact ⟨Nat.lt_succ_self n, hn⟩
      | false =>
          have hlt : w < n := by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hw) with h | rfl
            · exact h
            · simp [hp] at hn
          have ih := firstBoundedTrue_spec p n w hlt hp
          exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩

private def buildWitnessSeq (witOf : Nat → Nat) (widthMask : Nat) : Nat → Nat
  | 0 => witOf 0 % 2 ^ bitLen widthMask
  | m + 1 => padAppendNat widthMask (buildWitnessSeq witOf widthMask m) (witOf (m + 1))

private theorem buildWitnessSeq_spec (witOf : Nat → Nat) (widthMask boundLen : Nat)
    (hwit : ∀ y, y ≤ boundLen → bitLen (witOf y) ≤ bitLen widthMask) :
    ∀ k y, y ≤ k → k ≤ boundLen →
      (buildWitnessSeq witOf widthMask k / 2 ^ ((k - y) * bitLen widthMask)) %
        2 ^ bitLen widthMask = witOf y
  | 0, y, hy, hkt => by
      have hy0 : y = 0 := by omega
      subst hy0
      simp only [Nat.sub_zero, Nat.zero_mul, Nat.pow_zero, Nat.div_one, buildWitnessSeq]
      have hlt : witOf 0 < 2 ^ bitLen widthMask := bitLen_le_iff_lt_two_pow.mp (hwit 0 hkt)
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
  | k + 1, y, hy, hkt => by
      have hstep := seqGetNat_padAppend_step widthMask (buildWitnessSeq witOf widthMask k)
        (witOf (k + 1)) (hwit (k + 1) hkt)
      rcases Nat.eq_or_lt_of_le hy with rfl | hylt
      · simp only [Nat.sub_self, Nat.zero_mul, Nat.pow_zero, Nat.div_one, buildWitnessSeq]
        exact hstep.1
      · have hsub : k + 1 - y = (k - y) + 1 := by omega
        rw [hsub, Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm _ (2 ^ bitLen widthMask),
          ← Nat.div_div_eq_div_mul]
        dsimp only [buildWitnessSeq]
        rw [hstep.2]
        exact buildWitnessSeq_spec witOf widthMask boundLen hwit k y (by omega) (by omega)

/-- Choice-free Boolean decision procedure `evalSigma1bBool ρ φ` for any `Σ₁ᵇ` formula `φ`,
searching over the polynomial witness bound `2 ^ (witBoundPoly φ).eval (maxBitLen ρ)`. -/
def evalSigma1bBool {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx) : Bool :=
  (List.range (2 ^ (witBoundPoly φ).eval (maxBitLen ρ))).any (fun w => witnessBool ρ w φ)

/-- Every true `Σ₁ᵇ` formula admits a concrete `witnessBool` witness strictly below
`2 ^ (witBoundPoly φ).eval (maxBitLen ρ)` (constructed via `trimWitnessFunc`). -/
theorem sat_implies_bounded_witnessBool {ctx : Nat} : ∀ (φ : BussForm ctx) (ρ : Fin ctx → Nat),
    IsSigma1b φ = true → Sat ρ φ →
    ∃ w : Nat, w < 2 ^ (witBoundPoly φ).eval (maxBitLen ρ) ∧ witnessBool ρ w φ = true := by
  intro φ
  induction φ with
  | bot => intro _ _ h; exact False.elim h
  | top =>
      intro ρ _ _
      exact ⟨0, Nat.two_pow_pos _, rfl⟩
  | eq t₁ t₂ =>
      intro ρ _ h
      exact ⟨0, Nat.two_pow_pos _, decide_eq_true h⟩
  | le t₁ t₂ =>
      intro ρ _ h
      exact ⟨0, Nat.two_pow_pos _, decide_eq_true h⟩
  | neg φ _ =>
      intro ρ h1 hsat
      have h0 : IsSigma0b φ = true := h1
      have hf : evalSigma0b ρ φ = false := by
        cases hv : evalSigma0b ρ φ with
        | false => rfl
        | true => exact False.elim (hsat ((evalSigma0b_iff_sat ρ h0).mp hv))
      exact ⟨0, Nat.two_pow_pos _, by simp [witnessBool, hf]⟩
  | conj φ ψ ih1 ih2 =>
      intro ρ h1 hsat
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      obtain ⟨w1, _, hw1⟩ := ih1 ρ h1.1 hsat.1
      obtain ⟨w2, _, hw2⟩ := ih2 ρ h1.2 hsat.2
      have htr := trimWitnessFunc_spec (.conj φ ψ) ρ (pairNat w1 w2)
      refine ⟨evalPV1Pure (trimWitnessFunc (.conj φ ψ)) (consEnv (pairNat w1 w2) ρ),
        bitLen_le_iff_lt_two_pow.mp htr.1, htr.2 ?_⟩
      simp only [witnessBool, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
      exact ⟨hw1, hw2⟩
  | disj φ ψ ih1 ih2 =>
      intro ρ h1 hsat
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      rcases hsat with hs1 | hs2
      · obtain ⟨w1, _, hw1⟩ := ih1 ρ h1.1 hs1
        have htr := trimWitnessFunc_spec (.disj φ ψ) ρ (pairNat w1 0)
        refine ⟨evalPV1Pure (trimWitnessFunc (.disj φ ψ)) (consEnv (pairNat w1 0) ρ),
          bitLen_le_iff_lt_two_pow.mp htr.1, htr.2 ?_⟩
        simp only [witnessBool, fstNat_pairNat, Bool.or_eq_true]
        exact Or.inl hw1
      · obtain ⟨w2, _, hw2⟩ := ih2 ρ h1.2 hs2
        have htr := trimWitnessFunc_spec (.disj φ ψ) ρ (pairNat 0 w2)
        refine ⟨evalPV1Pure (trimWitnessFunc (.disj φ ψ)) (consEnv (pairNat 0 w2) ρ),
          bitLen_le_iff_lt_two_pow.mp htr.1, htr.2 ?_⟩
        simp only [witnessBool, sndNat_pairNat, Bool.or_eq_true]
        exact Or.inr hw2
  | impl φ ψ _ ih2 =>
      intro ρ h1 hsat
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      cases hv : evalSigma0b ρ φ with
      | false =>
          refine ⟨0, Nat.two_pow_pos _, ?_⟩
          simp only [witnessBool, hv, Bool.not_false, Bool.true_or]
      | true =>
          have hφ : Sat ρ φ := (evalSigma0b_iff_sat ρ h1.1).mp hv
          obtain ⟨w2, hw2_lt, hw2⟩ := ih2 ρ h1.2 (hsat hφ)
          refine ⟨w2, hw2_lt, ?_⟩
          simp only [witnessBool, hw2, Bool.or_true]
  | exB t φ ih =>
      intro ρ h1 hsat
      obtain ⟨y, hy_le, hsy⟩ := hsat
      obtain ⟨w, _, hw⟩ := ih (consEnv y ρ) h1 hsy
      have htr := trimWitnessFunc_spec (.exB t φ) ρ (pairNat y w)
      refine ⟨evalPV1Pure (trimWitnessFunc (.exB t φ)) (consEnv (pairNat y w) ρ),
        bitLen_le_iff_lt_two_pow.mp htr.1, htr.2 ?_⟩
      simp only [witnessBool, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hy_le, hw⟩
  | allB _ _ _ => intro _ h1 _; cases h1
  | exSharp t φ ih =>
      intro ρ h1 hsat
      obtain ⟨y, hy_le, hsy⟩ := hsat
      obtain ⟨w, _, hw⟩ := ih (consEnv y ρ) h1 hsy
      have htr := trimWitnessFunc_spec (.exSharp t φ) ρ (pairNat y w)
      refine ⟨evalPV1Pure (trimWitnessFunc (.exSharp t φ)) (consEnv (pairNat y w) ρ),
        bitLen_le_iff_lt_two_pow.mp htr.1, htr.2 ?_⟩
      simp only [witnessBool, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hy_le, hw⟩
  | @allSharp ctx t φ ih =>
      intro ρ h1 hsat
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (witBoundPoly φ).comp envP
      let widthMask : Nat := evalPV1Pure (polyBoundFunc (b := false) ctx inner) ρ
      let witOf : Nat → Nat := fun y =>
        firstBoundedTrue (fun w => witnessBool (consEnv y ρ) w φ)
          (2 ^ (witBoundPoly φ).eval (maxBitLen (consEnv y ρ)))
      have hwitOf_ok : ∀ y, y ≤ bitLen (evalTermPure ρ t) →
          bitLen (witOf y) ≤ bitLen widthMask ∧ witnessBool (consEnv y ρ) (witOf y) φ = true := by
        intro y hy
        obtain ⟨w, hw_lt, hw_ok⟩ := ih (consEnv y ρ) h1 (hsat y hy)
        have hfound := firstBoundedTrue_spec (fun w => witnessBool (consEnv y ρ) w φ)
          (2 ^ (witBoundPoly φ).eval (maxBitLen (consEnv y ρ))) w hw_lt hw_ok
        refine ⟨?_, hfound.2⟩
        apply bitLen_mono
        apply le_evalPV1_polyBoundFunc_of_bitLen
        have hmb : maxBitLen (consEnv y ρ) ≤ envP.eval (maxBitLen ρ) := by
          rw [maxBitLen_consEnv]
          apply Nat.max_le.mpr
          constructor
          · have h1' : bitLen y ≤ bitLen (evalTermPure ρ t) :=
              Nat.le_trans (bitLen_le_self y) hy
            have h2' : bitLen (evalTermPure ρ t) ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := by
              rw [← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen t.toFunc ρ
            exact Nat.le_trans (Nat.le_trans h1' h2') (PolyBound.le_eval_max_left _ _ _)
          · exact Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
              (PolyBound.le_eval_max_right _ _ _)
        exact Nat.le_trans (bitLen_le_iff_lt_two_pow.mpr hfound.1)
          (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      let lenTerm := evalTermPure ρ t
      let rawSeq := pairNat (pairNat widthMask lenTerm)
        (buildWitnessSeq witOf widthMask (bitLen lenTerm))
      have htr := trimWitnessFunc_spec (.allSharp t φ) ρ rawSeq
      refine ⟨evalPV1Pure (trimWitnessFunc (.allSharp t φ)) (consEnv rawSeq ρ),
        bitLen_le_iff_lt_two_pow.mp htr.1, htr.2 ?_⟩
      simp only [witnessBool, List.all_eq_true, List.mem_range]
      intro y hy
      have hyLe : y ≤ bitLen lenTerm := by dsimp only [lenTerm]; omega
      have hseq : seqGetNat rawSeq y = witOf y := by
        simp only [seqGetNat, rawSeq, fstNat_pairNat, sndNat_pairNat]
        exact buildWitnessSeq_spec witOf widthMask (bitLen lenTerm)
          (fun z hz => (hwitOf_ok z hz).1) (bitLen lenTerm) y hyLe (Nat.le_refl _)
      rw [hseq]
      exact (hwitOf_ok y hyLe).2

/-- Exact equivalence `evalSigma1bBool ρ φ = true ↔ Sat ρ φ` for every `Σ₁ᵇ` formula `φ`. -/
theorem evalSigma1bBool_iff_sat {ctx : Nat} (ρ : Fin ctx → Nat) {φ : BussForm ctx}
    (h1 : IsSigma1b φ = true) : evalSigma1bBool ρ φ = true ↔ Sat ρ φ := by
  constructor
  · intro h
    obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h
    exact witnessBool_implies_sat ρ w h1 hw
  · intro hsat
    obtain ⟨w, hw_lt, hw⟩ := sat_implies_bounded_witnessBool φ ρ h1 hsat
    exact List.any_eq_true.mpr ⟨w, List.mem_range.mpr hw_lt, hw⟩

/-- Exact equivalence `evalSigma1bBool ρ φ = false ↔ ¬ Sat ρ φ` for every `Σ₁ᵇ` formula `φ`. -/
theorem evalSigma1bBool_eq_false_iff_not_sat {ctx : Nat} (ρ : Fin ctx → Nat) {φ : BussForm ctx}
    (h1 : IsSigma1b φ = true) : evalSigma1bBool ρ φ = false ↔ ¬ Sat ρ φ := by
  have hev := evalSigma1bBool_iff_sat ρ h1
  constructor
  · intro hf hsat
    exact Bool.false_ne_true (hf.symm.trans (hev.mpr hsat))
  · intro hns
    cases hb : evalSigma1bBool ρ φ with
    | false => rfl
    | true => exact False.elim (hns (hev.mp hb))

/-- For every `Π₁ᵇ` formula `φ`, `Sat ρ φ ↔ evalSigma1bBool ρ (dualNeg φ) = false`. -/
theorem sat_pi1b_iff_not_dualNeg {ctx : Nat} : ∀ (φ : BussForm ctx) (ρ : Fin ctx → Nat),
    IsPi1b φ = true → (Sat ρ φ ↔ evalSigma1bBool ρ (dualNeg φ) = false)
  | .bot, ρ, _ =>
      ⟨False.elim, fun hf => False.elim (Bool.false_ne_true
        (hf.symm.trans ((evalSigma1bBool_iff_sat ρ (φ := .top) rfl).mpr trivial)))⟩
  | .top, ρ, _ =>
      ⟨fun _ => (evalSigma1bBool_eq_false_iff_not_sat ρ (φ := .bot) rfl).mpr id,
       fun _ => trivial⟩
  | .eq t₁ t₂, ρ, _ => by
      have hev := evalSigma1bBool_eq_false_iff_not_sat ρ (φ := .neg (.eq t₁ t₂)) rfl
      simp only [dualNeg, Sat] at hev ⊢
      rw [hev]
      by_cases h : evalTermPure ρ t₁ = evalTermPure ρ t₂
      · exact ⟨fun _ hn => hn h, fun _ => h⟩
      · exact ⟨fun h' => False.elim (h h'), fun hn => False.elim (hn h)⟩
  | .le t₁ t₂, ρ, _ => by
      have hev := evalSigma1bBool_eq_false_iff_not_sat ρ (φ := .neg (.le t₁ t₂)) rfl
      simp only [dualNeg, Sat] at hev ⊢
      rw [hev]
      by_cases h : evalTermPure ρ t₁ ≤ evalTermPure ρ t₂
      · exact ⟨fun _ hn => hn h, fun _ => h⟩
      · exact ⟨fun h' => False.elim (h h'), fun hn => False.elim (hn h)⟩
  | .neg φ, ρ, h => by
      have h1 : IsSigma1b φ = true := h
      exact (evalSigma1bBool_eq_false_iff_not_sat ρ h1).symm
  | .conj φ ψ, ρ, h => by
      simp only [IsPi1b, Bool.and_eq_true] at h
      have ih1 := sat_pi1b_iff_not_dualNeg φ ρ h.1
      have ih2 := sat_pi1b_iff_not_dualNeg ψ ρ h.2
      have h1 := isSigma1b_dualNeg φ h.1
      have h2 := isSigma1b_dualNeg ψ h.2
      have h12 : IsSigma1b (dualNeg (.conj φ ψ)) = true := isSigma1b_dualNeg (.conj φ ψ)
        (by simp [IsPi1b, h.1, h.2])
      have hev12 := evalSigma1bBool_eq_false_iff_not_sat ρ h12
      have hev1 := evalSigma1bBool_eq_false_iff_not_sat ρ h1
      have hev2 := evalSigma1bBool_eq_false_iff_not_sat ρ h2
      simp only [Sat, dualNeg] at ih1 ih2 hev12 hev1 hev2 ⊢
      rw [ih1, ih2, hev12, hev1, hev2]
      exact not_or.symm
  | .disj φ ψ, ρ, h => by
      simp only [IsPi1b, Bool.and_eq_true] at h
      have ih1 := sat_pi1b_iff_not_dualNeg φ ρ h.1
      have ih2 := sat_pi1b_iff_not_dualNeg ψ ρ h.2
      have h1 := isSigma1b_dualNeg φ h.1
      have h2 := isSigma1b_dualNeg ψ h.2
      have h12 : IsSigma1b (dualNeg (.disj φ ψ)) = true := isSigma1b_dualNeg (.disj φ ψ)
        (by simp [IsPi1b, h.1, h.2])
      have hev12 := evalSigma1bBool_eq_false_iff_not_sat ρ h12
      have hev1 := evalSigma1bBool_iff_sat ρ h1
      have hev2 := evalSigma1bBool_iff_sat ρ h2
      simp only [Sat, dualNeg] at ih1 ih2 hev12 hev1 hev2 ⊢
      rw [ih1, ih2, hev12, ← hev1, ← hev2]
      cases evalSigma1bBool ρ (dualNeg φ) <;> cases evalSigma1bBool ρ (dualNeg ψ) <;> simp
  | .impl φ ψ, ρ, h => by
      simp only [IsPi1b, Bool.and_eq_true] at h
      have ih2 := sat_pi1b_iff_not_dualNeg ψ ρ h.2
      have h1 : IsSigma1b φ = true := h.1
      have h2 := isSigma1b_dualNeg ψ h.2
      have h12 : IsSigma1b (dualNeg (.impl φ ψ)) = true := isSigma1b_dualNeg (.impl φ ψ)
        (by simp [IsPi1b, h1, h.2])
      have hev12 := evalSigma1bBool_eq_false_iff_not_sat ρ h12
      have hev1 := evalSigma1bBool_iff_sat ρ h1
      have hev2 := evalSigma1bBool_iff_sat ρ h2
      simp only [Sat, dualNeg] at ih2 hev12 hev1 hev2 ⊢
      rw [ih2, hev12, ← hev1, ← hev2]
      cases evalSigma1bBool ρ φ <;> cases evalSigma1bBool ρ (dualNeg ψ) <;> simp
  | .exB _ _, _, h => by cases h
  | .allB t φ, ρ, h => by
      have hp : IsPi1b φ = true := h
      have hd : IsSigma1b (dualNeg φ) = true := isSigma1b_dualNeg φ hp
      have hex : IsSigma1b (dualNeg (.allB t φ)) = true := isSigma1b_dualNeg (.allB t φ) hp
      have hev := evalSigma1bBool_eq_false_iff_not_sat ρ hex
      simp only [dualNeg, Sat] at hev ⊢
      rw [hev]
      constructor
      · rintro hall ⟨y, hy, hdn⟩
        have hf := (sat_pi1b_iff_not_dualNeg φ (consEnv y ρ) hp).mp (hall y hy)
        exact Bool.false_ne_true (hf.symm.trans ((evalSigma1bBool_iff_sat (consEnv y ρ) hd).mpr hdn))
      · intro hnot y hy
        rw [sat_pi1b_iff_not_dualNeg φ (consEnv y ρ) hp]
        exact (evalSigma1bBool_eq_false_iff_not_sat (consEnv y ρ) hd).mpr
          (fun hdn => hnot ⟨y, hy, hdn⟩)
  | .exSharp t φ, ρ, h => by
      have hp : IsPi1b φ = true := h
      have hd : IsSigma1b (dualNeg φ) = true := isSigma1b_dualNeg φ hp
      have hall : IsSigma1b (dualNeg (.exSharp t φ)) = true := isSigma1b_dualNeg (.exSharp t φ) hp
      have hev := evalSigma1bBool_eq_false_iff_not_sat ρ hall
      simp only [dualNeg, Sat] at hev ⊢
      rw [hev]
      constructor
      · rintro ⟨y, hy, hφ⟩ hall'
        have hf := (sat_pi1b_iff_not_dualNeg φ (consEnv y ρ) hp).mp hφ
        exact Bool.false_ne_true (hf.symm.trans
          ((evalSigma1bBool_iff_sat (consEnv y ρ) hd).mpr (hall' y hy)))
      · intro hnot
        have hex : (List.range (bitLen (evalTermPure ρ t) + 1)).any
            (fun y => !(evalSigma1bBool (consEnv y ρ) (dualNeg φ))) = true := by
          by_cases ha : (List.range (bitLen (evalTermPure ρ t) + 1)).any
              (fun y => !(evalSigma1bBool (consEnv y ρ) (dualNeg φ))) = true
          · exact ha
          · exfalso
            apply hnot
            intro y hy
            apply (evalSigma1bBool_iff_sat (consEnv y ρ) hd).mp
            cases hb : evalSigma1bBool (consEnv y ρ) (dualNeg φ) with
            | true => rfl
            | false =>
                exfalso
                apply ha
                exact List.any_eq_true.mpr ⟨y, List.mem_range.mpr (by omega), by simp [hb]⟩
        obtain ⟨y, hy_mem, hy_neg⟩ := List.any_eq_true.mp hex
        have hy_le : y ≤ bitLen (evalTermPure ρ t) := by
          have := List.mem_range.mp hy_mem; omega
        have hy_false : evalSigma1bBool (consEnv y ρ) (dualNeg φ) = false := by
          cases hb : evalSigma1bBool (consEnv y ρ) (dualNeg φ) with
          | false => rfl
          | true => simp [hb] at hy_neg
        exact ⟨y, hy_le, (sat_pi1b_iff_not_dualNeg φ (consEnv y ρ) hp).mpr hy_false⟩
  | .allSharp t φ, ρ, h => by
      have hp : IsPi1b φ = true := h
      have hd : IsSigma1b (dualNeg φ) = true := isSigma1b_dualNeg φ hp
      have hex : IsSigma1b (dualNeg (.allSharp t φ)) = true := isSigma1b_dualNeg (.allSharp t φ) hp
      have hev := evalSigma1bBool_eq_false_iff_not_sat ρ hex
      simp only [dualNeg, Sat] at hev ⊢
      rw [hev]
      constructor
      · rintro hall ⟨y, hy, hdn⟩
        have hf := (sat_pi1b_iff_not_dualNeg φ (consEnv y ρ) hp).mp (hall y hy)
        exact Bool.false_ne_true (hf.symm.trans ((evalSigma1bBool_iff_sat (consEnv y ρ) hd).mpr hdn))
      · intro hnot y hy
        rw [sat_pi1b_iff_not_dualNeg φ (consEnv y ρ) hp]
        exact (evalSigma1bBool_eq_false_iff_not_sat (consEnv y ρ) hd).mpr
          (fun hdn => hnot ⟨y, hy, hdn⟩)

/-- Standard-model decidability for every `Π₁ᵇ` formula `φ`, reduced to `!evalSigma1bBool ρ (dualNeg φ)`. -/
theorem sat_pi1b_iff_evalBool {ctx : Nat} {φ : BussForm ctx} (ρ : Fin ctx → Nat)
    (h : IsPi1b φ = true) : Sat ρ φ ↔ (!evalSigma1bBool ρ (dualNeg φ)) = true := by
  rw [sat_pi1b_iff_not_dualNeg φ ρ h, Bool.not_eq_true']

/-- Standard-model duality `Sat ρ (dualNeg φ) ↔ ¬ Sat ρ φ` for every `Π₁ᵇ` formula `φ`. -/
theorem sat_dualNeg_iff {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat)
    (h : IsPi1b φ = true) : Sat ρ (dualNeg φ) ↔ ¬ Sat ρ φ := by
  rw [sat_pi1b_iff_not_dualNeg φ ρ h, ← evalSigma1bBool_iff_sat ρ (isSigma1b_dualNeg φ h)]
  cases evalSigma1bBool ρ (dualNeg φ) <;> simp

/-! ## Section 2: Syntactic `T¹₂` / `S²₂` Calculi and Buss's (`T¹₂ ⊆ S²₂`) Inclusion -/

/-- Decidable syntactic membership predicate for `Σ₁ᵇ ∪ Π₁ᵇ`. -/
def IsSigma1bOrPi1b {ctx : Nat} (φ : BussForm ctx) : Bool :=
  IsSigma1b φ || IsPi1b φ

/-- Every `Σ₁ᵇ` formula belongs to `Σ₁ᵇ ∪ Π₁ᵇ`. -/
theorem isSigma1bOrPi1b_of_isSigma1b {ctx : Nat} {φ : BussForm ctx} (h : IsSigma1b φ = true) :
    IsSigma1bOrPi1b φ = true :=
  Bool.or_eq_true_iff.mpr (Or.inl h)

/-- Every `Π₁ᵇ` formula belongs to `Σ₁ᵇ ∪ Π₁ᵇ`. -/
theorem isSigma1bOrPi1b_of_isPi1b {ctx : Nat} {φ : BussForm ctx} (h : IsPi1b φ = true) :
    IsSigma1bOrPi1b φ = true :=
  Bool.or_eq_true_iff.mpr (Or.inr h)

/-- `IsSigma1bOrPi1b` is invariant under variable renaming. -/
@[simp] theorem isSigma1bOrPi1b_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (φ : BussForm ctx₁) : IsSigma1bOrPi1b (φ.rename r) = IsSigma1bOrPi1b φ := by
  simp only [IsSigma1bOrPi1b, isSigma1b_rename, isPi1b_rename]

/-- `IsSigma1bOrPi1b` is invariant under term substitution. -/
@[simp] theorem isSigma1bOrPi1b_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (φ : BussForm ctx₁) : IsSigma1bOrPi1b (φ.subst σ) = IsSigma1bOrPi1b φ := by
  simp only [IsSigma1bOrPi1b, isSigma1b_subst, isPi1b_subst]

/-- Every formula in a sequent context list belongs to `Σ₂ᵇ`. -/
def AllSigma2b {ctx : Nat} (Γ : List (BussForm ctx)) : Prop :=
  ∀ φ ∈ Γ, IsSigma2b φ = true

/-- Lifting `AllSigma1b Δ` to `AllSigma2b Δ`. -/
theorem allSigma2b_of_allSigma1b {ctx : Nat} {Δ : List (BussForm ctx)} (h : AllSigma1b Δ) :
    AllSigma2b Δ :=
  fun φ hmem => isSigma2b_of_isSigma1b (h φ hmem)

/-- Standard-model conjunctive satisfaction of all antecedent formulas in `Γ`. -/
def AllSat {ctx : Nat} (ρ : Fin ctx → Nat) (Γ : List (BussForm ctx)) : Prop :=
  ∀ φ ∈ Γ, Sat ρ φ

/-- Standard-model disjunctive satisfaction of at least one succedent formula in `Δ`. -/
def AnySat {ctx : Nat} (ρ : Fin ctx → Nat) (Δ : List (BussForm ctx)) : Prop :=
  ∃ φ ∈ Δ, Sat ρ φ

/-! ### Gentzen Sequent Calculi `T12Proof` and `S22Proof` -/

/-- Gentzen sequent calculus for classical Buss `T¹₂` (`S¹₂` extended with quantifier-free
arithmetic `ArithBasicAx` axioms and linear `Σ₁ᵇ-IND`). -/
inductive T12Proof : ∀ {ctx : Nat}, List (BussForm ctx) → List (BussForm ctx) → Prop
  | ax {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      φ ∈ Γ → φ ∈ Δ → IsSigma1b φ = true → T12Proof Γ Δ
  | basicAx {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      BussBasicAx ctx φ → φ ∈ Δ → T12Proof Γ Δ
  | arithAx {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      ArithBasicAx ctx φ → φ ∈ Δ → T12Proof Γ Δ
  | botL {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      .bot ∈ Γ → T12Proof Γ Δ
  | topR {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      .top ∈ Δ → T12Proof Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (BussForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      AllSigma1b Δ₁ →
      T12Proof Γ₁ Δ₁ → T12Proof Γ₂ Δ₂
  | eqRefl {ctx : Nat} {Γ Δ : List (BussForm ctx)} (t : PV1Term false ctx) :
      .eq t t ∈ Δ → T12Proof Γ Δ
  | eqSubst {ctx : Nat} {Γ Δ : List (BussForm ctx)}
      (t₁ t₂ : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
      IsSigma1b φ = true →
      T12Proof (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂) :: Δ)
  | negL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      IsSigma0b φ = true → T12Proof Γ (φ :: Δ) → T12Proof (.neg φ :: Γ) Δ
  | negR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      IsSigma0b φ = true → T12Proof (φ :: Γ) Δ → T12Proof Γ (.neg φ :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      T12Proof (φ :: ψ :: Γ) Δ → T12Proof (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      AllSigma1b Δ →
      T12Proof Γ (φ :: Δ) → T12Proof Γ (ψ :: Δ) → T12Proof Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma1b φ = true → IsSigma1b ψ = true →
      T12Proof (φ :: Γ) Δ → T12Proof (ψ :: Γ) Δ → T12Proof (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      T12Proof Γ (φ :: ψ :: Δ) → T12Proof Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma0b φ = true →
      T12Proof Γ (φ :: Δ) → T12Proof (ψ :: Γ) Δ → T12Proof (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma0b φ = true →
      T12Proof (φ :: Γ) (ψ :: Δ) → T12Proof Γ (.impl φ ψ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (BussForm ctx)} (A : BussForm ctx) :
      IsSigma1b A = true →
      T12Proof Γ (A :: Δ) → T12Proof (A :: Γ) Δ → T12Proof Γ Δ
  | exBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      T12Proof (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      T12Proof (.exB t φ :: Γ) Δ
  | exBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      AllSigma1b Δ →
      T12Proof Γ (.le u t :: Δ) → T12Proof Γ (φ.subst (substOne u) :: Δ) →
      T12Proof Γ (.exB t φ :: Δ)
  | exSharpL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      T12Proof (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      T12Proof (.exSharp t φ :: Γ) Δ
  | exSharpR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      AllSigma1b Δ →
      T12Proof Γ (.le u (bitLenTerm t) :: Δ) → T12Proof Γ (φ.subst (substOne u) :: Δ) →
      T12Proof Γ (.exSharp t φ :: Δ)
  | allSharpL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      AllSigma1b Δ →
      T12Proof Γ (.le u (bitLenTerm t) :: Δ) → T12Proof (φ.subst (substOne u) :: Γ) Δ →
      T12Proof (.allSharp t φ :: Γ) Δ
  | allSharpR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      IsSigma1b φ = true → AllSigma1b Δ →
      T12Proof (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      T12Proof Γ (.allSharp t φ :: Δ)
  | pind {ctx : Nat} {Γ Δ : List (BussForm ctx)} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      IsSigma1b φ = true → AllSigma1b Δ →
      T12Proof Γ (φ.subst (substOne zeroTerm) :: Δ) →
      T12Proof (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      T12Proof Γ (φ.subst (substOne t) :: Δ)
  | ind {ctx : Nat} {Γ Δ : List (BussForm ctx)} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      IsSigma1b φ = true → AllSigma1b Δ →
      T12Proof Γ (φ.subst (substOne zeroTerm) :: Δ) →
      T12Proof (φ :: .le (succTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ.subst (substZeroInPlace (succTerm (.var 0))) :: Δ.map (·.rename Fin.succ)) →
      T12Proof Γ (φ.subst (substOne t) :: Δ)

/-- Gentzen sequent calculus for classical Buss `S²₂` (`Σ₂ᵇ` free-cut-free normal form),
with `BussBasicAx`, `ArithBasicAx`, equality, `(Σ₁ᵇ ∪ Π₁ᵇ)` negation and implication rules,
`Π₁ᵇ` bounded universal rules, `Σ₂ᵇ`-cut, and `Σ₂ᵇ`-`PIND`. -/
inductive S22Proof : ∀ {ctx : Nat}, List (BussForm ctx) → List (BussForm ctx) → Prop
  | ax {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      φ ∈ Γ → φ ∈ Δ → IsSigma2b φ = true → S22Proof Γ Δ
  | basicAx {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      BussBasicAx ctx φ → φ ∈ Δ → S22Proof Γ Δ
  | arithAx {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      ArithBasicAx ctx φ → φ ∈ Δ → S22Proof Γ Δ
  | botL {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      .bot ∈ Γ → S22Proof Γ Δ
  | topR {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      .top ∈ Δ → S22Proof Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (BussForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      AllSigma2b Δ₁ →
      S22Proof Γ₁ Δ₁ → S22Proof Γ₂ Δ₂
  | eqRefl {ctx : Nat} {Γ Δ : List (BussForm ctx)} (t : PV1Term false ctx) :
      .eq t t ∈ Δ → S22Proof Γ Δ
  | eqSubst {ctx : Nat} {Γ Δ : List (BussForm ctx)}
      (t₁ t₂ : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
      IsSigma2b φ = true →
      S22Proof (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂) :: Δ)
  | negL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      IsSigma1bOrPi1b φ = true → S22Proof Γ (φ :: Δ) → S22Proof (.neg φ :: Γ) Δ
  | negR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      IsSigma1bOrPi1b φ = true → S22Proof (φ :: Γ) Δ → S22Proof Γ (.neg φ :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      S22Proof (φ :: ψ :: Γ) Δ → S22Proof (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      AllSigma2b Δ →
      S22Proof Γ (φ :: Δ) → S22Proof Γ (ψ :: Δ) → S22Proof Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma2b φ = true → IsSigma2b ψ = true →
      S22Proof (φ :: Γ) Δ → S22Proof (ψ :: Γ) Δ → S22Proof (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      S22Proof Γ (φ :: ψ :: Δ) → S22Proof Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma1bOrPi1b φ = true →
      S22Proof Γ (φ :: Δ) → S22Proof (ψ :: Γ) Δ → S22Proof (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma1bOrPi1b φ = true →
      S22Proof (φ :: Γ) (ψ :: Δ) → S22Proof Γ (.impl φ ψ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (BussForm ctx)} (A : BussForm ctx) :
      IsSigma2b A = true →
      S22Proof Γ (A :: Δ) → S22Proof (A :: Γ) Δ → S22Proof Γ Δ
  | exBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      S22Proof (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      S22Proof (.exB t φ :: Γ) Δ
  | exBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      AllSigma2b Δ →
      S22Proof Γ (.le u t :: Δ) → S22Proof Γ (φ.subst (substOne u) :: Δ) →
      S22Proof Γ (.exB t φ :: Δ)
  | allBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      IsPi1b φ = true → AllSigma2b Δ →
      S22Proof Γ (.le u t :: Δ) → S22Proof (φ.subst (substOne u) :: Γ) Δ →
      S22Proof (.allB t φ :: Γ) Δ
  | allBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      IsPi1b φ = true → AllSigma2b Δ →
      S22Proof (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      S22Proof Γ (.allB t φ :: Δ)
  | exSharpL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      S22Proof (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      S22Proof (.exSharp t φ :: Γ) Δ
  | exSharpR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      AllSigma2b Δ →
      S22Proof Γ (.le u (bitLenTerm t) :: Δ) → S22Proof Γ (φ.subst (substOne u) :: Δ) →
      S22Proof Γ (.exSharp t φ :: Δ)
  | allSharpL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      AllSigma2b Δ →
      S22Proof Γ (.le u (bitLenTerm t) :: Δ) → S22Proof (φ.subst (substOne u) :: Γ) Δ →
      S22Proof (.allSharp t φ :: Γ) Δ
  | allSharpR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      IsSigma2b φ = true → AllSigma2b Δ →
      S22Proof (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      S22Proof Γ (.allSharp t φ :: Δ)
  | pind {ctx : Nat} {Γ Δ : List (BussForm ctx)} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      IsSigma2b φ = true → AllSigma2b Δ →
      S22Proof Γ (φ.subst (substOne zeroTerm) :: Δ) →
      S22Proof (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      S22Proof Γ (φ.subst (substOne t) :: Δ)

/-- Every `S¹₂` derivation embeds directly into `T¹₂`. -/
theorem s12_to_t12 {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : S12Proof Γ Δ) :
    T12Proof Γ Δ := by
  induction π with
  | ax h1 h2 hs => exact .ax h1 h2 hs
  | basicAx hax hmem => exact .basicAx hax hmem
  | botL h => exact .botL h
  | topR h => exact .topR h
  | weaken h1 h2 hΔ _ ih => exact .weaken h1 h2 hΔ ih
  | eqRefl t h => exact .eqRefl t h
  | eqSubst t₁ t₂ φ hs => exact .eqSubst t₁ t₂ φ hs
  | negL h0 _ ih => exact .negL h0 ih
  | negR h0 _ ih => exact .negR h0 ih
  | conjL _ ih => exact .conjL ih
  | conjR hΔ _ _ ih1 ih2 => exact .conjR hΔ ih1 ih2
  | disjL h1 h2 _ _ ih1 ih2 => exact .disjL h1 h2 ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL h0 _ _ ih1 ih2 => exact .implL h0 ih1 ih2
  | implR h0 _ ih => exact .implR h0 ih
  | cut A hs _ _ ih1 ih2 => exact .cut A hs ih1 ih2
  | exBL _ ih => exact .exBL ih
  | exBR u hΔ _ _ ih1 ih2 => exact .exBR u hΔ ih1 ih2
  | exSharpL _ ih => exact .exSharpL ih
  | exSharpR u hΔ _ _ ih1 ih2 => exact .exSharpR u hΔ ih1 ih2
  | allSharpL u hΔ _ _ ih1 ih2 => exact .allSharpL u hΔ ih1 ih2
  | allSharpR hs hΔ _ ih => exact .allSharpR hs hΔ ih
  | pind φ t hs hΔ _ _ ih1 ih2 => exact .pind φ t hs hΔ ih1 ih2

/-- Every `S¹₂` derivation embeds directly into `S²₂`. -/
theorem s12_to_s22 {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : S12Proof Γ Δ) :
    S22Proof Γ Δ := by
  induction π with
  | ax h1 h2 hs => exact .ax h1 h2 (isSigma2b_of_isSigma1b hs)
  | basicAx hax hmem => exact .basicAx hax hmem
  | botL h => exact .botL h
  | topR h => exact .topR h
  | weaken h1 h2 hΔ _ ih => exact .weaken h1 h2 (allSigma2b_of_allSigma1b hΔ) ih
  | eqRefl t h => exact .eqRefl t h
  | eqSubst t₁ t₂ φ hs => exact .eqSubst t₁ t₂ φ (isSigma2b_of_isSigma1b hs)
  | negL h0 _ ih => exact .negL (isSigma1bOrPi1b_of_isSigma1b (isSigma1b_of_isSigma0b h0)) ih
  | negR h0 _ ih => exact .negR (isSigma1bOrPi1b_of_isSigma1b (isSigma1b_of_isSigma0b h0)) ih
  | conjL _ ih => exact .conjL ih
  | conjR hΔ _ _ ih1 ih2 => exact .conjR (allSigma2b_of_allSigma1b hΔ) ih1 ih2
  | disjL h1 h2 _ _ ih1 ih2 =>
      exact .disjL (isSigma2b_of_isSigma1b h1) (isSigma2b_of_isSigma1b h2) ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL h0 _ _ ih1 ih2 =>
      exact .implL (isSigma1bOrPi1b_of_isSigma1b (isSigma1b_of_isSigma0b h0)) ih1 ih2
  | implR h0 _ ih =>
      exact .implR (isSigma1bOrPi1b_of_isSigma1b (isSigma1b_of_isSigma0b h0)) ih
  | cut A hs _ _ ih1 ih2 => exact .cut A (isSigma2b_of_isSigma1b hs) ih1 ih2
  | exBL _ ih => exact .exBL ih
  | exBR u hΔ _ _ ih1 ih2 => exact .exBR u (allSigma2b_of_allSigma1b hΔ) ih1 ih2
  | exSharpL _ ih => exact .exSharpL ih
  | exSharpR u hΔ _ _ ih1 ih2 => exact .exSharpR u (allSigma2b_of_allSigma1b hΔ) ih1 ih2
  | allSharpL u hΔ _ _ ih1 ih2 => exact .allSharpL u (allSigma2b_of_allSigma1b hΔ) ih1 ih2
  | allSharpR hs hΔ _ ih =>
      exact .allSharpR (isSigma2b_of_isSigma1b hs) (allSigma2b_of_allSigma1b hΔ) ih
  | pind φ t hs hΔ _ _ ih1 ih2 =>
      exact .pind φ t (isSigma2b_of_isSigma1b hs) (allSigma2b_of_allSigma1b hΔ) ih1 ih2

/-! ### Standard-Model Soundness of `T¹₂` and `S²₂` -/

private theorem sat_substOne {ctx : Nat} (ρ : Fin ctx → Nat) (u : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) :
    Sat ρ (φ.subst (substOne u)) ↔ Sat (consEnv (evalTermPure ρ u) ρ) φ := by
  rw [sat_subst]
  have heq : (fun i => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [heq]

private theorem sat_substZeroInPlace {ctx : Nat} (x : Nat) (ρ : Fin ctx → Nat)
    (u : PV1Term false (ctx + 1)) (φ : BussForm (ctx + 1)) :
    Sat (consEnv x ρ) (φ.subst (substZeroInPlace u)) ↔
      Sat (consEnv (evalTermPure (consEnv x ρ) u) ρ) φ := by
  rw [sat_subst]
  have heq : (fun i => evalTermPure (consEnv x ρ) (substZeroInPlace u i)) =
      consEnv (evalTermPure (consEnv x ρ) u) ρ := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [heq]

private theorem allSat_map_rename_succ {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat)
    (Γ : List (BussForm ctx)) :
    AllSat (consEnv y ρ) (Γ.map (·.rename Fin.succ)) ↔ AllSat ρ Γ := by
  simp only [AllSat, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun h φ hmem => ?_, fun h φ hmem => ?_⟩
  · have := h φ hmem; rwa [sat_rename] at this
  · rw [sat_rename]; exact h φ hmem

private theorem anySat_map_rename_succ {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat)
    (Δ : List (BussForm ctx)) :
    AnySat (consEnv y ρ) (Δ.map (·.rename Fin.succ)) ↔ AnySat ρ Δ := by
  simp only [AnySat, List.mem_map]
  constructor
  · rintro ⟨ψ, ⟨φ, hmem, rfl⟩, hsat⟩
    rw [sat_rename] at hsat
    exact ⟨φ, hmem, hsat⟩
  · rintro ⟨φ, hmem, hsat⟩
    exact ⟨φ.rename Fin.succ, ⟨φ, hmem, rfl⟩, (sat_rename _ _ _).mpr hsat⟩

/-- Standard-model soundness of `S22Proof`: every provable sequent `S22Proof Γ Δ` satisfies
`AllSat ρ Γ → AnySat ρ Δ`. -/
theorem s22_sound {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : S22Proof Γ Δ) :
    ∀ ρ : Fin ctx → Nat, AllSat ρ Γ → AnySat ρ Δ := by
  induction π with
  | ax h1 h2 _ => intro ρ hΓ; exact ⟨_, h2, hΓ _ h1⟩
  | basicAx hax hmem =>
      intro ρ _
      exact ⟨_, hmem, (evalSigma0b_iff_sat ρ (bussBasicAx_isSigma0b hax)).mp
        (bussBasicAx_sound ρ hax)⟩
  | arithAx hax hmem =>
      intro ρ _
      exact ⟨_, hmem, (evalSigma0b_iff_sat ρ (arithBasicAx_isSigma0b hax)).mp
        (arithBasicAx_sound ρ hax)⟩
  | botL h => intro ρ hΓ; exact False.elim (hΓ _ h)
  | topR h => intro _ _; exact ⟨_, h, trivial⟩
  | weaken h1 h2 _ _ ih =>
      intro ρ hΓ
      obtain ⟨δ, hmem, hsat⟩ := ih ρ (fun γ hm => hΓ γ (h1 γ hm))
      exact ⟨δ, h2 δ hmem, hsat⟩
  | eqRefl _ h => intro _ _; exact ⟨_, h, rfl⟩
  | eqSubst t₁ t₂ φ _ =>
      intro ρ hΓ
      have heq : evalTermPure ρ t₁ = evalTermPure ρ t₂ := hΓ (.eq t₁ t₂) List.mem_cons_self
      have hsat1 : Sat ρ (φ.subst (substOne t₁)) :=
        hΓ (φ.subst (substOne t₁)) (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [sat_substOne] at hsat1
      refine ⟨_, List.mem_cons_self, (sat_substOne ρ t₂ φ).mpr ?_⟩
      rwa [← heq]
  | negL _ _ ih =>
      intro ρ hΓ
      have hneg : ¬ Sat ρ _ := hΓ _ List.mem_cons_self
      obtain ⟨δ, hmem, hsat⟩ := ih ρ (fun γ hm => hΓ γ (List.mem_cons_of_mem _ hm))
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact False.elim (hneg hsat)
      · exact ⟨δ, hrest, hsat⟩
  | @negR _ _ _ φ _ _ ih =>
      intro ρ hΓ
      by_cases hp : Sat ρ φ
      · obtain ⟨δ, hm, hs⟩ := ih ρ (fun γ hm => (List.mem_cons.mp hm).elim (fun h => h ▸ hp)
          (fun h => hΓ γ h))
        exact ⟨δ, List.mem_cons_of_mem _ hm, hs⟩
      · exact ⟨.neg φ, List.mem_cons_self, hp⟩
  | conjL _ ih =>
      intro ρ hΓ
      have h12 : Sat ρ _ ∧ Sat ρ _ := hΓ _ List.mem_cons_self
      exact ih ρ (fun γ hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact h12.1
        · rcases List.mem_cons.mp hm' with rfl | hm''
          · exact h12.2
          · exact hΓ γ (List.mem_cons_of_mem _ hm''))
  | conjR _ _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ1, hm1, hs1⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hm1 with rfl | hr1
      · obtain ⟨δ2, hm2, hs2⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hm2 with rfl | hr2
        · exact ⟨_, List.mem_cons_self, hs1, hs2⟩
        · exact ⟨δ2, List.mem_cons_of_mem _ hr2, hs2⟩
      · exact ⟨δ1, List.mem_cons_of_mem _ hr1, hs1⟩
  | disjL _ _ _ _ ih1 ih2 =>
      intro ρ hΓ
      have h12 : Sat ρ _ ∨ Sat ρ _ := hΓ _ List.mem_cons_self
      rcases h12 with h1 | h2
      · exact ih1 ρ (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ h1)
          (fun h => hΓ γ (List.mem_cons_of_mem _ h)))
      · exact ih2 ρ (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ h2)
          (fun h => hΓ γ (List.mem_cons_of_mem _ h)))
  | disjR _ ih =>
      intro ρ hΓ
      obtain ⟨δ, hm, hs⟩ := ih ρ hΓ
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨_, List.mem_cons_self, Or.inl hs⟩
      · rcases List.mem_cons.mp hm' with rfl | hm''
        · exact ⟨_, List.mem_cons_self, Or.inr hs⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hm'', hs⟩
  | implL _ _ _ ih1 ih2 =>
      intro ρ hΓ
      have himp : Sat ρ _ → Sat ρ _ := hΓ _ List.mem_cons_self
      obtain ⟨δ1, hm1, hs1⟩ := ih1 ρ (fun γ hm => hΓ γ (List.mem_cons_of_mem _ hm))
      rcases List.mem_cons.mp hm1 with rfl | hr1
      · exact ih2 ρ (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ himp hs1)
          (fun h => hΓ γ (List.mem_cons_of_mem _ h)))
      · exact ⟨δ1, hr1, hs1⟩
  | @implR _ _ _ φ ψ _ _ ih =>
      intro ρ hΓ
      by_cases hp : Sat ρ φ
      · obtain ⟨δ, hm, hs⟩ := ih ρ (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ hp)
          (fun h => hΓ γ h))
        rcases List.mem_cons.mp hm with rfl | hr
        · exact ⟨_, List.mem_cons_self, fun _ => hs⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hr, hs⟩
      · exact ⟨.impl φ ψ, List.mem_cons_self, fun h => False.elim (hp h)⟩
  | cut A _ _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ1, hm1, hs1⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hm1 with rfl | hr1
      · exact ih2 ρ (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ hs1) (fun h => hΓ γ h))
      · exact ⟨δ1, hr1, hs1⟩
  | @exBL ctx Γ Δ t φ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hy, hsy⟩ := hΓ (.exB t φ) List.mem_cons_self
      have hΓ' : AllSat (consEnv y ρ)
          (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ)) := by
        intro γ hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · change y ≤ evalTermPure (consEnv y ρ) (t.rename Fin.succ)
          simpa [evalTermPure, evalTerm_rename] using hy
        · rcases List.mem_cons.mp hm' with rfl | hm''
          · exact hsy
          · exact (allSat_map_rename_succ y ρ Γ).mpr
              (fun g hg => hΓ g (List.mem_cons_of_mem _ hg)) γ hm''
      obtain ⟨δ, hm, hs⟩ := ih (consEnv y ρ) hΓ'
      exact (anySat_map_rename_succ y ρ Δ).mp ⟨δ, hm, hs⟩
  | exBR u _ _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ1, hm1, hs1⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hm1 with rfl | hr1
      · obtain ⟨δ2, hm2, hs2⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hm2 with rfl | hr2
        · exact ⟨_, List.mem_cons_self, evalTermPure ρ u, hs1, (sat_substOne ρ u _).mp hs2⟩
        · exact ⟨δ2, List.mem_cons_of_mem _ hr2, hs2⟩
      · exact ⟨δ1, List.mem_cons_of_mem _ hr1, hs1⟩
  | @allBL ctx Γ Δ t φ u _ _ _ _ ih1 ih2 =>
      intro ρ hΓ
      have hall : ∀ y ≤ evalTermPure ρ t, Sat (consEnv y ρ) φ := hΓ (.allB t φ) List.mem_cons_self
      obtain ⟨δ1, hm1, hs1⟩ := ih1 ρ (fun γ hm => hΓ γ (List.mem_cons_of_mem _ hm))
      rcases List.mem_cons.mp hm1 with rfl | hr1
      · exact ih2 ρ (fun γ hm => (List.mem_cons.mp hm).elim
          (fun h => h ▸ (sat_substOne ρ u φ).mpr (hall _ hs1))
          (fun h => hΓ γ (List.mem_cons_of_mem _ h)))
      · exact ⟨δ1, hr1, hs1⟩
  | @allBR ctx Γ Δ t φ _ _ _ ih =>
      intro ρ hΓ
      by_cases hbad : ∃ y ≤ evalTermPure ρ t, ¬ Sat (consEnv y ρ) φ
      · obtain ⟨y, hy, hny⟩ := hbad
        have hΓ' : AllSat (consEnv y ρ) (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ)) := by
          intro γ hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · change y ≤ evalTermPure (consEnv y ρ) (t.rename Fin.succ)
            simpa [evalTermPure, evalTerm_rename] using hy
          · exact (allSat_map_rename_succ y ρ Γ).mpr hΓ γ hm'
        obtain ⟨δ, hm, hs⟩ := ih (consEnv y ρ) hΓ'
        rcases List.mem_cons.mp hm with rfl | hr
        · exact False.elim (hny hs)
        · obtain ⟨δ0, hm0, hs0⟩ := (anySat_map_rename_succ y ρ Δ).mp ⟨δ, hr, hs⟩
          exact ⟨δ0, List.mem_cons_of_mem _ hm0, hs0⟩
      · refine ⟨_, List.mem_cons_self, fun y hy => ?_⟩
        by_cases hs : Sat (consEnv y ρ) φ
        · exact hs
        · exact False.elim (hbad ⟨y, hy, hs⟩)
  | @exSharpL ctx Γ Δ t φ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hy, hsy⟩ := hΓ (.exSharp t φ) List.mem_cons_self
      have hΓ' : AllSat (consEnv y ρ)
          (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ)) := by
        intro γ hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · change evalTermPure (consEnv y ρ) (.var 0) ≤
            evalTermPure (consEnv y ρ) (bitLenTerm (t.rename Fin.succ))
          rw [evalTermPure_bitLenTerm]
          dsimp only [evalTermPure]
          rw [evalTerm_rename]
          exact hy
        · rcases List.mem_cons.mp hm' with rfl | hm''
          · exact hsy
          · exact (allSat_map_rename_succ y ρ Γ).mpr
              (fun g hg => hΓ g (List.mem_cons_of_mem _ hg)) γ hm''
      obtain ⟨δ, hm, hs⟩ := ih (consEnv y ρ) hΓ'
      exact (anySat_map_rename_succ y ρ Δ).mp ⟨δ, hm, hs⟩
  | exSharpR u _ _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ1, hm1, hs1⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hm1 with rfl | hr1
      · obtain ⟨δ2, hm2, hs2⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hm2 with rfl | hr2
        · refine ⟨_, List.mem_cons_self, evalTermPure ρ u, ?_, (sat_substOne ρ u _).mp hs2⟩
          simpa only [Sat, evalTermPure_bitLenTerm] using hs1
        · exact ⟨δ2, List.mem_cons_of_mem _ hr2, hs2⟩
      · exact ⟨δ1, List.mem_cons_of_mem _ hr1, hs1⟩
  | @allSharpL ctx Γ Δ t φ u _ _ _ ih1 ih2 =>
      intro ρ hΓ
      have hall : ∀ y ≤ bitLen (evalTermPure ρ t), Sat (consEnv y ρ) φ :=
        hΓ (.allSharp t φ) List.mem_cons_self
      obtain ⟨δ1, hm1, hs1⟩ := ih1 ρ (fun γ hm => hΓ γ (List.mem_cons_of_mem _ hm))
      rcases List.mem_cons.mp hm1 with rfl | hr1
      · have hs1' : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) := by
          simpa only [Sat, evalTermPure_bitLenTerm] using hs1
        exact ih2 ρ (fun γ hm => (List.mem_cons.mp hm).elim
          (fun h => h ▸ (sat_substOne ρ u φ).mpr (hall _ hs1'))
          (fun h => hΓ γ (List.mem_cons_of_mem _ h)))
      · exact ⟨δ1, hr1, hs1⟩
  | @allSharpR ctx Γ Δ t φ _ _ _ ih =>
      intro ρ hΓ
      by_cases hbad : ∃ y ≤ bitLen (evalTermPure ρ t), ¬ Sat (consEnv y ρ) φ
      · obtain ⟨y, hy, hny⟩ := hbad
        have hΓ' : AllSat (consEnv y ρ)
            (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ)) := by
          intro γ hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · change evalTermPure (consEnv y ρ) (.var 0) ≤
              evalTermPure (consEnv y ρ) (bitLenTerm (t.rename Fin.succ))
            rw [evalTermPure_bitLenTerm]
            dsimp only [evalTermPure]
            rw [evalTerm_rename]
            exact hy
          · exact (allSat_map_rename_succ y ρ Γ).mpr hΓ γ hm'
        obtain ⟨δ, hm, hs⟩ := ih (consEnv y ρ) hΓ'
        rcases List.mem_cons.mp hm with rfl | hr
        · exact False.elim (hny hs)
        · obtain ⟨δ0, hm0, hs0⟩ := (anySat_map_rename_succ y ρ Δ).mp ⟨δ, hr, hs⟩
          exact ⟨δ0, List.mem_cons_of_mem _ hm0, hs0⟩
      · refine ⟨_, List.mem_cons_self, fun y hy => ?_⟩
        by_cases hs : Sat (consEnv y ρ) φ
        · exact hs
        · exact False.elim (hbad ⟨y, hy, hs⟩)
  | @pind ctx Γ Δ φ t _ _ _ _ ihBase ihStep =>
      intro ρ hΓ
      by_cases hΔsat : AnySat ρ Δ
      · obtain ⟨δ, hm, hs⟩ := hΔsat; exact ⟨δ, List.mem_cons_of_mem _ hm, hs⟩
      · have hgen : ∀ x : Nat, Sat (consEnv x ρ) φ := by
          intro x
          induction x using Nat.strongRecOn with
          | ind x ih =>
              cases x with
              | zero =>
                  obtain ⟨δ, hm, hs⟩ := ihBase ρ hΓ
                  rcases List.mem_cons.mp hm with rfl | hr
                  · exact (sat_substOne ρ zeroTerm φ).mp hs
                  · exact False.elim (hΔsat ⟨δ, hr, hs⟩)
              | succ m =>
                  have hprev : Sat (consEnv ((m + 1) / 2) ρ) φ := ih ((m + 1) / 2) (by omega)
                  have hΓ' : AllSat (consEnv (m + 1) ρ)
                      (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)) := by
                    intro γ hm
                    rcases List.mem_cons.mp hm with rfl | hm'
                    · exact (sat_substZeroInPlace (m + 1) ρ (halfTerm (.var 0)) φ).mpr hprev
                    · exact (allSat_map_rename_succ (m + 1) ρ Γ).mpr hΓ γ hm'
                  obtain ⟨δ, hm, hs⟩ := ihStep (consEnv (m + 1) ρ) hΓ'
                  rcases List.mem_cons.mp hm with rfl | hr
                  · exact hs
                  · exact False.elim (hΔsat ((anySat_map_rename_succ (m + 1) ρ Δ).mp ⟨δ, hr, hs⟩))
        exact ⟨_, List.mem_cons_self, (sat_substOne ρ t φ).mpr (hgen (evalTermPure ρ t))⟩

/-! ### Syntactic Substitution Algebra & Buss's Binary-Search Embedding (`T¹₂ ⊆ S²₂`) -/

private theorem pv1Term_rename_id {b : Bool} {ctx : Nat} :
    ∀ t : PV1Term b ctx, t.rename id = t
  | .var _ => rfl
  | .app f args => congrArg (PV1Term.app f) (funext fun j => pv1Term_rename_id (args j))

private theorem pv1Term_rename_rename {b : Bool} {c₁ c₂ c₃ : Nat}
    (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) :
    ∀ t : PV1Term b c₁, (t.rename r₁).rename r₂ = t.rename (r₂ ∘ r₁)
  | .var _ => rfl
  | .app f args =>
      congrArg (PV1Term.app f) (funext fun j => pv1Term_rename_rename r₁ r₂ (args j))

private theorem pv1Term_subst_rename {b : Bool} {c₁ c₂ c₃ : Nat}
    (r : Fin c₁ → Fin c₂) (σ : Fin c₂ → PV1Term b c₃) :
    ∀ t : PV1Term b c₁, (t.rename r).subst σ = t.subst (σ ∘ r)
  | .var _ => rfl
  | .app f args =>
      congrArg (PV1Term.app f) (funext fun j => pv1Term_subst_rename r σ (args j))

private theorem pv1Term_rename_subst {b : Bool} {c₁ c₂ c₃ : Nat}
    (σ : Fin c₁ → PV1Term b c₂) (r : Fin c₂ → Fin c₃) :
    ∀ t : PV1Term b c₁, (t.subst σ).rename r = t.subst (fun i => (σ i).rename r)
  | .var _ => rfl
  | .app f args =>
      congrArg (PV1Term.app f) (funext fun j => pv1Term_rename_subst σ r (args j))

private theorem pv1Term_subst_subst {b : Bool} {c₁ c₂ c₃ : Nat}
    (σ₁ : Fin c₁ → PV1Term b c₂) (σ₂ : Fin c₂ → PV1Term b c₃) :
    ∀ t : PV1Term b c₁, (t.subst σ₁).subst σ₂ = t.subst (fun i => (σ₁ i).subst σ₂)
  | .var _ => rfl
  | .app f args =>
      congrArg (PV1Term.app f) (funext fun j => pv1Term_subst_subst σ₁ σ₂ (args j))

private theorem pv1Term_subst_id {b : Bool} {ctx : Nat} :
    ∀ t : PV1Term b ctx, t.subst PV1Term.var = t
  | .var _ => rfl
  | .app f args => congrArg (PV1Term.app f) (funext fun j => pv1Term_subst_id (args j))

private theorem pv1Term_substOne_rename {b : Bool} {ctx : Nat} (u a : PV1Term b ctx) :
    (u.rename Fin.succ).subst (substOne a) = u := by
  rw [pv1Term_subst_rename]
  have h : (substOne a ∘ Fin.succ) = PV1Term.var := funext fun _ => rfl
  rw [h, pv1Term_subst_id]

private theorem liftRen_comp {c₁ c₂ c₃ : Nat} (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) :
    liftRen r₂ ∘ liftRen r₁ = liftRen (r₂ ∘ r₁) := by
  funext i; cases i using Fin.cases <;> rfl

private theorem liftSubst_liftRen {b : Bool} {c₁ c₂ c₃ : Nat} (r : Fin c₁ → Fin c₂)
    (σ : Fin c₂ → PV1Term b c₃) :
    liftSubst σ ∘ liftRen r = liftSubst (σ ∘ r) := by
  funext i; cases i using Fin.cases <;> rfl

private theorem liftSubst_rename {b : Bool} {c₁ c₂ c₃ : Nat} (σ : Fin c₁ → PV1Term b c₂)
    (r : Fin c₂ → Fin c₃) :
    (fun i => (liftSubst σ i).rename (liftRen r)) = liftSubst (fun i => (σ i).rename r) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      dsimp only [liftSubst, Fin.cases_succ]
      rw [pv1Term_rename_rename, pv1Term_rename_rename]; rfl

private theorem liftSubst_subst {b : Bool} {c₁ c₂ c₃ : Nat}
    (σ₁ : Fin c₁ → PV1Term b c₂) (σ₂ : Fin c₂ → PV1Term b c₃) :
    (fun i => (liftSubst σ₁ i).subst (liftSubst σ₂)) =
      liftSubst (fun i => (σ₁ i).subst σ₂) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      dsimp only [liftSubst, Fin.cases_succ]
      rw [pv1Term_subst_rename, pv1Term_rename_subst]; rfl

private theorem bussForm_rename_rename {c₁ c₂ c₃ : Nat}
    (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) :
    ∀ φ : BussForm c₁, (φ.rename r₁).rename r₂ = φ.rename (r₂ ∘ r₁)
  | .bot | .top => rfl
  | .eq t₁ t₂ => congrArg₂ BussForm.eq (pv1Term_rename_rename r₁ r₂ t₁)
      (pv1Term_rename_rename r₁ r₂ t₂)
  | .le t₁ t₂ => congrArg₂ BussForm.le (pv1Term_rename_rename r₁ r₂ t₁)
      (pv1Term_rename_rename r₁ r₂ t₂)
  | .neg φ => congrArg BussForm.neg (bussForm_rename_rename r₁ r₂ φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (bussForm_rename_rename r₁ r₂ φ)
      (bussForm_rename_rename r₁ r₂ ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (bussForm_rename_rename r₁ r₂ φ)
      (bussForm_rename_rename r₁ r₂ ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (bussForm_rename_rename r₁ r₂ φ)
      (bussForm_rename_rename r₁ r₂ ψ)
  | .exB t φ => congrArg₂ BussForm.exB (pv1Term_rename_rename r₁ r₂ t)
      (by rw [bussForm_rename_rename, liftRen_comp])
  | .allB t φ => congrArg₂ BussForm.allB (pv1Term_rename_rename r₁ r₂ t)
      (by rw [bussForm_rename_rename, liftRen_comp])
  | .exSharp t φ => congrArg₂ BussForm.exSharp (pv1Term_rename_rename r₁ r₂ t)
      (by rw [bussForm_rename_rename, liftRen_comp])
  | .allSharp t φ => congrArg₂ BussForm.allSharp (pv1Term_rename_rename r₁ r₂ t)
      (by rw [bussForm_rename_rename, liftRen_comp])

private theorem bussForm_subst_rename {c₁ c₂ c₃ : Nat}
    (r : Fin c₁ → Fin c₂) (σ : Fin c₂ → PV1Term false c₃) :
    ∀ φ : BussForm c₁, (φ.rename r).subst σ = φ.subst (σ ∘ r)
  | .bot | .top => rfl
  | .eq t₁ t₂ => congrArg₂ BussForm.eq (pv1Term_subst_rename r σ t₁)
      (pv1Term_subst_rename r σ t₂)
  | .le t₁ t₂ => congrArg₂ BussForm.le (pv1Term_subst_rename r σ t₁)
      (pv1Term_subst_rename r σ t₂)
  | .neg φ => congrArg BussForm.neg (bussForm_subst_rename r σ φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (bussForm_subst_rename r σ φ)
      (bussForm_subst_rename r σ ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (bussForm_subst_rename r σ φ)
      (bussForm_subst_rename r σ ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (bussForm_subst_rename r σ φ)
      (bussForm_subst_rename r σ ψ)
  | .exB t φ => congrArg₂ BussForm.exB (pv1Term_subst_rename r σ t)
      (by rw [bussForm_subst_rename, liftSubst_liftRen])
  | .allB t φ => congrArg₂ BussForm.allB (pv1Term_subst_rename r σ t)
      (by rw [bussForm_subst_rename, liftSubst_liftRen])
  | .exSharp t φ => congrArg₂ BussForm.exSharp (pv1Term_subst_rename r σ t)
      (by rw [bussForm_subst_rename, liftSubst_liftRen])
  | .allSharp t φ => congrArg₂ BussForm.allSharp (pv1Term_subst_rename r σ t)
      (by rw [bussForm_subst_rename, liftSubst_liftRen])

private theorem bussForm_rename_subst {c₁ c₂ c₃ : Nat}
    (σ : Fin c₁ → PV1Term false c₂) (r : Fin c₂ → Fin c₃) :
    ∀ φ : BussForm c₁, (φ.subst σ).rename r = φ.subst (fun i => (σ i).rename r)
  | .bot | .top => rfl
  | .eq t₁ t₂ => congrArg₂ BussForm.eq (pv1Term_rename_subst σ r t₁)
      (pv1Term_rename_subst σ r t₂)
  | .le t₁ t₂ => congrArg₂ BussForm.le (pv1Term_rename_subst σ r t₁)
      (pv1Term_rename_subst σ r t₂)
  | .neg φ => congrArg BussForm.neg (bussForm_rename_subst σ r φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (bussForm_rename_subst σ r φ)
      (bussForm_rename_subst σ r ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (bussForm_rename_subst σ r φ)
      (bussForm_rename_subst σ r ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (bussForm_rename_subst σ r φ)
      (bussForm_rename_subst σ r ψ)
  | .exB t φ => congrArg₂ BussForm.exB (pv1Term_rename_subst σ r t)
      (by rw [bussForm_rename_subst, liftSubst_rename])
  | .allB t φ => congrArg₂ BussForm.allB (pv1Term_rename_subst σ r t)
      (by rw [bussForm_rename_subst, liftSubst_rename])
  | .exSharp t φ => congrArg₂ BussForm.exSharp (pv1Term_rename_subst σ r t)
      (by rw [bussForm_rename_subst, liftSubst_rename])
  | .allSharp t φ => congrArg₂ BussForm.allSharp (pv1Term_rename_subst σ r t)
      (by rw [bussForm_rename_subst, liftSubst_rename])

private theorem bussForm_subst_subst {c₁ c₂ c₃ : Nat}
    (σ₁ : Fin c₁ → PV1Term false c₂) (σ₂ : Fin c₂ → PV1Term false c₃) :
    ∀ φ : BussForm c₁, (φ.subst σ₁).subst σ₂ = φ.subst (fun i => (σ₁ i).subst σ₂)
  | .bot | .top => rfl
  | .eq t₁ t₂ => congrArg₂ BussForm.eq (pv1Term_subst_subst σ₁ σ₂ t₁)
      (pv1Term_subst_subst σ₁ σ₂ t₂)
  | .le t₁ t₂ => congrArg₂ BussForm.le (pv1Term_subst_subst σ₁ σ₂ t₁)
      (pv1Term_subst_subst σ₁ σ₂ t₂)
  | .neg φ => congrArg BussForm.neg (bussForm_subst_subst σ₁ σ₂ φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (bussForm_subst_subst σ₁ σ₂ φ)
      (bussForm_subst_subst σ₁ σ₂ ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (bussForm_subst_subst σ₁ σ₂ φ)
      (bussForm_subst_subst σ₁ σ₂ ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (bussForm_subst_subst σ₁ σ₂ φ)
      (bussForm_subst_subst σ₁ σ₂ ψ)
  | .exB t φ => congrArg₂ BussForm.exB (pv1Term_subst_subst σ₁ σ₂ t)
      (by rw [bussForm_subst_subst, liftSubst_subst])
  | .allB t φ => congrArg₂ BussForm.allB (pv1Term_subst_subst σ₁ σ₂ t)
      (by rw [bussForm_subst_subst, liftSubst_subst])
  | .exSharp t φ => congrArg₂ BussForm.exSharp (pv1Term_subst_subst σ₁ σ₂ t)
      (by rw [bussForm_subst_subst, liftSubst_subst])
  | .allSharp t φ => congrArg₂ BussForm.allSharp (pv1Term_subst_subst σ₁ σ₂ t)
      (by rw [bussForm_subst_subst, liftSubst_subst])

private theorem bussForm_subst_id {ctx : Nat} : ∀ φ : BussForm ctx, φ.subst PV1Term.var = φ
  | .bot | .top => rfl
  | .eq t₁ t₂ => congrArg₂ BussForm.eq (pv1Term_subst_id t₁) (pv1Term_subst_id t₂)
  | .le t₁ t₂ => congrArg₂ BussForm.le (pv1Term_subst_id t₁) (pv1Term_subst_id t₂)
  | .neg φ => congrArg BussForm.neg (bussForm_subst_id φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (bussForm_subst_id φ) (bussForm_subst_id ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (bussForm_subst_id φ) (bussForm_subst_id ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (bussForm_subst_id φ) (bussForm_subst_id ψ)
  | .exB t φ => congrArg₂ BussForm.exB (pv1Term_subst_id t) (by
      have heq : liftSubst (PV1Term.var (b := false) (ctx := ctx)) = PV1Term.var := by
        funext i; cases i using Fin.cases <;> rfl
      rw [heq, bussForm_subst_id])
  | .allB t φ => congrArg₂ BussForm.allB (pv1Term_subst_id t) (by
      have heq : liftSubst (PV1Term.var (b := false) (ctx := ctx)) = PV1Term.var := by
        funext i; cases i using Fin.cases <;> rfl
      rw [heq, bussForm_subst_id])
  | .exSharp t φ => congrArg₂ BussForm.exSharp (pv1Term_subst_id t) (by
      have heq : liftSubst (PV1Term.var (b := false) (ctx := ctx)) = PV1Term.var := by
        funext i; cases i using Fin.cases <;> rfl
      rw [heq, bussForm_subst_id])
  | .allSharp t φ => congrArg₂ BussForm.allSharp (pv1Term_subst_id t) (by
      have heq : liftSubst (PV1Term.var (b := false) (ctx := ctx)) = PV1Term.var := by
        funext i; cases i using Fin.cases <;> rfl
      rw [heq, bussForm_subst_id])

private theorem vec2_rename {b : Bool} {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (x y : PV1Term b c₁) : (fun j => (vec2 x y j).rename r) = vec2 (x.rename r) (y.rename r) := by
  funext j; cases j using Fin.cases with
  | zero => rfl
  | succ i => rw [Subsingleton.elim i 0]; rfl

private theorem vec2_subst {b : Bool} {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term b c₂)
    (x y : PV1Term b c₁) : (fun j => (vec2 x y j).subst σ) = vec2 (x.subst σ) (y.subst σ) := by
  funext j; cases j using Fin.cases with
  | zero => rfl
  | succ i => rw [Subsingleton.elim i 0]; rfl

private theorem vec3_rename {b : Bool} {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (x y z : PV1Term b c₁) :
    (fun j => (vec3 x y z j).rename r) = vec3 (x.rename r) (y.rename r) (z.rename r) := by
  funext j; cases j using Fin.cases with
  | zero => rfl
  | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ k => rw [Subsingleton.elim k 0]; rfl

private theorem vec3_subst {b : Bool} {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term b c₂)
    (x y z : PV1Term b c₁) :
    (fun j => (vec3 x y z j).subst σ) = vec3 (x.subst σ) (y.subst σ) (z.subst σ) := by
  funext j; cases j using Fin.cases with
  | zero => rfl
  | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ k => rw [Subsingleton.elim k 0]; rfl

private theorem zeroTerm_rename {b : Bool} {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    (zeroTerm : PV1Term b c₁).rename r = zeroTerm :=
  congrArg (PV1Term.app (.zero 0)) (funext fun i => i.elim0)

private theorem zeroTerm_subst {b : Bool} {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term b c₂) :
    (zeroTerm : PV1Term b c₁).subst σ = zeroTerm :=
  congrArg (PV1Term.app (.zero 0)) (funext fun i => i.elim0)

private theorem addTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (x y : PV1Term false c₁) :
    (addTerm x y).rename r = addTerm (x.rename r) (y.rename r) :=
  congrArg (PV1Term.app addFunc) (vec2_rename r x y)

private theorem addTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (x y : PV1Term false c₁) :
    (addTerm x y).subst σ = addTerm (x.subst σ) (y.subst σ) :=
  congrArg (PV1Term.app addFunc) (vec2_subst σ x y)

private theorem halvePowTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (x y : PV1Term false c₁) :
    (halvePowTerm x y).rename r = halvePowTerm (x.rename r) (y.rename r) :=
  congrArg (PV1Term.app halvePowFunc) (vec2_rename r x y)

private theorem halvePowTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (x y : PV1Term false c₁) :
    (halvePowTerm x y).subst σ = halvePowTerm (x.subst σ) (y.subst σ) :=
  congrArg (PV1Term.app halvePowFunc) (vec2_subst σ x y)

private theorem minTerm_rename {b : Bool} {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (x y : PV1Term b c₁) :
    (minTerm x y).rename r = minTerm (x.rename r) (y.rename r) := by
  simp only [minTerm, condTerm, PV1Term.rename, vec3_rename, vec2_rename]

private theorem minTerm_subst {b : Bool} {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term b c₂)
    (x y : PV1Term b c₁) :
    (minTerm x y).subst σ = minTerm (x.subst σ) (y.subst σ) := by
  simp only [minTerm, condTerm, PV1Term.subst, vec3_subst, vec2_subst]

private theorem s22_eqCongr {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma2b Δ)
    (a b : PV1Term false ctx) (g : PV1Term false (ctx + 1))
    (heq : S22Proof Γ (.eq a b :: Δ)) :
    S22Proof Γ (.eq (g.subst (substOne a)) (g.subst (substOne b)) :: Δ) := by
  let Δ' := .eq (g.subst (substOne a)) (g.subst (substOne b)) :: Δ
  have hΔ' : AllSigma2b Δ' := fun φ hm =>
    (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ φ)
  let ga := g.subst (substOne a)
  let ψ : BussForm (ctx + 1) := .eq (ga.rename Fin.succ) g
  have hψa : ψ.subst (substOne a) = .eq ga ga := by
    simp only [ψ, BussForm.subst, pv1Term_substOne_rename]; rfl
  have hψb : ψ.subst (substOne b) = .eq ga (g.subst (substOne b)) := by
    simp only [ψ, BussForm.subst, pv1Term_substOne_rename]
  have h1 : S22Proof (.eq a b :: Γ) Δ' := by
    apply S22Proof.cut (.eq ga ga) rfl
    · exact S22Proof.eqRefl ga List.mem_cons_self
    · have hsub := S22Proof.eqSubst (Γ := Γ) (Δ := Δ) a b ψ rfl
      rw [hψa, hψb] at hsub
      exact S22Proof.weaken
        (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2))
        (fun δ hm => hm)
        (fun φ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ φ))
        hsub
  exact S22Proof.cut (.eq a b) rfl
    (S22Proof.weaken (fun _ h => h)
      (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      (fun φ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ φ)) heq)
    h1

private theorem s22_addCongrL {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma2b Δ)
    (a b c : PV1Term false ctx) (h : S22Proof Γ (.eq a b :: Δ)) :
    S22Proof Γ (.eq (addTerm a c) (addTerm b c) :: Δ) := by
  have h1 := s22_eqCongr hΔ a b (addTerm (.var 0) (c.rename Fin.succ)) h
  rw [addTerm_subst, pv1Term_substOne_rename, addTerm_subst, pv1Term_substOne_rename] at h1
  exact h1

private theorem s22_addCongrR {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma2b Δ)
    (c a b : PV1Term false ctx) (h : S22Proof Γ (.eq a b :: Δ)) :
    S22Proof Γ (.eq (addTerm c a) (addTerm c b) :: Δ) := by
  have h1 := s22_eqCongr hΔ a b (addTerm (c.rename Fin.succ) (.var 0)) h
  rw [addTerm_subst, pv1Term_substOne_rename, addTerm_subst, pv1Term_substOne_rename] at h1
  exact h1

private theorem s22_minCongrR {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma2b Δ)
    (t a b : PV1Term false ctx) (h : S22Proof Γ (.eq a b :: Δ)) :
    S22Proof Γ (.eq (minTerm t a) (minTerm t b) :: Δ) := by
  have h1 := s22_eqCongr hΔ a b (minTerm (t.rename Fin.succ) (.var 0)) h
  rw [minTerm_subst, pv1Term_substOne_rename, minTerm_subst, pv1Term_substOne_rename] at h1
  exact h1

private theorem s22_halvePowCongrR {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma2b Δ)
    (t a b : PV1Term false ctx) (h : S22Proof Γ (.eq a b :: Δ)) :
    S22Proof Γ (.eq (halvePowTerm t a) (halvePowTerm t b) :: Δ) := by
  have h1 := s22_eqCongr hΔ a b (halvePowTerm (t.rename Fin.succ) (.var 0)) h
  rw [halvePowTerm_subst, pv1Term_substOne_rename, halvePowTerm_subst,
    pv1Term_substOne_rename] at h1
  exact h1

private theorem s22_eqSymm {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma2b Δ)
    (a b : PV1Term false ctx) (heq : S22Proof Γ (.eq a b :: Δ)) :
    S22Proof Γ (.eq b a :: Δ) := by
  let ψ : BussForm (ctx + 1) := .eq (.var 0) (a.rename Fin.succ)
  have hψa : ψ.subst (substOne a) = .eq a a := by
    simp only [ψ, BussForm.subst, pv1Term_substOne_rename]; rfl
  have hψb : ψ.subst (substOne b) = .eq b a := by
    simp only [ψ, BussForm.subst, pv1Term_substOne_rename]; rfl
  have hΔ' : AllSigma2b (.eq b a :: Δ) := fun φ hm =>
    (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ φ)
  apply S22Proof.cut (.eq a b) rfl
  · exact S22Proof.weaken (fun _ h => h)
      (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      (fun φ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ φ)) heq
  · apply S22Proof.cut (.eq a a) rfl (.eqRefl a List.mem_cons_self)
    have hsub := S22Proof.eqSubst (Γ := Γ) (Δ := Δ) a b ψ rfl
    rw [hψa, hψb] at hsub
    exact S22Proof.weaken
      (fun γ hm => by
        rcases List.mem_cons.mp hm with rfl | hm1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hm1 with rfl | hm2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2))
      (fun δ hm => hm) hΔ' hsub

private theorem s22_eqTrans {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma2b Δ)
    (a b c : PV1Term false ctx)
    (hab : S22Proof Γ (.eq a b :: Δ)) (hbc : S22Proof Γ (.eq b c :: Δ)) :
    S22Proof Γ (.eq a c :: Δ) := by
  let ψ : BussForm (ctx + 1) := .eq (a.rename Fin.succ) (.var 0)
  have hψb : ψ.subst (substOne b) = .eq a b := by
    simp only [ψ, BussForm.subst, pv1Term_substOne_rename]; rfl
  have hψc : ψ.subst (substOne c) = .eq a c := by
    simp only [ψ, BussForm.subst, pv1Term_substOne_rename]; rfl
  have hΔ' : AllSigma2b (.eq a c :: Δ) := fun φ hm =>
    (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ φ)
  apply S22Proof.cut (.eq b c) rfl
  · exact S22Proof.weaken (fun _ h => h)
      (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      (fun φ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ φ)) hbc
  · apply S22Proof.cut (.eq a b) rfl
    · exact S22Proof.weaken (fun _ h => List.mem_cons_of_mem _ h)
        (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        (fun φ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ φ)) hab
    · have hsub := S22Proof.eqSubst (Γ := Γ) (Δ := Δ) b c ψ rfl
      rw [hψb, hψc] at hsub
      exact S22Proof.weaken
        (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2))
        (fun δ hm => hm) hΔ' hsub

private theorem s22_leTrans {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma2b Δ)
    (a b c : PV1Term false ctx)
    (hab : S22Proof Γ (.le a b :: Δ)) (hbc : S22Proof Γ (.le b c :: Δ)) :
    S22Proof Γ (.le a c :: Δ) := by
  have hΔ' : AllSigma2b (.le a c :: Δ) := fun φ hm =>
    (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ φ)
  have hax := S22Proof.basicAx (Γ := Γ) (Δ := .impl (.conj (.le a b) (.le b c)) (.le a c) :: Δ)
    (.leTrans a b c) List.mem_cons_self
  apply S22Proof.cut (.impl (.conj (.le a b) (.le b c)) (.le a c)) rfl
  · exact S22Proof.weaken (fun _ h => h)
      (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      (fun φ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ φ)) hax
  · exact S22Proof.implL (isSigma1bOrPi1b_of_isSigma1b rfl)
      (S22Proof.conjR hΔ'
        (S22Proof.weaken (fun _ h => h)
          (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
            (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
          (fun φ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ φ)) hab)
        (S22Proof.weaken (fun _ h => h)
          (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
            (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
          (fun φ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ φ)) hbc))
      (S22Proof.ax List.mem_cons_self List.mem_cons_self rfl)

private theorem s22_leAntisym {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma2b Δ)
    (a b : PV1Term false ctx)
    (hab : S22Proof Γ (.le a b :: Δ)) (hba : S22Proof Γ (.le b a :: Δ)) :
    S22Proof Γ (.eq a b :: Δ) := by
  have hΔ' : AllSigma2b (.eq a b :: Δ) := fun φ hm =>
    (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ φ)
  have hax := S22Proof.basicAx (Γ := Γ) (Δ := .impl (.conj (.le a b) (.le b a)) (.eq a b) :: Δ)
    (.leAntisym a b) List.mem_cons_self
  apply S22Proof.cut (.impl (.conj (.le a b) (.le b a)) (.eq a b)) rfl
  · exact S22Proof.weaken (fun _ h => h)
      (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      (fun φ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ φ)) hax
  · apply S22Proof.implL (isSigma1bOrPi1b_of_isSigma1b rfl)
    · apply S22Proof.conjR hΔ'
      · exact S22Proof.weaken (fun _ h => h)
          (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
            (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
          (fun φ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ φ)) hab
      · exact S22Proof.weaken (fun _ h => h)
          (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
            (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
          (fun φ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ φ)) hba
    · exact S22Proof.ax List.mem_cons_self List.mem_cons_self rfl

private theorem s22_arithImpl {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma2b Δ)
    {A B : BussForm ctx} (hA : IsSigma1bOrPi1b A = true) (hB : IsSigma2b B = true)
    (hax : ArithBasicAx ctx (.impl A B))
    (hp : S22Proof Γ (A :: Δ)) : S22Proof Γ (B :: Δ) := by
  have hΔ' : AllSigma2b (B :: Δ) := fun φ hm =>
    (List.mem_cons.mp hm).elim (fun h => by subst h; exact hB) (hΔ φ)
  apply S22Proof.cut (.impl A B) (by simp only [IsSigma2b, IsSigma1bOrPi1b] at *; simp [hA, hB])
  · exact S22Proof.arithAx hax List.mem_cons_self
  · apply S22Proof.implL hA
    · exact S22Proof.weaken (fun _ h => h)
        (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        (fun φ hm => (List.mem_cons.mp hm).elim (fun h => by
          subst h
          rcases Bool.or_eq_true_iff.mp hA with hs | hp'
          · exact isSigma2b_of_isSigma1b hs
          · exact isSigma2b_of_isPi1b hp') (hΔ φ)) hp
    · exact S22Proof.ax List.mem_cons_self List.mem_cons_self hB

private theorem s22_cutEqSubstR {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma2b Δ)
    (a b : PV1Term false ctx) (φ : BussForm (ctx + 1)) (hφ : IsSigma2b φ = true)
    (heq : S22Proof Γ (.eq a b :: Δ))
    (h1 : S22Proof Γ (φ.subst (substOne a) :: Δ)) :
    S22Proof Γ (φ.subst (substOne b) :: Δ) := by
  have hΔ' : AllSigma2b (φ.subst (substOne b) :: Δ) := fun ψ hm =>
    (List.mem_cons.mp hm).elim (fun h => by subst h; simp [hφ]) (hΔ ψ)
  apply S22Proof.cut (.eq a b) rfl
  · exact S22Proof.weaken (fun _ h => h)
      (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      (fun ψ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ ψ)) heq
  · apply S22Proof.cut (φ.subst (substOne a)) (by simp [hφ])
    · exact S22Proof.weaken (fun _ h => List.mem_cons_of_mem _ h)
        (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        (fun ψ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; simp [hφ]) (hΔ ψ)) h1
    · exact S22Proof.weaken
        (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2))
        (fun _ h => h) hΔ' (S22Proof.eqSubst a b φ hφ)

/-- Buss's binary-search interval-halving predicate
`θ(d) := ∃b ≤ t, φ(b) ∧ ¬φ(min(t, b + 2^(|t| - |d|)))` in context `ctx + 1` (variable `0` is
`d`). -/
def halvingPred {ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) : BussForm (ctx + 1) :=
  let t1 : PV1Term false (ctx + 1) := t.rename Fin.succ
  let t2 : PV1Term false (ctx + 2) := t1.rename Fin.succ
  let step2 : PV1Term false (ctx + 2) := halvePowTerm t2 (.var 1)
  let next2 : PV1Term false (ctx + 2) := minTerm t2 (addTerm (.var 0) step2)
  let σNext : Fin (ctx + 1) → PV1Term false (ctx + 2) := Fin.cases next2 (fun i => .var i.succ.succ)
  .exB t1 (.conj (φ.rename (liftRen Fin.succ)) (.neg (φ.subst σNext)))

/-- Syntactic membership of `halvingPred t φ` in `Σ₂ᵇ` whenever `φ ∈ Σ₁ᵇ`. -/
theorem isSigma2b_halvingPred {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)}
    (hφ : IsSigma1b φ = true) : IsSigma2b (halvingPred t φ) = true := by
  simp only [halvingPred, IsSigma2b, Bool.and_eq_true, Bool.or_eq_true, isSigma2b_rename,
    isSigma1b_subst]
  exact ⟨isSigma2b_of_isSigma1b hφ, Or.inl hφ⟩

private def halvingNext {ctx : Nat} (φ : BussForm (ctx + 1)) (u : PV1Term false (ctx + 2)) :
    BussForm (ctx + 2) :=
  φ.subst (Fin.cases u (fun i => .var i.succ.succ))

private theorem halvingNext_isSigma1b {ctx : Nat} {φ : BussForm (ctx + 1)}
    (hφ : IsSigma1b φ = true) (u : PV1Term false (ctx + 2)) :
    IsSigma1b (halvingNext φ u) = true := by
  simp only [halvingNext, isSigma1b_subst, hφ]

private theorem pv1Term_subst_var {b : Bool} {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ t : PV1Term b c₁, t.subst (fun i => .var (r i)) = t.rename r
  | .var _ => rfl
  | .app f args => congrArg (PV1Term.app f) (funext fun j => pv1Term_subst_var r (args j))

private theorem bussForm_subst_var {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ φ : BussForm c₁, φ.subst (fun i => .var (r i)) = φ.rename r
  | .bot | .top => rfl
  | .eq t₁ t₂ => congrArg₂ BussForm.eq (pv1Term_subst_var r t₁) (pv1Term_subst_var r t₂)
  | .le t₁ t₂ => congrArg₂ BussForm.le (pv1Term_subst_var r t₁) (pv1Term_subst_var r t₂)
  | .neg φ => congrArg BussForm.neg (bussForm_subst_var r φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (bussForm_subst_var r φ) (bussForm_subst_var r ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (bussForm_subst_var r φ) (bussForm_subst_var r ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (bussForm_subst_var r φ) (bussForm_subst_var r ψ)
  | .exB t φ => congrArg₂ BussForm.exB (pv1Term_subst_var r t) (by
      have heq : liftSubst (fun i => PV1Term.var (b := false) (r i)) =
          fun i => PV1Term.var (b := false) (liftRen r i) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [heq, bussForm_subst_var])
  | .allB t φ => congrArg₂ BussForm.allB (pv1Term_subst_var r t) (by
      have heq : liftSubst (fun i => PV1Term.var (b := false) (r i)) =
          fun i => PV1Term.var (b := false) (liftRen r i) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [heq, bussForm_subst_var])
  | .exSharp t φ => congrArg₂ BussForm.exSharp (pv1Term_subst_var r t) (by
      have heq : liftSubst (fun i => PV1Term.var (b := false) (r i)) =
          fun i => PV1Term.var (b := false) (liftRen r i) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [heq, bussForm_subst_var])
  | .allSharp t φ => congrArg₂ BussForm.allSharp (pv1Term_subst_var r t) (by
      have heq : liftSubst (fun i => PV1Term.var (b := false) (r i)) =
          fun i => PV1Term.var (b := false) (liftRen r i) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [heq, bussForm_subst_var])

private theorem halvingPred_substOne {ctx : Nat} (t u : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) :
    (halvingPred t φ).subst (substOne u) =
      .exB t (.conj φ (.neg (φ.subst (substZeroInPlace
        (minTerm (t.rename Fin.succ) (addTerm (.var 0)
          (halvePowTerm (t.rename Fin.succ) (u.rename Fin.succ)))))))) := by
  simp only [halvingPred, BussForm.subst, pv1Term_subst_rename]
  have ht : t.subst (substOne u ∘ Fin.succ) = t := pv1Term_subst_id t
  rw [ht, bussForm_subst_rename, bussForm_subst_subst]
  congr 1; congr 1
  · have heq : liftSubst (substOne u) ∘ liftRen Fin.succ = PV1Term.var := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [heq, bussForm_subst_id]
  · congr 1; congr 1
    funext i; cases i using Fin.cases with
    | zero =>
        simp only [Fin.cases_zero, minTerm_subst, addTerm_subst, halvePowTerm_subst,
          pv1Term_subst_rename]
        have hcomp : (liftSubst (substOne u) ∘ Fin.succ) ∘ Fin.succ =
            (PV1Term.var (b := false) ∘ Fin.succ) := by
          funext j; rfl
        rw [hcomp]
        have ht1 : t.subst (PV1Term.var ∘ Fin.succ) = t.rename Fin.succ :=
          pv1Term_subst_var Fin.succ t
        have hv0 : (PV1Term.var (b := false) (0 : Fin (ctx + 2))).subst (liftSubst (substOne u)) =
            .var 0 := rfl
        have hv1 : (PV1Term.var (b := false) (1 : Fin (ctx + 2))).subst (liftSubst (substOne u)) =
            u.rename Fin.succ := rfl
        rw [ht1, hv0, hv1]; rfl
    | succ j => rfl

private theorem halvingPred_substZeroInPlace {ctx : Nat} (t : PV1Term false ctx)
    (d : PV1Term false (ctx + 1)) (φ : BussForm (ctx + 1)) :
    (halvingPred t φ).subst (substZeroInPlace d) =
      .exB (t.rename Fin.succ) (.conj (φ.rename (liftRen Fin.succ)) (.neg (halvingNext φ
        (minTerm ((t.rename Fin.succ).rename Fin.succ)
          (addTerm (.var 0) (halvePowTerm ((t.rename Fin.succ).rename Fin.succ)
            (d.rename Fin.succ))))))) := by
  simp only [halvingPred, BussForm.subst, pv1Term_subst_rename, bussForm_subst_rename,
    bussForm_subst_subst, halvingNext]
  have ht : t.subst (substZeroInPlace d ∘ Fin.succ) = t.rename Fin.succ := by
    change t.subst (fun i => .var i.succ) = t.rename Fin.succ
    exact pv1Term_subst_var Fin.succ t
  rw [ht]
  congr 1; congr 1
  · have heq : liftSubst (substZeroInPlace d) ∘ liftRen Fin.succ =
        fun i => PV1Term.var (liftRen Fin.succ i) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [heq, bussForm_subst_var]
  · congr 1; congr 1
    funext i; cases i using Fin.cases with
    | zero =>
        simp only [Fin.cases_zero, minTerm_subst, addTerm_subst, halvePowTerm_subst,
          pv1Term_subst_rename]
        have hcomp : (liftSubst (substZeroInPlace d) ∘ Fin.succ) ∘ Fin.succ =
            (fun i => PV1Term.var (b := false) i.succ.succ) := by
          funext j; rfl
        rw [hcomp]
        have ht2 : t.subst (fun j => PV1Term.var (b := false) j.succ.succ) =
            (t.rename Fin.succ).rename Fin.succ := by
          rw [pv1Term_rename_rename]; exact pv1Term_subst_var (Fin.succ ∘ Fin.succ) t
        have hv0 : (PV1Term.var (b := false) (0 : Fin (ctx + 2))).subst
            (liftSubst (substZeroInPlace d)) = .var 0 := rfl
        have hv1 : (PV1Term.var (b := false) (1 : Fin (ctx + 2))).subst
            (liftSubst (substZeroInPlace d)) = d.rename Fin.succ := rfl
        rw [ht2, hv0, hv1]
    | succ j => rfl

private theorem halvingPred_rename_succ {ctx : Nat} (t : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) :
    (halvingPred t φ).rename Fin.succ =
      .exB ((t.rename Fin.succ).rename Fin.succ)
        (.conj ((φ.rename (liftRen Fin.succ)).rename (liftRen Fin.succ))
          (.neg ((halvingNext φ (minTerm ((t.rename Fin.succ).rename Fin.succ)
            (addTerm (.var 0) (halvePowTerm ((t.rename Fin.succ).rename Fin.succ) (.var 1))))).rename
              (liftRen Fin.succ)))) := by
  rfl

private theorem substOne_halving_body {ctx : Nat} (φ : BussForm (ctx + 1))
    (u v : PV1Term false (ctx + 2)) :
    ((φ.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)).subst (substOne v) =
      halvingNext φ v ∧
    ((halvingNext φ u).rename (liftRen Fin.succ)).subst (substOne v) =
      halvingNext φ (u.subst (substZeroInPlace v)) := by
  constructor
  · rw [bussForm_subst_rename, bussForm_subst_rename]
    have heq : (substOne v ∘ liftRen Fin.succ) ∘ liftRen Fin.succ =
        Fin.cases v (fun i => .var i.succ.succ) := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [heq]; rfl
  · simp only [halvingNext, bussForm_rename_subst, bussForm_subst_subst]
    congr 1; funext i; cases i using Fin.cases with
    | zero =>
        dsimp only [Fin.cases_zero]
        rw [pv1Term_subst_rename]
        have hcomp : substOne v ∘ liftRen Fin.succ = substZeroInPlace v := by
          funext j; cases j using Fin.cases <;> rfl
        rw [hcomp]
    | succ j => rfl

private theorem s22_contradict {ctx : Nat} {Γ Δ : List (BussForm ctx)} (_hΔ : AllSigma2b Δ)
    (A : BussForm ctx) (hA1 : IsSigma1b A = true)
    (hPos : S22Proof Γ (A :: Δ)) (hNeg : .neg A ∈ Γ) : S22Proof Γ Δ := by
  have hA2 := isSigma2b_of_isSigma1b hA1
  apply S22Proof.cut A hA2 hPos
  exact S22Proof.weaken
    (Γ₁ := [.neg A, A]) (Δ₁ := []) (Δ₂ := Δ)
    (fun γ hm => (List.mem_cons.mp hm).elim (fun h => h ▸ List.mem_cons_of_mem _ hNeg)
      (fun hm' => (List.mem_cons.mp hm').elim (fun h => h ▸ List.mem_cons_self)
        (fun hm'' => absurd hm'' (by simp))))
    (fun _ hh => absurd hh (by simp))
    (fun _ hh => absurd hh (by simp))
    (S22Proof.negL (isSigma1bOrPi1b_of_isSigma1b hA1)
      (S22Proof.ax (Γ := [A]) (Δ := [A]) List.mem_cons_self List.mem_cons_self hA2))

private theorem s22_cutNeg {ctx : Nat} {Γ Δ : List (BussForm ctx)} (hΔ : AllSigma2b Δ)
    (A : BussForm ctx) (hA1 : IsSigma1b A = true)
    (hPos : S22Proof Γ (A :: Δ)) (hNeg : S22Proof Γ (.neg A :: Δ)) : S22Proof Γ Δ := by
  have hA2 := isSigma2b_of_isSigma1b hA1
  apply S22Proof.cut (.neg A) (by simp [IsSigma2b, hA1]) hNeg
  exact s22_contradict hΔ A hA1
    (S22Proof.weaken (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
      (fun δ hm => (List.mem_cons.mp hm).elim (fun h => h ▸ hA2) (hΔ δ)) hPos)
    List.mem_cons_self

private theorem halvingNext_eqSubstR {ctx : Nat} {Γ Δ : List (BussForm (ctx + 2))}
    (hΔ : AllSigma2b Δ) (φ : BussForm (ctx + 1)) (hφ : IsSigma1b φ = true)
    (u₁ u₂ : PV1Term false (ctx + 2))
    (heq : S22Proof Γ (.eq u₁ u₂ :: Δ))
    (h1 : S22Proof Γ (halvingNext φ u₁ :: Δ)) :
    S22Proof Γ (halvingNext φ u₂ :: Δ) := by
  let ψ : BussForm (ctx + 3) := φ.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ.succ))
  have hψ : IsSigma2b ψ = true := isSigma2b_of_isSigma1b (by simp [ψ, isSigma1b_subst, hφ])
  have hψu : ∀ u : PV1Term false (ctx + 2), ψ.subst (substOne u) = halvingNext φ u := by
    intro u
    simp only [ψ, halvingNext, bussForm_subst_subst]
    congr 1; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  have hsub := s22_cutEqSubstR hΔ u₁ u₂ ψ hψ heq (by rw [hψu]; exact h1)
  rwa [hψu] at hsub

private theorem halvingNext_neg_eqSubstR {ctx : Nat} {Γ Δ : List (BussForm (ctx + 2))}
    (hΔ : AllSigma2b Δ) (φ : BussForm (ctx + 1)) (hφ : IsSigma1b φ = true)
    (u₁ u₂ : PV1Term false (ctx + 2))
    (heq : S22Proof Γ (.eq u₁ u₂ :: Δ))
    (hneg2 : .neg (halvingNext φ u₂) ∈ Γ) :
    S22Proof Γ (.neg (halvingNext φ u₁) :: Δ) := by
  have h1 : IsSigma1b (halvingNext φ u₁) = true := halvingNext_isSigma1b hφ u₁
  have h2 : IsSigma1b (halvingNext φ u₂) = true := halvingNext_isSigma1b hφ u₂
  apply S22Proof.negR (isSigma1bOrPi1b_of_isSigma1b h1)
  exact s22_contradict hΔ (halvingNext φ u₂) h2
    (halvingNext_eqSubstR hΔ φ hφ u₁ u₂
      (S22Proof.weaken (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
        (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ δ)) heq)
      (.ax List.mem_cons_self List.mem_cons_self (isSigma2b_of_isSigma1b h1)))
    (List.mem_cons_of_mem _ hneg2)

private theorem s22_exBL_conj {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΔ : AllSigma2b (Δ.map (·.rename Fin.succ)))
    (t : PV1Term false ctx) (A B : BussForm (ctx + 1))
    (h : S22Proof (.le (.var 0) (t.rename Fin.succ) :: A :: B :: Γ.map (·.rename Fin.succ))
      (Δ.map (·.rename Fin.succ))) :
    S22Proof (.exB t (.conj A B) :: Γ) Δ := by
  apply S22Proof.exBL
  apply S22Proof.weaken
    (Γ₁ := .conj A B :: .le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
    (fun γ hm => by
      rcases List.mem_cons.mp hm with rfl | hm1
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hm1 with rfl | hm2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2))
    (fun _ hh => hh) hΔ
  apply S22Proof.conjL
  exact S22Proof.weaken
    (fun γ hm => by
      rcases List.mem_cons.mp hm with rfl | hm1
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp hm1 with rfl | hm2
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp hm2 with rfl | hm3
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm3)))
    (fun _ hh => hh) hΔ h

private theorem ctx2_neg_eqSubstR {ctx : Nat} {Γ Δ : List (BussForm (ctx + 1))}
    (hΔ : AllSigma2b Δ) (φ : BussForm (ctx + 1)) (hφ : IsSigma1b φ = true)
    (u₁ u₂ : PV1Term false (ctx + 1))
    (heq : S22Proof Γ (.eq u₁ u₂ :: Δ))
    (hneg2 : .neg (φ.subst (substZeroInPlace u₂)) ∈ Γ) :
    S22Proof Γ (.neg (φ.subst (substZeroInPlace u₁)) :: Δ) := by
  have h1 : IsSigma1b (φ.subst (substZeroInPlace u₁)) = true := by simp [isSigma1b_subst, hφ]
  have h2 : IsSigma1b (φ.subst (substZeroInPlace u₂)) = true := by simp [isSigma1b_subst, hφ]
  apply S22Proof.negR (isSigma1bOrPi1b_of_isSigma1b h1)
  let ψ : BussForm (ctx + 2) := φ.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ))
  have hψ : IsSigma2b ψ = true := isSigma2b_of_isSigma1b (by simp [ψ, isSigma1b_subst, hφ])
  have hψu : ∀ u : PV1Term false (ctx + 1), ψ.subst (substOne u) = φ.subst (substZeroInPlace u) := by
    intro u
    simp only [ψ, bussForm_subst_subst]
    congr 1; funext i; cases i using Fin.cases <;> rfl
  have hsub : S22Proof (φ.subst (substZeroInPlace u₁) :: Γ)
      (φ.subst (substZeroInPlace u₂) :: Δ) := by
    have hs := s22_cutEqSubstR hΔ u₁ u₂ ψ hψ
      (S22Proof.weaken (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
        (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ δ)) heq)
      (by
        rw [hψu]
        exact S22Proof.ax List.mem_cons_self List.mem_cons_self (isSigma2b_of_isSigma1b h1))
    rwa [hψu] at hs
  exact s22_contradict hΔ (φ.subst (substZeroInPlace u₂)) h2 hsub
    (List.mem_cons_of_mem _ hneg2)

private theorem t12_ind_in_s22 {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (φ : BussForm (ctx + 1)) (t : PV1Term false ctx)
    (hφ : IsSigma1b φ = true) (hΔ1 : AllSigma1b Δ)
    (ihBase : S22Proof Γ (φ.subst (substOne zeroTerm) :: Δ))
    (ihStep : S22Proof (φ :: .le (succTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (φ.subst (substZeroInPlace (succTerm (.var 0))) :: Δ.map (·.rename Fin.succ))) :
    S22Proof Γ (φ.subst (substOne t) :: Δ) := by
  have hΔ : AllSigma2b Δ := allSigma2b_of_allSigma1b hΔ1
  let φt := φ.subst (substOne t)
  have hφt1 : IsSigma1b φt = true := by simp [φt, isSigma1b_subst, hφ]
  have hφt2 : IsSigma2b φt = true := isSigma2b_of_isSigma1b hφt1
  let θ := halvingPred t φ
  have hθ : IsSigma2b θ = true := isSigma2b_halvingPred hφ
  let Γ' := .neg φt :: Γ
  have hMain : S22Proof Γ' Δ := by
    apply S22Proof.cut (θ.subst (substOne t)) (by simp [hθ])
    · apply S22Proof.pind θ t hθ hΔ
      · -- Base: `Γ' ⊢ θ(0), Δ`
        rw [halvingPred_substOne t zeroTerm φ]
        apply S22Proof.exBR zeroTerm hΔ
        · exact .basicAx (.leZero t) List.mem_cons_self
        · apply S22Proof.conjR hΔ
          · exact .weaken (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
              (fun ψ hm => (List.mem_cons.mp hm).elim
                (fun h => by subst h; exact isSigma2b_of_isSigma1b (by simp [isSigma1b_subst, hφ]))
                (hΔ ψ))
              ihBase
          · -- Show `¬φ(min(t, 0 + halvePow(t, 0)))` from `¬φ(t)` via `min(t, 0 + H₀) = t`
            let H0 := halvePowTerm t zeroTerm
            let u0 := minTerm t (addTerm zeroTerm H0)
            have hsub0 : (φ.subst (substZeroInPlace (minTerm (t.rename Fin.succ)
                (addTerm (.var 0) (halvePowTerm (t.rename Fin.succ)
                  (zeroTerm.rename Fin.succ)))))).subst (substOne zeroTerm) =
                φ.subst (substOne u0) := by
              rw [bussForm_subst_subst]
              congr 1; funext i; cases i using Fin.cases with
              | zero =>
                  simp only [substZeroInPlace, Fin.cases_zero, minTerm_subst, addTerm_subst,
                    halvePowTerm_subst, zeroTerm_subst, pv1Term_subst_rename]
                  have ht : t.subst (substOne zeroTerm ∘ Fin.succ) = t := pv1Term_subst_id t
                  rw [ht]; rfl
              | succ j => rfl
            have h0eq : S22Proof Γ' (.eq (addTerm zeroTerm H0) H0 :: Δ) :=
              .arithAx (.addZeroLeft H0) List.mem_cons_self
            have hle1 : S22Proof Γ' (.le t (succTerm t) :: Δ) :=
              .arithAx (.succLe t) List.mem_cons_self
            have hle2 : S22Proof Γ' (.le (succTerm t) H0 :: Δ) :=
              .arithAx (.halvePowZero t) List.mem_cons_self
            have hle3 : S22Proof Γ' (.le t H0 :: Δ) := s22_leTrans hΔ t (succTerm t) H0 hle1 hle2
            have hle4 : S22Proof Γ' (.le t (addTerm zeroTerm H0) :: Δ) := by
              have hsub := s22_cutEqSubstR hΔ H0 (addTerm zeroTerm H0)
                (.le (t.rename Fin.succ) (.var 0)) rfl (s22_eqSymm hΔ _ _ h0eq)
                (by
                  change S22Proof Γ' (.le ((t.rename Fin.succ).subst (substOne H0)) H0 :: Δ)
                  rw [pv1Term_substOne_rename]
                  exact hle3)
              change S22Proof Γ' (.le ((t.rename Fin.succ).subst (substOne (addTerm zeroTerm H0)))
                (addTerm zeroTerm H0) :: Δ) at hsub
              rwa [pv1Term_substOne_rename] at hsub
            have hu0 : S22Proof Γ' (.eq u0 t :: Δ) :=
              s22_arithImpl hΔ (isSigma1bOrPi1b_of_isSigma1b rfl) rfl
                (.minEqLeft t (addTerm zeroTerm H0)) hle4
            -- Notice `halvingPred_substOne` already exposes `φ.subst (substZeroInPlace ...)` directly:
            have hneg0 : S22Proof Γ' (.neg (φ.subst (substOne u0)) :: Δ) := by
              have hu0_is1 : IsSigma1b (φ.subst (substOne u0)) = true := by simp [isSigma1b_subst, hφ]
              apply S22Proof.negR (isSigma1bOrPi1b_of_isSigma1b hu0_is1)
              exact s22_contradict hΔ φt hφt1
                (s22_cutEqSubstR hΔ u0 t φ (isSigma2b_of_isSigma1b hφ)
                  (S22Proof.weaken (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
                    (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; rfl) (hΔ δ)) hu0)
                  (.ax List.mem_cons_self List.mem_cons_self (isSigma2b_of_isSigma1b hu0_is1)))
                (List.mem_cons_of_mem _ List.mem_cons_self)
            change S22Proof Γ' (.neg _ :: Δ)
            rw [hsub0]
            exact hneg0
      · -- PIND step: `θ(d/2), Γ'↑ ⊢ θ(d), Δ↑` in context `ctx + 1`
        rw [halvingPred_substZeroInPlace t (halfTerm (.var 0)) φ]
        let t2 : PV1Term false (ctx + 2) := (t.rename Fin.succ).rename Fin.succ
        let d2 : PV1Term false (ctx + 2) := .var 1
        let b2 : PV1Term false (ctx + 2) := .var 0
        let H_half : PV1Term false (ctx + 2) := halvePowTerm t2 (halfTerm d2)
        let H : PV1Term false (ctx + 2) := halvePowTerm t2 d2
        let nextHalf := minTerm t2 (addTerm b2 H_half)
        let nextCur := minTerm t2 (addTerm b2 H)
        let φt2 : BussForm (ctx + 2) := (φt.rename Fin.succ).rename Fin.succ
        have hφt2_1 : IsSigma1b φt2 = true := by simp [φt2, hφt1]
        have hφt2_2 : IsSigma2b φt2 = true := isSigma2b_of_isSigma1b hφt2_1
        let Δ2 : List (BussForm (ctx + 2)) := (Δ.map (·.rename Fin.succ)).map (·.rename Fin.succ)
        have hΔ2 : AllSigma2b Δ2 := by
          intro ψ hm
          rcases List.mem_map.mp hm with ⟨δ1, hm1, rfl⟩
          rcases List.mem_map.mp hm1 with ⟨δ0, hm0, rfl⟩
          simp only [isSigma2b_rename]
          exact hΔ δ0 hm0
        have hΔ2θ : AllSigma2b (θ.rename Fin.succ :: Δ2) := fun δ hm =>
          (List.mem_cons.mp hm).elim (fun h => by subst h; simp [hθ]) (hΔ2 δ)
        apply s22_exBL_conj (by simpa [Δ2] using hΔ2θ)
        let Γ2 := .le b2 t2 :: halvingNext φ b2 :: .neg (halvingNext φ nextHalf) ::
          (Γ'.map (·.rename Fin.succ)).map (·.rename Fin.succ)
        have hb2_le : (.le b2 t2) ∈ Γ2 := List.mem_cons_self
        have hφb2_mem : halvingNext φ b2 ∈ Γ2 := List.mem_cons_of_mem _ List.mem_cons_self
        have hnegHalf_mem : .neg (halvingNext φ nextHalf) ∈ Γ2 :=
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hnegφt2_mem : .neg φt2 ∈ Γ2 :=
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map_of_mem (List.mem_map_of_mem List.mem_cons_self))))
        let sameWitness {Γ0 : List (BussForm (ctx + 2))}
            (hΓ2 : ∀ γ ∈ Γ2, γ ∈ Γ0)
            (hH : S22Proof Γ0 (.eq H H_half :: Δ2)) :
            S22Proof Γ0 (θ.rename Fin.succ :: Δ2) := by
          have hNextEq : S22Proof Γ0 (.eq nextCur nextHalf :: Δ2) :=
            s22_minCongrR hΔ2 t2 (addTerm b2 H) (addTerm b2 H_half)
              (s22_addCongrR hΔ2 b2 H H_half hH)
          rw [halvingPred_rename_succ]
          apply S22Proof.exBR b2 hΔ2
          · exact .ax (hΓ2 _ hb2_le) List.mem_cons_self rfl
          · apply S22Proof.conjR hΔ2
            · have hsub1 := (substOne_halving_body φ nextCur b2).1
              change S22Proof Γ0 (((φ.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)).subst
                (substOne b2) :: Δ2)
              rw [hsub1]
              exact .ax (hΓ2 _ hφb2_mem) List.mem_cons_self
                (isSigma2b_of_isSigma1b (halvingNext_isSigma1b hφ b2))
            · have hsub2 := (substOne_halving_body φ nextCur b2).2
              have hnextId : nextCur.subst (substZeroInPlace b2) = nextCur := by
                have hid : substZeroInPlace b2 = PV1Term.var := by
                  funext i; cases i using Fin.cases <;> rfl
                rw [hid, pv1Term_subst_id]
              change S22Proof Γ0 (.neg (((halvingNext φ nextCur).rename (liftRen Fin.succ)).subst
                (substOne b2)) :: Δ2)
              rw [hsub2, hnextId]
              exact halvingNext_neg_eqSubstR hΔ2 φ hφ nextCur nextHalf hNextEq
                (hΓ2 _ hnegHalf_mem)
        have hGoal : S22Proof Γ2 (θ.rename Fin.succ :: Δ2) := by
          apply S22Proof.cut (.disj (.eq d2 zeroTerm) (.neg (.eq d2 zeroTerm))) rfl
          · exact .basicAx (.eqDec d2 zeroTerm) List.mem_cons_self
          · apply S22Proof.disjL rfl rfl
            · -- Case `d2 = 0`: `halfTerm d2 = d2`, so `H = H_half`
              have hd_half : S22Proof (.eq d2 zeroTerm :: Γ2) (.eq d2 (halfTerm d2) :: Δ2) := by
                have h1 : S22Proof (.eq d2 zeroTerm :: Γ2)
                    (.eq (halfTerm d2) (halfTerm zeroTerm) :: Δ2) :=
                  s22_eqCongr hΔ2 d2 zeroTerm (halfTerm (.var 0))
                    (.ax List.mem_cons_self List.mem_cons_self rfl)
                have h2 : S22Proof (.eq d2 zeroTerm :: Γ2)
                    (.eq (halfTerm zeroTerm) zeroTerm :: Δ2) :=
                  .arithAx .halfZero List.mem_cons_self
                have h3 : S22Proof (.eq d2 zeroTerm :: Γ2) (.eq zeroTerm d2 :: Δ2) :=
                  s22_eqSymm hΔ2 d2 zeroTerm (.ax List.mem_cons_self List.mem_cons_self rfl)
                have hhalfd : S22Proof (.eq d2 zeroTerm :: Γ2) (.eq (halfTerm d2) d2 :: Δ2) :=
                  s22_eqTrans hΔ2 _ _ _ h1 (s22_eqTrans hΔ2 _ _ _ h2 h3)
                exact s22_eqSymm hΔ2 _ _ hhalfd
              have hH_eq : S22Proof (.eq d2 zeroTerm :: Γ2) (.eq H H_half :: Δ2) :=
                s22_halvePowCongrR hΔ2 t2 d2 (halfTerm d2) hd_half
              exact sameWitness (fun _ hm => List.mem_cons_of_mem _ hm) hH_eq
            · -- Case `d2 ≠ 0`: split via `halvePowStep t2 d2`
              let stepDisj := BussForm.disj
                (.conj (.eq H_half oneTerm) (.eq H oneTerm))
                (.eq H_half (s0Term H))
              apply S22Proof.cut stepDisj rfl
              · exact s22_arithImpl hΔ2θ (isSigma1bOrPi1b_of_isSigma1b rfl) rfl (.halvePowStep t2 d2)
                  (.ax List.mem_cons_self List.mem_cons_self rfl)
              · apply S22Proof.disjL rfl rfl
                · -- Subcase `H_half = 1 ∧ H = 1`
                  apply S22Proof.conjL
                  have hH_eq : S22Proof (.eq H_half oneTerm :: .eq H oneTerm ::
                      .neg (.eq d2 zeroTerm) :: Γ2) (.eq H H_half :: Δ2) :=
                    s22_eqTrans hΔ2 H oneTerm H_half
                      (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self rfl)
                      (s22_eqSymm hΔ2 H_half oneTerm (.ax List.mem_cons_self List.mem_cons_self rfl))
                  exact sameWitness (fun _ hm => List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hH_eq
                · -- Subcase `H_half = s0Term H`: cut on `halvingNext φ nextCur`
                  let Γ3 := .eq H_half (s0Term H) :: .neg (.eq d2 zeroTerm) :: Γ2
                  have hΓ3 : ∀ γ ∈ Γ2, γ ∈ Γ3 := fun _ hm =>
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
                  let φm := halvingNext φ nextCur
                  have hφm1 : IsSigma1b φm = true := halvingNext_isSigma1b hφ nextCur
                  have hφm2 : IsSigma2b φm = true := isSigma2b_of_isSigma1b hφm1
                  have hΔ2m : AllSigma2b (φm :: Δ2) := fun δ hm =>
                    (List.mem_cons.mp hm).elim (fun h => by subst h; exact hφm2) (hΔ2 δ)
                  have hΔ2θ : AllSigma2b (θ.rename Fin.succ :: Δ2) := fun δ hm =>
                    (List.mem_cons.mp hm).elim (fun h => by subst h; simp [hθ]) (hΔ2 δ)
                  apply S22Proof.cut φm hφm2
                  · -- Left branch of `cut φm`: witness `b' := b2`, producing `φm` via `negR`
                    have hweaken : S22Proof Γ3 (θ.rename Fin.succ :: φm :: Δ2) := by
                      rw [halvingPred_rename_succ]
                      apply S22Proof.exBR b2 hΔ2m
                      · exact .ax (hΓ3 _ hb2_le) List.mem_cons_self rfl
                      · apply S22Proof.conjR hΔ2m
                        · have hsub1 := (substOne_halving_body φ nextCur b2).1
                          change S22Proof Γ3
                            (((φ.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)).subst
                              (substOne b2) :: φm :: Δ2)
                          rw [hsub1]
                          exact .ax (hΓ3 _ hφb2_mem) List.mem_cons_self
                            (isSigma2b_of_isSigma1b (halvingNext_isSigma1b hφ b2))
                        · have hsub2 := (substOne_halving_body φ nextCur b2).2
                          have hnextId : nextCur.subst (substZeroInPlace b2) = nextCur := by
                            have hid : substZeroInPlace b2 = PV1Term.var := by
                              funext i; cases i using Fin.cases <;> rfl
                            rw [hid, pv1Term_subst_id]
                          change S22Proof Γ3 (.neg (((halvingNext φ nextCur).rename
                            (liftRen Fin.succ)).subst (substOne b2)) :: φm :: Δ2)
                          rw [hsub2, hnextId]
                          exact S22Proof.negR (isSigma1bOrPi1b_of_isSigma1b hφm1)
                            (.ax List.mem_cons_self List.mem_cons_self hφm2)
                    exact .weaken (fun _ h => h)
                      (fun δ hm => by
                        rcases List.mem_cons.mp hm with rfl | hm1
                        · exact List.mem_cons_of_mem φm List.mem_cons_self
                        · rcases List.mem_cons.mp hm1 with rfl | hm2
                          · exact List.mem_cons_self
                          · exact List.mem_cons_of_mem φm
                              (List.mem_cons_of_mem (θ.rename Fin.succ) hm2))
                      (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; simp [hθ])
                        (fun hm1 => hΔ2m δ hm1)) hweaken
                  · -- Right branch of `cut φm`: `φm :: Γ3 ⊢ θ↑, Δ2`
                    let Γ4 := φm :: Γ3
                    have hΓ4 : ∀ γ ∈ Γ2, γ ∈ Γ4 := fun _ hm => List.mem_cons_of_mem _ (hΓ3 _ hm)
                    apply S22Proof.cut (.disj (.le t2 (addTerm b2 H)) (.le (addTerm b2 H) t2)) rfl
                    · exact .basicAx (.leTotal t2 (addTerm b2 H)) List.mem_cons_self
                    · apply S22Proof.disjL rfl rfl
                      · -- Subcase `t2 ≤ b2 + H`: `nextCur = t2`, so `φm = φt2`, contradicting `¬φt2`
                        have hmt : S22Proof (.le t2 (addTerm b2 H) :: Γ4) (.eq nextCur t2 :: Δ2) :=
                          s22_arithImpl hΔ2 (isSigma1bOrPi1b_of_isSigma1b rfl) rfl
                            (.minEqLeft t2 (addTerm b2 H))
                            (.ax List.mem_cons_self List.mem_cons_self rfl)
                        have hφt2_right : S22Proof (.le t2 (addTerm b2 H) :: Γ4) (φt2 :: Δ2) := by
                          have hsub := halvingNext_eqSubstR hΔ2 φ hφ nextCur t2 hmt
                            (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hφm2)
                          have heq_φt2 : halvingNext φ t2 = φt2 := by
                            dsimp only [halvingNext, φt2, φt]
                            rw [bussForm_rename_subst, bussForm_rename_subst]
                            congr 1; funext i; cases i using Fin.cases with
                            | zero => rfl
                            | succ j => rfl
                          rwa [heq_φt2] at hsub
                        have hcontra : S22Proof (.le t2 (addTerm b2 H) :: Γ4) Δ2 :=
                          s22_contradict hΔ2 φt2 hφt2_1 hφt2_right
                            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ3 _ hnegφt2_mem)))
                        exact .weaken (fun _ h => h) (fun _ hm => List.mem_cons_of_mem _ hm)
                          hΔ2 hcontra
                      · -- Subcase `b2 + H ≤ t2`: witness `b' := nextCur`, showing `min(t2, nextCur + H) = nextHalf`
                        let Γ5 := .le (addTerm b2 H) t2 :: Γ4
                        have hΓ5 : ∀ γ ∈ Γ2, γ ∈ Γ5 := fun _ hm => List.mem_cons_of_mem _ (hΓ4 _ hm)
                        have hm_eq : S22Proof Γ5 (.eq nextCur (addTerm b2 H) :: Δ2) :=
                          s22_arithImpl hΔ2 (isSigma1bOrPi1b_of_isSigma1b rfl) rfl
                            (.minEqRight t2 (addTerm b2 H))
                            (.ax List.mem_cons_self List.mem_cons_self rfl)
                        have hm_le : S22Proof Γ5 (.le nextCur t2 :: Δ2) := by
                          have h := s22_cutEqSubstR hΔ2 (addTerm b2 H) nextCur
                            (.le (.var 0) (t2.rename Fin.succ)) rfl (s22_eqSymm hΔ2 _ _ hm_eq)
                            (by
                              rw [BussForm.subst, pv1Term_substOne_rename]
                              exact .ax (List.mem_cons_self : .le (addTerm b2 H) t2 ∈ Γ5)
                                List.mem_cons_self rfl)
                          rw [BussForm.subst, pv1Term_substOne_rename] at h
                          exact h
                        have hm_plus_H : S22Proof Γ5
                            (.eq (addTerm nextCur H) (addTerm b2 H_half) :: Δ2) := by
                          have h1 := s22_addCongrL hΔ2 nextCur (addTerm b2 H) H hm_eq
                          have h2 : S22Proof Γ5
                              (.eq (addTerm (addTerm b2 H) H) (addTerm b2 (addTerm H H)) :: Δ2) :=
                            .arithAx (.addAssoc b2 H H) List.mem_cons_self
                          have h3 := s22_addCongrR hΔ2 b2 (addTerm H H) (s0Term H)
                            (.arithAx (Γ := Γ5) (.addS0Self H) List.mem_cons_self)
                          have h4 : S22Proof Γ5
                              (.eq (addTerm b2 (s0Term H)) (addTerm b2 H_half) :: Δ2) :=
                            s22_addCongrR hΔ2 b2 (s0Term H) H_half
                              (s22_eqSymm hΔ2 H_half (s0Term H)
                                (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                  List.mem_cons_self)) List.mem_cons_self rfl))
                          exact s22_eqTrans hΔ2 _ _ _ h1
                            (s22_eqTrans hΔ2 _ _ _ h2 (s22_eqTrans hΔ2 _ _ _ h3 h4))
                        have hNext_m_eq : S22Proof Γ5
                            (.eq (minTerm t2 (addTerm nextCur H)) nextHalf :: Δ2) :=
                          s22_minCongrR hΔ2 t2 (addTerm nextCur H) (addTerm b2 H_half) hm_plus_H
                        rw [halvingPred_rename_succ]
                        apply S22Proof.exBR nextCur hΔ2
                        · exact hm_le
                        · apply S22Proof.conjR hΔ2
                          · have hsub1 := (substOne_halving_body φ nextCur nextCur).1
                            change S22Proof Γ5
                              (((φ.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)).subst
                                (substOne nextCur) :: Δ2)
                            rw [hsub1]
                            exact .ax (List.mem_cons_of_mem _ List.mem_cons_self)
                              List.mem_cons_self hφm2
                          · have hsub2 := (substOne_halving_body φ nextCur nextCur).2
                            have ht2_sub : t2.subst (substZeroInPlace nextCur) = t2 := by
                              dsimp only [t2]
                              rw [pv1Term_subst_rename]
                              exact pv1Term_subst_var Fin.succ (t.rename Fin.succ)
                            have hH_sub : H.subst (substZeroInPlace nextCur) = H := by
                              simp only [H, halvePowTerm_subst, ht2_sub]; rfl
                            have hsubTerm : nextCur.subst (substZeroInPlace nextCur) =
                                minTerm t2 (addTerm nextCur H) := by
                              simp only [nextCur, minTerm_subst, addTerm_subst, ht2_sub,
                                hH_sub]; rfl
                            change S22Proof Γ5 (.neg (((halvingNext φ nextCur).rename
                              (liftRen Fin.succ)).subst (substOne nextCur)) :: Δ2)
                            rw [hsub2, hsubTerm]
                            exact halvingNext_neg_eqSubstR hΔ2 φ hφ
                              (minTerm t2 (addTerm nextCur H)) nextHalf hNext_m_eq
                              (hΓ5 _ hnegHalf_mem)
        have hb2_eq : halvingNext φ b2 = φ.rename (liftRen Fin.succ) := by
          change φ.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ)) = _
          have heq : Fin.cases (PV1Term.var (b := false) (0 : Fin (ctx + 2)))
              (fun i => PV1Term.var i.succ.succ) = fun i => .var (liftRen Fin.succ i) := by
            funext i; cases i using Fin.cases <;> rfl
          rw [heq, bussForm_subst_var]
        have hhalf_ren : (halfTerm (.var 0) : PV1Term false (ctx + 1)).rename Fin.succ =
            halfTerm d2 := rfl
        have hΓ2_eq : Γ2 = .le (.var 0) ((t.rename Fin.succ).rename Fin.succ) ::
            φ.rename (liftRen Fin.succ) ::
            .neg (halvingNext φ (minTerm ((t.rename Fin.succ).rename Fin.succ)
              (addTerm (.var 0) (halvePowTerm ((t.rename Fin.succ).rename Fin.succ)
                ((halfTerm (.var 0)).rename Fin.succ))))) ::
            ((Γ'.map (·.rename Fin.succ)).map (·.rename Fin.succ)) := by
          dsimp only [Γ2, b2, t2, nextHalf, H_half]
          rw [hb2_eq, hhalf_ren]
        simpa only [← hΓ2_eq, List.map_cons, Δ2] using hGoal
    · -- Right side of `cut θ(t)`: `θ(t), Γ' ⊢ Δ`
      rw [halvingPred_substOne t t φ]
      let t1 : PV1Term false (ctx + 1) := t.rename Fin.succ
      let u1 : PV1Term false (ctx + 1) := minTerm t1 (addTerm (.var 0) (halvePowTerm t1 t1))
      let φt1_sh : BussForm (ctx + 1) := φt.rename Fin.succ
      have hφt1_sh_1 : IsSigma1b φt1_sh = true := by simp [φt1_sh, hφt1]
      have hφt1_sh_2 : IsSigma2b φt1_sh = true := isSigma2b_of_isSigma1b hφt1_sh_1
      let Δ1 : List (BussForm (ctx + 1)) := Δ.map (·.rename Fin.succ)
      have hΔ1' : AllSigma2b Δ1 := fun δ hm => by
        rcases List.mem_map.mp hm with ⟨δ0, hm0, rfl⟩
        simp only [isSigma2b_rename]; exact hΔ δ0 hm0
      apply s22_exBL_conj hΔ1'
      let Γb := .le (.var 0) t1 :: φ :: .neg (φ.subst (substZeroInPlace u1)) ::
        (Γ'.map (·.rename Fin.succ))
      have hnegφt1_mem : .neg φt1_sh ∈ Γb :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map_of_mem List.mem_cons_self)))
      apply S22Proof.cut (.disj (.le t1 (.var 0)) (.le (succTerm (.var 0)) t1)) rfl
      · exact .arithAx (.ltSucc t1 (.var 0)) List.mem_cons_self
      · apply S22Proof.disjL rfl rfl
        · -- Case `t1 ≤ .var 0`: `.var 0 = t1`, so `φ(.var 0)` gives `φt1_sh`, contradicting `¬φt1_sh`
          have heq_bt : S22Proof (.le t1 (.var 0) :: Γb) (.eq (.var 0) t1 :: Δ1) :=
            s22_leAntisym hΔ1' (.var 0) t1
              (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self rfl)
              (.ax List.mem_cons_self List.mem_cons_self rfl)
          have hφ_to_t : S22Proof (.le t1 (.var 0) :: Γb) (φt1_sh :: Δ1) := by
            let φ_lift : BussForm (ctx + 1 + 1) := φ.rename (liftRen Fin.succ)
            have hφ_lift2 : IsSigma2b φ_lift = true := by
              simp only [φ_lift, isSigma2b_rename]
              exact isSigma2b_of_isSigma1b hφ
            have hφ_lift0 : φ_lift.subst (substOne (.var 0)) = φ := by
              rw [bussForm_subst_rename]
              have hvar : (substOne (PV1Term.var (b := false) (0 : Fin (ctx + 1))) ∘
                  liftRen (Fin.succ : Fin ctx → Fin (ctx + 1))) = PV1Term.var := by
                funext i; cases i using Fin.cases <;> rfl
              rw [hvar, bussForm_subst_id]
            have hφ_liftt : φ_lift.subst (substOne t1) = φt1_sh := by
              rw [bussForm_subst_rename]
              simp only [φt1_sh, φt, bussForm_rename_subst]
              congr 1; funext i; cases i using Fin.cases <;> rfl
            have hsub := s22_cutEqSubstR hΔ1' (.var 0) t1 φ_lift hφ_lift2 heq_bt
              (by
                rw [hφ_lift0]
                exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  List.mem_cons_self (isSigma2b_of_isSigma1b hφ))
            rwa [hφ_liftt] at hsub
          exact s22_contradict hΔ1' φt1_sh hφt1_sh_1 hφ_to_t
            (List.mem_cons_of_mem _ hnegφt1_mem)
        · -- Case `succTerm (.var 0) ≤ t1`: `u1 = succTerm (.var 0)`, contradict `ihStep`
          let Γc := .le (succTerm (.var 0)) t1 :: Γb
          have hu1_eq : S22Proof Γc (.eq u1 (succTerm (.var 0)) :: Δ1) := by
            have hhp : S22Proof Γc (.eq (halvePowTerm t1 t1) oneTerm :: Δ1) :=
              .arithAx (.halvePowSelf t1) List.mem_cons_self
            have hadd1 : S22Proof Γc (.eq (addTerm (.var 0) (halvePowTerm t1 t1))
                (addTerm (.var 0) oneTerm) :: Δ1) :=
              s22_addCongrR hΔ1' (.var 0) (halvePowTerm t1 t1) oneTerm hhp
            have hadd2 : S22Proof Γc (.eq (addTerm (.var 0) oneTerm) (succTerm (.var 0)) :: Δ1) :=
              .arithAx (.addOneSucc (.var 0)) List.mem_cons_self
            have haddS : S22Proof Γc (.eq (addTerm (.var 0) (halvePowTerm t1 t1))
                (succTerm (.var 0)) :: Δ1) :=
              s22_eqTrans hΔ1' _ _ _ hadd1 hadd2
            have hle_ax : S22Proof Γc
                (((BussForm.le (.var 0) (t1.rename Fin.succ)).subst
                  (substOne (succTerm (.var 0)))) :: Δ1) := by
              have hsub_le : (BussForm.le (.var 0) (t1.rename Fin.succ)).subst
                  (substOne (succTerm (.var 0))) = .le (succTerm (.var 0)) t1 := by
                rw [BussForm.subst, pv1Term_substOne_rename]; rfl
              rw [hsub_le]
              exact .ax List.mem_cons_self List.mem_cons_self rfl
            have hleS : S22Proof Γc (.le (addTerm (.var 0) (halvePowTerm t1 t1)) t1 :: Δ1) := by
              have hsub := s22_cutEqSubstR hΔ1' (succTerm (.var 0))
                (addTerm (.var 0) (halvePowTerm t1 t1)) (.le (.var 0) (t1.rename Fin.succ)) rfl
                (s22_eqSymm hΔ1' _ _ haddS) hle_ax
              have hsub_r : (BussForm.le (.var 0) (t1.rename Fin.succ)).subst
                  (substOne (addTerm (.var 0) (halvePowTerm t1 t1))) =
                  .le (addTerm (.var 0) (halvePowTerm t1 t1)) t1 := by
                rw [BussForm.subst, pv1Term_substOne_rename]; rfl
              rwa [hsub_r] at hsub
            have hminS : S22Proof Γc (.eq u1 (addTerm (.var 0) (halvePowTerm t1 t1)) :: Δ1) :=
              s22_arithImpl hΔ1' (isSigma1bOrPi1b_of_isSigma1b rfl) rfl (.minEqRight t1 _) hleS
            exact s22_eqTrans hΔ1' _ _ _ hminS haddS
          have hstep_w : S22Proof Γc (φ.subst (substZeroInPlace (succTerm (.var 0))) :: Δ1) :=
            .weaken
              (fun γ hm => by
                rcases List.mem_cons.mp hm with rfl | hm1
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · rcases List.mem_cons.mp hm1 with rfl | hm2
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2)))))
              (fun _ h => h)
              (fun δ hm => (List.mem_cons.mp hm).elim
                (fun h => by subst h; exact isSigma2b_of_isSigma1b (by simp [isSigma1b_subst, hφ]))
                (hΔ1' δ))
              ihStep
          have hneg_u1 : S22Proof Γc (.neg (φ.subst (substZeroInPlace (succTerm (.var 0)))) :: Δ1) :=
            ctx2_neg_eqSubstR hΔ1' φ hφ (succTerm (.var 0)) u1
              (s22_eqSymm hΔ1' _ _ hu1_eq)
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                List.mem_cons_self)))
          have hstep_is1 : IsSigma1b (φ.subst (substZeroInPlace (succTerm (.var 0)))) = true := by
            simp [isSigma1b_subst, hφ]
          exact s22_cutNeg hΔ1' (φ.subst (substZeroInPlace (succTerm (.var 0)))) hstep_is1
            hstep_w hneg_u1
  -- Final cut eliminating `.neg φt`
  apply S22Proof.cut (.neg φt) (by simp [IsSigma2b, hφt1])
  · exact S22Proof.negR (isSigma1bOrPi1b_of_isSigma1b hφt1)
      (S22Proof.ax List.mem_cons_self List.mem_cons_self hφt2)
  · exact S22Proof.weaken (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) hΔ hMain

/-- Buss's (1986) binary-search inclusion theorem `T¹₂ ⊆ S²₂`: every `T12Proof Γ Δ` (with
linear `Σ₁ᵇ-IND`) compiles syntactically to an `S22Proof Γ Δ` (using `Σ₂ᵇ-PIND` on the
interval-halving predicate `halvingPred`). -/
theorem t12_embeds_into_s22 {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : T12Proof Γ Δ) :
    S22Proof Γ Δ := by
  induction π with
  | ax h1 h2 hs => exact .ax h1 h2 (isSigma2b_of_isSigma1b hs)
  | basicAx hax hmem => exact .basicAx hax hmem
  | arithAx hax hmem => exact .arithAx hax hmem
  | botL h => exact .botL h
  | topR h => exact .topR h
  | weaken h1 h2 hΔ _ ih => exact .weaken h1 h2 (allSigma2b_of_allSigma1b hΔ) ih
  | eqRefl t h => exact .eqRefl t h
  | eqSubst t₁ t₂ φ hs => exact .eqSubst t₁ t₂ φ (isSigma2b_of_isSigma1b hs)
  | negL h0 _ ih => exact .negL (isSigma1bOrPi1b_of_isSigma1b (isSigma1b_of_isSigma0b h0)) ih
  | negR h0 _ ih => exact .negR (isSigma1bOrPi1b_of_isSigma1b (isSigma1b_of_isSigma0b h0)) ih
  | conjL _ ih => exact .conjL ih
  | conjR hΔ _ _ ih1 ih2 => exact .conjR (allSigma2b_of_allSigma1b hΔ) ih1 ih2
  | disjL h1 h2 _ _ ih1 ih2 =>
      exact .disjL (isSigma2b_of_isSigma1b h1) (isSigma2b_of_isSigma1b h2) ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL h0 _ _ ih1 ih2 =>
      exact .implL (isSigma1bOrPi1b_of_isSigma1b (isSigma1b_of_isSigma0b h0)) ih1 ih2
  | implR h0 _ ih =>
      exact .implR (isSigma1bOrPi1b_of_isSigma1b (isSigma1b_of_isSigma0b h0)) ih
  | cut A hs _ _ ih1 ih2 => exact .cut A (isSigma2b_of_isSigma1b hs) ih1 ih2
  | exBL _ ih => exact .exBL ih
  | exBR u hΔ _ _ ih1 ih2 => exact .exBR u (allSigma2b_of_allSigma1b hΔ) ih1 ih2
  | exSharpL _ ih => exact .exSharpL ih
  | exSharpR u hΔ _ _ ih1 ih2 => exact .exSharpR u (allSigma2b_of_allSigma1b hΔ) ih1 ih2
  | allSharpL u hΔ _ _ ih1 ih2 => exact .allSharpL u (allSigma2b_of_allSigma1b hΔ) ih1 ih2
  | allSharpR hs hΔ _ ih =>
      exact .allSharpR (isSigma2b_of_isSigma1b hs) (allSigma2b_of_allSigma1b hΔ) ih
  | pind φ t hs hΔ _ _ ih1 ih2 =>
      exact .pind φ t (isSigma2b_of_isSigma1b hs) (allSigma2b_of_allSigma1b hΔ) ih1 ih2
  | ind φ t hs hΔ _ _ ihBase ihStep =>
      exact t12_ind_in_s22 φ t hs hΔ ihBase ihStep

/-- Standard-model soundness of `T12Proof`: every provable sequent `T12Proof Γ Δ` satisfies
`AllSat ρ Γ → AnySat ρ Δ`. -/
theorem t12_sound {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : T12Proof Γ Δ)
    (ρ : Fin ctx → Nat) (hΓ : AllSat ρ Γ) : AnySat ρ Δ :=
  s22_sound (t12_embeds_into_s22 π) ρ hΓ

end PNP.BoundedArithmeticCollapseCore
