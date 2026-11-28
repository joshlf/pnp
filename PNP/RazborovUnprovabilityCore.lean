import PNP.BoundedArithmeticCollapseKPT
import PNP.RelativizedBoundedArithmeticKPT
import PNP.NaturalProofsBarrier

/-!
# Razborov-Style Unprovability of Circuit Lower Bounds in Bounded Arithmetic: Core

This module formalizes circuit lower-bound sentences inside the bounded-arithmetic calculi already
developed in this library (`PV₁`, `S¹₂`, `S¹₂(Π₁ᵇ)`, `S²₂`, and the relativized `PV₁(α)`, `S¹₂(α)`,
`T¹₂(α)`), and proves what these calculi can and cannot do with them.  The guiding references are
Razborov (1995), *Unprovability of lower bounds on circuit size in certain fragments of bounded
arithmetic*; Krajíček (2011), *Forcing with random variables and proof complexity*; Pich (2015),
*Circuit lower bounds in bounded arithmetics*; and Pich–Santhanam (2019).

## Contents

1. **A genuine `PV₁` circuit evaluator (`evalCircuitPV1`).**  A circuit is a natural number whose
   binary digits, read from the most significant digit down, form an instruction stream for a
   stack of wires initialised with the binary digits of the input: digit `0` advances an address
   counter and digit `1` pushes the `NAND` of the addressed wire and the top wire.  The reference
   semantics `evalCircuitNat` is a three-line recursion; `evalCircuitPV1 : PV1Func false 2` is a
   Cobham limited recursion on notation, and `evalPV1Pure_evalCircuitPV1` proves they agree.
   The instruction set is universal: `circState_nandGadget` appends five gates that push the
   `NAND` of two arbitrary wires, so every `NAND` straight-line program has a code.
2. **Lower-bound sentences.**  `circuitLBForm f sizeBd` is the `∀Σ₁ᵇ` sentence "every circuit of
   code `≤ sizeBd N` errs against the `PV₁` function `f` on some input `≤ N`";
   `satCircuitLBForm ver witBd sizeBd` is the `∀∃∀` sentence for the `NP` language with `PV₁`
   verifier `ver`; `relCircuitLBForm esc` is the relativized `∀Σ₁ᵇ(α)` sentence about the oracle
   `α` with an arbitrary `Σ₁ᵇ(α)` escape clause `esc`; and `tableLBForm premise sizeBd` speaks about
   a truth table given as a first-order number.
3. **Witnessing turns proofs into refuters.**  `s12_circuit_lb_extracts_refuter` extracts a `PV₁`
   function (and a clocked `BinaryMachine` transducer) refuting every small circuit, and the
   refuter game (`refuterTest`, `CircuitRefuterGame`) shows that such a refuter separates the
   target from every function computed by a small circuit using only its candidate queries.
   Quantitatively (`refuterTest_survivor_count`), a test with `k` distinct queries fires on
   exactly a `1 - 2 ^ (-k)` fraction of all truth tables and never on the circuit's own table.
4. **Relativized locality barrier (no cryptographic assumption).**
   `rel_circuit_lb_window_barrier` shows that every `S¹₂(α)` proof of a relativized lower-bound
   sentence yields a polynomial-query refuter whose run against the oracle computed by a circuit
   `C` exposes a polynomial-size window: every oracle agreeing with `C` on that window satisfies
   the escape clause.  Consequently (`rel_circuit_lb_unprovable_in_s12Alpha` and
   `razborov_unconditional_relativized_s12Alpha_unprovability`) no lower bound on `α` is provable
   from any premise that polynomially many oracle values cannot refute.
5. **Natural-proofs barrier for formal proofs (conditional on pseudorandom functions).**
   For lower-bound sentences about a generic function (an oracle, or a truth table given as a
   number) with a hardness premise, soundness makes the premise a useful property, its syntactic
   class makes it constructive, and largeness then breaks every pseudorandom function family
   computed by small circuits (`razborov_pv1_s12_unprovability_of_prf`,
   `razborov_s22_unprovability_of_subexp_prf`, `razborov_1995_s12_s22_prf_unprovability`).

## Scope

The sentences in items 4 and 5 quantify over a *generic* function.  Razborov's original theorem
concerns a fixed explicit function and a second-order circuit variable, and its proof needs
feasible interpolation for a propositional translation; that argument is not formalized here.  The
relativized unprovability results of item 4 concern sentences that fail in the standard model for
suitable oracles; the content of the barrier is the quantitative window statement, which holds for
every provable sentence.  `P` versus `NP` is not resolved by anything in this module.
-/

set_option linter.unusedSimpArgs false

namespace PNP.RazborovUnprovability

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing

/-! ## Section 1: Stack-`NAND` Circuit Codes and a Genuine `PV₁` Evaluator -/

/-- `NAND` on wire values: the result is `0` exactly when both arguments are nonzero. -/
def nandBit (p q : Nat) : Nat :=
  if p = 0 then 1 else if q = 0 then 1 else 0

/-- Binary digit `a` of `W` (wire `a` of the wire stack `W`, counted from the top). -/
def bitAt (W a : Nat) : Nat :=
  (W / 2 ^ a) % 2

/-- One instruction of the stack-`NAND` machine on the state `(address, wires)`: digit `0`
advances the address counter; any other digit pushes `NAND (wire address) (wire 0)` and resets the
address counter. -/
def circStep (b : Nat) (st : Nat × Nat) : Nat × Nat :=
  if b = 0 then (st.1 + 1, st.2)
  else (0, 2 * st.2 + nandBit (bitAt st.2 st.1) (bitAt st.2 0))

/-- State of the stack-`NAND` machine after executing the binary digits of the code `c` (most
significant digit first) on the initial wire stack `x`. -/
def circState (x : Nat) : Nat → Nat × Nat
  | 0 => (0, x)
  | c + 1 => circStep ((c + 1) % 2) (circState x ((c + 1) / 2))
termination_by c => c
decreasing_by omega

/-- Reference semantics of circuit codes: the value of the circuit coded by `C` on input `x` is
the top wire after running the instruction stream `C` on the wire stack `x`. -/
def evalCircuitNat (C x : Nat) : Nat :=
  (circState x C).2 % 2

/-- The empty code leaves the wire stack untouched. -/
theorem circState_zero (x : Nat) : circState x 0 = (0, x) := by
  rw [circState]

/-- Unfolding of `circState` at a nonzero code: execute the last binary digit after the rest. -/
theorem circState_bit (x c : Nat) (hc : c ≠ 0) :
    circState x c = circStep (c % 2) (circState x (c / 2)) := by
  cases c with
  | zero => exact absurd rfl hc
  | succ m => rw [circState]

/-- `nandBit` is a bit. -/
theorem nandBit_le_one (p q : Nat) : nandBit p q ≤ 1 := by
  unfold nandBit; split_ifs <;> omega

/-- Circuit values are bits. -/
theorem evalCircuitNat_le_one (C x : Nat) : evalCircuitNat C x ≤ 1 := by
  unfold evalCircuitNat; omega

/-- The address counter never exceeds the number of instructions executed. -/
theorem circState_fst_le (x : Nat) : ∀ c : Nat, (circState x c).1 ≤ bitLen c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
      by_cases hc : c = 0
      · subst hc; rw [circState_zero]; exact Nat.zero_le _
      · rw [circState_bit x c hc, bitLen_pos hc]
        have h := ih (c / 2) (by omega)
        unfold circStep
        split_ifs
        · exact Nat.succ_le_succ h
        · exact Nat.zero_le _

/-- The wire stack grows by at most one binary digit per instruction. -/
theorem circState_snd_bitLen (x : Nat) :
    ∀ c : Nat, bitLen (circState x c).2 ≤ bitLen x + bitLen c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
      by_cases hc : c = 0
      · subst hc; rw [circState_zero]; exact Nat.le_add_right _ _
      · rw [circState_bit x c hc, bitLen_pos hc]
        have h := ih (c / 2) (by omega)
        unfold circStep
        split_ifs
        · exact Nat.le_trans h (by omega)
        · have hle : 2 * (circState x (c / 2)).2 +
              nandBit (bitAt (circState x (c / 2)).2 (circState x (c / 2)).1)
                (bitAt (circState x (c / 2)).2 0) ≤ 2 * (circState x (c / 2)).2 + 1 :=
            Nat.add_le_add_left (nandBit_le_one _ _) _
          have hb := bitLen_mono hle
          rw [bitLen_s1] at hb
          exact Nat.le_trans hb (by omega)

/-- `PV₁` initial state `x ↦ pairNat 0 x` of the stack-`NAND` machine. -/
def circBasePV1 : PV1Func false 1 :=
  pairFn (.zero 1) (.proj 0)

/-- `PV₁` transition for digit `0` on `(cur, prev, x)`: increment the address counter stored in the
packed state `prev`. -/
def circStep0PV1 : PV1Func false 3 :=
  pairFn (.comp succFunc (fun _ => fstFn (.proj 1))) (sndFn (.proj 1))

/-- `PV₁` transition for digit `1` on `(cur, prev, x)`: push the `NAND` of the addressed wire and
the top wire of the packed state `prev`. -/
def circStep1PV1 : PV1Func false 3 :=
  let W : PV1Func false 3 := sndFn (.proj 1)
  let a : PV1Func false 3 := fstFn (.proj 1)
  let bitA : PV1Func false 3 := .comp modPow2Func (vec2 (.comp shrFunc (vec2 W a)) (onePV1 3))
  let bit0 : PV1Func false 3 := .comp modPow2Func (vec2 W (onePV1 3))
  let g : PV1Func false 3 := iteFn bitA (iteFn bit0 (.zero 3) (onePV1 3)) (onePV1 3)
  pairFn (.zero 3) (iteFn g (.comp .s1 (fun _ => W)) (.comp .s0 (fun _ => W)))

/-- Polynomial envelope `M ↦ 5 * (M + 1)` bounding the bit-length of packed machine states. -/
def circBoundPoly : PolyBound :=
  ⟨5, 1, by omega⟩

/-- Packed machine state `(C, x) ↦ pairNat address wires` as a Cobham limited recursion on the
notation of the code `C`. -/
def circStatePV1 : PV1Func false 2 :=
  .lrn circBasePV1 circStep0PV1 circStep1PV1 (polyBoundFunc 2 circBoundPoly)

/-- **Genuine `PV₁` circuit evaluator** `(C, x) ↦ evalCircuitNat C x`. -/
def evalCircuitPV1 : PV1Func false 2 :=
  .comp modPow2Func (vec2 (sndFn circStatePV1) (onePV1 2))

/-- Index `1` of a doubly extended environment is the second prepended value. -/
theorem consEnv_consEnv_one {k : Nat} (a b : Nat) (ρ : Fin k → Nat) :
    consEnv a (consEnv b ρ) 1 = b := rfl

/-- `circBasePV1` computes the packed initial state. -/
theorem evalPV1Pure_circBasePV1 (ρ : Fin 1 → Nat) :
    evalPV1Pure circBasePV1 ρ = pairNat 0 (ρ 0) := by
  simp only [circBasePV1, evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_proj]

/-- `circStep0PV1` computes the digit-`0` transition on packed states. -/
theorem evalPV1Pure_circStep0PV1 (cur a W : Nat) (ρ : Fin 1 → Nat) :
    evalPV1Pure circStep0PV1 (consEnv cur (consEnv (pairNat a W) ρ)) = pairNat (a + 1) W := by
  simp only [circStep0PV1, evalPV1Pure_pairFn, evalPV1Pure_comp, evalPV1Pure_succFunc,
    evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_consEnv_one,
    fstNat_pairNat, sndNat_pairNat]

/-- `circStep1PV1` computes the digit-`1` transition on packed states. -/
theorem evalPV1Pure_circStep1PV1 (cur a W : Nat) (ρ : Fin 1 → Nat) :
    evalPV1Pure circStep1PV1 (consEnv cur (consEnv (pairNat a W) ρ)) =
      pairNat 0 (2 * W + nandBit (bitAt W a) (bitAt W 0)) := by
  simp only [circStep1PV1, evalPV1Pure_pairFn, evalPV1Pure_comp, evalPV1Pure_iteFn,
    evalPV1Pure_modPow2Func, evalPV1Pure_shrFunc, evalPV1Pure_fstFn, evalPV1Pure_sndFn,
    evalPV1Pure_proj, evalPV1Pure_zero, evalPV1Pure_onePV1, evalPV1Pure_s0, evalPV1Pure_s1,
    consEnv_consEnv_one, fstNat_pairNat, sndNat_pairNat, vec2_zero, vec2_one, Nat.pow_one]
  congr 1
  unfold nandBit bitAt
  simp only [Nat.pow_zero, Nat.div_one]
  by_cases h1 : W / 2 ^ a % 2 = 0 <;> by_cases h2 : W % 2 = 0 <;> simp [h1, h2]

/-- Packed machine states stay below the `PV₁` recursion bound. -/
theorem pairNat_le_circBound (cur a W : Nat) (ρ : Fin 1 → Nat)
    (ha : a ≤ bitLen cur) (hW : bitLen W ≤ bitLen (ρ 0) + bitLen cur) :
    pairNat a W ≤ evalPV1Pure (polyBoundFunc 2 circBoundPoly) (consEnv cur ρ) := by
  apply le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily circBoundPoly
  have h0 : bitLen cur ≤ maxBitLen (consEnv cur ρ) := bitLen_le_maxBitLen (consEnv cur ρ) 0
  have h1 : bitLen (ρ 0) ≤ maxBitLen (consEnv cur ρ) := bitLen_le_maxBitLen (consEnv cur ρ) 1
  have hla : bitLen a ≤ bitLen cur := Nat.le_trans (bitLen_le_self a) ha
  rw [bitLen_pairNat_eq_max]
  simp only [circBoundPoly, PolyBound.eval, Nat.pow_one]
  have hmax : max (bitLen a) (bitLen W) ≤ 2 * maxBitLen (consEnv cur ρ) :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  omega

/-- The limited recursion underlying `circStatePV1` computes the packed reference state. -/
theorem evalLRN_circState (ρ : Fin 1 → Nat) : ∀ c : Nat,
    evalLRN (evalPV1Pure circBasePV1 ρ)
        (fun cur prev => evalPV1Pure circStep0PV1 (consEnv cur (consEnv prev ρ)))
        (fun cur prev => evalPV1Pure circStep1PV1 (consEnv cur (consEnv prev ρ)))
        (fun cur => evalPV1Pure (polyBoundFunc 2 circBoundPoly) (consEnv cur ρ)) c =
      pairNat (circState (ρ 0) c).1 (circState (ρ 0) c).2 := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
      cases c with
      | zero => rw [evalLRN, circState_zero, evalPV1Pure_circBasePV1]
      | succ m =>
          have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
          have hfst := circState_fst_le (ρ 0) (m + 1)
          have hsnd := circState_snd_bitLen (ρ 0) (m + 1)
          rw [evalLRN, ih ((m + 1) / 2) (by omega)]
          rw [circState_bit (ρ 0) (m + 1) hne] at hfst hsnd ⊢
          by_cases hb : (m + 1) % 2 = 0
          · simp only [circStep, hb, ↓reduceIte, evalPV1Pure_circStep0PV1] at hfst hsnd ⊢
            exact Nat.min_eq_left (pairNat_le_circBound (m + 1) _ _ ρ hfst hsnd)
          · simp only [circStep, hb, ↓reduceIte, evalPV1Pure_circStep1PV1] at hfst hsnd ⊢
            exact Nat.min_eq_left (pairNat_le_circBound (m + 1) _ _ ρ hfst hsnd)

/-- `circStatePV1` computes the packed reference machine state. -/
theorem evalPV1Pure_circStatePV1 (xs : Fin 2 → Nat) :
    evalPV1Pure circStatePV1 xs =
      pairNat (circState (xs 1) (xs 0)).1 (circState (xs 1) (xs 0)).2 := by
  rw [circStatePV1, evalPV1Pure_lrn]
  exact evalLRN_circState (tailEnv xs) (xs 0)

/-- **Correctness of the `PV₁` circuit evaluator:** `evalCircuitPV1` computes the reference
semantics `evalCircuitNat` on every code and every input. -/
theorem evalPV1Pure_evalCircuitPV1 (xs : Fin 2 → Nat) :
    evalPV1Pure evalCircuitPV1 xs = evalCircuitNat (xs 0) (xs 1) := by
  simp only [evalCircuitPV1, evalPV1Pure_comp, evalPV1Pure_modPow2Func, evalPV1Pure_sndFn,
    evalPV1Pure_circStatePV1, evalPV1Pure_onePV1, sndNat_pairNat, vec2_zero, vec2_one,
    Nat.pow_one, evalCircuitNat]

/-- The empty code `0` is the dictator circuit returning the lowest input digit. -/
theorem evalCircuitNat_code_zero (x : Nat) : evalCircuitNat 0 x = x % 2 := by
  rw [evalCircuitNat, circState_zero]

/-- Code of a circuit computing the constant-`0` function (binary `1011`: negate the lowest input
digit, `NAND` it with that digit to obtain `1`, then negate). -/
def zeroCircuitCode : Nat := 11

/-- `zeroCircuitCode` computes the constant-`0` function on every input. -/
theorem evalCircuitNat_zeroCircuitCode (x : Nat) : evalCircuitNat zeroCircuitCode x = 0 := by
  have h11 : circState x 11 = circStep 1 (circState x 5) := circState_bit x 11 (by decide)
  have h5 : circState x 5 = circStep 1 (circState x 2) := circState_bit x 5 (by decide)
  have h2 : circState x 2 = circStep 0 (circState x 1) := circState_bit x 2 (by decide)
  have h1 : circState x 1 = circStep 1 (circState x 0) := circState_bit x 1 (by decide)
  unfold evalCircuitNat zeroCircuitCode
  rw [h11, h5, h2, h1, circState_zero]
  simp only [circStep, nandBit, bitAt, Nat.pow_zero, Nat.div_one, Nat.pow_one,
    Nat.one_ne_zero, Nat.zero_add, ↓reduceIte]
  split_ifs <;> omega

/-! ### Universality of the instruction set: pushing the `NAND` of two arbitrary wires -/

/-- Appending the digit `1` to a code executes one gate. -/
theorem circState_append_one (x c : Nat) :
    circState x (2 * c + 1) =
      (0, 2 * (circState x c).2 +
        nandBit (bitAt (circState x c).2 (circState x c).1) (bitAt (circState x c).2 0)) := by
  have h1 : (2 * c + 1) % 2 = 1 := by omega
  have h2 : (2 * c + 1) / 2 = c := by omega
  rw [circState_bit x (2 * c + 1) (by omega), h1, h2]
  simp only [circStep, Nat.one_ne_zero, ↓reduceIte]

/-- Appending the digit `0` to a nonzero code advances the address counter. -/
theorem circState_append_zero (x c : Nat) (hc : c ≠ 0) :
    circState x (2 * c) = ((circState x c).1 + 1, (circState x c).2) := by
  have h1 : (2 * c) % 2 = 0 := by omega
  have h2 : (2 * c) / 2 = c := by omega
  rw [circState_bit x (2 * c) (by omega), h1, h2]
  simp only [circStep, ↓reduceIte]

/-- Appending `k` digits `0` to a nonzero code advances the address counter by `k`. -/
theorem circState_append_zeros (x c : Nat) (hc : c ≠ 0) : ∀ k : Nat,
    circState x (c * 2 ^ k) = ((circState x c).1 + k, (circState x c).2)
  | 0 => by rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  | k + 1 => by
      have hne : c * 2 ^ k ≠ 0 :=
        Nat.mul_ne_zero hc (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k))
      have heq : c * 2 ^ (k + 1) = 2 * (c * 2 ^ k) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (c * 2 ^ k) 2]
      rw [heq, circState_append_zero x _ hne, circState_append_zeros x c hc k]
      rfl

/-- Code obtained from `c` by appending one gate with address `a` (digits `0 ⋯ 0 1`). -/
def gateCode (c a : Nat) : Nat :=
  2 * (c * 2 ^ a) + 1

/-- Gate-extended codes are nonzero. -/
theorem gateCode_ne_zero (c a : Nat) : gateCode c a ≠ 0 := by
  unfold gateCode; omega

/-- Wire stack after pushing one gate with address `a`: the new top wire is the `NAND` of wire `a`
and the previous top wire. -/
def pushGate (W a : Nat) : Nat :=
  2 * W + nandBit (bitAt W a) (bitAt W 0)

/-- The top wire after `pushGate` is the computed `NAND`. -/
theorem bitAt_pushGate_zero (W a : Nat) :
    bitAt (pushGate W a) 0 = nandBit (bitAt W a) (bitAt W 0) := by
  have hg := nandBit_le_one (bitAt W a) (bitAt W 0)
  show (2 * W + nandBit (bitAt W a) (bitAt W 0)) / 2 ^ 0 % 2 = nandBit (bitAt W a) (bitAt W 0)
  rw [Nat.pow_zero, Nat.div_one]
  omega

/-- Every earlier wire stays addressable after `pushGate`, one position deeper. -/
theorem bitAt_pushGate_succ (W a j : Nat) : bitAt (pushGate W a) (j + 1) = bitAt W j := by
  have hg := nandBit_le_one (bitAt W a) (bitAt W 0)
  have h : (2 * W + nandBit (bitAt W a) (bitAt W 0)) / 2 = W := by omega
  show (2 * W + nandBit (bitAt W a) (bitAt W 0)) / 2 ^ (j + 1) % 2 = W / 2 ^ j % 2
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul, h]

/-- Executing `gateCode c a` from a state with address counter `0` pushes one gate. -/
theorem circState_gateCode (x c a W : Nat) (hc : c ≠ 0) (hst : circState x c = (0, W)) :
    circState x (gateCode c a) = (0, pushGate W a) := by
  rw [gateCode, circState_append_one, circState_append_zeros x c hc a, hst]
  simp only [Nat.zero_add, pushGate]

/-- Pure `NAND` identity behind the gadget: with `r` any wire value, `NAND (r, NAND (r, r))` is
the constant `1`, `NAND (q, 1)` negates `q`, and negating twice restores `q` as a bit. -/
theorem nandBit_gadget (p q r : Nat) :
    nandBit p (nandBit (nandBit q (nandBit r (nandBit r r)))
      (nandBit q (nandBit r (nandBit r r)))) = nandBit p q := by
  unfold nandBit
  by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> by_cases hr : r = 0 <;> simp [hp, hq, hr]

/-- Code obtained from `c` by appending the five-gate gadget that pushes `NAND (wire a, wire b)`:
negate the top wire, combine it with the old top wire into the constant `1`, negate wire `b`,
negate again to copy wire `b` to the top, and finally `NAND` with wire `a`. -/
def nandGadget (c a b : Nat) : Nat :=
  gateCode (gateCode (gateCode (gateCode (gateCode c 0) 1) (b + 2)) 0) (a + 4)

/-- **Universality of the instruction set.**  From any state with address counter `0`, the gadget
`nandGadget c a b` pushes the `NAND` of the two arbitrary wires `a` and `b` and keeps every earlier
wire addressable five positions deeper.  Hence every `NAND` straight-line program, and therefore
every Boolean circuit, is computed by a code whose length is linear in the sum of its wire
addresses. -/
theorem circState_nandGadget (x c a b W : Nat) (hc : c ≠ 0) (hst : circState x c = (0, W)) :
    ∃ W' : Nat, circState x (nandGadget c a b) = (0, W') ∧
      bitAt W' 0 = nandBit (bitAt W a) (bitAt W b) ∧
      ∀ j : Nat, bitAt W' (j + 5) = bitAt W j := by
  have h1 := circState_gateCode x c 0 W hc hst
  have h2 := circState_gateCode x _ 1 _ (gateCode_ne_zero c 0) h1
  have h3 := circState_gateCode x _ (b + 2) _ (gateCode_ne_zero _ 1) h2
  have h4 := circState_gateCode x _ 0 _ (gateCode_ne_zero _ (b + 2)) h3
  have h5 := circState_gateCode x _ (a + 4) _ (gateCode_ne_zero _ 0) h4
  refine ⟨_, h5, ?_, fun j => ?_⟩
  · simp only [bitAt_pushGate_zero, bitAt_pushGate_succ]
    exact nandBit_gadget _ _ _
  · simp only [bitAt_pushGate_succ]

/-- Circuit-level form of the gadget: the circuit `nandGadget c a b` outputs the `NAND` of wires
`a` and `b` of the wire stack produced by `c`. -/
theorem evalCircuitNat_nandGadget (x c a b W : Nat) (hc : c ≠ 0) (hst : circState x c = (0, W)) :
    evalCircuitNat (nandGadget c a b) x = nandBit (bitAt W a) (bitAt W b) := by
  obtain ⟨W', hW', hbit, _⟩ := circState_nandGadget x c a b W hc hst
  rw [evalCircuitNat, hW', ← hbit, bitAt, Nat.pow_zero, Nat.div_one]

/-! ## Section 2: Circuit Lower-Bound Sentences over `PV₁` Terms -/

/-- `PV₁` term for the left projection `fstNat t`. -/
def fstT {ctx : Nat} (t : PV1Term false ctx) : PV1Term false ctx :=
  .app fstPV1Func (fun _ => t)

/-- `PV₁` term for the right projection `sndNat t`. -/
def sndT {ctx : Nat} (t : PV1Term false ctx) : PV1Term false ctx :=
  .app sndPV1Func (fun _ => t)

/-- `PV₁` term applying a unary `PV₁` function. -/
def app1T {ctx : Nat} (f : PV1Func false 1) (t : PV1Term false ctx) : PV1Term false ctx :=
  .app f (fun _ => t)

/-- `PV₁` term applying a binary `PV₁` function. -/
def app2T {ctx : Nat} (f : PV1Func false 2) (s t : PV1Term false ctx) : PV1Term false ctx :=
  .app f (vec2 s t)

/-- `PV₁` term for the value of circuit code `c` on input `x`. -/
def circT {ctx : Nat} (c x : PV1Term false ctx) : PV1Term false ctx :=
  app2T evalCircuitPV1 c x

/-- `PV₁` term for binary digit `x` of the truth table `T`. -/
def bitT {ctx : Nat} (T x : PV1Term false ctx) : PV1Term false ctx :=
  app2T modPow2Func (app2T shrFunc T x) oneTerm

/-- Variables evaluate to their environment entry. -/
theorem evalTermPure_var {ctx : Nat} (ρ : Fin ctx → Nat) (i : Fin ctx) :
    evalTermPure ρ (.var i) = ρ i := rfl

/-- Evaluation of `app1T`. -/
theorem evalTermPure_app1T {ctx : Nat} (f : PV1Func false 1) (ρ : Fin ctx → Nat)
    (t : PV1Term false ctx) :
    evalTermPure ρ (app1T f t) = evalPV1Pure f (fun _ => evalTermPure ρ t) := rfl

/-- Evaluation of `app2T`. -/
theorem evalTermPure_app2T {ctx : Nat} (f : PV1Func false 2) (ρ : Fin ctx → Nat)
    (s t : PV1Term false ctx) :
    evalTermPure ρ (app2T f s t) =
      evalPV1Pure f (vec2 (evalTermPure ρ s) (evalTermPure ρ t)) := by
  change evalPV1Pure f (fun j => evalTermPure ρ (vec2 s t j)) = _
  congr 1; funext j; unfold vec2; split_ifs <;> rfl

/-- Evaluation of `fstT`. -/
theorem evalTermPure_fstT {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (fstT t) = fstNat (evalTermPure ρ t) := by
  change evalPV1Pure fstPV1Func (fun _ => evalTermPure ρ t) = _
  rw [evalPV1Pure_fstPV1Func]

/-- Evaluation of `sndT`. -/
theorem evalTermPure_sndT {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (sndT t) = sndNat (evalTermPure ρ t) := by
  change evalPV1Pure sndPV1Func (fun _ => evalTermPure ρ t) = _
  rw [evalPV1Pure_sndPV1Func]

/-- Evaluation of `circT`: the `PV₁` term computes the reference circuit semantics. -/
theorem evalTermPure_circT {ctx : Nat} (ρ : Fin ctx → Nat) (c x : PV1Term false ctx) :
    evalTermPure ρ (circT c x) = evalCircuitNat (evalTermPure ρ c) (evalTermPure ρ x) := by
  rw [circT, evalTermPure_app2T, evalPV1Pure_evalCircuitPV1, vec2_zero, vec2_one]

/-- Evaluation of `bitT`: the `PV₁` term extracts binary digit `x` of `T`. -/
theorem evalTermPure_bitT {ctx : Nat} (ρ : Fin ctx → Nat) (T x : PV1Term false ctx) :
    evalTermPure ρ (bitT T x) = bitAt (evalTermPure ρ T) (evalTermPure ρ x) := by
  rw [bitT, evalTermPure_app2T, evalPV1Pure_modPow2Func, vec2_zero, vec2_one, evalTermPure_app2T,
    evalPV1Pure_shrFunc, vec2_zero, vec2_one]
  change _ % 2 ^ 1 = _
  rw [Nat.pow_one, bitAt]

/-- Index `1` of a unary constant environment extended by one value. -/
theorem consEnv_const_one (v u : Nat) : consEnv v (fun _ : Fin 1 => u) 1 = u := rfl

/-- Index `2` of a unary constant environment extended by two values. -/
theorem consEnv_consEnv_const_two (a b u : Nat) :
    consEnv a (consEnv b (fun _ : Fin 1 => u)) 2 = u := rfl

/-- Matrix of the explicit-function lower-bound sentence in context `(x, u)` with
`u = pairNat N C`: if the code `C` respects the size bound `sizeBd N`, then the circuit `C` errs
against `f` on the input `x`. -/
def circuitLBBody (f sizeBd : PV1Func false 1) : BussForm 2 :=
  .impl (.le (sndT (.var 1)) (app1T sizeBd (fstT (.var 1))))
    (.neg (.eq (circT (sndT (.var 1)) (.var 0)) (app1T f (.var 0))))

/-- **Explicit-function circuit lower-bound sentence** in the single free variable
`u = pairNat N C`: there is an input `x ≤ N` on which the circuit coded by `C` (if `C ≤ sizeBd N`)
differs from the `PV₁` function `f`.  Its universal closure is a `∀Σ₁ᵇ` sentence. -/
def circuitLBForm (f sizeBd : PV1Func false 1) : BussForm 1 :=
  .exB (fstT (.var 0)) (circuitLBBody f sizeBd)

/-- The matrix of `circuitLBForm` is sharply bounded (in fact quantifier-free). -/
theorem circuitLBBody_isSigma0b (f sizeBd : PV1Func false 1) :
    IsSigma0b (circuitLBBody f sizeBd) = true := rfl

/-- The matrix of `circuitLBForm` is `Σ₁ᵇ`. -/
theorem circuitLBBody_isSigma1b (f sizeBd : PV1Func false 1) :
    IsSigma1b (circuitLBBody f sizeBd) = true := rfl

/-- `circuitLBForm` is a `Σ₁ᵇ` formula. -/
theorem circuitLBForm_isSigma1b (f sizeBd : PV1Func false 1) :
    IsSigma1b (circuitLBForm f sizeBd) = true := rfl

/-- Standard-model meaning of the matrix of `circuitLBForm`. -/
theorem sat_circuitLBBody_iff (f sizeBd : PV1Func false 1) (x N C : Nat) :
    Sat (consEnv x (fun _ => pairNat N C)) (circuitLBBody f sizeBd) ↔
      (C ≤ evalPV1Pure sizeBd (fun _ => N) →
        evalCircuitNat C x ≠ evalPV1Pure f (fun _ => x)) := by
  simp only [circuitLBBody, Sat, evalTermPure_sndT, evalTermPure_fstT, evalTermPure_app1T,
    evalTermPure_circT, evalTermPure_var, consEnv_zero, consEnv_const_one, fstNat_pairNat,
    sndNat_pairNat, ne_eq]

/-- Standard-model meaning of `circuitLBForm`: some input `x ≤ N` defeats the circuit `C`. -/
theorem sat_circuitLBForm_iff (f sizeBd : PV1Func false 1) (N C : Nat) :
    Sat (fun _ => pairNat N C) (circuitLBForm f sizeBd) ↔
      ∃ x : Nat, x ≤ N ∧ (C ≤ evalPV1Pure sizeBd (fun _ => N) →
        evalCircuitNat C x ≠ evalPV1Pure f (fun _ => x)) := by
  simp only [circuitLBForm, Sat, evalTermPure_fstT, evalTermPure_var, fstNat_pairNat,
    sat_circuitLBBody_iff]

/-- Semantic error predicate for an `NP` language with verifier `ver` and witness bound `W`:
either the circuit `C` accepts `x` although no witness `z ≤ W` verifies `x`, or `C` rejects `x`
although `w ≤ W` is a verified witness. -/
def NPCircuitError (ver : Nat → Nat → Nat) (W C x w : Nat) : Prop :=
  (evalCircuitNat C x ≠ 0 ∧ ∀ z : Nat, z ≤ W → ver x z = 0) ∨
  (evalCircuitNat C x = 0 ∧ w ≤ W ∧ ver x w ≠ 0)

/-- Sharply bounded matrix of the `NP`-language lower-bound sentence in context `(z, y, u)` with
`y = pairNat x w` and `u = pairNat N C`: if `C ≤ sizeBd N` then `x ≤ N` and either `C` accepts `x`
while the challenge witness `z` fails, or `C` rejects `x` while `w` is a verified witness. -/
def satCircuitLBMatrix (ver : PV1Func false 2) (witBd sizeBd : PV1Func false 1) : BussForm 3 :=
  .impl (.le (sndT (.var 2)) (app1T sizeBd (fstT (.var 2))))
    (.conj (.le (fstT (.var 1)) (fstT (.var 2)))
      (.disj
        (.conj (.neg (.eq (circT (sndT (.var 2)) (fstT (.var 1))) zeroTerm))
          (.eq (app2T ver (fstT (.var 1)) (.var 0)) zeroTerm))
        (.conj (.eq (circT (sndT (.var 2)) (fstT (.var 1))) zeroTerm)
          (.conj (.le (sndT (.var 1)) (app1T witBd (fstT (.var 2))))
            (.neg (.eq (app2T ver (fstT (.var 1)) (sndT (.var 1))) zeroTerm))))))

/-- Bound on the existential variable `y = pairNat x w` of `satCircuitLBForm`. -/
def satCircuitLBExBound (witBd : PV1Func false 1) : PV1Term false 1 :=
  app2T pairPV1Func (fstT (.var 0)) (app1T witBd (fstT (.var 0)))

/-- Bound on the universal challenge witness `z` of `satCircuitLBForm`. -/
def satCircuitLBAllBound (witBd : PV1Func false 1) : PV1Term false 2 :=
  app1T witBd (fstT (.var 1))

/-- **`NP`-language circuit lower-bound sentence** (`∀∃∀` after universal closure) in the single
free variable `u = pairNat N C`, for the language `{x | ∃ w ≤ witBd N, ver x w ≠ 0}`: there are an
instance `x ≤ N` and a candidate witness `w` such that for every challenge `z ≤ witBd N` the
circuit `C` (if `C ≤ sizeBd N`) is wrong on `x`.  With `ver := evalCircuitPV1` this is the
lower-bound sentence for circuit satisfiability. -/
def satCircuitLBForm (ver : PV1Func false 2) (witBd sizeBd : PV1Func false 1) : BussForm 1 :=
  .exB (satCircuitLBExBound witBd)
    (.allB (satCircuitLBAllBound witBd) (satCircuitLBMatrix ver witBd sizeBd))

/-- The matrix of `satCircuitLBForm` is sharply bounded. -/
theorem satCircuitLBMatrix_isSigma0b (ver : PV1Func false 2) (witBd sizeBd : PV1Func false 1) :
    IsSigma0b (satCircuitLBMatrix ver witBd sizeBd) = true := rfl

/-- Standard-model meaning of the matrix of `satCircuitLBForm`. -/
theorem sat_satCircuitLBMatrix_iff (ver : PV1Func false 2) (witBd sizeBd : PV1Func false 1)
    (z y N C : Nat) :
    Sat (consEnv z (consEnv y (fun _ => pairNat N C))) (satCircuitLBMatrix ver witBd sizeBd) ↔
      (C ≤ evalPV1Pure sizeBd (fun _ => N) →
        fstNat y ≤ N ∧
        ((evalCircuitNat C (fstNat y) ≠ 0 ∧ evalPV1Pure ver (vec2 (fstNat y) z) = 0) ∨
          (evalCircuitNat C (fstNat y) = 0 ∧ sndNat y ≤ evalPV1Pure witBd (fun _ => N) ∧
            evalPV1Pure ver (vec2 (fstNat y) (sndNat y)) ≠ 0))) := by
  have hz : evalTermPure (consEnv z (consEnv y (fun _ => pairNat N C)))
      (zeroTerm : PV1Term false 3) = 0 := rfl
  simp only [satCircuitLBMatrix, Sat, evalTermPure_sndT, evalTermPure_fstT, evalTermPure_app1T,
    evalTermPure_app2T, evalTermPure_circT, evalTermPure_var, consEnv_zero, consEnv_consEnv_one,
    consEnv_consEnv_const_two, fstNat_pairNat, sndNat_pairNat, hz, ne_eq]

/-- If every challenge `z ≤ W` yields one of the two error disjuncts, the circuit genuinely errs
on `x` in the sense of `NPCircuitError`. -/
theorem npCircuitError_of_forall_challenges (ver : Nat → Nat → Nat) (W C x w : Nat)
    (h : ∀ z : Nat, z ≤ W →
      (evalCircuitNat C x ≠ 0 ∧ ver x z = 0) ∨ (evalCircuitNat C x = 0 ∧ w ≤ W ∧ ver x w ≠ 0)) :
    NPCircuitError ver W C x w := by
  by_cases hc : evalCircuitNat C x = 0
  · rcases h 0 (Nat.zero_le W) with ⟨h1, _⟩ | h2
    · exact absurd hc h1
    · exact Or.inr h2
  · refine Or.inl ⟨hc, fun z hz => ?_⟩
    rcases h z hz with ⟨_, h1⟩ | ⟨h2, _⟩
    · exact h1
    · exact absurd h2 hc

/-- The binary function computed by a `PV₁` verifier. -/
def verFn (ver : PV1Func false 2) : Nat → Nat → Nat :=
  fun a b => evalPV1Pure ver (vec2 a b)

/-- The existential bound of `satCircuitLBForm` evaluates to `pairNat N (witBd N)`. -/
theorem evalTermPure_satCircuitLBExBound (witBd : PV1Func false 1) (N C : Nat) :
    evalTermPure (fun _ => pairNat N C) (satCircuitLBExBound witBd) =
      pairNat N (evalPV1Pure witBd (fun _ => N)) := by
  simp only [satCircuitLBExBound, evalTermPure_app2T, evalPV1Pure_pairPV1Func, vec2_zero,
    vec2_one, evalTermPure_fstT, evalTermPure_app1T, evalTermPure_var, fstNat_pairNat]

/-- The universal bound of `satCircuitLBForm` evaluates to the witness bound `witBd N`. -/
theorem evalTermPure_satCircuitLBAllBound (witBd : PV1Func false 1) (y N C : Nat) :
    evalTermPure (consEnv y (fun _ => pairNat N C)) (satCircuitLBAllBound witBd) =
      evalPV1Pure witBd (fun _ => N) := by
  simp only [satCircuitLBAllBound, evalTermPure_app1T, evalTermPure_fstT, evalTermPure_var,
    consEnv_const_one, fstNat_pairNat]

/-- A candidate `y = pairNat x w` that survives every challenge of the universal quantifier of
`satCircuitLBForm` exhibits a genuine error of the circuit `C` on the instance `x ≤ N`. -/
theorem npCircuitError_of_sat_matrix (ver : PV1Func false 2) (witBd sizeBd : PV1Func false 1)
    (y N C : Nat) (hC : C ≤ evalPV1Pure sizeBd (fun _ => N))
    (h : ∀ z : Nat,
      z ≤ evalTermPure (consEnv y (fun _ => pairNat N C)) (satCircuitLBAllBound witBd) →
      Sat (consEnv z (consEnv y (fun _ => pairNat N C))) (satCircuitLBMatrix ver witBd sizeBd)) :
    fstNat y ≤ N ∧
      NPCircuitError (verFn ver) (evalPV1Pure witBd (fun _ => N)) C (fstNat y) (sndNat y) := by
  rw [evalTermPure_satCircuitLBAllBound] at h
  have hz := fun z hz => (sat_satCircuitLBMatrix_iff ver witBd sizeBd z y N C).mp (h z hz) hC
  exact ⟨(hz 0 (Nat.zero_le _)).1,
    npCircuitError_of_forall_challenges (verFn ver) _ C _ _ fun z hzle => (hz z hzle).2⟩

/-- The equal-width pairing function is monotone in both arguments. -/
theorem pairNat_mono {a a' b b' : Nat} (ha : a ≤ a') (hb : b ≤ b') :
    pairNat a b ≤ pairNat a' b' := by
  have hL : bitLen (max a b) ≤ bitLen (max a' b') := bitLen_mono (max_le_max ha hb)
  rcases Nat.eq_or_lt_of_le hL with heq | hlt
  · unfold pairNat
    dsimp only
    rw [heq]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_left ha _)) hb
  · have h1 : pairNat a b < 2 ^ (2 * bitLen (max a b) + 1) := by
      have h := lt_two_pow_bitLen (pairNat a b)
      rwa [bitLen_pairNat] at h
    have h2 : 2 ^ (2 * bitLen (max a b) + 1) ≤ 2 ^ (2 * bitLen (max a' b')) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ (2 * bitLen (max a' b')) ≤ pairNat a' b' := by
      unfold pairNat
      dsimp only
      rw [Nat.two_mul, Nat.pow_add]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    omega

/-- **Adequacy of the `NP`-language sentence.**  `satCircuitLBForm ver witBd sizeBd` holds at
`u = pairNat N C` exactly when the circuit `C`, if within the size bound, genuinely errs on the
`NP` language at some instance `x ≤ N`. -/
theorem sat_satCircuitLBForm_iff (ver : PV1Func false 2) (witBd sizeBd : PV1Func false 1)
    (N C : Nat) :
    Sat (fun _ => pairNat N C) (satCircuitLBForm ver witBd sizeBd) ↔
      (C ≤ evalPV1Pure sizeBd (fun _ => N) →
        ∃ x w : Nat, x ≤ N ∧
          NPCircuitError (verFn ver) (evalPV1Pure witBd (fun _ => N)) C x w) := by
  simp only [satCircuitLBForm, Sat, evalTermPure_satCircuitLBExBound]
  constructor
  · rintro ⟨y, _, hall⟩ hC
    have h := npCircuitError_of_sat_matrix ver witBd sizeBd y N C hC hall
    exact ⟨fstNat y, sndNat y, h.1, h.2⟩
  · intro h
    by_cases hC : C ≤ evalPV1Pure sizeBd (fun _ => N)
    · obtain ⟨x, w, hx, herr⟩ := h hC
      rcases herr with ⟨hne, hall⟩ | ⟨h0, hw, hver⟩
      · refine ⟨pairNat x 0, pairNat_mono hx (Nat.zero_le _), fun z hz => ?_⟩
        rw [evalTermPure_satCircuitLBAllBound] at hz
        refine (sat_satCircuitLBMatrix_iff ver witBd sizeBd z _ N C).mpr fun _ => ?_
        rw [fstNat_pairNat]
        exact ⟨hx, Or.inl ⟨hne, hall z hz⟩⟩
      · refine ⟨pairNat x w, pairNat_mono hx hw, fun z _ => ?_⟩
        refine (sat_satCircuitLBMatrix_iff ver witBd sizeBd z _ N C).mpr fun _ => ?_
        rw [fstNat_pairNat, sndNat_pairNat]
        exact ⟨hx, Or.inr ⟨h0, hw, hver⟩⟩
    · refine ⟨0, Nat.zero_le _, fun z _ => ?_⟩
      exact (sat_satCircuitLBMatrix_iff ver witBd sizeBd z _ N C).mpr fun hC' => absurd hC' hC

/-! ## Section 3: Witnessing Turns `S¹₂` Proofs into Refuters, and the Refuter Game -/

/-- `r` is a uniform refuter for the target `f` against circuits of code `≤ sizeBd N`: on every
such circuit `C` it returns an input `≤ N` on which `C` differs from `f`. -/
def IsCircuitRefuter (f sizeBd : Nat → Nat) (r : Nat → Nat → Nat) : Prop :=
  ∀ N C : Nat, C ≤ sizeBd N → r N C ≤ N ∧ evalCircuitNat C (r N C) ≠ f (r N C)

/-- `R` is a list refuter for `f` against circuits of code `≤ sizeBd N`: on every such circuit it
returns a finite candidate list containing an input `≤ N` on which the circuit differs from `f`. -/
def IsListRefuter (f sizeBd : Nat → Nat) (R : Nat → Nat → List Nat) : Prop :=
  ∀ N C : Nat, C ≤ sizeBd N → ∃ x ∈ R N C, x ≤ N ∧ evalCircuitNat C x ≠ f x

/-- Every single-point refuter is a list refuter with singleton candidate lists. -/
theorem IsCircuitRefuter.toList {f sizeBd : Nat → Nat} {r : Nat → Nat → Nat}
    (h : IsCircuitRefuter f sizeBd r) : IsListRefuter f sizeBd (fun N C => [r N C]) :=
  fun N C hC => ⟨r N C, List.mem_singleton.mpr rfl, h N C hC⟩

/-- **Refuter test of the circuit refutation game:** query the hidden function `g` on the
candidate inputs `xs` and report whether the circuit `C` disagrees with `g` on one of them. -/
def refuterTest (g : Nat → Nat) (C : Nat) (xs : List Nat) : Bool :=
  xs.any (fun x => decide (evalCircuitNat C x ≠ g x))

/-- The refuter test accepts exactly when some candidate input separates `C` from `g`. -/
theorem refuterTest_eq_true_iff (g : Nat → Nat) (C : Nat) (xs : List Nat) :
    refuterTest g C xs = true ↔ ∃ x ∈ xs, evalCircuitNat C x ≠ g x := by
  simp only [refuterTest, List.any_eq_true, decide_eq_true_eq]

/-- The refuter test rejects exactly when `g` agrees with `C` on every candidate input: surviving
`k` queries pins the hidden function on all `k` queried points. -/
theorem refuterTest_eq_false_iff (g : Nat → Nat) (C : Nat) (xs : List Nat) :
    refuterTest g C xs = false ↔ ∀ x ∈ xs, g x = evalCircuitNat C x := by
  rw [← Bool.not_eq_true, refuterTest_eq_true_iff]
  constructor
  · intro h x hx
    by_cases he : evalCircuitNat C x = g x
    · exact he.symm
    · exact absurd ⟨x, hx, he⟩ h
  · rintro h ⟨x, hx, hne⟩
    exact hne (h x hx).symm

/-- The refuter test never fires on the function computed by the circuit itself. -/
theorem refuterTest_rejects_circuit (C : Nat) (xs : List Nat) :
    refuterTest (evalCircuitNat C) C xs = false :=
  (refuterTest_eq_false_iff _ C xs).mpr fun _ _ => rfl

/-- **Circuit refutation game.**  A list refuter for `f` yields a test that, given any small
circuit `C`, accepts the target `f` and rejects the function computed by `C`, using only the
queries in the candidate list: `f` is separated from every function computed by a small circuit
with distinguishing advantage `1`. -/
theorem circuit_refuter_game {f sizeBd : Nat → Nat} {R : Nat → Nat → List Nat}
    (hR : IsListRefuter f sizeBd R) (N C : Nat) (hC : C ≤ sizeBd N) :
    refuterTest f C (R N C) = true ∧ refuterTest (evalCircuitNat C) C (R N C) = false := by
  refine ⟨(refuterTest_eq_true_iff f C _).mpr ?_, refuterTest_rejects_circuit C _⟩
  obtain ⟨x, hx, _, hne⟩ := hR N C hC
  exact ⟨x, hx, hne⟩

/-- **Circuit refutation game** for the target `f` at size bound `sizeBd`: a strategy proposing,
for every circuit `C` and input bound `N`, finitely many candidate inputs, one of which separates
`C` from `f` whenever `C` is within the size bound. -/
structure CircuitRefuterGame (f sizeBd : Nat → Nat) where
  -- Candidate inputs proposed against the circuit `C` at input bound `N`.
  candidates : Nat → Nat → List Nat
  -- Some candidate `≤ N` separates every circuit within the size bound from `f`.
  sound : IsListRefuter f sizeBd candidates

/-- A winning strategy of the circuit refutation game separates the target from the function
computed by any circuit within the size bound, using only the candidate queries. -/
theorem CircuitRefuterGame.separates {f sizeBd : Nat → Nat} (G : CircuitRefuterGame f sizeBd)
    (N C : Nat) (hC : C ≤ sizeBd N) :
    refuterTest f C (G.candidates N C) = true ∧
    refuterTest (evalCircuitNat C) C (G.candidates N C) = false :=
  circuit_refuter_game G.sound N C hC

/-- **Buss witnessing for circuit lower bounds (`S¹₂` → `PV₁` refuter):** every `S¹₂` proof of
`circuitLBForm f sizeBd` yields a `PV₁` function refuting every circuit within the size bound,
and that function is computed by a polynomial-time clocked `BinaryMachine` transducer. -/
theorem s12_circuit_lb_extracts_refuter {f sizeBd : PV1Func false 1}
    (π : S12Proof [] [circuitLBForm f sizeBd]) :
    ∃ r : PV1Func false 1,
      IsCircuitRefuter (fun x => evalPV1Pure f (fun _ => x))
        (fun N => evalPV1Pure sizeBd (fun _ => N))
        (fun N C => evalPV1Pure r (fun _ => pairNat N C)) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn
        (fun w : List Bool => PNP.WindowCollapseAndMetaComplexity.natToBits
          (evalPV1Pure r (fun _ => PNP.HeytingRefutationLattice.bitsToNat w))) := by
  obtain ⟨t, ht⟩ := s12_witnessing_extracts_pv1 (circuitLBBody_isSigma1b f sizeBd) π
  refine ⟨t.toFunc, fun N C hC => ?_, pv1_unary_to_bmPolyTimeFn t.toFunc⟩
  have h := ht (fun _ => pairNat N C)
  rw [evalTermPure_fstT, evalTermPure_var, fstNat_pairNat] at h
  simp only [evalPV1Pure_termToFunc]
  exact ⟨h.1, (sat_circuitLBBody_iff f sizeBd _ N C).mp h.2 hC⟩

/-- Every `S¹₂` proof of `circuitLBForm f sizeBd` yields a winning single-candidate strategy of the
circuit refutation game whose candidate is computed by a `PV₁` function. -/
theorem s12_circuit_lb_yields_refuter_game {f sizeBd : PV1Func false 1}
    (π : S12Proof [] [circuitLBForm f sizeBd]) :
    ∃ (r : PV1Func false 1)
      (G : CircuitRefuterGame (fun x => evalPV1Pure f (fun _ => x))
        (fun N => evalPV1Pure sizeBd (fun _ => N))),
      ∀ N C : Nat, G.candidates N C = [evalPV1Pure r (fun _ => pairNat N C)] := by
  obtain ⟨r, hr, _⟩ := s12_circuit_lb_extracts_refuter π
  exact ⟨r, ⟨_, hr.toList⟩, fun _ _ => rfl⟩

/-- Intuitionistic variant: every `IS¹₂` proof of `circuitLBForm f sizeBd` yields the same kind of
`PV₁` refuter. -/
theorem is12_circuit_lb_extracts_refuter {f sizeBd : PV1Func false 1}
    (π : IS12Proof [] (circuitLBForm f sizeBd)) :
    ∃ r : PV1Func false 1,
      IsCircuitRefuter (fun x => evalPV1Pure f (fun _ => x))
        (fun N => evalPV1Pure sizeBd (fun _ => N))
        (fun N C => evalPV1Pure r (fun _ => pairNat N C)) := by
  obtain ⟨r, hr, _⟩ := s12_circuit_lb_extracts_refuter (is12_to_s12 π)
  exact ⟨r, hr⟩

/-- **No uniform refuter, no proof.**  If no `PV₁` function refutes all small circuits against
`f`, then `S¹₂` does not prove `circuitLBForm f sizeBd`. -/
theorem s12_cannot_prove_circuit_lb_without_refuter {f sizeBd : PV1Func false 1}
    (hno : ¬ ∃ r : PV1Func false 1,
      IsCircuitRefuter (fun x => evalPV1Pure f (fun _ => x))
        (fun N => evalPV1Pure sizeBd (fun _ => N))
        (fun N C => evalPV1Pure r (fun _ => pairNat N C))) :
    ¬ S12Proof [] [circuitLBForm f sizeBd] := fun π =>
  hno (by obtain ⟨r, hr, _⟩ := s12_circuit_lb_extracts_refuter π; exact ⟨r, hr⟩)

/-! ## Section 4: Relativized Lower-Bound Sentences and the Locality Barrier -/

open PNP.RelativizedBoundedArithmetic

/-- Relativized term for the value of circuit code `c` on input `x`. -/
def relCircT {ctx : Nat} (c x : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel evalCircuitPV1) (relVec2 c x)

/-- Relativized term for the oracle bit `min (α x) 1`. -/
def relOracleBitT {ctx : Nat} (x : RelPV1Term ctx) : RelPV1Term ctx :=
  relOracleTerm relOneTerm x

/-- Relativized variables evaluate to their environment entry. -/
theorem evalRelTerm_var (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (i : Fin ctx) :
    evalRelTerm α ρ (.var i) = ρ i := rfl

/-- Evaluation of `relCircT`: the lifted `PV₁` evaluator ignores the oracle. -/
theorem evalRelTerm_relCircT (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (c x : RelPV1Term ctx) :
    evalRelTerm α ρ (relCircT c x) =
      evalCircuitNat (evalRelTerm α ρ c) (evalRelTerm α ρ x) := by
  change evalRelPV1 α (liftPureToRel evalCircuitPV1)
    (fun j => evalRelTerm α ρ (relVec2 c x j)) = _
  rw [evalRelPV1_liftPure, evalPV1Pure_evalCircuitPV1]
  rfl

/-- Evaluation of `relOracleBitT`. -/
theorem evalRelTerm_relOracleBitT (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (x : RelPV1Term ctx) :
    evalRelTerm α ρ (relOracleBitT x) = Nat.min (α (evalRelTerm α ρ x)) 1 := rfl

/-- Error clause in context `(x, N, C)`: the circuit `C` differs from the oracle bit at `x`. -/
def relErrBody : RelBussForm 3 :=
  .neg (.eq (relCircT (.var 2) (.var 0)) (relOracleBitT (.var 0)))

/-- Matrix of the relativized lower-bound sentence: the escape clause holds or `C` errs at `x`. -/
def relCircuitLBBody (esc : RelBussForm 3) : RelBussForm 3 :=
  .disj esc relErrBody

/-- **Relativized circuit lower-bound sentence** in context `(N, C)`: there is `x ≤ N` such that
either the escape clause `esc (x, N, C)` holds (the hardness premise fails, or `C` is too large)
or the circuit `C` differs from the oracle `α` at `x`.  For `esc ∈ Σ₁ᵇ(α)` its universal closure is
a `∀Σ₁ᵇ(α)` sentence. -/
def relCircuitLBForm (esc : RelBussForm 3) : RelBussForm 2 :=
  .exB (.var 0) (relCircuitLBBody esc)

/-- The matrix of `relCircuitLBForm esc` is `Σ₁ᵇ(α)` whenever `esc` is. -/
theorem relCircuitLBBody_isRelSigma1b {esc : RelBussForm 3} (h : IsRelSigma1b esc = true) :
    IsRelSigma1b (relCircuitLBBody esc) = true := by
  change (IsRelSigma1b esc && true) = true
  rw [h]; rfl

/-- Standard-model meaning of the matrix of `relCircuitLBForm`. -/
theorem relSat_relCircuitLBBody_iff (α : Oracle) (esc : RelBussForm 3) (ρ : Fin 3 → Nat) :
    RelSat α ρ (relCircuitLBBody esc) ↔
      (RelSat α ρ esc ∨ evalCircuitNat (ρ 2) (ρ 0) ≠ Nat.min (α (ρ 0)) 1) := by
  simp only [relCircuitLBBody, relErrBody, RelSat, evalRelTerm_relCircT,
    evalRelTerm_relOracleBitT, evalRelTerm_var, ne_eq]

/-- The oracle computed by the circuit code `C`. -/
def circuitOracle (C : Nat) : Oracle :=
  fun x => evalCircuitNat C x

/-- Truncating a circuit oracle to one bit changes nothing. -/
theorem min_circuitOracle (C x : Nat) : Nat.min (circuitOracle C x) 1 = evalCircuitNat C x :=
  Nat.min_eq_left (evalCircuitNat_le_one C x)

/-- **Relativized Buss witnessing for circuit lower bounds:** every `S¹₂(α)` proof of
`relCircuitLBForm esc` yields a `PV₁(α)` function `w` that, for every oracle `α` and all `(N, C)`,
returns a point `≤ N` at which the escape clause holds or `C` differs from `α`, using a number of
oracle queries polynomial in the bit-lengths of `N` and `C`. -/
theorem s12Alpha_circuit_lb_extracts_query_refuter {esc : RelBussForm 3}
    (hesc : IsRelSigma1b esc = true) (π : S12AlphaProof 2 [] [relCircuitLBForm esc]) :
    ∃ (w : RelPV1Func 2) (c d : Nat),
      (∀ (α : Oracle) (ρ : Fin 2 → Nat),
        evalRelPV1 α w ρ ≤ ρ 0 ∧
        (RelSat α (consEnv (evalRelPV1 α w ρ) ρ) esc ∨
          evalCircuitNat (ρ 1) (evalRelPV1 α w ρ) ≠ Nat.min (α (evalRelPV1 α w ρ)) 1)) ∧
      (∀ (α : Oracle) (ρ : Fin 2 → Nat),
        (evalRelPV1WithQueries w α ρ).2.length ≤ c * (maxBitLen ρ + 2) ^ d) := by
  obtain ⟨w, hw, c, d, hq⟩ := s12Alpha_sigma1b_witnessing_relPV1 (.var 0)
    (relCircuitLBBody esc) (relCircuitLBBody_isRelSigma1b hesc) π
  refine ⟨w, c, d, fun α ρ => ⟨(hw α ρ).1, ?_⟩, hq⟩
  exact (relSat_relCircuitLBBody_iff α esc _).mp (hw α ρ).2

/-- The point returned by the refuter `w` when run on `(N, C) = ρ` against the oracle computed by
the circuit `C` itself. -/
def selfRunPoint (w : RelPV1Func 2) (ρ : Fin 2 → Nat) : Nat :=
  evalRelPV1 (circuitOracle (ρ 1)) w ρ

/-- The window exposed by that run: the returned point together with every queried point. -/
def selfRunWindow (w : RelPV1Func 2) (ρ : Fin 2 → Nat) : List Nat :=
  selfRunPoint w ρ :: (evalRelPV1WithQueries w (circuitOracle (ρ 1)) ρ).2

/-- **Relativized locality barrier (window theorem).**  From any `S¹₂(α)` proof of a relativized
lower-bound sentence with `Σ₁ᵇ(α)` escape clause one extracts a `PV₁(α)` refuter `w` and a
polynomial `c * (m + 2) ^ d` such that for every `(N, C)`: running `w` against the oracle computed
by `C` exposes a window of at most `c * (maxBitLen (N, C) + 2) ^ d + 1` points, and *every* oracle
agreeing with `C` on that window satisfies the escape clause at the returned point.  A provable
lower bound for `α` therefore never applies to an oracle that merely looks like a small circuit on
polynomially many points. -/
theorem rel_circuit_lb_window_barrier {esc : RelBussForm 3}
    (hesc : IsRelSigma1b esc = true) (π : S12AlphaProof 2 [] [relCircuitLBForm esc]) :
    ∃ (w : RelPV1Func 2) (c d : Nat), ∀ ρ : Fin 2 → Nat,
      selfRunPoint w ρ ≤ ρ 0 ∧
      (selfRunWindow w ρ).length ≤ c * (maxBitLen ρ + 2) ^ d + 1 ∧
      ∀ β : Oracle, (∀ q ∈ selfRunWindow w ρ, β q = circuitOracle (ρ 1) q) →
        RelSat β (consEnv (selfRunPoint w ρ) ρ) esc := by
  obtain ⟨w, c, d, hsound, hq⟩ := s12Alpha_circuit_lb_extracts_query_refuter hesc π
  refine ⟨w, c, d, fun ρ => ⟨(hsound _ ρ).1, ?_, fun β hagree => ?_⟩⟩
  · simpa only [selfRunWindow, List.length_cons] using Nat.succ_le_succ (hq (circuitOracle (ρ 1)) ρ)
  · have hloc : evalRelPV1WithQueries w (circuitOracle (ρ 1)) ρ = evalRelPV1WithQueries w β ρ :=
      relPV1_oracle_locality w (circuitOracle (ρ 1)) β ρ fun q hqm =>
        (hagree q (List.mem_cons_of_mem _ hqm)).symm
    have hpt : evalRelPV1 β w ρ = selfRunPoint w ρ := (congrArg Prod.fst hloc).symm
    have hres := (hsound β ρ).2
    rw [hpt] at hres
    rcases hres with hescβ | herr
    · exact hescβ
    · exact absurd (by rw [hagree _ List.mem_cons_self, min_circuitOracle]) herr

/-- A `Σ₁ᵇ(α)` escape clause is *avoidable* when no polynomial window forces it: for every
polynomial `c * (m + 2) ^ d` there is a pair `(N, C)` such that every window `Q` of at most
`c * (maxBitLen (N, C) + 2) ^ d + 1` points admits an oracle that agrees with the circuit `C` on
`Q` and violates the escape clause at every point `x ≤ N`. -/
def EscapeAvoidable (esc : RelBussForm 3) : Prop :=
  ∀ c d : Nat, ∃ ρ : Fin 2 → Nat, ∀ Q : List Nat, Q.length ≤ c * (maxBitLen ρ + 2) ^ d + 1 →
    ∃ β : Oracle, (∀ q ∈ Q, β q = circuitOracle (ρ 1) q) ∧
      ∀ x : Nat, x ≤ ρ 0 → ¬ RelSat β (consEnv x ρ) esc

/-- **Unconditional relativized unprovability (no cryptographic assumption).**  `S¹₂(α)` proves no
circuit lower bound for the oracle `α` whose escape clause is avoidable, i.e. no lower bound
derived from a premise that polynomially many oracle values cannot refute on oracles that locally
look like a small circuit. -/
theorem razborov_unconditional_relativized_s12Alpha_unprovability {esc : RelBussForm 3}
    (hesc : IsRelSigma1b esc = true) (hav : EscapeAvoidable esc) :
    ¬ Nonempty (S12AlphaProof 2 [] [relCircuitLBForm esc]) := by
  rintro ⟨π⟩
  obtain ⟨w, c, d, hwin⟩ := rel_circuit_lb_window_barrier hesc π
  obtain ⟨ρ, hρ⟩ := hav c d
  obtain ⟨hle, hlen, hforce⟩ := hwin ρ
  obtain ⟨β, hagree, hno⟩ := hρ (selfRunWindow w ρ) hlen
  exact hno _ hle (hforce β hagree)

/-- The same barrier for the quantifier-free and the sequent-style `PV₁(α)` calculi, which embed
into `S¹₂(α)`. -/
theorem relativized_pv1Alpha_unprovability {esc : RelBussForm 3}
    (hesc : IsRelSigma1b esc = true) (hav : EscapeAvoidable esc) :
    ¬ Nonempty (PV1AlphaProof 2 [] [relCircuitLBForm esc]) ∧
    ¬ Nonempty (PV1AlphaSeqProof 2 [] [relCircuitLBForm esc]) :=
  ⟨fun ⟨π⟩ => razborov_unconditional_relativized_s12Alpha_unprovability hesc hav
      ⟨pv1Alpha_to_s12Alpha π⟩,
   fun ⟨π⟩ => razborov_unconditional_relativized_s12Alpha_unprovability hesc hav
      ⟨pv1AlphaSeq_to_s12Alpha π⟩⟩

/-- Size escape clause in context `(x, N, C)`: the code `C` exceeds the size bound `sizeBd N`. -/
def relSizeEscape (sizeBd : PV1Func false 1) : RelBussForm 3 :=
  .neg (.le (.var 2) (.app (liftPureToRel sizeBd) (fun _ => .var 1)))

/-- Standard-model meaning of `relSizeEscape`. -/
theorem relSat_relSizeEscape_iff (α : Oracle) (sizeBd : PV1Func false 1) (ρ : Fin 3 → Nat) :
    RelSat α ρ (relSizeEscape sizeBd) ↔ ¬ ρ 2 ≤ evalPV1Pure sizeBd (fun _ => ρ 1) := by
  have happ : evalRelTerm α ρ (.app (liftPureToRel sizeBd) (fun _ => .var 1)) =
      evalPV1Pure sizeBd (fun _ => ρ 1) := by
    change evalRelPV1 α (liftPureToRel sizeBd) (fun _ => ρ 1) = _
    rw [evalRelPV1_liftPure]
  simp only [relSizeEscape, RelSat, evalRelTerm_var, happ]

/-- `relSizeEscape` is sharply bounded, hence `Σ₁ᵇ(α)`. -/
theorem relSizeEscape_isRelSigma1b (sizeBd : PV1Func false 1) :
    IsRelSigma1b (relSizeEscape sizeBd) = true := rfl

/-- **`S¹₂(α)` does not prove the plain relativized circuit lower bound.**  For every size bound
that admits the three-gate constant-`0` circuit at some `N`, `S¹₂(α)` cannot prove
"every circuit of code `≤ sizeBd N` differs from `α` on some `x ≤ N`": the extracted
polynomial-query refuter, run against the all-zero oracle, finds no error of the constant-`0`
circuit. -/
theorem rel_circuit_lb_unprovable_in_s12Alpha (sizeBd : PV1Func false 1)
    (hsz : ∃ N : Nat, zeroCircuitCode ≤ evalPV1Pure sizeBd (fun _ => N)) :
    ¬ Nonempty (S12AlphaProof 2 [] [relCircuitLBForm (relSizeEscape sizeBd)]) := by
  obtain ⟨N, hN⟩ := hsz
  refine razborov_unconditional_relativized_s12Alpha_unprovability
    (relSizeEscape_isRelSigma1b sizeBd) fun _ _ => ⟨vec2 N zeroCircuitCode, fun _ _ => ?_⟩
  refine ⟨circuitOracle zeroCircuitCode, fun _ _ => rfl, fun x _ hsat => ?_⟩
  exact (relSat_relSizeEscape_iff _ sizeBd _).mp hsat hN

/-- Balance escape clause in context `(x, N, C)`: the oracle takes equal bits on the sibling pair
`{2 ⌊x / 2⌋, 2 ⌊x / 2⌋ + 1}` of `x`.  Its negation, "`α` is balanced on the pair of `x`", is a
local density-`1/2` premise satisfied by the dictator function. -/
def relUnbalancedEscape : RelBussForm 3 :=
  .eq (relOracleBitT (relS1Term (relHalfTerm (.var 0))))
    (relOracleBitT (relS0Term (relHalfTerm (.var 0))))

/-- **`S¹₂(α)` does not prove hardness from pairwise balance.**  Even with the premise that `α` is
balanced on the sibling pair of the witness point, and with any size bound whatsoever, `S¹₂(α)`
cannot prove that every small circuit differs from `α`: the dictator circuit (code `0`) computes
a pairwise balanced function. -/
theorem rel_balanced_premise_circuit_lb_unprovable (sizeBd : PV1Func false 1) :
    ¬ Nonempty (S12AlphaProof 2 []
      [relCircuitLBForm (.disj relUnbalancedEscape (relSizeEscape sizeBd))]) := by
  refine razborov_unconditional_relativized_s12Alpha_unprovability (esc := .disj _ _) rfl
    fun _ _ => ⟨vec2 0 0, fun _ _ => ?_⟩
  refine ⟨circuitOracle 0, fun _ _ => rfl, fun x _ hsat => ?_⟩
  rcases hsat with hbal | hsize
  · simp only [relUnbalancedEscape, RelSat, evalRelTerm_relOracleBitT, evalRelTerm_s1,
      evalRelTerm_s0, evalRelTerm_half, evalRelTerm_var, consEnv_zero] at hbal
    have h1 : circuitOracle 0 (2 * (x / 2) + 1) = 1 := by
      change evalCircuitNat 0 (2 * (x / 2) + 1) = 1
      rw [evalCircuitNat_code_zero]; omega
    have h0 : circuitOracle 0 (2 * (x / 2)) = 0 := by
      change evalCircuitNat 0 (2 * (x / 2)) = 0
      rw [evalCircuitNat_code_zero]; omega
    rw [h1, h0] at hbal
    exact absurd hbal (by decide)
  · exact (relSat_relSizeEscape_iff _ sizeBd _).mp hsize (Nat.zero_le _)

/-! ## Section 5: Natural-Proofs Barrier for Formal Proofs (Pseudorandom Functions) -/

open PNP.NaturalProofsBarrier (TruthTableProperty LargeDensity uniformHits)
open PNP.BoundedArithmeticCollapseCore (S22Proof T12Proof s22_sound s12_to_s22 t12_embeds_into_s22
  IsSigma1bOrPi1b)
open PNP.BoundedArithmeticCollapseKPT (S12KPTProof s12kpt_to_s22)
open PNP.BoundedArithmeticCollapseWitnessing (evalSigma1bOrPi1bBool evalSigma1bOrPi1bBool_iff_sat)
open PNP.HeytingRefutationLattice (bitsToNat)

/-- Oracle reading a truth table given as a word: `x ↦ T[x]` (and `0` beyond the table). -/
def wordOracle (T : List Bool) : Oracle :=
  fun x => if T.getD x false then 1 else 0

/-- Truth table (a word of length `2 ^ n`) of the circuit code `C` on the inputs `x < 2 ^ n`. -/
def codeTable (n C : Nat) : List Bool :=
  (List.range (2 ^ n)).map fun x => decide (evalCircuitNat C x = 1)

/-- `codeTable n C` has length `2 ^ n`. -/
theorem codeTable_length (n C : Nat) : (codeTable n C).length = 2 ^ n := by
  simp only [codeTable, List.length_map, List.length_range]

/-- Reading `codeTable n C` as an oracle recovers the circuit on all inputs `x < 2 ^ n`. -/
theorem wordOracle_codeTable (n C x : Nat) (hx : x < 2 ^ n) :
    wordOracle (codeTable n C) x = evalCircuitNat C x := by
  have hget : (codeTable n C).getD x false = decide (evalCircuitNat C x = 1) := by
    simp [codeTable, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx]
  have hle := evalCircuitNat_le_one C x
  unfold wordOracle
  rw [hget]
  by_cases h : evalCircuitNat C x = 1
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- A word satisfies the pin pattern `pins` on its first `m` positions: every pinned position
`i < m` carries the prescribed bit (positions beyond the word read as `false`). -/
def PinsOK (pins : Nat → Option Bool) (m : Nat) (w : List Bool) : Bool :=
  (List.range m).all fun i => match pins i with
    | none => true
    | some b => w.getD i false == b

/-- Number of pinned positions below `m`. -/
def pinCount (pins : Nat → Option Bool) (m : Nat) : Nat :=
  (List.range m).countP fun i => (pins i).isSome

/-- Test of the first position against the pin pattern. -/
def headPinOK (p : Option Bool) (b0 : Bool) : Bool :=
  match p with
  | none => true
  | some b => b0 == b

/-- `PinsOK` on a nonempty word splits into the first position and the shifted pattern. -/
theorem pinsOK_cons (pins : Nat → Option Bool) (m : Nat) (b0 : Bool) (w : List Bool) :
    PinsOK pins (m + 1) (b0 :: w) =
      (headPinOK (pins 0) b0 && PinsOK (fun i => pins (i + 1)) m w) := by
  unfold PinsOK headPinOK
  rw [List.range_succ_eq_map, List.all_cons, List.all_map]
  rfl

/-- `pinCount` splits into the first position and the shifted pattern. -/
theorem pinCount_succ (pins : Nat → Option Bool) (m : Nat) :
    pinCount pins (m + 1) =
      (if (pins 0).isSome then 1 else 0) + pinCount (fun i => pins (i + 1)) m := by
  unfold pinCount
  rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
  have h : ((fun i => (pins i).isSome) ∘ Nat.succ) = fun i => (pins (i + 1)).isSome := rfl
  rw [h]
  split_ifs <;> simp only [] <;> omega

/-- Counting a conjunction with a constant first factor. -/
theorem countP_and_const (c : Bool) (P : List Bool → Bool) (W : List (List Bool)) :
    W.countP (fun w => c && P w) = if c then W.countP P else 0 := by
  cases c
  · simp
  · simp

/-- **Counting pinned words:** exactly a `2 ^ (-k)` fraction of all words of length `m` satisfy a
pin pattern with `k` pinned positions below `m`. -/
theorem countP_pinsOK (m : Nat) : ∀ pins : Nat → Option Bool,
    (PNP.ConstructiveKarpLipton.wordsOfLen m).countP (PinsOK pins m) * 2 ^ pinCount pins m = 2 ^ m := by
  induction m with
  | zero => intro pins; rfl
  | succ m ih =>
      intro pins
      have hA := ih (fun i => pins (i + 1))
      have hsplit : ∀ b0 : Bool,
          ((PNP.ConstructiveKarpLipton.wordsOfLen m).map (b0 :: ·)).countP (PinsOK pins (m + 1)) =
            if headPinOK (pins 0) b0 then
              (PNP.ConstructiveKarpLipton.wordsOfLen m).countP (PinsOK (fun i => pins (i + 1)) m)
            else 0 := by
        intro b0
        rw [List.countP_map]
        simp only [Function.comp_def, pinsOK_cons]
        exact countP_and_const _ _ _
      rw [PNP.ConstructiveKarpLipton.wordsOfLen, List.countP_append, hsplit, hsplit, pinCount_succ]
      set A := (PNP.ConstructiveKarpLipton.wordsOfLen m).countP (PinsOK (fun i => pins (i + 1)) m)
      have hcnt : ((if headPinOK (pins 0) false = true then A else 0) +
          (if headPinOK (pins 0) true = true then A else 0)) =
          (if (pins 0).isSome = true then A else 2 * A) := by
        cases pins 0 with
        | none => simp only [headPinOK, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]; omega
        | some b => cases b <;> simp [headPinOK]
      rw [hcnt]
      cases (pins 0).isSome
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.zero_add, Nat.mul_assoc, hA, Nat.pow_succ, Nat.mul_comm]
      · simp only [↓reduceIte]
        rw [Nat.pow_add, Nat.pow_one, Nat.mul_left_comm, hA, Nat.pow_succ, Nat.mul_comm]

/-- Pin pattern prescribing the circuit's values on the candidate inputs `xs`. -/
def circuitPins (C : Nat) (xs : List Nat) : Nat → Option Bool :=
  fun i => if i ∈ xs then some (decide (evalCircuitNat C i = 1)) else none

/-- With duplicate-free candidates below `m`, the circuit pin pattern pins exactly `|xs|`
positions. -/
theorem pinCount_circuitPins (C m : Nat) (xs : List Nat) (hnd : xs.Nodup)
    (hxs : ∀ x ∈ xs, x < m) : pinCount (circuitPins C xs) m = xs.length := by
  have hcount : pinCount (circuitPins C xs) m = ((List.range m).filter fun i => decide (i ∈ xs)).length := by
    unfold pinCount circuitPins
    rw [List.countP_eq_length_filter]
    congr 1
    refine List.filter_congr fun i _ => ?_
    by_cases h : i ∈ xs <;> simp [h]
  rw [hcount]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup
    (List.Nodup.filter _ List.nodup_range) hnd).mpr fun a => ?_)
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hxs a h, h⟩⟩

/-- On truth tables, surviving the refuter test is exactly satisfying the circuit pin pattern. -/
theorem refuterTest_eq_false_iff_pinsOK (C m : Nat) (xs : List Nat) (hxs : ∀ x ∈ xs, x < m)
    (T : List Bool) :
    refuterTest (wordOracle T) C xs = false ↔ PinsOK (circuitPins C xs) m T = true := by
  rw [refuterTest_eq_false_iff]
  unfold PinsOK circuitPins
  rw [List.all_eq_true]
  constructor
  · intro h i _
    by_cases hi : i ∈ xs
    · simp only [hi, ↓reduceIte, beq_iff_eq]
      have hx := h i hi
      unfold wordOracle at hx
      cases hT : T.getD i false
      · simp only [hT, Bool.false_eq_true, ↓reduceIte] at hx
        rw [← hx]; decide
      · simp only [hT, ↓reduceIte] at hx
        rw [← hx]; decide
    · simp only [hi, ↓reduceIte]
  · intro h x hx
    have hx' := h x (List.mem_range.mpr (hxs x hx))
    simp only [hx, ↓reduceIte, beq_iff_eq] at hx'
    have hle := evalCircuitNat_le_one C x
    unfold wordOracle
    rw [hx']
    by_cases h1 : evalCircuitNat C x = 1
    · simp [h1]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- **Black-box advantage of the refuter test.**  For `k` distinct candidate inputs below `2 ^ n`,
exactly a `2 ^ (-k)` fraction of all `n`-variable truth tables survive the refuter test against
the circuit `C`.  The test therefore fires on a `1 - 2 ^ (-k)` fraction of uniformly random truth
tables and never on the truth table of `C` itself (`refuterTest_rejects_circuit`). -/
theorem refuterTest_survivor_count (n C : Nat) (xs : List Nat) (hnd : xs.Nodup)
    (hxs : ∀ x ∈ xs, x < 2 ^ n) :
    ((PNP.NaturalProofsBarrier.allTruthTables n).filter
        fun T => !refuterTest (wordOracle T) C xs).length * 2 ^ xs.length = 2 ^ (2 ^ n) := by
  rw [← pinCount_circuitPins C (2 ^ n) xs hnd hxs, ← countP_pinsOK (2 ^ n) (circuitPins C xs),
    ← List.countP_eq_length_filter]
  congr 1
  refine List.countP_congr fun T _ => ?_
  rw [Bool.not_eq_true', ← refuterTest_eq_false_iff_pinsOK C (2 ^ n) xs hxs T]

/-- Binary digit `x` of the number coded by a word is the word's entry `x`. -/
theorem bitAt_bitsToNat : ∀ (T : List Bool) (x : Nat),
    bitAt (bitsToNat T) x = if T.getD x false then 1 else 0
  | [], x => by simp [bitsToNat, bitAt]
  | b :: bs, 0 => by
      simp only [bitsToNat, bitAt, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]
      cases b <;> simp
  | b :: bs, x + 1 => by
      have ih := bitAt_bitsToNat bs x
      have hhalf : ((if b then 1 else 0) + 2 * bitsToNat bs) / 2 = bitsToNat bs := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]; omega
      have key : ((if b then 1 else 0) + 2 * bitsToNat bs) / 2 ^ (x + 1) =
          bitsToNat bs / 2 ^ x := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ x) 2, ← Nat.div_div_eq_div_mul, hhalf]
      simp only [bitsToNat, bitAt, List.getD_cons_succ] at ih ⊢
      rw [key, ih]

/-- Instance number `pairNat (2 ^ n - 1) T` presenting an `n`-variable truth table `T` (a word
read as a binary number) to a first-order premise. -/
def tableInstance (n : Nat) (T : List Bool) : Nat :=
  pairNat (2 ^ n - 1) (bitsToNat T)

/-- Matrix of the truth-table lower-bound sentence in context `(x, u)` with
`u = pairNat (pairNat N T) C`: the premise fails on the instance `pairNat N T`, or `C` exceeds the
size bound, or the circuit `C` differs from binary digit `x` of the truth table `T`. -/
def tableLBBody (premise : BussForm 1) (sizeBd : PV1Func false 1) : BussForm 2 :=
  .disj (.neg (premise.subst (fun _ => fstT (.var 1))))
    (.disj (.neg (.le (sndT (.var 1)) (app1T sizeBd (fstT (fstT (.var 1))))))
      (.neg (.eq (circT (sndT (.var 1)) (.var 0)) (bitT (sndT (fstT (.var 1))) (.var 0)))))

/-- **Generic-function (truth-table) circuit lower-bound sentence** in the single free variable
`u = pairNat (pairNat N T) C`: if the hardness premise holds of the truth table `T` and `C` is
within the size bound, then some `x ≤ N` separates the circuit `C` from `T`.  The function whose
hardness is asserted is a universally quantified first-order object, so the sentence expresses
that the premise is a provably sufficient hardness criterion. -/
def tableLBForm (premise : BussForm 1) (sizeBd : PV1Func false 1) : BussForm 1 :=
  .exB (fstT (fstT (.var 0))) (tableLBBody premise sizeBd)

/-- Standard-model meaning of the matrix of `tableLBForm`. -/
theorem sat_tableLBBody_iff (premise : BussForm 1) (sizeBd : PV1Func false 1) (x N T C : Nat) :
    Sat (consEnv x (fun _ => pairNat (pairNat N T) C)) (tableLBBody premise sizeBd) ↔
      (¬ Sat (fun _ => pairNat N T) premise ∨ ¬ C ≤ evalPV1Pure sizeBd (fun _ => N) ∨
        evalCircuitNat C x ≠ bitAt T x) := by
  simp only [tableLBBody, Sat, sat_subst, evalTermPure_sndT, evalTermPure_fstT,
    evalTermPure_app1T, evalTermPure_circT, evalTermPure_bitT, evalTermPure_var, consEnv_zero,
    consEnv_const_one, fstNat_pairNat, sndNat_pairNat, ne_eq]

/-- **Usefulness from truth.**  If `tableLBForm premise sizeBd` holds for every value of its free
variable (in particular if any sound theory proves it), then the premise fails on the truth table
of every circuit within the size bound. -/
theorem tableLBForm_true_rejects_small_codes (premise : BussForm 1) (sizeBd : PV1Func false 1)
    (htrue : ∀ u : Nat, Sat (fun _ => u) (tableLBForm premise sizeBd))
    (n C : Nat) (hC : C ≤ evalPV1Pure sizeBd (fun _ => 2 ^ n - 1)) :
    ¬ Sat (fun _ => tableInstance n (codeTable n C)) premise := by
  intro hprem
  have h := htrue (pairNat (tableInstance n (codeTable n C)) C)
  simp only [tableLBForm, Sat, evalTermPure_fstT, evalTermPure_var, fstNat_pairNat,
    tableInstance] at h
  obtain ⟨x, hx, hbody⟩ := h
  rcases (sat_tableLBBody_iff premise sizeBd x _ _ C).mp hbody with hnp | hnc | herr
  · exact hnp hprem
  · exact hnc hC
  · have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    rw [bitAt_bitsToNat] at herr
    exact herr (wordOracle_codeTable n C x (by omega)).symm

/-- Truth-table property decided by a sharply bounded first-order premise: polynomial time in the
table length. -/
def tableSigma0bProp (premise : BussForm 1) : TruthTableProperty :=
  fun n T => evalSigma0b (fun _ => tableInstance n T) premise

/-- Truth-table property decided by a `Σ₁ᵇ` first-order premise: one `NP` question about the
table. -/
def tableSigma1bProp (premise : BussForm 1) : TruthTableProperty :=
  fun n T => evalSigma1bOrPi1bBool (fun _ => tableInstance n T) premise

/-- Truth-table property decided by a sharply bounded oracle premise at `N = 2 ^ n - 1`: a number
of oracle queries polynomial in `n`. -/
def relPremiseProp (Φ : RelBussForm 1) : TruthTableProperty :=
  fun n T => relEvalSigma0b (wordOracle T) (fun _ => 2 ^ n - 1) Φ

/-- Sharply bounded table tests are computed by a `PV₁` function, hence by a clocked
`BinaryMachine` transducer in time polynomial in the length of the truth table (the
Razborov–Rudich notion of constructivity). -/
theorem tableSigma0bProp_polytime (premise : BussForm 1) (h0 : IsSigma0b premise = true) :
    ∃ g : PV1Func false 1,
      (∀ (n : Nat) (T : List Bool), evalPV1Pure g (fun _ => tableInstance n T) =
        if tableSigma0bProp premise n T then 1 else 0) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn
        (fun w : List Bool => PNP.WindowCollapseAndMetaComplexity.natToBits
          (evalPV1Pure g (fun _ => bitsToNat w))) :=
  ⟨sigma0bFunc premise, fun _ _ => evalPV1Pure_sigma0bFunc premise h0 _,
    pv1_unary_to_bmPolyTimeFn _⟩

/-- Sharply bounded oracle tests are computed by a `PV₁(α)` function with polynomially many oracle
queries in the bit-length of `N`. -/
theorem relPremiseProp_polyquery (Φ : RelBussForm 1) (h0 : IsRelSigma0b Φ = true) :
    ∃ (g : RelPV1Func 1) (c d : Nat),
      (∀ (n : Nat) (T : List Bool),
        (evalRelPV1 (wordOracle T) g (fun _ => 2 ^ n - 1) = 1 ↔ relPremiseProp Φ n T = true)) ∧
      (∀ (α : Oracle) (ρ : Fin 1 → Nat),
        (evalRelPV1WithQueries g α ρ).2.length ≤ c * (maxBitLen ρ + 2) ^ d) :=
  ⟨relSigma0bFunc Φ, (relQueryPoly (relSigma0bFunc Φ)).coeff, (relQueryPoly (relSigma0bFunc Φ)).deg,
    fun _ _ => ((evalRelPV1_relSigma0bFunc _ _ Φ h0).2).trans
      (relEvalSigma0b_iff_relSat _ _ h0).symm,
    (relPV1_query_count_poly (relSigma0bFunc Φ)).2⟩

/-- Family of circuit codes indexed by keys `k < keyCount n`, all within the size bound at
`N = 2 ^ n - 1`: a candidate pseudorandom function family computed by small circuits. -/
structure CodePRF (sizeBd : Nat → Nat) where
  -- Number of keys on slice `n`.
  keyCount : Nat → Nat
  -- Every slice has at least one key.
  keyCount_pos : ∀ n, 1 ≤ keyCount n
  -- Circuit code of key `k` on slice `n`.
  code : Nat → Nat → Nat
  -- Every keyed circuit respects the size bound.
  code_le : ∀ n k, k < keyCount n → code n k ≤ sizeBd (2 ^ n - 1)

/-- Number of keys of `F` on slice `n` whose truth table is accepted by the test `P`. -/
def codePRFHits {sizeBd : Nat → Nat} (F : CodePRF sizeBd) (P : TruthTableProperty) (n : Nat) :
    Nat :=
  ((List.range (F.keyCount n)).filter fun k => P n (codeTable n (F.code n k))).length

/-- Cross-multiplied discrepancy `|uniformHits * keyCount - prfHits * 2 ^ (2 ^ n)|` between the
acceptance counts of `P` on uniform truth tables and on the family `F`. -/
def codePRFGap {sizeBd : Nat → Nat} (F : CodePRF sizeBd) (P : TruthTableProperty) (n : Nat) :
    Nat :=
  if uniformHits P n * F.keyCount n ≥ codePRFHits F P n * 2 ^ (2 ^ n) then
    uniformHits P n * F.keyCount n - codePRFHits F P n * 2 ^ (2 ^ n)
  else codePRFHits F P n * 2 ^ (2 ^ n) - uniformHits P n * F.keyCount n

/-- The test `D` distinguishes `F` from uniform truth tables on slice `n` with advantage at least
`1 / invDenom n` (stated over `Nat` without division). -/
def DistinguishesCodePRF {sizeBd : Nat → Nat} (F : CodePRF sizeBd) (D : TruthTableProperty)
    (invDenom : Nat → Nat) (n : Nat) : Prop :=
  F.keyCount n * 2 ^ (2 ^ n) ≤ invDenom n * codePRFGap F D n

/-- One-sided break of `F` on slice `n`: the test `D` rejects the truth table of every key while
accepting at least a `1 / invDenom n` fraction of all truth tables. -/
def BreaksCodePRF {sizeBd : Nat → Nat} (F : CodePRF sizeBd) (D : TruthTableProperty)
    (invDenom : Nat → Nat) (n : Nat) : Prop :=
  codePRFHits F D n = 0 ∧ 2 ^ (2 ^ n) ≤ invDenom n * uniformHits D n

/-- **Pseudorandom-function security against a class of tests (two-sided):** no test in the class
distinguishes `F` from uniform truth tables with advantage `1 / invDenom n` on all large `n`. -/
def SecurePRF {sizeBd : Nat → Nat} (F : CodePRF sizeBd) (IsTest : TruthTableProperty → Prop)
    (invDenom : Nat → Nat) : Prop :=
  ∀ D : TruthTableProperty, IsTest D →
    ¬ ∃ n₀ : Nat, ∀ n ≥ n₀, DistinguishesCodePRF F D invDenom n

/-- **One-sided (demi-bit style) security against a class of tests:** no test in the class rejects
every member of `F` while accepting a `1 / invDenom n` fraction of all truth tables on all large
`n`.  This is the appropriate notion for nondeterministic tests, which can always guess a small
circuit and therefore trivially distinguish in the two-sided sense. -/
def DemiSecurePRF {sizeBd : Nat → Nat} (F : CodePRF sizeBd) (IsTest : TruthTableProperty → Prop)
    (invDenom : Nat → Nat) : Prop :=
  ∀ D : TruthTableProperty, IsTest D →
    ¬ ∃ n₀ : Nat, ∀ n ≥ n₀, BreaksCodePRF F D invDenom n

/-- Tests decided by a sharply bounded first-order premise (polynomial time in the table). -/
def IsSigma0bTableTest (D : TruthTableProperty) : Prop :=
  ∃ premise : BussForm 1, IsSigma0b premise = true ∧ D = tableSigma0bProp premise

/-- Tests decided by a `Σ₁ᵇ` first-order premise (one `NP` question about the table). -/
def IsSigma1bTableTest (D : TruthTableProperty) : Prop :=
  ∃ premise : BussForm 1, IsSigma1b premise = true ∧ D = tableSigma1bProp premise

/-- Tests decided by a sharply bounded oracle premise (polynomially many queries in `n`). -/
def IsSigma0bQueryTest (D : TruthTableProperty) : Prop :=
  ∃ Φ : RelBussForm 1, IsRelSigma0b Φ = true ∧ D = relPremiseProp Φ

/-- A test rejecting every keyed truth table has no hits on the family. -/
theorem codePRFHits_eq_zero {sizeBd : Nat → Nat} (F : CodePRF sizeBd) {P : TruthTableProperty}
    {n : Nat} (h : ∀ k : Nat, k < F.keyCount n → P n (codeTable n (F.code n k)) = false) :
    codePRFHits F P n = 0 := by
  unfold codePRFHits
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro k hk
  rw [h k (List.mem_range.mp hk)]
  exact Bool.false_ne_true

/-- **Counting core of the natural-proofs argument:** a one-sided break is a two-sided
distinguisher with the same advantage. -/
theorem BreaksCodePRF.distinguishes {sizeBd : Nat → Nat} {F : CodePRF sizeBd}
    {P : TruthTableProperty} {invDenom : Nat → Nat} {n : Nat}
    (h : BreaksCodePRF F P invDenom n) : DistinguishesCodePRF F P invDenom n := by
  obtain ⟨hz, hL⟩ := h
  unfold DistinguishesCodePRF codePRFGap
  simp only [hz, Nat.zero_mul, ge_iff_le, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  have hmul := Nat.mul_le_mul_right (F.keyCount n) hL
  rw [Nat.mul_comm (2 ^ 2 ^ n), Nat.mul_assoc] at hmul
  exact hmul

/-- Two-sided security implies one-sided security against the same class of tests. -/
theorem SecurePRF.demiSecure {sizeBd : Nat → Nat} {F : CodePRF sizeBd}
    {IsTest : TruthTableProperty → Prop} {invDenom : Nat → Nat}
    (h : SecurePRF F IsTest invDenom) : DemiSecurePRF F IsTest invDenom :=
  fun D hD ⟨n₀, hn₀⟩ => h D hD ⟨n₀, fun n hn => (hn₀ n hn).distinguishes⟩

/-- **Truth-table form: a true hardness criterion with a large decidable premise breaks every
family of small circuits.**  Let `P` be any test that is sound for the premise.  If
`tableLBForm premise sizeBd` holds in the standard model and `P` has density `1 / invDenom n`,
then `P` rejects every member of every family of circuits within the size bound while accepting
a `1 / invDenom n` fraction of all truth tables. -/
theorem tableLB_true_breaks_prf (premise : BussForm 1) (sizeBd : PV1Func false 1)
    (P : TruthTableProperty)
    (hP : ∀ (n : Nat) (T : List Bool), P n T = true → Sat (fun _ => tableInstance n T) premise)
    (htrue : ∀ u : Nat, Sat (fun _ => u) (tableLBForm premise sizeBd))
    (F : CodePRF (fun N => evalPV1Pure sizeBd (fun _ => N))) {invDenom : Nat → Nat}
    (hLarge : LargeDensity P invDenom) (n : Nat) : BreaksCodePRF F P invDenom n := by
  refine ⟨codePRFHits_eq_zero F fun k hk => ?_, hLarge n⟩
  have hno := tableLBForm_true_rejects_small_codes premise sizeBd htrue n (F.code n k)
    (F.code_le n k hk)
  cases hb : P n (codeTable n (F.code n k)) with
  | false => rfl
  | true => exact absurd (hP n _ hb) hno

/-- Standard-model truth of a sentence proved in `S²₂` with empty antecedent. -/
theorem s22_single_sound {φ : BussForm 1} (π : S22Proof [] [φ]) (u : Nat) :
    Sat (fun _ => u) φ := by
  obtain ⟨ψ, hmem, hsat⟩ := s22_sound π (fun _ => u) (fun _ h => absurd h List.not_mem_nil)
  rw [List.mem_singleton.mp hmem] at hsat
  exact hsat

/-- A sentence without an `S²₂` proof has no proof in `S¹₂`, `IS¹₂`, `S¹₂(Π₁ᵇ)`, or `T¹₂` either,
since all of these calculi embed into `S²₂`. -/
theorem no_proof_below_s22 {φ : BussForm 1} (h : ¬ S22Proof [] [φ]) :
    ¬ S12Proof [] [φ] ∧ ¬ IS12Proof [] φ ∧ ¬ S12KPTProof [] [φ] ∧ ¬ T12Proof [] [φ] ∧
      ¬ S22Proof [] [φ] :=
  ⟨fun π => h (s12_to_s22 π), fun π => h (s12_to_s22 (is12_to_s12 π)),
    fun π => h (s12kpt_to_s22 π), fun π => h (t12_embeds_into_s22 π), h⟩

/-- **Functions with small circuits have no provable lower bound.**  If some circuit within the
size bound computes `f` on all inputs `≤ N`, then none of `S¹₂`, `IS¹₂`, `S¹₂(Π₁ᵇ)`, `T¹₂`, `S²₂`
proves `circuitLBForm f sizeBd`. -/
theorem circuit_lb_unprovable_of_small_circuit {f sizeBd : PV1Func false 1} (N C : Nat)
    (hC : C ≤ evalPV1Pure sizeBd (fun _ => N))
    (hcomp : ∀ x : Nat, x ≤ N → evalCircuitNat C x = evalPV1Pure f (fun _ => x)) :
    ¬ S12Proof [] [circuitLBForm f sizeBd] ∧ ¬ IS12Proof [] (circuitLBForm f sizeBd) ∧
      ¬ S12KPTProof [] [circuitLBForm f sizeBd] ∧ ¬ T12Proof [] [circuitLBForm f sizeBd] ∧
      ¬ S22Proof [] [circuitLBForm f sizeBd] :=
  no_proof_below_s22 fun π => by
    obtain ⟨x, hx, hne⟩ :=
      (sat_circuitLBForm_iff f sizeBd N C).mp (s22_single_sound π (pairNat N C))
    exact hne hC (hcomp x hx)

/-- **Refutation game against a keyed family.**  A winning strategy of the circuit refutation
game for `f` separates `f` from every keyed function of any family of small circuits, *given the
keyed circuit*.  This is a white-box test: it does not contradict pseudorandomness of the family,
where the key is hidden from the distinguisher. -/
theorem CircuitRefuterGame.separates_keyed_family {f sizeBd : Nat → Nat}
    (G : CircuitRefuterGame f sizeBd) (F : CodePRF sizeBd) (n k : Nat) (hk : k < F.keyCount n) :
    refuterTest f (F.code n k) (G.candidates (2 ^ n - 1) (F.code n k)) = true ∧
    refuterTest (evalCircuitNat (F.code n k)) (F.code n k)
      (G.candidates (2 ^ n - 1) (F.code n k)) = false :=
  G.separates _ _ (F.code_le n k hk)

/-- **Razborov-style extraction for `PV₁` / `S¹₂` (polynomial-time distinguisher).**  Any `S¹₂`
proof that a large sharply bounded premise is a sufficient hardness criterion against circuits of
code `≤ sizeBd N` turns the premise into a polynomial-time test that rejects every member of, and
hence distinguishes with advantage `1 / invDenom n`, every pseudorandom function family computed
by such circuits. -/
theorem razborov_pv1_s12_unprovability_of_prf (premise : BussForm 1) (sizeBd : PV1Func false 1)
    (h0 : IsSigma0b premise = true) (π : S12Proof [] [tableLBForm premise sizeBd])
    (F : CodePRF (fun N => evalPV1Pure sizeBd (fun _ => N))) {invDenom : Nat → Nat}
    (hLarge : LargeDensity (tableSigma0bProp premise) invDenom) :
    IsSigma0bTableTest (tableSigma0bProp premise) ∧
    ∀ n : Nat, BreaksCodePRF F (tableSigma0bProp premise) invDenom n ∧
      DistinguishesCodePRF F (tableSigma0bProp premise) invDenom n := by
  refine ⟨⟨premise, h0, rfl⟩, fun n => ?_⟩
  have hb := tableLB_true_breaks_prf premise sizeBd (tableSigma0bProp premise)
    (fun _ _ hT => (evalSigma0b_iff_sat _ h0).mp hT) (s22_single_sound (s12_to_s22 π)) F hLarge n
  exact ⟨hb, hb.distinguishes⟩

/-- **Razborov-style extraction for `S²₂` (nondeterministic distinguisher).**  Any `S²₂` proof that
a large `Σ₁ᵇ` premise is a sufficient hardness criterion turns the premise into a test asking one
`NP` question that rejects every member of every pseudorandom function family computed by
circuits within the size bound, while accepting a `1 / invDenom n` fraction of all truth
tables. -/
theorem razborov_s22_unprovability_of_subexp_prf (premise : BussForm 1)
    (sizeBd : PV1Func false 1) (h1 : IsSigma1b premise = true)
    (π : S22Proof [] [tableLBForm premise sizeBd])
    (F : CodePRF (fun N => evalPV1Pure sizeBd (fun _ => N))) {invDenom : Nat → Nat}
    (hLarge : LargeDensity (tableSigma1bProp premise) invDenom) :
    IsSigma1bTableTest (tableSigma1bProp premise) ∧
    ∀ n : Nat, BreaksCodePRF F (tableSigma1bProp premise) invDenom n :=
  ⟨⟨premise, h1, rfl⟩, tableLB_true_breaks_prf premise sizeBd (tableSigma1bProp premise)
    (fun _ _ hT => (evalSigma1bOrPi1bBool_iff_sat _
      (PNP.BoundedArithmeticCollapseCore.isSigma1bOrPi1b_of_isSigma1b h1)).mp hT)
    (s22_single_sound π) F hLarge⟩

/-- **`PV₁` / `S¹₂` cannot prove natural circuit lower bounds under pseudorandom functions.**  If
`F` is a function family computed by circuits of code `≤ sizeBd N` such that no polynomial-time
(sharply bounded) table test rejects all of `F` while accepting a `1 / invDenom n` fraction of all
truth tables, then `S¹₂` (hence `PV₁`), `IS¹₂`, `S¹₂(Π₁ᵇ)`, `T¹₂`, and `S²₂` prove no sentence
`tableLBForm premise sizeBd` whose sharply bounded premise has density `1 / invDenom n`. -/
theorem pv1_s12_cannot_prove_circuit_lb_under_prf (premise : BussForm 1)
    (sizeBd : PV1Func false 1) (h0 : IsSigma0b premise = true)
    (F : CodePRF (fun N => evalPV1Pure sizeBd (fun _ => N))) {invDenom : Nat → Nat}
    (hSec : DemiSecurePRF F IsSigma0bTableTest invDenom)
    (hLarge : LargeDensity (tableSigma0bProp premise) invDenom) :
    ¬ S12Proof [] [tableLBForm premise sizeBd] ∧
    ¬ IS12Proof [] (tableLBForm premise sizeBd) ∧
    ¬ S12KPTProof [] [tableLBForm premise sizeBd] ∧
    ¬ T12Proof [] [tableLBForm premise sizeBd] ∧
    ¬ S22Proof [] [tableLBForm premise sizeBd] :=
  no_proof_below_s22 fun π => hSec _ ⟨premise, h0, rfl⟩ ⟨0, fun n _ =>
    tableLB_true_breaks_prf premise sizeBd (tableSigma0bProp premise)
      (fun _ _ hT => (evalSigma0b_iff_sat _ h0).mp hT) (s22_single_sound π) F hLarge n⟩

/-- **`S²₂` cannot prove natural circuit lower bounds under demi-bit secure pseudorandom
functions.**  If no test asking one `NP` question about a truth table rejects all of `F` while
accepting a `1 / invDenom n` fraction of all truth tables, then `S²₂` (and every calculus below it)
proves no sentence `tableLBForm premise sizeBd` whose `Σ₁ᵇ` premise has density `1 / invDenom n`. -/
theorem s22_cannot_prove_circuit_lb_under_subexp_prf (premise : BussForm 1)
    (sizeBd : PV1Func false 1) (h1 : IsSigma1b premise = true)
    (F : CodePRF (fun N => evalPV1Pure sizeBd (fun _ => N))) {invDenom : Nat → Nat}
    (hSec : DemiSecurePRF F IsSigma1bTableTest invDenom)
    (hLarge : LargeDensity (tableSigma1bProp premise) invDenom) :
    ¬ S12Proof [] [tableLBForm premise sizeBd] ∧
    ¬ IS12Proof [] (tableLBForm premise sizeBd) ∧
    ¬ S12KPTProof [] [tableLBForm premise sizeBd] ∧
    ¬ T12Proof [] [tableLBForm premise sizeBd] ∧
    ¬ S22Proof [] [tableLBForm premise sizeBd] :=
  no_proof_below_s22 fun π => hSec _ ⟨premise, h1, rfl⟩
    ⟨0, fun n _ => (razborov_s22_unprovability_of_subexp_prf premise sizeBd h1 π F hLarge).2 n⟩

/-- Escape clause of the relativized natural lower-bound sentence in context `(x, N, C)`: the
oracle premise `Φ (N)` fails, or the code `C` exceeds the size bound. -/
def relNaturalEscape (Φ : RelBussForm 1) (sizeBd : PV1Func false 1) : RelBussForm 3 :=
  .disj (.neg (Φ.rename (fun _ => 1))) (relSizeEscape sizeBd)

/-- **Relativized natural circuit lower-bound sentence:** if the oracle premise `Φ (N)` holds and
`C ≤ sizeBd N`, then the circuit `C` differs from the oracle on some `x ≤ N`. -/
def relNaturalLBForm (Φ : RelBussForm 1) (sizeBd : PV1Func false 1) : RelBussForm 2 :=
  relCircuitLBForm (relNaturalEscape Φ sizeBd)

/-- **Relativized usefulness from soundness.**  If any of the calculi `PV₁(α)`, `S¹₂(α)`, `T¹₂(α)`
proves `relNaturalLBForm Φ sizeBd`, then the oracle premise fails on the truth table of every
circuit within the size bound. -/
theorem relNaturalLB_proof_rejects_small_codes {sys : RelProofSys} (Φ : RelBussForm 1)
    (sizeBd : PV1Func false 1) (π : RelProof sys 2 [] [relNaturalLBForm Φ sizeBd])
    (n C : Nat) (hC : C ≤ evalPV1Pure sizeBd (fun _ => 2 ^ n - 1)) :
    ¬ RelSat (wordOracle (codeTable n C)) (fun _ => 2 ^ n - 1) Φ := by
  intro hprem
  obtain ⟨ψ, hmem, hsat⟩ := relProof_sound (wordOracle (codeTable n C)) π
    (vec2 (2 ^ n - 1) C) (fun _ h => absurd h List.not_mem_nil)
  rw [List.mem_singleton.mp hmem] at hsat
  obtain ⟨x, hx, hbody⟩ := hsat
  rcases (relSat_relCircuitLBBody_iff _ _ _).mp hbody with hescape | herr
  · rcases hescape with hnp | hsize
    · exact hnp ((relSat_rename _ _ _ Φ).mpr hprem)
    · exact (relSat_relSizeEscape_iff _ sizeBd _).mp hsize hC
  · have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hxlt : x < 2 ^ n := by
      have hx' : x ≤ 2 ^ n - 1 := hx
      omega
    apply herr
    change evalCircuitNat C x = Nat.min (wordOracle (codeTable n C) x) 1
    rw [wordOracle_codeTable n C x hxlt]
    exact (Nat.min_eq_left (evalCircuitNat_le_one C x)).symm

/-- **Relativized Razborov-style extraction (polynomial-query distinguisher).**  A proof in
`PV₁(α)`, `S¹₂(α)`, or `T¹₂(α)` that a large sharply bounded oracle premise is a sufficient
hardness criterion turns the premise into a polynomial-query test that rejects every member of
every function family computed by circuits within the size bound while accepting a
`1 / invDenom n` fraction of all truth tables. -/
theorem rel_natural_lb_proof_breaks_prf {sys : RelProofSys} (Φ : RelBussForm 1)
    (sizeBd : PV1Func false 1) (h0 : IsRelSigma0b Φ = true)
    (π : RelProof sys 2 [] [relNaturalLBForm Φ sizeBd])
    (F : CodePRF (fun N => evalPV1Pure sizeBd (fun _ => N))) {invDenom : Nat → Nat}
    (hLarge : LargeDensity (relPremiseProp Φ) invDenom) (n : Nat) :
    BreaksCodePRF F (relPremiseProp Φ) invDenom n := by
  refine ⟨codePRFHits_eq_zero F fun k hk => ?_, hLarge n⟩
  have hno := relNaturalLB_proof_rejects_small_codes Φ sizeBd π n (F.code n k) (F.code_le n k hk)
  cases hb : relPremiseProp Φ n (codeTable n (F.code n k)) with
  | false => rfl
  | true => exact absurd ((relEvalSigma0b_iff_relSat _ _ h0).mp hb) hno

/-- **Relativized natural circuit lower bounds are unprovable under query-secure pseudorandom
functions:** if no sharply bounded oracle test rejects all of `F` while accepting a
`1 / invDenom n` fraction of all truth tables, then none of `PV₁(α)`, `S¹₂(α)`, `T¹₂(α)` proves
`relNaturalLBForm Φ sizeBd` for a sharply bounded premise `Φ` of density `1 / invDenom n`. -/
theorem rel_natural_lb_unprovable_under_prf (Φ : RelBussForm 1) (sizeBd : PV1Func false 1)
    (h0 : IsRelSigma0b Φ = true)
    (F : CodePRF (fun N => evalPV1Pure sizeBd (fun _ => N))) {invDenom : Nat → Nat}
    (hSec : DemiSecurePRF F IsSigma0bQueryTest invDenom)
    (hLarge : LargeDensity (relPremiseProp Φ) invDenom) (sys : RelProofSys) :
    ¬ Nonempty (RelProof sys 2 [] [relNaturalLBForm Φ sizeBd]) := fun ⟨π⟩ =>
  hSec _ ⟨Φ, h0, rfl⟩ ⟨0, fun n _ => rel_natural_lb_proof_breaks_prf Φ sizeBd h0 π F hLarge n⟩

/-- **Razborov (1995)-style barrier, bundled.**  For a function family `F` computed by circuits of
code `≤ sizeBd N`:
1. if no polynomial-time table test breaks `F`, then `S¹₂`, `IS¹₂`, `S¹₂(Π₁ᵇ)`, `T¹₂`, and `S²₂`
   prove no truth-table lower bound from a large sharply bounded premise;
2. if no test asking one `NP` question breaks `F`, then the same calculi prove no truth-table
   lower bound from a large `Σ₁ᵇ` premise;
3. if no polynomial-query oracle test breaks `F`, then `PV₁(α)`, `S¹₂(α)`, and `T¹₂(α)` prove no
   relativized lower bound from a large sharply bounded oracle premise.
By `SecurePRF.demiSecure`, each hypothesis follows from ordinary two-sided security against the
same class of tests. -/
theorem razborov_1995_s12_s22_prf_unprovability (sizeBd : PV1Func false 1)
    (F : CodePRF (fun N => evalPV1Pure sizeBd (fun _ => N))) (invDenom : Nat → Nat) :
    (DemiSecurePRF F IsSigma0bTableTest invDenom →
      ∀ premise : BussForm 1, IsSigma0b premise = true →
        LargeDensity (tableSigma0bProp premise) invDenom →
        ¬ S12Proof [] [tableLBForm premise sizeBd] ∧
        ¬ IS12Proof [] (tableLBForm premise sizeBd) ∧
        ¬ S12KPTProof [] [tableLBForm premise sizeBd] ∧
        ¬ T12Proof [] [tableLBForm premise sizeBd] ∧
        ¬ S22Proof [] [tableLBForm premise sizeBd]) ∧
    (DemiSecurePRF F IsSigma1bTableTest invDenom →
      ∀ premise : BussForm 1, IsSigma1b premise = true →
        LargeDensity (tableSigma1bProp premise) invDenom →
        ¬ S12Proof [] [tableLBForm premise sizeBd] ∧
        ¬ IS12Proof [] (tableLBForm premise sizeBd) ∧
        ¬ S12KPTProof [] [tableLBForm premise sizeBd] ∧
        ¬ T12Proof [] [tableLBForm premise sizeBd] ∧
        ¬ S22Proof [] [tableLBForm premise sizeBd]) ∧
    (DemiSecurePRF F IsSigma0bQueryTest invDenom →
      ∀ Φ : RelBussForm 1, IsRelSigma0b Φ = true →
        LargeDensity (relPremiseProp Φ) invDenom →
        ∀ sys : RelProofSys, ¬ Nonempty (RelProof sys 2 [] [relNaturalLBForm Φ sizeBd])) :=
  ⟨fun hSec premise h0 hL => pv1_s12_cannot_prove_circuit_lb_under_prf premise sizeBd h0 F hSec hL,
   fun hSec premise h1 hL =>
     s22_cannot_prove_circuit_lb_under_subexp_prf premise sizeBd h1 F hSec hL,
   fun hSec Φ h0 hL sys => rel_natural_lb_unprovable_under_prf Φ sizeBd h0 F hSec hL sys⟩

end PNP.RazborovUnprovability
