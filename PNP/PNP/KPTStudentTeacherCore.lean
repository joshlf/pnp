import PNP.PV1BoundedArithmetic
import PNP.HeytingFPBinaryBridge
import PNP.CoNPQuestionsAndKPT

/-!
# `KPT` Student–Teacher Witnessing Core for `PV₁`

This module is Part 1 of the `PV₁` `KPT` Student–Teacher witnessing and `T¹₂` ↔ `PLS` suite
(`PNP.KPTStudentTeacherCore` → `PNP.T12PLSCore` → `PNP.KPTStudentTeacherAndT12PLS`).

## Contents

1. **Section 1 — Pure `PV₁` Arithmetic, Pairing, & `BinaryMachine` Compilation Bridge:**
   - Constructs pure Cobham `PV₁` functions (`PV1Func false`) for binary successor (`succPV1`),
     predecessor (`predPV1`), bit-length (`bitLenPV1`), shifts (`shlPV1`, `shrPV1`), bit
     concatenation (`appendBitsPV1`), self-delimiting binary pairing (`pairPV1`, `fstPV1`,
     `sndPV1`), fixed-width bitwise complement (`bitNotLenPV1`), and lexicographic cost packing
     (`packCostPV1`).
   - Compiles every pure `PV₁` function `f : PV1Func false k` into a pure functional `WordExpr`
     program (`CorePolyTimeFn`) and hence, via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`,
     into a physical polynomial-time clocked `BinaryMachine` transducer (`pv1_to_bmPolyTimeFn`).
2. **Section 2 — Krajíček–Pudlák–Takeuti (1991) `KPT` Student–Teacher Witnessing for `PV₁`:**
   - Defines the Gentzen sequent calculus `PV1KPTProof` extending `PV₁` + open `PIND` with
     `∃R` and `∀R` rules for `∀x ∃y ∀z, φ(x, y, z)` goals (`φ` open `PV₁`), and embeds all
     quantifier-free `PV1SeqProof` derivations (`PV1KPTProof.ofPV1QF`).
   - Defines `k`-round `PV₁` Student strategies (`PV1StudentStrategy`) and proves
     `kpt_pv1_student_teacher_witnessing` (choice-free, `[propext, Quot.sound]`): every
     `PV1KPTProof` yields a finite round bound `k` and a `PV₁` Student winning against every
     Teacher tuple and every adaptive Teacher (`kpt_pv1_adaptive_student_wins`).
   - Lifts every Student move to clocked `BinaryMachine` transducers (`kpt_pv1_extracts_bm_student`)
     and establishes the `KPT` circuit / proof-system collapse corollaries connecting to
     `PNP.CoNPQuestionsAndKPT`.

## Scope Note

All `KPT` witnessing results are proved unconditionally inside the explicit Gentzen sequent
calculus `PV1KPTProof` defined in this module; no unrelativized complexity separation
(`P ≠ NP` or `NP ≠ coNP`) is claimed.
-/

namespace PNP.KPTStudentTeacherAndT12PLS

open PNP.PV1BoundedArithmetic
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
open PNP.ClockedSearch

/-- Local alias for `WindowCollapseAndMetaComplexity.natToBits` (LSB-first canonical binary bits). -/
abbrev natToBits := WindowCollapseAndMetaComplexity.natToBits

/-! ## Section 1: Pure `PV₁` Arithmetic, Pairing, & `BinaryMachine` Compilation Bridge -/

/-- Pure (oracle-independent) term evaluation for `PV1Term false ctx`. -/
def evalTermPure {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) : Nat :=
  evalTerm defaultOracleFamily ρ t

/-- Pure (oracle-independent) Boolean evaluation for `PV1QFFormula false ctx`. -/
def evalQFPure {ctx : Nat} (ρ : Fin ctx → Nat) (φ : PV1QFFormula false ctx) : Bool :=
  evalQF defaultOracleFamily ρ φ

/-- Pure `PV₁` term evaluation is invariant under oracle replacement. -/
theorem evalTerm_pure_irrel (α : OracleFamily) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ t : PV1Term false ctx, evalTerm α ρ t = evalTermPure ρ t
  | .var _ => rfl
  | .app f args => by
      simp only [evalTermPure, evalTerm]
      have harg : (fun j => evalTerm α ρ (args j)) =
          (fun j => evalTerm defaultOracleFamily ρ (args j)) :=
        funext fun j => evalTerm_pure_irrel α ρ (args j)
      rw [harg]
      exact evalPV1_pure_irrel α defaultOracleFamily f _

/-- Pure `PV₁` quantifier-free evaluation is invariant under oracle replacement. -/
theorem evalQF_pure_irrel (α : OracleFamily) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ φ : PV1QFFormula false ctx, evalQF α ρ φ = evalQFPure ρ φ
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => by
      simp only [evalQFPure, evalQF, evalTerm_pure_irrel α ρ t₁, evalTerm_pure_irrel α ρ t₂]; rfl
  | .le t₁ t₂ => by
      simp only [evalQFPure, evalQF, evalTerm_pure_irrel α ρ t₁, evalTerm_pure_irrel α ρ t₂]; rfl
  | .neg φ => congrArg Bool.not (evalQF_pure_irrel α ρ φ)
  | .conj φ ψ => congrArg₂ Bool.and (evalQF_pure_irrel α ρ φ) (evalQF_pure_irrel α ρ ψ)
  | .disj φ ψ => congrArg₂ Bool.or (evalQF_pure_irrel α ρ φ) (evalQF_pure_irrel α ρ ψ)
  | .impl φ ψ =>
      congrArg₂ (fun a c => !a || c) (evalQF_pure_irrel α ρ φ) (evalQF_pure_irrel α ρ ψ)

/-- Constant-one `PV₁` function `xs ↦ 1` in any arity `k`. -/
def oneFunc {b : Bool} (k : Nat) : PV1Func b k :=
  .comp .s1 (fun _ => .zero k)

/-- `oneFunc k` evaluates to `1`. -/
@[simp] theorem evalPV1_oneFunc (α : OracleFamily) {b : Bool} (k : Nat) (xs : Fin k → Nat) :
    evalPV1 α (oneFunc (b := b) k) xs = 1 := rfl

/-- Unary `Fin 1 → α` vector wrapper. -/
def vec1 {α : Type} (a : α) : Fin 1 → α := fun _ => a

/-- Unfolding lemma for `evalLRN` at a positive successor argument `m + 1`. -/
theorem evalLRN_succ (base : Nat) (s0 s1 : Nat → Nat → Nat) (bd : Nat → Nat) (m : Nat) :
    evalLRN base s0 s1 bd (m + 1) =
      Nat.min (if (m + 1) % 2 = 0 then s0 (m + 1) (evalLRN base s0 s1 bd ((m + 1) / 2))
        else s1 (m + 1) (evalLRN base s0 s1 bd ((m + 1) / 2))) (bd (m + 1)) := by
  rw [evalLRN]

private theorem evalLRN_pos (base : Nat) (s0 s1 : Nat → Nat → Nat) (bd : Nat → Nat)
    {x : Nat} (hx : x ≠ 0) :
    evalLRN base s0 s1 bd x =
      Nat.min (if x % 2 = 0 then s0 x (evalLRN base s0 s1 bd (x / 2))
        else s1 x (evalLRN base s0 s1 bd (x / 2))) (bd x) := by
  cases x with
  | zero => exact absurd rfl hx
  | succ m => exact evalLRN_succ base s0 s1 bd m

/-- `Nat.min a b = a` whenever `a ≤ b`. -/
theorem nat_min_eq_left {a b : Nat} (h : a ≤ b) : Nat.min a b = a := Nat.min_eq_left h
/-- `Nat.min a b = b` whenever `b ≤ a`. -/
theorem nat_min_eq_right {a b : Nat} (h : b ≤ a) : Nat.min a b = b := Nat.min_eq_right h
private theorem bitLen_seven : bitLen 7 = 3 := by
  change bitLen (2 * (2 * 1 + 1) + 1) = 3
  rw [bitLen_s1, bitLen_s1, bitLen_one]

private theorem ite_true_eq {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [h, ↓reduceIte]
private theorem ite_false_eq {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp only [h, ↓reduceIte]
private theorem succ_div_two_lt (m : Nat) : (m + 1) / 2 < m + 1 :=
  Nat.div_lt_self (Nat.succ_pos m) (Nat.le_refl 2)
private theorem mod_two_ne_zero_eq_one {n : Nat} (h : n % 2 ≠ 0) : n % 2 = 1 :=
  (Nat.mod_two_eq_zero_or_one n).resolve_left h
private theorem two_mul_div_two_of_mod_zero {n : Nat} (h : n % 2 = 0) : 2 * (n / 2) = n := by
  have hd := Nat.div_add_mod n 2; rw [h, Nat.add_zero] at hd; exact hd
private theorem two_mul_div_two_add_one_of_mod_ne {n : Nat} (h : n % 2 ≠ 0) :
    2 * (n / 2) + 1 = n := by
  have hd := Nat.div_add_mod n 2; rw [mod_two_ne_zero_eq_one h] at hd; exact hd
private theorem succ_le_two_mul_succ (n : Nat) : n + 2 ≤ 2 * (n + 1) + 1 := by omega

/-- Unary `PV₁` binary successor `x ↦ x + 1` via Cobham limited recursion on binary notation. -/
def succPV1 {b : Bool} : PV1Func b 1 :=
  .lrn (oneFunc 0)
    (.comp .s1 (fun _ => .comp .half (vec1 (.proj 0))))
    (.comp .s0 (vec1 (.proj 1)))
    .s1

/-- `succPV1` evaluates to `xs 0 + 1` under every oracle. -/
theorem evalPV1_succPV1 (α : OracleFamily) {b : Bool} (xs : Fin 1 → Nat) :
    evalPV1 α (succPV1 (b := b)) xs = xs 0 + 1 := by
  simp only [succPV1, evalPV1]
  have hgen : ∀ x : Nat, evalLRN 1 (fun cur _ => 2 * (cur / 2) + 1)
      (fun _ prev => 2 * prev) (fun cur => 2 * cur + 1) x = x + 1 := by
    intro x; induction x using Nat.strongRecOn with
    | ind x ih =>
        cases x with
        | zero => rw [evalLRN]
        | succ m =>
            have hih := ih ((m + 1) / 2) (succ_div_two_lt m)
            rw [evalLRN_pos _ _ _ _ (Nat.succ_ne_zero m), hih]
            by_cases hm : (m + 1) % 2 = 0
            · rw [ite_true_eq hm, two_mul_div_two_of_mod_zero hm]
              exact Nat.min_eq_left (succ_le_two_mul_succ m)
            · rw [ite_false_eq hm, Nat.mul_add, Nat.mul_one,
                show 2 * ((m + 1) / 2) + 2 = (2 * ((m + 1) / 2) + 1) + 1 from rfl,
                two_mul_div_two_add_one_of_mod_ne hm]
              exact Nat.min_eq_left (succ_le_two_mul_succ m)
  exact hgen (xs 0)

/-- Unary `PV₁` binary predecessor `x ↦ x - 1` via Cobham limited recursion on binary notation. -/
def predPV1 {b : Bool} : PV1Func b 1 :=
  .lrn (.zero 0)
    (.comp .s1 (vec1 (.proj 1)))
    (.comp .s0 (fun _ => .comp .half (vec1 (.proj 0))))
    (.proj 0)

/-- `predPV1` evaluates to `xs 0 - 1` under every oracle. -/
theorem evalPV1_predPV1 (α : OracleFamily) {b : Bool} (xs : Fin 1 → Nat) :
    evalPV1 α (predPV1 (b := b)) xs = xs 0 - 1 := by
  simp only [predPV1, evalPV1]
  have hgen : ∀ x : Nat, evalLRN 0 (fun _ prev => 2 * prev + 1)
      (fun cur _ => 2 * (cur / 2)) (fun cur => cur) x = x - 1 := by
    intro x; induction x using Nat.strongRecOn with
    | ind x ih =>
        cases x with
        | zero => rw [evalLRN]
        | succ m =>
            have hih := ih ((m + 1) / 2) (succ_div_two_lt m)
            rw [evalLRN_pos _ _ _ _ (Nat.succ_ne_zero m), hih]
            by_cases hm : (m + 1) % 2 = 0
            · rw [ite_true_eq hm]
              have hd := two_mul_div_two_of_mod_zero hm
              have hq : 1 ≤ (m + 1) / 2 := by
                cases h : (m + 1) / 2 with
                | zero => rw [h, Nat.mul_zero] at hd; exact absurd hd.symm (Nat.succ_ne_zero m)
                | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
              have heq : 2 * ((m + 1) / 2 - 1) + 1 = m + 1 - 1 := by omega
              rw [heq]; exact Nat.min_eq_left (Nat.sub_le _ _)
            · rw [ite_false_eq hm]
              have hd := two_mul_div_two_add_one_of_mod_ne hm
              have heq : 2 * ((m + 1) / 2) = m := by omega
              rw [heq]; exact Nat.min_eq_left (Nat.le_succ m)
  exact hgen (xs 0)

/-- Bit-length `bitLen x` is bounded by `x` for every natural number `x`. -/
theorem bitLen_le_self (x : Nat) : bitLen x ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero => rw [bitLen_zero]
      | succ m =>
          have hsub := ih ((m + 1) / 2) (succ_div_two_lt m)
          rw [bitLen_pos (Nat.succ_ne_zero m)]
          change bitLen ((m + 1) / 2) + 1 ≤ m + 1
          omega

/-- Unary `PV₁` bit-length function `x ↦ bitLen x`. -/
def bitLenPV1 {b : Bool} : PV1Func b 1 :=
  .lrn (.zero 0)
    (.comp succPV1 (vec1 (.proj 1)))
    (.comp succPV1 (vec1 (.proj 1)))
    (.proj 0)

/-- `bitLenPV1` evaluates to `bitLen (xs 0)` under every oracle. -/
theorem evalPV1_bitLenPV1 (α : OracleFamily) {b : Bool} (xs : Fin 1 → Nat) :
    evalPV1 α (bitLenPV1 (b := b)) xs = bitLen (xs 0) := by
  simp only [bitLenPV1, evalPV1]
  have hgen : ∀ x : Nat, evalLRN 0 (fun _ prev => evalPV1 α (succPV1 (b := b)) (vec1 prev))
      (fun _ prev => evalPV1 α (succPV1 (b := b)) (vec1 prev)) (fun cur => cur) x = bitLen x := by
    intro x; induction x using Nat.strongRecOn with
    | ind x ih =>
        cases x with
        | zero => rw [evalLRN, bitLen_zero]
        | succ m =>
            have hih := ih ((m + 1) / 2) (succ_div_two_lt m)
            rw [evalLRN_pos _ _ _ _ (Nat.succ_ne_zero m), ite_self, hih, evalPV1_succPV1, vec1,
              ← bitLen_pos (Nat.succ_ne_zero m)]
            exact Nat.min_eq_left (bitLen_le_self (m + 1))
  exact hgen (xs 0)

private theorem append_le_smash (a cur : Nat) :
    a * 2 ^ bitLen cur + cur ≤ smash (2 * cur + 1) (2 * a + 1) := by
  unfold smash; rw [bitLen_s1, bitLen_s1]
  have hcur_lt := lt_two_pow_bitLen cur
  have hsum_lt : a * 2 ^ bitLen cur + cur < 2 ^ (bitLen a + bitLen cur) := by
    rw [Nat.pow_add]
    have h1 : (a + 1) * 2 ^ bitLen cur ≤ 2 ^ bitLen a * 2 ^ bitLen cur :=
      Nat.mul_le_mul_right _ (lt_two_pow_bitLen a)
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hcur_lt _) h1
  have hexp : bitLen a + bitLen cur ≤ (bitLen cur + 1) * (bitLen a + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  exact Nat.le_of_lt (Nat.lt_of_lt_of_le hsum_lt (Nat.pow_le_pow_right (Nat.le_succ 1) hexp))

private theorem two_mul_mul_two_pow_div_two {a cur : Nat} (h : cur ≠ 0) :
    2 * (a * 2 ^ bitLen (cur / 2)) = a * 2 ^ bitLen cur := by
  rw [bitLen_pos h, Nat.pow_succ, Nat.mul_comm (2 ^ bitLen (cur / 2)) 2,
    ← Nat.mul_assoc, Nat.mul_comm 2 a, Nat.mul_assoc]

/-- Binary `PV₁` left-shift by bit-length: `shlPV1 (kRef, x) = x * 2 ^ (bitLen kRef)`. -/
def shlPV1 {b : Bool} : PV1Func b 2 :=
  .lrn (.proj 0)
    (.comp .s0 (vec1 (.proj 1)))
    (.comp .s0 (vec1 (.proj 1)))
    (.comp .smash (vec2 (.comp .s1 (vec1 (.proj 0))) (.comp .s1 (vec1 (.proj 1)))))

/-- `shlPV1` evaluates to `xs 1 * 2 ^ bitLen (xs 0)`. -/
theorem evalPV1_shlPV1 (α : OracleFamily) {b : Bool} (xs : Fin 2 → Nat) :
    evalPV1 α (shlPV1 (b := b)) xs = xs 1 * 2 ^ bitLen (xs 0) := by
  simp only [shlPV1, evalPV1]
  have hgen : ∀ k : Nat, evalLRN (xs 1) (fun _ prev => 2 * prev) (fun _ prev => 2 * prev)
      (fun cur => smash (2 * cur + 1) (2 * xs 1 + 1)) k = xs 1 * 2 ^ bitLen k := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
        cases k with
        | zero => rw [evalLRN, bitLen_zero, Nat.pow_zero, Nat.mul_one]
        | succ m =>
            have hih := ih ((m + 1) / 2) (succ_div_two_lt m)
            rw [evalLRN_succ, ite_self, hih, two_mul_mul_two_pow_div_two (Nat.succ_ne_zero m)]
            exact nat_min_eq_left (Nat.le_trans (Nat.le_add_right _ (m + 1))
              (append_le_smash (xs 1) (m + 1)))
  exact hgen (xs 0)

/-- Binary `PV₁` right-shift by bit-length: `shrPV1 (kRef, x) = x / 2 ^ (bitLen kRef)`. -/
def shrPV1 {b : Bool} : PV1Func b 2 :=
  .lrn (.proj 0) (.comp .half (vec1 (.proj 1))) (.comp .half (vec1 (.proj 1))) (.proj 1)

/-- `shrPV1` evaluates to `xs 1 / 2 ^ bitLen (xs 0)`. -/
theorem evalPV1_shrPV1 (α : OracleFamily) {b : Bool} (xs : Fin 2 → Nat) :
    evalPV1 α (shrPV1 (b := b)) xs = xs 1 / 2 ^ bitLen (xs 0) := by
  simp only [shrPV1, evalPV1]
  have hgen : ∀ k : Nat, evalLRN (xs 1) (fun _ prev => prev / 2) (fun _ prev => prev / 2)
      (fun _ => xs 1) k = xs 1 / 2 ^ bitLen k := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
        cases k with
        | zero => rw [evalLRN, bitLen_zero, Nat.pow_zero, Nat.div_one]
        | succ m =>
            have hih := ih ((m + 1) / 2) (succ_div_two_lt m)
            rw [evalLRN_pos _ _ _ _ (Nat.succ_ne_zero m), ite_self, hih,
              bitLen_pos (Nat.succ_ne_zero m), Nat.pow_succ, Nat.div_div_eq_div_mul]
            exact Nat.min_eq_left (Nat.div_le_self _ _)
  exact hgen (xs 0)

/-- Shifting `x` right by `2 ^ k` drops its bit-length by `k` (clamped at `0`). -/
theorem bitLen_div_two_pow (x k : Nat) : bitLen (x / 2 ^ k) = bitLen x - k := by
  induction k with
  | zero => simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero]
  | succ k ih => rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, bitLen_div_two, ih, Nat.sub_sub]

/-- Binary `PV₁` bit concatenation: `appendBitsPV1 (v, u) = u * 2 ^ bitLen v + v`. -/
def appendBitsPV1 {b : Bool} : PV1Func b 2 :=
  .lrn (.proj 0)
    (.comp .s0 (vec1 (.proj 1)))
    (.comp .s1 (vec1 (.proj 1)))
    (.comp .smash (vec2 (.comp .s1 (vec1 (.proj 0))) (.comp .s1 (vec1 (.proj 1)))))

/-- `appendBitsPV1` evaluates to `xs 1 * 2 ^ bitLen (xs 0) + xs 0`. -/
theorem evalPV1_appendBitsPV1 (α : OracleFamily) {b : Bool} (xs : Fin 2 → Nat) :
    evalPV1 α (appendBitsPV1 (b := b)) xs = xs 1 * 2 ^ bitLen (xs 0) + xs 0 := by
  simp only [appendBitsPV1, evalPV1]
  have hgen : ∀ v : Nat, evalLRN (xs 1) (fun _ prev => 2 * prev) (fun _ prev => 2 * prev + 1)
      (fun cur => smash (2 * cur + 1) (2 * xs 1 + 1)) v = xs 1 * 2 ^ bitLen v + v := by
    intro v; induction v using Nat.strongRecOn with
    | ind v ih =>
        cases v with
        | zero => rw [evalLRN, bitLen_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
        | succ m =>
            let cur := m + 1
            have hih := ih (cur / 2) (succ_div_two_lt m)
            rw [evalLRN_pos _ _ _ _ (Nat.succ_ne_zero m), hih]
            have hstep : (if cur % 2 = 0 then 2 * (xs 1 * 2 ^ bitLen (cur / 2) + cur / 2)
                else 2 * (xs 1 * 2 ^ bitLen (cur / 2) + cur / 2) + 1) =
                xs 1 * 2 ^ bitLen cur + cur := by
              rw [Nat.mul_add, two_mul_mul_two_pow_div_two (Nat.succ_ne_zero m)]
              by_cases hm : cur % 2 = 0
              · rw [ite_true_eq hm, two_mul_div_two_of_mod_zero hm]
              · rw [ite_false_eq hm, Nat.add_assoc, two_mul_div_two_add_one_of_mod_ne hm]
            rw [hstep]
            exact Nat.min_eq_left (append_le_smash (xs 1) cur)
  exact hgen (xs 0)

/-- Self-delimiting bit-doubling encoding `encBitsNat x`: maps `0 ↦ 1`, even `2k ↦ 4·enc(k) + 1`,
odd `2k + 1 ↦ 4·enc(k) + 3`. Its binary expansion starts and ends with `1` and never contains `00`. -/
def encBitsNat : Nat → Nat
  | 0 => 1
  | x + 1 =>
      let prev := encBitsNat ((x + 1) / 2)
      if (x + 1) % 2 = 0 then 4 * prev + 1 else 4 * prev + 3
termination_by x => x
decreasing_by omega

private theorem nat_add_one_ne_zero (n : Nat) : n + 1 ≠ 0 := Nat.succ_ne_zero n
private theorem nat_add_three_ne_zero (n : Nat) : n + 3 ≠ 0 := Nat.succ_ne_zero _
private theorem four_mul_add_one_eq (u : Nat) : 4 * u + 1 = 2 * (2 * u) + 1 := by
  change (2 * 2) * u + 1 = 2 * (2 * u) + 1; rw [Nat.mul_assoc]
private theorem four_mul_add_three_eq (u : Nat) : 4 * u + 3 = 2 * (2 * u + 1) + 1 := by omega
private theorem four_mul_add_one_div_two (u : Nat) : (4 * u + 1) / 2 = 2 * u := by
  rw [four_mul_add_one_eq, Nat.mul_add_div Nat.zero_lt_two, show 1 / 2 = 0 from rfl, Nat.add_zero]
private theorem four_mul_add_three_div_two (u : Nat) : (4 * u + 3) / 2 = 2 * u + 1 := by
  rw [four_mul_add_three_eq, Nat.mul_add_div Nat.zero_lt_two]
private theorem two_mul_add_one_div_two (u : Nat) : (2 * u + 1) / 2 = u := by
  rw [Nat.mul_add_div Nat.zero_lt_two, show 1 / 2 = 0 from rfl, Nat.add_zero]
private theorem two_mul_div_two_eq_iff {n : Nat} : n = 2 * (n / 2) ↔ n % 2 = 0 :=
  ⟨fun h => by rw [h, Nat.mul_mod_right], fun h => (two_mul_div_two_of_mod_zero h).symm⟩
private theorem eq_four_mul_div_four_iff {n : Nat} : n = 2 * (2 * (n / 2 / 2)) ↔ n % 4 = 0 := by
  rw [Nat.div_div_eq_div_mul, ← Nat.mul_assoc]
  exact ⟨fun h => by rw [h, Nat.mul_mod_right],
    fun h => by have hd := Nat.div_add_mod n 4; rw [h, Nat.add_zero] at hd; exact hd.symm⟩

/-- Bit-length of `encBitsNat x` is `2 * bitLen x + 1`. -/
theorem bitLen_encBitsNat (x : Nat) : bitLen (encBitsNat x) = 2 * bitLen x + 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero => rw [encBitsNat, bitLen_one, bitLen_zero]
      | succ m =>
          let cur := m + 1
          have hih := ih (cur / 2) (succ_div_two_lt m)
          have hbl_cur : bitLen cur = bitLen (cur / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          rw [encBitsNat]
          change bitLen (if cur % 2 = 0 then 4 * encBitsNat (cur / 2) + 1
            else 4 * encBitsNat (cur / 2) + 3) = 2 * bitLen cur + 1
          by_cases hm : cur % 2 = 0
          · rw [ite_true_eq hm]
            have hne : encBitsNat (cur / 2) ≠ 0 := by
              intro h0; rw [h0, bitLen_zero] at hih; omega
            rw [four_mul_add_one_eq, bitLen_s1,
              bitLen_pos (Nat.mul_ne_zero (Nat.succ_ne_zero 1) hne),
              Nat.mul_div_right _ Nat.zero_lt_two, hih, hbl_cur, Nat.mul_add]
          · rw [ite_false_eq hm, four_mul_add_three_eq, bitLen_s1, bitLen_s1, hih, hbl_cur]; omega

/-- Every `encBitsNat x` is odd (`encBitsNat x % 2 = 1`). -/
theorem encBitsNat_mod_two (x : Nat) : encBitsNat x % 2 = 1 := by
  cases x with
  | zero => rw [encBitsNat]
  | succ m => rw [encBitsNat]; by_cases hm : (m + 1) % 2 = 0 <;> simp only [hm, ↓reduceIte] <;> omega

/-- Every `encBitsNat x` is positive (`1 ≤ encBitsNat x`). -/
theorem encBitsNat_pos (x : Nat) : 1 ≤ encBitsNat x := by
  have := encBitsNat_mod_two x; omega

/-- Unary `PV₁` function computing `encBitsNat`. -/
def encBitsPV1 {b : Bool} : PV1Func b 1 :=
  .lrn (oneFunc 0)
    (.comp .s1 (vec1 (.comp .s0 (vec1 (.proj 1)))))
    (.comp .s1 (vec1 (.comp .s1 (vec1 (.proj 1)))))
    (.comp .smash (vec2 (iterS1 3 (.zero 1)) (.comp .s1 (vec1 (.proj 0)))))

/-- `encBitsPV1` evaluates to `encBitsNat (xs 0)`. -/
theorem evalPV1_encBitsPV1 (α : OracleFamily) {b : Bool} (xs : Fin 1 → Nat) :
    evalPV1 α (encBitsPV1 (b := b)) xs = encBitsNat (xs 0) := by
  simp only [encBitsPV1, evalPV1]
  have hgen : ∀ x : Nat, evalLRN 1 (fun _ prev => 2 * (2 * prev) + 1)
      (fun _ prev => 2 * (2 * prev + 1) + 1) (fun cur => smash 7 (2 * cur + 1)) x = encBitsNat x := by
    intro x; induction x using Nat.strongRecOn with
    | ind x ih =>
        cases x with
        | zero => rw [evalLRN, encBitsNat]
        | succ m =>
            let cur := m + 1
            have hih := ih (cur / 2) (succ_div_two_lt m)
            rw [evalLRN_succ, hih]
            change Nat.min (if cur % 2 = 0 then 2 * (2 * encBitsNat (cur / 2)) + 1
              else 2 * (2 * encBitsNat (cur / 2) + 1) + 1) (smash 7 (2 * cur + 1)) = encBitsNat cur
            have hstep : (if cur % 2 = 0 then 2 * (2 * encBitsNat (cur / 2)) + 1
                else 2 * (2 * encBitsNat (cur / 2) + 1) + 1) = encBitsNat cur := by
              dsimp only [cur]; rw [encBitsNat]
              by_cases hm : (m + 1) % 2 = 0
              · rw [ite_true_eq hm, ite_true_eq hm, four_mul_add_one_eq]
              · rw [ite_false_eq hm, ite_false_eq hm, four_mul_add_three_eq]
            have hlt : encBitsNat cur ≤ smash 7 (2 * cur + 1) := by
              apply Nat.le_of_lt
              have hb := lt_two_pow_bitLen (encBitsNat cur)
              rw [bitLen_encBitsNat] at hb
              unfold smash; rw [bitLen_s1, bitLen_seven]
              have hexp : 2 * bitLen cur + 1 ≤ 3 * (bitLen cur + 1) := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (Nat.le_succ 1) hexp)
            rw [hstep, nat_min_eq_left hlt]
  exact hgen (xs 0)

/-- Predicate `has00Nat x`: `true` iff the binary expansion of `x` contains two consecutive `0` bits. -/
def has00Nat : Nat → Bool
  | 0 => false
  | x + 1 => has00Nat ((x + 1) / 2) || decide ((x + 1) % 4 = 0)
termination_by x => x
decreasing_by omega

private theorem has00Nat_pos {x : Nat} (hx : x ≠ 0) :
    has00Nat x = (has00Nat (x / 2) || decide (x % 4 = 0)) := by
  cases x with | zero => exact absurd rfl hx | succ m => rw [has00Nat]

/-- `encBitsNat x` never contains `00` in its binary expansion. -/
theorem has00Nat_encBitsNat (x : Nat) : has00Nat (encBitsNat x) = false := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero =>
          rw [encBitsNat, has00Nat_pos (Nat.succ_ne_zero 0)]
          simp [has00Nat]
      | succ m =>
          let u := encBitsNat ((m + 1) / 2)
          have hih := ih ((m + 1) / 2) (succ_div_two_lt m)
          have hpos : u ≠ 0 := Nat.ne_of_gt (encBitsNat_pos ((m + 1) / 2))
          have hmod2 := encBitsNat_mod_two ((m + 1) / 2)
          have h2u_pos : 2 * u ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero 1) hpos
          have h2u_mod4 : (2 * u) % 4 ≠ 0 := by omega
          rw [encBitsNat]; change has00Nat (if (m + 1) % 2 = 0 then 4 * u + 1 else 4 * u + 3) = false
          by_cases hm : (m + 1) % 2 = 0
          · rw [ite_true_eq hm, has00Nat_pos (nat_add_one_ne_zero _),
              show (4 * u + 1) % 4 = 1 from by rw [Nat.mul_add_mod],
              decide_eq_false (Nat.succ_ne_zero 0), Bool.or_false,
              four_mul_add_one_div_two, has00Nat_pos h2u_pos, decide_eq_false h2u_mod4, Bool.or_false,
              Nat.mul_div_right _ Nat.zero_lt_two]
            exact hih
          · rw [ite_false_eq hm, has00Nat_pos (nat_add_three_ne_zero _),
              show (4 * u + 3) % 4 = 3 from by rw [Nat.mul_add_mod],
              decide_eq_false (Nat.succ_ne_zero 2), Bool.or_false,
              four_mul_add_three_div_two, has00Nat_pos (nat_add_one_ne_zero _),
              decide_eq_false (by omega : (2 * u + 1) % 4 ≠ 0), Bool.or_false,
              two_mul_add_one_div_two]
            exact hih

/-- `has00Nat` on `4 * u` (for `u ≥ 1`) is `true`. -/
theorem has00Nat_four_mul {u : Nat} (hu : 1 ≤ u) : has00Nat (4 * u) = true := by
  rw [has00Nat_pos (by omega), decide_eq_true (Nat.mul_mod_right 4 u), Bool.or_true]

private theorem append_div_two (u cur : Nat) (h : cur ≠ 0) :
    (u * 2 ^ bitLen cur + cur) / 2 = u * 2 ^ bitLen (cur / 2) + cur / 2 := by
  rw [(two_mul_mul_two_pow_div_two h).symm, Nat.mul_add_div Nat.zero_lt_two]
private theorem append_mod_two (u cur : Nat) (h : cur ≠ 0) :
    (u * 2 ^ bitLen cur + cur) % 2 = cur % 2 := by
  rw [(two_mul_mul_two_pow_div_two h).symm, Nat.mul_add_mod]

/-- `has00Nat` is preserved when appending any bits to a number that already satisfies `has00Nat`. -/
theorem has00Nat_append_of_true {u : Nat} (hu : has00Nat u = true) (v : Nat) :
    has00Nat (u * 2 ^ bitLen v + v) = true := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
      cases v with
      | zero => simpa only [bitLen_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero] using hu
      | succ m =>
          let cur := m + 1
          have hih := ih (cur / 2) (succ_div_two_lt m)
          have hpos : u * 2 ^ bitLen cur + cur ≠ 0 := Nat.ne_of_gt (Nat.add_pos_right _ (Nat.succ_pos m))
          rw [has00Nat_pos hpos, append_div_two u cur (Nat.succ_ne_zero m), hih, Bool.true_or]

/-- Unary `PV₁` characteristic function of `has00Nat`. -/
def has00PV1 {b : Bool} : PV1Func b 1 :=
  let div4 : PV1Func b 2 := .comp .half (vec1 (.comp .half (vec1 (.proj 0))))
  let mul4 : PV1Func b 2 := .comp .s0 (vec1 (.comp .s0 (vec1 div4)))
  let is00 : PV1Func b 2 := .comp .eqB (vec2 (.proj 0) mul4)
  let step : PV1Func b 2 := .comp .cond (vec3 (.proj 1) (oneFunc 2) is00)
  .lrn (.zero 0) step step (oneFunc 1)

/-- `has00PV1` evaluates to `1` if `has00Nat (xs 0) = true` else `0`. -/
theorem evalPV1_has00PV1 (α : OracleFamily) {b : Bool} (xs : Fin 1 → Nat) :
    evalPV1 α (has00PV1 (b := b)) xs = if has00Nat (xs 0) then 1 else 0 := by
  simp only [has00PV1, evalPV1, vec1, vec2, vec3, Fin.val_zero, Fin.val_one, Fin.val_two,
    ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, consEnv_zero]
  have hgen : ∀ x : Nat, evalLRN 0
      (fun cur prev => if prev = 0 then if cur = 2 * (2 * (cur / 2 / 2)) then 1 else 0 else 1)
      (fun cur prev => if prev = 0 then if cur = 2 * (2 * (cur / 2 / 2)) then 1 else 0 else 1)
      (fun _ => 1) x = if has00Nat x then 1 else 0 := by
    intro x; induction x using Nat.strongRecOn with
    | ind x ih =>
        cases x with
        | zero => rw [evalLRN, has00Nat]; rfl
        | succ m =>
            have hih := ih ((m + 1) / 2) (succ_div_two_lt m)
            rw [evalLRN_succ, ite_self, hih, has00Nat_pos (Nat.succ_ne_zero m)]
            cases hb : has00Nat ((m + 1) / 2) with
            | true =>
                rw [Bool.true_or, ite_true_eq rfl, ite_false_eq Nat.one_ne_zero]
                exact nat_min_eq_left (Nat.le_refl 1)
            | false =>
                rw [Bool.false_or, ite_false_eq Bool.false_ne_true, ite_true_eq rfl]
                by_cases h4 : (m + 1) % 4 = 0
                · have heq := eq_four_mul_div_four_iff.mpr h4
                  rw [decide_eq_true h4, ite_true_eq heq]
                  exact nat_min_eq_left (Nat.le_refl 1)
                · have hne : m + 1 ≠ 2 * (2 * ((m + 1) / 2 / 2)) :=
                    fun h => h4 (eq_four_mul_div_four_iff.mp h)
                  rw [decide_eq_false h4, ite_false_eq Bool.false_ne_true, ite_false_eq hne]
                  exact nat_min_eq_left (Nat.zero_le 1)
  exact hgen (xs 0)

/-- Decoding function `decBitsNat y` inverting `encBitsNat`: extracts bits at even-length prefixes. -/
def decBitsNat : Nat → Nat
  | 0 => 0
  | x + 1 =>
      let prev := decBitsNat ((x + 1) / 2)
      if bitLen (x + 1) % 2 = 0 then 2 * prev + (x + 1) % 2 else prev
termination_by x => x
decreasing_by omega

private theorem decBitsNat_pos {x : Nat} (hx : x ≠ 0) :
    decBitsNat x = if bitLen x % 2 = 0 then 2 * decBitsNat (x / 2) + x % 2 else decBitsNat (x / 2) := by
  cases x with | zero => exact absurd rfl hx | succ m => rw [decBitsNat]

private theorem decBitsNat_succ (m : Nat) :
    decBitsNat (m + 1) = if bitLen (m + 1) % 2 = 0 then
      2 * decBitsNat ((m + 1) / 2) + (m + 1) % 2 else decBitsNat ((m + 1) / 2) := by
  rw [decBitsNat]

/-- `decBitsNat` is a left inverse of `encBitsNat`. -/
theorem decBitsNat_encBitsNat (x : Nat) : decBitsNat (encBitsNat x) = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero =>
          rw [encBitsNat, decBitsNat_pos (Nat.succ_ne_zero 0), bitLen_one]
          simp [decBitsNat]
      | succ m =>
          let u := encBitsNat ((m + 1) / 2)
          have hih := ih ((m + 1) / 2) (succ_div_two_lt m)
          have hbl := bitLen_encBitsNat ((m + 1) / 2)
          have hpos : u ≠ 0 := Nat.ne_of_gt (encBitsNat_pos ((m + 1) / 2))
          have h2u_pos : 2 * u ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero 1) hpos
          have hodd3 : (2 * bitLen ((m + 1) / 2) + 3) % 2 ≠ 0 := by omega
          have hev2 : (2 * bitLen ((m + 1) / 2) + 2) % 2 = 0 := by omega
          rw [encBitsNat]; change decBitsNat (if (m + 1) % 2 = 0 then 4 * u + 1 else 4 * u + 3) = m + 1
          by_cases hm : (m + 1) % 2 = 0
          · have hbl2 : bitLen (2 * u) = 2 * bitLen ((m + 1) / 2) + 2 := by
              rw [bitLen_pos h2u_pos, Nat.mul_div_right _ Nat.zero_lt_two, hbl]
            have hbl1 : bitLen (4 * u + 1) = 2 * bitLen ((m + 1) / 2) + 3 := by
              rw [four_mul_add_one_eq, bitLen_s1, hbl2]
            rw [ite_true_eq hm, decBitsNat_pos (nat_add_one_ne_zero _), hbl1, ite_false_eq hodd3,
              four_mul_add_one_div_two, decBitsNat_pos h2u_pos, hbl2, ite_true_eq hev2,
              Nat.mul_div_right _ Nat.zero_lt_two, Nat.mul_mod_right, Nat.add_zero, hih]
            exact two_mul_div_two_of_mod_zero hm
          · have hbl2 : bitLen (2 * u + 1) = 2 * bitLen ((m + 1) / 2) + 2 := by
              rw [bitLen_s1, hbl]
            have hbl1 : bitLen (4 * u + 3) = 2 * bitLen ((m + 1) / 2) + 3 := by
              rw [four_mul_add_three_eq, bitLen_s1, hbl2]
            rw [ite_false_eq hm, decBitsNat_pos (nat_add_three_ne_zero _), hbl1, ite_false_eq hodd3,
              four_mul_add_three_div_two, decBitsNat_pos (nat_add_one_ne_zero _), hbl2, ite_true_eq hev2,
              two_mul_add_one_div_two,
              show (2 * u + 1) % 2 = 1 from by rw [Nat.mul_add_mod], hih]
            exact two_mul_div_two_add_one_of_mod_ne hm

/-- `decBitsNat y` never exceeds `y`. -/
theorem decBitsNat_le (y : Nat) : decBitsNat y ≤ y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
      cases y with
      | zero => rw [decBitsNat]
      | succ m =>
          have hih := ih ((m + 1) / 2) (succ_div_two_lt m)
          rw [decBitsNat_succ]
          split_ifs <;> omega

/-- Unary `PV₁` function computing `decBitsNat`. -/
def decBitsPV1 {b : Bool} : PV1Func b 1 :=
  let bl : PV1Func b 2 := .comp bitLenPV1 (vec1 (.proj 0))
  let blEven : PV1Func b 2 := .comp .eqB (vec2 bl (.comp .s0 (vec1 (.comp .half (vec1 bl)))))
  let step0 : PV1Func b 2 := .comp .cond (vec3 blEven (.comp .s0 (vec1 (.proj 1))) (.proj 1))
  let step1 : PV1Func b 2 := .comp .cond (vec3 blEven (.comp .s1 (vec1 (.proj 1))) (.proj 1))
  .lrn (.zero 0) step0 step1 (.proj 0)

/-- `decBitsPV1` evaluates to `decBitsNat (xs 0)`. -/
theorem evalPV1_decBitsPV1 (α : OracleFamily) {b : Bool} (xs : Fin 1 → Nat) :
    evalPV1 α (decBitsPV1 (b := b)) xs = decBitsNat (xs 0) := by
  simp only [decBitsPV1, evalPV1, vec1, vec2, vec3, Fin.val_zero, Fin.val_one, Fin.val_two,
    ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, consEnv_zero]
  have hgen : ∀ y : Nat, evalLRN 0
      (fun cur prev => if (if evalPV1 α (bitLenPV1 (b := b)) (vec1 cur) =
          2 * (evalPV1 α (bitLenPV1 (b := b)) (vec1 cur) / 2) then 1 else 0) = 0
        then prev else 2 * prev)
      (fun cur prev => if (if evalPV1 α (bitLenPV1 (b := b)) (vec1 cur) =
          2 * (evalPV1 α (bitLenPV1 (b := b)) (vec1 cur) / 2) then 1 else 0) = 0
        then prev else 2 * prev + 1) (fun cur => cur) y = decBitsNat y := by
    intro y; induction y using Nat.strongRecOn with
    | ind y ih =>
        cases y with
        | zero => rw [evalLRN, decBitsNat]
        | succ m =>
            have hih := ih ((m + 1) / 2) (succ_div_two_lt m)
            rw [evalLRN_succ, hih]
            have hbit : evalPV1 α (bitLenPV1 (b := b)) (vec1 (m + 1)) = bitLen (m + 1) :=
              evalPV1_bitLenPV1 α (vec1 (m + 1))
            have hle := decBitsNat_le (m + 1)
            rw [decBitsNat_succ] at hle ⊢
            by_cases hbl : bitLen (m + 1) % 2 = 0
            · have heq := two_mul_div_two_eq_iff.mpr hbl
              rw [hbit, ite_true_eq heq, ite_false_eq Nat.one_ne_zero]
              rw [ite_true_eq hbl] at hle ⊢
              by_cases hm : (m + 1) % 2 = 0
              · rw [ite_true_eq hm, hm, Nat.add_zero]; rw [hm, Nat.add_zero] at hle
                exact nat_min_eq_left hle
              · rw [ite_false_eq hm, mod_two_ne_zero_eq_one hm]
                rw [mod_two_ne_zero_eq_one hm] at hle; exact nat_min_eq_left hle
            · have hne : bitLen (m + 1) ≠ 2 * (bitLen (m + 1) / 2) :=
                fun h => hbl (two_mul_div_two_eq_iff.mp h)
              rw [hbit, ite_false_eq hne, ite_true_eq rfl, ite_true_eq rfl, ite_self, ite_false_eq hbl]
              rw [ite_false_eq hbl] at hle
              exact nat_min_eq_left hle
  exact hgen (xs 0)

/-- Self-delimiting `PV₁` pairing function on `Nat`:
`pairNat a b = (4 * encBitsNat a) * 2 ^ bitLen (encBitsNat b) + encBitsNat b`. -/
def pairNat (a b : Nat) : Nat :=
  (4 * encBitsNat a) * 2 ^ bitLen (encBitsNat b) + encBitsNat b

/-- Extract the encoded first component (`2 * encBitsNat a`) by freezing at the first `00`. -/
def fstEncNat : Nat → Nat
  | 0 => 0
  | x + 1 => if has00Nat (x + 1) then fstEncNat ((x + 1) / 2) else x + 1
termination_by x => x
decreasing_by omega

/-- Extract the encoded second component (`encBitsNat b`) by accumulating bits strictly after `00`. -/
def sndEncNat : Nat → Nat
  | 0 => 0
  | x + 1 => if has00Nat ((x + 1) / 2) then 2 * sndEncNat ((x + 1) / 2) + (x + 1) % 2 else 0
termination_by x => x
decreasing_by omega

private theorem fstEncNat_pos {x : Nat} (hx : x ≠ 0) :
    fstEncNat x = if has00Nat x then fstEncNat (x / 2) else x := by
  cases x with | zero => exact absurd rfl hx | succ m => rw [fstEncNat]
private theorem sndEncNat_pos {x : Nat} (hx : x ≠ 0) :
    sndEncNat x = if has00Nat (x / 2) then 2 * sndEncNat (x / 2) + x % 2 else 0 := by
  cases x with | zero => exact absurd rfl hx | succ m => rw [sndEncNat]
private theorem fstEncNat_succ (m : Nat) :
    fstEncNat (m + 1) = if has00Nat (m + 1) then fstEncNat ((m + 1) / 2) else m + 1 := by
  rw [fstEncNat]
private theorem sndEncNat_succ (m : Nat) :
    sndEncNat (m + 1) =
      if has00Nat ((m + 1) / 2) then 2 * sndEncNat ((m + 1) / 2) + (m + 1) % 2 else 0 := by
  rw [sndEncNat]

private theorem fstEncNat_append_of_has00_true {u : Nat} (hu : has00Nat u = true) (v : Nat) :
    fstEncNat (u * 2 ^ bitLen v + v) = fstEncNat u := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
      cases v with
      | zero => simp only [bitLen_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
      | succ m =>
          let cur := m + 1
          have hih := ih (cur / 2) (succ_div_two_lt m)
          have h00 := has00Nat_append_of_true hu cur
          have hpos : u * 2 ^ bitLen cur + cur ≠ 0 := Nat.ne_of_gt (Nat.add_pos_right _ (Nat.succ_pos m))
          rw [fstEncNat_pos hpos, h00, ite_true_eq rfl, append_div_two u cur (Nat.succ_ne_zero m), hih]

private theorem sndEncNat_append_of_has00_true {u : Nat} (hu : has00Nat u = true)
    (hsu : sndEncNat u = 0) (v : Nat) :
    sndEncNat (u * 2 ^ bitLen v + v) = v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
      cases v with
      | zero => simpa only [bitLen_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero] using hsu
      | succ m =>
          have hih := ih ((m + 1) / 2) (succ_div_two_lt m)
          have h00_prev := has00Nat_append_of_true hu ((m + 1) / 2)
          have hpos : u * 2 ^ bitLen (m + 1) + (m + 1) ≠ 0 :=
            Nat.ne_of_gt (Nat.add_pos_right _ (Nat.succ_pos m))
          rw [sndEncNat_pos hpos, append_div_two u (m + 1) (Nat.succ_ne_zero m),
            append_mod_two u (m + 1) (Nat.succ_ne_zero m), h00_prev, ite_true_eq rfl, hih]
          exact Nat.div_add_mod (m + 1) 2

/-- First projection `fstNat p = decBitsNat (fstEncNat p / 2)`. -/
def fstNat (p : Nat) : Nat := decBitsNat (fstEncNat p / 2)

/-- Second projection `sndNat p = decBitsNat (sndEncNat p)`. -/
def sndNat (p : Nat) : Nat := decBitsNat (sndEncNat p)

private theorem has00Nat_two_mul_enc (a : Nat) : has00Nat (2 * encBitsNat a) = false := by
  have hpos : 2 * encBitsNat a ≠ 0 :=
    Nat.mul_ne_zero (Nat.succ_ne_zero 1) (Nat.ne_of_gt (encBitsNat_pos a))
  have hmod2 := encBitsNat_mod_two a
  rw [has00Nat_pos hpos, Nat.mul_div_right _ Nat.zero_lt_two,
    has00Nat_encBitsNat, decide_eq_false (by omega), Bool.false_or]

/-- `fstNat (pairNat a b) = a` for all natural numbers `a, b`. -/
@[simp] theorem fstNat_pairNat (a b : Nat) : fstNat (pairNat a b) = a := by
  unfold fstNat pairNat
  have hpos := encBitsNat_pos a; have h4 := has00Nat_four_mul hpos
  rw [fstEncNat_append_of_has00_true h4 (encBitsNat b), fstEncNat_pos (by omega), h4]
  simp only [↓reduceIte]
  rw [show 4 * encBitsNat a / 2 = 2 * encBitsNat a by omega, fstEncNat_pos (by omega),
    has00Nat_two_mul_enc a]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Nat.mul_div_right _ Nat.zero_lt_two, decBitsNat_encBitsNat]

/-- `sndNat (pairNat a b) = b` for all natural numbers `a, b`. -/
@[simp] theorem sndNat_pairNat (a b : Nat) : sndNat (pairNat a b) = b := by
  unfold sndNat pairNat
  have hpos := encBitsNat_pos a; have h4 := has00Nat_four_mul hpos
  have hse : sndEncNat (4 * encBitsNat a) = 0 := by
    rw [sndEncNat_pos (by omega), show 4 * encBitsNat a / 2 = 2 * encBitsNat a by omega,
      has00Nat_two_mul_enc a]
    simp only [Bool.false_eq_true, ↓reduceIte]
  rw [sndEncNat_append_of_has00_true h4 hse (encBitsNat b), decBitsNat_encBitsNat]

/-- Binary `PV₁` pairing function computing `pairNat (xs 0) (xs 1)`. -/
def pairPV1 {b : Bool} : PV1Func b 2 :=
  .comp appendBitsPV1 (vec2 (.comp encBitsPV1 (vec1 (.proj 1)))
    (.comp .s0 (vec1 (.comp .s0 (vec1 (.comp encBitsPV1 (vec1 (.proj 0))))))))

/-- `pairPV1` evaluates to `pairNat (xs 0) (xs 1)`. -/
theorem evalPV1_pairPV1 (α : OracleFamily) {b : Bool} (xs : Fin 2 → Nat) :
    evalPV1 α (pairPV1 (b := b)) xs = pairNat (xs 0) (xs 1) := by
  simp only [pairPV1, evalPV1, evalPV1_appendBitsPV1, evalPV1_encBitsPV1, vec1, vec2,
    Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero, pairNat]
  rw [show 2 * (2 * encBitsNat (xs 0)) = 4 * encBitsNat (xs 0) by omega]

private theorem fstEncNat_le (p : Nat) : fstEncNat p ≤ p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
      cases p with
      | zero => rw [fstEncNat]
      | succ m =>
          have hih := ih ((m + 1) / 2) (by omega)
          rw [fstEncNat_succ]; split_ifs <;> omega

private theorem sndEncNat_le (p : Nat) : sndEncNat p ≤ p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
      cases p with
      | zero => rw [sndEncNat]
      | succ m =>
          have hih := ih ((m + 1) / 2) (by omega)
          rw [sndEncNat_succ]; split_ifs <;> omega

/-- Unary `PV₁` function computing `fstEncNat`. -/
def fstEncPV1 {b : Bool} : PV1Func b 1 :=
  let step : PV1Func b 2 := .comp .cond (vec3 (.comp has00PV1 (vec1 (.proj 0))) (.proj 1) (.proj 0))
  .lrn (.zero 0) step step (.proj 0)

/-- `fstEncPV1` evaluates to `fstEncNat (xs 0)`. -/
theorem evalPV1_fstEncPV1 (α : OracleFamily) {b : Bool} (xs : Fin 1 → Nat) :
    evalPV1 α (fstEncPV1 (b := b)) xs = fstEncNat (xs 0) := by
  simp only [fstEncPV1, evalPV1, vec1, vec3, Fin.val_zero, Fin.val_one, Fin.val_two,
    ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, consEnv_zero]
  have hgen : ∀ p : Nat, evalLRN 0
      (fun cur prev => if evalPV1 α (has00PV1 (b := b)) (vec1 cur) = 0 then cur else prev)
      (fun cur prev => if evalPV1 α (has00PV1 (b := b)) (vec1 cur) = 0 then cur else prev)
      (fun cur => cur) p = fstEncNat p := by
    intro p; induction p using Nat.strongRecOn with
    | ind p ih =>
        cases p with
        | zero => rw [evalLRN, fstEncNat]
        | succ m =>
            have hih := ih ((m + 1) / 2) (succ_div_two_lt m)
            rw [evalLRN_succ, ite_self, hih, evalPV1_has00PV1, fstEncNat_succ]
            dsimp only [vec1]
            by_cases h0 : has00Nat (m + 1) = true
            · have hle := fstEncNat_le (m + 1)
              simp only [fstEncNat_succ, h0, ↓reduceIte] at hle
              simp only [h0, ↓reduceIte, Nat.one_ne_zero]
              exact nat_min_eq_left hle
            · simp only [h0]
              exact nat_min_eq_left (Nat.le_refl _)
  exact hgen (xs 0)

/-- Unary `PV₁` function computing `sndEncNat`. -/
def sndEncPV1 {b : Bool} : PV1Func b 1 :=
  let hprev : PV1Func b 2 := .comp has00PV1 (vec1 (.comp .half (vec1 (.proj 0))))
  let step0 : PV1Func b 2 := .comp .cond (vec3 hprev (.comp .s0 (vec1 (.proj 1))) (.zero 2))
  let step1 : PV1Func b 2 := .comp .cond (vec3 hprev (.comp .s1 (vec1 (.proj 1))) (.zero 2))
  .lrn (.zero 0) step0 step1 (.proj 0)

/-- `sndEncPV1` evaluates to `sndEncNat (xs 0)`. -/
theorem evalPV1_sndEncPV1 (α : OracleFamily) {b : Bool} (xs : Fin 1 → Nat) :
    evalPV1 α (sndEncPV1 (b := b)) xs = sndEncNat (xs 0) := by
  simp only [sndEncPV1, evalPV1, vec1, vec3, Fin.val_zero, Fin.val_one, Fin.val_two,
    ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, consEnv_zero]
  have hgen : ∀ p : Nat, evalLRN 0
      (fun cur prev => if evalPV1 α (has00PV1 (b := b)) (vec1 (cur / 2)) = 0 then 0 else 2 * prev)
      (fun cur prev =>
        if evalPV1 α (has00PV1 (b := b)) (vec1 (cur / 2)) = 0 then 0 else 2 * prev + 1)
      (fun cur => cur) p = sndEncNat p := by
    intro p; induction p using Nat.strongRecOn with
    | ind p ih =>
        cases p with
        | zero => rw [evalLRN, sndEncNat]
        | succ m =>
            have hih := ih ((m + 1) / 2) (succ_div_two_lt m)
            rw [evalLRN_succ, hih, evalPV1_has00PV1, sndEncNat_succ]
            dsimp only [vec1]
            by_cases h0 : has00Nat ((m + 1) / 2) = true
            · have hle := sndEncNat_le (m + 1)
              simp only [sndEncNat_succ, h0, ↓reduceIte] at hle
              simp only [h0, ↓reduceIte, Nat.one_ne_zero]
              by_cases hm : (m + 1) % 2 = 0
              · rw [ite_true_eq hm, hm, Nat.add_zero]; rw [hm, Nat.add_zero] at hle
                exact nat_min_eq_left hle
              · rw [ite_false_eq hm, mod_two_ne_zero_eq_one hm]
                rw [mod_two_ne_zero_eq_one hm] at hle
                exact nat_min_eq_left hle
            · simp only [h0, Bool.false_eq_true, ↓reduceIte, ite_self]
              exact nat_min_eq_left (Nat.zero_le _)
  exact hgen (xs 0)

/-- Unary `PV₁` first-projection function computing `fstNat`. -/
def fstPV1 {b : Bool} : PV1Func b 1 :=
  .comp decBitsPV1 (vec1 (.comp .half (vec1 fstEncPV1)))

/-- Unary `PV₁` second-projection function computing `sndNat`. -/
def sndPV1 {b : Bool} : PV1Func b 1 :=
  .comp decBitsPV1 (vec1 sndEncPV1)

/-- `fstPV1` evaluates to `fstNat (xs 0)`. -/
theorem evalPV1_fstPV1 (α : OracleFamily) {b : Bool} (xs : Fin 1 → Nat) :
    evalPV1 α (fstPV1 (b := b)) xs = fstNat (xs 0) := by
  simp only [fstPV1, evalPV1, evalPV1_decBitsPV1, evalPV1_fstEncPV1, vec1, fstNat]

/-- `sndPV1` evaluates to `sndNat (xs 0)`. -/
theorem evalPV1_sndPV1 (α : OracleFamily) {b : Bool} (xs : Fin 1 → Nat) :
    evalPV1 α (sndPV1 (b := b)) xs = sndNat (xs 0) := by
  simp only [sndPV1, evalPV1, evalPV1_decBitsPV1, evalPV1_sndEncPV1, vec1, sndNat]

/-- Bit-length upper bound on `pairNat a b`: `bitLen (pairNat a b) ≤ 2 * |a| + 2 * |b| + 5`. -/
theorem bitLen_pairNat_le (a b : Nat) :
    bitLen (pairNat a b) ≤ 2 * bitLen a + 2 * bitLen b + 5 := by
  unfold pairNat; rw [bitLen_le_iff_lt_two_pow]
  have ha : encBitsNat a < 2 ^ (2 * bitLen a + 1) := by
    rw [← bitLen_encBitsNat]; exact lt_two_pow_bitLen _
  have hb : encBitsNat b < 2 ^ (2 * bitLen b + 1) := by
    rw [← bitLen_encBitsNat]; exact lt_two_pow_bitLen _
  rw [bitLen_encBitsNat b]
  have h4a : 4 * encBitsNat a + 1 ≤ 4 * 2 ^ (2 * bitLen a + 1) :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 4) _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 ha)
  have h1 : (4 * encBitsNat a + 1) * 2 ^ (2 * bitLen b + 1) ≤
      (4 * 2 ^ (2 * bitLen a + 1)) * 2 ^ (2 * bitLen b + 1) := Nat.mul_le_mul_right _ h4a
  have h2 : (4 * 2 ^ (2 * bitLen a + 1)) * 2 ^ (2 * bitLen b + 1) =
      2 ^ (2 * bitLen a + 2 * bitLen b + 4) := by
    have : 4 = 2 ^ 2 := rfl; rw [this, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [h2] at h1
  have h3 : 2 ^ (2 * bitLen a + 2 * bitLen b + 4) ≤ 2 ^ (2 * bitLen a + 2 * bitLen b + 5) :=
    Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_succ _)
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _)
    (by rw [← Nat.succ_mul]; exact Nat.le_trans h1 h3)

/-- Monotone polynomial upper bound term for `pairNat a b` whenever `a ≤ t₁` and `b ≤ t₂`. -/
def pairBoundTerm {b : Bool} {ctx : Nat} (t₁ t₂ : PV1Term b ctx) : PV1Term b ctx :=
  let m := .app max2Func (vec2 t₁ t₂)
  .app .smash (vec2 (.app (iterS1 5 (.zero 0)) (fun i => Fin.elim0 i)) (s1Term (s1Term m)))

/-- `pairBoundTerm t₁ t₂` bounds `pairNat a b` for all `a ≤ eval t₁` and `b ≤ eval t₂`. -/
theorem pairNat_le_eval_pairBoundTerm (α : OracleFamily) {b : Bool} {ctx : Nat}
    (ρ : Fin ctx → Nat) (t₁ t₂ : PV1Term b ctx) {a c : Nat}
    (ha : a ≤ evalTerm α ρ t₁) (hc : c ≤ evalTerm α ρ t₂) :
    pairNat a c ≤ evalTerm α ρ (pairBoundTerm t₁ t₂) := by
  have hbl := bitLen_pairNat_le a c
  have ha' : bitLen a ≤ bitLen (Nat.max (evalTerm α ρ t₁) (evalTerm α ρ t₂)) :=
    bitLen_mono (Nat.le_trans ha (Nat.le_max_left _ _))
  have hc' : bitLen c ≤ bitLen (Nat.max (evalTerm α ρ t₁) (evalTerm α ρ t₂)) :=
    bitLen_mono (Nat.le_trans hc (Nat.le_max_right _ _))
  have hlt : pairNat a c < 2 ^ (5 * (bitLen (Nat.max (evalTerm α ρ t₁) (evalTerm α ρ t₂)) + 2)) :=
    Nat.lt_of_lt_of_le (bitLen_le_iff_lt_two_pow.mp hbl)
      (Nat.pow_le_pow_right (Nat.le_succ 1) (by omega))
  apply Nat.le_of_lt
  simpa only [pairBoundTerm, evalTerm, evalPV1, vec2, Fin.val_zero, Fin.val_one, ↓reduceIte,
    Nat.one_ne_zero, evalPV1_max2Func, evalTerm_s1Term, smash, bitLen_evalPV1_iterS1,
    bitLen_zero, Nat.zero_add, bitLen_s1] using hlt

/-- Fixed-width bitwise complement `bitNotLenPV1 (c, a)`: computes `onesWord (bitLen c) - a`
whenever `a ≤ onesWord (bitLen c)` (in particular whenever `a ≤ c`), with zero carries or borrows. -/
def bitNotLenPV1 {b : Bool} : PV1Func b 2 :=
  let aux : PV1Func b 3 :=
    let rem : PV1Func b 4 := .comp shrPV1 (vec2 (.proj 0) (.proj 2))
    let aSh : PV1Func b 4 := .comp shrPV1 (vec2 rem (.proj 3))
    let isEven : PV1Func b 4 := .comp .eqB (vec2 aSh (.comp .s0 (vec1 (.comp .half (vec1 aSh)))))
    let step : PV1Func b 4 :=
      .comp .cond (vec3 isEven (.comp .s1 (vec1 (.proj 1))) (.comp .s0 (vec1 (.proj 1))))
    .lrn (.zero 2) step step (.comp onesLenFunc (vec1 (.proj 1)))
  .comp aux (vec3 (.proj 0) (.proj 0) (.proj 1))

private theorem bitNotLen_step_arith (W q : Nat) (hq : q / 2 ≤ W) :
    (if (if q = 2 * (q / 2) then 1 else 0) = 0 then 2 * (W - q / 2) else 2 * (W - q / 2) + 1) =
    (2 * W + 1) - q := by
  by_cases hev : q % 2 = 0
  · rw [ite_true_eq (two_mul_div_two_eq_iff.mpr hev), ite_false_eq Nat.one_ne_zero]
    have hle2 : q ≤ 2 * W := by rw [← two_mul_div_two_of_mod_zero hev]; exact Nat.mul_le_mul_left 2 hq
    rw [Nat.mul_sub_left_distrib, two_mul_div_two_of_mod_zero hev, Nat.sub_add_comm hle2]
  · rw [ite_false_eq (fun h => hev (two_mul_div_two_eq_iff.mp h)), ite_true_eq rfl]
    rw [Nat.mul_sub_left_distrib, ← two_mul_div_two_add_one_of_mod_ne hev,
      two_mul_add_one_div_two, Nat.add_sub_add_right]

private theorem bitNotLen_prev_le (c m a : Nat) (hcur : m + 1 ≤ c) (ha_lt : a < 2 ^ bitLen c) :
    a / 2 ^ (bitLen c - bitLen ((m + 1) / 2)) ≤ onesWord (bitLen ((m + 1) / 2)) := by
  have hbl_le : bitLen (m + 1) ≤ bitLen c := bitLen_mono hcur
  have hbl_u : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
  have hadd : bitLen ((m + 1) / 2) + (bitLen c - bitLen ((m + 1) / 2)) = bitLen c := by omega
  have hlt : a / 2 ^ (bitLen c - bitLen ((m + 1) / 2)) < 2 ^ bitLen ((m + 1) / 2) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, hadd]; exact ha_lt
  unfold onesWord; exact Nat.le_sub_one_of_lt hlt

/-- `bitNotLenPV1 (c, a)` evaluates to `onesWord (bitLen c) - a` whenever `a ≤ onesWord (bitLen c)`. -/
theorem evalPV1_bitNotLenPV1 (α : OracleFamily) {b : Bool} (c a : Nat)
    (ha : a ≤ onesWord (bitLen c)) :
    evalPV1 α (bitNotLenPV1 (b := b)) (vec2 c a) = onesWord (bitLen c) - a := by
  simp only [bitNotLenPV1, evalPV1, vec1, vec2, vec3, Fin.val_zero, Fin.val_one, Fin.val_two,
    ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]
  have ha_lt : a < 2 ^ bitLen c := by
    unfold onesWord at ha; have := Nat.one_le_two_pow (n := bitLen c); omega
  have hgen : ∀ cur : Nat, cur ≤ c →
      evalLRN 0
        (fun cur' prev =>
          if (if evalPV1 α (shrPV1 (b := b))
              (vec2 (evalPV1 α (shrPV1 (b := b)) (vec2 cur' c)) a) =
            2 * (evalPV1 α (shrPV1 (b := b))
              (vec2 (evalPV1 α (shrPV1 (b := b)) (vec2 cur' c)) a) / 2) then 1 else 0) = 0
          then 2 * prev else 2 * prev + 1)
        (fun cur' prev =>
          if (if evalPV1 α (shrPV1 (b := b))
              (vec2 (evalPV1 α (shrPV1 (b := b)) (vec2 cur' c)) a) =
            2 * (evalPV1 α (shrPV1 (b := b))
              (vec2 (evalPV1 α (shrPV1 (b := b)) (vec2 cur' c)) a) / 2) then 1 else 0) = 0
          then 2 * prev else 2 * prev + 1)
        (fun _ => evalPV1 α (onesLenFunc (b := b)) (vec1 c)) cur =
      onesWord (bitLen cur) - a / 2 ^ (bitLen c - bitLen cur) := by
    intro cur; induction cur using Nat.strongRecOn with
    | ind cur ih =>
        intro hcur; cases cur with
        | zero => rw [evalLRN, bitLen_zero, Nat.sub_zero, Nat.div_eq_of_lt ha_lt]; rfl
        | succ m =>
            have hih := ih ((m + 1) / 2) (succ_div_two_lt m) (Nat.le_trans (Nat.div_le_self _ 2) hcur)
            rw [evalLRN_succ, ite_self, hih, evalPV1_onesLenFunc, evalPV1_shrPV1, evalPV1_shrPV1]
            simp only [vec1, vec2, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
            rw [bitLen_div_two_pow]
            have hbl_u : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            have hbl_le : bitLen (m + 1) ≤ bitLen c := bitLen_mono hcur
            have hk1 : bitLen c - bitLen ((m + 1) / 2) = (bitLen c - bitLen (m + 1)) + 1 := by omega
            have ha_prev := bitNotLen_prev_le c m a hcur ha_lt
            rw [hk1, Nat.pow_succ, ← Nat.div_div_eq_div_mul] at ha_prev ⊢
            have hstep_ones : 2 * onesWord (bitLen ((m + 1) / 2)) + 1 = onesWord (bitLen (m + 1)) := by
              unfold onesWord; rw [hbl_u, Nat.pow_succ]
              have := Nat.one_le_two_pow (n := bitLen ((m + 1) / 2)); omega
            have hones_le : onesWord (bitLen (m + 1)) ≤ onesWord (bitLen c) := by
              unfold onesWord; exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (Nat.succ_pos 1) hbl_le) 1
            rw [bitNotLen_step_arith _ _ ha_prev, hstep_ones]
            exact nat_min_eq_left (Nat.le_trans (Nat.sub_le _ _) hones_le)
  have hfin := hgen c (Nat.le_refl c)
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one] at hfin
  exact hfin

/-- `bitNotLenPV1 (c, a)` always produces a value `≤ onesWord (bitLen c)`. -/
theorem evalPV1_bitNotLenPV1_le (α : OracleFamily) {b : Bool} (c a : Nat) :
    evalPV1 α (bitNotLenPV1 (b := b)) (vec2 c a) ≤ onesWord (bitLen c) := by
  simp only [bitNotLenPV1, evalPV1, vec1, vec2, vec3, Fin.val_zero, Fin.val_one, Fin.val_two,
    ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]
  cases c with
  | zero => rw [evalLRN, bitLen_zero]; exact Nat.zero_le _
  | succ m => rw [evalLRN_succ, evalPV1_onesLenFunc]; exact Nat.min_le_right _ _

/-- Lexicographic cost packing `packCostPV1 (wRef, hi, lo)`: computes
`hi * 2 ^ bitLen wRef + lo` whenever `bitLen lo ≤ bitLen wRef`. -/
def packCostPV1 {b : Bool} : PV1Func b 3 :=
  let padRef : PV1Func b 3 := .comp shrPV1 (vec2 (.proj 2) (.proj 0))
  let hiShifted : PV1Func b 3 := .comp shlPV1 (vec2 padRef (.proj 1))
  .comp appendBitsPV1 (vec2 (.proj 2) hiShifted)

/-- `packCostPV1 (wRef, hi, lo)` evaluates to `hi * 2 ^ bitLen wRef + lo` whenever `bitLen lo ≤ bitLen wRef`. -/
theorem evalPV1_packCostPV1 (α : OracleFamily) {b : Bool} (wRef hi lo : Nat)
    (hlo : bitLen lo ≤ bitLen wRef) :
    evalPV1 α (packCostPV1 (b := b)) (vec3 wRef hi lo) = hi * 2 ^ bitLen wRef + lo := by
  simp only [packCostPV1, evalPV1, evalPV1_appendBitsPV1, evalPV1_shlPV1, evalPV1_shrPV1,
    vec2, vec3, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Nat.one_ne_zero,
    Nat.reduceEqDiff, bitLen_div_two_pow]
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hlo]

/-- Strict lexicographic descent on `packCostPV1`: decreasing `hi` strictly decreases packed cost
regardless of `lo₁, lo₂` as long as `lo₁ < 2 ^ bitLen wRef`. -/
theorem packCost_lt_of_hi_lt {wRef hi₁ hi₂ lo₁ lo₂ : Nat}
    (hhi : hi₁ < hi₂) (hlo₁ : lo₁ < 2 ^ bitLen wRef) :
    hi₁ * 2 ^ bitLen wRef + lo₁ < hi₂ * 2 ^ bitLen wRef + lo₂ := by
  have h1 : (hi₁ + 1) * 2 ^ bitLen wRef ≤ hi₂ * 2 ^ bitLen wRef := Nat.mul_le_mul_right _ hhi
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

/-- Strict lexicographic descent on `packCostPV1` when `hi` is unchanged and `lo` decreases. -/
theorem packCost_lt_of_lo_lt {wRef hi lo₁ lo₂ : Nat} (hlo : lo₁ < lo₂) :
    hi * 2 ^ bitLen wRef + lo₁ < hi * 2 ^ bitLen wRef + lo₂ := by omega

/-! ### `PV₁` → `CorePolyTimeFn` → Clocked `BinaryMachine` Compilation Bridge -/

private theorem natToBits_zero : natToBits 0 = [] := by
  rw [natToBits, WindowCollapseAndMetaComplexity.natToBits]

private theorem natToBits_succ (m : Nat) :
    natToBits (m + 1) = decide ((m + 1) % 2 = 1) :: natToBits ((m + 1) / 2) := by
  rw [natToBits, WindowCollapseAndMetaComplexity.natToBits]

/-- Exact bit-length identity for `WindowCollapseAndMetaComplexity.natToBits`:
`(natToBits x).length = bitLen x`. -/
theorem natToBits_length_eq_bitLen (x : Nat) : (natToBits x).length = bitLen x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero => rw [natToBits_zero, bitLen_zero]; rfl
      | succ m =>
          rw [natToBits_succ, List.length_cons, bitLen_pos (Nat.succ_ne_zero m),
            ih ((m + 1) / 2) (by omega)]

/-- Decode an LSB-first binary word `w : Word` into its natural-number value. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => 2 * bitsToNat bs + if b then 1 else 0

/-- `bitsToNat (natToBits x) = x` for every natural number `x`. -/
@[simp] theorem bitsToNat_natToBits (x : Nat) : bitsToNat (natToBits x) = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero => rw [natToBits_zero]; rfl
      | succ m =>
          rw [natToBits_succ, bitsToNat, ih ((m + 1) / 2) (succ_div_two_lt m)]
          by_cases h : (m + 1) % 2 = 0
          · rw [decide_eq_false (by rw [h]; exact Nat.zero_ne_one), ite_false_eq Bool.false_ne_true,
              Nat.add_zero, two_mul_div_two_of_mod_zero h]
          · rw [decide_eq_true (mod_two_ne_zero_eq_one h), ite_true_eq rfl,
              two_mul_div_two_add_one_of_mod_ne h]

/-- `natToBits` is injective. -/
theorem natToBits_injective {x y : Nat} (h : natToBits x = natToBits y) : x = y := by
  have := congrArg bitsToNat h; simpa only [bitsToNat_natToBits] using this

/-- `natToBits` on `2 * x` prepends `false` when `x ≠ 0` and stays `[]` when `x = 0`. -/
theorem natToBits_two_mul (x : Nat) :
    natToBits (2 * x) = if (natToBits x).isEmpty then [] else false :: natToBits x := by
  cases x with
  | zero => rw [Nat.mul_zero, natToBits_zero]; rfl
  | succ m =>
      have hne : (natToBits (m + 1)).isEmpty = false := by rw [natToBits_succ]; rfl
      rw [hne, ite_false_eq Bool.false_ne_true]
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 from rfl, natToBits_succ,
        show (2 * m + 1 + 1) / 2 = m + 1 from
          by rw [show 2 * m + 1 + 1 = 2 * (m + 1) from rfl, Nat.mul_div_right _ Nat.zero_lt_two],
        decide_eq_false (by rw [show 2 * m + 1 + 1 = 2 * (m + 1) from rfl, Nat.mul_mod_right]; exact Nat.zero_ne_one)]

/-- `natToBits` on `2 * x + 1` always prepends `true`. -/
theorem natToBits_two_mul_succ (x : Nat) : natToBits (2 * x + 1) = true :: natToBits x := by
  rw [natToBits_succ, two_mul_add_one_div_two,
    decide_eq_true (by rw [Nat.mul_add_mod])]

/-- `natToBits` on `x / 2` is the tail of `natToBits x`. -/
theorem natToBits_div_two (x : Nat) : natToBits (x / 2) = (natToBits x).tail := by
  cases x with
  | zero => rw [Nat.zero_div, natToBits_zero]; rfl
  | succ m => rw [natToBits_succ, List.tail_cons]

/-- `natToBits` on `2 ^ k` is `k` `false` bits followed by `[true]`. -/
theorem natToBits_two_pow (k : Nat) : natToBits (2 ^ k) = List.replicate k false ++ [true] := by
  induction k with
  | zero => rw [Nat.pow_zero, show (1 : Nat) = 0 + 1 from rfl, natToBits_succ, natToBits_zero]; rfl
  | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_comm _ 2, natToBits_two_mul, ih]
      have hne : (List.replicate k false ++ [true]).isEmpty = false := by cases k <;> rfl
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, List.replicate_succ, List.cons_append]

/-- Encode a `Fin k → Nat` vector into a single `Word` via right-nested `pairWord`. -/
def encodeNatVec : ∀ {k : Nat}, (Fin k → Nat) → Word
  | 0, _ => []
  | _ + 1, xs => pairWord (natToBits (xs 0)) (encodeNatVec (tailEnv xs))

/-- Decode a single `Word` into a `Fin k → Nat` vector via `fstWord` / `sndWord`. -/
def decodeNatVec : ∀ {k : Nat}, Word → (Fin k → Nat)
  | 0, _ => fun i => Fin.elim0 i
  | _ + 1, w => consEnv (bitsToNat (fstWord w)) (decodeNatVec (sndWord w))

/-- `decodeNatVec (encodeNatVec xs) = xs` for every `xs : Fin k → Nat`. -/
theorem decodeNatVec_encodeNatVec : ∀ {k : Nat} (xs : Fin k → Nat),
    decodeNatVec (encodeNatVec xs) = xs
  | 0, _ => funext fun i => Fin.elim0 i
  | _ + 1, xs => by
      funext i; cases i using Fin.cases with
      | zero => simp [encodeNatVec, decodeNatVec]
      | succ j =>
          simp only [encodeNatVec, decodeNatVec, sndWord_pairWord, consEnv_succ]
          exact congrFun (decodeNatVec_encodeNatVec (tailEnv xs)) j

private theorem bitLen_bitsToNat_le (v : Word) : bitLen (bitsToNat v) ≤ v.length := by
  induction v with
  | nil => rw [bitsToNat, bitLen_zero]; exact Nat.le_refl 0
  | cons b bs ih =>
      rw [bitsToNat, List.length_cons]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.le_trans (bitLen_s0_le _) (Nat.add_le_add_right ih 1)
      · simp only [↓reduceIte, bitLen_s1]
        exact Nat.add_le_add_right ih 1

/-- Every coordinate extracted by `decodeNatVec` has bit-length bounded by `w.length`. -/
theorem maxBitLen_decodeNatVec_le : ∀ {k : Nat} (w : Word),
    maxBitLen (decodeNatVec (k := k) w) ≤ w.length
  | 0, _ => Nat.zero_le _
  | _ + 1, w => by
      simp only [decodeNatVec, maxBitLen_consEnv]
      exact Nat.max_le.mpr ⟨Nat.le_trans (bitLen_bitsToNat_le (fstWord w)) (fstWord_length_le w),
        Nat.le_trans (maxBitLen_decodeNatVec_le (sndWord w)) (sndWord_length_le w)⟩

private theorem core_reverse_word : CorePolyTimeFn (fun w : Word => w.reverse) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: out)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc; have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false)
      (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite (core_comp core_headBit hrem)
        (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]; cases fstWord (fstWord (sndWord p)) with
      | nil => rfl | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, by simp⟩) (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc; refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hl⟩
      | cons b rs => exact ⟨rs, b :: out, by simp [step], by simp at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs; induction xs with
    | nil => intro rem out u h; cases rem with | nil => simp | cons _ _ => simp at h
    | cons _ xs ih => intro rem out u h; cases rem with
      | nil => simp at h
      | cons b rs => simpa [step, List.append_assoc] using ih rs (b :: out) u (by simpa using h)
  exact (core_snd_of hloop).of_eq fun x => by simpa using congrArg sndWord (hfold x x [] x rfl)

private def canonBitsStep (_ : Bool) (acc : Word) (_ : Word) : Word :=
  let rem := fstWord acc; let out := sndWord acc
  if rem.isEmpty then acc
  else
    let b := rem.headD false
    pairWord rem.tail (if out.isEmpty && !b then [] else b :: out)

private theorem bitsToNat_append (w₁ w₂ : Word) :
    bitsToNat (w₁ ++ w₂) = bitsToNat w₁ + 2 ^ w₁.length * bitsToNat w₂ := by
  induction w₁ with
  | nil => simp [bitsToNat]
  | cons c cs ih =>
      simp only [List.cons_append, bitsToNat, List.length_cons, ih, Nat.pow_succ]
      rw [Nat.mul_add, Nat.mul_comm (2 ^ cs.length) 2, ← Nat.mul_assoc]; omega

private theorem canonBits_core : CorePolyTimeFn (fun w => natToBits (bitsToNat w)) := by
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc; have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p => canonBitsStep ((fstWord p).headD false)
      (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite (core_comp core_headBit hrem)
        (core_consBit_of hout true)
        (core_ite (core_isNil_of hout) (core_const []) (core_consBit_of hout false))))).of_eq
      fun p => by
        dsimp only [canonBitsStep]
        cases fstWord (fstWord (sndWord p)) with
        | nil => rfl | cons b _ => cases b <;> cases sndWord (fstWord (sndWord p)) <;> rfl
  have hloop := core_loopBits_bounded core_reverse_word
    (core_pair core_reverse_word (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ u.length) 3 1
    (fun u => ⟨u.reverse, [], rfl, by simp⟩) (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc; refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [canonBitsStep], hl⟩
      | cons b rs =>
          simp only [canonBitsStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
          by_cases hdrop : (out.isEmpty && !b) = true
          · exact ⟨rs, [], by simp [hdrop], by
              rw [List.length_cons] at hl; rw [List.length_nil, Nat.add_zero]
              exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ out.length) hl)⟩
          · exact ⟨rs, b :: out, by simp [hdrop], by
              rw [List.length_cons] at hl ⊢; exact Nat.add_right_comm rs.length 1 out.length ▸ hl⟩)
  have hfold : ∀ (xs rem : Word) (n : Nat) (u : Word), rem.length = xs.length →
      xs.foldl (fun a b => canonBitsStep b a u) (pairWord rem (natToBits n)) =
        pairWord [] (natToBits (bitsToNat (rem.reverse ++ natToBits n))) := by
    intro xs; induction xs with
    | nil => intro rem n u h; cases rem with | nil => simp | cons _ _ => simp at h
    | cons d xs ih =>
        intro rem n u h; cases rem with
        | nil => simp at h
        | cons b rs =>
            rw [List.foldl_cons]
            have hstep_c : canonBitsStep d (pairWord (b :: rs) (natToBits n)) u =
                pairWord rs (natToBits (2 * n + if b then 1 else 0)) := by
              dsimp only [canonBitsStep]
              simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
              congr 1; cases b
              · simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                exact (natToBits_two_mul n).symm
              · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                exact (natToBits_two_mul_succ n).symm
            rw [hstep_c, ih rs (2 * n + if b then 1 else 0) u (by simpa using h)]
            congr 2
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append, bitsToNat_append,
              bitsToNat, bitsToNat_natToBits]
  exact (core_snd_of hloop).of_eq fun w => by
    have h0 := congrArg sndWord (hfold w.reverse w.reverse 0 w rfl)
    simpa only [sndWord_pairWord, List.reverse_reverse, natToBits_zero, List.append_nil] using h0

private theorem core_projCanonWord : ∀ {k : Nat} (i : Fin k),
    CorePolyTimeFn (fun w => natToBits (decodeNatVec (k := k) w i))
  | 0, i => Fin.elim0 i
  | _ + 1, i => by
      cases i using Fin.cases with
      | zero => exact core_comp canonBits_core core_fst
      | succ j => exact core_comp (core_projCanonWord j) core_snd

private def leBitsStep (_ : Bool) (acc : Word) (_ : Word) : Word :=
  let rem1 := fstWord (fstWord acc)
  let rem2 := sndWord (fstWord acc)
  let fl := sndWord acc
  let b1 := rem1.headD false
  let b2 := rem2.headD false
  let fl' := if b1 == b2 then fl else if b1 then [] else [true]
  pairWord (pairWord rem1.tail rem2.tail) fl'

private theorem length_tail_le (l : Word) : l.tail.length ≤ l.length := by
  cases l with
  | nil => exact Nat.le_refl 0
  | cons _ _ => exact Nat.le_succ _

private theorem length_tail_le_of_le_succ {l : Word} {n : Nat} (h : l.length ≤ n + 1) :
    l.tail.length ≤ n := by
  cases l with | nil => exact Nat.zero_le n | cons _ _ => exact Nat.le_of_succ_le_succ h
private theorem two_mul_lt_two_mul_add_one {x y : Nat} (h : x ≤ y) : 2 * x < 2 * y + 1 :=
  Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 h)
private theorem le_of_two_mul_lt_two_mul_add_one {x y : Nat} (h : 2 * x < 2 * y + 1) : x ≤ y :=
  Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h (by
    rw [Nat.mul_succ]; exact Nat.succ_le_succ (Nat.le_succ _))))
private theorem two_mul_ne_two_mul_add_one (x y : Nat) : 2 * x ≠ 2 * y + 1 := by
  intro h; have hm := congrArg (· % 2) h
  rw [Nat.mul_mod_right, Nat.mul_add_mod] at hm; exact Nat.zero_ne_one hm

private theorem leBitsStep_arith (x y : Nat) (c1 c2 f : Bool) :
    (x < y ∨ (x = y ∧ (if (c1 == c2) = true then f else !c1) = true)) ↔
    (2 * x + (if c1 = true then 1 else 0) < 2 * y + (if c2 = true then 1 else 0) ∨
      (2 * x + (if c1 = true then 1 else 0) = 2 * y + (if c2 = true then 1 else 0) ∧
        f = true)) := by
  cases c1 <;> cases c2
  · exact ⟨
      fun | Or.inl h => Or.inl (Nat.mul_lt_mul_of_pos_left h Nat.zero_lt_two)
          | Or.inr ⟨h, hf⟩ => Or.inr ⟨congrArg (2 * ·) h, hf⟩,
      fun | Or.inl h => Or.inl (Nat.lt_of_mul_lt_mul_left h)
          | Or.inr ⟨h, hf⟩ => Or.inr ⟨Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two h, hf⟩⟩
  · rw [ite_false_eq (by decide : ¬((false == true) = true)), Bool.not_false,
      ite_false_eq Bool.false_ne_true, ite_true_eq rfl, Nat.add_zero]
    exact ⟨
      fun | Or.inl h => Or.inl (two_mul_lt_two_mul_add_one (Nat.le_of_lt h))
          | Or.inr ⟨h, _⟩ => Or.inl (two_mul_lt_two_mul_add_one (Nat.le_of_eq h)),
      fun | Or.inl h => (Nat.lt_or_eq_of_le (le_of_two_mul_lt_two_mul_add_one h)).elim
              Or.inl (fun heq => Or.inr ⟨heq, rfl⟩)
          | Or.inr ⟨h, _⟩ => absurd h (two_mul_ne_two_mul_add_one x y)⟩
  · rw [ite_false_eq (by decide : ¬((true == false) = true)),
      ite_true_eq rfl, ite_false_eq Bool.false_ne_true, Nat.add_zero]
    exact ⟨
      fun | Or.inl h => Or.inl (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.mul_le_mul_left 2 h))
          | Or.inr ⟨_, hf⟩ => (Bool.false_ne_true hf).elim,
      fun | Or.inl h => Or.inl (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_succ _) h))
          | Or.inr ⟨h, _⟩ => absurd h.symm (two_mul_ne_two_mul_add_one y x)⟩
  · exact ⟨
      fun | Or.inl h => Or.inl (Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left h Nat.zero_lt_two))
          | Or.inr ⟨h, hf⟩ => Or.inr ⟨congrArg (fun z => 2 * z + 1) h, hf⟩,
      fun | Or.inl h => Or.inl (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_succ_lt_succ h))
          | Or.inr ⟨h, hf⟩ => Or.inr ⟨Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two (Nat.succ.inj h), hf⟩⟩

private theorem core_leNatBits :
    CorePolyTimeFn (fun p => natToBits (if bitsToNat (fstWord p) ≤ bitsToNat (sndWord p) then 1 else 0)) := by
  have hacc : CorePolyTimeFn (fun q : Word => fstWord (sndWord q)) := core_fst_of core_snd
  have hr1 := core_fst_of (core_fst_of hacc); have hr2 := core_snd_of (core_fst_of hacc)
  have hfl := core_snd_of hacc
  have hb1 := core_comp core_headBit hr1; have hb2 := core_comp core_headBit hr2
  have hstep : CorePolyTimeFn (fun q => leBitsStep ((fstWord q).headD false)
      (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_pair (core_pair (core_tailW_of hr1) (core_tailW_of hr2))
      (core_ite hb1
        (core_ite hb2 hfl (core_const []))
        (core_ite hb2 (core_const [true]) hfl))).of_eq fun q => by
      dsimp only [leBitsStep]
      cases fstWord (fstWord (fstWord (sndWord q))) with
      | nil =>
          cases sndWord (fstWord (fstWord (sndWord q))) with
          | nil => rfl
          | cons b2 _ => cases b2 <;> rfl
      | cons b1 _ =>
          cases sndWord (fstWord (fstWord (sndWord q))) with
          | nil => cases b1 <;> rfl
          | cons b2 _ => cases b1 <;> cases b2 <;> rfl
  have hxs := core_append core_fst core_snd
  have hinit := core_pair (core_pair core_fst core_snd) (core_const [true])
  have hloop := core_loopBits_bounded hxs hinit hstep
    (fun u acc => ∃ r1 r2 f, acc = pairWord (pairWord r1 r2) f ∧
      r1.length ≤ (fstWord u).length ∧ r2.length ≤ (sndWord u).length ∧ f.length ≤ 1) 7 1
    (fun u => ⟨fstWord u, sndWord u, [true], rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩)
    (fun u _ acc ⟨r1, r2, f, hacc, h1, h2, hf⟩ => by
      subst hacc
      have hf1 := fstWord_length_le u; have hf2 := sndWord_length_le u
      refine ⟨by rw [pairWord_length, pairWord_length, Nat.pow_one]; omega, ?_⟩
      dsimp only [leBitsStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      refine ⟨r1.tail, r2.tail, _, rfl, Nat.le_trans (length_tail_le r1) h1,
        Nat.le_trans (length_tail_le r2) h2, ?_⟩
      by_cases h : (r1.headD false == r2.headD false) = true
      · rw [ite_true_eq h]; exact hf
      · rw [ite_false_eq h]; cases r1.headD false <;> simp)
  have hfold : ∀ (xs r1 r2 : Word) (flg : Bool) (u : Word),
      r1.length ≤ xs.length → r2.length ≤ xs.length →
      xs.foldl (fun a b => leBitsStep b a u)
        (pairWord (pairWord r1 r2) (if flg then [true] else [])) =
      pairWord (pairWord [] [])
        (if bitsToNat r1 < bitsToNat r2 ∨ (bitsToNat r1 = bitsToNat r2 ∧ flg = true)
          then [true] else []) := by
    intro xs; induction xs with
    | nil =>
        intro r1 r2 flg u h1 h2
        cases r1 with
        | cons _ _ => simp at h1
        | nil =>
            cases r2 with
            | cons _ _ => simp at h2
            | nil => cases flg <;> simp [bitsToNat]
    | cons d xs ih =>
        intro r1 r2 flg u h1 h2
        rw [List.foldl_cons]
        let b1 := r1.headD false; let b2 := r2.headD false
        let flg' := if b1 == b2 then flg else !b1
        have hstep_l : leBitsStep d
            (pairWord (pairWord r1 r2) (if flg then [true] else [])) u =
            pairWord (pairWord r1.tail r2.tail) (if flg' then [true] else []) := by
          dsimp only [leBitsStep, flg', b1, b2]
          simp only [fstWord_pairWord, sndWord_pairWord]
          congr 1
          have hbool : ∀ (c1 c2 f : Bool),
              (if (c1 == c2) = true then if f = true then [true] else []
                else if c1 = true then [] else [true]) =
              if (if (c1 == c2) = true then f else !c1) = true then [true] else [] := by
            intro c1 c2 f; cases c1 <;> cases c2 <;> cases f <;> rfl
          exact hbool (r1.headD false) (r2.headD false) flg
        rw [hstep_l, ih r1.tail r2.tail flg' u
          (length_tail_le_of_le_succ h1) (length_tail_le_of_le_succ h2)]
        have hdecomp : ∀ w : Word, bitsToNat w = 2 * bitsToNat w.tail + if w.headD false then 1 else 0 :=
          fun w => by cases w <;> rfl
        have hiff : (bitsToNat r1.tail < bitsToNat r2.tail ∨
            (bitsToNat r1.tail = bitsToNat r2.tail ∧ flg' = true)) ↔
            (bitsToNat r1 < bitsToNat r2 ∨ (bitsToNat r1 = bitsToNat r2 ∧ flg = true)) := by
          rw [hdecomp r1, hdecomp r2]
          exact leBitsStep_arith (bitsToNat r1.tail) (bitsToNat r2.tail)
            (r1.headD false) (r2.headD false) flg
        by_cases hc : bitsToNat r1 < bitsToNat r2 ∨ (bitsToNat r1 = bitsToNat r2 ∧ flg = true)
        · rw [ite_true_eq (hiff.mpr hc), ite_true_eq hc]
        · rw [ite_false_eq (fun h => hc (hiff.mp h)), ite_false_eq hc]
  exact (core_snd_of hloop).of_eq fun p => by
    have h0 := congrArg sndWord (hfold (fstWord p ++ sndWord p) (fstWord p) (sndWord p) true p
      (by rw [List.length_append]; exact Nat.le_add_right _ _)
      (by rw [List.length_append]; exact Nat.le_add_left _ _))
    rw [sndWord_pairWord, ite_true_eq rfl] at h0; rw [h0]
    by_cases hle : bitsToNat (fstWord p) ≤ bitsToNat (sndWord p)
    · rw [ite_true_eq hle,
        ite_true_eq (by rcases Nat.lt_or_eq_of_le hle with h | h; exact Or.inl h; exact Or.inr ⟨h, rfl⟩)]
      rw [show (1 : Nat) = 0 + 1 from rfl, natToBits_succ, natToBits_zero]; rfl
    · have hnor : ¬(bitsToNat (fstWord p) < bitsToNat (sndWord p) ∨
          (bitsToNat (fstWord p) = bitsToNat (sndWord p) ∧ true = true)) := by
        rintro (hlt | ⟨heq, _⟩)
        · exact hle (Nat.le_of_lt hlt)
        · exact hle (Nat.le_of_eq heq)
      rw [ite_false_eq hle, ite_false_eq hnor, natToBits_zero]

private theorem core_smashBits :
    CorePolyTimeFn (fun p => natToBits (smash (bitsToNat (fstWord p)) (bitsToNat (sndWord p)))) := by
  have hmul := core_unaryLenMul (core_comp canonBits_core core_fst) (core_comp canonBits_core core_snd)
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (false :: out)
  have hacc : CorePolyTimeFn (fun q : Word => fstWord (sndWord q)) := core_fst_of core_snd
  have hrem := core_fst_of hacc; have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun q => step ((fstWord q).headD false)
      (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) (core_consBit_of hout false))).of_eq
      fun q => by dsimp only [step]; cases fstWord (fstWord (sndWord q)) <;> rfl
  have hloop := core_loopBits_bounded hmul (core_pair hmul (core_const [true])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧
      rem.length + out.length =
        (natToBits (bitsToNat (fstWord u))).length *
          (natToBits (bitsToNat (sndWord u))).length + 1) 5 2
    (fun u => ⟨List.replicate ((natToBits (bitsToNat (fstWord u))).length *
      (natToBits (bitsToNat (sndWord u))).length) true, [true], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      have hf1 : (natToBits (bitsToNat (fstWord u))).length ≤ u.length := by
        rw [natToBits_length_eq_bitLen]
        exact Nat.le_trans (bitLen_bitsToNat_le _) (fstWord_length_le u)
      have hf2 : (natToBits (bitsToNat (sndWord u))).length ≤ u.length := by
        rw [natToBits_length_eq_bitLen]
        exact Nat.le_trans (bitLen_bitsToNat_le _) (sndWord_length_le u)
      have hsq : (natToBits (bitsToNat (fstWord u))).length *
          (natToBits (bitsToNat (sndWord u))).length ≤ (u.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      have h1 : 1 ≤ (u.length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨by rw [pairWord_length]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hl⟩
      | cons _ rs => exact ⟨rs, false :: out, by simp [step], by simp at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) =
        pairWord [] (List.replicate rem.length false ++ out) := by
    intro xs; induction xs with
    | nil => intro rem out u h; cases rem with | nil => simp | cons _ _ => simp at h
    | cons _ xs ih =>
        intro rem out u h; cases rem with
        | nil => simp at h
        | cons _ rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            rw [ih rs (false :: out) u (by simpa using h)]
            simp only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
  exact (core_snd_of hloop).of_eq fun p => by
    let n1 := (natToBits (bitsToNat (fstWord p))).length * (natToBits (bitsToNat (sndWord p))).length
    have h0 := congrArg sndWord (hfold (List.replicate n1 true) (List.replicate n1 true) [true] p rfl)
    simp only [sndWord_pairWord, List.length_replicate] at h0
    rw [h0]; unfold smash; rw [natToBits_two_pow]; dsimp only [n1]
    rw [natToBits_length_eq_bitLen, natToBits_length_eq_bitLen]

private theorem core_encodeNatVec : ∀ {m : Nat} {fs : Fin m → Word → Word},
    (∀ j, CorePolyTimeFn (fs j)) →
    CorePolyTimeFn (fun w => encodeNatVec (fun j => bitsToNat (fs j w)))
  | 0, _, _ => core_const []
  | _ + 1, fs, hfs =>
      (core_pair (core_comp canonBits_core (hfs 0))
        (core_encodeNatVec (fs := fun j => fs j.succ) (fun j => hfs j.succ))).of_eq fun _ => rfl

private theorem pv1_lrn_to_corePolyTimeFn {k : Nat}
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (hbs : CorePolyTimeFn (fun w => natToBits (evalPV1Pure base (decodeNatVec w))))
    (hs0 : CorePolyTimeFn (fun w => natToBits (evalPV1Pure step0 (decodeNatVec w))))
    (hs1 : CorePolyTimeFn (fun w => natToBits (evalPV1Pure step1 (decodeNatVec w))))
    (hbd : CorePolyTimeFn (fun w => natToBits (evalPV1Pure bound (decodeNatVec w)))) :
    CorePolyTimeFn (fun w => natToBits (evalPV1Pure (.lrn base step0 step1 bound) (decodeNatVec w))) := by
  let s0Fn : Word → Word := fun w => natToBits (evalPV1Pure step0 (decodeNatVec w))
  let s1Fn : Word → Word := fun w => natToBits (evalPV1Pure step1 (decodeNatVec w))
  let bdFn : Word → Word := fun w => natToBits (evalPV1Pure bound (decodeNatVec w))
  let bsFn : Word → Word := fun w => natToBits (evalPV1Pure base (decodeNatVec w))
  have hxs : CorePolyTimeFn (fun u => (natToBits (decodeNatVec (k := k + 1) u 0)).reverse) :=
    core_comp core_reverse_word (core_projCanonWord (k := k + 1) 0)
  have hinit : CorePolyTimeFn (fun u => pairWord [] (bsFn (sndWord u))) :=
    core_pair (core_const []) (core_comp hbs core_snd)
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hu : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hrest : CorePolyTimeFn (fun p => sndWord (sndWord (sndWord p))) := core_snd_of hu
  let outP := (lenPoly base).max (lenPoly bound)
  let st : Bool → Word → Word → Word := fun _ acc u =>
    let rem := fstWord acc; let cur := fstWord (sndWord acc); let val := sndWord (sndWord acc)
    if rem.isEmpty then acc
    else
      let b := rem.headD false
      let rest := sndWord u
      let cur' := if cur.isEmpty && !b then [] else b :: cur
      let raw := if b then s1Fn (pairWord cur' (pairWord val rest))
        else s0Fn (pairWord cur' (pairWord val rest))
      let bval := bdFn (pairWord cur' rest)
      let val' := if cur'.isEmpty then val
        else if bitsToNat raw ≤ bitsToNat bval then raw else bval
      pairWord rem.tail (pairWord cur' val')
  have hrem3 := core_fst_of hacc
  have hst_acc := core_snd_of hacc
  have hcur3 := core_fst_of hst_acc
  have hval3 := core_snd_of hst_acc
  have hb3 := core_comp core_headBit hrem3
  let cur3'Fn : Word → Word := fun p =>
    if (fstWord (sndWord (fstWord (sndWord p)))).isEmpty &&
      !((fstWord (fstWord (sndWord p))).headD false)
    then []
    else (fstWord (fstWord (sndWord p))).headD false :: fstWord (sndWord (fstWord (sndWord p)))
  have hcur3' : CorePolyTimeFn cur3'Fn :=
    (core_ite hb3 (core_consBit_of hcur3 true)
      (core_ite (core_isNil_of hcur3) (core_const []) (core_consBit_of hcur3 false))).of_eq
      fun p => by
        dsimp only [cur3'Fn]
        cases fstWord (fstWord (sndWord p)) with
        | nil => cases fstWord (sndWord (fstWord (sndWord p))) <;> rfl
        | cons b _ => cases b <;> cases fstWord (sndWord (fstWord (sndWord p))) <;> rfl
  have harg3 := core_pair hcur3' (core_pair hval3 hrest)
  let raw3Fn : Word → Word := fun p =>
    if (fstWord (fstWord (sndWord p))).headD false then
      s1Fn (pairWord (cur3'Fn p) (pairWord (sndWord (sndWord (fstWord (sndWord p))))
        (sndWord (sndWord (sndWord p)))))
    else
      s0Fn (pairWord (cur3'Fn p) (pairWord (sndWord (sndWord (fstWord (sndWord p))))
        (sndWord (sndWord (sndWord p)))))
  have hraw3 : CorePolyTimeFn raw3Fn :=
    (core_ite hb3 (core_comp hs1 harg3) (core_comp hs0 harg3)).of_eq fun p => by
      dsimp only [raw3Fn]
      cases fstWord (fstWord (sndWord p)) with | nil => rfl | cons b _ => cases b <;> rfl
  have hbval3 := core_comp hbd (core_pair hcur3' hrest)
  let val3'Fn : Word → Word := fun p =>
    if (cur3'Fn p).isEmpty then sndWord (sndWord (fstWord (sndWord p)))
    else if bitsToNat (raw3Fn p) ≤
        bitsToNat (bdFn (pairWord (cur3'Fn p) (sndWord (sndWord (sndWord p)))))
      then raw3Fn p
      else bdFn (pairWord (cur3'Fn p) (sndWord (sndWord (sndWord p))))
  have hval3' : CorePolyTimeFn val3'Fn :=
    (core_iteBool (core_isNil_of hcur3') hval3
      (core_ite (core_comp core_leNatBits (core_pair hraw3 hbval3)) hraw3 hbval3)).of_eq
      fun p => by
        dsimp only [val3'Fn]
        simp only [fstWord_pairWord, sndWord_pairWord]
        cases he : (cur3'Fn p).isEmpty with
        | true => rfl
        | false =>
            rw [ite_false_eq Bool.false_ne_true]
            by_cases hle : bitsToNat (raw3Fn p) ≤
                bitsToNat (bdFn (pairWord (cur3'Fn p) (sndWord (sndWord (sndWord p)))))
            · rw [ite_true_eq hle, ite_true_eq hle, show natToBits 1 = [true] from by
                rw [show (1 : Nat) = 0 + 1 from rfl, natToBits_succ, natToBits_zero]; rfl]; rfl
            · rw [ite_false_eq hle, ite_false_eq hle, natToBits_zero]; rfl
  have hstep3 : CorePolyTimeFn (fun p => st ((fstWord p).headD false)
      (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem3) hacc
      (core_pair (core_tailW_of hrem3) (core_pair hcur3' hval3'))).of_eq fun _ => rfl
  let evalAt : Word → Nat → Nat := fun u c =>
    evalLRN (evalPV1Pure base (tailEnv (decodeNatVec (k := k + 1) u)))
      (fun cur prev => evalPV1Pure step0 (consEnv cur (consEnv prev (tailEnv (decodeNatVec (k := k + 1) u)))))
      (fun cur prev => evalPV1Pure step1 (consEnv cur (consEnv prev (tailEnv (decodeNatVec (k := k + 1) u)))))
      (fun cur => evalPV1Pure bound (consEnv cur (tailEnv (decodeNatVec (k := k + 1) u)))) c
  have hstep_eq : ∀ (u : Word) (b : Bool) (rs : Word) (c : Nat),
      st false (pairWord (b :: rs) (pairWord (natToBits c) (natToBits (evalAt u c)))) u =
      pairWord rs (pairWord (natToBits (2 * c + if b then 1 else 0))
        (natToBits (evalAt u (2 * c + if b then 1 else 0)))) := by
    intro u b rs c
    let restV := tailEnv (decodeNatVec (k := k + 1) u)
    let c' := 2 * c + if b then 1 else 0
    have hcur'_eq : (if (natToBits c).isEmpty && !b then [] else b :: natToBits c) =
        natToBits c' := by
      dsimp only [c']; cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true, Nat.add_zero]
        exact (natToBits_two_mul c).symm
      · simp only [↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true]
        exact (natToBits_two_mul_succ c).symm
    dsimp only [st]
    simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
      ↓reduceIte, List.headD_cons, List.tail_cons, hcur'_eq]
    congr 2
    cases hc' : c' with
    | zero =>
        cases b
        · have hc0 : c = 0 := by dsimp only [c'] at hc'; omega
          subst hc0; rw [natToBits_zero]; rfl
        · dsimp only [c'] at hc'; cases hc'
    | succ m =>
        have hne : (natToBits (m + 1)).isEmpty = false := by rw [natToBits_succ]; rfl
        have hdiv : (m + 1) / 2 = c := by
          dsimp only [c'] at hc'
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc'
            rw [← hc', Nat.mul_div_right _ Nat.zero_lt_two]
          · simp only [↓reduceIte] at hc'
            rw [← hc', two_mul_add_one_div_two]
        have hmod_iff : (m + 1) % 2 = 0 ↔ b = false := by
          dsimp only [c'] at hc'
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc'
            exact iff_of_true (by rw [← hc', Nat.mul_mod_right]) rfl
          · simp only [↓reduceIte] at hc'
            exact iff_of_false (by rw [← hc', Nat.mul_add_mod]; exact Nat.one_ne_zero)
              (Bool.false_ne_true.symm)
        have hdec1 : decodeNatVec (k := k + 2)
            (pairWord (natToBits (m + 1)) (pairWord (natToBits (evalAt u c)) (sndWord u))) =
            consEnv (m + 1) (consEnv (evalAt u c) restV) := by
          simp only [decodeNatVec, fstWord_pairWord, sndWord_pairWord, bitsToNat_natToBits]; rfl
        have hdec2 : decodeNatVec (k := k + 1) (pairWord (natToBits (m + 1)) (sndWord u)) =
            consEnv (m + 1) restV := by
          simp only [decodeNatVec, fstWord_pairWord, sndWord_pairWord, bitsToNat_natToBits]; rfl
        rw [ite_false_eq (by rw [hne]; exact Bool.false_ne_true)]
        have hc'_rhs : (2 * c + if b = true then 1 else 0) = m + 1 := hc'
        rw [hc'_rhs]
        conv_rhs => dsimp only [evalAt]; rw [evalLRN_succ, hdiv]
        change (if bitsToNat (if b = true then s1Fn _ else s0Fn _) ≤ bitsToNat (bdFn _)
          then if b = true then s1Fn _ else s0Fn _ else bdFn _) =
          natToBits (Nat.min (if (m + 1) % 2 = 0
            then evalPV1Pure step0 (consEnv (m + 1) (consEnv (evalAt u c) restV))
            else evalPV1Pure step1 (consEnv (m + 1) (consEnv (evalAt u c) restV)))
            (evalPV1Pure bound (consEnv (m + 1) restV)))
        dsimp only [s0Fn, s1Fn, bdFn]
        cases b
        · have hm0 : (m + 1) % 2 = 0 := hmod_iff.mpr rfl
          simp only [Bool.false_eq_true, ↓reduceIte, hm0, hdec1, hdec2, bitsToNat_natToBits]
          by_cases hle : evalPV1Pure step0 (consEnv (m + 1) (consEnv (evalAt u c) restV)) ≤
              evalPV1Pure bound (consEnv (m + 1) restV)
          · rw [ite_true_eq hle, nat_min_eq_left hle]
          · rw [ite_false_eq hle, nat_min_eq_right (Nat.le_of_not_le hle)]
        · have hm1 : (m + 1) % 2 ≠ 0 := fun h => Bool.false_ne_true (hmod_iff.mp h).symm
          simp only [↓reduceIte, hm1, hdec1, hdec2, bitsToNat_natToBits]
          by_cases hle : evalPV1Pure step1 (consEnv (m + 1) (consEnv (evalAt u c) restV)) ≤
              evalPV1Pure bound (consEnv (m + 1) restV)
          · rw [ite_true_eq hle, nat_min_eq_left hle]
          · rw [ite_false_eq hle, nat_min_eq_right (Nat.le_of_not_le hle)]
  let Inv3 : Word → Word → Prop := fun u acc =>
    ∃ (rem : Word) (c : Nat),
      rem.length + bitLen c ≤ u.length ∧
      acc = pairWord rem (pairWord (natToBits c) (natToBits (evalAt u c)))
  have hloop_pair : CorePolyTimeFn (fun u =>
      (natToBits (decodeNatVec (k := k + 1) u 0)).reverse.foldl (fun acc b => st b acc u)
        (pairWord (natToBits (decodeNatVec (k := k + 1) u 0)).reverse (pairWord [] (bsFn (sndWord u))))) := by
    refine core_loopBits_bounded hxs (core_pair hxs hinit) hstep3 Inv3
      (outP.coeff + 6) (max outP.deg 1) ?_ ?_
    · intro u
      refine ⟨(natToBits (decodeNatVec (k := k + 1) u 0)).reverse, 0, ?_, ?_⟩
      · rw [List.length_reverse, natToBits_length_eq_bitLen, bitLen_zero, Nat.add_zero]
        exact Nat.le_trans (bitLen_le_maxBitLen (decodeNatVec (k := k + 1) u) 0)
          (maxBitLen_decodeNatVec_le u)
      · dsimp only [evalAt, bsFn]; rw [natToBits_zero, evalLRN]; rfl
    · rintro u b_ig acc ⟨rem, c, hlen, hacc⟩
      subst hacc
      let restV := tailEnv (decodeNatVec (k := k + 1) u)
      have hrestM : maxBitLen restV ≤ u.length :=
        Nat.le_trans (maxBitLen_tailEnv_le _) (maxBitLen_decodeNatVec_le u)
      have hval_bl : bitLen (evalAt u c) ≤ outP.eval u.length := by
        dsimp only [evalAt]; cases c with
        | zero =>
            rw [evalLRN]
            exact Nat.le_trans (pv1_poly_bitLen base restV)
              (Nat.le_trans ((lenPoly base).eval_mono hrestM) (PolyBound.le_eval_max_left _ _ _))
        | succ m =>
            rw [evalLRN]
            have hcm : maxBitLen (consEnv (m + 1) restV) ≤ u.length := by
              rw [maxBitLen_consEnv]
              exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_add_left _ _) hlen, hrestM⟩
            exact Nat.le_trans (bitLen_min_le_right _ _)
              (Nat.le_trans (pv1_poly_bitLen bound _)
                (Nat.le_trans ((lenPoly bound).eval_mono hcm) (PolyBound.le_eval_max_right _ _ _)))
      have h1 : 1 ≤ (u.length + 1) ^ max outP.deg 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hu_le : u.length ≤ (u.length + 1) ^ max outP.deg 1 :=
        Nat.le_trans (Nat.le_succ _) (Nat.le_trans (by rw [Nat.pow_one])
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)))
      have hout_le : outP.eval u.length ≤ outP.coeff * (u.length + 1) ^ max outP.deg 1 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _))
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length, natToBits_length_eq_bitLen, natToBits_length_eq_bitLen,
          Nat.add_mul]
        omega
      · cases rem with
        | nil =>
            rw [show st b_ig (pairWord [] (pairWord (natToBits c) (natToBits (evalAt u c)))) u =
              pairWord [] (pairWord (natToBits c) (natToBits (evalAt u c))) from by dsimp only [st]; simp]
            exact ⟨[], c, hlen, rfl⟩
        | cons b rs =>
            have hbl_c' : bitLen (2 * c + if b then 1 else 0) ≤ bitLen c + 1 := by
              cases b; exact bitLen_s0_le c; rw [ite_true_eq rfl, bitLen_s1]
            have hign : st b_ig (pairWord (b :: rs) (pairWord (natToBits c) (natToBits (evalAt u c)))) u =
                st false (pairWord (b :: rs) (pairWord (natToBits c) (natToBits (evalAt u c)))) u := rfl
            rw [hign, hstep_eq]; rw [List.length_cons, Nat.add_right_comm, Nat.add_assoc] at hlen
            exact ⟨rs, 2 * c + if b then 1 else 0,
              Nat.le_trans (Nat.add_le_add_left hbl_c' rs.length) hlen, rfl⟩
  have hfold : ∀ (xs rem : Word) (c : Nat) (u : Word), rem.length = xs.length →
      xs.foldl (fun acc b => st b acc u)
        (pairWord rem (pairWord (natToBits c) (natToBits (evalAt u c)))) =
      pairWord [] (pairWord (natToBits (bitsToNat (rem.reverse ++ natToBits c)))
        (natToBits (evalAt u (bitsToNat (rem.reverse ++ natToBits c))))) := by
    intro xs; induction xs with
    | nil => intro rem c u h; cases rem with | nil => simp | cons _ _ => simp at h
    | cons b_ig xs ih =>
        intro rem c u h; cases rem with
        | nil => simp at h
        | cons b rs =>
            simp only [List.foldl_cons]
            have hign : st b_ig (pairWord (b :: rs) (pairWord (natToBits c) (natToBits (evalAt u c)))) u =
                st false (pairWord (b :: rs) (pairWord (natToBits c) (natToBits (evalAt u c)))) u := rfl
            rw [hign, hstep_eq, ih rs (2 * c + if b then 1 else 0) u (by simpa using h)]
            rw [show bitsToNat (rs.reverse ++ natToBits (2 * c + if b then 1 else 0)) =
                bitsToNat ((b :: rs).reverse ++ natToBits c) from by
              simp only [List.reverse_cons, List.append_assoc, List.singleton_append, bitsToNat_append,
                bitsToNat, bitsToNat_natToBits]]
  exact (core_snd_of (core_snd_of hloop_pair)).of_eq fun u => by
    have h0 := congrArg (fun p => sndWord (sndWord p))
      (hfold (natToBits (decodeNatVec (k := k + 1) u 0)).reverse
        (natToBits (decodeNatVec (k := k + 1) u 0)).reverse 0 u rfl)
    simp only [sndWord_pairWord, List.reverse_reverse, natToBits_zero, List.append_nil,
      bitsToNat_natToBits] at h0
    rw [show bsFn (sndWord u) = natToBits (evalAt u 0) from by
      dsimp only [evalAt, bsFn]; rw [evalLRN]; rfl, h0]; rfl

/-- **Constructive `PV₁` → `CorePolyTimeFn` Compiler (`pv1_to_corePolyTimeFn`):**
Every pure Cobham `PV₁` function `f : PV1Func false k` compiles to a pure functional `WordExpr`
program computing `w ↦ natToBits (evalPV1Pure f (decodeNatVec w))` in polynomial time. -/
theorem pv1_to_corePolyTimeFn : ∀ {k : Nat} (f : PV1Func false k),
    CorePolyTimeFn (fun w => natToBits (evalPV1Pure f (decodeNatVec w)))
  | _, .zero _ =>
      (core_const []).of_eq fun _ => by
        simp [evalPV1Pure, evalPV1, natToBits, WindowCollapseAndMetaComplexity.natToBits]
  | _, .proj i => core_projCanonWord i
  | _, .s0 =>
      (core_iteBool (core_isNil_of (core_projCanonWord (k := 1) 0)) (core_const [])
        (core_consBit_of (core_projCanonWord (k := 1) 0) false)).of_eq fun w => by
        simpa only [evalPV1Pure, evalPV1] using (natToBits_two_mul (decodeNatVec (k := 1) w 0)).symm
  | _, .s1 =>
      (core_consBit_of (core_projCanonWord (k := 1) 0) true).of_eq fun w => by
        simpa only [evalPV1Pure, evalPV1] using (natToBits_two_mul_succ (decodeNatVec (k := 1) w 0)).symm
  | _, .half =>
      (core_tailW_of (core_projCanonWord (k := 1) 0)).of_eq fun w => by
        simpa only [evalPV1Pure, evalPV1] using (natToBits_div_two (decodeNatVec (k := 1) w 0)).symm
  | _, .smash =>
      (core_comp core_smashBits
        (core_pair (core_projCanonWord (k := 2) 0) (core_projCanonWord (k := 2) 1))).of_eq
        fun w => by simp only [evalPV1Pure, evalPV1, fstWord_pairWord, sndWord_pairWord, bitsToNat_natToBits]
  | _, .cond =>
      (core_iteBool (core_isNil_of (core_projCanonWord (k := 3) 0))
        (core_projCanonWord (k := 3) 2) (core_projCanonWord (k := 3) 1)).of_eq fun w => by
        simp only [evalPV1Pure, evalPV1]
        cases h0 : decodeNatVec (k := 3) w 0 with
        | zero => rw [natToBits_zero, List.isEmpty_nil, ite_true_eq rfl, ite_true_eq rfl]
        | succ m =>
            have hne : (natToBits (m + 1)).isEmpty = false := by rw [natToBits_succ]; rfl
            rw [hne, ite_false_eq Bool.false_ne_true, ite_false_eq (Nat.succ_ne_zero m)]
  | _, .eqB =>
      (core_ite (core_eq (core_projCanonWord (k := 2) 0) (core_projCanonWord (k := 2) 1))
        (core_const [true]) (core_const [])).of_eq fun w => by
        simp only [evalPV1Pure, evalPV1]
        by_cases h : decodeNatVec (k := 2) w 0 = decodeNatVec (k := 2) w 1
        · simp [h, natToBits, WindowCollapseAndMetaComplexity.natToBits]
        · have hne : natToBits (decodeNatVec (k := 2) w 0) ≠ natToBits (decodeNatVec (k := 2) w 1) :=
            fun heq => h (natToBits_injective heq)
          simp [h, hne, natToBits, WindowCollapseAndMetaComplexity.natToBits]
  | _, .leB =>
      (core_comp core_leNatBits
        (core_pair (core_projCanonWord (k := 2) 0) (core_projCanonWord (k := 2) 1))).of_eq
        fun w => by simp only [evalPV1Pure, evalPV1, fstWord_pairWord, sndWord_pairWord, bitsToNat_natToBits]
  | _, .comp g hs =>
      let ih_g := pv1_to_corePolyTimeFn g
      let ih_hs : ∀ j, CorePolyTimeFn (fun w => natToBits (evalPV1Pure (hs j) (decodeNatVec w))) :=
        fun j => pv1_to_corePolyTimeFn (hs j)
      (core_comp ih_g (core_encodeNatVec ih_hs)).of_eq fun w => by
        simp only [evalPV1Pure, evalPV1, bitsToNat_natToBits, decodeNatVec_encodeNatVec]
  | _, .lrn base step0 step1 bound =>
      pv1_lrn_to_corePolyTimeFn base step0 step1 bound
        (pv1_to_corePolyTimeFn base) (pv1_to_corePolyTimeFn step0)
        (pv1_to_corePolyTimeFn step1) (pv1_to_corePolyTimeFn bound)
  | _, .oracleF hb => by cases hb
  | _, .oracleG hb => by cases hb

/-- **Constructive `PV₁` → Clocked `BinaryMachine` Compilation (`pv1_to_bmPolyTimeFn`):**
Every pure Cobham `PV₁` function `f : PV1Func false k` compiles directly into a physical
polynomial-time clocked `BinaryMachine` transducer (`BMPolyTimeFn`) via `CorePolyTimeFn` and
`HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`. -/
theorem pv1_to_bmPolyTimeFn {k : Nat} (f : PV1Func false k) :
    BMPolyTimeFn (fun w => natToBits (evalPV1Pure f (decodeNatVec w))) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp (pv1_to_corePolyTimeFn f)

/-! ## Section 2: Krajíček–Pudlák–Takeuti (1991) `KPT` Student–Teacher Witnessing for `PV₁` -/

/-- Lift a context renaming `r : Fin ctx₁ → Fin ctx₂` under two bound variables (`z` at `0`, `y` at `1`). -/
def liftRen2 {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) : Fin (ctx₁ + 2) → Fin (ctx₂ + 2) :=
  Fin.cases 0 (Fin.cases 1 (fun i => (r i).succ.succ))

/-- Substitution instantiating `target(z, y, x̄)` (in `ctx + 2` variables) with fresh eigenvariable
`z = var 0` and candidate witness `y = t.rename Fin.succ` in context `ctx + 1`. -/
def substWitEigen {b : Bool} {ctx : Nat} (t : PV1Term b ctx) :
    Fin (ctx + 2) → PV1Term b (ctx + 1) :=
  Fin.cases (.var 0) (Fin.cases (t.rename Fin.succ) (fun i => .var i.succ))

/-- Evaluating `target.subst (substWitEigen t)` at `consEnv z ρ` evaluates `target` at `(z, t(ρ), ρ)`. -/
theorem evalQF_substWitEigen (α : OracleFamily) {b : Bool} {ctx : Nat}
    (z : Nat) (ρ : Fin ctx → Nat) (t : PV1Term b ctx) (target : PV1QFFormula b (ctx + 2)) :
    evalQF α (consEnv z ρ) (target.subst (substWitEigen t)) =
      evalQF α (consEnv z (consEnv (evalTerm α ρ t) ρ)) target := by
  rw [evalQF_subst]; congr 1; funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases with | zero => exact evalTerm_weaken α z ρ t | succ _ => rfl

/-- Weakening a `∀∃∀` matrix `target : PV1QFFormula b (ctx + 2)` under binders `z` (`0`) and `y` (`1`)
ignores the newly inserted variable `v` at index `2`. -/
theorem evalQF_weakenTarget2 (α : OracleFamily) {b : Bool} {ctx : Nat}
    (z y v : Nat) (ρ : Fin ctx → Nat) (target : PV1QFFormula b (ctx + 2)) :
    evalQF α (consEnv z (consEnv y (consEnv v ρ))) (target.rename (liftRen2 Fin.succ)) =
      evalQF α (consEnv z (consEnv y ρ)) target := by
  rw [evalQF_rename]; congr 1; funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

/-- Gentzen `LK` sequent calculus `PV1KPTProof` extending Cook's `PV₁` + open `PIND` with
`∃R` and `∀R` rules for `∀x̄ ∃y ∀z, target(z, y, x̄)` (`target` open `PV₁`).
The parameter `Θ : List (PV1Term b ctx)` holds active succedent formulas `∀z, target(z, t, x̄)`
introduced by `exR` and discharged into fresh eigenvariables by `allR`. -/
inductive PV1KPTProof (b : Bool) :
    ∀ {ctx : Nat}, List (PV1QFFormula b ctx) → List (PV1QFFormula b ctx) →
      List (PV1Term b ctx) → PV1QFFormula b (ctx + 2) → Prop
  | ax {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ : PV1QFFormula b ctx} :
      φ ∈ Γ → φ ∈ Δ → PV1KPTProof b Γ Δ Θ target
  | eqAx {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ : PV1QFFormula b ctx} :
      PV1EqAx b ctx φ → PV1KPTProof b Γ (φ :: Δ) Θ target
  | botL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} :
      .bot ∈ Γ → PV1KPTProof b Γ Δ Θ target
  | topR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} :
      .top ∈ Δ → PV1KPTProof b Γ Δ Θ target
  | negL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ : PV1QFFormula b ctx} :
      PV1KPTProof b Γ (φ :: Δ) Θ target → PV1KPTProof b (.neg φ :: Γ) Δ Θ target
  | negR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ : PV1QFFormula b ctx} :
      PV1KPTProof b (φ :: Γ) Δ Θ target → PV1KPTProof b Γ (.neg φ :: Δ) Θ target
  | conjL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ ψ : PV1QFFormula b ctx} :
      PV1KPTProof b (φ :: ψ :: Γ) Δ Θ target → PV1KPTProof b (.conj φ ψ :: Γ) Δ Θ target
  | conjR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ ψ : PV1QFFormula b ctx} :
      PV1KPTProof b Γ (φ :: Δ) Θ target → PV1KPTProof b Γ (ψ :: Δ) Θ target →
      PV1KPTProof b Γ (.conj φ ψ :: Δ) Θ target
  | disjL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ ψ : PV1QFFormula b ctx} :
      PV1KPTProof b (φ :: Γ) Δ Θ target → PV1KPTProof b (ψ :: Γ) Δ Θ target →
      PV1KPTProof b (.disj φ ψ :: Γ) Δ Θ target
  | disjR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ ψ : PV1QFFormula b ctx} :
      PV1KPTProof b Γ (φ :: ψ :: Δ) Θ target → PV1KPTProof b Γ (.disj φ ψ :: Δ) Θ target
  | implL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ ψ : PV1QFFormula b ctx} :
      PV1KPTProof b Γ (φ :: Δ) Θ target → PV1KPTProof b (ψ :: Γ) Δ Θ target →
      PV1KPTProof b (.impl φ ψ :: Γ) Δ Θ target
  | implR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} {φ ψ : PV1QFFormula b ctx} :
      PV1KPTProof b (φ :: Γ) (ψ :: Δ) Θ target → PV1KPTProof b Γ (.impl φ ψ :: Δ) Θ target
  | cut {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} (A : PV1QFFormula b ctx) :
      PV1KPTProof b Γ (A :: Δ) Θ target → PV1KPTProof b (A :: Γ) Δ Θ target →
      PV1KPTProof b Γ Δ Θ target
  | eqRefl {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} (t : PV1Term b ctx) :
      PV1KPTProof b Γ (.eq t t :: Δ) Θ target
  | eqSubst {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} (t₁ t₂ : PV1Term b ctx) (φ : PV1QFFormula b (ctx + 1)) :
      PV1KPTProof b (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂) :: Δ) Θ target
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (PV1QFFormula b ctx)} {Θ₁ Θ₂ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) → (∀ t ∈ Θ₁, t ∈ Θ₂) →
      PV1KPTProof b Γ₁ Δ₁ Θ₁ target → PV1KPTProof b Γ₂ Δ₂ Θ₂ target
  | pind {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} (φ : PV1QFFormula b (ctx + 1)) (t : PV1Term b ctx) :
      PV1KPTProof b Γ (φ.subst (substOne zeroTerm) :: Δ) Θ target →
      PV1KPTProof b (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) (Θ.map (·.rename Fin.succ))
        (target.rename (liftRen2 Fin.succ)) →
      PV1KPTProof b Γ (φ.subst (substOne t) :: Δ) Θ target
  | exR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} (t : PV1Term b ctx) :
      PV1KPTProof b Γ Δ (t :: Θ) target →
      PV1KPTProof b Γ Δ Θ target
  | allR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
      {target : PV1QFFormula b (ctx + 2)} (t : PV1Term b ctx) :
      PV1KPTProof b (Γ.map (·.rename Fin.succ))
        (target.subst (substWitEigen t) :: Δ.map (·.rename Fin.succ))
        (Θ.map (·.rename Fin.succ))
        (target.rename (liftRen2 Fin.succ)) →
      PV1KPTProof b Γ Δ (t :: Θ) target

/-- Embed any quantifier-free `PV1SeqProof b Γ Δ .bot` into `PV1KPTProof b Γ Δ Θ target`. -/
theorem PV1KPTProof.ofPV1Bot {b : Bool} {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)}
    (π : PV1SeqProof b Γ Δ .bot) :
    ∀ {Θ : List (PV1Term b ctx)} {target : PV1QFFormula b (ctx + 2)},
      PV1KPTProof b Γ Δ Θ target := by
  generalize hbot : (PV1QFFormula.bot : PV1QFFormula b (ctx + 1)) = tgt at π
  induction π with
  | ax h1 h2 => intro _ _; exact .ax h1 h2
  | eqAx h => intro _ _; exact .eqAx h
  | botL h => intro _ _; exact .botL h
  | topR h => intro _ _; exact .topR h
  | negL _ ih => intro _ _; exact .negL (ih hbot)
  | negR _ ih => intro _ _; exact .negR (ih hbot)
  | conjL _ ih => intro _ _; exact .conjL (ih hbot)
  | conjR _ _ ih1 ih2 => intro _ _; exact .conjR (ih1 hbot) (ih2 hbot)
  | disjL _ _ ih1 ih2 => intro _ _; exact .disjL (ih1 hbot) (ih2 hbot)
  | disjR _ ih => intro _ _; exact .disjR (ih hbot)
  | implL _ _ ih1 ih2 => intro _ _; exact .implL (ih1 hbot) (ih2 hbot)
  | implR _ ih => intro _ _; exact .implR (ih hbot)
  | cut A _ _ ih1 ih2 => intro _ _; exact .cut A (ih1 hbot) (ih2 hbot)
  | eqRefl t => intro _ _; exact .eqRefl t
  | eqSubst t₁ t₂ φ => intro _ _; exact .eqSubst t₁ t₂ φ
  | weaken hΓ hΔ _ ih => intro _ _; exact .weaken hΓ hΔ (fun _ h => h) (ih hbot)
  | exR _ _ ih =>
      intro Θ target
      subst hbot
      exact .cut .bot (.weaken (fun _ h => h) (fun _ h => h) (fun _ h => h) (ih rfl))
        (.botL List.mem_cons_self)
  | pind φ t _ _ ihBase ihStep =>
      intro Θ target
      subst hbot
      exact .pind φ t (ihBase rfl) (ihStep rfl)

/-- A `k`-round `PV₁` Student strategy in context `ctx`: at round `0` the Student proposes `move`
from `x̄`, receives Teacher counterexample `z₀`, and continues with `next` in context `ctx + 1`. -/
inductive PV1StudentStrategy (b : Bool) : Nat → Nat → Type
  | nil {ctx : Nat} : PV1StudentStrategy b ctx 0
  | cons {ctx k : Nat} (move : PV1Term b ctx) (next : PV1StudentStrategy b (ctx + 1) k) :
      PV1StudentStrategy b ctx (k + 1)

/-- Winning condition for a `k`-round `PV₁` Student strategy against a Teacher tuple `zs : Fin k → Nat`. -/
def PV1StudentStrategy.WinsOnTuple (α : OracleFamily) {b : Bool} :
    ∀ {ctx k : Nat}, PV1StudentStrategy b ctx k → (Fin ctx → Nat) →
      PV1QFFormula b (ctx + 2) → (Fin k → Nat) → Prop
  | _, 0, .nil, _, _, _ => False
  | _, _ + 1, .cons move next, ρ, target, zs =>
      evalQF α (consEnv (zs 0) (consEnv (evalTerm α ρ move) ρ)) target = true ∨
      next.WinsOnTuple α (consEnv (zs 0) ρ) (target.rename (liftRen2 Fin.succ)) (tailEnv zs)

/-- Extract the explicit `i`-th round `PV₁` term `f_i(z_{i-1}, ..., z_0, x̄)` in context `ctx + i`. -/
def PV1StudentStrategy.roundTerm {b : Bool} :
    ∀ {ctx k : Nat}, PV1StudentStrategy b ctx k → (i : Fin k) → PV1Term b (ctx + i.val)
  | _, 0, .nil, i => Fin.elim0 i
  | ctx, _ + 1, .cons move next, i =>
      Fin.cases move
        (fun j => (next.roundTerm j).rename
          (fun u => ⟨u.val, by have hu := u.isLt; change u.val < ctx + (j.val + 1); omega⟩)) i

/-- Extract the explicit `i`-th round `PV₁` function `f_i : PV1Func b (ctx + i.val)`. -/
def PV1StudentStrategy.roundFunc {b : Bool} {ctx k : Nat}
    (S : PV1StudentStrategy b ctx k) (i : Fin k) : PV1Func b (ctx + i.val) :=
  (S.roundTerm i).toFunc

/-- Execute a `k`-round `PV₁` Student strategy interactively against an adaptive Teacher
`T : List Nat → Nat → Nat` (which sees the transcript of prior proposals/counterexamples and
the current proposal `y`, and returns a counterexample `z`). Returns `some (i, y)` on the first
round `i` where `target(z, y, x̄) = true`. -/
def PV1StudentStrategy.runAdaptive (α : OracleFamily) {b : Bool} :
    ∀ {ctx k : Nat}, PV1StudentStrategy b ctx k → (Fin ctx → Nat) →
      PV1QFFormula b (ctx + 2) → (List Nat → Nat → Nat) → List Nat → Option (Fin k × Nat)
  | _, 0, .nil, _, _, _, _ => none
  | _, _ + 1, .cons move next, ρ, target, T, hist =>
      let y := evalTerm α ρ move
      let z := T hist y
      if evalQF α (consEnv z (consEnv y ρ)) target then
        some (0, y)
      else
        match next.runAdaptive α (consEnv z ρ) (target.rename (liftRen2 Fin.succ))
            T (hist ++ [y, z]) with
        | none => none
        | some (j, y') => some (j.succ, y')

/-- If `S` wins against every Teacher tuple `zs : Fin k → Nat`, then `S.runAdaptive` succeeds
against EVERY adaptive Teacher `T` with a winning round `(i, y)`. -/
theorem PV1StudentStrategy.runAdaptive_wins_of_tuple (α : OracleFamily) {b : Bool} :
    ∀ {ctx k : Nat} (S : PV1StudentStrategy b ctx k) (ρ : Fin ctx → Nat)
      (target : PV1QFFormula b (ctx + 2)) (T : List Nat → Nat → Nat) (hist : List Nat),
      (∀ zs : Fin k → Nat, S.WinsOnTuple α ρ target zs) →
      ∃ (i : Fin k) (y z : Nat),
        S.runAdaptive α ρ target T hist = some (i, y) ∧
        evalQF α (consEnv z (consEnv y ρ)) target = true
  | _, 0, .nil, _, _, _, _, h => False.elim (h (fun i => Fin.elim0 i))
  | _, _ + 1, .cons move next, ρ, target, T, hist, h => by
      let y := evalTerm α ρ move
      let z := T hist y
      cases hok : evalQF α (consEnv z (consEnv y ρ)) target with
      | true =>
          refine ⟨0, y, z, ?_, hok⟩
          simp only [PV1StudentStrategy.runAdaptive, y, z, hok, ↓reduceIte]
      | false =>
          have hnext : ∀ zs' : Fin _ → Nat, next.WinsOnTuple α (consEnv z ρ)
              (target.rename (liftRen2 Fin.succ)) zs' := by
            intro zs'
            rcases h (consEnv z zs') with h0 | htail
            · rw [consEnv_zero] at h0; rw [hok] at h0; cases h0
            · exact htail
          obtain ⟨j, y', z', hrun, hsat⟩ :=
            next.runAdaptive_wins_of_tuple α (consEnv z ρ) _ T (hist ++ [y, z]) hnext
          refine ⟨j.succ, y', z', ?_, ?_⟩
          · simp only [PV1StudentStrategy.runAdaptive, y, z, hok, Bool.false_eq_true, ↓reduceIte,
              hrun]
          · rwa [evalQF_weakenTarget2] at hsat

/-- Pad a `k`-round Student strategy with `d` trailing dummy rounds (`zeroTerm`) to reach `d + k`. -/
def PV1StudentStrategy.pad {b : Bool} :
    ∀ {ctx k : Nat} (d : Nat), PV1StudentStrategy b ctx k → PV1StudentStrategy b ctx (d + k)
  | _, 0, 0, .nil => .nil
  | _, 0, d + 1, .nil => .cons zeroTerm (PV1StudentStrategy.pad d .nil)
  | _, _ + 1, d, .cons move next => .cons move (PV1StudentStrategy.pad d next)

/-- Padding preserves winning against every Teacher tuple. -/
theorem PV1StudentStrategy.winsOnTuple_pad (α : OracleFamily) {b : Bool} :
    ∀ {ctx k : Nat} (d : Nat) (S : PV1StudentStrategy b ctx k) (ρ : Fin ctx → Nat)
      (target : PV1QFFormula b (ctx + 2)) (zs : Fin (d + k) → Nat),
      S.WinsOnTuple α ρ target (fun i => zs ⟨i.val, by omega⟩) →
      (S.pad d).WinsOnTuple α ρ target zs
  | _, 0, _, .nil, _, _, _, h => False.elim h
  | _, _ + 1, d, .cons move next, ρ, target, zs, h => by
      simp only [PV1StudentStrategy.pad, PV1StudentStrategy.WinsOnTuple] at h ⊢
      rcases h with h0 | htail
      · exact Or.inl h0
      · exact Or.inr (next.winsOnTuple_pad α d (consEnv (zs 0) ρ) _ (tailEnv zs) htail)

/-- Branch between two equal-round Student strategies using an open `PV₁` condition `c`. -/
def PV1StudentStrategy.ite {b : Bool} :
    ∀ {ctx k : Nat}, PV1QFFormula b ctx →
      PV1StudentStrategy b ctx k → PV1StudentStrategy b ctx k → PV1StudentStrategy b ctx k
  | _, 0, _, .nil, .nil => .nil
  | _, _ + 1, c, .cons m₁ n₁, .cons m₂ n₂ =>
      .cons (condTerm (.app c.toFunc PV1Term.var) m₁ m₂)
        (PV1StudentStrategy.ite (c.rename Fin.succ) n₁ n₂)

private theorem evalTerm_condFormula (α : OracleFamily) {b : Bool} {ctx : Nat}
    (ρ : Fin ctx → Nat) (c : PV1QFFormula b ctx) (m₁ m₂ : PV1Term b ctx) :
    evalTerm α ρ (condTerm (.app c.toFunc PV1Term.var) m₁ m₂) =
      if evalQF α ρ c then evalTerm α ρ m₁ else evalTerm α ρ m₂ := by
  have henv : (fun j : Fin ctx => evalTerm α ρ (PV1Term.var (b := b) j)) = ρ := rfl
  simp only [condTerm, evalTerm, evalPV1, vec3, Fin.val_zero, Fin.val_one, Fin.val_two,
    ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, evalPV1_qfToFunc]
  cases evalQF α ρ c <;> rfl

/-- Branching strategy `ite c S₁ S₂` wins whenever `c` holds and `S₁` wins, or `¬c` and `S₂` wins. -/
theorem PV1StudentStrategy.winsOnTuple_ite (α : OracleFamily) {b : Bool} :
    ∀ {ctx k : Nat} (c : PV1QFFormula b ctx) (S₁ S₂ : PV1StudentStrategy b ctx k)
      (ρ : Fin ctx → Nat) (target : PV1QFFormula b (ctx + 2)) (zs : Fin k → Nat),
      (evalQF α ρ c = true → S₁.WinsOnTuple α ρ target zs) →
      (evalQF α ρ c = false → S₂.WinsOnTuple α ρ target zs) →
      (PV1StudentStrategy.ite c S₁ S₂).WinsOnTuple α ρ target zs
  | _, 0, c, .nil, .nil, ρ, _, _, h1, h2 => by
      cases hc : evalQF α ρ c
      · exact h2 hc
      · exact h1 hc
  | _, _ + 1, c, .cons m₁ n₁, .cons m₂ n₂, ρ, target, zs, h1, h2 => by
      cases hc : evalQF α ρ c with
      | true =>
          rcases h1 hc with h0 | htail
          · left; rw [evalTerm_condFormula, hc]; exact h0
          · right
            refine PV1StudentStrategy.winsOnTuple_ite α (c.rename Fin.succ) n₁ n₂
              (consEnv (zs 0) ρ) _ (tailEnv zs) (fun _ => htail) ?_
            intro hf; rw [evalQF_weaken, hc] at hf; cases hf
      | false =>
          rcases h2 hc with h0 | htail
          · left; rw [evalTerm_condFormula, hc]; exact h0
          · right
            refine PV1StudentStrategy.winsOnTuple_ite α (c.rename Fin.succ) n₁ n₂
              (consEnv (zs 0) ρ) _ (tailEnv zs) ?_ (fun _ => htail)
            intro ht; rw [evalQF_weaken, hc] at ht; cases ht

/-- Branch between two strategies of arbitrary round counts `k₁, k₂` via padding to `max k₁ k₂`. -/
def PV1StudentStrategy.branch {b : Bool} {ctx k₁ k₂ : Nat} (c : PV1QFFormula b ctx)
    (S₁ : PV1StudentStrategy b ctx k₁) (S₂ : PV1StudentStrategy b ctx k₂) :
    PV1StudentStrategy b ctx (Nat.max k₁ k₂) :=
  let S₁' : PV1StudentStrategy b ctx (Nat.max k₁ k₂) :=
    (show (Nat.max k₁ k₂ - k₁) + k₁ = Nat.max k₁ k₂ from
      Nat.sub_add_cancel (Nat.le_max_left k₁ k₂)) ▸ S₁.pad (Nat.max k₁ k₂ - k₁)
  let S₂' : PV1StudentStrategy b ctx (Nat.max k₁ k₂) :=
    (show (Nat.max k₁ k₂ - k₂) + k₂ = Nat.max k₁ k₂ from
      Nat.sub_add_cancel (Nat.le_max_right k₁ k₂)) ▸ S₂.pad (Nat.max k₁ k₂ - k₂)
  PV1StudentStrategy.ite c S₁' S₂'

private theorem winsOnTuple_cast {b : Bool} {ctx k₁ k₂ : Nat} (h : k₁ = k₂)
    (α : OracleFamily) (S : PV1StudentStrategy b ctx k₁) (ρ : Fin ctx → Nat)
    (target : PV1QFFormula b (ctx + 2)) (zs : Fin k₂ → Nat)
    (hw : S.WinsOnTuple α ρ target (fun i => zs ⟨i.val, h ▸ i.isLt⟩)) :
    (h ▸ S).WinsOnTuple α ρ target zs := by
  subst h; exact hw

/-- Soundness of `PV1StudentStrategy.branch` for arbitrary round counts `k₁, k₂`. -/
theorem PV1StudentStrategy.winsOnTuple_branch (α : OracleFamily) {b : Bool} {ctx k₁ k₂ : Nat}
    (c : PV1QFFormula b ctx) (S₁ : PV1StudentStrategy b ctx k₁) (S₂ : PV1StudentStrategy b ctx k₂)
    (ρ : Fin ctx → Nat) (target : PV1QFFormula b (ctx + 2)) (zs : Fin (Nat.max k₁ k₂) → Nat)
    (h1 : evalQF α ρ c = true → ∀ zs₁, S₁.WinsOnTuple α ρ target zs₁)
    (h2 : evalQF α ρ c = false → ∀ zs₂, S₂.WinsOnTuple α ρ target zs₂) :
    (PV1StudentStrategy.branch c S₁ S₂).WinsOnTuple α ρ target zs := by
  refine PV1StudentStrategy.winsOnTuple_ite α c _ _ ρ target zs ?_ ?_
  · intro hc
    exact winsOnTuple_cast (Nat.sub_add_cancel (Nat.le_max_left k₁ k₂)) α _ ρ target zs
      (S₁.winsOnTuple_pad α _ ρ target _ (h1 hc _))
  · intro hc
    exact winsOnTuple_cast (Nat.sub_add_cancel (Nat.le_max_right k₁ k₂)) α _ ρ target zs
      (S₂.winsOnTuple_pad α _ ρ target _ (h2 hc _))

/-- Simultaneous term substitution on a `PV1StudentStrategy`. -/
def PV1StudentStrategy.subst {b : Bool} :
    ∀ {ctx₁ ctx₂ k : Nat}, (Fin ctx₁ → PV1Term b ctx₂) →
      PV1StudentStrategy b ctx₁ k → PV1StudentStrategy b ctx₂ k
  | _, _, 0, _, .nil => .nil
  | _, _, _ + 1, σ, .cons move next =>
      .cons (move.subst σ) (next.subst (liftSubst σ))

/-- Substituting `substOne a` into a strategy preserves `WinsOnTuple` when `target` is weakened
over variable `0` (`a`). -/
theorem PV1StudentStrategy.winsOnTuple_subst (α : OracleFamily) {b : Bool} :
    ∀ {ctx₁ ctx₂ k : Nat} (σ : Fin ctx₁ → PV1Term b ctx₂) (S : PV1StudentStrategy b ctx₁ k)
      (ρ : Fin ctx₂ → Nat) (target₁ : PV1QFFormula b (ctx₁ + 2)) (target₂ : PV1QFFormula b (ctx₂ + 2))
      (zs : Fin k → Nat),
      (∀ z y, evalQF α (consEnv z (consEnv y (fun i => evalTerm α ρ (σ i)))) target₁ =
        evalQF α (consEnv z (consEnv y ρ)) target₂) →
      S.WinsOnTuple α (fun i => evalTerm α ρ (σ i)) target₁ zs →
      (S.subst σ).WinsOnTuple α ρ target₂ zs
  | _, _, 0, _, .nil, _, _, _, _, _, h => h
  | _, _, _ + 1, σ, .cons move next, ρ, target₁, target₂, zs, hEq, h => by
      rcases h with h0 | htail
      · left; rw [evalTerm_subst, ← hEq]; exact h0
      · right
        have hlift : (fun i => evalTerm α (consEnv (zs 0) ρ) (liftSubst σ i)) =
            consEnv (zs 0) (fun i => evalTerm α ρ (σ i)) := by
          funext i; cases i using Fin.cases with
          | zero => rfl
          | succ j => exact evalTerm_weaken α (zs 0) ρ (σ j)
        refine next.winsOnTuple_subst α (liftSubst σ) (consEnv (zs 0) ρ)
          (PV1QFFormula.rename (liftRen2 Fin.succ) target₁)
          (PV1QFFormula.rename (liftRen2 Fin.succ) target₂) (tailEnv zs) ?_ ?_
        · intro z y
          rw [hlift, evalQF_weakenTarget2, evalQF_weakenTarget2, hEq]
        · rwa [hlift]

/-- Cobham `PV₁` function locating the exact binary prefix `a* ≤ x` where an open `PIND`
formula `φ(a, x̄)` transitions from `φ(a*/2) = true` to `φ(a*) = false`. -/
def pindFailPointFunc {b : Bool} {ctx : Nat} (φ : PV1QFFormula b (ctx + 1)) : PV1Func b (ctx + 1) :=
  let prevPhi : PV1Func b (ctx + 2) :=
    .comp φ.toFunc (Fin.cases (.proj 1) (fun i => .proj i.succ.succ))
  let curPhi : PV1Func b (ctx + 2) :=
    .comp φ.toFunc (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
  let step : PV1Func b (ctx + 2) :=
    .comp .cond (vec3 prevPhi (.comp .cond (vec3 curPhi (.proj 1) (.proj 0))) (.proj 1))
  .lrn (.zero ctx) step step (.proj 0)

/-- `PV₁` term applying `pindFailPointFunc φ` to `(t, x̄)`. -/
def pindFailPointTerm {b : Bool} {ctx : Nat} (φ : PV1QFFormula b (ctx + 1)) (t : PV1Term b ctx) :
    PV1Term b ctx :=
  .app (pindFailPointFunc φ) (Fin.cases t PV1Term.var)

/-- **Constructive Open-`PIND` Failure-Point Lemma (`evalQF_pindFailPointTerm`):**
If `φ(0, ρ) = true` and `φ(t(ρ), ρ) = false`, then `a* = evalTerm α ρ (pindFailPointTerm φ t)`
satisfies `φ(a* / 2, ρ) = true` AND `φ(a*, ρ) = false`. -/
theorem evalQF_pindFailPointTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ : PV1QFFormula b (ctx + 1)) (t : PV1Term b ctx)
    (h0 : evalQF α (consEnv 0 ρ) φ = true)
    (ht : evalQF α (consEnv (evalTerm α ρ t) ρ) φ = false) :
    evalQF α (consEnv (evalTerm α ρ (pindFailPointTerm φ t) / 2) ρ) φ = true ∧
    evalQF α (consEnv (evalTerm α ρ (pindFailPointTerm φ t)) ρ) φ = false := by
  have hgen : ∀ x : Nat,
      let v := evalPV1 α (pindFailPointFunc φ) (consEnv x ρ)
      v ≤ x ∧
      (evalQF α (consEnv x ρ) φ = true ∨
        (evalQF α (consEnv (v / 2) ρ) φ = true ∧ evalQF α (consEnv v ρ) φ = false)) ∧
      (evalQF α (consEnv v ρ) φ = false → evalQF α (consEnv (v / 2) ρ) φ = true) := by
    intro x; induction x using Nat.strongRecOn with
    | ind x ih =>
        cases x with
        | zero =>
            have hv : evalPV1 α (pindFailPointFunc φ) (consEnv 0 ρ) = 0 := by
              simp only [pindFailPointFunc, evalPV1, consEnv_zero, tailEnv_consEnv]; rw [evalLRN]
            rw [hv]; exact ⟨Nat.le_refl 0, Or.inl h0, fun hf => by rw [h0] at hf; cases hf⟩
        | succ m =>
            let cur := m + 1
            obtain ⟨hprev_le, hprev_or, hprev_imp⟩ := ih (cur / 2) (succ_div_two_lt m)
            let prev := evalPV1 α (pindFailPointFunc φ) (consEnv (cur / 2) ρ)
            have hv_step : evalPV1 α (pindFailPointFunc φ) (consEnv cur ρ) =
                Nat.min (if evalQF α (consEnv prev ρ) φ = true then
                  if evalQF α (consEnv cur ρ) φ = true then prev else cur else prev) cur := by
              let prevPhi : PV1Func b (ctx + 2) :=
                .comp φ.toFunc (Fin.cases (.proj 1) (fun i => .proj i.succ.succ))
              let curPhi : PV1Func b (ctx + 2) :=
                .comp φ.toFunc (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
              let step : PV1Func b (ctx + 2) :=
                .comp .cond (vec3 prevPhi (.comp .cond (vec3 curPhi (.proj 1) (.proj 0))) (.proj 1))
              change evalLRN (evalPV1 α (.zero ctx) ρ)
                (fun c r => evalPV1 α step (consEnv c (consEnv r ρ)))
                (fun c r => evalPV1 α step (consEnv c (consEnv r ρ)))
                (fun c => evalPV1 α (.proj 0) (consEnv c ρ)) (m + 1) = _
              rw [evalLRN_succ]
              change Nat.min (if cur % 2 = 0 then evalPV1 α step (consEnv cur (consEnv prev ρ))
                else evalPV1 α step (consEnv cur (consEnv prev ρ))) cur = _
              rw [ite_self]
              have h1 : (fun j => evalPV1 α (Fin.cases (PV1Func.proj (b := b) 1)
                  (fun i => PV1Func.proj (b := b) i.succ.succ) j)
                  (consEnv cur (consEnv prev ρ))) = consEnv prev ρ := by
                funext j; cases j using Fin.cases <;> rfl
              have h2 : (fun j => evalPV1 α (Fin.cases (PV1Func.proj (b := b) 0)
                  (fun i => PV1Func.proj (b := b) i.succ.succ) j)
                  (consEnv cur (consEnv prev ρ))) = consEnv cur ρ := by
                funext j; cases j using Fin.cases <;> rfl
              simp only [step, prevPhi, curPhi, evalPV1, vec3, Fin.val_zero, Fin.val_one,
                Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, consEnv_zero, h1, h2]
              rw [evalPV1_qfToFunc, evalPV1_qfToFunc]
              cases evalQF α (consEnv prev ρ) φ <;> cases evalQF α (consEnv cur ρ) φ <;> rfl
            have hle_cur : prev ≤ cur := Nat.le_trans hprev_le (Nat.div_le_self cur 2)
            cases hp : evalQF α (consEnv prev ρ) φ with
            | false =>
                rw [hv_step, hp, ite_false_eq Bool.false_ne_true, nat_min_eq_left hle_cur]
                exact ⟨hle_cur, Or.inr ⟨hprev_imp hp, hp⟩, fun _ => hprev_imp hp⟩
            | true =>
                have hdiv_true : evalQF α (consEnv (cur / 2) ρ) φ = true := by
                  rcases hprev_or with hok | ⟨_, hbad⟩
                  · exact hok
                  · rw [hp] at hbad; cases hbad
                cases hc : evalQF α (consEnv cur ρ) φ with
                | true =>
                    rw [hv_step, hp, hc, ite_true_eq rfl, ite_true_eq rfl, nat_min_eq_left hle_cur]
                    exact ⟨hle_cur, Or.inl rfl, fun hf => by rw [hp] at hf; cases hf⟩
                | false =>
                    rw [hv_step, hp, hc, ite_true_eq rfl, ite_false_eq Bool.false_ne_true,
                      nat_min_eq_left (Nat.le_refl cur)]
                    exact ⟨Nat.le_refl _, Or.inr ⟨hdiv_true, hc⟩, fun _ => hdiv_true⟩
  rw [show evalTerm α ρ (pindFailPointTerm φ t) =
      evalPV1 α (pindFailPointFunc φ) (consEnv (evalTerm α ρ t) ρ) from by
    simp only [pindFailPointTerm, evalTerm]
    rw [show (fun j => evalTerm α ρ (Fin.cases t PV1Term.var j)) = consEnv (evalTerm α ρ t) ρ from
      funext fun j => by cases j using Fin.cases <;> rfl]]
  rcases (hgen (evalTerm α ρ t)).2.1 with htrue | hfound
  · rw [ht] at htrue; cases htrue
  · exact hfound

private theorem forall_cons_kpt {α : Type} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | h; exact ha; exact hl x h
private theorem tail_all_kpt {α : Type} {P : α → Prop} {a : α} {l : List α}
    (h : ∀ x ∈ a :: l, P x) : ∀ x ∈ l, P x :=
  fun x hx => h x (List.mem_cons_of_mem a hx)
private theorem map_weaken_kpt (α : OracleFamily) {b : Bool} {ctx : Nat} {z : Nat} {ρ : Fin ctx → Nat}
    {L : List (PV1QFFormula b ctx)} {v : Bool} (hL : ∀ φ ∈ L, evalQF α ρ φ = v) :
    ∀ ψ ∈ L.map (PV1QFFormula.rename Fin.succ), evalQF α (consEnv z ρ) ψ = v :=
  fun _ h => let ⟨φ₀, hφ₀, he⟩ := List.mem_map.mp h; he ▸ by rw [evalQF_weaken]; exact hL φ₀ hφ₀

/-- **Krajíček–Pudlák–Takeuti (1991) `KPT` Student–Teacher Witnessing Theorem for `PV₁`
(`kpt_pv1_student_teacher_witnessing`, `[propext, Quot.sound]` Choice-Free!):**
From any `PV1KPTProof b Γ Δ Θ target` (over `PV₁` / `PV₁(α)` + open `PIND`), constructively
extract a finite round count `k : Nat` and a `k`-round `PV₁` Student strategy
`S : PV1StudentStrategy b ctx k` winning against EVERY Teacher tuple `zs : Fin k → Nat` on all
models `α` and environments `ρ` satisfying `Γ` and falsifying `Δ`. -/
theorem kpt_pv1_student_teacher_witnessing {b : Bool} {ctx : Nat}
    {Γ Δ : List (PV1QFFormula b ctx)} {Θ : List (PV1Term b ctx)}
    {target : PV1QFFormula b (ctx + 2)}
    (π : PV1KPTProof b Γ Δ Θ target) :
    ∃ (k : Nat) (S : PV1StudentStrategy b ctx k),
      ∀ (α : OracleFamily) (ρ : Fin ctx → Nat),
        (∀ γ ∈ Γ, evalQF α ρ γ = true) →
        (∀ δ ∈ Δ, evalQF α ρ δ = false) →
        ∀ zs : Fin k → Nat, S.WinsOnTuple α ρ target zs := by
  induction π with
  | ax h1 h2 =>
      exact ⟨0, .nil, fun α ρ hΓ hΔ _ => by have h := (hΓ _ h1).symm.trans (hΔ _ h2); cases h⟩
  | eqAx hax =>
      exact ⟨0, .nil, fun α ρ _ hΔ _ => by
        have h := (pv1EqAx_sound α ρ hax).symm.trans (hΔ _ List.mem_cons_self); cases h⟩
  | botL h =>
      exact ⟨0, .nil, fun α ρ hΓ _ _ => by have h' := hΓ _ h; cases h'⟩
  | topR h =>
      exact ⟨0, .nil, fun α ρ _ hΔ _ => by have h' := hΔ _ h; cases h'⟩
  | negL _ ih =>
      rcases ih with ⟨k, S, hS⟩
      exact ⟨k, S, fun α ρ hΓ hΔ zs => hS α ρ (tail_all_kpt hΓ) (forall_cons_kpt
        (by simpa only [evalQF, Bool.not_eq_true'] using hΓ _ List.mem_cons_self) hΔ) zs⟩
  | negR _ ih =>
      rcases ih with ⟨k, S, hS⟩
      exact ⟨k, S, fun α ρ hΓ hΔ zs => hS α ρ (forall_cons_kpt
        (by simpa only [evalQF, Bool.not_eq_false'] using hΔ _ List.mem_cons_self) hΓ)
        (tail_all_kpt hΔ) zs⟩
  | conjL _ ih =>
      rcases ih with ⟨k, S, hS⟩
      exact ⟨k, S, fun α ρ hΓ hΔ zs =>
        let hc := (Bool.and_eq_true _ _).mp (hΓ _ List.mem_cons_self)
        hS α ρ (forall_cons_kpt hc.1 (forall_cons_kpt hc.2 (tail_all_kpt hΓ))) hΔ zs⟩
  | @conjR _ _ _ _ _ φ ψ _ _ ih1 ih2 =>
      rcases ih1 with ⟨k₁, S₁, hS₁⟩; rcases ih2 with ⟨k₂, S₂, hS₂⟩
      refine ⟨Nat.max k₂ k₁, PV1StudentStrategy.branch φ S₂ S₁, fun α ρ hΓ hΔ zs =>
        PV1StudentStrategy.winsOnTuple_branch α φ S₂ S₁ ρ _ zs
          (fun hφ zs₂ => hS₂ α ρ hΓ (forall_cons_kpt (by
            have h := hΔ _ List.mem_cons_self; simp only [evalQF, hφ, Bool.true_and] at h; exact h)
            (tail_all_kpt hΔ)) zs₂)
          (fun hφ zs₁ => hS₁ α ρ hΓ (forall_cons_kpt hφ (tail_all_kpt hΔ)) zs₁)⟩
  | @disjL _ _ _ _ _ φ ψ _ _ ih1 ih2 =>
      rcases ih1 with ⟨k₁, S₁, hS₁⟩; rcases ih2 with ⟨k₂, S₂, hS₂⟩
      refine ⟨Nat.max k₁ k₂, PV1StudentStrategy.branch φ S₁ S₂, fun α ρ hΓ hΔ zs =>
        PV1StudentStrategy.winsOnTuple_branch α φ S₁ S₂ ρ _ zs
          (fun hφ zs₁ => hS₁ α ρ (forall_cons_kpt hφ (tail_all_kpt hΓ)) hΔ zs₁)
          (fun hφ zs₂ => hS₂ α ρ (forall_cons_kpt (by
            have h := hΓ _ List.mem_cons_self; simp only [evalQF, hφ, Bool.false_or] at h; exact h)
            (tail_all_kpt hΓ)) hΔ zs₂)⟩
  | disjR _ ih =>
      rcases ih with ⟨k, S, hS⟩
      exact ⟨k, S, fun α ρ hΓ hΔ zs =>
        let hd := Bool.or_eq_false_iff.mp (hΔ _ List.mem_cons_self)
        hS α ρ hΓ (forall_cons_kpt hd.1 (forall_cons_kpt hd.2 (tail_all_kpt hΔ))) zs⟩
  | @implL _ _ _ _ _ φ ψ _ _ ih1 ih2 =>
      rcases ih1 with ⟨k₁, S₁, hS₁⟩; rcases ih2 with ⟨k₂, S₂, hS₂⟩
      refine ⟨Nat.max k₂ k₁, PV1StudentStrategy.branch φ S₂ S₁, fun α ρ hΓ hΔ zs =>
        PV1StudentStrategy.winsOnTuple_branch α φ S₂ S₁ ρ _ zs
          (fun hφ zs₂ => hS₂ α ρ (forall_cons_kpt (by
            have h := hΓ _ List.mem_cons_self
            simp only [evalQF, hφ, Bool.not_true, Bool.false_or] at h; exact h)
            (tail_all_kpt hΓ)) hΔ zs₂)
          (fun hφ zs₁ => hS₁ α ρ (tail_all_kpt hΓ) (forall_cons_kpt hφ hΔ) zs₁)⟩
  | implR _ ih =>
      rcases ih with ⟨k, S, hS⟩
      refine ⟨k, S, fun α ρ hΓ hΔ zs => ?_⟩
      have hi := hΔ _ List.mem_cons_self
      simp only [evalQF, Bool.or_eq_false_iff, Bool.not_eq_false'] at hi
      exact hS α ρ (forall_cons_kpt hi.1 hΓ) (forall_cons_kpt hi.2 (tail_all_kpt hΔ)) zs
  | cut A _ _ ih1 ih2 =>
      rcases ih1 with ⟨k₁, S₁, hS₁⟩; rcases ih2 with ⟨k₂, S₂, hS₂⟩
      refine ⟨Nat.max k₂ k₁, PV1StudentStrategy.branch A S₂ S₁, fun α ρ hΓ hΔ zs =>
        PV1StudentStrategy.winsOnTuple_branch α A S₂ S₁ ρ _ zs
          (fun hA zs₂ => hS₂ α ρ (forall_cons_kpt hA hΓ) hΔ zs₂)
          (fun hA zs₁ => hS₁ α ρ hΓ (forall_cons_kpt hA hΔ) zs₁)⟩
  | eqRefl _ =>
      exact ⟨0, .nil, fun α ρ _ hΔ _ => by
        have hf := hΔ _ List.mem_cons_self; simp only [evalQF, decide_true] at hf; cases hf⟩
  | eqSubst t₁ t₂ φ =>
      exact ⟨0, .nil, fun α ρ hΓ hΔ _ => by
        have heq := decide_eq_true_eq.mp (hΓ _ List.mem_cons_self)
        have h1 := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have h2 := hΔ _ List.mem_cons_self
        rw [evalQF_substOne, heq] at h1; rw [evalQF_substOne, h1] at h2; cases h2⟩
  | weaken hΓ hΔ _ _ ih =>
      rcases ih with ⟨k, S, hS⟩
      exact ⟨k, S, fun α ρ h1 h2 zs =>
        hS α ρ (fun γ h => h1 γ (hΓ γ h)) (fun δ h => h2 δ (hΔ δ h)) zs⟩
  | @pind _ _ _ _ tgt φ t _ _ ihBase ihStep =>
      rcases ihBase with ⟨k₀, S₀, hS₀⟩; rcases ihStep with ⟨k₁, S₁, hS₁⟩
      let aStar := pindFailPointTerm φ t
      let S₁Inst := S₁.subst (substOne aStar)
      refine ⟨Nat.max k₁ k₀, PV1StudentStrategy.branch (φ.subst (substOne zeroTerm)) S₁Inst S₀,
        fun α ρ hΓ hΔ zs => ?_⟩
      refine PV1StudentStrategy.winsOnTuple_branch α (φ.subst (substOne zeroTerm)) S₁Inst S₀ ρ tgt zs ?_ ?_
      · intro hbase zs₁
        rw [evalQF_substOne, evalTerm_zeroTerm] at hbase
        have ht : evalQF α (consEnv (evalTerm α ρ t) ρ) φ = false := by
          simpa only [evalQF_substOne] using hΔ _ List.mem_cons_self
        obtain ⟨hdiv, hfail⟩ := evalQF_pindFailPointTerm α ρ φ t hbase ht
        have hσ : (fun i => evalTerm α ρ (substOne aStar i)) = consEnv (evalTerm α ρ aStar) ρ := by
          funext i; cases i using Fin.cases <;> rfl
        refine PV1StudentStrategy.winsOnTuple_subst α (substOne aStar) S₁ ρ
          (PV1QFFormula.rename (liftRen2 Fin.succ) tgt) tgt zs₁ ?_ ?_
        · intro z y; rw [hσ, evalQF_weakenTarget2]
        · rw [hσ]
          exact hS₁ α (consEnv (evalTerm α ρ aStar) ρ)
            (forall_cons_kpt (by rw [evalQF_substZeroInPlace, evalTerm_halfTerm]; exact hdiv)
              (map_weaken_kpt α hΓ))
            (forall_cons_kpt hfail (map_weaken_kpt α (tail_all_kpt hΔ))) zs₁
      · intro hbase zs₀
        exact hS₀ α ρ hΓ (forall_cons_kpt hbase (tail_all_kpt hΔ)) zs₀
  | exR _ _ ih => exact ih
  | @allR _ _ _ _ tgt t _ ih =>
      rcases ih with ⟨k, S, hS⟩
      refine ⟨k + 1, .cons t S, fun α ρ hΓ hΔ zs => ?_⟩
      cases h0 : evalQF α (consEnv (zs 0) (consEnv (evalTerm α ρ t) ρ)) tgt with
      | true => exact Or.inl h0
      | false =>
          right
          exact hS α (consEnv (zs 0) ρ)
            (map_weaken_kpt α hΓ)
            (forall_cons_kpt (by rw [evalQF_substWitEigen]; exact h0) (map_weaken_kpt α hΔ))
            (tailEnv zs)

/-- **Interactive Adaptive `KPT` Corollary (`kpt_pv1_adaptive_student_wins`, `[propext, Quot.sound]`):**
Every `PV1KPTProof` of `[] ⊢ [] ∣ ∃y ∀z, target(z, y, x̄)` yields a `k`-round `PV₁` Student
strategy winning against EVERY adaptive Teacher `T : List Nat → Nat → Nat`. -/
theorem kpt_pv1_adaptive_student_wins {b : Bool} {ctx : Nat}
    {target : PV1QFFormula b (ctx + 2)} (π : PV1KPTProof b [] [] [] target) :
    ∃ (k : Nat) (S : PV1StudentStrategy b ctx k),
      ∀ (α : OracleFamily) (ρ : Fin ctx → Nat) (T : List Nat → Nat → Nat),
        ∃ (i : Fin k) (y z : Nat),
          S.runAdaptive α ρ target T [] = some (i, y) ∧
          evalQF α (consEnv z (consEnv y ρ)) target = true := by
  obtain ⟨k, S, hS⟩ := kpt_pv1_student_teacher_witnessing π
  exact ⟨k, S, fun α ρ T =>
    S.runAdaptive_wins_of_tuple α ρ target T [] (hS α ρ (fun _ h => nomatch h) (fun _ h => nomatch h))⟩

/-- **Clocked `BinaryMachine` `KPT` Extraction (`kpt_pv1_extracts_bm_student`):**
From any pure `PV₁` proof `PV1KPTProof false [] [] [] target` of `∀x̄ ∃y ∀z, target(z, y, x̄)`,
constructively extract a finite round count `k` and a `PV₁` Student strategy `S` such that:
1. `S` wins against every Teacher tuple `zs : Fin k → Nat`,
2. `S` wins interactively against every adaptive Teacher `T`, and
3. every round move `S.roundFunc i` compiles to a physical polynomial-time clocked `BinaryMachine`
   transducer (`BMPolyTimeFn`). -/
theorem kpt_pv1_extracts_bm_student {ctx : Nat} {target : PV1QFFormula false (ctx + 2)}
    (π : PV1KPTProof false [] [] [] target) :
    ∃ (k : Nat) (S : PV1StudentStrategy false ctx k),
      (∀ (ρ : Fin ctx → Nat) (zs : Fin k → Nat), S.WinsOnTuple defaultOracleFamily ρ target zs) ∧
      (∀ (ρ : Fin ctx → Nat) (T : List Nat → Nat → Nat),
        ∃ (i : Fin k) (y z : Nat),
          S.runAdaptive defaultOracleFamily ρ target T [] = some (i, y) ∧
          evalQFPure (consEnv z (consEnv y ρ)) target = true) ∧
      (∀ i : Fin k, BMPolyTimeFn (fun w => natToBits (evalPV1Pure (S.roundFunc i) (decodeNatVec w)))) := by
  obtain ⟨k, S, hS⟩ := kpt_pv1_student_teacher_witnessing π
  refine ⟨k, S,
    fun ρ zs => hS defaultOracleFamily ρ (fun _ h => nomatch h) (fun _ h => nomatch h) zs,
    fun ρ T => S.runAdaptive_wins_of_tuple defaultOracleFamily ρ target T []
      (hS defaultOracleFamily ρ (fun _ h => nomatch h) (fun _ h => nomatch h)),
    fun i => pv1_to_bmPolyTimeFn (S.roundFunc i)⟩

/-- **`KPT` Circuit / Witness-Existence Unprovability Criterion (`kpt_pv1_unprovable_of_no_bm_student`):**
If a `PV₁`-definable `∀x̄ ∃y ∀z, target(z, y, x̄)` property (such as a uniform polynomial circuit
or optimal proof-system existence claim) admits no `O(1)`-round `BinaryMachine`-computable
Student–Teacher protocol, then `PV₁` cannot prove it (`¬ PV1KPTProof false [] [] [] target`). -/
theorem kpt_pv1_unprovable_of_no_bm_student {ctx : Nat} {target : PV1QFFormula false (ctx + 2)}
    (hNoProto : ¬ ∃ (k : Nat) (S : PV1StudentStrategy false ctx k),
      (∀ (ρ : Fin ctx → Nat) (zs : Fin k → Nat), S.WinsOnTuple defaultOracleFamily ρ target zs) ∧
      (∀ i : Fin k, BMPolyTimeFn (fun w => natToBits (evalPV1Pure (S.roundFunc i) (decodeNatVec w))))) :
    ¬ PV1KPTProof false [] [] [] target := fun π =>
  let ⟨k, S, hWin, _, hBM⟩ := kpt_pv1_extracts_bm_student π
  hNoProto ⟨k, S, hWin, hBM⟩

/-- **Connection to `CoNPQuestionsAndKPT` (`kpt_pv1_vs_coSat_and_unbounded`):**
Bridges `PV₁` `KPT` extraction directly to `PNP.CoNPQuestionsAndKPT`:
1. Any `PV1KPTProof false [] [] [] target` extracts a fixed `O(1)`-round `BinaryMachine` Student;
2. A finite `K`-candidate cover for `coSAT` challenges collapses `coSAT` into `NP`
   (`CoNPQuestionsAndKPT.coSat_finite_cover_implies_inNP_coSatWord`);
3. In sharp contrast, without a proof-fixed round bound `k`, every adaptive `B`-round Student
   is defeated on a decidable `∃w ∀y` relation (`kpt_unbounded_defeats_any_fixed_round_bound`). -/
theorem kpt_pv1_vs_coSat_and_unbounded :
    (∀ {ctx : Nat} {target : PV1QFFormula false (ctx + 2)},
      PV1KPTProof false [] [] [] target →
      ∃ (k : Nat) (S : PV1StudentStrategy false ctx k),
        (∀ ρ zs, S.WinsOnTuple defaultOracleFamily ρ target zs) ∧
        (∀ i : Fin k, BMPolyTimeFn (fun w => natToBits (evalPV1Pure (S.roundFunc i) (decodeNatVec w))))) ∧
    (∀ {K : Nat} (candidates : Fin K → Nat),
      (∀ xs : Fin K → BinaryMachine.Word, ∃ i : Fin K,
        ((!SATCertificate.satWord (xs i)) = true ↔
          ∃ ws : BinaryMachine.Word,
            ws.length =
              CoNPQuestionsAndKPT.coWitCoeff (candidates i) *
                ((xs i).length + 1) ^ CoNPQuestionsAndKPT.coWitExp (candidates i) ∧
            BinaryMachine.evaluate (BinaryMachine.decodeProgram (CoNPQuestionsAndKPT.coProg (candidates i)))
              (xs i ++ ws)
              (CoNPQuestionsAndKPT.coTimeCoeff (candidates i) *
                ((xs i).length + 1) ^ CoNPQuestionsAndKPT.coTimeExp (candidates i)) = some true)) →
      SATCertificate.InNP (fun x => !SATCertificate.satWord x)) ∧
    (∀ (S : CoNPQuestionsAndKPT.InteractiveStudent) (B : Nat),
      ∃ (R : Nat → Nat → Bool) (T : KreiselNCI.Transcript → Nat → Nat),
        (∃ w < B + 1, ∀ y : Nat, R w y = true) ∧
        CoNPQuestionsAndKPT.runInteractiveStudent S R T B [] = none) :=
  ⟨fun π => let ⟨k, S, hW, _, hBM⟩ := kpt_pv1_extracts_bm_student π; ⟨k, S, hW, hBM⟩,
   fun cands hcov => CoNPQuestionsAndKPT.coSat_finite_cover_implies_inNP_coSatWord cands hcov,
   fun S B => let ⟨R, T, h1, _, h3⟩ :=
     CoNPQuestionsAndKPT.kpt_unbounded_defeats_any_fixed_round_bound S B
     ⟨R, T, h1, h3⟩⟩

end PNP.KPTStudentTeacherAndT12PLS
