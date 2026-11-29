/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 / MIT license as described in the file LICENSE.
-/
import PNP.SecondOrderBoundedArithCore
import PNP.ParisWilkieAC0FregeIndependence

/-!
# Cook-Nguyen Second-Order Bounded-Arithmetic Calculi (`V⁰`, `VTC⁰`, `VNC¹`, `V¹`)

This module builds the unified two-sorted bounded-arithmetic sequent calculi of Cook and Nguyen
(2010), *Logical Foundations of Proof Complexity* (Ch. V-IX), directly atop the binary-arithmetic
and `V⁰` proof-automation library of `PNP.SecondOrderBoundedArithCore`:

1. **Axiom Specifications, Witnesses, & `V⁰` Quantifier / Power-of-Two Combinators (`Section 1`):**
   Pure `Σ^B_0` specifications and constructive standard-model witnesses for `numOnesForm`
   (`NUMONES`), `bfvForm` (`BFV`), and `mcvForm` (`MCV`), plus `V⁰` structural quantifier
   combinators (`v0BExElim`, `v0BAllIntro`, `v0BExWit`, `v0BAllUse`) and power-of-two lemmas
   (`v0_div2_exists`, `v0_pow2_half`, `v0_pow2_double`, `v0_pow2_self_even`, `v0_pow2_bracket`,
   `v0_pow2_dichotomy`).
2. **Unified Parameterized Sequent Calculus, Soundness, & `V¹ ⊢ MCV` (`Section 2`):**
   Defines `BoundArithTheory` (`.v0 | .vtc0 | .vnc1 | .v1`), the unified sequent calculus
   `SecondOrderProof T L Γ Δ` (`V0CalcProof`, `VTC0Proof`, `VNC1Proof`, `V1Proof`), soundness over
   the standard two-sorted model (`secondOrderProof_sound`, `v0_sound`, `vtc0_sound`, `vnc1_sound`,
   `v1_sound`), and the syntactic derivation of `mcvForm` from `Σ^B_1`-induction
   (`v1_mcv_from_ind`). Syntactic theory inclusions, classic `VTC⁰` counting theorems, witnessing,
   and bounded reverse-mathematics collapses are built atop this module in
   `PNP.SecondOrderBoundedArithHierarchy`.
-/

namespace PNP.SecondOrderBoundedArith

open PNP.ParisWilkieAC0FregeIndependence

/-! ## Section 1: String-Variable Bounds, `NUMONES` / `BFV` / `MCV` Specifications, & `V⁰` Combinators -/

private theorem numTerm_evalLen_congr (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ y ≤ t.maxVar, ρ₁ y = ρ₂ y) → t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var y, h => h y (Nat.le_refl y)
  | .add t₁ t₂, h | .mul t₁ t₂, h => by
      dsimp only [NumTerm.evalLen, NumTerm.maxVar] at h ⊢
      rw [numTerm_evalLen_congr ρ₁ ρ₂ L t₁ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          numTerm_evalLen_congr ρ₁ ρ₂ L t₂ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]

private theorem evalSub_congr_env (s₁ s₂ : Nat → NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ y ≤ t.maxVar, (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) →
      evalSub s₁ ρ L t = evalSub s₂ ρ L t := fun t h =>
  numTerm_evalLen_congr (fun y => (s₁ y).evalLen ρ L) (fun y => (s₂ y).evalLen ρ L) L t h

private theorem evalSub_var_id (ρ L : Nat → Nat) (t : NumTerm) :
    evalSub NumTerm.var ρ L t = t.evalLen ρ L := rfl

@[simp] private theorem evalSub_zero_eq (s : Nat → NumTerm) (ρ L : Nat → Nat) :
    evalSub s ρ L .zero = 0 := rfl
@[simp] private theorem evalSub_one_eq (s : Nat → NumTerm) (ρ L : Nat → Nat) :
    evalSub s ρ L .one = 1 := rfl
@[simp] private theorem evalSub_var_eq (s : Nat → NumTerm) (ρ L : Nat → Nat) (x : Nat) :
    evalSub s ρ L (.var x) = (s x).evalLen ρ L := rfl
@[simp] private theorem evalSub_add_eq (s : Nat → NumTerm) (ρ L : Nat → Nat) (t₁ t₂ : NumTerm) :
    evalSub s ρ L (.add t₁ t₂) = evalSub s ρ L t₁ + evalSub s ρ L t₂ := rfl
@[simp] private theorem evalSub_mul_eq (s : Nat → NumTerm) (ρ L : Nat → Nat) (t₁ t₂ : NumTerm) :
    evalSub s ρ L (.mul t₁ t₂) = evalSub s ρ L t₁ * evalSub s ρ L t₂ := rfl
@[simp] private theorem numTerm_evalLen_zero (ρ L : Nat → Nat) : NumTerm.zero.evalLen ρ L = 0 := rfl
@[simp] private theorem numTerm_evalLen_one (ρ L : Nat → Nat) : NumTerm.one.evalLen ρ L = 1 := rfl
@[simp] private theorem numTerm_evalLen_var (ρ L : Nat → Nat) (x : Nat) : (NumTerm.var x).evalLen ρ L = ρ x := rfl
@[simp] private theorem numTerm_evalLen_add (ρ L : Nat → Nat) (t₁ t₂ : NumTerm) :
    (NumTerm.add t₁ t₂).evalLen ρ L = t₁.evalLen ρ L + t₂.evalLen ρ L := rfl
@[simp] private theorem numTerm_evalLen_mul (ρ L : Nat → Nat) (t₁ t₂ : NumTerm) :
    (NumTerm.mul t₁ t₂).evalLen ρ L = t₁.evalLen ρ L * t₂.evalLen ρ L := rfl

private theorem numTerm_eval_updateStr_unused (Y : Nat) (w : Word) (ρ : Nat → Nat) (σ : Nat → Word)
    (t : NumTerm) (ht : t.hasStrVar Y = false) :
    t.eval ρ (updateEnv σ Y w) = t.eval ρ σ := by
  dsimp only [NumTerm.eval]
  have hfun : (fun X => (updateEnv σ Y w X).length) = updateEnv (fun X => (σ X).length) Y w.length := by
    funext X; by_cases hX : X = Y <;> simp [updateEnv, hX]
  rw [hfun]
  exact evalLen_updateStr_unused Y w.length ρ (fun X => (σ X).length) t ht

/-- Upper bound on all string variables occurring in a `NumTerm`. -/
def numTermMaxStrVar : NumTerm → Nat
  | .zero | .one | .var _ => 0
  | .add t₁ t₂ | .mul t₁ t₂ => max (numTermMaxStrVar t₁) (numTermMaxStrVar t₂)
  | .len X => X

/-- Any string variable strictly above `numTermMaxStrVar t` does not occur in `t`. -/
theorem numTerm_hasStrVar_of_gt {Y : Nat} : ∀ t : NumTerm, numTermMaxStrVar t < Y →
    t.hasStrVar Y = false
  | .zero, _ | .one, _ | .var _, _ => rfl
  | .add t₁ t₂, h | .mul t₁ t₂, h => by
      simp only [numTermMaxStrVar] at h
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨numTerm_hasStrVar_of_gt t₁ (by omega), numTerm_hasStrVar_of_gt t₂ (by omega)⟩
  | .len X, h => by
      simp only [numTermMaxStrVar] at h
      simp only [NumTerm.hasStrVar, decide_eq_false_iff_not]; omega

/-- Upper bound on all string variables occurring in a `SigmaB0Form`. -/
def sigmaB0MaxStrVar : SigmaB0Form → Nat
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => max (numTermMaxStrVar t₁) (numTermMaxStrVar t₂)
  | .mem t X => max (numTermMaxStrVar t) X
  | .const _ => 0
  | .neg φ => sigmaB0MaxStrVar φ
  | .and φ ψ | .or φ ψ => max (sigmaB0MaxStrVar φ) (sigmaB0MaxStrVar ψ)
  | .bAll _ b φ | .bEx _ b φ => max (numTermMaxStrVar b) (sigmaB0MaxStrVar φ)

/-- Any string variable strictly above `sigmaB0MaxStrVar φ` does not occur in `φ`. -/
theorem sigmaB0_hasStrVar_of_gt {Y : Nat} : ∀ φ : SigmaB0Form, sigmaB0MaxStrVar φ < Y →
    φ.hasStrVar Y = false
  | .eq t₁ t₂, h | .le t₁ t₂, h | .lt t₁ t₂, h => by
      simp only [sigmaB0MaxStrVar] at h
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨numTerm_hasStrVar_of_gt t₁ (by omega), numTerm_hasStrVar_of_gt t₂ (by omega)⟩
  | .mem t X, h => by
      simp only [sigmaB0MaxStrVar] at h
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨numTerm_hasStrVar_of_gt t (by omega), by omega⟩
  | .const _, _ => rfl
  | .neg φ, h => sigmaB0_hasStrVar_of_gt φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [sigmaB0MaxStrVar] at h
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨sigmaB0_hasStrVar_of_gt φ (by omega), sigmaB0_hasStrVar_of_gt ψ (by omega)⟩
  | .bAll _ b φ, h | .bEx _ b φ, h => by
      simp only [sigmaB0MaxStrVar] at h
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨numTerm_hasStrVar_of_gt b (by omega), sigmaB0_hasStrVar_of_gt φ (by omega)⟩

/-- Upper bound on all string variables declared or referenced in a length context `L`. -/
def lenCtxMaxStrVar : List (Nat × NumTerm) → Nat
  | [] => 0
  | (X, t) :: L => max (max X (numTermMaxStrVar t)) (lenCtxMaxStrVar L)

/-- Any string variable strictly above `lenCtxMaxStrVar L` is fresh for every entry of `L`. -/
theorem lenCtx_fresh_of_gt {Y : Nat} : ∀ L : List (Nat × NumTerm), lenCtxMaxStrVar L < Y →
    ∀ p ∈ L, p.1 ≠ Y ∧ p.2.hasStrVar Y = false
  | [], _, _, h => (List.not_mem_nil h).elim
  | (_, t) :: L, hgt, p, hp => by
      simp only [lenCtxMaxStrVar] at hgt
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact ⟨by omega, numTerm_hasStrVar_of_gt t (by omega)⟩
      · exact lenCtx_fresh_of_gt L (by omega) p hrest

/-- Upper bound on all string variables occurring in a list of `SigmaB0Form` formulas. -/
def listMaxStrVar : List SigmaB0Form → Nat
  | [] => 0
  | φ :: Γ => max (sigmaB0MaxStrVar φ) (listMaxStrVar Γ)

/-- Any string variable strictly above `listMaxStrVar Γ` does not occur in `Γ`. -/
theorem list_hasStrVar_of_gt {Y : Nat} : ∀ Γ : List SigmaB0Form, listMaxStrVar Γ < Y →
    ∀ γ ∈ Γ, γ.hasStrVar Y = false
  | [], _, _, h => (List.not_mem_nil h).elim
  | φ :: Γ, hgt, γ, hγ => by
      simp only [listMaxStrVar] at hgt
      rcases List.mem_cons.mp hγ with rfl | hrest
      · exact sigmaB0_hasStrVar_of_gt γ (by omega)
      · exact list_hasStrVar_of_gt Γ (by omega) γ hrest

/-- Upper bound on all string variables occurring in a `SigmaB1Form`. -/
def sigmaB1MaxStrVar : SigmaB1Form → Nat
  | .s0 φ => sigmaB0MaxStrVar φ
  | .bExStr Y t φ => max Y (max (numTermMaxStrVar t) (sigmaB0MaxStrVar φ))

/-- Any string variable strictly above `sigmaB1MaxStrVar δ` does not occur in `δ`. -/
theorem sigmaB1_hasStrVar_of_gt {Z : Nat} : ∀ δ : SigmaB1Form, sigmaB1MaxStrVar δ < Z →
    δ.hasStrVar Z = false
  | .s0 φ, h => sigmaB0_hasStrVar_of_gt φ h
  | .bExStr Y t φ, h => by
      simp only [sigmaB1MaxStrVar] at h
      simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨by omega, numTerm_hasStrVar_of_gt t (by omega)⟩, sigmaB0_hasStrVar_of_gt φ (by omega)⟩

/-- Upper bound on all string variables occurring in a list of `SigmaB1Form` formulas. -/
def listS1MaxStrVar : List SigmaB1Form → Nat
  | [] => 0
  | δ :: Δ => max (sigmaB1MaxStrVar δ) (listS1MaxStrVar Δ)

/-- Any string variable strictly above `listS1MaxStrVar Δ` does not occur in `Δ`. -/
theorem listS1_hasStrVar_of_gt {Z : Nat} : ∀ Δ : List SigmaB1Form, listS1MaxStrVar Δ < Z →
    ∀ δ ∈ Δ, δ.hasStrVar Z = false
  | [], _, _, h => (List.not_mem_nil h).elim
  | δ :: Δ, hgt, ψ, hψ => by
      simp only [listS1MaxStrVar] at hgt
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact sigmaB1_hasStrVar_of_gt ψ (by omega)
      · exact listS1_hasStrVar_of_gt Δ (by omega) ψ hrest

/-- Renames string variable `Y` to `Z` inside a `NumTerm`. -/
def numTermRenameStr (Y Z : Nat) : NumTerm → NumTerm
  | .zero => .zero | .one => .one | .var x => .var x
  | .add t₁ t₂ => .add (numTermRenameStr Y Z t₁) (numTermRenameStr Y Z t₂)
  | .mul t₁ t₂ => .mul (numTermRenameStr Y Z t₁) (numTermRenameStr Y Z t₂)
  | .len X => .len (if X = Y then Z else X)

/-- Semantics of `numTermRenameStr`: agrees with updating `σ` at `Y` to `σ Z`. -/
theorem numTerm_eval_renameStr (Y Z : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ t : NumTerm, (numTermRenameStr Y Z t).eval ρ σ = t.eval ρ (updateEnv σ Y (σ Z))
  | .zero | .one | .var _ => rfl
  | .add t₁ t₂ => by
      dsimp only [numTermRenameStr, NumTerm.eval, NumTerm.evalLen]
      exact congrArg₂ (· + ·) (numTerm_eval_renameStr Y Z ρ σ t₁) (numTerm_eval_renameStr Y Z ρ σ t₂)
  | .mul t₁ t₂ => by
      dsimp only [numTermRenameStr, NumTerm.eval, NumTerm.evalLen]
      exact congrArg₂ (· * ·) (numTerm_eval_renameStr Y Z ρ σ t₁) (numTerm_eval_renameStr Y Z ρ σ t₂)
  | .len X => by
      dsimp only [numTermRenameStr, NumTerm.eval, NumTerm.evalLen]
      by_cases hX : X = Y <;> simp [updateEnv, hX]

/-- Renames string variable `Y` to `Z` inside a `SigmaB0Form`. -/
def sigmaB0RenameStr (Y Z : Nat) : SigmaB0Form → SigmaB0Form
  | .eq t₁ t₂ => .eq (numTermRenameStr Y Z t₁) (numTermRenameStr Y Z t₂)
  | .le t₁ t₂ => .le (numTermRenameStr Y Z t₁) (numTermRenameStr Y Z t₂)
  | .lt t₁ t₂ => .lt (numTermRenameStr Y Z t₁) (numTermRenameStr Y Z t₂)
  | .mem t X => .mem (numTermRenameStr Y Z t) (if X = Y then Z else X)
  | .const b => .const b
  | .neg φ => .neg (sigmaB0RenameStr Y Z φ)
  | .and φ ψ => .and (sigmaB0RenameStr Y Z φ) (sigmaB0RenameStr Y Z ψ)
  | .or φ ψ => .or (sigmaB0RenameStr Y Z φ) (sigmaB0RenameStr Y Z ψ)
  | .bAll x b φ => .bAll x (numTermRenameStr Y Z b) (sigmaB0RenameStr Y Z φ)
  | .bEx x b φ => .bEx x (numTermRenameStr Y Z b) (sigmaB0RenameStr Y Z φ)

/-- Exact semantic agreement between `sigmaB0RenameStr Y Z` and `updateEnv σ Y (σ Z)`. -/
theorem satSigmaB0_renameStr (Y Z : Nat) (σ : Nat → Word) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat),
      satSigmaB0 ρ σ (sigmaB0RenameStr Y Z φ) = satSigmaB0 ρ (updateEnv σ Y (σ Z)) φ
  | .eq t₁ t₂, ρ | .le t₁ t₂, ρ | .lt t₁ t₂, ρ => by
      dsimp only [sigmaB0RenameStr, satSigmaB0]
      rw [numTerm_eval_renameStr Y Z ρ σ t₁, numTerm_eval_renameStr Y Z ρ σ t₂]
  | .mem t X, ρ => by
      dsimp only [sigmaB0RenameStr, satSigmaB0]
      rw [numTerm_eval_renameStr Y Z ρ σ t]
      by_cases hX : X = Y <;> simp [updateEnv, hX]
  | .const _, _ => rfl
  | .neg φ, ρ => congrArg (!·) (satSigmaB0_renameStr Y Z σ φ ρ)
  | .and φ ψ, ρ | .or φ ψ, ρ => by
      dsimp only [sigmaB0RenameStr, satSigmaB0]
      rw [satSigmaB0_renameStr Y Z σ φ ρ, satSigmaB0_renameStr Y Z σ ψ ρ]
  | .bAll x b φ, ρ | .bEx x b φ, ρ => by
      dsimp only [sigmaB0RenameStr, satSigmaB0]
      rw [numTerm_eval_renameStr Y Z ρ σ b]
      congr 1; funext k; exact satSigmaB0_renameStr Y Z σ φ _

/-! ### 1.1: `NUMONES` Axiom Specification & Constructive Witness -/

/-- Exact number of `true` bits among positions `0, ..., n - 1` of binary word `x`. -/
def countOnesPrefix (x : Word) : Nat → Nat
  | 0 => 0
  | n + 1 => countOnesPrefix x n + (if OracleCircuit.lookup x n then 1 else 0)

/-- `countOnesPrefix x n` never exceeds `n`. -/
theorem countOnesPrefix_le (x : Word) : ∀ n : Nat, countOnesPrefix x n ≤ n
  | 0 => Nat.zero_le 0
  | n + 1 => by
      have ih := countOnesPrefix_le x n
      dsimp only [countOnesPrefix]
      cases OracleCircuit.lookup x n <;> simp <;> omega

/-- Pure `Σ^B_0` specification `NumOnes(X, Y, n, w)` of `VTC⁰`: string `Y` of length `(n + 1) * w`
stores `(n + 1)` `w`-bit rows where row `0` is `0` and row `i + 1` increments row `i` (mod `2^w`)
if and only if `X[i] = true`. -/
def numOnesForm (X Y : Nat) (nTerm wTerm : NumTerm) : SigmaB0Form :=
  let i := max nTerm.maxVar wTerm.maxVar + 1
  .and
    (binEqForm (rowBV Y .zero wTerm) zeroBV wTerm)
    (.bAll i nTerm
      (.and
        (.imp (.neg (.mem (.var i) X))
          (binEqForm (rowBV Y (.add (.var i) .one) wTerm) (rowBV Y (.var i) wTerm) wTerm))
        (.imp (.mem (.var i) X)
          (binSuccForm (rowBV Y (.var i) wTerm) (rowBV Y (.add (.var i) .one) wTerm) wTerm))))

/-- Constructive standard-model witness for `numOnesForm`: flattens the `(n + 1)` `w`-bit binary
representations of `countOnesPrefix x i` (`0 ≤ i ≤ n`, LSB first). -/
def evalNumOnes (x : Word) (n w : Nat) : Word :=
  ((List.range (n + 1)).map fun i =>
    (List.range w).map fun k => (countOnesPrefix x i).testBit k).flatten

private theorem flatten_map_fixed_length {α β : Type} (l : List α) (f : α → List β) (w : Nat)
    (hf : ∀ a ∈ l, (f a).length = w) :
    (l.map f).flatten.length = l.length * w := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        hf a List.mem_cons_self, ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)),
        Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem lookup_flatten_map_range {β : Type} (n w : Nat) (f : Nat → List β)
    (hf : ∀ i < n, (f i).length = w) (i k : Nat) (hi : i < n) (hk : k < w) :
    GetElem?.getElem? ((List.range n).map f).flatten (i * w + k) = GetElem?.getElem? (f i) k := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil]
      have hlen : ((List.range n).map f).flatten.length = n * w := by
        rw [flatten_map_fixed_length (List.range n) f w
          (fun a ha => hf a (Nat.lt_succ_of_lt (List.mem_range.mp ha))), List.length_range]
      by_cases hin : i < n
      · have hlt : i * w + k < ((List.range n).map f).flatten.length := by
          rw [hlen]
          have h1 : (i + 1) * w ≤ n * w := Nat.mul_le_mul_right w hin
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        rw [List.getElem?_append_left hlt]
        exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) i hin
      · have hieq : i = n := by omega
        subst hieq
        have hge : ((List.range i).map f).flatten.length ≤ i * w + k := by rw [hlen]; omega
        rw [List.getElem?_append_right hge, hlen, Nat.add_sub_cancel_left]

/-- Exact length of `evalNumOnes x n w` is `(n + 1) * w`. -/
theorem evalNumOnes_length (x : Word) (n w : Nat) :
    (evalNumOnes x n w).length = (n + 1) * w := by
  unfold evalNumOnes
  rw [flatten_map_fixed_length (List.range (n + 1)) _ w (fun _ _ => by simp), List.length_range]

/-- Exact bit lookup in `evalNumOnes x n w` for `i ≤ n` and `k < w`. -/
theorem evalNumOnes_lookup (x : Word) (n w i k : Nat) (hi : i ≤ n) (hk : k < w) :
    OracleCircuit.lookup (evalNumOnes x n w) (i * w + k) = (countOnesPrefix x i).testBit k := by
  dsimp only [OracleCircuit.lookup, evalNumOnes]
  rw [lookup_flatten_map_range (n + 1) w _ (fun _ _ => by simp) i k (by omega) hk]
  simp [List.getElem?_map, List.getElem?_range hk]

private theorem bitvec_evalNat_testBit (m : Nat) : ∀ w : Nat,
    (List.range w).foldl (fun acc k => acc + if m.testBit k then 2 ^ k else 0) 0 = m % 2 ^ w := by
  intro w; induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      have hdiv := Nat.div_add_mod m (2 ^ w)
      have hbit : m.testBit w = decide ((m / 2 ^ w) % 2 = 1) := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        cases h2 : (m / 2 ^ w) % 2 with
        | zero => simp [h2]
        | succ r =>
            have hr : r = 0 := by have := Nat.mod_lt (m / 2 ^ w) (by decide : 0 < 2); omega
            subst hr; simp [h2]
      rw [hbit, Nat.pow_succ]
      have hqdiv := Nat.div_add_mod (m / 2 ^ w) 2
      have hlt : (m / 2 ^ w) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hmodlt : m % 2 ^ w < 2 ^ w := Nat.mod_lt m (Nat.pow_pos (by decide))
      have hm_eq : m = 2 ^ w * 2 * ((m / 2 ^ w) / 2) + (2 ^ w * ((m / 2 ^ w) % 2) + m % 2 ^ w) := by
        have h1 : 2 ^ w * (m / 2 ^ w) = 2 ^ w * 2 * ((m / 2 ^ w) / 2) + 2 ^ w * ((m / 2 ^ w) % 2) := by
          conv_lhs => rw [← hqdiv]
          rw [Nat.mul_add, Nat.mul_assoc]
        omega
      have hrem_lt : 2 ^ w * ((m / 2 ^ w) % 2) + m % 2 ^ w < 2 ^ w * 2 := by
        have hle : (m / 2 ^ w) % 2 ≤ 1 := by omega
        have hmul := Nat.mul_le_mul_left (2 ^ w) hle
        omega
      have hmod2 : m % (2 ^ w * 2) = 2 ^ w * ((m / 2 ^ w) % 2) + m % 2 ^ w := by
        conv_lhs => rw [hm_eq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      rw [hmod2]
      cases hq : (m / 2 ^ w) % 2 with
      | zero => simp
      | succ r =>
          have hr : r = 0 := by omega
          subst hr; simp [Nat.add_comm]

private theorem evalNat_rowBV_evalNumOnes (Y : Nat) (nTerm wTerm : NumTerm)
    (ρ : Nat → Nat) (σ : Nat → Word) (x : Word) (iTerm : NumTerm)
    (hi : iTerm.eval ρ (updateEnv σ Y (evalNumOnes x (nTerm.eval ρ σ) (wTerm.eval ρ σ))) ≤ nTerm.eval ρ σ)
    (hwY : wTerm.hasStrVar Y = false) :
    (rowBV Y iTerm wTerm).evalNat ρ (updateEnv σ Y (evalNumOnes x (nTerm.eval ρ σ) (wTerm.eval ρ σ)))
      (wTerm.eval ρ σ) =
      countOnesPrefix x (iTerm.eval ρ (updateEnv σ Y (evalNumOnes x (nTerm.eval ρ σ) (wTerm.eval ρ σ)))) %
        2 ^ (wTerm.eval ρ σ) := by
  let σ' := updateEnv σ Y (evalNumOnes x (nTerm.eval ρ σ) (wTerm.eval ρ σ))
  have hw_eq : wTerm.eval ρ σ' = wTerm.eval ρ σ := numTerm_eval_updateStr_unused Y _ ρ σ wTerm hwY
  have hfold : ∀ k ≤ wTerm.eval ρ σ,
      (rowBV Y iTerm wTerm).evalNat ρ σ' k =
        (List.range k).foldl (fun acc b =>
          acc + if (countOnesPrefix x (iTerm.eval ρ σ')).testBit b then 2 ^ b else 0) 0 := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [BitVecForm.evalNat]
        rw [ih (by omega)]
        have hbit : (rowBV Y iTerm wTerm).evalBit ρ σ' k =
            (countOnesPrefix x (iTerm.eval ρ σ')).testBit k := by
          dsimp only [rowBV, σ']
          rw [updateEnv_same, hw_eq]
          exact evalNumOnes_lookup x (nTerm.eval ρ σ) (wTerm.eval ρ σ) (iTerm.eval ρ σ') k hi (by omega)
        rw [hbit]
  rw [hfold (wTerm.eval ρ σ) (Nat.le_refl _), bitvec_evalNat_testBit]

/-- Semantic soundness of `binEqForm`: holds iff `A` and `B` agree on every bit `k < wTerm`. -/
theorem sat_binEqForm_iff (A B : BitVecForm) (wTerm : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (binEqForm A B wTerm) = true ↔
      ∀ k < wTerm.eval ρ σ, A.evalBit ρ σ k = B.evalBit ρ σ k := by
  let kVar := max (max A.boundVar B.boundVar) wTerm.maxVar + 1
  change satSigmaB0 ρ σ (.bAll kVar wTerm (.iff (A.bitAt (.var kVar)) (B.bitAt (.var kVar)))) = true ↔ _
  simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq]
  constructor
  · intro h k hk
    have h1 := h k hk
    rw [A.sat_bitAt, B.sat_bitAt] at h1
    simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h1
    rw [A.evalBit_congr _ ρ σ k (fun y hy => updateEnv_ne ρ k (by dsimp only [kVar]; omega)),
        B.evalBit_congr _ ρ σ k (fun y hy => updateEnv_ne ρ k (by dsimp only [kVar]; omega))] at h1
    exact h1
  · intro h k hk
    rw [A.sat_bitAt, B.sat_bitAt]
    simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
    rw [A.evalBit_congr _ ρ σ k (fun y hy => updateEnv_ne ρ k (by dsimp only [kVar]; omega)),
        B.evalBit_congr _ ρ σ k (fun y hy => updateEnv_ne ρ k (by dsimp only [kVar]; omega))]
    exact h k hk

/-- Two `BitVecForm`s that agree on all bits `< w` have identical `evalNat` at `w`. -/
theorem evalNat_eq_of_bits_eq (A B : BitVecForm) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ w : Nat, (∀ k < w, A.evalBit ρ σ k = B.evalBit ρ σ k) →
      A.evalNat ρ σ w = B.evalNat ρ σ w
  | 0, _ => rfl
  | w + 1, h => by
      dsimp only [BitVecForm.evalNat]
      rw [evalNat_eq_of_bits_eq A B ρ σ w (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h w (Nat.lt_succ_self w)]

/-- Standard-model soundness of `evalNumOnes`: `evalNumOnes (σ X) n w` satisfies
`numOnesForm X Y nTerm wTerm` whenever `X ≠ Y` and `Y` does not occur in `nTerm` or `wTerm`. -/
theorem sat_numOnesForm_evalNumOnes (X Y : Nat) (nTerm wTerm : NumTerm)
    (hXY : X ≠ Y) (hnY : nTerm.hasStrVar Y = false) (hwY : wTerm.hasStrVar Y = false)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ (updateEnv σ Y (evalNumOnes (σ X) (nTerm.eval ρ σ) (wTerm.eval ρ σ)))
      (numOnesForm X Y nTerm wTerm) = true := by
  let n := nTerm.eval ρ σ
  let w := wTerm.eval ρ σ
  let σ' := updateEnv σ Y (evalNumOnes (σ X) n w)
  have hn_eq : ∀ ρ', (∀ y ≤ nTerm.maxVar, ρ' y = ρ y) → nTerm.eval ρ' σ' = n := fun ρ' hρ => by
    rw [numTerm_eval_updateStr_unused Y _ ρ' σ nTerm hnY]
    exact numTerm_evalLen_congr ρ' ρ _ nTerm hρ
  have hw_eq : ∀ ρ', (∀ y ≤ wTerm.maxVar, ρ' y = ρ y) → wTerm.eval ρ' σ' = w := fun ρ' hρ => by
    rw [numTerm_eval_updateStr_unused Y _ ρ' σ wTerm hwY]
    exact numTerm_evalLen_congr ρ' ρ _ wTerm hρ
  let iVar := max nTerm.maxVar wTerm.maxVar + 1
  dsimp only [numOnesForm]
  change satSigmaB0 ρ σ' (.and (binEqForm (rowBV Y .zero wTerm) zeroBV wTerm)
    (.bAll iVar nTerm
      (.and
        (.imp (.neg (.mem (.var iVar) X))
          (binEqForm (rowBV Y (.add (.var iVar) .one) wTerm) (rowBV Y (.var iVar) wTerm) wTerm))
        (.imp (.mem (.var iVar) X)
          (binSuccForm (rowBV Y (.var iVar) wTerm) (rowBV Y (.add (.var iVar) .one) wTerm) wTerm))))) = true
  rw [satSigmaB0, Bool.and_eq_true]
  constructor
  · rw [sat_binEqForm_iff]
    intro k hk
    rw [hw_eq ρ (fun _ _ => rfl)] at hk
    dsimp only [rowBV, zeroBV, σ']
    rw [updateEnv_same, hw_eq ρ (fun _ _ => rfl)]
    simp only [NumTerm.eval, NumTerm.evalLen, Nat.zero_mul, Nat.zero_add]
    have hlu := evalNumOnes_lookup (σ X) n w 0 k (Nat.zero_le n) hk
    simpa [countOnesPrefix] using hlu
  · simp only [satSigmaB0, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      satSigmaB0_imp, Bool.or_eq_true]
    intro i hi
    rw [hn_eq ρ (fun _ _ => rfl)] at hi
    let ρ' := updateEnv ρ iVar i
    have hρ'n : ∀ y ≤ nTerm.maxVar, ρ' y = ρ y := fun y hy => updateEnv_ne ρ i (by dsimp only [iVar]; omega)
    have hρ'w : ∀ y ≤ wTerm.maxVar, ρ' y = ρ y := fun y hy => updateEnv_ne ρ i (by dsimp only [iVar]; omega)
    have hXi : OracleCircuit.lookup (σ' X) ((NumTerm.var iVar).eval ρ' σ') = OracleCircuit.lookup (σ X) i := by
      simp only [NumTerm.eval, NumTerm.evalLen, ρ', σ', updateEnv_same, updateEnv_ne _ _ hXY]
    constructor
    · cases hbit : OracleCircuit.lookup (σ X) i with
      | true => left; rw [hXi, hbit]; rfl
      | false =>
          right
          rw [sat_binEqForm_iff]
          intro k hk
          rw [hw_eq ρ' hρ'w] at hk
          dsimp only [rowBV, σ', ρ']
          rw [updateEnv_same, hw_eq ρ' hρ'w]
          simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
          rw [evalNumOnes_lookup (σ X) n w (i + 1) k (by omega) hk,
              evalNumOnes_lookup (σ X) n w i k (by omega) hk]
          simp [countOnesPrefix, hbit]
    · cases hbit : OracleCircuit.lookup (σ X) i with
      | false => left; rw [hXi, hbit]; rfl
      | true =>
          right
          rw [sat_binSuccForm_iff]
          have hn1 : nTerm.eval ρ' σ = n := numTerm_evalLen_congr ρ' ρ _ nTerm hρ'n
          have hw1 : wTerm.eval ρ' σ = w := numTerm_evalLen_congr ρ' ρ _ wTerm hρ'w
          have hσ'_eq : σ' = updateEnv σ Y (evalNumOnes (σ X) (nTerm.eval ρ' σ) (wTerm.eval ρ' σ)) := by
            dsimp only [σ', n, w]; rw [hn1, hw1]
          have h1 : (rowBV Y (.add (.var iVar) .one) wTerm).evalNat ρ' σ' (wTerm.eval ρ' σ') =
              countOnesPrefix (σ X) (i + 1) % 2 ^ w := by
            rw [hw_eq ρ' hρ'w]
            have h := evalNat_rowBV_evalNumOnes Y nTerm wTerm ρ' σ (σ X) (.add (.var iVar) .one) (by
              have hn1' : nTerm.evalLen ρ' (fun X => (σ X).length) = n := hn1
              simp only [NumTerm.eval, NumTerm.evalLen, ρ', updateEnv_same]; rw [hn1']; exact hi) hwY
            rw [← hσ'_eq, hw1] at h
            simpa only [NumTerm.eval, NumTerm.evalLen, ρ', updateEnv_same] using h
          have h2 : (rowBV Y (.var iVar) wTerm).evalNat ρ' σ' (wTerm.eval ρ' σ') =
              countOnesPrefix (σ X) i % 2 ^ w := by
            rw [hw_eq ρ' hρ'w]
            have h := evalNat_rowBV_evalNumOnes Y nTerm wTerm ρ' σ (σ X) (.var iVar) (by
              have hn1' : nTerm.evalLen ρ' (fun X => (σ X).length) = n := hn1
              simp only [NumTerm.eval, NumTerm.evalLen, ρ', updateEnv_same]; rw [hn1']; omega) hwY
            rw [← hσ'_eq, hw1] at h
            simpa only [NumTerm.eval, NumTerm.evalLen, ρ', updateEnv_same] using h
          rw [h1, h2, hw_eq ρ' hρ'w]
          simp only [countOnesPrefix, hbit, ↓reduceIte, Nat.mod_add_mod]

/-- Semantic uniqueness of `numOnesForm`: every string `σ Y` satisfying `numOnesForm X Y nTerm wTerm`
encodes `countOnesPrefix (σ X) i % 2^w` in row `i` for every `i ≤ n`. -/
theorem numOnesForm_row_evalNat (X Y : Nat) (nTerm wTerm : NumTerm)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hsat : satSigmaB0 ρ σ (numOnesForm X Y nTerm wTerm) = true) :
    ∀ i ≤ nTerm.eval ρ σ,
      (rowBV Y (numConst i) wTerm).evalNat ρ σ (wTerm.eval ρ σ) =
        countOnesPrefix (σ X) i % 2 ^ (wTerm.eval ρ σ) := by
  let iVar := max nTerm.maxVar wTerm.maxVar + 1
  dsimp only [numOnesForm] at hsat
  rw [satSigmaB0, Bool.and_eq_true] at hsat
  rcases hsat with ⟨h0, hstep⟩
  simp only [satSigmaB0, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    satSigmaB0_imp, Bool.or_eq_true] at hstep
  intro i
  induction i with
  | zero =>
      intro _
      have hbits := (sat_binEqForm_iff (rowBV Y .zero wTerm) zeroBV wTerm ρ σ).mp h0
      have heq := evalNat_eq_of_bits_eq (rowBV Y .zero wTerm) zeroBV ρ σ (wTerm.eval ρ σ) hbits
      have hz : ∀ w, zeroBV.evalNat ρ σ w = 0 := fun w => by
        induction w with | zero => rfl | succ w ih => dsimp only [BitVecForm.evalNat]; rw [ih]; rfl
      rw [hz] at heq
      simpa [numConst, countOnesPrefix] using heq
  | succ i ih =>
      intro hi
      have hsi := hstep i (by omega)
      let ρ' := updateEnv ρ iVar i
      have hw_eq : wTerm.eval ρ' σ = wTerm.eval ρ σ :=
        numTerm_evalLen_congr ρ' ρ _ wTerm fun y hy => updateEnv_ne ρ i (by dsimp only [iVar]; omega)
      have hXi : OracleCircuit.lookup (σ X) ((NumTerm.var iVar).eval ρ' σ) = OracleCircuit.lookup (σ X) i := by
        simp only [NumTerm.eval, NumTerm.evalLen, ρ', updateEnv_same]
      have hrow_i : (rowBV Y (.var iVar) wTerm).evalNat ρ' σ (wTerm.eval ρ' σ) =
          (rowBV Y (numConst i) wTerm).evalNat ρ σ (wTerm.eval ρ σ) := by
        rw [hw_eq]
        have hb : ∀ k, (rowBV Y (.var iVar) wTerm).evalNat ρ' σ k = (rowBV Y (numConst i) wTerm).evalNat ρ σ k := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk =>
              dsimp only [BitVecForm.evalNat]; rw [ihk]
              have hbit : (rowBV Y (.var iVar) wTerm).evalBit ρ' σ k =
                  (rowBV Y (numConst i) wTerm).evalBit ρ σ k := by
                dsimp only [rowBV]; rw [hw_eq]
                simp [NumTerm.eval, NumTerm.evalLen, ρ', updateEnv_same]
              rw [hbit]
        exact hb _
      have hrow_succ : (rowBV Y (.add (.var iVar) .one) wTerm).evalNat ρ' σ (wTerm.eval ρ' σ) =
          (rowBV Y (numConst (i + 1)) wTerm).evalNat ρ σ (wTerm.eval ρ σ) := by
        rw [hw_eq]
        have hb : ∀ k, (rowBV Y (.add (.var iVar) .one) wTerm).evalNat ρ' σ k =
            (rowBV Y (numConst (i + 1)) wTerm).evalNat ρ σ k := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk =>
              dsimp only [BitVecForm.evalNat]; rw [ihk]
              have hbit : (rowBV Y (.add (.var iVar) .one) wTerm).evalBit ρ' σ k =
                  (rowBV Y (numConst (i + 1)) wTerm).evalBit ρ σ k := by
                dsimp only [rowBV]; rw [hw_eq]
                simp [NumTerm.eval, NumTerm.evalLen, ρ', updateEnv_same]
              rw [hbit]
        exact hb _
      cases hbit : OracleCircuit.lookup (σ X) i with
      | false =>
          rcases hsi.1 with hnot | heq
          · change (! !OracleCircuit.lookup (σ X) ((NumTerm.var iVar).eval ρ' σ)) = true at hnot
            rw [hXi, hbit] at hnot; cases hnot
          · have hbits := (sat_binEqForm_iff _ _ _ ρ' σ).mp heq
            have hnat := evalNat_eq_of_bits_eq _ _ ρ' σ (wTerm.eval ρ' σ) hbits
            rw [hrow_succ, hrow_i, ih (by omega)] at hnat
            simpa [countOnesPrefix, hbit] using hnat
      | true =>
          rcases hsi.2 with hnot | hsuc
          · change (!OracleCircuit.lookup (σ X) ((NumTerm.var iVar).eval ρ' σ)) = true at hnot
            rw [hXi, hbit] at hnot; cases hnot
          · have hnat := (sat_binSuccForm_iff _ _ _ ρ' σ).mp hsuc
            rw [hrow_succ, hrow_i, hw_eq, ih (by omega)] at hnat
            simpa [countOnesPrefix, hbit, Nat.mod_add_mod] using hnat

/-! ### 1.2: Universal 3-Bit Boolean / 4-to-2 CSA Gate Schema (`bfvGateSchema`) -/

/-- Fixed 10-atom propositional gate schema combining 3 opcode bits `(g0, g1, g2)` (atoms `0..2`)
with 7 child inputs `(c0..c6)` (atoms `3..9`):
`000=AND`, `001=OR`, `010=NEG`, `011=XOR`, `100=CSA4to2_Sum`, `101=CSA4to2_Carry`, `110=COPY`, `111=ZERO`. -/
def bfvGateSchema : PropSchema :=
  let g0 := PropSchema.atom 0; let g1 := PropSchema.atom 1; let g2 := PropSchema.atom 2
  let c0 := PropSchema.atom 3; let c1 := PropSchema.atom 4; let c2 := PropSchema.atom 5
  let c3 := PropSchema.atom 6; let c4 := PropSchema.atom 7; let c5 := PropSchema.atom 8
  let c6 := PropSchema.atom 9
  let iteS (b t f : PropSchema) : PropSchema := .or (.and b t) (.and (.neg b) f)
  let lo0 := iteS g0 (.or c0 c1) (.and c0 c1)
  let lo1 := iteS g0 (.xorS c0 c1) (.neg c0)
  let lo := iteS g1 lo1 lo0
  let s1 := .xorS (.xorS c0 c1) c2
  let m1 := .majS c4 c5 c6
  let hi0 := iteS g0 (.majS s1 m1 c3) (.xorS (.xorS s1 m1) c3)
  let hi1 := iteS g0 (.const false) c0
  let hi := iteS g1 hi1 hi0
  iteS g2 hi lo

/-- Semantic Boolean evaluator for the 3-bit gate opcode `(g0, g1, g2)` on 7 child bits `c0..c6`. -/
def bfvGateEval (g0 g1 g2 c0 c1 c2 c3 c4 c5 c6 : Bool) : Bool :=
  let s1 := xor (xor c0 c1) c2
  let m1 := (c4 && c5) || (xor c4 c5 && c6)
  if g2 then
    if g1 then (if g0 then false else c0)
    else if g0 then ((s1 && m1) || (xor s1 m1 && c3))
    else xor (xor s1 m1) c3
  else
    if g1 then (if g0 then xor c0 c1 else !c0)
    else if g0 then (c0 || c1) else (c0 && c1)

/-- Instantiates `bfvGateSchema` as a `SigmaB0Form`. -/
def bfvGateForm (g0 g1 g2 c0 c1 c2 c3 c4 c5 c6 : SigmaB0Form) : SigmaB0Form :=
  bfvGateSchema.toSigmaB0 (v0EnvOf [g0, g1, g2, c0, c1, c2, c3, c4, c5, c6])

/-- Exact semantic agreement between `PropSchema.toSigmaB0` and `PropSchema.evalBool`. -/
theorem satSigmaB0_propSchema (ρ : Nat → Nat) (σ : Nat → Word) (env : Nat → SigmaB0Form) :
    ∀ p : PropSchema,
      satSigmaB0 ρ σ (p.toSigmaB0 env) = p.evalBool (fun k => satSigmaB0 ρ σ (env k))
  | .const _ => rfl
  | .atom _ => rfl
  | .neg p => congrArg (!·) (satSigmaB0_propSchema ρ σ env p)
  | .and p q | .or p q => by
      dsimp only [PropSchema.toSigmaB0, PropSchema.evalBool, satSigmaB0]
      rw [satSigmaB0_propSchema ρ σ env p, satSigmaB0_propSchema ρ σ env q]
  | .imp p q => by
      dsimp only [PropSchema.toSigmaB0, PropSchema.evalBool]
      rw [satSigmaB0_imp, satSigmaB0_propSchema ρ σ env p, satSigmaB0_propSchema ρ σ env q]
  | .iff p q => by
      dsimp only [PropSchema.toSigmaB0, PropSchema.evalBool]
      rw [satSigmaB0_iff, satSigmaB0_propSchema ρ σ env p, satSigmaB0_propSchema ρ σ env q]
  | .xorS p q => by
      dsimp only [PropSchema.toSigmaB0, PropSchema.evalBool]
      rw [satSigmaB0_xorForm, satSigmaB0_propSchema ρ σ env p, satSigmaB0_propSchema ρ σ env q]
  | .majS a b c => by
      dsimp only [PropSchema.toSigmaB0, PropSchema.evalBool]
      rw [satSigmaB0_majForm, satSigmaB0_propSchema ρ σ env a, satSigmaB0_propSchema ρ σ env b,
        satSigmaB0_propSchema ρ σ env c]

/-- Exact semantic agreement between `bfvGateForm` and `bfvGateEval`. -/
theorem satSigmaB0_bfvGateForm (ρ : Nat → Nat) (σ : Nat → Word)
    (g0 g1 g2 c0 c1 c2 c3 c4 c5 c6 : SigmaB0Form) :
    satSigmaB0 ρ σ (bfvGateForm g0 g1 g2 c0 c1 c2 c3 c4 c5 c6) =
      bfvGateEval (satSigmaB0 ρ σ g0) (satSigmaB0 ρ σ g1) (satSigmaB0 ρ σ g2)
        (satSigmaB0 ρ σ c0) (satSigmaB0 ρ σ c1) (satSigmaB0 ρ σ c2)
        (satSigmaB0 ρ σ c3) (satSigmaB0 ρ σ c4) (satSigmaB0 ρ σ c5)
        (satSigmaB0 ρ σ c6) := by
  dsimp only [bfvGateForm, bfvGateSchema]
  rw [satSigmaB0_propSchema]
  dsimp only [PropSchema.evalBool, v0EnvOf, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, bfvGateEval]
  cases satSigmaB0 ρ σ g2 <;> cases satSigmaB0 ρ σ g1 <;> cases satSigmaB0 ρ σ g0 <;> simp

/-- Preservation of string-variable freshness through `bfvGateForm`. -/
theorem bfvGateForm_hasStrVar (Y : Nat) (g0 g1 g2 c0 c1 c2 c3 c4 c5 c6 : SigmaB0Form)
    (h : g0.hasStrVar Y = false ∧ g1.hasStrVar Y = false ∧ g2.hasStrVar Y = false ∧
      c0.hasStrVar Y = false ∧ c1.hasStrVar Y = false ∧ c2.hasStrVar Y = false ∧
      c3.hasStrVar Y = false ∧ c4.hasStrVar Y = false ∧ c5.hasStrVar Y = false ∧
      c6.hasStrVar Y = false) :
    (bfvGateForm g0 g1 g2 c0 c1 c2 c3 c4 c5 c6).hasStrVar Y = false := by
  have hgen : ∀ (p : PropSchema) (env : Nat → SigmaB0Form),
      (∀ k, (env k).hasStrVar Y = false) → (p.toSigmaB0 env).hasStrVar Y = false := by
    intro p env henv
    induction p with
    | const _ => rfl
    | atom k => exact henv k
    | neg a ih => exact ih
    | and a b iha ihb | or a b iha ihb => simp [PropSchema.toSigmaB0, SigmaB0Form.hasStrVar, iha, ihb]
    | imp a b iha ihb => simp [PropSchema.toSigmaB0, SigmaB0Form.imp, SigmaB0Form.hasStrVar, iha, ihb]
    | iff a b iha ihb =>
        simp [PropSchema.toSigmaB0, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, iha, ihb]
    | xorS a b iha ihb =>
        simp [PropSchema.toSigmaB0, SigmaB0Form.xorForm, SigmaB0Form.hasStrVar, iha, ihb]
    | majS a b c iha ihb ihc =>
        simp [PropSchema.toSigmaB0, majForm, SigmaB0Form.xorForm, SigmaB0Form.hasStrVar, iha, ihb, ihc]
  apply hgen; intro k
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | 9 => exact h9
  | _ + 10 => rfl

/-! ### 1.3: `BFV` (Balanced Binary-Tree Formula Value) Specification & Witness -/

/-- Specification of a balanced binary-tree formula evaluation instance (`BFV`) of `aTerm` leaves
(nodes `1 ≤ m < 2 * aTerm`, node bit-width `wTerm`, total string length `2 * aTerm * wTerm`),
with leaf formula `leaf`, 3-bit opcode `(g0, g1, g2)`, and 7 purely arithmetic child selectors `sel`. -/
structure BFVSpec where
  -- Numeric variable indexing tree node `m < 2 * a`.
  mVar : Nat
  -- Numeric variable indexing bit position `j < W` within node `m`.
  jVar : Nat
  -- Numeric variable indexing child-block offset `d < 2 * W`.
  dVar : Nat
  -- Pairwise distinctness of `(mVar, jVar, dVar)`.
  vars_distinct : mVar ≠ jVar ∧ mVar ≠ dVar ∧ jVar ≠ dVar
  -- Leaf-count term `a`.
  aTerm : NumTerm
  -- Per-node bit-width term `W`.
  wTerm : NumTerm
  -- Freshness of `(mVar, jVar, dVar)` relative to `aTerm` and `wTerm`.
  aTerm_fresh : aTerm.maxVar < min mVar (min jVar dVar)
  wTerm_fresh : wTerm.maxVar < min mVar (min jVar dVar)
  -- `Σ^B_0` formula specifying leaf bit `(m, j)` for `a ≤ m < 2 * a`, `j < W`.
  leaf : SigmaB0Form
  -- `Σ^B_0` formulas specifying the 3 opcode bits `(g0, g1, g2)` at `(m, j)`.
  g0 : SigmaB0Form
  g1 : SigmaB0Form
  g2 : SigmaB0Form
  -- Seven purely arithmetic child-wire selectors `sel r` over `(m, j, d)` with `d < 2 * W`.
  sel : Fin 7 → SigmaB0Form
  -- Every selector is purely arithmetic (independent of string bit values).
  sel_arith : ∀ r : Fin 7, isArithOnly (sel r) = true

/-- Checks whether string variable `Y` occurs anywhere in a `BFVSpec`. -/
def BFVSpec.hasStrVar (spec : BFVSpec) (Y : Nat) : Bool :=
  spec.aTerm.hasStrVar Y || spec.wTerm.hasStrVar Y || spec.leaf.hasStrVar Y ||
  spec.g0.hasStrVar Y || spec.g1.hasStrVar Y || spec.g2.hasStrVar Y ||
  (List.finRange 7).any fun r => (spec.sel r).hasStrVar Y

/-- Total evaluation-vector length `2 * aTerm * wTerm` of a `BFVSpec`. -/
def BFVSpec.lenTerm (spec : BFVSpec) : NumTerm :=
  .mul (.add spec.aTerm spec.aTerm) spec.wTerm

/-- Pure `Σ^B_0` first-match child-wire lookup `tap_r(m, j)`: evaluates to `Y[2 * m * W + d]` at
the least `d < 2 * W` satisfying `spec.sel r`, or `false` if none matches. -/
def bfvTapForm (spec : BFVSpec) (Y : Nat) (r : Fin 7) : SigmaB0Form :=
  let d' := max (max spec.mVar (max spec.jVar spec.dVar))
    (max spec.wTerm.maxVar (spec.sel r).maxVar) + 1
  let twoW := .add spec.wTerm spec.wTerm
  let childIdx := .add (.mul (.add (.var spec.mVar) (.var spec.mVar)) spec.wTerm) (.var spec.dVar)
  .bEx spec.dVar twoW
    (.and (spec.sel r)
      (.and (.bAll d' (.var spec.dVar) (.neg ((spec.sel r).substNum spec.dVar (.var d'))))
        (.mem childIdx Y)))

/-- Pure `Σ^B_0` internal-node evaluation formula for `BFVSpec` at `(mVar, jVar)`. -/
def bfvNodeForm (spec : BFVSpec) (Y : Nat) : SigmaB0Form :=
  bfvGateForm spec.g0 spec.g1 spec.g2
    (bfvTapForm spec Y 0) (bfvTapForm spec Y 1) (bfvTapForm spec Y 2)
    (bfvTapForm spec Y 3) (bfvTapForm spec Y 4) (bfvTapForm spec Y 5)
    (bfvTapForm spec Y 6)

/-- Pure `Σ^B_0` Balanced Boolean Formula Value (`BFV`) specification for `VNC¹`: string `Y` of
length `2 * a * W` matches `spec.leaf` at leaves (`a ≤ m < 2 * a`) and `bfvNodeForm` at every
internal node (`1 ≤ m < a`). -/
def bfvForm (spec : BFVSpec) (Y : Nat) : SigmaB0Form :=
  let twoA := .add spec.aTerm spec.aTerm
  let idx := .add (.mul (.var spec.mVar) spec.wTerm) (.var spec.jVar)
  .bAll spec.mVar twoA
    (.bAll spec.jVar spec.wTerm
      (.and
        (.imp (.le spec.aTerm (.var spec.mVar)) (.iff (.mem idx Y) spec.leaf))
        (.imp (.and (.lt .zero (.var spec.mVar)) (.lt (.var spec.mVar) spec.aTerm))
          (.iff (.mem idx Y) (bfvNodeForm spec Y)))))

/-- Constructive fuel-bounded recursive evaluator computing the `W`-bit block of tree node `m`. -/
def evalBFVNode (spec : BFVSpec) (ρ : Nat → Nat) (σ : Nat → Word) (a W : Nat) :
    Nat → Nat → Word
  | 0, _ => List.replicate W false
  | fuel + 1, m =>
      if a ≤ m then
        (List.range W).map fun j =>
          satSigmaB0 (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) σ spec.leaf
      else if 0 < m then
        let left := evalBFVNode spec ρ σ a W fuel (2 * m)
        let right := evalBFVNode spec ρ σ a W fuel (2 * m + 1)
        let child := left ++ right
        (List.range W).map fun j =>
          let ρ' := updateEnv (updateEnv ρ spec.mVar m) spec.jVar j
          let tapVal (r : Fin 7) : Bool :=
            match (List.range (2 * W)).find? (fun d =>
              satArithOnly (updateEnv ρ' spec.dVar d) (fun X => (σ X).length) (spec.sel r)) with
            | none => false
            | some d => OracleCircuit.lookup child d
          bfvGateEval
            (satSigmaB0 ρ' σ spec.g0) (satSigmaB0 ρ' σ spec.g1) (satSigmaB0 ρ' σ spec.g2)
            (tapVal 0) (tapVal 1) (tapVal 2) (tapVal 3) (tapVal 4) (tapVal 5) (tapVal 6)
      else List.replicate W false

/-- Length of `evalBFVNode` is always `W`. -/
theorem evalBFVNode_length (spec : BFVSpec) (ρ : Nat → Nat) (σ : Nat → Word) (a W : Nat) :
    ∀ fuel m : Nat, (evalBFVNode spec ρ σ a W fuel m).length = W
  | 0, _ => List.length_replicate
  | _ + 1, m => by dsimp only [evalBFVNode]; split_ifs <;> simp

/-- `evalBFVNode` is invariant under increasing fuel once `2 * a - m ≤ fuel`. -/
theorem evalBFVNode_fuel_irrel (spec : BFVSpec) (ρ : Nat → Nat) (σ : Nat → Word) (a W : Nat) :
    ∀ fuel₁ fuel₂ m : Nat, 2 * a - m ≤ fuel₁ → 2 * a - m ≤ fuel₂ → m < 2 * a →
      evalBFVNode spec ρ σ a W fuel₁ m = evalBFVNode spec ρ σ a W fuel₂ m := by
  intro fuel₁
  induction fuel₁ with
  | zero => intro _ m h1 _ hlt; omega
  | succ f₁ ih =>
      intro fuel₂ m h1 h2 hlt
      cases fuel₂ with
      | zero => omega
      | succ f₂ =>
          dsimp only [evalBFVNode]
          split_ifs with ha hpos
          · rfl
          · rw [ih f₂ (2 * m) (by omega) (by omega) (by omega),
                ih f₂ (2 * m + 1) (by omega) (by omega) (by omega)]
          · rfl

/-- Constructive standard-model witness for `bfvForm spec Y` of exact length `2 * a * W`. -/
def evalBFV (spec : BFVSpec) (ρ : Nat → Nat) (σ : Nat → Word) : Word :=
  let a := spec.aTerm.eval ρ σ
  let W := spec.wTerm.eval ρ σ
  ((List.range (2 * a)).map fun m => evalBFVNode spec ρ σ a W (2 * a - m) m).flatten

/-- Exact length of `evalBFV spec ρ σ` is `2 * a * W`. -/
theorem evalBFV_length (spec : BFVSpec) (ρ : Nat → Nat) (σ : Nat → Word) :
    (evalBFV spec ρ σ).length = spec.lenTerm.eval ρ σ := by
  dsimp only [evalBFV, BFVSpec.lenTerm, NumTerm.eval, NumTerm.evalLen]
  rw [flatten_map_fixed_length (List.range _) _ _ (fun m _ => evalBFVNode_length spec ρ σ _ _ _ m),
    List.length_range]
  have h2 : spec.aTerm.evalLen ρ (fun X => (σ X).length) + spec.aTerm.evalLen ρ (fun X => (σ X).length) =
      2 * spec.aTerm.evalLen ρ (fun X => (σ X).length) := by omega
  rw [h2]

/-- Exact bit lookup in `evalBFV spec ρ σ` at `(m, j)` for `m < 2 * a` and `j < W`. -/
theorem evalBFV_lookup (spec : BFVSpec) (ρ : Nat → Nat) (σ : Nat → Word) (m j : Nat)
    (hm : m < 2 * spec.aTerm.eval ρ σ) (hj : j < spec.wTerm.eval ρ σ) :
    OracleCircuit.lookup (evalBFV spec ρ σ) (m * spec.wTerm.eval ρ σ + j) =
      OracleCircuit.lookup (evalBFVNode spec ρ σ (spec.aTerm.eval ρ σ) (spec.wTerm.eval ρ σ)
        (2 * spec.aTerm.eval ρ σ - m) m) j := by
  dsimp only [OracleCircuit.lookup, evalBFV]
  rw [lookup_flatten_map_range (2 * spec.aTerm.eval ρ σ) (spec.wTerm.eval ρ σ) _
    (fun k _ => evalBFVNode_length spec ρ σ _ _ _ k) m j hm hj]

private theorem find_range_spec (p : Nat → Bool) : ∀ n : Nat,
    match (List.range n).find? p with
    | none => ∀ d < n, p d = false
    | some d => d < n ∧ p d = true ∧ ∀ d' < d, p d' = false := by
  intro n; induction n with
  | zero => intro d hd; omega
  | succ n ih =>
      rw [List.range_succ, List.find?_append]
      cases hf : (List.range n).find? p with
      | some d =>
          rw [hf] at ih; dsimp only [Option.or]
          exact ⟨Nat.lt_succ_of_lt ih.1, ih.2.1, ih.2.2⟩
      | none =>
          rw [hf] at ih; simp only [Option.none_or, List.find?_cons]
          cases hp : p n with
          | true => exact ⟨Nat.lt_succ_self n, hp, fun d' hd' => ih d' hd'⟩
          | false =>
              intro d hd
              by_cases hdn : d < n
              · exact ih d hdn
              · have heq : d = n := by omega
                subst heq; exact hp

private theorem satSigmaB0_firstMatch_iff (p : Nat → Bool) (q : Nat → Bool) (n : Nat) :
    ((List.range n).any fun d => p d && ((List.range d).all fun d' => !(p d')) && q d) =
      match (List.range n).find? p with
      | none => false
      | some d => q d := by
  have hspec := find_range_spec p n
  cases hf : (List.range n).find? p with
  | none =>
      rw [hf] at hspec; dsimp only
      cases hany : ((List.range n).any fun d => p d && ((List.range d).all fun d' => !(p d')) && q d) with
      | false => rfl
      | true =>
          obtain ⟨d, hd, htrue⟩ := List.any_eq_true.mp hany
          simp only [List.mem_range, Bool.and_eq_true] at hd htrue
          rw [hspec d hd] at htrue; cases htrue.1.1
  | some d₀ =>
      rw [hf] at hspec; dsimp only
      cases hq : q d₀ with
      | true =>
          apply List.any_eq_true.mpr
          refine ⟨d₀, List.mem_range.mpr hspec.1, ?_⟩
          simp only [hspec.2.1, hq, Bool.true_and, Bool.and_true, List.all_eq_true, List.mem_range]
          intro d' hd'; rw [hspec.2.2 d' hd']; rfl
      | false =>
          cases hany : ((List.range n).any fun d => p d && ((List.range d).all fun d' => !(p d')) && q d) with
          | false => rfl
          | true =>
              obtain ⟨d, hd, htrue⟩ := List.any_eq_true.mp hany
              simp only [List.mem_range, Bool.and_eq_true, List.all_eq_true] at hd htrue
              by_cases hlt : d < d₀
              · rw [hspec.2.2 d hlt] at htrue; cases htrue.1.1
              · by_cases hgt : d₀ < d
                · have hneg := htrue.1.2 d₀ hgt
                  rw [hspec.2.1] at hneg; cases hneg
                · have heq : d = d₀ := by omega
                  subst heq; rw [hq] at htrue; cases htrue.2

/-- Standard-model soundness of `evalBFV`: `evalBFV spec ρ σ` satisfies `bfvForm spec Y`
whenever `spec.hasStrVar Y = false`. -/
theorem sat_bfvForm_evalBFV (spec : BFVSpec) (Y : Nat) (hY : spec.hasStrVar Y = false)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ (updateEnv σ Y (evalBFV spec ρ σ)) (bfvForm spec Y) = true := by
  have hYparts : spec.aTerm.hasStrVar Y = false ∧ spec.wTerm.hasStrVar Y = false ∧
      spec.leaf.hasStrVar Y = false ∧ spec.g0.hasStrVar Y = false ∧
      spec.g1.hasStrVar Y = false ∧ spec.g2.hasStrVar Y = false ∧
      ∀ r : Fin 7, (spec.sel r).hasStrVar Y = false := by
    dsimp only [BFVSpec.hasStrVar] at hY
    simp only [Bool.or_eq_false_iff, List.any_eq_false] at hY
    refine ⟨hY.1.1.1.1.1.1, hY.1.1.1.1.1.2, hY.1.1.1.1.2, hY.1.1.1.2, hY.1.1.2, hY.1.2, fun r => ?_⟩
    exact Bool.eq_false_iff.mpr (hY.2 r (List.mem_finRange r))
  let a := spec.aTerm.eval ρ σ
  let W := spec.wTerm.eval ρ σ
  let σ' := updateEnv σ Y (evalBFV spec ρ σ)
  have ha_eq : ∀ ρ', (∀ y ≤ spec.aTerm.maxVar, ρ' y = ρ y) → spec.aTerm.eval ρ' σ' = a := fun ρ' hρ => by
    rw [numTerm_eval_updateStr_unused Y _ ρ' σ spec.aTerm hYparts.1]
    exact numTerm_evalLen_congr ρ' ρ _ spec.aTerm hρ
  have hw_eq : ∀ ρ', (∀ y ≤ spec.wTerm.maxVar, ρ' y = ρ y) → spec.wTerm.eval ρ' σ' = W := fun ρ' hρ => by
    rw [numTerm_eval_updateStr_unused Y _ ρ' σ spec.wTerm hYparts.2.1]
    exact numTerm_evalLen_congr ρ' ρ _ spec.wTerm hρ
  have hmj : spec.mVar ≠ spec.jVar := spec.vars_distinct.1
  have hmd : spec.mVar ≠ spec.dVar := spec.vars_distinct.2.1
  have hjd : spec.jVar ≠ spec.dVar := spec.vars_distinct.2.2
  have haF := spec.aTerm_fresh
  have hwF := spec.wTerm_fresh
  dsimp only [bfvForm]
  simp only [satSigmaB0, List.all_eq_true, List.mem_range, Bool.and_eq_true, satSigmaB0_imp,
    satSigmaB0_iff, Bool.or_eq_true, beq_iff_eq]
  intro m hm
  have ha0 : spec.aTerm.evalLen ρ (fun X => (σ' X).length) = a := ha_eq ρ (fun _ _ => rfl)
  dsimp only [NumTerm.eval, NumTerm.evalLen] at hm
  have hm' : m < 2 * a := by
    change m < spec.aTerm.evalLen ρ (fun X => (σ' X).length) +
      spec.aTerm.evalLen ρ (fun X => (σ' X).length) at hm
    omega
  intro j hj
  let ρm := updateEnv ρ spec.mVar m
  let ρmj := updateEnv ρm spec.jVar j
  have hρmw : ∀ y ≤ spec.wTerm.maxVar, ρm y = ρ y := fun y hy => updateEnv_ne ρ m (by omega)
  have hρmja : ∀ y ≤ spec.aTerm.maxVar, ρmj y = ρ y := fun y hy => by
    dsimp only [ρmj, ρm]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  have hρmjw : ∀ y ≤ spec.wTerm.maxVar, ρmj y = ρ y := fun y hy => by
    dsimp only [ρmj, ρm]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  have hj' : j < W := by
    have h1 : spec.wTerm.eval ρm σ' = W := hw_eq ρm hρmw
    simpa only [NumTerm.eval] using h1 ▸ hj
  have hmj_val : ρmj spec.mVar = m := by dsimp only [ρmj, ρm]; rw [updateEnv_ne _ _ hmj, updateEnv_same]
  have hidx : (NumTerm.add (.mul (.var spec.mVar) spec.wTerm) (.var spec.jVar)).eval ρmj σ' = m * W + j := by
    have hwval : spec.wTerm.evalLen ρmj (fun X => (σ' X).length) = W := hw_eq ρmj hρmjw
    have hjval : ρmj spec.jVar = j := by dsimp only [ρmj]; rw [updateEnv_same]
    dsimp only [NumTerm.eval, NumTerm.evalLen]
    rw [hmj_val, hjval, hwval]
  have hYval : OracleCircuit.lookup (σ' Y)
      ((NumTerm.add (.mul (.var spec.mVar) spec.wTerm) (.var spec.jVar)).eval ρmj σ') =
      OracleCircuit.lookup (evalBFVNode spec ρ σ a W (2 * a - m) m) j := by
    rw [hidx]; dsimp only [σ']; rw [updateEnv_same]
    exact evalBFV_lookup spec ρ σ m j hm' hj'
  have hamj : spec.aTerm.evalLen ρmj (fun X => (σ' X).length) = a := ha_eq ρmj hρmja
  constructor
  · by_cases hle : a ≤ m
    · right
      rw [hYval, satSigmaB0_updateStr_unused Y _ σ spec.leaf ρmj hYparts.2.2.1]
      have hpos : 2 * a - m = (2 * a - m - 1) + 1 := by omega
      rw [hpos]; dsimp only [evalBFVNode]; simp only [hle, ↓reduceIte]
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_map, List.getElem?_range hj', Option.map_some, Option.getD_some]
    · left
      change (!decide (spec.aTerm.evalLen ρmj (fun X => (σ' X).length) ≤ ρmj spec.mVar)) = true
      rw [hamj, hmj_val, decide_eq_false hle]; rfl
  · by_cases hmid : 0 < m ∧ m < a
    · right
      rw [hYval]
      have hpos : 2 * a - m = (2 * a - m - 1) + 1 := by omega
      rw [hpos]; dsimp only [evalBFVNode]
      simp only [show ¬a ≤ m by omega, ↓reduceIte, hmid.1]
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_map, List.getElem?_range hj', Option.map_some, Option.getD_some]
      dsimp only [bfvNodeForm]
      rw [satSigmaB0_bfvGateForm,
        satSigmaB0_updateStr_unused Y _ σ spec.g0 ρmj hYparts.2.2.2.1,
        satSigmaB0_updateStr_unused Y _ σ spec.g1 ρmj hYparts.2.2.2.2.1,
        satSigmaB0_updateStr_unused Y _ σ spec.g2 ρmj hYparts.2.2.2.2.2.1]
      have htap : ∀ r : Fin 7, satSigmaB0 ρmj σ' (bfvTapForm spec Y r) =
          match (List.range (2 * W)).find? (fun d =>
            satArithOnly (updateEnv ρmj spec.dVar d) (fun X => (σ X).length) (spec.sel r)) with
          | none => false
          | some d => OracleCircuit.lookup
              (evalBFVNode spec ρ σ a W (2 * a - m - 1) (2 * m) ++
               evalBFVNode spec ρ σ a W (2 * a - m - 1) (2 * m + 1)) d := by
        intro r
        let d' := max (max spec.mVar (max spec.jVar spec.dVar))
          (max spec.wTerm.maxVar (spec.sel r).maxVar) + 1
        dsimp only [bfvTapForm]
        change satSigmaB0 ρmj σ' (.bEx spec.dVar (.add spec.wTerm spec.wTerm)
          (.and (spec.sel r)
            (.and (.bAll d' (.var spec.dVar) (.neg ((spec.sel r).substNum spec.dVar (.var d'))))
              (.mem (.add (.mul (.add (.var spec.mVar) (.var spec.mVar)) spec.wTerm) (.var spec.dVar)) Y)))) = _
        have h2w : (NumTerm.add spec.wTerm spec.wTerm).eval ρmj σ' = 2 * W := by
          have hw1 : spec.wTerm.eval ρmj σ' = W := hw_eq ρmj hρmjw
          dsimp only [NumTerm.eval, NumTerm.evalLen] at hw1 ⊢; omega
        dsimp only [satSigmaB0]
        change ((List.range ((NumTerm.add spec.wTerm spec.wTerm).eval ρmj σ')).any _) = _
        rw [h2w]
        let pFn : Nat → Bool := fun d =>
          satArithOnly (updateEnv ρmj spec.dVar d) (fun X => (σ X).length) (spec.sel r)
        let qFn : Nat → Bool := fun d =>
          OracleCircuit.lookup
            (evalBFVNode spec ρ σ a W (2 * a - m - 1) (2 * m) ++
             evalBFVNode spec ρ σ a W (2 * a - m - 1) (2 * m + 1)) d
        have hcongr : ∀ d ∈ List.range (2 * W),
            (satSigmaB0 (updateEnv ρmj spec.dVar d) σ' (spec.sel r) &&
              (((List.range (NumTerm.eval (updateEnv ρmj spec.dVar d) σ' (.var spec.dVar))).all fun k =>
                !satSigmaB0 (updateEnv (updateEnv ρmj spec.dVar d) d' k) σ'
                  ((spec.sel r).substNum spec.dVar (.var d'))) &&
              satSigmaB0 (updateEnv ρmj spec.dVar d) σ'
                (.mem (.add (.mul (.add (.var spec.mVar) (.var spec.mVar)) spec.wTerm) (.var spec.dVar)) Y))) =
            (pFn d && ((List.range d).all fun k => !pFn k) && qFn d) := by
          intro d hd
          have hd_lt : d < 2 * W := List.mem_range.mp hd
          have hsel : ∀ k : Nat, satSigmaB0 (updateEnv ρmj spec.dVar k) σ' (spec.sel r) = pFn k := fun k => by
            rw [satSigmaB0_updateStr_unused Y _ σ (spec.sel r) _ (hYparts.2.2.2.2.2.2 r)]
            exact satSigmaB0_eq_satArithOnly σ (spec.sel r) (updateEnv ρmj spec.dVar k) (spec.sel_arith r)
          have hsel_sub : ∀ k : Nat,
              satSigmaB0 (updateEnv (updateEnv ρmj spec.dVar d) d' k) σ'
                ((spec.sel r).substNum spec.dVar (.var d')) = pFn k := fun k => by
            rw [satSigmaB0_substNum]
            simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
            have hupd : satSigmaB0 (updateEnv (updateEnv (updateEnv ρmj spec.dVar d) d' k) spec.dVar k) σ'
                (spec.sel r) = satSigmaB0 (updateEnv ρmj spec.dVar k) σ' (spec.sel r) := by
              apply satSigmaB0_congr_env; intro y hy
              by_cases hyd : y = spec.dVar
              · subst hyd; simp [updateEnv]
              · have hyd' : y ≠ d' := by dsimp only [d']; omega
                rw [updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyd', updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyd]
            rw [hupd, hsel k]
          have hmem : satSigmaB0 (updateEnv ρmj spec.dVar d) σ'
              (.mem (.add (.mul (.add (.var spec.mVar) (.var spec.mVar)) spec.wTerm) (.var spec.dVar)) Y) =
              qFn d := by
            have hw_d : spec.wTerm.eval (updateEnv ρmj spec.dVar d) σ' = W :=
              hw_eq _ fun y hy => by rw [updateEnv_ne _ _ (by omega)]; exact hρmjw y hy
            have hm_d : (updateEnv ρmj spec.dVar d) spec.mVar = m := by
              rw [updateEnv_ne _ _ hmd]; exact hmj_val
            have hcidx : (NumTerm.add (.mul (.add (.var spec.mVar) (.var spec.mVar)) spec.wTerm)
                (.var spec.dVar)).eval (updateEnv ρmj spec.dVar d) σ' = 2 * m * W + d := by
              dsimp only [NumTerm.eval, NumTerm.evalLen] at hw_d ⊢
              rw [hm_d, updateEnv_same, hw_d, ← Nat.two_mul]
            dsimp only [satSigmaB0]
            change OracleCircuit.lookup (σ' Y)
              ((NumTerm.add (.mul (.add (.var spec.mVar) (.var spec.mVar)) spec.wTerm)
                (.var spec.dVar)).eval (updateEnv ρmj spec.dVar d) σ') = qFn d
            rw [hcidx]; dsimp only [σ', qFn]; rw [updateEnv_same]
            by_cases hdw : d < W
            · rw [evalBFV_lookup spec ρ σ (2 * m) d (by omega) hdw]
              dsimp only [OracleCircuit.lookup]
              have hlenL := evalBFVNode_length spec ρ σ a W (2 * a - m - 1) (2 * m)
              rw [List.getElem?_append_left (by omega),
                evalBFVNode_fuel_irrel spec ρ σ a W (2 * a - 2 * m) (2 * a - m - 1) (2 * m)
                  (Nat.le_refl _) (by omega) (by omega)]
            · have hdw2 : d - W < W := by omega
              have hidx2 : 2 * m * W + d = (2 * m + 1) * W + (d - W) := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              rw [hidx2, evalBFV_lookup spec ρ σ (2 * m + 1) (d - W) (by omega) hdw2]
              dsimp only [OracleCircuit.lookup]
              have hlenL := evalBFVNode_length spec ρ σ a W (2 * a - m - 1) (2 * m)
              rw [List.getElem?_append_right (by omega), hlenL,
                evalBFVNode_fuel_irrel spec ρ σ a W (2 * a - (2 * m + 1)) (2 * a - m - 1) (2 * m + 1)
                  (Nat.le_refl _) (by omega) (by omega)]
          have hdv : (NumTerm.var spec.dVar).eval (updateEnv ρmj spec.dVar d) σ' = d := by
            simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
          rw [hsel d, hdv, hmem, Bool.and_assoc]
          congr 2; congr 1; funext k; rw [hsel_sub k]
        have hany_eq : ((List.range (2 * W)).any fun d =>
            satSigmaB0 (updateEnv ρmj spec.dVar d) σ' (spec.sel r) &&
              (((List.range ((NumTerm.var spec.dVar).eval (updateEnv ρmj spec.dVar d) σ')).all fun k =>
                !satSigmaB0 (updateEnv (updateEnv ρmj spec.dVar d) d' k) σ'
                  ((spec.sel r).substNum spec.dVar (.var d'))) &&
              satSigmaB0 (updateEnv ρmj spec.dVar d) σ'
                (.mem (.add (.mul (.add (.var spec.mVar) (.var spec.mVar)) spec.wTerm) (.var spec.dVar)) Y))) =
            ((List.range (2 * W)).any fun d => pFn d && ((List.range d).all fun k => !pFn k) && qFn d) :=
          by
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true]
            exact ⟨fun ⟨d, hd, htd⟩ => ⟨d, hd, (hcongr d hd).symm.trans htd⟩,
              fun ⟨d, hd, htd⟩ => ⟨d, hd, (hcongr d hd).trans htd⟩⟩
        change ((List.range (2 * W)).any fun d =>
            satSigmaB0 (updateEnv ρmj spec.dVar d) σ' (spec.sel r) &&
              (((List.range ((NumTerm.var spec.dVar).eval (updateEnv ρmj spec.dVar d) σ')).all fun k =>
                !satSigmaB0 (updateEnv (updateEnv ρmj spec.dVar d) d' k) σ'
                  ((spec.sel r).substNum spec.dVar (.var d'))) &&
              satSigmaB0 (updateEnv ρmj spec.dVar d) σ'
                (.mem (.add (.mul (.add (.var spec.mVar) (.var spec.mVar)) spec.wTerm) (.var spec.dVar)) Y))) = _
        rw [hany_eq, satSigmaB0_firstMatch_iff]
      rw [htap 0, htap 1, htap 2, htap 3, htap 4, htap 5, htap 6]; rfl
    · left
      change (!(decide (0 < ρmj spec.mVar) &&
        decide (ρmj spec.mVar < spec.aTerm.evalLen ρmj (fun X => (σ' X).length)))) = true
      rw [hamj, hmj_val]
      cases h1 : decide (0 < m)
      · rfl
      · cases h2 : decide (m < a)
        · rfl
        · exact (hmid ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩).elim

/-! ### 1.4: `MCV` (Topological Boolean DAG Circuit Value) Specification & Witness -/

/-- Specification of a topological Boolean DAG circuit value instance (`MCV`) of size `nTerm`,
with leaf selector `isLeaf`, leaf value `leaf`, 3-bit gate opcode `(g0, g1, g2)`, and 7 wire
selectors `sel` querying strictly earlier gates `d < i`. -/
structure MCVSpec where
  -- Numeric variable indexing gate `i < N`.
  iVar : Nat
  -- Numeric variable indexing earlier wire `d < i`.
  dVar : Nat
  -- Distinctness of `iVar` and `dVar`.
  vars_distinct : iVar ≠ dVar
  -- Circuit size term `N`.
  nTerm : NumTerm
  -- Freshness of `(iVar, dVar)` relative to `nTerm`.
  nTerm_fresh : nTerm.maxVar < min iVar dVar
  -- `Σ^B_0` predicate selecting input/leaf gates at `i`.
  isLeaf : SigmaB0Form
  -- `Σ^B_0` formula defining the leaf value at `i`.
  leaf : SigmaB0Form
  -- `Σ^B_0` formulas defining the 3 gate opcode bits `(g0, g1, g2)` at `i`.
  g0 : SigmaB0Form
  g1 : SigmaB0Form
  g2 : SigmaB0Form
  -- Seven `Σ^B_0` selectors `sel r` choosing an earlier gate `d < i`.
  sel : Fin 7 → SigmaB0Form

/-- Checks whether string variable `Y` occurs anywhere in an `MCVSpec`. -/
def MCVSpec.hasStrVar (spec : MCVSpec) (Y : Nat) : Bool :=
  spec.nTerm.hasStrVar Y || spec.isLeaf.hasStrVar Y || spec.leaf.hasStrVar Y ||
  spec.g0.hasStrVar Y || spec.g1.hasStrVar Y || spec.g2.hasStrVar Y ||
  (List.finRange 7).any fun r => (spec.sel r).hasStrVar Y

/-- Pure `Σ^B_0` first-match wire lookup `tap_r(i)` over strictly earlier gates `d < i`. -/
def mcvTapForm (spec : MCVSpec) (Y : Nat) (r : Fin 7) : SigmaB0Form :=
  let d' := max (max spec.iVar spec.dVar) (spec.sel r).maxVar + 1
  .bEx spec.dVar (.var spec.iVar)
    (.and (spec.sel r)
      (.and (.bAll d' (.var spec.dVar) (.neg ((spec.sel r).substNum spec.dVar (.var d'))))
        (.mem (.var spec.dVar) Y)))

/-- Pure `Σ^B_0` gate-evaluation formula for `MCVSpec` at gate `iVar`. -/
def mcvNodeForm (spec : MCVSpec) (Y : Nat) : SigmaB0Form :=
  .or (.and spec.isLeaf spec.leaf)
    (.and (.neg spec.isLeaf)
      (bfvGateForm spec.g0 spec.g1 spec.g2
        (mcvTapForm spec Y 0) (mcvTapForm spec Y 1) (mcvTapForm spec Y 2)
        (mcvTapForm spec Y 3) (mcvTapForm spec Y 4) (mcvTapForm spec Y 5)
        (mcvTapForm spec Y 6)))

/-- Pure `Σ^B_0` topological Boolean DAG Circuit Value (`MCV`) specification: string `Y` of length
`spec.nTerm` satisfies `Y[i] ↔ mcvNodeForm spec Y` at every gate `i < spec.nTerm`. -/
def mcvForm (spec : MCVSpec) (Y : Nat) : SigmaB0Form :=
  .bAll spec.iVar spec.nTerm (.iff (.mem (.var spec.iVar) Y) (mcvNodeForm spec Y))

/-- Constructive sequential evaluator computing the first `k` gate values of `spec`. -/
def evalMCVAux (spec : MCVSpec) (ρ : Nat → Nat) (σ : Nat → Word) : Nat → Word
  | 0 => []
  | k + 1 =>
      let prev := evalMCVAux spec ρ σ k
      let ρi := updateEnv ρ spec.iVar k
      let bit : Bool :=
        if satSigmaB0 ρi σ spec.isLeaf then satSigmaB0 ρi σ spec.leaf
        else
          let tapVal (r : Fin 7) : Bool :=
            match (List.range k).find? (fun d =>
              satSigmaB0 (updateEnv ρi spec.dVar d) σ (spec.sel r)) with
            | none => false
            | some d => OracleCircuit.lookup prev d
          bfvGateEval
            (satSigmaB0 ρi σ spec.g0) (satSigmaB0 ρi σ spec.g1) (satSigmaB0 ρi σ spec.g2)
            (tapVal 0) (tapVal 1) (tapVal 2) (tapVal 3) (tapVal 4) (tapVal 5) (tapVal 6)
      prev ++ [bit]

/-- Constructive standard-model witness for `mcvForm spec Y` of exact length `spec.nTerm.eval ρ σ`. -/
def evalMCV (spec : MCVSpec) (ρ : Nat → Nat) (σ : Nat → Word) : Word :=
  evalMCVAux spec ρ σ (spec.nTerm.eval ρ σ)

/-- Exact length of `evalMCVAux spec ρ σ k` is `k`. -/
theorem evalMCVAux_length (spec : MCVSpec) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ k : Nat, (evalMCVAux spec ρ σ k).length = k
  | 0 => rfl
  | k + 1 => by simp [evalMCVAux, evalMCVAux_length spec ρ σ k]

/-- Exact length of `evalMCV spec ρ σ` is `spec.nTerm.eval ρ σ`. -/
theorem evalMCV_length (spec : MCVSpec) (ρ : Nat → Nat) (σ : Nat → Word) :
    (evalMCV spec ρ σ).length = spec.nTerm.eval ρ σ :=
  evalMCVAux_length spec ρ σ _

private theorem evalMCVAux_lookup_lt (spec : MCVSpec) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ {k n : Nat}, k ≤ n → ∀ d < k,
      OracleCircuit.lookup (evalMCVAux spec ρ σ n) d = OracleCircuit.lookup (evalMCVAux spec ρ σ k) d := by
  intro k n hkn
  induction n with
  | zero => intro d hd; omega
  | succ n ih =>
      intro d hd
      by_cases hk : k = n + 1
      · subst hk; rfl
      · dsimp only [evalMCVAux, OracleCircuit.lookup]
        have hlt : d < (evalMCVAux spec ρ σ n).length := by rw [evalMCVAux_length]; omega
        rw [List.getElem?_append_left hlt]
        exact ih (by omega) d hd

/-- Standard-model soundness of `evalMCV`: `evalMCV spec ρ σ` satisfies `mcvForm spec Y` whenever
`spec.hasStrVar Y = false`. -/
theorem sat_mcvForm_evalMCV (spec : MCVSpec) (Y : Nat) (hY : spec.hasStrVar Y = false)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ (updateEnv σ Y (evalMCV spec ρ σ)) (mcvForm spec Y) = true := by
  have hYparts : spec.nTerm.hasStrVar Y = false ∧ spec.isLeaf.hasStrVar Y = false ∧
      spec.leaf.hasStrVar Y = false ∧ spec.g0.hasStrVar Y = false ∧
      spec.g1.hasStrVar Y = false ∧ spec.g2.hasStrVar Y = false ∧
      ∀ r : Fin 7, (spec.sel r).hasStrVar Y = false := by
    dsimp only [MCVSpec.hasStrVar] at hY
    simp only [Bool.or_eq_false_iff, List.any_eq_false] at hY
    refine ⟨hY.1.1.1.1.1.1, hY.1.1.1.1.1.2, hY.1.1.1.1.2, hY.1.1.1.2, hY.1.1.2, hY.1.2, fun r => ?_⟩
    exact Bool.eq_false_iff.mpr (hY.2 r (List.mem_finRange r))
  let N := spec.nTerm.eval ρ σ
  let σ' := updateEnv σ Y (evalMCV spec ρ σ)
  have hN_eq : spec.nTerm.evalLen ρ (fun X => (σ' X).length) = N :=
    numTerm_eval_updateStr_unused Y _ ρ σ spec.nTerm hYparts.1
  dsimp only [mcvForm]
  simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq]
  intro i hi
  change i < spec.nTerm.evalLen ρ (fun X => (σ' X).length) at hi
  rw [hN_eq] at hi
  let ρi := updateEnv ρ spec.iVar i
  have hYi : OracleCircuit.lookup (σ' Y) ((NumTerm.var spec.iVar).eval ρi σ') =
      OracleCircuit.lookup (evalMCVAux spec ρ σ (i + 1)) i := by
    simp only [NumTerm.eval, NumTerm.evalLen, ρi, updateEnv_same]
    dsimp only [σ', evalMCV]; rw [updateEnv_same]
    exact evalMCVAux_lookup_lt spec ρ σ (by omega : i + 1 ≤ N) i (Nat.lt_succ_self i)
  rw [hYi]
  have hbit : OracleCircuit.lookup (evalMCVAux spec ρ σ (i + 1)) i =
      if satSigmaB0 ρi σ spec.isLeaf then satSigmaB0 ρi σ spec.leaf
      else
        let tapVal (r : Fin 7) : Bool :=
          match (List.range i).find? (fun d =>
            satSigmaB0 (updateEnv ρi spec.dVar d) σ (spec.sel r)) with
          | none => false
          | some d => OracleCircuit.lookup (evalMCVAux spec ρ σ i) d
        bfvGateEval
          (satSigmaB0 ρi σ spec.g0) (satSigmaB0 ρi σ spec.g1) (satSigmaB0 ρi σ spec.g2)
          (tapVal 0) (tapVal 1) (tapVal 2) (tapVal 3) (tapVal 4) (tapVal 5) (tapVal 6) := by
    dsimp only [evalMCVAux, OracleCircuit.lookup]
    rw [List.getElem?_append_right (by rw [evalMCVAux_length]),
      evalMCVAux_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rw [hbit]
  dsimp only [mcvNodeForm, satSigmaB0, σ']
  rw [satSigmaB0_updateStr_unused Y _ σ spec.isLeaf ρi hYparts.2.1,
    satSigmaB0_updateStr_unused Y _ σ spec.leaf ρi hYparts.2.2.1]
  cases hleaf : satSigmaB0 ρi σ spec.isLeaf with
  | true => simp
  | false =>
      simp only [Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and]
      rw [satSigmaB0_bfvGateForm,
        satSigmaB0_updateStr_unused Y _ σ spec.g0 ρi hYparts.2.2.2.1,
        satSigmaB0_updateStr_unused Y _ σ spec.g1 ρi hYparts.2.2.2.2.1,
        satSigmaB0_updateStr_unused Y _ σ spec.g2 ρi hYparts.2.2.2.2.2.1]
      have htap : ∀ r : Fin 7, satSigmaB0 ρi σ' (mcvTapForm spec Y r) =
          match (List.range i).find? (fun d =>
            satSigmaB0 (updateEnv ρi spec.dVar d) σ (spec.sel r)) with
          | none => false
          | some d => OracleCircuit.lookup (evalMCVAux spec ρ σ i) d := by
        intro r
        let d' := max (max spec.iVar spec.dVar) (spec.sel r).maxVar + 1
        dsimp only [mcvTapForm]
        change satSigmaB0 ρi σ' (.bEx spec.dVar (.var spec.iVar)
          (.and (spec.sel r)
            (.and (.bAll d' (.var spec.dVar) (.neg ((spec.sel r).substNum spec.dVar (.var d'))))
              (.mem (.var spec.dVar) Y)))) = _
        dsimp only [satSigmaB0]
        have hiv : (NumTerm.var spec.iVar).eval ρi σ' = i := by simp [NumTerm.eval, NumTerm.evalLen, ρi]
        rw [hiv]
        let pFn : Nat → Bool := fun d => satSigmaB0 (updateEnv ρi spec.dVar d) σ (spec.sel r)
        let qFn : Nat → Bool := fun d => OracleCircuit.lookup (evalMCVAux spec ρ σ i) d
        have hcongr : ∀ d ∈ List.range i,
            (satSigmaB0 (updateEnv ρi spec.dVar d) σ' (spec.sel r) &&
              (((List.range ((NumTerm.var spec.dVar).eval (updateEnv ρi spec.dVar d) σ')).all fun k =>
                !satSigmaB0 (updateEnv (updateEnv ρi spec.dVar d) d' k) σ'
                  ((spec.sel r).substNum spec.dVar (.var d'))) &&
              satSigmaB0 (updateEnv ρi spec.dVar d) σ' (.mem (.var spec.dVar) Y))) =
            (pFn d && ((List.range d).all fun k => !pFn k) && qFn d) := by
          intro d hd
          have hd_lt : d < i := List.mem_range.mp hd
          have hsel : ∀ k : Nat, satSigmaB0 (updateEnv ρi spec.dVar k) σ' (spec.sel r) = pFn k := fun k =>
            satSigmaB0_updateStr_unused Y _ σ (spec.sel r) _ (hYparts.2.2.2.2.2.2 r)
          have hsel_sub : ∀ k : Nat,
              satSigmaB0 (updateEnv (updateEnv ρi spec.dVar d) d' k) σ'
                ((spec.sel r).substNum spec.dVar (.var d')) = pFn k := fun k => by
            rw [satSigmaB0_substNum]
            simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
            have hupd : satSigmaB0 (updateEnv (updateEnv (updateEnv ρi spec.dVar d) d' k) spec.dVar k) σ'
                (spec.sel r) = satSigmaB0 (updateEnv ρi spec.dVar k) σ' (spec.sel r) := by
              apply satSigmaB0_congr_env; intro y hy
              by_cases hyd : y = spec.dVar
              · subst hyd; simp [updateEnv]
              · have hyd' : y ≠ d' := by dsimp only [d']; omega
                rw [updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyd', updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyd]
            rw [hupd, hsel k]
          have hmem : satSigmaB0 (updateEnv ρi spec.dVar d) σ' (.mem (.var spec.dVar) Y) = qFn d := by
            dsimp only [satSigmaB0, σ', evalMCV, qFn]
            simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
            exact evalMCVAux_lookup_lt spec ρ σ (by omega : i ≤ N) d hd_lt
          have hdv : (NumTerm.var spec.dVar).eval (updateEnv ρi spec.dVar d) σ' = d := by
            simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
          rw [hsel d, hdv, hmem, Bool.and_assoc]
          congr 2; congr 1; funext k; rw [hsel_sub k]
        have hany_eq : ((List.range i).any fun d =>
            satSigmaB0 (updateEnv ρi spec.dVar d) σ' (spec.sel r) &&
              (((List.range ((NumTerm.var spec.dVar).eval (updateEnv ρi spec.dVar d) σ')).all fun k =>
                !satSigmaB0 (updateEnv (updateEnv ρi spec.dVar d) d' k) σ'
                  ((spec.sel r).substNum spec.dVar (.var d'))) &&
              satSigmaB0 (updateEnv ρi spec.dVar d) σ' (.mem (.var spec.dVar) Y))) =
            ((List.range i).any fun d => pFn d && ((List.range d).all fun k => !pFn k) && qFn d) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true]
          exact ⟨fun ⟨d, hd, htd⟩ => ⟨d, hd, (hcongr d hd).symm.trans htd⟩,
            fun ⟨d, hd, htd⟩ => ⟨d, hd, (hcongr d hd).trans htd⟩⟩
        change ((List.range i).any fun d =>
            satSigmaB0 (updateEnv ρi spec.dVar d) σ' (spec.sel r) &&
              (((List.range ((NumTerm.var spec.dVar).eval (updateEnv ρi spec.dVar d) σ')).all fun k =>
                !satSigmaB0 (updateEnv (updateEnv ρi spec.dVar d) d' k) σ'
                  ((spec.sel r).substNum spec.dVar (.var d'))) &&
              satSigmaB0 (updateEnv ρi spec.dVar d) σ' (.mem (.var spec.dVar) Y))) = _
        rw [hany_eq, satSigmaB0_firstMatch_iff]
      rw [htap 0, htap 1, htap 2, htap 3, htap 4, htap 5, htap 6]; rfl

/-! ### 1.5: High-Level `V⁰` Quantifier Combinators & Power-of-Two Lemmas -/

/-- Splits a conjunction `a ∧ b` on the left of a `V0ExtProof` into both hypotheses `a` and `b`. -/
def v0AndL {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form)
    (π : V0ExtProof (a :: b :: Γ) Δ) : V0ExtProof (.and a b :: Γ) Δ :=
  v0Cut1 a (v0W (.andL₁ a b (.ax a)) (by v0mem) (by v0mem))
    (v0Cut1 b (v0W (.andL₂ a b (.ax b)) (by v0mem) (by v0mem))
      (v0W π (by v0mem) (fun _ h => h)))

/-- Case-splits an unconditionally valid disjunction `a ∨ b` of arithmetic atoms in `V0ExtProof`. -/
def v0ArithOr {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (hvalid : ∀ ρ L, satArithAtom ρ L a = true ∨ satArithAtom ρ L b = true)
    (h1 : V0ExtProof (a :: Γ) Δ) (h2 : V0ExtProof (b :: Γ) Δ) : V0ExtProof Γ Δ :=
  have hdisj : V0ExtProof [] [.or a b] :=
    v0W (.orR₁ a b (v0SwapR _ _ (.orR₂ a b (v0SwapR _ _
      (V0ExtProof.basicArith (Γ := []) (Δ := [a, b])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hrest
          · exact ha
          · rcases List.mem_singleton.mp hrest with rfl; exact hb)
        fun ρ L _ => by
          rcases hvalid ρ L with h | h
          · exact ⟨a, List.mem_cons_self, h⟩
          · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)))))
      (fun _ h => h) (by v0mem)
  v0Cut1 (.or a b) (v0W hdisj (fun _ h => (List.not_mem_nil h).elim) (by v0mem)) (.orL a b h1 h2)

/-- Propositional semantics of an arithmetic atom (`=`, `≤`, `<`). -/
def satArithAtomP (ρ L : Nat → Nat) : SigmaB0Form → Prop
  | .eq t₁ t₂ => t₁.evalLen ρ L = t₂.evalLen ρ L
  | .le t₁ t₂ => t₁.evalLen ρ L ≤ t₂.evalLen ρ L
  | .lt t₁ t₂ => t₁.evalLen ρ L < t₂.evalLen ρ L
  | _ => False

private theorem satArithAtom_iff_P (ρ L : Nat → Nat) (φ : SigmaB0Form) :
    satArithAtom ρ L φ = true ↔ satArithAtomP ρ L φ := by
  cases φ <;> simp [satArithAtom, satArithAtomP]

/-- Single-premise arithmetic deduction rule in `V0ExtProof`. -/
def v0Arith1 {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b)
    (hma : a ∈ Γ := by simp) (hmb : b ∈ Δ := by simp) : V0ExtProof Γ Δ :=
  v0W (V0ExtProof.basicArith (Γ := [a]) (Δ := [b])
    (fun _ hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption)
    fun ρ L hall => ⟨b, List.mem_cons_self,
      (satArithAtom_iff_P ρ L b).mpr (h ρ L ((satArithAtom_iff_P ρ L a).mp (hall a List.mem_cons_self)))⟩)
    (fun _ hx => by rw [List.mem_singleton.mp hx]; exact hma)
    (fun _ hx => by rw [List.mem_singleton.mp hx]; exact hmb)

/-- Two-premise arithmetic deduction rule in `V0ExtProof`. -/
def v0Arith2 {Γ Δ : List SigmaB0Form} (a b c : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true) (hc : c.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → satArithAtomP ρ L c)
    (hma : a ∈ Γ := by simp) (hmb : b ∈ Γ := by simp) (hmc : c ∈ Δ := by simp) :
    V0ExtProof Γ Δ :=
  v0W (V0ExtProof.basicArith (Γ := [a, b]) (Δ := [c])
    (fun _ hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl) | rfl <;> assumption)
    fun ρ L hall => ⟨c, List.mem_cons_self, (satArithAtom_iff_P ρ L c).mpr
      (h ρ L ((satArithAtom_iff_P ρ L a).mp (hall a List.mem_cons_self))
        ((satArithAtom_iff_P ρ L b).mp (hall b (List.mem_cons_of_mem _ List.mem_cons_self))))⟩)
    (fun _ hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption)
    (fun _ hx => by rw [List.mem_singleton.mp hx]; exact hmc)

/-- Three-premise arithmetic deduction rule in `V0ExtProof`. -/
def v0Arith3 {Γ Δ : List SigmaB0Form} (a b c d : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (hc : c.isArithAtom = true) (hd : d.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b →
      satArithAtomP ρ L c → satArithAtomP ρ L d)
    (hma : a ∈ Γ := by simp) (hmb : b ∈ Γ := by simp)
    (hmc : c ∈ Γ := by simp) (hmd : d ∈ Δ := by simp) : V0ExtProof Γ Δ :=
  v0W (V0ExtProof.basicArith (Γ := [a, b, c]) (Δ := [d])
    (fun _ hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl) | rfl <;> assumption)
    fun ρ L hall => ⟨d, List.mem_cons_self, (satArithAtom_iff_P ρ L d).mpr
      (h ρ L ((satArithAtom_iff_P ρ L a).mp (hall a List.mem_cons_self))
        ((satArithAtom_iff_P ρ L b).mp (hall b (List.mem_cons_of_mem _ List.mem_cons_self)))
        ((satArithAtom_iff_P ρ L c).mp
          (hall c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))⟩)
    (fun _ hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    (fun _ hx => by rw [List.mem_singleton.mp hx]; exact hmd)

/-- Two-premise arithmetic contradiction rule in `V0ExtProof`. -/
def v0ArithBot2 {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → False)
    (hma : a ∈ Γ := by simp) (hmb : b ∈ Γ := by simp) : V0ExtProof Γ Δ :=
  v0W (V0ExtProof.basicArith (Γ := [a, b]) (Δ := [])
    (fun _ hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption)
    fun ρ L hall => (h ρ L ((satArithAtom_iff_P ρ L a).mp (hall a List.mem_cons_self))
      ((satArithAtom_iff_P ρ L b).mp (hall b (List.mem_cons_of_mem _ List.mem_cons_self)))).elim)
    (fun _ hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption)
    (fun _ hx => (List.not_mem_nil hx).elim)

/-- Three-premise arithmetic contradiction rule in `V0ExtProof`. -/
def v0ArithBot3 {Γ Δ : List SigmaB0Form} (a b c : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true) (hc : c.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b →
      satArithAtomP ρ L c → False)
    (hma : a ∈ Γ := by simp) (hmb : b ∈ Γ := by simp) (hmc : c ∈ Γ := by simp) :
    V0ExtProof Γ Δ :=
  v0W (V0ExtProof.basicArith (Γ := [a, b, c]) (Δ := [])
    (fun _ hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
    fun ρ L hall => (h ρ L ((satArithAtom_iff_P ρ L a).mp (hall a List.mem_cons_self))
      ((satArithAtom_iff_P ρ L b).mp (hall b (List.mem_cons_of_mem _ List.mem_cons_self)))
      ((satArithAtom_iff_P ρ L c).mp
        (hall c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).elim)
    (fun _ hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    (fun _ hx => (List.not_mem_nil hx).elim)

/-- Eliminates a bounded existential `.bEx x b φ` on the LHS with automatic fresh variable `z`
and shape-cleaned body `mkBody z`. -/
def v0BExElim {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (mkBody : Nat → SigmaB0Form)
    (hshape : ∀ z, max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var x (.var z)) NumTerm.var φ (mkBody z))
    (hbody : ∀ z, max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z →
      V0ExtProof (.lt (.var z) b :: mkBody z :: Γ) Δ) :
    V0ExtProof (.bEx x b φ :: Γ) Δ := by
  let z := max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) + 1
  have hz : max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z := Nat.lt_succ_self _
  refine .bExL x z b φ
    ⟨by omega, by omega,
     fun γ hγ => Nat.lt_of_le_of_lt (mem_maxVar_le_listMaxVar hγ) (by omega),
     fun δ hδ => Nat.lt_of_le_of_lt (mem_maxVar_le_listMaxVar hδ) (by omega)⟩ ?_
  have hsub := (v0SubstShape x (.var z) φ (mkBody z) (hshape z hz)).1
  exact v0Cut1 (mkBody z) (v0W hsub (by v0mem) (by v0mem)) (v0W (hbody z hz) (by v0mem) (fun _ h => h))

/-- Introduces a bounded universal `.bAll x b φ` on the RHS with automatic fresh variable `z`
and shape-cleaned body `mkBody z`. -/
def v0BAllIntro {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (mkBody : Nat → SigmaB0Form)
    (hshape : ∀ z, max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var x (.var z)) NumTerm.var φ (mkBody z))
    (hbody : ∀ z, max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z →
      V0ExtProof (.lt (.var z) b :: Γ) (mkBody z :: Δ)) :
    V0ExtProof Γ (.bAll x b φ :: Δ) := by
  let z := max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) + 1
  have hz : max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z := Nat.lt_succ_self _
  refine .bAllR x z b φ
    ⟨by omega, by omega,
     fun γ hγ => Nat.lt_of_le_of_lt (mem_maxVar_le_listMaxVar hγ) (by omega),
     fun δ hδ => Nat.lt_of_le_of_lt (mem_maxVar_le_listMaxVar hδ) (by omega)⟩ ?_
  have hsub := (v0SubstShape x (.var z) φ (mkBody z) (hshape z hz)).2
  exact .cut (mkBody z) (v0W (hbody z hz) (by v0mem) (by v0mem)) (v0W hsub (by v0mem) (by v0mem))

/-- Introduces `.bEx x b φ` on the RHS from a witness term `s` via `SameArithShapeEnv`. -/
def v0BExWit {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ φs : SigmaB0Form)
    (hshape : SameArithShapeEnv [] (updateEnv NumTerm.var x s) NumTerm.var φ φs)
    (hlt : V0ExtProof Γ (.lt s b :: Δ))
    (hwit : V0ExtProof Γ (φs :: Δ)) :
    V0ExtProof Γ (.bEx x b φ :: Δ) :=
  have hsub := (v0SubstShape x s φ φs hshape).2
  .cut (.lt s b) (v0W hlt (fun _ h => h) (by v0mem))
    (v0W (.bExR x b s φ (.cut φs (v0W hwit (fun _ h => h) (by v0mem)) (v0W hsub (by v0mem) (by v0mem))))
      (by v0mem) (by v0mem))

/-- Instantiates `.bAll x b φ` on the LHS at witness term `s` via `SameArithShapeEnv`. -/
def v0BAllUse {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ φs : SigmaB0Form)
    (hshape : SameArithShapeEnv [] (updateEnv NumTerm.var x s) NumTerm.var φ φs)
    (hlt : V0ExtProof Γ (.lt s b :: Δ))
    (hcont : V0ExtProof (φs :: Γ) Δ) :
    V0ExtProof (.bAll x b φ :: Γ) Δ :=
  have hsub := (v0SubstShape x s φ φs hshape).1
  .cut (.lt s b) (v0W hlt (by v0mem) (by v0mem))
    (.bAllL x b s φ (v0Cut1 φs (v0W hsub (by v0mem) (by v0mem)) (v0W hcont (by v0mem) (fun _ h => h))))

/-- Structural shape invariance of `pow2PropForm` under conditional arithmetic equality `q₁ = q₂`. -/
theorem sameArithShapeEnv_pow2 (C : List SigmaB0Form) (s₁ s₂ : Nat → NumTerm) (q₁ q₂ : NumTerm)
    (hq : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L q₁ = evalSub s₂ ρ L q₂) :
    SameArithShapeEnv C s₁ s₂ (pow2PropForm q₁) (pow2PropForm q₂) := by
  dsimp only [pow2PropForm]
  refine ⟨fun ρ L hC => by
      change (0 < evalSub s₁ ρ L q₁) ↔ (0 < evalSub s₂ ρ L q₂); rw [hq ρ L hC],
    ⟨fun ρ L hC => by
      change evalSub s₁ ρ L q₁ + 1 = evalSub s₂ ρ L q₂ + 1; rw [hq ρ L hC], fun sd => ?_⟩⟩
  let d1 := q₁.maxVar + 1; let c1 := d1 + 1; let h1 := c1 + 1
  let d2 := q₂.maxVar + 1; let c2 := d2 + 1; let h2 := c2 + 1
  have hq_d : ∀ ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ d1 sd) ρ L q₁ = evalSub (updateEnv s₂ d2 sd) ρ L q₂ := fun ρ L hC => by
    rw [evalSub_congr_env _ s₁ ρ L q₁ (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [d1]; omega)]),
        evalSub_congr_env _ s₂ ρ L q₂ (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [d2]; omega)])]
    exact hq ρ L hC
  refine ⟨⟨fun ρ L hC => by
      change evalSub (updateEnv s₁ d1 sd) ρ L q₁ + 1 = evalSub (updateEnv s₂ d2 sd) ρ L q₂ + 1
      rw [hq_d ρ L hC], fun sc => ?_⟩,
    ⟨fun ρ L hC => by simp [evalSub, NumTerm.evalLen, updateEnv],
     ⟨fun ρ L hC => by
        change evalSub (updateEnv s₁ d1 sd) ρ L q₁ + 1 = evalSub (updateEnv s₂ d2 sd) ρ L q₂ + 1
        rw [hq_d ρ L hC], fun sh => ?_⟩⟩⟩
  · intro ρ L hC
    have hq_dc : evalSub (updateEnv (updateEnv s₁ d1 sd) c1 sc) ρ L q₁ =
        evalSub (updateEnv (updateEnv s₂ d2 sd) c2 sc) ρ L q₂ := by
      rw [evalSub_congr_env _ s₁ ρ L q₁ (fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [c1, d1]; omega),
                updateEnv_ne _ _ (by dsimp only [d1]; omega)]),
          evalSub_congr_env _ s₂ ρ L q₂ (fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [c2, d2]; omega),
                updateEnv_ne _ _ (by dsimp only [d2]; omega)])]
      exact hq ρ L hC
    have hd1 : evalSub (updateEnv (updateEnv s₁ d1 sd) c1 sc) ρ L (.var d1) = sd.evalLen ρ L := by
      dsimp only [evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (by dsimp only [c1]; omega : d1 ≠ c1), updateEnv_same]
    have hd2 : evalSub (updateEnv (updateEnv s₂ d2 sd) c2 sc) ρ L (.var d2) = sd.evalLen ρ L := by
      dsimp only [evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (by dsimp only [c2]; omega : d2 ≠ c2), updateEnv_same]
    have hc1 : evalSub (updateEnv (updateEnv s₁ d1 sd) c1 sc) ρ L (.var c1) = sc.evalLen ρ L := by
      simp [evalSub, NumTerm.evalLen, updateEnv]
    have hc2 : evalSub (updateEnv (updateEnv s₂ d2 sd) c2 sc) ρ L (.var c2) = sc.evalLen ρ L := by
      simp [evalSub, NumTerm.evalLen, updateEnv]
    change (evalSub _ ρ L (.var d1) * evalSub _ ρ L (.var c1) = evalSub _ ρ L q₁) ↔
      (evalSub _ ρ L (.var d2) * evalSub _ ρ L (.var c2) = evalSub _ ρ L q₂)
    rw [hd1, hd2, hc1, hc2, hq_dc]
  · intro ρ L hC
    have hd1 : evalSub (updateEnv (updateEnv s₁ d1 sd) h1 sh) ρ L (.var d1) = sd.evalLen ρ L := by
      dsimp only [evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (by dsimp only [h1, c1]; omega : d1 ≠ h1), updateEnv_same]
    have hd2 : evalSub (updateEnv (updateEnv s₂ d2 sd) h2 sh) ρ L (.var d2) = sd.evalLen ρ L := by
      dsimp only [evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (by dsimp only [h2, c2]; omega : d2 ≠ h2), updateEnv_same]
    have hh1 : evalSub (updateEnv (updateEnv s₁ d1 sd) h1 sh) ρ L (.var h1) = sh.evalLen ρ L := by
      simp [evalSub, NumTerm.evalLen, updateEnv]
    have hh2 : evalSub (updateEnv (updateEnv s₂ d2 sd) h2 sh) ρ L (.var h2) = sh.evalLen ρ L := by
      simp [evalSub, NumTerm.evalLen, updateEnv]
    change (evalSub _ ρ L (.var h1) + evalSub _ ρ L (.var h1) = evalSub _ ρ L (.var d1)) ↔
      (evalSub _ ρ L (.var h2) + evalSub _ ρ L (.var h2) = evalSub _ ρ L (.var d2))
    rw [hd1, hd2, hh1, hh2]

private def v0Pow2DivUse {Γ Δ : List SigmaB0Form} (qTerm dTerm cTerm : NumTerm)
    (hdlt : V0ExtProof Γ (.lt dTerm (.add qTerm .one) :: Δ))
    (hclt : V0ExtProof Γ (.lt cTerm (.add qTerm .one) :: Δ))
    (hmul : V0ExtProof Γ (.eq (.mul dTerm cTerm) qTerm :: Δ))
    (h1 : V0ExtProof (.eq dTerm .one :: Γ) Δ)
    (h2 : ∀ u : Nat, max qTerm.maxVar (max dTerm.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < u →
      V0ExtProof (.lt (.var u) (.add qTerm .one) :: .eq (.add (.var u) (.var u)) dTerm :: Γ) Δ) :
    V0ExtProof (pow2PropForm qTerm :: Γ) Δ := by
  let d1 := qTerm.maxVar + 1; let c1 := d1 + 1; let u1 := c1 + 1
  let b1 := max u1 (max qTerm.maxVar (max dTerm.maxVar (max (listMaxVar Γ) (listMaxVar Δ))))
  let c2 := b1 + 1; let u2 := c2 + 1
  dsimp only [pow2PropForm]
  refine v0AndL _ _ (v0SwapL _ _ ?_)
  refine v0BAllUse d1 (.add qTerm .one) dTerm _
    (.imp (.bEx c2 (.add qTerm .one) (.eq (.mul dTerm (.var c2)) qTerm))
      (.or (.eq dTerm .one) (.bEx u2 (.add qTerm .one) (.eq (.add (.var u2) (.var u2)) dTerm))))
    ⟨⟨fun ρ L _ => by
        simp only [evalSub_add_eq, evalSub_one_eq]; congr 1
        exact evalSub_congr_env _ _ ρ L qTerm fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [d1]; omega)],
      fun sc ρ L _ => by
        have hq : evalSub (updateEnv (updateEnv NumTerm.var d1 dTerm) c1 sc) ρ L qTerm =
            evalSub (updateEnv NumTerm.var c2 sc) ρ L qTerm :=
          Eq.trans
            (evalSub_congr_env _ NumTerm.var ρ L qTerm fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [c1, d1]; omega),
                  updateEnv_ne _ _ (by dsimp only [d1]; omega)])
            (evalSub_congr_env _ NumTerm.var ρ L qTerm fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [c2, b1]; omega)]).symm
        have hd : evalSub (updateEnv (updateEnv NumTerm.var d1 dTerm) c1 sc) ρ L (.var d1) =
            evalSub (updateEnv NumTerm.var c2 sc) ρ L dTerm := by
          rw [evalSub_var_eq, updateEnv_ne _ _ (by dsimp only [c1]; omega : d1 ≠ c1), updateEnv_same]
          exact (evalSub_congr_env _ NumTerm.var ρ L dTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [c2, b1]; omega)]).symm
        change evalSub (updateEnv (updateEnv NumTerm.var d1 dTerm) c1 sc) ρ L (.var d1) *
            evalSub (updateEnv (updateEnv NumTerm.var d1 dTerm) c1 sc) ρ L (.var c1) =
          evalSub (updateEnv (updateEnv NumTerm.var d1 dTerm) c1 sc) ρ L qTerm ↔ _
        rw [hd, hq]; simp⟩,
     ⟨fun _ _ _ => by dsimp only [d1]; simp,
      ⟨fun ρ L _ => by
        simp only [evalSub_add_eq, evalSub_one_eq]; congr 1
        exact evalSub_congr_env _ _ ρ L qTerm fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [d1]; omega)],
      fun su ρ L _ => by
        have hd : evalSub (updateEnv (updateEnv NumTerm.var d1 dTerm) u1 su) ρ L (.var d1) =
            evalSub (updateEnv NumTerm.var u2 su) ρ L dTerm := by
          rw [evalSub_var_eq, updateEnv_ne _ _ (by dsimp only [u1, c1]; omega : d1 ≠ u1), updateEnv_same]
          exact (evalSub_congr_env _ NumTerm.var ρ L dTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [u2, c2, b1]; omega)]).symm
        change evalSub (updateEnv (updateEnv NumTerm.var d1 dTerm) u1 su) ρ L (.var u1) +
            evalSub (updateEnv (updateEnv NumTerm.var d1 dTerm) u1 su) ρ L (.var u1) =
          evalSub (updateEnv (updateEnv NumTerm.var d1 dTerm) u1 su) ρ L (.var d1) ↔ _
        rw [hd]; simp⟩⟩⟩
    (v0W hdlt (by v0mem) (fun _ h => h)) ?_
  have hdiv : V0ExtProof (.lt .zero qTerm :: Γ)
      (.bEx c2 (.add qTerm .one) (.eq (.mul dTerm (.var c2)) qTerm) :: Δ) :=
    v0BExWit c2 (.add qTerm .one) cTerm (.eq (.mul dTerm (.var c2)) qTerm) (.eq (.mul dTerm cTerm) qTerm)
      (fun ρ L _ => by
        have hd := evalSub_congr_env (updateEnv NumTerm.var c2 cTerm) NumTerm.var ρ L dTerm
          fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [c2, b1]; omega)]
        have hq := evalSub_congr_env (updateEnv NumTerm.var c2 cTerm) NumTerm.var ρ L qTerm
          fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [c2, b1]; omega)]
        simp only [evalSub_mul_eq, evalSub_var_eq, updateEnv_same, hd, hq, evalSub_var_id])
      (v0W hclt (by v0mem) (fun _ h => h)) (v0W hmul (by v0mem) (fun _ h => h))
  dsimp only [SigmaB0Form.imp]
  refine .orL _ _ (.negL _ (v0W hdiv (by v0mem) (fun _ h => h)))
    (.orL _ _ (v0W h1 (by v0mem) (fun _ h => h)) ?_)
  refine v0BExElim u2 (.add qTerm .one) (.eq (.add (.var u2) (.var u2)) dTerm)
    (fun u => .eq (.add (.var u) (.var u)) dTerm)
    (fun u _ ρ L _ => by
      have hd := evalSub_congr_env (updateEnv NumTerm.var u2 (.var u)) NumTerm.var ρ L dTerm
        fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [u2, c2, b1]; omega)]
      simp only [evalSub_add_eq, evalSub_var_eq, updateEnv_same, hd])
    (fun u hu => v0W (h2 u (by
      simp only [Nat.max_lt, SigmaB0Form.maxVar, NumTerm.maxVar] at hu
      exact Nat.max_lt.mpr ⟨by omega, Nat.max_lt.mpr ⟨by omega, Nat.max_lt.mpr ⟨by omega, by omega⟩⟩⟩))
      (by v0mem) (fun _ h => h))

private def v0Pow2Intro {Γ Δ : List SigmaB0Form} (qTerm : NumTerm)
    (hpos : V0ExtProof Γ (.lt .zero qTerm :: Δ))
    (hdiv : ∀ d c : Nat,
      max (qTerm.maxVar + 3) (max (listMaxVar Γ) (listMaxVar Δ)) < d → d < c →
      V0ExtProof (.lt (.var d) (.add qTerm .one) :: .lt (.var c) (.add qTerm .one) ::
        .eq (.mul (.var d) (.var c)) qTerm :: Γ)
        (.or (.eq (.var d) .one) (.bEx (qTerm.maxVar + 3) (.add qTerm .one)
          (.eq (.add (.var (qTerm.maxVar + 3)) (.var (qTerm.maxVar + 3))) (.var d))) :: Δ)) :
    V0ExtProof Γ (pow2PropForm qTerm :: Δ) := by
  let d1 := qTerm.maxVar + 1; let c1 := d1 + 1; let u1 := c1 + 1
  dsimp only [pow2PropForm]
  refine .andR _ _ hpos ?_
  refine v0BAllIntro d1 (.add qTerm .one) _
    (fun d => .imp (.bEx c1 (.add qTerm .one) (.eq (.mul (.var d) (.var c1)) qTerm))
      (.or (.eq (.var d) .one) (.bEx u1 (.add qTerm .one) (.eq (.add (.var u1) (.var u1)) (.var d)))))
    (fun d hd => by
      simp only [Nat.max_lt, SigmaB0Form.maxVar, SigmaB0Form.imp, NumTerm.maxVar] at hd
      have hdneC : d ≠ c1 := by dsimp only [c1, d1]; omega
      have hdneU : d ≠ u1 := by dsimp only [u1, c1, d1]; omega
      exact ⟨⟨fun ρ L _ => by
          simp only [evalSub_add_eq, evalSub_one_eq]; congr 1
          exact evalSub_congr_env _ _ ρ L qTerm fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [d1]; omega)],
        fun sc ρ L _ => by
          have hq : evalSub (updateEnv (updateEnv NumTerm.var d1 (.var d)) c1 sc) ρ L qTerm =
              evalSub (updateEnv NumTerm.var c1 sc) ρ L qTerm :=
            evalSub_congr_env _ _ ρ L qTerm fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [c1, d1]; omega),
                  updateEnv_ne _ _ (by dsimp only [d1]; omega),
                  updateEnv_ne _ _ (by dsimp only [c1, d1]; omega)]
          change evalSub (updateEnv (updateEnv NumTerm.var d1 (.var d)) c1 sc) ρ L (.var d1) *
              evalSub (updateEnv (updateEnv NumTerm.var d1 (.var d)) c1 sc) ρ L (.var c1) =
            evalSub (updateEnv (updateEnv NumTerm.var d1 (.var d)) c1 sc) ρ L qTerm ↔ _
          rw [hq]
          simp only [evalSub_mul_eq, evalSub_var_eq, updateEnv_ne _ _ (by dsimp only [c1]; omega : d1 ≠ c1),
            updateEnv_same, updateEnv_ne _ _ hdneC]⟩,
       ⟨fun _ _ _ => by dsimp only [d1]; simp,
        ⟨fun ρ L _ => by
          simp only [evalSub_add_eq, evalSub_one_eq]; congr 1
          exact evalSub_congr_env _ _ ρ L qTerm fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [d1]; omega)],
        fun su ρ L _ => by
          change evalSub (updateEnv (updateEnv NumTerm.var d1 (.var d)) u1 su) ρ L (.var u1) +
              evalSub (updateEnv (updateEnv NumTerm.var d1 (.var d)) u1 su) ρ L (.var u1) =
            evalSub (updateEnv (updateEnv NumTerm.var d1 (.var d)) u1 su) ρ L (.var d1) ↔ _
          simp only [evalSub_add_eq, evalSub_var_eq, updateEnv_ne _ _ (by dsimp only [u1, c1]; omega : d1 ≠ u1),
            updateEnv_same, updateEnv_ne _ _ hdneU]⟩⟩⟩)
    (fun d hd => by
      simp only [Nat.max_lt, SigmaB0Form.maxVar, SigmaB0Form.imp, NumTerm.maxVar] at hd
      have hdneC : d ≠ c1 := by dsimp only [c1, d1]; omega
      refine v0ImpR _ _ ?_
      refine v0BExElim c1 (.add qTerm .one) (.eq (.mul (.var d) (.var c1)) qTerm)
        (fun c => .eq (.mul (.var d) (.var c)) qTerm)
        (fun c _ ρ L _ => by
          have hq := evalSub_congr_env (updateEnv NumTerm.var c1 (.var c)) NumTerm.var ρ L qTerm
            fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [c1, d1]; omega)]
          simp only [evalSub_mul_eq, evalSub_var_eq, updateEnv_ne _ _ hdneC, updateEnv_same, hq])
        (fun c hc => by
          simp only [Nat.max_lt, SigmaB0Form.maxVar, NumTerm.maxVar] at hc
          have hd_gt : max (qTerm.maxVar + 3) (max (listMaxVar Γ) (listMaxVar Δ)) < d :=
            Nat.max_lt.mpr ⟨by omega, Nat.max_lt.mpr ⟨by omega, by omega⟩⟩
          have hdc : d < c := by omega
          exact v0W (hdiv d c hd_gt hdc) (by v0mem) (fun _ h => h)))

/-- `V⁰` proves every natural number `x` is either `2 * h` or `2 * h + 1` for some `h ≤ x`. -/
def v0_div2_exists (xTerm : NumTerm) :
    let h := xTerm.maxVar + 1
    V0ExtProof [] [.bEx h (.add xTerm .one)
      (.or (.eq (.add (.var h) (.var h)) xTerm)
           (.eq (.add (.add (.var h) (.var h)) .one) xTerm))] := by
  let P : TermPredForm :=
    { boundVar := xTerm.maxVar + 1
      pred := fun t =>
        let h := max xTerm.maxVar t.maxVar + 1
        .bEx h (.add t .one)
          (.or (.eq (.add (.var h) (.var h)) t)
               (.eq (.add (.add (.var h) (.var h)) .one) t))
      pred_maxVar := fun t => by dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
      pred_shape := fun C s₁ s₂ t₁ t₂ _ ht => by
        refine ⟨fun ρ L hC => by simp only [evalSub_add_eq, evalSub_one_eq, ht ρ L hC], fun s => ?_⟩
        have ht1 : ∀ ρ L, evalSub (updateEnv s₁ (max xTerm.maxVar t₁.maxVar + 1) s) ρ L t₁ =
            evalSub s₁ ρ L t₁ := fun ρ L =>
          evalSub_congr_env _ _ ρ L t₁ fun y hy => by rw [updateEnv_ne _ _ (by omega)]
        have ht2 : ∀ ρ L, evalSub (updateEnv s₂ (max xTerm.maxVar t₂.maxVar + 1) s) ρ L t₂ =
            evalSub s₂ ρ L t₂ := fun ρ L =>
          evalSub_congr_env _ _ ρ L t₂ fun y hy => by rw [updateEnv_ne _ _ (by omega)]
        exact ⟨fun ρ L hC => by
            simp only [evalSub_add_eq, evalSub_var_eq, updateEnv_same, ht1, ht2, ht ρ L hC],
          fun ρ L hC => by
            simp only [evalSub_add_eq, evalSub_one_eq, evalSub_var_eq, updateEnv_same, ht1, ht2, ht ρ L hC]⟩ }
  have hind : V0ExtProof [] [P.pred xTerm] :=
    v0IndPred P [] [] xTerm
      (v0BExWit (max xTerm.maxVar NumTerm.zero.maxVar + 1) (.add .zero .one) .zero _
        (.or (.eq (.add .zero .zero) .zero) (.eq (.add (.add .zero .zero) .one) .zero))
        ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩
        (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
        (.orR₁ _ _ (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])))
      (fun z _ => by
        let hz1 := max xTerm.maxVar (NumTerm.var z).maxVar + 1
        let hz2 := max xTerm.maxVar (NumTerm.add (.var z) .one).maxVar + 1
        have hne1 : z ≠ hz1 := by dsimp only [hz1, NumTerm.maxVar]; omega
        have hne2 : z ≠ hz2 := by dsimp only [hz2, NumTerm.maxVar]; omega
        refine v0BExElim hz1 (.add (.var z) .one) _
          (fun k => .or (.eq (.add (.var k) (.var k)) (.var z))
                       (.eq (.add (.add (.var k) (.var k)) .one) (.var z)))
          (fun k _ =>
            ⟨fun _ _ _ => by dsimp only [hz1] at hne1 ⊢; simp [updateEnv_ne _ _ hne1],
             fun _ _ _ => by dsimp only [hz1] at hne1 ⊢; simp [updateEnv_ne _ _ hne1]⟩)
          (fun k _ => v0SwapL _ _ (.orL _ _
            (v0BExWit hz2 (.add (.add (.var z) .one) .one) (.var k) _
              (.or (.eq (.add (.var k) (.var k)) (.add (.var z) .one))
                   (.eq (.add (.add (.var k) (.var k)) .one) (.add (.var z) .one)))
              ⟨fun _ _ _ => by dsimp only [hz2] at hne2 ⊢; simp [updateEnv_ne _ _ hne2],
               fun _ _ _ => by dsimp only [hz2] at hne2 ⊢; simp [updateEnv_ne _ _ hne2]⟩
              (v0Arith1 (.lt (.var k) (.add (.var z) .one)) (.lt (.var k) (.add (.add (.var z) .one) .one))
                rfl rfl fun ρ L h1 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
              (.orR₂ _ _ (v0Arith1 (.eq (.add (.var k) (.var k)) (.var z))
                (.eq (.add (.add (.var k) (.var k)) .one) (.add (.var z) .one)) rfl rfl fun ρ L h1 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)))
            (v0BExWit hz2 (.add (.add (.var z) .one) .one) (.add (.var k) .one) _
              (.or (.eq (.add (.add (.var k) .one) (.add (.var k) .one)) (.add (.var z) .one))
                   (.eq (.add (.add (.add (.var k) .one) (.add (.var k) .one)) .one) (.add (.var z) .one)))
              ⟨fun _ _ _ => by dsimp only [hz2] at hne2 ⊢; simp [updateEnv_ne _ _ hne2],
               fun _ _ _ => by dsimp only [hz2] at hne2 ⊢; simp [updateEnv_ne _ _ hne2]⟩
              (v0Arith1 (.lt (.var k) (.add (.var z) .one))
                (.lt (.add (.var k) .one) (.add (.add (.var z) .one) .one)) rfl rfl fun ρ L h1 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
              (.orR₁ _ _ (v0Arith1 (.eq (.add (.add (.var k) (.var k)) .one) (.var z))
                (.eq (.add (.add (.var k) .one) (.add (.var k) .one)) (.add (.var z) .one)) rfl rfl fun ρ L h1 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega))))))
  have hmax : max xTerm.maxVar xTerm.maxVar + 1 = xTerm.maxVar + 1 := by omega
  simpa only [P, hmax] using hind

/-- `V⁰` proves `pow2PropForm` is closed under halving: `pow2(2 * h) ⇒ pow2(h)`. -/
def v0_pow2_half (hTerm : NumTerm) :
    V0ExtProof [pow2PropForm (.add hTerm hTerm)] [pow2PropForm hTerm] := by
  let q2 := NumTerm.add hTerm hTerm
  refine v0Pow2Intro hTerm
    (v0AndL _ _ (v0Arith1 (.lt .zero (.add hTerm hTerm)) (.lt .zero hTerm) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega))
    (fun d c hd _ => by
      have hdne : d ≠ hTerm.maxVar + 3 := by simp only [Nat.max_lt] at hd; omega
      refine v0W (Γ := pow2PropForm q2 :: [.lt (.var d) (.add hTerm .one), .lt (.var c) (.add hTerm .one),
        .eq (.mul (.var d) (.var c)) hTerm])
        (Δ := [.or (.eq (.var d) .one) (.bEx (hTerm.maxVar + 3) (.add hTerm .one)
          (.eq (.add (.var (hTerm.maxVar + 3)) (.var (hTerm.maxVar + 3))) (.var d)))])
        ?_ (by v0mem) (fun _ h => h)
      exact v0Pow2DivUse q2 (.var d) (.add (.var c) (.var c))
        (v0Arith1 (.lt (.var d) (.add hTerm .one)) (.lt (.var d) (.add q2 .one)) rfl rfl fun ρ L h1 => by
          dsimp only [satArithAtomP, NumTerm.evalLen, q2] at h1 ⊢; omega)
        (v0Arith1 (.lt (.var c) (.add hTerm .one)) (.lt (.add (.var c) (.var c)) (.add q2 .one))
          rfl rfl fun ρ L h1 => by
            dsimp only [satArithAtomP, NumTerm.evalLen, q2] at h1 ⊢; omega)
        (v0Arith1 (.eq (.mul (.var d) (.var c)) hTerm) (.eq (.mul (.var d) (.add (.var c) (.var c))) q2)
          rfl rfl fun ρ L h1 => by
            dsimp only [satArithAtomP, NumTerm.evalLen, q2] at h1 ⊢
            rw [Nat.mul_add]; omega)
        (.orR₁ _ _ (v0W (.ax (.eq (.var d) .one)) (by v0mem) (by v0mem)))
        (fun u _ => .orR₂ _ _ (v0BExWit (hTerm.maxVar + 3) (.add hTerm .one) (.var u) _
          (.eq (.add (.var u) (.var u)) (.var d))
          (fun _ _ _ => by simp [updateEnv_ne _ _ hdne])
          (v0Arith2 (.eq (.add (.var u) (.var u)) (.var d)) (.lt (.var d) (.add hTerm .one))
            (.lt (.var u) (.add hTerm .one)) rfl rfl rfl fun ρ L h1 h2 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (v0W (.ax (.eq (.add (.var u) (.var u)) (.var d))) (by v0mem) (by v0mem)))))

/-- `V⁰` proves `pow2PropForm` is closed under doubling: `pow2(q) ⇒ pow2(q + q)`. -/
def v0_pow2_double (qTerm : NumTerm) :
    V0ExtProof [pow2PropForm qTerm] [pow2PropForm (.add qTerm qTerm)] := by
  let q2 := NumTerm.add qTerm qTerm
  refine v0Pow2Intro q2
    (v0AndL _ _ (v0Arith1 (.lt .zero qTerm) (.lt .zero q2) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, NumTerm.evalLen, q2] at h1 ⊢; omega))
    (fun d c hd _ => by
      have hdne : d ≠ q2.maxVar + 3 := by simp only [Nat.max_lt] at hd; omega
      have hneD : d ≠ (NumTerm.var d).maxVar + 1 := by simp [NumTerm.maxVar]
      have hneC : c ≠ (NumTerm.var c).maxVar + 1 := by simp [NumTerm.maxVar]
      refine v0Cut1 _ (v0W (v0_div2_exists (.var d)) (by v0mem) (by v0mem)) ?_
      refine v0BExElim ((NumTerm.var d).maxVar + 1) (.add (.var d) .one) _
        (fun k => .or (.eq (.add (.var k) (.var k)) (.var d))
                      (.eq (.add (.add (.var k) (.var k)) .one) (.var d)))
        (fun k _ => ⟨fun _ _ _ => by simp [updateEnv_ne _ _ hneD],
                     fun _ _ _ => by simp [updateEnv_ne _ _ hneD]⟩)
        (fun k _ => v0SwapL _ _ (.orL _ _
          (.orR₂ _ _ (v0BExWit (q2.maxVar + 3) (.add q2 .one) (.var k) _
            (.eq (.add (.var k) (.var k)) (.var d))
            (fun _ _ _ => by simp [updateEnv_ne _ _ hdne])
            (v0Arith2 (.lt (.var k) (.add (.var d) .one)) (.lt (.var d) (.add q2 .one))
              (.lt (.var k) (.add q2 .one)) rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
            (v0W (.ax (.eq (.add (.var k) (.var k)) (.var d))) (by v0mem) (by v0mem))))
          (by
            refine v0Cut1 _ (v0W (v0_div2_exists (.var c)) (by v0mem) (by v0mem)) ?_
            refine v0BExElim ((NumTerm.var c).maxVar + 1) (.add (.var c) .one) _
              (fun j => .or (.eq (.add (.var j) (.var j)) (.var c))
                            (.eq (.add (.add (.var j) (.var j)) .one) (.var c)))
              (fun j _ => ⟨fun _ _ _ => by simp [updateEnv_ne _ _ hneC],
                           fun _ _ _ => by simp [updateEnv_ne _ _ hneC]⟩)
              (fun j _ => v0SwapL _ _ (.orL _ _
                (by
                  have hpos : V0ExtProof [pow2PropForm qTerm] [.lt .zero qTerm] :=
                    v0AndL _ _ (v0W (.ax (.lt .zero qTerm)) (by v0mem) (by v0mem))
                  refine v0Cut1 (.lt .zero qTerm) (v0W hpos (by v0mem) (by v0mem)) ?_
                  refine v0Cut1 (.eq (.mul (.var d) (.var j)) qTerm)
                    (v0Arith2 (.eq (.mul (.var d) (.var c)) q2) (.eq (.add (.var j) (.var j)) (.var c))
                      (.eq (.mul (.var d) (.var j)) qTerm) rfl rfl rfl fun ρ L h1 h2 => by
                        dsimp only [satArithAtomP, NumTerm.evalLen, q2] at h1 h2 ⊢
                        rw [← h2, Nat.mul_add] at h1; omega) ?_
                  refine v0W (Γ := pow2PropForm qTerm :: [.eq (.mul (.var d) (.var j)) qTerm, .lt .zero qTerm,
                    .eq (.add (.add (.var k) (.var k)) .one) (.var d)])
                    (Δ := [.or (.eq (.var d) .one) (.bEx (q2.maxVar + 3) (.add q2 .one)
                      (.eq (.add (.var (q2.maxVar + 3)) (.var (q2.maxVar + 3))) (.var d)))])
                    ?_ (by v0mem) (fun _ h => h)
                  exact v0Pow2DivUse qTerm (.var d) (.var j)
                    (v0Arith2 (.eq (.mul (.var d) (.var j)) qTerm) (.lt .zero qTerm)
                      (.lt (.var d) (.add qTerm .one)) rfl rfl rfl fun ρ L h1 h2 => by
                        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                        have hj : 0 < ρ j := by
                          cases h0 : ρ j with | zero => rw [h0, Nat.mul_zero] at h1; omega | succ _ => omega
                        have := Nat.le_mul_of_pos_right (ρ d) hj; omega)
                    (v0Arith2 (.eq (.mul (.var d) (.var j)) qTerm) (.lt .zero qTerm)
                      (.lt (.var j) (.add qTerm .one)) rfl rfl rfl fun ρ L h1 h2 => by
                        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                        have hd0 : 0 < ρ d := by
                          cases h0 : ρ d with | zero => rw [h0, Nat.zero_mul] at h1; omega | succ _ => omega
                        have := Nat.le_mul_of_pos_left (ρ j) hd0; omega)
                    (v0W (.ax (.eq (.mul (.var d) (.var j)) qTerm)) (by v0mem) (by v0mem))
                    (.orR₁ _ _ (v0W (.ax (.eq (.var d) .one)) (by v0mem) (by v0mem)))
                    (fun u _ => v0ArithBot2 (.eq (.add (.var u) (.var u)) (.var d))
                      (.eq (.add (.add (.var k) (.var k)) .one) (.var d)) rfl rfl fun ρ L h1 h2 => by
                        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega))
                (v0ArithBot3 (.eq (.add (.add (.var k) (.var k)) .one) (.var d))
                  (.eq (.add (.add (.var j) (.var j)) .one) (.var c))
                  (.eq (.mul (.var d) (.var c)) q2) rfl rfl rfl fun ρ L h1 h2 h3 => by
                    dsimp only [satArithAtomP, NumTerm.evalLen, q2] at h1 h2 h3
                    have hmul : (ρ k + ρ k + 1) * (ρ j + ρ j + 1) =
                        (ρ k * ρ j + ρ k * ρ j + ρ k + ρ j) +
                        (ρ k * ρ j + ρ k * ρ j + ρ k + ρ j) + 1 := by
                      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
                    rw [← h1, ← h2] at h3; omega)))))))

/-- `V⁰` proves every power of two `q > 1` has an exact half `h < q + 1` with `h + h = q` and
`pow2(h)`. -/
def v0_pow2_self_even (qTerm : NumTerm) :
    let h := qTerm.maxVar + 1
    V0ExtProof [pow2PropForm qTerm, .lt .one qTerm]
      [.bEx h (.add qTerm .one) (.and (.eq (.add (.var h) (.var h)) qTerm) (pow2PropForm (.var h)))] := by
  let hVar := qTerm.maxVar + 1
  refine v0W (Γ := [pow2PropForm qTerm, pow2PropForm qTerm, .lt .one qTerm])
    (Δ := [.bEx hVar (.add qTerm .one)
      (.and (.eq (.add (.var hVar) (.var hVar)) qTerm) (pow2PropForm (.var hVar)))])
    ?_ (by v0mem) (fun _ h => h)
  exact v0Pow2DivUse qTerm qTerm .one
    (v0W (v0ArithTrue (.lt qTerm (.add qTerm .one)) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
      (by v0mem) (by v0mem))
    (v0Arith1 (.lt .one qTerm) (.lt .one (.add qTerm .one)) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
    (v0W (v0ArithTrue (.eq (.mul qTerm .one) qTerm) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
      (by v0mem) (by v0mem))
    (v0ArithBot2 (.eq qTerm .one) (.lt .one qTerm) rfl rfl fun ρ L h1 h2 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
    (fun u _ => by
      have hpow2u : V0ExtProof [.eq (.add (.var u) (.var u)) qTerm, pow2PropForm qTerm]
          [pow2PropForm (.var u)] :=
        v0Cut1 (pow2PropForm (.add (.var u) (.var u)))
          (v0ShapeEqCond [.eq (.add (.var u) (.var u)) qTerm] (by v0mem)
            (pow2PropForm qTerm) (pow2PropForm (.add (.var u) (.var u)))
            (sameArithShapeEnv_pow2 _ _ _ _ _ fun ρ L hC => by
              have h1 := of_decide_eq_true (hC _ List.mem_cons_self)
              dsimp only [satArithAtom, evalSub, NumTerm.evalLen] at h1 ⊢; exact h1.symm)).1
          (v0W (v0_pow2_half (.var u)) (by v0mem) (by v0mem))
      exact v0BExWit hVar (.add qTerm .one) (.var u) _
        (.and (.eq (.add (.var u) (.var u)) qTerm) (pow2PropForm (.var u)))
        ⟨fun ρ L _ => by
            have hq := evalSub_congr_env (updateEnv NumTerm.var hVar (.var u)) NumTerm.var ρ L qTerm
              fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [hVar]; omega)]
            simp only [evalSub_add_eq, evalSub_var_eq, updateEnv_same, hq],
         sameArithShapeEnv_pow2 [] (updateEnv NumTerm.var hVar (.var u)) NumTerm.var (.var hVar) (.var u)
           fun _ _ _ => by simp⟩
        (v0W (.ax (.lt (.var u) (.add qTerm .one))) (by v0mem) (by v0mem))
        (.andR _ _ (v0W (.ax (.eq (.add (.var u) (.var u)) qTerm)) (by v0mem) (by v0mem))
          (v0W hpow2u (by v0mem) (by v0mem))))

/-- Upper bound on the maximum numeric variable appearing in `pow2PropForm q`. -/
theorem pow2PropForm_maxVar_le (q : NumTerm) : (pow2PropForm q).maxVar ≤ q.maxVar + 3 := by
  dsimp only [pow2PropForm, SigmaB0Form.maxVar, SigmaB0Form.imp, NumTerm.maxVar]
  simp only [Nat.max_le]; repeat' constructor <;> omega

/-- `V⁰` proves every positive number `v > 0` is bracketed by a power of two `d ≤ v < 2 * d`. -/
def v0_pow2_bracket (vTerm : NumTerm) :
    let d := vTerm.maxVar + 1
    V0ExtProof [.lt .zero vTerm]
      [.bEx d (.add vTerm .one)
        (.and (pow2PropForm (.var d)) (.and (.le (.var d) vTerm) (.lt vTerm (.add (.var d) (.var d)))))] := by
  let mkPred (t : NumTerm) : SigmaB0Form :=
    let d := max vTerm.maxVar t.maxVar + 1
    .imp (.lt .zero t)
      (.bEx d (.add t .one)
        (.and (pow2PropForm (.var d)) (.and (.le (.var d) t) (.lt t (.add (.var d) (.var d))))))
  let P : TermPredForm :=
    { boundVar := vTerm.maxVar + 4
      pred := mkPred
      pred_maxVar := fun t => by
        have hp := pow2PropForm_maxVar_le (.var (max vTerm.maxVar t.maxVar + 1))
        dsimp only [mkPred, SigmaB0Form.maxVar, SigmaB0Form.imp, NumTerm.maxVar] at hp ⊢; omega
      pred_shape := fun C s₁ s₂ t₁ t₂ _ ht => by
        let d1 := max vTerm.maxVar t₁.maxVar + 1; let d2 := max vTerm.maxVar t₂.maxVar + 1
        refine ⟨fun ρ L hC => by simp only [evalSub_zero_eq, ht ρ L hC],
          ⟨fun ρ L hC => by simp only [evalSub_add_eq, evalSub_one_eq, ht ρ L hC], fun sd => ?_⟩⟩
        have ht_d : ∀ ρ L, satArithList C ρ L →
            evalSub (updateEnv s₁ d1 sd) ρ L t₁ = evalSub (updateEnv s₂ d2 sd) ρ L t₂ := fun ρ L hC => by
          rw [evalSub_congr_env _ s₁ ρ L t₁ (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [d1]; omega)]),
              evalSub_congr_env _ s₂ ρ L t₂ (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [d2]; omega)])]
          exact ht ρ L hC
        exact ⟨sameArithShapeEnv_pow2 C _ _ (.var d1) (.var d2) (fun _ _ _ => by dsimp only [d1, d2]; simp),
          ⟨fun ρ L hC => by dsimp only [d1, d2] at ht_d; simp only [evalSub_var_eq, updateEnv_same, ht_d ρ L hC],
           fun ρ L hC => by
             dsimp only [d1, d2] at ht_d
             simp only [evalSub_add_eq, evalSub_var_eq, updateEnv_same, ht_d ρ L hC]⟩⟩ }
  have hpow2_one : V0ExtProof [] [pow2PropForm .one] :=
    v0Pow2Intro .one (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
      (fun d c _ _ => .orR₁ _ _ (v0Arith1 (.eq (.mul (.var d) (.var c)) .one) (.eq (.var d) .one)
        rfl rfl fun ρ L h1 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
          exact Nat.eq_one_of_mul_eq_one_right h1))
  have hind : V0ExtProof [] [P.pred vTerm] :=
    v0IndPred P [] [] vTerm
      (v0ImpR _ _ (v0W (v0ArithFalse (.lt .zero .zero) rfl fun _ _ => by
        simp [satArithAtom, NumTerm.evalLen]) (by v0mem) (by v0mem)))
      (fun z _ => by
        dsimp only [P, mkPred]
        let dz1 := max vTerm.maxVar (NumTerm.var z).maxVar + 1
        let dz2 := max vTerm.maxVar (NumTerm.add (.var z) .one).maxVar + 1
        have hne1 : z ≠ dz1 := by dsimp only [dz1, NumTerm.maxVar]; omega
        have hne2 : z ≠ dz2 := by dsimp only [dz2, NumTerm.maxVar]; omega
        refine v0ImpR _ _ (v0ArithOr (.eq (.var z) .zero) (.lt .zero (.var z)) rfl rfl
          (fun ρ _ => by
            dsimp only [satArithAtom, NumTerm.evalLen]
            by_cases h : ρ z = 0
            · left; exact decide_eq_true h
            · right; exact decide_eq_true (by omega))
          (v0BExWit dz2 (.add (.add (.var z) .one) .one) .one _
            (.and (pow2PropForm .one)
              (.and (.le .one (.add (.var z) .one)) (.lt (.add (.var z) .one) (.add .one .one))))
            ⟨sameArithShapeEnv_pow2 [] (updateEnv NumTerm.var dz2 .one) NumTerm.var (.var dz2) .one
               (fun _ _ _ => by dsimp only [dz2]; simp),
             ⟨fun _ _ _ => by dsimp only [dz2] at hne2 ⊢; simp [updateEnv_ne _ _ hne2],
              fun _ _ _ => by dsimp only [dz2] at hne2 ⊢; simp [updateEnv_ne _ _ hne2]⟩⟩
            (v0Arith1 (.eq (.var z) .zero) (.lt .one (.add (.add (.var z) .one) .one)) rfl rfl fun ρ L h1 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
            (.andR _ _ (v0W hpow2_one (by v0mem) (by v0mem))
              (.andR _ _
                (v0Arith1 (.eq (.var z) .zero) (.le .one (.add (.var z) .one)) rfl rfl fun ρ L h1 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                (v0Arith1 (.eq (.var z) .zero) (.lt (.add (.var z) .one) (.add .one .one)) rfl rfl fun ρ L h1 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega))))
          (by
            let exZ : SigmaB0Form := .bEx dz1 (.add (.var z) .one)
              (.and (pow2PropForm (.var dz1))
                (.and (.le (.var dz1) (.var z)) (.lt (.var z) (.add (.var dz1) (.var dz1)))))
            refine v0Cut1 exZ
              (v0ImpElim (.lt .zero (.var z)) exZ
                (v0W (.ax (.imp (.lt .zero (.var z)) exZ)) (by v0mem) (by v0mem))
                (v0W (.ax (.lt .zero (.var z))) (by v0mem) (by v0mem))) ?_
            refine v0BExElim dz1 (.add (.var z) .one) _
              (fun d => .and (pow2PropForm (.var d))
                (.and (.le (.var d) (.var z)) (.lt (.var z) (.add (.var d) (.var d)))))
              (fun d _ =>
                ⟨sameArithShapeEnv_pow2 [] (updateEnv NumTerm.var dz1 (.var d)) NumTerm.var (.var dz1) (.var d)
                   (fun _ _ _ => by dsimp only [dz1]; simp),
                 ⟨fun _ _ _ => by dsimp only [dz1] at hne1 ⊢; simp [updateEnv_ne _ _ hne1],
                  fun _ _ _ => by dsimp only [dz1] at hne1 ⊢; simp [updateEnv_ne _ _ hne1]⟩⟩)
              (fun d _ => v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
                (v0ArithOr (.lt (.add (.var z) .one) (.add (.var d) (.var d)))
                  (.le (.add (.var d) (.var d)) (.add (.var z) .one)) rfl rfl
                  (fun ρ _ => by
                    dsimp only [satArithAtom, NumTerm.evalLen]
                    by_cases h : ρ z + 1 < ρ d + ρ d
                    · left; exact decide_eq_true h
                    · right; exact decide_eq_true (by omega))
                  (v0BExWit dz2 (.add (.add (.var z) .one) .one) (.var d) _
                    (.and (pow2PropForm (.var d))
                      (.and (.le (.var d) (.add (.var z) .one))
                            (.lt (.add (.var z) .one) (.add (.var d) (.var d)))))
                    ⟨sameArithShapeEnv_pow2 [] (updateEnv NumTerm.var dz2 (.var d)) NumTerm.var (.var dz2) (.var d)
                       (fun _ _ _ => by dsimp only [dz2]; simp),
                     ⟨fun _ _ _ => by dsimp only [dz2] at hne2 ⊢; simp [updateEnv_ne _ _ hne2],
                      fun _ _ _ => by dsimp only [dz2] at hne2 ⊢; simp [updateEnv_ne _ _ hne2]⟩⟩
                    (v0Arith1 (.lt (.var d) (.add (.var z) .one)) (.lt (.var d) (.add (.add (.var z) .one) .one))
                      rfl rfl fun ρ L h1 => by
                        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                    (.andR _ _ (v0W (.ax (pow2PropForm (.var d))) (by v0mem) (by v0mem))
                      (.andR _ _
                        (v0Arith1 (.le (.var d) (.var z)) (.le (.var d) (.add (.var z) .one)) rfl rfl fun ρ L h1 => by
                          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                        (v0W (.ax (.lt (.add (.var z) .one) (.add (.var d) (.var d)))) (by v0mem) (by v0mem)))))
                  (v0BExWit dz2 (.add (.add (.var z) .one) .one) (.add (.var d) (.var d)) _
                    (.and (pow2PropForm (.add (.var d) (.var d)))
                      (.and (.le (.add (.var d) (.var d)) (.add (.var z) .one))
                            (.lt (.add (.var z) .one)
                              (.add (.add (.var d) (.var d)) (.add (.var d) (.var d))))))
                    ⟨sameArithShapeEnv_pow2 [] (updateEnv NumTerm.var dz2 (.add (.var d) (.var d))) NumTerm.var
                       (.var dz2) (.add (.var d) (.var d)) (fun _ _ _ => by dsimp only [dz2]; simp),
                     ⟨fun _ _ _ => by dsimp only [dz2] at hne2 ⊢; simp [updateEnv_ne _ _ hne2],
                      fun _ _ _ => by dsimp only [dz2] at hne2 ⊢; simp [updateEnv_ne _ _ hne2]⟩⟩
                    (v0Arith1 (.le (.add (.var d) (.var d)) (.add (.var z) .one))
                      (.lt (.add (.var d) (.var d)) (.add (.add (.var z) .one) .one)) rfl rfl fun ρ L h1 => by
                        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                    (.andR _ _ (v0W (v0_pow2_double (.var d)) (by v0mem) (by v0mem))
                      (.andR _ _ (v0W (.ax (.le (.add (.var d) (.var d)) (.add (.var z) .one))) (by v0mem) (by v0mem))
                        (v0Arith2 (.lt (.var z) (.add (.var d) (.var d))) (.lt .zero (.var z))
                          (.lt (.add (.var z) .one)
                            (.add (.add (.var d) (.var d)) (.add (.var d) (.var d)))) rfl rfl rfl fun ρ L h1 h2 => by
                            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega))))))))))))
  have hmax : max vTerm.maxVar vTerm.maxVar + 1 = vTerm.maxVar + 1 := by omega
  have hImp : V0ExtProof [] [mkPred vTerm] := hind
  dsimp only [mkPred] at hImp; rw [hmax] at hImp
  exact v0ImpElim _ _ (v0W hImp (by v0mem) (by v0mem)) (v0W (.ax (.lt .zero vTerm)) (by v0mem) (by v0mem))

/-- `V⁰` proves strict dichotomy between powers of two: `pow2(h₁) ∧ pow2(h₂) ∧ h₁ < h₂ ⇒ 2 * h₁ ≤ h₂`. -/
def v0_pow2_dichotomy (h₁ h₂ : NumTerm) :
    V0ExtProof [pow2PropForm h₁, pow2PropForm h₂, .lt h₁ h₂] [.le (.add h₁ h₁) h₂] := by
  let b := max h₁.maxVar h₂.maxVar
  let mkPred (t : NumTerm) : SigmaB0Form :=
    let x := max b t.maxVar + 1; let y := x + 1
    .bAll x (.add t .one) (.bAll y (.add t .one)
      (.imp (.and (pow2PropForm (.var x)) (.and (pow2PropForm (.var y)) (.lt (.var x) (.var y))))
        (.le (.add (.var x) (.var x)) (.var y))))
  let P : TermPredForm :=
    { boundVar := b + 5
      pred := mkPred
      pred_maxVar := fun t => by
        have hpx := pow2PropForm_maxVar_le (.var (max b t.maxVar + 1))
        have hpy := pow2PropForm_maxVar_le (.var (max b t.maxVar + 1 + 1))
        dsimp only [mkPred, SigmaB0Form.maxVar, SigmaB0Form.imp, NumTerm.maxVar] at hpx hpy ⊢; omega
      pred_shape := fun C s₁ s₂ t₁ t₂ _ ht => by
        let x1 := max b t₁.maxVar + 1; let y1 := x1 + 1
        let x2 := max b t₂.maxVar + 1; let y2 := x2 + 1
        have hxy1 : x1 ≠ y1 := by dsimp only [y1]; omega
        have hxy2 : x2 ≠ y2 := by dsimp only [y2]; omega
        refine ⟨fun ρ L hC => by simp only [evalSub_add_eq, evalSub_one_eq, ht ρ L hC], fun sx => ?_⟩
        refine ⟨fun ρ L hC => by
          simp only [evalSub_add_eq, evalSub_one_eq]; congr 1
          rw [evalSub_congr_env _ s₁ ρ L t₁ (fun v hv => by rw [updateEnv_ne _ _ (by omega)]),
              evalSub_congr_env _ s₂ ρ L t₂ (fun v hv => by rw [updateEnv_ne _ _ (by omega)])]
          exact ht ρ L hC, fun sy => ?_⟩
        have hx : ∀ ρ L, satArithList C ρ L →
            evalSub (updateEnv (updateEnv s₁ x1 sx) y1 sy) ρ L (.var x1) =
              evalSub (updateEnv (updateEnv s₂ x2 sx) y2 sy) ρ L (.var x2) := fun _ _ _ => by
          dsimp only [x1, y1, x2, y2]; simp
        have hy : ∀ ρ L, satArithList C ρ L →
            evalSub (updateEnv (updateEnv s₁ x1 sx) y1 sy) ρ L (.var y1) =
              evalSub (updateEnv (updateEnv s₂ x2 sx) y2 sy) ρ L (.var y2) := fun _ _ _ => by
          dsimp only [x1, y1, x2, y2]; simp
        exact ⟨⟨sameArithShapeEnv_pow2 C _ _ (.var x1) (.var x2) hx,
          ⟨sameArithShapeEnv_pow2 C _ _ (.var y1) (.var y2) hy,
           fun ρ L hC => by
             dsimp only [x1, y1, x2, y2] at hxy1 hxy2 ⊢
             simp only [evalSub_var_eq, updateEnv_ne _ _ hxy1, updateEnv_ne _ _ hxy2, updateEnv_same]⟩⟩,
          fun ρ L hC => by
            dsimp only [x1, y1, x2, y2] at hxy1 hxy2 ⊢
            simp only [evalSub_add_eq, evalSub_var_eq, updateEnv_ne _ _ hxy1, updateEnv_ne _ _ hxy2, updateEnv_same]⟩ }
  let instPred (t a c : NumTerm) :
      V0ExtProof [.lt a (.add t .one), .lt c (.add t .one), pow2PropForm a, pow2PropForm c, .lt a c, mkPred t]
        [.le (.add a a) c] := by
    let x := max b t.maxVar + 1; let y := x + 1
    let y' := max y a.maxVar + 1
    have hxy : x ≠ y := by dsimp only [y]; omega
    refine v0W (Γ := mkPred t :: [.lt a (.add t .one), .lt c (.add t .one), pow2PropForm a, pow2PropForm c, .lt a c])
      (Δ := [.le (.add a a) c]) ?_ (by v0mem) (fun _ h => h)
    dsimp only [mkPred]
    refine v0BAllUse x (.add t .one) a _
      (.bAll y' (.add t .one)
        (.imp (.and (pow2PropForm a) (.and (pow2PropForm (.var y')) (.lt a (.var y'))))
          (.le (.add a a) (.var y'))))
      ⟨fun ρ L _ => by
          simp only [evalSub_add_eq, evalSub_one_eq]; congr 1
          exact evalSub_congr_env _ _ ρ L t fun v hv => by rw [updateEnv_ne _ _ (by dsimp only [x]; omega)],
       fun sy => by
        have ha : ∀ ρ L, satArithList [] ρ L →
            evalSub (updateEnv (updateEnv NumTerm.var x a) y sy) ρ L (.var x) =
              evalSub (updateEnv NumTerm.var y' sy) ρ L a := fun ρ L _ => by
          rw [evalSub_var_eq, updateEnv_ne _ _ hxy, updateEnv_same]
          exact (evalSub_congr_env _ NumTerm.var ρ L a fun v hv => by
            rw [updateEnv_ne _ _ (by dsimp only [y']; omega)]).symm
        exact ⟨⟨sameArithShapeEnv_pow2 [] _ _ (.var x) a ha,
          ⟨sameArithShapeEnv_pow2 [] _ _ (.var y) (.var y') (fun _ _ _ => by dsimp only [x, y]; simp),
           fun ρ L hC => by
             dsimp only [x, y] at ha ⊢
             simp only [evalSub_var_eq, updateEnv_same]
             rw [← evalSub_var_eq _ ρ L (max b t.maxVar + 1), ha ρ L hC]⟩⟩,
         fun ρ L hC => by
           dsimp only [x, y] at ha ⊢
           simp only [evalSub_add_eq, evalSub_var_eq, updateEnv_same]
           rw [← evalSub_var_eq _ ρ L (max b t.maxVar + 1), ha ρ L hC]⟩⟩
      (v0W (.ax (.lt a (.add t .one))) (by v0mem) (by v0mem))
      (v0BAllUse y' (.add t .one) c _
        (.imp (.and (pow2PropForm a) (.and (pow2PropForm c) (.lt a c))) (.le (.add a a) c))
        ⟨⟨sameArithShapeEnv_pow2 [] _ _ a a (fun ρ L _ =>
            evalSub_congr_env _ _ ρ L a fun v hv => by rw [updateEnv_ne _ _ (by dsimp only [y']; omega)]),
          ⟨sameArithShapeEnv_pow2 [] _ _ (.var y') c (fun _ _ _ => by simp),
           fun ρ L _ => by
             have h1 := evalSub_congr_env (updateEnv NumTerm.var y' c) NumTerm.var ρ L a
               fun v hv => by rw [updateEnv_ne _ _ (by dsimp only [y']; omega)]
             simp only [evalSub_var_eq, updateEnv_same, h1, evalSub_var_id]⟩⟩,
         fun ρ L _ => by
           have h1 := evalSub_congr_env (updateEnv NumTerm.var y' c) NumTerm.var ρ L a
             fun v hv => by rw [updateEnv_ne _ _ (by dsimp only [y']; omega)]
           simp only [evalSub_add_eq, evalSub_var_eq, updateEnv_same, h1, evalSub_var_id]⟩
        (v0W (.ax (.lt c (.add t .one))) (by v0mem) (by v0mem))
        (v0ImpElim _ _ (v0W (.ax _) (by v0mem) (by v0mem))
          (.andR _ _ (v0W (.ax (pow2PropForm a)) (by v0mem) (by v0mem))
            (.andR _ _ (v0W (.ax (pow2PropForm c)) (by v0mem) (by v0mem))
              (v0W (.ax (.lt a c)) (by v0mem) (by v0mem))))))
  have hind : V0ExtProof [] [P.pred h₂] :=
    v0IndPred P [] [] h₂
      (by
        dsimp only [P, mkPred]
        let x0 := max b NumTerm.zero.maxVar + 1; let y0 := x0 + 1
        have hxy0 : x0 ≠ y0 := by dsimp only [y0]; omega
        refine v0BAllIntro x0 (.add .zero .one) _
          (fun vx => .bAll y0 (.add .zero .one)
            (.imp (.and (pow2PropForm (.var vx)) (.and (pow2PropForm (.var y0)) (.lt (.var vx) (.var y0))))
              (.le (.add (.var vx) (.var vx)) (.var y0))))
          (fun vx hvx => by
            simp only [Nat.max_lt, pow2PropForm, SigmaB0Form.maxVar, SigmaB0Form.imp, NumTerm.maxVar] at hvx
            have hne : vx ≠ y0 := by dsimp only [y0, x0, NumTerm.maxVar]; omega
            exact ⟨fun _ _ _ => rfl, fun sy =>
              ⟨⟨sameArithShapeEnv_pow2 [] _ _ (.var x0) (.var vx) (fun _ _ _ => by
                  dsimp only [x0, y0] at hne ⊢; simp [updateEnv_ne _ _ hne]),
                ⟨sameArithShapeEnv_pow2 [] _ _ (.var y0) (.var y0) (fun _ _ _ => by dsimp only [x0, y0]; simp),
                 fun _ _ _ => by dsimp only [x0, y0] at hne ⊢; simp [updateEnv_ne _ _ hne]⟩⟩,
               fun _ _ _ => by dsimp only [x0, y0] at hne ⊢; simp [updateEnv_ne _ _ hne]⟩⟩)
          (fun vx hvx => by
            simp only [Nat.max_lt, pow2PropForm, SigmaB0Form.maxVar, SigmaB0Form.imp, NumTerm.maxVar] at hvx
            have hne : vx ≠ y0 := by dsimp only [y0, x0, NumTerm.maxVar]; omega
            exact v0BAllIntro y0 (.add .zero .one) _
              (fun vy => .imp (.and (pow2PropForm (.var vx)) (.and (pow2PropForm (.var vy)) (.lt (.var vx) (.var vy))))
                (.le (.add (.var vx) (.var vx)) (.var vy)))
              (fun vy _ =>
                ⟨⟨sameArithShapeEnv_pow2 [] _ _ (.var vx) (.var vx) (fun _ _ _ => by simp [updateEnv_ne _ _ hne]),
                  ⟨sameArithShapeEnv_pow2 [] _ _ (.var y0) (.var vy) (fun _ _ _ => by simp),
                   fun _ _ _ => by simp [updateEnv_ne _ _ hne]⟩⟩,
                 fun _ _ _ => by simp [updateEnv_ne _ _ hne]⟩)
              (fun vy _ => v0ImpR _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
                (v0ArithBot3 (.lt (.var vx) (.var vy)) (.lt (.var vx) (.add .zero .one))
                  (.lt (.var vy) (.add .zero .one)) rfl rfl rfl fun ρ L h1 h2 h3 => by
                    dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega)))))))
      (fun z _ => by
        dsimp only [P, mkPred]
        let xz1 := max b (NumTerm.add (.var z) .one).maxVar + 1; let yz1 := xz1 + 1
        have hxyz1 : xz1 ≠ yz1 := by dsimp only [yz1]; omega
        have hneZ : z ≠ xz1 := by dsimp only [xz1, NumTerm.maxVar]; omega
        refine v0BAllIntro xz1 (.add (.add (.var z) .one) .one) _
          (fun vx => .bAll yz1 (.add (.add (.var z) .one) .one)
            (.imp (.and (pow2PropForm (.var vx)) (.and (pow2PropForm (.var yz1)) (.lt (.var vx) (.var yz1))))
              (.le (.add (.var vx) (.var vx)) (.var yz1))))
          (fun vx hvx => by
            simp only [Nat.max_lt, pow2PropForm, SigmaB0Form.maxVar, SigmaB0Form.imp, NumTerm.maxVar] at hvx
            have hne : vx ≠ yz1 := by dsimp only [yz1, xz1, NumTerm.maxVar]; omega
            exact ⟨fun _ _ _ => by dsimp only [xz1] at hneZ ⊢; simp [updateEnv_ne _ _ hneZ], fun sy =>
              ⟨⟨sameArithShapeEnv_pow2 [] _ _ (.var xz1) (.var vx) (fun _ _ _ => by
                  dsimp only [xz1, yz1] at hne ⊢; simp [updateEnv_ne _ _ hne]),
                ⟨sameArithShapeEnv_pow2 [] _ _ (.var yz1) (.var yz1) (fun _ _ _ => by dsimp only [xz1, yz1]; simp),
                 fun _ _ _ => by dsimp only [xz1, yz1] at hne ⊢; simp [updateEnv_ne _ _ hne]⟩⟩,
               fun _ _ _ => by dsimp only [xz1, yz1] at hne ⊢; simp [updateEnv_ne _ _ hne]⟩⟩)
          (fun vx hvx => by
            simp only [Nat.max_lt, pow2PropForm, SigmaB0Form.maxVar, SigmaB0Form.imp, NumTerm.maxVar] at hvx
            have hne : vx ≠ yz1 := by dsimp only [yz1, xz1, NumTerm.maxVar]; omega
            exact v0BAllIntro yz1 (.add (.add (.var z) .one) .one) _
              (fun vy => .imp (.and (pow2PropForm (.var vx)) (.and (pow2PropForm (.var vy)) (.lt (.var vx) (.var vy))))
                (.le (.add (.var vx) (.var vx)) (.var vy)))
              (fun vy _ =>
                ⟨⟨sameArithShapeEnv_pow2 [] _ _ (.var vx) (.var vx) (fun _ _ _ => by simp [updateEnv_ne _ _ hne]),
                  ⟨sameArithShapeEnv_pow2 [] _ _ (.var yz1) (.var vy) (fun _ _ _ => by simp),
                   fun _ _ _ => by simp [updateEnv_ne _ _ hne]⟩⟩,
                 fun _ _ _ => by simp [updateEnv_ne _ _ hne]⟩)
              (fun vy _ => v0ImpR _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
                (v0ArithOr (.lt (.var vy) (.add (.var z) .one)) (.le (.add (.var z) .one) (.var vy)) rfl rfl
                  (fun ρ _ => by
                    dsimp only [satArithAtom, NumTerm.evalLen]
                    by_cases h : ρ vy < ρ z + 1
                    · left; exact decide_eq_true h
                    · right; exact decide_eq_true (by omega))
                  (v0Cut1 (.lt (.var vx) (.add (.var z) .one))
                    (v0Arith2 (.lt (.var vx) (.var vy)) (.lt (.var vy) (.add (.var z) .one))
                      (.lt (.var vx) (.add (.var z) .one)) rfl rfl rfl fun ρ L h1 h2 => by
                        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                    (v0W (instPred (.var z) (.var vx) (.var vy)) (by v0mem) (by v0mem)))
                  (by
                    have hvy_gt1 : V0ExtProof [pow2PropForm (.var vx), .lt (.var vx) (.var vy)]
                        [.lt .one (.var vy)] :=
                      v0AndL _ _ (v0Arith2 (.lt .zero (.var vx)) (.lt (.var vx) (.var vy))
                        (.lt .one (.var vy)) rfl rfl rfl fun ρ L h1 h2 => by
                          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                    refine v0Cut1 (.lt .one (.var vy)) (v0W hvy_gt1 (by v0mem) (by v0mem)) ?_
                    refine v0Cut1 _ (v0W (v0_pow2_self_even (.var vy)) (by v0mem) (by v0mem)) ?_
                    let hy0 := (NumTerm.var vy).maxVar + 1
                    have hneY : vy ≠ hy0 := by simp [hy0, NumTerm.maxVar]
                    refine v0BExElim hy0 (.add (.var vy) .one) _
                      (fun hy => .and (.eq (.add (.var hy) (.var hy)) (.var vy)) (pow2PropForm (.var hy)))
                      (fun hy _ => ⟨fun _ _ _ => by dsimp only [hy0] at hneY ⊢; simp [updateEnv_ne _ _ hneY],
                        sameArithShapeEnv_pow2 [] (updateEnv NumTerm.var hy0 (.var hy)) NumTerm.var (.var hy0) (.var hy)
                          (fun _ _ _ => by dsimp only [hy0]; simp)⟩)
                      (fun hy _ => v0SwapL _ _ (v0AndL _ _
                        (v0ArithOr (.le (.var vx) (.var hy)) (.lt (.var hy) (.var vx)) rfl rfl
                        (fun ρ _ => by
                          dsimp only [satArithAtom, NumTerm.evalLen]
                          by_cases h : ρ vx ≤ ρ hy
                          · left; exact decide_eq_true h
                          · right; exact decide_eq_true (by omega))
                        (v0Arith2 (.le (.var vx) (.var hy)) (.eq (.add (.var hy) (.var hy)) (.var vy))
                          (.le (.add (.var vx) (.var vx)) (.var vy)) rfl rfl rfl fun ρ L h1 h2 => by
                            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                        (by
                          have hvx_gt1 : V0ExtProof [pow2PropForm (.var hy), .lt (.var hy) (.var vx)]
                              [.lt .one (.var vx)] :=
                            v0AndL _ _ (v0Arith2 (.lt .zero (.var hy)) (.lt (.var hy) (.var vx))
                              (.lt .one (.var vx)) rfl rfl rfl fun ρ L h1 h2 => by
                                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                          refine v0Cut1 (.lt .one (.var vx)) (v0W hvx_gt1 (by v0mem) (by v0mem)) ?_
                          refine v0Cut1 _ (v0W (v0_pow2_self_even (.var vx)) (by v0mem) (by v0mem)) ?_
                          let hx0 := (NumTerm.var vx).maxVar + 1
                          have hneX : vx ≠ hx0 := by simp [hx0, NumTerm.maxVar]
                          refine v0BExElim hx0 (.add (.var vx) .one) _
                            (fun hx => .and (.eq (.add (.var hx) (.var hx)) (.var vx)) (pow2PropForm (.var hx)))
                            (fun hx _ => ⟨fun _ _ _ => by dsimp only [hx0] at hneX ⊢; simp [updateEnv_ne _ _ hneX],
                              sameArithShapeEnv_pow2 [] (updateEnv NumTerm.var hx0 (.var hx)) NumTerm.var
                                (.var hx0) (.var hx) (fun _ _ _ => by dsimp only [hx0]; simp)⟩)
                            (fun hx _ => v0SwapL _ _ (v0AndL _ _ (by
                              refine v0Cut1 (.lt (.var hy) (.add (.var z) .one))
                                (v0Arith3 (.eq (.add (.var hy) (.var hy)) (.var vy))
                                  (.lt (.var vy) (.add (.add (.var z) .one) .one)) (.lt .one (.var vy))
                                  (.lt (.var hy) (.add (.var z) .one)) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
                                    dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega) ?_
                              refine v0Cut1 (.lt (.var hx) (.var hy))
                                (v0Arith3 (.eq (.add (.var hx) (.var hx)) (.var vx))
                                  (.eq (.add (.var hy) (.var hy)) (.var vy)) (.lt (.var vx) (.var vy))
                                  (.lt (.var hx) (.var hy)) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
                                    dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega) ?_
                              refine v0Cut1 (.lt (.var hx) (.add (.var z) .one))
                                (v0Arith2 (.lt (.var hx) (.var hy)) (.lt (.var hy) (.add (.var z) .one))
                                  (.lt (.var hx) (.add (.var z) .one)) rfl rfl rfl fun ρ L h1 h2 => by
                                    dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
                              refine v0Cut1 (.le (.add (.var hx) (.var hx)) (.var hy))
                                (v0W (instPred (.var z) (.var hx) (.var hy))
                                  (fun _ h => by
                                    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
                                    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
                                    · simp
                                    · simp
                                    · simp
                                    · simp
                                    · simp
                                    · dsimp only [mkPred]; simp)
                                  (by v0mem)) ?_
                              exact v0ArithBot3 (.le (.add (.var hx) (.var hx)) (.var hy))
                                (.eq (.add (.var hx) (.var hx)) (.var vx)) (.lt (.var hy) (.var vx))
                                rfl rfl rfl fun ρ L h1 h2 h3 => by
                                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega)))))))))))))))
  exact v0Cut1 (mkPred h₂) (v0W hind (by v0mem) (by v0mem))
    (v0Cut1 (.lt h₁ (.add h₂ .one))
      (v0Arith1 (.lt h₁ h₂) (.lt h₁ (.add h₂ .one)) rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (v0Cut1 (.lt h₂ (.add h₂ .one))
        (v0W (v0ArithTrue (.lt h₂ (.add h₂ .one)) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
          (by v0mem) (by v0mem))
        (v0W (instPred h₂ h₁ h₂) (by v0mem) (by v0mem))))

/-! ## Section 2: Unified Second-Order Sequent Calculi (`V⁰`, `VTC⁰`, `VNC¹`, `V¹`), Soundness, & `V¹ ⊢ MCV` -/

/-- Symmetry of `SameArithShapeEnv`. -/
theorem sameArithShapeEnv_symm' {C : List SigmaB0Form} :
    ∀ (φ₁ φ₂ : SigmaB0Form) (s₁ s₂ : Nat → NumTerm),
      SameArithShapeEnv C s₁ s₂ φ₁ φ₂ → SameArithShapeEnv C s₂ s₁ φ₂ φ₁ := by
  intro φ₁; induction φ₁ with
  | eq _ _ | le _ _ | lt _ _ =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact fun ρ L hC => (h ρ L hC).symm
  | mem _ _ =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact ⟨h.1.symm, fun ρ L hC => (h.2 ρ L hC).symm⟩
  | const _ =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact h.symm
  | neg _ ih =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact ih _ _ _ h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact ⟨ih1 _ _ _ h.1, ih2 _ _ _ h.2⟩
  | bAll _ _ _ ih | bEx _ _ _ ih =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact ⟨fun ρ L hC => (h.1 ρ L hC).symm, fun t => ih _ _ _ (h.2 t)⟩

/-- `SameArithShapeEnv` connecting `φ` under `updateEnv NumTerm.var x s` to `φ.substNum x s`. -/
theorem sameArithShapeEnv_to_substNum (x : Nat) (s : NumTerm) (φ : SigmaB0Form) :
    SameArithShapeEnv [] (updateEnv NumTerm.var x s) NumTerm.var φ (φ.substNum x s) :=
  sameArithShapeEnv_symm' (φ.substNum x s) φ NumTerm.var (updateEnv NumTerm.var x s)
    (sameArithShapeEnv_substNum_left x s φ φ (updateEnv NumTerm.var x s)
      (sameArithShapeEnv_self [] φ (updateEnv NumTerm.var x s) (updateEnv NumTerm.var x s)
        fun _ _ _ _ _ => rfl))

/-- Structural `SameArithShapeEnv` lifting across arbitrary `PropSchema` templates. -/
theorem sameArithShapeEnv_propSchema (C : List SigmaB0Form) (s₁ s₂ : Nat → NumTerm)
    (env₁ env₂ : Nat → SigmaB0Form)
    (hatom : ∀ i, SameArithShapeEnv C s₁ s₂ (env₁ i) (env₂ i)) :
    ∀ p : PropSchema, SameArithShapeEnv C s₁ s₂ (p.toSigmaB0 env₁) (p.toSigmaB0 env₂)
  | .const _ => rfl
  | .atom i => hatom i
  | .neg a => sameArithShapeEnv_propSchema C s₁ s₂ env₁ env₂ hatom a
  | .and a b | .or a b | .imp a b =>
      ⟨sameArithShapeEnv_propSchema C s₁ s₂ env₁ env₂ hatom a,
       sameArithShapeEnv_propSchema C s₁ s₂ env₁ env₂ hatom b⟩
  | .iff a b =>
      let ha := sameArithShapeEnv_propSchema C s₁ s₂ env₁ env₂ hatom a
      let hb := sameArithShapeEnv_propSchema C s₁ s₂ env₁ env₂ hatom b
      ⟨⟨ha, hb⟩, ⟨hb, ha⟩⟩
  | .xorS a b =>
      let ha := sameArithShapeEnv_propSchema C s₁ s₂ env₁ env₂ hatom a
      let hb := sameArithShapeEnv_propSchema C s₁ s₂ env₁ env₂ hatom b
      ⟨⟨ha, hb⟩, ⟨ha, hb⟩⟩
  | .majS a b c =>
      let ha := sameArithShapeEnv_propSchema C s₁ s₂ env₁ env₂ hatom a
      let hb := sameArithShapeEnv_propSchema C s₁ s₂ env₁ env₂ hatom b
      let hc := sameArithShapeEnv_propSchema C s₁ s₂ env₁ env₂ hatom c
      ⟨⟨ha, hb⟩, ⟨⟨⟨ha, hb⟩, ⟨ha, hb⟩⟩, hc⟩⟩

private theorem numTermRenameStr_maxVar (Y Z : Nat) :
    ∀ t : NumTerm, (numTermRenameStr Y Z t).maxVar = t.maxVar
  | .var _ | .zero | .one => rfl
  | .len X => by dsimp only [numTermRenameStr]; by_cases h : X = Y <;> simp [NumTerm.maxVar]
  | .add a b | .mul a b => by
      dsimp only [numTermRenameStr, NumTerm.maxVar]; rw [numTermRenameStr_maxVar, numTermRenameStr_maxVar]

private theorem sigmaB0RenameStr_maxVar (Y Z : Nat) :
    ∀ φ : SigmaB0Form, (sigmaB0RenameStr Y Z φ).maxVar = φ.maxVar
  | .eq a b | .le a b | .lt a b => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]; rw [numTermRenameStr_maxVar, numTermRenameStr_maxVar]
  | .mem a X => by
      dsimp only [sigmaB0RenameStr]; by_cases h : X = Y <;> simp [SigmaB0Form.maxVar, numTermRenameStr_maxVar]
  | .const _ => rfl
  | .neg a => sigmaB0RenameStr_maxVar Y Z a
  | .and a b | .or a b => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]; rw [sigmaB0RenameStr_maxVar, sigmaB0RenameStr_maxVar]
  | .bAll _ b a | .bEx _ b a => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]; rw [numTermRenameStr_maxVar, sigmaB0RenameStr_maxVar]

private theorem numTermRenameStr_mapVar (Y Z : Nat) (m : Nat → Nat) :
    ∀ t : NumTerm, numTermRenameStr Y Z (t.mapVar m) = (numTermRenameStr Y Z t).mapVar m
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      dsimp only [NumTerm.mapVar, numTermRenameStr]
      rw [numTermRenameStr_mapVar Y Z m a, numTermRenameStr_mapVar Y Z m b]

private theorem sigmaB0RenameStr_freshen (Y Z : Nat) :
    ∀ (φ : SigmaB0Form) (m : Nat → Nat) (next : Nat),
      ((sigmaB0RenameStr Y Z φ).freshen m next).1 = sigmaB0RenameStr Y Z (φ.freshen m next).1 ∧
      ((sigmaB0RenameStr Y Z φ).freshen m next).2 = (φ.freshen m next).2
  | .eq a b, m, next | .le a b, m, next | .lt a b, m, next =>
      ⟨by
        dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
        rw [numTermRenameStr_mapVar, numTermRenameStr_mapVar], rfl⟩
  | .mem a _, m, next =>
      ⟨by dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]; rw [numTermRenameStr_mapVar], rfl⟩
  | .const _, _, _ => ⟨rfl, rfl⟩
  | .neg a, m, next => by
      have ih := sigmaB0RenameStr_freshen Y Z a m next
      exact ⟨by dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]; rw [ih.1], ih.2⟩
  | .and a b, m, next | .or a b, m, next => by
      have iha := sigmaB0RenameStr_freshen Y Z a m next
      have ihb := sigmaB0RenameStr_freshen Y Z b m (a.freshen m next).2
      exact ⟨by dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]; rw [iha.1, iha.2, ihb.1],
             by dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]; rw [iha.2, ihb.2]⟩
  | .bAll y b a, m, next | .bEx y b a, m, next => by
      have iha := sigmaB0RenameStr_freshen Y Z a (updateEnv m y next) (next + 1)
      exact ⟨by dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]; rw [numTermRenameStr_mapVar, iha.1], iha.2⟩

private theorem numTermRenameStr_substNum (Y Z x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, numTermRenameStr Y Z (t.substNum x s) =
      (numTermRenameStr Y Z t).substNum x (numTermRenameStr Y Z s)
  | .var y => by dsimp only [NumTerm.substNum, numTermRenameStr]; by_cases h : y = x <;> simp [h, numTermRenameStr]
  | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      dsimp only [NumTerm.substNum, numTermRenameStr]
      rw [numTermRenameStr_substNum Y Z x s a, numTermRenameStr_substNum Y Z x s b]

private theorem sigmaB0RenameStr_substNumRaw (Y Z x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, sigmaB0RenameStr Y Z (φ.substNumRaw x s) =
      (sigmaB0RenameStr Y Z φ).substNumRaw x (numTermRenameStr Y Z s)
  | .eq a b | .le a b | .lt a b => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr]
      rw [numTermRenameStr_substNum, numTermRenameStr_substNum]
  | .mem a X => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr]
      by_cases h : X = Y <;> simp [h, numTermRenameStr_substNum]
  | .const _ => rfl
  | .neg a => by dsimp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr]; rw [sigmaB0RenameStr_substNumRaw]
  | .and a b | .or a b => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_substNumRaw, sigmaB0RenameStr_substNumRaw]
  | .bAll y b a | .bEx y b a => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr]
      rw [numTermRenameStr_substNum]
      by_cases h : y = x <;> simp [h, sigmaB0RenameStr_substNumRaw]

/-- String-variable renaming commutes with capture-free numeric substitution `SigmaB0Form.substNum`. -/
theorem sigmaB0RenameStr_substNum (Y Z x : Nat) (s : NumTerm) (φ : SigmaB0Form) :
    sigmaB0RenameStr Y Z (φ.substNum x s) =
      (sigmaB0RenameStr Y Z φ).substNum x (numTermRenameStr Y Z s) := by
  dsimp only [SigmaB0Form.substNum]
  rw [sigmaB0RenameStr_maxVar, numTermRenameStr_maxVar, sigmaB0RenameStr_substNumRaw,
    (sigmaB0RenameStr_freshen Y Z φ id _).1]

/-- Renaming a string variable to itself is the identity on `NumTerm`. -/
theorem numTermRenameStr_self (Y : Nat) : ∀ t : NumTerm, numTermRenameStr Y Y t = t
  | .var _ | .zero | .one => rfl
  | .len X => by dsimp only [numTermRenameStr]; by_cases h : X = Y <;> simp [h]
  | .add t₁ t₂ | .mul t₁ t₂ => by
      dsimp only [numTermRenameStr]; rw [numTermRenameStr_self Y t₁, numTermRenameStr_self Y t₂]

/-- Renaming a string variable to itself is the identity on `SigmaB0Form`. -/
theorem sigmaB0RenameStr_self (Y : Nat) : ∀ φ : SigmaB0Form, sigmaB0RenameStr Y Y φ = φ
  | .eq _ _ | .le _ _ | .lt _ _ => by
      dsimp only [sigmaB0RenameStr]; rw [numTermRenameStr_self, numTermRenameStr_self]
  | .mem _ X => by dsimp only [sigmaB0RenameStr]; rw [numTermRenameStr_self]; by_cases h : X = Y <;> simp [h]
  | .const _ => rfl
  | .neg _ => by dsimp only [sigmaB0RenameStr]; rw [sigmaB0RenameStr_self]
  | .and _ _ | .or _ _ => by dsimp only [sigmaB0RenameStr]; rw [sigmaB0RenameStr_self, sigmaB0RenameStr_self]
  | .bAll _ _ _ | .bEx _ _ _ => by dsimp only [sigmaB0RenameStr]; rw [numTermRenameStr_self, sigmaB0RenameStr_self]

/-- Renaming an unused string variable `Y` is the identity on `NumTerm`. -/
theorem numTermRenameStr_unused (Y Z : Nat) :
    ∀ t : NumTerm, t.hasStrVar Y = false → numTermRenameStr Y Z t = t
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len X, h => by
      dsimp only [NumTerm.hasStrVar] at h
      have hne : X ≠ Y := by intro heq; subst heq; simp at h
      simp [numTermRenameStr, hne]
  | .add t₁ t₂, h | .mul t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [numTermRenameStr]
      rw [numTermRenameStr_unused Y Z t₁ h.1, numTermRenameStr_unused Y Z t₂ h.2]

/-- Renaming an unused string variable `Y` is the identity on `SigmaB0Form`. -/
theorem sigmaB0RenameStr_unused (Y Z : Nat) :
    ∀ φ : SigmaB0Form, φ.hasStrVar Y = false → sigmaB0RenameStr Y Z φ = φ
  | .eq t₁ t₂, h | .le t₁ t₂, h | .lt t₁ t₂, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [numTermRenameStr_unused Y Z t₁ h.1, numTermRenameStr_unused Y Z t₂ h.2]
  | .mem t X, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      have hne : X ≠ Y := by intro heq; subst heq; simp at h
      dsimp only [sigmaB0RenameStr]; rw [numTermRenameStr_unused Y Z t h.1]; simp [hne]
  | .const _, _ => rfl
  | .neg φ, h => by dsimp only [sigmaB0RenameStr]; rw [sigmaB0RenameStr_unused Y Z φ h]
  | .and φ₁ φ₂, h | .or φ₁ φ₂, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [sigmaB0RenameStr_unused Y Z φ₁ h.1, sigmaB0RenameStr_unused Y Z φ₂ h.2]
  | .bAll _ b φ, h | .bEx _ b φ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [numTermRenameStr_unused Y Z b h.1, sigmaB0RenameStr_unused Y Z φ h.2]

/-- Evaluating `sigmaB0RenameStr Y Z φ` under `updateEnv σ Z w` matches evaluating `φ` under
`updateEnv σ Y w` whenever `Z = Y` or `Z` does not occur in `φ`. -/
theorem satSigmaB0_renameStr_update (Y Z : Nat) (w : Word) (φ : SigmaB0Form)
    (hZ : Z = Y ∨ φ.hasStrVar Z = false) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ (updateEnv σ Z w) (sigmaB0RenameStr Y Z φ) =
      satSigmaB0 ρ (updateEnv σ Y w) φ := by
  rcases hZ with rfl | hZ
  · rw [sigmaB0RenameStr_self]
  · rw [satSigmaB0_renameStr Y Z (updateEnv σ Z w) φ ρ, updateEnv_same]
    by_cases hZY : Z = Y
    · subst hZY
      have heq : updateEnv (updateEnv σ Z w) Z w = updateEnv σ Z w := by
        funext U; by_cases hU : U = Z <;> simp [updateEnv, hU]
      rw [heq]
    · have hswap : updateEnv (updateEnv σ Z w) Y w = updateEnv (updateEnv σ Y w) Z w := by
        funext U
        by_cases hUY : U = Y
        · subst hUY; rw [updateEnv_same, updateEnv_ne _ _ (Ne.symm hZY), updateEnv_same]
        · by_cases hUZ : U = Z
          · subst hUZ; rw [updateEnv_ne _ _ hZY, updateEnv_same, updateEnv_same]
          · rw [updateEnv_ne _ _ hUY, updateEnv_ne _ _ hUZ, updateEnv_ne _ _ hUZ, updateEnv_ne _ _ hUY]
      rw [hswap, satSigmaB0_updateStr_unused Z w (updateEnv σ Y w) φ ρ hZ]

/-- Maximum numeric variable index appearing in a `Σ^B_1` formula. -/
def sigmaB1MaxNumVar : SigmaB1Form → Nat
  | .s0 φ => φ.maxVar
  | .bExStr _ t φ => max t.maxVar φ.maxVar

/-- Standard two-sorted semantics of a `Σ^B_1` formula (`SigmaB1Form`). -/
def satSigmaB1 (ρ : Nat → Nat) (σ : Nat → Word) : SigmaB1Form → Prop
  | .s0 φ => satSigmaB0 ρ σ φ = true
  | .bExStr Y t φ => ∃ w : Word, w.length = t.eval ρ σ ∧ satSigmaB0 ρ (updateEnv σ Y w) φ = true

/-- Standard two-sorted sequent validity for `L; Γ ⊢ Δ` (`satSigmaB1Sequent`). -/
def satSigmaB1Sequent (ρ : Nat → Nat) (σ : Nat → Word)
    (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form) : Prop :=
  (∀ p ∈ L, (σ p.1).length = p.2.eval ρ σ) →
  (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
  ∃ δ ∈ Δ, satSigmaB1 ρ σ δ

/-- Updating a string variable `Z` unused in `δ` preserves `satSigmaB1`. -/
theorem satSigmaB1_updateStr_unused (Z : Nat) (w : Word) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ δ : SigmaB1Form, δ.hasStrVar Z = false →
      (satSigmaB1 ρ (updateEnv σ Z w) δ ↔ satSigmaB1 ρ σ δ)
  | .s0 φ, h => by dsimp only [satSigmaB1]; rw [satSigmaB0_updateStr_unused Z w σ φ ρ h]
  | .bExStr Y t φ, h => by
      dsimp only [SigmaB1Form.hasStrVar] at h
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      rcases h with ⟨⟨hYZ, htZ⟩, hφZ⟩
      dsimp only [satSigmaB1]
      rw [numTerm_eval_updateStr_unused Z w ρ σ t htZ]
      refine exists_congr fun u => and_congr_right fun _ => ?_
      have hswap : updateEnv (updateEnv σ Z w) Y u = updateEnv (updateEnv σ Y u) Z w := by
        funext U
        by_cases hUY : U = Y
        · subst hUY; rw [updateEnv_same, updateEnv_ne _ _ hYZ, updateEnv_same]
        · by_cases hUZ : U = Z
          · subst hUZ; rw [updateEnv_ne _ _ (Ne.symm hYZ), updateEnv_same, updateEnv_same]
          · rw [updateEnv_ne _ _ hUY, updateEnv_ne _ _ hUZ, updateEnv_ne _ _ hUZ, updateEnv_ne _ _ hUY]
      rw [hswap, satSigmaB0_updateStr_unused Z w (updateEnv σ Y u) φ ρ hφZ]

/-- Numeric environment congruence for `satSigmaB1` when `ρ₁` and `ρ₂` agree up to `sigmaB1MaxNumVar δ`. -/
theorem satSigmaB1_congr_num (ρ₁ ρ₂ : Nat → Nat) (σ : Nat → Word) :
    ∀ δ : SigmaB1Form, (∀ y ≤ sigmaB1MaxNumVar δ, ρ₁ y = ρ₂ y) →
      (satSigmaB1 ρ₁ σ δ ↔ satSigmaB1 ρ₂ σ δ)
  | .s0 φ, h => by dsimp only [satSigmaB1]; rw [satSigmaB0_congr_env σ φ ρ₁ ρ₂ h]
  | .bExStr Y t φ, h => by
      dsimp only [satSigmaB1, sigmaB1MaxNumVar] at h ⊢
      have ht : t.eval ρ₁ σ = t.eval ρ₂ σ :=
        numTerm_evalLen_congr ρ₁ ρ₂ _ t fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))
      rw [ht]
      refine exists_congr fun u => and_congr_right fun _ => ?_
      rw [satSigmaB0_congr_env (updateEnv σ Y u) φ ρ₁ ρ₂ fun y hy =>
        h y (Nat.le_trans hy (Nat.le_max_right _ _))]

/-- The four classic Cook–Nguyen (2010) second-order bounded-arithmetic theories. -/
inductive BoundArithTheory : Type where
  | v0
  | vtc0
  | vnc1
  | v1
  deriving DecidableEq, Repr

/-- Unified two-sorted `Σ^B_1` sequent calculus `SecondOrderProof T L Γ Δ` parameterized by the
Cook–Nguyen theory `T ∈ {V⁰, VTC⁰, VNC¹, V¹}`:
- `V⁰`: `2-BASIC` + `Σ^B_0`-`IND` (`ofV0`, `ofV0Ext`) + `Σ^B_0`-`COMP` (`comp`).
- `VTC⁰`: `V⁰` + `NUMONES` (`numOnesAx`).
- `VNC¹`: `V⁰` + balanced binary-tree Boolean formula value `BFV` (`bfvAx`).
- `V¹`: `V⁰` + `Σ^B_1`-`IND` (`indSigmaB1`, from which `MCV` is derived syntactically). -/
inductive SecondOrderProof (T : BoundArithTheory) :
    List (Nat × NumTerm) → List SigmaB0Form → List SigmaB1Form → Type where
  | ofV0 {L : List (Nat × NumTerm)} {Γ Δ : List SigmaB0Form} :
      V0Proof Γ Δ → SecondOrderProof T L Γ (Δ.map .s0)
  | ofV0Ext {L : List (Nat × NumTerm)} {Γ Δ : List SigmaB0Form} :
      V0ExtProof Γ Δ → SecondOrderProof T L Γ (Δ.map .s0)
  | lenAx {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
      (X : Nat) (t : NumTerm) (hL : (X, t) ∈ L) :
      SecondOrderProof T L Γ (.s0 (.eq (.len X) t) :: Δ)
  | weakLen {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
      (p : Nat × NumTerm) :
      SecondOrderProof T L Γ Δ → SecondOrderProof T (p :: L) Γ Δ
  | weakL {L Γ Δ} (φ : SigmaB0Form) :
      SecondOrderProof T L Γ Δ → SecondOrderProof T L (φ :: Γ) Δ
  | weakR {L Γ Δ} (δ : SigmaB1Form) :
      SecondOrderProof T L Γ Δ → SecondOrderProof T L Γ (δ :: Δ)
  | contrL {L Γ Δ} (φ : SigmaB0Form) :
      SecondOrderProof T L (φ :: φ :: Γ) Δ → SecondOrderProof T L (φ :: Γ) Δ
  | contrR {L Γ Δ} (δ : SigmaB1Form) :
      SecondOrderProof T L Γ (δ :: δ :: Δ) → SecondOrderProof T L Γ (δ :: Δ)
  | exchL {L Γ₁ Γ₂ Δ} (φ ψ : SigmaB0Form) :
      SecondOrderProof T L (Γ₁ ++ φ :: ψ :: Γ₂) Δ → SecondOrderProof T L (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {L Γ Δ₁ Δ₂} (δ₁ δ₂ : SigmaB1Form) :
      SecondOrderProof T L Γ (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) → SecondOrderProof T L Γ (Δ₁ ++ δ₂ :: δ₁ :: Δ₂)
  | exStrR {L Γ Δ} (Y : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (F : SigmaB0StrDef) (hlen : F.lenTerm = t) :
      SecondOrderProof T L Γ (.s0 (φ.substStr Y F) :: Δ) →
      SecondOrderProof T L Γ (.bExStr Y t φ :: Δ)
  | exStrRename {L Γ Δ} (Y Z : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (hL : (Z, t) ∈ L) :
      SecondOrderProof T L Γ (.s0 (sigmaB0RenameStr Y Z φ) :: Δ) →
      SecondOrderProof T L Γ (.bExStr Y t φ :: Δ)
  | comp {L Γ Δ} (Y : Nat) (t : NumTerm) (ψ : SigmaB0Form) (x : Nat)
      (hx : t.maxVar < x) (hY_t : t.hasStrVar Y = false) (hY_ψ : ψ.hasStrVar Y = false) :
      SecondOrderProof T L Γ (.bExStr Y t (.bAll x t (.iff (.mem (.var x) Y) ψ)) :: Δ)
  | cutSigmaB0 {L Γ Δ} (φ : SigmaB0Form) :
      SecondOrderProof T L Γ (.s0 φ :: Δ) →
      SecondOrderProof T L (φ :: Γ) Δ →
      SecondOrderProof T L Γ Δ
  | cutSigmaB1 {L Γ Δ} (Y Z : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (hZ_L : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
      (hZ_t : t.hasStrVar Z = false)
      (hZ_Γ : ∀ γ ∈ Γ, γ.hasStrVar Z = false)
      (hZ_Δ : ∀ δ ∈ Δ, δ.hasStrVar Z = false)
      (hZ_φ : Z = Y ∨ φ.hasStrVar Z = false) :
      SecondOrderProof T L Γ (.bExStr Y t φ :: Δ) →
      SecondOrderProof T ((Z, t) :: L) (sigmaB0RenameStr Y Z φ :: Γ) Δ →
      SecondOrderProof T L Γ Δ
  | numOnesAx {L Γ Δ} (hT : T = .vtc0) (X Y : Nat) (nTerm wTerm : NumTerm)
      (hY_X : Y ≠ X) (hY_n : nTerm.hasStrVar Y = false) (hY_w : wTerm.hasStrVar Y = false) :
      SecondOrderProof T L Γ (.bExStr Y (.mul (.add nTerm .one) wTerm) (numOnesForm X Y nTerm wTerm) :: Δ)
  | bfvAx {L Γ Δ} (hT : T = .vnc1) (spec : BFVSpec) (Y : Nat) (hY : spec.hasStrVar Y = false) :
      SecondOrderProof T L Γ (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ)
  | indSigmaB1 {L Γ Δ} (hT : T = .v1) (x : Nat) (boundTerm lenTerm : NumTerm) (Y Z : Nat) (φ : SigmaB0Form)
      (hx_L : ∀ p ∈ L, p.2.maxVar < x) (hx_Γ : ∀ γ ∈ Γ, γ.maxVar < x)
      (hx_Δ : ∀ δ ∈ Δ, sigmaB1MaxNumVar δ < x) (hx_b : boundTerm.maxVar < x) (hx_len : lenTerm.maxVar < x)
      (hZ_L : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
      (hZ_b : boundTerm.hasStrVar Z = false) (hZ_len : lenTerm.hasStrVar Z = false)
      (hZ_Γ : ∀ γ ∈ Γ, γ.hasStrVar Z = false) (hZ_Δ : ∀ δ ∈ Δ, δ.hasStrVar Z = false)
      (hZ_φ : Z = Y ∨ φ.hasStrVar Z = false) (hY_b : boundTerm.hasStrVar Y = false) :
      SecondOrderProof T L Γ (.bExStr Y lenTerm (φ.substNum x .zero) :: Δ) →
      SecondOrderProof T ((Z, lenTerm) :: L)
        (.lt (.var x) boundTerm :: sigmaB0RenameStr Y Z φ :: Γ)
        (.bExStr Y lenTerm (φ.substNum x (.add (.var x) .one)) :: Δ) →
      SecondOrderProof T L Γ (.bExStr Y lenTerm (φ.substNum x boundTerm) :: Δ)

/-- Proof in `V⁰` inside the unified second-order sequent calculus. -/
abbrev V0CalcProof := SecondOrderProof .v0

/-- Proof in `VTC⁰ = V⁰ + NUMONES`. -/
abbrev VTC0Proof := SecondOrderProof .vtc0

/-- Proof in `VNC¹ = V⁰ + BFV`. -/
abbrev VNC1Proof := SecondOrderProof .vnc1

/-- Proof in `V¹ = V⁰ + Σ^B_1-IND`. -/
abbrev V1Proof := SecondOrderProof .v1

/-- Standard two-sorted soundness of `SecondOrderProof T` for all four theories
`T ∈ {V⁰, VTC⁰, VNC¹, V¹}`. -/
theorem secondOrderProof_sound {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} (π : SecondOrderProof T L Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word), satSigmaB1Sequent ρ σ L Γ Δ := by
  induction π with
  | ofV0 π₀ =>
      intro ρ σ _ hΓ
      obtain ⟨φ, hφ, hsat⟩ := v0Proof_sound π₀ ρ σ hΓ
      exact ⟨.s0 φ, List.mem_map_of_mem hφ, hsat⟩
  | ofV0Ext π₀ =>
      intro ρ σ _ hΓ
      obtain ⟨φ, hφ, hsat⟩ := v0ExtProof_sound π₀ ρ σ hΓ
      exact ⟨.s0 φ, List.mem_map_of_mem hφ, hsat⟩
  | lenAx X t hL =>
      intro ρ σ hLen _
      exact ⟨.s0 (.eq (.len X) t), List.mem_cons_self, by
        dsimp only [satSigmaB1, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
        exact decide_eq_true (hLen (X, t) hL)⟩
  | weakLen _ _ ih =>
      exact fun ρ σ hLen hΓ => ih ρ σ (fun p hp => hLen p (List.mem_cons_of_mem _ hp)) hΓ
  | weakL _ _ ih =>
      exact fun ρ σ hLen hΓ => ih ρ σ hLen (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
  | weakR _ _ ih =>
      exact fun ρ σ hLen hΓ =>
        let ⟨δ, hδ, hsat⟩ := ih ρ σ hLen hΓ; ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩
  | contrL _ _ ih =>
      exact fun ρ σ hLen hΓ => ih ρ σ hLen fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · exact hΓ γ List.mem_cons_self
        · exact hΓ γ h1
  | contrR _ _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with rfl | h1
      · exact ⟨δ, List.mem_cons_self, hsat⟩
      · exact ⟨δ, h1, hsat⟩
  | exchL _ _ _ ih =>
      exact fun ρ σ hLen hΓ => ih ρ σ hLen fun γ hγ => hΓ γ (by
        simp only [List.mem_append, List.mem_cons] at hγ ⊢
        exact hγ.elim Or.inl fun h => h.elim (fun e => Or.inr (Or.inr (Or.inl e)))
          fun h => h.elim (fun e => Or.inr (Or.inl e)) (Or.inr ∘ Or.inr ∘ Or.inr))
  | exchR _ _ _ ih =>
      intro ρ σ hLen hΓ; obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hLen hΓ
      refine ⟨δ, ?_, hsat⟩; simp only [List.mem_append, List.mem_cons] at hδ ⊢
      exact hδ.elim Or.inl fun h => h.elim (fun e => Or.inr (Or.inr (Or.inl e)))
        fun h => h.elim (fun e => Or.inr (Or.inl e)) (Or.inr ∘ Or.inr ∘ Or.inr)
  | exStrR Y t φ F hlen _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with rfl | hrest
      · refine ⟨.bExStr Y t φ, List.mem_cons_self, F.eval ρ σ, ?_, ?_⟩
        · rw [SigmaB0StrDef.eval_length, hlen]
        · dsimp only [satSigmaB1] at hsat; rwa [satSigmaB0_substStr] at hsat
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hsat⟩
  | exStrRename Y Z t φ hL _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with rfl | hrest
      · refine ⟨.bExStr Y t φ, List.mem_cons_self, σ Z, hLen (Z, t) hL, ?_⟩
        dsimp only [satSigmaB1] at hsat
        rwa [satSigmaB0_renameStr] at hsat
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hsat⟩
  | comp Y t ψ x hx hY_t hY_ψ =>
      intro ρ σ _ _
      let w : Word := (List.range (t.eval ρ σ)).map fun i => satSigmaB0 (updateEnv ρ x i) σ ψ
      refine ⟨.bExStr Y t (.bAll x t (.iff (.mem (.var x) Y) ψ)), List.mem_cons_self, w, by simp [w], ?_⟩
      dsimp only [satSigmaB0]
      rw [numTerm_eval_updateStr_unused Y w ρ σ t hY_t]
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq]
      intro i hi
      dsimp only [satSigmaB0]
      simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
      rw [satSigmaB0_updateStr_unused Y w σ ψ (updateEnv ρ x i) hY_ψ]
      dsimp only [OracleCircuit.lookup, w]
      rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  | cutSigmaB0 φ _ _ ih₁ ih₂ =>
      intro ρ σ hLen hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih₁ ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact ih₂ ρ σ hLen fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | hrest'
          · exact hsat
          · exact hΓ γ hrest'
      · exact ⟨δ, hrest, hsat⟩
  | @cutSigmaB1 Lc Γc Δc Y Z t φ hZ_L hZ_t hZ_Γ hZ_Δ hZ_φ _ _ ih₁ ih₂ =>
      intro ρ σ hLen hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih₁ ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with rfl | hrest
      · obtain ⟨w, hwlen, hwsat⟩ := hsat
        let σ' := updateEnv σ Z w
        have hLen' : ∀ p ∈ (Z, t) :: Lc, (σ' p.1).length = p.2.eval ρ σ' := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · dsimp only [σ']; rw [updateEnv_same, numTerm_eval_updateStr_unused Z w ρ σ t hZ_t]; exact hwlen
          · obtain ⟨hne, hnu⟩ := hZ_L p hp'
            dsimp only [σ']; rw [updateEnv_ne _ _ hne, numTerm_eval_updateStr_unused Z w ρ σ p.2 hnu]
            exact hLen p hp'
        have hΓ' : ∀ γ ∈ sigmaB0RenameStr Y Z φ :: Γc, satSigmaB0 ρ σ' γ = true := by
          intro γ hγ
          rcases List.mem_cons.mp hγ with rfl | hγ'
          · rw [satSigmaB0_renameStr_update Y Z w φ hZ_φ ρ σ]; exact hwsat
          · rw [satSigmaB0_updateStr_unused Z w σ γ ρ (hZ_Γ γ hγ')]; exact hΓ γ hγ'
        obtain ⟨δ', hδ', hsat'⟩ := ih₂ ρ σ' hLen' hΓ'
        exact ⟨δ', hδ', (satSigmaB1_updateStr_unused Z w ρ σ δ' (hZ_Δ δ' hδ')).mp hsat'⟩
      · exact ⟨δ, hrest, hsat⟩
  | numOnesAx _ X Y nTerm wTerm hY_X hY_n hY_w =>
      intro ρ σ _ _
      refine ⟨.bExStr Y (.mul (.add nTerm .one) wTerm) (numOnesForm X Y nTerm wTerm),
        List.mem_cons_self, evalNumOnes (σ X) (nTerm.eval ρ σ) (wTerm.eval ρ σ), ?_, ?_⟩
      · rw [evalNumOnes_length]; rfl
      · exact sat_numOnesForm_evalNumOnes X Y nTerm wTerm (Ne.symm hY_X) hY_n hY_w ρ σ
  | bfvAx _ spec Y hY =>
      intro ρ σ _ _
      refine ⟨.bExStr Y spec.lenTerm (bfvForm spec Y), List.mem_cons_self,
        evalBFV spec ρ σ, evalBFV_length spec ρ σ, sat_bfvForm_evalBFV spec Y hY ρ σ⟩
  | @indSigmaB1 Lc Γc Δc _ x boundTerm lenTerm Y Z φ
      hx_L hx_Γ hx_Δ hx_b hx_len hZ_L hZ_b hZ_len hZ_Γ hZ_Δ hZ_φ hY_b _ _ ihB ihS =>
      intro ρ σ hLen hΓ
      let B := boundTerm.eval ρ σ
      have hstep : ∀ k ≤ B,
          (∃ w : Word, w.length = lenTerm.eval ρ σ ∧
            satSigmaB0 (updateEnv ρ x k) (updateEnv σ Y w) φ = true) ∨
          (∃ δ ∈ Δc, satSigmaB1 ρ σ δ) := by
        intro k hk
        induction k with
        | zero =>
            obtain ⟨δ, hδ, hsat⟩ := ihB ρ σ hLen hΓ
            rcases List.mem_cons.mp hδ with rfl | hrest
            · obtain ⟨w, hwlen, hwsat⟩ := hsat
              rw [satSigmaB0_substNum] at hwsat
              exact Or.inl ⟨w, hwlen, hwsat⟩
            · exact Or.inr ⟨δ, hrest, hsat⟩
        | succ k ihk =>
            rcases ihk (Nat.le_of_succ_le hk) with ⟨w, hwlen, hwsat⟩ | hΔ
            · let ρk := updateEnv ρ x k
              let σ' := updateEnv σ Z w
              have hLen' : ∀ p ∈ (Z, lenTerm) :: Lc, (σ' p.1).length = p.2.eval ρk σ' := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · dsimp only [σ']
                  rw [updateEnv_same, numTerm_eval_updateStr_unused Z w ρk σ lenTerm hZ_len]
                  change w.length = lenTerm.evalLen ρk (fun U => (σ U).length)
                  rw [evalLen_update_above lenTerm ρ _ x k hx_len]; exact hwlen
                · obtain ⟨hne, hnu⟩ := hZ_L p hp'
                  dsimp only [σ']
                  rw [updateEnv_ne _ _ hne, numTerm_eval_updateStr_unused Z w ρk σ p.2 hnu]
                  change (σ p.1).length = p.2.evalLen ρk (fun U => (σ U).length)
                  rw [evalLen_update_above p.2 ρ _ x k (hx_L p hp')]; exact hLen p hp'
              have hΓ' : ∀ γ ∈ .lt (.var x) boundTerm :: sigmaB0RenameStr Y Z φ :: Γc,
                  satSigmaB0 ρk σ' γ = true := by
                intro γ hγ
                rcases List.mem_cons.mp hγ with rfl | h1
                · dsimp only [satSigmaB0]
                  apply decide_eq_true
                  dsimp only [NumTerm.eval, NumTerm.evalLen, ρk, σ']
                  rw [updateEnv_same, evalLen_update_above boundTerm ρ _ x k hx_b]
                  have hbZ : boundTerm.evalLen ρ (fun U => (updateEnv σ Z w U).length) = B :=
                    numTerm_eval_updateStr_unused Z w ρ σ boundTerm hZ_b
                  rw [hbZ]; omega
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · rw [satSigmaB0_renameStr_update Y Z w φ hZ_φ ρk σ]; exact hwsat
                  · rw [satSigmaB0_updateStr_unused Z w σ γ ρk (hZ_Γ γ h2)]
                    rw [satSigmaB0_congr_env σ γ ρk ρ fun y hy =>
                      updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy (hx_Γ γ h2)))]
                    exact hΓ γ h2
              obtain ⟨δ, hδ, hsat⟩ := ihS ρk σ' hLen' hΓ'
              rcases List.mem_cons.mp hδ with rfl | hrest
              · obtain ⟨w', hw'len, hw'sat⟩ := hsat
                left
                rw [numTerm_eval_updateStr_unused Z w ρk σ lenTerm hZ_len] at hw'len
                change w'.length = lenTerm.evalLen ρk (fun U => (σ U).length) at hw'len
                rw [evalLen_update_above lenTerm ρ _ x k hx_len] at hw'len
                rw [satSigmaB0_substNum] at hw'sat
                have hupd : updateEnv ρk x ((NumTerm.add (.var x) .one).eval ρk (updateEnv σ' Y w')) =
                    updateEnv ρ x (k + 1) := by
                  funext y; by_cases hy : y = x
                  · subst hy; simp [ρk, NumTerm.eval, NumTerm.evalLen, updateEnv]
                  · simp [ρk, updateEnv, hy]
                rw [hupd] at hw'sat
                have hw'sat2 : satSigmaB0 (updateEnv ρ x (k + 1)) (updateEnv σ Y w') φ = true := by
                  rcases hZ_φ with rfl | hZφ
                  · have heq : updateEnv σ' Z w' = updateEnv σ Z w' := by
                      funext U; by_cases hU : U = Z <;> simp [σ', updateEnv, hU]
                    rwa [heq] at hw'sat
                  · by_cases hZY : Z = Y
                    · subst hZY
                      have heq : updateEnv σ' Z w' = updateEnv σ Z w' := by
                        funext U; by_cases hU : U = Z <;> simp [σ', updateEnv, hU]
                      rwa [heq] at hw'sat
                    · have hswap : updateEnv σ' Y w' = updateEnv (updateEnv σ Y w') Z w := by
                        funext U; by_cases hUY : U = Y
                        · subst hUY; rw [updateEnv_same, updateEnv_ne _ _ (Ne.symm hZY), updateEnv_same]
                        · by_cases hUZ : U = Z
                          · subst hUZ; simp [σ', updateEnv, hUY]
                          · simp [σ', updateEnv, hUY, hUZ]
                      rw [hswap, satSigmaB0_updateStr_unused Z w (updateEnv σ Y w') φ _ hZφ] at hw'sat
                      exact hw'sat
                exact ⟨w', hw'len, hw'sat2⟩
              · right
                have hsat1 := (satSigmaB1_updateStr_unused Z w ρk σ δ (hZ_Δ δ hrest)).mp hsat
                have hsat2 := (satSigmaB1_congr_num ρk ρ σ δ fun y hy =>
                  updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy (hx_Δ δ hrest)))).mp hsat1
                exact ⟨δ, hrest, hsat2⟩
            · exact Or.inr hΔ
      rcases hstep B (Nat.le_refl B) with ⟨w, hwlen, hwsat⟩ | ⟨δ, hδ, hsat⟩
      · refine ⟨.bExStr Y lenTerm (φ.substNum x boundTerm), List.mem_cons_self, w, hwlen, ?_⟩
        rw [satSigmaB0_substNum, numTerm_eval_updateStr_unused Y w ρ σ boundTerm hY_b]
        exact hwsat
      · exact ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩

/-- Standard two-sorted soundness of `V⁰` inside `SecondOrderProof`. -/
theorem v0_sound {L Γ Δ} (π : V0CalcProof L Γ Δ) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB1Sequent ρ σ L Γ Δ := secondOrderProof_sound π ρ σ

/-- Standard two-sorted soundness of `VTC⁰ = V⁰ + NUMONES`. -/
theorem vtc0_sound {L Γ Δ} (π : VTC0Proof L Γ Δ) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB1Sequent ρ σ L Γ Δ := secondOrderProof_sound π ρ σ

/-- Standard two-sorted soundness of `VNC¹ = V⁰ + BFV`. -/
theorem vnc1_sound {L Γ Δ} (π : VNC1Proof L Γ Δ) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB1Sequent ρ σ L Γ Δ := secondOrderProof_sound π ρ σ

/-- Standard two-sorted soundness of `V¹ = V⁰ + Σ^B_1-IND`. -/
theorem v1_sound {L Γ Δ} (π : V1Proof L Γ Δ) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB1Sequent ρ σ L Γ Δ := secondOrderProof_sound π ρ σ

/-- Prepends a list of length declarations to a `SecondOrderProof`. -/
def soWeakenLen {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    (L' : List (Nat × NumTerm)) → SecondOrderProof T L Γ Δ → SecondOrderProof T (L' ++ L) Γ Δ
  | [], π => π
  | p :: L', π => .weakLen p (soWeakenLen L' π)

/-- Prepends a list of `Σ^B_0` assumptions to a `SecondOrderProof`. -/
def soWeakenL {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    (Γ' : List SigmaB0Form) → SecondOrderProof T L Γ Δ → SecondOrderProof T L (Γ' ++ Γ) Δ
  | [], π => π
  | φ :: Γ', π => .weakL φ (soWeakenL Γ' π)

/-- Prepends a list of `Σ^B_1` succedents to a `SecondOrderProof`. -/
def soWeakenR {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    (Δ' : List SigmaB1Form) → SecondOrderProof T L Γ Δ → SecondOrderProof T L Γ (Δ' ++ Δ)
  | [], π => π
  | δ :: Δ', π => .weakR δ (soWeakenR Δ' π)

/-- Lifts a closed-context proof `SecondOrderProof T [] [] [δ]` to arbitrary `(L, Γ, δ :: Δ)`. -/
def soLiftSingleton {T : BoundArithTheory} {δ : SigmaB1Form}
    (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form)
    (π : SecondOrderProof T [] [] [δ]) : SecondOrderProof T L Γ (δ :: Δ) := by
  have h1 : SecondOrderProof T L Γ [δ] := by
    have a := soWeakenLen L π; rw [List.append_nil] at a
    have b := soWeakenL Γ a; rw [List.append_nil] at b
    exact b
  induction Δ with
  | nil => exact h1
  | cons d Δ ih => exact .exchR (Δ₁ := []) d δ (.weakR d ih)

/-- Lifts a `V0ExtProof Γ [φ]` to `SecondOrderProof T L Γ (.s0 φ :: Δ)`. -/
def soV0ExtSingle {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} {φ : SigmaB0Form}
    (π : V0ExtProof Γ [φ]) : SecondOrderProof T L Γ (.s0 φ :: Δ) := by
  have h0 : SecondOrderProof T L Γ [.s0 φ] := .ofV0Ext π
  induction Δ with
  | nil => exact h0
  | cons d Δ ih => exact .exchR (Δ₁ := []) d (.s0 φ) (.weakR d ih)

/-- Lifts a `V0ExtProof Γ []` (refutation) to `SecondOrderProof T L Γ Δ`. -/
def soV0ExtFalse {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : V0ExtProof Γ []) : SecondOrderProof T L Γ Δ := by
  have h0 : SecondOrderProof T L Γ [] := .ofV0Ext π
  have h1 := soWeakenR Δ h0; rw [List.append_nil] at h1; exact h1

/-- `V⁰` biconditional congruence for bounded existentials over the same bound `b`. -/
def v0BExIffCong {Γ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ₁ φ₂ : SigmaB0Form)
    (m₁ m₂ : Nat → SigmaB0Form)
    (hs₁ : ∀ z, max b.maxVar (max (max φ₁.maxVar φ₂.maxVar) (listMaxVar Γ)) < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var x (.var z)) NumTerm.var φ₁ (m₁ z))
    (hs₂ : ∀ z, max b.maxVar (max (max φ₁.maxVar φ₂.maxVar) (listMaxVar Γ)) < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var x (.var z)) NumTerm.var φ₂ (m₂ z))
    (hiff : ∀ z, max b.maxVar (max (max φ₁.maxVar φ₂.maxVar) (listMaxVar Γ)) < z →
      V0ExtProof (.lt (.var z) b :: Γ) [(m₁ z).iff (m₂ z)]) :
    V0ExtProof Γ [(SigmaB0Form.bEx x b φ₁).iff (.bEx x b φ₂)] := by
  refine .andR _ _ (v0ImpR _ _ ?_) (v0ImpR _ _ ?_)
  · refine v0BExElim x b φ₁ m₁
      (fun z hz => hs₁ z (by simp only [Nat.max_lt, SigmaB0Form.maxVar, listMaxVar] at hz; omega))
      (fun z hz => by
        have hz' : max b.maxVar (max (max φ₁.maxVar φ₂.maxVar) (listMaxVar Γ)) < z := by
          simp only [Nat.max_lt, SigmaB0Form.maxVar, listMaxVar] at hz; omega
        exact v0Cut1 ((m₁ z).iff (m₂ z)) (v0W (hiff z hz') (by v0mem) (by v0mem))
          (v0BExWit x b (.var z) φ₂ (m₂ z) (hs₂ z hz') (v0W (.ax (.lt (.var z) b)) (by v0mem) (by v0mem))
            (v0W (buildV0ExtTT (v0EnvOf [m₁ z, m₂ z]) 2 [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl)
              (by v0mem) (by v0mem))))
  · refine v0BExElim x b φ₂ m₂
      (fun z hz => hs₂ z (by simp only [Nat.max_lt, SigmaB0Form.maxVar, listMaxVar] at hz; omega))
      (fun z hz => by
        have hz' : max b.maxVar (max (max φ₁.maxVar φ₂.maxVar) (listMaxVar Γ)) < z := by
          simp only [Nat.max_lt, SigmaB0Form.maxVar, listMaxVar] at hz; omega
        exact v0Cut1 ((m₁ z).iff (m₂ z)) (v0W (hiff z hz') (by v0mem) (by v0mem))
          (v0BExWit x b (.var z) φ₁ (m₁ z) (hs₁ z hz') (v0W (.ax (.lt (.var z) b)) (by v0mem) (by v0mem))
            (v0W (buildV0ExtTT (v0EnvOf [m₁ z, m₂ z]) 2 [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl)
              (by v0mem) (by v0mem))))

/-- Maximum string variable index appearing in an `MCVSpec`. -/
def MCVSpec.maxStrVar (spec : MCVSpec) : Nat :=
  max (max (numTermMaxStrVar spec.nTerm) (max (sigmaB0MaxStrVar spec.isLeaf) (sigmaB0MaxStrVar spec.leaf)))
    (max (max (sigmaB0MaxStrVar spec.g0) (max (sigmaB0MaxStrVar spec.g1) (sigmaB0MaxStrVar spec.g2)))
      ((List.finRange 7).foldr (fun r acc => max (sigmaB0MaxStrVar (spec.sel r)) acc) 0))

/-- Any string variable strictly above `spec.maxStrVar` does not occur in `spec`. -/
theorem MCVSpec.hasStrVar_of_gt (spec : MCVSpec) {Y : Nat} (hY : spec.maxStrVar < Y) :
    spec.hasStrVar Y = false := by
  dsimp only [MCVSpec.maxStrVar] at hY
  dsimp only [MCVSpec.hasStrVar]
  simp only [Bool.or_eq_false_iff, List.any_eq_false]
  refine ⟨⟨⟨⟨⟨⟨numTerm_hasStrVar_of_gt spec.nTerm (by omega),
    sigmaB0_hasStrVar_of_gt spec.isLeaf (by omega)⟩,
    sigmaB0_hasStrVar_of_gt spec.leaf (by omega)⟩,
    sigmaB0_hasStrVar_of_gt spec.g0 (by omega)⟩,
    sigmaB0_hasStrVar_of_gt spec.g1 (by omega)⟩,
    sigmaB0_hasStrVar_of_gt spec.g2 (by omega)⟩, fun r hr => ?_⟩
  have hfold : ∀ (l : List (Fin 7)) (r : Fin 7), r ∈ l →
      sigmaB0MaxStrVar (spec.sel r) ≤ l.foldr (fun q acc => max (sigmaB0MaxStrVar (spec.sel q)) acc) 0 := by
    intro l; induction l with
    | nil => intro _ h; cases h
    | cons a l ih =>
        intro r hr; dsimp only [List.foldr]
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih r hr') (Nat.le_max_right _ _)
  have hrlt : sigmaB0MaxStrVar (spec.sel r) < Y :=
    Nat.lt_of_le_of_lt (hfold _ r hr) (by omega)
  rw [sigmaB0_hasStrVar_of_gt (spec.sel r) hrlt]; decide

private theorem MCVSpec.hasStrVar_parts (spec : MCVSpec) {Y : Nat} (hY : spec.hasStrVar Y = false) :
    spec.nTerm.hasStrVar Y = false ∧ spec.isLeaf.hasStrVar Y = false ∧
    spec.leaf.hasStrVar Y = false ∧ spec.g0.hasStrVar Y = false ∧
    spec.g1.hasStrVar Y = false ∧ spec.g2.hasStrVar Y = false ∧
    ∀ r : Fin 7, (spec.sel r).hasStrVar Y = false := by
  dsimp only [MCVSpec.hasStrVar] at hY
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hY
  exact ⟨hY.1.1.1.1.1.1, hY.1.1.1.1.1.2, hY.1.1.1.1.2, hY.1.1.1.2, hY.1.1.2, hY.1.2,
    fun r => Bool.eq_false_iff.mpr (hY.2 r (List.mem_finRange r))⟩

/-- Capture-free numeric substitution preserves non-occurrence of a string variable `Z`. -/
theorem sigmaB0Form_hasStrVar_substNum (Z x : Nat) (s : NumTerm) (φ : SigmaB0Form)
    (hφ : φ.hasStrVar Z = false) (hs : s.hasStrVar Z = false) :
    (φ.substNum x s).hasStrVar Z = false := by
  have hr : ∀ (m : Nat → Nat) (t : NumTerm), t.hasStrVar Z = false → (t.mapVar m).hasStrVar Z = false := by
    intro m t; induction t with
    | var _ | zero | one | len _ => exact id
    | add _ _ iha ihb | mul _ _ iha ihb =>
        intro ht; simp only [NumTerm.mapVar, NumTerm.hasStrVar, Bool.or_eq_false_iff] at ht ⊢
        exact ⟨iha ht.1, ihb ht.2⟩
  have hf : ∀ (ψ : SigmaB0Form) (m : Nat → Nat) (next : Nat),
      ψ.hasStrVar Z = false → (ψ.freshen m next).1.hasStrVar Z = false := by
    intro ψ; induction ψ with
    | eq a b | le a b | lt a b =>
        intro m _ h; simp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h ⊢
        exact ⟨hr m a h.1, hr m b h.2⟩
    | mem a _ =>
        intro m _ h; simp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h ⊢
        exact ⟨hr m a h.1, h.2⟩
    | const _ => intro _ _ _; rfl
    | neg _ ih => intro m next h; exact ih m next h
    | and a _ iha ihb | or a _ iha ihb =>
        intro m next h; simp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h ⊢
        exact ⟨iha m next h.1, ihb m (a.freshen m next).2 h.2⟩
    | bAll y b _ ih | bEx y b _ ih =>
        intro m next h; simp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h ⊢
        exact ⟨hr m b h.1, ih (updateEnv m y next) (next + 1) h.2⟩
  have hts : ∀ t : NumTerm, t.hasStrVar Z = false → (t.substNum x s).hasStrVar Z = false := by
    intro t; induction t with
    | var y => intro _; dsimp only [NumTerm.substNum]; by_cases hy : y = x <;> simp [hy, hs, NumTerm.hasStrVar]
    | zero | one | len _ => exact id
    | add _ _ iha ihb | mul _ _ iha ihb =>
        intro ht; simp only [NumTerm.substNum, NumTerm.hasStrVar, Bool.or_eq_false_iff] at ht ⊢
        exact ⟨iha ht.1, ihb ht.2⟩
  have hraw : ∀ ψ : SigmaB0Form, ψ.hasStrVar Z = false → (ψ.substNumRaw x s).hasStrVar Z = false := by
    intro ψ; induction ψ with
    | eq a b | le a b | lt a b =>
        intro h; simp only [SigmaB0Form.substNumRaw, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h ⊢
        exact ⟨hts a h.1, hts b h.2⟩
    | mem a _ =>
        intro h; simp only [SigmaB0Form.substNumRaw, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h ⊢
        exact ⟨hts a h.1, h.2⟩
    | const _ => intro _; rfl
    | neg _ ih => exact ih
    | and _ _ iha ihb | or _ _ iha ihb =>
        intro h; simp only [SigmaB0Form.substNumRaw, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h ⊢
        exact ⟨iha h.1, ihb h.2⟩
    | bAll y b _ ih | bEx y b _ ih =>
        intro h; simp only [SigmaB0Form.substNumRaw, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h ⊢
        exact ⟨hts b h.1, by by_cases hy : y = x <;> simp [hy, h.2, ih h.2]⟩
  exact hraw _ (hf φ id _ hφ)

private theorem mcvTapForm_hasStrVar (spec : MCVSpec) (W Z : Nat) (r : Fin 7)
    (hZ : spec.hasStrVar Z = false) (hne : W ≠ Z) : (mcvTapForm spec W r).hasStrVar Z = false := by
  have hp := MCVSpec.hasStrVar_parts spec hZ
  have hsel := hp.2.2.2.2.2.2 r
  dsimp only [mcvTapForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  have hsub := sigmaB0Form_hasStrVar_substNum Z spec.dVar
    (.var (max (max spec.iVar spec.dVar) (spec.sel r).maxVar + 1)) (spec.sel r) hsel rfl
  rw [hsel, hsub]; simp [hne]

private theorem mcvNodeForm_hasStrVar (spec : MCVSpec) (W Z : Nat)
    (hZ : spec.hasStrVar Z = false) (hne : W ≠ Z) : (mcvNodeForm spec W).hasStrVar Z = false := by
  have hp := MCVSpec.hasStrVar_parts spec hZ
  dsimp only [mcvNodeForm, SigmaB0Form.hasStrVar]
  rw [hp.2.1, hp.2.2.1, bfvGateForm_hasStrVar Z _ _ _ _ _ _ _ _ _ _
    ⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
     mcvTapForm_hasStrVar spec W Z 0 hZ hne, mcvTapForm_hasStrVar spec W Z 1 hZ hne,
     mcvTapForm_hasStrVar spec W Z 2 hZ hne, mcvTapForm_hasStrVar spec W Z 3 hZ hne,
     mcvTapForm_hasStrVar spec W Z 4 hZ hne, mcvTapForm_hasStrVar spec W Z 5 hZ hne,
     mcvTapForm_hasStrVar spec W Z 6 hZ hne⟩]
  rfl

private theorem sigmaB0RenameStr_propSchema (Y Z : Nat) (env : Nat → SigmaB0Form) :
    ∀ p : PropSchema, sigmaB0RenameStr Y Z (p.toSigmaB0 env) =
      p.toSigmaB0 (fun i => sigmaB0RenameStr Y Z (env i))
  | .const _ => rfl
  | .atom _ => rfl
  | .neg a => by dsimp only [PropSchema.toSigmaB0, sigmaB0RenameStr]; rw [sigmaB0RenameStr_propSchema Y Z env a]
  | .and a b | .or a b => by
      dsimp only [PropSchema.toSigmaB0, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_propSchema Y Z env a, sigmaB0RenameStr_propSchema Y Z env b]
  | .imp a b => by
      dsimp only [PropSchema.toSigmaB0, SigmaB0Form.imp, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_propSchema Y Z env a, sigmaB0RenameStr_propSchema Y Z env b]
  | .iff a b => by
      dsimp only [PropSchema.toSigmaB0, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_propSchema Y Z env a, sigmaB0RenameStr_propSchema Y Z env b]
  | .xorS a b => by
      dsimp only [PropSchema.toSigmaB0, SigmaB0Form.xorForm, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_propSchema Y Z env a, sigmaB0RenameStr_propSchema Y Z env b]
  | .majS a b c => by
      dsimp only [PropSchema.toSigmaB0, majForm, SigmaB0Form.xorForm, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_propSchema Y Z env a, sigmaB0RenameStr_propSchema Y Z env b,
        sigmaB0RenameStr_propSchema Y Z env c]

private theorem sigmaB0RenameStr_mcvNodeForm (spec : MCVSpec) (Y Z : Nat)
    (hY : spec.hasStrVar Y = false) :
    sigmaB0RenameStr Y Z (mcvNodeForm spec Y) = mcvNodeForm spec Z := by
  have hp := MCVSpec.hasStrVar_parts spec hY
  have htap : ∀ r : Fin 7, sigmaB0RenameStr Y Z (mcvTapForm spec Y r) = mcvTapForm spec Z r := fun r => by
    have hsel := hp.2.2.2.2.2.2 r
    have hsub : ((spec.sel r).substNum spec.dVar
        (.var (max (max spec.iVar spec.dVar) (spec.sel r).maxVar + 1))).hasStrVar Y = false := by
      have ht := mcvTapForm_hasStrVar spec (Y + 1) Y r hY (by omega)
      dsimp only [mcvTapForm, SigmaB0Form.hasStrVar] at ht
      simp only [Bool.or_eq_false_iff] at ht; exact ht.2.2.1.2
    dsimp only [mcvTapForm, sigmaB0RenameStr, numTermRenameStr]
    rw [sigmaB0RenameStr_unused Y Z (spec.sel r) hsel, sigmaB0RenameStr_unused Y Z _ hsub]
    simp
  dsimp only [mcvNodeForm, bfvGateForm, sigmaB0RenameStr]
  rw [sigmaB0RenameStr_unused Y Z spec.isLeaf hp.2.1,
    sigmaB0RenameStr_unused Y Z spec.leaf hp.2.2.1,
    sigmaB0RenameStr_propSchema]
  congr 2; congr 1
  funext i
  match i with
  | 0 => exact sigmaB0RenameStr_unused Y Z spec.g0 hp.2.2.2.1
  | 1 => exact sigmaB0RenameStr_unused Y Z spec.g1 hp.2.2.2.2.1
  | 2 => exact sigmaB0RenameStr_unused Y Z spec.g2 hp.2.2.2.2.2.1
  | 3 => exact htap 0 | 4 => exact htap 1 | 5 => exact htap 2 | 6 => exact htap 3
  | 7 => exact htap 4 | 8 => exact htap 5 | 9 => exact htap 6 | _ + 10 => rfl

private theorem mcvTapForm_maxVar_eq (spec : MCVSpec) (W Z : Nat) (r : Fin 7) :
    (mcvTapForm spec W r).maxVar = (mcvTapForm spec Z r).maxVar := rfl

private theorem mcvNodeForm_maxVar_eq (spec : MCVSpec) (W Z : Nat) :
    (mcvNodeForm spec W).maxVar = (mcvNodeForm spec Z).maxVar := rfl

/-- Syntactic derivation of the Topological Boolean DAG Circuit Value (`MCV`) axiom inside `V¹`
from `Σ^B_1-IND` and `Σ^B_0-COMP`. -/
def v1_mcv_from_ind (spec : MCVSpec) (Y : Nat) (hY : spec.hasStrVar Y = false)
    (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form) :
    V1Proof L Γ (.bExStr Y spec.nTerm (mcvForm spec Y) :: Δ) := by
  suffices h0 : V1Proof [] [] [.bExStr Y spec.nTerm (mcvForm spec Y)] from
    soLiftSingleton L Γ Δ h0
  let Z := max spec.maxStrVar Y + 1
  have hZ_spec : spec.hasStrVar Z = false := spec.hasStrVar_of_gt (by dsimp only [Z]; omega)
  have hZY : Z ≠ Y := by dsimp only [Z]; omega
  let W := Z + 1
  have hW_spec : spec.hasStrVar W = false := spec.hasStrVar_of_gt (by dsimp only [W, Z]; omega)
  have hWZ : W ≠ Z := by dsimp only [W]; omega
  have hWY : W ≠ Y := by dsimp only [W, Z]; omega
  have hY_n : spec.nTerm.hasStrVar Y = false := (MCVSpec.hasStrVar_parts spec hY).1
  have hZ_n : spec.nTerm.hasStrVar Z = false := (MCVSpec.hasStrVar_parts spec hZ_spec).1
  have hW_n : spec.nTerm.hasStrVar W = false := (MCVSpec.hasStrVar_parts spec hW_spec).1
  let mkPref (U : Nat) (bTerm : NumTerm) : SigmaB0Form :=
    .bAll spec.iVar bTerm (.iff (.mem (.var spec.iVar) U) (mcvNodeForm spec U))
  let x := max (max spec.iVar spec.dVar) (max spec.nTerm.maxVar (mcvNodeForm spec 0).maxVar) + 1
  let φ : SigmaB0Form := mkPref Y (.var x)
  have hRenPref : ∀ U : Nat, sigmaB0RenameStr Y U φ = mkPref U (.var x) := fun U => by
    dsimp only [φ, mkPref, sigmaB0RenameStr, numTermRenameStr, SigmaB0Form.iff, SigmaB0Form.imp]
    rw [sigmaB0RenameStr_mcvNodeForm spec Y U hY]; simp
  have hPrefShape : ∀ (U : Nat) (t : NumTerm),
      SameArithShapeEnv [] (updateEnv NumTerm.var x t) NumTerm.var (mkPref U (.var x)) (mkPref U t) :=
    fun U t =>
      ⟨fun _ _ _ => by simp, fun si => by
        have hnode : (mcvNodeForm spec U).maxVar < x := by
          rw [mcvNodeForm_maxVar_eq spec U 0]; dsimp only [x]; omega
        have hi : spec.iVar < x := by dsimp only [x]; omega
        have hmem : SameArithShapeEnv [] (updateEnv (updateEnv NumTerm.var x t) spec.iVar si)
            (updateEnv NumTerm.var spec.iVar si) (.mem (.var spec.iVar) U) (.mem (.var spec.iVar) U) :=
          ⟨rfl, fun _ _ _ => by simp⟩
        have hnd : SameArithShapeEnv [] (updateEnv (updateEnv NumTerm.var x t) spec.iVar si)
            (updateEnv NumTerm.var spec.iVar si) (mcvNodeForm spec U) (mcvNodeForm spec U) :=
          sameArithShapeEnv_self [] (mcvNodeForm spec U) _ _ fun y hy _ _ _ => by
            by_cases hyi : y = spec.iVar
            · subst hyi; simp [updateEnv]
            · rw [updateEnv_ne _ _ hyi, updateEnv_ne _ _ hyi, updateEnv_ne _ _ (by omega : y ≠ x)]
        exact ⟨⟨hmem, hnd⟩, ⟨hnd, hmem⟩⟩⟩
  let mkTapAt (U i : Nat) (r : Fin 7) : SigmaB0Form := (mcvTapForm spec U r).substNum spec.iVar (.var i)
  let mkNodeAt (U i : Nat) : SigmaB0Form :=
    .or (.and (spec.isLeaf.substNum spec.iVar (.var i)) (spec.leaf.substNum spec.iVar (.var i)))
      (.and (.neg (spec.isLeaf.substNum spec.iVar (.var i)))
        (bfvGateForm (spec.g0.substNum spec.iVar (.var i)) (spec.g1.substNum spec.iVar (.var i))
          (spec.g2.substNum spec.iVar (.var i))
          (mkTapAt U i 0) (mkTapAt U i 1) (mkTapAt U i 2) (mkTapAt U i 3)
          (mkTapAt U i 4) (mkTapAt U i 5) (mkTapAt U i 6)))
  have hNodeAtShape : ∀ (U i : Nat),
      SameArithShapeEnv [] (updateEnv NumTerm.var spec.iVar (.var i)) NumTerm.var
        (mcvNodeForm spec U) (mkNodeAt U i) := fun U i =>
    ⟨⟨sameArithShapeEnv_to_substNum spec.iVar (.var i) spec.isLeaf,
      sameArithShapeEnv_to_substNum spec.iVar (.var i) spec.leaf⟩,
     ⟨sameArithShapeEnv_to_substNum spec.iVar (.var i) spec.isLeaf,
      sameArithShapeEnv_propSchema [] _ _ _ _ (fun k =>
        match k with
        | 0 => sameArithShapeEnv_to_substNum spec.iVar (.var i) spec.g0
        | 1 => sameArithShapeEnv_to_substNum spec.iVar (.var i) spec.g1
        | 2 => sameArithShapeEnv_to_substNum spec.iVar (.var i) spec.g2
        | 3 => sameArithShapeEnv_to_substNum spec.iVar (.var i) (mcvTapForm spec U 0)
        | 4 => sameArithShapeEnv_to_substNum spec.iVar (.var i) (mcvTapForm spec U 1)
        | 5 => sameArithShapeEnv_to_substNum spec.iVar (.var i) (mcvTapForm spec U 2)
        | 6 => sameArithShapeEnv_to_substNum spec.iVar (.var i) (mcvTapForm spec U 3)
        | 7 => sameArithShapeEnv_to_substNum spec.iVar (.var i) (mcvTapForm spec U 4)
        | 8 => sameArithShapeEnv_to_substNum spec.iVar (.var i) (mcvTapForm spec U 5)
        | 9 => sameArithShapeEnv_to_substNum spec.iVar (.var i) (mcvTapForm spec U 6)
        | _ + 10 => by simp [v0EnvOf]; rfl) bfvGateSchema⟩⟩
  have hind : V1Proof [] [] [.bExStr Y spec.nTerm (φ.substNum x spec.nTerm)] := by
    refine .indSigmaB1 rfl x spec.nTerm spec.nTerm Y Z φ
      (fun _ h => (List.not_mem_nil h).elim) (fun _ h => (List.not_mem_nil h).elim)
      (fun _ h => (List.not_mem_nil h).elim) (by dsimp only [x]; omega) (by dsimp only [x]; omega)
      (fun _ h => (List.not_mem_nil h).elim) hZ_n hZ_n
      (fun _ h => (List.not_mem_nil h).elim) (fun _ h => (List.not_mem_nil h).elim)
      (Or.inr (by
        dsimp only [φ, mkPref, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        have hn := mcvNodeForm_hasStrVar spec Y Z hZ_spec (Ne.symm hZY)
        simp [hn, Ne.symm hZY])) hY_n ?_ ?_
    · -- Base case: `x = 0`
      let j0 := spec.nTerm.maxVar + 1
      refine .cutSigmaB1 W W spec.nTerm (.bAll j0 spec.nTerm (.iff (.mem (.var j0) W) (.const false)))
        (fun _ h => (List.not_mem_nil h).elim) hW_n (fun _ h => (List.not_mem_nil h).elim)
        (fun δ hδ => by
          rcases List.mem_singleton.mp hδ with rfl
          dsimp only [SigmaB1Form.hasStrVar]
          have hφW : φ.hasStrVar W = false := by
            dsimp only [φ, mkPref, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
            have hn := mcvNodeForm_hasStrVar spec Y W hW_spec (Ne.symm hWY)
            simp [hn, Ne.symm hWY]
          have hsubW := sigmaB0Form_hasStrVar_substNum W x .zero φ hφW rfl
          simp [Ne.symm hWY, hW_n, hsubW])
        (Or.inl rfl)
        (.comp W spec.nTerm (.const false) j0 (by dsimp only [j0]; omega) hW_n rfl) ?_
      refine .exStrRename Y W spec.nTerm (φ.substNum x .zero) List.mem_cons_self ?_
      rw [sigmaB0RenameStr_substNum, hRenPref W]
      dsimp only [numTermRenameStr]
      refine soV0ExtSingle (v0Cut1 (mkPref W .zero) ?_
        (v0W (v0SubstShape x .zero (mkPref W (.var x)) (mkPref W .zero) (hPrefShape W .zero)).2
          (by v0mem) (by v0mem)))
      exact v0BAllIntro spec.iVar .zero _ (fun i => .iff (.mem (.var i) W) (mkNodeAt W i))
        (fun i _ => ⟨⟨⟨rfl, fun _ _ _ => by simp⟩, hNodeAtShape W i⟩,
                     ⟨hNodeAtShape W i, ⟨rfl, fun _ _ _ => by simp⟩⟩⟩)
        (fun i _ => v0W (v0ArithFalse (.lt (.var i) .zero) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
          (by v0mem) (by v0mem))
    · -- Inductive step: `x < spec.nTerm`, given `(Z, spec.nTerm)` and `mkPref Z (.var x)`
      rw [hRenPref Z]
      have hix : spec.iVar ≠ x := by dsimp only [x]; omega
      let ψW : SigmaB0Form :=
        .or (.and (.lt (.var spec.iVar) (.var x)) (.mem (.var spec.iVar) Z))
            (.and (.eq (.var spec.iVar) (.var x)) (mcvNodeForm spec Z))
      have hW_ψW : ψW.hasStrVar W = false := by
        dsimp only [ψW, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        have hn := mcvNodeForm_hasStrVar spec Z W hW_spec (Ne.symm hWZ)
        simp [Ne.symm hWZ, hn]
      let defW : SigmaB0Form := .bAll spec.iVar spec.nTerm (.iff (.mem (.var spec.iVar) W) ψW)
      refine .cutSigmaB1 W W spec.nTerm defW
        (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨Ne.symm hWZ, hW_n⟩)
        hW_n
        (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h1
          · simp [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hW_n]
          · rcases List.mem_singleton.mp h1 with rfl
            dsimp only [mkPref, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
            have hn := mcvNodeForm_hasStrVar spec Z W hW_spec (Ne.symm hWZ)
            simp [Ne.symm hWZ, hn])
        (fun δ hδ => by
          rcases List.mem_singleton.mp hδ with rfl
          dsimp only [SigmaB1Form.hasStrVar]
          have hφW : φ.hasStrVar W = false := by
            dsimp only [φ, mkPref, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
            have hn := mcvNodeForm_hasStrVar spec Y W hW_spec (Ne.symm hWY)
            simp [hn, Ne.symm hWY]
          have hsubW := sigmaB0Form_hasStrVar_substNum W x (.add (.var x) .one) φ hφW rfl
          simp [Ne.symm hWY, hW_n, hsubW])
        (Or.inl rfl)
        (.comp W spec.nTerm ψW spec.iVar (Nat.lt_of_lt_of_le spec.nTerm_fresh (Nat.min_le_left _ _)) hW_n hW_ψW) ?_
      rw [sigmaB0RenameStr_self]
      refine .exStrRename Y W spec.nTerm (φ.substNum x (.add (.var x) .one)) List.mem_cons_self ?_
      rw [sigmaB0RenameStr_substNum, hRenPref W]
      dsimp only [numTermRenameStr]
      let Γs : List SigmaB0Form := [defW, .lt (.var x) spec.nTerm, mkPref Z (.var x)]
      refine soV0ExtSingle (v0Cut1 (mkPref W (.add (.var x) .one)) ?_
        (v0W (v0SubstShape x (.add (.var x) .one) (mkPref W (.var x)) (mkPref W (.add (.var x) .one))
          (hPrefShape W (.add (.var x) .one))).2 (by v0mem) (by v0mem)))
      have hDefAt : ∀ i : Nat,
          V0ExtProof (.lt (.var i) spec.nTerm :: Γs)
            [(SigmaB0Form.mem (.var i) W).iff (.or (.and (.lt (.var i) (.var x)) (.mem (.var i) Z))
              (.and (.eq (.var i) (.var x)) (mkNodeAt Z i)))] := fun i =>
        v0W (Γ := defW :: [.lt (.var i) spec.nTerm])
          (v0BAllUse spec.iVar spec.nTerm (.var i) _
            (.iff (.mem (.var i) W) (.or (.and (.lt (.var i) (.var x)) (.mem (.var i) Z))
              (.and (.eq (.var i) (.var x)) (mkNodeAt Z i))))
            (by
              have hlt : SameArithShapeEnv [] (updateEnv NumTerm.var spec.iVar (.var i)) NumTerm.var
                  (.lt (.var spec.iVar) (.var x)) (.lt (.var i) (.var x)) := fun _ _ _ => by
                simp [updateEnv_ne _ _ (Ne.symm hix)]
              have heq : SameArithShapeEnv [] (updateEnv NumTerm.var spec.iVar (.var i)) NumTerm.var
                  (.eq (.var spec.iVar) (.var x)) (.eq (.var i) (.var x)) := fun _ _ _ => by
                simp [updateEnv_ne _ _ (Ne.symm hix)]
              have hmemZ : SameArithShapeEnv [] (updateEnv NumTerm.var spec.iVar (.var i)) NumTerm.var
                  (.mem (.var spec.iVar) Z) (.mem (.var i) Z) := ⟨rfl, fun _ _ _ => by simp⟩
              have hmemW : SameArithShapeEnv [] (updateEnv NumTerm.var spec.iVar (.var i)) NumTerm.var
                  (.mem (.var spec.iVar) W) (.mem (.var i) W) := ⟨rfl, fun _ _ _ => by simp⟩
              have hrhs := And.intro (And.intro hlt hmemZ) (And.intro heq (hNodeAtShape Z i))
              exact ⟨⟨hmemW, hrhs⟩, ⟨hrhs, hmemW⟩⟩)
            (v0W (.ax (.lt (.var i) spec.nTerm)) (by v0mem) (by v0mem))
            (v0W (.ax _) (by v0mem) (by v0mem)))
          (by dsimp only [Γs]; v0mem) (fun _ h => h)
      have hAgree : ∀ d : Nat,
          V0ExtProof (.lt (.var d) (.var x) :: Γs) [(SigmaB0Form.mem (.var d) W).iff (.mem (.var d) Z)] :=
        fun d =>
          v0Cut1 (.lt (.var d) spec.nTerm)
            (v0Arith2 (.lt (.var d) (.var x)) (.lt (.var x) spec.nTerm) (.lt (.var d) spec.nTerm)
              rfl rfl rfl (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
              (by simp) (by dsimp only [Γs]; simp) (by simp))
            (v0Cut1 _ (v0W (hDefAt d) (by dsimp only [Γs]; v0mem) (by v0mem))
              (v0Cut1 (.neg (.eq (.var d) (.var x)))
                (.negR _ (v0ArithBot2 (.lt (.var d) (.var x)) (.eq (.var d) (.var x)) rfl rfl fun ρ L h1 h2 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega))
                (v0W (buildV0ExtTT (v0EnvOf [.mem (.var d) W, .lt (.var d) (.var x), .mem (.var d) Z,
                    .eq (.var d) (.var x), mkNodeAt Z d]) 5
                  [.iff (.atom 0) (.or (.and (.atom 1) (.atom 2)) (.and (.atom 3) (.atom 4))),
                   .atom 1, .neg (.atom 3)] [.iff (.atom 0) (.atom 2)] rfl)
                  (by dsimp only [Γs]; v0mem) (by v0mem))))
      have hTapCong : ∀ (i : Nat) (r : Fin 7),
          V0ExtProof (.lt (.var i) (.add (.var x) .one) :: Γs) [(mkTapAt W i r).iff (mkTapAt Z i r)] := by
        intro i r
        dsimp only [mkTapAt, mcvTapForm, SigmaB0Form.substNum]
        let d' := max (max spec.iVar spec.dVar) (spec.sel r).maxVar + 1
        let A := spec.sel r
        let B := SigmaB0Form.bAll d' (.var spec.dVar) (.neg ((spec.sel r).substNum spec.dVar (.var d')))
        let next := max (SigmaB0Form.bEx spec.dVar (.var spec.iVar) (.and A (.and B (.mem (.var spec.dVar) W)))).maxVar
          (NumTerm.var i).maxVar + 1
        have hne_ni : next ≠ spec.iVar := by
          dsimp only [next, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
        let m1 := updateEnv id spec.dVar next
        let A1 := (A.freshen m1 (next + 1)).1.substNumRaw spec.iVar (.var i)
        let B1 := (B.freshen m1 (A.freshen m1 (next + 1)).2).1.substNumRaw spec.iVar (.var i)
        have hEqW : (SigmaB0Form.bEx spec.dVar (.var spec.iVar) (.and A (.and B (.mem (.var spec.dVar) W)))).substNum
            spec.iVar (.var i) = .bEx next (.var i) (.and A1 (.and B1 (.mem (.var next) W))) := by
          dsimp only [SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw,
            NumTerm.mapVar, NumTerm.substNum, next, m1, A1, B1, id] at hne_ni ⊢
          simp [hne_ni, updateEnv]
        have hEqZ : (SigmaB0Form.bEx spec.dVar (.var spec.iVar) (.and A (.and B (.mem (.var spec.dVar) Z)))).substNum
            spec.iVar (.var i) = .bEx next (.var i) (.and A1 (.and B1 (.mem (.var next) Z))) := by
          have hmx : (SigmaB0Form.bEx spec.dVar (.var spec.iVar) (.and A (.and B (.mem (.var spec.dVar) Z)))).maxVar =
              (SigmaB0Form.bEx spec.dVar (.var spec.iVar) (.and A (.and B (.mem (.var spec.dVar) W)))).maxVar := rfl
          dsimp only [SigmaB0Form.substNum]
          rw [hmx]
          dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw,
            NumTerm.mapVar, NumTerm.substNum, next, m1, A1, B1, id] at hne_ni ⊢
          simp [hne_ni, updateEnv]
        change V0ExtProof (.lt (.var i) (.add (.var x) .one) :: Γs)
          [((SigmaB0Form.bEx spec.dVar (.var spec.iVar) (.and A (.and B (.mem (.var spec.dVar) W)))).substNum
              spec.iVar (.var i)).iff
           ((SigmaB0Form.bEx spec.dVar (.var spec.iVar) (.and A (.and B (.mem (.var spec.dVar) Z)))).substNum
              spec.iVar (.var i))]
        rw [hEqW, hEqZ]
        refine v0BExIffCong next (.var i) (.and A1 (.and B1 (.mem (.var next) W)))
          (.and A1 (.and B1 (.mem (.var next) Z)))
          (fun d => .and (A1.substNum next (.var d)) (.and (B1.substNum next (.var d)) (.mem (.var d) W)))
          (fun d => .and (A1.substNum next (.var d)) (.and (B1.substNum next (.var d)) (.mem (.var d) Z)))
          (fun d _ => ⟨sameArithShapeEnv_to_substNum next (.var d) A1,
            ⟨sameArithShapeEnv_to_substNum next (.var d) B1, ⟨rfl, fun _ _ _ => by simp⟩⟩⟩)
          (fun d _ => ⟨sameArithShapeEnv_to_substNum next (.var d) A1,
            ⟨sameArithShapeEnv_to_substNum next (.var d) B1, ⟨rfl, fun _ _ _ => by simp⟩⟩⟩)
          (fun d _ =>
            v0Cut1 (.lt (.var d) (.var x))
              (v0Arith2 (.lt (.var d) (.var i)) (.lt (.var i) (.add (.var x) .one)) (.lt (.var d) (.var x))
                rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
              (v0Cut1 ((SigmaB0Form.mem (.var d) W).iff (.mem (.var d) Z)) (v0W (hAgree d) (by v0mem) (by v0mem))
                (v0W (buildV0ExtTT (v0EnvOf [A1.substNum next (.var d), B1.substNum next (.var d),
                    .mem (.var d) W, .mem (.var d) Z]) 4
                  [.iff (.atom 2) (.atom 3)]
                  [.iff (.and (.atom 0) (.and (.atom 1) (.atom 2))) (.and (.atom 0) (.and (.atom 1) (.atom 3)))] rfl)
                  (by v0mem) (by v0mem))))
      have hNodeCong : ∀ i : Nat,
          V0ExtProof (.lt (.var i) (.add (.var x) .one) :: Γs) [(mkNodeAt W i).iff (mkNodeAt Z i)] := fun i => by
        let Γi := SigmaB0Form.lt (.var i) (.add (.var x) .one) :: Γs
        have hrefl : ∀ ψ : SigmaB0Form, V0ExtProof Γi [ψ.iff ψ] := fun ψ =>
          v0W (buildV0ExtTT (v0EnvOf [ψ]) 1 [] [.iff (.atom 0) (.atom 0)] rfl) (by v0mem) (by v0mem)
        let g0i := spec.g0.substNum spec.iVar (.var i)
        let g1i := spec.g1.substNum spec.iVar (.var i)
        let g2i := spec.g2.substNum spec.iVar (.var i)
        let envW := v0EnvOf [g0i, g1i, g2i, mkTapAt W i 0, mkTapAt W i 1, mkTapAt W i 2,
          mkTapAt W i 3, mkTapAt W i 4, mkTapAt W i 5, mkTapAt W i 6]
        let envZ := v0EnvOf [g0i, g1i, g2i, mkTapAt Z i 0, mkTapAt Z i 1, mkTapAt Z i 2,
          mkTapAt Z i 3, mkTapAt Z i 4, mkTapAt Z i 5, mkTapAt Z i 6]
        have hgate : V0ExtProof Γi
            [(bfvGateForm g0i g1i g2i (mkTapAt W i 0) (mkTapAt W i 1) (mkTapAt W i 2) (mkTapAt W i 3)
                (mkTapAt W i 4) (mkTapAt W i 5) (mkTapAt W i 6)).iff
             (bfvGateForm g0i g1i g2i (mkTapAt Z i 0) (mkTapAt Z i 1) (mkTapAt Z i 2) (mkTapAt Z i 3)
                (mkTapAt Z i 4) (mkTapAt Z i 5) (mkTapAt Z i 6))] :=
          v0PropIffCong envW envZ Γi (fun k =>
            match k with
            | 0 | 1 | 2 => hrefl _
            | 3 => hTapCong i 0 | 4 => hTapCong i 1 | 5 => hTapCong i 2 | 6 => hTapCong i 3
            | 7 => hTapCong i 4 | 8 => hTapCong i 5 | 9 => hTapCong i 6
            | _ + 10 => by dsimp only [envW, envZ, v0EnvOf]; exact hrefl _) bfvGateSchema
        exact v0Cut1 _ hgate
          (v0W (buildV0ExtTT (v0EnvOf [spec.isLeaf.substNum spec.iVar (.var i),
              spec.leaf.substNum spec.iVar (.var i),
              bfvGateForm g0i g1i g2i (mkTapAt W i 0) (mkTapAt W i 1) (mkTapAt W i 2) (mkTapAt W i 3)
                (mkTapAt W i 4) (mkTapAt W i 5) (mkTapAt W i 6),
              bfvGateForm g0i g1i g2i (mkTapAt Z i 0) (mkTapAt Z i 1) (mkTapAt Z i 2) (mkTapAt Z i 3)
                (mkTapAt Z i 4) (mkTapAt Z i 5) (mkTapAt Z i 6)]) 4
            [.iff (.atom 2) (.atom 3)]
            [.iff (.or (.and (.atom 0) (.atom 1)) (.and (.neg (.atom 0)) (.atom 2)))
                  (.or (.and (.atom 0) (.atom 1)) (.and (.neg (.atom 0)) (.atom 3)))] rfl)
            (by v0mem) (by v0mem))
      exact v0BAllIntro spec.iVar (.add (.var x) .one) _ (fun i => .iff (.mem (.var i) W) (mkNodeAt W i))
        (fun i _ => ⟨⟨⟨rfl, fun _ _ _ => by simp⟩, hNodeAtShape W i⟩,
                     ⟨hNodeAtShape W i, ⟨rfl, fun _ _ _ => by simp⟩⟩⟩)
        (fun i _ =>
          v0Cut1 ((mkNodeAt W i).iff (mkNodeAt Z i)) (v0W (hNodeCong i) (by dsimp only [Γs]; v0mem) (by v0mem))
            (v0ArithOr (.lt (.var i) (.var x)) (.le (.var x) (.var i)) rfl rfl
              (fun ρ _ => by
                dsimp only [satArithAtom, NumTerm.evalLen]
                by_cases h : ρ i < ρ x
                · left; exact decide_eq_true h
                · right; exact decide_eq_true (by omega))
              (v0Cut1 ((SigmaB0Form.mem (.var i) W).iff (.mem (.var i) Z))
                (v0W (hAgree i) (by dsimp only [Γs]; v0mem) (by v0mem))
                (v0Cut1 ((SigmaB0Form.mem (.var i) Z).iff (mkNodeAt Z i))
                  (v0W (Γ := mkPref Z (.var x) :: [.lt (.var i) (.var x)])
                    (Δ := [(SigmaB0Form.mem (.var i) Z).iff (mkNodeAt Z i)])
                    (v0BAllUse spec.iVar (.var x) (.var i) _ ((SigmaB0Form.mem (.var i) Z).iff (mkNodeAt Z i))
                      ⟨⟨⟨rfl, fun _ _ _ => by simp⟩, hNodeAtShape Z i⟩,
                       ⟨hNodeAtShape Z i, ⟨rfl, fun _ _ _ => by simp⟩⟩⟩
                      (v0W (.ax (.lt (.var i) (.var x))) (by v0mem) (by v0mem))
                      (v0W (.ax _) (by v0mem) (by v0mem)))
                    (by v0mem) (by v0mem))
                  (v0W (buildV0ExtTT (v0EnvOf [.mem (.var i) W, .mem (.var i) Z, mkNodeAt Z i, mkNodeAt W i]) 4
                    [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2), .iff (.atom 3) (.atom 2)]
                    [.iff (.atom 0) (.atom 3)] rfl) (by v0mem) (by v0mem))))
              (v0Cut1 (.eq (.var i) (.var x))
                (v0Arith2 (.le (.var x) (.var i)) (.lt (.var i) (.add (.var x) .one)) (.eq (.var i) (.var x))
                  rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                (v0Cut1 (.lt (.var i) spec.nTerm)
                  (v0Arith2 (.eq (.var i) (.var x)) (.lt (.var x) spec.nTerm) (.lt (.var i) spec.nTerm)
                    rfl rfl rfl (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                    (by simp) (by simp) (by simp))
                  (v0Cut1 _ (v0W (hDefAt i) (by dsimp only [Γs]; v0mem) (by v0mem))
                    (v0Cut1 (.neg (.lt (.var i) (.var x)))
                      (.negR _ (v0ArithBot2 (.eq (.var i) (.var x)) (.lt (.var i) (.var x)) rfl rfl fun ρ L h1 h2 => by
                        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega))
                      (v0W (buildV0ExtTT (v0EnvOf [.mem (.var i) W, .lt (.var i) (.var x), .mem (.var i) Z,
                          .eq (.var i) (.var x), mkNodeAt Z i, mkNodeAt W i]) 6
                        [.iff (.atom 0) (.or (.and (.atom 1) (.atom 2)) (.and (.atom 3) (.atom 4))),
                         .neg (.atom 1), .atom 3, .iff (.atom 5) (.atom 4)]
                        [.iff (.atom 0) (.atom 5)] rfl) (by v0mem) (by v0mem))))))))
  refine .cutSigmaB1 Y W spec.nTerm (φ.substNum x spec.nTerm)
    (fun _ h => (List.not_mem_nil h).elim) hW_n (fun _ h => (List.not_mem_nil h).elim)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar, mcvForm, SigmaB0Form.iff, SigmaB0Form.imp,
        SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      have hn := mcvNodeForm_hasStrVar spec Y W hW_spec (Ne.symm hWY)
      simp [Ne.symm hWY, hW_n, hn])
    (Or.inr (by
      have hφW : φ.hasStrVar W = false := by
        dsimp only [φ, mkPref, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        have hn := mcvNodeForm_hasStrVar spec Y W hW_spec (Ne.symm hWY)
        simp [hn, Ne.symm hWY]
      exact sigmaB0Form_hasStrVar_substNum W x spec.nTerm φ hφW hW_n))
    (.exchR (Δ₁ := []) _ _ (.weakR _ hind)) ?_
  rw [sigmaB0RenameStr_substNum, hRenPref W, numTermRenameStr_unused Y W spec.nTerm hY_n]
  refine .exStrRename Y W spec.nTerm (mcvForm spec Y) List.mem_cons_self ?_
  have hRenMcv : sigmaB0RenameStr Y W (mcvForm spec Y) = mkPref W spec.nTerm := by
    dsimp only [mcvForm, mkPref, sigmaB0RenameStr, numTermRenameStr, SigmaB0Form.iff, SigmaB0Form.imp]
    rw [numTermRenameStr_unused Y W spec.nTerm hY_n, sigmaB0RenameStr_mcvNodeForm spec Y W hY]; simp
  rw [hRenMcv]
  exact soV0ExtSingle (v0SubstShape x spec.nTerm (mkPref W (.var x)) (mkPref W spec.nTerm)
    (hPrefShape W spec.nTerm)).1

end PNP.SecondOrderBoundedArith
