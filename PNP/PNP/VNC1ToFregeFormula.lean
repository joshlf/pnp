/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNC1ToFregeCore

/-!
# `Σ^B_0` Logarithmic-Depth Propositional Translation in `DAGFrege`

This module builds the `Σ^B_0` formula translation layer for Cook and Nguyen's (2010, Chapter IX)
propositional translation from `VNC¹` into `O(log n)`-depth polynomial-size Frege (`NC¹`-Frege /
`DAGFrege`).

## Main Components

1. **Propositional Translation (`bformTranslate`):**
   - Translates every `Σ^B_0` formula `φ` under bounded numeric assignment `ρ` and bit-formula
     environment `E : Nat → List BForm` into a `BForm` using balanced binary conjunctions
     (`bBigAnd`) for `∀x < b` and balanced binary disjunctions (`balOr`) for `∃x < b`.
   - Proves exact semantic agreement (`bEval_bformTranslate_eq_satSigmaB0`), logarithmic depth
     `D + O(log B)` (`bDepth_bformTranslate_le`), and polynomial size `B ^ e * S`
     (`bSize_bformTranslate_le`), along with capture-free substitution, renaming, and freshening
     invariance (`bformTranslate_substNum`, `bformTranslate_renameStr`, `bformTranslate_freshen`).
   - Proves internal evaluation of arithmetic-only `Σ^B_0` formulas (`dag_bformTranslate_arithOnly`),
     contextual environment congruence (`bform_env_congr_under`), and capture-free string
     comprehension substitution (`bform_substStr_iff`).

All definitions and proofs are constructive and choice-free (`[propext, Quot.sound]`).
-/

namespace PNP.VNC1ToFregeTranslation

open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth

attribute [local irreducible] cDAGRule

/-! ## Section 1: Logarithmic-Depth `BForm` Translation of `Σ^B_0` Formulas -/

/-- Upper bound `Nat.log2 (B ^ k) ≤ k * (Nat.log2 B + 1)` for all `B, k : Nat`. -/
theorem nat_log2_pow_le (B : Nat) : ∀ k : Nat, Nat.log2 (B ^ k) ≤ k * (Nat.log2 B + 1)
  | 0 => by simp only [Nat.pow_zero, Nat.zero_mul]; decide
  | k + 1 => by
      by_cases hB : B = 0
      · subst hB; simp
      · have hB_lt : B < 2 ^ (Nat.log2 B + 1) := (Nat.log2_lt hB).mp (Nat.lt_succ_self _)
        have hpow_ne : B ^ (k + 1) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
        have hlt : B ^ (k + 1) < 2 ^ ((k + 1) * (Nat.log2 B + 1)) := by
          rw [Nat.mul_comm (k + 1), Nat.pow_mul]
          exact Nat.pow_lt_pow_left hB_lt (by omega)
        have hlog := (Nat.log2_lt hpow_ne).mpr hlt
        omega

/-- Power-of-two bound `2 ^ Nat.log2 n ≤ n` for `1 ≤ n`. -/
theorem pow2_log2_le {n : Nat} (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n :=
  (Nat.le_log2 (by omega)).mp (Nat.le_refl _)

/-- Constant-branching tree size bound: `(2 ^ c) ^ (Nat.log2 a + 1) ≤ 2 ^ c * a ^ c` for `1 ≤ a`. -/
theorem pow_log2_base_le (c : Nat) {a : Nat} (ha : 1 ≤ a) :
    (2 ^ c) ^ (Nat.log2 a + 1) ≤ 2 ^ c * a ^ c := by
  calc (2 ^ c) ^ (Nat.log2 a + 1)
      = (2 ^ c) ^ Nat.log2 a * 2 ^ c := Nat.pow_succ _ _
    _ = (2 ^ Nat.log2 a) ^ c * 2 ^ c := by rw [← Nat.pow_mul, Nat.mul_comm c, Nat.pow_mul]
    _ ≤ a ^ c * 2 ^ c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (pow2_log2_le ha) c)
    _ = 2 ^ c * a ^ c := Nat.mul_comm _ _

/-- Exponent absorbing fixed constant multiples of `cDAGRule` into `B ^ cDAGRulePow` for `2 ≤ B`. -/
@[irreducible] def cDAGRulePow : Nat :=
  Nat.log2 (60000 * (cDAGRule + 2000)) + 2

private theorem lt_pow_log2_succ (n : Nat) (hn : n ≠ 0) : n < 2 ^ (Nat.log2 n + 1) :=
  (Nat.log2_lt hn).mp (Nat.lt_succ_self _)

private theorem pow2_add_one_le_add_two (n : Nat) : 2 ^ (n + 1) ≤ 2 ^ (n + 2) :=
  Nat.pow_le_pow_right (by decide) (by omega)

/-- Constant absorption: `60000 * (cDAGRule + 2000) ≤ B ^ cDAGRulePow` for all `2 ≤ B`. -/
theorem cDAGRule_le_pow {B : Nat} (hB : 2 ≤ B) : 60000 * (cDAGRule + 2000) ≤ B ^ cDAGRulePow := by
  have hne : 60000 * (cDAGRule + 2000) ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.add_pos_right _ (by decide)))
  have hlt := lt_pow_log2_succ (60000 * (cDAGRule + 2000)) hne
  have h1 : 2 ^ (Nat.log2 (60000 * (cDAGRule + 2000)) + 1) ≤ 2 ^ cDAGRulePow := by
    unfold cDAGRulePow
    exact pow2_add_one_le_add_two _
  have h2 : 2 ^ cDAGRulePow ≤ B ^ cDAGRulePow := Nat.pow_le_pow_left hB _
  exact Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_trans h1 h2)

/-- Generic constant-factor absorption into powers of `B ≥ 2`: `4 ≤ B ^ 2`. -/
theorem pow2_ge_4 {B : Nat} (hB : 2 ≤ B) : 4 ≤ B ^ 2 := by
  have := Nat.mul_le_mul hB hB; simpa [Nat.pow_succ] using this

/-- Generic constant-factor absorption into powers of `B ≥ 2`: `16 ≤ B ^ 4`. -/
theorem pow4_ge_16 {B : Nat} (hB : 2 ≤ B) : 16 ≤ B ^ 4 := by
  have h2 := pow2_ge_4 hB
  have := Nat.mul_le_mul h2 h2
  rw [← Nat.pow_add] at this; exact this

/-- Generic power absorption: if `k ≤ m` and `C ≤ B ^ p`, then `C * B ^ k ≤ B ^ (m + p)`. -/
theorem pow_mul_factor_le {B k m p C : Nat} (hB : 2 ≤ B) (hkm : k ≤ m) (hC : C ≤ B ^ p) :
    C * B ^ k ≤ B ^ (m + p) := by
  have h1 : C * B ^ k ≤ B ^ p * B ^ m :=
    Nat.mul_le_mul hC (Nat.pow_le_pow_right (by omega) hkm)
  rw [← Nat.pow_add, Nat.add_comm p m] at h1
  exact h1

/-- Generic constant-absorption helper multiplying `60000 * (cDAGRule + 2000)` by `B ^ m`. -/
theorem cDAGRule_pow_mul_le {B m e : Nat} (hB : 2 ≤ B) (h : m + cDAGRulePow ≤ e) :
    60000 * (cDAGRule + 2000) * B ^ m ≤ B ^ e :=
  Nat.le_trans (pow_mul_factor_le hB (Nat.le_refl m) (cDAGRule_le_pow hB))
    (Nat.pow_le_pow_right (by omega) h)

/-- Opaque-`R` linear combination helper keeping `cDAGRule` out of `omega`. -/
theorem cDAGRule_lin_le {R M s₁ s₂ s₃ k c out : Nat} (hM : 1 ≤ M)
    (h1 : s₁ ≤ M) (h2 : s₂ ≤ M) (h3 : s₃ ≤ 10 * M) (hk : k ≤ 2000) (hc : c ≤ 5000)
    (hfin : 60000 * (R + 2000) * M ≤ out) :
    s₁ + s₂ + (R + k) * s₃ + c ≤ out := by
  have ha : (R + k) * s₃ ≤ 10 * (R + 2000) * M := by
    calc _ ≤ (R + 2000) * (10 * M) := Nat.mul_le_mul (by omega) h3
      _ = 10 * (R + 2000) * M := by ac_rfl
  have hb : s₁ + s₂ + c ≤ 5002 * M := by omega
  have htot : 5002 * M + 10 * (R + 2000) * M ≤ 60000 * (R + 2000) * M := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right M (by omega)
  omega

/-- Environment boundedness for `BForm` string environments: every string variable `U` has length
at most `B`, and every bit formula in `E U` has depth `≤ D` and AST size `≤ S`. -/
def BFormEnvBounded (B D S : Nat) (E : Nat → List BForm) : Prop :=
  (∀ U, (E U).length ≤ B) ∧ (∀ U f, f ∈ E U → f.bDepth ≤ D ∧ f.bSize ≤ S)

/-- Monotonicity of `BFormEnvBounded` in `(B, D, S)`. -/
theorem BFormEnvBounded.mono {B₁ B₂ D₁ D₂ S₁ S₂ : Nat} {E : Nat → List BForm}
    (hE : BFormEnvBounded B₁ D₁ S₁ E) (hB : B₁ ≤ B₂) (hD : D₁ ≤ D₂) (hS : S₁ ≤ S₂) :
    BFormEnvBounded B₂ D₂ S₂ E :=
  ⟨fun U => Nat.le_trans (hE.1 U) hB, fun U f hf =>
    ⟨Nat.le_trans (hE.2 U f hf).1 hD, Nat.le_trans (hE.2 U f hf).2 hS⟩⟩

/-- Environment boundedness is preserved under updating a single string variable `Y`. -/
theorem bformEnvBounded_update {B D S : Nat} {E : Nat → List BForm}
    (hE : BFormEnvBounded B D S E) (Y : Nat) (fs : List BForm)
    (hlen : fs.length ≤ B) (hfs : ∀ f ∈ fs, f.bDepth ≤ D ∧ f.bSize ≤ S) :
    BFormEnvBounded B D S (updateEnv E Y fs) := by
  refine ⟨fun U => ?_, fun U f hf => ?_⟩
  · by_cases hU : U = Y
    · subst hU; simpa [updateEnv] using hlen
    · simpa [updateEnv, hU] using hE.1 U
  · by_cases hU : U = Y
    · subst hU; simp only [updateEnv_same] at hf; exact hfs f hf
    · simp only [updateEnv_ne _ _ hU] at hf; exact hE.2 U f hf

/-- Lookup bound on an entry of a bounded `BForm` environment `E`. -/
theorem bformEnvBounded_getD {B D S : Nat} {E : Nat → List BForm}
    (hE : BFormEnvBounded B D S E) (hS : 1 ≤ S) (U idx : Nat) :
    ((E U).getD idx .bot).bDepth ≤ D ∧ ((E U).getD idx .bot).bSize ≤ S := by
  by_cases hi : idx < (E U).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hE.2 U _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    exact ⟨Nat.zero_le D, hS⟩

/-- Propositional translation `bformTranslate ρ E φ : BForm` of a `Σ^B_0` formula `φ` into
logarithmic-depth Boolean formulas, using balanced `bBigAnd` for `∀x < b` and balanced `balOr` for
`∃x < b`. -/
def bformTranslate (ρ : Nat → Nat) (E : Nat → List BForm) : SigmaB0Form → BForm
  | .eq t₁ t₂ =>
      if t₁.evalLen ρ (fun U => (E U).length) == t₂.evalLen ρ (fun U => (E U).length)
      then .top else .bot
  | .le t₁ t₂ =>
      if decide (t₁.evalLen ρ (fun U => (E U).length) ≤ t₂.evalLen ρ (fun U => (E U).length))
      then .top else .bot
  | .lt t₁ t₂ =>
      if decide (t₁.evalLen ρ (fun U => (E U).length) < t₂.evalLen ρ (fun U => (E U).length))
      then .top else .bot
  | .const b => if b then .top else .bot
  | .mem t U => (E U).getD (t.evalLen ρ (fun V => (E V).length)) .bot
  | .neg φ => .neg (bformTranslate ρ E φ)
  | .and φ ψ => .and (bformTranslate ρ E φ) (bformTranslate ρ E ψ)
  | .or φ ψ => .or (bformTranslate ρ E φ) (bformTranslate ρ E ψ)
  | .bAll x b φ =>
      bBigAnd ((List.range (b.evalLen ρ (fun U => (E U).length))).map fun k =>
        bformTranslate (updateEnv ρ x k) E φ)
  | .bEx x b φ =>
      balOr ((List.range (b.evalLen ρ (fun U => (E U).length))).map fun k =>
        bformTranslate (updateEnv ρ x k) E φ)

/-- Exact semantic faithfulness of `bformTranslate`: evaluating `bformTranslate ρ E φ` under any
propositional assignment `α` matches `satSigmaB0 ρ (fun U => (E U).map (·.bEval α)) φ`. -/
theorem bEval_bformTranslate_eq_satSigmaB0 (α : Nat → Bool) (E : Nat → List BForm) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat),
      (bformTranslate ρ E φ).bEval α =
        satSigmaB0 ρ (fun U => (E U).map fun f => f.bEval α) φ
  | .eq t₁ t₂, ρ => by
      have hL : (fun U => ((E U).map fun f => f.bEval α).length) = fun U => (E U).length := by
        funext U; simp
      simp only [bformTranslate, satSigmaB0, NumTerm.eval, hL]
      by_cases h : t₁.evalLen ρ (fun U => (E U).length) = t₂.evalLen ρ (fun U => (E U).length) <;>
        simp [h, BForm.bEval]
  | .le t₁ t₂, ρ => by
      have hL : (fun U => ((E U).map fun f => f.bEval α).length) = fun U => (E U).length := by
        funext U; simp
      simp only [bformTranslate, satSigmaB0, NumTerm.eval, hL]
      cases decide (t₁.evalLen ρ (fun U => (E U).length) ≤ t₂.evalLen ρ (fun U => (E U).length)) <;> rfl
  | .lt t₁ t₂, ρ => by
      have hL : (fun U => ((E U).map fun f => f.bEval α).length) = fun U => (E U).length := by
        funext U; simp
      simp only [bformTranslate, satSigmaB0, NumTerm.eval, hL]
      cases decide (t₁.evalLen ρ (fun U => (E U).length) < t₂.evalLen ρ (fun U => (E U).length)) <;> rfl
  | .const b, _ => by cases b <;> rfl
  | .mem t U, ρ => by
      have hL : (fun V => ((E V).map fun f => f.bEval α).length) = fun V => (E V).length := by
        funext V; simp
      simp only [bformTranslate, satSigmaB0, NumTerm.eval, hL, OracleCircuit.lookup]
      let k := t.evalLen ρ (fun V => (E V).length)
      by_cases hk : k < (E U).length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
          List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
          List.getElem?_map, List.getElem?_eq_none (by omega), Option.map_none, Option.getD_none]
        rfl
  | .neg φ, ρ => by
      simp only [bformTranslate, BForm.bEval, satSigmaB0]
      exact congrArg (!·) (bEval_bformTranslate_eq_satSigmaB0 α E φ ρ)
  | .and φ ψ, ρ => by
      simp only [bformTranslate, BForm.bEval, satSigmaB0]
      rw [bEval_bformTranslate_eq_satSigmaB0 α E φ ρ, bEval_bformTranslate_eq_satSigmaB0 α E ψ ρ]
  | .or φ ψ, ρ => by
      simp only [bformTranslate, BForm.bEval, satSigmaB0]
      rw [bEval_bformTranslate_eq_satSigmaB0 α E φ ρ, bEval_bformTranslate_eq_satSigmaB0 α E ψ ρ]
  | .bAll x b φ, ρ => by
      have hL : (fun U => ((E U).map fun f => f.bEval α).length) = fun U => (E U).length := by
        funext U; simp
      simp only [bformTranslate, satSigmaB0, NumTerm.eval, hL, bEval_bBigAnd, List.all_map]
      congr 1; funext k; exact bEval_bformTranslate_eq_satSigmaB0 α E φ (updateEnv ρ x k)
  | .bEx x b φ, ρ => by
      have hL : (fun U => ((E U).map fun f => f.bEval α).length) = fun U => (E U).length := by
        funext U; simp
      simp only [bformTranslate, satSigmaB0, NumTerm.eval, hL, bEval_balOr, List.any_map]
      congr 1; funext k; exact bEval_bformTranslate_eq_satSigmaB0 α E φ (updateEnv ρ x k)

/-- Logarithmic-depth multiplier `φ.bformLogCoeff` controlling the `O(log B)` depth overhead of
translating a `Σ^B_0` formula `φ` into `BForm`. -/
def _root_.PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form.bformLogCoeff : SigmaB0Form → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .const _ | .mem _ _ => 0
  | .neg φ => φ.bformLogCoeff
  | .and φ ψ | .or φ ψ => max φ.bformLogCoeff ψ.bformLogCoeff
  | .bAll _ b φ | .bEx _ b φ => b.polyExp + (b.polyExp + 1) * φ.bformLogCoeff

/-- Constant-depth additive offset `φ.bformDepthConst` of `bformTranslate ρ E φ`. -/
def _root_.PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form.bformDepthConst : SigmaB0Form → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .const _ | .mem _ _ => 0
  | .neg φ => φ.bformDepthConst + 1
  | .and φ ψ | .or φ ψ => max φ.bformDepthConst ψ.bformDepthConst + 1
  | .bAll _ _ φ | .bEx _ _ φ => φ.bformDepthConst + 2

/-- Polynomial-size exponent `φ.bformSizeExp` controlling `(bformTranslate ρ E φ).bSize ≤ B ^ e * S`. -/
def _root_.PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form.bformSizeExp : SigmaB0Form → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .const _ | .mem _ _ => 1
  | .neg φ => φ.bformSizeExp + 1
  | .and φ ψ | .or φ ψ => max φ.bformSizeExp ψ.bformSizeExp + 2
  | .bAll _ b φ | .bEx _ b φ => b.polyExp * (φ.bformSizeExp + 1) + 2

/-- Logarithmic depth bound on `bformTranslate`: for `2 ≤ B`, `(bformTranslate ρ E φ).bDepth` is
bounded by `D + φ.bformLogCoeff * (Nat.log2 B + 1) + φ.bformDepthConst`. -/
theorem bDepth_bformTranslate_le : ∀ (φ : SigmaB0Form) (B D S : Nat),
    2 ≤ B → ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
      (∀ x, ρ x ≤ B) → BFormEnvBounded B D S E →
      (bformTranslate ρ E φ).bDepth ≤ D + φ.bformLogCoeff * (Nat.log2 B + 1) + φ.bformDepthConst
  | .eq _ _, _, D, _, _, ρ, E, _, _ => by
      dsimp only [bformTranslate, SigmaB0Form.bformLogCoeff, SigmaB0Form.bformDepthConst]
      split <;> simp [BForm.bDepth]
  | .le _ _, _, D, _, _, ρ, E, _, _ => by
      dsimp only [bformTranslate, SigmaB0Form.bformLogCoeff, SigmaB0Form.bformDepthConst]
      split <;> simp [BForm.bDepth]
  | .lt _ _, _, D, _, _, ρ, E, _, _ => by
      dsimp only [bformTranslate, SigmaB0Form.bformLogCoeff, SigmaB0Form.bformDepthConst]
      split <;> simp [BForm.bDepth]
  | .const b, _, D, _, _, _, _, _, _ => by
      cases b <;> simp [bformTranslate, BForm.bDepth]
  | .mem t U, _, D, _, _, ρ, E, _, hE => by
      dsimp only [bformTranslate, SigmaB0Form.bformLogCoeff, SigmaB0Form.bformDepthConst]
      by_cases hi : t.evalLen ρ (fun V => (E V).length) < (E U).length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        have := (hE.2 U _ (List.getElem_mem hi)).1; omega
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        simp [BForm.bDepth]
  | .neg φ, B, D, S, hB, ρ, E, hρ, hE => by
      have ih := bDepth_bformTranslate_le φ B D S hB ρ E hρ hE
      simp only [bformTranslate, BForm.bDepth, SigmaB0Form.bformLogCoeff, SigmaB0Form.bformDepthConst]
      omega
  | .and φ ψ, B, D, S, hB, ρ, E, hρ, hE => by
      have ih1 := bDepth_bformTranslate_le φ B D S hB ρ E hρ hE
      have ih2 := bDepth_bformTranslate_le ψ B D S hB ρ E hρ hE
      have hm1 := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_left φ.bformLogCoeff ψ.bformLogCoeff)
      have hm2 := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right φ.bformLogCoeff ψ.bformLogCoeff)
      simp only [bformTranslate, BForm.bDepth, SigmaB0Form.bformLogCoeff, SigmaB0Form.bformDepthConst]
      omega
  | .or φ ψ, B, D, S, hB, ρ, E, hρ, hE => by
      have ih1 := bDepth_bformTranslate_le φ B D S hB ρ E hρ hE
      have ih2 := bDepth_bformTranslate_le ψ B D S hB ρ E hρ hE
      have hm1 := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_left φ.bformLogCoeff ψ.bformLogCoeff)
      have hm2 := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right φ.bformLogCoeff ψ.bformLogCoeff)
      simp only [bformTranslate, BForm.bDepth, SigmaB0Form.bformLogCoeff, SigmaB0Form.bformDepthConst]
      omega
  | .bAll x b φ, B, D, S, hB, ρ, E, hρ, hE => by
      let m := b.evalLen ρ (fun U => (E U).length)
      let B' := B ^ b.polyExp
      have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
      have hB'2 : 2 ≤ B' := Nat.le_trans hB hBB'
      have hm : m ≤ B' := NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 b
      have hlog_B' : Nat.log2 B' + 1 ≤ (b.polyExp + 1) * (Nat.log2 B + 1) := by
        have h1 := nat_log2_pow_le B b.polyExp
        dsimp only [B']; rw [Nat.add_mul, Nat.one_mul]; omega
      have hlog_m : Nat.log2 m ≤ b.polyExp * (Nat.log2 B + 1) :=
        Nat.le_trans (nat_log2_mono hm) (nat_log2_pow_le B b.polyExp)
      let Dsub := D + φ.bformLogCoeff * (Nat.log2 B' + 1) + φ.bformDepthConst
      have hmemD : ∀ f ∈ (List.range m).map (fun k => bformTranslate (updateEnv ρ x k) E φ),
          f.bDepth ≤ Dsub := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
        have hklt : k < m := List.mem_range.mp hk
        have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        exact bDepth_bformTranslate_le φ B' D S hB'2 _ E hρ'
          (hE.mono hBB' (Nat.le_refl D) (Nat.le_refl S))
      have hbig := bDepth_bBigAnd_le _ Dsub hmemD
      rw [List.length_map, List.length_range] at hbig
      have hmul : φ.bformLogCoeff * (Nat.log2 B' + 1) ≤
          (b.polyExp + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) := by
        calc φ.bformLogCoeff * (Nat.log2 B' + 1)
            ≤ φ.bformLogCoeff * ((b.polyExp + 1) * (Nat.log2 B + 1)) :=
              Nat.mul_le_mul_left _ hlog_B'
          _ = (b.polyExp + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) := by
              rw [← Nat.mul_assoc, Nat.mul_comm φ.bformLogCoeff]
      have hsum : b.polyExp * (Nat.log2 B + 1) +
          (b.polyExp + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) =
          (b.polyExp + (b.polyExp + 1) * φ.bformLogCoeff) * (Nat.log2 B + 1) :=
        (Nat.add_mul _ _ _).symm
      dsimp only [bformTranslate, SigmaB0Form.bformLogCoeff, SigmaB0Form.bformDepthConst]
      change (bBigAnd ((List.range m).map fun k => bformTranslate (updateEnv ρ x k) E φ)).bDepth ≤ _
      dsimp only [Dsub] at hbig; omega
  | .bEx x b φ, B, D, S, hB, ρ, E, hρ, hE => by
      let m := b.evalLen ρ (fun U => (E U).length)
      let B' := B ^ b.polyExp
      have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
      have hB'2 : 2 ≤ B' := Nat.le_trans hB hBB'
      have hm : m ≤ B' := NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 b
      have hlog_B' : Nat.log2 B' + 1 ≤ (b.polyExp + 1) * (Nat.log2 B + 1) := by
        have h1 := nat_log2_pow_le B b.polyExp
        dsimp only [B']; rw [Nat.add_mul, Nat.one_mul]; omega
      have hlog_m : Nat.log2 m ≤ b.polyExp * (Nat.log2 B + 1) :=
        Nat.le_trans (nat_log2_mono hm) (nat_log2_pow_le B b.polyExp)
      let Dsub := D + φ.bformLogCoeff * (Nat.log2 B' + 1) + φ.bformDepthConst
      have hmemD : ∀ f ∈ (List.range m).map (fun k => bformTranslate (updateEnv ρ x k) E φ),
          f.bDepth ≤ Dsub := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
        have hklt : k < m := List.mem_range.mp hk
        have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        exact bDepth_bformTranslate_le φ B' D S hB'2 _ E hρ'
          (hE.mono hBB' (Nat.le_refl D) (Nat.le_refl S))
      have hbig := bDepth_balOr_le _ Dsub hmemD
      rw [List.length_map, List.length_range] at hbig
      have hmul : φ.bformLogCoeff * (Nat.log2 B' + 1) ≤
          (b.polyExp + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) := by
        calc φ.bformLogCoeff * (Nat.log2 B' + 1)
            ≤ φ.bformLogCoeff * ((b.polyExp + 1) * (Nat.log2 B + 1)) :=
              Nat.mul_le_mul_left _ hlog_B'
          _ = (b.polyExp + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) := by
              rw [← Nat.mul_assoc, Nat.mul_comm φ.bformLogCoeff]
      have hsum : b.polyExp * (Nat.log2 B + 1) +
          (b.polyExp + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) =
          (b.polyExp + (b.polyExp + 1) * φ.bformLogCoeff) * (Nat.log2 B + 1) :=
        (Nat.add_mul _ _ _).symm
      dsimp only [bformTranslate, SigmaB0Form.bformLogCoeff, SigmaB0Form.bformDepthConst]
      change (balOr ((List.range m).map fun k => bformTranslate (updateEnv ρ x k) E φ)).bDepth ≤ _
      dsimp only [Dsub] at hbig; omega

/-- Polynomial size bound on `bformTranslate`: for `2 ≤ B` and `1 ≤ S`,
`(bformTranslate ρ E φ).bSize ≤ B ^ φ.bformSizeExp * S`. -/
theorem bSize_bformTranslate_le : ∀ (φ : SigmaB0Form) (B D S : Nat),
    2 ≤ B → 1 ≤ S → ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
      (∀ x, ρ x ≤ B) → BFormEnvBounded B D S E →
      (bformTranslate ρ E φ).bSize ≤ B ^ φ.bformSizeExp * S
  | .eq _ _, B, _, S, hB, hS, _, _, _, _ => by
      dsimp only [bformTranslate, SigmaB0Form.bformSizeExp]
      have h1 : 1 ≤ B ^ 1 * S := Nat.mul_pos (by simp; omega) hS
      split <;> simp only [BForm.bSize] <;> omega
  | .le _ _, B, _, S, hB, hS, _, _, _, _ => by
      dsimp only [bformTranslate, SigmaB0Form.bformSizeExp]
      have h1 : 1 ≤ B ^ 1 * S := Nat.mul_pos (by simp; omega) hS
      split <;> simp only [BForm.bSize] <;> omega
  | .lt _ _, B, _, S, hB, hS, _, _, _, _ => by
      dsimp only [bformTranslate, SigmaB0Form.bformSizeExp]
      have h1 : 1 ≤ B ^ 1 * S := Nat.mul_pos (by simp; omega) hS
      split <;> simp only [BForm.bSize] <;> omega
  | .const b, B, _, S, hB, hS, _, _, _, _ => by
      dsimp only [bformTranslate, SigmaB0Form.bformSizeExp]
      have h1 : 1 ≤ B ^ 1 * S := Nat.mul_pos (by simp; omega) hS
      cases b <;> exact h1
  | .mem t U, B, _, S, hB, hS, ρ, E, _, hE => by
      dsimp only [bformTranslate, SigmaB0Form.bformSizeExp]
      have hg := (bformEnvBounded_getD hE hS U (t.evalLen ρ (fun V => (E V).length))).2
      have hS1 : S ≤ B ^ 1 * S := Nat.le_mul_of_pos_left S (by simp; omega)
      omega
  | .neg φ, B, D, S, hB, hS, ρ, E, hρ, hE => by
      have ih := bSize_bformTranslate_le φ B D S hB hS ρ E hρ hE
      have hpos : 1 ≤ B ^ φ.bformSizeExp * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have h2 : 2 * (B ^ φ.bformSizeExp * S) ≤ B ^ (φ.bformSizeExp + 1) * S := by
        rw [Nat.pow_succ, Nat.mul_comm _ B, Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ hB
      simp only [bformTranslate, BForm.bSize, SigmaB0Form.bformSizeExp]; omega
  | .and φ ψ, B, D, S, hB, hS, ρ, E, hρ, hE => by
      have ih1 := bSize_bformTranslate_le φ B D S hB hS ρ E hρ hE
      have ih2 := bSize_bformTranslate_le ψ B D S hB hS ρ E hρ hE
      let m := max φ.bformSizeExp ψ.bformSizeExp
      have hm1 := Nat.mul_le_mul_right S
        (Nat.pow_le_pow_right (by omega : 0 < B) (Nat.le_max_left φ.bformSizeExp ψ.bformSizeExp))
      have hm2 := Nat.mul_le_mul_right S
        (Nat.pow_le_pow_right (by omega : 0 < B) (Nat.le_max_right φ.bformSizeExp ψ.bformSizeExp))
      have hpos : 1 ≤ B ^ m * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have h4 : 4 * (B ^ m * S) ≤ B ^ (m + 2) * S := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right S (pow_mul_factor_le hB (Nat.le_refl m) (pow2_ge_4 hB))
      simp only [bformTranslate, BForm.bSize, SigmaB0Form.bformSizeExp]; dsimp only [m] at *; omega
  | .or φ ψ, B, D, S, hB, hS, ρ, E, hρ, hE => by
      have ih1 := bSize_bformTranslate_le φ B D S hB hS ρ E hρ hE
      have ih2 := bSize_bformTranslate_le ψ B D S hB hS ρ E hρ hE
      let m := max φ.bformSizeExp ψ.bformSizeExp
      have hm1 := Nat.mul_le_mul_right S
        (Nat.pow_le_pow_right (by omega : 0 < B) (Nat.le_max_left φ.bformSizeExp ψ.bformSizeExp))
      have hm2 := Nat.mul_le_mul_right S
        (Nat.pow_le_pow_right (by omega : 0 < B) (Nat.le_max_right φ.bformSizeExp ψ.bformSizeExp))
      have hpos : 1 ≤ B ^ m * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have h4 : 4 * (B ^ m * S) ≤ B ^ (m + 2) * S := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right S (pow_mul_factor_le hB (Nat.le_refl m) (pow2_ge_4 hB))
      simp only [bformTranslate, BForm.bSize, SigmaB0Form.bformSizeExp]; dsimp only [m] at *; omega
  | .bAll x b φ, B, D, S, hB, hS, ρ, E, hρ, hE => by
      let m := b.evalLen ρ (fun U => (E U).length)
      let B' := B ^ b.polyExp
      have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
      have hB'2 : 2 ≤ B' := Nat.le_trans hB hBB'
      have hm : m ≤ B' := NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 b
      let fs := (List.range m).map fun k => bformTranslate (updateEnv ρ x k) E φ
      have hsum : bSumSize fs ≤ B' * (B' ^ φ.bformSizeExp * S) := by
        have h1 := bSumSize_le_length_mul (B' ^ φ.bformSizeExp * S) fs (fun f hf => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
          have hklt : k < m := List.mem_range.mp hk
          have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
            by_cases hy : y = x
            · subst hy; rw [updateEnv_same]; omega
            · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
          exact bSize_bformTranslate_le φ B' D S hB'2 hS _ E hρ'
            (hE.mono hBB' (Nat.le_refl D) (Nat.le_refl S)))
        rw [show fs.length = m by simp [fs]] at h1
        exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hm)
      have hbig : (bBigAnd fs).bSize ≤ 2 * bSumSize fs + 1 := bSize_bBigAnd_le fs
      have heq : B' * (B' ^ φ.bformSizeExp * S) = B ^ (b.polyExp * (φ.bformSizeExp + 1)) * S := by
        dsimp only [B']
        rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      have hpos : 1 ≤ B ^ (b.polyExp * (φ.bformSizeExp + 1)) * S :=
        Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have h4 : 4 * (B ^ (b.polyExp * (φ.bformSizeExp + 1)) * S) ≤
          B ^ (b.polyExp * (φ.bformSizeExp + 1) + 2) * S := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right S (pow_mul_factor_le hB (Nat.le_refl _) (pow2_ge_4 hB))
      dsimp only [bformTranslate, SigmaB0Form.bformSizeExp]
      change (bBigAnd fs).bSize ≤ _
      omega
  | .bEx x b φ, B, D, S, hB, hS, ρ, E, hρ, hE => by
      let m := b.evalLen ρ (fun U => (E U).length)
      let B' := B ^ b.polyExp
      have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
      have hB'2 : 2 ≤ B' := Nat.le_trans hB hBB'
      have hm : m ≤ B' := NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 b
      let fs := (List.range m).map fun k => bformTranslate (updateEnv ρ x k) E φ
      have hsum : bSumSize fs ≤ B' * (B' ^ φ.bformSizeExp * S) := by
        have h1 := bSumSize_le_length_mul (B' ^ φ.bformSizeExp * S) fs (fun f hf => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
          have hklt : k < m := List.mem_range.mp hk
          have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
            by_cases hy : y = x
            · subst hy; rw [updateEnv_same]; omega
            · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
          exact bSize_bformTranslate_le φ B' D S hB'2 hS _ E hρ'
            (hE.mono hBB' (Nat.le_refl D) (Nat.le_refl S)))
        rw [show fs.length = m by simp [fs]] at h1
        exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hm)
      have hbig : (balOr fs).bSize ≤ 2 * bSumSize fs + 1 := bSize_balOr_le fs
      have heq : B' * (B' ^ φ.bformSizeExp * S) = B ^ (b.polyExp * (φ.bformSizeExp + 1)) * S := by
        dsimp only [B']
        rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      have hpos : 1 ≤ B ^ (b.polyExp * (φ.bformSizeExp + 1)) * S :=
        Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have h4 : 4 * (B ^ (b.polyExp * (φ.bformSizeExp + 1)) * S) ≤
          B ^ (b.polyExp * (φ.bformSizeExp + 1) + 2) * S := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right S (pow_mul_factor_le hB (Nat.le_refl _) (pow2_ge_4 hB))
      dsimp only [bformTranslate, SigmaB0Form.bformSizeExp]
      change (balOr fs).bSize ≤ _
      omega

/-- Congruence of `NumTerm.evalLen` on numeric environments agreeing up to `t.maxVar`. -/
theorem evalLen_congr_maxVar (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ z ≤ t.maxVar, ρ₁ z = ρ₂ z) → t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var x, h => h x (Nat.le_refl x)
  | .add t₁ t₂, h =>
      congrArg₂ (· + ·)
        (evalLen_congr_maxVar ρ₁ ρ₂ L t₁ (fun z hz => h z (Nat.le_trans hz (Nat.le_max_left _ _))))
        (evalLen_congr_maxVar ρ₁ ρ₂ L t₂ (fun z hz => h z (Nat.le_trans hz (Nat.le_max_right _ _))))
  | .mul t₁ t₂, h =>
      congrArg₂ (· * ·)
        (evalLen_congr_maxVar ρ₁ ρ₂ L t₁ (fun z hz => h z (Nat.le_trans hz (Nat.le_max_left _ _))))
        (evalLen_congr_maxVar ρ₁ ρ₂ L t₂ (fun z hz => h z (Nat.le_trans hz (Nat.le_max_right _ _))))

/-- Congruence of `bformTranslate` on numeric environments agreeing up to `φ.maxVar`. -/
theorem bformTranslate_congr_env (E : Nat → List BForm) :
    ∀ (φ : SigmaB0Form) (ρ₁ ρ₂ : Nat → Nat),
      (∀ z ≤ φ.maxVar, ρ₁ z = ρ₂ z) →
      bformTranslate ρ₁ E φ = bformTranslate ρ₂ E φ
  | .eq t₁ t₂, ρ₁, ρ₂, h | .le t₁ t₂, ρ₁, ρ₂, h | .lt t₁ t₂, ρ₁, ρ₂, h => by
      have h1 := evalLen_congr_maxVar ρ₁ ρ₂ (fun U => (E U).length) t₁
        (fun z hz => h z (Nat.le_trans hz (Nat.le_max_left _ _)))
      have h2 := evalLen_congr_maxVar ρ₁ ρ₂ (fun U => (E U).length) t₂
        (fun z hz => h z (Nat.le_trans hz (Nat.le_max_right _ _)))
      simp only [bformTranslate, h1, h2]
  | .const _, _, _, _ => rfl
  | .mem t U, ρ₁, ρ₂, h => by
      simp only [bformTranslate, evalLen_congr_maxVar ρ₁ ρ₂ (fun V => (E V).length) t h]
  | .neg φ, ρ₁, ρ₂, h =>
      congrArg BForm.neg (bformTranslate_congr_env E φ ρ₁ ρ₂ h)
  | .and φ ψ, ρ₁, ρ₂, h =>
      congrArg₂ BForm.and
        (bformTranslate_congr_env E φ ρ₁ ρ₂ (fun z hz => h z (Nat.le_trans hz (Nat.le_max_left _ _))))
        (bformTranslate_congr_env E ψ ρ₁ ρ₂ (fun z hz => h z (Nat.le_trans hz (Nat.le_max_right _ _))))
  | .or φ ψ, ρ₁, ρ₂, h =>
      congrArg₂ BForm.or
        (bformTranslate_congr_env E φ ρ₁ ρ₂ (fun z hz => h z (Nat.le_trans hz (Nat.le_max_left _ _))))
        (bformTranslate_congr_env E ψ ρ₁ ρ₂ (fun z hz => h z (Nat.le_trans hz (Nat.le_max_right _ _))))
  | .bAll x b φ, ρ₁, ρ₂, h => by
      have hb := evalLen_congr_maxVar ρ₁ ρ₂ (fun U => (E U).length) b
        (fun z hz => h z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
      dsimp only [bformTranslate]; rw [hb]; congr 1
      apply List.map_congr_left; intro k _
      refine bformTranslate_congr_env E φ _ _ fun z hz => ?_
      by_cases hzx : z = x
      · subst hzx; simp
      · simp only [updateEnv, hzx, ↓reduceIte]
        exact h z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .bEx x b φ, ρ₁, ρ₂, h => by
      have hb := evalLen_congr_maxVar ρ₁ ρ₂ (fun U => (E U).length) b
        (fun z hz => h z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
      dsimp only [bformTranslate]; rw [hb]; congr 1
      apply List.map_congr_left; intro k _
      refine bformTranslate_congr_env E φ _ _ fun z hz => ?_
      by_cases hzx : z = x
      · subst hzx; simp
      · simp only [updateEnv, hzx, ↓reduceIte]
        exact h z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

private theorem freshen_snd_ge :
    ∀ (φ : SigmaB0Form) (rn : Nat → Nat) (next : Nat),
      next ≤ (φ.freshen rn next).2
  | .eq _ _, _, _ | .le _ _, _, _ | .lt _ _, _, _ | .mem _ _, _, _ | .const _, _, _ => Nat.le_refl _
  | .neg φ, rn, next => freshen_snd_ge φ rn next
  | .and φ ψ, rn, next | .or φ ψ, rn, next =>
      Nat.le_trans (freshen_snd_ge φ rn next) (freshen_snd_ge ψ rn (φ.freshen rn next).2)
  | .bAll x _ φ, rn, next | .bEx x _ φ, rn, next =>
      Nat.le_trans (Nat.le_succ next) (freshen_snd_ge φ (updateEnv rn x next) (next + 1))

/-- Exact invariance of `bformTranslate` under bound-variable freshening `SigmaB0Form.freshen`. -/
theorem bformTranslate_freshen (E : Nat → List BForm) :
    ∀ (φ : SigmaB0Form) (rn : Nat → Nat) (next : Nat) (ρ₁ ρ₂ : Nat → Nat),
      (∀ z ≤ φ.maxVar, ρ₁ (rn z) = ρ₂ z) →
      (∀ z ≤ φ.maxVar, rn z < next) →
      bformTranslate ρ₁ E (φ.freshen rn next).1 = bformTranslate ρ₂ E φ
  | .eq t₁ t₂, rn, _, ρ₁, ρ₂, h, _ | .le t₁ t₂, rn, _, ρ₁, ρ₂, h, _ | .lt t₁ t₂, rn, _, ρ₁, ρ₂, h, _ => by
      have h1 := NumTerm.evalLen_mapVar rn ρ₂ ρ₁ (fun U => (E U).length) t₁
        (fun z hz => h z (Nat.le_trans hz (Nat.le_max_left _ _)))
      have h2 := NumTerm.evalLen_mapVar rn ρ₂ ρ₁ (fun U => (E U).length) t₂
        (fun z hz => h z (Nat.le_trans hz (Nat.le_max_right _ _)))
      simp only [SigmaB0Form.freshen, bformTranslate, h1, h2]
  | .const _, _, _, _, _, _, _ => rfl
  | .mem t U, rn, _, ρ₁, ρ₂, h, _ => by
      simp only [SigmaB0Form.freshen, bformTranslate,
        NumTerm.evalLen_mapVar rn ρ₂ ρ₁ (fun V => (E V).length) t h]
  | .neg φ, rn, next, ρ₁, ρ₂, h, hlt =>
      congrArg BForm.neg (bformTranslate_freshen E φ rn next ρ₁ ρ₂ h hlt)
  | .and φ ψ, rn, next, ρ₁, ρ₂, h, hlt => by
      have hle : next ≤ (φ.freshen rn next).2 := freshen_snd_ge φ rn next
      dsimp only [SigmaB0Form.freshen, bformTranslate]
      exact congrArg₂ BForm.and
        (bformTranslate_freshen E φ rn next ρ₁ ρ₂
          (fun z hz => h z (Nat.le_trans hz (Nat.le_max_left _ _)))
          (fun z hz => hlt z (Nat.le_trans hz (Nat.le_max_left _ _))))
        (bformTranslate_freshen E ψ rn (φ.freshen rn next).2 ρ₁ ρ₂
          (fun z hz => h z (Nat.le_trans hz (Nat.le_max_right _ _)))
          (fun z hz => Nat.lt_of_lt_of_le (hlt z (Nat.le_trans hz (Nat.le_max_right _ _))) hle))
  | .or φ ψ, rn, next, ρ₁, ρ₂, h, hlt => by
      have hle : next ≤ (φ.freshen rn next).2 := freshen_snd_ge φ rn next
      dsimp only [SigmaB0Form.freshen, bformTranslate]
      exact congrArg₂ BForm.or
        (bformTranslate_freshen E φ rn next ρ₁ ρ₂
          (fun z hz => h z (Nat.le_trans hz (Nat.le_max_left _ _)))
          (fun z hz => hlt z (Nat.le_trans hz (Nat.le_max_left _ _))))
        (bformTranslate_freshen E ψ rn (φ.freshen rn next).2 ρ₁ ρ₂
          (fun z hz => h z (Nat.le_trans hz (Nat.le_max_right _ _)))
          (fun z hz => Nat.lt_of_lt_of_le (hlt z (Nat.le_trans hz (Nat.le_max_right _ _))) hle))
  | .bAll x b φ, rn, next, ρ₁, ρ₂, h, hlt => by
      have hb := NumTerm.evalLen_mapVar rn ρ₂ ρ₁ (fun U => (E U).length) b
        (fun z hz => h z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
      dsimp only [SigmaB0Form.freshen, bformTranslate]; rw [hb]; congr 1
      apply List.map_congr_left; intro k _
      refine bformTranslate_freshen E φ (updateEnv rn x next) (next + 1)
        (updateEnv ρ₁ next k) (updateEnv ρ₂ x k) ?_ ?_
      · intro z hz
        by_cases hzx : z = x
        · subst hzx; simp [updateEnv]
        · have hne : rn z ≠ next := Nat.ne_of_lt
            (hlt z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          simp only [updateEnv, hzx, hne, ↓reduceIte]
          exact h z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      · intro z hz
        by_cases hzx : z = x
        · subst hzx; simp [updateEnv]
        · simp only [updateEnv, hzx, ↓reduceIte]
          exact Nat.lt_succ_of_lt
            (hlt z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  | .bEx x b φ, rn, next, ρ₁, ρ₂, h, hlt => by
      have hb := NumTerm.evalLen_mapVar rn ρ₂ ρ₁ (fun U => (E U).length) b
        (fun z hz => h z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
      dsimp only [SigmaB0Form.freshen, bformTranslate]; rw [hb]; congr 1
      apply List.map_congr_left; intro k _
      refine bformTranslate_freshen E φ (updateEnv rn x next) (next + 1)
        (updateEnv ρ₁ next k) (updateEnv ρ₂ x k) ?_ ?_
      · intro z hz
        by_cases hzx : z = x
        · subst hzx; simp [updateEnv]
        · have hne : rn z ≠ next := Nat.ne_of_lt
            (hlt z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          simp only [updateEnv, hzx, hne, ↓reduceIte]
          exact h z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      · intro z hz
        by_cases hzx : z = x
        · subst hzx; simp [updateEnv]
        · simp only [updateEnv, hzx, ↓reduceIte]
          exact Nat.lt_succ_of_lt
            (hlt z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))

private theorem bformTranslate_substNumRaw (x : Nat) (s : NumTerm) (E : Nat → List BForm) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat), φ.boundVarsGe (s.maxVar + 1) →
      bformTranslate ρ E (φ.substNumRaw x s) =
        bformTranslate (updateEnv ρ x (s.evalLen ρ (fun U => (E U).length))) E φ
  | .eq t₁ t₂, ρ, _ | .le t₁ t₂, ρ, _ | .lt t₁ t₂, ρ, _ => by
      simp only [SigmaB0Form.substNumRaw, bformTranslate, NumTerm.evalLen_substNum]
  | .const _, _, _ => rfl
  | .mem t U, ρ, _ => by
      simp only [SigmaB0Form.substNumRaw, bformTranslate, NumTerm.evalLen_substNum]
  | .neg φ, ρ, hbv => congrArg BForm.neg (bformTranslate_substNumRaw x s E φ ρ hbv)
  | .and φ ψ, ρ, hbv =>
      congrArg₂ BForm.and (bformTranslate_substNumRaw x s E φ ρ hbv.1)
        (bformTranslate_substNumRaw x s E ψ ρ hbv.2)
  | .or φ ψ, ρ, hbv =>
      congrArg₂ BForm.or (bformTranslate_substNumRaw x s E φ ρ hbv.1)
        (bformTranslate_substNumRaw x s E ψ ρ hbv.2)
  | .bAll y b φ, ρ, hbv => by
      dsimp only [SigmaB0Form.substNumRaw, bformTranslate]
      rw [NumTerm.evalLen_substNum]
      congr 1; apply List.map_congr_left; intro k _
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]
        exact bformTranslate_congr_env E φ _ _ fun z _ => by
          by_cases hzy : z = y <;> simp [updateEnv, hzy]
      · simp only [hyx, ↓reduceIte]
        rw [bformTranslate_substNumRaw x s E φ (updateEnv ρ y k) hbv.2]
        rw [evalLen_update_above s ρ _ y k (by have := hbv.1; omega)]
        exact bformTranslate_congr_env E φ _ _ fun z _ => by
          by_cases hzx : z = x
          · subst hzx; simp [updateEnv, Ne.symm hyx]
          · by_cases hzy : z = y
            · subst hzy; simp [updateEnv, hyx]
            · simp [updateEnv, hzx, hzy]
  | .bEx y b φ, ρ, hbv => by
      dsimp only [SigmaB0Form.substNumRaw, bformTranslate]
      rw [NumTerm.evalLen_substNum]
      congr 1; apply List.map_congr_left; intro k _
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]
        exact bformTranslate_congr_env E φ _ _ fun z _ => by
          by_cases hzy : z = y <;> simp [updateEnv, hzy]
      · simp only [hyx, ↓reduceIte]
        rw [bformTranslate_substNumRaw x s E φ (updateEnv ρ y k) hbv.2]
        rw [evalLen_update_above s ρ _ y k (by have := hbv.1; omega)]
        exact bformTranslate_congr_env E φ _ _ fun z _ => by
          by_cases hzx : z = x
          · subst hzx; simp [updateEnv, Ne.symm hyx]
          · by_cases hzy : z = y
            · subst hzy; simp [updateEnv, hyx]
            · simp [updateEnv, hzx, hzy]

/-- Exact invariance of `bformTranslate` under capture-free numeric term substitution `φ.substNum x s`. -/
theorem bformTranslate_substNum (x : Nat) (s : NumTerm) (E : Nat → List BForm)
    (φ : SigmaB0Form) (ρ : Nat → Nat) :
    bformTranslate ρ E (φ.substNum x s) =
      bformTranslate (updateEnv ρ x (s.evalLen ρ (fun U => (E U).length))) E φ := by
  dsimp only [SigmaB0Form.substNum]
  let next := max φ.maxVar s.maxVar + 1
  have hbv : (φ.freshen id next).1.boundVarsGe (s.maxVar + 1) :=
    boundVarsGe_mono (by dsimp only [next]; omega) _ (φ.freshen_boundVarsGe id next)
  rw [bformTranslate_substNumRaw x s E (φ.freshen id next).1 ρ hbv]
  exact bformTranslate_freshen E φ id next _ _ (fun _ _ => rfl) (fun y hy => by dsimp only [id, next]; omega)

private theorem evalLen_renameStr (Y Z : Nat) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, (numTermRenameStr Y Z t).evalLen ρ L = t.evalLen ρ (updateEnv L Y (L Z))
  | .zero | .one | .var _ => rfl
  | .add t₁ t₂ => congrArg₂ (· + ·) (evalLen_renameStr Y Z ρ L t₁) (evalLen_renameStr Y Z ρ L t₂)
  | .mul t₁ t₂ => congrArg₂ (· * ·) (evalLen_renameStr Y Z ρ L t₁) (evalLen_renameStr Y Z ρ L t₂)
  | .len X => by dsimp only [numTermRenameStr, NumTerm.evalLen]; by_cases hX : X = Y <;> simp [updateEnv, hX]

/-- Exact invariance of `bformTranslate` under string-variable renaming `sigmaB0RenameStr Y Z`. -/
theorem bformTranslate_renameStr (Y Z : Nat) (E : Nat → List BForm) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat),
      bformTranslate ρ E (sigmaB0RenameStr Y Z φ) =
        bformTranslate ρ (updateEnv E Y (E Z)) φ
  | .eq t₁ t₂, ρ | .le t₁ t₂, ρ | .lt t₁ t₂, ρ => by
      have hL : (fun U => (updateEnv E Y (E Z) U).length) =
          updateEnv (fun U => (E U).length) Y (E Z).length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      simp only [sigmaB0RenameStr, bformTranslate, hL, evalLen_renameStr]
  | .const _, _ => rfl
  | .mem t X, ρ => by
      have hL : (fun U => (updateEnv E Y (E Z) U).length) =
          updateEnv (fun U => (E U).length) Y (E Z).length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      simp only [sigmaB0RenameStr, bformTranslate, hL, evalLen_renameStr]
      by_cases hX : X = Y <;> simp [updateEnv, hX]
  | .neg φ, ρ => congrArg BForm.neg (bformTranslate_renameStr Y Z E φ ρ)
  | .and φ ψ, ρ =>
      congrArg₂ BForm.and (bformTranslate_renameStr Y Z E φ ρ) (bformTranslate_renameStr Y Z E ψ ρ)
  | .or φ ψ, ρ =>
      congrArg₂ BForm.or (bformTranslate_renameStr Y Z E φ ρ) (bformTranslate_renameStr Y Z E ψ ρ)
  | .bAll x b φ, ρ => by
      have hL : (fun U => (updateEnv E Y (E Z) U).length) =
          updateEnv (fun U => (E U).length) Y (E Z).length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      simp only [sigmaB0RenameStr, bformTranslate, hL, evalLen_renameStr]
      congr 1; apply List.map_congr_left; intro k _
      exact bformTranslate_renameStr Y Z E φ (updateEnv ρ x k)
  | .bEx x b φ, ρ => by
      have hL : (fun U => (updateEnv E Y (E Z) U).length) =
          updateEnv (fun U => (E U).length) Y (E Z).length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      simp only [sigmaB0RenameStr, bformTranslate, hL, evalLen_renameStr]
      congr 1; apply List.map_congr_left; intro k _
      exact bformTranslate_renameStr Y Z E φ (updateEnv ρ x k)

/-- Updating an unused string variable `Y` (`φ.hasStrVar Y = false`) leaves `bformTranslate`
unchanged. -/
theorem bformTranslate_updateStr_unused (Y : Nat) (fs : List BForm) (E : Nat → List BForm) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat),
      φ.hasStrVar Y = false →
      bformTranslate ρ (updateEnv E Y fs) φ = bformTranslate ρ E φ
  | .eq t₁ t₂, ρ, h | .le t₁ t₂, ρ, h | .lt t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      have hL : (fun U => (updateEnv E Y fs U).length) =
          updateEnv (fun U => (E U).length) Y fs.length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      simp only [bformTranslate, hL,
        evalLen_updateStr_unused Y fs.length ρ _ t₁ h.1,
        evalLen_updateStr_unused Y fs.length ρ _ t₂ h.2]
  | .const _, _, _ => rfl
  | .mem t X, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      have hL : (fun U => (updateEnv E Y fs U).length) =
          updateEnv (fun U => (E U).length) Y fs.length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      simp only [bformTranslate, hL, updateEnv_ne _ _ h.2,
        evalLen_updateStr_unused Y fs.length ρ _ t h.1]
  | .neg φ, ρ, h => congrArg BForm.neg (bformTranslate_updateStr_unused Y fs E φ ρ h)
  | .and φ ψ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ BForm.and
        (bformTranslate_updateStr_unused Y fs E φ ρ h.1)
        (bformTranslate_updateStr_unused Y fs E ψ ρ h.2)
  | .or φ ψ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ BForm.or
        (bformTranslate_updateStr_unused Y fs E φ ρ h.1)
        (bformTranslate_updateStr_unused Y fs E ψ ρ h.2)
  | .bAll x b φ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      have hL : (fun U => (updateEnv E Y fs U).length) =
          updateEnv (fun U => (E U).length) Y fs.length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      simp only [bformTranslate, hL, evalLen_updateStr_unused Y fs.length ρ _ b h.1]
      congr 1; apply List.map_congr_left; intro k _
      exact bformTranslate_updateStr_unused Y fs E φ (updateEnv ρ x k) h.2
  | .bEx x b φ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      have hL : (fun U => (updateEnv E Y fs U).length) =
          updateEnv (fun U => (E U).length) Y fs.length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      simp only [bformTranslate, hL, evalLen_updateStr_unused Y fs.length ρ _ b h.1]
      congr 1; apply List.map_congr_left; intro k _
      exact bformTranslate_updateStr_unused Y fs E φ (updateEnv ρ x k) h.2

private theorem env_list2_bd (A B : BForm) :
    (∀ φ ∈ ([A, B] : List BForm), φ.bDepth ≤ max A.bDepth B.bDepth) ∧
    (∀ φ ∈ ([A, B] : List BForm), φ.bSize ≤ A.bSize + B.bSize) := by
  constructor
  · intro φ hφ; simp at hφ; rcases hφ with rfl | rfl <;> omega
  · intro φ hφ; simp at hφ; rcases hφ with rfl | rfl <;> omega

private theorem dag_top_top_arith (s₁ s₂ R a b : Nat) :
    s₁ + (R + 20) * (a + b) + 20 + s₂ + (R + 20) * (a + b + 1 + b + 1) + 20 ≤
      s₁ + s₂ + (3 * R + 60) * (a + b + 2) + 80 := by
  have h1 : (R + 20) * (a + b) + (R + 20) * (a + b + 1 + b + 1) ≤ (3 * R + 60) * (a + b + 2) := by
    rw [← Nat.mul_add]
    calc (R + 20) * ((a + b) + (a + b + 1 + b + 1))
        ≤ (R + 20) * (3 * (a + b + 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = (R + 20) * 3 * (a + b + 2) := (Nat.mul_assoc _ _ _).symm
      _ = (3 * R + 60) * (a + b + 2) := by congr 1; omega
  omega

/-- Constant absorption helper `A ↔ ⊤`, `B ↔ ⊤` ⇒ `A ∧ B ↔ ⊤`. -/
private theorem dag_and_top_top {d s₁ s₂ : Nat} {A B : BForm}
    (h₁ : DAGDerives d s₁ (A.iff .top)) (h₂ : DAGDerives d s₂ (B.iff .top))
    (hd : max A.bDepth B.bDepth + 62 ≤ d) :
    DAGDerives d (s₁ + s₂ + (3 * cDAGRule + 60) * (A.bSize + B.bSize + 2) + 80)
      ((BForm.and A B).iff .top) := by
  have h1 := dag_and_top_left h₁ (B := B) (by omega)
  refine (dag_iff_trans h1 h₂ (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]
  exact dag_top_top_arith s₁ s₂ cDAGRule A.bSize B.bSize

/-- Constant absorption helper `A ↔ ⊤` ⇒ `A ∨ B ↔ ⊤`. -/
private theorem dag_or_top_left {d s₁ : Nat} {A B : BForm}
    (h₁ : DAGDerives d s₁ (A.iff .top)) (hd : max A.bDepth B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (A.bSize + B.bSize) + 20) ((BForm.or A B).iff .top) := by
  let s : BSchema := .imp (.iff (.atom 0) .top) (.iff (.or (.atom 0) (.atom 1)) .top)
  have ⟨hbD, hbS⟩ := env_list2_bd A B
  have hS : 1 ≤ A.bSize + B.bSize := by have := A.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide) (by decide) [A, B] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (A.iff .top) ((BForm.or A B).iff .top)) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.iff, BForm.bSize, Nat.add_mul]; generalize cDAGRule = R; omega

/-- Constant absorption helper `B ↔ ⊤` ⇒ `A ∨ B ↔ ⊤`. -/
private theorem dag_or_top_right {d s₁ : Nat} {A B : BForm}
    (h₁ : DAGDerives d s₁ (B.iff .top)) (hd : max A.bDepth B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (A.bSize + B.bSize) + 20) ((BForm.or A B).iff .top) := by
  let s : BSchema := .imp (.iff (.atom 1) .top) (.iff (.or (.atom 0) (.atom 1)) .top)
  have ⟨hbD, hbS⟩ := env_list2_bd A B
  have hS : 1 ≤ A.bSize + B.bSize := by have := A.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide) (by decide) [A, B] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (B.iff .top) ((BForm.or A B).iff .top)) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.iff, BForm.bSize, Nat.add_mul]; generalize cDAGRule = R; omega

/-- Constant absorption helper `A ↔ ⊥`, `B ↔ ⊥` ⇒ `A ∨ B ↔ ⊥`. -/
private theorem dag_or_bot_bot {d s₁ s₂ : Nat} {A B : BForm}
    (h₁ : DAGDerives d s₁ (A.iff .bot)) (h₂ : DAGDerives d s₂ (B.iff .bot))
    (hd : max A.bDepth B.bDepth + 62 ≤ d) :
    DAGDerives d (s₁ + s₂ + (3 * cDAGRule + 60) * (A.bSize + B.bSize + 2) + 80)
      ((BForm.or A B).iff .bot) := by
  have h1 := dag_or_bot_left h₁ (B := B) (by omega)
  refine (dag_iff_trans h1 h₂ (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]
  exact dag_top_top_arith s₁ s₂ cDAGRule A.bSize B.bSize

/-- If some entry `i₀ < l.length` is provably equivalent to `⊤`, then `balOr l ↔ ⊤`. -/
theorem dag_balOr_has_top {d s₀ : Nat} (l : List BForm) (i₀ : Nat) (hi₀ : i₀ < l.length)
    (htop : DAGDerives d s₀ ((l.getD i₀ .bot).iff .top))
    (hd : bMaxDepth l + Nat.log2 l.length + 24 ≤ d) :
    DAGDerives d (s₀ + 600 * (Nat.log2 l.length + 2) * (bSumSize l + 1) + 500 * bSumSize l + 800)
      ((balOr l).iff .top) := by
  have hmem : l.getD i₀ .bot ∈ l := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀, Option.getD_some]
    exact List.getElem_mem hi₀
  have hD := bDepth_balOr_le l (bMaxDepth l) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hS := bSize_balOr_le l
  have hDi := bDepth_le_bMaxDepth_of_mem hmem
  have hSi := bSize_le_bSumSize_of_mem hmem
  have hmpr := dag_iff_mpr htop (by simp only [BForm.bDepth]; omega)
  have hin := dag_balOr_intro (d := d) l (l.getD i₀ .bot) hmem (by omega)
  have hbwd := dag_syl hmpr hin (by simp only [BForm.bDepth]; omega)
  have hfwd := dag_weaken (balOr l)
    (DAGDerives.ax .axTop (d := d) (s := 1) (Nat.zero_le d) (Nat.le_refl 1))
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
  refine (dag_iff_intro hfwd hbwd (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)).mono
    (Nat.le_refl d) ?_
  simp only [FregeAxiom.formula, BForm.bSize] at *
  clear hfwd hbwd hmpr hin; omega

private theorem bformTranslate_arithOnly_eq_rep (E : Nat → List BForm) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat), isArithOnly φ = true →
      bformTranslate ρ (fun U => List.replicate (E U).length .bot) φ = bformTranslate ρ E φ
  | .eq _ _, _, _ | .le _ _, _, _ | .lt _ _, _, _ => by simp [bformTranslate]
  | .const _, _, _ => rfl
  | .mem _ _, _, h => by simp [isArithOnly] at h
  | .neg a, ρ, h => congrArg BForm.neg (bformTranslate_arithOnly_eq_rep E a ρ h)
  | .and a b, ρ, h => by
      simp only [isArithOnly, Bool.and_eq_true] at h
      exact congrArg₂ BForm.and (bformTranslate_arithOnly_eq_rep E a ρ h.1)
        (bformTranslate_arithOnly_eq_rep E b ρ h.2)
  | .or a b, ρ, h => by
      simp only [isArithOnly, Bool.and_eq_true] at h
      exact congrArg₂ BForm.or (bformTranslate_arithOnly_eq_rep E a ρ h.1)
        (bformTranslate_arithOnly_eq_rep E b ρ h.2)
  | .bAll _ _ a, ρ, h | .bEx _ _ a, ρ, h => by
      simp only [bformTranslate, List.length_replicate]
      congr 1; apply List.map_congr_left; intro k _
      exact bformTranslate_arithOnly_eq_rep E a _ h

/-- Depth and size bounds for arithmetic-only `Σ^B_0` formulas under `bformTranslate`. -/
theorem arithOnly_bDepth_bSize {B : Nat} (hB : 2 ≤ B) (φ : SigmaB0Form)
    (ha : isArithOnly φ = true) (ρ : Nat → Nat) (E : Nat → List BForm)
    (hρ : ∀ x, ρ x ≤ B) (hL : ∀ U, (E U).length ≤ B) :
    (bformTranslate ρ E φ).bDepth ≤ φ.bformLogCoeff * (Nat.log2 B + 1) + φ.bformDepthConst ∧
    (bformTranslate ρ E φ).bSize ≤ B ^ φ.bformSizeExp := by
  have hErep : BFormEnvBounded B 0 1 (fun U => List.replicate (E U).length .bot) :=
    ⟨fun U => by simp [hL U], fun _ _ hf => by
      have := List.eq_of_mem_replicate hf; subst this; exact ⟨Nat.zero_le 0, Nat.le_refl 1⟩⟩
  have hD := bDepth_bformTranslate_le φ B 0 1 hB ρ _ hρ hErep
  have hS := bSize_bformTranslate_le φ B 0 1 hB (Nat.le_refl 1) ρ _ hρ hErep
  rw [bformTranslate_arithOnly_eq_rep E φ ρ ha] at hD hS
  rw [Nat.mul_one] at hS
  exact ⟨by omega, hS⟩

private theorem dag_iff_bool_refl {B d : Nat} (hB : 2 ≤ B) (b : Bool) (hd : 16 ≤ d) :
    DAGDerives d (B ^ 8)
      ((if b then BForm.top else BForm.bot).iff (if b then BForm.top else BForm.bot)) := by
  have h256 : 256 ≤ B ^ 8 := by
    have := Nat.mul_le_mul (pow4_ge_16 hB) (pow4_ge_16 hB); rw [← Nat.pow_add] at this; exact this
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact (dag_iff_refl (d := d) _ (by dsimp only [BForm.bDepth]; omega)).mono (Nat.le_refl d)
      (by dsimp only [BForm.bSize]; omega)

private theorem arithOnly_quant_sz_has {B' eSub m sfs B eOut : Nat} (hB' : 2 ≤ B')
    (hm : m ≤ B') (hSfs : sfs ≤ B' * B' ^ eSub) (hbig : 65536 * B' ^ (eSub + 3) ≤ B ^ eOut) :
    B' ^ eSub + 600 * (Nat.log2 m + 2) * (sfs + 1) + 500 * sfs + 800 ≤ B ^ eOut := by
  have hB'2 : B' * B' * B' ^ eSub = B' ^ (eSub + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
  have hB'3 : B' ^ (eSub + 2) ≤ B' ^ (eSub + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hbig2 : 65536 * B' ^ (eSub + 2) ≤ B ^ eOut :=
    Nat.le_trans (Nat.mul_le_mul_left 65536 hB'3) hbig
  have hpos : 1 ≤ B' ^ eSub := Nat.pow_pos (by omega)
  have hpos2 : 1 ≤ B' ^ (eSub + 2) := Nat.pow_pos (by omega)
  have hlg : Nat.log2 m + 2 ≤ 2 * B' := by have := Nat.log2_le_self m; omega
  have ha : sfs + 1 ≤ 2 * (B' * B' ^ eSub) := by
    have : 1 ≤ B' * B' ^ eSub := Nat.mul_pos (by omega) hpos; omega
  have h1 : 600 * (Nat.log2 m + 2) * (sfs + 1) ≤ 2400 * B' ^ (eSub + 2) := by
    calc _ ≤ 600 * (2 * B') * (2 * (B' * B' ^ eSub)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 600 hlg) ha
      _ = 600 * 2 * 2 * (B' * B' * B' ^ eSub) := by ac_rfl
      _ = 2400 * B' ^ (eSub + 2) := by rw [hB'2]
  have hb : B' * B' ^ eSub ≤ B' ^ (eSub + 2) := by
    rw [← hB'2]; exact Nat.mul_le_mul_right _ (Nat.le_mul_self B')
  have h500 : 500 * sfs ≤ 500 * B' ^ (eSub + 2) :=
    Nat.mul_le_mul_left 500 (Nat.le_trans hSfs hb)
  have hc : B' ^ eSub ≤ B' ^ (eSub + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h800 : 800 ≤ 800 * B' ^ (eSub + 2) := Nat.le_mul_of_pos_right 800 hpos2
  let X := B' ^ (eSub + 2)
  have hcomb : B' ^ eSub + 600 * (Nat.log2 m + 2) * (sfs + 1) + 500 * sfs + 800 ≤
      X + 2400 * X + 500 * X + 800 * X :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc h1) h500) h800
  have hsum : X + 2400 * X + 500 * X + 800 * X ≤ 65536 * X := by omega
  exact Nat.le_trans hcomb (Nat.le_trans hsum hbig2)

private theorem arithOnly_quant_sz_all {B' eSub m sfs B eOut : Nat} (hB' : 2 ≤ B')
    (hm : m ≤ B') (hSfs : sfs ≤ B' * B' ^ eSub) (hbig : 65536 * B' ^ (eSub + 3) ≤ B ^ eOut) :
    m * (B' ^ eSub + 60) + (2 * m + 1) * 3000 + 1100 * m * sfs + 100 * sfs + 200 ≤ B ^ eOut := by
  have hB'2 : B' * B' * B' ^ eSub = B' ^ (eSub + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
  have hB'3 : B' ^ (eSub + 2) ≤ B' ^ (eSub + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hbig2 : 65536 * B' ^ (eSub + 2) ≤ B ^ eOut :=
    Nat.le_trans (Nat.mul_le_mul_left 65536 hB'3) hbig
  have hpos : 1 ≤ B' ^ eSub := Nat.pow_pos (by omega)
  have hpos2 : 1 ≤ B' ^ (eSub + 2) := Nat.pow_pos (by omega)
  have hb : B' * B' ^ eSub ≤ B' ^ (eSub + 2) := by
    rw [← hB'2]; exact Nat.mul_le_mul_right _ (Nat.le_mul_self B')
  have h100 : 100 * sfs ≤ 100 * B' ^ (eSub + 2) :=
    Nat.mul_le_mul_left 100 (Nat.le_trans hSfs hb)
  have h1 : m * (B' ^ eSub + 60) ≤ 61 * B' ^ (eSub + 2) := by
    calc _ ≤ B' * (61 * B' ^ eSub) := Nat.mul_le_mul hm (by omega)
      _ = 61 * (B' * B' ^ eSub) := by rw [Nat.mul_left_comm]
      _ ≤ 61 * B' ^ (eSub + 2) := Nat.mul_le_mul_left 61 hb
  have h2 : (2 * m + 1) * 3000 ≤ 9000 * B' ^ (eSub + 2) := by
    have hB'le : B' ≤ B' ^ (eSub + 2) :=
      Nat.le_trans (Nat.le_self_pow (Nat.ne_of_gt (by omega : 0 < eSub + 2)) B') (Nat.le_refl _)
    calc _ ≤ 3 * B' * 3000 := Nat.mul_le_mul_right 3000 (by omega)
      _ = 3 * 3000 * B' := by ac_rfl
      _ ≤ 9000 * B' ^ (eSub + 2) := Nat.mul_le_mul_left 9000 hB'le
  have h3 : 1100 * m * sfs ≤ 1100 * B' ^ (eSub + 2) := by
    calc _ ≤ 1100 * B' * (B' * B' ^ eSub) := Nat.mul_le_mul (Nat.mul_le_mul_left 1100 hm) hSfs
      _ = 1100 * (B' * B' * B' ^ eSub) := by ac_rfl
      _ = 1100 * B' ^ (eSub + 2) := by rw [hB'2]
  omega

private theorem arithOnly_neg_sz {R M s1 sφ out : Nat} (hMpos : 1 ≤ M) (h1 : s1 ≤ M) (hφ : sφ ≤ M)
    (hfin : 60000 * (R + 2000) * M ≤ out) :
    s1 + (R + 20) * (sφ + 1) + 20 + R + (R + 20) * (sφ + 1 + 2 + 1) + 20 ≤ out := by
  have h2 : (R + 20) * (sφ + 1) + (R + 20) * (sφ + 1 + 2 + 1) ≤ (R + 200) * 8 * M := by
    rw [← Nat.mul_add]
    calc _ ≤ (R + 200) * (8 * M) := Nat.mul_le_mul (by omega) (by omega)
      _ = (R + 200) * 8 * M := (Nat.mul_assoc _ _ _).symm
  have h3 : s1 + R + 40 ≤ (R + 200) * 4 * M := by
    have h4 := Nat.mul_le_mul_right M (show 1 + R + 40 ≤ (R + 200) * 4 by omega)
    have hRM : R ≤ R * M := Nat.le_mul_of_pos_right R hMpos
    have h40M : 40 ≤ 40 * M := Nat.le_mul_of_pos_right 40 hMpos
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h4; omega
  have h4 : (R + 200) * 8 * M + (R + 200) * 4 * M ≤ 60000 * (R + 2000) * M := by
    rw [← Nat.add_mul, ← Nat.mul_add]
    exact Nat.mul_le_mul_right M (by omega)
  omega

private theorem arithOnly_bin_sz {R M s1 s2 sφ sψ out : Nat} (hMpos : 1 ≤ M)
    (h1 : s1 ≤ M) (h2 : s2 ≤ M) (hφ : sφ ≤ M) (hψ : sψ ≤ M)
    (hfin : 60000 * (R + 2000) * M ≤ out) :
    s1 + s2 + (3 * R + 60) * (sφ + sψ + 2) + 80 ≤ out := by
  have ha : (3 * R + 60) * (sφ + sψ + 2) ≤ (3 * R + 60) * 4 * M := by
    calc _ ≤ (3 * R + 60) * (4 * M) := Nat.mul_le_mul_left _ (by omega)
      _ = (3 * R + 60) * 4 * M := (Nat.mul_assoc _ _ _).symm
  have hb : s1 + s2 + 80 ≤ 82 * M := by omega
  have hc : 82 * M + (3 * R + 60) * 4 * M ≤ 60000 * (R + 2000) * M := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right M (by omega)
  omega

/-- Internal `DAGFrege` evaluation of arithmetic-only `Σ^B_0` formulas (`isArithOnly φ = true`):
in `O(log B)` depth and polynomial size `B ^ eC`, `bformTranslate ρ E φ` is provably equivalent to
the Boolean constant `if satArithOnly ρ (fun U => (E U).length) φ then .top else .bot`. -/
theorem dag_bformTranslate_arithOnly (φ : SigmaB0Form) (ha : isArithOnly φ = true) :
    ∃ (cD dC eC : Nat), ∀ (B d : Nat), 2 ≤ B →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ x, ρ x ≤ B) → (∀ U, (E U).length ≤ B) →
        cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eC)
          ((bformTranslate ρ E φ).iff
            (if satArithOnly ρ (fun U => (E U).length) φ then .top else .bot)) := by
  induction φ with
  | eq t₁ t₂ =>
      refine ⟨0, 16, 8, fun B d hB ρ E _ _ hd => ?_⟩
      dsimp only [bformTranslate, satArithOnly]
      rw [show (t₁.evalLen ρ (fun U => (E U).length) == t₂.evalLen ρ (fun U => (E U).length)) =
        decide (t₁.evalLen ρ (fun U => (E U).length) = t₂.evalLen ρ (fun U => (E U).length)) by
          cases h : decide (t₁.evalLen ρ (fun U => (E U).length) = t₂.evalLen ρ (fun U => (E U).length)) <;>
            simp_all]
      exact dag_iff_bool_refl hB _ (by omega)
  | le t₁ t₂ | lt t₁ t₂ | const b =>
      refine ⟨0, 16, 8, fun B d hB ρ E _ _ hd => dag_iff_bool_refl hB _ (by omega)⟩
  | mem _ _ => simp [isArithOnly] at ha
  | neg φ ih =>
      obtain ⟨c₁, d₁, e₁, h₁⟩ := ih ha
      let eOut := max e₁ φ.bformSizeExp + cDAGRulePow + 2
      refine ⟨max c₁ φ.bformLogCoeff, max d₁ φ.bformDepthConst + 70, eOut,
        fun B d hB ρ E hρ hL hd => ?_⟩
      obtain ⟨hD_tr, hS_tr⟩ := arithOnly_bDepth_bSize hB φ ha ρ E hρ hL
      have hm1 := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_left c₁ φ.bformLogCoeff)
      have hm2 := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right c₁ φ.bformLogCoeff)
      have hsub := h₁ B d hB ρ E hρ hL (by omega)
      let M := B ^ max e₁ φ.bformSizeExp
      have hM1 : B ^ e₁ ≤ M := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hM2 : B ^ φ.bformSizeExp ≤ M := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hMpos : 1 ≤ M := Nat.pow_pos (by omega)
      have hfin : 60000 * (cDAGRule + 2000) * M ≤ B ^ eOut :=
        Nat.le_trans (pow_mul_factor_le hB (Nat.le_refl _) (cDAGRule_le_pow hB))
          (Nat.pow_le_pow_right (by omega) (by dsimp only [eOut]; omega))
      have hsz := arithOnly_neg_sz hMpos hM1 (Nat.le_trans hS_tr hM2) hfin
      change DAGDerives d (B ^ eOut)
        ((bformTranslate ρ E φ).neg.iff
          (if !satArithOnly ρ (fun U => (E U).length) φ then .top else .bot))
      rcases Bool.eq_false_or_eq_true (satArithOnly ρ (fun U => (E U).length) φ) with hv | hv
      · rw [hv] at hsub ⊢
        change DAGDerives d (B ^ e₁) ((bformTranslate ρ E φ).iff .top) at hsub
        change DAGDerives d (B ^ eOut) ((bformTranslate ρ E φ).neg.iff .bot)
        have hc := dag_cong_neg hsub (by simp only [BForm.bDepth]; omega)
        exact (dag_iff_trans hc (dag_neg_top_iff_bot (d := d) (by omega))
          (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d)
          (by simp only [BForm.bSize]; exact hsz)
      · rw [hv] at hsub ⊢
        change DAGDerives d (B ^ e₁) ((bformTranslate ρ E φ).iff .bot) at hsub
        change DAGDerives d (B ^ eOut) ((bformTranslate ρ E φ).neg.iff .top)
        have hc := dag_cong_neg hsub (by simp only [BForm.bDepth]; omega)
        exact (dag_iff_trans hc (dag_neg_bot_iff_top (d := d) (by omega))
          (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d)
          (by simp only [BForm.bSize]; exact hsz)
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
      simp only [isArithOnly, Bool.and_eq_true] at ha
      obtain ⟨c₁, d₁, e₁, h₁⟩ := ih1 ha.1
      obtain ⟨c₂, d₂, e₂, h₂⟩ := ih2 ha.2
      let m := max (max e₁ e₂) (max φ.bformSizeExp ψ.bformSizeExp)
      let eOut := m + cDAGRulePow + 2
      refine ⟨max (max c₁ c₂) (max φ.bformLogCoeff ψ.bformLogCoeff),
        max (max d₁ d₂) (max φ.bformDepthConst ψ.bformDepthConst) + 66, eOut,
        fun B d hB ρ E hρ hL hd => ?_⟩
      obtain ⟨hDφ, hSφ0⟩ := arithOnly_bDepth_bSize hB φ ha.1 ρ E hρ hL
      obtain ⟨hDψ, hSψ0⟩ := arithOnly_bDepth_bSize hB ψ ha.2 ρ E hρ hL
      have hSφ : (bformTranslate ρ E φ).bSize ≤ B ^ m :=
        Nat.le_trans hSφ0 (Nat.pow_le_pow_right (by omega) (by dsimp only [m]; omega))
      have hSψ : (bformTranslate ρ E ψ).bSize ≤ B ^ m :=
        Nat.le_trans hSψ0 (Nat.pow_le_pow_right (by omega) (by dsimp only [m]; omega))
      have hlg : ∀ c, c ≤ max (max c₁ c₂) (max φ.bformLogCoeff ψ.bformLogCoeff) →
          c * (Nat.log2 B + 1) ≤
            max (max c₁ c₂) (max φ.bformLogCoeff ψ.bformLogCoeff) * (Nat.log2 B + 1) :=
        fun c hc => Nat.mul_le_mul_right _ hc
      have hlg1 := hlg c₁ (by omega); have hlg2 := hlg c₂ (by omega)
      have hlg3 := hlg φ.bformLogCoeff (by omega); have hlg4 := hlg ψ.bformLogCoeff (by omega)
      have hp1 := h₁ B d hB ρ E hρ hL (by omega)
      have hp2 := h₂ B d hB ρ E hρ hL (by omega)
      have hM1 : B ^ e₁ ≤ B ^ m := Nat.pow_le_pow_right (by omega) (by dsimp only [m]; omega)
      have hM2 : B ^ e₂ ≤ B ^ m := Nat.pow_le_pow_right (by omega) (by dsimp only [m]; omega)
      have hMpos : 1 ≤ B ^ m := Nat.pow_pos (by omega)
      have hfin : 60000 * (cDAGRule + 2000) * B ^ m ≤ B ^ eOut :=
        Nat.le_trans (pow_mul_factor_le hB (Nat.le_refl m) (cDAGRule_le_pow hB))
          (Nat.pow_le_pow_right (by omega) (by dsimp only [eOut]; omega))
      have hsum_bd := arithOnly_bin_sz hMpos hM1 hM2 hSφ hSψ hfin
      have hle_sub : (cDAGRule + 20) * ((bformTranslate ρ E φ).bSize + (bformTranslate ρ E ψ).bSize) ≤
          (3 * cDAGRule + 60) * ((bformTranslate ρ E φ).bSize + (bformTranslate ρ E ψ).bSize + 2) :=
        Nat.mul_le_mul (by generalize cDAGRule = R; omega) (by omega)
      have hsub1 : B ^ e₁ + (cDAGRule + 20) * ((bformTranslate ρ E φ).bSize + (bformTranslate ρ E ψ).bSize) + 20 ≤
          B ^ eOut := by
        generalize cDAGRule = R at hsum_bd hle_sub ⊢; omega
      have hsub2 : B ^ e₂ + (cDAGRule + 20) * ((bformTranslate ρ E φ).bSize + (bformTranslate ρ E ψ).bSize) + 20 ≤
          B ^ eOut := by
        generalize cDAGRule = R at hsum_bd hle_sub ⊢; omega
      dsimp only [bformTranslate, satArithOnly]
      rcases Bool.eq_false_or_eq_true (satArithOnly ρ (fun U => (E U).length) φ) with hv1 | hv1 <;>
        rcases Bool.eq_false_or_eq_true (satArithOnly ρ (fun U => (E U).length) ψ) with hv2 | hv2 <;>
        simp only [hv1, hv2, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte] at hp1 hp2 ⊢ <;>
        first
        | exact (dag_and_bot_left hp1 (B := bformTranslate ρ E ψ) (by omega)).mono (Nat.le_refl d) hsub1
        | exact (dag_and_bot_right hp2 (A := bformTranslate ρ E φ) (by omega)).mono (Nat.le_refl d) hsub2
        | exact (dag_and_top_top hp1 hp2 (by omega)).mono (Nat.le_refl d) hsum_bd
        | exact (dag_or_bot_bot hp1 hp2 (by omega)).mono (Nat.le_refl d) hsum_bd
        | exact (dag_or_top_right hp2 (A := bformTranslate ρ E φ) (by omega)).mono (Nat.le_refl d) hsub2
        | exact (dag_or_top_left hp1 (B := bformTranslate ρ E ψ) (by omega)).mono (Nat.le_refl d) hsub1
  | bAll x b φ ih | bEx x b φ ih =>
      obtain ⟨c₁, d₁, e₁, h₁⟩ := ih ha
      let eb := b.polyExp
      let eSub := max e₁ φ.bformSizeExp
      let eOut := eb * (eSub + 3) + 16
      refine ⟨eb + (eb + 1) * max c₁ φ.bformLogCoeff, max d₁ φ.bformDepthConst + 26, eOut,
        fun B d hB ρ E hρ hL hd => ?_⟩
      let m := b.evalLen ρ (fun U => (E U).length)
      let B' := B ^ eb
      have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
      have hB'2 : 2 ≤ B' := Nat.le_trans hB hBB'
      have hm : m ≤ B' := NumTerm.evalLen_le_pow B hB ρ _ hρ hL b
      have hlog_m : Nat.log2 m ≤ eb * (Nat.log2 B + 1) :=
        Nat.le_trans (nat_log2_mono hm) (nat_log2_pow_le B eb)
      have hlog_B' : Nat.log2 B' + 1 ≤ (eb + 1) * (Nat.log2 B + 1) := by
        have := nat_log2_pow_le B eb; dsimp only [B']; rw [Nat.add_mul, Nat.one_mul]; omega
      let fs := (List.range m).map fun k => bformTranslate (updateEnv ρ x k) E φ
      have hfs_len : fs.length = m := by simp [fs]
      have hρ_k : ∀ k < m, ∀ y, updateEnv ρ x k y ≤ B' := fun k hk y => by
        by_cases hy : y = x
        · subst hy; rw [updateEnv_same]; omega
        · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
      have hDfs : bMaxDepth fs ≤ φ.bformLogCoeff * (Nat.log2 B' + 1) + φ.bformDepthConst := by
        rw [bMaxDepth_le_iff]; intro g hg
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
        exact (arithOnly_bDepth_bSize hB'2 φ ha _ E (hρ_k k (List.mem_range.mp hk))
          (fun U => Nat.le_trans (hL U) hBB')).1
      have hSfs : bSumSize fs ≤ B' * B' ^ eSub := by
        have h := bSumSize_le_length_mul (B' ^ eSub) fs (fun g hg => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
          exact Nat.le_trans (arithOnly_bDepth_bSize hB'2 φ ha _ E (hρ_k k (List.mem_range.mp hk))
            (fun U => Nat.le_trans (hL U) hBB')).2
            (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)))
        rw [hfs_len] at h; exact Nat.le_trans h (Nat.mul_le_mul_right _ hm)
      have hc1_le : c₁ * (Nat.log2 B' + 1) ≤ (eb + 1) * max c₁ φ.bformLogCoeff * (Nat.log2 B + 1) := by
        calc _ ≤ max c₁ φ.bformLogCoeff * ((eb + 1) * (Nat.log2 B + 1)) :=
              Nat.mul_le_mul (Nat.le_max_left _ _) hlog_B'
          _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm (max _ _)]
      have hc2_le : φ.bformLogCoeff * (Nat.log2 B' + 1) ≤
          (eb + 1) * max c₁ φ.bformLogCoeff * (Nat.log2 B + 1) := by
        calc _ ≤ max c₁ φ.bformLogCoeff * ((eb + 1) * (Nat.log2 B + 1)) :=
              Nat.mul_le_mul (Nat.le_max_right _ _) hlog_B'
          _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm (max _ _)]
      have hmul_hd : (eb + (eb + 1) * max c₁ φ.bformLogCoeff) * (Nat.log2 B + 1) =
          eb * (Nat.log2 B + 1) + (eb + 1) * max c₁ φ.bformLogCoeff * (Nat.log2 B + 1) := Nat.add_mul _ _ _
      have hbig_bd : 65536 * B' ^ (eSub + 3) ≤ B ^ eOut := by
        have h4 := pow4_ge_16 hB
        have h8 : 256 ≤ B ^ 8 := by have := Nat.mul_le_mul h4 h4; rw [← Nat.pow_add] at this; exact this
        have h16 : 65536 ≤ B ^ 16 := by have := Nat.mul_le_mul h8 h8; rw [← Nat.pow_add] at this; exact this
        rw [show B' ^ (eSub + 3) = B ^ (eb * (eSub + 3)) by dsimp only [B']; rw [← Nat.pow_mul]]
        exact pow_mul_factor_le hB (Nat.le_refl _) h16
      have hpt : ∀ (defB : BForm) (k : Nat), k < m → DAGDerives d (B' ^ eSub)
          ((fs.getD k defB).iff
            (if satArithOnly (updateEnv ρ x k) (fun U => (E U).length) φ then .top else .bot)) := by
        intro defB k hk
        have hkfs : fs.getD k defB = bformTranslate (updateEnv ρ x k) E φ := by
          dsimp only [fs]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
            Option.map_some, Option.getD_some]
        rw [hkfs]
        exact (h₁ B' d hB'2 _ E (hρ_k k hk) (fun U => Nat.le_trans (hL U) hBB') (by omega)).mono
          (Nat.le_refl d) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
      dsimp only [bformTranslate, satArithOnly]
      first
        | (change DAGDerives d (B ^ eOut) ((bBigAnd fs).iff (if (List.range m).all
              (fun k => satArithOnly (updateEnv ρ x k) (fun U => (E U).length) φ) then .top else .bot))
           cases hall : (List.range m).all (fun k => satArithOnly (updateEnv ρ x k) (fun U => (E U).length) φ)
           · simp only [Bool.false_eq_true, ↓reduceIte]
             obtain ⟨k₀, hk₀, hkf'⟩ := List.all_eq_false.mp hall
             have hkf : satArithOnly (updateEnv ρ x k₀) (fun U => (E U).length) φ = false := by
               cases h : satArithOnly (updateEnv ρ x k₀) (fun U => (E U).length) φ <;> simp_all
             have hk₀lt : k₀ < m := List.mem_range.mp hk₀
             have hd₀ := hpt .top k₀ hk₀lt; simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hd₀
             exact (dag_bBigAnd_has_bot fs k₀ (by rw [hfs_len]; exact hk₀lt) hd₀
               (by rw [hfs_len]; omega)).mono (Nat.le_refl d)
               (by rw [hfs_len]; exact arithOnly_quant_sz_has hB'2 hm hSfs hbig_bd)
           · simp only [↓reduceIte]
             have htop_all : ∀ k < fs.length, DAGDerives d (B' ^ eSub) ((fs.getD k .top).iff .top) := by
               intro k hk; have hklt : k < m := by rw [hfs_len] at hk; exact hk
               simpa [List.all_eq_true.mp hall k (List.mem_range.mpr hklt)] using hpt .top k hklt
             exact (dag_bBigAnd_all_top fs htop_all (by rw [hfs_len]; omega)).mono (Nat.le_refl d)
               (by rw [hfs_len]; exact arithOnly_quant_sz_all hB'2 hm hSfs hbig_bd))
        | (change DAGDerives d (B ^ eOut) ((balOr fs).iff (if (List.range m).any
              (fun k => satArithOnly (updateEnv ρ x k) (fun U => (E U).length) φ) then .top else .bot))
           cases hany : (List.range m).any (fun k => satArithOnly (updateEnv ρ x k) (fun U => (E U).length) φ)
           · simp only [Bool.false_eq_true, ↓reduceIte]
             have hbot_all : ∀ k < fs.length, DAGDerives d (B' ^ eSub) ((fs.getD k .bot).iff .bot) := by
               intro k hk; have hklt : k < m := by rw [hfs_len] at hk; exact hk
               have hkf : satArithOnly (updateEnv ρ x k) (fun U => (E U).length) φ = false := by
                 have := List.any_eq_false.mp hany k (List.mem_range.mpr hklt)
                 cases h : satArithOnly (updateEnv ρ x k) (fun U => (E U).length) φ <;> simp_all
               simpa [hkf] using hpt .bot k hklt
             refine (dag_balOr_all_bot fs hbot_all (by rw [hfs_len]; omega)).mono (Nat.le_refl d) ?_
             rw [hfs_len]
             have := arithOnly_quant_sz_all hB'2 hm hSfs hbig_bd
             have h1 : (2 * m + 1) * 200 ≤ (2 * m + 1) * 3000 := Nat.mul_le_mul_left _ (by decide)
             have h2 : 120 * m * bSumSize fs ≤ 1100 * m * bSumSize fs :=
               Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
             omega
           · simp only [↓reduceIte]
             obtain ⟨k₀, hk₀, hkt⟩ := List.any_eq_true.mp hany
             have hk₀lt : k₀ < m := List.mem_range.mp hk₀
             have hd₀ := hpt .bot k₀ hk₀lt; simp only [hkt, ↓reduceIte] at hd₀
             exact (dag_balOr_has_top fs k₀ (by rw [hfs_len]; exact hk₀lt) hd₀
               (by rw [hfs_len]; omega)).mono (Nat.le_refl d)
               (by rw [hfs_len]; exact arithOnly_quant_sz_has hB'2 hm hSfs hbig_bd))

private theorem bform_env_congr_quant_coef (R : Nat) :
    2 * (11 * (R + 200) + 4801) + 660000 + 8000 + 12000 ≤ 16 * (60000 * (R + 2000)) := by
  omega

private theorem bform_env_congr_quant_sz {R B' eSub W m s12 sH out : Nat}
    (hB' : 2 ≤ B') (hW : 1 ≤ W) (hm : m ≤ B')
    (hsum : s12 ≤ 2 * B' * B' ^ eSub * W) (hM : sH + 3 * s12 + 4 ≤ 11 * B' * B' ^ eSub * W)
    (hfin : 16 * (60000 * (R + 2000)) * (B' ^ (eSub + 3) * W) ≤ out) :
    2 * m * (B' ^ eSub * W + 600 * (Nat.log2 m + 2) * (s12 + 2) + (R + 200) * (sH + 3 * s12 + 4)) +
      20000 * (2 * m + 1) * (sH + 3 * s12 + 4) + 4000 * m * s12 + 12000 ≤ out := by
  let P := B' ^ (eSub + 3) * W
  have hPpos : 1 ≤ P := Nat.mul_pos (Nat.pow_pos (by omega)) hW
  have hB'e3 : B' ^ (eSub + 3) = B' * B' * B' * B' ^ eSub := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ac_rfl
  have hlg : Nat.log2 m + 2 ≤ 2 * B' := by have := Nat.log2_le_self m; omega
  have hB'le : B' * B' * B' ^ eSub * W ≤ P := by
    dsimp only [P]; rw [hB'e3]
    have := Nat.mul_le_mul_right (B' ^ eSub * W) (Nat.le_mul_of_pos_left (B' * B') (by omega : 0 < B'))
    simpa only [Nat.mul_assoc] using this
  have hT2 : 600 * (Nat.log2 m + 2) * (s12 + 2) ≤ 4800 * (B' * B' * B' ^ eSub * W) := by
    have h1 : 1 ≤ B' * B' ^ eSub * W := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hW
    have h2 : 2 * B' * B' ^ eSub * W = 2 * (B' * B' ^ eSub * W) := by ac_rfl
    have ha : s12 + 2 ≤ 4 * (B' * B' ^ eSub * W) := by omega
    calc _ ≤ 600 * (2 * B') * (4 * (B' * B' ^ eSub * W)) := Nat.mul_le_mul (Nat.mul_le_mul_left 600 hlg) ha
      _ = 600 * 2 * 4 * (B' * B' * B' ^ eSub * W) := by ac_rfl
      _ = 4800 * (B' * B' * B' ^ eSub * W) := rfl
  have hT3 : (R + 200) * (sH + 3 * s12 + 4) ≤ 11 * (R + 200) * (B' * B' * B' ^ eSub * W) := by
    have h1 : B' * B' ^ eSub * W ≤ B' * B' * B' ^ eSub * W := by
      have := Nat.mul_le_mul_right (B' ^ eSub * W) (Nat.le_mul_self B')
      simpa only [Nat.mul_assoc] using this
    calc _ ≤ (R + 200) * (11 * B' * B' ^ eSub * W) := Nat.mul_le_mul_left _ hM
      _ = 11 * (R + 200) * (B' * B' ^ eSub * W) := by ac_rfl
      _ ≤ 11 * (R + 200) * (B' * B' * B' ^ eSub * W) := Nat.mul_le_mul_left _ h1
  have hT1 : B' ^ eSub * W ≤ B' * B' * B' ^ eSub * W := by
    have h0 : B' ^ eSub * W ≤ B' * (B' ^ eSub * W) := Nat.le_mul_of_pos_left _ (by omega)
    have h1 := Nat.mul_le_mul_right (B' ^ eSub * W) (Nat.le_mul_self B')
    simpa only [Nat.mul_assoc] using Nat.le_trans h0 h1
  have hIn : B' ^ eSub * W + 600 * (Nat.log2 m + 2) * (s12 + 2) + (R + 200) * (sH + 3 * s12 + 4) ≤
      (11 * (R + 200) + 4801) * (B' * B' * B' ^ eSub * W) := by
    have hadd : B' * B' * B' ^ eSub * W + 4800 * (B' * B' * B' ^ eSub * W) +
        11 * (R + 200) * (B' * B' * B' ^ eSub * W) =
        (11 * (R + 200) + 4801) * (B' * B' * B' ^ eSub * W) := by
      have : 1 + 4800 + 11 * (R + 200) = 11 * (R + 200) + 4801 := by omega
      rw [← this, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    rw [← hadd]
    exact Nat.add_le_add (Nat.add_le_add hT1 hT2) hT3
  have hA : 2 * m * (B' ^ eSub * W + 600 * (Nat.log2 m + 2) * (s12 + 2) +
      (R + 200) * (sH + 3 * s12 + 4)) ≤ 2 * (11 * (R + 200) + 4801) * P := by
    calc _ ≤ 2 * B' * ((11 * (R + 200) + 4801) * (B' * B' * B' ^ eSub * W)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) hIn
      _ = 2 * (11 * (R + 200) + 4801) * (B' * B' * B' * B' ^ eSub * W) := by ac_rfl
      _ = 2 * (11 * (R + 200) + 4801) * P := by dsimp only [P]; rw [hB'e3]
  have hB1 : 20000 * (2 * m + 1) * (sH + 3 * s12 + 4) ≤ 660000 * P := by
    calc _ ≤ 20000 * (3 * B') * (11 * B' * B' ^ eSub * W) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 20000 (by omega)) hM
      _ = 20000 * 3 * 11 * (B' * B' * B' ^ eSub * W) := by ac_rfl
      _ ≤ 660000 * P := Nat.mul_le_mul_left 660000 hB'le
  have hC1 : 4000 * m * s12 ≤ 8000 * P := by
    calc _ ≤ 4000 * B' * (2 * B' * B' ^ eSub * W) := Nat.mul_le_mul (Nat.mul_le_mul_left 4000 hm) hsum
      _ = 4000 * 2 * (B' * B' * B' ^ eSub * W) := by ac_rfl
      _ ≤ 8000 * P := Nat.mul_le_mul_left 8000 hB'le
  have hD1 : 12000 ≤ 12000 * P := Nat.le_mul_of_pos_right 12000 hPpos
  have hsumP := Nat.mul_le_mul_right P (bform_env_congr_quant_coef R)
  simp only [Nat.add_mul] at hsumP
  have hcomb := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA hB1) hC1) hD1
  exact Nat.le_trans hcomb (Nat.le_trans hsumP hfin)

private theorem bform_env_congr_bin (isAnd : Bool) (φ ψ : SigmaB0Form)
    (ih1 : ∃ (cD dC eC : Nat), ∀ (B D S D_H S_H sBit d : Nat),
      2 ≤ B → 1 ≤ S → 1 ≤ S_H → 1 ≤ sBit →
      ∀ (H : BForm) (ρ : Nat → Nat) (E₁ E₂ : Nat → List BForm),
        H.bDepth ≤ D_H → H.bSize ≤ S_H → (∀ x, ρ x ≤ B) →
        BFormEnvBounded B D S E₁ → BFormEnvBounded B D S E₂ →
        (∀ U, (E₁ U).length = (E₂ U).length) →
        (∀ U i, i < (E₁ U).length →
          DAGDerives d sBit (.imp H (((E₁ U).getD i .bot).iff ((E₂ U).getD i .bot)))) →
        max D_H D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eC * (sBit + S + S_H))
          (.imp H ((bformTranslate ρ E₁ φ).iff (bformTranslate ρ E₂ φ))))
    (ih2 : ∃ (cD dC eC : Nat), ∀ (B D S D_H S_H sBit d : Nat),
      2 ≤ B → 1 ≤ S → 1 ≤ S_H → 1 ≤ sBit →
      ∀ (H : BForm) (ρ : Nat → Nat) (E₁ E₂ : Nat → List BForm),
        H.bDepth ≤ D_H → H.bSize ≤ S_H → (∀ x, ρ x ≤ B) →
        BFormEnvBounded B D S E₁ → BFormEnvBounded B D S E₂ →
        (∀ U, (E₁ U).length = (E₂ U).length) →
        (∀ U i, i < (E₁ U).length →
          DAGDerives d sBit (.imp H (((E₁ U).getD i .bot).iff ((E₂ U).getD i .bot)))) →
        max D_H D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eC * (sBit + S + S_H))
          (.imp H ((bformTranslate ρ E₁ ψ).iff (bformTranslate ρ E₂ ψ)))) :
    ∃ (cD dC eC : Nat), ∀ (B D S D_H S_H sBit d : Nat),
      2 ≤ B → 1 ≤ S → 1 ≤ S_H → 1 ≤ sBit →
      ∀ (H : BForm) (ρ : Nat → Nat) (E₁ E₂ : Nat → List BForm),
        H.bDepth ≤ D_H → H.bSize ≤ S_H → (∀ x, ρ x ≤ B) →
        BFormEnvBounded B D S E₁ → BFormEnvBounded B D S E₂ →
        (∀ U, (E₁ U).length = (E₂ U).length) →
        (∀ U i, i < (E₁ U).length →
          DAGDerives d sBit (.imp H (((E₁ U).getD i .bot).iff ((E₂ U).getD i .bot)))) →
        max D_H D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eC * (sBit + S + S_H))
          (.imp H ((bformTranslate ρ E₁ (if isAnd then .and φ ψ else .or φ ψ)).iff
            (bformTranslate ρ E₂ (if isAnd then .and φ ψ else .or φ ψ)))) := by
  obtain ⟨c₁, d₁, e₁, h₁⟩ := ih1
  obtain ⟨c₂, d₂, e₂, h₂⟩ := ih2
  let m := max (max e₁ e₂) (max φ.bformSizeExp ψ.bformSizeExp)
  let eOut := m + cDAGRulePow + 2
  refine ⟨max (max c₁ c₂) (max φ.bformLogCoeff ψ.bformLogCoeff),
    max (max d₁ d₂) (max φ.bformDepthConst ψ.bformDepthConst) + 68, eOut,
    fun B D S D_H S_H sBit d hB hS hSH hsBit H ρ E₁ E₂ hDH hSH_b hρ hE₁ hE₂ hlen hbits hd => ?_⟩
  have hlg : ∀ c, c ≤ max (max c₁ c₂) (max φ.bformLogCoeff ψ.bformLogCoeff) →
      c * (Nat.log2 B + 1) ≤
        max (max c₁ c₂) (max φ.bformLogCoeff ψ.bformLogCoeff) * (Nat.log2 B + 1) :=
    fun c hc => Nat.mul_le_mul_right _ hc
  have hlg1 := hlg c₁ (by omega); have hlg2 := hlg c₂ (by omega)
  have hlg3 := hlg φ.bformLogCoeff (by omega); have hlg4 := hlg ψ.bformLogCoeff (by omega)
  have hDφ1 := bDepth_bformTranslate_le φ B D S hB ρ E₁ hρ hE₁
  have hDφ2 := bDepth_bformTranslate_le φ B D S hB ρ E₂ hρ hE₂
  have hDψ1 := bDepth_bformTranslate_le ψ B D S hB ρ E₁ hρ hE₁
  have hDψ2 := bDepth_bformTranslate_le ψ B D S hB ρ E₂ hρ hE₂
  have hSφ1 := bSize_bformTranslate_le φ B D S hB hS ρ E₁ hρ hE₁
  have hSφ2 := bSize_bformTranslate_le φ B D S hB hS ρ E₂ hρ hE₂
  have hSψ1 := bSize_bformTranslate_le ψ B D S hB hS ρ E₁ hρ hE₁
  have hSψ2 := bSize_bformTranslate_le ψ B D S hB hS ρ E₂ hρ hE₂
  have hp1 := h₁ B D S D_H S_H sBit d hB hS hSH hsBit H ρ E₁ E₂ hDH hSH_b hρ hE₁ hE₂ hlen hbits (by omega)
  have hp2 := h₂ B D S D_H S_H sBit d hB hS hSH hsBit H ρ E₁ E₂ hDH hSH_b hρ hE₁ hE₂ hlen hbits (by omega)
  have hM1 : B ^ e₁ ≤ B ^ m := Nat.pow_le_pow_right (by omega) (by dsimp only [m]; omega)
  have hM2 : B ^ e₂ ≤ B ^ m := Nat.pow_le_pow_right (by omega) (by dsimp only [m]; omega)
  have hMφ : B ^ φ.bformSizeExp ≤ B ^ m := Nat.pow_le_pow_right (by omega) (by dsimp only [m]; omega)
  have hMψ : B ^ ψ.bformSizeExp ≤ B ^ m := Nat.pow_le_pow_right (by omega) (by dsimp only [m]; omega)
  have hMpos : 1 ≤ B ^ m := Nat.pow_pos (by omega)
  have hsz_sum : H.bSize + (bformTranslate ρ E₁ φ).bSize + (bformTranslate ρ E₂ φ).bSize +
      (bformTranslate ρ E₁ ψ).bSize + (bformTranslate ρ E₂ ψ).bSize ≤
      10 * (B ^ m * (sBit + S + S_H)) := by
    have h1 : B ^ φ.bformSizeExp * S ≤ B ^ m * (sBit + S + S_H) := Nat.mul_le_mul hMφ (by omega)
    have h2 : B ^ ψ.bformSizeExp * S ≤ B ^ m * (sBit + S + S_H) := Nat.mul_le_mul hMψ (by omega)
    have h3 : S_H ≤ B ^ m * (sBit + S + S_H) :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ hMpos)
    omega
  have hd_sub : max H.bDepth
      (max (max (bformTranslate ρ E₁ φ).bDepth (bformTranslate ρ E₂ φ).bDepth)
           (max (bformTranslate ρ E₁ ψ).bDepth (bformTranslate ρ E₂ ψ).bDepth)) + 64 ≤ d := by
    omega
  have hfin : 60000 * (cDAGRule + 2000) * (B ^ m * (sBit + S + S_H)) ≤
      B ^ eOut * (sBit + S + S_H) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (cDAGRule_pow_mul_le hB (by dsimp only [eOut]; omega))
  have hbd := cDAGRule_lin_le (R := cDAGRule) (k := 2000) (c := 5000) (Nat.mul_pos hMpos (by omega))
    (Nat.mul_le_mul_right _ hM1) (Nat.mul_le_mul_right _ hM2) hsz_sum
    (Nat.le_refl 2000) (Nat.le_refl 5000) hfin
  cases isAnd
  · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [bformTranslate]
    exact (dag_cong_or_under hp1 hp2 hd_sub).mono (Nat.le_refl d) hbd
  · simp only [↓reduceIte]; dsimp only [bformTranslate]
    exact (dag_cong_and_under hp1 hp2 hd_sub).mono (Nat.le_refl d) hbd

private theorem bform_env_congr_quant (isAll : Bool) (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (ih : ∃ (cD dC eC : Nat), ∀ (B D S D_H S_H sBit d : Nat),
      2 ≤ B → 1 ≤ S → 1 ≤ S_H → 1 ≤ sBit →
      ∀ (H : BForm) (ρ : Nat → Nat) (E₁ E₂ : Nat → List BForm),
        H.bDepth ≤ D_H → H.bSize ≤ S_H → (∀ x, ρ x ≤ B) →
        BFormEnvBounded B D S E₁ → BFormEnvBounded B D S E₂ →
        (∀ U, (E₁ U).length = (E₂ U).length) →
        (∀ U i, i < (E₁ U).length →
          DAGDerives d sBit (.imp H (((E₁ U).getD i .bot).iff ((E₂ U).getD i .bot)))) →
        max D_H D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eC * (sBit + S + S_H))
          (.imp H ((bformTranslate ρ E₁ φ).iff (bformTranslate ρ E₂ φ)))) :
    ∃ (cD dC eC : Nat), ∀ (B D S D_H S_H sBit d : Nat),
      2 ≤ B → 1 ≤ S → 1 ≤ S_H → 1 ≤ sBit →
      ∀ (H : BForm) (ρ : Nat → Nat) (E₁ E₂ : Nat → List BForm),
        H.bDepth ≤ D_H → H.bSize ≤ S_H → (∀ x, ρ x ≤ B) →
        BFormEnvBounded B D S E₁ → BFormEnvBounded B D S E₂ →
        (∀ U, (E₁ U).length = (E₂ U).length) →
        (∀ U i, i < (E₁ U).length →
          DAGDerives d sBit (.imp H (((E₁ U).getD i .bot).iff ((E₂ U).getD i .bot)))) →
        max D_H D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eC * (sBit + S + S_H))
          (.imp H ((bformTranslate ρ E₁ (if isAll then .bAll x b φ else .bEx x b φ)).iff
            (bformTranslate ρ E₂ (if isAll then .bAll x b φ else .bEx x b φ)))) := by
  obtain ⟨c₁, d₁, e₁, h₁⟩ := ih
  let eb := b.polyExp
  let eSub := max e₁ φ.bformSizeExp
  let eOut := eb * (eSub + 3) + cDAGRulePow + 4
  refine ⟨eb + (eb + 1) * max c₁ φ.bformLogCoeff, max d₁ φ.bformDepthConst + 86, eOut,
    fun B D S D_H S_H sBit d hB hS hSH hsBit H ρ E₁ E₂ hDH hSH_b hρ hE₁ hE₂ hlen hbits hd => ?_⟩
  have hL : (fun U => (E₁ U).length) = fun U => (E₂ U).length := funext hlen
  let m := b.evalLen ρ (fun U => (E₁ U).length)
  let B' := B ^ eb
  have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
  have hB'2 : 2 ≤ B' := Nat.le_trans hB hBB'
  have hm : m ≤ B' := NumTerm.evalLen_le_pow B hB ρ _ hρ hE₁.1 b
  have hlog_m : Nat.log2 m ≤ eb * (Nat.log2 B + 1) :=
    Nat.le_trans (nat_log2_mono hm) (nat_log2_pow_le B eb)
  have hlog_B' : Nat.log2 B' + 1 ≤ (eb + 1) * (Nat.log2 B + 1) := by
    have := nat_log2_pow_le B eb; dsimp only [B']; rw [Nat.add_mul, Nat.one_mul]; omega
  let l₁ := (List.range m).map fun k => bformTranslate (updateEnv ρ x k) E₁ φ
  let l₂ := (List.range m).map fun k => bformTranslate (updateEnv ρ x k) E₂ φ
  have hlen1 : l₁.length = m := by simp [l₁]
  have hlen2 : l₂.length = m := by simp [l₂]
  have hlen12 : l₁.length = l₂.length := by rw [hlen1, hlen2]
  have hD_l : ∀ (E : Nat → List BForm), BFormEnvBounded B D S E →
      bMaxDepth ((List.range m).map fun k => bformTranslate (updateEnv ρ x k) E φ) ≤
        D + φ.bformLogCoeff * (Nat.log2 B' + 1) + φ.bformDepthConst := by
    intro E hE
    rw [bMaxDepth_le_iff]; intro g hg
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    have hklt : k < m := List.mem_range.mp hk
    have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
      by_cases hy : y = x
      · subst hy; rw [updateEnv_same]; omega
      · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
    exact bDepth_bformTranslate_le φ B' D S hB'2 _ E hρ' (hE.mono hBB' (Nat.le_refl D) (Nat.le_refl S))
  have hD_l1 : bMaxDepth l₁ ≤ D + φ.bformLogCoeff * (Nat.log2 B' + 1) + φ.bformDepthConst := hD_l E₁ hE₁
  have hD_l2 : bMaxDepth l₂ ≤ D + φ.bformLogCoeff * (Nat.log2 B' + 1) + φ.bformDepthConst := hD_l E₂ hE₂
  have hS_l : ∀ (E : Nat → List BForm), BFormEnvBounded B D S E →
      bSumSize ((List.range m).map fun k => bformTranslate (updateEnv ρ x k) E φ) ≤
        B' * (B' ^ eSub * S) := by
    intro E hE
    have h := bSumSize_le_length_mul (B' ^ eSub * S)
      ((List.range m).map fun k => bformTranslate (updateEnv ρ x k) E φ) (fun g hg => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
        have hklt : k < m := List.mem_range.mp hk
        have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        exact Nat.le_trans (bSize_bformTranslate_le φ B' D S hB'2 hS _ E hρ'
            (hE.mono hBB' (Nat.le_refl D) (Nat.le_refl S)))
          (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))))
    rw [List.length_map, List.length_range] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right _ hm)
  have hS_l1 : bSumSize l₁ ≤ B' * (B' ^ eSub * S) := hS_l E₁ hE₁
  have hS_l2 : bSumSize l₂ ≤ B' * (B' ^ eSub * S) := hS_l E₂ hE₂
  have hc1_le : c₁ * (Nat.log2 B' + 1) ≤ (eb + 1) * max c₁ φ.bformLogCoeff * (Nat.log2 B + 1) := by
    calc _ ≤ max c₁ φ.bformLogCoeff * ((eb + 1) * (Nat.log2 B + 1)) :=
          Nat.mul_le_mul (Nat.le_max_left _ _) hlog_B'
      _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm (max _ _)]
  have hc2_le : φ.bformLogCoeff * (Nat.log2 B' + 1) ≤
      (eb + 1) * max c₁ φ.bformLogCoeff * (Nat.log2 B + 1) := by
    calc _ ≤ max c₁ φ.bformLogCoeff * ((eb + 1) * (Nat.log2 B + 1)) :=
          Nat.mul_le_mul (Nat.le_max_right _ _) hlog_B'
      _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm (max _ _)]
  have hmul_hd : (eb + (eb + 1) * max c₁ φ.bformLogCoeff) * (Nat.log2 B + 1) =
      eb * (Nat.log2 B + 1) + (eb + 1) * max c₁ φ.bformLogCoeff * (Nat.log2 B + 1) := Nat.add_mul _ _ _
  let W := sBit + S + S_H
  have hWpos : 1 ≤ W := by dsimp only [W]; omega
  have hpt : ∀ (defB : BForm) (k : Nat), k < l₁.length →
      DAGDerives d (B' ^ eSub * W) (.imp H ((l₁.getD k defB).iff (l₂.getD k defB))) := by
    intro defB k hk
    have hklt : k < m := by rw [hlen1] at hk; exact hk
    have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
      by_cases hy : y = x
      · subst hy; rw [updateEnv_same]; omega
      · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
    have hg1 : l₁.getD k defB = bformTranslate (updateEnv ρ x k) E₁ φ := by
      dsimp only [l₁]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hklt,
        Option.map_some, Option.getD_some]
    have hg2 : l₂.getD k defB = bformTranslate (updateEnv ρ x k) E₂ φ := by
      dsimp only [l₂]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hklt,
        Option.map_some, Option.getD_some]
    rw [hg1, hg2]
    exact (h₁ B' D S D_H S_H sBit d hB'2 hS hSH hsBit H (updateEnv ρ x k) E₁ E₂
      hDH hSH_b hρ' (hE₁.mono hBB' (Nat.le_refl D) (Nat.le_refl S))
      (hE₂.mono hBB' (Nat.le_refl D) (Nat.le_refl S)) hlen hbits (by omega)).mono
      (Nat.le_refl d) (Nat.mul_le_mul_right W (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)))
  have hsum_le : bSumSize l₁ + bSumSize l₂ ≤ 2 * B' * B' ^ eSub * W := by
    have hSW : B' * (B' ^ eSub * S) ≤ B' * B' ^ eSub * W := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left B' (Nat.mul_le_mul_left _ (by dsimp only [W]; omega))
    have : 2 * B' * B' ^ eSub * W = 2 * (B' * B' ^ eSub * W) := by ac_rfl
    omega
  have hM_le : H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4 ≤ 11 * B' * B' ^ eSub * W := by
    have h1 : B' * B' ^ eSub * W ≥ W :=
      Nat.le_mul_of_pos_left W (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
    have h2 : H.bSize + 4 ≤ 5 * W := by dsimp only [W]; omega
    have h3 : 3 * (bSumSize l₁ + bSumSize l₂) ≤ 6 * B' * B' ^ eSub * W := by
      calc 3 * (bSumSize l₁ + bSumSize l₂) ≤ 3 * (2 * B' * B' ^ eSub * W) :=
            Nat.mul_le_mul_left 3 hsum_le
        _ = 3 * 2 * B' * B' ^ eSub * W := by ac_rfl
        _ = 6 * B' * B' ^ eSub * W := rfl
    have h4 : 5 * W ≤ 5 * (B' * B' ^ eSub * W) := Nat.mul_le_mul_left 5 h1
    have h5 : 5 * (B' * B' ^ eSub * W) = 5 * B' * B' ^ eSub * W := by ac_rfl
    have h6 : 5 * B' * B' ^ eSub * W + 6 * B' * B' ^ eSub * W = 11 * B' * B' ^ eSub * W := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    omega
  have hd_sub : max H.bDepth (max (bMaxDepth l₁) (bMaxDepth l₂)) + Nat.log2 l₁.length + 74 ≤ d := by
    rw [hlen1]; omega
  have hsz_bd : 2 * l₁.length * (B' ^ eSub * W +
        600 * (Nat.log2 l₁.length + 2) * (bSumSize l₁ + bSumSize l₂ + 2) +
        (cDAGRule + 200) * (H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4)) +
      20000 * (2 * l₁.length + 1) * (H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4) +
      4000 * l₁.length * (bSumSize l₁ + bSumSize l₂) + 12000 ≤ B ^ eOut * W := by
    rw [hlen1]
    have hpow_tot : 16 * (60000 * (cDAGRule + 2000)) * (B' ^ (eSub + 3) * W) ≤ B ^ eOut * W := by
      have h1 : 16 * (60000 * (cDAGRule + 2000)) ≤ B ^ (cDAGRulePow + 4) := by
        rw [Nat.pow_add, Nat.mul_comm (B ^ cDAGRulePow)]
        exact Nat.mul_le_mul (pow4_ge_16 hB) (cDAGRule_le_pow hB)
      have h2 : B' ^ (eSub + 3) = B ^ (eb * (eSub + 3)) := by dsimp only [B']; rw [← Nat.pow_mul]
      rw [h2, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right W (by
        have h3 := pow_mul_factor_le hB (Nat.le_refl (eb * (eSub + 3))) h1
        rwa [← Nat.add_assoc] at h3)
    exact bform_env_congr_quant_sz hB'2 hWpos hm hsum_le hM_le hpow_tot
  have h12_le : 12000 * (2 * l₁.length + 1) * (H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4) ≤
      20000 * (2 * l₁.length + 1) * (H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have h8_le : 8000 ≤ 12000 := by decide
  have hl2_eq : (List.range (b.evalLen ρ fun U => (E₂ U).length)).map
      (fun k => bformTranslate (updateEnv ρ x k) E₂ φ) = l₂ := by
    dsimp only [l₂, m]; rw [hL]
  cases isAll
  · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [bformTranslate]; rw [hl2_eq]
    exact (dag_cong_balOr_under hlen12 (hpt .bot) (Nat.le_trans (by omega) hd_sub)).mono
      (Nat.le_refl d) hsz_bd
  · simp only [↓reduceIte]; dsimp only [bformTranslate]; rw [hl2_eq]
    exact (dag_cong_bBigAnd_under hlen12 (hpt .top) (Nat.le_trans (by omega) hd_sub)).mono
      (Nat.le_refl d)
      (Nat.le_trans (Nat.add_le_add
        (Nat.add_le_add_right (Nat.add_le_add_left h12_le _) _) h8_le) hsz_bd)

/-- Contextual environment congruence for `bformTranslate` under guard `H`: if `E₁` and `E₂` have
matching lengths and satisfy `H → (E₁ U[i] ↔ E₂ U[i])` for all `U, i`, then in `O(log B)` depth
and polynomial size `B ^ eC * (sBit + S + S_H)`, `DAGFrege` derives
`H → (bformTranslate ρ E₁ φ ↔ bformTranslate ρ E₂ φ)`. -/
theorem bform_env_congr_under (φ : SigmaB0Form) :
    ∃ (cD dC eC : Nat), ∀ (B D S D_H S_H sBit d : Nat),
      2 ≤ B → 1 ≤ S → 1 ≤ S_H → 1 ≤ sBit →
      ∀ (H : BForm) (ρ : Nat → Nat) (E₁ E₂ : Nat → List BForm),
        H.bDepth ≤ D_H → H.bSize ≤ S_H →
        (∀ x, ρ x ≤ B) →
        BFormEnvBounded B D S E₁ →
        BFormEnvBounded B D S E₂ →
        (∀ U, (E₁ U).length = (E₂ U).length) →
        (∀ U i, i < (E₁ U).length →
          DAGDerives d sBit (.imp H (((E₁ U).getD i .bot).iff ((E₂ U).getD i .bot)))) →
        max D_H D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eC * (sBit + S + S_H))
          (.imp H ((bformTranslate ρ E₁ φ).iff (bformTranslate ρ E₂ φ))) := by
  induction φ with
  | eq t₁ t₂ =>
      refine ⟨0, 16, 8, fun B D S D_H S_H sBit d hB hS hSH hsBit H ρ E₁ E₂ hDH hSH_b _ _ _ hlen _ hd => ?_⟩
      have hL : (fun U => (E₁ U).length) = fun U => (E₂ U).length := funext hlen
      have heq : bformTranslate ρ E₁ (.eq t₁ t₂) = bformTranslate ρ E₂ (.eq t₁ t₂) := by
        simp only [bformTranslate, hL]
      rw [heq]
      have hD0 : (bformTranslate ρ E₂ (.eq t₁ t₂)).bDepth = 0 := by
        dsimp only [bformTranslate]; split <;> rfl
      have hS0 : (bformTranslate ρ E₂ (.eq t₁ t₂)).bSize = 1 := by
        dsimp only [bformTranslate]; split <;> rfl
      have hr := dag_weaken H (dag_iff_refl (d := d) (bformTranslate ρ E₂ (.eq t₁ t₂)) (by omega))
        (by simp only [BForm.iff, BForm.bDepth]; omega)
      refine hr.mono (Nat.le_refl d) ?_
      have h256 : 256 ≤ B ^ 8 := by
        have := Nat.mul_le_mul (pow4_ge_16 hB) (pow4_ge_16 hB); rw [← Nat.pow_add] at this; exact this
      have hmul := Nat.mul_le_mul h256 (show S_H + 1 ≤ sBit + S + S_H by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      simp only [BForm.iff, BForm.bSize] at *; clear hr; omega
  | le t₁ t₂ =>
      refine ⟨0, 16, 8, fun B D S D_H S_H sBit d hB hS hSH hsBit H ρ E₁ E₂ hDH hSH_b _ _ _ hlen _ hd => ?_⟩
      have hL : (fun U => (E₁ U).length) = fun U => (E₂ U).length := funext hlen
      have heq : bformTranslate ρ E₁ (.le t₁ t₂) = bformTranslate ρ E₂ (.le t₁ t₂) := by
        simp only [bformTranslate, hL]
      rw [heq]
      have hD0 : (bformTranslate ρ E₂ (.le t₁ t₂)).bDepth = 0 := by
        dsimp only [bformTranslate]; split <;> rfl
      have hS0 : (bformTranslate ρ E₂ (.le t₁ t₂)).bSize = 1 := by
        dsimp only [bformTranslate]; split <;> rfl
      have hr := dag_weaken H (dag_iff_refl (d := d) (bformTranslate ρ E₂ (.le t₁ t₂)) (by omega))
        (by simp only [BForm.iff, BForm.bDepth]; omega)
      refine hr.mono (Nat.le_refl d) ?_
      have h256 : 256 ≤ B ^ 8 := by
        have := Nat.mul_le_mul (pow4_ge_16 hB) (pow4_ge_16 hB); rw [← Nat.pow_add] at this; exact this
      have hmul := Nat.mul_le_mul h256 (show S_H + 1 ≤ sBit + S + S_H by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      simp only [BForm.iff, BForm.bSize] at *; clear hr; omega
  | lt t₁ t₂ =>
      refine ⟨0, 16, 8, fun B D S D_H S_H sBit d hB hS hSH hsBit H ρ E₁ E₂ hDH hSH_b _ _ _ hlen _ hd => ?_⟩
      have hL : (fun U => (E₁ U).length) = fun U => (E₂ U).length := funext hlen
      have heq : bformTranslate ρ E₁ (.lt t₁ t₂) = bformTranslate ρ E₂ (.lt t₁ t₂) := by
        simp only [bformTranslate, hL]
      rw [heq]
      have hD0 : (bformTranslate ρ E₂ (.lt t₁ t₂)).bDepth = 0 := by
        dsimp only [bformTranslate]; split <;> rfl
      have hS0 : (bformTranslate ρ E₂ (.lt t₁ t₂)).bSize = 1 := by
        dsimp only [bformTranslate]; split <;> rfl
      have hr := dag_weaken H (dag_iff_refl (d := d) (bformTranslate ρ E₂ (.lt t₁ t₂)) (by omega))
        (by simp only [BForm.iff, BForm.bDepth]; omega)
      refine hr.mono (Nat.le_refl d) ?_
      have h256 : 256 ≤ B ^ 8 := by
        have := Nat.mul_le_mul (pow4_ge_16 hB) (pow4_ge_16 hB); rw [← Nat.pow_add] at this; exact this
      have hmul := Nat.mul_le_mul h256 (show S_H + 1 ≤ sBit + S + S_H by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      simp only [BForm.iff, BForm.bSize] at *; clear hr; omega
  | const b =>
      refine ⟨0, 16, 8, fun B D S D_H S_H sBit d hB hS hSH hsBit H ρ E₁ E₂ hDH hSH_b _ _ _ _ _ hd => ?_⟩
      have hD0 : (bformTranslate ρ E₁ (.const b)).bDepth = 0 := by
        cases b <;> rfl
      have hS0 : (bformTranslate ρ E₁ (.const b)).bSize = 1 := by
        cases b <;> rfl
      have hr := dag_weaken H (dag_iff_refl (d := d) (bformTranslate ρ E₁ (.const b)) (by omega))
        (by simp only [BForm.iff, BForm.bDepth]; omega)
      refine hr.mono (Nat.le_refl d) ?_
      have h256 : 256 ≤ B ^ 8 := by
        have := Nat.mul_le_mul (pow4_ge_16 hB) (pow4_ge_16 hB); rw [← Nat.pow_add] at this; exact this
      have hmul := Nat.mul_le_mul h256 (show S_H + 1 ≤ sBit + S + S_H by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      simp only [BForm.iff, BForm.bSize] at *; clear hr; omega
  | mem t U =>
      refine ⟨0, 16, 8, fun B D S D_H S_H sBit d hB hS hSH hsBit H ρ E₁ E₂ hDH hSH_b _ _ _ hlen hbits hd => ?_⟩
      have hL : (fun V => (E₁ V).length) = fun V => (E₂ V).length := funext hlen
      dsimp only [bformTranslate]; rw [hL]
      let k := t.evalLen ρ (fun V => (E₂ V).length)
      have h256 : 256 ≤ B ^ 8 := by
        have := Nat.mul_le_mul (pow4_ge_16 hB) (pow4_ge_16 hB); rw [← Nat.pow_add] at this; exact this
      by_cases hk : k < (E₁ U).length
      · refine (hbits U k hk).mono (Nat.le_refl d) ?_
        have := Nat.mul_le_mul h256 (show sBit ≤ sBit + S + S_H by omega); omega
      · have hk2 : ¬k < (E₂ U).length := by rw [← hlen U]; exact hk
        have hg1 : (E₁ U).getD k .bot = .bot := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        have hg2 : (E₂ U).getD k .bot = .bot := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        change DAGDerives d _ (.imp H (((E₁ U).getD k .bot).iff ((E₂ U).getD k .bot)))
        rw [hg1, hg2]
        have hr := dag_weaken H (dag_iff_refl (d := d) .bot (by simp [BForm.bDepth]; omega))
          (by simp only [BForm.iff, BForm.bDepth]; omega)
        refine hr.mono (Nat.le_refl d) ?_
        have hmul := Nat.mul_le_mul h256 (show S_H + 1 ≤ sBit + S + S_H by omega)
        rw [Nat.mul_add, Nat.mul_one] at hmul
        simp only [BForm.iff, BForm.bSize] at *; clear hr; omega
  | neg φ ih =>
      obtain ⟨c₁, d₁, e₁, h₁⟩ := ih
      let m := max e₁ φ.bformSizeExp
      let eOut := m + cDAGRulePow + 2
      refine ⟨max c₁ φ.bformLogCoeff, max d₁ φ.bformDepthConst + 64, eOut,
        fun B D S D_H S_H sBit d hB hS hSH hsBit H ρ E₁ E₂ hDH hSH_b hρ hE₁ hE₂ hlen hbits hd => ?_⟩
      have hm1 := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_left c₁ φ.bformLogCoeff)
      have hm2 := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right c₁ φ.bformLogCoeff)
      have hD1 := bDepth_bformTranslate_le φ B D S hB ρ E₁ hρ hE₁
      have hD2 := bDepth_bformTranslate_le φ B D S hB ρ E₂ hρ hE₂
      have hS1 := bSize_bformTranslate_le φ B D S hB hS ρ E₁ hρ hE₁
      have hS2 := bSize_bformTranslate_le φ B D S hB hS ρ E₂ hρ hE₂
      have hsub := h₁ B D S D_H S_H sBit d hB hS hSH hsBit H ρ E₁ E₂ hDH hSH_b hρ hE₁ hE₂ hlen hbits (by omega)
      dsimp only [bformTranslate]
      refine (dag_cong_neg_under hsub (by omega)).mono (Nat.le_refl d) ?_
      have hM1 : B ^ e₁ ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hM2 : B ^ φ.bformSizeExp ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hMpos : 1 ≤ B ^ m := Nat.pow_pos (by omega)
      have hsz_sum : H.bSize + (bformTranslate ρ E₁ φ).bSize + (bformTranslate ρ E₂ φ).bSize ≤
          10 * (B ^ m * (sBit + S + S_H)) := by
        have h1 : B ^ φ.bformSizeExp * S ≤ B ^ m * (sBit + S + S_H) := Nat.mul_le_mul hM2 (by omega)
        have h2 : S_H ≤ B ^ m * (sBit + S + S_H) :=
          Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ hMpos)
        omega
      have hfin : 60000 * (cDAGRule + 2000) * (B ^ m * (sBit + S + S_H)) ≤
          B ^ eOut * (sBit + S + S_H) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (cDAGRule_pow_mul_le hB (by dsimp only [eOut]; omega))
      have hlin := cDAGRule_lin_le (k := 20) (c := 20) (Nat.mul_pos hMpos (by omega))
        (Nat.mul_le_mul_right _ hM1) (Nat.zero_le _) hsz_sum (by decide) (by decide) hfin
      simpa only [Nat.add_zero] using hlin
  | and φ ψ ih1 ih2 => exact bform_env_congr_bin true φ ψ ih1 ih2
  | or φ ψ ih1 ih2 => exact bform_env_congr_bin false φ ψ ih1 ih2
  | bAll x b φ ih => exact bform_env_congr_quant true x b φ ih
  | bEx x b φ ih => exact bform_env_congr_quant false x b φ ih

/-- Compiles a `Σ^B_0`-definable string comprehension `F : SigmaB0StrDef` into a list of `BForm`
bit formulas under `(ρ, E)`. -/
def bformStrOfDef (ρ : Nat → Nat) (E : Nat → List BForm) (F : SigmaB0StrDef) : List BForm :=
  (List.range (F.lenTerm.evalLen ρ (fun U => (E U).length))).map fun k =>
    bformTranslate (updateEnv ρ F.bitVar k) E F.bitForm

/-- Exact length of `bformStrOfDef ρ E F`. -/
@[simp] theorem bformStrOfDef_length (ρ : Nat → Nat) (E : Nat → List BForm) (F : SigmaB0StrDef) :
    (bformStrOfDef ρ E F).length = F.lenTerm.evalLen ρ (fun U => (E U).length) := by
  simp [bformStrOfDef]

/-- Updating `ρ` strictly above `F.maxVar` leaves `bformStrOfDef` unchanged. -/
theorem bformStrOfDef_update_above (F : SigmaB0StrDef) (ρ : Nat → Nat) (E : Nat → List BForm)
    (x v : Nat) (hx : F.maxVar < x) :
    bformStrOfDef (updateEnv ρ x v) E F = bformStrOfDef ρ E F := by
  have hlen : F.lenTerm.evalLen (updateEnv ρ x v) (fun U => (E U).length) =
      F.lenTerm.evalLen ρ (fun U => (E U).length) :=
    evalLen_update_above F.lenTerm ρ _ x v (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hx)
  dsimp only [bformStrOfDef]; rw [hlen]
  apply List.map_congr_left; intro k _
  refine bformTranslate_congr_env E F.bitForm _ _ fun z hz => ?_
  by_cases hzb : z = F.bitVar
  · subst hzb; simp
  · have hzx : z ≠ x :=
      Nat.ne_of_lt (Nat.lt_of_le_of_lt hz
        (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hx))
    simp [updateEnv, hzb, hzx]

/-- Length, logarithmic depth, and polynomial size bounds on `bformStrOfDef ρ E F`. -/
theorem bformStrOfDef_bounded {B D S : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    (ρ : Nat → Nat) (E : Nat → List BForm) (F : SigmaB0StrDef)
    (hρ : ∀ x, ρ x ≤ B) (hE : BFormEnvBounded B D S E) :
    (bformStrOfDef ρ E F).length ≤ B ^ F.lenTerm.polyExp ∧
    ∀ f ∈ bformStrOfDef ρ E F,
      f.bDepth ≤ D + (F.lenTerm.polyExp + 1) * F.bitForm.bformLogCoeff * (Nat.log2 B + 1) +
        F.bitForm.bformDepthConst ∧
      f.bSize ≤ B ^ (F.lenTerm.polyExp * F.bitForm.bformSizeExp) * S := by
  let B' := B ^ F.lenTerm.polyExp
  have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B
  have hB'2 : 2 ≤ B' := Nat.le_trans hB hBB'
  have hlen : F.lenTerm.evalLen ρ (fun U => (E U).length) ≤ B' :=
    NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 F.lenTerm
  have hlog_B' : Nat.log2 B' + 1 ≤ (F.lenTerm.polyExp + 1) * (Nat.log2 B + 1) := by
    have := nat_log2_pow_le B F.lenTerm.polyExp; dsimp only [B']; rw [Nat.add_mul, Nat.one_mul]; omega
  refine ⟨by rw [bformStrOfDef_length]; exact hlen, fun f hf => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
  have hklt : k < F.lenTerm.evalLen ρ (fun U => (E U).length) := List.mem_range.mp hk
  have hρ' : ∀ y, updateEnv ρ F.bitVar k y ≤ B' := fun y => by
    by_cases hy : y = F.bitVar
    · subst hy; rw [updateEnv_same]; omega
    · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
  have hD := bDepth_bformTranslate_le F.bitForm B' D S hB'2 _ E hρ'
    (hE.mono hBB' (Nat.le_refl D) (Nat.le_refl S))
  have hmul : F.bitForm.bformLogCoeff * (Nat.log2 B' + 1) ≤
      (F.lenTerm.polyExp + 1) * F.bitForm.bformLogCoeff * (Nat.log2 B + 1) := by
    calc F.bitForm.bformLogCoeff * (Nat.log2 B' + 1)
        ≤ F.bitForm.bformLogCoeff * ((F.lenTerm.polyExp + 1) * (Nat.log2 B + 1)) :=
          Nat.mul_le_mul_left _ hlog_B'
      _ = (F.lenTerm.polyExp + 1) * F.bitForm.bformLogCoeff * (Nat.log2 B + 1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm F.bitForm.bformLogCoeff]
  have hsz := bSize_bformTranslate_le F.bitForm B' D S hB'2 hS _ E hρ'
    (hE.mono hBB' (Nat.le_refl D) (Nat.le_refl S))
  rw [show B' ^ F.bitForm.bformSizeExp = B ^ (F.lenTerm.polyExp * F.bitForm.bformSizeExp) by
    dsimp only [B']; rw [← Nat.pow_mul]] at hsz
  exact ⟨by omega, hsz⟩

private theorem bformEnvBounded_update_strDef {B D S : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    (ρ : Nat → Nat) (E : Nat → List BForm) (Y : Nat) (F : SigmaB0StrDef)
    (hρ : ∀ x, ρ x ≤ B) (hE : BFormEnvBounded B D S E) :
    BFormEnvBounded (B ^ F.lenTerm.polyExp)
      (D + (F.lenTerm.polyExp + 1) * F.bitForm.bformLogCoeff * (Nat.log2 B + 1) +
        F.bitForm.bformDepthConst)
      (B ^ (F.lenTerm.polyExp * F.bitForm.bformSizeExp) * S)
      (updateEnv E Y (bformStrOfDef ρ E F)) := by
  obtain ⟨hGL, hGB⟩ := bformStrOfDef_bounded hB hS ρ E F hρ hE
  have hBB' : B ≤ B ^ F.lenTerm.polyExp := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B
  exact bformEnvBounded_update
    (hE.mono hBB' (by omega) (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega))))
    Y _ hGL hGB

private theorem bform_substStr_quant_sz {R B' eSub S m s12 out : Nat}
    (hB' : 2 ≤ B') (hS : 1 ≤ S) (hm : m ≤ B') (hs12 : s12 ≤ 2 * (B' * (B' ^ eSub * S)))
    (hfin : 60000 * (R + 2000) * (B' ^ (eSub + 2) * S) ≤ out) :
    m * (B' ^ eSub * S) + (2 * m + 1) * (4 * (R + 20) + 100) + 4 * (R + 20) * m * s12 ≤ out := by
  let P := B' ^ (eSub + 2) * S
  have hB'e2 : B' ^ (eSub + 2) = B' * B' * B' ^ eSub := by rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
  have hA : m * (B' ^ eSub * S) ≤ P := by
    dsimp only [P]; rw [hB'e2]
    calc _ ≤ B' * (B' ^ eSub * S) := Nat.mul_le_mul_right _ hm
      _ ≤ B' * B' * (B' ^ eSub * S) := Nat.mul_le_mul_right _ (Nat.le_mul_self B')
      _ = B' * B' * B' ^ eSub * S := (Nat.mul_assoc _ _ _).symm
  have hB1 : (2 * m + 1) * (4 * (R + 20) + 100) ≤ 3 * (4 * (R + 20) + 100) * P := by
    have hB'P : B' ≤ P :=
      Nat.le_trans (Nat.le_self_pow (Nat.ne_of_gt (by omega : 0 < eSub + 2)) B')
        (Nat.le_mul_of_pos_right _ hS)
    calc _ ≤ 3 * B' * (4 * (R + 20) + 100) := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * (4 * (R + 20) + 100) * B' := by ac_rfl
      _ ≤ 3 * (4 * (R + 20) + 100) * P := Nat.mul_le_mul_left _ hB'P
  have hC1 : 4 * (R + 20) * m * s12 ≤ 8 * (R + 20) * P := by
    calc _ ≤ 4 * (R + 20) * B' * (2 * (B' * (B' ^ eSub * S))) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hs12
      _ = 4 * 2 * (R + 20) * (B' * B' * B' ^ eSub * S) := by ac_rfl
      _ = 8 * (R + 20) * P := by dsimp only [P]; rw [hB'e2]
  have hstep := Nat.mul_le_mul_right P
    (show 1 + 3 * (4 * (R + 20) + 100) + 8 * (R + 20) ≤ 60000 * (R + 2000) by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hstep
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hA hB1) hC1) (Nat.le_trans hstep hfin)

set_option maxHeartbeats 400000 in
private theorem bform_substStrRaw_iff (Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form) :
    ∃ (cD dC eC : Nat), ∀ (B D S d : Nat),
      2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ x, ρ x ≤ B) →
        BFormEnvBounded B D S E →
        φ.boundVarsGe (F.maxVar + 1) →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eC * S)
          ((bformTranslate ρ E (φ.substStrRaw Y F)).iff
            (bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) φ)) := by
  let eL := F.lenTerm.polyExp
  let eF := eL * F.bitForm.bformSizeExp
  let cF := (eL + 1) * F.bitForm.bformLogCoeff
  let dF := F.bitForm.bformDepthConst
  induction φ with
  | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ =>
      refine ⟨0, 16, 8, fun B D S d hB hS ρ E _ _ _ hd => ?_⟩
      have hL : (fun U => (updateEnv E Y (bformStrOfDef ρ E F) U).length) =
          updateEnv (fun U => (E U).length) Y (F.lenTerm.evalLen ρ (fun U => (E U).length)) := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      have h256 : 256 ≤ B ^ 8 * S := by
        have h1 : 256 ≤ B ^ 8 := by
          have := Nat.mul_le_mul (pow4_ge_16 hB) (pow4_ge_16 hB); rw [← Nat.pow_add] at this; exact this
        exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hS)
      simp only [SigmaB0Form.substStrRaw, bformTranslate, hL, NumTerm.evalLen_substStrLen]
      split <;> exact (dag_iff_refl (d := d) _ (by simp [BForm.bDepth]; omega)).mono
        (Nat.le_refl d) (by simp [BForm.bSize]; omega)
  | const b =>
      refine ⟨0, 16, 8, fun B D S d hB hS ρ E _ _ _ hd => ?_⟩
      have h256 : 256 ≤ B ^ 8 * S := by
        have h1 : 256 ≤ B ^ 8 := by
          have := Nat.mul_le_mul (pow4_ge_16 hB) (pow4_ge_16 hB); rw [← Nat.pow_add] at this; exact this
        exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hS)
      dsimp only [SigmaB0Form.substStrRaw, bformTranslate]
      cases b <;> exact (dag_iff_refl (d := d) _ (by simp [BForm.bDepth]; omega)).mono
        (Nat.le_refl d) (by simp [BForm.bSize]; omega)
  | mem t Z =>
      let eT := (t.substStrLen Y F.lenTerm).polyExp
      let eM := max eT eL
      let eOut := eM * F.bitForm.bformSizeExp + cDAGRulePow + 4
      refine ⟨(eM + 1) * F.bitForm.bformLogCoeff, dF + 64, eOut,
        fun B D S d hB hS ρ E hρ hE _ hd => ?_⟩
      have hL : (fun U => (updateEnv E Y (bformStrOfDef ρ E F) U).length) =
          updateEnv (fun U => (E U).length) Y (F.lenTerm.evalLen ρ (fun U => (E U).length)) := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      have ht : (t.substStrLen Y F.lenTerm).evalLen ρ (fun U => (E U).length) =
          t.evalLen ρ (fun U => (updateEnv E Y (bformStrOfDef ρ E F) U).length) := by
        rw [hL, NumTerm.evalLen_substStrLen]
      dsimp only [SigmaB0Form.substStrRaw]
      by_cases hZY : Z = Y
      · subst hZY
        simp only [↓reduceIte, bformTranslate, updateEnv_same, ← ht, bformTranslate_substNum]
        let idx := (t.substStrLen Z F.lenTerm).evalLen ρ (fun U => (E U).length)
        let m := F.lenTerm.evalLen ρ (fun U => (E U).length)
        let ψ := bformTranslate (updateEnv ρ F.bitVar idx) E F.bitForm
        have hB' : B ≤ B ^ eM := Nat.le_self_pow (by have := F.lenTerm.polyExp_pos; dsimp only [eM, eL]; omega) B
        have hidx_le : idx ≤ B ^ eM :=
          Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 _)
            (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
        have hρ' : ∀ y, updateEnv ρ F.bitVar idx y ≤ B ^ eM := fun y => by
          by_cases hy : y = F.bitVar
          · subst hy; rw [updateEnv_same]; exact hidx_le
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hB'
        have hlog_B' : Nat.log2 (B ^ eM) + 1 ≤ (eM + 1) * (Nat.log2 B + 1) := by
          have := nat_log2_pow_le B eM; rw [Nat.add_mul, Nat.one_mul]; omega
        have hDψ : ψ.bDepth ≤ D + (eM + 1) * F.bitForm.bformLogCoeff * (Nat.log2 B + 1) + dF := by
          have h1 := bDepth_bformTranslate_le F.bitForm (B ^ eM) D S (Nat.le_trans hB hB') _ E hρ'
            (hE.mono hB' (Nat.le_refl D) (Nat.le_refl S))
          have h2 : F.bitForm.bformLogCoeff * (Nat.log2 (B ^ eM) + 1) ≤
              (eM + 1) * F.bitForm.bformLogCoeff * (Nat.log2 B + 1) := by
            calc _ ≤ F.bitForm.bformLogCoeff * ((eM + 1) * (Nat.log2 B + 1)) :=
                  Nat.mul_le_mul_left _ hlog_B'
              _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm F.bitForm.bformLogCoeff]
          dsimp only [ψ, dF]; omega
        have hSψ : ψ.bSize ≤ B ^ (eM * F.bitForm.bformSizeExp) * S := by
          have h := bSize_bformTranslate_le F.bitForm (B ^ eM) D S (Nat.le_trans hB hB') hS _ E hρ'
            (hE.mono hB' (Nat.le_refl D) (Nat.le_refl S))
          rwa [← Nat.pow_mul] at h
        have hbd : 70 * 1 + 60 + (cDAGRule + 20) * (1 + ψ.bSize) + 20 ≤ B ^ eOut * S := by
          have hpos : 1 ≤ B ^ (eM * F.bitForm.bformSizeExp) * S :=
            Nat.mul_pos (Nat.pow_pos (by omega)) hS
          have hfin : 60000 * (cDAGRule + 2000) * (B ^ (eM * F.bitForm.bformSizeExp) * S) ≤ B ^ eOut * S := by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right S (cDAGRule_pow_mul_le hB (by dsimp only [eOut]; omega))
          have hlin := cDAGRule_lin_le (k := 20) (c := 150) hpos (Nat.zero_le _) (Nat.zero_le _)
            (show 1 + ψ.bSize ≤ 10 * (B ^ (eM * F.bitForm.bformSizeExp) * S) by omega)
            (by decide) (by decide) hfin
          simp only [Nat.zero_add] at hlin
          have : 70 * 1 + 60 + (cDAGRule + 20) * (1 + ψ.bSize) + 20 =
              (cDAGRule + 20) * (1 + ψ.bSize) + 150 := by generalize cDAGRule = R; omega
          rw [this]; exact hlin
        by_cases hlt : idx < m
        · have hget : (bformStrOfDef ρ E F).getD idx .bot = ψ := by
            dsimp only [bformStrOfDef]
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
              Option.map_some, Option.getD_some]
          change DAGDerives d _
            ((BForm.and (if decide (idx < m) then .top else .bot) ψ).iff
              ((bformStrOfDef ρ E F).getD idx .bot))
          rw [decide_eq_true hlt, hget]; simp only [↓reduceIte]
          exact (dag_and_top_left (dag_iff_refl (d := d) .top (by simp [BForm.bDepth]; omega)) (B := ψ)
            (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d)
            (by simp only [BForm.bSize]; exact hbd)
        · have hget : (bformStrOfDef ρ E F).getD idx .bot = .bot := by
            dsimp only [bformStrOfDef]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
          change DAGDerives d _
            ((BForm.and (if decide (idx < m) then .top else .bot) ψ).iff
              ((bformStrOfDef ρ E F).getD idx .bot))
          rw [decide_eq_false hlt, hget]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact (dag_and_bot_left (dag_iff_refl (d := d) .bot (by simp [BForm.bDepth]; omega)) (B := ψ)
            (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d)
            (by simp only [BForm.bSize]; exact hbd)
      · simp only [hZY, ↓reduceIte, bformTranslate, updateEnv_ne _ _ hZY, ← ht]
        have hf := bformEnvBounded_getD hE hS Z ((t.substStrLen Y F.lenTerm).evalLen ρ (fun U => (E U).length))
        have h130 : 130 ≤ B ^ eOut := by
          have h1 : 130 ≤ 60000 * (cDAGRule + 2000) :=
            Nat.le_trans (by decide : 130 ≤ 60000 * 2000)
              (Nat.mul_le_mul_left 60000 (Nat.le_add_left 2000 cDAGRule))
          exact Nat.le_trans h1 (Nat.le_trans (cDAGRule_le_pow hB)
            (Nat.pow_le_pow_right (by omega) (by dsimp only [eOut]; omega)))
        have hbd : 70 * S + 60 ≤ B ^ eOut * S := by
          have := Nat.mul_le_mul_right S h130; omega
        exact (dag_iff_refl (d := d) _ (by omega)).mono (Nat.le_refl d) (by omega)
  | neg φ ih =>
      obtain ⟨c₁, d₁, e₁, h₁⟩ := ih
      let c2 := cF + (eL + 1) * φ.bformLogCoeff
      let m := max e₁ (max (φ.substStrRaw Y F).bformSizeExp (eL * φ.bformSizeExp + eF))
      let eOut := m + cDAGRulePow + 2
      refine ⟨max c₁ (max (φ.substStrRaw Y F).bformLogCoeff c2),
        max d₁ (max (φ.substStrRaw Y F).bformDepthConst (dF + φ.bformDepthConst)) + 64, eOut,
        fun B D S d hB hS ρ E hρ hE hbv hd => ?_⟩
      have hlg : ∀ c, c ≤ max c₁ (max (φ.substStrRaw Y F).bformLogCoeff c2) →
          c * (Nat.log2 B + 1) ≤ max c₁ (max (φ.substStrRaw Y F).bformLogCoeff c2) * (Nat.log2 B + 1) :=
        fun c hc => Nat.mul_le_mul_right _ hc
      have hlg1 := hlg c₁ (by omega)
      have hlg2 := hlg (φ.substStrRaw Y F).bformLogCoeff (by omega)
      have hlg3 := hlg c2 (by omega)
      have hE' := bformEnvBounded_update_strDef hB hS ρ E Y F hρ hE
      have hBB' : B ≤ B ^ eL := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B
      have hlog_B' : Nat.log2 (B ^ eL) + 1 ≤ (eL + 1) * (Nat.log2 B + 1) := by
        have := nat_log2_pow_le B eL; rw [Nat.add_mul, Nat.one_mul]; omega
      have hD1 := bDepth_bformTranslate_le (φ.substStrRaw Y F) B D S hB ρ E hρ hE
      have hD2 : (bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) φ).bDepth ≤
          D + c2 * (Nat.log2 B + 1) + (dF + φ.bformDepthConst) := by
        have h := bDepth_bformTranslate_le φ (B ^ eL)
          (D + cF * (Nat.log2 B + 1) + dF) (B ^ eF * S) (Nat.le_trans hB hBB') ρ _
          (fun y => Nat.le_trans (hρ y) hBB') hE'
        have hm : φ.bformLogCoeff * (Nat.log2 (B ^ eL) + 1) ≤
            (eL + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) := by
          calc _ ≤ φ.bformLogCoeff * ((eL + 1) * (Nat.log2 B + 1)) := Nat.mul_le_mul_left _ hlog_B'
            _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm φ.bformLogCoeff]
        have hsum : c2 * (Nat.log2 B + 1) =
            cF * (Nat.log2 B + 1) + (eL + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) :=
          Nat.add_mul _ _ _
        omega
      have hS1 : (bformTranslate ρ E (φ.substStrRaw Y F)).bSize ≤ B ^ m * S :=
        Nat.le_trans (bSize_bformTranslate_le _ B D S hB hS ρ E hρ hE)
          (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [m]; omega)))
      have hS2 : (bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) φ).bSize ≤ B ^ m * S := by
        have h := bSize_bformTranslate_le φ (B ^ eL)
          (D + cF * (Nat.log2 B + 1) + dF) (B ^ eF * S) (Nat.le_trans hB hBB')
          (Nat.mul_pos (Nat.pow_pos (by omega)) hS) ρ _ (fun y => Nat.le_trans (hρ y) hBB') hE'
        rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add] at h
        exact Nat.le_trans h (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [m]; omega)))
      have hsub := h₁ B D S d hB hS ρ E hρ hE hbv (by omega)
      dsimp only [SigmaB0Form.substStrRaw, bformTranslate]
      refine (dag_cong_neg hsub (by omega)).mono (Nat.le_refl d) ?_
      have hM1 : B ^ e₁ * S ≤ B ^ m * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [m]; omega))
      have hpos : 1 ≤ B ^ m * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have hfin : 60000 * (cDAGRule + 2000) * (B ^ m * S) ≤ B ^ eOut * S := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right S (cDAGRule_pow_mul_le hB (by dsimp only [eOut]; omega))
      have hlin := cDAGRule_lin_le (k := 20) (c := 20) hpos hM1 (Nat.zero_le _)
        (show (bformTranslate ρ E (φ.substStrRaw Y F)).bSize +
          (bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) φ).bSize ≤ 10 * (B ^ m * S) by omega)
        (by decide) (by decide) hfin
      simpa only [Nat.add_zero] using hlin
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
      obtain ⟨c₁, d₁, e₁, h₁⟩ := ih1
      obtain ⟨c₂, d₂, e₂, h₂⟩ := ih2
      let c2 := cF + (eL + 1) * max φ.bformLogCoeff ψ.bformLogCoeff
      let cMax := max (max c₁ c₂) (max (max (φ.substStrRaw Y F).bformLogCoeff (ψ.substStrRaw Y F).bformLogCoeff) c2)
      let dMax := max (max d₁ d₂) (max (max (φ.substStrRaw Y F).bformDepthConst (ψ.substStrRaw Y F).bformDepthConst)
        (dF + max φ.bformDepthConst ψ.bformDepthConst)) + 64
      let m := max (max e₁ e₂)
        (max (max (φ.substStrRaw Y F).bformSizeExp (ψ.substStrRaw Y F).bformSizeExp)
          (eL * max φ.bformSizeExp ψ.bformSizeExp + eF))
      let eOut := m + cDAGRulePow + 2
      refine ⟨cMax, dMax, eOut, fun B D S d hB hS ρ E hρ hE hbv hd => ?_⟩
      have hlg : ∀ c, c ≤ cMax → c * (Nat.log2 B + 1) ≤ cMax * (Nat.log2 B + 1) :=
        fun c hc => Nat.mul_le_mul_right _ hc
      have hlg1 := hlg c₁ (by dsimp only [cMax]; omega)
      have hlg2 := hlg c₂ (by dsimp only [cMax]; omega)
      have hlg3 := hlg (φ.substStrRaw Y F).bformLogCoeff (by dsimp only [cMax]; omega)
      have hlg4 := hlg (ψ.substStrRaw Y F).bformLogCoeff (by dsimp only [cMax]; omega)
      have hlg5 := hlg c2 (by dsimp only [cMax]; omega)
      have hE' := bformEnvBounded_update_strDef hB hS ρ E Y F hρ hE
      have hBB' : B ≤ B ^ eL := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B
      have hlog_B' : Nat.log2 (B ^ eL) + 1 ≤ (eL + 1) * (Nat.log2 B + 1) := by
        have := nat_log2_pow_le B eL; rw [Nat.add_mul, Nat.one_mul]; omega
      have hDφ1 := bDepth_bformTranslate_le (φ.substStrRaw Y F) B D S hB ρ E hρ hE
      have hDψ1 := bDepth_bformTranslate_le (ψ.substStrRaw Y F) B D S hB ρ E hρ hE
      have hD_rhs : ∀ (θ : SigmaB0Form), θ.bformLogCoeff ≤ max φ.bformLogCoeff ψ.bformLogCoeff →
          θ.bformDepthConst ≤ max φ.bformDepthConst ψ.bformDepthConst →
          (bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) θ).bDepth ≤
            D + c2 * (Nat.log2 B + 1) + (dF + max φ.bformDepthConst ψ.bformDepthConst) := by
        intro θ hθc hθd
        have h := bDepth_bformTranslate_le θ (B ^ eL)
          (D + cF * (Nat.log2 B + 1) + dF) (B ^ eF * S) (Nat.le_trans hB hBB') ρ _
          (fun y => Nat.le_trans (hρ y) hBB') hE'
        have hm : θ.bformLogCoeff * (Nat.log2 (B ^ eL) + 1) ≤
            (eL + 1) * max φ.bformLogCoeff ψ.bformLogCoeff * (Nat.log2 B + 1) := by
          calc _ ≤ max φ.bformLogCoeff ψ.bformLogCoeff * ((eL + 1) * (Nat.log2 B + 1)) :=
                Nat.mul_le_mul hθc hlog_B'
            _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm (max _ _)]
        have hsum : c2 * (Nat.log2 B + 1) =
            cF * (Nat.log2 B + 1) + (eL + 1) * max φ.bformLogCoeff ψ.bformLogCoeff * (Nat.log2 B + 1) :=
          Nat.add_mul _ _ _
        omega
      have hDφ2 := hD_rhs φ (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hDψ2 := hD_rhs ψ (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      have hSφ1 : (bformTranslate ρ E (φ.substStrRaw Y F)).bSize ≤ B ^ m * S :=
        Nat.le_trans (bSize_bformTranslate_le _ B D S hB hS ρ E hρ hE)
          (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [m]; omega)))
      have hSψ1 : (bformTranslate ρ E (ψ.substStrRaw Y F)).bSize ≤ B ^ m * S :=
        Nat.le_trans (bSize_bformTranslate_le _ B D S hB hS ρ E hρ hE)
          (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [m]; omega)))
      have hS_rhs : ∀ (θ : SigmaB0Form), θ.bformSizeExp ≤ max φ.bformSizeExp ψ.bformSizeExp →
          (bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) θ).bSize ≤ B ^ m * S := by
        intro θ hθ
        have h := bSize_bformTranslate_le θ (B ^ eL)
          (D + cF * (Nat.log2 B + 1) + dF) (B ^ eF * S) (Nat.le_trans hB hBB')
          (Nat.mul_pos (Nat.pow_pos (by omega)) hS) ρ _ (fun y => Nat.le_trans (hρ y) hBB') hE'
        rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add] at h
        have hle : eL * θ.bformSizeExp + eF ≤ m :=
          Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left eL hθ) eF)
            (by dsimp only [m]; omega)
        exact Nat.le_trans h (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hle))
      have hSφ2 := hS_rhs φ (Nat.le_max_left _ _)
      have hSψ2 := hS_rhs ψ (Nat.le_max_right _ _)
      have hp1 := h₁ B D S d hB hS ρ E hρ hE hbv.1 (by dsimp only [dMax] at hd; omega)
      have hp2 := h₂ B D S d hB hS ρ E hρ hE hbv.2 (by dsimp only [dMax] at hd; omega)
      have hbd : B ^ e₁ * S + B ^ e₂ * S + (cDAGRule + 20) *
          ((bformTranslate ρ E (φ.substStrRaw Y F)).bSize +
            (bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) φ).bSize +
            (bformTranslate ρ E (ψ.substStrRaw Y F)).bSize +
            (bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) ψ).bSize) + 20 ≤
          B ^ eOut * S := by
        have hM1 : B ^ e₁ * S ≤ B ^ m * S :=
          Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [m]; omega))
        have hM2 : B ^ e₂ * S ≤ B ^ m * S :=
          Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [m]; omega))
        have hpos : 1 ≤ B ^ m * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
        have hfin : 60000 * (cDAGRule + 2000) * (B ^ m * S) ≤ B ^ eOut * S := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right S (cDAGRule_pow_mul_le hB (by dsimp only [eOut]; omega))
        exact cDAGRule_lin_le hpos hM1 hM2 (by omega) (by decide) (by decide) hfin
      dsimp only [SigmaB0Form.substStrRaw, bformTranslate]
      first
        | exact (dag_cong_and hp1 hp2 (by dsimp only [dMax] at hd; omega)).mono (Nat.le_refl d) hbd
        | exact (dag_cong_or hp1 hp2 (by dsimp only [dMax] at hd; omega)).mono (Nat.le_refl d) hbd
  | bAll x b φ ih | bEx x b φ ih =>
      obtain ⟨c₁, d₁, e₁, h₁⟩ := ih
      let eb := (b.substStrLen Y F.lenTerm).polyExp
      let cSub := max c₁ (max (φ.substStrRaw Y F).bformLogCoeff (cF + (eL + 1) * φ.bformLogCoeff))
      let dSub := max d₁ (max (φ.substStrRaw Y F).bformDepthConst (dF + φ.bformDepthConst))
      let eSub := max e₁ (max (φ.substStrRaw Y F).bformSizeExp (eL * φ.bformSizeExp + eF))
      let eOut := eb * (eSub + 2) + cDAGRulePow + 4
      refine ⟨eb + (eb + 1) * cSub, dSub + 70, eOut, fun B D S d hB hS ρ E hρ hE hbv hd => ?_⟩
      have hL : (fun U => (updateEnv E Y (bformStrOfDef ρ E F) U).length) =
          updateEnv (fun U => (E U).length) Y (F.lenTerm.evalLen ρ (fun U => (E U).length)) := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      have hb_eq : (b.substStrLen Y F.lenTerm).evalLen ρ (fun U => (E U).length) =
          b.evalLen ρ (fun U => (updateEnv E Y (bformStrOfDef ρ E F) U).length) := by
        rw [hL, NumTerm.evalLen_substStrLen]
      let m := (b.substStrLen Y F.lenTerm).evalLen ρ (fun U => (E U).length)
      let B' := B ^ eb
      have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt (b.substStrLen Y F.lenTerm).polyExp_pos) B
      have hB'2 : 2 ≤ B' := Nat.le_trans hB hBB'
      have hm : m ≤ B' := NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 _
      have hlog_m : Nat.log2 m ≤ eb * (Nat.log2 B + 1) :=
        Nat.le_trans (nat_log2_mono hm) (nat_log2_pow_le B eb)
      have hlog_B' : Nat.log2 B' + 1 ≤ (eb + 1) * (Nat.log2 B + 1) := by
        have := nat_log2_pow_le B eb; dsimp only [B']; rw [Nat.add_mul, Nat.one_mul]; omega
      have hE1' := hE.mono hBB' (Nat.le_refl D) (Nat.le_refl S)
      have hE2' := bformEnvBounded_update_strDef hB'2 hS ρ E Y F (fun y => Nat.le_trans (hρ y) hBB') hE1'
      let l₁ := (List.range m).map fun k => bformTranslate (updateEnv ρ x k) E (φ.substStrRaw Y F)
      let l₂ := (List.range m).map fun k =>
        bformTranslate (updateEnv ρ x k) (updateEnv E Y (bformStrOfDef ρ E F)) φ
      have hlen1 : l₁.length = m := by simp [l₁]
      have hlen2 : l₂.length = m := by simp [l₂]
      have hlen12 : l₁.length = l₂.length := by rw [hlen1, hlen2]
      have hD_l1 : bMaxDepth l₁ ≤ D + cSub * (Nat.log2 B' + 1) + dSub := by
        rw [bMaxDepth_le_iff]; intro g hg
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
        have hklt : k < m := List.mem_range.mp hk
        have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        have h := bDepth_bformTranslate_le (φ.substStrRaw Y F) B' D S hB'2 _ E hρ' hE1'
        have hc := Nat.mul_le_mul_right (Nat.log2 B' + 1)
          (show (φ.substStrRaw Y F).bformLogCoeff ≤ cSub by dsimp only [cSub]; omega)
        dsimp only [dSub]; omega
      have hD_l2 : bMaxDepth l₂ ≤ D + cSub * (Nat.log2 B' + 1) + dSub := by
        have hB'B2 : B' ≤ B' ^ eL := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B'
        have hlog_B'2 : Nat.log2 (B' ^ eL) + 1 ≤ (eL + 1) * (Nat.log2 B' + 1) := by
          have := nat_log2_pow_le B' eL; rw [Nat.add_mul, Nat.one_mul]; omega
        rw [bMaxDepth_le_iff]; intro g hg
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
        have hklt : k < m := List.mem_range.mp hk
        have hρ' : ∀ y, updateEnv ρ x k y ≤ B' ^ eL := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; exact Nat.le_trans (by omega) hB'B2
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (Nat.le_trans (hρ y) hBB') hB'B2
        have h := bDepth_bformTranslate_le φ (B' ^ eL)
          (D + cF * (Nat.log2 B' + 1) + dF) (B' ^ eF * S) (Nat.le_trans hB'2 hB'B2) _ _ hρ' hE2'
        have hm1 : φ.bformLogCoeff * (Nat.log2 (B' ^ eL) + 1) ≤
            (eL + 1) * φ.bformLogCoeff * (Nat.log2 B' + 1) := by
          calc _ ≤ φ.bformLogCoeff * ((eL + 1) * (Nat.log2 B' + 1)) := Nat.mul_le_mul_left _ hlog_B'2
            _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm φ.bformLogCoeff]
        have hc := Nat.mul_le_mul_right (Nat.log2 B' + 1)
          (show cF + (eL + 1) * φ.bformLogCoeff ≤ cSub by dsimp only [cSub]; omega)
        rw [Nat.add_mul] at hc
        dsimp only [dSub]; omega
      have hS_l1 : bSumSize l₁ ≤ B' * (B' ^ eSub * S) := by
        have h := bSumSize_le_length_mul (B' ^ eSub * S) l₁ (fun g hg => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
          have hklt : k < m := List.mem_range.mp hk
          have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
            by_cases hy : y = x
            · subst hy; rw [updateEnv_same]; omega
            · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
          exact Nat.le_trans (bSize_bformTranslate_le _ B' D S hB'2 hS _ E hρ' hE1')
            (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eSub]; omega))))
        rw [hlen1] at h; exact Nat.le_trans h (Nat.mul_le_mul_right _ hm)
      have hS_l2 : bSumSize l₂ ≤ B' * (B' ^ eSub * S) := by
        have hB'B2 : B' ≤ B' ^ eL := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B'
        have h := bSumSize_le_length_mul (B' ^ eSub * S) l₂ (fun g hg => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
          have hklt : k < m := List.mem_range.mp hk
          have hρ' : ∀ y, updateEnv ρ x k y ≤ B' ^ eL := fun y => by
            by_cases hy : y = x
            · subst hy; rw [updateEnv_same]; exact Nat.le_trans (by omega) hB'B2
            · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (Nat.le_trans (hρ y) hBB') hB'B2
          have h2 := bSize_bformTranslate_le φ (B' ^ eL)
            (D + cF * (Nat.log2 B' + 1) + dF) (B' ^ eF * S) (Nat.le_trans hB'2 hB'B2)
            (Nat.mul_pos (Nat.pow_pos (by omega)) hS) _ _ hρ' hE2'
          rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add] at h2
          exact Nat.le_trans h2
            (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eSub]; omega))))
        rw [hlen2] at h; exact Nat.le_trans h (Nat.mul_le_mul_right _ hm)
      have hcSub_le : cSub * (Nat.log2 B' + 1) ≤ (eb + 1) * cSub * (Nat.log2 B + 1) := by
        calc _ ≤ cSub * ((eb + 1) * (Nat.log2 B + 1)) := Nat.mul_le_mul_left _ hlog_B'
          _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm cSub]
      have hc1_le : c₁ * (Nat.log2 B' + 1) ≤ cSub * (Nat.log2 B' + 1) :=
        Nat.mul_le_mul_right _ (by dsimp only [cSub]; omega)
      have hmul_hd : (eb + (eb + 1) * cSub) * (Nat.log2 B + 1) =
          eb * (Nat.log2 B + 1) + (eb + 1) * cSub * (Nat.log2 B + 1) := Nat.add_mul _ _ _
      have hpt : ∀ (defB : BForm) (k : Nat), k < l₁.length →
          DAGDerives d (B' ^ eSub * S) ((l₁.getD k defB).iff (l₂.getD k defB)) := by
        intro defB k hk
        have hklt : k < m := by rw [hlen1] at hk; exact hk
        have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        have hg1 : l₁.getD k defB = bformTranslate (updateEnv ρ x k) E (φ.substStrRaw Y F) := by
          dsimp only [l₁]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hklt,
            Option.map_some, Option.getD_some]
        have hg2 : l₂.getD k defB =
            bformTranslate (updateEnv ρ x k) (updateEnv E Y (bformStrOfDef ρ E F)) φ := by
          dsimp only [l₂]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hklt,
            Option.map_some, Option.getD_some]
        rw [hg1, hg2]
        have hr := h₁ B' D S d hB'2 hS (updateEnv ρ x k) E hρ' hE1' hbv.2
          (by dsimp only [dSub] at hd; omega)
        rw [bformStrOfDef_update_above F ρ E x k (by have := hbv.1; omega)] at hr
        exact hr.mono (Nat.le_refl d)
          (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eSub]; omega)))
      have hsz_bd : l₁.length * (B' ^ eSub * S) +
          (2 * l₁.length + 1) * (4 * (cDAGRule + 20) + 100) +
          4 * (cDAGRule + 20) * l₁.length * (bSumSize l₁ + bSumSize l₂) ≤ B ^ eOut * S := by
        rw [hlen1]
        have hfin : 60000 * (cDAGRule + 2000) * (B' ^ (eSub + 2) * S) ≤ B ^ eOut * S := by
          have h2 : B' ^ (eSub + 2) = B ^ (eb * (eSub + 2)) := by dsimp only [B']; rw [← Nat.pow_mul]
          rw [h2, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right S (cDAGRule_pow_mul_le hB (by dsimp only [eOut]; omega))
        exact bform_substStr_quant_sz hB'2 hS hm (by omega) hfin
      dsimp only [SigmaB0Form.substStrRaw, bformTranslate]; rw [← hb_eq]
      first
        | exact (dag_cong_bBigAnd hlen12 (hpt .top) (by rw [hlen1]; omega)).mono (Nat.le_refl d) hsz_bd
        | exact (dag_cong_balOr hlen12 (hpt .bot) (by rw [hlen1]; omega)).mono (Nat.le_refl d) hsz_bd

/-- Capture-free string comprehension substitution in `DAGFrege`: in `O(log B)` depth and
polynomial size, `bformTranslate ρ E (φ.substStr Y F)` is provably equivalent to
`bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) φ`. -/
theorem bform_substStr_iff (Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form) :
    ∃ (cD dC eC : Nat), ∀ (B D S d : Nat),
      2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ x, ρ x ≤ B) →
        BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eC * S)
          ((bformTranslate ρ E (φ.substStr Y F)).iff
            (bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) φ)) := by
  let next := max φ.maxVar F.maxVar + 1
  let φ' := (φ.freshen id next).1
  obtain ⟨cD, dC, eC, hC⟩ := bform_substStrRaw_iff Y F φ'
  refine ⟨cD, dC, eC, fun B D S d hB hS ρ E hρ hE hd => ?_⟩
  have hbv : φ'.boundVarsGe (F.maxVar + 1) :=
    boundVarsGe_mono (by omega : F.maxVar + 1 ≤ next) _ (φ.freshen_boundVarsGe id next)
  have h1 := hC B D S d hB hS ρ E hρ hE hbv hd
  have hf : bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) φ' =
      bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) φ :=
    bformTranslate_freshen _ φ id next ρ ρ (fun _ _ => rfl) (fun y hy => by dsimp only [id, next]; omega)
  rwa [hf] at h1

end PNP.VNC1ToFregeTranslation
