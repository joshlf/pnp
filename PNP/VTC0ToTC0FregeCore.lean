/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SecondOrderBoundedArithCalculi
import PNP.TC0FregeCore
import PNP.TC0FregeSimulations

/-!
# Cook–Nguyen `VTC⁰` to `TC⁰`-Frege (`PKT`) Core: Translation, Congruence & `NUMONES`

This module builds the foundational propositional infrastructure for the Cook–Nguyen (2010, Ch. IX
§3) translation of `VTC⁰` (`V⁰ + NUMONES`) into constant-depth, polynomial-size threshold-gate
Frege (`PKT` / `TC⁰`-Frege), strictly without `Classical.choice` (`[propext, Quot.sound]`):

1. **Multi-String `PKT` Environments & Propositional Translation (`Section 1`):**
   - Represents second-order string environments as lists of `PKTFormula N` bits
     (`E : Nat → List (PKTFormula N)`), generalizing the single-string Paris–Wilkie translation
     to arbitrary multi-string `Σ^B_0` contexts (`pktTranslate`, `pktSequent`, `singlePKTEnv`).
   - Proves exact semantic agreement (`eval_pktTranslate_eq_satSigmaB0`), alternation-depth bounds
     (`depth_pktTranslate_le`), polynomial size bounds (`size_pktTranslate_le`), and syntactic
     substitution/renaming laws (`pktTranslate_substNum`, `pktTranslate_renameStr`).
2. **Propositional Combinators, `ite`-Witnesses, and `PKT` Congruence (`Section 2`):**
   - Derives constant-depth, polynomial-size `PKT` rules for implication, biconditional, and
     conditional selection (`pktIte`, `pktIteList`), plus full structural congruence across
     propositional environments (`pkt_env_congr`) and `Σ^B_0`-definable string substitution
     (`pkt_substStr_imp`).
3. **Constant-Depth `PKT` Witness & Derivation of `NUMONES` (`Section 3`):**
   - Proves exact-count partitions (`pkt_ex_partition`) and single-bit exact-count transitions
     (`pkt_ex_cons_false`, `pkt_ex_cons_true`) in `PKT`.
   - Defines the constant-depth polynomial-size `PKT` bit-vector witness `numOnesWitPKT` encoding
     bit `(i * w + b)` via `⋁_{c ≤ i, testBit c b = true} Ex_c(X(i-1), …, X(0))`, and proves
     `pkt_derives_numOnesForm`.
-/

namespace PNP.VTC0ToTC0FregeTranslation

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.TC0Frege

private theorem p2_pos {B : Nat} (hB : 2 ≤ B) : 0 < B :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hB
private theorem p2_one_le {B : Nat} (hB : 2 ≤ B) : 1 ≤ B := p2_pos hB
private theorem p2_pow_pos {B k : Nat} (hB : 2 ≤ B) : 0 < B ^ k := Nat.pow_pos (p2_pos hB)
private theorem p2_pow_le {B a b : Nat} (hB : 2 ≤ B) (h : a ≤ b) : B ^ a ≤ B ^ b :=
  Nat.pow_le_pow_right (p2_pos hB) h
private theorem p2_mul_pow_le {B S a b : Nat} (hB : 2 ≤ B) (h : a ≤ b) : B ^ a * S ≤ B ^ b * S :=
  Nat.mul_le_mul_right S (p2_pow_le hB h)
private theorem p2_le_mul_pow {B S k : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S) : 1 ≤ B ^ k * S :=
  Nat.mul_pos (p2_pow_pos hB) hS
private theorem p2_pow2_ge4 {B : Nat} (hB : 2 ≤ B) : 4 ≤ B ^ 2 := by
  rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
private theorem p2_two_le_mul_pow {B s : Nat} (hB : 2 ≤ B) (hs : 1 ≤ s) : 2 ≤ B ^ 2 * s :=
  Nat.le_trans (Nat.le_add_right 2 2) (Nat.le_trans (p2_pow2_ge4 hB) (Nat.le_mul_of_pos_right _ hs))
private theorem getD_mem_of_lt {α : Type*} {xs : List α} {k : Nat} {d : α} (hk : k < xs.length) :
    xs.getD k d ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk
private theorem getD_eq_none_of_ge {α : Type*} {xs : List α} {k : Nat} {d : α} (hk : xs.length ≤ k) :
    xs.getD k d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk, Option.getD_none]
private theorem fun_len_update {N : Nat} (E : Nat → List (PKTFormula N)) (Y : Nat)
    (w : List (PKTFormula N)) :
    (fun U => (updateEnv E Y w U).length) = updateEnv (fun U => (E U).length) Y w.length := by
  funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]

/-! ## Section 1: Multi-String `PKT` Environments & Propositional Translation -/

/-- Canonical single-input `PKT` string environment of length `n`: string variable `0` maps to
`[var 0, …, var (n - 1)]`, and every other string variable maps to `[]`. -/
def singlePKTEnv (n : Nat) : Nat → List (PKTFormula n) :=
  fun X => if X = 0 then (List.finRange n).map PKTFormula.var else []

/-- Length of `singlePKTEnv n X` equals `singleLen n X`. -/
@[simp] theorem singlePKTEnv_length (n X : Nat) :
    (singlePKTEnv n X).length = singleLen n X := by
  dsimp only [singlePKTEnv, singleLen]
  split_ifs <;> simp

/-- Bit lookup in `singlePKTEnv n 0` at `k < n` yields `.var ⟨k, hk⟩`. -/
theorem singlePKTEnv_getD_zero (n k : Nat) (hk : k < n) :
    (singlePKTEnv n 0).getD k (.const false) = .var ⟨k, hk⟩ := by
  dsimp only [singlePKTEnv]
  simp only [↓reduceIte, List.getD_eq_getElem?_getD]
  have hlt : k < ((List.finRange n).map PKTFormula.var).length := by simp [hk]
  rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map, List.getElem_finRange]
  rfl

/-- Evaluate a `PKT` string environment `E` under Boolean assignment `a : Assignment N` to obtain a
two-sorted word assignment `Nat → Word`. -/
def pktEnvToWord {N : Nat} (E : Nat → List (PKTFormula N)) (a : Assignment N) : Nat → Word :=
  fun X => (E X).map (PKTFormula.eval a)

/-- Length of `pktEnvToWord E a X` equals `(E X).length`. -/
@[simp] theorem pktEnvToWord_length {N : Nat} (E : Nat → List (PKTFormula N))
    (a : Assignment N) (X : Nat) :
    (pktEnvToWord E a X).length = (E X).length := by
  simp [pktEnvToWord]

/-- Bit lookup in `pktEnvToWord E a X` agrees with evaluating `(E X).getD k (.const false)`. -/
theorem pktEnvToWord_lookup {N : Nat} (E : Nat → List (PKTFormula N))
    (a : Assignment N) (X k : Nat) :
    OracleCircuit.lookup (pktEnvToWord E a X) k = ((E X).getD k (.const false)).eval a := by
  dsimp only [OracleCircuit.lookup, pktEnvToWord]
  rw [List.getElem?_map, List.getD_eq_getElem?_getD]
  cases h : GetElem?.getElem? (E X) k with
  | none => rfl
  | some f => rfl

/-- `pktEnvToWord (singlePKTEnv n) a` agrees with `singleStr ((List.finRange n).map a)`. -/
theorem pktEnvToWord_singlePKTEnv {n : Nat} (a : Assignment n) :
    pktEnvToWord (singlePKTEnv n) a = singleStr ((List.finRange n).map a) := by
  funext X
  dsimp only [pktEnvToWord, singlePKTEnv, singleStr]
  split_ifs with hX
  · rw [List.map_map]; rfl
  · rfl

/-- Boundedness invariant for a `PKT` string environment `E`: every string has length `≤ B` and
every bit formula has depth `≤ D` and symbol size `≤ S`. -/
def PKTEnvBounded {N : Nat} (B D S : Nat) (E : Nat → List (PKTFormula N)) : Prop :=
  (∀ X, (E X).length ≤ B) ∧ (∀ X, ∀ f ∈ E X, f.depth ≤ D ∧ f.size ≤ S)

/-- Monotonicity of `PKTEnvBounded` in `(B, D, S)`. -/
theorem PKTEnvBounded.mono {N B B' D D' S S' : Nat} {E : Nat → List (PKTFormula N)}
    (h : PKTEnvBounded B D S E) (hB : B ≤ B') (hD : D ≤ D') (hS : S ≤ S') :
    PKTEnvBounded B' D' S' E :=
  ⟨fun X => Nat.le_trans (h.1 X) hB,
   fun X f hf => ⟨Nat.le_trans (h.2 X f hf).1 hD, Nat.le_trans (h.2 X f hf).2 hS⟩⟩

/-- `singlePKTEnv n` satisfies `PKTEnvBounded (n + 2) 0 1`. -/
theorem pktEnvBounded_singlePKTEnv (n : Nat) :
    PKTEnvBounded (n + 2) 0 1 (singlePKTEnv n) := by
  refine ⟨fun X => ?_, fun X f hf => ?_⟩
  · rw [singlePKTEnv_length]; dsimp only [singleLen]; split_ifs <;> omega
  · dsimp only [singlePKTEnv] at hf
    split_ifs at hf with hX
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
      exact ⟨Nat.le_refl 0, Nat.le_refl 1⟩
    · cases hf

/-- Updating a bounded `PKT` environment at string variable `Y` preserves boundedness. -/
theorem pktEnvBounded_update {N B D S : Nat} {E : Nat → List (PKTFormula N)}
    (hE : PKTEnvBounded B D S E) (Y : Nat) (w : List (PKTFormula N))
    (hwLen : w.length ≤ B) (hwBits : ∀ f ∈ w, f.depth ≤ D ∧ f.size ≤ S) :
    PKTEnvBounded B D S (updateEnv E Y w) := by
  refine ⟨fun X => ?_, fun X f hf => ?_⟩
  · by_cases hXY : X = Y
    · subst hXY; rw [updateEnv_same]; exact hwLen
    · rw [updateEnv_ne _ _ hXY]; exact hE.1 X
  · by_cases hXY : X = Y
    · subst hXY; rw [updateEnv_same] at hf; exact hwBits f hf
    · rw [updateEnv_ne _ _ hXY] at hf; exact hE.2 X f hf

/-- Length-context compatibility predicate: `(E X).length = t.evalLen ρ (fun U => (E U).length)`
for every `(X, t) ∈ L`. -/
def PKTEnvMatchesLen {N : Nat} (ρ : Nat → Nat) (E : Nat → List (PKTFormula N))
    (L : List (Nat × NumTerm)) : Prop :=
  ∀ p ∈ L, (E p.1).length = p.2.evalLen ρ (fun U => (E U).length)

/-- Multi-string Paris–Wilkie–Cook–Nguyen propositional translation `⟦φ⟧_{ρ, E} : PKTFormula N`
mapping a `Σ^B_0` formula under number assignment `ρ` and `PKT` string environment `E` to a
constant-depth `PKTFormula N`. -/
def pktTranslate {N : Nat} (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) :
    SigmaB0Form → PKTFormula N
  | .eq t₁ t₂ =>
      .const (decide (t₁.evalLen ρ (fun U => (E U).length) =
        t₂.evalLen ρ (fun U => (E U).length)))
  | .le t₁ t₂ =>
      .const (decide (t₁.evalLen ρ (fun U => (E U).length) ≤
        t₂.evalLen ρ (fun U => (E U).length)))
  | .lt t₁ t₂ =>
      .const (decide (t₁.evalLen ρ (fun U => (E U).length) <
        t₂.evalLen ρ (fun U => (E U).length)))
  | .mem t X =>
      (E X).getD (t.evalLen ρ (fun U => (E U).length)) (.const false)
  | .const b => .const b
  | .neg φ => .neg (pktTranslate ρ E φ)
  | .and φ ψ => .andList [pktTranslate ρ E φ, pktTranslate ρ E ψ]
  | .or φ ψ => .orList [pktTranslate ρ E φ, pktTranslate ρ E ψ]
  | .bAll x b φ =>
      let m := b.evalLen ρ (fun U => (E U).length)
      .andList ((List.range m).map fun k => pktTranslate (updateEnv ρ x k) E φ)
  | .bEx x b φ =>
      let m := b.evalLen ρ (fun U => (E U).length)
      .orList ((List.range m).map fun k => pktTranslate (updateEnv ρ x k) E φ)

/-- Multi-string `PKT` translation of a two-sided `Σ^B_0` sequent `Γ ⇒ Δ`. -/
def pktSequent {N : Nat} (ρ : Nat → Nat) (E : Nat → List (PKTFormula N))
    (Γ Δ : List SigmaB0Form) : PKTSequent N :=
  ⟨Γ.map (pktTranslate ρ E), Δ.map (pktTranslate ρ E)⟩

/-- Exact semantic agreement between `pktTranslate` and `satSigmaB0`. -/
theorem eval_pktTranslate_eq_satSigmaB0 {N : Nat} (a : Assignment N)
    (E : Nat → List (PKTFormula N)) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat),
      (pktTranslate ρ E φ).eval a = satSigmaB0 ρ (pktEnvToWord E a) φ
  | .eq t₁ t₂, ρ => by
      simp only [pktTranslate, PKTFormula.eval, satSigmaB0, NumTerm.eval, pktEnvToWord_length]
  | .le t₁ t₂, ρ => by
      simp only [pktTranslate, PKTFormula.eval, satSigmaB0, NumTerm.eval, pktEnvToWord_length]
  | .lt t₁ t₂, ρ => by
      simp only [pktTranslate, PKTFormula.eval, satSigmaB0, NumTerm.eval, pktEnvToWord_length]
  | .mem t X, ρ => by
      simp only [pktTranslate, satSigmaB0, NumTerm.eval, pktEnvToWord_length, pktEnvToWord_lookup]
  | .const _, _ => rfl
  | .neg φ, ρ => by
      dsimp only [pktTranslate, PKTFormula.eval, satSigmaB0]
      rw [eval_pktTranslate_eq_satSigmaB0 a E φ ρ]
  | .and φ ψ, ρ => by
      dsimp only [pktTranslate, PKTFormula.eval, PKTFormula.eval.evalAnd, satSigmaB0]
      rw [eval_pktTranslate_eq_satSigmaB0 a E φ ρ, eval_pktTranslate_eq_satSigmaB0 a E ψ ρ,
        Bool.and_true]
  | .or φ ψ, ρ => by
      dsimp only [pktTranslate, PKTFormula.eval, PKTFormula.eval.evalOr, satSigmaB0]
      rw [eval_pktTranslate_eq_satSigmaB0 a E φ ρ, eval_pktTranslate_eq_satSigmaB0 a E ψ ρ,
        Bool.or_false]
  | .bAll x b φ, ρ => by
      simp only [pktTranslate, PKTFormula.eval, PKTFormula.evalAnd_eq_all, List.all_map,
        satSigmaB0, NumTerm.eval, pktEnvToWord_length]
      congr 1; funext k
      exact eval_pktTranslate_eq_satSigmaB0 a E φ (updateEnv ρ x k)
  | .bEx x b φ, ρ => by
      simp only [pktTranslate, PKTFormula.eval, PKTFormula.evalOr_eq_any, List.any_map,
        satSigmaB0, NumTerm.eval, pktEnvToWord_length]
      congr 1; funext k
      exact eval_pktTranslate_eq_satSigmaB0 a E φ (updateEnv ρ x k)

private theorem evalLen_congr_maxVar (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ x ≤ t.maxVar, ρ₁ x = ρ₂ x) → t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var x, h => h x (Nat.le_refl x)
  | .add t₁ t₂, h | .mul t₁ t₂, h => by
      dsimp only [NumTerm.evalLen, NumTerm.maxVar] at h ⊢
      rw [evalLen_congr_maxVar ρ₁ ρ₂ L t₁ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _))),
        evalLen_congr_maxVar ρ₁ ρ₂ L t₂ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _)))]

/-- `pktTranslate` depends only on `ρ` at variables `≤ φ.maxVar`. -/
theorem pktTranslate_congr_env {N : Nat} (E : Nat → List (PKTFormula N)) :
    ∀ (φ : SigmaB0Form) (ρ₁ ρ₂ : Nat → Nat),
      (∀ x ≤ φ.maxVar, ρ₁ x = ρ₂ x) → pktTranslate ρ₁ E φ = pktTranslate ρ₂ E φ
  | .eq t₁ t₂, ρ₁, ρ₂, h | .le t₁ t₂, ρ₁, ρ₂, h | .lt t₁ t₂, ρ₁, ρ₂, h => by
      dsimp only [SigmaB0Form.maxVar] at h
      have h1 := evalLen_congr_maxVar ρ₁ ρ₂ (fun U => (E U).length) t₁
        (fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _)))
      have h2 := evalLen_congr_maxVar ρ₁ ρ₂ (fun U => (E U).length) t₂
        (fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _)))
      simp only [pktTranslate, h1, h2]
  | .mem t X, ρ₁, ρ₂, h => by
      simp only [pktTranslate, evalLen_congr_maxVar ρ₁ ρ₂ _ t h]
  | .const _, _, _, _ => rfl
  | .neg φ, ρ₁, ρ₂, h =>
      congrArg PKTFormula.neg (pktTranslate_congr_env E φ ρ₁ ρ₂ h)
  | .and φ ψ, ρ₁, ρ₂, h => by
      dsimp only [pktTranslate]
      rw [pktTranslate_congr_env E φ ρ₁ ρ₂ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _))),
        pktTranslate_congr_env E ψ ρ₁ ρ₂ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _)))]
  | .or φ ψ, ρ₁, ρ₂, h => by
      dsimp only [pktTranslate]
      rw [pktTranslate_congr_env E φ ρ₁ ρ₂ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _))),
        pktTranslate_congr_env E ψ ρ₁ ρ₂ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _)))]
  | .bAll x b φ, ρ₁, ρ₂, h => by
      dsimp only [pktTranslate]
      have hb : b.evalLen ρ₁ (fun U => (E U).length) = b.evalLen ρ₂ (fun U => (E U).length) :=
        evalLen_congr_maxVar ρ₁ ρ₂ _ b (fun y hy =>
          h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
      rw [hb]; congr 1; apply List.map_congr_left; intro k _
      exact pktTranslate_congr_env E φ (updateEnv ρ₁ x k) (updateEnv ρ₂ x k) fun y hy => by
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [updateEnv_ne _ _ hyx]
          exact h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .bEx x b φ, ρ₁, ρ₂, h => by
      dsimp only [pktTranslate]
      have hb : b.evalLen ρ₁ (fun U => (E U).length) = b.evalLen ρ₂ (fun U => (E U).length) :=
        evalLen_congr_maxVar ρ₁ ρ₂ _ b (fun y hy =>
          h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
      rw [hb]; congr 1; apply List.map_congr_left; intro k _
      exact pktTranslate_congr_env E φ (updateEnv ρ₁ x k) (updateEnv ρ₂ x k) fun y hy => by
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [updateEnv_ne _ _ hyx]
          exact h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

/-- Updating `ρ` strictly above `φ.maxVar` leaves `pktTranslate` unchanged. -/
theorem pktTranslate_update_above {N : Nat} (E : Nat → List (PKTFormula N))
    (φ : SigmaB0Form) (ρ : Nat → Nat) (x v : Nat) (h : φ.maxVar < x) :
    pktTranslate (updateEnv ρ x v) E φ = pktTranslate ρ E φ :=
  pktTranslate_congr_env E φ _ _ fun y hy => updateEnv_ne ρ v (by omega)

/-- Updating an unused string variable `Y` leaves `pktTranslate` unchanged. -/
theorem pktTranslate_updateStr_unused {N : Nat} (Y : Nat) (w : List (PKTFormula N))
    (E : Nat → List (PKTFormula N)) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat), φ.hasStrVar Y = false →
      pktTranslate ρ (updateEnv E Y w) φ = pktTranslate ρ E φ
  | .eq t₁ t₂, ρ, h | .le t₁ t₂, ρ, h | .lt t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      have hL : (fun U => (updateEnv E Y w U).length) = updateEnv (fun U => (E U).length) Y w.length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      simp only [pktTranslate, hL, evalLen_updateStr_unused Y w.length ρ _ t₁ h.1,
        evalLen_updateStr_unused Y w.length ρ _ t₂ h.2]
  | .mem t X, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      have hne : X ≠ Y := of_decide_eq_false h.2
      have hL : (fun U => (updateEnv E Y w U).length) = updateEnv (fun U => (E U).length) Y w.length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      dsimp only [pktTranslate]
      rw [updateEnv_ne _ _ hne, hL, evalLen_updateStr_unused Y w.length ρ _ t h.1]
  | .const _, _, _ => rfl
  | .neg φ, ρ, h => congrArg PKTFormula.neg (pktTranslate_updateStr_unused Y w E φ ρ h)
  | .and φ ψ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [pktTranslate]
      rw [pktTranslate_updateStr_unused Y w E φ ρ h.1, pktTranslate_updateStr_unused Y w E ψ ρ h.2]
  | .or φ ψ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [pktTranslate]
      rw [pktTranslate_updateStr_unused Y w E φ ρ h.1, pktTranslate_updateStr_unused Y w E ψ ρ h.2]
  | .bAll x b φ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      have hL : (fun U => (updateEnv E Y w U).length) = updateEnv (fun U => (E U).length) Y w.length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      dsimp only [pktTranslate]
      rw [hL, evalLen_updateStr_unused Y w.length ρ _ b h.1]
      congr 1; apply List.map_congr_left; intro k _
      exact pktTranslate_updateStr_unused Y w E φ (updateEnv ρ x k) h.2
  | .bEx x b φ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      have hL : (fun U => (updateEnv E Y w U).length) = updateEnv (fun U => (E U).length) Y w.length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      dsimp only [pktTranslate]
      rw [hL, evalLen_updateStr_unused Y w.length ρ _ b h.1]
      congr 1; apply List.map_congr_left; intro k _
      exact pktTranslate_updateStr_unused Y w E φ (updateEnv ρ x k) h.2

private theorem freshen_snd_ge :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat),
      next ≤ (φ.freshen ren next).2
  | .eq _ _, _, _ | .le _ _, _, _ | .lt _ _, _, _ | .mem _ _, _, _ | .const _, _, _ => Nat.le_refl _
  | .neg φ, ren, next => freshen_snd_ge φ ren next
  | .and φ ψ, ren, next | .or φ ψ, ren, next =>
      Nat.le_trans (freshen_snd_ge φ ren next) (freshen_snd_ge ψ ren (φ.freshen ren next).2)
  | .bAll x _ φ, ren, next | .bEx x _ φ, ren, next =>
      Nat.le_trans (Nat.le_succ next) (freshen_snd_ge φ (updateEnv ren x next) (next + 1))

/-- Exact syntactic agreement between `pktTranslate` and `SigmaB0Form.freshen`. -/
private theorem pktTranslate_freshen {N : Nat} (E : Nat → List (PKTFormula N)) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat) (ρ ρ' : Nat → Nat),
      (∀ x ≤ φ.maxVar, ρ' (ren x) = ρ x) →
      (∀ x ≤ φ.maxVar, ren x < next) →
      pktTranslate ρ' E (φ.freshen ren next).1 = pktTranslate ρ E φ
  | .eq t₁ t₂, ren, _, ρ, ρ', hρ, _ | .le t₁ t₂, ren, _, ρ, ρ', hρ, _
  | .lt t₁ t₂, ren, _, ρ, ρ', hρ, _ => by
      dsimp only [SigmaB0Form.maxVar] at hρ
      have h1 := NumTerm.evalLen_mapVar ren ρ ρ' (fun U => (E U).length) t₁
        (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_left _ _)))
      have h2 := NumTerm.evalLen_mapVar ren ρ ρ' (fun U => (E U).length) t₂
        (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_right _ _)))
      simp only [SigmaB0Form.freshen, pktTranslate, h1, h2]
  | .mem t X, ren, _, ρ, ρ', hρ, _ => by
      simp only [SigmaB0Form.freshen, pktTranslate, NumTerm.evalLen_mapVar ren ρ ρ' _ t hρ]
  | .const _, _, _, _, _, _, _ => rfl
  | .neg φ, ren, next, ρ, ρ', hρ, hlt =>
      congrArg PKTFormula.neg (pktTranslate_freshen E φ ren next ρ ρ' hρ hlt)
  | .and φ ψ, ren, next, ρ, ρ', hρ, hlt => by
      dsimp only [SigmaB0Form.freshen, pktTranslate]
      have hmono := freshen_snd_ge φ ren next
      rw [pktTranslate_freshen E φ ren next ρ ρ'
          (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_left _ _)))
          (fun x hx => hlt x (Nat.le_trans hx (Nat.le_max_left _ _))),
        pktTranslate_freshen E ψ ren (φ.freshen ren next).2 ρ ρ'
          (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_right _ _)))
          (fun x hx => Nat.lt_of_lt_of_le (hlt x (Nat.le_trans hx (Nat.le_max_right _ _))) hmono)]
  | .or φ ψ, ren, next, ρ, ρ', hρ, hlt => by
      dsimp only [SigmaB0Form.freshen, pktTranslate]
      have hmono := freshen_snd_ge φ ren next
      rw [pktTranslate_freshen E φ ren next ρ ρ'
          (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_left _ _)))
          (fun x hx => hlt x (Nat.le_trans hx (Nat.le_max_left _ _))),
        pktTranslate_freshen E ψ ren (φ.freshen ren next).2 ρ ρ'
          (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_right _ _)))
          (fun x hx => Nat.lt_of_lt_of_le (hlt x (Nat.le_trans hx (Nat.le_max_right _ _))) hmono)]
  | .bAll x b φ, ren, next, ρ, ρ', hρ, hlt => by
      dsimp only [SigmaB0Form.freshen, pktTranslate]
      rw [NumTerm.evalLen_mapVar ren ρ ρ' _ b (fun y hy =>
        hρ y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      congr 1; apply List.map_congr_left; intro k _
      exact pktTranslate_freshen E φ (updateEnv ren x next) (next + 1)
        (updateEnv ρ x k) (updateEnv ρ' next k)
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp
          · have hny : ren y ≠ next := Nat.ne_of_lt
              (hlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
            simp only [updateEnv_ne _ _ hyx, updateEnv_ne _ _ hny]
            exact hρ y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp
          · simp only [updateEnv_ne _ _ hyx]
            exact Nat.lt_succ_of_lt
              (hlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
  | .bEx x b φ, ren, next, ρ, ρ', hρ, hlt => by
      dsimp only [SigmaB0Form.freshen, pktTranslate]
      rw [NumTerm.evalLen_mapVar ren ρ ρ' _ b (fun y hy =>
        hρ y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      congr 1; apply List.map_congr_left; intro k _
      exact pktTranslate_freshen E φ (updateEnv ren x next) (next + 1)
        (updateEnv ρ x k) (updateEnv ρ' next k)
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp
          · have hny : ren y ≠ next := Nat.ne_of_lt
              (hlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
            simp only [updateEnv_ne _ _ hyx, updateEnv_ne _ _ hny]
            exact hρ y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp
          · simp only [updateEnv_ne _ _ hyx]
            exact Nat.lt_succ_of_lt
              (hlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))

private theorem pktTranslate_substNumRaw {N : Nat} (E : Nat → List (PKTFormula N))
    (x : Nat) (s : NumTerm) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat), φ.boundVarsGe (s.maxVar + 1) →
      pktTranslate ρ E (φ.substNumRaw x s) =
        pktTranslate (updateEnv ρ x (s.evalLen ρ (fun U => (E U).length))) E φ
  | .eq t₁ t₂, ρ, _ | .le t₁ t₂, ρ, _ | .lt t₁ t₂, ρ, _ => by
      simp only [SigmaB0Form.substNumRaw, pktTranslate, NumTerm.evalLen_substNum]
  | .mem t X, ρ, _ => by
      simp only [SigmaB0Form.substNumRaw, pktTranslate, NumTerm.evalLen_substNum]
  | .const _, _, _ => rfl
  | .neg φ, ρ, hbv => congrArg PKTFormula.neg (pktTranslate_substNumRaw E x s φ ρ hbv)
  | .and φ ψ, ρ, hbv => by
      dsimp only [SigmaB0Form.substNumRaw, pktTranslate]
      rw [pktTranslate_substNumRaw E x s φ ρ hbv.1, pktTranslate_substNumRaw E x s ψ ρ hbv.2]
  | .or φ ψ, ρ, hbv => by
      dsimp only [SigmaB0Form.substNumRaw, pktTranslate]
      rw [pktTranslate_substNumRaw E x s φ ρ hbv.1, pktTranslate_substNumRaw E x s ψ ρ hbv.2]
  | .bAll y b φ, ρ, hbv => by
      dsimp only [SigmaB0Form.substNumRaw, pktTranslate]
      rw [NumTerm.evalLen_substNum]
      congr 1; apply List.map_congr_left; intro k _
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]
        exact pktTranslate_congr_env E φ _ _ fun z _ => by
          by_cases hzy : z = y <;> simp [updateEnv, hzy]
      · simp only [hyx, ↓reduceIte]
        rw [pktTranslate_substNumRaw E x s φ (updateEnv ρ y k) hbv.2]
        have hs : s.evalLen (updateEnv ρ y k) (fun U => (E U).length) =
            s.evalLen ρ (fun U => (E U).length) :=
          evalLen_update_above s ρ _ y k (by have := hbv.1; omega)
        rw [hs]
        exact pktTranslate_congr_env E φ _ _ fun z _ => by
          by_cases hzx : z = x
          · subst hzx; simp [updateEnv, Ne.symm hyx]
          · by_cases hzy : z = y
            · subst hzy; simp [updateEnv, hyx]
            · simp [updateEnv, hzx, hzy]
  | .bEx y b φ, ρ, hbv => by
      dsimp only [SigmaB0Form.substNumRaw, pktTranslate]
      rw [NumTerm.evalLen_substNum]
      congr 1; apply List.map_congr_left; intro k _
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]
        exact pktTranslate_congr_env E φ _ _ fun z _ => by
          by_cases hzy : z = y <;> simp [updateEnv, hzy]
      · simp only [hyx, ↓reduceIte]
        rw [pktTranslate_substNumRaw E x s φ (updateEnv ρ y k) hbv.2]
        have hs : s.evalLen (updateEnv ρ y k) (fun U => (E U).length) =
            s.evalLen ρ (fun U => (E U).length) :=
          evalLen_update_above s ρ _ y k (by have := hbv.1; omega)
        rw [hs]
        exact pktTranslate_congr_env E φ _ _ fun z _ => by
          by_cases hzx : z = x
          · subst hzx; simp [updateEnv, Ne.symm hyx]
          · by_cases hzy : z = y
            · subst hzy; simp [updateEnv, hyx]
            · simp [updateEnv, hzx, hzy]

/-- Exact syntactic substitution law for `pktTranslate` under capture-free `SigmaB0Form.substNum`. -/
theorem pktTranslate_substNum {N : Nat} (E : Nat → List (PKTFormula N))
    (φ : SigmaB0Form) (x : Nat) (s : NumTerm) (ρ : Nat → Nat) :
    pktTranslate ρ E (φ.substNum x s) =
      pktTranslate (updateEnv ρ x (s.evalLen ρ (fun U => (E U).length))) E φ := by
  dsimp only [SigmaB0Form.substNum]
  let next := max φ.maxVar s.maxVar + 1
  have hbv : (φ.freshen id next).1.boundVarsGe (s.maxVar + 1) :=
    boundVarsGe_mono (by dsimp only [next]; omega) _
      (φ.freshen_boundVarsGe id next)
  rw [pktTranslate_substNumRaw E x s (φ.freshen id next).1 ρ hbv]
  exact pktTranslate_freshen E φ id next _ _ (fun _ _ => rfl) (fun y hy => by dsimp only [id, next]; omega)

private theorem evalLen_numTermRenameStr {N : Nat} (Y Z : Nat) (ρ : Nat → Nat)
    (E : Nat → List (PKTFormula N)) :
    ∀ t : NumTerm,
      (numTermRenameStr Y Z t).evalLen ρ (fun U => (E U).length) =
        t.evalLen ρ (fun U => (updateEnv E Y (E Z) U).length)
  | .zero | .one | .var _ => rfl
  | .add t₁ t₂ => by
      dsimp only [numTermRenameStr, NumTerm.evalLen]
      rw [evalLen_numTermRenameStr Y Z ρ E t₁, evalLen_numTermRenameStr Y Z ρ E t₂]
  | .mul t₁ t₂ => by
      dsimp only [numTermRenameStr, NumTerm.evalLen]
      rw [evalLen_numTermRenameStr Y Z ρ E t₁, evalLen_numTermRenameStr Y Z ρ E t₂]
  | .len X => by
      dsimp only [numTermRenameStr, NumTerm.evalLen]
      by_cases hX : X = Y <;> simp [updateEnv, hX]

/-- Exact syntactic string-renaming law for `pktTranslate` under `sigmaB0RenameStr`. -/
theorem pktTranslate_renameStr {N : Nat} (Y Z : Nat) (E : Nat → List (PKTFormula N)) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat),
      pktTranslate ρ E (sigmaB0RenameStr Y Z φ) = pktTranslate ρ (updateEnv E Y (E Z)) φ
  | .eq t₁ t₂, ρ | .le t₁ t₂, ρ | .lt t₁ t₂, ρ => by
      simp only [sigmaB0RenameStr, pktTranslate, evalLen_numTermRenameStr]
  | .mem t X, ρ => by
      dsimp only [sigmaB0RenameStr, pktTranslate]
      rw [evalLen_numTermRenameStr]
      by_cases hX : X = Y <;> simp [updateEnv, hX]
  | .const _, _ => rfl
  | .neg φ, ρ => congrArg PKTFormula.neg (pktTranslate_renameStr Y Z E φ ρ)
  | .and φ ψ, ρ => by
      dsimp only [sigmaB0RenameStr, pktTranslate]
      rw [pktTranslate_renameStr Y Z E φ ρ, pktTranslate_renameStr Y Z E ψ ρ]
  | .or φ ψ, ρ => by
      dsimp only [sigmaB0RenameStr, pktTranslate]
      rw [pktTranslate_renameStr Y Z E φ ρ, pktTranslate_renameStr Y Z E ψ ρ]
  | .bAll x b φ, ρ => by
      dsimp only [sigmaB0RenameStr, pktTranslate]
      rw [evalLen_numTermRenameStr]; congr 1; apply List.map_congr_left; intro k _
      exact pktTranslate_renameStr Y Z E φ (updateEnv ρ x k)
  | .bEx x b φ, ρ => by
      dsimp only [sigmaB0RenameStr, pktTranslate]
      rw [evalLen_numTermRenameStr]; congr 1; apply List.map_congr_left; intro k _
      exact pktTranslate_renameStr Y Z E φ (updateEnv ρ x k)

/-- Constant alternation-depth bound for `pktTranslate`: `(pktTranslate ρ E φ).depth ≤ D + φ.qdepth`. -/
theorem depth_pktTranslate_le {N B D S : Nat} {E : Nat → List (PKTFormula N)}
    (hE : PKTEnvBounded B D S E) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat),
      (pktTranslate ρ E φ).depth ≤ D + φ.qdepth
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .const _, _ => Nat.zero_le _
  | .mem t X, ρ => by
      dsimp only [pktTranslate, SigmaB0Form.qdepth]
      let k := t.evalLen ρ (fun U => (E U).length)
      by_cases hk : k < (E X).length
      · have := (hE.2 X _ (getD_mem_of_lt (d := .const false) hk)).1; omega
      · rw [getD_eq_none_of_ge (Nat.not_lt.mp hk)]; exact Nat.zero_le _
  | .neg φ, ρ => depth_pktTranslate_le hE φ ρ
  | .and φ ψ, ρ | .or φ ψ, ρ => by
      have h1 := depth_pktTranslate_le hE φ ρ
      have h2 := depth_pktTranslate_le hE ψ ρ
      simp only [pktTranslate, SigmaB0Form.qdepth, PKTFormula.depth, PKTFormula.depth.maxDepth]
      omega
  | .bAll x b φ, ρ | .bEx x b φ, ρ => by
      simp only [pktTranslate, SigmaB0Form.qdepth, PKTFormula.depth]
      have hm : PKTFormula.depth.maxDepth
          ((List.range (b.evalLen ρ (fun U => (E U).length))).map fun k =>
            pktTranslate (updateEnv ρ x k) E φ) ≤ D + φ.qdepth := by
        rw [PKTFormula.maxDepth_le_iff]
        intro g hg
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
        exact depth_pktTranslate_le hE φ (updateEnv ρ x k)
      omega

/-- Polynomial exponent bounding `(pktTranslate ρ E φ).size ≤ B ^ (pktSizeExp φ) * S`. -/
def pktSizeExp : SigmaB0Form → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => 0
  | .neg φ => pktSizeExp φ + 1
  | .and φ ψ | .or φ ψ => max (pktSizeExp φ) (pktSizeExp ψ) + 2
  | .bAll _ b φ | .bEx _ b φ => b.polyExp * (pktSizeExp φ + 1) + 2

/-- Polynomial symbol-size bound for `pktTranslate`:
`(pktTranslate ρ E φ).size ≤ B ^ (pktSizeExp φ) * S`. -/
theorem size_pktTranslate_le {N : Nat} :
    ∀ (φ : SigmaB0Form) (B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E →
        (pktTranslate ρ E φ).size ≤ B ^ (pktSizeExp φ) * S
  | .eq _ _, B, _, S, _, hS, _, _, _, _ | .le _ _, B, _, S, _, hS, _, _, _, _
  | .lt _ _, B, _, S, _, hS, _, _, _, _ | .const _, B, _, S, _, hS, _, _, _, _ => by
      simp only [pktTranslate, PKTFormula.size, pktSizeExp, Nat.pow_zero, Nat.one_mul]; exact hS
  | .mem t X, B, _, S, _, hS, ρ, E, _, hE => by
      simp only [pktTranslate, pktSizeExp, Nat.pow_zero, Nat.one_mul]
      let k := t.evalLen ρ (fun U => (E U).length)
      by_cases hk : k < (E X).length
      · exact (hE.2 X _ (getD_mem_of_lt hk)).2
      · rw [getD_eq_none_of_ge (Nat.not_lt.mp hk)]; exact hS
  | .neg φ, B, D, S, hB, hS, ρ, E, hρ, hE => by
      have ih := size_pktTranslate_le φ B D S hB hS ρ E hρ hE
      have hpos : 1 ≤ B ^ pktSizeExp φ * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      simp only [pktTranslate, PKTFormula.size, pktSizeExp]
      calc 1 + (pktTranslate ρ E φ).size ≤ 2 * (B ^ pktSizeExp φ * S) := by omega
        _ ≤ B * (B ^ pktSizeExp φ * S) := Nat.mul_le_mul_right _ hB
        _ = B ^ (pktSizeExp φ + 1) * S := by rw [Nat.pow_succ, Nat.mul_comm _ B, Nat.mul_assoc]
  | .and φ ψ, B, D, S, hB, hS, ρ, E, hρ, hE | .or φ ψ, B, D, S, hB, hS, ρ, E, hρ, hE => by
      have h1 := size_pktTranslate_le φ B D S hB hS ρ E hρ hE
      have h2 := size_pktTranslate_le ψ B D S hB hS ρ E hρ hE
      let m := max (pktSizeExp φ) (pktSizeExp ψ)
      have h1' : (pktTranslate ρ E φ).size ≤ B ^ m * S := Nat.le_trans h1
        (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)))
      have h2' : (pktTranslate ρ E ψ).size ≤ B ^ m * S := Nat.le_trans h2
        (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)))
      have hpos : 1 ≤ B ^ m * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
      simp only [pktTranslate, PKTFormula.size, PKTFormula.size.sumSize, pktSizeExp]
      calc 1 + ((pktTranslate ρ E φ).size + ((pktTranslate ρ E ψ).size + 0))
            ≤ 4 * (B ^ m * S) := by omega
        _ ≤ B ^ 2 * (B ^ m * S) := Nat.mul_le_mul_right _ h4
        _ = B ^ (m + 2) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 2) (B ^ m), ← Nat.pow_add]
  | .bAll x b φ, B, D, S, hB, hS, ρ, E, hρ, hE | .bEx x b φ, B, D, S, hB, hS, ρ, E, hρ, hE => by
      let m := b.evalLen ρ (fun U => (E U).length)
      let B' := B ^ b.polyExp
      have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
      have hB'2 : 2 ≤ B' := Nat.le_trans hB hBB'
      have hm : m ≤ B' := NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 b
      have hE' : PKTEnvBounded B' D S E := hE.mono hBB' (Nat.le_refl D) (Nat.le_refl S)
      have hsum := PKTFormula.sumSize_le_length_mul (B' ^ pktSizeExp φ * S)
        ((List.range m).map fun k => pktTranslate (updateEnv ρ x k) E φ) (fun g hg => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
          have hklt : k < m := List.mem_range.mp hk
          exact size_pktTranslate_le φ B' D S hB'2 hS (updateEnv ρ x k) E (fun y => by
            by_cases hy : y = x
            · subst hy; rw [updateEnv_same]; omega
            · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB') hE')
      rw [List.length_map, List.length_range] at hsum
      have hprod : m * (B' ^ pktSizeExp φ * S) ≤ B' * (B' ^ pktSizeExp φ * S) :=
        Nat.mul_le_mul_right _ hm
      have hpos : 1 ≤ B' * (B' ^ pktSizeExp φ * S) :=
        Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pow_pos (by omega)) hS)
      have h2le : 2 ≤ B ^ 2 := by
        have : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
        omega
      simp only [pktTranslate, PKTFormula.size, pktSizeExp]
      calc 1 + PKTFormula.size.sumSize
              ((List.range m).map fun k => pktTranslate (updateEnv ρ x k) E φ)
            ≤ 1 + B' * (B' ^ pktSizeExp φ * S) := by omega
        _ ≤ 2 * (B' * (B' ^ pktSizeExp φ * S)) := by omega
        _ ≤ B ^ 2 * (B' * (B' ^ pktSizeExp φ * S)) := Nat.mul_le_mul_right _ h2le
        _ = B ^ (b.polyExp * (pktSizeExp φ + 1) + 2) * S := by
            dsimp only [B']
            rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
            congr 2; rw [Nat.mul_add, Nat.mul_one]; omega

/-- Uniform polynomial exponent bounding `sumSize (Γ.map (pktTranslate ρ E))`. -/
def pktListSizeExp : List SigmaB0Form → Nat
  | [] => 0
  | φ :: Γ => max (pktSizeExp φ) (pktListSizeExp Γ) + 1

/-- Uniform depth bound for a list of `SigmaB0Form` formulas. -/
def pktListQDepth : List SigmaB0Form → Nat
  | [] => 0
  | φ :: Γ => max φ.qdepth (pktListQDepth Γ)

/-- Depth bound on `maxDepth (Γ.map (pktTranslate ρ E))`. -/
theorem maxDepth_map_pktTranslate_le {N B D S : Nat} {E : Nat → List (PKTFormula N)}
    (hE : PKTEnvBounded B D S E) (ρ : Nat → Nat) :
    ∀ Γ : List SigmaB0Form,
      PKTFormula.depth.maxDepth (Γ.map (pktTranslate ρ E)) ≤ D + pktListQDepth Γ
  | [] => Nat.zero_le _
  | φ :: Γ => by
      have h1 := depth_pktTranslate_le hE φ ρ
      have h2 := maxDepth_map_pktTranslate_le hE ρ Γ
      simp only [List.map_cons, PKTFormula.depth.maxDepth, pktListQDepth]; omega

/-- Size bound on `sumSize (Γ.map (pktTranslate ρ E))`. -/
theorem sumSize_map_pktTranslate_le {N B D S : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    (ρ : Nat → Nat) (E : Nat → List (PKTFormula N))
    (hρ : ∀ x, ρ x ≤ B) (hE : PKTEnvBounded B D S E) :
    ∀ Γ : List SigmaB0Form,
      PKTFormula.size.sumSize (Γ.map (pktTranslate ρ E)) ≤ B ^ (pktListSizeExp Γ) * S
  | [] => Nat.zero_le _
  | φ :: Γ => by
      have h1 := size_pktTranslate_le φ B D S hB hS ρ E hρ hE
      have h2 := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Γ
      let m := max (pktSizeExp φ) (pktListSizeExp Γ)
      have h1' : (pktTranslate ρ E φ).size ≤ B ^ m * S := Nat.le_trans h1
        (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)))
      have h2' : PKTFormula.size.sumSize (Γ.map (pktTranslate ρ E)) ≤ B ^ m * S := Nat.le_trans h2
        (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)))
      simp only [List.map_cons, PKTFormula.size.sumSize, pktListSizeExp]
      calc (pktTranslate ρ E φ).size + PKTFormula.size.sumSize (Γ.map (pktTranslate ρ E))
            ≤ 2 * (B ^ m * S) := by omega
        _ ≤ B * (B ^ m * S) := Nat.mul_le_mul_right _ hB
        _ = B ^ (m + 1) * S := by rw [Nat.pow_succ, Nat.mul_comm _ B, Nat.mul_assoc]

/-! ## Section 2: Propositional Combinators, `ite`-Witnesses, and `PKT` Congruence -/

/-- `PKT` conditional selection `ite(c, a, b) := (c ∧ a) ∨ (¬c ∧ b)`. -/
def pktIte {N : Nat} (c a b : PKTFormula N) : PKTFormula N :=
  .orList [.andList [c, a], .andList [.neg c, b]]

/-- Bitwise conditional selection over two `PKTFormula` lists of equal length. -/
def pktIteList {N : Nat} (c : PKTFormula N) (xs ys : List (PKTFormula N)) :
    List (PKTFormula N) :=
  (xs.zip ys).map fun p => pktIte c p.1 p.2

/-- Length of `pktIteList c xs ys` equals `min xs.length ys.length`. -/
@[simp] theorem pktIteList_length {N : Nat} (c : PKTFormula N)
    (xs ys : List (PKTFormula N)) :
    (pktIteList c xs ys).length = min xs.length ys.length := by
  simp [pktIteList]

/-- Lookup in `pktIteList c xs ys` at `k < xs.length` (when `xs.length = ys.length`). -/
theorem pktIteList_getD {N : Nat} (c : PKTFormula N) (xs ys : List (PKTFormula N))
    (hlen : xs.length = ys.length) (k : Nat) (hk : k < xs.length) :
    (pktIteList c xs ys).getD k (.const false) =
      pktIte c (xs.getD k (.const false)) (ys.getD k (.const false)) := by
  have hlt : k < ((xs.zip ys).map fun p => pktIte c p.1 p.2).length := by
    simp only [List.length_map, List.length_zip]; omega
  have hky : k < ys.length := by omega
  dsimp only [pktIteList]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hky,
    Option.getD_some, Option.getD_some, Option.getD_some,
    List.getElem_map, List.getElem_zip]

/-- Depth bound for `pktIte c a b`. -/
theorem depth_pktIte_le {N : Nat} (c a b : PKTFormula N) :
    (pktIte c a b).depth ≤ max c.depth (max a.depth b.depth) + 2 := by
  simp only [pktIte, PKTFormula.depth, PKTFormula.depth.maxDepth]; omega

/-- Size bound for `pktIte c a b`. -/
theorem size_pktIte_le {N : Nat} (c a b : PKTFormula N) :
    (pktIte c a b).size ≤ 2 * c.size + a.size + b.size + 4 := by
  simp only [pktIte, PKTFormula.size, PKTFormula.size.sumSize]; omega

local macro "vpkt_depth" : tactic =>
  `(tactic| ((try simp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth,
      PKTFormula.maxDepth_append, PKTFormula.imp, PKTFormula.iff, pktIte,
      depth_exFormula] at *); omega))

local macro "vpkt_size" : tactic =>
  `(tactic| ((try simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize,
      PKTFormula.sumSize_append, PKTFormula.imp, PKTFormula.iff, pktIte,
      size_exFormula] at *); omega))

section PKTPropositionalHelpers

variable {N : Nat} {cnf : CNF N} {avail : List (PKTSequent N)} {d w : Nat}

/-- Binary conjunction-right helper `Γ ⇒ φ, Δ` and `Γ ⇒ ψ, Δ` ⊢ `Γ ⇒ andList [φ, ψ], Δ`. -/
theorem pkt_andR2 {φ ψ : PKTFormula N} {Γ Δ : List (PKTFormula N)} {k₁ k₂ : Nat}
    (h₁ : PKTDerives cnf avail d w ⟨Γ, φ :: Δ⟩ k₁)
    (h₂ : PKTDerives cnf avail d w ⟨Γ, ψ :: Δ⟩ k₂)
    (hd : (⟨Γ, .andList [φ, ψ] :: Δ⟩ : PKTSequent N).depth ≤ d)
    (hw : (⟨Γ, .andList [φ, ψ] :: Δ⟩ : PKTSequent N).size ≤ w) :
    PKTDerives cnf avail d w ⟨Γ, .andList [φ, ψ] :: Δ⟩ (k₁ + k₂ + 1) :=
  (PKTDerives.andR [φ, ψ] (PKTDerivesL.cons h₁ (PKTDerivesL.cons h₂ PKTDerivesL.nil)) hd hw).steps_le
    (by omega)

/-- Binary disjunction-left helper `φ, Γ ⇒ Δ` and `ψ, Γ ⇒ Δ` ⊢ `orList [φ, ψ], Γ ⇒ Δ`. -/
theorem pkt_orL2 {φ ψ : PKTFormula N} {Γ Δ : List (PKTFormula N)} {k₁ k₂ : Nat}
    (h₁ : PKTDerives cnf avail d w ⟨φ :: Γ, Δ⟩ k₁)
    (h₂ : PKTDerives cnf avail d w ⟨ψ :: Γ, Δ⟩ k₂)
    (hd : (⟨.orList [φ, ψ] :: Γ, Δ⟩ : PKTSequent N).depth ≤ d)
    (hw : (⟨.orList [φ, ψ] :: Γ, Δ⟩ : PKTSequent N).size ≤ w) :
    PKTDerives cnf avail d w ⟨.orList [φ, ψ] :: Γ, Δ⟩ (k₁ + k₂ + 1) :=
  (PKTDerives.orL [φ, ψ] (PKTDerivesL.cons h₁ (PKTDerivesL.cons h₂ PKTDerivesL.nil)) hd hw).steps_le
    (by omega)

/-- Implication-right rule: from `φ, Γ ⇒ ψ, Δ` derive `Γ ⇒ φ.imp ψ, Δ`. -/
theorem pkt_impR {φ ψ : PKTFormula N} {Γ Δ : List (PKTFormula N)} {k : Nat}
    (h : PKTDerives cnf avail d w ⟨φ :: Γ, ψ :: Δ⟩ k)
    (hd : (⟨Γ, φ.imp ψ :: Δ⟩ : PKTSequent N).depth ≤ d)
    (hw : (⟨Γ, φ.imp ψ :: Δ⟩ : PKTSequent N).size + φ.size + ψ.size + 4 ≤ w) :
    PKTDerives cnf avail d w ⟨Γ, φ.imp ψ :: Δ⟩ (k + 5) := by
  have h1 := PKTDerives.negR φ h (by vpkt_depth) (by vpkt_size)
  have h2 := PKTDerives.orR 0 [.neg φ, ψ] (Nat.zero_lt_succ 1) h1 (by vpkt_depth) (by vpkt_size)
  have h3 : PKTDerives cnf avail d w ⟨Γ, ψ :: φ.imp ψ :: Δ⟩ (k + 3) :=
    PKTDerives.struct h2 (fun _ hx => hx)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx''))
      (by vpkt_depth) (by vpkt_size)
  have h4 := PKTDerives.orR 1 [.neg φ, ψ] (Nat.lt_succ_self 1) h3 (by vpkt_depth) (by vpkt_size)
  exact PKTDerives.struct h4 (fun _ hx => hx)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact hx')
    hd (by vpkt_size)

/-- Biconditional-right rule: from `φ, Γ ⇒ ψ, Δ` and `ψ, Γ ⇒ φ, Δ` derive `Γ ⇒ φ.iff ψ, Δ`. -/
theorem pkt_iffR {φ ψ : PKTFormula N} {Γ Δ : List (PKTFormula N)} {k₁ k₂ : Nat}
    (h₁ : PKTDerives cnf avail d w ⟨φ :: Γ, ψ :: Δ⟩ k₁)
    (h₂ : PKTDerives cnf avail d w ⟨ψ :: Γ, φ :: Δ⟩ k₂)
    (hd : (⟨Γ, φ.iff ψ :: Δ⟩ : PKTSequent N).depth ≤ d)
    (hw : (⟨Γ, φ.iff ψ :: Δ⟩ : PKTSequent N).size + 2 * φ.size + 2 * ψ.size + 8 ≤ w) :
    PKTDerives cnf avail d w ⟨Γ, φ.iff ψ :: Δ⟩ (k₁ + k₂ + 11) := by
  have hi1 := pkt_impR h₁ (by vpkt_depth) (by vpkt_size)
  have hi2 := pkt_impR h₂ (by vpkt_depth) (by vpkt_size)
  exact (pkt_andR2 hi1 hi2 hd (by vpkt_size)).steps_le (by omega)

/-- Reflexivity of biconditional `Γ ⇒ φ.iff φ, Δ` in `15` steps. -/
theorem pkt_iff_refl (φ : PKTFormula N) {Γ Δ : List (PKTFormula N)}
    (hd : (⟨Γ, φ.iff φ :: Δ⟩ : PKTSequent N).depth ≤ d)
    (hw : (⟨Γ, φ.iff φ :: Δ⟩ : PKTSequent N).size + 4 * φ.size + 8 ≤ w) :
    PKTDerives cnf avail d w ⟨Γ, φ.iff φ :: Δ⟩ 15 := by
  have hax : PKTDerives cnf avail d w ⟨φ :: Γ, φ :: Δ⟩ 2 :=
    PKTDerives.ax φ List.mem_cons_self List.mem_cons_self (by vpkt_depth) (by vpkt_size)
  exact pkt_iffR hax hax hd (by omega)

/-- True-branch elimination for `pktIte`: `[c, pktIte c a b] ⇒ [a]`. -/
theorem pkt_ite_true_elim (c a b : PKTFormula N)
    (hd : max c.depth (max a.depth b.depth) + 2 ≤ d)
    (hw : 4 * c.size + 4 * a.size + 4 * b.size + 20 ≤ w) :
    PKTDerives cnf avail d w ⟨[c, pktIte c a b], [a]⟩ 10 := by
  have hb1_0 : PKTDerives cnf avail d w ⟨[a, c], [a]⟩ 2 :=
    PKTDerives.ax a List.mem_cons_self List.mem_cons_self (by vpkt_depth) (by vpkt_size)
  have hb1 := PKTDerives.andL 1 [c, a] (Nat.lt_succ_self 1) hb1_0 (by vpkt_depth) (by vpkt_size)
  have hb2_ax : PKTDerives cnf avail d w ⟨[c], [c, a]⟩ 2 :=
    PKTDerives.ax c List.mem_cons_self List.mem_cons_self (by vpkt_depth) (by vpkt_size)
  have hb2_nl := PKTDerives.negL c hb2_ax (by vpkt_depth) (by vpkt_size)
  have hb2 := PKTDerives.andL 0 [.neg c, b] (Nat.zero_lt_succ 1) hb2_nl (by vpkt_depth) (by vpkt_size)
  have hor := pkt_orL2 hb1 hb2 (by vpkt_depth) (by vpkt_size)
  exact (hor.swapL (by vpkt_depth) (by vpkt_size)).steps_le (by omega)

/-- True-branch introduction for `pktIte`: `[c, a] ⇒ [pktIte c a b]`. -/
theorem pkt_ite_true_intro (c a b : PKTFormula N)
    (hd : max c.depth (max a.depth b.depth) + 2 ≤ d)
    (hw : 4 * c.size + 4 * a.size + 4 * b.size + 20 ≤ w) :
    PKTDerives cnf avail d w ⟨[c, a], [pktIte c a b]⟩ 6 := by
  have h1 : PKTDerives cnf avail d w ⟨[c, a], [c]⟩ 2 :=
    PKTDerives.ax c List.mem_cons_self List.mem_cons_self (by vpkt_depth) (by vpkt_size)
  have h2 : PKTDerives cnf avail d w ⟨[c, a], [a]⟩ 2 :=
    PKTDerives.ax a (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (by vpkt_depth) (by vpkt_size)
  have ha := pkt_andR2 h1 h2 (by vpkt_depth) (by vpkt_size)
  exact PKTDerives.orR 0 [.andList [c, a], .andList [.neg c, b]] (Nat.zero_lt_succ 1) ha
    (by vpkt_depth) (by vpkt_size)

/-- False-branch elimination for `pktIte`: `[¬c, pktIte c a b] ⇒ [b]`. -/
theorem pkt_ite_false_elim (c a b : PKTFormula N)
    (hd : max c.depth (max a.depth b.depth) + 2 ≤ d)
    (hw : 4 * c.size + 4 * a.size + 4 * b.size + 20 ≤ w) :
    PKTDerives cnf avail d w ⟨[.neg c, pktIte c a b], [b]⟩ 11 := by
  have hb1_ax : PKTDerives cnf avail d w ⟨[c], [c, b]⟩ 2 :=
    PKTDerives.ax c List.mem_cons_self List.mem_cons_self (by vpkt_depth) (by vpkt_size)
  have hb1_nl := (PKTDerives.negL c hb1_ax (by vpkt_depth) (by vpkt_size)).swapL
    (by vpkt_depth) (by vpkt_size)
  have hb1 := PKTDerives.andL 0 [c, a] (Nat.zero_lt_succ 1) hb1_nl (by vpkt_depth) (by vpkt_size)
  have hb2_0 : PKTDerives cnf avail d w ⟨[b, .neg c], [b]⟩ 2 :=
    PKTDerives.ax b List.mem_cons_self List.mem_cons_self (by vpkt_depth) (by vpkt_size)
  have hb2 := PKTDerives.andL 1 [.neg c, b] (Nat.lt_succ_self 1) hb2_0 (by vpkt_depth) (by vpkt_size)
  have hor := pkt_orL2 hb1 hb2 (by vpkt_depth) (by vpkt_size)
  exact (hor.swapL (by vpkt_depth) (by vpkt_size)).steps_le (by omega)

/-- False-branch introduction for `pktIte`: `[¬c, b] ⇒ [pktIte c a b]`. -/
theorem pkt_ite_false_intro (c a b : PKTFormula N)
    (hd : max c.depth (max a.depth b.depth) + 2 ≤ d)
    (hw : 4 * c.size + 4 * a.size + 4 * b.size + 20 ≤ w) :
    PKTDerives cnf avail d w ⟨[.neg c, b], [pktIte c a b]⟩ 6 := by
  have h1 : PKTDerives cnf avail d w ⟨[.neg c, b], [.neg c]⟩ 2 :=
    PKTDerives.ax (.neg c) List.mem_cons_self List.mem_cons_self (by vpkt_depth) (by vpkt_size)
  have h2 : PKTDerives cnf avail d w ⟨[.neg c, b], [b]⟩ 2 :=
    PKTDerives.ax b (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (by vpkt_depth) (by vpkt_size)
  have ha := pkt_andR2 h1 h2 (by vpkt_depth) (by vpkt_size)
  exact PKTDerives.orR 1 [.andList [c, a], .andList [.neg c, b]] (Nat.lt_succ_self 1) ha
    (by vpkt_depth) (by vpkt_size)

/-- Binary conjunction congruence `A₁ :: Γ ⇒ [A₂]` and `B₁ :: Γ ⇒ [B₂]` ⊢
`andList [A₁, B₁] :: Γ ⇒ [andList [A₂, B₂]]`. -/
theorem pkt_congr_and2 {A₁ A₂ B₁ B₂ : PKTFormula N} {Γ : List (PKTFormula N)} {k₁ k₂ : Nat}
    (h₁ : PKTDerives cnf avail d w ⟨A₁ :: Γ, [A₂]⟩ k₁)
    (h₂ : PKTDerives cnf avail d w ⟨B₁ :: Γ, [B₂]⟩ k₂)
    (hd : max (PKTFormula.depth.maxDepth Γ)
        (max (max A₁.depth B₁.depth) (max A₂.depth B₂.depth) + 1) ≤ d)
    (hw : PKTFormula.size.sumSize Γ + A₁.size + B₁.size + A₂.size + B₂.size + 4 ≤ w) :
    PKTDerives cnf avail d w ⟨.andList [A₁, B₁] :: Γ, [.andList [A₂, B₂]]⟩ (k₁ + k₂ + 3) := by
  have ha := PKTDerives.andL 0 [A₁, B₁] (Nat.zero_lt_succ 1) h₁ (by vpkt_depth) (by vpkt_size)
  have hb := PKTDerives.andL 1 [A₁, B₁] (Nat.lt_succ_self 1) h₂ (by vpkt_depth) (by vpkt_size)
  exact (pkt_andR2 ha hb (by vpkt_depth) (by vpkt_size)).steps_le (by omega)

/-- Binary disjunction congruence `A₁ :: Γ ⇒ [A₂]` and `B₁ :: Γ ⇒ [B₂]` ⊢
`orList [A₁, B₁] :: Γ ⇒ [orList [A₂, B₂]]`. -/
theorem pkt_congr_or2 {A₁ A₂ B₁ B₂ : PKTFormula N} {Γ : List (PKTFormula N)} {k₁ k₂ : Nat}
    (h₁ : PKTDerives cnf avail d w ⟨A₁ :: Γ, [A₂]⟩ k₁)
    (h₂ : PKTDerives cnf avail d w ⟨B₁ :: Γ, [B₂]⟩ k₂)
    (hd : max (PKTFormula.depth.maxDepth Γ)
        (max (max A₁.depth B₁.depth) (max A₂.depth B₂.depth) + 1) ≤ d)
    (hw : PKTFormula.size.sumSize Γ + A₁.size + B₁.size + A₂.size + B₂.size + 4 ≤ w) :
    PKTDerives cnf avail d w ⟨.orList [A₁, B₁] :: Γ, [.orList [A₂, B₂]]⟩ (k₁ + k₂ + 3) := by
  have ha := PKTDerives.orR 0 [A₂, B₂] (Nat.zero_lt_succ 1) h₁ (by vpkt_depth) (by vpkt_size)
  have hb := PKTDerives.orR 1 [A₂, B₂] (Nat.lt_succ_self 1) h₂ (by vpkt_depth) (by vpkt_size)
  exact (pkt_orL2 ha hb (by vpkt_depth) (by vpkt_size)).steps_le (by omega)

/-- Congruence across negation: from `B :: Γ ⇒ [A]` derive `¬A :: Γ ⇒ [¬B]`. -/
theorem pkt_congr_neg {A B : PKTFormula N} {Γ : List (PKTFormula N)} {k : Nat}
    (h : PKTDerives cnf avail d w ⟨B :: Γ, [A]⟩ k)
    (hd : max (PKTFormula.depth.maxDepth Γ) (max A.depth B.depth) ≤ d)
    (hw : PKTFormula.size.sumSize Γ + A.size + B.size + 4 ≤ w) :
    PKTDerives cnf avail d w ⟨.neg A :: Γ, [.neg B]⟩ (k + 3) := by
  have h1 := PKTDerives.negL A h (by vpkt_depth) (by vpkt_size)
  exact PKTDerives.negR B (h1.swapL (by vpkt_depth) (by vpkt_size)) (by vpkt_depth) (by vpkt_size)

/-- Congruence across `andList` of equal length: pointwise `fs₁[k] :: Γ ⇒ [fs₂[k]]` yields
`.andList fs₁ :: Γ ⇒ [.andList fs₂]`. -/
theorem pkt_congr_andList {fs₁ fs₂ Γ : List (PKTFormula N)} {s : Nat}
    (hlen : fs₁.length = fs₂.length)
    (h : ∀ k (hk : k < fs₁.length),
      PKTDerives cnf avail d w ⟨fs₁[k]'hk :: Γ, [fs₂[k]'(by omega)]⟩ s)
    (hd : max (PKTFormula.depth.maxDepth Γ)
        (max (PKTFormula.depth.maxDepth fs₁) (PKTFormula.depth.maxDepth fs₂) + 1) ≤ d)
    (hw : PKTFormula.size.sumSize Γ + PKTFormula.size.sumSize fs₁ +
        PKTFormula.size.sumSize fs₂ + 4 ≤ w) :
    PKTDerives cnf avail d w ⟨.andList fs₁ :: Γ, [.andList fs₂]⟩ ((s + 1) * fs₁.length + 1) := by
  have hL : PKTDerivesL cnf avail d w
      (fs₂.map fun f => ⟨.andList fs₁ :: Γ, [f]⟩) ((s + 1) * fs₁.length) := by
    have hidx : ∀ k (hk : k < fs₁.length),
        PKTDerives cnf avail d w ⟨.andList fs₁ :: Γ, [fs₂[k]'(by omega)]⟩ (s + 1) := fun k hk => by
      have hget : fs₁.getD k (.const false) = fs₁[k]'hk := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      have hdk : (fs₂[k]'(by omega)).depth ≤ PKTFormula.depth.maxDepth fs₂ :=
        PKTFormula.depth_le_maxDepth_of_mem (List.getElem_mem _)
      have hszk : (fs₂[k]'(by omega)).size ≤ PKTFormula.size.sumSize fs₂ :=
        PKTFormula.size_le_sumSize_of_mem (List.getElem_mem _)
      exact PKTDerives.andL k fs₁ hk (by rw [hget]; exact h k hk) (by vpkt_depth) (by vpkt_size)
    have hmap : fs₂.map (fun f => (⟨.andList fs₁ :: Γ, [f]⟩ : PKTSequent N)) =
        (List.range fs₁.length).map (fun k => ⟨.andList fs₁ :: Γ, [fs₂.getD k (.const false)]⟩) := by
      apply List.ext_getElem (by simp [hlen])
      intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_range]
      have hkf : k < fs₂.length := by simpa using hk1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkf, Option.getD_some]
    rw [hmap]
    have hm := PKTDerivesL.of_forall_mem (cnf := cnf) (avail := avail) (d := d) (w := w)
      (List.range fs₁.length)
      (fun k => ⟨.andList fs₁ :: Γ, [fs₂.getD k (.const false)]⟩) (s + 1)
      (fun k hk => by
        have hklt : k < fs₁.length := List.mem_range.mp hk
        have hget2 : fs₂.getD k (.const false) = fs₂[k]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hget2]; exact hidx k hklt)
    rwa [List.length_range] at hm
  exact PKTDerives.andR fs₂ hL (by vpkt_depth) (by vpkt_size)

/-- Congruence across `orList` of equal length: pointwise `fs₁[k] :: Γ ⇒ [fs₂[k]]` yields
`.orList fs₁ :: Γ ⇒ [.orList fs₂]`. -/
theorem pkt_congr_orList {fs₁ fs₂ Γ : List (PKTFormula N)} {s : Nat}
    (hlen : fs₁.length = fs₂.length)
    (h : ∀ k (hk : k < fs₁.length),
      PKTDerives cnf avail d w ⟨fs₁[k]'hk :: Γ, [fs₂[k]'(by omega)]⟩ s)
    (hd : max (PKTFormula.depth.maxDepth Γ)
        (max (PKTFormula.depth.maxDepth fs₁) (PKTFormula.depth.maxDepth fs₂) + 1) ≤ d)
    (hw : PKTFormula.size.sumSize Γ + PKTFormula.size.sumSize fs₁ +
        PKTFormula.size.sumSize fs₂ + 4 ≤ w) :
    PKTDerives cnf avail d w ⟨.orList fs₁ :: Γ, [.orList fs₂]⟩ ((s + 1) * fs₁.length + 1) := by
  have hL : PKTDerivesL cnf avail d w
      (fs₁.map fun f => ⟨f :: Γ, [.orList fs₂]⟩) ((s + 1) * fs₁.length) := by
    have hidx : ∀ k (hk : k < fs₁.length),
        PKTDerives cnf avail d w ⟨fs₁[k]'hk :: Γ, [.orList fs₂]⟩ (s + 1) := fun k hk => by
      have hget : fs₂.getD k (.const false) = fs₂[k]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hdk : (fs₁[k]'hk).depth ≤ PKTFormula.depth.maxDepth fs₁ :=
        PKTFormula.depth_le_maxDepth_of_mem (List.getElem_mem _)
      have hszk : (fs₁[k]'hk).size ≤ PKTFormula.size.sumSize fs₁ :=
        PKTFormula.size_le_sumSize_of_mem (List.getElem_mem _)
      exact PKTDerives.orR k fs₂ (by omega) (by rw [hget]; exact h k hk) (by vpkt_depth) (by vpkt_size)
    have hmap : fs₁.map (fun f => (⟨f :: Γ, [.orList fs₂]⟩ : PKTSequent N)) =
        (List.range fs₁.length).map (fun k => ⟨fs₁.getD k (.const false) :: Γ, [.orList fs₂]⟩) := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_range]
      have hkf : k < fs₁.length := by simpa using hk1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkf, Option.getD_some]
    rw [hmap]
    have hm := PKTDerivesL.of_forall_mem (cnf := cnf) (avail := avail) (d := d) (w := w)
      (List.range fs₁.length)
      (fun k => ⟨fs₁.getD k (.const false) :: Γ, [.orList fs₂]⟩) (s + 1)
      (fun k hk => by
        have hklt : k < fs₁.length := List.mem_range.mp hk
        have hget1 : fs₁.getD k (.const false) = fs₁[k]'hklt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some]
        rw [hget1]; exact hidx k hklt)
    rwa [List.length_range] at hm
  exact PKTDerives.orL fs₁ hL (by vpkt_depth) (by vpkt_size)

/-- Replace every succedent formula in `rem` using pairwise implications under antecedent `Γ`. -/
theorem pkt_elim_rhs_list {Γ Δ : List (PKTFormula N)} {s : Nat} :
    ∀ (rem : List (PKTFormula N)) {k : Nat},
      PKTDerives cnf avail d w ⟨Γ, rem ++ Δ⟩ k →
      (∀ a ∈ rem, PKTDerives cnf avail d w ⟨a :: Γ, Δ⟩ s) →
      (⟨Γ, rem ++ Δ⟩ : PKTSequent N).depth ≤ d →
      (⟨Γ, rem ++ Δ⟩ : PKTSequent N).size ≤ w →
      PKTDerives cnf avail d w ⟨Γ, Δ⟩ (k + rem.length * (s + 4))
  | [], _, h, _, _, _ => by simpa using h
  | a :: rem, k, h, hrep, hd, hw => by
      have ha := hrep a List.mem_cons_self
      have hcut : PKTDerives cnf avail d w ⟨Γ, rem ++ Δ⟩ (k + s + 3) :=
        PKTDerives.cutGen a h ha
          (fun _ hx => hx) (fun _ hx => hx)
          (fun _ hx => hx) (fun _ hx => List.mem_append_right _ hx)
          (by vpkt_depth) (by vpkt_depth) (by vpkt_size)
      have hrec := pkt_elim_rhs_list rem hcut (fun b hb => hrep b (List.mem_cons_of_mem _ hb))
        (by vpkt_depth) (by vpkt_size)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      exact hrec.steps_le (by omega)

/-- Map succedent list `Δ₁` to `Δ₂` under antecedent `Γ` using pointwise derivations
`a :: Γ ⇒ [b]` for each pair `(a, b) ∈ Δ₁.zip Δ₂`. -/
theorem pkt_map_rhs_under_hyp {Γ Δ₁ Δ₂ : List (PKTFormula N)} {k s : Nat}
    (hlen : Δ₁.length = Δ₂.length)
    (h : PKTDerives cnf avail d w ⟨Γ, Δ₁⟩ k)
    (hpair : ∀ p ∈ Δ₁.zip Δ₂, PKTDerives cnf avail d w ⟨p.1 :: Γ, [p.2]⟩ s)
    (hd : (⟨Γ, Δ₁ ++ Δ₂⟩ : PKTSequent N).depth ≤ d)
    (hw : (⟨Γ, Δ₁ ++ Δ₂⟩ : PKTSequent N).size ≤ w) :
    PKTDerives cnf avail d w ⟨Γ, Δ₂⟩ (k + 1 + Δ₁.length * (s + 5)) := by
  have hwk : PKTDerives cnf avail d w ⟨Γ, Δ₁ ++ Δ₂⟩ (k + 1) :=
    PKTDerives.struct h (fun _ hx => hx) (fun _ hx => List.mem_append_left _ hx) hd hw
  have hrep : ∀ a ∈ Δ₁, PKTDerives cnf avail d w ⟨a :: Γ, Δ₂⟩ (s + 1) := fun a ha => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ha
    have hidx2 : idx < Δ₂.length := by omega
    have hzip : (Δ₁[idx]'hidx, Δ₂[idx]'hidx2) ∈ Δ₁.zip Δ₂ := by
      rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx, hidx2], by simp⟩
    have hp := hpair _ hzip
    have hda : (Δ₁[idx]'hidx).depth ≤ d :=
      Nat.le_trans (PKTFormula.depth_le_maxDepth_of_mem (List.mem_append_left _ (List.getElem_mem hidx)))
        (Nat.le_trans (Nat.le_max_right _ _) hd)
    have hsa : (Δ₁[idx]'hidx).size ≤ PKTFormula.size.sumSize Δ₁ :=
      PKTFormula.size_le_sumSize_of_mem (List.getElem_mem hidx)
    exact PKTDerives.struct hp (fun _ hx => hx)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.getElem_mem hidx2)
      (by vpkt_depth) (by vpkt_size)
  exact (pkt_elim_rhs_list Δ₁ hwk hrep hd hw).steps_le (by
    have h1 : Δ₁.length * (s + 1 + 4) = Δ₁.length * (s + 5) := by congr 1
    omega)

private theorem pow3_ge_8 {B : Nat} (hB : 2 ≤ B) : 8 ≤ B ^ 3 :=
  Nat.pow_le_pow_left hB 3

private theorem pow4_ge_16 {B : Nat} (hB : 2 ≤ B) : 16 ≤ B ^ 4 :=
  Nat.pow_le_pow_left hB 4

private theorem pow_mul_factor_le {B e₁ e₂ eOut c k : Nat} (hB : 2 ≤ B) (h1 : e₁ ≤ e₂)
    (h2 : e₂ + k ≤ eOut) (hc : c ≤ B ^ k) :
    c * B ^ e₁ ≤ B ^ eOut := by
  have h12 : B ^ e₁ ≤ B ^ e₂ := Nat.pow_le_pow_right (by omega) h1
  calc c * B ^ e₁ ≤ B ^ k * B ^ e₂ := Nat.mul_le_mul hc h12
    _ = B ^ (e₂ + k) := by rw [Nat.pow_add, Nat.mul_comm]
    _ ≤ B ^ eOut := Nat.pow_le_pow_right (by omega) h2

private abbrev PKTEnvCongrStmt (φ : SigmaB0Form) (dC eC : Nat) : Prop :=
  ∀ (N B D S sBit d w : Nat), 2 ≤ B → 1 ≤ S → 1 ≤ sBit →
    ∀ (ρ : Nat → Nat) (E₁ E₂ : Nat → List (PKTFormula N)) (Γ_ctx : List (PKTFormula N)),
      (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E₁ → PKTEnvBounded B D S E₂ →
      (∀ X, (E₁ X).length = (E₂ X).length) →
      (∀ X k, k < (E₁ X).length →
        PKTDerives ([] : CNF N) [] d w
          ⟨(E₁ X).getD k (.const false) :: Γ_ctx, [(E₂ X).getD k (.const false)]⟩ sBit ∧
        PKTDerives ([] : CNF N) [] d w
          ⟨(E₂ X).getD k (.const false) :: Γ_ctx, [(E₁ X).getD k (.const false)]⟩ sBit) →
      max (PKTFormula.depth.maxDepth Γ_ctx) (D + dC) ≤ d →
      PKTFormula.size.sumSize Γ_ctx + B ^ eC * S + 16 ≤ w →
      PKTDerives ([] : CNF N) [] d w
        ⟨pktTranslate ρ E₁ φ :: Γ_ctx, [pktTranslate ρ E₂ φ]⟩ (B ^ eC * sBit) ∧
      PKTDerives ([] : CNF N) [] d w
        ⟨pktTranslate ρ E₂ φ :: Γ_ctx, [pktTranslate ρ E₁ φ]⟩ (B ^ eC * sBit)

private theorem pkt_env_congr_quant (isAll : Bool) (x : Nat) (b : NumTerm) (φ : SigmaB0Form) (d₁ e₁ : Nat)
    (h₁ : PKTEnvCongrStmt φ d₁ e₁) :
    PKTEnvCongrStmt (cond isAll (.bAll x b φ) (.bEx x b φ))
      (max d₁ φ.qdepth + 1) (b.polyExp * (max e₁ (pktSizeExp φ) + 1) + 4) := by
  intro N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx hρ hE₁ hE₂ hlen hbits hd hw
  let eb := b.polyExp
  let eM := max e₁ (pktSizeExp φ)
  let eOut := eb * (eM + 1) + 4
  change max (PKTFormula.depth.maxDepth Γ_ctx) (D + (max d₁ φ.qdepth + 1)) ≤ d at hd
  change PKTFormula.size.sumSize Γ_ctx + B ^ eOut * S + 16 ≤ w at hw
  have hL : (fun U => (E₁ U).length) = (fun U => (E₂ U).length) := funext hlen
  let m := b.evalLen ρ (fun U => (E₁ U).length)
  let B' := B ^ eb
  have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
  have hB'2 : 2 ≤ B' := Nat.le_trans hB hBB'
  have hm : m ≤ B' := NumTerm.evalLen_le_pow B hB ρ _ hρ hE₁.1 b
  have hE₁' := hE₁.mono hBB' (Nat.le_refl D) (Nat.le_refl S)
  have hE₂' := hE₂.mono hBB' (Nat.le_refl D) (Nat.le_refl S)
  have h16 : 16 ≤ B ^ 4 := pow4_ge_16 hB
  have hpow_B' : B' ^ eM * B' * B ^ 4 = B ^ eOut := by
    dsimp only [B', eOut]; rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, Nat.mul_add, Nat.mul_one]
  have hposBM : 1 ≤ B' ^ eM * B' := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hw_sub : PKTFormula.size.sumSize Γ_ctx + B' ^ e₁ * S + 16 ≤ w := by
    have h1' : B' ^ e₁ ≤ B' ^ eM * B' :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
        (Nat.le_mul_of_pos_right _ (by omega))
    have h2' : B' ^ eM * B' ≤ B ^ eOut := by
      rw [← hpow_B']; exact Nat.le_mul_of_pos_right _ (by omega)
    have := Nat.mul_le_mul_right S (Nat.le_trans h1' h2'); omega
  let fs₁ := (List.range m).map fun k => pktTranslate (updateEnv ρ x k) E₁ φ
  let fs₂ := (List.range m).map fun k => pktTranslate (updateEnv ρ x k) E₂ φ
  have hsum_of : ∀ (E : Nat → List (PKTFormula N)), PKTEnvBounded B' D S E →
      PKTFormula.size.sumSize ((List.range m).map fun k => pktTranslate (updateEnv ρ x k) E φ) ≤
        B' ^ eM * B' * S := fun E hEb => by
    have h := PKTFormula.sumSize_le_length_mul (B' ^ eM * S)
      ((List.range m).map fun k => pktTranslate (updateEnv ρ x k) E φ) (fun g hg => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
        have hklt : k < m := List.mem_range.mp hk
        have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        exact Nat.le_trans (size_pktTranslate_le φ B' D S hB'2 hS _ E hρ' hEb)
          (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))))
    rw [List.length_map, List.length_range] at h
    calc PKTFormula.size.sumSize ((List.range m).map fun k => pktTranslate (updateEnv ρ x k) E φ)
          ≤ m * (B' ^ eM * S) := h
      _ ≤ B' * (B' ^ eM * S) := Nat.mul_le_mul_right _ hm
      _ = B' ^ eM * B' * S := by rw [← Nat.mul_assoc, Nat.mul_comm B' (B' ^ eM)]
  have hsum1 : PKTFormula.size.sumSize fs₁ ≤ B' ^ eM * B' * S := hsum_of E₁ hE₁'
  have hsum2 : PKTFormula.size.sumSize fs₂ ≤ B' ^ eM * B' * S := hsum_of E₂ hE₂'
  have hsum_tot : PKTFormula.size.sumSize fs₁ + PKTFormula.size.sumSize fs₂ + 4 ≤ B ^ eOut * S := by
    rw [← hpow_B']
    have hpos : 1 ≤ B' ^ eM * B' * S := Nat.mul_pos hposBM hS
    calc PKTFormula.size.sumSize fs₁ + PKTFormula.size.sumSize fs₂ + 4
          ≤ 16 * (B' ^ eM * B' * S) := by omega
      _ ≤ B ^ 4 * (B' ^ eM * B' * S) := Nat.mul_le_mul_right _ h16
      _ = B' ^ eM * B' * B ^ 4 * S := by
          rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 4) (B' ^ eM * B')]
  have hd_fs1 : PKTFormula.depth.maxDepth fs₁ ≤ D + φ.qdepth := by
    rw [PKTFormula.maxDepth_le_iff]; intro g hg
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg; exact depth_pktTranslate_le hE₁ φ _
  have hd_fs2 : PKTFormula.depth.maxDepth fs₂ ≤ D + φ.qdepth := by
    rw [PKTFormula.maxDepth_le_iff]; intro g hg
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg; exact depth_pktTranslate_le hE₂ φ _
  have hstep : (B' ^ e₁ * sBit + 1) * m + 1 ≤ B ^ eOut * sBit := by
    have h1' : B' ^ e₁ * sBit ≤ B' ^ eM * sBit :=
      Nat.mul_le_mul_right sBit (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
    have hposS : 1 ≤ B' ^ eM * sBit := Nat.mul_pos (Nat.pow_pos (by omega)) hsBit
    have h2' : (B' ^ e₁ * sBit + 1) * m ≤ 2 * (B' ^ eM * sBit) * B' :=
      Nat.mul_le_mul (by omega) hm
    have h3' : 2 * (B' ^ eM * sBit) * B' = 2 * (B' ^ eM * B' * sBit) := by
      simp only [Nat.mul_assoc, Nat.mul_comm sBit B']
    have hposAll : 1 ≤ B' ^ eM * B' * sBit := Nat.mul_pos hposBM hsBit
    rw [← hpow_B']
    calc (B' ^ e₁ * sBit + 1) * m + 1
          ≤ 16 * (B' ^ eM * B' * sBit) := by omega
      _ ≤ B ^ 4 * (B' ^ eM * B' * sBit) := Nat.mul_le_mul_right _ h16
      _ = B' ^ eM * B' * B ^ 4 * sBit := by
          rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 4) (B' ^ eM * B')]
  have hlen_fs : fs₁.length = fs₂.length := by simp [fs₁, fs₂]
  have hlen_m : fs₁.length = m := by simp [fs₁]
  have hpt : ∀ k (hk : k < m),
      PKTDerives ([] : CNF N) [] d w
        ⟨pktTranslate (updateEnv ρ x k) E₁ φ :: Γ_ctx,
         [pktTranslate (updateEnv ρ x k) E₂ φ]⟩ (B' ^ e₁ * sBit) ∧
      PKTDerives ([] : CNF N) [] d w
        ⟨pktTranslate (updateEnv ρ x k) E₂ φ :: Γ_ctx,
         [pktTranslate (updateEnv ρ x k) E₁ φ]⟩ (B' ^ e₁ * sBit) := fun k hk => by
    have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
      by_cases hy : y = x
      · subst hy; rw [updateEnv_same]; omega
      · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
    exact h₁ N B' D S sBit d w hB'2 hS hsBit (updateEnv ρ x k) E₁ E₂ Γ_ctx
      hρ' hE₁' hE₂' hlen hbits (by omega) hw_sub
  have hf12 : ∀ k (hk : k < fs₁.length),
      PKTDerives ([] : CNF N) [] d w ⟨fs₁[k]'hk :: Γ_ctx, [fs₂[k]'(by omega)]⟩ (B' ^ e₁ * sBit) :=
    fun k hk => by
      have hkf : k < m := by dsimp only [fs₁] at hk; rwa [List.length_map, List.length_range] at hk
      simp only [fs₁, fs₂, List.getElem_map, List.getElem_range]
      exact (hpt k hkf).1
  have hf21 : ∀ k (hk : k < fs₂.length),
      PKTDerives ([] : CNF N) [] d w ⟨fs₂[k]'hk :: Γ_ctx, [fs₁[k]'(by omega)]⟩ (B' ^ e₁ * sBit) :=
    fun k hk => by
      have hkf : k < m := by dsimp only [fs₂] at hk; rwa [List.length_map, List.length_range] at hk
      simp only [fs₁, fs₂, List.getElem_map, List.getElem_range]
      exact (hpt k hkf).2
  cases isAll with
  | true =>
      dsimp only [cond, pktTranslate]; rw [← hL]
      exact ⟨(pkt_congr_andList (s := B' ^ e₁ * sBit) hlen_fs hf12 (by omega) (by omega)).steps_le
               (by rw [hlen_m]; exact hstep),
             (pkt_congr_andList (s := B' ^ e₁ * sBit) hlen_fs.symm hf21 (by omega) (by omega)).steps_le
               (by rw [← hlen_fs, hlen_m]; exact hstep)⟩
  | false =>
      dsimp only [cond, pktTranslate]; rw [← hL]
      exact ⟨(pkt_congr_orList (s := B' ^ e₁ * sBit) hlen_fs hf12 (by omega) (by omega)).steps_le
               (by rw [hlen_m]; exact hstep),
             (pkt_congr_orList (s := B' ^ e₁ * sBit) hlen_fs.symm hf21 (by omega) (by omega)).steps_le
               (by rw [← hlen_fs, hlen_m]; exact hstep)⟩

private theorem pkt_env_congr_atom {N : Nat} {B D S sBit d w : Nat} (hB : 2 ≤ B) (hsBit : 1 ≤ sBit)
    {Γ_ctx : List (PKTFormula N)} {f₁ f₂ : PKTFormula N} (heq : f₁ = f₂)
    (hdp : f₂.depth = 0) (hsz : f₂.size = 1)
    (hd : max (PKTFormula.depth.maxDepth Γ_ctx) (D + 0) ≤ d)
    (hw : PKTFormula.size.sumSize Γ_ctx + B ^ 2 * S + 16 ≤ w) (hS : 1 ≤ S) :
    PKTDerives ([] : CNF N) [] d w ⟨f₁ :: Γ_ctx, [f₂]⟩ (B ^ 2 * sBit) ∧
    PKTDerives ([] : CNF N) [] d w ⟨f₂ :: Γ_ctx, [f₁]⟩ (B ^ 2 * sBit) := by
  subst heq
  have h2le := p2_two_le_mul_pow hB hsBit
  have hS1 : 1 ≤ B ^ 2 * S := p2_le_mul_pow hB hS
  have hd0 : (⟨f₁ :: Γ_ctx, [f₁]⟩ : PKTSequent N).depth ≤ d := by
    simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, hdp]; omega
  have hw0 : (⟨f₁ :: Γ_ctx, [f₁]⟩ : PKTSequent N).size ≤ w := by
    simp only [PKTSequent.size, PKTFormula.size.sumSize, hsz]; omega
  have hax := PKTDerives.ax f₁ (cnf := ([] : CNF N)) (avail := []) (d := d) (w := w)
    List.mem_cons_self List.mem_cons_self hd0 hw0
  exact ⟨hax.steps_le h2le, hax.steps_le h2le⟩

private theorem pkt_congr_bin_dp {dG d1 d2 d3 d4 D d d1' d2' q1 q2 : Nat}
    (hd : max dG (D + (max (max d1' d2') (max q1 q2) + 1)) ≤ d)
    (h1 : d1 ≤ D + q1) (h2 : d2 ≤ D + q2) (h3 : d3 ≤ D + q1) (h4 : d4 ≤ D + q2) :
    max dG (max (max d1 d2) (max d3 d4) + 1) ≤ d := by omega

private theorem pkt_congr_bin_sz {sG s1 s2 s3 s4 sM w : Nat}
    (hw : sG + 16 * sM + 16 ≤ w) (h1 : s1 ≤ sM) (h2 : s2 ≤ sM)
    (h3 : s3 ≤ sM) (h4 : s4 ≤ sM) :
    sG + s1 + s2 + s3 + s4 + 4 ≤ w := by omega

private theorem pkt_env_congr_bin (isAnd : Bool) (φ ψ : SigmaB0Form) (d₁ e₁ d₂ e₂ : Nat)
    (h₁ : PKTEnvCongrStmt φ d₁ e₁) (h₂ : PKTEnvCongrStmt ψ d₂ e₂) :
    PKTEnvCongrStmt (cond isAnd (.and φ ψ) (.or φ ψ))
      (max (max d₁ d₂) (max φ.qdepth ψ.qdepth) + 1)
      (max (max e₁ e₂) (max (pktSizeExp φ) (pktSizeExp ψ)) + 4) := by
  intro N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx hρ hE₁ hE₂ hlen hbits hd hw
  let m := max (max e₁ e₂) (max (pktSizeExp φ) (pktSizeExp ψ))
  change max (PKTFormula.depth.maxDepth Γ_ctx) (D + (max (max d₁ d₂) (max φ.qdepth ψ.qdepth) + 1)) ≤ d at hd
  change PKTFormula.size.sumSize Γ_ctx + B ^ (m + 4) * S + 16 ≤ w at hw
  have h16 := pow4_ge_16 hB
  have h16m : 16 * B ^ m ≤ B ^ (m + 4) := pow_mul_factor_le hB (Nat.le_refl m) (Nat.le_refl _) h16
  have hpow : ∀ k, k ≤ m → B ^ k ≤ B ^ m := fun _ hk => p2_pow_le hB hk
  have hm1 : e₁ ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hm2 : e₂ ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hmφ : pktSizeExp φ ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hmψ : pktSizeExp ψ ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hw1 : PKTFormula.size.sumSize Γ_ctx + B ^ e₁ * S + 16 ≤ w := by
    have := Nat.mul_le_mul_right S (Nat.le_trans (hpow e₁ hm1) (p2_pow_le hB (Nat.le_add_right m 4)))
    omega
  have hw2 : PKTFormula.size.sumSize Γ_ctx + B ^ e₂ * S + 16 ≤ w := by
    have := Nat.mul_le_mul_right S (Nat.le_trans (hpow e₂ hm2) (p2_pow_le hB (Nat.le_add_right m 4)))
    omega
  obtain ⟨hφ12, hφ21⟩ := h₁ N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx hρ hE₁ hE₂ hlen hbits (by omega) hw1
  obtain ⟨hψ12, hψ21⟩ := h₂ N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx hρ hE₁ hE₂ hlen hbits (by omega) hw2
  have hszφ1 := Nat.le_trans (size_pktTranslate_le φ B D S hB hS ρ E₁ hρ hE₁) (p2_mul_pow_le hB hmφ)
  have hszφ2 := Nat.le_trans (size_pktTranslate_le φ B D S hB hS ρ E₂ hρ hE₂) (p2_mul_pow_le hB hmφ)
  have hszψ1 := Nat.le_trans (size_pktTranslate_le ψ B D S hB hS ρ E₁ hρ hE₁) (p2_mul_pow_le hB hmψ)
  have hszψ2 := Nat.le_trans (size_pktTranslate_le ψ B D S hB hS ρ E₂ hρ hE₂) (p2_mul_pow_le hB hmψ)
  have hdφ1 := depth_pktTranslate_le hE₁ φ ρ
  have hdφ2 := depth_pktTranslate_le hE₂ φ ρ
  have hdψ1 := depth_pktTranslate_le hE₁ ψ ρ
  have hdψ2 := depth_pktTranslate_le hE₂ ψ ρ
  have hstep : B ^ m * sBit + B ^ m * sBit + 3 ≤ B ^ (m + 4) * sBit := by
    have hpos : 1 ≤ B ^ m * sBit := p2_le_mul_pow hB hsBit
    have := Nat.mul_le_mul_right sBit h16m; rw [Nat.mul_assoc] at this; omega
  have hφ12' := hφ12.steps_le (Nat.mul_le_mul_right sBit (hpow e₁ hm1))
  have hφ21' := hφ21.steps_le (Nat.mul_le_mul_right sBit (hpow e₁ hm1))
  have hψ12' := hψ12.steps_le (Nat.mul_le_mul_right sBit (hpow e₂ hm2))
  have hψ21' := hψ21.steps_le (Nat.mul_le_mul_right sBit (hpow e₂ hm2))
  have h16mS : 16 * (B ^ m * S) ≤ B ^ (m + 4) * S := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right S h16m
  have hw_bnd : PKTFormula.size.sumSize Γ_ctx + 16 * (B ^ m * S) + 16 ≤ w := by omega
  have hdA := pkt_congr_bin_dp hd hdφ1 hdψ1 hdφ2 hdψ2
  have hdB := pkt_congr_bin_dp hd hdφ2 hdψ2 hdφ1 hdψ1
  have hwA := pkt_congr_bin_sz hw_bnd hszφ1 hszψ1 hszφ2 hszψ2
  have hwB := pkt_congr_bin_sz hw_bnd hszφ2 hszψ2 hszφ1 hszψ1
  cases isAnd with
  | true =>
      dsimp only [cond, pktTranslate]
      exact ⟨(pkt_congr_and2 hφ12' hψ12' hdA hwA).steps_le hstep,
             (pkt_congr_and2 hφ21' hψ21' hdB hwB).steps_le hstep⟩
  | false =>
      dsimp only [cond, pktTranslate]
      exact ⟨(pkt_congr_or2 hφ12' hψ12' hdA hwA).steps_le hstep,
             (pkt_congr_or2 hφ21' hψ21' hdB hwB).steps_le hstep⟩

/-- Structural congruence for `pktTranslate` across two same-length `PKT` environments `E₁`, `E₂`
under shared context `Γ_ctx`: derives both `⟦φ⟧_{E₁} :: Γ_ctx ⇒ [⟦φ⟧_{E₂}]` and
`⟦φ⟧_{E₂} :: Γ_ctx ⇒ [⟦φ⟧_{E₁}]` in polynomial steps and constant depth. -/
theorem pkt_env_congr (φ : SigmaB0Form) :
    ∃ (dC eC : Nat), ∀ (N B D S sBit d w : Nat),
      2 ≤ B → 1 ≤ S → 1 ≤ sBit →
      ∀ (ρ : Nat → Nat) (E₁ E₂ : Nat → List (PKTFormula N)) (Γ_ctx : List (PKTFormula N)),
        (∀ x, ρ x ≤ B) →
        PKTEnvBounded B D S E₁ →
        PKTEnvBounded B D S E₂ →
        (∀ X, (E₁ X).length = (E₂ X).length) →
        (∀ X k, k < (E₁ X).length →
          PKTDerives ([] : CNF N) [] d w
            ⟨(E₁ X).getD k (.const false) :: Γ_ctx, [(E₂ X).getD k (.const false)]⟩ sBit ∧
          PKTDerives ([] : CNF N) [] d w
            ⟨(E₂ X).getD k (.const false) :: Γ_ctx, [(E₁ X).getD k (.const false)]⟩ sBit) →
        max (PKTFormula.depth.maxDepth Γ_ctx) (D + dC) ≤ d →
        PKTFormula.size.sumSize Γ_ctx + B ^ eC * S + 16 ≤ w →
        PKTDerives ([] : CNF N) [] d w
          ⟨pktTranslate ρ E₁ φ :: Γ_ctx, [pktTranslate ρ E₂ φ]⟩ (B ^ eC * sBit) ∧
        PKTDerives ([] : CNF N) [] d w
          ⟨pktTranslate ρ E₂ φ :: Γ_ctx, [pktTranslate ρ E₁ φ]⟩ (B ^ eC * sBit) := by
  induction φ with
  | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ =>
      refine ⟨0, 2, fun N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx _ _ _ hlen _ hd hw => ?_⟩
      have hL : (fun U => (E₁ U).length) = (fun U => (E₂ U).length) := funext hlen
      exact pkt_env_congr_atom hB hsBit (by simp only [pktTranslate, hL]) rfl rfl hd hw hS
  | const b =>
      refine ⟨0, 2, fun N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx _ _ _ _ _ hd hw => ?_⟩
      exact pkt_env_congr_atom hB hsBit rfl rfl rfl hd hw hS
  | mem t X =>
      refine ⟨0, 2, fun N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx _ _ _ hlen hbits hd hw => ?_⟩
      have hL : (fun U => (E₁ U).length) = (fun U => (E₂ U).length) := funext hlen
      dsimp only [pktTranslate]; rw [← hL]
      let k := t.evalLen ρ (fun U => (E₁ U).length)
      have hsle : sBit ≤ B ^ 2 * sBit := Nat.le_mul_of_pos_left sBit (p2_pow_pos hB)
      by_cases hk : k < (E₁ X).length
      · obtain ⟨h12, h21⟩ := hbits X k hk
        exact ⟨h12.steps_le hsle, h21.steps_le hsle⟩
      · have hg1 : (E₁ X).getD k (.const false) = .const false :=
          getD_eq_none_of_ge (Nat.not_lt.mp hk)
        have hg2 : (E₂ X).getD k (.const false) = .const false :=
          getD_eq_none_of_ge (by rw [← hlen X]; exact Nat.not_lt.mp hk)
        rw [hg1, hg2]
        exact pkt_env_congr_atom hB hsBit rfl rfl rfl hd hw hS
  | neg φ ih =>
      obtain ⟨d₁, e₁, h₁⟩ := ih
      let m := max e₁ (pktSizeExp φ)
      refine ⟨max d₁ φ.qdepth, m + 3,
        fun N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx hρ hE₁ hE₂ hlen hbits hd hw => ?_⟩
      have h8 := pow3_ge_8 hB
      have h8m : 8 * B ^ m ≤ B ^ (m + 3) := pow_mul_factor_le hB (Nat.le_refl m) (Nat.le_refl _) h8
      have he1m : B ^ e₁ ≤ B ^ m := p2_pow_le hB (Nat.le_max_left _ _)
      have hw1 : PKTFormula.size.sumSize Γ_ctx + B ^ e₁ * S + 16 ≤ w := by
        have := Nat.mul_le_mul_right S (Nat.le_trans he1m (p2_pow_le hB (Nat.le_add_right m 3)))
        omega
      obtain ⟨h12, h21⟩ := h₁ N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx hρ hE₁ hE₂ hlen hbits
        (by omega) hw1
      have hsz1 : (pktTranslate ρ E₁ φ).size ≤ B ^ m * S :=
        Nat.le_trans (size_pktTranslate_le φ B D S hB hS ρ E₁ hρ hE₁) (p2_mul_pow_le hB (Nat.le_max_right _ _))
      have hsz2 : (pktTranslate ρ E₂ φ).size ≤ B ^ m * S :=
        Nat.le_trans (size_pktTranslate_le φ B D S hB hS ρ E₂ hρ hE₂) (p2_mul_pow_le hB (Nat.le_max_right _ _))
      have hd1 := depth_pktTranslate_le hE₁ φ ρ
      have hd2 := depth_pktTranslate_le hE₂ φ ρ
      have h8mS : 8 * (B ^ m * S) ≤ B ^ (m + 3) * S := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right S h8m
      have hstep : B ^ e₁ * sBit + 3 ≤ B ^ (m + 3) * sBit := by
        have hpos : 1 ≤ B ^ m * sBit := p2_le_mul_pow hB hsBit
        have := Nat.mul_le_mul_right sBit he1m
        have := Nat.mul_le_mul_right sBit h8m
        rw [Nat.mul_assoc] at this; omega
      exact ⟨(pkt_congr_neg h21 (by omega) (by omega)).steps_le hstep,
             (pkt_congr_neg h12 (by omega) (by omega)).steps_le hstep⟩
  | and φ ψ ih1 ih2 =>
      obtain ⟨d₁, e₁, h₁⟩ := ih1
      obtain ⟨d₂, e₂, h₂⟩ := ih2
      exact ⟨max (max d₁ d₂) (max φ.qdepth ψ.qdepth) + 1,
        max (max e₁ e₂) (max (pktSizeExp φ) (pktSizeExp ψ)) + 4,
        pkt_env_congr_bin true φ ψ d₁ e₁ d₂ e₂ h₁ h₂⟩
  | or φ ψ ih1 ih2 =>
      obtain ⟨d₁, e₁, h₁⟩ := ih1
      obtain ⟨d₂, e₂, h₂⟩ := ih2
      exact ⟨max (max d₁ d₂) (max φ.qdepth ψ.qdepth) + 1,
        max (max e₁ e₂) (max (pktSizeExp φ) (pktSizeExp ψ)) + 4,
        pkt_env_congr_bin false φ ψ d₁ e₁ d₂ e₂ h₁ h₂⟩
  | bAll x b φ ih =>
      obtain ⟨d₁, e₁, h₁⟩ := ih
      exact ⟨_, _, pkt_env_congr_quant true x b φ d₁ e₁ h₁⟩
  | bEx x b φ ih =>
      obtain ⟨d₁, e₁, h₁⟩ := ih
      exact ⟨_, _, pkt_env_congr_quant false x b φ d₁ e₁ h₁⟩

/-- Compile a `Σ^B_0`-definable string function `F : SigmaB0StrDef` into a list of `PKTFormula N`
bits under `(ρ, E)`. -/
def pktStrOfDef {N : Nat} (ρ : Nat → Nat) (E : Nat → List (PKTFormula N))
    (F : SigmaB0StrDef) : List (PKTFormula N) :=
  (List.range (F.lenTerm.evalLen ρ (fun U => (E U).length))).map fun k =>
    pktTranslate (updateEnv ρ F.bitVar k) E F.bitForm

/-- Length of `pktStrOfDef ρ E F` equals `F.lenTerm.evalLen ρ (fun U => (E U).length)`. -/
@[simp] theorem pktStrOfDef_length {N : Nat} (ρ : Nat → Nat) (E : Nat → List (PKTFormula N))
    (F : SigmaB0StrDef) :
    (pktStrOfDef ρ E F).length = F.lenTerm.evalLen ρ (fun U => (E U).length) := by
  simp [pktStrOfDef]

/-- Updating `ρ` strictly above `F.maxVar` leaves `pktStrOfDef` unchanged. -/
theorem pktStrOfDef_update_above {N : Nat} (F : SigmaB0StrDef) (ρ : Nat → Nat)
    (E : Nat → List (PKTFormula N)) (x v : Nat) (hx : F.maxVar < x) :
    pktStrOfDef (updateEnv ρ x v) E F = pktStrOfDef ρ E F := by
  have hlen : F.lenTerm.evalLen (updateEnv ρ x v) (fun U => (E U).length) =
      F.lenTerm.evalLen ρ (fun U => (E U).length) :=
    evalLen_update_above F.lenTerm ρ _ x v (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hx)
  dsimp only [pktStrOfDef]; rw [hlen]
  apply List.map_congr_left; intro k _
  have hne : x ≠ F.bitVar :=
    Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hx)
  refine pktTranslate_congr_env E F.bitForm _ _ fun z hz => ?_
  by_cases hzb : z = F.bitVar
  · subst hzb; simp
  · have hzx : z ≠ x :=
      Nat.ne_of_lt (Nat.lt_of_le_of_lt hz
        (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hx))
    simp [updateEnv, hzb, hzx]

/-- Boundedness of `pktStrOfDef ρ E F`. -/
theorem pktStrOfDef_bounded {N B D S : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) (F : SigmaB0StrDef)
    (hρ : ∀ x, ρ x ≤ B) (hE : PKTEnvBounded B D S E) :
    (pktStrOfDef ρ E F).length ≤ B ^ F.lenTerm.polyExp ∧
    ∀ f ∈ pktStrOfDef ρ E F,
      f.depth ≤ D + F.bitForm.qdepth ∧
      f.size ≤ B ^ (F.lenTerm.polyExp * pktSizeExp F.bitForm) * S := by
  let B' := B ^ F.lenTerm.polyExp
  have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B
  have hB'2 : 2 ≤ B' := Nat.le_trans hB hBB'
  have hlen : F.lenTerm.evalLen ρ (fun U => (E U).length) ≤ B' :=
    NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 F.lenTerm
  refine ⟨by rw [pktStrOfDef_length]; exact hlen, fun f hf => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
  have hklt : k < F.lenTerm.evalLen ρ (fun U => (E U).length) := List.mem_range.mp hk
  have hρ' : ∀ y, updateEnv ρ F.bitVar k y ≤ B' := fun y => by
    by_cases hy : y = F.bitVar
    · subst hy; rw [updateEnv_same]; omega
    · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
  have hsz := size_pktTranslate_le F.bitForm B' D S hB'2 hS (updateEnv ρ F.bitVar k) E hρ'
    (hE.mono hBB' (Nat.le_refl D) (Nat.le_refl S))
  rw [show B' ^ pktSizeExp F.bitForm = B ^ (F.lenTerm.polyExp * pktSizeExp F.bitForm) by
    dsimp only [B']; rw [← Nat.pow_mul]] at hsz
  exact ⟨depth_pktTranslate_le hE F.bitForm _, hsz⟩

private theorem pktEnvBounded_update_strDef {N B D S : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) (Y : Nat) (F : SigmaB0StrDef)
    (hρ : ∀ x, ρ x ≤ B) (hE : PKTEnvBounded B D S E) :
    PKTEnvBounded (B ^ F.lenTerm.polyExp) (D + F.bitForm.qdepth)
      (B ^ (F.lenTerm.polyExp * pktSizeExp F.bitForm) * S)
      (updateEnv E Y (pktStrOfDef ρ E F)) := by
  obtain ⟨hGL, hGB⟩ := pktStrOfDef_bounded hB hS ρ E F hρ hE
  have hBB' : B ≤ B ^ F.lenTerm.polyExp := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B
  exact pktEnvBounded_update
    (hE.mono hBB' (Nat.le_add_right D _) (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega))))
    Y _ hGL hGB

private theorem pkt_substStrRaw_atom {N : Nat} {B S d w : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    {f₁ f₂ : PKTFormula N} (heq : f₁ = f₂) (hdp : f₂.depth = 0) (hsz : f₂.size = 1)
    (hw : B ^ 2 * S + 16 ≤ w) :
    PKTDerives ([] : CNF N) [] d w ⟨[f₁], [f₂]⟩ (B ^ 2) ∧
    PKTDerives ([] : CNF N) [] d w ⟨[f₂], [f₁]⟩ (B ^ 2) := by
  subst heq
  have hS1 : 1 ≤ B ^ 2 * S := p2_le_mul_pow hB hS
  have hd0 : f₁.depth ≤ d := by rw [hdp]; exact Nat.zero_le _
  have hw0 : 2 * f₁.size + 1 ≤ w := by rw [hsz]; omega
  have hax := PKTDerives.axRaw f₁ (cnf := ([] : CNF N)) (avail := []) (d := d) (w := w) hd0 hw0
  have h1le : 1 ≤ B ^ 2 := p2_pow_pos hB
  exact ⟨hax.steps_le h1le, hax.steps_le h1le⟩

private theorem pkt_substStrRaw_sz2 {N : Nat} {B D S eF m : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    {ρ : Nat → Nat} {E : Nat → List (PKTFormula N)} {Y : Nat} {F : SigmaB0StrDef} (ψ : SigmaB0Form)
    (hρ : ∀ x, ρ x ≤ B) (hE' : PKTEnvBounded (B ^ F.lenTerm.polyExp) (D + F.bitForm.qdepth) (B ^ eF * S)
      (updateEnv E Y (pktStrOfDef ρ E F)))
    (hle : F.lenTerm.polyExp * pktSizeExp ψ + eF ≤ m) :
    (pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) ψ).size ≤ B ^ m * S := by
  have hBB' : B ≤ B ^ F.lenTerm.polyExp := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B
  have h := size_pktTranslate_le ψ (B ^ F.lenTerm.polyExp) (D + F.bitForm.qdepth) (B ^ eF * S)
    (Nat.le_trans hB hBB') (p2_le_mul_pow hB hS) ρ _ (fun y => Nat.le_trans (hρ y) hBB') hE'
  rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add] at h
  exact Nat.le_trans h (p2_mul_pow_le hB hle)

private abbrev PKTSubstStrRawStmt (Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form)
    (dC eC : Nat) : Prop :=
  ∀ (N B D S d w : Nat), 2 ≤ B → 1 ≤ S →
    ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
      (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E → φ.boundVarsGe (F.maxVar + 1) →
      D + dC ≤ d → B ^ eC * S + 16 ≤ w →
      PKTDerives ([] : CNF N) [] d w
        ⟨[pktTranslate ρ E (φ.substStrRaw Y F)],
         [pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) φ]⟩ (B ^ eC) ∧
      PKTDerives ([] : CNF N) [] d w
        ⟨[pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) φ],
         [pktTranslate ρ E (φ.substStrRaw Y F)]⟩ (B ^ eC)

private theorem pkt_subst_bin_dp {d₁ d₂ q1s q2s qf q1 q2 a1 a2 b1 b2 D d : Nat}
    (hd : D + (max (max d₁ d₂) (max (max q1s q2s) (qf + max q1 q2)) + 1) ≤ d)
    (ha1 : a1 ≤ D + q1s) (ha2 : a2 ≤ D + q2s) (hb1 : b1 ≤ D + qf + q1) (hb2 : b2 ≤ D + qf + q2) :
    max 0 (max (max a1 a2) (max b1 b2) + 1) ≤ d ∧
    max 0 (max (max b1 b2) (max a1 a2) + 1) ≤ d := ⟨by omega, by omega⟩

private theorem pkt_substStrRaw_bin (isAnd : Bool) (Y : Nat) (F : SigmaB0StrDef) (φ ψ : SigmaB0Form)
    (d₁ e₁ d₂ e₂ : Nat)
    (h₁ : PKTSubstStrRawStmt Y F φ d₁ e₁) (h₂ : PKTSubstStrRawStmt Y F ψ d₂ e₂) :
    PKTSubstStrRawStmt Y F (cond isAnd (.and φ ψ) (.or φ ψ))
      (max (max d₁ d₂) (max (max (φ.substStrRaw Y F).qdepth (ψ.substStrRaw Y F).qdepth)
        (F.bitForm.qdepth + max φ.qdepth ψ.qdepth)) + 1)
      (max (max e₁ e₂) (max (max (pktSizeExp (φ.substStrRaw Y F)) (pktSizeExp (ψ.substStrRaw Y F)))
        (F.lenTerm.polyExp * max (pktSizeExp φ) (pktSizeExp ψ) +
          F.lenTerm.polyExp * pktSizeExp F.bitForm)) + 4) := by
  intro N B D S d w hB hS ρ E hρ hE hbv hd hw
  have hbv1 : φ.boundVarsGe (F.maxVar + 1) := by cases isAnd <;> exact hbv.1
  have hbv2 : ψ.boundVarsGe (F.maxVar + 1) := by cases isAnd <;> exact hbv.2
  let eF := F.lenTerm.polyExp * pktSizeExp F.bitForm
  let m := max (max e₁ e₂) (max (max (pktSizeExp (φ.substStrRaw Y F)) (pktSizeExp (ψ.substStrRaw Y F)))
    (F.lenTerm.polyExp * max (pktSizeExp φ) (pktSizeExp ψ) + eF))
  change D + (max (max d₁ d₂) (max (max (φ.substStrRaw Y F).qdepth (ψ.substStrRaw Y F).qdepth)
    (F.bitForm.qdepth + max φ.qdepth ψ.qdepth)) + 1) ≤ d at hd
  change B ^ (m + 4) * S + 16 ≤ w at hw
  have h16 := pow4_ge_16 hB
  have h16m : 16 * B ^ m ≤ B ^ (m + 4) := pow_mul_factor_le hB (Nat.le_refl m) (Nat.le_refl _) h16
  have hw1 : B ^ e₁ * S + 16 ≤ w := by
    have := p2_mul_pow_le (S := S) hB (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      (Nat.le_add_right m 4))
    omega
  have hw2 : B ^ e₂ * S + 16 ≤ w := by
    have := p2_mul_pow_le (S := S) hB (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      (Nat.le_add_right m 4))
    omega
  obtain ⟨hφ12, hφ21⟩ := h₁ N B D S d w hB hS ρ E hρ hE hbv1 (by omega) hw1
  obtain ⟨hψ12, hψ21⟩ := h₂ N B D S d w hB hS ρ E hρ hE hbv2 (by omega) hw2
  have hE' := pktEnvBounded_update_strDef hB hS ρ E Y F hρ hE
  have hmφ2 : F.lenTerm.polyExp * pktSizeExp φ + eF ≤ m :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)) _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hmψ2 : F.lenTerm.polyExp * pktSizeExp ψ + eF ≤ m :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)) _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hszφ1 := Nat.le_trans (size_pktTranslate_le _ B D S hB hS ρ E hρ hE)
    (p2_mul_pow_le (b := m) hB (Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
  have hszψ1 := Nat.le_trans (size_pktTranslate_le _ B D S hB hS ρ E hρ hE)
    (p2_mul_pow_le (b := m) hB (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
  have hszφ2 := pkt_substStrRaw_sz2 hB hS φ hρ hE' hmφ2
  have hszψ2 := pkt_substStrRaw_sz2 hB hS ψ hρ hE' hmψ2
  have hdφ1 := depth_pktTranslate_le hE (φ.substStrRaw Y F) ρ
  have hdψ1 := depth_pktTranslate_le hE (ψ.substStrRaw Y F) ρ
  have hdφ2 := depth_pktTranslate_le hE' φ ρ
  have hdψ2 := depth_pktTranslate_le hE' ψ ρ
  have hstep : B ^ m + B ^ m + 3 ≤ B ^ (m + 4) := by
    have hpos : 1 ≤ B ^ m := p2_pow_pos hB; omega
  have hφ12' := hφ12.steps_le (p2_pow_le (b := m) hB (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
  have hφ21' := hφ21.steps_le (p2_pow_le (b := m) hB (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
  have hψ12' := hψ12.steps_le (p2_pow_le (b := m) hB (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
  have hψ21' := hψ21.steps_le (p2_pow_le (b := m) hB (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
  have h16mS : 16 * (B ^ m * S) ≤ B ^ (m + 4) * S := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right S h16m
  have hw_bnd : PKTFormula.size.sumSize ([] : List (PKTFormula N)) + 16 * (B ^ m * S) + 16 ≤ w := by
    dsimp only [PKTFormula.size.sumSize]; omega
  have hwA := pkt_congr_bin_sz hw_bnd hszφ1 hszψ1 hszφ2 hszψ2
  have hwB := pkt_congr_bin_sz hw_bnd hszφ2 hszψ2 hszφ1 hszψ1
  have hdAB := pkt_subst_bin_dp hd hdφ1 hdψ1 hdφ2 hdψ2
  cases isAnd with
  | true =>
      dsimp only [cond, SigmaB0Form.substStrRaw, pktTranslate]
      exact ⟨(pkt_congr_and2 hφ12' hψ12' hdAB.1 hwA).steps_le hstep,
             (pkt_congr_and2 hφ21' hψ21' hdAB.2 hwB).steps_le hstep⟩
  | false =>
      dsimp only [cond, SigmaB0Form.substStrRaw, pktTranslate]
      exact ⟨(pkt_congr_or2 hφ12' hψ12' hdAB.1 hwA).steps_le hstep,
             (pkt_congr_or2 hφ21' hψ21' hdAB.2 hwB).steps_le hstep⟩

private theorem pkt_substStrRaw_quant (isAll : Bool) (Y : Nat) (F : SigmaB0StrDef) (x : Nat) (b : NumTerm)
    (φ : SigmaB0Form) (d₁ e₁ : Nat) (h₁ : PKTSubstStrRawStmt Y F φ d₁ e₁)
    (hupd : ∀ {N : Nat} (ρ' : Nat → Nat) (E' : Nat → List (PKTFormula N)) (x' k' : Nat),
      F.maxVar < x' → pktStrOfDef (updateEnv ρ' x' k') E' F = pktStrOfDef ρ' E' F) :
    PKTSubstStrRawStmt Y F (cond isAll (.bAll x b φ) (.bEx x b φ))
      (max d₁ (max (φ.substStrRaw Y F).qdepth (F.bitForm.qdepth + φ.qdepth)) + 1)
      ((b.substStrLen Y F.lenTerm).polyExp *
        (max e₁ (max (pktSizeExp (φ.substStrRaw Y F))
          (F.lenTerm.polyExp * pktSizeExp φ + F.lenTerm.polyExp * pktSizeExp F.bitForm)) + 1) + 4) := by
  intro N B D S d w hB hS ρ E hρ hE hbv hd hw
  have hbx : F.maxVar + 1 ≤ x := by cases isAll <;> exact hbv.1
  have hbvφ : φ.boundVarsGe (F.maxVar + 1) := by cases isAll <;> exact hbv.2
  let eF := F.lenTerm.polyExp * pktSizeExp F.bitForm
  let eb := (b.substStrLen Y F.lenTerm).polyExp
  let eS := max e₁ (max (pktSizeExp (φ.substStrRaw Y F)) (F.lenTerm.polyExp * pktSizeExp φ + eF))
  let eOut := eb * (eS + 1) + 4
  change D + (max d₁ (max (φ.substStrRaw Y F).qdepth (F.bitForm.qdepth + φ.qdepth)) + 1) ≤ d at hd
  change B ^ eOut * S + 16 ≤ w at hw
  have hL := fun_len_update E Y (pktStrOfDef ρ E F)
  rw [pktStrOfDef_length] at hL
  have hb_eq : (b.substStrLen Y F.lenTerm).evalLen ρ (fun U => (E U).length) =
      b.evalLen ρ (fun U => (updateEnv E Y (pktStrOfDef ρ E F) U).length) := by
    rw [hL, NumTerm.evalLen_substStrLen]
  let m := (b.substStrLen Y F.lenTerm).evalLen ρ (fun U => (E U).length)
  let B' := B ^ eb
  have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt (b.substStrLen Y F.lenTerm).polyExp_pos) B
  have hB'2 : 2 ≤ B' := Nat.le_trans hB hBB'
  have hm : m ≤ B' := NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 _
  have hE1' := hE.mono hBB' (Nat.le_refl D) (Nat.le_refl S)
  have hE2' := pktEnvBounded_update_strDef hB'2 hS ρ E Y F (fun y => Nat.le_trans (hρ y) hBB') hE1'
  have h16 := pow4_ge_16 hB
  have hpow_B' : B' ^ eS * B' * B ^ 4 = B ^ eOut := by
    dsimp only [B', eOut]; rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, Nat.mul_add, Nat.mul_one]
  have hposBM : 1 ≤ B' ^ eS * B' := Nat.mul_pos (p2_pow_pos hB'2) (by omega)
  have hw_sub : B' ^ e₁ * S + 16 ≤ w := by
    have h1' : B' ^ e₁ ≤ B' ^ eS * B' :=
      Nat.le_trans (p2_pow_le hB'2 (Nat.le_max_left _ _)) (Nat.le_mul_of_pos_right _ (by omega))
    have h2' : B' ^ eS * B' ≤ B ^ eOut := by rw [← hpow_B']; exact Nat.le_mul_of_pos_right _ (by omega)
    have := Nat.mul_le_mul_right S (Nat.le_trans h1' h2'); omega
  let fs₁ := (List.range m).map fun k => pktTranslate (updateEnv ρ x k) E (φ.substStrRaw Y F)
  let fs₂ := (List.range m).map fun k =>
    pktTranslate (updateEnv ρ x k) (updateEnv E Y (pktStrOfDef ρ E F)) φ
  have hρ_upd : ∀ k < m, ∀ y, updateEnv ρ x k y ≤ B' := fun k hk y => by
    by_cases hy : y = x
    · subst hy; rw [updateEnv_same]; omega
    · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
  have hsum_bnd : ∀ (fs : List (PKTFormula N)), fs.length = m →
      (∀ g ∈ fs, g.size ≤ B' ^ eS * S) → PKTFormula.size.sumSize fs ≤ B' ^ eS * B' * S := by
    intro fs hlen hsz
    calc PKTFormula.size.sumSize fs ≤ fs.length * (B' ^ eS * S) := PKTFormula.sumSize_le_length_mul _ fs hsz
      _ ≤ B' * (B' ^ eS * S) := by rw [hlen]; exact Nat.mul_le_mul_right _ hm
      _ = B' ^ eS * B' * S := by rw [← Nat.mul_assoc, Nat.mul_comm B']
  have hsum1 : PKTFormula.size.sumSize fs₁ ≤ B' ^ eS * B' * S :=
    hsum_bnd fs₁ (by simp [fs₁]) (fun g hg => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      exact Nat.le_trans (size_pktTranslate_le _ B' D S hB'2 hS _ E
        (hρ_upd k (List.mem_range.mp hk)) hE1') (p2_mul_pow_le hB'2 (by dsimp only [eS]; omega)))
  have hsum2 : PKTFormula.size.sumSize fs₂ ≤ B' ^ eS * B' * S :=
    hsum_bnd fs₂ (by simp [fs₂]) (fun g hg => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      have hstr := hupd ρ E x k (by omega)
      rw [← hstr]
      exact pkt_substStrRaw_sz2 (m := eS) hB'2 hS φ (hρ_upd k (List.mem_range.mp hk))
        (by rwa [hstr]) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hsum_tot : PKTFormula.size.sumSize fs₁ + PKTFormula.size.sumSize fs₂ + 4 ≤ B ^ eOut * S := by
    rw [← hpow_B']
    have hpos : 1 ≤ B' ^ eS * B' * S := Nat.mul_pos hposBM hS
    calc PKTFormula.size.sumSize fs₁ + PKTFormula.size.sumSize fs₂ + 4
          ≤ 16 * (B' ^ eS * B' * S) := by omega
      _ ≤ B ^ 4 * (B' ^ eS * B' * S) := Nat.mul_le_mul_right _ h16
      _ = B' ^ eS * B' * B ^ 4 * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 4) (B' ^ eS * B')]
  have hd_fs1 : PKTFormula.depth.maxDepth fs₁ ≤ D + (φ.substStrRaw Y F).qdepth := by
    rw [PKTFormula.maxDepth_le_iff]; intro g hg
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg; exact depth_pktTranslate_le hE _ _
  have hd_fs2 : PKTFormula.depth.maxDepth fs₂ ≤ D + F.bitForm.qdepth + φ.qdepth := by
    rw [PKTFormula.maxDepth_le_iff]; intro g hg
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg; exact depth_pktTranslate_le hE2' _ _
  have hstep : (B' ^ e₁ + 1) * m + 1 ≤ B ^ eOut := by
    have h1' : B' ^ e₁ ≤ B' ^ eS := p2_pow_le hB'2 (Nat.le_max_left _ _)
    have hposS := p2_pow_pos (k := eS) hB'2
    have h2' : (B' ^ e₁ + 1) * m ≤ 2 * B' ^ eS * B' := Nat.mul_le_mul (by omega) hm
    rw [← hpow_B']
    calc (B' ^ e₁ + 1) * m + 1
          ≤ 16 * (B' ^ eS * B') := by rw [Nat.mul_assoc] at h2'; omega
      _ ≤ B ^ 4 * (B' ^ eS * B') := Nat.mul_le_mul_right _ h16
      _ = B' ^ eS * B' * B ^ 4 := by rw [Nat.mul_comm]
  have hlen_fs : fs₁.length = fs₂.length := by simp [fs₁, fs₂]
  have hlen_m : fs₁.length = m := by simp [fs₁]
  have hpt : ∀ k < m,
      PKTDerives ([] : CNF N) [] d w
        ⟨[pktTranslate (updateEnv ρ x k) E (φ.substStrRaw Y F)],
         [pktTranslate (updateEnv ρ x k) (updateEnv E Y (pktStrOfDef ρ E F)) φ]⟩ (B' ^ e₁) ∧
      PKTDerives ([] : CNF N) [] d w
        ⟨[pktTranslate (updateEnv ρ x k) (updateEnv E Y (pktStrOfDef ρ E F)) φ],
         [pktTranslate (updateEnv ρ x k) E (φ.substStrRaw Y F)]⟩ (B' ^ e₁) := fun k hk => by
    have hr := h₁ N B' D S d w hB'2 hS (updateEnv ρ x k) E (hρ_upd k hk) hE1' hbvφ (by omega) hw_sub
    rwa [hupd ρ E x k (by omega)] at hr
  have hd_q1 : max (PKTFormula.depth.maxDepth ([] : List (PKTFormula N)))
      (max (PKTFormula.depth.maxDepth fs₁) (PKTFormula.depth.maxDepth fs₂) + 1) ≤ d := by
    dsimp only [PKTFormula.depth.maxDepth]; exact Nat.max_le.mpr ⟨Nat.zero_le d, by omega⟩
  have hd_q2 : max (PKTFormula.depth.maxDepth ([] : List (PKTFormula N)))
      (max (PKTFormula.depth.maxDepth fs₂) (PKTFormula.depth.maxDepth fs₁) + 1) ≤ d :=
    Nat.max_comm (PKTFormula.depth.maxDepth fs₁) (PKTFormula.depth.maxDepth fs₂) ▸ hd_q1
  have hw_q1 : PKTFormula.size.sumSize ([] : List (PKTFormula N)) +
      PKTFormula.size.sumSize fs₁ + PKTFormula.size.sumSize fs₂ + 4 ≤ w := by
    dsimp only [PKTFormula.size.sumSize]; omega
  have hw_q2 : PKTFormula.size.sumSize ([] : List (PKTFormula N)) +
      PKTFormula.size.sumSize fs₂ + PKTFormula.size.sumSize fs₁ + 4 ≤ w := by
    dsimp only [PKTFormula.size.sumSize] at hw_q1 ⊢; omega
  have hf12 : ∀ k (hk : k < fs₁.length),
      PKTDerives ([] : CNF N) [] d w ⟨[fs₁[k]'hk], [fs₂[k]'(by omega)]⟩ (B' ^ e₁) := fun k hk => by
    have hkf : k < m := by dsimp only [fs₁] at hk; rwa [List.length_map, List.length_range] at hk
    simp only [fs₁, fs₂, List.getElem_map, List.getElem_range]
    exact (hpt k hkf).1
  have hf21 : ∀ k (hk : k < fs₂.length),
      PKTDerives ([] : CNF N) [] d w ⟨[fs₂[k]'hk], [fs₁[k]'(by omega)]⟩ (B' ^ e₁) := fun k hk => by
    have hkf : k < m := by dsimp only [fs₂] at hk; rwa [List.length_map, List.length_range] at hk
    simp only [fs₁, fs₂, List.getElem_map, List.getElem_range]
    exact (hpt k hkf).2
  cases isAll with
  | true =>
      dsimp only [cond, SigmaB0Form.substStrRaw, pktTranslate]; rw [← hb_eq]
      exact ⟨(pkt_congr_andList hlen_fs hf12 hd_q1 hw_q1).steps_le (by rw [hlen_m]; exact hstep),
             (pkt_congr_andList hlen_fs.symm hf21 hd_q2 hw_q2).steps_le (by rw [← hlen_fs, hlen_m]; exact hstep)⟩
  | false =>
      dsimp only [cond, SigmaB0Form.substStrRaw, pktTranslate]; rw [← hb_eq]
      exact ⟨(pkt_congr_orList hlen_fs hf12 hd_q1 hw_q1).steps_le (by rw [hlen_m]; exact hstep),
             (pkt_congr_orList hlen_fs.symm hf21 hd_q2 hw_q2).steps_le (by rw [← hlen_fs, hlen_m]; exact hstep)⟩

private theorem pkt_substStrRaw_equiv (Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form) :
    ∃ (dC eC : Nat), ∀ (N B D S d w : Nat),
      2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) →
        PKTEnvBounded B D S E →
        φ.boundVarsGe (F.maxVar + 1) →
        D + dC ≤ d →
        B ^ eC * S + 16 ≤ w →
        PKTDerives ([] : CNF N) [] d w
          ⟨[pktTranslate ρ E (φ.substStrRaw Y F)],
           [pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) φ]⟩ (B ^ eC) ∧
        PKTDerives ([] : CNF N) [] d w
          ⟨[pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) φ],
           [pktTranslate ρ E (φ.substStrRaw Y F)]⟩ (B ^ eC) := by
  let eF := F.lenTerm.polyExp * pktSizeExp F.bitForm
  induction φ with
  | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ =>
      refine ⟨0, 2, fun N B D S d w hB hS ρ E _ _ _ _ hw => ?_⟩
      have hL := fun_len_update E Y (pktStrOfDef ρ E F)
      rw [pktStrOfDef_length] at hL
      exact pkt_substStrRaw_atom hB hS
        (by simp only [SigmaB0Form.substStrRaw, pktTranslate, hL, NumTerm.evalLen_substStrLen])
        rfl rfl hw
  | const b =>
      refine ⟨0, 2, fun N B D S d w hB hS _ _ _ _ _ _ hw => ?_⟩
      exact pkt_substStrRaw_atom hB hS rfl rfl rfl hw
  | mem t Z =>
      let eM := max (t.substStrLen Y F.lenTerm).polyExp F.lenTerm.polyExp
      let eBit := eM * pktSizeExp F.bitForm + 3
      refine ⟨F.bitForm.qdepth + 1, eBit, fun N B D S d w hB hS ρ E hρ hE _ hd hw => ?_⟩
      have hL := fun_len_update E Y (pktStrOfDef ρ E F)
      rw [pktStrOfDef_length] at hL
      have ht : (t.substStrLen Y F.lenTerm).evalLen ρ (fun U => (E U).length) =
          t.evalLen ρ (fun U => (updateEnv E Y (pktStrOfDef ρ E F) U).length) := by
        rw [hL, NumTerm.evalLen_substStrLen]
      have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
      dsimp only [SigmaB0Form.substStrRaw]
      by_cases hZY : Z = Y
      · subst hZY
        simp only [↓reduceIte, pktTranslate, updateEnv_same, ← ht, pktTranslate_substNum]
        let idx := (t.substStrLen Z F.lenTerm).evalLen ρ (fun U => (E U).length)
        let m := F.lenTerm.evalLen ρ (fun U => (E U).length)
        let ψ := pktTranslate (updateEnv ρ F.bitVar idx) E F.bitForm
        have hB' : B ≤ B ^ eM :=
          Nat.le_self_pow (by have := F.lenTerm.polyExp_pos; dsimp only [eM]; omega) B
        have hidx_le : idx ≤ B ^ eM :=
          Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 _)
            (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
        have hρ' : ∀ y, updateEnv ρ F.bitVar idx y ≤ B ^ eM := fun y => by
          by_cases hy : y = F.bitVar
          · subst hy; rw [updateEnv_same]; exact hidx_le
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hB'
        have hszψ : ψ.size ≤ B ^ (eM * pktSizeExp F.bitForm) * S := by
          have h := size_pktTranslate_le F.bitForm (B ^ eM) D S
            (Nat.le_trans hB hB') hS _ E hρ' (hE.mono hB' (Nat.le_refl D) (Nat.le_refl S))
          rwa [← Nat.pow_mul] at h
        have h8S : 8 * (B ^ (eM * pktSizeExp F.bitForm) * S) ≤ B ^ eBit * S := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right S (pow_mul_factor_le hB (Nat.le_refl _) (Nat.le_refl _) h8)
        have hdψ : ψ.depth ≤ D + F.bitForm.qdepth := depth_pktTranslate_le hE F.bitForm _
        have h8le : 8 ≤ B ^ eBit :=
          Nat.le_trans h8 (Nat.pow_le_pow_right (by omega) (by dsimp only [eBit]; omega))
        change PKTDerives ([] : CNF N) [] d w
          ⟨[.andList [.const (decide (idx < m)), ψ]], [(pktStrOfDef ρ E F).getD idx (.const false)]⟩ _ ∧
          PKTDerives ([] : CNF N) [] d w
          ⟨[(pktStrOfDef ρ E F).getD idx (.const false)], [.andList [.const (decide (idx < m)), ψ]]⟩ _
        by_cases hlt : idx < m
        · have hget : (pktStrOfDef ρ E F).getD idx (.const false) = ψ := by
            dsimp only [pktStrOfDef]
            have hlt' : idx < ((List.range (F.lenTerm.evalLen ρ (fun U => (E U).length))).map fun k =>
                pktTranslate (updateEnv ρ F.bitVar k) E F.bitForm).length := by
              simp only [List.length_map, List.length_range]; exact hlt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some,
              List.getElem_map, List.getElem_range]
          rw [decide_eq_true hlt, hget]
          have hax := PKTDerives.axRaw ψ (cnf := ([] : CNF N)) (avail := []) (d := d) (w := w)
            (by vpkt_depth) (by vpkt_size)
          have ht1 : PKTDerives ([] : CNF N) [] d w ⟨[ψ], [.const true]⟩ 2 :=
            PKTDerives.constTrueR List.mem_cons_self (by vpkt_depth) (by vpkt_size)
          exact ⟨(PKTDerives.andL 1 [.const true, ψ] (Nat.lt_succ_self 1) hax
              (by vpkt_depth) (by vpkt_size)).steps_le (by omega),
            (pkt_andR2 ht1 hax (by vpkt_depth) (by vpkt_size)).steps_le (by omega)⟩
        · have hget : (pktStrOfDef ρ E F).getD idx (.const false) = .const false :=
            getD_eq_none_of_ge (by simp [pktStrOfDef]; omega)
          rw [decide_eq_false hlt, hget]
          have hf : PKTDerives ([] : CNF N) [] d w ⟨[.const false], [.const false]⟩ 2 :=
            PKTDerives.constFalseL List.mem_cons_self (by vpkt_depth) (by vpkt_size)
          exact ⟨(PKTDerives.andL 0 [.const false, ψ] (Nat.zero_lt_succ 1) hf
              (by vpkt_depth) (by vpkt_size)).steps_le (by omega),
            (PKTDerives.constFalseL List.mem_cons_self (by vpkt_depth) (by vpkt_size)).steps_le (by omega)⟩
      · simp only [hZY, ↓reduceIte, pktTranslate, updateEnv_ne _ _ hZY, ← ht]
        let k := (t.substStrLen Y F.lenTerm).evalLen ρ (fun U => (E U).length)
        let f := (E Z).getD k (.const false)
        have hf : f.depth ≤ D ∧ f.size ≤ S := by
          dsimp only [f]
          by_cases hk : k < (E Z).length
          · exact hE.2 Z _ (getD_mem_of_lt hk)
          · rw [getD_eq_none_of_ge (Nat.not_lt.mp hk)]; exact ⟨Nat.zero_le _, hS⟩
        have h8S : 8 * S ≤ B ^ eBit * S :=
          Nat.mul_le_mul_right S (Nat.le_trans h8 (Nat.pow_le_pow_right (by omega) (by dsimp only [eBit]; omega)))
        have hax := PKTDerives.axRaw f (cnf := ([] : CNF N)) (avail := []) (d := d) (w := w)
          (by omega) (by omega)
        exact ⟨hax.steps_le (Nat.pow_pos (by omega)), hax.steps_le (Nat.pow_pos (by omega))⟩
  | neg φ ih =>
      obtain ⟨d₁, e₁, h₁⟩ := ih
      let m := max e₁ (max (pktSizeExp (φ.substStrRaw Y F)) (F.lenTerm.polyExp * pktSizeExp φ + eF))
      refine ⟨max d₁ (max (φ.substStrRaw Y F).qdepth (F.bitForm.qdepth + φ.qdepth)), m + 3,
        fun N B D S d w hB hS ρ E hρ hE hbv hd hw => ?_⟩
      have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
      have h8m : 8 * B ^ m ≤ B ^ (m + 3) := pow_mul_factor_le hB (Nat.le_refl m) (Nat.le_refl _) h8
      have hpow : ∀ k, k ≤ m → B ^ k ≤ B ^ m := fun k hk => Nat.pow_le_pow_right (by omega) hk
      have h8mS : 8 * (B ^ m * S) ≤ B ^ (m + 3) * S := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right S h8m
      have hw1 : B ^ e₁ * S + 16 ≤ w := by
        have := Nat.mul_le_mul_right S (hpow e₁ (by dsimp only [m]; omega)); omega
      obtain ⟨h12, h21⟩ := h₁ N B D S d w hB hS ρ E hρ hE hbv (by omega) hw1
      have hE' := pktEnvBounded_update_strDef hB hS ρ E Y F hρ hE
      let f₁ := pktTranslate ρ E (φ.substStrRaw Y F)
      let f₂ := pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) φ
      have hsz1 : f₁.size ≤ B ^ m * S :=
        Nat.le_trans (size_pktTranslate_le _ B D S hB hS ρ E hρ hE)
          (Nat.mul_le_mul_right S (hpow _ (by dsimp only [m]; omega)))
      have hsz2 : f₂.size ≤ B ^ m * S := pkt_substStrRaw_sz2 (m := m) hB hS φ hρ hE'
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      have hd1 : f₁.depth ≤ D + (φ.substStrRaw Y F).qdepth := depth_pktTranslate_le hE (φ.substStrRaw Y F) ρ
      have hd2 : f₂.depth ≤ D + F.bitForm.qdepth + φ.qdepth := depth_pktTranslate_le hE' φ ρ
      have hstep : B ^ e₁ + 3 ≤ B ^ (m + 3) := by
        have := hpow e₁ (by dsimp only [m]; omega)
        have hpos := p2_pow_pos (k := m) hB; omega
      have hdn' : max (PKTFormula.depth.maxDepth ([] : List (PKTFormula N))) (max f₁.depth f₂.depth) ≤ d := by
        dsimp only [PKTFormula.depth.maxDepth]; exact Nat.max_le.mpr ⟨Nat.zero_le d, by omega⟩
      have hdn : max (PKTFormula.depth.maxDepth ([] : List (PKTFormula N))) (max f₂.depth f₁.depth) ≤ d := by
        rw [Nat.max_comm f₂.depth]; exact hdn'
      have hws' : PKTFormula.size.sumSize ([] : List (PKTFormula N)) + f₁.size + f₂.size + 4 ≤ w := by
        dsimp only [PKTFormula.size.sumSize]; omega
      have hws : PKTFormula.size.sumSize ([] : List (PKTFormula N)) + f₂.size + f₁.size + 4 ≤ w := by
        dsimp only [PKTFormula.size.sumSize] at hws' ⊢; omega
      exact ⟨(pkt_congr_neg h21 hdn' hws').steps_le hstep,
             (pkt_congr_neg h12 hdn hws).steps_le hstep⟩
  | and φ ψ ih1 ih2 =>
      obtain ⟨d₁, e₁, h₁⟩ := ih1
      obtain ⟨d₂, e₂, h₂⟩ := ih2
      exact ⟨_, _, pkt_substStrRaw_bin true Y F φ ψ d₁ e₁ d₂ e₂ h₁ h₂⟩
  | or φ ψ ih1 ih2 =>
      obtain ⟨d₁, e₁, h₁⟩ := ih1
      obtain ⟨d₂, e₂, h₂⟩ := ih2
      exact ⟨_, _, pkt_substStrRaw_bin false Y F φ ψ d₁ e₁ d₂ e₂ h₁ h₂⟩
  | bAll x b φ ih =>
      obtain ⟨d₁, e₁, h₁⟩ := ih
      exact ⟨_, _, pkt_substStrRaw_quant true Y F x b φ d₁ e₁ h₁
        (fun ρ' E' x' k' hx => pktStrOfDef_update_above F ρ' E' x' k' hx)⟩
  | bEx x b φ ih =>
      obtain ⟨d₁, e₁, h₁⟩ := ih
      exact ⟨_, _, pkt_substStrRaw_quant false Y F x b φ d₁ e₁ h₁
        (fun ρ' E' x' k' hx => pktStrOfDef_update_above F ρ' E' x' k' hx)⟩

/-- `PKT` implication from capture-free string substitution `φ.substStr Y F` to semantic environment
update `updateEnv E Y (pktStrOfDef ρ E F)`. -/
theorem pkt_substStr_imp (Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form) :
    ∃ (dC eC : Nat), ∀ (N B D S d w : Nat),
      2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) →
        PKTEnvBounded B D S E →
        D + dC ≤ d →
        B ^ eC * S + 16 ≤ w →
        PKTDerives ([] : CNF N) [] d w
          ⟨[pktTranslate ρ E (φ.substStr Y F)],
           [pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) φ]⟩ (B ^ eC) := by
  let next := max φ.maxVar F.maxVar + 1
  let φ' := (φ.freshen id next).1
  obtain ⟨dC, eC, hC⟩ := pkt_substStrRaw_equiv Y F φ'
  refine ⟨dC, eC, fun N B D S d w hB hS ρ E hρ hE hd hw => ?_⟩
  have hbv : φ'.boundVarsGe (F.maxVar + 1) :=
    boundVarsGe_mono (by omega : F.maxVar + 1 ≤ next) _
      (φ.freshen_boundVarsGe id next)
  have h1 := (hC N B D S d w hB hS ρ E hρ hE hbv hd hw).1
  have hf : pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) φ' =
      pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) φ :=
    pktTranslate_freshen _ φ id next ρ ρ (fun _ _ => rfl) (fun y hy => by dsimp only [id, next]; omega)
  rwa [hf] at h1

end PKTPropositionalHelpers

/-! ## Section 3: Constant-Depth `PKT` Witness & Derivation of `NUMONES` -/

/-- Reverse prefix of the first `i` bit formulas of `xs`:
`xPrefix xs 0 = []` and `xPrefix xs (i + 1) = xs.getD i (.const false) :: xPrefix xs i`. -/
def xPrefix {N : Nat} (xs : List (PKTFormula N)) : Nat → List (PKTFormula N)
  | 0 => []
  | i + 1 => xs.getD i (.const false) :: xPrefix xs i

/-- Length of `xPrefix xs i` is `i`. -/
@[simp] theorem xPrefix_length {N : Nat} (xs : List (PKTFormula N)) :
    ∀ i : Nat, (xPrefix xs i).length = i
  | 0 => rfl
  | i + 1 => by simp only [xPrefix, List.length_cons, xPrefix_length xs i]

/-- Depth and size bounds on `xPrefix xs i`. -/
theorem xPrefix_bounds {N D S : Nat} (hS : 1 ≤ S) (xs : List (PKTFormula N))
    (hxs : ∀ f ∈ xs, f.depth ≤ D ∧ f.size ≤ S) :
    ∀ i : Nat,
      PKTFormula.depth.maxDepth (xPrefix xs i) ≤ D ∧
      PKTFormula.size.sumSize (xPrefix xs i) ≤ i * S
  | 0 => ⟨Nat.zero_le D, Nat.zero_le _⟩
  | i + 1 => by
      have ih := xPrefix_bounds hS xs hxs i
      have hget : (xs.getD i (.const false)).depth ≤ D ∧ (xs.getD i (.const false)).size ≤ S := by
        by_cases hi : i < xs.length
        · exact hxs _ (getD_mem_of_lt hi)
        · rw [getD_eq_none_of_ge (Nat.not_lt.mp hi)]; exact ⟨Nat.zero_le D, hS⟩
      simp only [xPrefix, PKTFormula.depth.maxDepth, PKTFormula.size.sumSize, Nat.add_mul, Nat.one_mul]
      exact ⟨by omega, by omega⟩

/-- Indices `c ≤ i` whose `b`-th binary bit is `1`. -/
def bitOneIndices (i b : Nat) : List Nat :=
  (List.range (i + 1)).filter fun c => c.testBit b

/-- Membership characterization for `bitOneIndices i b`. -/
theorem mem_bitOneIndices {i b c : Nat} :
    c ∈ bitOneIndices i b ↔ c ≤ i ∧ c.testBit b = true := by
  simp only [bitOneIndices, List.mem_filter, List.mem_range]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩

/-- Row `0` has no indices with bit `b` set (`bitOneIndices 0 b = []`). -/
@[simp] theorem bitOneIndices_zero (b : Nat) : bitOneIndices 0 b = [] := by
  simp [bitOneIndices, Nat.zero_testBit]

/-- Length bound `(bitOneIndices i b).length ≤ i + 1`. -/
theorem length_bitOneIndices_le (i b : Nat) : (bitOneIndices i b).length ≤ i + 1 :=
  Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])

/-- Constant-depth `PKT` formula computing bit `b` of `countOnesPrefix xs i`:
`⋁_{c ≤ i, c.testBit b = true} Ex_c(xPrefix xs i)`. -/
def numOnesBitPKT {N : Nat} (xs : List (PKTFormula N)) (i b : Nat) : PKTFormula N :=
  .orList ((bitOneIndices i b).map fun c => exFormula c (xPrefix xs i))

/-- Row `0` bit formula simplifies identically to `.orList []`. -/
@[simp] theorem numOnesBitPKT_zero {N : Nat} (xs : List (PKTFormula N)) (b : Nat) :
    numOnesBitPKT xs 0 b = .orList [] := by
  simp [numOnesBitPKT]

/-- Depth bound `(numOnesBitPKT xs i b).depth ≤ D + 3`. -/
theorem depth_numOnesBitPKT_le {N D S : Nat} (hS : 1 ≤ S) (xs : List (PKTFormula N))
    (hxs : ∀ f ∈ xs, f.depth ≤ D ∧ f.size ≤ S) (i b : Nat) :
    (numOnesBitPKT xs i b).depth ≤ D + 3 := by
  have hx := (xPrefix_bounds hS xs hxs i).1
  simp only [numOnesBitPKT, PKTFormula.depth]
  have hm : PKTFormula.depth.maxDepth
      ((bitOneIndices i b).map fun c => exFormula c (xPrefix xs i)) ≤ D + 2 := by
    rw [PKTFormula.maxDepth_le_iff]; intro g hg
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
    rw [depth_exFormula]; omega
  omega

/-- Size bound `(numOnesBitPKT xs i b).size ≤ 1 + (i + 1) * (4 + 2 * i * S)`. -/
theorem size_numOnesBitPKT_le {N D S : Nat} (hS : 1 ≤ S) (xs : List (PKTFormula N))
    (hxs : ∀ f ∈ xs, f.depth ≤ D ∧ f.size ≤ S) (i b : Nat) :
    (numOnesBitPKT xs i b).size ≤ 1 + (i + 1) * (4 + 2 * i * S) := by
  have hx := (xPrefix_bounds hS xs hxs i).2
  simp only [numOnesBitPKT, PKTFormula.size]
  have h1 := PKTFormula.sumSize_le_length_mul (4 + 2 * i * S)
    ((bitOneIndices i b).map fun c => exFormula c (xPrefix xs i)) (fun g hg => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
      rw [size_exFormula, Nat.mul_assoc]; omega)
  rw [List.length_map] at h1
  have h2 := Nat.mul_le_mul_right (4 + 2 * i * S) (length_bitOneIndices_le i b)
  omega

/-- Flattened `(nVal + 1) * wVal`-bit constant-depth `PKT` witness for `numOnesForm`. -/
def numOnesWitPKT {N : Nat} (xs : List (PKTFormula N)) (nVal wVal : Nat) :
    List (PKTFormula N) :=
  ((List.range (nVal + 1)).map fun i =>
    (List.range wVal).map fun b => numOnesBitPKT xs i b).flatten

private theorem flatten_map_fixed_len {α β : Type} (l : List α) (f : α → List β) (w : Nat)
    (hf : ∀ a ∈ l, (f a).length = w) :
    (l.map f).flatten.length = l.length * w := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        hf a List.mem_cons_self, ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)),
        Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem getElem?_flatten_map_range {β : Type} (n w : Nat) (f : Nat → List β)
    (hf : ∀ i < n, (f i).length = w) (i k : Nat) (hi : i < n) (hk : k < w) :
    GetElem?.getElem? ((List.range n).map f).flatten (i * w + k) = GetElem?.getElem? (f i) k := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil]
      have hlen : ((List.range n).map f).flatten.length = n * w := by
        rw [flatten_map_fixed_len (List.range n) f w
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

/-- Exact length of `numOnesWitPKT xs nVal wVal` is `(nVal + 1) * wVal`. -/
@[simp] theorem numOnesWitPKT_length {N : Nat} (xs : List (PKTFormula N)) (nVal wVal : Nat) :
    (numOnesWitPKT xs nVal wVal).length = (nVal + 1) * wVal := by
  dsimp only [numOnesWitPKT]
  rw [flatten_map_fixed_len (List.range (nVal + 1)) _ wVal (fun _ _ => by simp), List.length_range]

/-- Exact bit lookup in `numOnesWitPKT xs nVal wVal` at `(i, b)` for `i ≤ nVal` and `b < wVal`. -/
theorem numOnesWitPKT_getD {N : Nat} (xs : List (PKTFormula N)) (nVal wVal i b : Nat)
    (hi : i ≤ nVal) (hb : b < wVal) :
    (numOnesWitPKT xs nVal wVal).getD (i * wVal + b) (.const false) = numOnesBitPKT xs i b := by
  dsimp only [numOnesWitPKT]
  rw [List.getD_eq_getElem?_getD,
    getElem?_flatten_map_range (nVal + 1) wVal _ (fun _ _ => by simp) i b (by omega) hb,
    List.getElem?_map, List.getElem?_range hb, Option.map_some, Option.getD_some]

/-- Depth and size bounds on every bit formula in `numOnesWitPKT xs nVal wVal`. -/
theorem numOnesWitPKT_bounds {N D S : Nat} (hS : 1 ≤ S) (xs : List (PKTFormula N))
    (hxs : ∀ f ∈ xs, f.depth ≤ D ∧ f.size ≤ S) (nVal wVal : Nat) :
    ∀ f ∈ numOnesWitPKT xs nVal wVal,
      f.depth ≤ D + 3 ∧ f.size ≤ 1 + (nVal + 1) * (4 + 2 * nVal * S) := by
  intro f hf
  dsimp only [numOnesWitPKT] at hf
  obtain ⟨row, hrow, hfrow⟩ := List.mem_flatten.mp hf
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hfrow
  have hile : i ≤ nVal := by have := List.mem_range.mp hi; omega
  refine ⟨depth_numOnesBitPKT_le hS xs hxs i b, ?_⟩
  have hsz := size_numOnesBitPKT_le hS xs hxs i b
  have h1 : 4 + 2 * i * S ≤ 4 + 2 * nVal * S := by
    have := Nat.mul_le_mul_right S (Nat.mul_le_mul_left 2 hile); omega
  have h2 := Nat.mul_le_mul (show i + 1 ≤ nVal + 1 by omega) h1
  omega

/-- Elementary binary carry-recurrence identity: bit `b` of `c + 1` equals bit `b` of `c` XOR
whether all lower bits `0, …, b - 1` of `c` are `1`. -/
theorem testBit_succ_eq_xor : ∀ (c b : Nat),
    (c + 1).testBit b = xor (c.testBit b) ((List.range b).all fun j => c.testBit j) := by
  intro c b
  induction b generalizing c with
  | zero =>
      simp only [List.range_zero, List.all_nil, Bool.xor_true, Nat.testBit_zero]
      have hmod : (c + 1) % 2 = 1 - c % 2 := by omega
      cases hc : c % 2 with
      | zero => simp [hc, hmod]
      | succ r =>
          have hr : r = 0 := by have := Nat.mod_lt c (by decide : 0 < 2); omega
          subst hr; simp [hc, hmod]
  | succ b ih =>
      have hall : ((List.range (b + 1)).all fun j => c.testBit j) =
          (c.testBit 0 && ((List.range b).all fun j => (c / 2).testBit j)) := by
        rw [List.range_succ_eq_map, List.all_cons, List.all_map]
        congr 1; congr 1; funext j
        exact Nat.testBit_succ c j
      rw [hall, Nat.testBit_succ, Nat.testBit_succ]
      rcases Nat.mod_two_eq_zero_or_one c with hmod | hmod
      · have h0 : c.testBit 0 = false := by simp [Nat.testBit_zero, hmod]
        have hdiv : (c + 1) / 2 = c / 2 := by omega
        rw [h0, hdiv, Bool.false_and, Bool.xor_false]
      · have h0 : c.testBit 0 = true := by simp [Nat.testBit_zero, hmod]
        have hdiv : (c + 1) / 2 = c / 2 + 1 := by omega
        rw [h0, hdiv, Bool.true_and]
        exact ih (c / 2)

section NumOnesPKTProof

variable {N : Nat} {cnf : CNF N} {avail : List (PKTSequent N)} {d w : Nat}

/-- Disjunction of all exact-count formulas `Ex_0(fs) ∨ ⋯ ∨ Ex_{|fs|}(fs)`. -/
def exPartitionF (fs : List (PKTFormula N)) : PKTFormula N :=
  .orList ((List.range (fs.length + 1)).map fun c => exFormula c fs)

/-- Depth bound `(exPartitionF fs).depth ≤ 3 + maxDepth fs`. -/
theorem depth_exPartitionF_le (fs : List (PKTFormula N)) :
    (exPartitionF fs).depth ≤ 3 + PKTFormula.depth.maxDepth fs := by
  simp only [exPartitionF, PKTFormula.depth]
  have hm : PKTFormula.depth.maxDepth
      ((List.range (fs.length + 1)).map fun c => exFormula c fs) ≤
      2 + PKTFormula.depth.maxDepth fs := by
    rw [PKTFormula.maxDepth_le_iff]; intro g hg
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg; rw [depth_exFormula]
  omega

/-- Size bound `(exPartitionF fs).size ≤ 1 + (fs.length + 1) * (4 + 2 * sumSize fs)`. -/
theorem size_exPartitionF_le (fs : List (PKTFormula N)) :
    (exPartitionF fs).size ≤ 1 + (fs.length + 1) * (4 + 2 * PKTFormula.size.sumSize fs) := by
  simp only [exPartitionF, PKTFormula.size]
  have h1 := PKTFormula.sumSize_le_length_mul (4 + 2 * PKTFormula.size.sumSize fs)
    ((List.range (fs.length + 1)).map fun c => exFormula c fs) (fun g hg => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg; rw [size_exFormula])
  rw [List.length_map, List.length_range] at h1; omega

/-- **Exact-Count Partition (`pkt_ex_partition`):** derives `⇒ ⋁_{c ≤ |fs|} Ex_c(fs)` in `PKT`. -/
theorem pkt_ex_partition (fs : List (PKTFormula N))
    (hd : PKTFormula.depth.maxDepth fs + 3 ≤ d)
    (hw : (exPartitionF fs).size + 6 * PKTFormula.size.sumSize fs + 20 ≤ w) :
    PKTDerives cnf avail d w ⟨[], [exPartitionF fs]⟩
      (20 * (fs.length + 1) * (fs.length + 1) * (fs.length + 2) + 12 * (fs.length + 1) + 10) := by
  have hdP := depth_exPartitionF_le fs
  have hstep : ∀ k ≤ fs.length + 1,
      PKTDerives cnf avail d w ⟨[], [exPartitionF fs, .th k fs]⟩ (12 * k + 3) := by
    intro k hk; induction k with
    | zero =>
        have hz := PKTDerives.thZeroR fs (cnf := cnf) (avail := avail) (d := d) (w := w)
          (Γ := []) (Δ := []) (by vpkt_depth) (by vpkt_size)
        exact PKTDerives.struct hz (fun _ hx => hx)
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          (by vpkt_depth) (by vpkt_size)
    | succ k ih =>
        have hprev := ih (by omega)
        have hprev_sw : PKTDerives cnf avail d w ⟨[], [.th k fs, exPartitionF fs]⟩ (12 * k + 4) :=
          PKTDerives.struct hprev (fun _ hx => hx)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
            (by vpkt_depth) (by vpkt_size)
        have hex := pkt_ex_intro (cnf := cnf) (avail := avail) (d := d) (w := w)
          k fs (by omega) (by vpkt_size)
        have hmem : exFormula k fs ∈ (List.range (fs.length + 1)).map (fun c => exFormula c fs) :=
          List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
        have hor : PKTDerives cnf avail d w ⟨[.th k fs], [exPartitionF fs, .th (k + 1) fs]⟩
            (6 + 1) := PKTDerives.orR_mem hmem hex
          (by change (⟨[.th k fs], [exPartitionF fs, .th (k + 1) fs]⟩ : PKTSequent N).depth ≤ d; vpkt_depth)
          (by change (⟨[.th k fs], [exPartitionF fs, .th (k + 1) fs]⟩ : PKTSequent N).size ≤ w; vpkt_size)
        exact (PKTDerives.cutGen (.th k fs) hprev_sw hor
          (fun _ hx => hx) (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (fun _ hx => hx) (fun _ hx => hx)
          (by simp only [PKTFormula.depth]; omega)
          (by
            simp only [PKTSequent.depth, PKTFormula.depth.maxDepth]
            have hth : (PKTFormula.th (k + 1) fs).depth = 1 + PKTFormula.depth.maxDepth fs := rfl
            omega)
          (by
            simp only [PKTSequent.size, PKTFormula.size.sumSize]
            have hth1 : (PKTFormula.th k fs).size = 1 + PKTFormula.size.sumSize fs := rfl
            have hth2 : (PKTFormula.th (k + 1) fs).size = 1 + PKTFormula.size.sumSize fs := rfl
            omega)).steps_le (by omega)
  have htop := hstep (fs.length + 1) (Nat.le_refl _)
  have htop_sw : PKTDerives cnf avail d w
      ⟨[], [.th (fs.length + 1) fs, exPartitionF fs]⟩ (12 * (fs.length + 1) + 4) :=
    PKTDerives.struct htop (fun _ hx => hx)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
      (by vpkt_depth) (by vpkt_size)
  have hov := pkt_th_overflow_self (cnf := cnf) (avail := avail) (d := d) (w := w)
    fs (by omega) (by omega)
  exact (PKTDerives.cutGen (.th (fs.length + 1) fs) htop_sw hov
    (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => by cases hx)
    (by vpkt_depth) (by vpkt_depth) (by vpkt_size)).steps_le (by omega)

/-- Single-bit exact-count transition (bit `false`): `¬x, Ex_c(fs) ⇒ Ex_c(x :: fs)`. -/
theorem pkt_ex_cons_false (c : Nat) (x : PKTFormula N) (fs : List (PKTFormula N))
    (hd : max x.depth (PKTFormula.depth.maxDepth fs) + 2 ≤ d)
    (hw : 8 * x.size + 8 * PKTFormula.size.sumSize fs + 28 ≤ w) :
    PKTDerives cnf avail d w ⟨[.neg x, exFormula c fs], [exFormula c (x :: fs)]⟩
      (14 * (fs.length + 1) * (c + 2) + 25) := by
  have htab := pkt_th_mono_table (cnf := cnf) (avail := avail) (d := d) (w := w)
    (c + 1) fs (by omega) (by omega)
  let av' := monoRow (c + 1) fs ++ avail
  have hge := pkt_ex_elim_ge (cnf := cnf) (avail := av') (d := d) (w := w) c fs (by omega) (by omega)
  have hwk := pkt_th_weaken_cons (cnf := cnf) (avail := av') (d := d) (w := w)
    (K := c + 1) (k := c) x fs (by omega)
    (fun j hj => List.mem_append_left _ (mem_monoRow fs hj)) (by vpkt_depth) (by vpkt_size)
  have hch := PKTDerives.chain1 hge hwk (by vpkt_depth) (by vpkt_size)
  have hb1 : PKTDerives cnf av' d w ⟨[.neg x, exFormula c fs], [.th c (x :: fs)]⟩ 10 :=
    PKTDerives.struct hch
      (fun a ha => by rw [List.mem_singleton.mp ha]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ ha => ha) (by vpkt_depth) (by vpkt_size)
  have hc1_ax : PKTDerives cnf av' d w ⟨[x], [x]⟩ 1 :=
    PKTDerives.axRaw x (by omega) (by omega)
  have hc1_nl := PKTDerives.negL x hc1_ax (by vpkt_depth) (by vpkt_size)
  have hc1 : PKTDerives cnf av' d w ⟨[x, .th c fs, .neg x, exFormula c fs], []⟩ 3 :=
    PKTDerives.struct hc1_nl
      (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rw [List.mem_singleton.mp ha']; exact List.mem_cons_self)
      (fun _ ha => ha) (by vpkt_depth) (by vpkt_size)
  have hc2_lt := pkt_ex_elim_lt (cnf := cnf) (avail := av') (d := d) (w := w)
    c fs (by omega) (by omega)
  have hc2 : PKTDerives cnf av' d w ⟨[.th (c + 1) fs, .neg x, exFormula c fs], []⟩ 5 :=
    PKTDerives.struct hc2_lt
      (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rw [List.mem_singleton.mp ha']; exact List.mem_cons_self)
      (fun _ ha => ha) (by vpkt_depth) (by vpkt_size)
  have hcons := PKTDerives.thConsL c x fs hc1 hc2 (by vpkt_depth) (by vpkt_size)
  have hb2 := PKTDerives.negR (.th (c + 1) (x :: fs)) hcons (by vpkt_depth) (by vpkt_size)
  have hand := pkt_andR2 hb1 hb2 (by vpkt_depth) (by vpkt_size)
  exact (PKTDerivesL.chain htab hand).steps_le (by
    rw [show c + 1 + 1 = c + 2 by omega]; omega)

/-- Single-bit exact-count transition (bit `true`): `x, Ex_c(fs) ⇒ Ex_{c+1}(x :: fs)`. -/
theorem pkt_ex_cons_true (c : Nat) (x : PKTFormula N) (fs : List (PKTFormula N))
    (hd : max x.depth (PKTFormula.depth.maxDepth fs) + 2 ≤ d)
    (hw : 8 * x.size + 8 * PKTFormula.size.sumSize fs + 28 ≤ w) :
    PKTDerives cnf avail d w ⟨[x, exFormula c fs], [exFormula (c + 1) (x :: fs)]⟩
      (14 * (fs.length + 1) * (c + 3) + 3 * (c + 2) + 29) := by
  have hge := pkt_ex_elim_ge (cnf := cnf) (avail := avail) (d := d) (w := w) c fs (by omega) (by omega)
  have hinc := (pkt_th_inc_cons (cnf := cnf) (avail := avail) (d := d) (w := w)
    c x fs (by vpkt_depth) (by vpkt_size)).swapL (by vpkt_depth) (by vpkt_size)
  have hb1 : PKTDerives cnf avail d w ⟨[x, exFormula c fs], [.th (c + 1) (x :: fs)]⟩ 11 :=
    PKTDerives.cutGen (.th c fs) hge hinc
      (fun a ha => by rw [List.mem_singleton.mp ha]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ ha => by cases ha)
      (fun a ha => by rw [List.mem_singleton.mp ha]; exact List.mem_cons_self)
      (fun _ ha => ha) (by vpkt_depth) (by vpkt_depth) (by vpkt_size)
  have hlt := pkt_ex_elim_lt (cnf := cnf) (avail := avail) (d := d) (w := w)
    c fs (by omega) (by omega)
  have hc1 : PKTDerives cnf avail d w ⟨[x, .th (c + 1) fs, x, exFormula c fs], []⟩ 5 :=
    PKTDerives.struct hlt
      (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · rw [List.mem_singleton.mp ha']; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ ha => ha) (by vpkt_depth) (by vpkt_size)
  have hmo := pkt_th_mono (cnf := cnf) (avail := avail) (d := d) (w := w)
    (a := c + 1) (b := c + 2) fs (by omega) (by omega) (by omega)
  have hlt' := hlt.swapL (by vpkt_depth) (by vpkt_size)
  have hc2 : PKTDerives cnf avail d w ⟨[.th (c + 2) fs, x, exFormula c fs], []⟩ _ :=
    PKTDerives.cutGen (.th (c + 1) fs) hmo hlt'
      (fun a ha => by rw [List.mem_singleton.mp ha]; exact List.mem_cons_self)
      (fun _ ha => ha)
      (fun a ha => by
        rw [List.mem_singleton.mp ha]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun _ ha => ha) (by vpkt_depth) (by vpkt_depth) (by vpkt_size)
  have hcons := PKTDerives.thConsL (c + 1) x fs hc1 hc2 (by vpkt_depth) (by vpkt_size)
  have hb2 := PKTDerives.negR (.th (c + 2) (x :: fs)) hcons (by vpkt_depth) (by vpkt_size)
  exact (pkt_andR2 hb1 hb2 (by vpkt_depth) (by vpkt_size)).steps_le (by
    rw [show c + 2 + 1 = c + 3 by omega]; omega)

/-- Concrete Boolean decision predicate inside `PKTDerives`: under antecedent `Γ`, formula `f` is
derivable (when `val = true`) or refutable (when `val = false`) in `k` steps. -/
def PKTDecides (cnf : CNF N) (avail : List (PKTSequent N)) (d w : Nat)
    (Γ : List (PKTFormula N)) (f : PKTFormula N) (val : Bool) (k : Nat) : Prop :=
  if val then PKTDerives cnf avail d w ⟨Γ, [f]⟩ k
  else PKTDerives cnf avail d w ⟨f :: Γ, []⟩ k

/-- Under `Ex_c(xPrefix xs i)` (`c ≤ i`), `numOnesBitPKT xs i b` is decided to `c.testBit b`. -/
theorem pkt_decides_numOnesBit (xs : List (PKTFormula N)) (i b c : Nat) (hc : c ≤ i)
    (Γ : List (PKTFormula N)) (hmem : exFormula c (xPrefix xs i) ∈ Γ)
    (hd : max (PKTFormula.depth.maxDepth Γ) (PKTFormula.depth.maxDepth (xPrefix xs i) + 3) ≤ d)
    (hw : PKTFormula.size.sumSize Γ + (numOnesBitPKT xs i b).size +
        8 * PKTFormula.size.sumSize (xPrefix xs i) + 28 ≤ w) :
    PKTDecides cnf avail d w Γ (numOnesBitPKT xs i b) (c.testBit b)
      ((14 * (i + 1) * (i + 1) + 3 * i + 18) * (i + 1) + 5) := by
  have hdx : PKTFormula.depth.maxDepth (xPrefix xs i) + 3 ≤ d := by omega
  have hdb : (numOnesBitPKT xs i b).depth ≤ PKTFormula.depth.maxDepth (xPrefix xs i) + 3 := by
    simp only [numOnesBitPKT, PKTFormula.depth]
    have hm : PKTFormula.depth.maxDepth
        ((bitOneIndices i b).map fun j => exFormula j (xPrefix xs i)) ≤
        2 + PKTFormula.depth.maxDepth (xPrefix xs i) := by
      rw [PKTFormula.maxDepth_le_iff]; intro g hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg; rw [depth_exFormula]
    omega
  dsimp only [PKTDecides]
  cases htb : c.testBit b with
  | true =>
      have hin : exFormula c (xPrefix xs i) ∈
          (bitOneIndices i b).map (fun j => exFormula j (xPrefix xs i)) :=
        List.mem_map.mpr ⟨c, mem_bitOneIndices.mpr ⟨hc, htb⟩, rfl⟩
      have hax : PKTDerives cnf avail d w ⟨Γ, [exFormula c (xPrefix xs i)]⟩ 2 :=
        PKTDerives.ax _ hmem List.mem_cons_self (by vpkt_depth) (by vpkt_size)
      have hor := PKTDerives.orR_mem hin hax
        (by change (⟨Γ, [numOnesBitPKT xs i b]⟩ : PKTSequent N).depth ≤ d; vpkt_depth)
        (by change (⟨Γ, [numOnesBitPKT xs i b]⟩ : PKTSequent N).size ≤ w; vpkt_size)
      exact hor.steps_le (by omega)
  | false =>
      let sB := 14 * (i + 1) * (i + 1) + 3 * i + 18
      have hbr : PKTDerivesL cnf avail d w
          (((bitOneIndices i b).map fun j => exFormula j (xPrefix xs i)).map
            fun g => ⟨g :: Γ, []⟩) (sB * (bitOneIndices i b).length) := by
        rw [List.map_map]
        exact PKTDerivesL.of_forall_mem (bitOneIndices i b)
          (fun j => ⟨exFormula j (xPrefix xs i) :: Γ, []⟩) sB (fun j hj => by
            obtain ⟨hjle, hjtb⟩ := mem_bitOneIndices.mp hj
            have hne : j ≠ c := by intro heq; rw [heq, htb] at hjtb; cases hjtb
            have hst : PKTDerives cnf avail d w ⟨exFormula j (xPrefix xs i) :: Γ, []⟩ sB := by
              have hsw : PKTDerives cnf avail d w
                  ⟨[exFormula j (xPrefix xs i), exFormula c (xPrefix xs i)], []⟩
                  (14 * (i + 1) * (i + 1) + 3 * i + 17) := by
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · have hm := pkt_ex_mutex (cnf := cnf) (avail := avail) (d := d) (w := w)
                    (xPrefix xs i) hlt (by omega) (by omega)
                  rw [xPrefix_length] at hm
                  have h1 : 14 * (i + 1) * (c + 1) ≤ 14 * (i + 1) * (i + 1) :=
                    Nat.mul_le_mul_left _ (by omega)
                  exact hm.steps_le (by omega)
                · have hm := pkt_ex_mutex (cnf := cnf) (avail := avail) (d := d) (w := w)
                    (xPrefix xs i) hgt (by omega) (by omega)
                  rw [xPrefix_length] at hm
                  have h1 : 14 * (i + 1) * (j + 1) ≤ 14 * (i + 1) * (i + 1) :=
                    Nat.mul_le_mul_left _ (by omega)
                  exact (hm.swapL (by vpkt_depth) (by vpkt_size)).steps_le (by omega)
              exact (PKTDerives.struct hsw (fun a ha => by
                rcases List.mem_cons.mp ha with rfl | ha'
                · exact List.mem_cons_self
                · rw [List.mem_singleton.mp ha']; exact List.mem_cons_of_mem _ hmem)
                (fun _ ha => ha) (by vpkt_depth) (by vpkt_size)).steps_le (by dsimp only [sB]; omega)
            exact hst)
      have hor := PKTDerives.orL ((bitOneIndices i b).map fun j => exFormula j (xPrefix xs i)) hbr
        (by change (⟨numOnesBitPKT xs i b :: Γ, []⟩ : PKTSequent N).depth ≤ d; vpkt_depth)
        (by change (⟨numOnesBitPKT xs i b :: Γ, []⟩ : PKTSequent N).size ≤ w; vpkt_size)
      have hmul := Nat.mul_le_mul_left sB (length_bitOneIndices_le i b)
      exact hor.steps_le (by dsimp only [sB] at hmul ⊢; omega)

/-- `PKT` encoding of `SigmaB0Form.xorForm`: `(A ∧ ¬B) ∨ (¬A ∧ B)`. -/
def pktXor (A B : PKTFormula N) : PKTFormula N :=
  .orList [.andList [A, .neg B], .andList [.neg A, B]]

/-- Biconditional derivation when `A` and `B` are decided to the same Boolean value `v`. -/
theorem pkt_iff_of_decides {Γ : List (PKTFormula N)} {A B : PKTFormula N} {v : Bool} {k₁ k₂ : Nat}
    (hA : PKTDecides cnf avail d w Γ A v k₁) (hB : PKTDecides cnf avail d w Γ B v k₂)
    (hd : max (PKTFormula.depth.maxDepth Γ) (max A.depth B.depth + 2) ≤ d)
    (hw : PKTFormula.size.sumSize Γ + 5 * A.size + 5 * B.size + 24 ≤ w) :
    PKTDerives cnf avail d w ⟨Γ, [A.iff B]⟩ (k₁ + k₂ + 13) := by
  cases v with
  | true =>
      dsimp only [PKTDecides] at hA hB
      have h1 : PKTDerives cnf avail d w ⟨A :: Γ, [B]⟩ (k₂ + 1) :=
        PKTDerives.struct hB (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ hx => hx)
          (by vpkt_depth) (by vpkt_size)
      have h2 : PKTDerives cnf avail d w ⟨B :: Γ, [A]⟩ (k₁ + 1) :=
        PKTDerives.struct hA (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ hx => hx)
          (by vpkt_depth) (by vpkt_size)
      exact (pkt_iffR h1 h2 (by vpkt_depth) (by vpkt_size)).steps_le (by omega)
  | false =>
      dsimp only [PKTDecides] at hA hB
      have h1 : PKTDerives cnf avail d w ⟨A :: Γ, [B]⟩ (k₁ + 1) :=
        PKTDerives.struct hA (fun _ hx => hx) (fun _ hx => by cases hx)
          (by vpkt_depth) (by vpkt_size)
      have h2 : PKTDerives cnf avail d w ⟨B :: Γ, [A]⟩ (k₂ + 1) :=
        PKTDerives.struct hB (fun _ hx => hx) (fun _ hx => by cases hx)
          (by vpkt_depth) (by vpkt_size)
      exact (pkt_iffR h1 h2 (by vpkt_depth) (by vpkt_size)).steps_le (by omega)

/-- Decision propagation through `pktXor A B`. -/
theorem pkt_decides_xor {Γ : List (PKTFormula N)} {A B : PKTFormula N} {va vb : Bool} {k₁ k₂ : Nat}
    (hA : PKTDecides cnf avail d w Γ A va k₁) (hB : PKTDecides cnf avail d w Γ B vb k₂)
    (hd : max (PKTFormula.depth.maxDepth Γ) (max A.depth B.depth + 2) ≤ d)
    (hw : PKTFormula.size.sumSize Γ + 4 * A.size + 4 * B.size + 20 ≤ w) :
    PKTDecides cnf avail d w Γ (pktXor A B) (xor va vb) (k₁ + k₂ + 8) := by
  cases va <;> cases vb <;> dsimp only [PKTDecides, pktXor] at hA hB ⊢
  · have hb1 := PKTDerives.andL 0 [A, .neg B] (Nat.zero_lt_succ 1) hA (by vpkt_depth) (by vpkt_size)
    have hb2 := PKTDerives.andL 1 [.neg A, B] (Nat.lt_succ_self 1) hB (by vpkt_depth) (by vpkt_size)
    exact (pkt_orL2 hb1 hb2 (by vpkt_depth) (by vpkt_size)).steps_le (by omega)
  · have hna := PKTDerives.negR A hA (by vpkt_depth) (by vpkt_size)
    have hand := pkt_andR2 hna hB (by vpkt_depth) (by vpkt_size)
    exact (PKTDerives.orR 1 [.andList [A, .neg B], .andList [.neg A, B]] (Nat.lt_succ_self 1)
      hand (by vpkt_depth) (by vpkt_size)).steps_le (by omega)
  · have hnb := PKTDerives.negR B hB (by vpkt_depth) (by vpkt_size)
    have hand := pkt_andR2 hA hnb (by vpkt_depth) (by vpkt_size)
    exact (PKTDerives.orR 0 [.andList [A, .neg B], .andList [.neg A, B]] (Nat.zero_lt_succ 1)
      hand (by vpkt_depth) (by vpkt_size)).steps_le (by omega)
  · have hnb := PKTDerives.negL B hB (by vpkt_depth) (by vpkt_size)
    have hb1 := PKTDerives.andL 1 [A, .neg B] (Nat.lt_succ_self 1) hnb (by vpkt_depth) (by vpkt_size)
    have hna := PKTDerives.negL A hA (by vpkt_depth) (by vpkt_size)
    have hb2 := PKTDerives.andL 0 [.neg A, B] (Nat.zero_lt_succ 1) hna (by vpkt_depth) (by vpkt_size)
    exact (pkt_orL2 hb1 hb2 (by vpkt_depth) (by vpkt_size)).steps_le (by omega)

/-- Decision propagation through `andList fs`. -/
theorem pkt_decides_andList {Γ fs : List (PKTFormula N)} (p : Nat → Bool) {s : Nat}
    (h : ∀ j (hj : j < fs.length), PKTDecides cnf avail d w Γ (fs[j]'hj) (p j) s)
    (hd : max (PKTFormula.depth.maxDepth Γ) (PKTFormula.depth.maxDepth fs + 1) ≤ d)
    (hw : PKTFormula.size.sumSize Γ + PKTFormula.size.sumSize fs + 4 ≤ w) :
    PKTDecides cnf avail d w Γ (.andList fs) ((List.range fs.length).all p) (s * fs.length + 2) := by
  dsimp only [PKTDecides]
  cases hall : (List.range fs.length).all p with
  | true =>
      have hall' := List.all_eq_true.mp hall
      have hmap : fs.map (fun f => (⟨Γ, [f]⟩ : PKTSequent N)) =
          (List.range fs.length).map (fun j => ⟨Γ, [fs.getD j (.const false)]⟩) := by
        apply List.ext_getElem (by simp)
        intro j hj1 _
        have hjf : j < fs.length := by simpa using hj1
        simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hjf, Option.getD_some]
      have hL : PKTDerivesL cnf avail d w (fs.map fun f => ⟨Γ, [f]⟩) (s * fs.length) := by
        rw [hmap]
        have hm := PKTDerivesL.of_forall_mem (cnf := cnf) (avail := avail) (d := d) (w := w)
          (List.range fs.length) (fun j => ⟨Γ, [fs.getD j (.const false)]⟩) s (fun j hj => by
            have hjlt : j < fs.length := List.mem_range.mp hj
            have hpj : p j = true := hall' j hj
            have hdec := h j hjlt
            dsimp only [PKTDecides] at hdec; rw [hpj] at hdec
            have hget : fs.getD j (.const false) = fs[j]'hjlt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
            rwa [hget])
        rwa [List.length_range] at hm
      exact (PKTDerives.andR fs hL (by vpkt_depth) (by vpkt_size)).steps_le (by omega)
  | false =>
      have hex : ∃ j ∈ List.range fs.length, p j = false := by
        have hne : ∀ (l : List Nat), l.all p = false → ∃ j ∈ l, p j = false := by
          intro l; induction l with
          | nil => intro h; cases h
          | cons a as ih =>
              intro h; simp only [List.all_cons, Bool.and_eq_false_iff] at h
              rcases h with ha | has
              · exact ⟨a, List.mem_cons_self, ha⟩
              · obtain ⟨j, hj, hpj⟩ := ih has; exact ⟨j, List.mem_cons_of_mem _ hj, hpj⟩
        exact hne _ hall
      obtain ⟨j₀, hj₀mem, hp₀⟩ := hex
      have hj₀ : j₀ < fs.length := List.mem_range.mp hj₀mem
      have hdec := h j₀ hj₀
      dsimp only [PKTDecides] at hdec; rw [hp₀] at hdec
      have hget : fs.getD j₀ (.const false) = fs[j₀]'hj₀ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₀, Option.getD_some]
      have hpos : 1 ≤ fs.length := by omega
      have hsm : s ≤ s * fs.length := Nat.le_mul_of_pos_right s hpos
      exact (PKTDerives.andL j₀ fs hj₀ (by rwa [hget]) (by vpkt_depth) (by vpkt_size)).steps_le
        (by omega)

end NumOnesPKTProof

private theorem numOnes_partition_steps_le {B eN iv : Nat} (hB : 2 ≤ B) (hiv : iv < B ^ eN) :
    20 * (iv + 1) * (iv + 1) * (iv + 2) + 12 * (iv + 1) + 10 ≤ B ^ (3 * eN + 8) := by
  have hBn : 1 ≤ B ^ eN := Nat.pow_pos (by omega)
  have h256 : 256 ≤ B ^ 8 := Nat.pow_le_pow_left hB 8
  have hi2 : iv + 2 ≤ 2 * B ^ eN := by omega
  have h3 : (iv + 1) * (iv + 1) * (iv + 2) ≤ 8 * B ^ (3 * eN) := by
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (show iv + 1 ≤ 2 * B ^ eN by omega)
      (show iv + 1 ≤ 2 * B ^ eN by omega)) hi2
    have heq : 2 * B ^ eN * (2 * B ^ eN) * (2 * B ^ eN) = 8 * B ^ (3 * eN) := by
      rw [show 3 * eN = eN + eN + eN by omega, Nat.pow_add, Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  have hpos3 : 1 ≤ B ^ (3 * eN) := Nat.pow_pos (by omega)
  have h12 : 12 * (iv + 1) + 10 ≤ 40 * B ^ (3 * eN) := by
    have : B ^ eN ≤ B ^ (3 * eN) := Nat.pow_le_pow_right (by omega) (by omega); omega
  have h20 : 20 * (iv + 1) * (iv + 1) * (iv + 2) ≤ 160 * B ^ (3 * eN) := by
    rw [Nat.mul_assoc 20, Nat.mul_assoc 20]; have := Nat.mul_le_mul_left 20 h3; omega
  calc 20 * (iv + 1) * (iv + 1) * (iv + 2) + 12 * (iv + 1) + 10
        ≤ 256 * B ^ (3 * eN) := by omega
    _ ≤ B ^ 8 * B ^ (3 * eN) := Nat.mul_le_mul_right _ h256
    _ = B ^ (3 * eN + 8) := by rw [Nat.pow_add, Nat.mul_comm]

private theorem numOnes_sDec_le {B eN iv : Nat} (hB : 2 ≤ B) (hiv : iv < B ^ eN) :
    (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * (iv + 2) + 5 ≤ B ^ (3 * eN + 8) := by
  have hBn : 1 ≤ B ^ eN := Nat.pow_pos (by omega)
  have h256 : 256 ≤ B ^ 8 := Nat.pow_le_pow_left hB 8
  have hi2 : iv + 2 ≤ 2 * B ^ eN := by omega
  have hsq : (iv + 2) * (iv + 2) ≤ 4 * (B ^ eN * B ^ eN) := by
    have := Nat.mul_le_mul hi2 hi2
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
  have hpos2 : 1 ≤ B ^ eN * B ^ eN := Nat.mul_pos hBn hBn
  have hlin : 14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18 ≤ 80 * (B ^ eN * B ^ eN) := by
    have : 3 * (iv + 1) + 18 ≤ 24 * (B ^ eN * B ^ eN) := by
      have : B ^ eN ≤ B ^ eN * B ^ eN := Nat.le_mul_of_pos_right _ hBn; omega
    have : 14 * (iv + 2) * (iv + 2) ≤ 56 * (B ^ eN * B ^ eN) := by
      rw [Nat.mul_assoc]; have := Nat.mul_le_mul_left 14 hsq; omega
    omega
  have hcube : (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * (iv + 2) ≤ 160 * B ^ (3 * eN) := by
    have h := Nat.mul_le_mul hlin hi2
    have heq : 80 * (B ^ eN * B ^ eN) * (2 * B ^ eN) = 160 * B ^ (3 * eN) := by
      rw [show 3 * eN = eN + eN + eN by omega, Nat.pow_add, Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  have hpos3 : 1 ≤ B ^ (3 * eN) := Nat.pow_pos (by omega)
  calc (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * (iv + 2) + 5
        ≤ 256 * B ^ (3 * eN) := by omega
    _ ≤ B ^ 8 * B ^ (3 * eN) := Nat.mul_le_mul_right _ h256
    _ = B ^ (3 * eN + 8) := by rw [Nat.pow_add, Nat.mul_comm]

private def numOnesEqItem {N : Nat} (xs : List (PKTFormula N)) (iv b : Nat) : PKTFormula N :=
  (numOnesBitPKT xs (iv + 1) b).iff (numOnesBitPKT xs iv b)

private def numOnesSuccItem {N : Nat} (xs : List (PKTFormula N)) (iv b : Nat) : PKTFormula N :=
  (numOnesBitPKT xs (iv + 1) b).iff
    (pktXor (numOnesBitPKT xs iv b) (.andList ((List.range b).map fun j => numOnesBitPKT xs iv j)))

private def numOnesEqBody {N : Nat} (xs : List (PKTFormula N)) (wVal iv : Nat) : PKTFormula N :=
  .andList ((List.range wVal).map (numOnesEqItem xs iv))

private def numOnesSuccBody {N : Nat} (xs : List (PKTFormula N)) (wVal iv : Nat) : PKTFormula N :=
  .andList ((List.range wVal).map (numOnesSuccItem xs iv))

private theorem depth_pktXor_le {N : Nat} (A B : PKTFormula N) :
    (pktXor A B).depth ≤ max A.depth B.depth + 2 := by
  simp only [pktXor, PKTFormula.depth, PKTFormula.depth.maxDepth]; omega

private theorem size_pktXor_eq {N : Nat} (A B : PKTFormula N) :
    (pktXor A B).size = 2 * A.size + 2 * B.size + 5 := by
  simp only [pktXor, PKTFormula.size, PKTFormula.size.sumSize]; omega

private theorem numOnes_sDec_mono (iv : Nat) :
    (14 * (iv + 1) * (iv + 1) + 3 * iv + 18) * (iv + 1) + 5 ≤
      (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * (iv + 2) + 5 := by
  have h1 : (iv + 1) * (iv + 1) ≤ (iv + 2) * (iv + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 14 * (iv + 1) * (iv + 1) + 3 * iv + 18 ≤
      14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18 := by
    rw [Nat.mul_assoc 14, Nat.mul_assoc 14]; have := Nat.mul_le_mul_left 14 h1; omega
  have := Nat.mul_le_mul h2 (show iv + 1 ≤ iv + 2 by omega); omega

private theorem pkt_numOnes_dec_sDec {N : Nat} {d w : Nat}
    {xs : List (PKTFormula N)} {Γc : List (PKTFormula N)} {iv D U b c : Nat}
    (i : Nat) (hi : i = iv ∨ i = iv + 1) (hc : c ≤ i) (hmem : exFormula c (xPrefix xs i) ∈ Γc)
    (hΓc_dp : PKTFormula.depth.maxDepth Γc ≤ D + 2) (hxdp : PKTFormula.depth.maxDepth (xPrefix xs i) ≤ D)
    (hd : D + 5 ≤ d)
    (hΓc_sz : PKTFormula.size.sumSize Γc ≤ 6 * PKTFormula.size.sumSize (xPrefix xs (iv + 1)) + 12)
    (hxs_sz : PKTFormula.size.sumSize (xPrefix xs i) ≤ PKTFormula.size.sumSize (xPrefix xs (iv + 1)))
    (hBs : (numOnesBitPKT xs i b).size ≤ U)
    (hw : 6 * PKTFormula.size.sumSize (xPrefix xs (iv + 1)) + 12 + U +
        8 * PKTFormula.size.sumSize (xPrefix xs (iv + 1)) + 28 ≤ w) :
    PKTDecides ([] : CNF N) [] d w Γc (numOnesBitPKT xs i b) (c.testBit b)
      ((14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * (iv + 2) + 5) := by
  have h0 := pkt_decides_numOnesBit (cnf := ([] : CNF N)) (avail := []) (d := d) (w := w)
    xs i b c hc Γc hmem (by omega) (by omega)
  rcases hi with rfl | rfl
  · dsimp only [PKTDecides] at h0 ⊢; split_ifs at h0 ⊢ <;> exact h0.steps_le (numOnes_sDec_mono i)
  · rw [show iv + 1 + 1 = iv + 2 from rfl] at h0; exact h0

private theorem pkt_numOnes_partition_cut {N : Nat} {B D S eN eW0 nVal aC iv W sC : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S) (xs : List (PKTFormula N))
    (hxs : ∀ f ∈ xs, f.depth ≤ D ∧ f.size ≤ S)
    (hn_le : nVal ≤ B ^ eN) (hiv : iv < nVal)
    (hsC : sC = B ^ aC) (haC1 : 3 * eN + 8 ≤ aC + eN) (haC2 : aC + eN + 3 ≤ 4 * eN + 2 * eW0 + 16)
    (litF body : PKTFormula N) (hlit_dp : litF.depth ≤ D)
    (hlit_sz : litF.size ≤ PKTFormula.size.sumSize (xPrefix xs (iv + 1)) + 1)
    (hbody_dp : body.depth ≤ D + 9)
    (hW : (exPartitionF (xPrefix xs iv)).size + body.size +
      8 * PKTFormula.size.sumSize (xPrefix xs (iv + 1)) + 32 ≤ W)
    (hforC : ∀ c ≤ iv,
      PKTDerives ([] : CNF N) [] (D + 13) W ⟨[exFormula c (xPrefix xs iv), litF], [body]⟩ sC) :
    PKTDerives ([] : CNF N) [] (D + 13) W ⟨[litF], [body]⟩ (B ^ (4 * eN + 2 * eW0 + 16)) := by
  have hfs_len : (xPrefix xs iv).length = iv := xPrefix_length xs iv
  have hfs_dp : PKTFormula.depth.maxDepth (xPrefix xs iv) ≤ D := (xPrefix_bounds hS xs hxs iv).1
  have hfs_sz : PKTFormula.size.sumSize (xPrefix xs iv) ≤ PKTFormula.size.sumSize (xPrefix xs (iv + 1)) := by
    simp only [xPrefix, PKTFormula.size.sumSize]; omega
  have hpart := pkt_ex_partition (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
    (xPrefix xs iv) (by omega) (by omega)
  have hpart_dp := depth_exPartitionF_le (xPrefix xs iv)
  have horL_br : PKTDerivesL ([] : CNF N) [] (D + 13) W
      (((List.range (iv + 1)).map fun c => exFormula c (xPrefix xs iv)).map
        fun g => ⟨[g, litF], [body]⟩) (sC * (iv + 1)) := by
    rw [List.map_map]
    have hm := PKTDerivesL.of_forall_mem (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
      (List.range (iv + 1)) (fun c => ⟨[exFormula c (xPrefix xs iv), litF], [body]⟩) sC
      (fun c hc => hforC c (Nat.le_of_lt_succ (List.mem_range.mp hc)))
    rwa [List.length_range] at hm
  have hpart_or : exPartitionF (xPrefix xs iv) =
      .orList ((List.range (iv + 1)).map fun c => exFormula c (xPrefix xs iv)) := by
    rw [exPartitionF, hfs_len]
  have horL := PKTDerives.orL _ horL_br
    (by rw [← hpart_or]; simp only [PKTSequent.depth, PKTFormula.depth.maxDepth]; omega)
    (by rw [← hpart_or]; simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega)
  have horL' : PKTDerives ([] : CNF N) [] (D + 13) W
      ⟨[exPartitionF (xPrefix xs iv), litF], [body]⟩ (sC * (iv + 1) + 1) := by
    rwa [hpart_or]
  have hcutP := PKTDerives.cutGen (exPartitionF (xPrefix xs iv)) hpart horL'
    (fun _ ha => by cases ha) (fun _ ha => by cases ha) (fun _ ha => ha) (fun _ ha => ha)
    (by omega)
    (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth]; omega)
    (by simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega)
  refine hcutP.steps_le ?_
  have h1 : 20 * ((xPrefix xs iv).length + 1) * ((xPrefix xs iv).length + 1) * ((xPrefix xs iv).length + 2) +
      12 * ((xPrefix xs iv).length + 1) + 10 ≤ B ^ (3 * eN + 8) := by
    rw [hfs_len]; exact numOnes_partition_steps_le hB (Nat.lt_of_lt_of_le hiv hn_le)
  have hBn : 1 ≤ B ^ eN := p2_pow_pos hB
  have h2 : sC * (iv + 1) ≤ 2 * (sC * B ^ eN) := by
    have := Nat.mul_le_mul_left sC (show iv + 1 ≤ 2 * B ^ eN by omega)
    rw [Nat.mul_left_comm] at this; exact this
  have h3 : sC * B ^ eN = B ^ (aC + eN) := by rw [hsC, ← Nat.pow_add]
  have hpos4 : 1 ≤ B ^ (aC + eN) := p2_pow_pos hB
  have h1le : B ^ (3 * eN + 8) ≤ B ^ (aC + eN) := p2_pow_le hB haC1
  calc _ ≤ 8 * B ^ (aC + eN) := by omega
    _ ≤ B ^ 3 * B ^ (aC + eN) := Nat.mul_le_mul_right _ (pow3_ge_8 hB)
    _ = B ^ (aC + eN + 3) := by rw [← Nat.pow_add, Nat.add_comm 3]
    _ ≤ B ^ (4 * eN + 2 * eW0 + 16) := p2_pow_le hB haC2

private theorem numOnes_step_eq_fin {B eN eW0 wVal iv c sDec : Nat} (hB : 2 ≤ B)
    (hsDec_eq : sDec = (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * (iv + 2) + 5)
    (hsDec : sDec ≤ B ^ (3 * eN + 8)) (hw_le : wVal ≤ B ^ eW0) (hc : c ≤ iv) :
    14 * (iv + 1) * (c + 2) + 25 + ((2 * sDec + 13) * wVal + 1) + 3 ≤ B ^ (3 * eN + eW0 + 13) := by
  have hBw : 1 ≤ B ^ eW0 := p2_pow_pos hB
  have hpos : 1 ≤ B ^ (3 * eN + 8) * B ^ eW0 := Nat.mul_pos (p2_pow_pos hB) hBw
  have ha : (iv + 1) * (c + 2) ≤ (iv + 2) * (iv + 2) := Nat.mul_le_mul (by omega) (by omega)
  have hb : 14 * (iv + 1) * (c + 2) ≤ 14 * (iv + 2) * (iv + 2) := by
    rw [Nat.mul_assoc 14, Nat.mul_assoc 14]; exact Nat.mul_le_mul_left 14 ha
  have hc' : (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * 1 ≤
      (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * (iv + 2) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_one] at hc'
  have hs1 : 14 * (iv + 1) * (c + 2) + 25 ≤ sDec := by rw [hsDec_eq]; omega
  have h2 : (2 * sDec + 13) * wVal ≤ 16 * (B ^ (3 * eN + 8) * B ^ eW0) := by
    have := Nat.mul_le_mul (show 2 * sDec + 13 ≤ 16 * B ^ (3 * eN + 8) by omega) hw_le
    rwa [Nat.mul_assoc] at this
  have hle : B ^ (3 * eN + 8) ≤ B ^ (3 * eN + 8) * B ^ eW0 := Nat.le_mul_of_pos_right _ hBw
  have h32 : 32 ≤ B ^ 5 := Nat.pow_le_pow_left hB 5
  calc 14 * (iv + 1) * (c + 2) + 25 + ((2 * sDec + 13) * wVal + 1) + 3
        ≤ 32 * (B ^ (3 * eN + 8) * B ^ eW0) := by omega
    _ ≤ B ^ 5 * (B ^ (3 * eN + 8) * B ^ eW0) := Nat.mul_le_mul_right _ h32
    _ = B ^ (3 * eN + eW0 + 13) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega

private theorem numOnes_step_succ_xor_bounds {sGamma sB1 sB2 sCar sXor W U sDec b wVal : Nat}
    (hB1 : sB1 ≤ U) (hB2 : sB2 ≤ U) (hCar : sCar ≤ U)
    (hXor : sXor = 2 * sB2 + 2 * sCar + 5) (hW : sGamma + 32 * U + 52 ≤ W) (hb : b < wVal) :
    (sGamma + sCar + 4 ≤ W) ∧ (sGamma + 5 * sB1 + 5 * sXor + 24 ≤ W) ∧
    (sGamma + 4 * sB2 + 4 * sCar + 20 ≤ W) ∧
    (sDec + (sDec + (sDec * b + 2) + 8) + 13 ≤ sDec * wVal + 2 * sDec + 25) := by
  have h4 : sDec * b ≤ sDec * wVal := Nat.mul_le_mul_left sDec (Nat.le_of_lt hb)
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem numOnes_step_succ_fin {B eN eW0 wVal iv c sDec sBit2 : Nat} (hB : 2 ≤ B)
    (hsDec_eq : sDec = (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * (iv + 2) + 5)
    (hsDec : sDec ≤ B ^ (3 * eN + 8)) (hw_le : wVal ≤ B ^ eW0) (hc : c ≤ iv)
    (hsBit2 : sBit2 = sDec * wVal + 2 * sDec + 25) :
    14 * (iv + 1) * (c + 3) + 3 * (c + 2) + 29 + (sBit2 * wVal + 1) + 3 ≤ B ^ (3 * eN + 2 * eW0 + 12) := by
  let U := B ^ (3 * eN + 8) * B ^ eW0
  let V := B ^ (3 * eN + 8) * B ^ (2 * eW0)
  have hBw : 1 ≤ B ^ eW0 := p2_pow_pos hB
  have hposU : 1 ≤ U := Nat.mul_pos (p2_pow_pos hB) hBw
  have hposV : 1 ≤ V := Nat.mul_pos (p2_pow_pos hB) (p2_pow_pos hB)
  have h25 : 25 ≤ U := by
    have h256 : 256 ≤ B ^ (3 * eN + 8) :=
      Nat.le_trans (Nat.pow_le_pow_left hB 8) (p2_pow_le hB (by omega))
    have hle := Nat.le_mul_of_pos_right (B ^ (3 * eN + 8)) hBw
    dsimp only [U]; omega
  have hsB2 : sBit2 ≤ 4 * U := by
    have hsw : sDec * wVal ≤ U := Nat.mul_le_mul hsDec hw_le
    have hs1 : sDec ≤ U := Nat.le_trans hsDec (Nat.le_mul_of_pos_right _ hBw)
    rw [hsBit2]; omega
  have hmul : sBit2 * wVal ≤ 4 * V := by
    have h := Nat.mul_le_mul hsB2 hw_le
    have heq : 4 * U * B ^ eW0 = 4 * V := by
      dsimp only [U, V]; rw [Nat.mul_assoc 4, Nat.mul_assoc (B ^ (3 * eN + 8)),
        ← Nat.pow_add, show eW0 + eW0 = 2 * eW0 by omega]
    omega
  have ha := Nat.mul_le_mul (show iv + 1 ≤ iv + 2 by omega) (show c + 3 ≤ 2 * (iv + 2) by omega)
  have hb : 14 * (iv + 1) * (c + 3) ≤ 2 * (14 * (iv + 2) * (iv + 2)) := by
    calc 14 * (iv + 1) * (c + 3) = 14 * ((iv + 1) * (c + 3)) := Nat.mul_assoc 14 _ _
      _ ≤ 14 * ((iv + 2) * (2 * (iv + 2))) := Nat.mul_le_mul_left 14 ha
      _ = 2 * (14 * (iv + 2) * (iv + 2)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have hc' := Nat.mul_le_mul_left (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) (show 1 ≤ iv + 2 by omega)
  have hsd2 : sDec ≤ V := Nat.le_trans hsDec (Nat.le_mul_of_pos_right _ (p2_pow_pos hB))
  have h1 : 14 * (iv + 1) * (c + 3) + 3 * (c + 2) + 29 ≤ 2 * sDec := by
    rw [Nat.mul_one] at hc'; rw [hsDec_eq]; omega
  calc 14 * (iv + 1) * (c + 3) + 3 * (c + 2) + 29 + (sBit2 * wVal + 1) + 3
        ≤ 16 * V := by omega
    _ ≤ B ^ 4 * V := Nat.mul_le_mul_right _ (pow4_ge_16 hB)
    _ = B ^ (3 * eN + 2 * eW0 + 12) := by
        dsimp only [V]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 4), ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega

private theorem pkt_cut_mem_swap {α : Type} {a b : α} {t : List α} {x : α} (hx : x ∈ [b, a]) :
    x ∈ a :: b :: t := by
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self

private theorem pkt_cut_mem_pre {α : Type} {a b : α} {t : List α} {x : α} (hx : x ∈ [a, b]) :
    x ∈ a :: b :: t := by
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact List.mem_cons_self
  · rw [List.mem_singleton.mp hx']; exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem pkt_numOnes_cut_body {N D W c' c iv sTr sBits sC : Nat}
    (xs : List (PKTFormula N)) (litF body : PKTFormula N) (Γc items : List (PKTFormula N))
    (hΓc : Γc = [exFormula c' (xPrefix xs (iv + 1)), exFormula c (xPrefix xs iv), litF])
    (hbody_eq : PKTFormula.andList items = body)
    (htr : PKTDerives ([] : CNF N) [] (D + 13) W
      ⟨[litF, exFormula c (xPrefix xs iv)], [exFormula c' (xPrefix xs (iv + 1))]⟩ sTr)
    (hbits : PKTDerivesL ([] : CNF N) [] (D + 13) W (items.map fun f => ⟨Γc, [f]⟩) sBits)
    (hΓc_dp : PKTFormula.depth.maxDepth Γc ≤ D + 2)
    (hfs_dp1 : PKTFormula.depth.maxDepth (xPrefix xs (iv + 1)) ≤ D)
    (hbody_dp : body.depth ≤ D + 9)
    (hW_and : PKTFormula.size.sumSize Γc + body.size + 4 ≤ W)
    (hsteps : sTr + (sBits + 1) + 3 ≤ sC) :
    PKTDerives ([] : CNF N) [] (D + 13) W ⟨[exFormula c (xPrefix xs iv), litF], [body]⟩ sC := by
  have hand := PKTDerives.andR items hbits
    (by
      rw [hbody_eq]
      dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth]
      exact Nat.max_le.mpr ⟨Nat.le_trans hΓc_dp (by omega),
        Nat.max_le.mpr ⟨Nat.le_trans hbody_dp (by omega), Nat.zero_le _⟩⟩)
    (by
      rw [hbody_eq]
      dsimp only [PKTSequent.size, PKTFormula.size.sumSize]
      clear hbits; omega)
  have hΓc_sub_dp : PKTFormula.depth.maxDepth [exFormula c (xPrefix xs iv), litF] ≤ D + 2 := by
    have := hΓc_dp; rw [hΓc] at this
    dsimp only [PKTFormula.depth.maxDepth] at this ⊢; omega
  have hΓc_sum : PKTFormula.size.sumSize [exFormula c (xPrefix xs iv), litF] +
      (exFormula c' (xPrefix xs (iv + 1))).size = PKTFormula.size.sumSize Γc := by
    rw [hΓc]; simp only [PKTFormula.size.sumSize]; omega
  rw [hbody_eq, hΓc] at hand
  exact (PKTDerives.cutGen (exFormula c' (xPrefix xs (iv + 1))) htr hand
    (fun _ => pkt_cut_mem_swap) (fun _ ha => by cases ha)
    (fun _ => pkt_cut_mem_pre) (fun _ ha => ha)
    (by rw [depth_exFormula]; omega)
    (by dsimp only [PKTSequent.depth]; exact Nat.max_le.mpr ⟨Nat.le_trans hΓc_sub_dp (by omega),
        by dsimp only [PKTFormula.depth.maxDepth]; omega⟩)
    (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize] at hΓc_sum ⊢; clear hbits; omega)).steps_le hsteps

private theorem pkt_numOnes_step_eq {N B D S eN eW0 nVal wVal W iv : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S) (xs : List (PKTFormula N))
    (hxs : ∀ f ∈ xs, f.depth ≤ D ∧ f.size ≤ S)
    (hn_le : nVal ≤ B ^ eN) (hw_le : wVal ≤ B ^ eW0) (hiv : iv < nVal)
    (hBitSz : ∀ i b, i ≤ nVal → (numOnesBitPKT xs i b).size ≤ B ^ (2 * eN + 4) * S)
    (hBitDp : ∀ i b, (numOnesBitPKT xs i b).depth ≤ D + 3)
    (heq_dp : (numOnesEqBody xs wVal iv).depth ≤ D + 6)
    (hWiv : (exPartitionF (xPrefix xs iv)).size + (numOnesEqBody xs wVal iv).size +
      16 * PKTFormula.size.sumSize (xPrefix xs (iv + 1)) +
      16 * (B ^ (2 * eN + 4) * S) + 64 ≤ W) :
    PKTDerives ([] : CNF N) [] (D + 13) W
      ⟨[.neg (xs.getD iv (.const false))], [numOnesEqBody xs wVal iv]⟩
      (B ^ (4 * eN + 2 * eW0 + 16)) := by
  have hfs_len : (xPrefix xs iv).length = iv := xPrefix_length xs iv
  have hfs_dp : PKTFormula.depth.maxDepth (xPrefix xs iv) ≤ D := (xPrefix_bounds hS xs hxs iv).1
  have hfs_dp1 : PKTFormula.depth.maxDepth (xPrefix xs (iv + 1)) ≤ D := (xPrefix_bounds hS xs hxs (iv + 1)).1
  have hxdp : (xs.getD iv (.const false)).depth ≤ D := by
    have h1 := hfs_dp1; simp only [xPrefix, PKTFormula.depth.maxDepth] at h1; omega
  have hxsz : (xs.getD iv (.const false)).size ≤ PKTFormula.size.sumSize (xPrefix xs (iv + 1)) :=
    PKTFormula.size_le_sumSize_of_mem (fs := xPrefix xs (iv + 1)) List.mem_cons_self
  have hfs_sz : PKTFormula.size.sumSize (xPrefix xs iv) ≤ PKTFormula.size.sumSize (xPrefix xs (iv + 1)) := by
    simp only [xPrefix, PKTFormula.size.sumSize]; omega
  obtain ⟨sDec, hsDec⟩ : ∃ s, s = (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * (iv + 2) + 5 := ⟨_, rfl⟩
  have hsDec_le : sDec ≤ B ^ (3 * eN + 8) := by
    rw [hsDec]; exact numOnes_sDec_le hB (Nat.lt_of_lt_of_le hiv hn_le)
  refine pkt_numOnes_partition_cut (aC := 3 * eN + eW0 + 13) hB hS xs hxs hn_le hiv rfl
    (by omega) (by omega) (.neg (xs.getD iv (.const false))) (numOnesEqBody xs wVal iv)
    (by simp only [PKTFormula.depth]; omega)
    (by simp only [PKTFormula.size]; omega) (by omega) (by omega) fun c hc => by
    have htr := pkt_ex_cons_false (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
      c (xs.getD iv (.const false)) (xPrefix xs iv) (by omega) (by omega)
    obtain ⟨Γc, hΓc⟩ : ∃ G : List (PKTFormula N),
        G = [exFormula c (xPrefix xs (iv + 1)), exFormula c (xPrefix xs iv), .neg (xs.getD iv (.const false))] :=
      ⟨_, rfl⟩
    have hΓc_dp : PKTFormula.depth.maxDepth Γc ≤ D + 2 := by
      rw [hΓc]; simp only [PKTFormula.depth.maxDepth, PKTFormula.depth, depth_exFormula]; omega
    have hΓc_sz : PKTFormula.size.sumSize Γc ≤ 6 * PKTFormula.size.sumSize (xPrefix xs (iv + 1)) + 12 := by
      rw [hΓc]; simp only [PKTFormula.size.sumSize, PKTFormula.size, size_exFormula]; omega
    have hbits : PKTDerivesL ([] : CNF N) [] (D + 13) W
        (((List.range wVal).map (numOnesEqItem xs iv)).map fun f => ⟨Γc, [f]⟩) ((2 * sDec + 13) * wVal) := by
      rw [List.map_map]
      have hm := PKTDerivesL.of_forall_mem (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
        (List.range wVal) (fun b => ⟨Γc, [numOnesEqItem xs iv b]⟩) (2 * sDec + 13) (fun b _ => by
          have h1s := hBitSz (iv + 1) b (by omega); have h2s := hBitSz iv b (by omega)
          have h1d := hBitDp (iv + 1) b; have h2d := hBitDp iv b
          have hA' : PKTDecides ([] : CNF N) [] (D + 13) W Γc
              (numOnesBitPKT xs (iv + 1) b) (c.testBit b) sDec := by
            rw [hsDec]
            exact pkt_numOnes_dec_sDec (d := D + 13) (w := W) (iv + 1) (.inr rfl) (Nat.le_succ_of_le hc)
              (by rw [hΓc]; exact List.mem_cons_self) hΓc_dp hfs_dp1 (by omega)
              hΓc_sz (Nat.le_refl _) h1s (by omega)
          have hB' : PKTDecides ([] : CNF N) [] (D + 13) W Γc (numOnesBitPKT xs iv b) (c.testBit b) sDec := by
            rw [hsDec]
            exact pkt_numOnes_dec_sDec (d := D + 13) (w := W) iv (.inl rfl) hc
              (by rw [hΓc]; exact List.mem_cons_of_mem _ List.mem_cons_self)
              hΓc_dp hfs_dp (by omega) hΓc_sz hfs_sz h2s (by omega)
          exact (pkt_iff_of_decides hA' hB' (Nat.max_le.mpr ⟨Nat.le_trans hΓc_dp (by omega), by omega⟩)
            (by omega)).steps_le (by omega))
      rwa [List.length_range] at hm
    exact pkt_numOnes_cut_body xs (.neg (xs.getD iv (.const false))) (numOnesEqBody xs wVal iv) Γc _
      hΓc rfl htr hbits hΓc_dp hfs_dp1 (by omega) (by omega)
      (by rw [hfs_len]; exact numOnes_step_eq_fin hB hsDec hsDec_le hw_le hc)

private theorem numOnes_car_sz_le {N B S eN eW0 nVal wVal iv b : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S) (hw_le : wVal ≤ B ^ eW0) (hb : b < wVal) (hiv : iv < nVal)
    (xs : List (PKTFormula N))
    (hBitSz : ∀ i b, i ≤ nVal → (numOnesBitPKT xs i b).size ≤ B ^ (2 * eN + 4) * S) :
    (PKTFormula.andList ((List.range b).map fun j => numOnesBitPKT xs iv j)).size ≤
      B ^ (2 * eN + eW0 + 4) * S := by
  have h := PKTFormula.sumSize_le_length_mul (B ^ (2 * eN + 4) * S)
    ((List.range b).map fun j => numOnesBitPKT xs iv j) (fun u hu => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; exact hBitSz iv j (Nat.le_of_lt hiv))
  rw [List.length_map, List.length_range] at h
  have h1pos : 1 ≤ B ^ (2 * eN + 4) * S := p2_le_mul_pow hB hS
  have hstep1 : (b + 1) * (B ^ (2 * eN + 4) * S) ≤ B ^ eW0 * (B ^ (2 * eN + 4) * S) :=
    Nat.mul_le_mul_right _ (Nat.le_trans hb hw_le)
  have heqpow : B ^ eW0 * (B ^ (2 * eN + 4) * S) = B ^ (2 * eN + eW0 + 4) * S := by
    rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  calc (PKTFormula.andList ((List.range b).map fun j => numOnesBitPKT xs iv j)).size
      = 1 + PKTFormula.size.sumSize ((List.range b).map fun j => numOnesBitPKT xs iv j) := rfl
    _ ≤ B ^ (2 * eN + 4) * S + b * (B ^ (2 * eN + 4) * S) := Nat.add_le_add h1pos h
    _ = (b + 1) * (B ^ (2 * eN + 4) * S) := by rw [Nat.add_comm (B ^ _ * S), ← Nat.succ_mul]
    _ ≤ B ^ (2 * eN + eW0 + 4) * S := heqpow ▸ hstep1

private theorem pkt_numOnes_step_succ {N B D S eN eW0 nVal wVal W iv : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S) (xs : List (PKTFormula N))
    (hxs : ∀ f ∈ xs, f.depth ≤ D ∧ f.size ≤ S)
    (hn_le : nVal ≤ B ^ eN) (hw_le : wVal ≤ B ^ eW0) (hiv : iv < nVal)
    (hBitSz : ∀ i b, i ≤ nVal → (numOnesBitPKT xs i b).size ≤ B ^ (2 * eN + 4) * S)
    (hBitDp : ∀ i b, (numOnesBitPKT xs i b).depth ≤ D + 3)
    (hsu_dp : (numOnesSuccBody xs wVal iv).depth ≤ D + 9)
    (hWiv : (exPartitionF (xPrefix xs iv)).size + (numOnesSuccBody xs wVal iv).size +
      16 * PKTFormula.size.sumSize (xPrefix xs (iv + 1)) +
      32 * (B ^ (2 * eN + eW0 + 4) * S) + 64 ≤ W) :
    PKTDerives ([] : CNF N) [] (D + 13) W
      ⟨[xs.getD iv (.const false)], [numOnesSuccBody xs wVal iv]⟩
      (B ^ (4 * eN + 2 * eW0 + 16)) := by
  have hfs_len : (xPrefix xs iv).length = iv := xPrefix_length xs iv
  have hfs_dp : PKTFormula.depth.maxDepth (xPrefix xs iv) ≤ D := (xPrefix_bounds hS xs hxs iv).1
  have hfs_dp1 : PKTFormula.depth.maxDepth (xPrefix xs (iv + 1)) ≤ D := (xPrefix_bounds hS xs hxs (iv + 1)).1
  have hxdp : (xs.getD iv (.const false)).depth ≤ D := by
    have h1 := hfs_dp1; simp only [xPrefix, PKTFormula.depth.maxDepth] at h1; omega
  have hxsz : (xs.getD iv (.const false)).size ≤ PKTFormula.size.sumSize (xPrefix xs (iv + 1)) :=
    PKTFormula.size_le_sumSize_of_mem (fs := xPrefix xs (iv + 1)) List.mem_cons_self
  have hfs_sz : PKTFormula.size.sumSize (xPrefix xs iv) ≤ PKTFormula.size.sumSize (xPrefix xs (iv + 1)) := by
    simp only [xPrefix, PKTFormula.size.sumSize]; omega
  obtain ⟨sDec, hsDec⟩ : ∃ s, s = (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * (iv + 2) + 5 := ⟨_, rfl⟩
  have hsDec_le : sDec ≤ B ^ (3 * eN + 8) := by
    rw [hsDec]; exact numOnes_sDec_le hB (Nat.lt_of_lt_of_le hiv hn_le)
  have hBitLe : B ^ (2 * eN + 4) * S ≤ B ^ (2 * eN + eW0 + 4) * S := p2_mul_pow_le hB (by omega)
  refine pkt_numOnes_partition_cut (aC := 3 * eN + 2 * eW0 + 12) hB hS xs hxs hn_le hiv rfl
    (by omega) (by omega) (xs.getD iv (.const false)) (numOnesSuccBody xs wVal iv)
    hxdp (by omega) hsu_dp (by omega) fun c hc => by
    have htr := pkt_ex_cons_true (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
      c (xs.getD iv (.const false)) (xPrefix xs iv) (by omega) (by omega)
    obtain ⟨Γc, hΓc⟩ : ∃ G : List (PKTFormula N),
        G = [exFormula (c + 1) (xPrefix xs (iv + 1)), exFormula c (xPrefix xs iv), xs.getD iv (.const false)] :=
      ⟨_, rfl⟩
    have hΓc_dp : PKTFormula.depth.maxDepth Γc ≤ D + 2 := by
      rw [hΓc]; simp only [PKTFormula.depth.maxDepth, depth_exFormula]; omega
    have hΓc_sz : PKTFormula.size.sumSize Γc ≤ 6 * PKTFormula.size.sumSize (xPrefix xs (iv + 1)) + 12 := by
      rw [hΓc]; simp only [PKTFormula.size.sumSize, size_exFormula]; omega
    let sBit2 := sDec * wVal + 2 * sDec + 25
    have hbits : PKTDerivesL ([] : CNF N) [] (D + 13) W
        (((List.range wVal).map (numOnesSuccItem xs iv)).map fun f => ⟨Γc, [f]⟩) (sBit2 * wVal) := by
      rw [List.map_map]
      have hm := PKTDerivesL.of_forall_mem (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
        (List.range wVal) (fun b => ⟨Γc, [numOnesSuccItem xs iv b]⟩) sBit2 (fun b hb => by
          have hblt : b < wVal := List.mem_range.mp hb
          have hW_u : 6 * PKTFormula.size.sumSize (xPrefix xs (iv + 1)) + 12 +
              B ^ (2 * eN + eW0 + 4) * S + 8 * PKTFormula.size.sumSize (xPrefix xs (iv + 1)) + 28 ≤ W := by
            omega
          have hB1 := Nat.le_trans (hBitSz (iv + 1) b (by omega)) hBitLe
          have hB2 := Nat.le_trans (hBitSz iv b (by omega)) hBitLe
          have hA' : PKTDecides ([] : CNF N) [] (D + 13) W Γc
              (numOnesBitPKT xs (iv + 1) b) ((c + 1).testBit b) sDec := by
            rw [hsDec]
            exact pkt_numOnes_dec_sDec (d := D + 13) (w := W) (iv + 1) (.inr rfl)
              (Nat.succ_le_succ hc) (by rw [hΓc]; exact List.mem_cons_self)
              hΓc_dp hfs_dp1 (by omega) hΓc_sz (Nat.le_refl _) hB1 hW_u
          have hDecRowI : ∀ j : Nat, PKTDecides ([] : CNF N) [] (D + 13) W Γc
              (numOnesBitPKT xs iv j) (c.testBit j) sDec := fun j => by
            rw [hsDec]
            exact pkt_numOnes_dec_sDec (d := D + 13) (w := W) iv (.inl rfl)
              hc (by rw [hΓc]; exact List.mem_cons_of_mem _ List.mem_cons_self)
              hΓc_dp hfs_dp (by omega) hΓc_sz hfs_sz (Nat.le_trans (hBitSz iv j (by omega)) hBitLe) hW_u
          let carFs := (List.range b).map fun j => numOnesBitPKT xs iv j
          have hcar_sz : (PKTFormula.andList carFs).size ≤ B ^ (2 * eN + eW0 + 4) * S :=
            numOnes_car_sz_le hB hS hw_le hblt hiv xs hBitSz
          have hcar_dp : PKTFormula.depth.maxDepth carFs ≤ D + 3 := by
            rw [PKTFormula.maxDepth_le_iff]; intro u hu
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; exact hBitDp iv j
          have hW_g : PKTFormula.size.sumSize Γc + 32 * (B ^ (2 * eN + eW0 + 4) * S) + 52 ≤ W := by omega
          have hBnds := numOnes_step_succ_xor_bounds (sDec := sDec) hB1 hB2 hcar_sz
            (size_pktXor_eq (numOnesBitPKT xs iv b) (.andList carFs)) hW_g hblt
          have hCar0 := pkt_decides_andList (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
            (Γ := Γc) (fs := carFs) (fun j => c.testBit j) (s := sDec)
            (fun j hj => by
              have hjb : j < b := by dsimp only [carFs] at hj; rwa [List.length_map, List.length_range] at hj
              rw [show carFs[j] = numOnesBitPKT xs iv j by simp only [carFs, List.getElem_map, List.getElem_range]]
              exact hDecRowI j)
            (by omega) (by dsimp only [PKTFormula.size] at hBnds; omega)
          rw [show carFs.length = b by simp [carFs]] at hCar0
          have h1d := hBitDp (iv + 1) b; have h2d := hBitDp iv b
          have hxdp_c : (PKTFormula.andList carFs).depth ≤ D + 4 := by simp only [PKTFormula.depth]; omega
          have hXor := pkt_decides_xor (hDecRowI b) hCar0 (by omega) hBnds.2.2.1
          rw [← testBit_succ_eq_xor c b] at hXor
          have hxd_le : (pktXor (numOnesBitPKT xs iv b) (.andList carFs)).depth ≤ D + 6 :=
            Nat.le_trans (depth_pktXor_le _ _) (by omega)
          have hd_iff : max (PKTFormula.depth.maxDepth Γc)
              (max (numOnesBitPKT xs (iv + 1) b).depth
                (pktXor (numOnesBitPKT xs iv b) (.andList carFs)).depth + 2) ≤ D + 13 :=
            Nat.max_le.mpr ⟨Nat.le_trans hΓc_dp (by omega), by omega⟩
          exact (pkt_iff_of_decides hA' hXor hd_iff hBnds.2.1).steps_le hBnds.2.2.2)
      rwa [List.length_range] at hm
    exact pkt_numOnes_cut_body xs (xs.getD iv (.const false)) (numOnesSuccBody xs wVal iv) Γc _
      hΓc rfl htr hbits hΓc_dp hfs_dp1 hsu_dp (by omega)
      (by rw [hfs_len]; exact numOnes_step_succ_fin hB hsDec hsDec_le hw_le hc rfl)

private theorem numOnes_bit_bound {B S eN nVal : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    (hn_le : nVal ≤ B ^ eN) :
    1 + (nVal + 1) * (4 + 2 * nVal * S) ≤ B ^ (2 * eN + 4) * S := by
  have hBn := p2_pow_pos (k := eN) hB
  have h1 : nVal + 1 ≤ 2 * B ^ eN := by omega
  have h2 : 4 + 2 * nVal * S ≤ 6 * (B ^ eN * S) := by
    have hmul := Nat.mul_le_mul_right S hn_le
    have hpos1 := Nat.mul_pos hBn hS
    rw [Nat.mul_assoc 2]; omega
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : (2 * B ^ eN) * (6 * (B ^ eN * S)) = 12 * (B ^ (2 * eN) * S) := by
    rw [show 2 * eN = eN + eN by omega, Nat.pow_add]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [← Nat.mul_assoc 2 6]
  have hpos := p2_le_mul_pow (k := 2 * eN) hB hS
  calc 1 + (nVal + 1) * (4 + 2 * nVal * S) ≤ 16 * (B ^ (2 * eN) * S) := by omega
    _ ≤ B ^ 4 * (B ^ (2 * eN) * S) := Nat.mul_le_mul_right _ (pow4_ge_16 hB)
    _ = B ^ (2 * eN + 4) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 4), ← Nat.pow_add]

private theorem numOnes_w_step_le {B S eN eW0 nVal iv xp0 xp1 pSz eqSz suSz : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S) (hn : nVal ≤ B ^ eN) (hiv : iv < nVal)
    (hxp0 : xp0 ≤ iv * S) (hxp1 : xp1 ≤ (iv + 1) * S)
    (hpSz : pSz ≤ 1 + (iv + 1) * (4 + 2 * xp0))
    (heq : eqSz ≤ B ^ (2 * eN + eW0 + 8) * S) (hsu : suSz ≤ B ^ (2 * eN + 2 * eW0 + 10) * S) :
    pSz + 4 * eqSz + 4 * suSz + 16 * xp1 + 32 * (B ^ (2 * eN + eW0 + 4) * S) + 64 ≤
      B ^ (4 * eN + 2 * eW0 + 19) * S := by
  let U := B ^ (2 * eN + 2 * eW0 + 10) * S
  let B2 := B ^ (2 * eN + 4) * S
  have h10 : 2 ^ 10 ≤ B ^ (2 * eN + 2 * eW0 + 10) :=
    Nat.le_trans (Nat.pow_le_pow_left hB 10) (p2_pow_le hB (by omega))
  have hU64 : 64 ≤ U := Nat.le_trans (by decide : 64 ≤ 2 ^ 10)
    (Nat.le_trans h10 (Nat.le_mul_of_pos_right _ hS))
  have hxp1B : xp1 ≤ B2 := by
    have h1 : iv + 1 ≤ 2 * B ^ eN := by have := p2_pow_pos (k := eN) hB; omega
    have h2 : (iv + 1) * S ≤ 2 * (B ^ eN * S) := by
      have := Nat.mul_le_mul_right S h1; rwa [Nat.mul_assoc] at this
    have h3 : 2 * B ^ eN ≤ B ^ (2 * eN + 4) := by
      calc 2 * B ^ eN ≤ B ^ 4 * B ^ eN := Nat.mul_le_mul_right _ (Nat.le_trans (by decide) (pow4_ge_16 hB))
        _ = B ^ (eN + 4) := by rw [Nat.mul_comm, ← Nat.pow_add]
        _ ≤ B ^ (2 * eN + 4) := p2_pow_le hB (by omega)
    have h4 := Nat.mul_le_mul_right S h3; rw [Nat.mul_assoc] at h4; dsimp only [B2]; omega
  have hpart : pSz ≤ B2 := by
    have h1 : 4 + 2 * xp0 ≤ 4 + 2 * nVal * S := by
      have := Nat.mul_le_mul_right S (show iv ≤ nVal by omega); rw [Nat.mul_assoc 2]; omega
    exact Nat.le_trans hpSz (Nat.le_trans (by have := Nat.mul_le_mul (show iv + 1 ≤ nVal + 1 by omega) h1; omega)
      (numOnes_bit_bound hB hS hn))
  have hBU : B2 ≤ U := p2_mul_pow_le hB (by omega)
  have hBWU : B ^ (2 * eN + eW0 + 4) * S ≤ U := p2_mul_pow_le hB (by omega)
  have h1U : eqSz ≤ U := Nat.le_trans heq (p2_mul_pow_le hB (by omega))
  have h64U : 64 * U ≤ B ^ (4 * eN + 2 * eW0 + 19) * S := by
    calc 64 * U ≤ B ^ 6 * U := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB 6)
      _ = B ^ (2 * eN + 2 * eW0 + 16) * S := by
          dsimp only [U]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 6), ← Nat.pow_add]
      _ ≤ B ^ (4 * eN + 2 * eW0 + 19) * S := p2_mul_pow_le hB (by omega)
  omega

private theorem pkt_numOnes_eqBody_bounds {N B D S eW0 eBit nVal wVal iv : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S) (hw_le : wVal ≤ B ^ eW0) (xs : List (PKTFormula N))
    (hBitDp : ∀ i b, (numOnesBitPKT xs i b).depth ≤ D + 3)
    (hBitSz : ∀ i b, i ≤ nVal → (numOnesBitPKT xs i b).size ≤ B ^ eBit * S) (hiv : iv < nVal) :
    (numOnesEqBody xs wVal iv).depth ≤ D + 6 ∧
    (numOnesEqBody xs wVal iv).size ≤ 16 * B ^ eW0 * (B ^ eBit * S) := by
  have hBw : 1 ≤ B ^ eW0 := p2_pow_pos hB
  refine ⟨?_, ?_⟩
  · simp only [numOnesEqBody, PKTFormula.depth]
    have hm : PKTFormula.depth.maxDepth ((List.range wVal).map (numOnesEqItem xs iv)) ≤ D + 5 := by
      rw [PKTFormula.maxDepth_le_iff]; intro g hg
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
      have h1 := hBitDp (iv + 1) b; have h2 := hBitDp iv b
      simp only [numOnesEqItem, PKTFormula.iff, PKTFormula.imp, PKTFormula.depth,
        PKTFormula.depth.maxDepth]; omega
    omega
  · simp only [numOnesEqBody, PKTFormula.size]
    have hs := PKTFormula.sumSize_le_length_mul (12 * (B ^ eBit * S))
      ((List.range wVal).map (numOnesEqItem xs iv)) (fun g hg => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
        have h1 := hBitSz (iv + 1) b hiv; have h2 := hBitSz iv b (Nat.le_of_lt hiv)
        have hpos := p2_le_mul_pow (k := eBit) hB hS
        simp only [numOnesEqItem, PKTFormula.iff, PKTFormula.imp, PKTFormula.size,
          PKTFormula.size.sumSize]; omega)
    rw [List.length_map, List.length_range] at hs
    have hpos : 1 ≤ B ^ eW0 * (B ^ eBit * S) := Nat.mul_pos hBw (p2_le_mul_pow hB hS)
    have hm := Nat.mul_le_mul_right (12 * (B ^ eBit * S)) hw_le
    rw [Nat.mul_left_comm (B ^ eW0) 12] at hm
    rw [Nat.mul_assoc 16]; omega

private theorem pkt_numOnes_succBody_bounds {N B D S eW0 eBit nVal wVal iv : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S) (hw_le : wVal ≤ B ^ eW0) (xs : List (PKTFormula N))
    (hBitDp : ∀ i b, (numOnesBitPKT xs i b).depth ≤ D + 3)
    (hBitSz : ∀ i b, i ≤ nVal → (numOnesBitPKT xs i b).size ≤ B ^ eBit * S) (hiv : iv < nVal) :
    (numOnesSuccBody xs wVal iv).depth ≤ D + 9 ∧
    (numOnesSuccBody xs wVal iv).size ≤ 64 * B ^ (2 * eW0) * (B ^ eBit * S) := by
  have hBw : 1 ≤ B ^ eW0 := p2_pow_pos hB
  refine ⟨?_, ?_⟩
  · simp only [numOnesSuccBody, PKTFormula.depth]
    have hm : PKTFormula.depth.maxDepth ((List.range wVal).map (numOnesSuccItem xs iv)) ≤ D + 8 := by
      rw [PKTFormula.maxDepth_le_iff]; intro g hg
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
      have h1 := hBitDp (iv + 1) b; have h2 := hBitDp iv b
      have hc : PKTFormula.depth.maxDepth ((List.range b).map fun j => numOnesBitPKT xs iv j) ≤ D + 3 := by
        rw [PKTFormula.maxDepth_le_iff]; intro u hu
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; exact hBitDp iv j
      have hxd := depth_pktXor_le (numOnesBitPKT xs iv b)
        (.andList ((List.range b).map fun j => numOnesBitPKT xs iv j))
      simp only [numOnesSuccItem, PKTFormula.iff, PKTFormula.imp, PKTFormula.depth,
        PKTFormula.depth.maxDepth] at hxd ⊢; omega
    omega
  · simp only [numOnesSuccBody, PKTFormula.size]
    have hs := PKTFormula.sumSize_le_length_mul (48 * B ^ eW0 * (B ^ eBit * S))
      ((List.range wVal).map (numOnesSuccItem xs iv)) (fun g hg => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
        have hblt : b < wVal := List.mem_range.mp hb
        have h1 := hBitSz (iv + 1) b hiv; have h2 := hBitSz iv b (Nat.le_of_lt hiv)
        have hcar := PKTFormula.sumSize_le_length_mul (B ^ eBit * S)
          ((List.range b).map fun j => numOnesBitPKT xs iv j) (fun u hu => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; exact hBitSz iv j (Nat.le_of_lt hiv))
        rw [List.length_map, List.length_range] at hcar
        have hcar2 : b * (B ^ eBit * S) ≤ B ^ eW0 * (B ^ eBit * S) :=
          Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt hblt) hw_le)
        have hpos : 1 ≤ B ^ eW0 * (B ^ eBit * S) := Nat.mul_pos hBw (p2_le_mul_pow hB hS)
        have hle1 : B ^ eBit * S ≤ B ^ eW0 * (B ^ eBit * S) := Nat.le_mul_of_pos_left _ hBw
        have hxs := size_pktXor_eq (numOnesBitPKT xs iv b)
          (.andList ((List.range b).map fun j => numOnesBitPKT xs iv j))
        rw [Nat.mul_assoc 48]
        simp only [numOnesSuccItem, PKTFormula.iff, PKTFormula.imp, PKTFormula.size,
          PKTFormula.size.sumSize] at hxs ⊢; omega)
    rw [List.length_map, List.length_range] at hs
    have hmul := Nat.mul_le_mul_right (48 * B ^ eW0 * (B ^ eBit * S)) hw_le
    have heq : B ^ eW0 * (48 * B ^ eW0 * (B ^ eBit * S)) = 48 * (B ^ (2 * eW0) * (B ^ eBit * S)) := by
      rw [Nat.mul_assoc 48, Nat.mul_left_comm (B ^ eW0) 48, ← Nat.mul_assoc (B ^ eW0),
        ← Nat.pow_add, show eW0 + eW0 = 2 * eW0 by omega]
    have hpos : 1 ≤ B ^ (2 * eW0) * (B ^ eBit * S) := Nat.mul_pos (p2_pow_pos hB) (p2_le_mul_pow hB hS)
    rw [Nat.mul_assoc 64]; omega

private theorem numOnes_step_steps_le {B eN eW0 sStep : Nat} (hB : 2 ≤ B)
    (hs : sStep = B ^ (4 * eN + 2 * eW0 + 18)) :
    B ^ (4 * eN + 2 * eW0 + 16) + 5 + (B ^ (4 * eN + 2 * eW0 + 16) + 5) + 1 ≤ sStep := by
  have h16 := Nat.le_trans (pow4_ge_16 hB) (p2_pow_le hB (show 4 ≤ 4 * eN + 2 * eW0 + 16 by omega))
  calc _ ≤ 4 * B ^ (4 * eN + 2 * eW0 + 16) := by omega
    _ ≤ B ^ 2 * B ^ (4 * eN + 2 * eW0 + 16) := Nat.mul_le_mul_right _ (p2_pow2_ge4 hB)
    _ = sStep := by rw [hs, ← Nat.pow_add]; congr 1; omega

private theorem numOnes_conj2_w_le {B S eN eW0 wVal rSz cSz W : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S) (hw_le : wVal ≤ B ^ eW0)
    (hW : W = B ^ (4 * eN + 2 * eW0 + 19) * S)
    (hc : cSz ≤ 1 + B ^ (3 * eN + 2 * eW0 + 13) * S) (hr : rSz ≤ 16 * (wVal + 1)) :
    cSz + rSz + 4 ≤ W := by
  have h64 : 64 ≤ B ^ 6 := Nat.pow_le_pow_left hB 6
  have h1 : 64 * (B ^ (3 * eN + 2 * eW0 + 13) * S) ≤ W := by
    calc 64 * (B ^ (3 * eN + 2 * eW0 + 13) * S)
        ≤ B ^ 6 * (B ^ (3 * eN + 2 * eW0 + 13) * S) := Nat.mul_le_mul_right _ h64
      _ = B ^ (3 * eN + 2 * eW0 + 19) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 6), ← Nat.pow_add]
      _ ≤ W := by rw [hW]; exact p2_mul_pow_le hB (by omega)
  have hpos := p2_le_mul_pow (k := 3 * eN + 2 * eW0 + 13) hB hS
  have hle : wVal ≤ B ^ (3 * eN + 2 * eW0 + 13) * S :=
    Nat.le_trans hw_le (Nat.le_trans (p2_pow_le hB (by omega)) (Nat.le_mul_of_pos_right _ hS))
  omega

private theorem numOnes_fin_steps_le {B eN eW0 nVal wVal sStep eK : Nat}
    (hB : 2 ≤ B) (hn_le : nVal ≤ B ^ eN) (hw_le : wVal ≤ B ^ eW0)
    (hs : sStep = B ^ (4 * eN + 2 * eW0 + 18)) (hk : eK = 5 * eN + 2 * eW0 + 22) :
    16 * wVal + 1 + (sStep * nVal + 1) + 1 ≤ B ^ eK := by
  have h1 : sStep * nVal ≤ B ^ (5 * eN + 2 * eW0 + 18) := by
    have h1a := Nat.mul_le_mul_left sStep hn_le
    have heq : sStep * B ^ eN = B ^ (5 * eN + 2 * eW0 + 18) := by
      rw [hs, ← Nat.pow_add]; congr 1; omega
    omega
  have hpos := p2_pow_pos (k := 5 * eN + 2 * eW0 + 18) hB
  have h16w : 16 * wVal ≤ 8 * B ^ (5 * eN + 2 * eW0 + 18) := by
    have hw2a := Nat.mul_le_mul_right 2 hw_le
    have hw2b : B ^ eW0 * 2 ≤ B ^ (eW0 + 1) := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ hB
    have hw2c : wVal * 2 ≤ B ^ (5 * eN + 2 * eW0 + 18) :=
      Nat.le_trans (Nat.le_trans hw2a hw2b) (p2_pow_le hB (by omega))
    omega
  calc 16 * wVal + 1 + (sStep * nVal + 1) + 1 ≤ 16 * B ^ (5 * eN + 2 * eW0 + 18) := by omega
    _ ≤ B ^ 4 * B ^ (5 * eN + 2 * eW0 + 18) := Nat.mul_le_mul_right _ (pow4_ge_16 hB)
    _ = B ^ eK := by rw [hk, ← Nat.pow_add]; congr 1; omega

private theorem pkt_derives_numOnesForm_body (X Y : Nat) (nTerm wTerm : NumTerm)
    (hY_X : Y ≠ X) (hY_n : nTerm.hasStrVar Y = false) (hY_w : wTerm.hasStrVar Y = false)
    (N B D S : Nat) (hB : 2 ≤ B) (hS : 1 ≤ S)
    (ρ : Nat → Nat) (E : Nat → List (PKTFormula N))
    (hρ : ∀ x, ρ x ≤ B) (hE : PKTEnvBounded B D S E) :
    let nVal := nTerm.evalLen ρ (fun U => (E U).length)
    let wVal := wTerm.evalLen ρ (fun U => (E U).length)
    let wit := numOnesWitPKT (E X) nVal wVal
    wit.length = (NumTerm.mul (.add nTerm .one) wTerm).evalLen ρ (fun U => (E U).length) ∧
    (∀ f ∈ wit, f.depth ≤ D + 3 ∧ f.size ≤ B ^ (2 * nTerm.polyExp + 4) * S) ∧
    PKTDerives ([] : CNF N) [] (D + 13) (B ^ (4 * nTerm.polyExp + 2 * wTerm.polyExp + 19) * S)
      ⟨[], [pktTranslate ρ (updateEnv E Y wit) (numOnesForm X Y nTerm wTerm)]⟩
      (B ^ (5 * nTerm.polyExp + 2 * wTerm.polyExp + 22)) := by
  let eN := nTerm.polyExp
  let eW0 := wTerm.polyExp
  let eBit := 2 * eN + 4
  let eP := 4 * eN + 2 * eW0 + 19
  let eK := 5 * eN + 2 * eW0 + 22
  let nVal := nTerm.evalLen ρ (fun U => (E U).length)
  let wVal := wTerm.evalLen ρ (fun U => (E U).length)
  let xs := E X
  let wit := numOnesWitPKT xs nVal wVal
  let E' := updateEnv E Y wit
  have hn_le : nVal ≤ B ^ eN := NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 nTerm
  have hw_le : wVal ≤ B ^ eW0 := NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 wTerm
  have hL_eq : (fun U => (E' U).length) = updateEnv (fun U => (E U).length) Y wit.length :=
    fun_len_update E Y wit
  have hnE' : nTerm.evalLen ρ (fun U => (E' U).length) = nVal := by
    rw [hL_eq]; exact evalLen_updateStr_unused Y wit.length ρ _ nTerm hY_n
  have hwE' : wTerm.evalLen ρ (fun U => (E' U).length) = wVal := by
    rw [hL_eq]; exact evalLen_updateStr_unused Y wit.length ρ _ wTerm hY_w
  have hEX' : E' X = xs := updateEnv_ne E wit (Ne.symm hY_X)
  have hxs_b : ∀ f ∈ xs, f.depth ≤ D ∧ f.size ≤ S := hE.2 X
  have h16 : 16 ≤ B ^ 4 := pow4_ge_16 hB
  have hBn : 1 ≤ B ^ eN := p2_pow_pos hB
  have hBw : 1 ≤ B ^ eW0 := p2_pow_pos hB
  have hbit_bound : 1 + (nVal + 1) * (4 + 2 * nVal * S) ≤ B ^ eBit * S := numOnes_bit_bound hB hS hn_le
  refine ⟨by dsimp only [wit, nVal, wVal, NumTerm.evalLen]; rw [numOnesWitPKT_length], fun f hf => ?_, ?_⟩
  · have hb := numOnesWitPKT_bounds hS xs hxs_b nVal wVal f hf
    exact ⟨hb.1, Nat.le_trans hb.2 hbit_bound⟩
  · let W := B ^ eP * S
    let iVar := max nTerm.maxVar wTerm.maxVar + 1
    have hBitSz : ∀ i b, i ≤ nVal → (numOnesBitPKT xs i b).size ≤ B ^ eBit * S := fun i b hi => by
      have h1 := size_numOnesBitPKT_le hS xs hxs_b i b
      have h2 := Nat.mul_le_mul (show i + 1 ≤ nVal + 1 by omega)
        (show 4 + 2 * i * S ≤ 4 + 2 * nVal * S by
          have := Nat.mul_le_mul_right S (Nat.mul_le_mul_left 2 hi); omega)
      omega
    have hBitDp : ∀ i b, (numOnesBitPKT xs i b).depth ≤ D + 3 :=
      fun i b => depth_numOnesBitPKT_le hS xs hxs_b i b
    have hPowW : ∀ (c a₁ a₂ : Nat), c ≤ B ^ 8 → a₁ ≤ 4 * eN → a₂ ≤ 2 * eW0 →
        c * (B ^ a₁ * B ^ a₂ * S) ≤ W := fun c a₁ a₂ hc ha₁ ha₂ => by
      calc c * (B ^ a₁ * B ^ a₂ * S)
            ≤ B ^ 8 * (B ^ (a₁ + a₂) * S) := by rw [Nat.pow_add]; exact Nat.mul_le_mul hc (Nat.le_refl _)
        _ = B ^ (a₁ + a₂ + 8) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 8), ← Nat.pow_add]
        _ ≤ B ^ eP * S := p2_mul_pow_le hB (by dsimp only [eP]; omega)
    have h256 : 256 ≤ B ^ 8 := Nat.pow_le_pow_left hB 8
    have hPosBig : 1 ≤ B ^ (4 * eN) * B ^ (2 * eW0) * S :=
      Nat.mul_pos (Nat.mul_pos (p2_pow_pos hB) (p2_pow_pos hB)) hS
    let row0EqF := pktTranslate ρ E' (binEqForm (rowBV Y .zero wTerm) zeroBV wTerm)
    let stepF (iv : Nat) := pktTranslate (updateEnv ρ iVar iv) E'
      (.and
        (.imp (.neg (.mem (.var iVar) X))
          (binEqForm (rowBV Y (.add (.var iVar) .one) wTerm) (rowBV Y (.var iVar) wTerm) wTerm))
        (.imp (.mem (.var iVar) X)
          (binSuccForm (rowBV Y (.var iVar) wTerm) (rowBV Y (.add (.var iVar) .one) wTerm) wTerm)))
    have hnum_eq : pktTranslate ρ E' (numOnesForm X Y nTerm wTerm) =
        .andList [row0EqF, .andList ((List.range nVal).map stepF)] := by
      dsimp only [numOnesForm, pktTranslate, row0EqF, stepF, iVar]; rw [hnE']
    have hrow0_eq : row0EqF =
        .andList ((List.range wVal).map fun b => (numOnesBitPKT xs 0 b).iff (.const false)) := by
      dsimp only [row0EqF, binEqForm, rowBV, zeroBV, SigmaB0Form.iff, SigmaB0Form.imp, pktTranslate]
      rw [hwE']
      congr 1; apply List.map_congr_left; intro b hb
      have hblt : b < wVal := List.mem_range.mp hb
      simp only [NumTerm.evalLen, updateEnv_same, Nat.zero_mul, Nat.zero_add,
        E', updateEnv_same, PKTFormula.iff, PKTFormula.imp]
      have h0b := numOnesWitPKT_getD xs nVal wVal 0 b (Nat.zero_le nVal) hblt
      simp only [Nat.zero_mul, Nat.zero_add] at h0b
      exact congrArg (fun u => u.iff (.const false)) h0b
    have hrow0_dp : row0EqF.depth ≤ D + 6 := by
      rw [hrow0_eq]; simp only [PKTFormula.depth]
      have hm : PKTFormula.depth.maxDepth
          ((List.range wVal).map fun b => (numOnesBitPKT xs 0 b).iff (.const false)) ≤ 3 := by
        rw [PKTFormula.maxDepth_le_iff]; intro g hg
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
        simp only [numOnesBitPKT_zero, PKTFormula.iff, PKTFormula.imp, PKTFormula.depth,
          PKTFormula.depth.maxDepth]; omega
      omega
    have hrow0_sz : row0EqF.size ≤ 16 * (wVal + 1) := by
      rw [hrow0_eq]; simp only [PKTFormula.size]
      have hs := PKTFormula.sumSize_le_length_mul 15
        ((List.range wVal).map fun b => (numOnesBitPKT xs 0 b).iff (.const false)) (fun g hg => by
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
          simp only [numOnesBitPKT_zero, PKTFormula.iff, PKTFormula.imp, PKTFormula.size,
            PKTFormula.size.sumSize]; omega)
      rw [List.length_map, List.length_range] at hs; omega
    have hrow0_der : PKTDerives ([] : CNF N) [] (D + 13) W ⟨[], [row0EqF]⟩ (16 * wVal + 1) := by
      rw [hrow0_eq]
      have hbr : PKTDerivesL ([] : CNF N) [] (D + 13) W
          (((List.range wVal).map fun b => (numOnesBitPKT xs 0 b).iff (.const false)).map
            fun f => ⟨[], [f]⟩) (16 * wVal) := by
        rw [List.map_map]
        have hm := PKTDerivesL.of_forall_mem (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
          (List.range wVal) (fun b => ⟨[], [(numOnesBitPKT xs 0 b).iff (.const false)]⟩) 16
          (fun b _ => by
            rw [numOnesBitPKT_zero]
            have hW256 : 256 ≤ W := Nat.le_trans (Nat.le_mul_of_pos_right 256 hPosBig)
              (hPowW 256 (4 * eN) (2 * eW0) h256 (Nat.le_refl _) (Nat.le_refl _))
            have hA : PKTDecides ([] : CNF N) [] (D + 13) W [] (.orList []) false 1 :=
              PKTDerives.orL [] PKTDerivesL.nil (by vpkt_depth) (by vpkt_size)
            have hB' : PKTDecides ([] : CNF N) [] (D + 13) W [] (.const false) false 2 :=
              PKTDerives.constFalseL List.mem_cons_self (by vpkt_depth) (by vpkt_size)
            exact pkt_iff_of_decides hA hB' (by vpkt_depth) (by vpkt_size))
        rwa [List.length_range] at hm
      exact PKTDerives.andR _ hbr
        (by rw [← hrow0_eq]; simp only [PKTSequent.depth, PKTFormula.depth.maxDepth]; omega)
        (by
          have hW : 16 * (wVal + 1) + 4 ≤ W := by
            have h1 : 16 * (wVal + 1) + 4 ≤ 64 * (B ^ 0 * B ^ eW0 * S) := by
              have : 1 ≤ B ^ eW0 * S := Nat.mul_pos hBw hS
              have : wVal ≤ B ^ eW0 * S := Nat.le_trans hw_le (Nat.le_mul_of_pos_right _ hS)
              simp only [Nat.pow_zero, Nat.one_mul]; omega
            exact Nat.le_trans h1 (hPowW 64 0 eW0 (by omega) (Nat.zero_le _) (by omega))
          rw [← hrow0_eq]; simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega)
    let eqBody (iv : Nat) : PKTFormula N := numOnesEqBody xs wVal iv
    let succBody (iv : Nat) : PKTFormula N := numOnesSuccBody xs wVal iv
    have hrow_bit : ∀ tRow ρ' kVar (iVal b : Nat), iVal ≤ nVal → b < wVal →
        tRow.evalLen (updateEnv ρ' kVar b) (fun U => (E' U).length) = iVal →
        wTerm.evalLen (updateEnv ρ' kVar b) (fun U => (E' U).length) = wVal →
        pktTranslate (updateEnv ρ' kVar b) E' ((rowBV Y tRow wTerm).bitAt (.var kVar)) =
          numOnesBitPKT xs iVal b := fun tRow ρ' kVar iVal b hi hb ht hw => by
      simp only [rowBV, pktTranslate, NumTerm.evalLen, updateEnv_same, ht, hw]
      dsimp only [E', wit]; rw [updateEnv_same]
      exact numOnesWitPKT_getD xs nVal wVal iVal b hi hb
    have hstep_eq : ∀ iv < nVal,
        stepF iv = .andList [(PKTFormula.neg (xs.getD iv (.const false))).imp (eqBody iv),
          (xs.getD iv (.const false)).imp (succBody iv)] := fun iv hiv => by
      have hw1 : wTerm.evalLen (updateEnv ρ iVar iv) (fun U => (E' U).length) = wVal := by
        rw [evalLen_update_above wTerm ρ _ iVar iv (by dsimp only [iVar]; omega), hwE']
      have heq1 : pktTranslate (updateEnv ρ iVar iv) E'
          (binEqForm (rowBV Y (.add (.var iVar) .one) wTerm) (rowBV Y (.var iVar) wTerm) wTerm) =
          eqBody iv := by
        let kVar := max (max (rowBV Y (.add (.var iVar) .one) wTerm).boundVar
          (rowBV Y (.var iVar) wTerm).boundVar) wTerm.maxVar + 1
        have hk_gt : max iVar wTerm.maxVar < kVar := by dsimp only [kVar, rowBV, NumTerm.maxVar]; omega
        unfold binEqForm
        simp only [SigmaB0Form.iff, SigmaB0Form.imp, pktTranslate, hw1, eqBody, numOnesEqBody]
        congr 1; apply List.map_congr_left; intro b hb
        dsimp only [numOnesEqItem, PKTFormula.iff, PKTFormula.imp]
        have hblt : b < wVal := List.mem_range.mp hb
        have hw2 : wTerm.evalLen (updateEnv (updateEnv ρ iVar iv) kVar b) (fun U => (E' U).length) = wVal := by
          rw [evalLen_update_above wTerm _ _ kVar b (by omega), hw1]
        have hiv2 : updateEnv (updateEnv ρ iVar iv) kVar b iVar = iv := by
          rw [updateEnv_ne _ _ (by omega), updateEnv_same]
        rw [hrow_bit (.add (.var iVar) .one) _ kVar (iv + 1) b hiv hblt (by simp only [NumTerm.evalLen, hiv2]) hw2,
            hrow_bit (.var iVar) _ kVar iv b (Nat.le_of_lt hiv) hblt hiv2 hw2]
      have heq2 : pktTranslate (updateEnv ρ iVar iv) E'
          (binSuccForm (rowBV Y (.var iVar) wTerm) (rowBV Y (.add (.var iVar) .one) wTerm) wTerm) =
          succBody iv := by
        let kVar := max (max (rowBV Y (.var iVar) wTerm).boundVar
          (rowBV Y (.add (.var iVar) .one) wTerm).boundVar) wTerm.maxVar + 1
        let jVar := kVar + 1
        have hk_gt : max iVar wTerm.maxVar < kVar := by dsimp only [kVar, rowBV, NumTerm.maxVar]; omega
        unfold binSuccForm
        simp only [SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, pktTranslate, hw1,
          succBody, numOnesSuccBody]
        congr 1; apply List.map_congr_left; intro b hb
        dsimp only [numOnesSuccItem, PKTFormula.iff, PKTFormula.imp, pktXor]
        have hblt : b < wVal := List.mem_range.mp hb
        have hw2 : wTerm.evalLen (updateEnv (updateEnv ρ iVar iv) kVar b) (fun U => (E' U).length) = wVal := by
          rw [evalLen_update_above wTerm _ _ kVar b (by omega), hw1]
        have hiv2 : updateEnv (updateEnv ρ iVar iv) kVar b iVar = iv := by
          rw [updateEnv_ne _ _ (by omega), updateEnv_same]
        have hcarry : ((List.range ((NumTerm.var kVar).evalLen (updateEnv (updateEnv ρ iVar iv) kVar b)
            (fun U => (E' U).length))).map fun j =>
            pktTranslate (updateEnv (updateEnv (updateEnv ρ iVar iv) kVar b) jVar j) E'
              ((rowBV Y (.var iVar) wTerm).bitAt (.var jVar))) =
            (List.range b).map fun j => numOnesBitPKT xs iv j := by
          simp only [NumTerm.evalLen, updateEnv_same]
          apply List.map_congr_left; intro j hj
          have hjlt : j < b := List.mem_range.mp hj
          have hi3 : updateEnv (updateEnv (updateEnv ρ iVar iv) kVar b) jVar j iVar = iv := by
            rw [updateEnv_ne _ _ (by dsimp only [jVar]; omega), hiv2]
          have hw3 : wTerm.evalLen (updateEnv (updateEnv (updateEnv ρ iVar iv) kVar b) jVar j)
              (fun U => (E' U).length) = wVal := by
            rw [evalLen_update_above wTerm _ _ jVar j (by dsimp only [jVar]; omega), hw2]
          exact hrow_bit (.var iVar) _ jVar iv j (Nat.le_of_lt hiv) (Nat.lt_trans hjlt hblt) hi3 hw3
        rw [hrow_bit (.add (.var iVar) .one) _ kVar (iv + 1) b hiv hblt (by simp only [NumTerm.evalLen, hiv2]) hw2,
            hrow_bit (.var iVar) _ kVar iv b (Nat.le_of_lt hiv) hblt hiv2 hw2, hcarry]
      dsimp only [stepF, SigmaB0Form.imp, pktTranslate, PKTFormula.imp]
      rw [heq1, heq2]; simp only [NumTerm.evalLen, updateEnv_same, hEX']
    have heqBody_bounds : ∀ iv < nVal,
        (eqBody iv).depth ≤ D + 6 ∧ (eqBody iv).size ≤ 16 * B ^ eW0 * (B ^ eBit * S) :=
      fun iv hiv => pkt_numOnes_eqBody_bounds hB hS hw_le xs hBitDp hBitSz hiv
    have hsuccBody_bounds : ∀ iv < nVal,
        (succBody iv).depth ≤ D + 9 ∧ (succBody iv).size ≤ 64 * B ^ (2 * eW0) * (B ^ eBit * S) :=
      fun iv hiv => pkt_numOnes_succBody_bounds hB hS hw_le xs hBitDp hBitSz hiv
    have hPowW_ext : ∀ (c a : Nat), c ≤ B ^ 6 → a ≤ 4 * eN + 2 * eW0 + 13 → c * (B ^ a * S) ≤ W :=
      fun c a hc ha => by
        calc c * (B ^ a * S) ≤ B ^ 6 * (B ^ a * S) := Nat.mul_le_mul_right _ hc
          _ = B ^ (a + 6) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 6), ← Nat.pow_add]
          _ ≤ B ^ eP * S := p2_mul_pow_le hB (by dsimp only [eP]; omega)
    have h64 : 64 ≤ B ^ 6 := Nat.pow_le_pow_left hB 6
    have hEqW_bound : ∀ iv < nVal, (eqBody iv).size ≤ B ^ (2 * eN + eW0 + 8) * S := fun iv hiv => by
      calc (eqBody iv).size ≤ 16 * B ^ eW0 * (B ^ eBit * S) := (heqBody_bounds iv hiv).2
        _ ≤ B ^ 4 * B ^ eW0 * (B ^ eBit * S) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h16)
        _ = B ^ (2 * eN + eW0 + 8) * S := by
            dsimp only [eBit]; rw [Nat.mul_assoc, ← Nat.mul_assoc (B ^ 4),
              ← Nat.mul_assoc (B ^ 4 * B ^ eW0), ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
    have hSuccW_bound : ∀ iv < nVal, (succBody iv).size ≤ B ^ (2 * eN + 2 * eW0 + 10) * S := fun iv hiv => by
      calc (succBody iv).size ≤ 64 * B ^ (2 * eW0) * (B ^ eBit * S) := (hsuccBody_bounds iv hiv).2
        _ ≤ B ^ 6 * B ^ (2 * eW0) * (B ^ eBit * S) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h64)
        _ = B ^ (2 * eN + 2 * eW0 + 10) * S := by
            dsimp only [eBit]; rw [Nat.mul_assoc, ← Nat.mul_assoc (B ^ 6),
              ← Nat.mul_assoc (B ^ 6 * B ^ (2 * eW0)), ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
    have hStepSz : ∀ iv < nVal, (stepF iv).size ≤ B ^ (2 * eN + 2 * eW0 + 13) * S := fun iv hiv => by
      rw [hstep_eq iv hiv]
      have hxsz : (xs.getD iv (.const false)).size ≤ S := by
        by_cases hlt : iv < xs.length
        · exact (hxs_b _ (getD_mem_of_lt hlt)).2
        · rw [getD_eq_none_of_ge (Nat.not_lt.mp hlt)]; exact hS
      have h1 := hEqW_bound iv hiv
      have h2 := hSuccW_bound iv hiv
      let U := B ^ (2 * eN + 2 * eW0 + 10) * S
      have hU6 : 6 ≤ U := by
        have h10 : 8 ≤ B ^ (2 * eN + 2 * eW0 + 10) := Nat.le_trans (pow3_ge_8 hB) (p2_pow_le hB (by omega))
        have hle := Nat.le_mul_of_pos_right (B ^ (2 * eN + 2 * eW0 + 10)) hS
        omega
      have h1U : (eqBody iv).size ≤ U := Nat.le_trans h1 (p2_mul_pow_le hB (by omega))
      have hSU : S ≤ U := Nat.le_mul_of_pos_left S (p2_pow_pos hB)
      have h8 := pow3_ge_8 hB
      simp only [PKTFormula.size, PKTFormula.size.sumSize, PKTFormula.imp]
      calc 1 + (1 + (1 + (1 + (xs.getD iv (.const false)).size) + ((eqBody iv).size + 0)) +
              (1 + (1 + (xs.getD iv (.const false)).size + ((succBody iv).size + 0)) + 0))
            ≤ 8 * U := by dsimp only [U] at h1U hSU hU6 ⊢; omega
        _ ≤ B ^ 3 * U := Nat.mul_le_mul_right _ h8
        _ = B ^ (2 * eN + 2 * eW0 + 13) * S := by
            dsimp only [U]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
    have hStepDp : ∀ iv < nVal, (stepF iv).depth ≤ D + 11 := fun iv hiv => by
      rw [hstep_eq iv hiv]
      have hxdp : (xs.getD iv (.const false)).depth ≤ D := by
        by_cases hlt : iv < xs.length
        · exact (hxs_b _ (getD_mem_of_lt hlt)).1
        · rw [getD_eq_none_of_ge (Nat.not_lt.mp hlt)]; exact Nat.zero_le D
      have h1 := (heqBody_bounds iv hiv).1; have h2 := (hsuccBody_bounds iv hiv).1
      simp only [PKTFormula.depth, PKTFormula.depth.maxDepth, PKTFormula.imp]; omega
    have hW_step : ∀ iv < nVal,
        (exPartitionF (xPrefix xs iv)).size + 4 * (numOnesEqBody xs wVal iv).size +
        4 * (numOnesSuccBody xs wVal iv).size + 16 * PKTFormula.size.sumSize (xPrefix xs (iv + 1)) +
        32 * (B ^ (2 * eN + eW0 + 4) * S) + 64 ≤ W := fun iv hiv => by
      have hpSz := size_exPartitionF_le (xPrefix xs iv)
      rw [xPrefix_length] at hpSz
      exact numOnes_w_step_le hB hS hn_le hiv (xPrefix_bounds hS xs hxs_b iv).2
        (xPrefix_bounds hS xs hxs_b (iv + 1)).2 hpSz (hEqW_bound iv hiv) (hSuccW_bound iv hiv)
    let sStep := B ^ (4 * eN + 2 * eW0 + 18)
    have hstep_der : ∀ iv < nVal, PKTDerives ([] : CNF N) [] (D + 13) W ⟨[], [stepF iv]⟩ sStep := by
      intro iv hiv
      rw [hstep_eq iv hiv]
      have hxdp : (xs.getD iv (.const false)).depth ≤ D := by
        have h1 := (xPrefix_bounds hS xs hxs_b (iv + 1)).1
        simp only [xPrefix, PKTFormula.depth.maxDepth] at h1; omega
      have hxsz : (xs.getD iv (.const false)).size ≤ PKTFormula.size.sumSize (xPrefix xs (iv + 1)) :=
        PKTFormula.size_le_sumSize_of_mem (fs := xPrefix xs (iv + 1)) List.mem_cons_self
      have hWiv := hW_step iv hiv
      have hbr1_s := pkt_numOnes_step_eq (W := W) hB hS xs hxs_b hn_le hw_le hiv hBitSz hBitDp
        (heqBody_bounds iv hiv).1
        (Nat.le_trans (by
          have := Nat.mul_le_mul_left 16 (p2_mul_pow_le hB (show 2 * eN + 4 ≤ 2 * eN + eW0 + 4 by omega)
            (S := S))
          omega) hWiv)
      have hbr2_s := pkt_numOnes_step_succ (W := W) hB hS xs hxs_b hn_le hw_le hiv hBitSz hBitDp
        (hsuccBody_bounds iv hiv).1 (by dsimp only [W] at hWiv ⊢; omega)
      have himp1 := pkt_impR hbr1_s
        (by
          simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.imp, PKTFormula.depth]
          have h1 := (heqBody_bounds iv hiv).1; dsimp only [eqBody] at h1; omega)
        (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.imp, PKTFormula.size]; omega)
      have himp2 := pkt_impR hbr2_s
        (by
          simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.imp, PKTFormula.depth]
          have h2 := (hsuccBody_bounds iv hiv).1; dsimp only [succBody] at h2; omega)
        (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.imp, PKTFormula.size]; omega)
      have h1dp := hStepDp iv hiv; have h1sz := hStepSz iv hiv
      have h2w := hPowW_ext 64 (2 * eN + 2 * eW0 + 13) h64 (by omega)
      have hpos := p2_le_mul_pow (k := 2 * eN + 2 * eW0 + 13) hB hS
      have hand := pkt_andR2 himp1 himp2
        (by rw [← hstep_eq iv hiv]; simp only [PKTSequent.depth, PKTFormula.depth.maxDepth]; omega)
        (by rw [← hstep_eq iv hiv]; simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega)
      exact hand.steps_le (numOnes_step_steps_le hB rfl)
    have hall_steps : PKTDerivesL ([] : CNF N) [] (D + 13) W
        (((List.range nVal).map stepF).map fun f => ⟨[], [f]⟩) (sStep * nVal) := by
      rw [List.map_map]
      have hm := PKTDerivesL.of_forall_mem (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
        (List.range nVal) (fun iv => ⟨[], [stepF iv]⟩) sStep (fun iv hiv => hstep_der iv (List.mem_range.mp hiv))
      rwa [List.length_range] at hm
    have hconj2_dp : (PKTFormula.andList ((List.range nVal).map stepF)).depth ≤ D + 12 := by
      simp only [PKTFormula.depth]
      have hm : PKTFormula.depth.maxDepth ((List.range nVal).map stepF) ≤ D + 11 := by
        rw [PKTFormula.maxDepth_le_iff]; intro g hg
        obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hg; exact hStepDp iv (List.mem_range.mp hiv)
      omega
    have hconj2_sz : (PKTFormula.andList ((List.range nVal).map stepF)).size ≤
        1 + B ^ (3 * eN + 2 * eW0 + 13) * S := by
      simp only [PKTFormula.size]
      have hs := PKTFormula.sumSize_le_length_mul (B ^ (2 * eN + 2 * eW0 + 13) * S)
        ((List.range nVal).map stepF) (fun g hg => by
          obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hg; exact hStepSz iv (List.mem_range.mp hiv))
      rw [List.length_map, List.length_range] at hs
      have hm := Nat.mul_le_mul_right (B ^ (2 * eN + 2 * eW0 + 13) * S) hn_le
      have heq : B ^ eN * (B ^ (2 * eN + 2 * eW0 + 13) * S) = B ^ (3 * eN + 2 * eW0 + 13) * S := by
        rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      omega
    have hW_conj2 : (PKTFormula.andList ((List.range nVal).map stepF)).size + row0EqF.size + 4 ≤ W :=
      numOnes_conj2_w_le hB hS hw_le rfl hconj2_sz hrow0_sz
    have hconj2 := PKTDerives.andR ((List.range nVal).map stepF) hall_steps
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth] at hconj2_dp ⊢; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega)
    rw [hnum_eq]
    have hfin := pkt_andR2 hrow0_der hconj2
      (by simp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth] at hconj2_dp ⊢; omega)
      (by
        dsimp only [PKTSequent.size, PKTFormula.size.sumSize]
        have : (PKTFormula.andList [row0EqF, .andList ((List.range nVal).map stepF)]).size =
            1 + (row0EqF.size + ((PKTFormula.andList ((List.range nVal).map stepF)).size + 0)) := rfl
        omega)
    exact hfin.steps_le (numOnes_fin_steps_le hB hn_le hw_le rfl rfl)

/-- **Constant-Depth Polynomial-Size `PKT` Derivation of `NUMONES` (`pkt_derives_numOnesForm`):**
for any `X, Y, nTerm, wTerm` with `Y ≠ X` and `Y` unused in `nTerm, wTerm`, `PKT` proves
`⇒ ⟦numOnesForm X Y nTerm wTerm⟧_{ρ, E[Y ↦ numOnesWitPKT]}` at constant depth `D + 13` and
polynomial sequent size and step count. -/
theorem pkt_derives_numOnesForm (X Y : Nat) (nTerm wTerm : NumTerm)
    (hY_X : Y ≠ X) (hY_n : nTerm.hasStrVar Y = false) (hY_w : wTerm.hasStrVar Y = false) :
    ∃ (dN eW eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E →
        let nVal := nTerm.evalLen ρ (fun U => (E U).length)
        let wVal := wTerm.evalLen ρ (fun U => (E U).length)
        let wit := numOnesWitPKT (E X) nVal wVal
        wit.length = (NumTerm.mul (.add nTerm .one) wTerm).evalLen ρ (fun U => (E U).length) ∧
        (∀ f ∈ wit, f.depth ≤ D + dN ∧ f.size ≤ B ^ eW * S) ∧
        PKTDerives ([] : CNF N) [] (D + 13) (B ^ eP * S)
          ⟨[], [pktTranslate ρ (updateEnv E Y wit) (numOnesForm X Y nTerm wTerm)]⟩
          (B ^ eK) :=
  ⟨3, 2 * nTerm.polyExp + 4, 4 * nTerm.polyExp + 2 * wTerm.polyExp + 19,
   5 * nTerm.polyExp + 2 * wTerm.polyExp + 22,
   fun N B D S hB hS ρ E hρ hE =>
     pkt_derives_numOnesForm_body X Y nTerm wTerm hY_X hY_n hY_w N B D S hB hS ρ E hρ hE⟩

end PNP.VTC0ToTC0FregeTranslation
