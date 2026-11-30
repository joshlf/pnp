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
      · have hmem : (E X).getD k (.const false) ∈ E X := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          exact List.getElem_mem hk
        have := (hE.2 X _ hmem).1; omega
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        exact Nat.zero_le _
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
      · have hmem : (E X).getD k (.const false) ∈ E X := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          exact List.getElem_mem hk
        exact (hE.2 X _ hmem).2
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        exact hS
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

private theorem pkt_env_congr_quant (x : Nat) (b : NumTerm) (φ : SigmaB0Form) (d₁ e₁ : Nat)
    (h₁ : ∀ (N B D S sBit d w : Nat), 2 ≤ B → 1 ≤ S → 1 ≤ sBit →
      ∀ (ρ : Nat → Nat) (E₁ E₂ : Nat → List (PKTFormula N)) (Γ_ctx : List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E₁ → PKTEnvBounded B D S E₂ →
        (∀ X, (E₁ X).length = (E₂ X).length) →
        (∀ X k, k < (E₁ X).length →
          PKTDerives ([] : CNF N) [] d w
            ⟨(E₁ X).getD k (.const false) :: Γ_ctx, [(E₂ X).getD k (.const false)]⟩ sBit ∧
          PKTDerives ([] : CNF N) [] d w
            ⟨(E₂ X).getD k (.const false) :: Γ_ctx, [(E₁ X).getD k (.const false)]⟩ sBit) →
        max (PKTFormula.depth.maxDepth Γ_ctx) (D + d₁) ≤ d →
        PKTFormula.size.sumSize Γ_ctx + B ^ e₁ * S + 16 ≤ w →
        PKTDerives ([] : CNF N) [] d w
          ⟨pktTranslate ρ E₁ φ :: Γ_ctx, [pktTranslate ρ E₂ φ]⟩ (B ^ e₁ * sBit) ∧
        PKTDerives ([] : CNF N) [] d w
          ⟨pktTranslate ρ E₂ φ :: Γ_ctx, [pktTranslate ρ E₁ φ]⟩ (B ^ e₁ * sBit))
    (N B D S sBit d w : Nat) (hB : 2 ≤ B) (hS : 1 ≤ S) (hsBit : 1 ≤ sBit)
    (ρ : Nat → Nat) (E₁ E₂ : Nat → List (PKTFormula N)) (Γ_ctx : List (PKTFormula N))
    (hρ : ∀ y, ρ y ≤ B) (hE₁ : PKTEnvBounded B D S E₁) (hE₂ : PKTEnvBounded B D S E₂)
    (hlen : ∀ X, (E₁ X).length = (E₂ X).length)
    (hbits : ∀ X k, k < (E₁ X).length →
      PKTDerives ([] : CNF N) [] d w
        ⟨(E₁ X).getD k (.const false) :: Γ_ctx, [(E₂ X).getD k (.const false)]⟩ sBit ∧
      PKTDerives ([] : CNF N) [] d w
        ⟨(E₂ X).getD k (.const false) :: Γ_ctx, [(E₁ X).getD k (.const false)]⟩ sBit)
    (hd : max (PKTFormula.depth.maxDepth Γ_ctx) (D + (max d₁ φ.qdepth + 1)) ≤ d)
    (hw : PKTFormula.size.sumSize Γ_ctx + B ^ (b.polyExp * (max e₁ (pktSizeExp φ) + 1) + 4) * S + 16 ≤ w) :
    (PKTDerives ([] : CNF N) [] d w
      ⟨pktTranslate ρ E₁ (.bAll x b φ) :: Γ_ctx, [pktTranslate ρ E₂ (.bAll x b φ)]⟩
      (B ^ (b.polyExp * (max e₁ (pktSizeExp φ) + 1) + 4) * sBit) ∧
     PKTDerives ([] : CNF N) [] d w
      ⟨pktTranslate ρ E₂ (.bAll x b φ) :: Γ_ctx, [pktTranslate ρ E₁ (.bAll x b φ)]⟩
      (B ^ (b.polyExp * (max e₁ (pktSizeExp φ) + 1) + 4) * sBit)) ∧
    (PKTDerives ([] : CNF N) [] d w
      ⟨pktTranslate ρ E₁ (.bEx x b φ) :: Γ_ctx, [pktTranslate ρ E₂ (.bEx x b φ)]⟩
      (B ^ (b.polyExp * (max e₁ (pktSizeExp φ) + 1) + 4) * sBit) ∧
     PKTDerives ([] : CNF N) [] d w
      ⟨pktTranslate ρ E₂ (.bEx x b φ) :: Γ_ctx, [pktTranslate ρ E₁ (.bEx x b φ)]⟩
      (B ^ (b.polyExp * (max e₁ (pktSizeExp φ) + 1) + 4) * sBit)) := by
  let eb := b.polyExp
  let eM := max e₁ (pktSizeExp φ)
  let eOut := eb * (eM + 1) + 4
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
  dsimp only [pktTranslate]; rw [← hL]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (pkt_congr_andList (s := B' ^ e₁ * sBit) hlen_fs
      (fun k hk => by simpa [fs₁, fs₂] using (hpt k (by omega)).1)
      (by omega) (by omega)).steps_le (by rw [hlen_m]; exact hstep)
  · exact (pkt_congr_andList (s := B' ^ e₁ * sBit) hlen_fs.symm
      (fun k hk => by simpa [fs₁, fs₂] using (hpt k (by omega)).2)
      (by omega) (by omega)).steps_le (by rw [← hlen_fs, hlen_m]; exact hstep)
  · exact (pkt_congr_orList (s := B' ^ e₁ * sBit) hlen_fs
      (fun k hk => by simpa [fs₁, fs₂] using (hpt k (by omega)).1)
      (by omega) (by omega)).steps_le (by rw [hlen_m]; exact hstep)
  · exact (pkt_congr_orList (s := B' ^ e₁ * sBit) hlen_fs.symm
      (fun k hk => by simpa [fs₁, fs₂] using (hpt k (by omega)).2)
      (by omega) (by omega)).steps_le (by rw [← hlen_fs, hlen_m]; exact hstep)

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
  | eq t₁ t₂ =>
      refine ⟨0, 2, fun N B D S sBit d w hB _ hsBit ρ E₁ E₂ Γ_ctx _ _ _ hlen _ hd hw => ?_⟩
      have hL : (fun U => (E₁ U).length) = (fun U => (E₂ U).length) := funext hlen
      have heq : pktTranslate ρ E₁ (.eq t₁ t₂) = pktTranslate ρ E₂ (.eq t₁ t₂) := by
        simp only [pktTranslate, hL]
      rw [heq]
      have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
      have h2le : 2 ≤ B ^ 2 * sBit := by have := Nat.mul_le_mul h4 hsBit; omega
      have hax : PKTDerives ([] : CNF N) [] d w
          ⟨pktTranslate ρ E₂ (.eq t₁ t₂) :: Γ_ctx, [pktTranslate ρ E₂ (.eq t₁ t₂)]⟩ 2 :=
        PKTDerives.ax _ List.mem_cons_self List.mem_cons_self
          (by dsimp only [pktTranslate]; vpkt_depth) (by dsimp only [pktTranslate]; vpkt_size)
      exact ⟨hax.steps_le h2le, hax.steps_le h2le⟩
  | le t₁ t₂ =>
      refine ⟨0, 2, fun N B D S sBit d w hB _ hsBit ρ E₁ E₂ Γ_ctx _ _ _ hlen _ hd hw => ?_⟩
      have hL : (fun U => (E₁ U).length) = (fun U => (E₂ U).length) := funext hlen
      have heq : pktTranslate ρ E₁ (.le t₁ t₂) = pktTranslate ρ E₂ (.le t₁ t₂) := by
        simp only [pktTranslate, hL]
      rw [heq]
      have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
      have h2le : 2 ≤ B ^ 2 * sBit := by have := Nat.mul_le_mul h4 hsBit; omega
      have hax : PKTDerives ([] : CNF N) [] d w
          ⟨pktTranslate ρ E₂ (.le t₁ t₂) :: Γ_ctx, [pktTranslate ρ E₂ (.le t₁ t₂)]⟩ 2 :=
        PKTDerives.ax _ List.mem_cons_self List.mem_cons_self
          (by dsimp only [pktTranslate]; vpkt_depth) (by dsimp only [pktTranslate]; vpkt_size)
      exact ⟨hax.steps_le h2le, hax.steps_le h2le⟩
  | lt t₁ t₂ =>
      refine ⟨0, 2, fun N B D S sBit d w hB _ hsBit ρ E₁ E₂ Γ_ctx _ _ _ hlen _ hd hw => ?_⟩
      have hL : (fun U => (E₁ U).length) = (fun U => (E₂ U).length) := funext hlen
      have heq : pktTranslate ρ E₁ (.lt t₁ t₂) = pktTranslate ρ E₂ (.lt t₁ t₂) := by
        simp only [pktTranslate, hL]
      rw [heq]
      have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
      have h2le : 2 ≤ B ^ 2 * sBit := by have := Nat.mul_le_mul h4 hsBit; omega
      have hax : PKTDerives ([] : CNF N) [] d w
          ⟨pktTranslate ρ E₂ (.lt t₁ t₂) :: Γ_ctx, [pktTranslate ρ E₂ (.lt t₁ t₂)]⟩ 2 :=
        PKTDerives.ax _ List.mem_cons_self List.mem_cons_self
          (by dsimp only [pktTranslate]; vpkt_depth) (by dsimp only [pktTranslate]; vpkt_size)
      exact ⟨hax.steps_le h2le, hax.steps_le h2le⟩
  | const b =>
      refine ⟨0, 2, fun N B D S sBit d w hB _ hsBit ρ E₁ E₂ Γ_ctx _ _ _ _ _ hd hw => ?_⟩
      have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
      have h2le : 2 ≤ B ^ 2 * sBit := by have := Nat.mul_le_mul h4 hsBit; omega
      have hax : PKTDerives ([] : CNF N) [] d w ⟨.const b :: Γ_ctx, [.const b]⟩ 2 :=
        PKTDerives.ax _ List.mem_cons_self List.mem_cons_self (by vpkt_depth) (by vpkt_size)
      exact ⟨hax.steps_le h2le, hax.steps_le h2le⟩
  | mem t X =>
      refine ⟨0, 2, fun N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx _ _ _ hlen hbits hd hw => ?_⟩
      have hL : (fun U => (E₁ U).length) = (fun U => (E₂ U).length) := funext hlen
      dsimp only [pktTranslate]; rw [← hL]
      let k := t.evalLen ρ (fun U => (E₁ U).length)
      have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
      have hsle : sBit ≤ B ^ 2 * sBit := Nat.le_mul_of_pos_left sBit (by omega)
      by_cases hk : k < (E₁ X).length
      · obtain ⟨h12, h21⟩ := hbits X k hk
        exact ⟨h12.steps_le hsle, h21.steps_le hsle⟩
      · have hg1 : (E₁ X).getD k (.const false) = .const false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        have hg2 : (E₂ X).getD k (.const false) = .const false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [← hlen X]; omega), Option.getD_none]
        rw [hg1, hg2]
        have hax : PKTDerives ([] : CNF N) [] d w ⟨.const false :: Γ_ctx, [.const false]⟩ 2 :=
          PKTDerives.ax (.const false) List.mem_cons_self List.mem_cons_self
            (by vpkt_depth) (by vpkt_size)
        have h2le : 2 ≤ B ^ 2 * sBit := by have := Nat.mul_le_mul h4 hsBit; omega
        exact ⟨hax.steps_le h2le, hax.steps_le h2le⟩
  | neg φ ih =>
      obtain ⟨d₁, e₁, h₁⟩ := ih
      let m := max e₁ (pktSizeExp φ)
      refine ⟨max d₁ φ.qdepth, m + 3,
        fun N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx hρ hE₁ hE₂ hlen hbits hd hw => ?_⟩
      have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
      have h8m : 8 * B ^ m ≤ B ^ (m + 3) := pow_mul_factor_le hB (Nat.le_refl m) (Nat.le_refl _) h8
      have he1m : B ^ e₁ ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hw1 : PKTFormula.size.sumSize Γ_ctx + B ^ e₁ * S + 16 ≤ w := by
        have := Nat.mul_le_mul_right S (Nat.le_trans he1m (Nat.pow_le_pow_right (by omega) (by omega : m ≤ m + 3)))
        omega
      obtain ⟨h12, h21⟩ := h₁ N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx hρ hE₁ hE₂ hlen hbits
        (by omega) hw1
      have hsz1 : (pktTranslate ρ E₁ φ).size ≤ B ^ m * S :=
        Nat.le_trans (size_pktTranslate_le φ B D S hB hS ρ E₁ hρ hE₁)
          (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)))
      have hsz2 : (pktTranslate ρ E₂ φ).size ≤ B ^ m * S :=
        Nat.le_trans (size_pktTranslate_le φ B D S hB hS ρ E₂ hρ hE₂)
          (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)))
      have hd1 := depth_pktTranslate_le hE₁ φ ρ
      have hd2 := depth_pktTranslate_le hE₂ φ ρ
      have h8mS : 8 * (B ^ m * S) ≤ B ^ (m + 3) * S := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right S h8m
      have hstep : B ^ e₁ * sBit + 3 ≤ B ^ (m + 3) * sBit := by
        have hpos : 1 ≤ B ^ m * sBit := Nat.mul_pos (Nat.pow_pos (by omega)) hsBit
        have := Nat.mul_le_mul_right sBit he1m
        have := Nat.mul_le_mul_right sBit h8m
        rw [Nat.mul_assoc] at this; omega
      exact ⟨(pkt_congr_neg h21 (by omega) (by omega)).steps_le hstep,
             (pkt_congr_neg h12 (by omega) (by omega)).steps_le hstep⟩
  | and φ ψ ih1 ih2 =>
      obtain ⟨d₁, e₁, h₁⟩ := ih1
      obtain ⟨d₂, e₂, h₂⟩ := ih2
      let m := max (max e₁ e₂) (max (pktSizeExp φ) (pktSizeExp ψ))
      refine ⟨max (max d₁ d₂) (max φ.qdepth ψ.qdepth) + 1, m + 4,
        fun N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx hρ hE₁ hE₂ hlen hbits hd hw => ?_⟩
      have h16 : 16 ≤ B ^ 4 := pow4_ge_16 hB
      have h16m : 16 * B ^ m ≤ B ^ (m + 4) := pow_mul_factor_le hB (Nat.le_refl m) (Nat.le_refl _) h16
      have hpow : ∀ k, k ≤ m → B ^ k ≤ B ^ m := fun k hk => Nat.pow_le_pow_right (by omega) hk
      have h16mS : 16 * (B ^ m * S) ≤ B ^ (m + 4) * S := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right S h16m
      have hw1 : PKTFormula.size.sumSize Γ_ctx + B ^ e₁ * S + 16 ≤ w := by
        have := Nat.mul_le_mul_right S (hpow e₁ (by dsimp only [m]; omega)); omega
      have hw2 : PKTFormula.size.sumSize Γ_ctx + B ^ e₂ * S + 16 ≤ w := by
        have := Nat.mul_le_mul_right S (hpow e₂ (by dsimp only [m]; omega)); omega
      obtain ⟨hφ12, hφ21⟩ := h₁ N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx hρ hE₁ hE₂ hlen hbits
        (by omega) hw1
      obtain ⟨hψ12, hψ21⟩ := h₂ N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx hρ hE₁ hE₂ hlen hbits
        (by omega) hw2
      have hszφ1 : (pktTranslate ρ E₁ φ).size ≤ B ^ m * S :=
        Nat.le_trans (size_pktTranslate_le φ B D S hB hS ρ E₁ hρ hE₁)
          (Nat.mul_le_mul_right S (hpow _ (by dsimp only [m]; omega)))
      have hszφ2 : (pktTranslate ρ E₂ φ).size ≤ B ^ m * S :=
        Nat.le_trans (size_pktTranslate_le φ B D S hB hS ρ E₂ hρ hE₂)
          (Nat.mul_le_mul_right S (hpow _ (by dsimp only [m]; omega)))
      have hszψ1 : (pktTranslate ρ E₁ ψ).size ≤ B ^ m * S :=
        Nat.le_trans (size_pktTranslate_le ψ B D S hB hS ρ E₁ hρ hE₁)
          (Nat.mul_le_mul_right S (hpow _ (by dsimp only [m]; omega)))
      have hszψ2 : (pktTranslate ρ E₂ ψ).size ≤ B ^ m * S :=
        Nat.le_trans (size_pktTranslate_le ψ B D S hB hS ρ E₂ hρ hE₂)
          (Nat.mul_le_mul_right S (hpow _ (by dsimp only [m]; omega)))
      have hdφ1 := depth_pktTranslate_le hE₁ φ ρ
      have hdφ2 := depth_pktTranslate_le hE₂ φ ρ
      have hdψ1 := depth_pktTranslate_le hE₁ ψ ρ
      have hdψ2 := depth_pktTranslate_le hE₂ ψ ρ
      have hstep : B ^ m * sBit + B ^ m * sBit + 3 ≤ B ^ (m + 4) * sBit := by
        have hpos : 1 ≤ B ^ m * sBit := Nat.mul_pos (Nat.pow_pos (by omega)) hsBit
        have := Nat.mul_le_mul_right sBit h16m; rw [Nat.mul_assoc] at this; omega
      have hφ12' := hφ12.steps_le (Nat.mul_le_mul_right sBit (hpow e₁ (by dsimp only [m]; omega)))
      have hφ21' := hφ21.steps_le (Nat.mul_le_mul_right sBit (hpow e₁ (by dsimp only [m]; omega)))
      have hψ12' := hψ12.steps_le (Nat.mul_le_mul_right sBit (hpow e₂ (by dsimp only [m]; omega)))
      have hψ21' := hψ21.steps_le (Nat.mul_le_mul_right sBit (hpow e₂ (by dsimp only [m]; omega)))
      have hdA : max (PKTFormula.depth.maxDepth Γ_ctx)
          (max (max (pktTranslate ρ E₁ φ).depth (pktTranslate ρ E₁ ψ).depth)
            (max (pktTranslate ρ E₂ φ).depth (pktTranslate ρ E₂ ψ).depth) + 1) ≤ d := by omega
      have hwA : PKTFormula.size.sumSize Γ_ctx + (pktTranslate ρ E₁ φ).size +
          (pktTranslate ρ E₁ ψ).size + (pktTranslate ρ E₂ φ).size +
          (pktTranslate ρ E₂ ψ).size + 4 ≤ w := by omega
      dsimp only [pktTranslate]
      constructor
      · exact (pkt_congr_and2 hφ12' hψ12' hdA hwA).steps_le hstep
      · exact (pkt_congr_and2 hφ21' hψ21' (by omega) (by omega)).steps_le hstep
  | or φ ψ ih1 ih2 =>
      obtain ⟨d₁, e₁, h₁⟩ := ih1
      obtain ⟨d₂, e₂, h₂⟩ := ih2
      let m := max (max e₁ e₂) (max (pktSizeExp φ) (pktSizeExp ψ))
      refine ⟨max (max d₁ d₂) (max φ.qdepth ψ.qdepth) + 1, m + 4,
        fun N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx hρ hE₁ hE₂ hlen hbits hd hw => ?_⟩
      have h16 : 16 ≤ B ^ 4 := pow4_ge_16 hB
      have h16m : 16 * B ^ m ≤ B ^ (m + 4) := pow_mul_factor_le hB (Nat.le_refl m) (Nat.le_refl _) h16
      have hpow : ∀ k, k ≤ m → B ^ k ≤ B ^ m := fun k hk => Nat.pow_le_pow_right (by omega) hk
      have h16mS : 16 * (B ^ m * S) ≤ B ^ (m + 4) * S := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right S h16m
      have hw1 : PKTFormula.size.sumSize Γ_ctx + B ^ e₁ * S + 16 ≤ w := by
        have := Nat.mul_le_mul_right S (hpow e₁ (by dsimp only [m]; omega)); omega
      have hw2 : PKTFormula.size.sumSize Γ_ctx + B ^ e₂ * S + 16 ≤ w := by
        have := Nat.mul_le_mul_right S (hpow e₂ (by dsimp only [m]; omega)); omega
      obtain ⟨hφ12, hφ21⟩ := h₁ N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx hρ hE₁ hE₂ hlen hbits
        (by omega) hw1
      obtain ⟨hψ12, hψ21⟩ := h₂ N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx hρ hE₁ hE₂ hlen hbits
        (by omega) hw2
      have hszφ1 : (pktTranslate ρ E₁ φ).size ≤ B ^ m * S :=
        Nat.le_trans (size_pktTranslate_le φ B D S hB hS ρ E₁ hρ hE₁)
          (Nat.mul_le_mul_right S (hpow _ (by dsimp only [m]; omega)))
      have hszφ2 : (pktTranslate ρ E₂ φ).size ≤ B ^ m * S :=
        Nat.le_trans (size_pktTranslate_le φ B D S hB hS ρ E₂ hρ hE₂)
          (Nat.mul_le_mul_right S (hpow _ (by dsimp only [m]; omega)))
      have hszψ1 : (pktTranslate ρ E₁ ψ).size ≤ B ^ m * S :=
        Nat.le_trans (size_pktTranslate_le ψ B D S hB hS ρ E₁ hρ hE₁)
          (Nat.mul_le_mul_right S (hpow _ (by dsimp only [m]; omega)))
      have hszψ2 : (pktTranslate ρ E₂ ψ).size ≤ B ^ m * S :=
        Nat.le_trans (size_pktTranslate_le ψ B D S hB hS ρ E₂ hρ hE₂)
          (Nat.mul_le_mul_right S (hpow _ (by dsimp only [m]; omega)))
      have hdφ1 := depth_pktTranslate_le hE₁ φ ρ
      have hdφ2 := depth_pktTranslate_le hE₂ φ ρ
      have hdψ1 := depth_pktTranslate_le hE₁ ψ ρ
      have hdψ2 := depth_pktTranslate_le hE₂ ψ ρ
      have hstep : B ^ m * sBit + B ^ m * sBit + 3 ≤ B ^ (m + 4) * sBit := by
        have hpos : 1 ≤ B ^ m * sBit := Nat.mul_pos (Nat.pow_pos (by omega)) hsBit
        have := Nat.mul_le_mul_right sBit h16m; rw [Nat.mul_assoc] at this; omega
      have hφ12' := hφ12.steps_le (Nat.mul_le_mul_right sBit (hpow e₁ (by dsimp only [m]; omega)))
      have hφ21' := hφ21.steps_le (Nat.mul_le_mul_right sBit (hpow e₁ (by dsimp only [m]; omega)))
      have hψ12' := hψ12.steps_le (Nat.mul_le_mul_right sBit (hpow e₂ (by dsimp only [m]; omega)))
      have hψ21' := hψ21.steps_le (Nat.mul_le_mul_right sBit (hpow e₂ (by dsimp only [m]; omega)))
      dsimp only [pktTranslate]
      constructor
      · exact (pkt_congr_or2 hφ12' hψ12' (by omega) (by omega)).steps_le hstep
      · exact (pkt_congr_or2 hφ21' hψ21' (by omega) (by omega)).steps_le hstep
  | bAll x b φ ih =>
      obtain ⟨d₁, e₁, h₁⟩ := ih
      exact ⟨max d₁ φ.qdepth + 1, b.polyExp * (max e₁ (pktSizeExp φ) + 1) + 4,
        fun N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx hρ hE₁ hE₂ hlen hbits hd hw =>
          (pkt_env_congr_quant x b φ d₁ e₁ h₁ N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx
            hρ hE₁ hE₂ hlen hbits hd hw).1⟩
  | bEx x b φ ih =>
      obtain ⟨d₁, e₁, h₁⟩ := ih
      exact ⟨max d₁ φ.qdepth + 1, b.polyExp * (max e₁ (pktSizeExp φ) + 1) + 4,
        fun N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx hρ hE₁ hE₂ hlen hbits hd hw =>
          (pkt_env_congr_quant x b φ d₁ e₁ h₁ N B D S sBit d w hB hS hsBit ρ E₁ E₂ Γ_ctx
            hρ hE₁ hE₂ hlen hbits hd hw).2⟩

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
  | eq t₁ t₂ =>
      refine ⟨0, 2, fun N B D S d w hB _ ρ E _ _ _ _ hw => ?_⟩
      have hL : (fun U => (updateEnv E Y (pktStrOfDef ρ E F) U).length) =
          updateEnv (fun U => (E U).length) Y (F.lenTerm.evalLen ρ (fun U => (E U).length)) := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      have heq : pktTranslate ρ E ((SigmaB0Form.eq t₁ t₂).substStrRaw Y F) =
          pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) (.eq t₁ t₂) := by
        simp only [SigmaB0Form.substStrRaw, pktTranslate, hL, NumTerm.evalLen_substStrLen]
      rw [heq]
      have hax : PKTDerives ([] : CNF N) [] d w
          ⟨[pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) (.eq t₁ t₂)],
           [pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) (.eq t₁ t₂)]⟩ 1 :=
        PKTDerives.axRaw _ (by dsimp only [pktTranslate]; vpkt_depth)
          (by dsimp only [pktTranslate]; vpkt_size)
      have h1le : 1 ≤ B ^ 2 := Nat.pow_pos (by omega)
      exact ⟨hax.steps_le h1le, hax.steps_le h1le⟩
  | le t₁ t₂ =>
      refine ⟨0, 2, fun N B D S d w hB _ ρ E _ _ _ _ hw => ?_⟩
      have hL : (fun U => (updateEnv E Y (pktStrOfDef ρ E F) U).length) =
          updateEnv (fun U => (E U).length) Y (F.lenTerm.evalLen ρ (fun U => (E U).length)) := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      have heq : pktTranslate ρ E ((SigmaB0Form.le t₁ t₂).substStrRaw Y F) =
          pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) (.le t₁ t₂) := by
        simp only [SigmaB0Form.substStrRaw, pktTranslate, hL, NumTerm.evalLen_substStrLen]
      rw [heq]
      have hax : PKTDerives ([] : CNF N) [] d w
          ⟨[pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) (.le t₁ t₂)],
           [pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) (.le t₁ t₂)]⟩ 1 :=
        PKTDerives.axRaw _ (by dsimp only [pktTranslate]; vpkt_depth)
          (by dsimp only [pktTranslate]; vpkt_size)
      have h1le : 1 ≤ B ^ 2 := Nat.pow_pos (by omega)
      exact ⟨hax.steps_le h1le, hax.steps_le h1le⟩
  | lt t₁ t₂ =>
      refine ⟨0, 2, fun N B D S d w hB _ ρ E _ _ _ _ hw => ?_⟩
      have hL : (fun U => (updateEnv E Y (pktStrOfDef ρ E F) U).length) =
          updateEnv (fun U => (E U).length) Y (F.lenTerm.evalLen ρ (fun U => (E U).length)) := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      have heq : pktTranslate ρ E ((SigmaB0Form.lt t₁ t₂).substStrRaw Y F) =
          pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) (.lt t₁ t₂) := by
        simp only [SigmaB0Form.substStrRaw, pktTranslate, hL, NumTerm.evalLen_substStrLen]
      rw [heq]
      have hax : PKTDerives ([] : CNF N) [] d w
          ⟨[pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) (.lt t₁ t₂)],
           [pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) (.lt t₁ t₂)]⟩ 1 :=
        PKTDerives.axRaw _ (by dsimp only [pktTranslate]; vpkt_depth)
          (by dsimp only [pktTranslate]; vpkt_size)
      have h1le : 1 ≤ B ^ 2 := Nat.pow_pos (by omega)
      exact ⟨hax.steps_le h1le, hax.steps_le h1le⟩
  | const b =>
      refine ⟨0, 2, fun N B D S d w hB _ ρ E _ _ _ _ hw => ?_⟩
      have hax : PKTDerives ([] : CNF N) [] d w ⟨[.const b], [.const b]⟩ 1 :=
        PKTDerives.axRaw _ (by vpkt_depth) (by vpkt_size)
      have h1le : 1 ≤ B ^ 2 := Nat.pow_pos (by omega)
      exact ⟨hax.steps_le h1le, hax.steps_le h1le⟩
  | mem t Z =>
      let eT := (t.substStrLen Y F.lenTerm).polyExp
      let eBit := max eT F.lenTerm.polyExp * pktSizeExp F.bitForm + 3
      refine ⟨F.bitForm.qdepth + 1, eBit, fun N B D S d w hB hS ρ E hρ hE _ hd hw => ?_⟩
      have hL : (fun U => (updateEnv E Y (pktStrOfDef ρ E F) U).length) =
          updateEnv (fun U => (E U).length) Y (F.lenTerm.evalLen ρ (fun U => (E U).length)) := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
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
        have hB' : B ≤ B ^ max eT F.lenTerm.polyExp :=
          Nat.le_self_pow (by have := F.lenTerm.polyExp_pos; omega) B
        have hidx_le : idx ≤ B ^ max eT F.lenTerm.polyExp :=
          Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 _)
            (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
        have hρ' : ∀ y, updateEnv ρ F.bitVar idx y ≤ B ^ max eT F.lenTerm.polyExp := fun y => by
          by_cases hy : y = F.bitVar
          · subst hy; rw [updateEnv_same]; exact hidx_le
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hB'
        have hszψ : ψ.size ≤ B ^ (max eT F.lenTerm.polyExp * pktSizeExp F.bitForm) * S := by
          have h := size_pktTranslate_le F.bitForm (B ^ max eT F.lenTerm.polyExp) D S
            (Nat.le_trans hB hB') hS _ E hρ' (hE.mono hB' (Nat.le_refl D) (Nat.le_refl S))
          rwa [← Nat.pow_mul] at h
        have h8S : 8 * (B ^ (max eT F.lenTerm.polyExp * pktSizeExp F.bitForm) * S) ≤ B ^ eBit * S := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right S (pow_mul_factor_le hB (Nat.le_refl _) (Nat.le_refl _) h8)
        have hdψ : ψ.depth ≤ D + F.bitForm.qdepth := depth_pktTranslate_le hE F.bitForm _
        have h8le : 8 ≤ B ^ eBit :=
          Nat.le_trans h8 (Nat.pow_le_pow_right (by omega) (by dsimp only [eBit]; omega))
        by_cases hlt : idx < m
        · have hget : (pktStrOfDef ρ E F).getD idx (.const false) = ψ := by
            dsimp only [pktStrOfDef]
            have hlt' : idx < ((List.range (F.lenTerm.evalLen ρ (fun U => (E U).length))).map fun k =>
                pktTranslate (updateEnv ρ F.bitVar k) E F.bitForm).length := by
              simp only [List.length_map, List.length_range]; exact hlt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some,
              List.getElem_map, List.getElem_range]
          change PKTDerives ([] : CNF N) [] d w
            ⟨[.andList [.const (decide (idx < m)), ψ]], [(pktStrOfDef ρ E F).getD idx (.const false)]⟩ _ ∧
            PKTDerives ([] : CNF N) [] d w
            ⟨[(pktStrOfDef ρ E F).getD idx (.const false)], [.andList [.const (decide (idx < m)), ψ]]⟩ _
          rw [decide_eq_true hlt, hget]
          have hax := PKTDerives.axRaw ψ (cnf := ([] : CNF N)) (avail := []) (d := d) (w := w)
            (by vpkt_depth) (by vpkt_size)
          have ht1 : PKTDerives ([] : CNF N) [] d w ⟨[ψ], [.const true]⟩ 2 :=
            PKTDerives.constTrueR List.mem_cons_self (by vpkt_depth) (by vpkt_size)
          exact ⟨(PKTDerives.andL 1 [.const true, ψ] (Nat.lt_succ_self 1) hax
              (by vpkt_depth) (by vpkt_size)).steps_le (by omega),
            (pkt_andR2 ht1 hax (by vpkt_depth) (by vpkt_size)).steps_le (by omega)⟩
        · have hget : (pktStrOfDef ρ E F).getD idx (.const false) = .const false := by
            dsimp only [pktStrOfDef]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
          change PKTDerives ([] : CNF N) [] d w
            ⟨[.andList [.const (decide (idx < m)), ψ]], [(pktStrOfDef ρ E F).getD idx (.const false)]⟩ _ ∧
            PKTDerives ([] : CNF N) [] d w
            ⟨[(pktStrOfDef ρ E F).getD idx (.const false)], [.andList [.const (decide (idx < m)), ψ]]⟩ _
          rw [decide_eq_false hlt, hget]
          have hf : PKTDerives ([] : CNF N) [] d w ⟨[.const false], [.const false]⟩ 2 :=
            PKTDerives.constFalseL List.mem_cons_self (by vpkt_depth) (by vpkt_size)
          exact ⟨(PKTDerives.andL 0 [.const false, ψ] (Nat.zero_lt_succ 1) hf
              (by vpkt_depth) (by vpkt_size)).steps_le (by omega),
            (PKTDerives.constFalseL List.mem_cons_self (by vpkt_depth) (by vpkt_size)).steps_le (by omega)⟩
      · simp only [hZY, ↓reduceIte, pktTranslate, updateEnv_ne _ _ hZY, ← ht]
        let f := (E Z).getD ((t.substStrLen Y F.lenTerm).evalLen ρ (fun U => (E U).length)) (.const false)
        have hf : f.depth ≤ D ∧ f.size ≤ S := by
          dsimp only [f]
          let k := (t.substStrLen Y F.lenTerm).evalLen ρ (fun U => (E U).length)
          by_cases hk : k < (E Z).length
          · exact hE.2 Z _ (by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
              exact List.getElem_mem hk)
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            exact ⟨Nat.zero_le _, hS⟩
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
      have hBB' : B ≤ B ^ F.lenTerm.polyExp := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B
      have hsz1 : (pktTranslate ρ E (φ.substStrRaw Y F)).size ≤ B ^ m * S :=
        Nat.le_trans (size_pktTranslate_le _ B D S hB hS ρ E hρ hE)
          (Nat.mul_le_mul_right S (hpow _ (by dsimp only [m]; omega)))
      have hsz2 : (pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) φ).size ≤ B ^ m * S := by
        have h := size_pktTranslate_le φ (B ^ F.lenTerm.polyExp) (D + F.bitForm.qdepth) (B ^ eF * S)
          (Nat.le_trans hB hBB') (Nat.mul_pos (Nat.pow_pos (by omega)) hS) ρ _
          (fun y => Nat.le_trans (hρ y) hBB') hE'
        rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add] at h
        exact Nat.le_trans h (Nat.mul_le_mul_right S (hpow _ (by dsimp only [m]; omega)))
      have hd1 := depth_pktTranslate_le hE (φ.substStrRaw Y F) ρ
      have hd2 := depth_pktTranslate_le hE' φ ρ
      have hstep : B ^ e₁ + 3 ≤ B ^ (m + 3) := by
        have := hpow e₁ (by dsimp only [m]; omega)
        have hpos : 1 ≤ B ^ m := Nat.pow_pos (by omega); omega
      exact ⟨(pkt_congr_neg h21 (by vpkt_depth) (by vpkt_size)).steps_le hstep,
             (pkt_congr_neg h12 (by vpkt_depth) (by vpkt_size)).steps_le hstep⟩
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
      obtain ⟨d₁, e₁, h₁⟩ := ih1
      obtain ⟨d₂, e₂, h₂⟩ := ih2
      let m := max (max e₁ e₂)
        (max (max (pktSizeExp (φ.substStrRaw Y F)) (pktSizeExp (ψ.substStrRaw Y F)))
          (F.lenTerm.polyExp * max (pktSizeExp φ) (pktSizeExp ψ) + eF))
      refine ⟨max (max d₁ d₂) (max (max (φ.substStrRaw Y F).qdepth (ψ.substStrRaw Y F).qdepth)
          (F.bitForm.qdepth + max φ.qdepth ψ.qdepth)) + 1, m + 4,
        fun N B D S d w hB hS ρ E hρ hE hbv hd hw => ?_⟩
      have h16 : 16 ≤ B ^ 4 := pow4_ge_16 hB
      have h16m : 16 * B ^ m ≤ B ^ (m + 4) := pow_mul_factor_le hB (Nat.le_refl m) (Nat.le_refl _) h16
      have hpow : ∀ k, k ≤ m → B ^ k ≤ B ^ m := fun k hk => Nat.pow_le_pow_right (by omega) hk
      have h16mS : 16 * (B ^ m * S) ≤ B ^ (m + 4) * S := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right S h16m
      have hw1 : B ^ e₁ * S + 16 ≤ w := by
        have := Nat.mul_le_mul_right S (hpow e₁ (by dsimp only [m]; omega)); omega
      have hw2 : B ^ e₂ * S + 16 ≤ w := by
        have := Nat.mul_le_mul_right S (hpow e₂ (by dsimp only [m]; omega)); omega
      obtain ⟨hφ12, hφ21⟩ := h₁ N B D S d w hB hS ρ E hρ hE hbv.1 (by omega) hw1
      obtain ⟨hψ12, hψ21⟩ := h₂ N B D S d w hB hS ρ E hρ hE hbv.2 (by omega) hw2
      have hE' := pktEnvBounded_update_strDef hB hS ρ E Y F hρ hE
      have hBB' : B ≤ B ^ F.lenTerm.polyExp := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B
      have hszφ1 : (pktTranslate ρ E (φ.substStrRaw Y F)).size ≤ B ^ m * S :=
        Nat.le_trans (size_pktTranslate_le _ B D S hB hS ρ E hρ hE)
          (Nat.mul_le_mul_right S (hpow _ (by dsimp only [m]; omega)))
      have hszψ1 : (pktTranslate ρ E (ψ.substStrRaw Y F)).size ≤ B ^ m * S :=
        Nat.le_trans (size_pktTranslate_le _ B D S hB hS ρ E hρ hE)
          (Nat.mul_le_mul_right S (hpow _ (by dsimp only [m]; omega)))
      have hszφ2 : (pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) φ).size ≤ B ^ m * S := by
        have h := size_pktTranslate_le φ (B ^ F.lenTerm.polyExp) (D + F.bitForm.qdepth) (B ^ eF * S)
          (Nat.le_trans hB hBB') (Nat.mul_pos (Nat.pow_pos (by omega)) hS) ρ _
          (fun y => Nat.le_trans (hρ y) hBB') hE'
        rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add] at h
        have hle : F.lenTerm.polyExp * pktSizeExp φ + eF ≤ m :=
          Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)) _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        exact Nat.le_trans h (Nat.mul_le_mul_right S (hpow _ hle))
      have hszψ2 : (pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) ψ).size ≤ B ^ m * S := by
        have h := size_pktTranslate_le ψ (B ^ F.lenTerm.polyExp) (D + F.bitForm.qdepth) (B ^ eF * S)
          (Nat.le_trans hB hBB') (Nat.mul_pos (Nat.pow_pos (by omega)) hS) ρ _
          (fun y => Nat.le_trans (hρ y) hBB') hE'
        rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add] at h
        have hle : F.lenTerm.polyExp * pktSizeExp ψ + eF ≤ m :=
          Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)) _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        exact Nat.le_trans h (Nat.mul_le_mul_right S (hpow _ hle))
      have hdφ1 : (pktTranslate ρ E (φ.substStrRaw Y F)).depth + 1 ≤ d := by
        have := depth_pktTranslate_le hE (φ.substStrRaw Y F) ρ; omega
      have hdψ1 : (pktTranslate ρ E (ψ.substStrRaw Y F)).depth + 1 ≤ d := by
        have := depth_pktTranslate_le hE (ψ.substStrRaw Y F) ρ; omega
      have hdφ2 : (pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) φ).depth + 1 ≤ d := by
        have := depth_pktTranslate_le hE' φ ρ; omega
      have hdψ2 : (pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) ψ).depth + 1 ≤ d := by
        have := depth_pktTranslate_le hE' ψ ρ; omega
      have hstep : B ^ m + B ^ m + 3 ≤ B ^ (m + 4) := by
        have hpos : 1 ≤ B ^ m := Nat.pow_pos (by omega); omega
      have hφ12' := hφ12.steps_le (hpow e₁ (by dsimp only [m]; omega))
      have hφ21' := hφ21.steps_le (hpow e₁ (by dsimp only [m]; omega))
      have hψ12' := hψ12.steps_le (hpow e₂ (by dsimp only [m]; omega))
      have hψ21' := hψ21.steps_le (hpow e₂ (by dsimp only [m]; omega))
      have hpair :
          (PKTDerives ([] : CNF N) [] d w
            ⟨[.andList [pktTranslate ρ E (φ.substStrRaw Y F), pktTranslate ρ E (ψ.substStrRaw Y F)]],
             [.andList [pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) φ,
               pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) ψ]]⟩ (B ^ (m + 4)) ∧
           PKTDerives ([] : CNF N) [] d w
            ⟨[.andList [pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) φ,
               pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) ψ]],
             [.andList [pktTranslate ρ E (φ.substStrRaw Y F), pktTranslate ρ E (ψ.substStrRaw Y F)]]⟩
            (B ^ (m + 4))) ∧
          (PKTDerives ([] : CNF N) [] d w
            ⟨[.orList [pktTranslate ρ E (φ.substStrRaw Y F), pktTranslate ρ E (ψ.substStrRaw Y F)]],
             [.orList [pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) φ,
               pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) ψ]]⟩ (B ^ (m + 4)) ∧
           PKTDerives ([] : CNF N) [] d w
            ⟨[.orList [pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) φ,
               pktTranslate ρ (updateEnv E Y (pktStrOfDef ρ E F)) ψ]],
             [.orList [pktTranslate ρ E (φ.substStrRaw Y F), pktTranslate ρ E (ψ.substStrRaw Y F)]]⟩
            (B ^ (m + 4))) := by
        refine ⟨⟨(pkt_congr_and2 hφ12' hψ12' (by vpkt_depth) (by vpkt_size)).steps_le hstep,
                 (pkt_congr_and2 hφ21' hψ21' (by vpkt_depth) (by vpkt_size)).steps_le hstep⟩,
                ⟨(pkt_congr_or2 hφ12' hψ12' (by vpkt_depth) (by vpkt_size)).steps_le hstep,
                 (pkt_congr_or2 hφ21' hψ21' (by vpkt_depth) (by vpkt_size)).steps_le hstep⟩⟩
      dsimp only [SigmaB0Form.substStrRaw, pktTranslate]
      first | exact hpair.1 | exact hpair.2
  | bAll x b φ ih | bEx x b φ ih =>
      obtain ⟨d₁, e₁, h₁⟩ := ih
      let eb := (b.substStrLen Y F.lenTerm).polyExp
      let eS := max e₁ (max (pktSizeExp (φ.substStrRaw Y F)) (F.lenTerm.polyExp * pktSizeExp φ + eF))
      let eOut := eb * (eS + 1) + 4
      refine ⟨max d₁ (max (φ.substStrRaw Y F).qdepth (F.bitForm.qdepth + φ.qdepth)) + 1, eOut,
        fun N B D S d w hB hS ρ E hρ hE hbv hd hw => ?_⟩
      have hL : (fun U => (updateEnv E Y (pktStrOfDef ρ E F) U).length) =
          updateEnv (fun U => (E U).length) Y (F.lenTerm.evalLen ρ (fun U => (E U).length)) := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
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
      have h16 : 16 ≤ B ^ 4 := pow4_ge_16 hB
      have hpow_B' : B' ^ eS * B' * B ^ 4 = B ^ eOut := by
        dsimp only [B', eOut]; rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, Nat.mul_add, Nat.mul_one]
      have hposBM : 1 ≤ B' ^ eS * B' := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hw_sub : B' ^ e₁ * S + 16 ≤ w := by
        have h1' : B' ^ e₁ ≤ B' ^ eS * B' :=
          Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
            (Nat.le_mul_of_pos_right _ (by omega))
        have h2' : B' ^ eS * B' ≤ B ^ eOut := by
          rw [← hpow_B']; exact Nat.le_mul_of_pos_right _ (by omega)
        have := Nat.mul_le_mul_right S (Nat.le_trans h1' h2'); omega
      let fs₁ := (List.range m).map fun k => pktTranslate (updateEnv ρ x k) E (φ.substStrRaw Y F)
      let fs₂ := (List.range m).map fun k =>
        pktTranslate (updateEnv ρ x k) (updateEnv E Y (pktStrOfDef ρ E F)) φ
      have hsum1 : PKTFormula.size.sumSize fs₁ ≤ B' ^ eS * B' * S := by
        have h := PKTFormula.sumSize_le_length_mul (B' ^ eS * S) fs₁ (fun g hg => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
          have hklt : k < m := List.mem_range.mp hk
          have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
            by_cases hy : y = x
            · subst hy; rw [updateEnv_same]; omega
            · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
          exact Nat.le_trans (size_pktTranslate_le _ B' D S hB'2 hS _ E hρ' hE1')
            (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eS]; omega))))
        rw [show fs₁.length = m by simp [fs₁]] at h
        calc PKTFormula.size.sumSize fs₁ ≤ m * (B' ^ eS * S) := h
          _ ≤ B' * (B' ^ eS * S) := Nat.mul_le_mul_right _ hm
          _ = B' ^ eS * B' * S := by rw [← Nat.mul_assoc, Nat.mul_comm B' (B' ^ eS)]
      have hsum2 : PKTFormula.size.sumSize fs₂ ≤ B' ^ eS * B' * S := by
        have hB'B2 : B' ≤ B' ^ F.lenTerm.polyExp := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B'
        have h := PKTFormula.sumSize_le_length_mul (B' ^ eS * S) fs₂ (fun g hg => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
          have hklt : k < m := List.mem_range.mp hk
          have hρ' : ∀ y, updateEnv ρ x k y ≤ B' ^ F.lenTerm.polyExp := fun y => by
            by_cases hy : y = x
            · subst hy; rw [updateEnv_same]; exact Nat.le_trans (by omega) hB'B2
            · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (Nat.le_trans (hρ y) hBB') hB'B2
          have h2 := size_pktTranslate_le φ (B' ^ F.lenTerm.polyExp) (D + F.bitForm.qdepth)
            (B' ^ eF * S) (Nat.le_trans hB'2 hB'B2) (Nat.mul_pos (Nat.pow_pos (by omega)) hS) _ _ hρ' hE2'
          rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add] at h2
          exact Nat.le_trans h2 (Nat.mul_le_mul_right S
            (Nat.pow_le_pow_right (by omega) (by dsimp only [eS]; omega))))
        rw [show fs₂.length = m by simp [fs₂]] at h
        calc PKTFormula.size.sumSize fs₂ ≤ m * (B' ^ eS * S) := h
          _ ≤ B' * (B' ^ eS * S) := Nat.mul_le_mul_right _ hm
          _ = B' ^ eS * B' * S := by rw [← Nat.mul_assoc, Nat.mul_comm B' (B' ^ eS)]
      have hsum_tot : PKTFormula.size.sumSize fs₁ + PKTFormula.size.sumSize fs₂ + 4 ≤ B ^ eOut * S := by
        rw [← hpow_B']
        have hpos : 1 ≤ B' ^ eS * B' * S := Nat.mul_pos hposBM hS
        calc PKTFormula.size.sumSize fs₁ + PKTFormula.size.sumSize fs₂ + 4
              ≤ 16 * (B' ^ eS * B' * S) := by omega
          _ ≤ B ^ 4 * (B' ^ eS * B' * S) := Nat.mul_le_mul_right _ h16
          _ = B' ^ eS * B' * B ^ 4 * S := by
              rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 4) (B' ^ eS * B')]
      have hd_fs1 : PKTFormula.depth.maxDepth fs₁ ≤ D + (φ.substStrRaw Y F).qdepth := by
        rw [PKTFormula.maxDepth_le_iff]; intro g hg
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg; exact depth_pktTranslate_le hE _ _
      have hd_fs2 : PKTFormula.depth.maxDepth fs₂ ≤ D + F.bitForm.qdepth + φ.qdepth := by
        rw [PKTFormula.maxDepth_le_iff]; intro g hg
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg; exact depth_pktTranslate_le hE2' _ _
      have hstep : (B' ^ e₁ + 1) * m + 1 ≤ B ^ eOut := by
        have h1' : B' ^ e₁ ≤ B' ^ eS := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
        have hposS : 1 ≤ B' ^ eS := Nat.pow_pos (by omega)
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
        have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        have hr := h₁ N B' D S d w hB'2 hS (updateEnv ρ x k) E hρ' hE1' hbv.2 (by omega) hw_sub
        rwa [pktStrOfDef_update_above F ρ E x k (by have := hbv.1; omega)] at hr
      have hpair :
          (PKTDerives ([] : CNF N) [] d w ⟨[.andList fs₁], [.andList fs₂]⟩ (B ^ eOut) ∧
           PKTDerives ([] : CNF N) [] d w ⟨[.andList fs₂], [.andList fs₁]⟩ (B ^ eOut)) ∧
          (PKTDerives ([] : CNF N) [] d w ⟨[.orList fs₁], [.orList fs₂]⟩ (B ^ eOut) ∧
           PKTDerives ([] : CNF N) [] d w ⟨[.orList fs₂], [.orList fs₁]⟩ (B ^ eOut)) := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · exact (pkt_congr_andList hlen_fs
            (fun k hk => by simpa [fs₁, fs₂] using (hpt k (by omega)).1)
            (by vpkt_depth) (by vpkt_size)).steps_le (by rw [hlen_m]; exact hstep)
        · exact (pkt_congr_andList hlen_fs.symm
            (fun k hk => by simpa [fs₁, fs₂] using (hpt k (by omega)).2)
            (by vpkt_depth) (by vpkt_size)).steps_le (by rw [← hlen_fs, hlen_m]; exact hstep)
        · exact (pkt_congr_orList hlen_fs
            (fun k hk => by simpa [fs₁, fs₂] using (hpt k (by omega)).1)
            (by vpkt_depth) (by vpkt_size)).steps_le (by rw [hlen_m]; exact hstep)
        · exact (pkt_congr_orList hlen_fs.symm
            (fun k hk => by simpa [fs₁, fs₂] using (hpt k (by omega)).2)
            (by vpkt_depth) (by vpkt_size)).steps_le (by rw [← hlen_fs, hlen_m]; exact hstep)
      dsimp only [SigmaB0Form.substStrRaw, pktTranslate]; rw [← hb_eq]
      first | exact hpair.1 | exact hpair.2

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
        · exact hxs _ (by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            exact List.getElem_mem hi)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact ⟨Nat.zero_le D, hS⟩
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
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have hm := pkt_ex_mutex (cnf := cnf) (avail := avail) (d := d) (w := w)
                (xPrefix xs i) hlt (by omega) (by omega)
              rw [xPrefix_length] at hm
              have h1 : 14 * (i + 1) * (c + 1) ≤ 14 * (i + 1) * (i + 1) :=
                Nat.mul_le_mul_left _ (by omega)
              have hst : PKTDerives cnf avail d w ⟨exFormula j (xPrefix xs i) :: Γ, []⟩ _ :=
                PKTDerives.struct hm (fun a ha => by
                  rcases List.mem_cons.mp ha with rfl | ha'
                  · exact List.mem_cons_self
                  · rw [List.mem_singleton.mp ha']; exact List.mem_cons_of_mem _ hmem)
                  (fun _ ha => ha) (by vpkt_depth) (by vpkt_size)
              exact hst.steps_le (by dsimp only [sB]; omega)
            · have hm := pkt_ex_mutex (cnf := cnf) (avail := avail) (d := d) (w := w)
                (xPrefix xs i) hgt (by omega) (by omega)
              rw [xPrefix_length] at hm
              have h1 : 14 * (i + 1) * (j + 1) ≤ 14 * (i + 1) * (i + 1) :=
                Nat.mul_le_mul_left _ (by omega)
              have hst : PKTDerives cnf avail d w ⟨exFormula j (xPrefix xs i) :: Γ, []⟩ _ :=
                PKTDerives.struct hm (fun a ha => by
                  rcases List.mem_cons.mp ha with rfl | ha'
                  · exact List.mem_cons_of_mem _ hmem
                  · rw [List.mem_singleton.mp ha']; exact List.mem_cons_self)
                  (fun _ ha => ha) (by vpkt_depth) (by vpkt_size)
              exact hst.steps_le (by dsimp only [sB]; omega))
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

private def numOnesEqBody {N : Nat} (xs : List (PKTFormula N)) (wVal iv : Nat) : PKTFormula N :=
  .andList ((List.range wVal).map fun b =>
    (numOnesBitPKT xs (iv + 1) b).iff (numOnesBitPKT xs iv b))

private def numOnesSuccBody {N : Nat} (xs : List (PKTFormula N)) (wVal iv : Nat) : PKTFormula N :=
  .andList ((List.range wVal).map fun b =>
    (numOnesBitPKT xs (iv + 1) b).iff
      (pktXor (numOnesBitPKT xs iv b)
        (.andList ((List.range b).map fun j => numOnesBitPKT xs iv j))))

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
  have hfs_dp1 : PKTFormula.depth.maxDepth (xPrefix xs (iv + 1)) ≤ D :=
    (xPrefix_bounds hS xs hxs (iv + 1)).1
  have hxdp : (xs.getD iv (.const false)).depth ≤ D := by
    have h1 := hfs_dp1; simp only [xPrefix, PKTFormula.depth.maxDepth] at h1; omega
  have hxsz : (xs.getD iv (.const false)).size ≤ PKTFormula.size.sumSize (xPrefix xs (iv + 1)) :=
    PKTFormula.size_le_sumSize_of_mem (fs := xPrefix xs (iv + 1)) List.mem_cons_self
  have hfs_sz : PKTFormula.size.sumSize (xPrefix xs iv) ≤
      PKTFormula.size.sumSize (xPrefix xs (iv + 1)) := by
    simp only [xPrefix, PKTFormula.size.sumSize]; omega
  have hpart := pkt_ex_partition (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
    (xPrefix xs iv) (by omega) (by omega)
  have hpart_dp := depth_exPartitionF_le (xPrefix xs iv)
  let sDec := (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * (iv + 2) + 5
  have hsDec_le : sDec ≤ B ^ (3 * eN + 8) := numOnes_sDec_le hB (by omega)
  have hBn : 1 ≤ B ^ eN := Nat.pow_pos (by omega)
  have hBw : 1 ≤ B ^ eW0 := Nat.pow_pos (by omega)
  have h32 : 32 ≤ B ^ 5 := Nat.pow_le_pow_left hB 5
  let sC := B ^ (3 * eN + eW0 + 13)
  have hforC : ∀ c ≤ iv, PKTDerives ([] : CNF N) [] (D + 13) W
      ⟨[exFormula c (xPrefix xs iv), .neg (xs.getD iv (.const false))],
       [numOnesEqBody xs wVal iv]⟩ sC := fun c hc => by
    have htr := pkt_ex_cons_false (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
      c (xs.getD iv (.const false)) (xPrefix xs iv) (by omega) (by omega)
    let Γc := [exFormula c (xPrefix xs (iv + 1)), exFormula c (xPrefix xs iv),
      .neg (xs.getD iv (.const false))]
    have hΓc_dp : PKTFormula.depth.maxDepth Γc ≤ D + 2 := by
      dsimp only [Γc, PKTFormula.depth.maxDepth, PKTFormula.depth]
      rw [depth_exFormula, depth_exFormula]; omega
    have hΓc_sz : PKTFormula.size.sumSize Γc ≤ 6 * PKTFormula.size.sumSize (xPrefix xs (iv + 1)) + 12 := by
      dsimp only [Γc, PKTFormula.size.sumSize, PKTFormula.size]
      rw [size_exFormula, size_exFormula]; omega
    have hbits : PKTDerivesL ([] : CNF N) [] (D + 13) W
        (((List.range wVal).map fun b =>
          (numOnesBitPKT xs (iv + 1) b).iff (numOnesBitPKT xs iv b)).map
          fun f => ⟨Γc, [f]⟩) ((2 * sDec + 13) * wVal) := by
      rw [List.map_map]
      have hm := PKTDerivesL.of_forall_mem (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
        (List.range wVal)
        (fun b => ⟨Γc, [(numOnesBitPKT xs (iv + 1) b).iff (numOnesBitPKT xs iv b)]⟩)
        (2 * sDec + 13) (fun b _ => by
          have hA := pkt_decides_numOnesBit (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
            xs (iv + 1) b c (by omega) Γc List.mem_cons_self (by omega)
            (by have := hBitSz (iv + 1) b (by omega); omega)
          have hB0 := pkt_decides_numOnesBit (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
            xs iv b c hc Γc (List.mem_cons_of_mem _ List.mem_cons_self) (by omega)
            (by have := hBitSz iv b (by omega); omega)
          have hA' : PKTDecides ([] : CNF N) [] (D + 13) W Γc
              (numOnesBitPKT xs (iv + 1) b) (c.testBit b) sDec := by
            dsimp only [PKTDecides] at hA ⊢; split_ifs at hA ⊢
            · exact hA.steps_le (by dsimp only [sDec]; rw [show iv + 1 + 1 = iv + 2 by omega])
            · exact hA.steps_le (by dsimp only [sDec]; rw [show iv + 1 + 1 = iv + 2 by omega])
          have hB' : PKTDecides ([] : CNF N) [] (D + 13) W Γc
              (numOnesBitPKT xs iv b) (c.testBit b) sDec := by
            have hle : (14 * (iv + 1) * (iv + 1) + 3 * iv + 18) * (iv + 1) + 5 ≤ sDec := by
              dsimp only [sDec]
              have h1 : (iv + 1) * (iv + 1) ≤ (iv + 2) * (iv + 2) := Nat.mul_le_mul (by omega) (by omega)
              have h2 : 14 * (iv + 1) * (iv + 1) + 3 * iv + 18 ≤
                  14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18 := by
                rw [Nat.mul_assoc 14, Nat.mul_assoc 14]
                have := Nat.mul_le_mul_left 14 h1; omega
              have := Nat.mul_le_mul h2 (show iv + 1 ≤ iv + 2 by omega); omega
            dsimp only [PKTDecides] at hB0 ⊢; split_ifs at hB0 ⊢
            · exact hB0.steps_le hle
            · exact hB0.steps_le hle
          have h1s := hBitSz (iv + 1) b (by omega)
          have h2s := hBitSz iv b (by omega)
          have h1d := hBitDp (iv + 1) b; have h2d := hBitDp iv b
          exact (pkt_iff_of_decides hA' hB' (by omega) (by omega)).steps_le (by omega))
      rwa [List.length_range] at hm
    have hand : PKTDerives ([] : CNF N) [] (D + 13) W ⟨Γc, [numOnesEqBody xs wVal iv]⟩
        ((2 * sDec + 13) * wVal + 1) :=
      PKTDerives.andR _ hbits
        (by change (⟨Γc, [numOnesEqBody xs wVal iv]⟩ : PKTSequent N).depth ≤ D + 13; vpkt_depth)
        (by change (⟨Γc, [numOnesEqBody xs wVal iv]⟩ : PKTSequent N).size ≤ W; vpkt_size)
    have hcut : PKTDerives ([] : CNF N) [] (D + 13) W
        ⟨[exFormula c (xPrefix xs iv), .neg (xs.getD iv (.const false))],
         [numOnesEqBody xs wVal iv]⟩
        (14 * ((xPrefix xs iv).length + 1) * (c + 2) + 25 + ((2 * sDec + 13) * wVal + 1) + 3) :=
      PKTDerives.cutGen (exFormula c (xPrefix xs (iv + 1))) htr hand
        (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [List.mem_singleton.mp ha']; exact List.mem_cons_self)
        (fun _ ha => by cases ha)
        (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact List.mem_cons_self
          · rw [List.mem_singleton.mp ha']; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun _ ha => ha)
        (by rw [depth_exFormula]; omega)
        (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth]
            rw [depth_exFormula]; omega)
        (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]
            rw [size_exFormula, size_exFormula]; omega)
    refine hcut.steps_le ?_
    have h1 : 14 * ((xPrefix xs iv).length + 1) * (c + 2) + 25 ≤ sDec := by
      rw [hfs_len]; dsimp only [sDec]
      have ha : (iv + 1) * (c + 2) ≤ (iv + 2) * (iv + 2) := Nat.mul_le_mul (by omega) (by omega)
      have hb : 14 * (iv + 1) * (c + 2) ≤ 14 * (iv + 2) * (iv + 2) := by
        rw [Nat.mul_assoc 14, Nat.mul_assoc 14]; exact Nat.mul_le_mul_left 14 ha
      have hc' : (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * 1 ≤
          (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * (iv + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_one] at hc'; omega
    have hpos : 1 ≤ B ^ (3 * eN + 8) := Nat.pow_pos (by omega)
    have hposW : 1 ≤ B ^ (3 * eN + 8) * B ^ eW0 := Nat.mul_pos hpos hBw
    have hle : B ^ (3 * eN + 8) ≤ B ^ (3 * eN + 8) * B ^ eW0 := Nat.le_mul_of_pos_right _ hBw
    have h2 : (2 * sDec + 13) * wVal ≤ 16 * (B ^ (3 * eN + 8) * B ^ eW0) := by
      have := Nat.mul_le_mul (show 2 * sDec + 13 ≤ 16 * B ^ (3 * eN + 8) by omega) hw_le
      rwa [Nat.mul_assoc] at this
    calc 14 * ((xPrefix xs iv).length + 1) * (c + 2) + 25 + ((2 * sDec + 13) * wVal + 1) + 3
          ≤ 32 * (B ^ (3 * eN + 8) * B ^ eW0) := by omega
      _ ≤ B ^ 5 * (B ^ (3 * eN + 8) * B ^ eW0) := Nat.mul_le_mul_right _ h32
      _ = sC := by dsimp only [sC]; rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have horL_br : PKTDerivesL ([] : CNF N) [] (D + 13) W
      (((List.range ((xPrefix xs iv).length + 1)).map fun c => exFormula c (xPrefix xs iv)).map
        fun g => ⟨[g, .neg (xs.getD iv (.const false))], [numOnesEqBody xs wVal iv]⟩) (sC * (iv + 1)) := by
    rw [List.map_map]
    have hm := PKTDerivesL.of_forall_mem (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
      (List.range ((xPrefix xs iv).length + 1))
      (fun c => ⟨[exFormula c (xPrefix xs iv), .neg (xs.getD iv (.const false))],
        [numOnesEqBody xs wVal iv]⟩) sC
      (fun c hc => hforC c (by have := List.mem_range.mp hc; omega))
    have hlen : (List.range ((xPrefix xs iv).length + 1)).length = iv + 1 := by
      rw [List.length_range, hfs_len]
    rwa [hlen] at hm
  have horL : PKTDerives ([] : CNF N) [] (D + 13) W
      ⟨[exPartitionF (xPrefix xs iv), .neg (xs.getD iv (.const false))],
       [numOnesEqBody xs wVal iv]⟩ (sC * (iv + 1) + 1) :=
    PKTDerives.orL _ horL_br
      (by
        change (⟨[exPartitionF (xPrefix xs iv), .neg (xs.getD iv (.const false))],
          [numOnesEqBody xs wVal iv]⟩ : PKTSequent N).depth ≤ D + 13
        simp only [PKTSequent.depth, PKTFormula.depth.maxDepth]
        have hneg : (PKTFormula.neg (xs.getD iv (.const false))).depth =
            (xs.getD iv (.const false)).depth := rfl
        omega)
      (by
        change (⟨[exPartitionF (xPrefix xs iv), .neg (xs.getD iv (.const false))],
          [numOnesEqBody xs wVal iv]⟩ : PKTSequent N).size ≤ W
        simp only [PKTSequent.size, PKTFormula.size.sumSize]
        have hneg : (PKTFormula.neg (xs.getD iv (.const false))).size =
            1 + (xs.getD iv (.const false)).size := rfl
        omega)
  have hcutP : PKTDerives ([] : CNF N) [] (D + 13) W
      ⟨[.neg (xs.getD iv (.const false))], [numOnesEqBody xs wVal iv]⟩
      (20 * ((xPrefix xs iv).length + 1) * ((xPrefix xs iv).length + 1) * ((xPrefix xs iv).length + 2) +
        12 * ((xPrefix xs iv).length + 1) + 10 + (sC * (iv + 1) + 1) + 3) :=
    PKTDerives.cutGen (exPartitionF (xPrefix xs iv)) hpart horL
      (fun _ ha => by cases ha) (fun _ ha => by cases ha)
      (fun _ ha => ha) (fun _ ha => ha)
      (by omega)
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
  refine hcutP.steps_le ?_
  have h1 : 20 * ((xPrefix xs iv).length + 1) * ((xPrefix xs iv).length + 1) * ((xPrefix xs iv).length + 2) +
      12 * ((xPrefix xs iv).length + 1) + 10 ≤ B ^ (3 * eN + 8) := by
    rw [hfs_len]; exact numOnes_partition_steps_le hB (by omega)
  have h2 : sC * (iv + 1) ≤ 2 * (sC * B ^ eN) := by
    have := Nat.mul_le_mul_left sC (show iv + 1 ≤ 2 * B ^ eN by omega)
    rw [Nat.mul_left_comm] at this; exact this
  have h3 : sC * B ^ eN = B ^ (4 * eN + eW0 + 13) := by
    dsimp only [sC]; rw [← Nat.pow_add]; congr 1; omega
  have hpos4 : 1 ≤ B ^ (4 * eN + eW0 + 13) := Nat.pow_pos (by omega)
  have h1le : B ^ (3 * eN + 8) ≤ B ^ (4 * eN + eW0 + 13) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
  calc _ ≤ 8 * B ^ (4 * eN + eW0 + 13) := by omega
    _ ≤ B ^ 3 * B ^ (4 * eN + eW0 + 13) := Nat.mul_le_mul_right _ h8
    _ = B ^ (4 * eN + eW0 + 16) := by rw [← Nat.pow_add]; congr 1; omega
    _ ≤ B ^ (4 * eN + 2 * eW0 + 16) := Nat.pow_le_pow_right (by omega) (by omega)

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
  have hfs_dp1 : PKTFormula.depth.maxDepth (xPrefix xs (iv + 1)) ≤ D :=
    (xPrefix_bounds hS xs hxs (iv + 1)).1
  have hxdp : (xs.getD iv (.const false)).depth ≤ D := by
    have h1 := hfs_dp1; simp only [xPrefix, PKTFormula.depth.maxDepth] at h1; omega
  have hxsz : (xs.getD iv (.const false)).size ≤ PKTFormula.size.sumSize (xPrefix xs (iv + 1)) :=
    PKTFormula.size_le_sumSize_of_mem (fs := xPrefix xs (iv + 1)) List.mem_cons_self
  have hfs_sz : PKTFormula.size.sumSize (xPrefix xs iv) ≤
      PKTFormula.size.sumSize (xPrefix xs (iv + 1)) := by
    simp only [xPrefix, PKTFormula.size.sumSize]; omega
  have hpart := pkt_ex_partition (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
    (xPrefix xs iv) (by omega) (by omega)
  have hpart_dp := depth_exPartitionF_le (xPrefix xs iv)
  let sDec := (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * (iv + 2) + 5
  have hsDec_le : sDec ≤ B ^ (3 * eN + 8) := numOnes_sDec_le hB (by omega)
  have hBn : 1 ≤ B ^ eN := Nat.pow_pos (by omega)
  have hBw : 1 ≤ B ^ eW0 := Nat.pow_pos (by omega)
  have h16 : 16 ≤ B ^ 4 := pow4_ge_16 hB
  have hBitLe : B ^ (2 * eN + 4) * S ≤ B ^ (2 * eN + eW0 + 4) * S :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))
  let sC2 := B ^ (3 * eN + 2 * eW0 + 12)
  have hforC2 : ∀ c ≤ iv, PKTDerives ([] : CNF N) [] (D + 13) W
      ⟨[exFormula c (xPrefix xs iv), xs.getD iv (.const false)],
       [numOnesSuccBody xs wVal iv]⟩ sC2 := fun c hc => by
    have htr := pkt_ex_cons_true (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
      c (xs.getD iv (.const false)) (xPrefix xs iv) (by omega) (by omega)
    let Γc := [exFormula (c + 1) (xPrefix xs (iv + 1)), exFormula c (xPrefix xs iv),
      xs.getD iv (.const false)]
    have hΓc_dp : PKTFormula.depth.maxDepth Γc ≤ D + 2 := by
      dsimp only [Γc, PKTFormula.depth.maxDepth]
      rw [depth_exFormula, depth_exFormula]; omega
    have hΓc_sz : PKTFormula.size.sumSize Γc ≤ 6 * PKTFormula.size.sumSize (xPrefix xs (iv + 1)) + 12 := by
      dsimp only [Γc, PKTFormula.size.sumSize]
      rw [size_exFormula, size_exFormula]; omega
    let sBit2 := sDec * wVal + 2 * sDec + 25
    have hbits : PKTDerivesL ([] : CNF N) [] (D + 13) W
        (((List.range wVal).map fun b =>
          (numOnesBitPKT xs (iv + 1) b).iff
            (pktXor (numOnesBitPKT xs iv b)
              (.andList ((List.range b).map fun j => numOnesBitPKT xs iv j)))).map
          fun f => ⟨Γc, [f]⟩) (sBit2 * wVal) := by
      rw [List.map_map]
      have hm := PKTDerivesL.of_forall_mem (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
        (List.range wVal)
        (fun b => ⟨Γc, [(numOnesBitPKT xs (iv + 1) b).iff
          (pktXor (numOnesBitPKT xs iv b)
            (.andList ((List.range b).map fun j => numOnesBitPKT xs iv j)))]⟩)
        sBit2 (fun b hb => by
          have hblt : b < wVal := List.mem_range.mp hb
          have hA := pkt_decides_numOnesBit (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
            xs (iv + 1) b (c + 1) (by omega) Γc List.mem_cons_self (by omega)
            (by have := hBitSz (iv + 1) b (by omega); omega)
          have hA' : PKTDecides ([] : CNF N) [] (D + 13) W Γc
              (numOnesBitPKT xs (iv + 1) b) ((c + 1).testBit b) sDec := by
            dsimp only [PKTDecides] at hA ⊢; split_ifs at hA ⊢
            · exact hA.steps_le (by dsimp only [sDec]; rw [show iv + 1 + 1 = iv + 2 by omega])
            · exact hA.steps_le (by dsimp only [sDec]; rw [show iv + 1 + 1 = iv + 2 by omega])
          have hDecRowI : ∀ j : Nat, PKTDecides ([] : CNF N) [] (D + 13) W Γc
              (numOnesBitPKT xs iv j) (c.testBit j) sDec := fun j => by
            have h0 := pkt_decides_numOnesBit (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
              xs iv j c hc Γc (List.mem_cons_of_mem _ List.mem_cons_self) (by omega)
              (by have := hBitSz iv j (by omega); omega)
            have hle : (14 * (iv + 1) * (iv + 1) + 3 * iv + 18) * (iv + 1) + 5 ≤ sDec := by
              dsimp only [sDec]
              have h1 : (iv + 1) * (iv + 1) ≤ (iv + 2) * (iv + 2) := Nat.mul_le_mul (by omega) (by omega)
              have h2 : 14 * (iv + 1) * (iv + 1) + 3 * iv + 18 ≤
                  14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18 := by
                rw [Nat.mul_assoc 14, Nat.mul_assoc 14]
                have := Nat.mul_le_mul_left 14 h1; omega
              have := Nat.mul_le_mul h2 (show iv + 1 ≤ iv + 2 by omega); omega
            dsimp only [PKTDecides] at h0 ⊢; split_ifs at h0 ⊢
            · exact h0.steps_le hle
            · exact h0.steps_le hle
          let carFs := (List.range b).map fun j => numOnesBitPKT xs iv j
          have hcar_sz : PKTFormula.size.sumSize carFs ≤ B ^ eW0 * (B ^ (2 * eN + 4) * S) := by
            have h := PKTFormula.sumSize_le_length_mul (B ^ (2 * eN + 4) * S) carFs (fun u hu => by
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; exact hBitSz iv j (by omega))
            rw [show carFs.length = b by simp [carFs]] at h
            exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))
          have hcar_dp : PKTFormula.depth.maxDepth carFs ≤ D + 3 := by
            rw [PKTFormula.maxDepth_le_iff]; intro u hu
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; exact hBitDp iv j
          have hBigEq : B ^ eW0 * (B ^ (2 * eN + 4) * S) = B ^ (2 * eN + eW0 + 4) * S := by
            rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
          have hBitLe : B ^ (2 * eN + 4) * S ≤ B ^ (2 * eN + eW0 + 4) * S :=
            Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))
          have hposBig : 1 ≤ B ^ (2 * eN + eW0 + 4) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
          have hCarW : PKTFormula.size.sumSize Γc + PKTFormula.size.sumSize carFs + 4 ≤ W := by
            omega
          have hCar0 := pkt_decides_andList (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
            (Γ := Γc) (fs := carFs) (fun j => c.testBit j) (s := sDec)
            (fun j hj => by
              have hjb : j < b := by simpa [carFs] using hj
              simpa [carFs] using hDecRowI j)
            (by omega) hCarW
          rw [show carFs.length = b by simp [carFs]] at hCar0
          have hCar_bigW : PKTFormula.size.sumSize Γc + 5 * (numOnesBitPKT xs (iv + 1) b).size +
              5 * (pktXor (numOnesBitPKT xs iv b) (.andList carFs)).size + 24 ≤ W := by
            have h1 := hBitSz (iv + 1) b (by omega)
            have h2 := hBitSz iv b (by omega)
            simp only [pktXor, PKTFormula.size, PKTFormula.size.sumSize]; omega
          have hXor := pkt_decides_xor (hDecRowI b) hCar0
            (by have := hBitDp iv b; simp only [PKTFormula.depth]; omega)
            (by have := hBitSz iv b (by omega)
                simp only [pktXor, PKTFormula.size, PKTFormula.size.sumSize] at hCar_bigW ⊢; omega)
          rw [← testBit_succ_eq_xor c b] at hXor
          have hiff := pkt_iff_of_decides hA' hXor
            (by have := hBitDp (iv + 1) b; have := hBitDp iv b
                simp only [pktXor, PKTFormula.depth, PKTFormula.depth.maxDepth]; omega)
            hCar_bigW
          have hbw : sDec * b ≤ sDec * wVal := Nat.mul_le_mul_left sDec (by omega)
          exact hiff.steps_le (by dsimp only [sBit2]; omega))
      rwa [List.length_range] at hm
    have hand : PKTDerives ([] : CNF N) [] (D + 13) W ⟨Γc, [numOnesSuccBody xs wVal iv]⟩
        (sBit2 * wVal + 1) :=
      PKTDerives.andR _ hbits
        (by change (⟨Γc, [numOnesSuccBody xs wVal iv]⟩ : PKTSequent N).depth ≤ D + 13; vpkt_depth)
        (by change (⟨Γc, [numOnesSuccBody xs wVal iv]⟩ : PKTSequent N).size ≤ W; vpkt_size)
    have hcut : PKTDerives ([] : CNF N) [] (D + 13) W
        ⟨[exFormula c (xPrefix xs iv), xs.getD iv (.const false)],
         [numOnesSuccBody xs wVal iv]⟩
        (14 * ((xPrefix xs iv).length + 1) * (c + 3) + 3 * (c + 2) + 29 + (sBit2 * wVal + 1) + 3) :=
      PKTDerives.cutGen (exFormula (c + 1) (xPrefix xs (iv + 1))) htr hand
        (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [List.mem_singleton.mp ha']; exact List.mem_cons_self)
        (fun _ ha => by cases ha)
        (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact List.mem_cons_self
          · rw [List.mem_singleton.mp ha']; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun _ ha => ha)
        (by rw [depth_exFormula]; omega)
        (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth]; rw [depth_exFormula]; omega)
        (by simp only [PKTSequent.size, PKTFormula.size.sumSize]
            rw [size_exFormula, size_exFormula]; omega)
    refine hcut.steps_le ?_
    have h1 : 14 * ((xPrefix xs iv).length + 1) * (c + 3) + 3 * (c + 2) + 29 ≤ 2 * sDec := by
      rw [hfs_len]; dsimp only [sDec]
      have ha : (iv + 1) * (c + 3) ≤ 2 * ((iv + 2) * (iv + 2)) := by
        have : c + 3 ≤ 2 * (iv + 2) := by omega
        have := Nat.mul_le_mul (show iv + 1 ≤ iv + 2 by omega) this
        rwa [Nat.mul_left_comm] at this
      have hb : 14 * (iv + 1) * (c + 3) ≤ 2 * (14 * (iv + 2) * (iv + 2)) := by
        calc 14 * (iv + 1) * (c + 3)
              = 14 * ((iv + 1) * (c + 3)) := Nat.mul_assoc 14 _ _
          _ ≤ 14 * (2 * ((iv + 2) * (iv + 2))) := Nat.mul_le_mul_left 14 ha
          _ = 2 * (14 * (iv + 2) * (iv + 2)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
      have hc' : (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * 1 ≤
          (14 * (iv + 2) * (iv + 2) + 3 * (iv + 1) + 18) * (iv + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_one] at hc'; omega
    have hpos : 1 ≤ B ^ (3 * eN + 8) := Nat.pow_pos (by omega)
    have hposW : 1 ≤ B ^ (3 * eN + 8) * B ^ eW0 := Nat.mul_pos hpos hBw
    have hposW2 : 1 ≤ B ^ (3 * eN + 8) * B ^ (2 * eW0) := Nat.mul_pos hpos (Nat.pow_pos (by omega))
    have h25 : 25 ≤ B ^ (3 * eN + 8) * B ^ eW0 := by
      have h256 : 256 ≤ B ^ (3 * eN + 8) :=
        Nat.le_trans (Nat.pow_le_pow_left hB 8) (Nat.pow_le_pow_right (by omega) (by omega))
      have hle := Nat.le_mul_of_pos_right (B ^ (3 * eN + 8)) hBw
      omega
    have hsBit2_le : sBit2 ≤ 4 * (B ^ (3 * eN + 8) * B ^ eW0) := by
      have hsw : sDec * wVal ≤ B ^ (3 * eN + 8) * B ^ eW0 := Nat.mul_le_mul hsDec_le hw_le
      have hs1 : sDec ≤ B ^ (3 * eN + 8) * B ^ eW0 :=
        Nat.le_trans hsDec_le (Nat.le_mul_of_pos_right _ hBw)
      dsimp only [sBit2]; omega
    have hmul : sBit2 * wVal ≤ 4 * (B ^ (3 * eN + 8) * B ^ (2 * eW0)) := by
      have h := Nat.mul_le_mul hsBit2_le hw_le
      have heq : 4 * (B ^ (3 * eN + 8) * B ^ eW0) * B ^ eW0 =
          4 * (B ^ (3 * eN + 8) * B ^ (2 * eW0)) := by
        rw [Nat.mul_assoc 4, Nat.mul_assoc (B ^ (3 * eN + 8)), ← Nat.pow_add,
          show eW0 + eW0 = 2 * eW0 by omega]
      omega
    have hsd2 : sDec ≤ B ^ (3 * eN + 8) * B ^ (2 * eW0) :=
      Nat.le_trans hsDec_le (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    calc 14 * ((xPrefix xs iv).length + 1) * (c + 3) + 3 * (c + 2) + 29 + (sBit2 * wVal + 1) + 3
          ≤ 16 * (B ^ (3 * eN + 8) * B ^ (2 * eW0)) := by omega
      _ ≤ B ^ 4 * (B ^ (3 * eN + 8) * B ^ (2 * eW0)) := Nat.mul_le_mul_right _ h16
      _ = sC2 := by dsimp only [sC2]; rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have horL_br : PKTDerivesL ([] : CNF N) [] (D + 13) W
      (((List.range ((xPrefix xs iv).length + 1)).map fun c => exFormula c (xPrefix xs iv)).map
        fun g => ⟨[g, xs.getD iv (.const false)], [numOnesSuccBody xs wVal iv]⟩) (sC2 * (iv + 1)) := by
    rw [List.map_map]
    have hm := PKTDerivesL.of_forall_mem (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
      (List.range ((xPrefix xs iv).length + 1))
      (fun c => ⟨[exFormula c (xPrefix xs iv), xs.getD iv (.const false)],
        [numOnesSuccBody xs wVal iv]⟩) sC2
      (fun c hc => hforC2 c (by have := List.mem_range.mp hc; omega))
    have hlen : (List.range ((xPrefix xs iv).length + 1)).length = iv + 1 := by
      rw [List.length_range, hfs_len]
    rwa [hlen] at hm
  have horL : PKTDerives ([] : CNF N) [] (D + 13) W
      ⟨[exPartitionF (xPrefix xs iv), xs.getD iv (.const false)],
       [numOnesSuccBody xs wVal iv]⟩ (sC2 * (iv + 1) + 1) :=
    PKTDerives.orL _ horL_br
      (by
        change (⟨[exPartitionF (xPrefix xs iv), xs.getD iv (.const false)],
          [numOnesSuccBody xs wVal iv]⟩ : PKTSequent N).depth ≤ D + 13
        simp only [PKTSequent.depth, PKTFormula.depth.maxDepth]; omega)
      (by
        change (⟨[exPartitionF (xPrefix xs iv), xs.getD iv (.const false)],
          [numOnesSuccBody xs wVal iv]⟩ : PKTSequent N).size ≤ W
        simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega)
  have hcutP : PKTDerives ([] : CNF N) [] (D + 13) W
      ⟨[xs.getD iv (.const false)], [numOnesSuccBody xs wVal iv]⟩
      (20 * ((xPrefix xs iv).length + 1) * ((xPrefix xs iv).length + 1) * ((xPrefix xs iv).length + 2) +
        12 * ((xPrefix xs iv).length + 1) + 10 + (sC2 * (iv + 1) + 1) + 3) :=
    PKTDerives.cutGen (exPartitionF (xPrefix xs iv)) hpart horL
      (fun _ ha => by cases ha) (fun _ ha => by cases ha)
      (fun _ ha => ha) (fun _ ha => ha)
      (by omega)
      (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth]; omega)
      (by simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega)
  refine hcutP.steps_le ?_
  have h1 : 20 * ((xPrefix xs iv).length + 1) * ((xPrefix xs iv).length + 1) * ((xPrefix xs iv).length + 2) +
      12 * ((xPrefix xs iv).length + 1) + 10 ≤ B ^ (3 * eN + 8) := by
    rw [hfs_len]; exact numOnes_partition_steps_le hB (by omega)
  have h2 : sC2 * (iv + 1) ≤ 2 * (sC2 * B ^ eN) := by
    have := Nat.mul_le_mul_left sC2 (show iv + 1 ≤ 2 * B ^ eN by omega)
    rw [Nat.mul_left_comm] at this; exact this
  have h3 : sC2 * B ^ eN = B ^ (4 * eN + 2 * eW0 + 12) := by
    dsimp only [sC2]; rw [← Nat.pow_add]; congr 1; omega
  have hpos4 : 1 ≤ B ^ (4 * eN + 2 * eW0 + 12) := Nat.pow_pos (by omega)
  have h1le : B ^ (3 * eN + 8) ≤ B ^ (4 * eN + 2 * eW0 + 12) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
  calc _ ≤ 8 * B ^ (4 * eN + 2 * eW0 + 12) := by omega
    _ ≤ B ^ 3 * B ^ (4 * eN + 2 * eW0 + 12) := Nat.mul_le_mul_right _ h8
    _ = B ^ (4 * eN + 2 * eW0 + 15) := by rw [← Nat.pow_add]; congr 1; omega
    _ ≤ B ^ (4 * eN + 2 * eW0 + 16) := Nat.pow_le_pow_right (by omega) (by omega)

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
  have hL_eq : (fun U => (E' U).length) = updateEnv (fun U => (E U).length) Y wit.length := by
    funext U; by_cases hU : U = Y <;> simp [E', updateEnv, hU]
  have hnE' : nTerm.evalLen ρ (fun U => (E' U).length) = nVal := by
    rw [hL_eq]; exact evalLen_updateStr_unused Y wit.length ρ _ nTerm hY_n
  have hwE' : wTerm.evalLen ρ (fun U => (E' U).length) = wVal := by
    rw [hL_eq]; exact evalLen_updateStr_unused Y wit.length ρ _ wTerm hY_w
  have hEX' : E' X = xs := updateEnv_ne E wit (Ne.symm hY_X)
  have hxs_b : ∀ f ∈ xs, f.depth ≤ D ∧ f.size ≤ S := hE.2 X
  have h16 : 16 ≤ B ^ 4 := pow4_ge_16 hB
  have hBn : 1 ≤ B ^ eN := Nat.pow_pos (by omega)
  have hBw : 1 ≤ B ^ eW0 := Nat.pow_pos (by omega)
  have hbit_bound : 1 + (nVal + 1) * (4 + 2 * nVal * S) ≤ B ^ eBit * S := by
    have h1 : nVal + 1 ≤ 2 * B ^ eN := by omega
    have h2 : 4 + 2 * nVal * S ≤ 6 * (B ^ eN * S) := by
      have hmul : nVal * S ≤ B ^ eN * S := Nat.mul_le_mul_right S hn_le
      have hpos1 : 1 ≤ B ^ eN * S := Nat.mul_pos hBn hS
      rw [Nat.mul_assoc 2]; omega
    have h3 : (nVal + 1) * (4 + 2 * nVal * S) ≤ (2 * B ^ eN) * (6 * (B ^ eN * S)) :=
      Nat.mul_le_mul h1 h2
    have h4 : (2 * B ^ eN) * (6 * (B ^ eN * S)) = 12 * (B ^ (2 * eN) * S) := by
      rw [show 2 * eN = eN + eN by omega, Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rw [← Nat.mul_assoc 2 6]
    have hpos : 1 ≤ B ^ (2 * eN) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    calc 1 + (nVal + 1) * (4 + 2 * nVal * S)
          ≤ 16 * (B ^ (2 * eN) * S) := by omega
      _ ≤ B ^ 4 * (B ^ (2 * eN) * S) := Nat.mul_le_mul_right _ h16
      _ = B ^ eBit * S := by
          dsimp only [eBit]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 4), ← Nat.pow_add]
  refine ⟨by dsimp only [wit, nVal, wVal, NumTerm.evalLen]; rw [numOnesWitPKT_length], fun f hf => ?_, ?_⟩
  · have hb := numOnesWitPKT_bounds hS xs hxs_b nVal wVal f hf
    exact ⟨hb.1, Nat.le_trans hb.2 hbit_bound⟩
  · -- Prove `PKTDerives [] [] (D + 12) (B ^ eP * S) ⟨[], [⟦numOnesForm⟧]⟩ (B ^ eK)`
    let W := B ^ eP * S
    let iVar := max nTerm.maxVar wTerm.maxVar + 1
    -- Helper bounds on sizes of all subformulas appearing in `numOnesForm`
    have hBitSz : ∀ i b, i ≤ nVal → (numOnesBitPKT xs i b).size ≤ B ^ eBit * S := fun i b hi => by
      have h1 := size_numOnesBitPKT_le hS xs hxs_b i b
      have h2 := Nat.mul_le_mul (show i + 1 ≤ nVal + 1 by omega)
        (show 4 + 2 * i * S ≤ 4 + 2 * nVal * S by
          have := Nat.mul_le_mul_right S (Nat.mul_le_mul_left 2 hi); omega)
      omega
    have hBitDp : ∀ i b, (numOnesBitPKT xs i b).depth ≤ D + 3 :=
      fun i b => depth_numOnesBitPKT_le hS xs hxs_b i b
    have hPowW : ∀ (c : Nat) (a₁ a₂ : Nat), c ≤ B ^ 8 → a₁ ≤ 4 * eN → a₂ ≤ 2 * eW0 →
        c * (B ^ a₁ * B ^ a₂ * S) ≤ W := fun c a₁ a₂ hc ha₁ ha₂ => by
      have hle : a₁ + a₂ + 8 ≤ eP := by dsimp only [eP]; omega
      calc c * (B ^ a₁ * B ^ a₂ * S)
            ≤ B ^ 8 * (B ^ (a₁ + a₂) * S) := by
              rw [Nat.pow_add]; exact Nat.mul_le_mul hc (Nat.le_refl _)
        _ = B ^ (a₁ + a₂ + 8) * S := by
              rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 8), ← Nat.pow_add]
        _ ≤ B ^ eP * S := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hle)
    have h256 : 256 ≤ B ^ 8 := Nat.pow_le_pow_left hB 8
    have hPosBig : 1 ≤ B ^ (4 * eN) * B ^ (2 * eW0) * S :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) hS
    -- Abbreviations for translated conjuncts
    let row0EqF := pktTranslate ρ E' (binEqForm (rowBV Y .zero wTerm) zeroBV wTerm)
    let stepF (iv : Nat) := pktTranslate (updateEnv ρ iVar iv) E'
      (.and
        (.imp (.neg (.mem (.var iVar) X))
          (binEqForm (rowBV Y (.add (.var iVar) .one) wTerm) (rowBV Y (.var iVar) wTerm) wTerm))
        (.imp (.mem (.var iVar) X)
          (binSuccForm (rowBV Y (.var iVar) wTerm) (rowBV Y (.add (.var iVar) .one) wTerm) wTerm)))
    -- Exact evaluation of `pktTranslate` on `numOnesForm`
    have hnum_eq : pktTranslate ρ E' (numOnesForm X Y nTerm wTerm) =
        .andList [row0EqF, .andList ((List.range nVal).map stepF)] := by
      dsimp only [numOnesForm, pktTranslate, row0EqF, stepF, iVar]
      rw [hnE']
    -- Depth & size of `row0EqF`
    have hrow0_eq : row0EqF =
        .andList ((List.range wVal).map fun b => (numOnesBitPKT xs 0 b).iff (.const false)) := by
      dsimp only [row0EqF, binEqForm, rowBV, zeroBV, SigmaB0Form.iff, SigmaB0Form.imp, pktTranslate]
      rw [hwE']
      congr 1; apply List.map_congr_left; intro b hb
      have hblt : b < wVal := List.mem_range.mp hb
      have hw_upd : wTerm.evalLen (updateEnv ρ (max (max (max 0 wTerm.maxVar) 0) wTerm.maxVar + 1) b)
          (fun U => (E' U).length) = wVal := by
        rw [evalLen_update_above wTerm ρ _ _ b (by omega), hwE']
      simp only [NumTerm.evalLen, updateEnv_same, Nat.zero_mul, Nat.zero_add,
        E', updateEnv_same, PKTFormula.iff, PKTFormula.imp]
      have h0b := numOnesWitPKT_getD xs nVal wVal 0 b (Nat.zero_le nVal) hblt
      simp only [Nat.zero_mul, Nat.zero_add] at h0b
      exact congrArg (fun u => (u.iff (.const false))) h0b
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
    -- Derive Conjunct 1: `⇒ row0EqF`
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
        (by rw [← hrow0_eq]; vpkt_depth)
        (by
          have hW : 16 * (wVal + 1) + 4 ≤ W := by
            have h1 : 16 * (wVal + 1) + 4 ≤ 64 * (B ^ 0 * B ^ eW0 * S) := by
              have : 1 ≤ B ^ eW0 * S := Nat.mul_pos hBw hS
              have : wVal ≤ B ^ eW0 * S := Nat.le_trans hw_le (Nat.le_mul_of_pos_right _ hS)
              simp only [Nat.pow_zero, Nat.one_mul]; omega
            exact Nat.le_trans h1 (hPowW 64 0 eW0 (by omega) (Nat.zero_le _) (by omega))
          rw [← hrow0_eq]; vpkt_size)
    -- Analyze each step `iv < nVal`
    let eqBody (iv : Nat) : PKTFormula N := numOnesEqBody xs wVal iv
    let succBody (iv : Nat) : PKTFormula N := numOnesSuccBody xs wVal iv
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
        have hk_gt : max iVar wTerm.maxVar < kVar := by
          dsimp only [kVar, rowBV, NumTerm.maxVar]; omega
        unfold binEqForm
        simp only [SigmaB0Form.iff, SigmaB0Form.imp, pktTranslate, hw1,
          eqBody, numOnesEqBody, PKTFormula.iff, PKTFormula.imp]
        congr 1; apply List.map_congr_left; intro b hb
        have hblt : b < wVal := List.mem_range.mp hb
        have hw2 : wTerm.evalLen (updateEnv (updateEnv ρ iVar iv) kVar b) (fun U => (E' U).length) = wVal := by
          rw [evalLen_update_above wTerm _ _ kVar b (by omega), hw1]
        have hiv2 : updateEnv (updateEnv ρ iVar iv) kVar b iVar = iv := by
          rw [updateEnv_ne _ _ (by omega), updateEnv_same]
        have hrow_succ : pktTranslate (updateEnv (updateEnv ρ iVar iv) kVar b) E'
            ((rowBV Y (.add (.var iVar) .one) wTerm).bitAt (.var kVar)) =
            numOnesBitPKT xs (iv + 1) b := by
          simp only [rowBV, pktTranslate, NumTerm.evalLen, updateEnv_same, hiv2, hw2, E', wit]
          exact numOnesWitPKT_getD xs nVal wVal (iv + 1) b (by omega) hblt
        have hrow_i : pktTranslate (updateEnv (updateEnv ρ iVar iv) kVar b) E'
            ((rowBV Y (.var iVar) wTerm).bitAt (.var kVar)) =
            numOnesBitPKT xs iv b := by
          simp only [rowBV, pktTranslate, NumTerm.evalLen, updateEnv_same, hiv2, hw2, E', wit]
          exact numOnesWitPKT_getD xs nVal wVal iv b (by omega) hblt
        rw [hrow_succ, hrow_i]
      have heq2 : pktTranslate (updateEnv ρ iVar iv) E'
          (binSuccForm (rowBV Y (.var iVar) wTerm) (rowBV Y (.add (.var iVar) .one) wTerm) wTerm) =
          succBody iv := by
        let kVar := max (max (rowBV Y (.var iVar) wTerm).boundVar
          (rowBV Y (.add (.var iVar) .one) wTerm).boundVar) wTerm.maxVar + 1
        let jVar := kVar + 1
        have hk_gt : max iVar wTerm.maxVar < kVar := by
          dsimp only [kVar, rowBV, NumTerm.maxVar]; omega
        unfold binSuccForm
        simp only [SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, pktTranslate, hw1,
          succBody, numOnesSuccBody, PKTFormula.iff, PKTFormula.imp, pktXor]
        congr 1; apply List.map_congr_left; intro b hb
        have hblt : b < wVal := List.mem_range.mp hb
        have hw2 : wTerm.evalLen (updateEnv (updateEnv ρ iVar iv) kVar b) (fun U => (E' U).length) = wVal := by
          rw [evalLen_update_above wTerm _ _ kVar b (by omega), hw1]
        have hiv2 : updateEnv (updateEnv ρ iVar iv) kVar b iVar = iv := by
          rw [updateEnv_ne _ _ (by omega), updateEnv_same]
        have hrow_succ : pktTranslate (updateEnv (updateEnv ρ iVar iv) kVar b) E'
            ((rowBV Y (.add (.var iVar) .one) wTerm).bitAt (.var kVar)) =
            numOnesBitPKT xs (iv + 1) b := by
          simp only [rowBV, pktTranslate, NumTerm.evalLen, updateEnv_same, hiv2, hw2, E', wit]
          exact numOnesWitPKT_getD xs nVal wVal (iv + 1) b (by omega) hblt
        have hrow_i : pktTranslate (updateEnv (updateEnv ρ iVar iv) kVar b) E'
            ((rowBV Y (.var iVar) wTerm).bitAt (.var kVar)) =
            numOnesBitPKT xs iv b := by
          simp only [rowBV, pktTranslate, NumTerm.evalLen, updateEnv_same, hiv2, hw2, E', wit]
          exact numOnesWitPKT_getD xs nVal wVal iv b (by omega) hblt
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
          simp only [rowBV, pktTranslate, NumTerm.evalLen, updateEnv_same, hi3, hw3, E', wit]
          exact numOnesWitPKT_getD xs nVal wVal iv j (by omega) (by omega)
        rw [hrow_succ, hrow_i, hcarry]
      dsimp only [stepF, SigmaB0Form.imp, pktTranslate, PKTFormula.imp]
      rw [heq1, heq2]
      simp only [NumTerm.evalLen, updateEnv_same, hEX']
    -- Depth & size bounds for `eqBody iv`, `succBody iv`, `stepF iv`
    have heqBody_bounds : ∀ iv < nVal,
        (eqBody iv).depth ≤ D + 6 ∧ (eqBody iv).size ≤ 16 * B ^ eW0 * (B ^ eBit * S) := fun iv hiv => by
      refine ⟨?_, ?_⟩
      · simp only [eqBody, numOnesEqBody, PKTFormula.depth]
        have hm : PKTFormula.depth.maxDepth
            ((List.range wVal).map fun b =>
              (numOnesBitPKT xs (iv + 1) b).iff (numOnesBitPKT xs iv b)) ≤ D + 5 := by
          rw [PKTFormula.maxDepth_le_iff]; intro g hg
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
          have h1 := hBitDp (iv + 1) b; have h2 := hBitDp iv b
          simp only [PKTFormula.iff, PKTFormula.imp, PKTFormula.depth, PKTFormula.depth.maxDepth]; omega
        omega
      · simp only [eqBody, numOnesEqBody, PKTFormula.size]
        have hs := PKTFormula.sumSize_le_length_mul (12 * (B ^ eBit * S))
          ((List.range wVal).map fun b =>
            (numOnesBitPKT xs (iv + 1) b).iff (numOnesBitPKT xs iv b)) (fun g hg => by
              obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
              have h1 := hBitSz (iv + 1) b (by omega)
              have h2 := hBitSz iv b (by omega)
              have hpos : 1 ≤ B ^ eBit * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
              simp only [PKTFormula.iff, PKTFormula.imp, PKTFormula.size, PKTFormula.size.sumSize]
              omega)
        rw [List.length_map, List.length_range] at hs
        have hpos : 1 ≤ B ^ eW0 * (B ^ eBit * S) :=
          Nat.mul_pos hBw (Nat.mul_pos (Nat.pow_pos (by omega)) hS)
        have hm := Nat.mul_le_mul_right (12 * (B ^ eBit * S)) hw_le
        rw [Nat.mul_left_comm (B ^ eW0) 12] at hm
        rw [Nat.mul_assoc 16]; omega
    have hsuccBody_bounds : ∀ iv < nVal,
        (succBody iv).depth ≤ D + 9 ∧
        (succBody iv).size ≤ 64 * B ^ (2 * eW0) * (B ^ eBit * S) := fun iv hiv => by
      refine ⟨?_, ?_⟩
      · simp only [succBody, numOnesSuccBody, PKTFormula.depth]
        have hm : PKTFormula.depth.maxDepth
            ((List.range wVal).map fun b =>
              (numOnesBitPKT xs (iv + 1) b).iff
                (pktXor (numOnesBitPKT xs iv b)
                  (.andList ((List.range b).map fun j => numOnesBitPKT xs iv j)))) ≤ D + 8 := by
          rw [PKTFormula.maxDepth_le_iff]; intro g hg
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
          have h1 := hBitDp (iv + 1) b; have h2 := hBitDp iv b
          have hc : PKTFormula.depth.maxDepth
              ((List.range b).map fun j => numOnesBitPKT xs iv j) ≤ D + 3 := by
            rw [PKTFormula.maxDepth_le_iff]; intro u hu
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; exact hBitDp iv j
          simp only [PKTFormula.iff, PKTFormula.imp, pktXor, PKTFormula.depth,
            PKTFormula.depth.maxDepth]; omega
        omega
      · simp only [succBody, numOnesSuccBody, PKTFormula.size]
        have hs := PKTFormula.sumSize_le_length_mul (48 * B ^ eW0 * (B ^ eBit * S))
          ((List.range wVal).map fun b =>
            (numOnesBitPKT xs (iv + 1) b).iff
              (pktXor (numOnesBitPKT xs iv b)
                (.andList ((List.range b).map fun j => numOnesBitPKT xs iv j)))) (fun g hg => by
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
              have hblt : b < wVal := List.mem_range.mp hb
              have h1 := hBitSz (iv + 1) b (by omega)
              have h2 := hBitSz iv b (by omega)
              have hcar := PKTFormula.sumSize_le_length_mul (B ^ eBit * S)
                ((List.range b).map fun j => numOnesBitPKT xs iv j) (fun u hu => by
                  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; exact hBitSz iv j (by omega))
              rw [List.length_map, List.length_range] at hcar
              have hcar2 : b * (B ^ eBit * S) ≤ B ^ eW0 * (B ^ eBit * S) :=
                Nat.mul_le_mul_right _ (by omega)
              have hpos : 1 ≤ B ^ eW0 * (B ^ eBit * S) :=
                Nat.mul_pos hBw (Nat.mul_pos (Nat.pow_pos (by omega)) hS)
              have hle1 : B ^ eBit * S ≤ B ^ eW0 * (B ^ eBit * S) :=
                Nat.le_mul_of_pos_left _ hBw
              rw [Nat.mul_assoc 48]
              simp only [PKTFormula.iff, PKTFormula.imp, pktXor, PKTFormula.size,
                PKTFormula.size.sumSize]; omega)
        rw [List.length_map, List.length_range] at hs
        have hmul := Nat.mul_le_mul_right (48 * B ^ eW0 * (B ^ eBit * S)) hw_le
        have heq : B ^ eW0 * (48 * B ^ eW0 * (B ^ eBit * S)) =
            48 * (B ^ (2 * eW0) * (B ^ eBit * S)) := by
          rw [Nat.mul_assoc 48, Nat.mul_left_comm (B ^ eW0) 48, ← Nat.mul_assoc (B ^ eW0),
            ← Nat.pow_add, show eW0 + eW0 = 2 * eW0 by omega]
        have hpos : 1 ≤ B ^ (2 * eW0) * (B ^ eBit * S) :=
          Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (Nat.pow_pos (by omega)) hS)
        rw [Nat.mul_assoc 64]; omega
    -- Uniform domination helpers into `W = B ^ eP * S`
    have hPowW_ext : ∀ (c a : Nat), c ≤ B ^ 6 → a ≤ 4 * eN + 2 * eW0 + 13 →
        c * (B ^ a * S) ≤ W := fun c a hc ha => by
      have hle : a + 6 ≤ eP := by dsimp only [eP]; omega
      calc c * (B ^ a * S) ≤ B ^ 6 * (B ^ a * S) := Nat.mul_le_mul_right _ hc
        _ = B ^ (a + 6) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 6), ← Nat.pow_add]
        _ ≤ B ^ eP * S := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hle)
    have h64 : 64 ≤ B ^ 6 := Nat.pow_le_pow_left hB 6
    have hEqW_bound : ∀ iv < nVal, (eqBody iv).size ≤ B ^ (2 * eN + eW0 + 8) * S := fun iv hiv => by
      have h1 := (heqBody_bounds iv hiv).2
      calc (eqBody iv).size ≤ 16 * B ^ eW0 * (B ^ eBit * S) := h1
        _ ≤ B ^ 4 * B ^ eW0 * (B ^ eBit * S) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h16)
        _ = B ^ (2 * eN + eW0 + 8) * S := by
            dsimp only [eBit]
            rw [Nat.mul_assoc, ← Nat.mul_assoc (B ^ 4), ← Nat.mul_assoc (B ^ 4 * B ^ eW0),
              ← Nat.pow_add, ← Nat.pow_add]
            congr 2; omega
    have hSuccW_bound : ∀ iv < nVal, (succBody iv).size ≤ B ^ (2 * eN + 2 * eW0 + 10) * S :=
      fun iv hiv => by
      have h1 := (hsuccBody_bounds iv hiv).2
      calc (succBody iv).size ≤ 64 * B ^ (2 * eW0) * (B ^ eBit * S) := h1
        _ ≤ B ^ 6 * B ^ (2 * eW0) * (B ^ eBit * S) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h64)
        _ = B ^ (2 * eN + 2 * eW0 + 10) * S := by
            dsimp only [eBit]
            rw [Nat.mul_assoc, ← Nat.mul_assoc (B ^ 6), ← Nat.mul_assoc (B ^ 6 * B ^ (2 * eW0)),
              ← Nat.pow_add, ← Nat.pow_add]
            congr 2; omega
    have hStepSz : ∀ iv < nVal, (stepF iv).size ≤ B ^ (2 * eN + 2 * eW0 + 13) * S := fun iv hiv => by
      rw [hstep_eq iv hiv]
      have hxsz : (xs.getD iv (.const false)).size ≤ S := by
        by_cases hlt : iv < xs.length
        · exact (hxs_b _ (by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact List.getElem_mem hlt)).2
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; exact hS
      have h1 := hEqW_bound iv hiv
      have h2 := hSuccW_bound iv hiv
      let U := B ^ (2 * eN + 2 * eW0 + 10) * S
      have hU6 : 6 ≤ U := by
        have h10 : 2 ^ 10 ≤ B ^ (2 * eN + 2 * eW0 + 10) :=
          Nat.le_trans (Nat.pow_le_pow_left hB 10) (Nat.pow_le_pow_right (by omega) (by omega))
        have hle : B ^ (2 * eN + 2 * eW0 + 10) ≤ U := Nat.le_mul_of_pos_right _ hS
        omega
      have h1U : (eqBody iv).size ≤ U :=
        Nat.le_trans h1 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega)))
      have hSU : S ≤ U := Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega))
      have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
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
        · exact (hxs_b _ (by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact List.getElem_mem hlt)).1
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact Nat.zero_le D
      have h1 := (heqBody_bounds iv hiv).1
      have h2 := (hsuccBody_bounds iv hiv).1
      simp only [PKTFormula.depth, PKTFormula.depth.maxDepth, PKTFormula.imp]; omega
    have hW_step : ∀ iv < nVal,
        (exPartitionF (xPrefix xs iv)).size +
        4 * (numOnesEqBody xs wVal iv).size + 4 * (numOnesSuccBody xs wVal iv).size +
        16 * PKTFormula.size.sumSize (xPrefix xs (iv + 1)) +
        32 * (B ^ (2 * eN + eW0 + 4) * S) + 64 ≤ W := fun iv hiv => by
      let U := B ^ (2 * eN + 2 * eW0 + 10) * S
      have hU64 : 64 ≤ U := by
        have h1 : 2 ^ 10 ≤ B ^ (2 * eN + 2 * eW0 + 10) :=
          Nat.le_trans (Nat.pow_le_pow_left hB 10) (Nat.pow_le_pow_right (by omega) (by omega))
        have h2 : B ^ (2 * eN + 2 * eW0 + 10) ≤ U := Nat.le_mul_of_pos_right _ hS
        omega
      have hxp1 : PKTFormula.size.sumSize (xPrefix xs (iv + 1)) ≤ B ^ eBit * S := by
        have h := (xPrefix_bounds hS xs hxs_b (iv + 1)).2
        have h1 : iv + 1 ≤ 2 * B ^ eN := by omega
        have h2 : (iv + 1) * S ≤ 2 * (B ^ eN * S) := by
          have := Nat.mul_le_mul_right S h1; rwa [Nat.mul_assoc] at this
        have h3 : 2 * B ^ eN ≤ B ^ eBit := by
          calc 2 * B ^ eN ≤ B ^ 4 * B ^ eN := Nat.mul_le_mul_right _ (by omega)
            _ = B ^ (eN + 4) := by rw [Nat.mul_comm, ← Nat.pow_add]
            _ ≤ B ^ eBit := Nat.pow_le_pow_right (by omega) (by dsimp only [eBit]; omega)
        have h4 := Nat.mul_le_mul_right S h3; rw [Nat.mul_assoc] at h4; omega
      have hpart : (exPartitionF (xPrefix xs iv)).size ≤ B ^ eBit * S := by
        have h := size_exPartitionF_le (xPrefix xs iv)
        rw [xPrefix_length] at h
        have hxp0 := (xPrefix_bounds hS xs hxs_b iv).2
        have h1 : 4 + 2 * PKTFormula.size.sumSize (xPrefix xs iv) ≤ 4 + 2 * nVal * S := by
          have hmul := Nat.mul_le_mul_right S (show iv ≤ nVal by omega)
          rw [Nat.mul_assoc 2]; omega
        have h2 := Nat.mul_le_mul (show iv + 1 ≤ nVal + 1 by omega) h1
        omega
      have hBU : B ^ eBit * S ≤ U :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBit]; omega))
      have hBWU : B ^ (2 * eN + eW0 + 4) * S ≤ U :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))
      have h1U : (numOnesEqBody xs wVal iv).size ≤ U :=
        Nat.le_trans (hEqW_bound iv hiv) (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2U : (numOnesSuccBody xs wVal iv).size ≤ U := hSuccW_bound iv hiv
      have h64U : 64 * U ≤ W := hPowW_ext 64 (2 * eN + 2 * eW0 + 10) h64 (by omega)
      omega
    -- Derive `⇒ stepF iv` for every `iv < nVal`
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
      have hBitLe : B ^ (2 * eN + 4) * S ≤ B ^ (2 * eN + eW0 + 4) * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))
      have heq_dp : (numOnesEqBody xs wVal iv).depth ≤ D + 6 := (heqBody_bounds iv hiv).1
      have hsu_dp : (numOnesSuccBody xs wVal iv).depth ≤ D + 9 := (hsuccBody_bounds iv hiv).1
      have hbr1_s : PKTDerives ([] : CNF N) [] (D + 13) W
          ⟨[.neg (xs.getD iv (.const false))], [numOnesEqBody xs wVal iv]⟩
          (B ^ (4 * eN + 2 * eW0 + 16)) :=
        pkt_numOnes_step_eq hB hS xs hxs_b hn_le hw_le hiv hBitSz hBitDp heq_dp (by omega)
      have hbr2_s : PKTDerives ([] : CNF N) [] (D + 13) W
          ⟨[xs.getD iv (.const false)], [numOnesSuccBody xs wVal iv]⟩
          (B ^ (4 * eN + 2 * eW0 + 16)) :=
        pkt_numOnes_step_succ hB hS xs hxs_b hn_le hw_le hiv hBitSz hBitDp hsu_dp (by omega)
      have himp1 := pkt_impR hbr1_s
        (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.imp, PKTFormula.depth]; omega)
        (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.imp, PKTFormula.size]; omega)
      have himp2 := pkt_impR hbr2_s
        (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.imp, PKTFormula.depth]; omega)
        (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.imp, PKTFormula.size]; omega)
      have hand := pkt_andR2 himp1 himp2
        (by rw [← hstep_eq iv hiv]; have := hStepDp iv hiv; vpkt_depth)
        (by rw [← hstep_eq iv hiv]
            have h1 := hStepSz iv hiv
            have h2 := hPowW_ext 64 (2 * eN + 2 * eW0 + 13) h64 (by omega)
            have hpos : 1 ≤ B ^ (2 * eN + 2 * eW0 + 13) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
            vpkt_size)
      exact hand.steps_le (by
        have hpos : 1 ≤ B ^ (4 * eN + 2 * eW0 + 16) := Nat.pow_pos (by omega)
        have h11 : 11 ≤ B ^ (4 * eN + 2 * eW0 + 16) := by
          have : 2 ^ 4 ≤ B ^ (4 * eN + 2 * eW0 + 16) :=
            Nat.le_trans (Nat.pow_le_pow_left hB 4) (Nat.pow_le_pow_right (by omega) (by omega))
          omega
        have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
        calc _ ≤ 4 * B ^ (4 * eN + 2 * eW0 + 16) := by omega
          _ ≤ B ^ 2 * B ^ (4 * eN + 2 * eW0 + 16) := Nat.mul_le_mul_right _ h4
          _ = sStep := by dsimp only [sStep]; rw [← Nat.pow_add]; congr 1; omega)
    -- Combine Conjunct 1 (`row0EqF`) and Conjunct 2 (`andList ((List.range nVal).map stepF)`)
    have hall_steps : PKTDerivesL ([] : CNF N) [] (D + 13) W
        (((List.range nVal).map stepF).map fun f => ⟨[], [f]⟩) (sStep * nVal) := by
      rw [List.map_map]
      have hm := PKTDerivesL.of_forall_mem (cnf := ([] : CNF N)) (avail := []) (d := D + 13) (w := W)
        (List.range nVal) (fun iv => ⟨[], [stepF iv]⟩) sStep
        (fun iv hiv => hstep_der iv (List.mem_range.mp hiv))
      rwa [List.length_range] at hm
    have hconj2_dp : (PKTFormula.andList ((List.range nVal).map stepF)).depth ≤ D + 12 := by
      simp only [PKTFormula.depth]
      have hm : PKTFormula.depth.maxDepth ((List.range nVal).map stepF) ≤ D + 11 := by
        rw [PKTFormula.maxDepth_le_iff]; intro g hg
        obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hg
        exact hStepDp iv (List.mem_range.mp hiv)
      omega
    have hconj2_sz : (PKTFormula.andList ((List.range nVal).map stepF)).size ≤
        1 + B ^ (3 * eN + 2 * eW0 + 13) * S := by
      simp only [PKTFormula.size]
      have hs := PKTFormula.sumSize_le_length_mul (B ^ (2 * eN + 2 * eW0 + 13) * S)
        ((List.range nVal).map stepF) (fun g hg => by
          obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hg
          exact hStepSz iv (List.mem_range.mp hiv))
      rw [List.length_map, List.length_range] at hs
      have hm := Nat.mul_le_mul_right (B ^ (2 * eN + 2 * eW0 + 13) * S) hn_le
      have heq : B ^ eN * (B ^ (2 * eN + 2 * eW0 + 13) * S) = B ^ (3 * eN + 2 * eW0 + 13) * S := by
        rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      omega
    have hW_conj2 : (PKTFormula.andList ((List.range nVal).map stepF)).size + row0EqF.size + 4 ≤ W := by
      have h1 := hPowW_ext 64 (3 * eN + 2 * eW0 + 13) h64 (by omega)
      have hpos : 1 ≤ B ^ (3 * eN + 2 * eW0 + 13) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have hr : row0EqF.size ≤ 32 * (B ^ (3 * eN + 2 * eW0 + 13) * S) := by
        have hle : wVal ≤ B ^ (3 * eN + 2 * eW0 + 13) * S :=
          Nat.le_trans hw_le (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega))
            (Nat.le_mul_of_pos_right _ hS))
        omega
      omega
    have hconj2 := PKTDerives.andR ((List.range nVal).map stepF) hall_steps
      (by vpkt_depth) (by vpkt_size)
    rw [hnum_eq]
    have hfin := pkt_andR2 hrow0_der hconj2
      (by simp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth] at hconj2_dp ⊢; omega)
      (by vpkt_size)
    exact hfin.steps_le (by
      have h1 : sStep * nVal ≤ B ^ (5 * eN + 2 * eW0 + 18) := by
        have h1a := Nat.mul_le_mul_left sStep hn_le
        have heq : sStep * B ^ eN = B ^ (5 * eN + 2 * eW0 + 18) := by
          dsimp only [sStep]; rw [← Nat.pow_add]; congr 1; omega
        omega
      have hpos : 1 ≤ B ^ (5 * eN + 2 * eW0 + 18) := Nat.pow_pos (by omega)
      have h16w : 16 * wVal ≤ 8 * B ^ (5 * eN + 2 * eW0 + 18) := by
        have hw2a : wVal * 2 ≤ B ^ eW0 * 2 := Nat.mul_le_mul_right 2 hw_le
        have hw2b : B ^ eW0 * 2 ≤ B ^ (eW0 + 1) := by
          rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ hB
        have hw2c : wVal * 2 ≤ B ^ (5 * eN + 2 * eW0 + 18) :=
          Nat.le_trans (Nat.le_trans hw2a hw2b) (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      calc 16 * wVal + 1 + (sStep * nVal + 1) + 1
            ≤ 16 * B ^ (5 * eN + 2 * eW0 + 18) := by omega
        _ ≤ B ^ 4 * B ^ (5 * eN + 2 * eW0 + 18) := Nat.mul_le_mul_right _ h16
        _ = B ^ eK := by dsimp only [eK]; rw [← Nat.pow_add]; congr 1; omega)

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
