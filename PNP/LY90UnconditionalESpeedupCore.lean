/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.LY90FineTimeReducibilityCore

/-!
# Longpré–Young (1990): Unconditional Exponential Speedup in `E` and `≤_{1-tt}` Diagonalization

This module formalizes the unconditional exponential separation of Cook reducibility over Karp
and 1-query truth-table reducibility in `E = DTIME(2^{O(n)})` from
Luc Longpré & Paul Young (1990), *"Cook reducibility is faster than Karp reducibility in NP"*,
*Journal of Computer and System Sciences* **41**(3):389–401
(`doi:10.1016/0022-0000(90)90026-h`; preliminary version in *3rd IEEE Structure in Complexity
Theory*, pp. 293–302, 1988, `doi:10.1109/sct.1988.5288`), over the concrete clocked `WordProg`
and `OracleWordProg` model from `PNP.LY90FineTimeReducibilityCore`.

## Main Results

1. **Exact `WordProg` Step Combinators & `NonAdaptiveOneTTRedIn` (`≤_{1-tt}^t`):**
   Exact fuel-metered evaluation lemmas for every `WordProg` constructor, unary order testing
   `ltUnaryProg`, and non-adaptive 1-query truth-table reducibility `NonAdaptiveOneTTRedIn t`
   together with inclusion `ManyOneRedIn t A B → NonAdaptiveOneTTRedIn (t + 5) A B` and
   deterministic time transfer.
2. **Flagship Theorem 1 (`ly90_cook_faster_than_karp_unconditional_e`):**
   Constructs explicit languages `ly90ELang, ly90EOracle ∈ InE` such that:
   - `ly90ELang ≤_T^{2n + 14} ly90EOracle` (via a 2-query XOR reduction, hence
     `CookRedIn (fun n => 14 * (n + 1) ^ 2) ly90ELang ly90EOracle`), while
   - NO time-`t` 1-query truth-table reduction `NonAdaptiveOneTTRedIn t` — and hence NO time-`t`
     Karp reduction `ManyOneRedIn t` — reduces `ly90ELang` to `ly90EOracle` for any time bound
     `t` eventually `≤ 2^n - 2` (in particular every polynomial `n^k + k` and every
     subexponential `2^{n/c}`).
-/

namespace PNP.LY90

/-! ## Section 1: Halting Combinators, Unary Arithmetic & 1-Truth-Table Reducibility -/

/-- Existential halting relation for pure `WordProg`s: `p` halts on `x` with output `y` in some
finite fuel budget. -/
def HaltsWith (p : WordProg) (x y : Word) : Prop :=
  ∃ F s, evalWordProg F p x = some (y, s)

/-- Exact evaluation witness implies `HaltsWith`. -/
theorem haltsWith_of_eval {F s : Nat} {p : WordProg} {x y : Word}
    (h : evalWordProg F p x = some (y, s)) : HaltsWith p x y :=
  ⟨F, s, h⟩

/-- Determinism of `HaltsWith`. -/
theorem haltsWith_det {p : WordProg} {x y₁ y₂ : Word}
    (h₁ : HaltsWith p x y₁) (h₂ : HaltsWith p x y₂) : y₁ = y₂ := by
  obtain ⟨F₁, s₁, h₁⟩ := h₁
  obtain ⟨F₂, s₂, h₂⟩ := h₂
  exact congrArg Prod.fst (evalWordProg_det h₁ h₂)

/-- `HaltsWith` for `WordProg.id`. -/
theorem haltsWith_id (x : Word) : HaltsWith .id x x :=
  ⟨1, 1, by unfold evalWordProg; rw [embedProg, evalOracleProg]; exact guardSteps_eq_some.mpr ⟨le_refl 1, rfl, rfl⟩⟩

/-- `HaltsWith` for `WordProg.const`. -/
theorem haltsWith_const (w x : Word) : HaltsWith (.const w) x w :=
  ⟨w.length + 1, w.length + 1, by
    unfold evalWordProg; rw [embedProg, evalOracleProg]
    exact guardSteps_eq_some.mpr ⟨le_refl _, rfl, rfl⟩⟩

/-- `HaltsWith` for `WordProg.cons`. -/
theorem haltsWith_cons {p : WordProg} {x y : Word} (b : Bool) (h : HaltsWith p x y) :
    HaltsWith (.cons b p) x (b :: y) := by
  obtain ⟨F, s, hs⟩ := h
  have hsle := evalWordProg_steps_le hs
  refine ⟨F + 1, s + 1, ?_⟩
  unfold evalWordProg at hs ⊢
  rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F + 1) (by omega) _ x hs]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- `HaltsWith` for `WordProg.tail`. -/
theorem haltsWith_tail {p : WordProg} {x y : Word} (h : HaltsWith p x y) :
    HaltsWith (.tail p) x y.tail := by
  obtain ⟨F, s, hs⟩ := h
  have hsle := evalWordProg_steps_le hs
  refine ⟨F + 1, s + 1, ?_⟩
  unfold evalWordProg at hs ⊢
  rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F + 1) (by omega) _ x hs]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- `HaltsWith` for `WordProg.comp`. -/
theorem haltsWith_comp {p₁ p₂ : WordProg} {x y z : Word}
    (h₁ : HaltsWith p₁ x y) (h₂ : HaltsWith p₂ y z) :
    HaltsWith (.comp p₁ p₂) x z := by
  obtain ⟨F₁, s₁, h₁⟩ := h₁
  obtain ⟨F₂, s₂, h₂⟩ := h₂
  have hs₁ := evalWordProg_steps_le h₁
  have hs₂ := evalWordProg_steps_le h₂
  refine ⟨F₁ + F₂, s₁ + s₂, ?_⟩
  unfold evalWordProg at h₁ h₂ ⊢
  rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F₁ + F₂) (by omega) _ x h₁,
    evalOracleProg_mono _ (fuel₂ := F₁ + F₂ - s₁) (by omega) _ y h₂]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- `HaltsWith` for `WordProg.append`. -/
theorem haltsWith_append {p₁ p₂ : WordProg} {x y₁ y₂ : Word}
    (h₁ : HaltsWith p₁ x y₁) (h₂ : HaltsWith p₂ x y₂) :
    HaltsWith (.append p₁ p₂) x (y₁ ++ y₂) := by
  obtain ⟨F₁, s₁, h₁⟩ := h₁
  obtain ⟨F₂, s₂, h₂⟩ := h₂
  have hs₁ := evalWordProg_steps_le h₁
  have hs₂ := evalWordProg_steps_le h₂
  set F := F₁ + F₂ + y₁.length + y₂.length + 1
  refine ⟨F, s₁ + s₂ + y₁.length + y₂.length + 1, ?_⟩
  unfold evalWordProg at h₁ h₂ ⊢
  rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x h₁,
    evalOracleProg_mono _ (fuel₂ := F - s₁) (by omega) _ x h₂]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- `HaltsWith` for `WordProg.eq`. -/
theorem haltsWith_eq {p₁ p₂ : WordProg} {x y₁ y₂ : Word}
    (h₁ : HaltsWith p₁ x y₁) (h₂ : HaltsWith p₂ x y₂) :
    HaltsWith (.eq p₁ p₂) x [decide (y₁ = y₂)] := by
  obtain ⟨F₁, s₁, h₁⟩ := h₁
  obtain ⟨F₂, s₂, h₂⟩ := h₂
  have hs₁ := evalWordProg_steps_le h₁
  have hs₂ := evalWordProg_steps_le h₂
  set F := F₁ + F₂ + min y₁.length y₂.length + 1
  refine ⟨F, s₁ + s₂ + min y₁.length y₂.length + 1, ?_⟩
  unfold evalWordProg at h₁ h₂ ⊢
  rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x h₁,
    evalOracleProg_mono _ (fuel₂ := F - s₁) (by omega) _ x h₂]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- `HaltsWith` for `WordProg.pairL`. -/
theorem haltsWith_pairL {p : WordProg} {x y : Word} (h : HaltsWith p x y) :
    HaltsWith (.pairL p) x (pairLeft y) := by
  obtain ⟨F, s, hs⟩ := h
  have hsle := evalWordProg_steps_le hs
  refine ⟨F + y.length + 1, s + y.length + 1, ?_⟩
  unfold evalWordProg at hs ⊢
  rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F + y.length + 1) (by omega) _ x hs]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- `HaltsWith` for `WordProg.pairR`. -/
theorem haltsWith_pairR {p : WordProg} {x y : Word} (h : HaltsWith p x y) :
    HaltsWith (.pairR p) x (pairRight y) := by
  obtain ⟨F, s, hs⟩ := h
  have hsle := evalWordProg_steps_le hs
  refine ⟨F + y.length + 1, s + y.length + 1, ?_⟩
  unfold evalWordProg at hs ⊢
  rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F + y.length + 1) (by omega) _ x hs]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- `HaltsWith` for `mkPairProg`. -/
theorem haltsWith_mkPair {p₁ p₂ : WordProg} {x y₁ y₂ : Word}
    (h₁ : HaltsWith p₁ x y₁) (h₂ : HaltsWith p₂ x y₂) :
    HaltsWith (mkPairProg p₁ p₂) x (encPair y₁ y₂) := by
  obtain ⟨F₁, s₁, h₁⟩ := h₁
  obtain ⟨F₂, s₂, h₂⟩ := h₂
  obtain ⟨s, _, hs⟩ := evalWordProg_mkPairProg h₁ h₂ (le_refl _)
  exact ⟨_, s, hs⟩

/-- `HaltsWith` for `WordProg.branch` when the condition produces `[]`. -/
theorem haltsWith_branch_nil {c pN pF pT : WordProg} {x y : Word}
    (hc : HaltsWith c x []) (hb : HaltsWith pN x y) :
    HaltsWith (.branch c pN pF pT) x y := by
  obtain ⟨Fc, sc, hc⟩ := hc
  obtain ⟨Fb, sb, hb⟩ := hb
  have hsc := evalWordProg_steps_le hc
  have hsb := evalWordProg_steps_le hb
  set F := Fc + Fb + 1
  refine ⟨F, sc + sb + 1, ?_⟩
  unfold evalWordProg at hc hb ⊢
  rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x hc,
    evalOracleProg_mono _ (fuel₂ := F - sc - 1) (by omega) _ x hb]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- `HaltsWith` for `WordProg.branch` when the condition produces `false :: tail`. -/
theorem haltsWith_branch_false {c pN pF pT : WordProg} {x y tail : Word}
    (hc : HaltsWith c x (false :: tail)) (hb : HaltsWith pF x y) :
    HaltsWith (.branch c pN pF pT) x y := by
  obtain ⟨Fc, sc, hc⟩ := hc
  obtain ⟨Fb, sb, hb⟩ := hb
  have hsc := evalWordProg_steps_le hc
  have hsb := evalWordProg_steps_le hb
  set F := Fc + Fb + 1
  refine ⟨F, sc + sb + 1, ?_⟩
  unfold evalWordProg at hc hb ⊢
  rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x hc,
    evalOracleProg_mono _ (fuel₂ := F - sc - 1) (by omega) _ x hb]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- `HaltsWith` for `WordProg.branch` when the condition produces `true :: tail`. -/
theorem haltsWith_branch_true {c pN pF pT : WordProg} {x y tail : Word}
    (hc : HaltsWith c x (true :: tail)) (hb : HaltsWith pT x y) :
    HaltsWith (.branch c pN pF pT) x y := by
  obtain ⟨Fc, sc, hc⟩ := hc
  obtain ⟨Fb, sb, hb⟩ := hb
  have hsc := evalWordProg_steps_le hc
  have hsb := evalWordProg_steps_le hb
  set F := Fc + Fb + 1
  refine ⟨F, sc + sb + 1, ?_⟩
  unfold evalWordProg at hc hb ⊢
  rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x hc,
    evalOracleProg_mono _ (fuel₂ := F - sc - 1) (by omega) _ x hb]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- `HaltsWith` for `WordProg.iter` on `false :: bs`. -/
theorem haltsWith_iter_false (step : WordProg) (bs : Word) :
    HaltsWith (.iter step) (false :: bs) (false :: bs) :=
  ⟨1, 1, by
    unfold evalWordProg; rw [embedProg, evalOracleProg]
    exact guardSteps_eq_some.mpr ⟨le_refl 1, rfl, rfl⟩⟩

/-- `HaltsWith` for `WordProg.iter` stepping from `true :: bs`. -/
theorem haltsWith_iter_true {step : WordProg} {bs y z : Word}
    (h1 : HaltsWith step (true :: bs) y) (h2 : HaltsWith (.iter step) y z) :
    HaltsWith (.iter step) (true :: bs) z := by
  obtain ⟨F1, s1, h1⟩ := h1
  obtain ⟨F2, s2, h2⟩ := h2
  have hs1 := evalWordProg_steps_le h1
  have hs2 := evalWordProg_steps_le h2
  set F := F1 + F2 + 1
  have hF0 : F ≠ 0 := by omega
  refine ⟨F, 1 + s1 + s2, ?_⟩
  unfold evalWordProg at h1 h2 ⊢
  rw [embedProg, evalOracleProg]
  simp only [hF0, ↓reduceDIte, evalOracleProg_mono _ (fuel₂ := F - 1) (by omega) _ (true :: bs) h1]
  rw [embedProg] at h2
  simp only [evalOracleProg_mono _ (fuel₂ := F - 1 - s1) (by omega) _ y h2]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Exact evaluation of `WordProg.id`. -/
theorem evalWordProg_id {F : Nat} (x : Word) (hF : 1 ≤ F) :
    evalWordProg F .id x = some (x, 1) := by
  unfold evalWordProg; rw [embedProg, evalOracleProg]
  exact guardSteps_eq_some.mpr ⟨hF, rfl, rfl⟩

/-- Exact evaluation of `WordProg.const`. -/
theorem evalWordProg_const {F : Nat} (w x : Word) (hF : w.length + 1 ≤ F) :
    evalWordProg F (.const w) x = some (w, w.length + 1) := by
  unfold evalWordProg; rw [embedProg, evalOracleProg]
  exact guardSteps_eq_some.mpr ⟨hF, rfl, rfl⟩

/-- Exact evaluation of `WordProg.cons`. -/
theorem evalWordProg_cons {p : WordProg} {x y : Word} {f s F : Nat} (b : Bool)
    (h : evalWordProg f p x = some (y, s)) (hF : max f (s + 1) ≤ F) :
    evalWordProg F (.cons b p) x = some (b :: y, s + 1) := by
  unfold evalWordProg at h ⊢; rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x h]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Exact evaluation of `WordProg.tail`. -/
theorem evalWordProg_tail {p : WordProg} {x y : Word} {f s F : Nat}
    (h : evalWordProg f p x = some (y, s)) (hF : max f (s + 1) ≤ F) :
    evalWordProg F (.tail p) x = some (y.tail, s + 1) := by
  unfold evalWordProg at h ⊢; rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x h]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Exact evaluation of `WordProg.pairL`. -/
theorem evalWordProg_pairL {p : WordProg} {x y : Word} {f s F : Nat}
    (h : evalWordProg f p x = some (y, s)) (hF : max f (s + y.length + 1) ≤ F) :
    evalWordProg F (.pairL p) x = some (pairLeft y, s + y.length + 1) := by
  unfold evalWordProg at h ⊢; rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x h]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Exact evaluation of `WordProg.pairR`. -/
theorem evalWordProg_pairR {p : WordProg} {x y : Word} {f s F : Nat}
    (h : evalWordProg f p x = some (y, s)) (hF : max f (s + y.length + 1) ≤ F) :
    evalWordProg F (.pairR p) x = some (pairRight y, s + y.length + 1) := by
  unfold evalWordProg at h ⊢; rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x h]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Exact evaluation of `WordProg.comp`. -/
theorem evalWordProg_comp {p₁ p₂ : WordProg} {x y z : Word} {f₁ f₂ s₁ s₂ F : Nat}
    (h₁ : evalWordProg f₁ p₁ x = some (y, s₁))
    (h₂ : evalWordProg f₂ p₂ y = some (z, s₂))
    (hF : max f₁ (s₁ + f₂) ≤ F) :
    evalWordProg F (.comp p₁ p₂) x = some (z, s₁ + s₂) := by
  have hs₂ := evalWordProg_steps_le h₂
  unfold evalWordProg at h₁ h₂ ⊢; rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x h₁,
    evalOracleProg_mono _ (fuel₂ := F - s₁) (by omega) _ y h₂]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Exact evaluation of `WordProg.append`. -/
theorem evalWordProg_append {p₁ p₂ : WordProg} {x y₁ y₂ : Word} {f₁ f₂ s₁ s₂ F : Nat}
    (h₁ : evalWordProg f₁ p₁ x = some (y₁, s₁))
    (h₂ : evalWordProg f₂ p₂ x = some (y₂, s₂))
    (hF : max f₁ (max (s₁ + f₂) (s₁ + s₂ + y₁.length + y₂.length + 1)) ≤ F) :
    evalWordProg F (.append p₁ p₂) x = some (y₁ ++ y₂, s₁ + s₂ + y₁.length + y₂.length + 1) := by
  unfold evalWordProg at h₁ h₂ ⊢; rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x h₁,
    evalOracleProg_mono _ (fuel₂ := F - s₁) (by omega) _ x h₂]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Exact evaluation of `WordProg.eq`. -/
theorem evalWordProg_eq {p₁ p₂ : WordProg} {x y₁ y₂ : Word} {f₁ f₂ s₁ s₂ F : Nat}
    (h₁ : evalWordProg f₁ p₁ x = some (y₁, s₁))
    (h₂ : evalWordProg f₂ p₂ x = some (y₂, s₂))
    (hF : max f₁ (max (s₁ + f₂) (s₁ + s₂ + min y₁.length y₂.length + 1)) ≤ F) :
    evalWordProg F (.eq p₁ p₂) x =
      some ([decide (y₁ = y₂)], s₁ + s₂ + min y₁.length y₂.length + 1) := by
  unfold evalWordProg at h₁ h₂ ⊢; rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x h₁,
    evalOracleProg_mono _ (fuel₂ := F - s₁) (by omega) _ x h₂]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Exact evaluation of `WordProg.branch` when the condition yields `[]`. -/
theorem evalWordProg_branch_nil {c pN pF pT : WordProg} {x y : Word} {fc fb sc sb F : Nat}
    (hc : evalWordProg fc c x = some ([], sc))
    (hb : evalWordProg fb pN x = some (y, sb))
    (hF : max fc (sc + fb + 1) ≤ F) :
    evalWordProg F (.branch c pN pF pT) x = some (y, sc + sb + 1) := by
  have hsb := evalWordProg_steps_le hb
  unfold evalWordProg at hc hb ⊢; rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x hc,
    evalOracleProg_mono _ (fuel₂ := F - sc - 1) (by omega) _ x hb]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Exact evaluation of `WordProg.branch` when the condition yields `false :: tail`. -/
theorem evalWordProg_branch_false {c pN pF pT : WordProg} {x y tail : Word} {fc fb sc sb F : Nat}
    (hc : evalWordProg fc c x = some (false :: tail, sc))
    (hb : evalWordProg fb pF x = some (y, sb))
    (hF : max fc (sc + fb + 1) ≤ F) :
    evalWordProg F (.branch c pN pF pT) x = some (y, sc + sb + 1) := by
  have hsb := evalWordProg_steps_le hb
  unfold evalWordProg at hc hb ⊢; rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x hc,
    evalOracleProg_mono _ (fuel₂ := F - sc - 1) (by omega) _ x hb]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Exact evaluation of `WordProg.branch` when the condition yields `true :: tail`. -/
theorem evalWordProg_branch_true {c pN pF pT : WordProg} {x y tail : Word} {fc fb sc sb F : Nat}
    (hc : evalWordProg fc c x = some (true :: tail, sc))
    (hb : evalWordProg fb pT x = some (y, sb))
    (hF : max fc (sc + fb + 1) ≤ F) :
    evalWordProg F (.branch c pN pF pT) x = some (y, sc + sb + 1) := by
  have hsb := evalWordProg_steps_le hb
  unfold evalWordProg at hc hb ⊢; rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x hc,
    evalOracleProg_mono _ (fuel₂ := F - sc - 1) (by omega) _ x hb]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Exact evaluation of `WordProg.iter` on `false :: bs`. -/
theorem evalWordProg_iter_false (step : WordProg) (bs : Word) {F : Nat} (hF : 1 ≤ F) :
    evalWordProg F (.iter step) (false :: bs) = some (false :: bs, 1) := by
  unfold evalWordProg; rw [embedProg, evalOracleProg]
  exact guardSteps_eq_some.mpr ⟨hF, rfl, rfl⟩

/-- Exact evaluation of `WordProg.iter` on `true :: bs`. -/
theorem evalWordProg_iter_true {step : WordProg} {bs y z : Word} {f₁ f₂ s₁ s₂ F : Nat}
    (h₁ : evalWordProg f₁ step (true :: bs) = some (y, s₁))
    (h₂ : evalWordProg f₂ (.iter step) y = some (z, s₂))
    (hF : max (1 + f₁) (1 + s₁ + f₂) ≤ F) :
    evalWordProg F (.iter step) (true :: bs) = some (z, 1 + s₁ + s₂) := by
  have hs₂ := evalWordProg_steps_le h₂
  have hF0 : F ≠ 0 := by omega
  unfold evalWordProg at h₁ h₂ ⊢; rw [embedProg, evalOracleProg]
  simp only [hF0, ↓reduceDIte, evalOracleProg_mono _ (fuel₂ := F - 1) (by omega) _ (true :: bs) h₁]
  rw [embedProg] at h₂
  simp only [evalOracleProg_mono _ (fuel₂ := F - 1 - s₁) (by omega) _ y h₂]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Exact evaluation of `WordProg.sim` when the inner simulation halts within the unary budget. -/
theorem evalWordProg_sim_some {pC pI pB : WordProg} {x yC yI yB yS : Word}
    {fC fI fB sC sI sB sS F : Nat}
    (hC : evalWordProg fC pC x = some (yC, sC))
    (hI : evalWordProg fI pI x = some (yI, sI))
    (hB : evalWordProg fB pB x = some (yB, sB))
    (hS : evalWordProg yB.length (decodeProg yC.length) yI = some (yS, sS))
    (hF : max fC (max (sC + fI) (max (sC + sI + fB)
      (max (sC + sI + sB + yB.length + 1) (sC + sI + sB + 2 * sS + yS.length + 5)))) ≤ F) :
    evalWordProg F (.sim pC pI pB) x =
      some (true :: encPair (unary sS) yS, sC + sI + sB + 2 * sS + yS.length + 5) := by
  have hbud : yB.length < F - sC - sI - sB := by omega
  unfold evalWordProg at hC hI hB hS ⊢; rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x hC,
    evalOracleProg_mono _ (fuel₂ := F - sC) (by omega) _ x hI,
    evalOracleProg_mono _ (fuel₂ := F - sC - sI) (by omega) _ x hB,
    hbud, ↓reduceDIte, hS]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Exact evaluation of `WordProg.sim` when the inner simulation times out at the unary budget. -/
theorem evalWordProg_sim_none {pC pI pB : WordProg} {x yC yI yB : Word}
    {fC fI fB sC sI sB F : Nat}
    (hC : evalWordProg fC pC x = some (yC, sC))
    (hI : evalWordProg fI pI x = some (yI, sI))
    (hB : evalWordProg fB pB x = some (yB, sB))
    (hS : evalWordProg yB.length (decodeProg yC.length) yI = none)
    (hF : max fC (max (sC + fI) (max (sC + sI + fB) (sC + sI + sB + yB.length + 2))) ≤ F) :
    evalWordProg F (.sim pC pI pB) x = some ([false], sC + sI + sB + yB.length + 2) := by
  have hbud : yB.length < F - sC - sI - sB := by omega
  unfold evalWordProg at hC hI hB hS ⊢; rw [embedProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := F) (by omega) _ x hC,
    evalOracleProg_mono _ (fuel₂ := F - sC) (by omega) _ x hI,
    evalOracleProg_mono _ (fuel₂ := F - sC - sI) (by omega) _ x hB,
    hbud, ↓reduceDIte, hS]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- `WordProg` loop body deciding strict inequality `a < b` on unary pairs
`true :: encPair (natToUnary a) (natToUnary b)`. -/
def ltUnaryStepProg : WordProg :=
  .comp (.tail .id)
    (.branch (.pairL .id)
      (.branch (.pairR .id) (.const [false, false]) (.const [false, true]) (.const [false, true]))
      (.const [false, false])
      (.branch (.pairR .id)
        (.const [false, false])
        (.const [false, false])
        (.cons true (mkPairProg (.tail (.pairL .id)) (.tail (.pairR .id))))))

/-- Linear-time `WordProg` taking `encPair (natToUnary a) (natToUnary b)` and returning
`[decide (a < b)]` in `O((a + b)^2)` steps. -/
def ltUnaryProg : WordProg :=
  .comp (.cons true .id) (.comp (.iter ltUnaryStepProg) (.tail .id))

private theorem evalWordProg_ltUnaryStep (a b : Nat) {F : Nat}
    (hF : 16 * a + 10 * b + 35 ≤ F) :
    ∃ s, s ≤ 16 * a + 10 * b + 35 ∧
      evalWordProg F ltUnaryStepProg (true :: encPair (natToUnary a) (natToUnary b)) =
        some (match a, b with
          | 0, 0 => [false, false]
          | 0, _ + 1 => [false, true]
          | _ + 1, 0 => [false, false]
          | a' + 1, b' + 1 => true :: encPair (natToUnary a') (natToUnary b'), s) := by
  set u := natToUnary a
  set v := natToUnary b
  set p := encPair u v
  have hp_len : p.length = 2 * a + 1 + b := by simp [p, u, v]
  have ht0 : evalWordProg F (.tail .id) (true :: p) = some (p, 2) := by
    unfold evalWordProg
    rw [embedProg, embedProg, evalOracleProg, evalOracleProg]
    have h1 : guardSteps F 1 (true :: p) = some (true :: p, 1) :=
      guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    simp only [h1]
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  have hpl : ∀ M, p.length + 2 ≤ M → evalWordProg M (.pairL .id) p = some (u, p.length + 2) := by
    intro M hM; unfold evalWordProg
    rw [embedProg, embedProg, evalOracleProg, evalOracleProg]
    have h1 : guardSteps M 1 p = some (p, 1) := guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    simp only [h1]
    exact guardSteps_eq_some.mpr ⟨by omega, by simp [p], by omega⟩
  have hpr : ∀ M, p.length + 2 ≤ M → evalWordProg M (.pairR .id) p = some (v, p.length + 2) := by
    intro M hM; unfold evalWordProg
    rw [embedProg, embedProg, evalOracleProg, evalOracleProg]
    have h1 : guardSteps M 1 p = some (p, 1) := guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    simp only [h1]
    exact guardSteps_eq_some.mpr ⟨by omega, by simp [p], by omega⟩
  cases a with
  | zero =>
      have hu : u = [] := rfl
      cases b with
      | zero =>
          have hv : v = [] := rfl
          refine ⟨2 + ((p.length + 2) + ((p.length + 2) + 3 + 1) + 1), by omega, ?_⟩
          unfold evalWordProg at ht0 ⊢
          rw [ltUnaryStepProg, embedProg, evalOracleProg]; simp only [ht0]
          have hl1 := hpl (F - 2) (by omega); unfold evalWordProg at hl1
          rw [embedProg, evalOracleProg]; simp only [hl1, hu]
          have hr1 := hpr (F - 2 - (p.length + 2) - 1) (by omega); unfold evalWordProg at hr1
          rw [embedProg, evalOracleProg]; simp only [hr1, hv]
          rw [embedProg, evalOracleProg]
          have hc : guardSteps (F - 2 - (p.length + 2) - 1 - (p.length + 2) - 1)
              (([false, false] : Word).length + 1) [false, false] = some ([false, false], 3) :=
            guardSteps_eq_some.mpr ⟨by simp; omega, rfl, rfl⟩
          simp only [hc]
          have hb1 : guardSteps (F - 2 - (p.length + 2) - 1) ((p.length + 2) + 3 + 1)
              [false, false] = some ([false, false], (p.length + 2) + 3 + 1) :=
            guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          simp only [hb1]
          have hb2 : guardSteps (F - 2) ((p.length + 2) + ((p.length + 2) + 3 + 1) + 1)
              [false, false] = some ([false, false], (p.length + 2) + ((p.length + 2) + 3 + 1) + 1) :=
            guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          simp only [hb2]
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      | succ b' =>
          have hv : v = true :: natToUnary b' := by simp [v, natToUnary, List.replicate_succ]
          refine ⟨2 + ((p.length + 2) + ((p.length + 2) + 3 + 1) + 1), by omega, ?_⟩
          unfold evalWordProg at ht0 ⊢
          rw [ltUnaryStepProg, embedProg, evalOracleProg]; simp only [ht0]
          have hl1 := hpl (F - 2) (by omega); unfold evalWordProg at hl1
          rw [embedProg, evalOracleProg]; simp only [hl1, hu]
          have hr1 := hpr (F - 2 - (p.length + 2) - 1) (by omega); unfold evalWordProg at hr1
          rw [embedProg, evalOracleProg]; simp only [hr1, hv]
          rw [embedProg, evalOracleProg]
          have hc : guardSteps (F - 2 - (p.length + 2) - 1 - (p.length + 2) - 1)
              (([false, true] : Word).length + 1) [false, true] = some ([false, true], 3) :=
            guardSteps_eq_some.mpr ⟨by simp; omega, rfl, rfl⟩
          simp only [hc]
          have hb1 : guardSteps (F - 2 - (p.length + 2) - 1) ((p.length + 2) + 3 + 1)
              [false, true] = some ([false, true], (p.length + 2) + 3 + 1) :=
            guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          simp only [hb1]
          have hb2 : guardSteps (F - 2) ((p.length + 2) + ((p.length + 2) + 3 + 1) + 1)
              [false, true] = some ([false, true], (p.length + 2) + ((p.length + 2) + 3 + 1) + 1) :=
            guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          simp only [hb2]
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | succ a' =>
      have hu : u = true :: natToUnary a' := by simp [u, natToUnary, List.replicate_succ]
      cases b with
      | zero =>
          have hv : v = [] := rfl
          refine ⟨2 + ((p.length + 2) + ((p.length + 2) + 3 + 1) + 1), by omega, ?_⟩
          unfold evalWordProg at ht0 ⊢
          rw [ltUnaryStepProg, embedProg, evalOracleProg]; simp only [ht0]
          have hl1 := hpl (F - 2) (by omega); unfold evalWordProg at hl1
          rw [embedProg, evalOracleProg]; simp only [hl1, hu]
          have hr1 := hpr (F - 2 - (p.length + 2) - 1) (by omega); unfold evalWordProg at hr1
          rw [embedProg, evalOracleProg]; simp only [hr1, hv]
          rw [embedProg, evalOracleProg]
          have hc : guardSteps (F - 2 - (p.length + 2) - 1 - (p.length + 2) - 1)
              (([false, false] : Word).length + 1) [false, false] = some ([false, false], 3) :=
            guardSteps_eq_some.mpr ⟨by simp; omega, rfl, rfl⟩
          simp only [hc]
          have hb1 : guardSteps (F - 2 - (p.length + 2) - 1) ((p.length + 2) + 3 + 1)
              [false, false] = some ([false, false], (p.length + 2) + 3 + 1) :=
            guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          simp only [hb1]
          have hb2 : guardSteps (F - 2) ((p.length + 2) + ((p.length + 2) + 3 + 1) + 1)
              [false, false] = some ([false, false], (p.length + 2) + ((p.length + 2) + 3 + 1) + 1) :=
            guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          simp only [hb2]
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      | succ b' =>
          have hv : v = true :: natToUnary b' := by simp [v, natToUnary, List.replicate_succ]
          set F3 := F - 2 - (p.length + 2) - 1 - (p.length + 2) - 1
          have htlL : evalWordProg (p.length + 3) (.tail (.pairL .id)) p =
              some (natToUnary a', p.length + 3) := by
            have h1 := hpl (p.length + 3) (by omega)
            unfold evalWordProg at h1 ⊢
            rw [embedProg, evalOracleProg]; simp only [h1, hu]
            exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
          have htlR : evalWordProg (p.length + 3) (.tail (.pairR .id)) p =
              some (natToUnary b', p.length + 3) := by
            have h1 := hpr (p.length + 3) (by omega)
            unfold evalWordProg at h1 ⊢
            rw [embedProg, evalOracleProg]; simp only [h1, hv]
            exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
          have hmk_b : 2 * (p.length + 3) + (p.length + 3) +
              5 * (natToUnary a').length + (natToUnary b').length + 5 ≤ F3 := by
            simp only [natToUnary_length]; omega
          obtain ⟨smk, hsmk, hmk⟩ := evalWordProg_mkPairProg htlL htlR hmk_b
          simp only [natToUnary_length] at hsmk
          refine ⟨2 + ((p.length + 2) + ((p.length + 2) + (smk + 1) + 1) + 1), by omega, ?_⟩
          unfold evalWordProg at ht0 hmk ⊢
          dsimp only [F3] at hmk
          rw [ltUnaryStepProg, embedProg, evalOracleProg]; simp only [ht0]
          have hl1 := hpl (F - 2) (by omega); unfold evalWordProg at hl1
          rw [embedProg, evalOracleProg]; simp only [hl1, hu]
          have hr1 := hpr (F - 2 - (p.length + 2) - 1) (by omega); unfold evalWordProg at hr1
          rw [embedProg, evalOracleProg]; simp only [hr1, hv]
          rw [embedProg, evalOracleProg]; simp only [hmk]
          have hc : guardSteps (F - 2 - (p.length + 2) - 1 - (p.length + 2) - 1) (smk + 1)
              (true :: encPair (natToUnary a') (natToUnary b')) =
              some (true :: encPair (natToUnary a') (natToUnary b'), smk + 1) :=
            guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          simp only [hc]
          have hb1 : guardSteps (F - 2 - (p.length + 2) - 1) ((p.length + 2) + (smk + 1) + 1)
              (true :: encPair (natToUnary a') (natToUnary b')) =
              some (true :: encPair (natToUnary a') (natToUnary b'), (p.length + 2) + (smk + 1) + 1) :=
            guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          simp only [hb1]
          have hb2 : guardSteps (F - 2) ((p.length + 2) + ((p.length + 2) + (smk + 1) + 1) + 1)
              (true :: encPair (natToUnary a') (natToUnary b')) =
              some (true :: encPair (natToUnary a') (natToUnary b'),
                (p.length + 2) + ((p.length + 2) + (smk + 1) + 1) + 1) :=
            guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          simp only [hb2]
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Exact evaluation of `ltUnaryProg` on `encPair (natToUnary a) (natToUnary b)` in
`≤ 40 * (a + 1) * (a + b + 2)` steps. -/
theorem evalWordProg_ltUnaryProg (a b : Nat) {F : Nat}
    (hF : 40 * (a + 1) * (a + b + 2) ≤ F) :
    ∃ s, s ≤ 40 * (a + 1) * (a + b + 2) ∧
      evalWordProg F ltUnaryProg (encPair (natToUnary a) (natToUnary b)) =
        some ([decide (a < b)], s) := by
  have hloop : ∀ (a b M : Nat), 36 * (a + 1) * (a + b + 1) + 4 ≤ M →
      ∃ s, s ≤ 36 * (a + 1) * (a + b + 1) + 4 ∧
        evalWordProg M (.iter ltUnaryStepProg) (true :: encPair (natToUnary a) (natToUnary b)) =
          some ([false, decide (a < b)], s) := by
    intro a
    induction a with
    | zero =>
        intro b M hM
        have hM0 : M ≠ 0 := by nlinarith
        have hstep_b : 16 * 0 + 10 * b + 35 ≤ M - 1 := by
          have : 16 * 0 + 10 * b + 35 + 1 ≤ M := by nlinarith
          omega
        obtain ⟨s1, hs1, h1⟩ := evalWordProg_ltUnaryStep 0 b (F := M - 1) hstep_b
        cases b with
        | zero =>
            have h1_le : 1 + s1 + 1 ≤ M := by nlinarith
            have h2 : evalWordProg (M - 1 - s1) (.iter ltUnaryStepProg) [false, false] =
                some ([false, false], 1) :=
              evalWordProg_iter_false _ _ (by omega)
            refine ⟨1 + s1 + 1, by nlinarith, ?_⟩
            unfold evalWordProg at h1 h2 ⊢
            rw [embedProg, evalOracleProg]; simp only [hM0, ↓reduceDIte, h1]
            rw [embedProg] at h2; simp only [h2]
            exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
        | succ b' =>
            have h1_le : 1 + s1 + 1 ≤ M := by nlinarith
            have h2 : evalWordProg (M - 1 - s1) (.iter ltUnaryStepProg) [false, true] =
                some ([false, true], 1) :=
              evalWordProg_iter_false _ _ (by omega)
            refine ⟨1 + s1 + 1, by nlinarith, ?_⟩
            unfold evalWordProg at h1 h2 ⊢
            rw [embedProg, evalOracleProg]; simp only [hM0, ↓reduceDIte, h1]
            rw [embedProg] at h2; simp only [h2]
            exact guardSteps_eq_some.mpr ⟨by omega, by simp, rfl⟩
    | succ a' ih =>
        intro b M hM
        have hM0 : M ≠ 0 := by nlinarith
        have hstep_b : 16 * (a' + 1) + 10 * b + 35 ≤ M - 1 := by
          have : 16 * (a' + 1) + 10 * b + 35 + 1 ≤ M := by nlinarith
          omega
        obtain ⟨s1, hs1, h1⟩ := evalWordProg_ltUnaryStep (a' + 1) b (F := M - 1) hstep_b
        cases b with
        | zero =>
            have h1_le : 1 + s1 + 1 ≤ M := by nlinarith
            have h2 : evalWordProg (M - 1 - s1) (.iter ltUnaryStepProg) [false, false] =
                some ([false, false], 1) :=
              evalWordProg_iter_false _ _ (by omega)
            refine ⟨1 + s1 + 1, by nlinarith, ?_⟩
            unfold evalWordProg at h1 h2 ⊢
            rw [embedProg, evalOracleProg]; simp only [hM0, ↓reduceDIte, h1]
            rw [embedProg] at h2; simp only [h2]
            exact guardSteps_eq_some.mpr ⟨by omega, by simp, rfl⟩
        | succ b' =>
            have hrem_b : 36 * (a' + 1) * (a' + b' + 1) + 4 ≤ M - 1 - s1 := by
              have : 36 * (a' + 1) * (a' + b' + 1) + 4 + 1 + s1 ≤ M := by nlinarith
              omega
            obtain ⟨s2, hs2, h2⟩ := ih b' (M - 1 - s1) hrem_b
            refine ⟨1 + s1 + s2, by nlinarith, ?_⟩
            unfold evalWordProg at h1 h2 ⊢
            rw [embedProg, evalOracleProg]; simp only [hM0, ↓reduceDIte, h1]
            rw [embedProg] at h2; simp only [h2]
            exact guardSteps_eq_some.mpr ⟨by nlinarith, by simp, rfl⟩
  have hc : evalWordProg 2 (.cons true .id) (encPair (natToUnary a) (natToUnary b)) =
      some (true :: encPair (natToUnary a) (natToUnary b), 2) :=
    evalWordProg_cons true (evalWordProg_id (F := 1) _ (le_refl 1)) (by decide)
  have hloop_b : 36 * (a + 1) * (a + b + 1) + 4 ≤ F - 2 := by
    have : 36 * (a + 1) * (a + b + 1) + 4 + 2 ≤ F := by nlinarith
    omega
  obtain ⟨sl, hsl, hl⟩ := hloop a b (F - 2) hloop_b
  have htot : 2 + (sl + 2) ≤ F := by nlinarith
  have htl : evalWordProg 2 (.tail .id) [false, decide (a < b)] =
      some ([decide (a < b)], 2) :=
    evalWordProg_tail (evalWordProg_id (F := 1) _ (le_refl 1)) (by decide)
  refine ⟨2 + (sl + 2), by nlinarith, ?_⟩
  exact evalWordProg_comp hc (evalWordProg_comp (F := F - 2) hl htl (by omega)) (by omega)

/-- Non-adaptive 1-query truth-table reducibility `A ≤_{1-tt}^{t} B`: a concrete `WordProg`
maps `x` in `≤ t x.length` steps to `b₀ :: b₁ :: q`, specifying a single query `q` and Boolean
readout `if B q then b₁ else b₀`. Every time-`t` Karp reduction is the special case
`(b₀ = false, b₁ = true)` in `t n + 2` steps. -/
def NonAdaptiveOneTTRedIn (t : Nat → Nat) (A B : Word → Bool) : Prop :=
  ∃ p : WordProg, ∀ x : Word,
    ∃ (b₀ b₁ : Bool) (q : Word) (s : Nat),
      evalWordProg (t x.length) p x = some (b₀ :: b₁ :: q, s) ∧
      A x = (if B q then b₁ else b₀)

/-- Every time-`t` Karp reduction embeds into a time-`t n + 2` non-adaptive 1-query truth-table
reduction with table `(false, true)`. -/
theorem manyOneRedIn_implies_nonAdaptiveOneTT {t : Nat → Nat} {A B : Word → Bool}
    (h : ManyOneRedIn t A B) :
    NonAdaptiveOneTTRedIn (fun n => t n + 2) A B := by
  obtain ⟨p, hp⟩ := h
  refine ⟨.cons false (.cons true p), fun x => ?_⟩
  obtain ⟨y, s, hs, hAB⟩ := hp x
  have hsle := evalWordProg_steps_le hs
  refine ⟨false, true, y, s + 1 + 1, ?_, by rw [hAB]; cases B y <;> rfl⟩
  unfold evalWordProg at hs ⊢
  rw [embedProg, embedProg, evalOracleProg, evalOracleProg]
  simp only [evalOracleProg_mono _ (fuel₂ := t x.length + 2) (by omega) _ x hs]
  have h1 : guardSteps (t x.length + 2) (s + 1) (true :: y) = some (true :: y, s + 1) :=
    guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  simp only [h1]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Deterministic time transfer for non-adaptive 1-query truth-table reductions: if
`A ≤_{1-tt}^{t₁} B` and `B ∈ InDTIME t₂` with monotone `t₂`, then `A` is decided in
`O(t₁ n + t₂ (n + t₁ n))` steps. -/
theorem nonAdaptiveOneTTRedIn_transfer_dtime {t₁ t₂ : Nat → Nat} {A B : Word → Bool}
    (ht₂ : Monotone t₂) (hred : NonAdaptiveOneTTRedIn t₁ A B) (hB : InDTIME t₂ B) :
    InDTIME (fun n => 2 * t₁ n + t₂ (n + t₁ n) + 12) A := by
  obtain ⟨p, hp⟩ := hred
  obtain ⟨pB, hpB⟩ := hB
  let evalTT : WordProg :=
    .branch (.comp (.tail (.tail .id)) pB)
      (.branch .id (.const [false]) (.const [false]) (.const [true]))
      (.branch .id (.const [false]) (.const [false]) (.const [true]))
      (.branch (.tail .id) (.const [false]) (.const [false]) (.const [true]))
  refine ⟨.comp p evalTT, fun x => ?_⟩
  obtain ⟨b₀, b₁, q, s₁, hs₁, hAB⟩ := hp x
  have hs₁_le := evalWordProg_steps_le hs₁
  have hq_len : q.length ≤ x.length + s₁ := by
    have hlen := evalWordProg_output_len_le hs₁
    simp only [List.length_cons] at hlen; omega
  obtain ⟨yB, sB, hsB, hB_eq⟩ := hpB q
  have hsB_le := evalWordProg_steps_le hsB
  have ht₂_le : t₂ q.length ≤ t₂ (x.length + t₁ x.length) := ht₂ (by omega)
  set F := 2 * t₁ x.length + t₂ (x.length + t₁ x.length) + 12
  have h1 : evalWordProg F p x = some (b₀ :: b₁ :: q, s₁) :=
    evalWordProg_mono (by omega) p x hs₁
  set F2 := F - s₁
  have htl2 : evalWordProg 3 (.tail (.tail .id)) (b₀ :: b₁ :: q) = some (q, 3) :=
    evalWordProg_tail (evalWordProg_tail (F := 2) (evalWordProg_id (F := 1) _ (le_refl 1)) (by decide))
      (by decide)
  have hrunB : evalWordProg F2 (.comp (.tail (.tail .id)) pB) (b₀ :: b₁ :: q) =
      some (yB, 3 + sB) :=
    evalWordProg_comp htl2 hsB (by omega)
  have hbr0 : ∀ M, 4 ≤ M →
      evalWordProg M (.branch .id (.const [false]) (.const [false]) (.const [true]))
        (b₀ :: b₁ :: q) = some ([b₀], 4) := by
    intro M hM
    cases b₀ with
    | false =>
        exact evalWordProg_branch_false (evalWordProg_id (F := 1) _ (le_refl 1))
          (evalWordProg_const (F := 2) [false] _ (by decide)) (by omega)
    | true =>
        exact evalWordProg_branch_true (evalWordProg_id (F := 1) _ (le_refl 1))
          (evalWordProg_const (F := 2) [true] _ (by decide)) (by omega)
  have hbr1 : ∀ M, 5 ≤ M →
      evalWordProg M (.branch (.tail .id) (.const [false]) (.const [false]) (.const [true]))
        (b₀ :: b₁ :: q) = some ([b₁], 5) := by
    intro M hM
    have htl1 : evalWordProg 2 (.tail .id) (b₀ :: b₁ :: q) = some (b₁ :: q, 2) :=
      evalWordProg_tail (evalWordProg_id (F := 1) _ (le_refl 1)) (by decide)
    cases b₁ with
    | false =>
        exact evalWordProg_branch_false htl1
          (evalWordProg_const (F := 2) [false] _ (by decide)) (by omega)
    | true =>
        exact evalWordProg_branch_true htl1
          (evalWordProg_const (F := 2) [true] _ (by decide)) (by omega)
  cases hyB : yB with
  | nil =>
      rw [hyB] at hB_eq hrunB
      have hBq : B q = false := hB_eq.symm
      have hrunB' : evalWordProg (3 + t₂ q.length) (.comp (.tail (.tail .id)) pB) (b₀ :: b₁ :: q) =
          some ([], 3 + sB) := by
        rw [hyB] at hsB; exact evalWordProg_comp htl2 hsB (by omega)
      have hevTT : evalWordProg F2 evalTT (b₀ :: b₁ :: q) = some ([b₀], (3 + sB) + 4 + 1) :=
        evalWordProg_branch_nil hrunB' (hbr0 4 (le_refl 4)) (by omega)
      refine ⟨[b₀], s₁ + ((3 + sB) + 4 + 1), ?_, by rw [hAB, hBq]; cases b₀ <;> rfl⟩
      exact evalWordProg_comp (F := F) h1 hevTT (by omega)
  | cons b bs =>
      rw [hyB] at hB_eq hrunB
      cases b with
      | false =>
          have hBq : B q = false := hB_eq.symm
          have hrunB' : evalWordProg (3 + t₂ q.length) (.comp (.tail (.tail .id)) pB) (b₀ :: b₁ :: q) =
              some (false :: bs, 3 + sB) := by
            rw [hyB] at hsB; exact evalWordProg_comp htl2 hsB (by omega)
          have hevTT : evalWordProg F2 evalTT (b₀ :: b₁ :: q) = some ([b₀], (3 + sB) + 4 + 1) :=
            evalWordProg_branch_false hrunB' (hbr0 4 (le_refl 4)) (by omega)
          refine ⟨[b₀], s₁ + ((3 + sB) + 4 + 1), ?_, by rw [hAB, hBq]; cases b₀ <;> rfl⟩
          exact evalWordProg_comp (F := F) h1 hevTT (by omega)
      | true =>
          have hBq : B q = true := hB_eq.symm
          have hrunB' : evalWordProg (3 + t₂ q.length) (.comp (.tail (.tail .id)) pB) (b₀ :: b₁ :: q) =
              some (true :: bs, 3 + sB) := by
            rw [hyB] at hsB; exact evalWordProg_comp htl2 hsB (by omega)
          have hevTT : evalWordProg F2 evalTT (b₀ :: b₁ :: q) = some ([b₁], (3 + sB) + 5 + 1) :=
            evalWordProg_branch_true hrunB' (hbr1 5 (le_refl 5)) (by omega)
          refine ⟨[b₁], s₁ + ((3 + sB) + 5 + 1), ?_, by rw [hAB, hBq]; cases b₁ <;> rfl⟩
          exact evalWordProg_comp (F := F) h1 hevTT (by omega)

/-! ## Section 2: Unconditional Exponential Speedup in `E` -/

/-- Diagonal traversal enumerating all pairs `(e, r) ∈ ℕ × ℕ` with `e` recurring infinitely
often, using only increment and decrement (no division or square roots). -/
def diagPair : Nat → Nat × Nat
  | 0 => (0, 0)
  | s + 1 =>
      match diagPair s with
      | (e, 0) => (0, e + 1)
      | (e, r + 1) => (e + 1, r)

/-- Exact triangular-number witness showing every target index `(e, r)` is reached by `diagPair`. -/
theorem diagPair_surj (e r : Nat) :
    ∃ s, diagPair s = (e, r) := by
  suffices h : ∀ d e, e ≤ d → ∃ s, diagPair s = (e, d - e) by
    obtain ⟨s, hs⟩ := h (e + r) e (by omega)
    exact ⟨s, by simpa [Nat.add_sub_cancel_left] using hs⟩
  intro d
  induction d with
  | zero =>
      intro e he
      have : e = 0 := by omega
      subst this; exact ⟨0, rfl⟩
  | succ d' ih =>
      intro e
      induction e with
      | zero =>
          intro _
          obtain ⟨s, hs⟩ := ih d' (le_refl d')
          refine ⟨s + 1, ?_⟩
          rw [Nat.sub_self] at hs
          rw [diagPair, hs]; rfl
      | succ e' ihe =>
          intro he
          obtain ⟨s, hs⟩ := ihe (by omega)
          refine ⟨s + 1, ?_⟩
          rw [diagPair, hs]
          have hsub : d' + 1 - e' = (d' + 1 - (e' + 1)) + 1 := by omega
          rw [hsub]

/-- Every program index `e` appears at infinitely many stages of `diagPair`. -/
theorem diagPair_infinitely_often (e N : Nat) :
    ∃ s, N ≤ s ∧ (diagPair s).1 = e := by
  have hsum : ∀ s, (diagPair s).1 + (diagPair s).2 ≤ s := by
    intro s
    induction s with
    | zero => simp [diagPair]
    | succ s' ih =>
        rw [diagPair]
        rcases h : diagPair s' with ⟨a, b⟩
        rw [h] at ih
        cases b with
        | zero => simp; omega
        | succ b' => simp; omega
  obtain ⟨s, hs⟩ := diagPair_surj e N
  refine ⟨s, ?_, by rw [hs]⟩
  have := hsum s
  rw [hs] at this; omega

/-- Sum invariant `e + r ≤ s` for `diagPair s`. -/
theorem diagPair_sum_le (s : Nat) : (diagPair s).1 + (diagPair s).2 ≤ s := by
  induction s with
  | zero => simp [diagPair]
  | succ s' ih =>
      rw [diagPair]
      rcases h : diagPair s' with ⟨a, b⟩
      rw [h] at ih
      cases b with
      | zero => simp; omega
      | succ b' => simp; omega

/-- Sparse tower of stage lengths for the unconditional `E` diagonalization:
`diagLen 0 = 4`, `diagLen (s + 1) = 2 ^ (diagLen s) + diagLen s + 4`. -/
def diagLen : Nat → Nat
  | 0 => 4
  | s + 1 => 2 ^ (diagLen s) + diagLen s + 4

/-- Canonical unary word of length `diagLen s`. -/
def diagWord (s : Nat) : Word := natToUnary (diagLen s)

/-- `diagLen` is strictly increasing. -/
theorem diagLen_strictMono : StrictMono diagLen := by
  refine strictMono_nat_of_lt_succ fun s => ?_
  rw [diagLen]
  have : 1 ≤ 2 ^ diagLen s := Nat.one_le_pow _ 2 (by decide)
  omega

/-- Lower bound `s + 4 ≤ diagLen s`. -/
theorem diagLen_ge (s : Nat) : s + 4 ≤ diagLen s := by
  induction s with
  | zero => decide
  | succ s' ih =>
      rw [diagLen]
      have : 1 ≤ 2 ^ diagLen s' := Nat.one_le_pow _ 2 (by decide)
      omega

/-- Gap separation: no word of length in `(diagLen s, diagLen s + 2^(diagLen s) + 3]` can equal
`diagLen s'` for any `s'`. -/
theorem diagLen_gap {s m : Nat} (h1 : diagLen s < m) (h2 : m ≤ diagLen s + 2 ^ diagLen s + 3) :
    ∀ s', diagLen s' ≠ m := by
  intro s' heq
  rcases lt_trichotomy s' s with hlt | rfl | hgt
  · have := diagLen_strictMono hlt; omega
  · omega
  · have hle : s + 1 ≤ s' := hgt
    have hge : diagLen (s + 1) ≤ diagLen s' := diagLen_strictMono.monotone hle
    rw [diagLen] at hge
    omega

/-- Decidable lookup for the least stage `s` with `n ≤ diagLen s`, starting from stage `0`. -/
def findStageAux (n s fuel : Nat) : Nat :=
  match fuel with
  | 0 => s
  | fuel' + 1 =>
      if diagLen s < n then findStageAux n (s + 1) fuel' else s

/-- Least stage `s` such that `n ≤ diagLen s`. -/
def findStage (n : Nat) : Nat := findStageAux n 0 n

private theorem findStageAux_spec (n s fuel : Nat) (hprev : ∀ j < s, diagLen j < n)
    (hfuel : n ≤ s + fuel) :
    n ≤ diagLen (findStageAux n s fuel) ∧ ∀ j < findStageAux n s fuel, diagLen j < n := by
  induction fuel generalizing s with
  | zero =>
      rw [findStageAux]
      have hge := diagLen_ge s
      refine ⟨by omega, hprev⟩
  | succ fuel' ih =>
      rw [findStageAux]
      split_ifs with hlt
      · apply ih (s + 1)
        · intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
          · exact hprev j hj'
          · exact hlt
        · omega
      · exact ⟨by omega, hprev⟩

/-- Exact characterization of `findStage n`: `n ≤ diagLen (findStage n)` and every strictly
smaller stage has `diagLen j < n`. -/
theorem findStage_spec (n : Nat) :
    n ≤ diagLen (findStage n) ∧ ∀ j < findStage n, diagLen j < n :=
  findStageAux_spec n 0 n (fun _ h => absurd h (Nat.not_lt_zero _)) (by omega)

/-- `findStage (diagLen s) = s`. -/
theorem findStage_diagLen (s : Nat) : findStage (diagLen s) = s := by
  obtain ⟨hge, hlt⟩ := findStage_spec (diagLen s)
  rcases lt_trichotomy (findStage (diagLen s)) s with h1 | h2 | h3
  · have := diagLen_strictMono h1; omega
  · exact h2
  · have := hlt s h3; omega

/-- `w` is a stage word iff `w = diagWord (findStage w.length)`. -/
theorem eq_diagWord_iff (w : Word) :
    (∃ s, w = diagWord s) ↔ w = diagWord (findStage w.length) := by
  constructor
  · rintro ⟨s, rfl⟩
    simp only [diagWord, natToUnary_length, findStage_diagLen]
  · intro h; exact ⟨findStage w.length, h⟩

/-- Unconditional Longpré–Young oracle language `ly90EOracle ∈ InE` defined by well-founded
recursion on word length `z.length`. Every stage `s` diagonalizes against `decodeProg (diagPair s).1`
viewed as a `2^(diagLen s)`-time non-adaptive 1-query truth-table reduction (which subsumes all
Karp reductions). -/
def ly90EOracle (z : Word) : Bool :=
  match z with
  | [] => false
  | b :: w =>
      let s := findStage w.length
      if w = diagWord s then
        let e := (diagPair s).1
        match evalWordProg (2 ^ w.length) (decodeProg e) w with
        | some (b₀ :: b₁ :: q, _) =>
            if q = false :: w then
              if b then !b₀ else false
            else if q = true :: w then
              if b then false else !b₀
            else if b then
              false
            else if _ : q.length < (b :: w).length then
              !(if ly90EOracle q then b₁ else b₀)
            else
              !b₀
        | _ => !b
      else
        false
termination_by z.length

/-- Target language `ly90ELang ∈ InE` defined as the 2-query XOR mask of `ly90EOracle` on
`false :: x` and `true :: x`. -/
def ly90ELang (x : Word) : Bool :=
  xor (ly90EOracle (false :: x)) (ly90EOracle (true :: x))

/-- Exact `2 * n + 14`-step 2-query Cook (XOR) reduction `ly90ELang ≤_T^{O(n)} ly90EOracle`. -/
theorem ly90_e_cook_red_linear :
    PolyTuringRedIn (fun n => 2 * n + 14) ly90ELang ly90EOracle := by
  refine ⟨xorBoolOracle (.query (.cons false .id)) (.query (.cons true .id)), fun x => ?_⟩
  have hq : ∀ b : Bool,
      evalOracleProg ly90EOracle (x.length + 4) (.query (.cons b .id)) x =
        some ([ly90EOracle (b :: x)], x.length + 4) := by
    intro b
    rw [evalOracleProg, evalOracleProg, evalOracleProg]
    have h1 : guardSteps (x.length + 4) 1 x = some (x, 1) :=
      guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    simp only [h1]
    have h2 : guardSteps (x.length + 4) 2 (b :: x) = some (b :: x, 2) :=
      guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    simp only [h2, List.length_cons]
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
  have hxor := evalOracleProg_xorBool (F := 2 * x.length + 14) (hq false) (hq true) (by omega)
  refine ⟨[xor (toBool [ly90EOracle (false :: x)]) (toBool [ly90EOracle (true :: x)])],
    (x.length + 4) + (x.length + 4) + 4, hxor, ?_⟩
  rw [ly90ELang]
  cases ly90EOracle (false :: x) <;> cases ly90EOracle (true :: x) <;> rfl

/-- Quadratic-time Cook reduction `ly90ELang ≤_T^{O(n^2)} ly90EOracle`. -/
theorem ly90_e_cook_red_quad :
    PolyTuringRedIn (fun n => 14 * (n + 1) ^ 2) ly90ELang ly90EOracle :=
  polyTuringRedIn_mono (fun n => by nlinarith) ly90_e_cook_red_linear

/-- Unconditional impossibility of any non-adaptive 1-query truth-table reduction from `ly90ELang`
to `ly90EOracle` in time `t` whenever `t n ≤ 2 ^ n` for all sufficiently large `n`. -/
theorem ly90_e_no_one_tt {t : Nat → Nat} (ht : ∃ N, ∀ n ≥ N, t n ≤ 2 ^ n) :
    ¬ NonAdaptiveOneTTRedIn t ly90ELang ly90EOracle := by
  rintro ⟨p, hp⟩
  obtain ⟨N, hN⟩ := ht
  obtain ⟨s, hsN, hse⟩ := diagPair_infinitely_often (encodeProg p) N
  set w := diagWord s
  have hw_len : w.length = diagLen s := natToUnary_length (diagLen s)
  have hgeN : N ≤ w.length := by have := diagLen_ge s; omega
  have ht_le : t w.length ≤ 2 ^ w.length := hN w.length hgeN
  obtain ⟨b₀, b₁, q, st, hst, hEq⟩ := hp w
  have hev : evalWordProg (2 ^ w.length) (decodeProg (diagPair s).1) w = some (b₀ :: b₁ :: q, st) := by
    rw [hse, decodeProg_encodeProg]
    exact evalWordProg_mono ht_le p w hst
  have hst_le := evalWordProg_steps_le hst
  have hq_len : q.length + 2 ≤ w.length + 2 ^ w.length := by
    have hlen := evalWordProg_output_len_le hst
    simp only [List.length_cons] at hlen; omega
  have hfs : findStage w.length = s := by rw [hw_len, findStage_diagLen]
  have hBf : ly90EOracle (false :: w) =
      if q = false :: w then false
      else if q = true :: w then !b₀
      else if q.length < (false :: w).length then !(if ly90EOracle q then b₁ else b₀)
      else !b₀ := by
    rw [ly90EOracle]; simp only [hfs, w, ↓reduceIte, hev, Bool.false_eq_true]
    split_ifs <;> rfl
  have hBt : ly90EOracle (true :: w) =
      if q = false :: w then !b₀
      else if q = true :: w then false
      else false := by
    rw [ly90EOracle]; simp only [hfs, w, ↓reduceIte, hev]
  rw [ly90ELang, hBf, hBt] at hEq
  by_cases hqf : q = false :: w
  · rw [hqf] at hEq hBf
    simp only [↓reduceIte] at hEq hBf
    rw [hBf] at hEq
    cases b₀ <;> simp at hEq
  · by_cases hqt : q = true :: w
    · rw [hqt] at hEq hBt
      simp only [↓reduceIte, List.cons.injEq, reduceCtorEq, false_and] at hEq hBt
      rw [hBt] at hEq
      cases b₀ <;> simp at hEq
    · simp only [hqf, hqt, ↓reduceIte, Bool.xor_false] at hEq
      by_cases hlt : q.length < (false :: w).length
      · simp only [hlt, ↓reduceIte] at hEq
        cases ly90EOracle q <;> cases b₀ <;> cases b₁ <;> simp at hEq
      · simp only [hlt, ↓reduceIte] at hEq
        have hBq : ly90EOracle q = false := by
          cases q with
          | nil => rw [ly90EOracle]
          | cons b' w' =>
              rw [ly90EOracle]
              dsimp only
              by_cases hw' : w' = diagWord (findStage w'.length)
              · exfalso
                simp only [List.length_cons, hw_len] at hlt hq_len
                by_cases heq_len : w'.length = diagLen s
                · have hfs' : findStage w'.length = s := by rw [heq_len, findStage_diagLen]
                  rw [hfs'] at hw'
                  cases b' with
                  | false => exact hqf (by rw [hw'])
                  | true => exact hqt (by rw [hw'])
                · have hgt : diagLen s < w'.length := by omega
                  have hle : w'.length ≤ diagLen s + 2 ^ diagLen s + 3 := by omega
                  have hne := diagLen_gap hgt hle (findStage w'.length)
                  have hw'len : w'.length = diagLen (findStage w'.length) := by
                    simpa only [diagWord, natToUnary_length] using congrArg List.length hw'
                  exact hne hw'len.symm
              · simp only [hw', ↓reduceIte]
        rw [hBq] at hEq
        cases b₀ <;> simp at hEq

/-- Unconditional impossibility of any time-`t` Karp reduction from `ly90ELang` to `ly90EOracle`
whenever `t n + 2 ≤ 2 ^ n` for all sufficiently large `n`. -/
theorem ly90_e_no_karp {t : Nat → Nat} (ht : ∃ N, ∀ n ≥ N, t n + 2 ≤ 2 ^ n) :
    ¬ ManyOneRedIn t ly90ELang ly90EOracle := by
  intro h
  exact ly90_e_no_one_tt ht (manyOneRedIn_implies_nonAdaptiveOneTT h)

/-- Helper combinator advancing `(e, r)` in `diagPair` order on `encPair (natToUnary e) (natToUnary r)`. -/
def diagPairStepProg : WordProg :=
  .branch (.pairR .id)
    (mkPairProg (.const []) (.cons true (.pairL .id)))
    (mkPairProg (.const []) (.cons true (.pairL .id)))
    (mkPairProg (.cons true (.pairL .id)) (.tail (.pairR .id)))

/-- Helper combinator computing `natToUnary (2^L + L + 4)` from `natToUnary L`. -/
def nextDiagLenProg : WordProg :=
  .append pow2UnaryProg (.append .id (.const [true, true, true, true]))

/-- Loop body for `stageLookupProg` operating on
`true :: encPair (encPair w (encPair (natToUnary e) (natToUnary r))) (natToUnary L)`. -/
def stageLookupStepProg : WordProg :=
  .comp (.tail .id)
    (.branch
      (.comp (mkPairProg (.pairR .id) (.comp (.pairL (.pairL .id)) toUnaryLenProg)) ltUnaryProg)
      (.cons false (mkPairProg (.pairL (.pairR (.pairL .id))) (.pairR .id)))
      (.cons false (mkPairProg (.pairL (.pairR (.pairL .id))) (.pairR .id)))
      (.cons true
        (mkPairProg
          (mkPairProg (.pairL (.pairL .id)) (.comp (.pairR (.pairL .id)) diagPairStepProg))
          (.comp (.pairR .id) nextDiagLenProg))))

/-- `WordProg` computing `encPair (natToUnary (diagPair (findStage w.length)).1) (diagWord (findStage w.length))`
in `InE` time (`O(2^(3 * w.length))`). -/
def stageLookupProg : WordProg :=
  .comp
    (.cons true (mkPairProg (mkPairProg .id (.const (encPair [] []))) (.const (natToUnary 4))))
    (.comp (.iter stageLookupStepProg) (.tail .id))

private theorem evalWordProg_diagPairStep (e r : Nat) {F : Nat}
    (hF : 25 * e + 15 * r + 35 ≤ F) :
    ∃ s, s ≤ 25 * e + 15 * r + 35 ∧
      evalWordProg F diagPairStepProg (encPair (natToUnary e) (natToUnary r)) =
        some (if r = 0 then encPair (natToUnary 0) (natToUnary (e + 1))
          else encPair (natToUnary (e + 1)) (natToUnary (r - 1)), s) := by
  set u := natToUnary e
  set v := natToUnary r
  set p := encPair u v
  have hp_len : p.length = 2 * e + 1 + r := by simp [p, u, v]
  have hpl : ∀ M, p.length + 2 ≤ M → evalWordProg M (.pairL .id) p = some (u, p.length + 2) := by
    intro M hM; unfold evalWordProg
    rw [embedProg, embedProg, evalOracleProg, evalOracleProg]
    have h1 : guardSteps M 1 p = some (p, 1) := guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    simp only [h1]
    exact guardSteps_eq_some.mpr ⟨by omega, by simp [p], by omega⟩
  have hpr : ∀ M, p.length + 2 ≤ M → evalWordProg M (.pairR .id) p = some (v, p.length + 2) := by
    intro M hM; unfold evalWordProg
    rw [embedProg, embedProg, evalOracleProg, evalOracleProg]
    have h1 : guardSteps M 1 p = some (p, 1) := guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    simp only [h1]
    exact guardSteps_eq_some.mpr ⟨by omega, by simp [p], by omega⟩
  have hconsL : evalWordProg (p.length + 3) (.cons true (.pairL .id)) p =
      some (natToUnary (e + 1), p.length + 3) := by
    have h1 := hpl (p.length + 3) (by omega)
    unfold evalWordProg at h1 ⊢
    rw [embedProg, evalOracleProg]; simp only [h1]
    have hnat : true :: u = natToUnary (e + 1) := by simp [u, natToUnary, List.replicate_succ]
    exact guardSteps_eq_some.mpr ⟨by omega, hnat, by omega⟩
  cases r with
  | zero =>
      have hv : v = [] := rfl
      have hc0 : evalWordProg 1 (.const []) p = some ([], 1) := by
        unfold evalWordProg; rw [embedProg, evalOracleProg]
        exact guardSteps_eq_some.mpr ⟨by simp, rfl, rfl⟩
      have hmk_b : 2 * 1 + (p.length + 3) + 5 * ([] : Word).length +
          (natToUnary (e + 1)).length + 5 ≤ F - (p.length + 2) - 1 := by
        simp only [List.length_nil, natToUnary_length]; omega
      obtain ⟨smk, hsmk, hmk⟩ := evalWordProg_mkPairProg hc0 hconsL hmk_b
      simp only [List.length_nil, natToUnary_length] at hsmk
      refine ⟨(p.length + 2) + smk + 1, by omega, ?_⟩
      have hr0 := hpr F (by omega)
      unfold evalWordProg at hr0 hmk ⊢
      rw [diagPairStepProg, embedProg, evalOracleProg]
      simp only [hr0, hv, hmk]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | succ r' =>
      have hv : v = true :: natToUnary r' := by simp [v, natToUnary, List.replicate_succ]
      have htlR : evalWordProg (p.length + 3) (.tail (.pairR .id)) p =
          some (natToUnary r', p.length + 3) := by
        have h1 := hpr (p.length + 3) (by omega)
        unfold evalWordProg at h1 ⊢
        rw [embedProg, evalOracleProg]; simp only [h1, hv]
        exact guardSteps_eq_some.mpr ⟨by omega, rfl, by omega⟩
      have hmk_b : 2 * (p.length + 3) + (p.length + 3) +
          5 * (natToUnary (e + 1)).length + (natToUnary r').length + 5 ≤ F - (p.length + 2) - 1 := by
        simp only [natToUnary_length]; omega
      obtain ⟨smk, hsmk, hmk⟩ := evalWordProg_mkPairProg hconsL htlR hmk_b
      simp only [natToUnary_length] at hsmk
      refine ⟨(p.length + 2) + smk + 1, by omega, ?_⟩
      have hr0 := hpr F (by omega)
      unfold evalWordProg at hr0 hmk ⊢
      rw [diagPairStepProg, embedProg, evalOracleProg]
      simp only [hr0, hv, hmk]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

private theorem evalWordProg_nextDiagLen (L : Nat) {F : Nat}
    (hF : 160 * 2 ^ (2 * L) + 250 ≤ F) :
    ∃ s, s ≤ 160 * 2 ^ (2 * L) + 250 ∧
      evalWordProg F nextDiagLenProg (natToUnary L) =
        some (natToUnary (2 ^ L + L + 4), s) := by
  have h2L : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  have h2sq : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1_b : 140 * 2 ^ (2 * (natToUnary L).length) + 200 ≤ F := by
    simp only [natToUnary_length]; omega
  obtain ⟨sp, hsp, hp⟩ := evalWordProg_pow2UnaryProg (natToUnary L) h1_b
  simp only [natToUnary_length] at hsp hp
  have hid : evalWordProg (F - sp) .id (natToUnary L) = some (natToUnary L, 1) := by
    unfold evalWordProg; rw [embedProg, evalOracleProg]
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  have hc4 : evalWordProg (F - sp - 1) (.const [true, true, true, true]) (natToUnary L) =
      some ([true, true, true, true], 5) := by
    unfold evalWordProg; rw [embedProg, evalOracleProg]
    exact guardSteps_eq_some.mpr ⟨by simp; omega, rfl, rfl⟩
  have happ1 : evalWordProg (F - sp) (.append .id (.const [true, true, true, true])) (natToUnary L) =
      some (natToUnary L ++ [true, true, true, true], 1 + 5 + L + 4 + 1) := by
    unfold evalWordProg at hid hc4 ⊢
    rw [embedProg, evalOracleProg]; simp only [hid, hc4, natToUnary_length]
    exact guardSteps_eq_some.mpr ⟨by simp; omega, rfl, by rfl⟩
  refine ⟨sp + (1 + 5 + L + 4 + 1) + 2 ^ L + (L + 4) + 1, by omega, ?_⟩
  unfold evalWordProg at hp happ1 ⊢
  rw [nextDiagLenProg, embedProg, evalOracleProg]; simp only [hp, happ1]
  have hlen1 : (natToUnary (2 ^ L)).length = 2 ^ L := natToUnary_length _
  have hlen2 : (natToUnary L ++ [true, true, true, true]).length = L + 4 := by simp
  have hcat : natToUnary (2 ^ L) ++ (natToUnary L ++ [true, true, true, true]) =
      natToUnary (2 ^ L + L + 4) := by
    rw [natToUnary, natToUnary, natToUnary, List.replicate_add, List.replicate_add,
      List.append_assoc]; rfl
  rw [hlen1, hlen2, hcat]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

private theorem diagPair_step_encPair (s : Nat) :
    (if (diagPair s).2 = 0 then encPair (natToUnary 0) (natToUnary ((diagPair s).1 + 1))
      else encPair (natToUnary ((diagPair s).1 + 1)) (natToUnary ((diagPair s).2 - 1))) =
    encPair (natToUnary (diagPair (s + 1)).1) (natToUnary (diagPair (s + 1)).2) := by
  rw [diagPair]
  cases diagPair s with
  | mk a b => cases b <;> rfl

private theorem evalWordProg_stageLookupStep (w : Word) (s M : Nat)
    (hleL : diagLen s ≤ 2 ^ w.length + w.length + 4)
    (hsum : (diagPair s).1 + (diagPair s).2 ≤ w.length)
    (h2L_le : diagLen s < w.length → 2 ^ (2 * diagLen s) ≤ 2 ^ (2 * w.length))
    (hM : 2000 * 2 ^ (2 * w.length) + 4000 ≤ M) :
    ∃ t, t ≤ 2000 * 2 ^ (2 * w.length) + 4000 ∧
      evalWordProg M stageLookupStepProg
        (true :: encPair (encPair w (encPair (natToUnary (diagPair s).1)
          (natToUnary (diagPair s).2))) (diagWord s)) =
        some (if diagLen s < w.length then
          true :: encPair (encPair w (encPair (natToUnary (diagPair (s + 1)).1)
            (natToUnary (diagPair (s + 1)).2))) (diagWord (s + 1))
          else false :: encPair (natToUnary (diagPair s).1) (diagWord s), t) := by
  have h2w : w.length ≤ 2 ^ w.length := Nat.lt_two_pow_self.le
  have h1w : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ 2 (by decide)
  have h2sq : 2 ^ w.length ≤ 2 ^ (2 * w.length) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2sq_eq : 2 ^ (2 * w.length) = 2 ^ w.length * 2 ^ w.length := by rw [Nat.two_mul, Nat.pow_add]
  set e := (diagPair s).1
  set r := (diagPair s).2
  set L := diagLen s
  set er := encPair (natToUnary e) (natToUnary r)
  set wer := encPair w er
  set st := encPair wer (natToUnary L)
  have her_len : er.length = 2 * e + 1 + r := by simp [er]
  have hwer_len : wer.length = 2 * w.length + 1 + er.length := by simp [wer]
  have hst_len : st.length = 2 * wer.length + 1 + L := by simp [st]
  have hst_le : st.length ≤ 2 * 2 ^ w.length + 9 * w.length + 15 := by omega
  have ht0 : evalWordProg 2 (.tail .id) (true :: st) = some (st, 2) :=
    evalWordProg_tail (evalWordProg_id (F := 1) _ (le_refl 1)) (by decide)
  have hpL : evalWordProg (st.length + 2) (.pairL .id) st = some (wer, st.length + 2) := by
    have h := evalWordProg_pairL (F := st.length + 2) (evalWordProg_id (F := 1) st (le_refl 1))
      (by omega)
    rw [show 1 + st.length + 1 = st.length + 2 by omega] at h
    simpa only [st, pairLeft_encPair] using h
  have hpR : evalWordProg (st.length + 2) (.pairR .id) st =
      some (natToUnary L, st.length + 2) := by
    have h := evalWordProg_pairR (F := st.length + 2) (evalWordProg_id (F := 1) st (le_refl 1))
      (by omega)
    rw [show 1 + st.length + 1 = st.length + 2 by omega] at h
    simpa only [st, pairRight_encPair] using h
  have hpLL : evalWordProg (st.length + wer.length + 3) (.pairL (.pairL .id)) st =
      some (w, st.length + wer.length + 3) := by
    have h := evalWordProg_pairL (F := st.length + wer.length + 3) hpL (by omega)
    rw [show st.length + 2 + wer.length + 1 = st.length + wer.length + 3 by omega] at h
    simpa only [wer, pairLeft_encPair] using h
  have hpRL : evalWordProg (st.length + wer.length + 3) (.pairR (.pairL .id)) st =
      some (er, st.length + wer.length + 3) := by
    have h := evalWordProg_pairR (F := st.length + wer.length + 3) hpL (by omega)
    rw [show st.length + 2 + wer.length + 1 = st.length + wer.length + 3 by omega] at h
    simpa only [wer, pairRight_encPair] using h
  have hpLRL : evalWordProg (st.length + wer.length + er.length + 4)
      (.pairL (.pairR (.pairL .id))) st =
      some (natToUnary e, st.length + wer.length + er.length + 4) := by
    have h := evalWordProg_pairL (F := st.length + wer.length + er.length + 4) hpRL (by omega)
    rw [show st.length + wer.length + 3 + er.length + 1 = st.length + wer.length + er.length + 4
      by omega] at h
    simpa only [er, pairLeft_encPair] using h
  have htu : evalWordProg (st.length + wer.length + 2 * w.length + 8)
      (.comp (.pairL (.pairL .id)) toUnaryLenProg) st =
      some (natToUnary w.length, (st.length + wer.length + 3) + (2 * w.length + 5)) :=
    evalWordProg_comp hpLL (evalWordProg_toUnaryLenProg w (le_refl _)) (by omega)
  set FmkC := 2 * (st.length + 2) + (st.length + wer.length + 2 * w.length + 8) +
      5 * (natToUnary L).length + (natToUnary w.length).length + 5
  obtain ⟨smkC, hsmkC, hmkC⟩ := evalWordProg_mkPairProg hpR htu (F := FmkC) (le_refl _)
  simp only [natToUnary_length] at hsmkC
  have hlt_b : 40 * (L + 1) * (L + w.length + 2) ≤ 1400 * 2 ^ (2 * w.length) + 1500 := by
    have hL2 : L + 1 ≤ 2 * 2 ^ w.length + 5 := by omega
    have hLw : L + w.length + 2 ≤ 3 * 2 ^ w.length + 6 := by omega
    have hprod : (L + 1) * (L + w.length + 2) ≤ (2 * 2 ^ w.length + 5) * (3 * 2 ^ w.length + 6) :=
      Nat.mul_le_mul hL2 hLw
    nlinarith
  obtain ⟨slt, hslt, hlt⟩ := evalWordProg_ltUnaryProg L w.length
    (F := 40 * (L + 1) * (L + w.length + 2)) (le_refl _)
  set Fc := max FmkC (smkC + 40 * (L + 1) * (L + w.length + 2))
  have hcond : evalWordProg Fc
      (.comp (mkPairProg (.pairR .id) (.comp (.pairL (.pairL .id)) toUnaryLenProg)) ltUnaryProg)
      st = some ([decide (L < w.length)], smkC + slt) :=
    evalWordProg_comp hmkC hlt (le_refl _)
  have hFc_le : Fc ≤ 1500 * 2 ^ (2 * w.length) + 2000 := by
    dsimp only [Fc, FmkC]; simp only [natToUnary_length]; omega
  by_cases hLt : L < w.length
  · have hdec : decide (L < w.length) = true := decide_eq_true hLt
    rw [hdec] at hcond
    have h2L : 2 ^ (2 * L) ≤ 2 ^ (2 * w.length) := h2L_le hLt
    have hdp_f : 25 * e + 15 * r + 35 ≤ 25 * w.length + 35 := by omega
    obtain ⟨sdp, hsdp, hdp⟩ := evalWordProg_diagPairStep e r (F := 25 * w.length + 35) hdp_f
    have hdp' : evalWordProg (25 * w.length + 35) diagPairStepProg er =
        some (encPair (natToUnary (diagPair (s + 1)).1) (natToUnary (diagPair (s + 1)).2), sdp) := by
      have hEq := diagPair_step_encPair s
      simpa only [er, e, r, hEq] using hdp
    have hcomp_dp : evalWordProg ((st.length + wer.length + 3) + (25 * w.length + 35))
        (.comp (.pairR (.pairL .id)) diagPairStepProg) st =
        some (encPair (natToUnary (diagPair (s + 1)).1) (natToUnary (diagPair (s + 1)).2),
          (st.length + wer.length + 3) + sdp) :=
      evalWordProg_comp hpRL hdp' (by omega)
    set er' := encPair (natToUnary (diagPair (s + 1)).1) (natToUnary (diagPair (s + 1)).2)
    have her'_len : er'.length ≤ 3 * w.length + 4 := by
      have hsum1 : (diagPair (s + 1)).1 + (diagPair (s + 1)).2 ≤ w.length + 1 := by
        rw [diagPair]
        cases hr : diagPair s with
        | mk e0 r0 =>
            have : e0 + r0 ≤ w.length := by dsimp only [e, r] at hsum; rw [hr] at hsum; exact hsum
            cases r0 <;> simp <;> omega
      simp only [er', encPair_length, natToUnary_length]; omega
    set Fmk1 := 2 * (st.length + wer.length + 3) +
      ((st.length + wer.length + 3) + (25 * w.length + 35)) + 5 * w.length + er'.length + 5
    obtain ⟨smk1, hsmk1, hmk1⟩ := evalWordProg_mkPairProg hpLL hcomp_dp (F := Fmk1) (le_refl _)
    obtain ⟨snl, hsnl, hnl⟩ := evalWordProg_nextDiagLen L
      (F := 160 * 2 ^ (2 * L) + 250) (le_refl _)
    have hnl_eq : natToUnary (2 ^ L + L + 4) = diagWord (s + 1) := rfl
    rw [hnl_eq] at hnl
    have hcomp_nl : evalWordProg ((st.length + 2) + (160 * 2 ^ (2 * L) + 250))
        (.comp (.pairR .id) nextDiagLenProg) st =
        some (diagWord (s + 1), (st.length + 2) + snl) :=
      evalWordProg_comp hpR hnl (by omega)
    have hdw1_len : (diagWord (s + 1)).length ≤ 2 ^ w.length + w.length + 4 := by
      simp only [diagWord, natToUnary_length, diagLen]
      have h2L' : 2 ^ diagLen s ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [L] at hLt
      omega
    set Fmk2 := 2 * Fmk1 + ((st.length + 2) + (160 * 2 ^ (2 * L) + 250)) +
      5 * (encPair w er').length + (diagWord (s + 1)).length + 5
    obtain ⟨smk2, hsmk2, hmk2⟩ := evalWordProg_mkPairProg hmk1 hcomp_nl (F := Fmk2) (le_refl _)
    have hFmk2_le : Fmk2 ≤ 350 * 2 ^ (2 * w.length) + 1200 := by
      dsimp only [Fmk2, Fmk1]
      simp only [encPair_length]
      omega
    have hconsT : evalWordProg (Fmk2 + 1)
        (.cons true (mkPairProg
          (mkPairProg (.pairL (.pairL .id)) (.comp (.pairR (.pairL .id)) diagPairStepProg))
          (.comp (.pairR .id) nextDiagLenProg))) st =
        some (true :: encPair (encPair w er') (diagWord (s + 1)), smk2 + 1) :=
      evalWordProg_cons true hmk2 (by omega)
    have hbr : evalWordProg (M - 2)
        (.branch
          (.comp (mkPairProg (.pairR .id) (.comp (.pairL (.pairL .id)) toUnaryLenProg)) ltUnaryProg)
          (.cons false (mkPairProg (.pairL (.pairR (.pairL .id))) (.pairR .id)))
          (.cons false (mkPairProg (.pairL (.pairR (.pairL .id))) (.pairR .id)))
          (.cons true (mkPairProg
            (mkPairProg (.pairL (.pairL .id)) (.comp (.pairR (.pairL .id)) diagPairStepProg))
            (.comp (.pairR .id) nextDiagLenProg)))) st =
        some (true :: encPair (encPair w er') (diagWord (s + 1)),
          (smkC + slt) + (smk2 + 1) + 1) :=
      evalWordProg_branch_true hcond hconsT (by omega)
    refine ⟨2 + ((smkC + slt) + (smk2 + 1) + 1), by omega, ?_⟩
    simp only [hLt, ↓reduceIte]
    exact evalWordProg_comp ht0 hbr (by omega)
  · have hdec : decide (L < w.length) = false := decide_eq_false hLt
    rw [hdec] at hcond
    set FmkF := 2 * (st.length + wer.length + er.length + 4) + (st.length + 2) +
      5 * (natToUnary e).length + (natToUnary L).length + 5
    obtain ⟨smkF, hsmkF, hmkF⟩ := evalWordProg_mkPairProg hpLRL hpR (F := FmkF) (le_refl _)
    have hFmkF_le : FmkF ≤ 200 * 2 ^ (2 * w.length) + 600 := by
      dsimp only [FmkF]; simp only [natToUnary_length]; omega
    have hconsF : evalWordProg (FmkF + 1)
        (.cons false (mkPairProg (.pairL (.pairR (.pairL .id))) (.pairR .id))) st =
        some (false :: encPair (natToUnary e) (natToUnary L), smkF + 1) :=
      evalWordProg_cons false hmkF (by omega)
    have hbr : evalWordProg (M - 2)
        (.branch
          (.comp (mkPairProg (.pairR .id) (.comp (.pairL (.pairL .id)) toUnaryLenProg)) ltUnaryProg)
          (.cons false (mkPairProg (.pairL (.pairR (.pairL .id))) (.pairR .id)))
          (.cons false (mkPairProg (.pairL (.pairR (.pairL .id))) (.pairR .id)))
          (.cons true (mkPairProg
            (mkPairProg (.pairL (.pairL .id)) (.comp (.pairR (.pairL .id)) diagPairStepProg))
            (.comp (.pairR .id) nextDiagLenProg)))) st =
        some (false :: encPair (natToUnary e) (natToUnary L),
          (smkC + slt) + (smkF + 1) + 1) :=
      evalWordProg_branch_false hcond hconsF (by omega)
    refine ⟨2 + ((smkC + slt) + (smkF + 1) + 1), by omega, ?_⟩
    simp only [hLt, ↓reduceIte]
    exact evalWordProg_comp ht0 hbr (by omega)

private theorem evalWordProg_stageLookupLoop (w : Word) (fuel : Nat) :
    ∀ (s M : Nat),
      (∀ j < s, diagLen j < w.length) →
      w.length ≤ s + fuel →
      diagLen s ≤ 2 ^ w.length + w.length + 4 →
      (fuel + 1) * (2000 * 2 ^ (2 * w.length) + 4004) + 4 ≤ M →
      ∃ t, t ≤ (fuel + 1) * (2000 * 2 ^ (2 * w.length) + 4004) + 4 ∧
        evalWordProg M (.iter stageLookupStepProg)
          (true :: encPair (encPair w (encPair (natToUnary (diagPair s).1)
            (natToUnary (diagPair s).2))) (diagWord s)) =
          some (false :: encPair (natToUnary (diagPair (findStageAux w.length s fuel)).1)
            (diagWord (findStageAux w.length s fuel)), t) := by
  set B := 2000 * 2 ^ (2 * w.length) + 4000
  have hB_ge : 4000 ≤ B := by dsimp only [B]; omega
  induction fuel with
  | zero =>
      intro s M hprev hge hleL hM
      rw [findStageAux]
      have hnotlt : ¬ diagLen s < w.length := by have := diagLen_ge s; omega
      have hsum : (diagPair s).1 + (diagPair s).2 ≤ w.length := by
        cases s with
        | zero => simp [diagPair]
        | succ s' =>
            have h1 := diagPair_sum_le (s' + 1)
            have h2 := hprev s' (Nat.lt_succ_self s')
            have h3 := diagLen_ge s'
            omega
      have hM_eq : (0 + 1) * (B + 4) + 4 = B + 8 := by ring
      change (0 + 1) * (B + 4) + 4 ≤ M at hM
      rw [hM_eq] at hM
      have hst_b : B ≤ M - 1 := by omega
      obtain ⟨t1, ht1, h1⟩ := evalWordProg_stageLookupStep w s (M - 1) hleL hsum
        (fun h => absurd h hnotlt) hst_b
      simp only [hnotlt, ↓reduceIte] at h1
      have h2 := evalWordProg_iter_false stageLookupStepProg
        (encPair (natToUnary (diagPair s).1) (diagWord s)) (F := 1) (le_refl 1)
      have ht1_le : t1 ≤ B := ht1
      refine ⟨1 + t1 + 1, ?_, evalWordProg_iter_true h1 h2 (by omega)⟩
      change 1 + t1 + 1 ≤ (0 + 1) * (B + 4) + 4
      rw [hM_eq]; omega
  | succ fuel' ih =>
      intro s M hprev hge hleL hM
      rw [findStageAux]
      have hsum : (diagPair s).1 + (diagPair s).2 ≤ w.length := by
        cases s with
        | zero => simp [diagPair]
        | succ s' =>
            have h1 := diagPair_sum_le (s' + 1)
            have h2 := hprev s' (Nat.lt_succ_self s')
            have h3 := diagLen_ge s'
            omega
      have hmul_eq : (fuel' + 1 + 1) * (B + 4) = (fuel' + 1) * (B + 4) + (B + 4) := by ring
      change (fuel' + 1 + 1) * (B + 4) + 4 ≤ M at hM
      rw [hmul_eq] at hM
      have hP0 : 0 ≤ (fuel' + 1) * (B + 4) := Nat.zero_le _
      have hstep_b : B ≤ M - 1 := Nat.le_sub_of_add_le (by linarith)
      obtain ⟨t1, ht1, h1⟩ := evalWordProg_stageLookupStep w s (M - 1) hleL hsum
        (fun h => Nat.pow_le_pow_right (by decide) (by omega)) hstep_b
      have ht1_le : t1 ≤ B := ht1
      by_cases hlt : diagLen s < w.length
      · simp only [hlt, ↓reduceIte] at h1 ⊢
        have hprev' : ∀ j < s + 1, diagLen j < w.length := by
          intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
          · exact hprev j hj'
          · exact hlt
        have hleL' : diagLen (s + 1) ≤ 2 ^ w.length + w.length + 4 := by
          rw [diagLen]
          have : 2 ^ diagLen s ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hM' : (fuel' + 1) * (B + 4) + 4 ≤ M - 1 - t1 :=
          Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (by linarith))
        obtain ⟨t2, ht2, h2⟩ := ih (s + 1) (M - 1 - t1) hprev' (by omega) hleL' hM'
        have ht2_le : t2 ≤ (fuel' + 1) * (B + 4) + 4 := ht2
        have h1M : 1 + (M - 1) ≤ M := by omega
        have h1t1M : 1 + t1 + (M - 1 - t1) ≤ M := by
          have : 1 + t1 ≤ M := by linarith
          omega
        have hiter_b : max (1 + (M - 1)) (1 + t1 + (M - 1 - t1)) ≤ M := max_le h1M h1t1M
        refine ⟨1 + t1 + t2, ?_, evalWordProg_iter_true h1 h2 hiter_b⟩
        change 1 + t1 + t2 ≤ (fuel' + 1 + 1) * (B + 4) + 4
        rw [hmul_eq]; linarith
      · simp only [hlt, ↓reduceIte] at h1 ⊢
        have h2 := evalWordProg_iter_false stageLookupStepProg
          (encPair (natToUnary (diagPair s).1) (diagWord s)) (F := 1) (le_refl 1)
        have h1M : 1 + (M - 1) ≤ M := by omega
        have h1t1 : 1 + t1 + 1 ≤ M := by linarith
        refine ⟨1 + t1 + 1, ?_, evalWordProg_iter_true h1 h2 (max_le h1M h1t1)⟩
        change 1 + t1 + 1 ≤ (fuel' + 1 + 1) * (B + 4) + 4
        rw [hmul_eq]; linarith

/-- Exact `InE` evaluation of `stageLookupProg w`: computes
`encPair (natToUnary (diagPair (findStage w.length)).1) (diagWord (findStage w.length))`
in `≤ 8000 * 2 ^ (3 * w.length) + 8000` steps. -/
theorem evalWordProg_stageLookupProg (w : Word) {F : Nat}
    (hF : 8000 * 2 ^ (3 * w.length) + 8000 ≤ F) :
    ∃ s, s ≤ 8000 * 2 ^ (3 * w.length) + 8000 ∧
      evalWordProg F stageLookupProg w =
        some (encPair (natToUnary (diagPair (findStage w.length)).1)
          (diagWord (findStage w.length)), s) := by
  have h2w : w.length ≤ 2 ^ w.length := Nat.lt_two_pow_self.le
  have h2sq : 2 ^ w.length ≤ 2 ^ (2 * w.length) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2cb : 2 ^ (2 * w.length) ≤ 2 ^ (3 * w.length) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2cb_eq : 2 ^ (3 * w.length) = 2 ^ w.length * 2 ^ (2 * w.length) := by
    rw [show 3 * w.length = w.length + 2 * w.length by omega, Nat.pow_add]
  have hid := evalWordProg_id (F := 1) w (le_refl 1)
  have hc0 := evalWordProg_const (F := (encPair [] []).length + 1) (encPair [] []) w (le_refl _)
  set Fmk0 := 2 * 1 + ((encPair [] []).length + 1) + 5 * w.length + (encPair [] []).length + 5
  obtain ⟨smk0, _, hmk0⟩ := evalWordProg_mkPairProg hid hc0 (F := Fmk0) (le_refl _)
  have hc4 := evalWordProg_const (F := (natToUnary 4).length + 1) (natToUnary 4) w (le_refl _)
  set FmkI := 2 * Fmk0 + ((natToUnary 4).length + 1) +
    5 * (encPair w (encPair [] [])).length + (natToUnary 4).length + 5
  obtain ⟨smkI, _, hmkI⟩ := evalWordProg_mkPairProg hmk0 hc4 (F := FmkI) (le_refl _)
  have hsmkI_le : smkI ≤ FmkI := evalWordProg_steps_le hmkI
  have hinit : evalWordProg (FmkI + 1)
      (.cons true (mkPairProg (mkPairProg .id (.const (encPair [] []))) (.const (natToUnary 4)))) w =
      some (true :: encPair (encPair w (encPair [] [])) (natToUnary 4), smkI + 1) :=
    evalWordProg_cons true hmkI (by omega)
  have hFmkI_le : FmkI ≤ 30 * w.length + 100 := by
    dsimp only [FmkI, Fmk0]; simp only [encPair_length, natToUnary_length, List.length_nil]; omega
  have hw_le : w.length + 1 ≤ 2 ^ w.length := by
    induction w.length with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have h1 : (w.length + 1) * 2 ^ (2 * w.length) ≤ 2 ^ (3 * w.length) := by
    rw [h2cb_eq]; exact Nat.mul_le_mul_right _ hw_le
  have h2 : w.length + 1 ≤ 2 ^ (3 * w.length) := le_trans hw_le (le_trans h2sq h2cb)
  have hmul : (w.length + 1) * (2000 * 2 ^ (2 * w.length) + 4004) ≤ 6004 * 2 ^ (3 * w.length) := by
    have : (w.length + 1) * (2000 * 2 ^ (2 * w.length) + 4004) =
        2000 * ((w.length + 1) * 2 ^ (2 * w.length)) + 4004 * (w.length + 1) := by ring
    omega
  have hloop_bound' : (w.length + 1) * (2000 * 2 ^ (2 * w.length) + 4004) + 4 ≤ F - (smkI + 1) :=
    Nat.le_sub_of_add_le (by linarith)
  have hloop_bound2 : (w.length + 1) * (2000 * 2 ^ (2 * w.length) + 4004) + 4 + 2 ≤ F - (smkI + 1) :=
    Nat.le_sub_of_add_le (by linarith)
  obtain ⟨tl, htl_le, hl⟩ := evalWordProg_stageLookupLoop w w.length 0 (F - (smkI + 1))
    (fun _ h => absurd h (Nat.not_lt_zero _)) (by omega)
    (by rw [diagLen]; have : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ 2 (by decide); omega)
    hloop_bound'
  set res := encPair (natToUnary (diagPair (findStage w.length)).1) (diagWord (findStage w.length))
  have htl : evalWordProg 2 (.tail .id) (false :: res) = some (res, 2) :=
    evalWordProg_tail (evalWordProg_id (F := 1) (false :: res) (le_refl 1)) (by decide)
  have htot_le : (smkI + 1) + (tl + 2) ≤ 8000 * 2 ^ (3 * w.length) + 8000 := by linarith
  have hcb1 : max (F - (smkI + 1)) (tl + 2) ≤ F - (smkI + 1) := max_le (le_refl _) (by linarith)
  have hsmkI_lt : smkI + 1 ≤ F := by linarith
  have hcb2 : max (FmkI + 1) (smkI + 1 + (F - (smkI + 1))) ≤ F :=
    max_le (by linarith) (by omega)
  refine ⟨(smkI + 1) + (tl + 2), htot_le, ?_⟩
  rw [stageLookupProg]
  exact evalWordProg_comp hinit (evalWordProg_comp (F := F - (smkI + 1)) hl htl hcb1) hcb2

/-- Boolean XOR combinator for pure `WordProg`s: outputs `[xor (toBool y₁) (toBool y₂)]`. -/
def xorBitProg (p₁ p₂ : WordProg) : WordProg :=
  .branch p₁
    (.branch p₂ (.const [false]) (.const [false]) (.const [true]))
    (.branch p₂ (.const [false]) (.const [false]) (.const [true]))
    (.branch p₂ (.const [true]) (.const [true]) (.const [false]))

/-- Exact evaluation of `xorBitProg`. -/
theorem evalWordProg_xorBitProg {p₁ p₂ : WordProg} {x y₁ y₂ : Word} {f₁ f₂ s₁ s₂ F : Nat}
    (h₁ : evalWordProg f₁ p₁ x = some (y₁, s₁))
    (h₂ : evalWordProg f₂ p₂ x = some (y₂, s₂))
    (hF : max f₁ (max (f₂ + s₁ + 1) (s₁ + s₂ + 4)) ≤ F) :
    evalWordProg F (xorBitProg p₁ p₂) x = some ([xor (toBool y₁) (toBool y₂)], s₁ + s₂ + 4) := by
  have heq : embedProg (xorBitProg p₁ p₂) = xorBoolOracle (embedProg p₁) (embedProg p₂) := rfl
  unfold evalWordProg at h₁ h₂ ⊢
  rw [heq]
  exact evalOracleProg_xorBool h₁ h₂ hF

/-- Recursive tail-call selector for `ly90EOracleDispatchProg` when `b = false`,
`q ≠ false :: w`, `q ≠ true :: w`, and `q.length < (false :: w).length`. -/
def ly90EOracleRecProg : WordProg :=
  let acc2 : WordProg := .pairL (.pairL .id)
  let out : WordProg := .pairR (.tail (.pairR .id))
  let q : WordProg := .tail (.tail out)
  let xorNegB0 : WordProg := .cons false (xorBitProg (notBoolProg out) acc2)
  .branch out
    (.branch (.tail out) xorNegB0 xorNegB0 (.cons true (mkPairProg (notBoolProg acc2) q)))
    (.branch (.tail out) xorNegB0 xorNegB0 (.cons true (mkPairProg (notBoolProg acc2) q)))
    (.branch (.tail out) (.cons true (mkPairProg acc2 q))
      (.cons true (mkPairProg acc2 q)) xorNegB0)

/-- Length guard deciding whether to recurse on `q` or return `xor acc (!b₀)`. -/
def ly90EOracleLenCheckProg : WordProg :=
  let acc2 : WordProg := .pairL (.pairL .id)
  let cur2 : WordProg := .pairR (.pairL .id)
  let out : WordProg := .pairR (.tail (.pairR .id))
  let q : WordProg := .tail (.tail out)
  let xorNegB0 : WordProg := .cons false (xorBitProg (notBoolProg out) acc2)
  .branch (.comp (mkPairProg (.comp q toUnaryLenProg) (.comp cur2 toUnaryLenProg)) ltUnaryProg)
    xorNegB0 xorNegB0 ly90EOracleRecProg

/-- Main case dispatch when `simRes = true :: encPair (unary ts) (b₀ :: b₁ :: q)`. -/
def ly90EOracleMainCaseProg : WordProg :=
  let acc2 : WordProg := .pairL (.pairL .id)
  let cur2 : WordProg := .pairR (.pairL .id)
  let w2 : WordProg := .tail cur2
  let out : WordProg := .pairR (.tail (.pairR .id))
  let q : WordProg := .tail (.tail out)
  let xorNegB0 : WordProg := .cons false (xorBitProg (notBoolProg out) acc2)
  let keepAcc : WordProg := .cons false acc2
  let notSelf : WordProg :=
    .branch (.eq q (.cons true w2))
      (.branch cur2 keepAcc ly90EOracleLenCheckProg keepAcc)
      (.branch cur2 keepAcc ly90EOracleLenCheckProg keepAcc)
      (.branch cur2 keepAcc xorNegB0 keepAcc)
  .branch (.eq q (.cons false w2)) notSelf notSelf (.branch cur2 keepAcc keepAcc xorNegB0)

/-- Inner dispatch combinator for `ly90EOracleStepProg` operating on
`s₂ = encPair (encPair [acc] cur) simRes`. -/
def ly90EOracleDispatchProg : WordProg :=
  let acc2 : WordProg := .pairL (.pairL .id)
  let cur2 : WordProg := .pairR (.pairL .id)
  let sim2 : WordProg := .pairR .id
  let out : WordProg := .pairR (.tail sim2)
  let fallback : WordProg := .cons false (.branch cur2 acc2 (notBoolProg acc2) acc2)
  let nonEmptyOut : WordProg :=
    .branch (.tail out) fallback ly90EOracleMainCaseProg ly90EOracleMainCaseProg
  .branch sim2 fallback fallback (.branch out fallback nonEmptyOut nonEmptyOut)

/-- Non-empty-word branch of `ly90EOracleStepProg` operating on `st = encPair [acc] (b :: w)`. -/
def ly90EOracleNonEmptyProg : WordProg :=
  let st : WordProg := .pairL .id
  let w : WordProg := .tail (.pairR st)
  let stageInfo : WordProg := .pairR .id
  let simRes : WordProg := .sim (.pairL stageInfo) w (.comp w pow2UnaryProg)
  .comp (mkPairProg .id (.comp (.tail (.pairR .id)) stageLookupProg))
    (.branch (.eq w (.pairR stageInfo))
      (.cons false (.pairL st))
      (.cons false (.pairL st))
      (.comp (mkPairProg st simRes) ly90EOracleDispatchProg))

/-- Tail-recursive loop body computing `ly90EOracle` on `true :: encPair [acc] cur`. -/
def ly90EOracleStepProg : WordProg :=
  .comp (.tail .id)
    (.branch (.pairR .id)
      (.cons false (.pairL .id))
      ly90EOracleNonEmptyProg
      ly90EOracleNonEmptyProg)

/-- Concrete `WordProg` deciding `ly90EOracle` in `InE` time (`O(2^(4 * n))`). -/
def ly90EOracleProg : WordProg :=
  .comp (.cons true (mkPairProg (.const [false]) .id))
    (.comp (.iter ly90EOracleStepProg) (.tail .id))

/-- Auxiliary 2-bit truth-table recursion output for `ly90EOracleStepProg`. -/
def ly90RecOut (acc b₀ b₁ : Bool) (q : Word) : Word :=
  match b₀, b₁ with
  | false, false => false :: [xor true acc]
  | false, true => true :: encPair [!acc] q
  | true, false => true :: encPair [acc] q
  | true, true => false :: [xor false acc]

/-- Expected one-step transition of `ly90EOracleStepProg` on `(acc, cur)`. -/
def ly90EStepSpec (acc : Bool) (cur : Word) : Word :=
  match cur with
  | [] => false :: [acc]
  | b :: w =>
      let s := findStage w.length
      if w = diagWord s then
        let e := (diagPair s).1
        match evalWordProg (2 ^ w.length) (decodeProg e) w with
        | some (b₀ :: b₁ :: q, _) =>
            if q = false :: w then
              if b then false :: [xor (!b₀) acc] else false :: [acc]
            else if q = true :: w then
              if b then false :: [acc] else false :: [xor (!b₀) acc]
            else if b then
              false :: [acc]
            else if q.length < (b :: w).length then
              ly90RecOut acc b₀ b₁ q
            else
              false :: [xor (!b₀) acc]
        | _ => false :: [if b then acc else !acc]
      else
        false :: [acc]

private theorem evalWordProg_ly90EOracleLenCheck (acc b₀ b₁ : Bool) (w q : Word) (ts : Nat)
    (hts : ts ≤ 2 ^ w.length) (hq_len : q.length ≤ w.length + 2 ^ w.length)
    {Flc : Nat} (hFlc_ge : 1300 * 2 ^ (2 * w.length) + 2500 ≤ Flc) :
    let cur := false :: w
    let st := encPair [acc] cur
    let rest := encPair (unary ts) (b₀ :: b₁ :: q)
    let s2 := encPair st (true :: rest)
    ∃ tlc, tlc ≤ 1300 * 2 ^ (2 * w.length) + 2500 ∧
      evalWordProg Flc ly90EOracleLenCheckProg s2 =
        some (if q.length < (false :: w).length then
          ly90RecOut acc b₀ b₁ q
        else false :: [xor (!b₀) acc], tlc) := by
  intro cur st rest s2
  have h1w : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ 2 (by decide)
  have h2w : w.length ≤ 2 ^ w.length := Nat.lt_two_pow_self.le
  have h2sq : 2 ^ w.length ≤ 2 ^ (2 * w.length) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2sq_eq : 2 ^ (2 * w.length) = 2 ^ w.length * 2 ^ w.length := by rw [Nat.two_mul, Nat.pow_add]
  have hst_len : st.length = 4 + w.length := by simp [st, cur]; omega
  have hrest_len : rest.length ≤ 4 * 2 ^ w.length + 2 * w.length + 20 := by
    simp only [rest, encPair_length, unary_length, List.length_cons]; omega
  have hs2_le : s2.length ≤ 4 * 2 ^ w.length + 4 * w.length + 30 := by
    simp only [s2, encPair_length, List.length_cons]; omega
  have hpL : evalWordProg (s2.length + 2) (.pairL .id) s2 = some (st, s2.length + 2) := by
    have h := evalWordProg_pairL (F := s2.length + 2) (evalWordProg_id (F := 1) s2 (le_refl 1)) (by omega)
    rw [show 1 + s2.length + 1 = s2.length + 2 by omega] at h
    simpa only [s2, pairLeft_encPair] using h
  have hpR : evalWordProg (s2.length + 2) (.pairR .id) s2 = some (true :: rest, s2.length + 2) := by
    have h := evalWordProg_pairR (F := s2.length + 2) (evalWordProg_id (F := 1) s2 (le_refl 1)) (by omega)
    rw [show 1 + s2.length + 1 = s2.length + 2 by omega] at h
    simpa only [s2, pairRight_encPair] using h
  have hacc : evalWordProg (s2.length + st.length + 3) (.pairL (.pairL .id)) s2 =
      some ([acc], s2.length + st.length + 3) := by
    have h := evalWordProg_pairL (F := s2.length + st.length + 3) hpL (by omega)
    rw [show s2.length + 2 + st.length + 1 = s2.length + st.length + 3 by omega] at h
    simpa only [st, pairLeft_encPair] using h
  have hcur : evalWordProg (s2.length + st.length + 3) (.pairR (.pairL .id)) s2 =
      some (cur, s2.length + st.length + 3) := by
    have h := evalWordProg_pairR (F := s2.length + st.length + 3) hpL (by omega)
    rw [show s2.length + 2 + st.length + 1 = s2.length + st.length + 3 by omega] at h
    simpa only [st, pairRight_encPair] using h
  have hnotAcc : evalWordProg (s2.length + st.length + 6)
      (notBoolProg (.pairL (.pairL .id))) s2 = some ([!acc], s2.length + st.length + 6) := by
    have h := evalWordProg_notBoolProg (F := s2.length + st.length + 6) hacc (by omega)
    rw [show s2.length + st.length + 3 + 3 = s2.length + st.length + 6 by omega] at h
    have htb : (!toBool [acc]) = !acc := by cases acc <;> rfl
    rw [htb] at h; exact h
  have htlSim : evalWordProg (s2.length + 3) (.tail (.pairR .id)) s2 = some (rest, s2.length + 3) := by
    have h := evalWordProg_tail (F := s2.length + 3) hpR (by omega)
    simpa only [List.tail_cons] using h
  have hout_ev : evalWordProg (s2.length + rest.length + 4) (.pairR (.tail (.pairR .id))) s2 =
      some (b₀ :: b₁ :: q, s2.length + rest.length + 4) := by
    have h := evalWordProg_pairR (F := s2.length + rest.length + 4) htlSim (by omega)
    rw [show s2.length + 3 + rest.length + 1 = s2.length + rest.length + 4 by omega] at h
    simpa only [rest, pairRight_encPair] using h
  have htlOut : evalWordProg (s2.length + rest.length + 5) (.tail (.pairR (.tail (.pairR .id)))) s2 =
      some (b₁ :: q, s2.length + rest.length + 5) := by
    have h := evalWordProg_tail (F := s2.length + rest.length + 5) hout_ev (by omega)
    simpa only [List.tail_cons] using h
  have hq_ev : evalWordProg (s2.length + rest.length + 6)
      (.tail (.tail (.pairR (.tail (.pairR .id))))) s2 =
      some (q, s2.length + rest.length + 6) := by
    have h := evalWordProg_tail (F := s2.length + rest.length + 6) htlOut (by omega)
    simpa only [List.tail_cons] using h
  have hnegB0 : evalWordProg (s2.length + rest.length + 7)
      (notBoolProg (.pairR (.tail (.pairR .id)))) s2 =
      some ([!b₀], s2.length + rest.length + 7) := by
    have h := evalWordProg_notBoolProg (F := s2.length + rest.length + 7) hout_ev (by omega)
    rw [show s2.length + rest.length + 4 + 3 = s2.length + rest.length + 7 by omega] at h
    have htb : (!toBool (b₀ :: b₁ :: q)) = !b₀ := by cases b₀ <;> rfl
    rw [htb] at h; exact h
  set Fxor := (s2.length + rest.length + 7) + (s2.length + st.length + 3) + 4
  have hFxor_le : Fxor ≤ 15 * 2 ^ w.length + 15 * w.length + 120 := by
    dsimp only [Fxor]; omega
  have hxorB : evalWordProg Fxor
      (xorBitProg (notBoolProg (.pairR (.tail (.pairR .id)))) (.pairL (.pairL .id))) s2 =
      some ([xor (!b₀) acc], Fxor) := by
    have h := evalWordProg_xorBitProg (F := Fxor) hnegB0 hacc (by omega)
    have htb : xor (toBool [!b₀]) (toBool [acc]) = xor (!b₀) acc := by
      cases b₀ <;> cases acc <;> rfl
    simpa only [htb] using h
  have hxorNegB0 : evalWordProg (Fxor + 1)
      (.cons false (xorBitProg (notBoolProg (.pairR (.tail (.pairR .id))))
        (.pairL (.pairL .id)))) s2 = some (false :: [xor (!b₀) acc], Fxor + 1) :=
    evalWordProg_cons false hxorB (by omega)
  have htuQ : evalWordProg ((s2.length + rest.length + 6) + (2 * q.length + 5))
      (.comp (.tail (.tail (.pairR (.tail (.pairR .id))))) toUnaryLenProg) s2 =
      some (natToUnary q.length, (s2.length + rest.length + 6) + (2 * q.length + 5)) :=
    evalWordProg_comp hq_ev (evalWordProg_toUnaryLenProg q (le_refl _)) (by omega)
  have htuC : evalWordProg ((s2.length + st.length + 3) + (2 * cur.length + 5))
      (.comp (.pairR (.pairL .id)) toUnaryLenProg) s2 =
      some (natToUnary cur.length, (s2.length + st.length + 3) + (2 * cur.length + 5)) :=
    evalWordProg_comp hcur (evalWordProg_toUnaryLenProg cur (le_refl _)) (by omega)
  set FmkL := 2 * ((s2.length + rest.length + 6) + (2 * q.length + 5)) +
    ((s2.length + st.length + 3) + (2 * cur.length + 5)) +
    5 * (natToUnary q.length).length + (natToUnary cur.length).length + 5
  obtain ⟨smkL, hsmkL, hmkL⟩ := evalWordProg_mkPairProg htuQ htuC (F := FmkL) (le_refl _)
  have hFmkL_le : FmkL ≤ 50 * 2 ^ w.length + 50 * w.length + 300 := by
    dsimp only [FmkL]; simp only [natToUnary_length, cur, List.length_cons]; omega
  have hlt_b : 40 * (q.length + 1) * (q.length + cur.length + 2) ≤
      1000 * 2 ^ (2 * w.length) + 1200 := by
    have hq1 : q.length + 1 ≤ 2 * 2 ^ w.length + 1 := by omega
    have hqc : q.length + cur.length + 2 ≤ 3 * 2 ^ w.length + 3 := by
      simp only [cur, List.length_cons]; omega
    have hprod := Nat.mul_le_mul hq1 hqc
    nlinarith
  obtain ⟨slt, hslt, hlt⟩ := evalWordProg_ltUnaryProg q.length cur.length
    (F := 40 * (q.length + 1) * (q.length + cur.length + 2)) (le_refl _)
  set Fcond := max FmkL (smkL + 40 * (q.length + 1) * (q.length + cur.length + 2))
  have hcond : evalWordProg Fcond
      (.comp (mkPairProg (.comp (.tail (.tail (.pairR (.tail (.pairR .id)))))
        toUnaryLenProg) (.comp (.pairR (.pairL .id)) toUnaryLenProg)) ltUnaryProg) s2 =
      some ([decide (q.length < cur.length)], smkL + slt) :=
    evalWordProg_comp hmkL hlt (le_refl _)
  have hFcond_le : Fcond ≤ 1100 * 2 ^ (2 * w.length) + 1600 := by
    dsimp only [Fcond]; omega
  by_cases hqlt : q.length < (false :: w).length
  · have hqlt' : q.length < cur.length := hqlt
    rw [decide_eq_true hqlt'] at hcond
    simp only [hqlt, ↓reduceIte]
    set Frec := Flc - (smkL + slt) - 1
    have hFrec_ge : 150 * 2 ^ (2 * w.length) + 800 ≤ Frec := by omega
    have hrec : ∃ trec, trec ≤ 150 * 2 ^ (2 * w.length) + 800 ∧
        evalWordProg Frec ly90EOracleRecProg s2 =
          some (ly90RecOut acc b₀ b₁ q, trec) := by
      cases b₀ with
      | false =>
          cases b₁ with
          | false =>
              refine ⟨(s2.length + rest.length + 4) +
                  ((s2.length + rest.length + 5) + (Fxor + 1) + 1) + 1, by omega, ?_⟩
              rw [ly90EOracleRecProg, ly90RecOut]
              exact evalWordProg_branch_false hout_ev
                (evalWordProg_branch_false
                  (F := Frec - (s2.length + rest.length + 4) - 1)
                  htlOut hxorNegB0 (by omega)) (by omega)
          | true =>
              set FmkN := 2 * (s2.length + st.length + 6) +
                (s2.length + rest.length + 6) + 5 * ([!acc] : Word).length + q.length + 5
              obtain ⟨smkN, hsmkN, hmkN⟩ := evalWordProg_mkPairProg hnotAcc hq_ev
                (F := FmkN) (le_refl _)
              have hFmkN_le : FmkN ≤ 40 * 2 ^ w.length + 40 * w.length + 200 := by
                dsimp only [FmkN]; simp only [List.length_singleton]; omega
              have hcN := evalWordProg_cons (F := FmkN + 1) true hmkN (by omega)
              refine ⟨(s2.length + rest.length + 4) +
                  ((s2.length + rest.length + 5) + (smkN + 1) + 1) + 1, by omega, ?_⟩
              rw [ly90EOracleRecProg, ly90RecOut]
              exact evalWordProg_branch_false hout_ev
                (evalWordProg_branch_true
                  (F := Frec - (s2.length + rest.length + 4) - 1)
                  htlOut hcN (by omega)) (by omega)
      | true =>
          cases b₁ with
          | false =>
              set FmkK := 2 * (s2.length + st.length + 3) +
                (s2.length + rest.length + 6) + 5 * ([acc] : Word).length + q.length + 5
              obtain ⟨smkK, hsmkK, hmkK⟩ := evalWordProg_mkPairProg hacc hq_ev
                (F := FmkK) (le_refl _)
              have hFmkK_le : FmkK ≤ 40 * 2 ^ w.length + 40 * w.length + 200 := by
                dsimp only [FmkK]; simp only [List.length_singleton]; omega
              have hcK := evalWordProg_cons (F := FmkK + 1) true hmkK (by omega)
              refine ⟨(s2.length + rest.length + 4) +
                  ((s2.length + rest.length + 5) + (smkK + 1) + 1) + 1, by omega, ?_⟩
              rw [ly90EOracleRecProg, ly90RecOut]
              exact evalWordProg_branch_true hout_ev
                (evalWordProg_branch_false
                  (F := Frec - (s2.length + rest.length + 4) - 1)
                  htlOut hcK (by omega)) (by omega)
          | true =>
              refine ⟨(s2.length + rest.length + 4) +
                  ((s2.length + rest.length + 5) + (Fxor + 1) + 1) + 1, by omega, ?_⟩
              rw [ly90EOracleRecProg, ly90RecOut]
              exact evalWordProg_branch_true hout_ev
                (evalWordProg_branch_true
                  (F := Frec - (s2.length + rest.length + 4) - 1)
                  htlOut hxorNegB0 (by omega)) (by omega)
    obtain ⟨trec, htrec, hrec_ev⟩ := hrec
    have hcond_le : smkL + slt ≤ Fcond := evalWordProg_steps_le hcond
    refine ⟨(smkL + slt) + trec + 1, by omega, ?_⟩
    rw [ly90EOracleLenCheckProg]
    exact evalWordProg_branch_true (F := Flc) (fb := Frec) hcond hrec_ev
      (by dsimp only [Frec]; omega)
  · have hqlt' : ¬ q.length < cur.length := hqlt
    rw [decide_eq_false hqlt'] at hcond
    simp only [hqlt, ↓reduceIte]
    refine ⟨(smkL + slt) + (Fxor + 1) + 1, by omega, ?_⟩
    rw [ly90EOracleLenCheckProg]
    exact evalWordProg_branch_false (F := Flc) hcond hxorNegB0 (by omega)

private theorem evalWordProg_ly90EOracleDispatch (acc b : Bool) (w simRes : Word)
    (hsim_len : simRes.length ≤ 4 * 2 ^ w.length + 2 * w.length + 20)
    (hsim_spec : simRes = [false] ∨
      ∃ ts out, ts ≤ 2 ^ w.length ∧ out.length ≤ w.length + 2 ^ w.length ∧
        simRes = true :: encPair (unary ts) out)
    {F : Nat} (hF : 1600 * 2 ^ (2 * w.length) + 4000 ≤ F) :
    ∃ t, t ≤ 1600 * 2 ^ (2 * w.length) + 4000 ∧
      evalWordProg F ly90EOracleDispatchProg (encPair (encPair [acc] (b :: w)) simRes) =
        some (match simRes with
          | true :: rest =>
              match pairRight rest with
              | b₀ :: b₁ :: q =>
                  if q = false :: w then
                    if b then false :: [xor (!b₀) acc] else false :: [acc]
                  else if q = true :: w then
                    if b then false :: [acc] else false :: [xor (!b₀) acc]
                  else if b then
                    false :: [acc]
                  else if q.length < (b :: w).length then
                    ly90RecOut acc b₀ b₁ q
                  else
                    false :: [xor (!b₀) acc]
              | _ => false :: [if b then acc else !acc]
          | _ => false :: [if b then acc else !acc], t) := by
  have h1w : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ 2 (by decide)
  have h2w : w.length ≤ 2 ^ w.length := Nat.lt_two_pow_self.le
  have h2sq : 2 ^ w.length ≤ 2 ^ (2 * w.length) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2sq_eq : 2 ^ (2 * w.length) = 2 ^ w.length * 2 ^ w.length := by rw [Nat.two_mul, Nat.pow_add]
  set cur := b :: w
  set st := encPair [acc] cur
  set s2 := encPair st simRes
  have hst_len : st.length = 4 + w.length := by simp [st, cur]; omega
  have hs2_len : s2.length = 2 * st.length + 1 + simRes.length := by simp [s2]
  have hs2_le : s2.length ≤ 4 * 2 ^ w.length + 4 * w.length + 30 := by omega
  have hpL : evalWordProg (s2.length + 2) (.pairL .id) s2 = some (st, s2.length + 2) := by
    have h := evalWordProg_pairL (F := s2.length + 2) (evalWordProg_id (F := 1) s2 (le_refl 1)) (by omega)
    rw [show 1 + s2.length + 1 = s2.length + 2 by omega] at h
    simpa only [s2, pairLeft_encPair] using h
  have hpR : evalWordProg (s2.length + 2) (.pairR .id) s2 = some (simRes, s2.length + 2) := by
    have h := evalWordProg_pairR (F := s2.length + 2) (evalWordProg_id (F := 1) s2 (le_refl 1)) (by omega)
    rw [show 1 + s2.length + 1 = s2.length + 2 by omega] at h
    simpa only [s2, pairRight_encPair] using h
  have hacc : evalWordProg (s2.length + st.length + 3) (.pairL (.pairL .id)) s2 =
      some ([acc], s2.length + st.length + 3) := by
    have h := evalWordProg_pairL (F := s2.length + st.length + 3) hpL (by omega)
    rw [show s2.length + 2 + st.length + 1 = s2.length + st.length + 3 by omega] at h
    simpa only [st, pairLeft_encPair] using h
  have hcur : evalWordProg (s2.length + st.length + 3) (.pairR (.pairL .id)) s2 =
      some (cur, s2.length + st.length + 3) := by
    have h := evalWordProg_pairR (F := s2.length + st.length + 3) hpL (by omega)
    rw [show s2.length + 2 + st.length + 1 = s2.length + st.length + 3 by omega] at h
    simpa only [st, pairRight_encPair] using h
  have hw2 : evalWordProg (s2.length + st.length + 4) (.tail (.pairR (.pairL .id))) s2 =
      some (w, s2.length + st.length + 4) := by
    have h := evalWordProg_tail (F := s2.length + st.length + 4) hcur (by omega)
    simpa only [cur, List.tail_cons] using h
  have hnotAcc : evalWordProg (s2.length + st.length + 6)
      (notBoolProg (.pairL (.pairL .id))) s2 = some ([!acc], s2.length + st.length + 6) := by
    have h := evalWordProg_notBoolProg (F := s2.length + st.length + 6) hacc (by omega)
    rw [show s2.length + st.length + 3 + 3 = s2.length + st.length + 6 by omega] at h
    have htb : (!toBool [acc]) = !acc := by cases acc <;> rfl
    rw [htb] at h; exact h
  have hkeep : evalWordProg (s2.length + st.length + 4) (.cons false (.pairL (.pairL .id))) s2 =
      some (false :: [acc], s2.length + st.length + 4) :=
    evalWordProg_cons false hacc (by omega)
  have hfb : ∀ M, 3 * s2.length + 3 * st.length + 20 ≤ M →
      ∃ tf, tf ≤ 3 * s2.length + 3 * st.length + 20 ∧
        evalWordProg M (.cons false (.branch (.pairR (.pairL .id)) (.pairL (.pairL .id))
          (notBoolProg (.pairL (.pairL .id))) (.pairL (.pairL .id)))) s2 =
          some (false :: [if b then acc else !acc], tf) := by
    intro M hM
    cases b with
    | false =>
        refine ⟨(s2.length + st.length + 3) + (s2.length + st.length + 6) + 1 + 1, by omega, ?_⟩
        exact evalWordProg_cons false
          (evalWordProg_branch_false (F := M - 1) hcur hnotAcc (by omega)) (by omega)
    | true =>
        refine ⟨(s2.length + st.length + 3) + (s2.length + st.length + 3) + 1 + 1, by omega, ?_⟩
        exact evalWordProg_cons false
          (evalWordProg_branch_true (F := M - 1) hcur hacc (by omega)) (by omega)
  rcases hsim_spec with rfl | ⟨ts, out, hts, hout, rfl⟩
  · obtain ⟨tf, htf, hfb_ev⟩ := hfb (F - (s2.length + 2) - 1) (by omega)
    refine ⟨(s2.length + 2) + tf + 1, by omega, ?_⟩
    rw [ly90EOracleDispatchProg]
    exact evalWordProg_branch_false hpR hfb_ev (by omega)
  · set rest := encPair (unary ts) out
    have hrest_len : rest.length ≤ 4 * 2 ^ w.length + 2 * w.length + 20 := by
      simp only [List.length_cons] at hsim_len; omega
    have htlSim : evalWordProg (s2.length + 3) (.tail (.pairR .id)) s2 =
        some (rest, s2.length + 3) := by
      have h := evalWordProg_tail (F := s2.length + 3) hpR (by omega)
      simpa only [List.tail_cons] using h
    have hout_ev : evalWordProg (s2.length + rest.length + 4)
        (.pairR (.tail (.pairR .id))) s2 = some (out, s2.length + rest.length + 4) := by
      have h := evalWordProg_pairR (F := s2.length + rest.length + 4) htlSim (by omega)
      rw [show s2.length + 3 + rest.length + 1 = s2.length + rest.length + 4 by omega] at h
      simpa only [rest, pairRight_encPair] using h
    simp only [rest, pairRight_encPair]
    cases hout_c : out with
    | nil =>
        rw [hout_c] at hout_ev
        obtain ⟨tf, htf, hfb_ev⟩ := hfb (F - (s2.length + 2) - 1 - (s2.length + rest.length + 4) - 1) (by omega)
        refine ⟨(s2.length + 2) + ((s2.length + rest.length + 4) + tf + 1) + 1, by omega, ?_⟩
        rw [ly90EOracleDispatchProg]
        exact evalWordProg_branch_true hpR
          (evalWordProg_branch_nil (F := F - (s2.length + 2) - 1) hout_ev hfb_ev (by omega))
          (by omega)
    | cons b₀ tl₁ =>
        rw [hout_c] at hout_ev
        have htlOut : evalWordProg (s2.length + rest.length + 5)
            (.tail (.pairR (.tail (.pairR .id)))) s2 = some (tl₁, s2.length + rest.length + 5) := by
          have h := evalWordProg_tail (F := s2.length + rest.length + 5) hout_ev (by omega)
          simpa only [List.tail_cons] using h
        cases htl1 : tl₁ with
        | nil =>
            rw [htl1] at htlOut
            obtain ⟨tf, htf, hfb_ev⟩ := hfb
              (F - (s2.length + 2) - 1 - (s2.length + rest.length + 4) - 1 -
                (s2.length + rest.length + 5) - 1) (by omega)
            have hbr2 : evalWordProg (F - (s2.length + 2) - 1 - (s2.length + rest.length + 4) - 1)
                (.branch (.tail (.pairR (.tail (.pairR .id))))
                  (.cons false (.branch (.pairR (.pairL .id)) (.pairL (.pairL .id))
                    (notBoolProg (.pairL (.pairL .id))) (.pairL (.pairL .id))))
                  ly90EOracleMainCaseProg ly90EOracleMainCaseProg) s2 =
                some (false :: [if b then acc else !acc],
                  (s2.length + rest.length + 5) + tf + 1) :=
              evalWordProg_branch_nil htlOut hfb_ev (by omega)
            have hbr1 : evalWordProg (F - (s2.length + 2) - 1)
                (.branch (.pairR (.tail (.pairR .id)))
                  (.cons false (.branch (.pairR (.pairL .id)) (.pairL (.pairL .id))
                    (notBoolProg (.pairL (.pairL .id))) (.pairL (.pairL .id))))
                  (.branch (.tail (.pairR (.tail (.pairR .id))))
                    (.cons false (.branch (.pairR (.pairL .id)) (.pairL (.pairL .id))
                      (notBoolProg (.pairL (.pairL .id))) (.pairL (.pairL .id))))
                    ly90EOracleMainCaseProg ly90EOracleMainCaseProg)
                  (.branch (.tail (.pairR (.tail (.pairR .id))))
                    (.cons false (.branch (.pairR (.pairL .id)) (.pairL (.pairL .id))
                      (notBoolProg (.pairL (.pairL .id))) (.pairL (.pairL .id))))
                    ly90EOracleMainCaseProg ly90EOracleMainCaseProg)) s2 =
                some (false :: [if b then acc else !acc],
                  (s2.length + rest.length + 4) + ((s2.length + rest.length + 5) + tf + 1) + 1) := by
              cases b₀ with
              | false => exact evalWordProg_branch_false hout_ev hbr2 (by omega)
              | true => exact evalWordProg_branch_true hout_ev hbr2 (by omega)
            refine ⟨(s2.length + 2) + ((s2.length + rest.length + 4) +
                ((s2.length + rest.length + 5) + tf + 1) + 1) + 1, by omega, ?_⟩
            rw [ly90EOracleDispatchProg]
            exact evalWordProg_branch_true hpR hbr1 (by omega)
        | cons b₁ q =>
            rw [htl1] at htlOut
            rw [hout_c, htl1] at hout
            have hq_len : q.length ≤ w.length + 2 ^ w.length := by
              simp only [List.length_cons] at hout; omega
            have hq_ev : evalWordProg (s2.length + rest.length + 6)
                (.tail (.tail (.pairR (.tail (.pairR .id))))) s2 =
                some (q, s2.length + rest.length + 6) := by
              have h := evalWordProg_tail (F := s2.length + rest.length + 6) htlOut (by omega)
              simpa only [List.tail_cons] using h
            have hnegB0 : evalWordProg (s2.length + rest.length + 7)
                (notBoolProg (.pairR (.tail (.pairR .id)))) s2 =
                some ([!b₀], s2.length + rest.length + 7) := by
              have h := evalWordProg_notBoolProg (F := s2.length + rest.length + 7) hout_ev (by omega)
              rw [show s2.length + rest.length + 4 + 3 = s2.length + rest.length + 7 by omega] at h
              have htb : (!toBool (b₀ :: tl₁)) = !b₀ := by cases b₀ <;> rfl
              rw [htb] at h; exact h
            set Fxor := (s2.length + rest.length + 7) + (s2.length + st.length + 3) + 4
            have hxorB : evalWordProg Fxor
                (xorBitProg (notBoolProg (.pairR (.tail (.pairR .id)))) (.pairL (.pairL .id))) s2 =
                some ([xor (!b₀) acc], Fxor) := by
              have h := evalWordProg_xorBitProg (F := Fxor) hnegB0 hacc (by omega)
              have htb : xor (toBool [!b₀]) (toBool [acc]) = xor (!b₀) acc := by
                cases b₀ <;> cases acc <;> rfl
              simpa only [htb] using h
            have hxorNegB0 : evalWordProg (Fxor + 1)
                (.cons false (xorBitProg (notBoolProg (.pairR (.tail (.pairR .id))))
                  (.pairL (.pairL .id)))) s2 = some (false :: [xor (!b₀) acc], Fxor + 1) :=
              evalWordProg_cons false hxorB (by omega)
            have hcfw : evalWordProg (s2.length + st.length + 5)
                (.cons false (.tail (.pairR (.pairL .id)))) s2 =
                some (false :: w, s2.length + st.length + 5) :=
              evalWordProg_cons false hw2 (by omega)
            have hctw : evalWordProg (s2.length + st.length + 5)
                (.cons true (.tail (.pairR (.pairL .id)))) s2 =
                some (true :: w, s2.length + st.length + 5) :=
              evalWordProg_cons true hw2 (by omega)
            set Feqf := (s2.length + rest.length + 6) + (s2.length + st.length + 5) +
              min q.length (false :: w).length + 1
            have heqf : evalWordProg Feqf
                (.eq (.tail (.tail (.pairR (.tail (.pairR .id)))))
                  (.cons false (.tail (.pairR (.pairL .id))))) s2 =
                some ([decide (q = false :: w)], Feqf) :=
              evalWordProg_eq hq_ev hcfw (by omega)
            set Feqt := (s2.length + rest.length + 6) + (s2.length + st.length + 5) +
              min q.length (true :: w).length + 1
            have heqt : evalWordProg Feqt
                (.eq (.tail (.tail (.pairR (.tail (.pairR .id)))))
                  (.cons true (.tail (.pairR (.pairL .id))))) s2 =
                some ([decide (q = true :: w)], Feqt) :=
              evalWordProg_eq hq_ev hctw (by omega)
            have hmin_le : min q.length (w.length + 1) ≤ w.length + 1 := Nat.min_le_right _ _
            have hFxor_le : Fxor ≤ 15 * 2 ^ w.length + 15 * w.length + 120 := by
              dsimp only [Fxor]; omega
            have hFeqf_le : Feqf ≤ 15 * 2 ^ w.length + 15 * w.length + 120 := by
              dsimp only [Feqf]; simp only [List.length_cons]; omega
            have hFeqt_le : Feqt ≤ 15 * 2 ^ w.length + 15 * w.length + 120 := by
              dsimp only [Feqt]; simp only [List.length_cons]; omega
            -- Evaluate `ly90EOracleMainCaseProg`
            set Fm := F - (s2.length + 2) - 1 - (s2.length + rest.length + 4) - 1 -
              (s2.length + rest.length + 5) - 1
            have hFm_ge : 1400 * 2 ^ (2 * w.length) + 3000 ≤ Fm := by omega
            have hmain : ∃ tm, tm ≤ 1400 * 2 ^ (2 * w.length) + 3000 ∧
                evalWordProg Fm ly90EOracleMainCaseProg s2 =
                  some (if q = false :: w then
                      if b then false :: [xor (!b₀) acc] else false :: [acc]
                    else if q = true :: w then
                      if b then false :: [acc] else false :: [xor (!b₀) acc]
                    else if b then
                      false :: [acc]
                    else if q.length < (b :: w).length then
                      ly90RecOut acc b₀ b₁ q
                    else
                      false :: [xor (!b₀) acc], tm) := by
              by_cases hqf : q = false :: w
              · rw [decide_eq_true hqf] at heqf
                simp only [hqf, ↓reduceIte]
                cases b with
                | false =>
                    refine ⟨Feqf + ((s2.length + st.length + 3) + (s2.length + st.length + 4) + 1) + 1,
                      by omega, ?_⟩
                    rw [ly90EOracleMainCaseProg]
                    exact evalWordProg_branch_true heqf
                      (evalWordProg_branch_false (F := Fm - Feqf - 1) hcur hkeep (by omega))
                      (by omega)
                | true =>
                    refine ⟨Feqf + ((s2.length + st.length + 3) + (Fxor + 1) + 1) + 1, by omega, ?_⟩
                    rw [ly90EOracleMainCaseProg]
                    exact evalWordProg_branch_true heqf
                      (evalWordProg_branch_true (F := Fm - Feqf - 1) hcur hxorNegB0 (by omega))
                      (by omega)
              · rw [decide_eq_false hqf] at heqf
                simp only [hqf, ↓reduceIte]
                by_cases hqt : q = true :: w
                · rw [decide_eq_true hqt] at heqt
                  simp only [hqt, ↓reduceIte]
                  cases b with
                  | false =>
                      refine ⟨Feqf + (Feqt + ((s2.length + st.length + 3) + (Fxor + 1) + 1) + 1) + 1,
                        by omega, ?_⟩
                      rw [ly90EOracleMainCaseProg]
                      exact evalWordProg_branch_false heqf
                        (evalWordProg_branch_true (F := Fm - Feqf - 1) heqt
                          (evalWordProg_branch_false (F := Fm - Feqf - 1 - Feqt - 1)
                            hcur hxorNegB0 (by omega)) (by omega)) (by omega)
                  | true =>
                      refine ⟨Feqf + (Feqt + ((s2.length + st.length + 3) +
                          (s2.length + st.length + 4) + 1) + 1) + 1, by omega, ?_⟩
                      rw [ly90EOracleMainCaseProg]
                      exact evalWordProg_branch_false heqf
                        (evalWordProg_branch_true (F := Fm - Feqf - 1) heqt
                          (evalWordProg_branch_true (F := Fm - Feqf - 1 - Feqt - 1)
                            hcur hkeep (by omega)) (by omega)) (by omega)
                · rw [decide_eq_false hqt] at heqt
                  simp only [hqt, ↓reduceIte]
                  cases b with
                  | true =>
                      refine ⟨Feqf + (Feqt + ((s2.length + st.length + 3) +
                          (s2.length + st.length + 4) + 1) + 1) + 1, by omega, ?_⟩
                      rw [ly90EOracleMainCaseProg]
                      exact evalWordProg_branch_false heqf
                        (evalWordProg_branch_false (F := Fm - Feqf - 1) heqt
                          (evalWordProg_branch_true (F := Fm - Feqf - 1 - Feqt - 1)
                            hcur hkeep (by omega)) (by omega)) (by omega)
                  | false =>
                      -- Evaluate `ly90EOracleLenCheckProg`
                      set Flc := Fm - Feqf - 1 - Feqt - 1 - (s2.length + st.length + 3) - 1
                      have hFlc_ge : 1300 * 2 ^ (2 * w.length) + 2500 ≤ Flc := by omega
                      have hlc : ∃ tlc, tlc ≤ 1300 * 2 ^ (2 * w.length) + 2500 ∧
                          evalWordProg Flc ly90EOracleLenCheckProg s2 =
                            some (if q.length < (false :: w).length then
                              ly90RecOut acc b₀ b₁ q
                            else false :: [xor (!b₀) acc], tlc) := by
                        have h := evalWordProg_ly90EOracleLenCheck acc b₀ b₁ w q ts hts hq_len hFlc_ge
                        simpa only [s2, st, cur, rest, hout_c, htl1] using h
                      obtain ⟨tlc, htlc, hlc_ev⟩ := hlc
                      have hb3 : max (s2.length + st.length + 3)
                          ((s2.length + st.length + 3) + Flc + 1) ≤ Fm - Feqf - 1 - Feqt - 1 := by
                        dsimp only [Flc]; clear * - hFm_ge hFeqf_le hFeqt_le hs2_le hst_len h2w h2sq; omega
                      have hb2 : max Feqt (Feqt + (Fm - Feqf - 1 - Feqt - 1) + 1) ≤ Fm - Feqf - 1 := by
                        clear * - hFm_ge hFeqf_le hFeqt_le h2w h2sq; omega
                      have hb1 : max Feqf (Feqf + (Fm - Feqf - 1) + 1) ≤ Fm := by
                        clear * - hFm_ge hFeqf_le h2w h2sq; omega
                      refine ⟨Feqf + (Feqt + ((s2.length + st.length + 3) + tlc + 1) + 1) + 1, by omega, ?_⟩
                      rw [ly90EOracleMainCaseProg]
                      exact evalWordProg_branch_false heqf
                        (evalWordProg_branch_false (F := Fm - Feqf - 1) heqt
                          (evalWordProg_branch_false (F := Fm - Feqf - 1 - Feqt - 1)
                            hcur hlc_ev hb3) hb2) hb1
            obtain ⟨tm, htm, hm_ev⟩ := hmain
            set mainOut : Word :=
              if q = false :: w then
                if b then false :: [xor (!b₀) acc] else false :: [acc]
              else if q = true :: w then
                if b then false :: [acc] else false :: [xor (!b₀) acc]
              else if b then
                false :: [acc]
              else if q.length < (b :: w).length then
                ly90RecOut acc b₀ b₁ q
              else
                false :: [xor (!b₀) acc]
            have hbr2 : evalWordProg (F - (s2.length + 2) - 1 - (s2.length + rest.length + 4) - 1)
                (.branch (.tail (.pairR (.tail (.pairR .id))))
                  (.cons false (.branch (.pairR (.pairL .id)) (.pairL (.pairL .id))
                    (notBoolProg (.pairL (.pairL .id))) (.pairL (.pairL .id))))
                  ly90EOracleMainCaseProg ly90EOracleMainCaseProg) s2 =
                some (mainOut, (s2.length + rest.length + 5) + tm + 1) := by
              cases b₁ with
              | false => exact evalWordProg_branch_false htlOut hm_ev (by omega)
              | true => exact evalWordProg_branch_true htlOut hm_ev (by omega)
            have hbr1 : evalWordProg (F - (s2.length + 2) - 1)
                (.branch (.pairR (.tail (.pairR .id)))
                  (.cons false (.branch (.pairR (.pairL .id)) (.pairL (.pairL .id))
                    (notBoolProg (.pairL (.pairL .id))) (.pairL (.pairL .id))))
                  (.branch (.tail (.pairR (.tail (.pairR .id))))
                    (.cons false (.branch (.pairR (.pairL .id)) (.pairL (.pairL .id))
                      (notBoolProg (.pairL (.pairL .id))) (.pairL (.pairL .id))))
                    ly90EOracleMainCaseProg ly90EOracleMainCaseProg)
                  (.branch (.tail (.pairR (.tail (.pairR .id))))
                    (.cons false (.branch (.pairR (.pairL .id)) (.pairL (.pairL .id))
                      (notBoolProg (.pairL (.pairL .id))) (.pairL (.pairL .id))))
                    ly90EOracleMainCaseProg ly90EOracleMainCaseProg)) s2 =
                some (mainOut, (s2.length + rest.length + 4) + ((s2.length + rest.length + 5) + tm + 1) + 1) := by
              cases b₀ with
              | false => exact evalWordProg_branch_false hout_ev hbr2 (by omega)
              | true => exact evalWordProg_branch_true hout_ev hbr2 (by omega)
            refine ⟨(s2.length + 2) + ((s2.length + rest.length + 4) +
                ((s2.length + rest.length + 5) + tm + 1) + 1) + 1, by omega, ?_⟩
            rw [ly90EOracleDispatchProg]
            exact evalWordProg_branch_true hpR hbr1 (by omega)

private theorem evalWordProg_ly90EOracleStep (acc : Bool) (cur : Word) {F : Nat}
    (hF : 12000 * 2 ^ (3 * cur.length) + 16000 ≤ F) :
    ∃ t, t ≤ 12000 * 2 ^ (3 * cur.length) + 16000 ∧
      evalWordProg F ly90EOracleStepProg (true :: encPair [acc] cur) =
        some (ly90EStepSpec acc cur, t) := by
  set st := encPair [acc] cur
  have hst_len : st.length = 3 + cur.length := by simp [st]
  have ht0 : evalWordProg 2 (.tail .id) (true :: st) = some (st, 2) :=
    evalWordProg_tail (evalWordProg_id (F := 1) _ (le_refl 1)) (by decide)
  have hpL : evalWordProg (st.length + 2) (.pairL .id) st = some ([acc], st.length + 2) := by
    have h := evalWordProg_pairL (F := st.length + 2) (evalWordProg_id (F := 1) st (le_refl 1)) (by omega)
    rw [show 1 + st.length + 1 = st.length + 2 by omega] at h
    simpa only [st, pairLeft_encPair] using h
  have hpR : evalWordProg (st.length + 2) (.pairR .id) st = some (cur, st.length + 2) := by
    have h := evalWordProg_pairR (F := st.length + 2) (evalWordProg_id (F := 1) st (le_refl 1)) (by omega)
    rw [show 1 + st.length + 1 = st.length + 2 by omega] at h
    simpa only [st, pairRight_encPair] using h
  cases cur with
  | nil =>
      rw [ly90EStepSpec]
      simp only [List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.mul_one] at hF hst_len
      have hcf := evalWordProg_cons (F := st.length + 3) false hpL (by omega)
      have hbr : evalWordProg (F - 2)
          (.branch (.pairR .id) (.cons false (.pairL .id))
            ly90EOracleNonEmptyProg ly90EOracleNonEmptyProg) st =
          some (false :: [acc], (st.length + 2) + (st.length + 3) + 1) :=
        evalWordProg_branch_nil hpR hcf (by omega)
      refine ⟨2 + ((st.length + 2) + (st.length + 3) + 1), by simp; omega, ?_⟩
      rw [ly90EOracleStepProg]
      exact evalWordProg_comp ht0 hbr (by omega)
  | cons b w =>
      have h2w : w.length ≤ 2 ^ w.length := Nat.lt_two_pow_self.le
      have h1w : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ 2 (by decide)
      have h2sq : 2 ^ w.length ≤ 2 ^ (2 * w.length) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2cb : 2 ^ (2 * w.length) ≤ 2 ^ (3 * w.length) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2cb_s : 2 ^ (3 * w.length) ≤ 2 ^ (3 * (b :: w).length) :=
        Nat.pow_le_pow_right (by decide) (by simp)
      have h2cb_8 : 8 * 2 ^ (3 * w.length) = 2 ^ (3 * (b :: w).length) := by
        simp only [List.length_cons]
        rw [show 3 * (w.length + 1) = 3 * w.length + 3 by omega, Nat.pow_add]; ring
      -- Evaluate `ly90EOracleNonEmptyProg` on `st = encPair [acc] (b :: w)`
      set Fne := F - 2 - (st.length + 2) - 1
      have hFne_ge : 11000 * 2 ^ (3 * (b :: w).length) + 15000 ≤ Fne := by
        have hw3 : w.length ≤ 2 ^ (3 * (w.length + 1)) := by
          have := le_trans (le_trans h2w (le_trans h2sq h2cb)) h2cb_s
          simpa only [List.length_cons] using this
        simp only [List.length_cons] at hst_len hF h2cb_8 ⊢; omega
      have htw : evalWordProg (st.length + 3) (.tail (.pairR .id)) st = some (w, st.length + 3) := by
        have h := evalWordProg_tail (F := st.length + 3) hpR (by omega)
        simpa only [List.tail_cons] using h
      set e := (diagPair (findStage w.length)).1
      set dw := diagWord (findStage w.length)
      set stageInfo := encPair (natToUnary e) dw
      obtain ⟨tsl, htsl, hsl⟩ := evalWordProg_stageLookupProg w
        (F := 8000 * 2 ^ (3 * w.length) + 8000) (le_refl _)
      have hcomp_sl : evalWordProg ((st.length + 3) + (8000 * 2 ^ (3 * w.length) + 8000))
          (.comp (.tail (.pairR .id)) stageLookupProg) st =
          some (stageInfo, (st.length + 3) + tsl) :=
        evalWordProg_comp htw hsl (max_le (Nat.le_add_right _ _) (le_refl _))
      have hdw_len : dw.length ≤ 2 ^ w.length + w.length + 4 := by
        simp only [dw, diagWord, natToUnary_length]
        cases hfs : findStage w.length with
        | zero => rw [diagLen]; omega
        | succ s' =>
            have hlt := (findStage_spec w.length).2 s' (by rw [hfs]; exact Nat.lt_succ_self s')
            rw [diagLen]
            have : 2 ^ diagLen s' ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) (by omega)
            omega
      have he_le : e ≤ w.length := by
        cases hfs : findStage w.length with
        | zero => simp [e, hfs, diagPair]
        | succ s' =>
            have h1 := diagPair_sum_le (s' + 1)
            have h2 := (findStage_spec w.length).2 s' (by rw [hfs]; exact Nat.lt_succ_self s')
            have h3 := diagLen_ge s'
            simp only [e, hfs]; omega
      have hsi_len : stageInfo.length ≤ 2 ^ w.length + 3 * w.length + 5 := by
        simp only [stageInfo, encPair_length, natToUnary_length]; omega
      have hid_st := evalWordProg_id (F := 1) st (le_refl 1)
      set Fmk1 := 2 * 1 + ((st.length + 3) + (8000 * 2 ^ (3 * w.length) + 8000)) +
        5 * st.length + stageInfo.length + 5
      obtain ⟨smk1, hsmk1, hmk1⟩ := evalWordProg_mkPairProg hid_st hcomp_sl (F := Fmk1) (le_refl _)
      set s1 := encPair st stageInfo
      have hs1_len : s1.length ≤ 2 ^ w.length + 5 * w.length + 20 := by
        simp only [s1, encPair_length]; simp only [List.length_cons] at hst_len; omega
      have hFmk1_le : Fmk1 ≤ 9000 * 2 ^ (3 * w.length) + 9000 := by
        dsimp only [Fmk1]; simp only [List.length_cons] at hst_len; omega
      have hne_ev : ∃ tne, tne ≤ 11000 * 2 ^ (3 * (b :: w).length) + 15000 ∧
          evalWordProg Fne ly90EOracleNonEmptyProg st = some (ly90EStepSpec acc (b :: w), tne) := by
        have hs1L : evalWordProg (s1.length + 2) (.pairL .id) s1 = some (st, s1.length + 2) := by
          have h := evalWordProg_pairL (F := s1.length + 2) (evalWordProg_id (F := 1) s1 (le_refl 1)) (by omega)
          rw [show 1 + s1.length + 1 = s1.length + 2 by omega] at h
          simpa only [s1, pairLeft_encPair] using h
        have hs1R : evalWordProg (s1.length + 2) (.pairR .id) s1 = some (stageInfo, s1.length + 2) := by
          have h := evalWordProg_pairR (F := s1.length + 2) (evalWordProg_id (F := 1) s1 (le_refl 1)) (by omega)
          rw [show 1 + s1.length + 1 = s1.length + 2 by omega] at h
          simpa only [s1, pairRight_encPair] using h
        have hs1_acc : evalWordProg (s1.length + st.length + 3) (.pairL (.pairL .id)) s1 =
            some ([acc], s1.length + st.length + 3) := by
          have h := evalWordProg_pairL (F := s1.length + st.length + 3) hs1L (by omega)
          rw [show s1.length + 2 + st.length + 1 = s1.length + st.length + 3 by omega] at h
          simpa only [st, pairLeft_encPair] using h
        have hs1_cur : evalWordProg (s1.length + st.length + 3) (.pairR (.pairL .id)) s1 =
            some (b :: w, s1.length + st.length + 3) := by
          have h := evalWordProg_pairR (F := s1.length + st.length + 3) hs1L (by omega)
          rw [show s1.length + 2 + st.length + 1 = s1.length + st.length + 3 by omega] at h
          simpa only [st, pairRight_encPair] using h
        have hs1_w : evalWordProg (s1.length + st.length + 4) (.tail (.pairR (.pairL .id))) s1 =
            some (w, s1.length + st.length + 4) := by
          have h := evalWordProg_tail (F := s1.length + st.length + 4) hs1_cur (by omega)
          simpa only [List.tail_cons] using h
        have hs1_e : evalWordProg (s1.length + stageInfo.length + 3) (.pairL (.pairR .id)) s1 =
            some (natToUnary e, s1.length + stageInfo.length + 3) := by
          have h := evalWordProg_pairL (F := s1.length + stageInfo.length + 3) hs1R (by omega)
          rw [show s1.length + 2 + stageInfo.length + 1 = s1.length + stageInfo.length + 3 by omega] at h
          simpa only [stageInfo, pairLeft_encPair] using h
        have hs1_dw : evalWordProg (s1.length + stageInfo.length + 3) (.pairR (.pairR .id)) s1 =
            some (dw, s1.length + stageInfo.length + 3) := by
          have h := evalWordProg_pairR (F := s1.length + stageInfo.length + 3) hs1R (by omega)
          rw [show s1.length + 2 + stageInfo.length + 1 = s1.length + stageInfo.length + 3 by omega] at h
          simpa only [stageInfo, pairRight_encPair] using h
        set Feq := (s1.length + st.length + 4) + (s1.length + stageInfo.length + 3) +
          min w.length dw.length + 1
        have heq_ev : evalWordProg Feq
            (.eq (.tail (.pairR (.pairL .id))) (.pairR (.pairR .id))) s1 =
            some ([decide (w = dw)], Feq) :=
          evalWordProg_eq hs1_w hs1_dw (by omega)
        have hFeq_le : Feq ≤ 10 * 2 ^ w.length + 25 * w.length + 80 := by
          have : min w.length dw.length ≤ w.length := Nat.min_le_left _ _
          dsimp only [Feq]; simp only [List.length_cons] at hst_len; omega
        by_cases hwdw : w = dw
        · rw [decide_eq_true hwdw] at heq_ev
          obtain ⟨sp2, hsp2, hp2⟩ := evalWordProg_pow2UnaryProg w
            (F := 140 * 2 ^ (2 * w.length) + 200) (le_refl _)
          have hbud : evalWordProg ((s1.length + st.length + 4) + (140 * 2 ^ (2 * w.length) + 200))
              (.comp (.tail (.pairR (.pairL .id))) pow2UnaryProg) s1 =
              some (natToUnary (2 ^ w.length), (s1.length + st.length + 4) + sp2) :=
            evalWordProg_comp hs1_w hp2 (by omega)
          set Fsim := 200 * 2 ^ (2 * w.length) + 600
          have hsim_ex : ∃ simRes tsim, tsim ≤ Fsim ∧
              simRes.length ≤ 4 * 2 ^ w.length + 2 * w.length + 20 ∧
              evalWordProg Fsim (.sim (.pairL (.pairR .id)) (.tail (.pairR (.pairL .id)))
                (.comp (.tail (.pairR (.pairL .id))) pow2UnaryProg)) s1 = some (simRes, tsim) ∧
              (simRes = [false] ∧ evalWordProg (2 ^ w.length) (decodeProg e) w = none ∨
                ∃ ts out, ts ≤ 2 ^ w.length ∧ out.length ≤ w.length + 2 ^ w.length ∧
                  simRes = true :: encPair (unary ts) out ∧
                  evalWordProg (2 ^ w.length) (decodeProg e) w = some (out, ts)) := by
            cases hS : evalWordProg (2 ^ w.length) (decodeProg e) w with
            | none =>
                have hS' : evalWordProg (natToUnary (2 ^ w.length)).length
                    (decodeProg (natToUnary e).length) w = none := by
                  simpa only [natToUnary_length] using hS
                have hFsim_b : max (s1.length + stageInfo.length + 3)
                    (max ((s1.length + stageInfo.length + 3) + (s1.length + st.length + 4))
                      (max ((s1.length + stageInfo.length + 3) + (s1.length + st.length + 4) +
                          ((s1.length + st.length + 4) + (140 * 2 ^ (2 * w.length) + 200)))
                        ((s1.length + stageInfo.length + 3) + (s1.length + st.length + 4) +
                          ((s1.length + st.length + 4) + sp2) + (natToUnary (2 ^ w.length)).length + 2))) ≤ Fsim := by
                  dsimp only [Fsim]; simp only [natToUnary_length, List.length_cons] at hst_len ⊢; omega
                refine ⟨[false], _, ?_, by simp, evalWordProg_sim_none hs1_e hs1_w hbud hS' hFsim_b,
                  Or.inl ⟨rfl, rfl⟩⟩
                dsimp only [Fsim]; simp only [natToUnary_length, List.length_cons] at hst_len ⊢; omega
            | some rS =>
                obtain ⟨out, ts⟩ := rS
                have hts : ts ≤ 2 ^ w.length := evalWordProg_steps_le hS
                have hout : out.length ≤ w.length + 2 ^ w.length := by
                  have := evalWordProg_output_len_le hS; omega
                have hS' : evalWordProg (natToUnary (2 ^ w.length)).length
                    (decodeProg (natToUnary e).length) w = some (out, ts) := by
                  simpa only [natToUnary_length] using hS
                have hFsim_b : max (s1.length + stageInfo.length + 3)
                    (max ((s1.length + stageInfo.length + 3) + (s1.length + st.length + 4))
                      (max ((s1.length + stageInfo.length + 3) + (s1.length + st.length + 4) +
                          ((s1.length + st.length + 4) + (140 * 2 ^ (2 * w.length) + 200)))
                        (max ((s1.length + stageInfo.length + 3) + (s1.length + st.length + 4) +
                            ((s1.length + st.length + 4) + sp2) + (natToUnary (2 ^ w.length)).length + 1)
                          ((s1.length + stageInfo.length + 3) + (s1.length + st.length + 4) +
                            ((s1.length + st.length + 4) + sp2) + 2 * ts + out.length + 5)))) ≤ Fsim := by
                  dsimp only [Fsim]; simp only [natToUnary_length, List.length_cons] at hst_len ⊢; omega
                refine ⟨true :: encPair (unary ts) out, _, ?_, by simp; omega,
                  evalWordProg_sim_some hs1_e hs1_w hbud hS' hFsim_b,
                  Or.inr ⟨ts, out, hts, hout, rfl, rfl⟩⟩
                dsimp only [Fsim]; simp only [List.length_cons] at hst_len ⊢; omega
          obtain ⟨simRes, tsim, htsim, hsim_len, hsim_ev, hsim_cases⟩ := hsim_ex
          set Fmk2 := 2 * (s1.length + 2) + Fsim + 5 * st.length + simRes.length + 5
          obtain ⟨smk2, hsmk2, hmk2⟩ := evalWordProg_mkPairProg hs1L hsim_ev (F := Fmk2) (le_refl _)
          have hFmk2_le : Fmk2 ≤ 300 * 2 ^ (2 * w.length) + 1000 := by
            simp only [List.length_cons] at hst_len
            dsimp only [Fmk2, Fsim]; linarith
          have hsim_spec : simRes = [false] ∨
              ∃ ts out, ts ≤ 2 ^ w.length ∧ out.length ≤ w.length + 2 ^ w.length ∧
                simRes = true :: encPair (unary ts) out := by
            rcases hsim_cases with ⟨rfl, _⟩ | ⟨ts, out, h1, h2, rfl, _⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨ts, out, h1, h2, rfl⟩
          obtain ⟨tdisp, htdisp, hdisp⟩ := evalWordProg_ly90EOracleDispatch acc b w simRes
            hsim_len hsim_spec (F := 1600 * 2 ^ (2 * w.length) + 4000) (le_refl _)
          have hdisp_eq : (match simRes with
              | true :: rest =>
                  match pairRight rest with
                  | b₀ :: b₁ :: q =>
                      if q = false :: w then
                        if b then false :: [xor (!b₀) acc] else false :: [acc]
                      else if q = true :: w then
                        if b then false :: [acc] else false :: [xor (!b₀) acc]
                      else if b then
                        false :: [acc]
                      else if q.length < (b :: w).length then
                        ly90RecOut acc b₀ b₁ q
                      else
                        false :: [xor (!b₀) acc]
                  | _ => false :: [if b then acc else !acc]
              | _ => false :: [if b then acc else !acc]) = ly90EStepSpec acc (b :: w) := by
            rw [ly90EStepSpec]; dsimp only
            rw [ite_eq_left_of_eq_true _ _ (eq_true hwdw)]
            rcases hsim_cases with ⟨rfl, hnone⟩ | ⟨ts, out, _, _, rfl, hsome⟩
            · dsimp only [e] at hnone; simp only [hnone]
            · dsimp only [e] at hsome; simp only [hsome, pairRight_encPair]
              cases out with
              | nil => rfl
              | cons b0 tl =>
                  cases tl with
                  | nil => rfl
                  | cons b1 q => rfl
          rw [hdisp_eq] at hdisp
          have hcompD := evalWordProg_comp (F := Fmk2 + (1600 * 2 ^ (2 * w.length) + 4000))
            hmk2 hdisp (by omega)
          refine ⟨smk1 + (Feq + (smk2 + tdisp) + 1), by omega, ?_⟩
          rw [ly90EOracleNonEmptyProg]
          exact evalWordProg_comp hmk1
            (evalWordProg_branch_true (F := Fne - smk1) heq_ev hcompD (by omega)) (by omega)
        · rw [decide_eq_false hwdw] at heq_ev
          have hcf := evalWordProg_cons (F := s1.length + st.length + 4) false hs1_acc (by omega)
          have hspec : ly90EStepSpec acc (b :: w) = false :: [acc] := by
            rw [ly90EStepSpec]; dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false hwdw)]
          rw [hspec]
          refine ⟨smk1 + (Feq + (s1.length + st.length + 4) + 1), by omega, ?_⟩
          rw [ly90EOracleNonEmptyProg]
          exact evalWordProg_comp hmk1
            (evalWordProg_branch_false (F := Fne - smk1) heq_ev hcf (by omega)) (by omega)
      obtain ⟨tne, htne, hne⟩ := hne_ev
      have hbr : evalWordProg (F - 2)
          (.branch (.pairR .id) (.cons false (.pairL .id))
            ly90EOracleNonEmptyProg ly90EOracleNonEmptyProg) st =
          some (ly90EStepSpec acc (b :: w), (st.length + 2) + tne + 1) := by
        cases b with
        | false => exact evalWordProg_branch_false hpR hne (by omega)
        | true => exact evalWordProg_branch_true hpR hne (by omega)
      refine ⟨2 + ((st.length + 2) + tne + 1), ?_, ?_⟩
      · have hw_le3 : w.length ≤ 2 ^ (3 * (w.length + 1)) := by
          have := le_trans (le_trans h2w (le_trans h2sq h2cb)) h2cb_s
          simpa only [List.length_cons] using this
        simp only [List.length_cons] at hst_len htne ⊢; omega
      · rw [ly90EOracleStepProg]
        exact evalWordProg_comp ht0 hbr (by omega)

private theorem evalWordProg_ly90EOracleLoop : ∀ (n : Nat) (cur : Word) (acc : Bool) (M : Nat),
    cur.length ≤ n →
    (n + 1) * (12000 * 2 ^ (3 * n) + 16004) + 4 ≤ M →
    ∃ t, t ≤ (n + 1) * (12000 * 2 ^ (3 * n) + 16004) + 4 ∧
      evalWordProg M (.iter ly90EOracleStepProg) (true :: encPair [acc] cur) =
        some (false :: [xor acc (ly90EOracle cur)], t) := by
  intro n
  induction n with
  | zero =>
      intro cur acc M hlen hM
      have hnil : cur = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      have hstep_b : 12000 * 2 ^ (3 * ([] : Word).length) + 16000 ≤ M - 1 := by simp at hM ⊢; omega
      obtain ⟨t1, ht1, h1⟩ := evalWordProg_ly90EOracleStep acc [] hstep_b
      rw [ly90EStepSpec] at h1
      have h2 := evalWordProg_iter_false ly90EOracleStepProg [acc] (F := 1) (le_refl 1)
      simp only [ly90EOracle, Bool.xor_false]
      refine ⟨1 + t1 + 1, by simp at hM ht1 ⊢; omega, evalWordProg_iter_true h1 h2 (by simp at hM ht1 ⊢; omega)⟩
  | succ n' ih =>
      intro cur acc M hlen hM
      set B := 12000 * 2 ^ (3 * (n' + 1)) + 16000
      have hB_ge : 16000 ≤ B := by dsimp only [B]; omega
      have hmul_eq : (n' + 1 + 1) * (B + 4) = (n' + 1) * (B + 4) + (B + 4) := by ring
      change (n' + 1 + 1) * (B + 4) + 4 ≤ M at hM
      rw [hmul_eq] at hM
      have hP0 : 0 ≤ (n' + 1) * (B + 4) := Nat.zero_le _
      have h2cur : 2 ^ (3 * cur.length) ≤ 2 ^ (3 * (n' + 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hstep_b : 12000 * 2 ^ (3 * cur.length) + 16000 ≤ M - 1 :=
        Nat.le_sub_of_add_le (by dsimp only [B] at hM hP0; linarith)
      obtain ⟨t1, ht1, h1⟩ := evalWordProg_ly90EOracleStep acc cur hstep_b
      have ht1_le : t1 ≤ B := by dsimp only [B]; omega
      cases cur with
      | nil =>
          rw [ly90EStepSpec] at h1
          have h2 := evalWordProg_iter_false ly90EOracleStepProg [acc] (F := 1) (le_refl 1)
          simp only [ly90EOracle, Bool.xor_false]
          have h1M : 1 + (M - 1) ≤ M := by omega
          have h1t1 : 1 + t1 + 1 ≤ M := by linarith
          refine ⟨1 + t1 + 1, ?_, evalWordProg_iter_true h1 h2 (max_le h1M h1t1)⟩
          change 1 + t1 + 1 ≤ (n' + 1 + 1) * (B + 4) + 4
          rw [hmul_eq]; linarith
      | cons b w =>
          have h1M : 1 + (M - 1) ≤ M := by omega
          have hfin : ∀ resBit : Bool,
              ly90EStepSpec acc (b :: w) = false :: [resBit] →
              resBit = xor acc (ly90EOracle (b :: w)) →
              ∃ t, t ≤ (n' + 1 + 1) * (B + 4) + 4 ∧
                evalWordProg M (.iter ly90EOracleStepProg) (true :: encPair [acc] (b :: w)) =
                  some (false :: [xor acc (ly90EOracle (b :: w))], t) := by
            intro resBit hsp hbit
            rw [hsp, hbit] at h1
            have h2 := evalWordProg_iter_false ly90EOracleStepProg
              [xor acc (ly90EOracle (b :: w))] (F := 1) (le_refl 1)
            have h1t1 : 1 + t1 + 1 ≤ M := by linarith
            refine ⟨1 + t1 + 1, ?_, evalWordProg_iter_true h1 h2 (max_le h1M h1t1)⟩
            rw [hmul_eq]; linarith
          -- Case split matching `ly90EStepSpec` and `ly90EOracle`
          by_cases hdw : w = diagWord (findStage w.length)
          · cases hev : evalWordProg (2 ^ w.length) (decodeProg (diagPair (findStage w.length)).1) w with
            | none =>
                apply hfin (if b then acc else !acc)
                · rw [ly90EStepSpec]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]; simp only [hev]
                · rw [ly90EOracle]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]; simp only [hev]
                  cases b <;> cases acc <;> rfl
            | some rS =>
                rcases rS with ⟨out, ts⟩
                cases out with
                | nil =>
                    apply hfin (if b then acc else !acc)
                    · rw [ly90EStepSpec]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]; simp only [hev]
                    · rw [ly90EOracle]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]; simp only [hev]
                      cases b <;> cases acc <;> rfl
                | cons b₀ tl₁ =>
                    cases tl₁ with
                    | nil =>
                        apply hfin (if b then acc else !acc)
                        · rw [ly90EStepSpec]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]; simp only [hev]
                        · rw [ly90EOracle]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]; simp only [hev]
                          cases b <;> cases acc <;> rfl
                    | cons b₁ q =>
                        by_cases hqf : q = false :: w
                        · apply hfin (if b then xor (!b₀) acc else acc)
                          · rw [ly90EStepSpec]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]
                            simp only [hev, hqf, ↓reduceIte]; cases b <;> rfl
                          · rw [ly90EOracle]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]
                            simp only [hev, hqf, ↓reduceIte]
                            cases b <;> cases b₀ <;> cases acc <;> rfl
                        · by_cases hqt : q = true :: w
                          · apply hfin (if b then acc else xor (!b₀) acc)
                            · rw [ly90EStepSpec]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]
                              simp only [hev, hqt, ↓reduceIte, List.cons.injEq, reduceCtorEq, false_and]
                              cases b <;> rfl
                            · rw [ly90EOracle]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]
                              simp only [hev, hqt, ↓reduceIte, List.cons.injEq, reduceCtorEq, false_and]
                              cases b <;> cases b₀ <;> cases acc <;> rfl
                          · cases b with
                            | true =>
                                apply hfin acc
                                · rw [ly90EStepSpec]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]
                                  simp only [hev, hqf, hqt, ↓reduceIte]
                                · rw [ly90EOracle]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]
                                  simp only [hev, hqf, hqt, ↓reduceIte]
                                  cases acc <;> rfl
                            | false =>
                                by_cases hqlt : q.length < (false :: w).length
                                · have hq_n' : q.length ≤ n' := by simp only [List.length_cons] at hlen hqlt; omega
                                  have hB_mono : 12000 * 2 ^ (3 * n') + 16004 ≤ B + 4 := by
                                    have : 2 ^ (3 * n') ≤ 2 ^ (3 * (n' + 1)) :=
                                      Nat.pow_le_pow_right (by decide) (by omega)
                                    dsimp only [B]; linarith
                                  have hsub_le : (n' + 1) * (12000 * 2 ^ (3 * n') + 16004) ≤ (n' + 1) * (B + 4) :=
                                    Nat.mul_le_mul_left _ hB_mono
                                  have hM' : (n' + 1) * (12000 * 2 ^ (3 * n') + 16004) + 4 ≤ M - 1 - t1 :=
                                    Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (by linarith))
                                  have h1t1M : 1 + t1 + (M - 1 - t1) ≤ M := by
                                    have h1le : 1 + t1 ≤ M := by linarith
                                    rw [Nat.sub_sub]
                                    exact (Nat.add_sub_of_le h1le).le
                                  cases b₀ with
                                  | false =>
                                      cases b₁ with
                                      | false =>
                                          apply hfin (xor true acc)
                                          · rw [ly90EStepSpec]; dsimp only
                                            rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]
                                            simp only [hev, hqf, hqt, hqlt, ↓reduceIte, Bool.false_eq_true, ly90RecOut]
                                          · rw [ly90EOracle]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]
                                            simp only [hev, hqf, hqt, hqlt, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
                                            cases ly90EOracle q <;> cases acc <;> rfl
                                      | true =>
                                          have hsp : ly90EStepSpec acc (false :: w) = true :: encPair [!acc] q := by
                                            rw [ly90EStepSpec]; dsimp only
                                            rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]
                                            simp only [hev, hqf, hqt, hqlt, ↓reduceIte, Bool.false_eq_true, ly90RecOut]
                                          rw [hsp] at h1
                                          obtain ⟨t2, ht2, h2⟩ := ih q (!acc) (M - 1 - t1) hq_n' hM'
                                          have hbit :
                                              xor (!acc) (ly90EOracle q) = xor acc (ly90EOracle (false :: w)) := by
                                            rw [ly90EOracle]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]
                                            simp only [hev, hqf, hqt, hqlt, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
                                            cases ly90EOracle q <;> cases acc <;> rfl
                                          rw [hbit] at h2
                                          refine ⟨1 + t1 + t2, ?_, evalWordProg_iter_true h1 h2 (max_le h1M h1t1M)⟩
                                          change 1 + t1 + t2 ≤ (n' + 1 + 1) * (B + 4) + 4
                                          rw [hmul_eq]; linarith
                                  | true =>
                                      cases b₁ with
                                      | false =>
                                          have hsp : ly90EStepSpec acc (false :: w) = true :: encPair [acc] q := by
                                            rw [ly90EStepSpec]; dsimp only
                                            rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]
                                            simp only [hev, hqf, hqt, hqlt, ↓reduceIte, Bool.false_eq_true, ly90RecOut]
                                          rw [hsp] at h1
                                          obtain ⟨t2, ht2, h2⟩ := ih q acc (M - 1 - t1) hq_n' hM'
                                          have hbit : xor acc (ly90EOracle q) = xor acc (ly90EOracle (false :: w)) := by
                                            rw [ly90EOracle]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]
                                            simp only [hev, hqf, hqt, hqlt, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
                                            cases ly90EOracle q <;> cases acc <;> rfl
                                          rw [hbit] at h2
                                          refine ⟨1 + t1 + t2, ?_, evalWordProg_iter_true h1 h2 (max_le h1M h1t1M)⟩
                                          change 1 + t1 + t2 ≤ (n' + 1 + 1) * (B + 4) + 4
                                          rw [hmul_eq]; linarith
                                      | true =>
                                          apply hfin (xor false acc)
                                          · rw [ly90EStepSpec]; dsimp only
                                            rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]
                                            simp only [hev, hqf, hqt, hqlt, ↓reduceIte, Bool.false_eq_true, ly90RecOut]
                                          · rw [ly90EOracle]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]
                                            simp only [hev, hqf, hqt, hqlt, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
                                            cases ly90EOracle q <;> cases acc <;> rfl
                                · apply hfin (xor (!b₀) acc)
                                  · rw [ly90EStepSpec]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]
                                    simp only [hev, hqf, hqt, hqlt, ↓reduceIte, Bool.false_eq_true]
                                  · rw [ly90EOracle]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hdw)]
                                    simp only [hev, hqf, hqt, hqlt, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
                                    cases b₀ <;> cases acc <;> rfl
          · apply hfin acc
            · rw [ly90EStepSpec]; dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false hdw)]
            · rw [ly90EOracle]; dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false hdw), Bool.xor_false]

/-- Unconditional `InE` membership of `ly90EOracle`: decided by `ly90EOracleProg` in
`≤ 40000 * 2 ^ (4 * n)` steps. -/
theorem ly90EOracle_inE : InE ly90EOracle := by
  refine ⟨40000, 4, ly90EOracleProg, fun x => ?_⟩
  set F := 40000 * 2 ^ (4 * x.length)
  have h1x : 1 ≤ 2 ^ x.length := Nat.one_le_pow _ 2 (by decide)
  have hx_le : x.length + 1 ≤ 2 ^ x.length := by
    induction x.length with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have h2_34 : 2 ^ (3 * x.length) ≤ 2 ^ (4 * x.length) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2_14 : 2 ^ x.length ≤ 2 ^ (4 * x.length) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2_4eq : 2 ^ (4 * x.length) = 2 ^ x.length * 2 ^ (3 * x.length) := by
    rw [show 4 * x.length = x.length + 3 * x.length by omega, Nat.pow_add]
  have hprod : (x.length + 1) * 2 ^ (3 * x.length) ≤ 2 ^ (4 * x.length) := by
    rw [h2_4eq]; exact Nat.mul_le_mul_right _ hx_le
  have hmul : (x.length + 1) * (12000 * 2 ^ (3 * x.length) + 16004) ≤ 28004 * 2 ^ (4 * x.length) := by
    have : (x.length + 1) * (12000 * 2 ^ (3 * x.length) + 16004) =
        12000 * ((x.length + 1) * 2 ^ (3 * x.length)) + 16004 * (x.length + 1) := by ring
    have : x.length + 1 ≤ 2 ^ (4 * x.length) := le_trans hx_le h2_14
    omega
  have hcF := evalWordProg_const (F := 2) [false] x (by decide)
  have hid := evalWordProg_id (F := 1) x (le_refl 1)
  set Fmk := 2 * 2 + 1 + 5 * ([false] : Word).length + x.length + 5
  obtain ⟨smk, hsmk, hmk⟩ := evalWordProg_mkPairProg hcF hid (F := Fmk) (le_refl _)
  have hFmk_le : Fmk ≤ x.length + 20 := by dsimp only [Fmk]; simp; omega
  have hsmk_le : smk ≤ Fmk := evalWordProg_steps_le hmk
  have hinit : evalWordProg (Fmk + 1) (.cons true (mkPairProg (.const [false]) .id)) x =
      some (true :: encPair [false] x, smk + 1) :=
    evalWordProg_cons true hmk (by omega)
  have hF_def : F = 40000 * 2 ^ (4 * x.length) := rfl
  have hx4 : x.length + 1 ≤ 2 ^ (4 * x.length) := le_trans hx_le h2_14
  have h1_4 : 1 ≤ 2 ^ (4 * x.length) := le_trans h1x h2_14
  have hM_b : (x.length + 1) * (12000 * 2 ^ (3 * x.length) + 16004) + 4 ≤ F - (smk + 1) :=
    Nat.le_sub_of_add_le (by linarith)
  have hM_b2 : (x.length + 1) * (12000 * 2 ^ (3 * x.length) + 16004) + 4 + 2 ≤ F - (smk + 1) :=
    Nat.le_sub_of_add_le (by linarith)
  obtain ⟨tl, htl_le, hl⟩ := evalWordProg_ly90EOracleLoop x.length x false (F - (smk + 1))
    (le_refl _) hM_b
  simp only [Bool.false_xor] at hl
  have htl := evalWordProg_tail (F := 2)
    (evalWordProg_id (F := 1) (false :: [ly90EOracle x]) (le_refl 1)) (by decide)
  have hcb1 : max (F - (smk + 1)) (tl + 2) ≤ F - (smk + 1) := max_le (le_refl _) (by linarith)
  have hsmk_lt : smk + 1 ≤ F := by linarith
  have hcb2 : max (Fmk + 1) (smk + 1 + (F - (smk + 1))) ≤ F :=
    max_le (by linarith) (by omega)
  refine ⟨[ly90EOracle x], (smk + 1) + (tl + 2), ?_, by cases ly90EOracle x <;> rfl⟩
  rw [ly90EOracleProg]
  exact evalWordProg_comp hinit (evalWordProg_comp (F := F - (smk + 1)) hl htl hcb1) hcb2

/-- Unconditional `InE` membership of `ly90ELang`: computed by running `ly90EOracleProg` on
`false :: x` and `true :: x` and XORing the two bits. -/
theorem ly90ELang_inE : InE ly90ELang := by
  obtain ⟨c, d, pB, hpB⟩ := ly90EOracle_inE
  let pA : WordProg := xorBitProg (.comp (.cons false .id) pB) (.comp (.cons true .id) pB)
  refine ⟨2 * c * 2 ^ d + 20, d, pA, fun x => ?_⟩
  have h1 : ∀ b : Bool,
      ∃ y s, evalWordProg (c * 2 ^ (d * (x.length + 1)) + 2) (.comp (.cons b .id) pB) x =
        some (y, s) ∧ toBool y = ly90EOracle (b :: x) := by
    intro b
    obtain ⟨y, s, hs, htb⟩ := hpB (b :: x)
    simp only [List.length_cons] at hs
    have hc := evalWordProg_cons (F := 2) b (evalWordProg_id (F := 1) x (le_refl 1)) (by decide)
    exact ⟨y, 2 + s, evalWordProg_comp hc hs (by omega), htb⟩
  obtain ⟨y₀, s₀, h₀, htb₀⟩ := h1 false
  obtain ⟨y₁, s₁, h₁, htb₁⟩ := h1 true
  have hs₀ := evalWordProg_steps_le h₀
  have hs₁ := evalWordProg_steps_le h₁
  have hpow : 2 ^ (d * (x.length + 1)) = 2 ^ d * 2 ^ (d * x.length) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
  have h1p : 1 ≤ 2 ^ (d * x.length) := Nat.one_le_pow _ 2 (by decide)
  have hF_ge : max (c * 2 ^ (d * (x.length + 1)) + 2)
      (max (c * 2 ^ (d * (x.length + 1)) + 2 + s₀ + 1) (s₀ + s₁ + 4)) ≤
      (2 * c * 2 ^ d + 20) * 2 ^ (d * x.length) := by
    rw [hpow] at hs₀ hs₁ ⊢
    have hmul : (2 * c * 2 ^ d + 20) * 2 ^ (d * x.length) =
        2 * (c * (2 ^ d * 2 ^ (d * x.length))) + 20 * 2 ^ (d * x.length) := by ring
    omega
  refine ⟨[xor (toBool y₀) (toBool y₁)], s₀ + s₁ + 4, evalWordProg_xorBitProg h₀ h₁ hF_ge, ?_⟩
  rw [ly90ELang, ← htb₀, ← htb₁]
  cases toBool y₀ <;> cases toBool y₁ <;> rfl

/-- **Flagship Theorem 1 (Unconditional Exponential Speedup in `E`, Longpré–Young 1990):**
There exist explicit languages `A, B ∈ InE` (`ly90ELang`, `ly90EOracle`) such that:
1. `A ≤_T^{O(n)} B` (and hence `A ≤_T^{O(n^2)} B`) via a 2-query XOR Cook reduction;
2. NO non-adaptive 1-query truth-table reduction (and in particular NO Karp many-one reduction)
   reduces `A` to `B` in any time bound `t` eventually `≤ 2^n - 2` — ruling out every polynomial
   `n^k + k` and every subexponential bound `2^(n / c)` (`c ≥ 2`). -/
theorem ly90_cook_faster_than_karp_unconditional_e :
    ∃ A B : Word → Bool,
      InE A ∧ InE B ∧
      PolyTuringRedIn (fun n => 2 * n + 14) A B ∧
      PolyTuringRedIn (fun n => 14 * (n + 1) ^ 2) A B ∧
      (∀ t : Nat → Nat, (∃ N, ∀ n ≥ N, t n + 2 ≤ 2 ^ n) → ¬ ManyOneRedIn t A B) ∧
      (∀ t : Nat → Nat, (∃ N, ∀ n ≥ N, t n ≤ 2 ^ n) → ¬ NonAdaptiveOneTTRedIn t A B) :=
  ⟨ly90ELang, ly90EOracle, ly90ELang_inE, ly90EOracle_inE,
    ly90_e_cook_red_linear, ly90_e_cook_red_quad,
    fun _ ht => ly90_e_no_karp ht, fun _ ht => ly90_e_no_one_tt ht⟩

end PNP.LY90

