/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BerndtLLR17ResidualAFACore
import Mathlib.Data.Fintype.Pi

/-!
# `AL*` Non-Residuality Counterexample & `AL**` Exact Residual AFA Learning Theorem (Berndt et al., 2017)

This module formalizes Section 4.1 (negative result) and Section 4.2 (positive main learning
theorem) of Sebastian Berndt, Maciej Liśkiewicz, Matthias Lutter, and Rüdiger Reischuk,
*Learning Residual Alternating Automata* (ECCC TR17-046 / AAAI 2017,
`doi:10.1609/aaai.v31i1.10891`), excluding Section 4.3 (`Theorem 3` / `Lemmas 10–11`):

1. **Refutation of the `AL*` Residuality Conjecture (`Lemma 6`, Appendix A `L₂`, Figure 6):**
   Formalizes the 18-symbol language `L₂` (incorporating the missing comma repair in `L_z`) and
   constructs an explicit valid, consistent, minimal-basis observation table `(fig6Table, fig6Basis)`
   yielding the 9-state AFA `tableToAFA fig6Table fig6Basis` (`≡ fig6AFA`), proving exact language
   equality `(tableToAFA fig6Table fig6Basis).lang = langL2` for all words and proving that state
   `nr` is non-residual (`∀ u, (A_{nr}).lang ≠ u⁻¹ L₂`, and `u⁻¹ L₂ ≠ ∅ → u⁻¹ L₂ ⊈ L(A_{nr})`),
   while documenting why the literal `∀ ω, ω⁻¹ L₂ ⊈ L(A_{nr})` wording fails at `ω = [ω]`.
2. **Reverse Language Regularity (`revPowersetDFA`):**
   Proves that for any `n`-state DFA recognizing `L`, the reverse language `L^R` is recognized by a
   `2^n`-state DFA, so `NerodeState (reverseLang L)` is finite with `1 ≤ κ̂_L ≤ 2 ^ κ_L`.
3. **The `AL**` Learner (`alStarStarLearn`), Soundness & Polynomial Bounds (`Lemmas 7–9`, `Theorem 2`):**
   - **Lemma 7:** Every table maintained by `AL**` has pairwise distinct upper rows and is consistent.
   - **Lemma 8:** On the full upper-row basis `P' = Rows_high(T)`, compatibility implies residuality.
   - **Lemma 9:** Double equivalence verification `L(A^P(T)) = L = L(A^{P'}(T))` certifies that
     `A^P(T)` is residual.
   - **Theorem 2 (Repaired `EQ ≤ 2 * κ̂_L`):** Constructively proves via the reverse-Nerode suffix
     lattice that every counterexample strictly increases the number of represented `L^R`-Nerode
     classes, bounding `AL**` by at most `κ̂_L - 1` counterexamples, `≤ 2 * κ̂_L` equivalence
     queries (explicitly refuting the literal `≤ κ_L` claim on a minimal 3-state DFA language
     `langCE` with `κ_L = 3`, `κ̂_L = 8`, where `AL**` takes `6 > 3` equivalence queries),
     `|V| ≤ 1 + (κ̂_L - 1) · m`, and `|MQ| ≤ (1 + |Σ|) · κ_L · (1 + (κ̂_L - 1) · m)`. Also proves
     optimality over all RAFA-inducing tables.
-/

set_option autoImplicit false

namespace PNP.BerndtLLR17ALStarStarLearningTheorem

open PNP.Ang87DFAMyhillNerodeCore
open PNP.Ang87ObservationTableCore
open PNP.BerndtLLR17ResidualAFACore

/-! ## Section 1: Disproof of the `AL*` Residuality Conjecture (`Lemma 6`, Appendix A `L₂`) -/

/-- The 18-symbol alphabet `Σ` of Appendix A (`L₂` / Figure 6). -/
inductive Fig6Sym : Type
  | sc | snr | sc1f | sc1w | sc2f | sc2w | sw1 | sw2
  | rnr | rc1f | rc1w | rc2f | rc2w | rw1 | rw2
  | g1 | g2 | w
  deriving DecidableEq, Repr

/-- Complete list of the 18 symbols of `Fig6Sym`. -/
def fig6Alpha : List Fig6Sym :=
  [.sc, .snr, .sc1f, .sc1w, .sc2f, .sc2w, .sw1, .sw2,
   .rnr, .rc1f, .rc1w, .rc2f, .rc2w, .rw1, .rw2, .g1, .g2, .w]

/-- Exhaustiveness of `fig6Alpha`. -/
theorem fig6Alpha_complete : ∀ a : Fig6Sym, a ∈ fig6Alpha := by
  intro a; cases a <;> decide

/-- The 9 states of the non-residual AFA in Figure 6. -/
inductive Fig6State : Type
  | s | c1f | c2f | c1w | c2w | nr | w1 | w2 | f
  deriving DecidableEq, Repr

/-- Test whether a string consists solely of trailing `ω` (`Fig6Sym.w`) symbols. -/
def isAllOmega : List Fig6Sym → Bool
  | [] => true
  | .w :: xs => isAllOmega xs
  | _ => false

/-- `isAllOmega` on concatenated trailing `w`'s. -/
@[simp] theorem isAllOmega_nil : isAllOmega [] = true := rfl

/-- `isAllOmega` on `.w :: xs`. -/
@[simp] theorem isAllOmega_w (xs : List Fig6Sym) :
    isAllOmega (.w :: xs) = isAllOmega xs := rfl

/-- The 29 base words `L_x ∪ L_y ∪ L_z ∪ {[sc, snr, w, w]}` of Appendix A (`L₂`), with the
missing comma separating `[sc2w, snr, w, rw2]` and `[sc2w, snr, w, w]` in `L_z` repaired. -/
def l2BaseWords : List (List Fig6Sym) :=
  [ -- L_x (9 words)
    [.sc, .g1], [.sc, .g2], [.sc, .snr, .rnr],
    [.sc1f, .rc1f], [.sc1w, .rc1w], [.sc2f, .rc2f], [.sc2w, .rc2w],
    [.sw1, .rw1], [.sw2, .rw2],
    -- L_y (8 words)
    [.sc1f, .g1], [.sc1f, .snr, .rnr], [.sc1w, .g1], [.sc1w, .snr, .rnr],
    [.sc2f, .g2], [.sc2f, .snr, .rnr], [.sc2w, .g2], [.sc2w, .snr, .rnr],
    -- L_z (11 words, with separated `[sc2w, snr, w, rw2]` and `[sc2w, snr, w, w]`)
    [.sw2, .w], [.sw1, .w, .w], [.sw1, .w, .rw2], [.sc1f, .snr], [.sc2f, .snr],
    [.sc1w, .snr, .rw1], [.sc1w, .snr, .w, .rw2], [.sc1w, .snr, .w, .w],
    [.sc2w, .snr, .rw1], [.sc2w, .snr, .w, .rw2], [.sc2w, .snr, .w, .w],
    -- Extra word
    [.sc, .snr, .w, .w] ]

private def isL2Base2 : Fig6Sym → Fig6Sym → Bool
  | .sc, .g1 | .sc, .g2
  | .sc1f, .rc1f | .sc1w, .rc1w | .sc2f, .rc2f | .sc2w, .rc2w
  | .sw1, .rw1 | .sw2, .rw2
  | .sc1f, .g1 | .sc1w, .g1 | .sc2f, .g2 | .sc2w, .g2
  | .sw2, .w | .sc1f, .snr | .sc2f, .snr => true
  | _, _ => false

private def isL2Base3 : Fig6Sym → Fig6Sym → Fig6Sym → Bool
  | .sc, .snr, .rnr
  | .sc1f, .snr, .rnr | .sc1w, .snr, .rnr
  | .sc2f, .snr, .rnr | .sc2w, .snr, .rnr
  | .sw1, .w, .w | .sw1, .w, .rw2
  | .sc1w, .snr, .rw1 | .sc2w, .snr, .rw1 => true
  | _, _, _ => false

private def isL2Base4 : Fig6Sym → Fig6Sym → Fig6Sym → Fig6Sym → Bool
  | .sc1w, .snr, .w, .rw2 | .sc1w, .snr, .w, .w
  | .sc2w, .snr, .w, .rw2 | .sc2w, .snr, .w, .w
  | .sc, .snr, .w, .w => true
  | _, _, _, _ => false

private theorem isL2Base2_iff (a b : Fig6Sym) :
    isL2Base2 a b = true ↔ [a, b] ∈ l2BaseWords := by
  constructor
  · intro h
    cases a <;>
      first
      | (dsimp only [isL2Base2] at h; exact absurd h Bool.false_ne_true)
      | (cases b <;> first
          | (dsimp only [isL2Base2] at h; exact absurd h Bool.false_ne_true)
          | decide)
  · intro h
    unfold l2BaseWords at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h <;> cases h <;> rfl

private theorem isL2Base3_iff (a b c : Fig6Sym) :
    isL2Base3 a b c = true ↔ [a, b, c] ∈ l2BaseWords := by
  constructor
  · intro h
    cases a <;>
      first
      | (dsimp only [isL2Base3] at h; exact absurd h Bool.false_ne_true)
      | (cases b <;> first
          | (dsimp only [isL2Base3] at h; exact absurd h Bool.false_ne_true)
          | (cases c <;> first
              | (dsimp only [isL2Base3] at h; exact absurd h Bool.false_ne_true)
              | decide))
  · intro h
    unfold l2BaseWords at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h <;> cases h <;> rfl

private theorem isL2Base4_iff (a b c d : Fig6Sym) :
    isL2Base4 a b c d = true ↔ [a, b, c, d] ∈ l2BaseWords := by
  constructor
  · intro h
    cases a <;>
      first
      | (dsimp only [isL2Base4] at h; exact absurd h Bool.false_ne_true)
      | (cases b <;> first
          | (dsimp only [isL2Base4] at h; exact absurd h Bool.false_ne_true)
          | (cases c <;> first
              | (dsimp only [isL2Base4] at h; exact absurd h Bool.false_ne_true)
              | (cases d <;> first
                  | (dsimp only [isL2Base4] at h; exact absurd h Bool.false_ne_true)
                  | decide)))
  · intro h
    unfold l2BaseWords at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h <;> cases h <;> rfl

private theorem not_isL2Base2_and_isAllOmega_of_3 (a b c : Fig6Sym) (z : List Fig6Sym) :
    isL2Base3 a b c = true → (isL2Base2 a b && isAllOmega (c :: z)) = false := by
  intro h
  rw [isL2Base3_iff] at h
  unfold l2BaseWords at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h <;> cases h <;> rfl

private theorem not_isL2Base23_of_4 (a b c d : Fig6Sym) :
    isL2Base4 a b c d = true → isL2Base2 a b = false ∧ isL2Base3 a b c = false := by
  intro h
  rw [isL2Base4_iff] at h
  unfold l2BaseWords at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h <;> cases h <;> exact ⟨rfl, rfl⟩

/-- Boolean membership predicate for `L₂ = l2BaseWords · {ω}*`. -/
def langL2 : List Fig6Sym → Bool
  | [a, b] => isL2Base2 a b
  | a :: b :: c :: rest =>
      if isL2Base2 a b && isAllOmega (c :: rest) then true
      else if isL2Base3 a b c && isAllOmega rest then true
      else match rest with
      | d :: rest4 => isL2Base4 a b c d && isAllOmega rest4
      | [] => false
  | _ => false

/-- Characterization of `langL2` via `l2BaseWords` and `isAllOmega`. -/
theorem langL2_iff (x : List Fig6Sym) :
    langL2 x = true ↔ ∃ y ∈ l2BaseWords, ∃ z, x = y ++ z ∧ isAllOmega z = true := by
  have hlen : ∀ y ∈ l2BaseWords, y.length = 2 ∨ y.length = 3 ∨ y.length = 4 := by decide
  constructor
  · intro hx
    rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · cases hx
    · cases hx
    · dsimp only [langL2] at hx
      exact ⟨[a, b], (isL2Base2_iff a b).mp hx, [], rfl, rfl⟩
    · dsimp only [langL2] at hx
      split_ifs at hx with h1 h2
      · simp only [Bool.and_eq_true] at h1
        exact ⟨[a, b], (isL2Base2_iff a b).mp h1.1, c :: rest, rfl, h1.2⟩
      · simp only [Bool.and_eq_true] at h2
        exact ⟨[a, b, c], (isL2Base3_iff a b c).mp h2.1, rest, rfl, h2.2⟩
      · cases rest with
        | nil => cases hx
        | cons d rest4 =>
            simp only [Bool.and_eq_true] at hx
            exact ⟨[a, b, c, d], (isL2Base4_iff a b c d).mp hx.1, rest4, rfl, hx.2⟩
  · rintro ⟨y, hy_mem, z, rfl, hz⟩
    rcases hlen y hy_mem with h2 | h3 | h4
    · rcases y with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> try cases h2
      have h2' := (isL2Base2_iff a b).mpr hy_mem
      cases z with
      | nil => simpa [langL2] using h2'
      | cons c rest =>
          simp only [List.cons_append, List.nil_append, langL2, h2', hz, Bool.and_self, ↓reduceIte]
    · rcases y with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> try cases h3
      have h3' := (isL2Base3_iff a b c).mpr hy_mem
      have h2f := not_isL2Base2_and_isAllOmega_of_3 a b c z h3'
      simp only [List.cons_append, List.nil_append, langL2, h2f, Bool.false_eq_true,
        ↓reduceIte, h3', hz, Bool.and_self]
    · rcases y with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> try cases h4
      have h4' := (isL2Base4_iff a b c d).mpr hy_mem
      obtain ⟨h2f, h3f⟩ := not_isL2Base23_of_4 a b c d h4'
      simp only [List.cons_append, List.nil_append, langL2, h2f, h3f, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, h4', hz, Bool.and_self]

/-- The 9-state non-residual AFA of Figure 6 (`Q0 = s`, `F = {f}`). -/
def fig6AFA : AFA Fig6Sym Fig6State where
  Q0 := .var .s
  F q := q == .f
  delta q a :=
    match q, a with
    | .s, .sc1f => .var .c1f
    | .s, .sc2f => .var .c2f
    | .s, .sc1w => .var .c1w
    | .s, .sc2w => .var .c2w
    | .s, .sw1 => .var .w1
    | .s, .sw2 => .var .w2
    | .s, .sc => .or (.and (.var .c1f) (.var .c1w)) (.and (.var .c2f) (.var .c2w))
    | .c1f, .g1 => .var .f
    | .c1f, .rc1f => .var .f
    | .c1f, .snr => .or (.var .f) (.var .nr)
    | .c2f, .g2 => .var .f
    | .c2f, .rc2f => .var .f
    | .c2f, .snr => .or (.var .f) (.var .nr)
    | .c1w, .g1 => .var .f
    | .c1w, .rc1w => .var .f
    | .c1w, .snr => .or (.var .nr) (.var .w1)
    | .c2w, .g2 => .var .f
    | .c2w, .rc2w => .var .f
    | .c2w, .snr => .or (.var .nr) (.var .w1)
    | .nr, .rnr => .var .f
    | .w1, .rw1 => .var .f
    | .w1, .w => .var .w2
    | .w2, .w => .var .f
    | .w2, .rw2 => .var .f
    | .f, .w => .var .f
    | _, _ => .bot

private theorem fig6AFA_bot (x : List Fig6Sym) :
    fig6AFA.evalConfig .bot x = false := by
  rw [AFA.evalConfig_eq_eval]; rfl

private theorem fig6AFA_f (x : List Fig6Sym) :
    fig6AFA.evalConfig (.var .f) x = isAllOmega x := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
      rw [AFA.evalConfig_cons]
      cases a <;> first | exact fig6AFA_bot xs | exact ih

private theorem fig6AFA_w2 (x : List Fig6Sym) :
    fig6AFA.evalConfig (.var .w2) x =
      match x with | .w :: xs => isAllOmega xs | .rw2 :: xs => isAllOmega xs | _ => false := by
  cases x with
  | nil => rfl
  | cons a xs =>
      rw [AFA.evalConfig_cons]
      cases a <;> first | exact fig6AFA_bot xs | exact fig6AFA_f xs

private theorem fig6AFA_w1 (x : List Fig6Sym) :
    fig6AFA.evalConfig (.var .w1) x =
      match x with
      | .rw1 :: xs => isAllOmega xs
      | .w :: .w :: xs => isAllOmega xs
      | .w :: .rw2 :: xs => isAllOmega xs
      | _ => false := by
  cases x with
  | nil => rfl
  | cons a xs =>
      rw [AFA.evalConfig_cons]
      cases a with
      | rw1 => change fig6AFA.evalConfig (.var .f) xs = _; exact fig6AFA_f xs
      | w =>
          change fig6AFA.evalConfig (.var .w2) xs = _
          rw [fig6AFA_w2 xs]
          rcases xs with _ | ⟨b, ys⟩
          · rfl
          · cases b <;> rfl
      | _ =>
          change fig6AFA.evalConfig .bot xs = _
          exact fig6AFA_bot xs

private theorem fig6AFA_nr (x : List Fig6Sym) :
    fig6AFA.evalConfig (.var .nr) x =
      match x with | .rnr :: xs => isAllOmega xs | _ => false := by
  cases x with
  | nil => rfl
  | cons a xs =>
      rw [AFA.evalConfig_cons]
      cases a with
      | rnr => change fig6AFA.evalConfig (.var .f) xs = _; exact fig6AFA_f xs
      | _ => change fig6AFA.evalConfig .bot xs = _; exact fig6AFA_bot xs

private theorem fig6AFA_c1f (x : List Fig6Sym) :
    fig6AFA.evalConfig (.var .c1f) x =
      match x with
      | .g1 :: xs => isAllOmega xs
      | .rc1f :: xs => isAllOmega xs
      | .snr :: xs => isAllOmega xs || (match xs with | .rnr :: ys => isAllOmega ys | _ => false)
      | _ => false := by
  cases x with
  | nil => rfl
  | cons a xs =>
      rw [AFA.evalConfig_cons]
      cases a with
      | g1 => change fig6AFA.evalConfig (.var .f) xs = _; exact fig6AFA_f xs
      | rc1f => change fig6AFA.evalConfig (.var .f) xs = _; exact fig6AFA_f xs
      | snr =>
          change fig6AFA.evalConfig (.or (.var .f) (.var .nr)) xs = _
          rw [AFA.evalConfig_eq_eval]
          simp only [PBool.eval_or, PBool.eval_var, fig6AFA_f, fig6AFA_nr]
      | _ => change fig6AFA.evalConfig .bot xs = _; exact fig6AFA_bot xs

private theorem fig6AFA_c2f (x : List Fig6Sym) :
    fig6AFA.evalConfig (.var .c2f) x =
      match x with
      | .g2 :: xs => isAllOmega xs
      | .rc2f :: xs => isAllOmega xs
      | .snr :: xs => isAllOmega xs || (match xs with | .rnr :: ys => isAllOmega ys | _ => false)
      | _ => false := by
  cases x with
  | nil => rfl
  | cons a xs =>
      rw [AFA.evalConfig_cons]
      cases a with
      | g2 => change fig6AFA.evalConfig (.var .f) xs = _; exact fig6AFA_f xs
      | rc2f => change fig6AFA.evalConfig (.var .f) xs = _; exact fig6AFA_f xs
      | snr =>
          change fig6AFA.evalConfig (.or (.var .f) (.var .nr)) xs = _
          rw [AFA.evalConfig_eq_eval]
          simp only [PBool.eval_or, PBool.eval_var, fig6AFA_f, fig6AFA_nr]
      | _ => change fig6AFA.evalConfig .bot xs = _; exact fig6AFA_bot xs

private theorem fig6AFA_c1w (x : List Fig6Sym) :
    fig6AFA.evalConfig (.var .c1w) x =
      match x with
      | .g1 :: xs => isAllOmega xs
      | .rc1w :: xs => isAllOmega xs
      | .snr :: xs =>
          (match xs with | .rnr :: ys => isAllOmega ys | _ => false) ||
          (match xs with
            | .rw1 :: ys => isAllOmega ys
            | .w :: .w :: ys => isAllOmega ys
            | .w :: .rw2 :: ys => isAllOmega ys
            | _ => false)
      | _ => false := by
  cases x with
  | nil => rfl
  | cons a xs =>
      rw [AFA.evalConfig_cons]
      cases a with
      | g1 => change fig6AFA.evalConfig (.var .f) xs = _; exact fig6AFA_f xs
      | rc1w => change fig6AFA.evalConfig (.var .f) xs = _; exact fig6AFA_f xs
      | snr =>
          change fig6AFA.evalConfig (.or (.var .nr) (.var .w1)) xs = _
          rw [AFA.evalConfig_eq_eval]
          simp only [PBool.eval_or, PBool.eval_var, fig6AFA_nr, fig6AFA_w1]
      | _ => change fig6AFA.evalConfig .bot xs = _; exact fig6AFA_bot xs

private theorem fig6AFA_c2w (x : List Fig6Sym) :
    fig6AFA.evalConfig (.var .c2w) x =
      match x with
      | .g2 :: xs => isAllOmega xs
      | .rc2w :: xs => isAllOmega xs
      | .snr :: xs =>
          (match xs with | .rnr :: ys => isAllOmega ys | _ => false) ||
          (match xs with
            | .rw1 :: ys => isAllOmega ys
            | .w :: .w :: ys => isAllOmega ys
            | .w :: .rw2 :: ys => isAllOmega ys
            | _ => false)
      | _ => false := by
  cases x with
  | nil => rfl
  | cons a xs =>
      rw [AFA.evalConfig_cons]
      cases a with
      | g2 => change fig6AFA.evalConfig (.var .f) xs = _; exact fig6AFA_f xs
      | rc2w => change fig6AFA.evalConfig (.var .f) xs = _; exact fig6AFA_f xs
      | snr =>
          change fig6AFA.evalConfig (.or (.var .nr) (.var .w1)) xs = _
          rw [AFA.evalConfig_eq_eval]
          simp only [PBool.eval_or, PBool.eval_var, fig6AFA_nr, fig6AFA_w1]
      | _ => change fig6AFA.evalConfig .bot xs = _; exact fig6AFA_bot xs

/-- Exact language equality for the Figure 6 AFA: `L(fig6AFA) = L₂` for every word. -/
theorem fig6AFA_lang_eq_L2 : fig6AFA.lang = langL2 := by
  funext x
  rcases x with _ | ⟨a, xs⟩
  · rfl
  · change fig6AFA.evalConfig (fig6AFA.delta .s a) xs = langL2 (a :: xs)
    cases a
    all_goals first
      | (change fig6AFA.evalConfig .bot xs = _
         rw [fig6AFA_bot xs]
         rcases xs with _ | ⟨b, _ | ⟨c, _ | ⟨d, ws⟩⟩⟩ <;> rfl)
      | (first
          | (rw [show fig6AFA.delta .s .sc =
                  .or (.and (.var .c1f) (.var .c1w)) (.and (.var .c2f) (.var .c2w)) from rfl,
                AFA.evalConfig_eq_eval]
             simp only [PBool.eval_or, PBool.eval_and, PBool.eval_var,
               fig6AFA_c1f, fig6AFA_c1w, fig6AFA_c2f, fig6AFA_c2w])
          | rw [show fig6AFA.delta .s .sc1f = .var .c1f from rfl, fig6AFA_c1f]
          | rw [show fig6AFA.delta .s .sc1w = .var .c1w from rfl, fig6AFA_c1w]
          | rw [show fig6AFA.delta .s .sc2f = .var .c2f from rfl, fig6AFA_c2f]
          | rw [show fig6AFA.delta .s .sc2w = .var .c2w from rfl, fig6AFA_c2w]
          | rw [show fig6AFA.delta .s .sw1 = .var .w1 from rfl, fig6AFA_w1]
          | rw [show fig6AFA.delta .s .sw2 = .var .w2 from rfl, fig6AFA_w2]
         rcases xs with _ | ⟨b, _ | ⟨c, _ | ⟨d, ws⟩⟩⟩
         · rfl
         · cases b <;> rfl
         · cases b <;> first | rfl | (cases c <;> rfl)
         · cases b <;> first | rfl | (cases c <;> first | rfl |
             (cases d <;> first | rfl |
               (dsimp only [langL2, isL2Base2, isL2Base3, isL2Base4, isAllOmega];
                rcases Bool.eq_false_or_eq_true (isAllOmega ws) with h_om | h_om <;>
                  simp [h_om]))))

/-- Prefix-closed 10-row set `U` for the compatible table realizing `fig6AFA`. -/
def fig6U : List (List Fig6Sym) :=
  [[], [.sc], [.sc1f], [.sc1w], [.sc2f], [.sc2w], [.sw1], [.sw2], [.sc, .snr], [.sw2, .w]]

/-- Suffix-closed 20-column set `V` (suffixes of `L_x`, excluding `ω`). -/
def fig6V : List (List Fig6Sym) :=
  [[], [.g1], [.g2], [.rc1f], [.rc1w], [.rc2f], [.rc2w], [.rnr], [.rw1], [.rw2],
   [.sc, .g1], [.sc, .g2], [.sc1f, .rc1f], [.sc1w, .rc1w], [.sc2f, .rc2f], [.sc2w, .rc2w],
   [.snr, .rnr], [.sw1, .rw1], [.sw2, .rw2], [.sc, .snr, .rnr]]

/-- Concrete observation table `T` for `L₂`. -/
def fig6Table : ObsTable Fig6Sym :=
  ⟨fig6U, fig6V, langL2⟩

/-- Minimal 9-row basis `P` corresponding to the 9 states of Figure 6. -/
def fig6Basis : List (List Bool) :=
  [[], [.sc1f], [.sc2f], [.sc1w], [.sc2w], [.sc, .snr], [.sw1], [.sw2], [.sw2, .w]].map
    (rowSig fig6Table)

private def fig6StateOfFin : Fin fig6Basis.length → Fig6State
  | ⟨0, _⟩ => .s
  | ⟨1, _⟩ => .c1f
  | ⟨2, _⟩ => .c2f
  | ⟨3, _⟩ => .c1w
  | ⟨4, _⟩ => .c2w
  | ⟨5, _⟩ => .nr
  | ⟨6, _⟩ => .w1
  | ⟨7, _⟩ => .w2
  | ⟨8, _⟩ => .f

private def fig6FinOfState : Fig6State → Fin fig6Basis.length
  | .s => ⟨0, by decide⟩
  | .c1f => ⟨1, by decide⟩
  | .c2f => ⟨2, by decide⟩
  | .c1w => ⟨3, by decide⟩
  | .c2w => ⟨4, by decide⟩
  | .nr => ⟨5, by decide⟩
  | .w1 => ⟨6, by decide⟩
  | .w2 => ⟨7, by decide⟩
  | .f => ⟨8, by decide⟩

private theorem fig6StateOfFin_leftInv (i : Fin fig6Basis.length) :
    fig6FinOfState (fig6StateOfFin i) = i := by
  have hlen : fig6Basis.length = 9 := rfl
  rcases i with ⟨n, hn⟩
  rw [hlen] at hn
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first | rfl | omega

private theorem fig6StateOfFin_rightInv (q : Fig6State) :
    fig6StateOfFin (fig6FinOfState q) = q := by
  cases q <;> rfl

private theorem fig6_bisim_evalConfig {α Q₁ Q₂ : Type} (A₁ : AFA α Q₁) (A₂ : AFA α Q₂)
    (e : Q₁ ≃ Q₂)
    (hF : ∀ q₁, A₁.F q₁ = A₂.F (e q₁))
    (hδ : ∀ q₁ a (val : Q₂ → Bool),
      ((A₁.delta q₁ a).map e).eval val = (A₂.delta (e q₁) a).eval val) :
    ∀ (q₁ : Q₁) (w : List α),
      A₁.evalConfig (.var q₁) w = A₂.evalConfig (.var (e q₁)) w := by
  intro q₁ w
  induction w generalizing q₁ with
  | nil => exact hF q₁
  | cons a w ih =>
      rw [AFA.evalConfig_cons, AFA.evalConfig_cons, AFA.evalConfig_eq_eval, AFA.evalConfig_eq_eval]
      dsimp only [AFA.stepFormula, PBool.subst]
      have h1 : (A₁.delta q₁ a).eval (fun q' => A₁.evalConfig (.var q') w) =
          ((A₁.delta q₁ a).map e).eval (fun q₂ => A₂.evalConfig (.var q₂) w) := by
        rw [PBool.eval_map]
        apply PBool.eval_congr_on
        intro q' _
        exact ih q'
      rw [h1]
      exact hδ q₁ a (fun q₂ => A₂.evalConfig (.var q₂) w)

private def pboolVars {Q : Type} [DecidableEq Q] : PBool Q → List Q
  | .top | .bot => []
  | .var q => [q]
  | .and φ ψ | .or φ ψ => (pboolVars φ ++ pboolVars ψ).dedup

private theorem hasVar_mem_pboolVars {Q : Type} [DecidableEq Q] (φ : PBool Q) {q : Q}
    (hq : φ.HasVar q) : q ∈ pboolVars φ := by
  induction φ with
  | top | bot => cases hq
  | var r => cases hq; exact List.mem_cons_self
  | and φ ψ ih1 ih2 =>
      cases hq with
      | inl h => exact List.mem_dedup.mpr (List.mem_append_left _ (ih1 h))
      | inr h => exact List.mem_dedup.mpr (List.mem_append_right _ (ih2 h))
  | or φ ψ ih1 ih2 =>
      cases hq with
      | inl h => exact List.mem_dedup.mpr (List.mem_append_left _ (ih1 h))
      | inr h => exact List.mem_dedup.mpr (List.mem_append_right _ (ih2 h))

private def boolAssigns {Q : Type} [DecidableEq Q] : List Q → List (Q → Bool)
  | [] => [fun _ => false]
  | q :: qs => (boolAssigns qs).flatMap fun f =>
      [fun x => if x == q then false else f x, fun x => if x == q then true else f x]

private theorem exists_boolAssigns {Q : Type} [DecidableEq Q] (qs : List Q)
    (val : Q → Bool) : ∃ f ∈ boolAssigns qs, ∀ q ∈ qs, f q = val q := by
  induction qs with
  | nil => exact ⟨fun _ => false, List.mem_cons_self, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons r rs ih =>
      obtain ⟨f, hf_mem, hf_eq⟩ := ih
      refine ⟨fun x => if x == r then val r else f x, ?_, ?_⟩
      · rw [boolAssigns, List.mem_flatMap]
        refine ⟨f, hf_mem, ?_⟩
        cases val r <;> simp
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · simp
        · by_cases hqr : q == r
          · have : q = r := eq_of_beq hqr; subst this; simp
          · simp [hqr, hf_eq q hq']

private theorem pbool_eval_eq_of_boolAssigns {Q : Type} [DecidableEq Q] (φ₁ φ₂ : PBool Q)
    (hchk : (boolAssigns (pboolVars φ₁ ++ pboolVars φ₂).dedup).all
      (fun f => φ₁.eval f == φ₂.eval f) = true) :
    ∀ val : Q → Bool, φ₁.eval val = φ₂.eval val := by
  intro val
  let qs := (pboolVars φ₁ ++ pboolVars φ₂).dedup
  obtain ⟨f, hf_mem, hf_eq⟩ := exists_boolAssigns qs val
  have hc1 : φ₁.eval val = φ₁.eval f := PBool.eval_congr_on _ fun q hq =>
    (hf_eq q (List.mem_dedup.mpr (List.mem_append_left _ (hasVar_mem_pboolVars φ₁ hq)))).symm
  have hc2 : φ₂.eval val = φ₂.eval f := PBool.eval_congr_on _ fun q hq =>
    (hf_eq q (List.mem_dedup.mpr (List.mem_append_right _ (hasVar_mem_pboolVars φ₂ hq)))).symm
  rw [hc1, hc2]
  rw [List.all_eq_true] at hchk
  exact beq_iff_eq.mp (hchk f hf_mem)

/-- `fig6Table` is valid, consistent, and has minimal basis `fig6Basis` whose AFA
`tableToAFA fig6Table fig6Basis` is equivalent to `fig6AFA` (recognizing `L₂` and
compatible with `fig6Table`), while state `nr` (`idx = 5`) violates residuality.
This disproves the `AL*` residuality conjecture (`Lemma 6`) and records both the exact
repaired inequality (`L(A_{nr}) ≠ u⁻¹ L₂`, and `u⁻¹ L₂ ≠ ∅ → u⁻¹ L₂ ⊈ L(A_{nr})`)
and the refutation of the literal `∀ ω, ω⁻¹ L₂ ⊈ L(A_{nr})` wording at `ω = [Fig6Sym.w]`. -/
theorem lemma6_alstar_counterexample :
    ValidTable fig6Table ∧
    IsConsistent fig6Alpha fig6Table ∧
    IsMinimalBasis fig6Alpha fig6Table fig6Basis ∧
    (tableToAFA fig6Table fig6Basis).lang = langL2 ∧
    CompatibleAFA fig6Alpha fig6Table (tableToAFA fig6Table fig6Basis) ∧
    (∀ u : List Fig6Sym,
      ((tableToAFA fig6Table fig6Basis).fromState ⟨5, by decide⟩).lang ≠ residualLang langL2 u) ∧
    (∀ u : List Fig6Sym, (∃ v, residualLang langL2 u v = true) →
      ∃ v, residualLang langL2 u v = true ∧
        ((tableToAFA fig6Table fig6Basis).fromState ⟨5, by decide⟩).eval v = false) ∧
    (∀ v : List Fig6Sym, residualLang langL2 [.w] v = true →
      ((tableToAFA fig6Table fig6Basis).fromState ⟨5, by decide⟩).eval v = true) := by
  have hValid : ValidTable fig6Table := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro s hs p hp
      have : ∀ x ∈ fig6U, ∀ y : List Fig6Sym, y <+: x → y ∈ fig6U := by
        intro x hx y hy
        have hlen : y.length ≤ x.length := hy.length_le
        rcases hy with ⟨t, ht⟩
        have hy_take : y = x.take y.length := by rw [← ht, List.take_left]
        rw [hy_take]
        have hsub : ∀ x ∈ fig6U, ∀ k ≤ x.length, x.take k ∈ fig6U := by decide
        exact hsub x hx y.length hlen
      exact this s hs p hp
    · intro e he q hq
      have : ∀ x ∈ fig6V, ∀ y : List Fig6Sym, y <:+ x → y ∈ fig6V := by
        intro x hx y hy
        have hlen : y.length ≤ x.length := hy.length_le
        rcases hy with ⟨t, ht⟩
        have hy_drop : y = x.drop (x.length - y.length) := by
          have htlen : t.length = x.length - y.length := by
            have hl := congrArg List.length ht
            simp only [List.length_append] at hl
            omega
          rw [← htlen, ← ht, List.drop_left]
        rw [hy_drop]
        have hsub : ∀ x ∈ fig6V, ∀ k ≤ x.length, x.drop k ∈ fig6V := by decide
        exact hsub x hx (x.length - y.length) (Nat.sub_le _ _)
      exact this e he q hq
  have hCons : IsConsistent fig6Alpha fig6Table := by
    intro s₁ hs₁ s₂ hs₂ hrow a ha
    have hchk : fig6U.all (fun x₁ => fig6U.all (fun x₂ =>
        !(rowSig fig6Table x₁ == rowSig fig6Table x₂) ||
        fig6Alpha.all (fun b => rowSig fig6Table (x₁ ++ [b]) == rowSig fig6Table (x₂ ++ [b])))) =
        true := by decide
    rw [List.all_eq_true] at hchk
    have h1 := hchk s₁ hs₁
    rw [List.all_eq_true] at h1
    have h2 := h1 s₂ hs₂
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, List.all_eq_true,
      beq_iff_eq] at h2
    rcases h2 with hne | hall
    · exact absurd hrow hne
    · exact hall a ha
  have hMinBasis : IsMinimalBasis fig6Alpha fig6Table fig6Basis := by
    refine ⟨?_, ?_, ?_⟩
    · decide
    · refine ⟨?_, ?_, ?_⟩
      · have hchk : let D := distinctRowList fig6Table; fig6Basis.all (D.contains ·) = true := by
          decide
        intro p hp
        rw [List.all_eq_true] at hchk
        exact List.contains_iff_mem.mp (hchk p hp)
      · have hchk : fig6U.all (fun s => isGenCheck fig6Table fig6Basis (rowSig fig6Table s)) =
            true := by decide
        intro s hs
        rw [List.all_eq_true] at hchk
        exact beq_iff_eq.mp (hchk s hs)
      · have hchk : fig6U.all (fun s =>
            fig6Alpha.all (fun a => isGenCheck fig6Table fig6Basis (rowSig fig6Table (s ++ [a])))) =
            true := by decide
        intro s hs a ha
        rw [List.all_eq_true] at hchk
        have hs1 := hchk s hs
        rw [List.all_eq_true] at hs1
        exact beq_iff_eq.mp (hs1 a ha)
    · have hwit : ∀ p ∈ fig6Basis,
          (∃ s ∈ fig6U, p = rowSig fig6Table s) ∨
          (∃ a ∈ fig6Alpha, p = rowSig fig6Table ([] ++ [a])) := by decide
      have hfail : fig6Basis.all (fun p => !isGenCheck fig6Table (fig6Basis.erase p) p) = true := by
        decide
      intro p hp hB_erase
      rw [List.all_eq_true] at hfail
      have hfp := hfail p hp
      simp only [Bool.not_eq_true', isGenCheck, beq_eq_false_iff_ne] at hfp
      rcases hwit p hp with ⟨s, hs, rfl⟩ | ⟨a, ha, rfl⟩
      · exact hfp (hB_erase.2.1 s hs)
      · exact hfp (hB_erase.2.2 [] (by decide) a ha)
  let e : Fin fig6Basis.length ≃ Fig6State :=
    ⟨fig6StateOfFin, fig6FinOfState, fig6StateOfFin_leftInv, fig6StateOfFin_rightInv⟩
  have hF : ∀ i, (tableToAFA fig6Table fig6Basis).F i = fig6AFA.F (e i) := by
    have hchk : (List.finRange fig6Basis.length).all (fun i' =>
        (tableToAFA fig6Table fig6Basis).F i' == fig6AFA.F (e i')) = true := by decide
    intro i
    rw [List.all_eq_true] at hchk
    exact beq_iff_eq.mp (hchk i (List.mem_finRange i))
  have hδ : ∀ i a (val : Fig6State → Bool),
      (((tableToAFA fig6Table fig6Basis).delta i a).map e).eval val =
      (fig6AFA.delta (e i) a).eval val := by
    have hchk : (List.finRange fig6Basis.length).all (fun i' =>
        fig6Alpha.all (fun a' =>
          let φ₁ := ((tableToAFA fig6Table fig6Basis).delta i' a').map e
          let φ₂ := fig6AFA.delta (e i') a'
          (boolAssigns (pboolVars φ₁ ++ pboolVars φ₂).dedup).all
            (fun f => φ₁.eval f == φ₂.eval f))) = true := by decide
    intro i a val
    rw [List.all_eq_true] at hchk
    have h1 := hchk i (List.mem_finRange i)
    rw [List.all_eq_true] at h1
    exact pbool_eval_eq_of_boolAssigns _ _ (h1 a (fig6Alpha_complete a)) val
  have hstate_eq : ∀ (i : Fin fig6Basis.length) (w : List Fig6Sym),
      (tableToAFA fig6Table fig6Basis).evalConfig (.var i) w =
      fig6AFA.evalConfig (.var (e i)) w :=
    fig6_bisim_evalConfig (tableToAFA fig6Table fig6Basis) fig6AFA e hF hδ
  have hQ0 : ∀ val : Fig6State → Bool,
      ((tableToAFA fig6Table fig6Basis).Q0.map e).eval val =
      (fig6AFA.Q0).eval val := by
    have hchk :
        let φ₁ := (tableToAFA fig6Table fig6Basis).Q0.map e
        let φ₂ := fig6AFA.Q0
        (boolAssigns (pboolVars φ₁ ++ pboolVars φ₂).dedup).all
          (fun f => φ₁.eval f == φ₂.eval f) = true := by decide
    exact pbool_eval_eq_of_boolAssigns _ _ hchk
  have hlang : (tableToAFA fig6Table fig6Basis).lang = langL2 := by
    funext w
    rw [← fig6AFA_lang_eq_L2]
    change (tableToAFA fig6Table fig6Basis).evalConfig (tableToAFA fig6Table fig6Basis).Q0 w =
      fig6AFA.evalConfig fig6AFA.Q0 w
    rw [AFA.evalConfig_eq_eval, AFA.evalConfig_eq_eval]
    have h1 : (tableToAFA fig6Table fig6Basis).Q0.eval
        (fun i => (tableToAFA fig6Table fig6Basis).evalConfig (.var i) w) =
        ((tableToAFA fig6Table fig6Basis).Q0.map e).eval (fun q => fig6AFA.evalConfig (.var q) w) := by
      rw [PBool.eval_map]
      apply PBool.eval_congr_on
      intro i _
      exact hstate_eq i w
    rw [h1, hQ0]
  have hcompat : CompatibleAFA fig6Alpha fig6Table (tableToAFA fig6Table fig6Basis) := by
    intro s _ e_col _
    refine ⟨congrFun hlang (s ++ e_col), fun a _ => congrFun hlang (s ++ [a] ++ e_col)⟩
  have hnr_lang : ∀ w : List Fig6Sym,
      ((tableToAFA fig6Table fig6Basis).fromState ⟨5, by decide⟩).eval w =
      match w with | .rnr :: xs => isAllOmega xs | _ => false := by
    intro w
    dsimp only [AFA.eval, AFA.fromState]
    rw [AFA.fromConfig_evalConfig]
    dsimp only [AFA.fromConfig]
    rw [hstate_eq ⟨5, by decide⟩ w]
    exact fig6AFA_nr w
  have hnr_not_res : ∀ u : List Fig6Sym,
      ((tableToAFA fig6Table fig6Basis).fromState ⟨5, by decide⟩).lang ≠ residualLang langL2 u := by
    intro u heq
    have h1 : langL2 (u ++ [.rnr]) = true := by
      have hnr1 : ((tableToAFA fig6Table fig6Basis).fromState ⟨5, by decide⟩).eval [.rnr] = true :=
        hnr_lang [.rnr]
      change ((tableToAFA fig6Table fig6Basis).fromState ⟨5, by decide⟩).lang [.rnr] = true at hnr1
      rw [heq] at hnr1
      exact hnr1
    obtain ⟨y, hy_mem, z, hyz, hz_om⟩ := (langL2_iff (u ++ [.rnr])).mp h1
    have hz_nil : z = [] := by
      cases z with
      | nil => rfl
      | cons a zs =>
          have hlast_eq := congrArg List.getLast? hyz
          have h1' : (u ++ [Fig6Sym.rnr]).getLast? = some Fig6Sym.rnr := by
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
          have h2' : (y ++ a :: zs).getLast? = (a :: zs).getLast? := by
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rw [h1', h2'] at hlast_eq
          have ha_om : ∀ xs : List Fig6Sym, isAllOmega xs = true →
              ∀ x, xs.getLast? = some x → x = .w := by
            intro xs hxs x hx
            induction xs with
            | nil => cases hx
            | cons b xs ih =>
                cases b <;> try cases hxs
                cases xs with
                | nil => simp at hx; exact hx.symm
                | cons c cs => exact ih hxs (by simpa using hx)
          have h_w := ha_om (a :: zs) hz_om .rnr hlast_eq.symm
          cases h_w
    subst hz_nil
    rw [List.append_nil] at hyz
    have h_u_cases : u = [.sc, .snr] ∨ u = [.sc1f, .snr] ∨ u = [.sc1w, .snr] ∨
        u = [.sc2f, .snr] ∨ u = [.sc2w, .snr] := by
      have hy_rnr : y.getLast? = some .rnr := by rw [← hyz]; simp
      have h_filt : ∀ w ∈ l2BaseWords, w.getLast? = some .rnr →
          w.dropLast = [.sc, .snr] ∨ w.dropLast = [.sc1f, .snr] ∨ w.dropLast = [.sc1w, .snr] ∨
          w.dropLast = [.sc2f, .snr] ∨ w.dropLast = [.sc2w, .snr] := by decide
      have hu_drop : u = y.dropLast := by
        have := congrArg List.dropLast hyz
        simpa using this
      rw [hu_drop]
      exact h_filt y hy_mem hy_rnr
    obtain ⟨v_wit, hv_true, hv_false⟩ : ∃ v, residualLang langL2 u v = true ∧
        ((tableToAFA fig6Table fig6Basis).fromState ⟨5, by decide⟩).eval v = false := by
      rcases h_u_cases with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨[.w, .w], by decide, by rw [hnr_lang]⟩
    have h1 := congrFun heq v_wit
    change ((tableToAFA fig6Table fig6Basis).fromState ⟨5, by decide⟩).eval v_wit =
      residualLang langL2 u v_wit at h1
    rw [hv_true, hv_false] at h1
    cases h1
  have hnr_nonempty_not_sub : ∀ u : List Fig6Sym, (∃ v, residualLang langL2 u v = true) →
      ∃ v, residualLang langL2 u v = true ∧
        ((tableToAFA fig6Table fig6Basis).fromState ⟨5, by decide⟩).eval v = false := by
    intro u ⟨v₀, hv₀⟩
    by_cases hsub : ∀ v, residualLang langL2 u v = true →
        ((tableToAFA fig6Table fig6Basis).fromState ⟨5, by decide⟩).eval v = true
    · exfalso
      have hv₀_nr := hsub v₀ hv₀
      rw [hnr_lang] at hv₀_nr
      rcases v₀ with _ | ⟨a, xs⟩
      · cases hv₀_nr
      · cases a <;> try cases hv₀_nr
        -- v₀ = .rnr :: xs with isAllOmega xs = true, so u ++ [.rnr] ∈ L₂
        obtain ⟨y, hy_mem, z, hyz, hz_om⟩ := (langL2_iff (u ++ .rnr :: xs)).mp hv₀
        -- No base word contains `.rnr` before the end
        have h_u_cases : u = [.sc, .snr] ∨ u = [.sc1f, .snr] ∨ u = [.sc1w, .snr] ∨
            u = [.sc2f, .snr] ∨ u = [.sc2w, .snr] := by
          have hno_rnr_prefix : ∀ w ∈ l2BaseWords,
              ∀ p s, w = p ++ .rnr :: s → s = [] ∧
                (p = [.sc, .snr] ∨ p = [.sc1f, .snr] ∨ p = [.sc1w, .snr] ∨
                 p = [.sc2f, .snr] ∨ p = [.sc2w, .snr]) := by
            intro w hw p s hps
            have hchk : l2BaseWords.all (fun w' =>
                (List.range (w'.length + 1)).all (fun k =>
                  if ((w'.drop k).head? == some Fig6Sym.rnr) then
                    (w'.drop (k + 1) == []) &&
                    (w'.take k == [.sc, .snr] || w'.take k == [.sc1f, .snr] ||
                     w'.take k == [.sc1w, .snr] || w'.take k == [.sc2f, .snr] ||
                     w'.take k == [.sc2w, .snr])
                  else true)) = true := by decide
            rw [List.all_eq_true] at hchk
            have h1 := hchk w hw
            rw [List.all_eq_true] at h1
            have hk := h1 p.length (List.mem_range.mpr (by
              have hl := congrArg List.length hps; simp at hl; omega))
            have hdrop : w.drop p.length = .rnr :: s := by
              rw [hps, List.drop_left]
            simp only [hdrop, List.head?_cons, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
              Bool.or_eq_true, beq_iff_eq] at hk
            rcases hk with ⟨hk1, hk2⟩
            have hs_nil : s = [] := by
              have hdrop1 : w.drop (p.length + 1) = s := by
                rw [hps, show p ++ Fig6Sym.rnr :: s = (p ++ [Fig6Sym.rnr]) ++ s from by simp,
                    List.drop_left' (by simp)]
              rwa [hdrop1] at hk1
            have hp_take : w.take p.length = p := by
              rw [hps, List.take_left]
            rw [hp_take] at hk2
            exact ⟨hs_nil, by tauto⟩
          -- Since `z` has only `.w`, `.rnr` in `u ++ .rnr :: xs` must come from `y`!
          have h_rnr_in_y : ∃ p s, y = p ++ .rnr :: s ∧ p = u := by
            have hy_le : y.length ≤ u.length + 1 := by
              by_contra hgt
              have hlt : u.length + 1 ≤ y.length := by omega
              have hget_u : (u ++ .rnr :: xs)[u.length]'(by simp) = .rnr := by simp
              have hget_y : (y ++ z)[u.length]'(by rw [← hyz]; simp) = y[u.length]'(by omega) := by
                rw [List.getElem_append_left (by omega)]
              have hy_rnr : y[u.length]'(by omega) = .rnr := by
                have := congrArg (fun l => l[u.length]?) hyz
                rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                    List.getElem?_cons_zero, List.getElem?_append_left (by omega),
                    List.getElem?_eq_getElem (by omega)] at this
                exact Option.some.inj this.symm
              -- Check whether `.rnr` can occur in `y` at index `< y.length`
              have hy_prefix : ∃ s, y = y.take u.length ++ .rnr :: s := by
                refine ⟨y.drop (u.length + 1), ?_⟩
                have htake := List.take_append_drop u.length y
                have hdrop : y.drop u.length = .rnr :: y.drop (u.length + 1) :=
                  List.drop_eq_getElem_cons (by omega) |>.trans (by rw [hy_rnr])
                rw [← hdrop]
                exact htake.symm
              obtain ⟨s, hs⟩ := hy_prefix
              obtain ⟨hs_nil, _⟩ := hno_rnr_prefix y hy_mem (y.take u.length) s hs
              have h_ylen : y.length = u.length + 1 := by
                have hlen := congrArg List.length hs
                rw [hs_nil, List.length_append, List.length_cons, List.length_nil,
                    List.length_take] at hlen
                omega
              omega
            -- Also `y.length > u.length` because otherwise `z` starts at `<= u.length`, putting `.rnr` in `z`!
            have hy_gt : u.length < y.length := by
              by_contra hle
              have hle' : y.length ≤ u.length := by omega
              have hget_eq := congrArg (fun l => l[u.length]?) hyz
              rw [List.getElem?_append_right (by omega), Nat.sub_self, List.getElem?_cons_zero,
                  List.getElem?_append_right hle'] at hget_eq
              have hmem_z : .rnr ∈ z := by
                cases hzg : z[u.length - y.length]? with
                | none => rw [hzg] at hget_eq; cases hget_eq
                | some c =>
                    rw [hzg] at hget_eq
                    cases hget_eq
                    exact (List.mem_iff_getElem?).mpr ⟨_, hzg⟩
              have hz_no_rnr_aux : ∀ l : List Fig6Sym, isAllOmega l = true →
                  ∀ x ∈ l, x = .w := by
                intro l hl x hx
                induction l with
                | nil => cases hx
                | cons b ls ih =>
                    cases b <;> try cases hl
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · rfl
                    · exact ih hl hx'
              cases hz_no_rnr_aux z hz_om .rnr hmem_z
            have hle_eq : y.length = u.length + 1 := by omega
            have htake_u : y.take u.length = u := by
              have := congrArg (List.take u.length) hyz
              rw [List.take_left, List.take_append_of_le_length (by omega)] at this
              exact this.symm
            have hlast : y[u.length]'(by omega) = .rnr := by
              have := congrArg (fun l => l[u.length]?) hyz
              rw [List.getElem?_append_right (by omega), Nat.sub_self, List.getElem?_cons_zero,
                  List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)] at this
              exact Option.some.inj this.symm
            refine ⟨u, y.drop (u.length + 1), ?_, rfl⟩
            have hdrop : y.drop u.length = .rnr :: y.drop (u.length + 1) :=
              (List.drop_eq_getElem_cons (by omega)).trans (by rw [hlast])
            conv_lhs => rw [← List.take_append_drop u.length y, htake_u, hdrop]
          obtain ⟨p, s, hps, rfl⟩ := h_rnr_in_y
          exact (hno_rnr_prefix y hy_mem p s hps).2
        rcases h_u_cases with rfl | rfl | rfl | rfl | rfl <;>
          (have hww := hsub [.w, .w] (by decide); rw [hnr_lang] at hww; cases hww)
    · by_contra hnone
      apply hsub
      intro v hv
      by_contra hne
      exact hnone ⟨v, hv, Bool.eq_false_iff.mpr hne⟩
  have h_omega_vac : ∀ v : List Fig6Sym, residualLang langL2 [.w] v = true →
      ((tableToAFA fig6Table fig6Basis).fromState ⟨5, by decide⟩).eval v = true := by
    intro v hv
    exfalso
    obtain ⟨y, hy_mem, z, hyz, _⟩ := (langL2_iff ([Fig6Sym.w] ++ v)).mp hv
    have hy_head : ∀ w ∈ l2BaseWords, w.head? ≠ some Fig6Sym.w := by decide
    rcases y with _ | ⟨a, ys⟩
    · exact absurd hy_mem (by decide)
    · have ha : a = .w := Option.some.inj (congrArg List.head? hyz).symm
      exact hy_head (a :: ys) hy_mem (by simp [ha])
  exact ⟨hValid, hCons, hMinBasis, hlang, hcompat, hnr_not_res, hnr_nonempty_not_sub, h_omega_vac⟩

/-! ## Section 2: Reverse Language Regularity & Suffix-Lattice Bounds -/

/-- Reverse language `L^R(w) := L(w.reverse)` (Section 4.2). -/
def reverseLang {α : Type} (L : List α → Bool) : List α → Bool :=
  fun w => L w.reverse

/-- Reverse powerset DFA recognizing `reverseLang M.lang` in `2 ^ |Q|` states. -/
def revPowersetDFA {α Q : Type} (M : AngDFA α Q) : AngDFA α (Q → Bool) where
  start := M.accept
  step S a := fun q => S (M.step q a)
  accept S := S M.start

/-- Running `revPowersetDFA M` from `S` on `w` evaluates `S (M.runFrom q w.reverse)`. -/
theorem revPowersetDFA_runFrom {α Q : Type} (M : AngDFA α Q) (S : Q → Bool) (w : List α) :
    (revPowersetDFA M).runFrom S w = fun q => S (M.runFrom q w.reverse) := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih =>
      rw [AngDFA.runFrom_cons, ih]
      funext q
      simp only [revPowersetDFA, List.reverse_cons, M.runFrom_append, AngDFA.runFrom_cons,
        AngDFA.runFrom_nil]

/-- `revPowersetDFA M` recognizes `reverseLang M.lang` identically. -/
theorem revPowersetDFA_lang {α Q : Type} (M : AngDFA α Q) :
    (revPowersetDFA M).lang = reverseLang M.lang := by
  funext w
  change ((revPowersetDFA M).runFrom M.accept w) M.start = M.accept (M.runFrom M.start w.reverse)
  rw [revPowersetDFA_runFrom]

/-- Any `n`-state DFA recognizing `L` certifies `Finite (NerodeState (reverseLang L))` and
`1 ≤ nerodeIndex (reverseLang L) ≤ 2 ^ n`. In particular `κ̂_L ≤ 2 ^ κ_L`. -/
theorem reverseLang_nerode_bounds {α Q : Type} [Fintype Q] (M : AngDFA α Q)
    {L : List α → Bool} (hL : M.lang = L) :
    Finite (NerodeState (reverseLang L)) ∧
    1 ≤ nerodeIndex (reverseLang L) ∧
    nerodeIndex (reverseLang L) ≤ 2 ^ Fintype.card Q := by
  classical
  have hrev := dfa_card_ge_nerodeIndex (revPowersetDFA M) (revPowersetDFA_lang M |>.trans (by
    rw [hL]))
  have hcard : Fintype.card (Q → Bool) = 2 ^ Fintype.card Q := by
    simp [Fintype.card_bool]
  exact ⟨hrev.1, hrev.2.1, hcard ▸ hrev.2.2⟩

/-- Regularity of `L` implies `Finite (NerodeState (reverseLang L))` and `1 ≤ κ̂_L ≤ 2 ^ κ_L`. -/
theorem regular_reverseLang_bounds {α : Type} {L : List α → Bool}
    (hReg : AngDFA.IsRegularLang L) :
    Finite (NerodeState (reverseLang L)) ∧
    1 ≤ nerodeIndex (reverseLang L) ∧
    nerodeIndex (reverseLang L) ≤ 2 ^ nerodeIndex L := by
  obtain ⟨hfin, hpos⟩ := regular_nerodeState_finite hReg
  let _inst : Fintype (NerodeState L) := Fintype.ofFinite (NerodeState L)
  have h := reverseLang_nerode_bounds (minDFA L) (minDFA_lang_eq L)
  have hcard : Fintype.card (NerodeState L) = nerodeIndex L :=
    (minDFA_minimal L).2
  exact ⟨h.1, h.2.1, hcard ▸ h.2.2⟩

/-! ## Section 3: The `AL**` Algorithm, Lemmas 7–9 & Repaired Theorem 2 -/

/-- Minimally Adequate Teacher (`MAT`) oracle for alternating finite automata (`AL**`). -/
structure AFAMAT (α : Type) where
  -- Membership query oracle.
  mq : List α → Bool
  -- Equivalence query oracle over finite-state AFA hypotheses.
  eq : ∀ {k : Nat}, AFA α (Fin k) → Option (List α)

/-- Soundness and counterexample length bound `m` for an `AFAMAT` relative to `L`. -/
def CorrectAFAMAT {α : Type} (L : List α → Bool) (m : Nat) (mat : AFAMAT α) : Prop :=
  (∀ w : List α, mat.mq w = L w) ∧
  (∀ {k : Nat} (A : AFA α (Fin k)), mat.eq A = none ↔ A.lang = L) ∧
  (∀ {k : Nat} (A : AFA α (Fin k)) {γ : List α},
    mat.eq A = some γ → A.eval γ ≠ L γ ∧ γ.length ≤ m)

/-- Internal state of `AL**` with deduplicated `MQ` cache and query counters. -/
structure ALState (α : Type) where
  -- Prefix-closed access rows `U`.
  U : List (List α)
  -- Suffix-closed column experiments `V`.
  V : List (List α)
  -- Deduplicated cache of queried `(word, mq word)` pairs.
  cache : List (List α × Bool)
  -- Number of counterexamples processed.
  ceCount : Nat
  -- Total number of equivalence queries issued (both `A^P(T)` and `A^{P'}(T)`).
  eqCount : Nat

/-- Lookup valuation in `ALState.cache`. -/
def ALState.cacheEval {α : Type} [DecidableEq α] (cache : List (List α × Bool))
    (w : List α) : Bool :=
  match cache.find? (fun p => p.1 == w) with
  | some p => p.2
  | none => false

/-- Observation table backed by `ALState`. -/
def ALState.toTable {α : Type} [DecidableEq α] (st : ALState α) : ObsTable α :=
  ⟨st.U, st.V, ALState.cacheEval st.cache⟩

/-- Query `w` through `mat.mq` only when not already in `cache`. -/
def queryWordAFA {α : Type} [DecidableEq α] (mat : AFAMAT α)
    (cache : List (List α × Bool)) (w : List α) : List (List α × Bool) :=
  if cache.any (fun p => p.1 == w) then cache else (w, mat.mq w) :: cache

/-- Populate the cache on all upper `(U × V)` and lower `(U Σ × V)` entries. -/
def fillTableCacheAFA {α : Type} [DecidableEq α] (alpha : List α) (mat : AFAMAT α)
    (U V : List (List α)) (cache : List (List α × Bool)) : List (List α × Bool) :=
  let cache1 := U.foldl (fun c u => V.foldl (fun c' v => queryWordAFA mat c' (u ++ v)) c) cache
  U.foldl (fun c u =>
    alpha.foldl (fun c1 a =>
      V.foldl (fun c2 v => queryWordAFA mat c2 (u ++ [a] ++ v)) c1) c) cache1

/-- Initial `AL**` state with `U = [[]]`, `V = [[]]`, and populated initial cache. -/
def initALState {α : Type} [DecidableEq α] (alpha : List α) (mat : AFAMAT α) : ALState α :=
  ⟨[[]], [[]], fillTableCacheAFA alpha mat [[]] [[]] [], 0, 0⟩

/-- Find an unclosed lower row `u ++ [a]` not generated by `Rows_high(T)`. -/
def findUnclosedP {α : Type} (alpha : List α) (tbl : ObsTable α) : Option (List α) :=
  let rows := distinctRowList tbl
  tbl.S.findSome? fun u =>
    alpha.findSome? fun a =>
      if isGenCheck tbl rows (rowSig tbl (u ++ [a])) then none else some (u ++ [a])

/-- Inner closing loop of `AL**` (lines 5–9 of Algorithm 2). -/
def alCloseLoop {α : Type} [DecidableEq α] :
    Nat → List α → AFAMAT α → ALState α → ALState α
  | 0, _, _, st => st
  | fuel + 1, alpha, mat, st =>
      match findUnclosedP alpha st.toTable with
      | none => st
      | some ua =>
          let U' := st.U ++ [ua]
          let c' := fillTableCacheAFA alpha mat U' st.V st.cache
          alCloseLoop fuel alpha mat ⟨U', st.V, c', st.ceCount, st.eqCount⟩

/-- Greedy inclusion-minimal basis extractor over `distinctRowList tbl`. -/
def greedyDropBasis {α : Type} (alpha : List α) (tbl : ObsTable α) :
    List (List Bool) → List (List Bool) → List (List Bool)
  | [], P => P
  | r :: rs, P =>
      let P' := P.erase r
      if isBasisCheck alpha tbl P' then greedyDropBasis alpha tbl rs P'
      else greedyDropBasis alpha tbl rs P

/-- Construct an inclusion-minimal basis `P ⊆ Rows_high(T)` (line 10 of Algorithm 2). -/
def findMinimalBasis {α : Type} (alpha : List α) (tbl : ObsTable α) : List (List Bool) :=
  greedyDropBasis alpha tbl (distinctRowList tbl) (distinctRowList tbl)

/-- Add all suffixes of `w` not yet present in `V` (`V ← V ∪ Suffs(w)`). -/
def addSuffixesList {α : Type} [DecidableEq α] (V : List (List α)) (w : List α) :
    List (List α) :=
  (List.range (w.length + 1)).foldl
    (fun acc i => let s := w.drop i; if acc.contains s then acc else s :: acc) V

/-- Output bundle returned by `alStarStarLearn`. -/
structure ALStarResult (α : Type) where
  -- Number of states in the learned RAFA.
  stateCount : Nat
  -- Learned residual alternating finite automaton.
  hyp : AFA α (Fin stateCount)
  -- Final learner state containing `U`, `V`, `cache`, `ceCount`, and `eqCount`.
  finalState : ALState α

/-- Outer equivalence-query loop of `AL**` (lines 3–22 of Algorithm 2). -/
def alStarStarLoop {α : Type} [DecidableEq α] :
    Nat → Nat → List α → AFAMAT α → ALState α → Option (ALStarResult α)
  | 0, _, _, _, _ => none
  | eqFuel + 1, closeFuel, alpha, mat, st =>
      let st1 := alCloseLoop closeFuel alpha mat st
      let tbl := st1.toTable
      let P := findMinimalBasis alpha tbl
      let AP := tableToAFA tbl P
      let eq1 := st1.eqCount + 1
      match mat.eq AP with
      | some w =>
          let V' := addSuffixesList st1.V w
          let c' := fillTableCacheAFA alpha mat st1.U V' st1.cache
          alStarStarLoop eqFuel closeFuel alpha mat ⟨st1.U, V', c', st1.ceCount + 1, eq1⟩
      | none =>
          let P' := distinctRowList tbl
          let AP' := tableToAFA tbl P'
          let eq2 := eq1 + 1
          match mat.eq AP' with
          | none =>
              some ⟨P.length, AP, ⟨st1.U, st1.V, st1.cache, st1.ceCount, eq2⟩⟩
          | some w =>
              let V' := addSuffixesList st1.V w
              let c' := fillTableCacheAFA alpha mat st1.U V' st1.cache
              alStarStarLoop eqFuel closeFuel alpha mat ⟨st1.U, V', c', st1.ceCount + 1, eq2⟩

/-- Computable `AL**` learner parameterized by `eqBound` and `closeBound`. -/
def alStarStarLearn {α : Type} [DecidableEq α] (eqBound closeBound : Nat)
    (alpha : List α) (mat : AFAMAT α) : Option (ALStarResult α) :=
  alStarStarLoop eqBound closeBound alpha mat (initALState alpha mat)

/-! ### Cache, Row-Distinctness & Suffix-Closure Invariants -/

private theorem findSome?_eq_none_iff' {β γ : Type} (l : List β) (f : β → Option γ) :
    l.findSome? f = none ↔ ∀ x ∈ l, f x = none := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.findSome?_cons, List.mem_cons, forall_eq_or_imp]
      cases hfx : f x with
      | none => simp [ih]
      | some _ => simp

private theorem findSome?_eq_some_spec' {β γ : Type} (l : List β) (f : β → Option γ) {y : γ}
    (h : l.findSome? f = some y) : ∃ x ∈ l, f x = some y := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
      simp only [List.findSome?_cons] at h
      cases hfx : f x with
      | none =>
          rw [hfx] at h
          obtain ⟨z, hz_mem, hz_eq⟩ := ih h
          exact ⟨z, List.mem_cons_of_mem x hz_mem, hz_eq⟩
      | some v =>
          rw [hfx] at h
          cases h
          exact ⟨x, List.mem_cons_self, hfx⟩

/-- Soundness of `findUnclosedP`. -/
theorem findUnclosedP_some_spec {α : Type} (alpha : List α) (tbl : ObsTable α) {ua : List α}
    (h : findUnclosedP alpha tbl = some ua) :
    ∃ u ∈ tbl.S, ∃ a ∈ alpha, ua = u ++ [a] ∧
      evalRows tbl (bP tbl (distinctRowList tbl) (rowSig tbl (u ++ [a]))) ≠ rowSig tbl (u ++ [a]) := by
  unfold findUnclosedP at h
  obtain ⟨u, hu_mem, hu_eq⟩ := findSome?_eq_some_spec' tbl.S _ h
  obtain ⟨a, ha_mem, ha_eq⟩ := findSome?_eq_some_spec' alpha _ hu_eq
  split_ifs at ha_eq with hgen
  cases ha_eq
  refine ⟨u, hu_mem, a, ha_mem, rfl, ?_⟩
  simp only [isGenCheck, beq_iff_eq] at hgen
  exact hgen

/-- Completeness of `findUnclosedP`: returning `none` means `distinctRowList tbl` is a basis. -/
theorem findUnclosedP_none_iff {α : Type} (alpha : List α) (tbl : ObsTable α) :
    findUnclosedP alpha tbl = none ↔ IsBasis alpha tbl (distinctRowList tbl) := by
  unfold findUnclosedP IsBasis
  rw [findSome?_eq_none_iff']
  constructor
  · intro h
    refine ⟨fun _ hp => hp, fun s hs => ?_, fun s hs a ha => ?_⟩
    · have hs_mem : rowSig tbl s ∈ distinctRowList tbl :=
        (mem_distinctRowList_iff tbl _).mpr ⟨s, hs, rfl⟩
      have hgen : ∃ φ : PBool (List Bool),
          (∀ p, φ.HasVar p → p ∈ distinctRowList tbl) ∧ evalRows tbl φ = rowSig tbl s :=
        ⟨.var (rowSig tbl s), fun p hp => by cases hp; exact hs_mem, by
          apply List.ext_getElem (by rw [evalRows_length, rowSig_length])
          intro j hj1 hj2
          simp only [evalRows, evalRowAt, rowSig, PBool.eval, List.getElem_map, List.getElem_range]
          have hj_map : j < (List.map (fun e => tbl.T (s ++ e)) tbl.E).length := by
            simpa [rowSig] using hj2
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_map, List.getElem_map,
              Option.getD_some]⟩
      exact (isGenByBasis_iff_bP tbl (distinctRowList tbl) (rowSig tbl s)
        (rowSig_length tbl s)).mp hgen
    · have ha_none := (findSome?_eq_none_iff' alpha _).mp (h s hs) a ha
      split_ifs at ha_none with hgen
      simpa only [isGenCheck, beq_iff_eq] using hgen
  · intro ⟨_, _, hclosed⟩ s hs
    rw [findSome?_eq_none_iff']
    intro a ha
    have hgen : isGenCheck tbl (distinctRowList tbl) (rowSig tbl (s ++ [a])) = true := by
      simp only [isGenCheck, beq_iff_eq]
      exact hclosed s hs a ha
    simp only [hgen, ↓reduceIte]

/-- Monotonicity of `IsBasis` under enlarging `P` within `distinctRowList tbl`. -/
theorem isBasis_mono {α : Type} (alpha : List α) (tbl : ObsTable α)
    {P₁ P₂ : List (List Bool)} (hsub : ∀ p ∈ P₁, p ∈ P₂)
    (hP₂ : ∀ p ∈ P₂, p ∈ distinctRowList tbl) (hB₁ : IsBasis alpha tbl P₁) :
    IsBasis alpha tbl P₂ := by
  refine ⟨hP₂, fun s hs => ?_, fun s hs a ha => ?_⟩
  · have h1 := hB₁.2.1 s hs
    exact (isGenByBasis_iff_bP tbl P₂ _ (rowSig_length tbl s)).mp
      ⟨bP tbl P₁ (rowSig tbl s), fun p hp => hsub p (hasVar_bP_mem tbl P₁ _ hp), h1⟩
  · have h1 := hB₁.2.2 s hs a ha
    exact (isGenByBasis_iff_bP tbl P₂ _ (rowSig_length tbl (s ++ [a]))).mp
      ⟨bP tbl P₁ (rowSig tbl (s ++ [a])), fun p hp => hsub p (hasVar_bP_mem tbl P₁ _ hp), h1⟩

private theorem greedyDropBasis_spec {α : Type} (alpha : List α) (tbl : ObsTable α) :
    ∀ (cand P : List (List Bool)), P.Nodup → IsBasis alpha tbl P →
      (∀ r ∈ P, r ∈ cand → True) →
      (∀ r ∈ P, r ∉ cand → ¬ IsBasis alpha tbl (P.erase r)) →
      let res := greedyDropBasis alpha tbl cand P
      (∀ p ∈ res, p ∈ P) ∧ res.Nodup ∧ IsBasis alpha tbl res ∧
        ∀ p ∈ res, ¬ IsBasis alpha tbl (res.erase p) := by
  intro cand
  induction cand with
  | nil =>
      intro P hnd hB _ hnot
      exact ⟨fun _ h => h, hnd, hB, fun p hp => hnot p hp (List.not_mem_nil)⟩
  | cons r rs ih =>
      intro P hnd hB _ hnot
      dsimp only [greedyDropBasis]
      split_ifs with hdrop
      · have hB' : IsBasis alpha tbl (P.erase r) := (isBasisCheck_eq_true_iff _ _ _).mp hdrop
        have hnd' : (P.erase r).Nodup := hnd.erase r
        have hnot' : ∀ x ∈ P.erase r, x ∉ rs → ¬ IsBasis alpha tbl ((P.erase r).erase x) := by
          intro x hx_mem hx_not hsubB
          have hx_in_P : x ∈ P := List.mem_of_mem_erase hx_mem
          have hx_ne_r : x ≠ r := by
            intro heq; subst heq
            exact hnd.not_mem_erase hx_mem
          have hx_not_cand : x ∉ r :: rs := by
            simp only [List.mem_cons]
            rintro (rfl | h)
            · exact hx_ne_r rfl
            · exact hx_not h
          have hsub_P : ∀ p ∈ (P.erase r).erase x, p ∈ P.erase x := by
            intro p hp
            rw [List.erase_comm] at hp
            exact List.mem_of_mem_erase hp
          have hP_sub : ∀ p ∈ P.erase x, p ∈ distinctRowList tbl := fun p hp =>
            hB.1 p (List.mem_of_mem_erase hp)
          exact hnot x hx_in_P hx_not_cand (isBasis_mono alpha tbl hsub_P hP_sub hsubB)
        have hrec := ih (P.erase r) hnd' hB' (fun _ _ _ => trivial) hnot'
        exact ⟨fun p hp => List.mem_of_mem_erase (hrec.1 p hp), hrec.2⟩
      · have hnot' : ∀ x ∈ P, x ∉ rs → ¬ IsBasis alpha tbl (P.erase x) := by
          intro x hx_P hx_not hB_x
          by_cases hxr : x = r
          · subst hxr
            rw [← isBasisCheck_eq_true_iff] at hB_x
            exact absurd hB_x hdrop
          · exact hnot x hx_P (by simp [hxr, hx_not]) hB_x
        exact ih P hnd hB (fun _ _ _ => trivial) hnot'

/-- `findMinimalBasis` produces a duplicate-free minimal basis contained in `distinctRowList tbl`. -/
theorem findMinimalBasis_spec {α : Type} (alpha : List α) (tbl : ObsTable α)
    (hB : IsBasis alpha tbl (distinctRowList tbl)) :
    (∀ p ∈ findMinimalBasis alpha tbl, p ∈ distinctRowList tbl) ∧
    IsMinimalBasis alpha tbl (findMinimalBasis alpha tbl) := by
  have h := greedyDropBasis_spec alpha tbl (distinctRowList tbl) (distinctRowList tbl)
    (distinctRowList_nodup tbl) hB (fun _ _ _ => trivial)
    (fun r hr hr_not => absurd hr hr_not)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Cache soundness and monotonicity for `queryWordAFA` and `fillTableCacheAFA`. -/
theorem queryWordAFA_preserves {α : Type} [DecidableEq α] (L : List α → Bool) (mat : AFAMAT α)
    (hMQ : ∀ w, mat.mq w = L w) (cache : List (List α × Bool)) (w : List α)
    (hsound : ∀ p ∈ cache, p.2 = L p.1) (hnodup : (cache.map Prod.fst).Nodup) :
    (∀ p ∈ queryWordAFA mat cache w, p.2 = L p.1) ∧
    ((queryWordAFA mat cache w).map Prod.fst).Nodup ∧
    (∀ x ∈ cache, x ∈ queryWordAFA mat cache w) ∧
    (∃ b, (w, b) ∈ queryWordAFA mat cache w) ∧
    (∀ p ∈ queryWordAFA mat cache w, p ∈ cache ∨ p.1 = w) := by
  unfold queryWordAFA
  split_ifs with hAny
  · obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hAny
    have hpw : p.1 = w := eq_of_beq hp_eq
    refine ⟨hsound, hnodup, fun _ hx => hx, ⟨p.2, hpw ▸ Prod.eta p ▸ hp_mem⟩, fun _ hp => Or.inl hp⟩
  · have hw_not : w ∉ cache.map Prod.fst := by
      intro hm
      obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_map.mp hm
      exact hAny (List.any_eq_true.mpr ⟨p, hp_mem, beq_iff_eq.mpr hp_eq⟩)
    refine ⟨?_, ?_, ?_, ⟨mat.mq w, List.mem_cons_self⟩, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hMQ w
      · exact hsound p hp'
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨hw_not, hnodup⟩
    · intro x hx; exact List.mem_cons_of_mem _ hx
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Or.inr rfl
      · exact Or.inl hp'

private theorem foldl_V_cache {α : Type} [DecidableEq α] (L : List α → Bool) (mat : AFAMAT α)
    (hMQ : ∀ w, mat.mq w = L w) (pfx : List α) (V : List (List α)) (cache : List (List α × Bool))
    (hsound : ∀ p ∈ cache, p.2 = L p.1) (hnodup : (cache.map Prod.fst).Nodup) :
    let res := V.foldl (fun c' v => queryWordAFA mat c' (pfx ++ v)) cache
    (∀ p ∈ res, p.2 = L p.1) ∧
    (res.map Prod.fst).Nodup ∧
    (∀ x ∈ cache, x ∈ res) ∧
    (∀ v ∈ V, ∃ b, (pfx ++ v, b) ∈ res) ∧
    (∀ p ∈ res, p ∈ cache ∨ ∃ v ∈ V, p.1 = pfx ++ v) := by
  induction V generalizing cache with
  | nil => exact ⟨hsound, hnodup, fun _ hx => hx, fun _ h => False.elim (List.not_mem_nil h),
      fun _ hp => Or.inl hp⟩
  | cons v vs ih =>
      simp only [List.foldl_cons]
      have hq := queryWordAFA_preserves L mat hMQ cache (pfx ++ v) hsound hnodup
      have hrec := ih _ hq.1 hq.2.1
      refine ⟨hrec.1, hrec.2.1, fun x hx => hrec.2.2.1 _ (hq.2.2.1 x hx), ?_, ?_⟩
      · intro v' hv'
        rcases List.mem_cons.mp hv' with rfl | hv''
        · obtain ⟨b, hb⟩ := hq.2.2.2.1
          exact ⟨b, hrec.2.2.1 _ hb⟩
        · exact hrec.2.2.2.1 v' hv''
      · intro p hp
        rcases hrec.2.2.2.2 p hp with hp_q | ⟨v', hv', heq⟩
        · rcases hq.2.2.2.2 p hp_q with hp_c | heq
          · exact Or.inl hp_c
          · exact Or.inr ⟨v, List.mem_cons_self, heq⟩
        · exact Or.inr ⟨v', List.mem_cons_of_mem _ hv', heq⟩

/-- `fillTableCacheAFA` preserves cache soundness/nodup and covers `(U ∪ U Σ) V`. -/
theorem fillTableCacheAFA_spec {α : Type} [DecidableEq α] (alpha : List α) (L : List α → Bool)
    (mat : AFAMAT α) (hMQ : ∀ w, mat.mq w = L w) (U V : List (List α))
    (cache : List (List α × Bool))
    (hsound : ∀ p ∈ cache, p.2 = L p.1) (hnodup : (cache.map Prod.fst).Nodup) :
    let res := fillTableCacheAFA alpha mat U V cache
    (∀ p ∈ res, p.2 = L p.1) ∧
    (res.map Prod.fst).Nodup ∧
    (∀ x ∈ cache, x ∈ res) ∧
    (∀ u ∈ U, ∀ v ∈ V, ∃ b, (u ++ v, b) ∈ res) ∧
    (∀ u ∈ U, ∀ a ∈ alpha, ∀ v ∈ V, ∃ b, (u ++ [a] ++ v, b) ∈ res) ∧
    (∀ p ∈ res, p ∈ cache ∨
      (∃ u ∈ U, ∃ v ∈ V, p.1 = u ++ v) ∨
      (∃ u ∈ U, ∃ a ∈ alpha, ∃ v ∈ V, p.1 = u ++ [a] ++ v)) := by
  have hpass1 : ∀ (Us : List (List α)) (c0 : List (List α × Bool)),
      (∀ p ∈ c0, p.2 = L p.1) → (c0.map Prod.fst).Nodup →
      let r1 := Us.foldl (fun c u => V.foldl (fun c' v => queryWordAFA mat c' (u ++ v)) c) c0
      (∀ p ∈ r1, p.2 = L p.1) ∧ (r1.map Prod.fst).Nodup ∧ (∀ x ∈ c0, x ∈ r1) ∧
      (∀ u ∈ Us, ∀ v ∈ V, ∃ b, (u ++ v, b) ∈ r1) ∧
      (∀ p ∈ r1, p ∈ c0 ∨ ∃ u ∈ Us, ∃ v ∈ V, p.1 = u ++ v) := by
    intro Us
    induction Us with
    | nil =>
        intro c0 hs hnd
        exact ⟨hs, hnd, fun _ hx => hx, fun _ h => False.elim (List.not_mem_nil h),
          fun _ hp => Or.inl hp⟩
    | cons u us ih =>
        intro c0 hs hnd
        simp only [List.foldl_cons]
        have hv := foldl_V_cache L mat hMQ u V c0 hs hnd
        have hrec := ih _ hv.1 hv.2.1
        refine ⟨hrec.1, hrec.2.1, fun x hx => hrec.2.2.1 _ (hv.2.2.1 x hx), ?_, ?_⟩
        · intro u' hu' v hv_mem
          rcases List.mem_cons.mp hu' with rfl | hu''
          · obtain ⟨b, hb⟩ := hv.2.2.2.1 v hv_mem
            exact ⟨b, hrec.2.2.1 _ hb⟩
          · exact hrec.2.2.2.1 u' hu'' v hv_mem
        · intro p hp
          rcases hrec.2.2.2.2 p hp with hp1 | ⟨u', hu', v', hv', heq⟩
          · rcases hv.2.2.2.2 p hp1 with hp0 | ⟨v', hv', heq⟩
            · exact Or.inl hp0
            · exact Or.inr ⟨u, List.mem_cons_self, v', hv', heq⟩
          · exact Or.inr ⟨u', List.mem_cons_of_mem _ hu', v', hv', heq⟩
  have hpass2_alpha : ∀ (u : List α) (xs : List α) (c0 : List (List α × Bool)),
      (∀ p ∈ c0, p.2 = L p.1) → (c0.map Prod.fst).Nodup →
      let r2 := xs.foldl (fun c1 a => V.foldl (fun c2 v => queryWordAFA mat c2 (u ++ [a] ++ v)) c1) c0
      (∀ p ∈ r2, p.2 = L p.1) ∧ (r2.map Prod.fst).Nodup ∧ (∀ x ∈ c0, x ∈ r2) ∧
      (∀ a ∈ xs, ∀ v ∈ V, ∃ b, (u ++ [a] ++ v, b) ∈ r2) ∧
      (∀ p ∈ r2, p ∈ c0 ∨ ∃ a ∈ xs, ∃ v ∈ V, p.1 = u ++ [a] ++ v) := by
    intro u xs
    induction xs with
    | nil =>
        intro c0 hs hnd
        exact ⟨hs, hnd, fun _ hx => hx, fun _ h => False.elim (List.not_mem_nil h),
          fun _ hp => Or.inl hp⟩
    | cons a xs ih =>
        intro c0 hs hnd
        simp only [List.foldl_cons]
        have hv := foldl_V_cache L mat hMQ (u ++ [a]) V c0 hs hnd
        have hrec := ih _ hv.1 hv.2.1
        refine ⟨hrec.1, hrec.2.1, fun x hx => hrec.2.2.1 _ (hv.2.2.1 x hx), ?_, ?_⟩
        · intro a' ha' v hv_mem
          rcases List.mem_cons.mp ha' with rfl | ha''
          · obtain ⟨b, hb⟩ := hv.2.2.2.1 v hv_mem
            exact ⟨b, hrec.2.2.1 _ hb⟩
          · exact hrec.2.2.2.1 a' ha'' v hv_mem
        · intro p hp
          rcases hrec.2.2.2.2 p hp with hp1 | ⟨a', ha', v', hv', heq⟩
          · rcases hv.2.2.2.2 p hp1 with hp0 | ⟨v', hv', heq⟩
            · exact Or.inl hp0
            · exact Or.inr ⟨a, List.mem_cons_self, v', hv', heq⟩
          · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', v', hv', heq⟩
  have hpass2 : ∀ (Us : List (List α)) (c0 : List (List α × Bool)),
      (∀ p ∈ c0, p.2 = L p.1) → (c0.map Prod.fst).Nodup →
      let r2 := Us.foldl (fun c u =>
        alpha.foldl (fun c1 a => V.foldl (fun c2 v => queryWordAFA mat c2 (u ++ [a] ++ v)) c1) c) c0
      (∀ p ∈ r2, p.2 = L p.1) ∧ (r2.map Prod.fst).Nodup ∧ (∀ x ∈ c0, x ∈ r2) ∧
      (∀ u ∈ Us, ∀ a ∈ alpha, ∀ v ∈ V, ∃ b, (u ++ [a] ++ v, b) ∈ r2) ∧
      (∀ p ∈ r2, p ∈ c0 ∨ ∃ u ∈ Us, ∃ a ∈ alpha, ∃ v ∈ V, p.1 = u ++ [a] ++ v) := by
    intro Us
    induction Us with
    | nil =>
        intro c0 hs hnd
        exact ⟨hs, hnd, fun _ hx => hx, fun _ h => False.elim (List.not_mem_nil h),
          fun _ hp => Or.inl hp⟩
    | cons u us ih =>
        intro c0 hs hnd
        simp only [List.foldl_cons]
        have ha := hpass2_alpha u alpha c0 hs hnd
        have hrec := ih _ ha.1 ha.2.1
        refine ⟨hrec.1, hrec.2.1, fun x hx => hrec.2.2.1 _ (ha.2.2.1 x hx), ?_, ?_⟩
        · intro u' hu' a ha_mem v hv_mem
          rcases List.mem_cons.mp hu' with rfl | hu''
          · obtain ⟨b, hb⟩ := ha.2.2.2.1 a ha_mem v hv_mem
            exact ⟨b, hrec.2.2.1 _ hb⟩
          · exact hrec.2.2.2.1 u' hu'' a ha_mem v hv_mem
        · intro p hp
          rcases hrec.2.2.2.2 p hp with hp1 | ⟨u', hu', a', ha', v', hv', heq⟩
          · rcases ha.2.2.2.2 p hp1 with hp0 | ⟨a', ha', v', hv', heq⟩
            · exact Or.inl hp0
            · exact Or.inr ⟨u, List.mem_cons_self, a', ha', v', hv', heq⟩
          · exact Or.inr ⟨u', List.mem_cons_of_mem _ hu', a', ha', v', hv', heq⟩
  unfold fillTableCacheAFA
  have hp1 := hpass1 U cache hsound hnodup
  have hp2 := hpass2 U _ hp1.1 hp1.2.1
  refine ⟨hp2.1, hp2.2.1, fun x hx => hp2.2.2.1 _ (hp1.2.2.1 x hx), ?_, hp2.2.2.2.1, ?_⟩
  · intro u hu v hv
    obtain ⟨b, hb⟩ := hp1.2.2.2.1 u hu v hv
    exact ⟨b, hp2.2.2.1 _ hb⟩
  · intro p hp
    rcases hp2.2.2.2.2 p hp with hp1_mem | h3
    · rcases hp1.2.2.2.2 p hp1_mem with hp0 | h2
      · exact Or.inl hp0
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

/-- Cache lookup matches `L` on any covered word. -/
theorem cacheEval_eq_of_mem {α : Type} [DecidableEq α] (L : List α → Bool)
    {cache : List (List α × Bool)} (hsound : ∀ p ∈ cache, p.2 = L p.1)
    {w : List α} {b : Bool} (hmem : (w, b) ∈ cache) :
    ALState.cacheEval cache w = L w := by
  unfold ALState.cacheEval
  have hne : cache.find? (fun p => p.1 == w) ≠ none := by
    intro hnone
    exact List.find?_eq_none.mp hnone (w, b) hmem (beq_iff_eq.mpr rfl)
  cases hf : cache.find? (fun p => p.1 == w) with
  | none => exact absurd hf hne
  | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hp_eq := eq_of_beq (List.find?_some (p := fun (p : List α × Bool) => p.1 == w) hf)
      dsimp only
      rw [hsound p hp_mem, hp_eq]

/-- `addSuffixesList` monotonicity, suffix coverage, `Nodup`, `SuffixClosed`, and length bound. -/
theorem addSuffixesList_spec {α : Type} [DecidableEq α] (V : List (List α)) (w : List α)
    (hNil : [] ∈ V) (hSC : SuffixClosed V) (hnd : V.Nodup) :
    (∀ v ∈ V, v ∈ addSuffixesList V w) ∧
    (∀ s : List α, s <:+ w → s ∈ addSuffixesList V w) ∧
    SuffixClosed (addSuffixesList V w) ∧
    (addSuffixesList V w).Nodup ∧
    (addSuffixesList V w).length ≤ V.length + w.length := by
  have hfold : ∀ (ks : List Nat) (acc : List (List α)),
      acc.Nodup → (∀ x ∈ acc, x ∈ V ∨ x <:+ w) →
      let res := ks.foldl (fun acc0 i => let s := w.drop i; if acc0.contains s then acc0 else s :: acc0) acc
      (∀ x ∈ acc, x ∈ res) ∧ res.Nodup ∧ (∀ x ∈ res, x ∈ V ∨ x <:+ w) ∧
      (∀ k ∈ ks, w.drop k ∈ res) ∧ res.length ≤ acc.length + ks.length := by
    intro ks
    induction ks with
    | nil =>
        intro acc hnd_a hsub
        exact ⟨fun _ hx => hx, hnd_a, hsub, fun _ h => False.elim (List.not_mem_nil h), Nat.le_refl _⟩
    | cons k ks ih =>
        intro acc hnd_a hsub
        simp only [List.foldl_cons]
        split_ifs with hct
        · have hrec := ih acc hnd_a hsub
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, Nat.le_trans hrec.2.2.2.2 (by simp)⟩
          intro k' hk'
          rcases List.mem_cons.mp hk' with rfl | hk''
          · exact hrec.1 _ (List.contains_iff_mem.mp hct)
          · exact hrec.2.2.2.1 k' hk''
        · have hnot : w.drop k ∉ acc := fun hm => hct (List.contains_iff_mem.mpr hm)
          have hnd' : (w.drop k :: acc).Nodup := List.nodup_cons.mpr ⟨hnot, hnd_a⟩
          have hsub' : ∀ x ∈ w.drop k :: acc, x ∈ V ∨ x <:+ w := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Or.inr (List.drop_suffix k w)
            · exact hsub x hx'
          have hrec := ih _ hnd' hsub'
          refine ⟨fun x hx => hrec.1 _ (List.mem_cons_of_mem _ hx), hrec.2.1, hrec.2.2.1, ?_, ?_⟩
          · intro k' hk'
            rcases List.mem_cons.mp hk' with rfl | hk''
            · exact hrec.1 _ List.mem_cons_self
            · exact hrec.2.2.2.1 k' hk''
          · have hl := hrec.2.2.2.2
            simp only [List.length_cons] at hl ⊢
            omega
  unfold addSuffixesList
  have hf := hfold (List.range (w.length + 1)) V hnd (fun x hx => Or.inl hx)
  refine ⟨hf.1, ?_, ?_, hf.2.1, ?_⟩
  · intro s hs
    obtain ⟨t, ht⟩ := hs
    have hlen : t.length ≤ w.length := by
      have hl := congrArg List.length ht; simp at hl; omega
    have hs_eq : s = w.drop t.length := by
      rw [← ht, List.drop_left]
    rw [hs_eq]
    exact hf.2.2.2.1 t.length (List.mem_range.mpr (by omega))
  · intro x hx q hq
    rcases hf.2.2.1 x hx with hxV | hxsuf
    · exact hf.1 _ (hSC x hxV q hq)
    · have hqsuf : q <:+ w := hq.trans hxsuf
      obtain ⟨t, ht⟩ := hqsuf
      have hlen : t.length ≤ w.length := by
        have hl := congrArg List.length ht; simp at hl; omega
      have hq_eq : q = w.drop t.length := by rw [← ht, List.drop_left]
      rw [hq_eq]
      exact hf.2.2.2.1 t.length (List.mem_range.mpr (by omega))
  · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hf0 := hfold (List.range w.length) V hnd (fun x hx => Or.inl hx)
    have hnil_in : [] ∈ (List.range w.length).foldl (fun acc0 i =>
        let s := w.drop i; if acc0.contains s then acc0 else s :: acc0) V := hf0.1 [] hNil
    have hdrop_len : w.drop w.length = [] := List.drop_length
    have hct : ((List.range w.length).foldl (fun acc0 i =>
        let s := w.drop i; if acc0.contains s then acc0 else s :: acc0) V).contains (w.drop w.length) =
        true := by
      rw [hdrop_len]
      exact List.contains_iff_mem.mpr hnil_in
    simp only [hct, ↓reduceIte]
    simpa only [List.length_range] using hf0.2.2.2.2

/-- **Lemma 7 (`alStarStar_consistent`):** If every upper row in `tbl.S` corresponds to a
distinct `rowSig` (`(tbl.S.map (rowSig tbl)).Nodup`), then `tbl` is consistent (`IsConsistent`)
and `tbl.S.length = distinctRows tbl`. -/
theorem rowSig_nodup_imp_consistent {α : Type} (alpha : List α) (tbl : ObsTable α)
    (_hnd_U : tbl.S.Nodup) (hnd_rows : (tbl.S.map (rowSig tbl)).Nodup) :
    IsConsistent alpha tbl ∧ tbl.S.length = distinctRows tbl := by
  refine ⟨fun s₁ hs₁ s₂ hs₂ hrow a _ => ?_, ?_⟩
  · obtain ⟨i₁, hi₁, h1⟩ := List.getElem_of_mem hs₁
    obtain ⟨i₂, hi₂, h2⟩ := List.getElem_of_mem hs₂
    have heq_map : (tbl.S.map (rowSig tbl))[i₁]'(by simp; exact hi₁) =
        (tbl.S.map (rowSig tbl))[i₂]'(by simp; exact hi₂) := by
      simp only [List.getElem_map, h1, h2]
      exact hrow
    have hi_eq : i₁ = i₂ := hnd_rows.getElem_inj_iff.mp heq_map
    subst hi_eq
    rw [← h1, ← h2]
  · unfold distinctRows distinctRowList
    rw [hnd_rows.dedup, List.length_map]

/-- Explicit representative witness version of Lemma 8: every state `i` of `tableToAFA tbl P'`
recognizes `residualLang (tableToAFA tbl P').lang (rowRep tbl P'[i.val])`. -/
theorem lemma8_fullBasis_residual_rep {α : Type} (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (tbl : ObsTable α) (hValid : ValidTable tbl) (hCons : IsConsistent alpha tbl)
    (hBasis : IsBasis alpha tbl (distinctRowList tbl))
    (hCompat : CompatibleAFA alpha tbl (tableToAFA tbl (distinctRowList tbl)))
    (i : Fin (distinctRowList tbl).length) :
    ((tableToAFA tbl (distinctRowList tbl)).fromState i).lang =
      residualLang (tableToAFA tbl (distinctRowList tbl)).lang
        (rowRep tbl (distinctRowList tbl)[i.val]) := by
  let P' := distinctRowList tbl
  let A := tableToAFA tbl P'
  have hstep_imp : ∀ u ∈ tbl.S, ∀ val : Fin P'.length → Bool,
      (A.stepWord A.Q0 u).eval val = true →
      ∀ (i' : Fin P'.length), P'[i'.val] = rowSig tbl u → val i' = true := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
        intro hu val hQ0 i' hi
        have hvars : ∀ p, (bP tbl P' (rowSig tbl [])).HasVar p → p ∈ P' :=
          fun p hp => hasVar_bP_mem tbl P' _ hp
        change (toFinPBool P' (bP tbl P' (rowSig tbl []))).eval val = true at hQ0
        rw [eval_toFinPBool hvars] at hQ0
        obtain ⟨φ, hφ_mem, hφ_val⟩ := by
          unfold bP at hQ0
          rw [PBool.eval_mkOr, List.any_eq_true] at hQ0
          exact hQ0
        rw [List.mem_filterMap] at hφ_mem
        obtain ⟨j, _, hj_if⟩ := hφ_mem
        split_ifs at hj_if with hgetD
        cases hj_if
        simp only [monomialP, PBool.eval_mkAnd, List.all_eq_true, List.mem_filter] at hφ_val
        have hmem_P' : rowSig tbl [] ∈ P' := (mem_distinctRowList_iff tbl _).mpr ⟨[], hu, rfl⟩
        have hlt : P'.idxOf P'[i'.val] < P'.length := List.idxOf_lt_length_of_mem (hi ▸ hmem_P')
        have hget : P'[i'.val].getD j false = true := by rwa [hi]
        have hval := hφ_val P'[i'.val] ⟨hi ▸ hmem_P', hget⟩
        simp only [hlt, ↓reduceDIte] at hval
        have hidx_eq : (⟨P'.idxOf P'[i'.val], hlt⟩ : Fin P'.length) = i' := by
          ext
          exact (distinctRowList_nodup tbl).idxOf_getElem i'.val i'.isLt
        rwa [hidx_eq] at hval
    | append_singleton u' a ih =>
        intro hua val hstep i' hi
        have hu' : u' ∈ tbl.S := hValid.2.2.1 (u' ++ [a]) hua u' (List.prefix_append u' [a])
        have hmem_u' : rowSig tbl u' ∈ P' := (mem_distinctRowList_iff tbl _).mpr ⟨u', hu', rfl⟩
        let i_prev : Fin P'.length := ⟨P'.idxOf (rowSig tbl u'), List.idxOf_lt_length_of_mem hmem_u'⟩
        have hi_prev : P'[i_prev.val] = rowSig tbl u' := List.getElem_idxOf i_prev.isLt
        rw [A.stepWord_snoc] at hstep
        dsimp only [AFA.stepFormula] at hstep
        rw [PBool.eval_subst] at hstep
        have hdelta : (A.delta i_prev a).eval val = true := ih hu' _ hstep i_prev hi_prev
        have hrep := rowRep_spec tbl (hi_prev ▸ hmem_u')
        have hcons : rowSig tbl (rowRep tbl P'[i_prev.val] ++ [a]) = rowSig tbl (u' ++ [a]) :=
          hCons (rowRep tbl P'[i_prev.val]) hrep.1 u' hu' (hrep.2.trans hi_prev) a (halpha a)
        have hvars : ∀ p, (bP tbl P' (rowSig tbl (u' ++ [a]))).HasVar p → p ∈ P' :=
          fun p hp => hasVar_bP_mem tbl P' _ hp
        have h_bP : (toFinPBool P' (bP tbl P' (rowSig tbl (u' ++ [a])))).eval val = true := by
          dsimp only [A, tableToAFA] at hdelta
          rwa [← hcons]
        rw [eval_toFinPBool hvars] at h_bP
        obtain ⟨φ, hφ_mem, hφ_val⟩ := by
          unfold bP at h_bP
          rw [PBool.eval_mkOr, List.any_eq_true] at h_bP
          exact h_bP
        rw [List.mem_filterMap] at hφ_mem
        obtain ⟨j, _, hj_if⟩ := hφ_mem
        split_ifs at hj_if with hgetD
        cases hj_if
        simp only [monomialP, PBool.eval_mkAnd, List.all_eq_true, List.mem_filter] at hφ_val
        have hmem_ua : rowSig tbl (u' ++ [a]) ∈ P' :=
          (mem_distinctRowList_iff tbl _).mpr ⟨u' ++ [a], hua, rfl⟩
        have hlt : P'.idxOf P'[i'.val] < P'.length := List.idxOf_lt_length_of_mem (hi ▸ hmem_ua)
        have hget : P'[i'.val].getD j false = true := by rwa [hi]
        have hval := hφ_val P'[i'.val] ⟨hi ▸ hmem_ua, hget⟩
        simp only [hlt, ↓reduceDIte] at hval
        have hidx_eq : (⟨P'.idxOf P'[i'.val], hlt⟩ : Fin P'.length) = i' := by
          ext
          exact (distinctRowList_nodup tbl).idxOf_getElem i'.val i'.isLt
        rwa [hidx_eq] at hval
  have hi_mem : P'[i.val] ∈ P' := List.getElem_mem i.isLt
  have hrep := rowRep_spec tbl hi_mem
  funext w
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hw
    exact tableToAFA_lemma5 alpha halpha tbl P' hValid hCons hBasis hCompat
      hrep.1 hrep.2.symm w hw
  · intro hw
    change A.eval (rowRep tbl P'[i.val] ++ w) = true at hw
    rw [AFA.eval_append] at hw
    have hval := hstep_imp (rowRep tbl P'[i.val]) hrep.1
      (fun q => A.evalConfig (.var q) w) hw i hrep.2.symm
    change (A.fromState i).eval w = true
    dsimp only [AFA.eval, AFA.fromState]
    rwa [AFA.fromConfig_evalConfig]

/-- **Lemma 8 (`lemma8_fullBasis_residual`):** When `P' = distinctRowList tbl`, compatibility of
`tableToAFA tbl P'` with a valid, consistent, `P'`-closed table implies `IsResidual`. -/
theorem lemma8_fullBasis_residual {α : Type} (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (tbl : ObsTable α) (hValid : ValidTable tbl) (hCons : IsConsistent alpha tbl)
    (hBasis : IsBasis alpha tbl (distinctRowList tbl))
    (hCompat : CompatibleAFA alpha tbl (tableToAFA tbl (distinctRowList tbl))) :
    IsResidual (tableToAFA tbl (distinctRowList tbl)) := fun i =>
  ⟨rowRep tbl (distinctRowList tbl)[i.val],
   lemma8_fullBasis_residual_rep alpha halpha tbl hValid hCons hBasis hCompat i⟩

/-- Monotonicity of `bP` under enlarging basis `P ⊆ P'`. -/
theorem bP_eval_mono_of_sub {α : Type} (tbl : ObsTable α) {P P' : List (List Bool)}
    (hsub : ∀ p ∈ P, p ∈ P') (r : List Bool) (val : List Bool → Bool) :
    (bP tbl P' r).eval val = true → (bP tbl P r).eval val = true := by
  intro h
  simp only [bP, PBool.eval_mkOr, List.any_eq_true, List.mem_filterMap, List.mem_range] at h ⊢
  obtain ⟨φ, ⟨j, hj, hj_if⟩, hφ⟩ := h
  split_ifs at hj_if with hgetD
  cases hj_if
  refine ⟨monomialP P j, ⟨j, hj, by simp only [hgetD, ↓reduceIte]⟩, ?_⟩
  simp only [monomialP, PBool.eval_mkAnd, List.all_eq_true, List.mem_filter] at hφ ⊢
  intro p ⟨hpP, hpj⟩
  exact hφ p ⟨hsub p hpP, hpj⟩

/-- Language inclusion `L(A^{P'}_q(T)) ⊆ L(A^P_q(T))` whenever `P ⊆ P'`. -/
theorem tableToAFA_fromState_mono_of_sub {α : Type} (tbl : ObsTable α)
    {P P' : List (List Bool)} (hsub : ∀ p ∈ P, p ∈ P')
    (_hnd : P.Nodup) (_hnd' : P'.Nodup) :
    ∀ (w : List α) (i : Fin P.length) (j : Fin P'.length),
      P'[j.val] = P[i.val] →
      ((tableToAFA tbl P').fromState j).eval w = true →
      ((tableToAFA tbl P).fromState i).eval w = true := by
  intro w
  induction w with
  | nil =>
      intro i j hij hj
      change (tableToAFA tbl P').F j = true at hj
      change (tableToAFA tbl P).F i = true
      dsimp only [tableToAFA] at hj ⊢
      rwa [hij] at hj
  | cons a w ih =>
      intro i j hij hj
      dsimp only [AFA.eval, AFA.fromState] at hj ⊢
      rw [AFA.fromConfig_evalConfig, AFA.evalConfig_cons, AFA.evalConfig_eq_eval] at hj ⊢
      dsimp only [AFA.fromConfig, AFA.stepFormula, PBool.subst] at hj ⊢
      have hvars' : ∀ p, (bP tbl P' (rowSig tbl (rowRep tbl P'[j.val] ++ [a]))).HasVar p → p ∈ P' :=
        fun p hp => hasVar_bP_mem tbl P' _ hp
      have hvars : ∀ p, (bP tbl P (rowSig tbl (rowRep tbl P[i.val] ++ [a]))).HasVar p → p ∈ P :=
        fun p hp => hasVar_bP_mem tbl P _ hp
      rw [show (tableToAFA tbl P').delta j a =
          toFinPBool P' (bP tbl P' (rowSig tbl (rowRep tbl P'[j.val] ++ [a]))) from rfl] at hj
      rw [show (tableToAFA tbl P).delta i a =
          toFinPBool P (bP tbl P (rowSig tbl (rowRep tbl P[i.val] ++ [a]))) from rfl]
      rw [eval_toFinPBool hvars'] at hj
      rw [hij] at hj
      have h1 := bP_eval_mono_of_sub tbl hsub (rowSig tbl (rowRep tbl P[i.val] ++ [a])) _ hj
      rw [eval_toFinPBool hvars]
      have hcongr : (bP tbl P (rowSig tbl (rowRep tbl P[i.val] ++ [a]))).eval (fun p =>
          if h : P'.idxOf p < P'.length then
            (tableToAFA tbl P').evalConfig (.var ⟨P'.idxOf p, h⟩) w else false) =
          (bP tbl P (rowSig tbl (rowRep tbl P[i.val] ++ [a]))).eval (fun p =>
            if p ∈ P then
              if h : P'.idxOf p < P'.length then
                (tableToAFA tbl P').evalConfig (.var ⟨P'.idxOf p, h⟩) w else false
            else false) :=
        PBool.eval_congr_on _ (fun p hp => by simp [hvars p hp])
      have hcongr2 : (bP tbl P (rowSig tbl (rowRep tbl P[i.val] ++ [a]))).eval (fun p =>
          if h : P.idxOf p < P.length then
            (tableToAFA tbl P).evalConfig (.var ⟨P.idxOf p, h⟩) w else false) =
          (bP tbl P (rowSig tbl (rowRep tbl P[i.val] ++ [a]))).eval (fun p =>
            if p ∈ P then
              if h : P.idxOf p < P.length then
                (tableToAFA tbl P).evalConfig (.var ⟨P.idxOf p, h⟩) w else false
            else false) :=
        PBool.eval_congr_on _ (fun p hp => by simp [hvars p hp])
      rw [hcongr2]
      apply PBool.eval_mono _ _ (hcongr ▸ h1)
      intro p hp_if
      split_ifs at hp_if with hpP hp_lt'
      simp only [hpP, ↓reduceIte]
      have hp_lt : P.idxOf p < P.length := List.idxOf_lt_length_of_mem hpP
      simp only [hp_lt, ↓reduceDIte]
      have heq_idx : P'[P'.idxOf p] = P[P.idxOf p] := by
        rw [List.getElem_idxOf hp_lt', List.getElem_idxOf hp_lt]
      have hp_if' : ((tableToAFA tbl P').fromState ⟨P'.idxOf p, hp_lt'⟩).eval w = true := by
        dsimp only [AFA.eval, AFA.fromState]
        rw [AFA.fromConfig_evalConfig]
        exact hp_if
      have hres := ih ⟨P.idxOf p, hp_lt⟩ ⟨P'.idxOf p, hp_lt'⟩ heq_idx hp_if'
      dsimp only [AFA.eval, AFA.fromState] at hres
      rw [AFA.fromConfig_evalConfig] at hres
      exact hres

/-- **Lemma 9 (`lemma9_double_eq_residual`):** If `L(A^P(T)) = L = L(A^{P'}(T))` for
`P ⊆ P' = distinctRowList tbl`, then `A^P(T)` is residual. -/
theorem lemma9_double_eq_residual {α : Type} (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (tbl : ObsTable α) (P : List (List Bool)) (L : List α → Bool)
    (hValid : ValidTable tbl) (hCons : IsConsistent alpha tbl)
    (hAgree : ∀ s ∈ tbl.S, ∀ e ∈ tbl.E,
      tbl.T (s ++ e) = L (s ++ e) ∧ ∀ a ∈ alpha, tbl.T (s ++ [a] ++ e) = L (s ++ [a] ++ e))
    (hnd : P.Nodup) (hsub : ∀ p ∈ P, p ∈ distinctRowList tbl)
    (hB : IsBasis alpha tbl P) (hB' : IsBasis alpha tbl (distinctRowList tbl))
    (hL_P : (tableToAFA tbl P).lang = L)
    (hL_P' : (tableToAFA tbl (distinctRowList tbl)).lang = L) :
    IsResidual (tableToAFA tbl P) := by
  let P' := distinctRowList tbl
  have hCompat_P : CompatibleAFA alpha tbl (tableToAFA tbl P) := by
    intro s hs e he
    exact ⟨(congrFun hL_P _).trans (hAgree s hs e he).1.symm,
           fun a ha => (congrFun hL_P _).trans ((hAgree s hs e he).2 a ha).symm⟩
  have hCompat_P' : CompatibleAFA alpha tbl (tableToAFA tbl P') := by
    intro s hs e he
    exact ⟨(congrFun hL_P' _).trans (hAgree s hs e he).1.symm,
           fun a ha => (congrFun hL_P' _).trans ((hAgree s hs e he).2 a ha).symm⟩
  intro i
  have hi_mem : P[i.val] ∈ P' := hsub P[i.val] (List.getElem_mem i.isLt)
  have hrep := rowRep_spec tbl hi_mem
  refine ⟨rowRep tbl P[i.val], ?_⟩
  funext w
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hw
    have h1 := tableToAFA_lemma5 alpha halpha tbl P hValid hCons hB hCompat_P
      hrep.1 hrep.2.symm w hw
    change (tableToAFA tbl P).lang (rowRep tbl P[i.val] ++ w) = true at h1
    change residualLang (tableToAFA tbl P).lang (rowRep tbl P[i.val]) w = true
    exact h1
  · intro hw
    change residualLang (tableToAFA tbl P).lang (rowRep tbl P[i.val]) w = true at hw
    rw [hL_P, ← hL_P'] at hw
    let j : Fin P'.length := ⟨P'.idxOf P[i.val], List.idxOf_lt_length_of_mem hi_mem⟩
    have hij : P'[j.val] = P[i.val] := List.getElem_idxOf j.isLt
    have hres_j := lemma8_fullBasis_residual_rep alpha halpha tbl hValid hCons hB' hCompat_P' j
    rw [hij] at hres_j
    have hj_eval : ((tableToAFA tbl P').fromState j).eval w = true := by
      change ((tableToAFA tbl P').fromState j).lang w = true
      rw [hres_j]
      exact hw
    exact tableToAFA_fromState_mono_of_sub tbl hsub hnd (distinctRowList_nodup tbl) w i j hij hj_eval

/-! ### Reverse-Nerode Suffix Lattice, Counterexample Progress & `AL**` Convergence -/

/-- Reverse-language Nerode equivalence on reversed words equals co-suffix equivalence for `L`. -/
theorem nerodeEquiv_reverseLang_iff {α : Type} (L : List α → Bool) (s v : List α) :
    NerodeEquiv (reverseLang L) s.reverse v.reverse ↔ ∀ u : List α, L (u ++ s) = L (u ++ v) := by
  constructor
  · intro h u
    have hu := h u.reverse
    dsimp only [reverseLang] at hu
    simpa only [List.reverse_append, List.reverse_reverse] using hu
  · intro h z
    dsimp only [reverseLang]
    simpa only [List.reverse_append, List.reverse_reverse] using h z.reverse

private theorem eval_toFinPBool_bP_at_col {α : Type} (tbl : ObsTable α) (P : List (List Bool))
    (r : List Bool) (val : Fin P.length → Bool) (j : Nat) (hj : j < tbl.E.length)
    (hval : ∀ k : Fin P.length, val k = P[k.val].getD j false)
    (hgen : evalRows tbl (bP tbl P r) = r) :
    (toFinPBool P (bP tbl P r)).eval val = r.getD j false := by
  rw [eval_toFinPBool (fun p hp => hasVar_bP_mem tbl P r hp)]
  have hcongr : (bP tbl P r).eval (fun p =>
      if h : P.idxOf p < P.length then val ⟨P.idxOf p, h⟩ else false) =
      (bP tbl P r).eval (fun p => p.getD j false) := by
    apply PBool.eval_congr_on
    intro p hp
    have hp_mem : p ∈ P := hasVar_bP_mem tbl P r hp
    have hlt : P.idxOf p < P.length := List.idxOf_lt_length_of_mem hp_mem
    simp only [hlt, ↓reduceDIte, hval ⟨P.idxOf p, hlt⟩]
    rw [List.getElem_idxOf hlt]
  rw [hcongr]
  change evalRowAt j (bP tbl P r) = r.getD j false
  rw [← evalRows_getD tbl (bP tbl P r) hj, hgen]

/-- **Suffix-Lattice Equivalence:** If every suffix of `w` is co-suffix (`reverseLang L`-Nerode)
equivalent to some column in `tbl.E`, then `(tableToAFA tbl P).eval w = L w` and every state
`i` evaluates `w` to `L (rowRep tbl P[i.val] ++ w)`. -/
theorem tableToAFA_eval_eq_of_suffixes_covered {α : Type} (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha) (tbl : ObsTable α) (P : List (List Bool)) (L : List α → Bool)
    (hValid : ValidTable tbl)
    (hAgree : ∀ s ∈ tbl.S, ∀ e ∈ tbl.E,
      tbl.T (s ++ e) = L (s ++ e) ∧ ∀ a ∈ alpha, tbl.T (s ++ [a] ++ e) = L (s ++ [a] ++ e))
    (hsub : ∀ p ∈ P, p ∈ distinctRowList tbl) (hB : IsBasis alpha tbl P) :
    ∀ w : List α,
      (∀ s : List α, s <:+ w → ∃ v ∈ tbl.E, ∀ u : List α, L (u ++ s) = L (u ++ v)) →
      (∀ i : Fin P.length,
        (tableToAFA tbl P).evalConfig (.var i) w = L (rowRep tbl P[i.val] ++ w)) ∧
      (tableToAFA tbl P).eval w = L w := by
  intro w
  induction w with
  | nil =>
      intro _
      obtain ⟨j₀, hj₀, hE₀⟩ := List.getElem_of_mem hValid.2.1
      have hstate : ∀ i : Fin P.length,
          (tableToAFA tbl P).evalConfig (.var i) [] = L (rowRep tbl P[i.val] ++ []) := by
        intro i
        have hi_mem : P[i.val] ∈ distinctRowList tbl := hsub P[i.val] (List.getElem_mem i.isLt)
        have hrep := rowRep_spec tbl hi_mem
        change (tableToAFA tbl P).F i = L (rowRep tbl P[i.val] ++ [])
        dsimp only [tableToAFA]
        rw [← List.append_nil (rowRep tbl P[i.val]), (hAgree _ hrep.1 [] hValid.2.1).1]
        simp only [List.append_nil]
      refine ⟨hstate, ?_⟩
      change (tableToAFA tbl P).evalConfig (tableToAFA tbl P).Q0 [] = L []
      rw [AFA.evalConfig_eq_eval]
      have hval : ∀ k : Fin P.length,
          (tableToAFA tbl P).evalConfig (.var k) [] = P[k.val].getD j₀ false := by
        intro k
        have hk_mem : P[k.val] ∈ distinctRowList tbl := hsub P[k.val] (List.getElem_mem k.isLt)
        have hrep := rowRep_spec tbl hk_mem
        have hcol : P[k.val].getD j₀ false = tbl.T (rowRep tbl P[k.val] ++ tbl.E[j₀]) := by
          conv_lhs => rw [← hrep.2, rowSig_getD tbl _ hj₀]
        rw [hstate k, hcol, hE₀, (hAgree _ hrep.1 [] hValid.2.1).1]
      rw [show (tableToAFA tbl P).Q0 = toFinPBool P (bP tbl P (rowSig tbl [])) from rfl]
      rw [eval_toFinPBool_bP_at_col tbl P (rowSig tbl []) _ j₀ hj₀ hval (hB.2.1 [] hValid.1)]
      rw [rowSig_getD tbl [] hj₀, (hAgree [] hValid.1 tbl.E[j₀] (List.getElem_mem hj₀)).1, hE₀]
      rfl
  | cons a w' ih =>
      intro hcov
      have hcov' : ∀ s : List α, s <:+ w' → ∃ v ∈ tbl.E, ∀ u : List α, L (u ++ s) = L (u ++ v) :=
        fun s hs => hcov s (hs.trans (List.suffix_cons a w'))
      have ih' := ih hcov'
      obtain ⟨v', hv', hEq'⟩ := hcov' w' (List.suffix_refl w')
      obtain ⟨j', hj', hEv'⟩ := List.getElem_of_mem hv'
      have hval' : ∀ k : Fin P.length,
          (tableToAFA tbl P).evalConfig (.var k) w' = P[k.val].getD j' false := by
        intro k
        have hk_mem : P[k.val] ∈ distinctRowList tbl := hsub P[k.val] (List.getElem_mem k.isLt)
        have hrep := rowRep_spec tbl hk_mem
        have hcol : P[k.val].getD j' false = tbl.T (rowRep tbl P[k.val] ++ tbl.E[j']) := by
          conv_lhs => rw [← hrep.2, rowSig_getD tbl _ hj']
        rw [ih'.1 k, hEq' (rowRep tbl P[k.val]), hcol, hEv', (hAgree _ hrep.1 v' hv').1]
      have hstate : ∀ i : Fin P.length,
          (tableToAFA tbl P).evalConfig (.var i) (a :: w') =
          L (rowRep tbl P[i.val] ++ (a :: w')) := by
        intro i
        have hi_mem : P[i.val] ∈ distinctRowList tbl := hsub P[i.val] (List.getElem_mem i.isLt)
        have hrep := rowRep_spec tbl hi_mem
        rw [AFA.evalConfig_cons, AFA.evalConfig_eq_eval]
        dsimp only [AFA.stepFormula, PBool.subst]
        rw [show (tableToAFA tbl P).delta i a =
            toFinPBool P (bP tbl P (rowSig tbl (rowRep tbl P[i.val] ++ [a]))) from rfl]
        rw [eval_toFinPBool_bP_at_col tbl P _ _ j' hj' hval'
            (hB.2.2 _ hrep.1 a (halpha a))]
        rw [rowSig_getD tbl _ hj', hEv', (hAgree _ hrep.1 v' hv').2 a (halpha a)]
        rw [← hEq' (rowRep tbl P[i.val] ++ [a]), List.append_assoc]
        rfl
      refine ⟨hstate, ?_⟩
      obtain ⟨v, hv, hEq⟩ := hcov (a :: w') (List.suffix_refl (a :: w'))
      obtain ⟨j, hj, hEv⟩ := List.getElem_of_mem hv
      have hval : ∀ k : Fin P.length,
          (tableToAFA tbl P).evalConfig (.var k) (a :: w') = P[k.val].getD j false := by
        intro k
        have hk_mem : P[k.val] ∈ distinctRowList tbl := hsub P[k.val] (List.getElem_mem k.isLt)
        have hrep := rowRep_spec tbl hk_mem
        have hcol : P[k.val].getD j false = tbl.T (rowRep tbl P[k.val] ++ tbl.E[j]) := by
          conv_lhs => rw [← hrep.2, rowSig_getD tbl _ hj]
        rw [hstate k, hEq (rowRep tbl P[k.val]), hcol, hEv, (hAgree _ hrep.1 v hv).1]
      change (tableToAFA tbl P).evalConfig (tableToAFA tbl P).Q0 (a :: w') = L (a :: w')
      rw [AFA.evalConfig_eq_eval]
      rw [show (tableToAFA tbl P).Q0 = toFinPBool P (bP tbl P (rowSig tbl [])) from rfl]
      rw [eval_toFinPBool_bP_at_col tbl P (rowSig tbl []) _ j hj hval (hB.2.1 [] hValid.1)]
      rw [rowSig_getD tbl [] hj, hEv, (hAgree [] hValid.1 v hv).1, ← hEq []]
      rfl

/-- Number of distinct `NerodeState (reverseLang L)` classes represented in column list `V`. -/
noncomputable def revClassCount {α : Type} (L : List α → Bool)
    [Fintype (NerodeState (reverseLang L))] (V : List (List α)) : Nat :=
  let d := @List.dedup _ (fun a b => Classical.propDecidable (a = b))
    (V.map (fun v => Quotient.mk (nerodeSetoid (reverseLang L)) v.reverse))
  d.length

/-- `revClassCount L V ≤ nerodeIndex (reverseLang L)`. -/
theorem revClassCount_le_nerodeIndex {α : Type} (L : List α → Bool)
    [Fintype (NerodeState (reverseLang L))] (V : List (List α)) :
    revClassCount L V ≤ nerodeIndex (reverseLang L) := by
  let dec : DecidableEq (NerodeState (reverseLang L)) := fun a b => Classical.propDecidable (a = b)
  let _instDec := dec
  unfold revClassCount
  have hle : ((V.map (fun v => Quotient.mk (nerodeSetoid (reverseLang L)) v.reverse)).dedup.toFinset).card ≤
      Fintype.card (NerodeState (reverseLang L)) :=
    Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup (List.nodup_dedup _), (minDFA_minimal (reverseLang L)).2] at hle
  exact hle

/-- If `[] ∈ V`, then `revClassCount L V ≥ 1`. -/
theorem revClassCount_pos_of_nil_mem {α : Type} (L : List α → Bool)
    [Fintype (NerodeState (reverseLang L))] {V : List (List α)} (hnil : [] ∈ V) :
    1 ≤ revClassCount L V := by
  let _instDec : DecidableEq (NerodeState (reverseLang L)) :=
    fun a b => Classical.propDecidable (a = b)
  unfold revClassCount
  have hmem : Quotient.mk (nerodeSetoid (reverseLang L)) ([] : List α).reverse ∈
      (V.map (fun v => Quotient.mk (nerodeSetoid (reverseLang L)) v.reverse)).dedup := by
    rw [List.mem_dedup, List.mem_map]
    exact ⟨[], hnil, rfl⟩
  exact List.length_pos_of_mem hmem

/-- Every counterexample strictly increases `revClassCount` when suffixes of `w` are added. -/
theorem revClassCount_addSuffixes_lt {α : Type} [DecidableEq α] (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha) (tbl : ObsTable α) (P : List (List Bool)) (L : List α → Bool)
    [Fintype (NerodeState (reverseLang L))]
    (hValid : ValidTable tbl) (hndV : tbl.E.Nodup)
    (hAgree : ∀ s ∈ tbl.S, ∀ e ∈ tbl.E,
      tbl.T (s ++ e) = L (s ++ e) ∧ ∀ a ∈ alpha, tbl.T (s ++ [a] ++ e) = L (s ++ [a] ++ e))
    (hsub : ∀ p ∈ P, p ∈ distinctRowList tbl) (hB : IsBasis alpha tbl P)
    {w : List α} (hce : (tableToAFA tbl P).eval w ≠ L w) :
    revClassCount L tbl.E + 1 ≤ revClassCount L (addSuffixesList tbl.E w) := by
  let _instDec : DecidableEq (NerodeState (reverseLang L)) :=
    fun a b => Classical.propDecidable (a = b)
  unfold revClassCount
  have hnot_cov : ¬ (∀ s : List α, s <:+ w → ∃ v ∈ tbl.E, ∀ u : List α, L (u ++ s) = L (u ++ v)) := by
    intro hcov
    exact hce (tableToAFA_eval_eq_of_suffixes_covered alpha halpha tbl P L hValid hAgree hsub hB w hcov).2
  have hex : ∃ s : List α, s <:+ w ∧ ∀ v ∈ tbl.E, ¬ (∀ u : List α, L (u ++ s) = L (u ++ v)) := by
    by_contra hnone
    apply hnot_cov
    intro s hs
    by_contra hnone_v
    apply hnone
    refine ⟨s, hs, fun v hv hEq => hnone_v ⟨v, hv, hEq⟩⟩
  obtain ⟨s, hs_suf, hs_new⟩ := hex
  have hspec := addSuffixesList_spec tbl.E w hValid.2.1 hValid.2.2.2 hndV
  let f : List α → NerodeState (reverseLang L) :=
    fun v => Quotient.mk (nerodeSetoid (reverseLang L)) v.reverse
  let d₁ := (tbl.E.map f).dedup
  let d₂ := ((addSuffixesList tbl.E w).map f).dedup
  have hsub_d : d₁.toFinset ⊂ d₂.toFinset := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨f s, ?_, ?_⟩
      · simp only [d₂, List.mem_toFinset, List.mem_dedup, List.mem_map]
        exact ⟨s, hspec.2.1 s hs_suf, rfl⟩
      · simp only [d₁, List.mem_toFinset, List.mem_dedup, List.mem_map]
        rintro ⟨v, hv, heq⟩
        have hneq : NerodeEquiv (reverseLang L) v.reverse s.reverse := Quotient.exact heq
        exact hs_new v hv (fun u => ((nerodeEquiv_reverseLang_iff L v s).mp hneq u).symm)
    · intro q hq
      simp only [d₁, d₂, List.mem_toFinset, List.mem_dedup, List.mem_map] at hq ⊢
      obtain ⟨v, hv, rfl⟩ := hq
      exact ⟨v, hspec.1 v hv, rfl⟩
  have hlt := Finset.card_lt_card hsub_d
  rw [List.toFinset_card_of_nodup (List.nodup_dedup _),
      List.toFinset_card_of_nodup (List.nodup_dedup _)] at hlt
  exact hlt

/-- Soundness predicate for an `AFAMAT` without a uniform arbitrary-state counterexample bound. -/
def SoundAFAMAT {α : Type} (L : List α → Bool) (mat : AFAMAT α) : Prop :=
  (∀ w : List α, mat.mq w = L w) ∧
  (∀ {k : Nat} (A : AFA α (Fin k)), mat.eq A = none ↔ A.lang = L) ∧
  (∀ {k : Nat} (A : AFA α (Fin k)) {γ : List α}, mat.eq A = some γ → A.eval γ ≠ L γ)

/-- `CorrectAFAMAT` strengthens `SoundAFAMAT` with counterexample length bound `m`. -/
theorem correctAFAMAT_sound {α : Type} {L : List α → Bool} {m : Nat} {mat : AFAMAT α}
    (h : CorrectAFAMAT L m mat) : SoundAFAMAT L mat :=
  ⟨h.1, h.2.1, fun {_} A {_} hγ => (h.2.2 A hγ).1⟩

private structure ALInv {α : Type} [DecidableEq α] (alpha : List α)
    (L : List α → Bool) [Fintype (NerodeState L)] [Fintype (NerodeState (reverseLang L))]
    (st : ALState α) : Prop where
  valid : ValidTable st.toTable
  nodupU : st.U.Nodup
  nodupV : st.V.Nodup
  nodupRows : (st.U.map (rowSig st.toTable)).Nodup
  nodupCache : (st.cache.map Prod.fst).Nodup
  cacheSound : ∀ p ∈ st.cache, p.2 = L p.1
  cacheCov1 : ∀ u ∈ st.U, ∀ v ∈ st.V, ∃ b, (u ++ v, b) ∈ st.cache
  cacheCov2 : ∀ u ∈ st.U, ∀ a ∈ alpha, ∀ v ∈ st.V, ∃ b, (u ++ [a] ++ v, b) ∈ st.cache
  cacheBound : ∀ p ∈ st.cache,
    (∃ u ∈ st.U, ∃ v ∈ st.V, p.1 = u ++ v) ∨
    (∃ u ∈ st.U, ∃ a ∈ alpha, ∃ v ∈ st.V, p.1 = u ++ [a] ++ v)

private theorem alInv_agree {α : Type} [DecidableEq α] {alpha : List α} {L : List α → Bool}
    [Fintype (NerodeState L)] [Fintype (NerodeState (reverseLang L))] {st : ALState α}
    (hinv : ALInv alpha L st) :
    ∀ s ∈ st.U, ∀ e ∈ st.V,
      st.toTable.T (s ++ e) = L (s ++ e) ∧
      ∀ a ∈ alpha, st.toTable.T (s ++ [a] ++ e) = L (s ++ [a] ++ e) := by
  intro s hs e he
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb⟩ := hinv.cacheCov1 s hs e he
    exact cacheEval_eq_of_mem L hinv.cacheSound hb
  · intro a ha
    obtain ⟨b, hb⟩ := hinv.cacheCov2 s hs a ha e he
    exact cacheEval_eq_of_mem L hinv.cacheSound hb

private theorem alInv_rowSig_eq {α : Type} [DecidableEq α] {alpha : List α} {L : List α → Bool}
    [Fintype (NerodeState L)] [Fintype (NerodeState (reverseLang L))] {st : ALState α}
    (hinv : ALInv alpha L st) {w : List α}
    (hw : ∀ v ∈ st.V, ∃ b, (w ++ v, b) ∈ st.cache) :
    rowSig st.toTable w = st.V.map (fun v => L (w ++ v)) := by
  apply List.map_congr_left
  intro v hv
  obtain ⟨b, hb⟩ := hw v hv
  exact cacheEval_eq_of_mem L hinv.cacheSound hb

private theorem alInv_U_len_le {α : Type} [DecidableEq α] {alpha : List α} {L : List α → Bool}
    [Fintype (NerodeState L)] [Fintype (NerodeState (reverseLang L))] {st : ALState α}
    (hinv : ALInv alpha L st) :
    st.U.length ≤ nerodeIndex L := by
  let f : Fin st.U.length → NerodeState L := fun i => Quotient.mk (nerodeSetoid L) st.U[i.val]
  have hinj : Function.Injective f := by
    intro i j hij
    have hneq : NerodeEquiv L st.U[i.val] st.U[j.val] := Quotient.exact hij
    have hagree := alInv_agree hinv
    have hrow : rowSig st.toTable st.U[i.val] = rowSig st.toTable st.U[j.val] := by
      unfold rowSig
      apply List.map_congr_left
      intro v hv
      rw [(hagree _ (List.getElem_mem i.isLt) v hv).1,
          (hagree _ (List.getElem_mem j.isLt) v hv).1]
      exact hneq v
    have heq_map : (st.U.map (rowSig st.toTable))[i.val]'(by simp) =
        (st.U.map (rowSig st.toTable))[j.val]'(by simp) := by
      simp only [List.getElem_map, hrow]
    exact Fin.ext (hinv.nodupRows.getElem_inj_iff.mp heq_map)
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, (minDFA_minimal L).2] at hcard
  exact hcard

private theorem alInv_cache_len_le {α : Type} [DecidableEq α] {alpha : List α} {L : List α → Bool}
    [Fintype (NerodeState L)] [Fintype (NerodeState (reverseLang L))] {st : ALState α}
    (hinv : ALInv alpha L st) :
    st.cache.length ≤ (1 + alpha.length) * nerodeIndex L * st.V.length := by
  have hfm : ∀ {β γ : Type} (l : List β) (f : β → List γ) (c : Nat),
      (∀ x ∈ l, (f x).length = c) → (l.flatMap f).length = l.length * c := by
    intro β γ l f c hf
    induction l with
    | nil => simp
    | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, hf x List.mem_cons_self,
            ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)), List.length_cons, Nat.succ_mul,
            Nat.add_comm]
  let S1 := st.U.flatMap fun u => st.V.map fun v => u ++ v
  let S2 := st.U.flatMap fun u => alpha.flatMap fun a => st.V.map fun v => u ++ [a] ++ v
  let allW := S1 ++ S2
  have hlen1 : S1.length = st.U.length * st.V.length :=
    hfm st.U _ st.V.length (fun _ _ => by simp)
  have hlen2 : S2.length = st.U.length * (alpha.length * st.V.length) :=
    hfm st.U _ (alpha.length * st.V.length)
      (fun _ _ => hfm alpha _ st.V.length (fun _ _ => by simp))
  have hsub : (st.cache.map Prod.fst).toFinset ⊆ allW.toFinset := by
    intro w hw
    simp only [List.mem_toFinset, List.mem_map] at hw
    obtain ⟨p, hp_mem, rfl⟩ := hw
    simp only [allW, List.mem_toFinset, List.mem_append]
    rcases hinv.cacheBound p hp_mem with ⟨u, hu, v, hv, hp⟩ | ⟨u, hu, a, ha, v, hv, hp⟩
    · left
      simp only [S1, List.mem_flatMap, List.mem_map]
      exact ⟨u, hu, v, hv, hp.symm⟩
    · right
      simp only [S2, List.mem_flatMap, List.mem_map]
      exact ⟨u, hu, a, ha, v, hv, hp.symm⟩
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hinv.nodupCache, List.length_map] at hc
  have hall : allW.toFinset.card ≤ allW.length := List.toFinset_card_le allW
  have hU := alInv_U_len_le hinv
  have hcomb : allW.length ≤ (1 + alpha.length) * nerodeIndex L * st.V.length := by
    dsimp only [allW]
    rw [List.length_append, hlen1, hlen2]
    have hmul : st.U.length * st.V.length + st.U.length * (alpha.length * st.V.length) =
        (1 + alpha.length) * st.U.length * st.V.length := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_left_comm st.U.length alpha.length,
          Nat.mul_assoc]
    rw [hmul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hU)
  exact hc.trans (hall.trans hcomb)

private theorem initALState_inv {α : Type} [DecidableEq α] (alpha : List α) (L : List α → Bool)
    (mat : AFAMAT α) (hMQ : ∀ w, mat.mq w = L w)
    [Fintype (NerodeState L)] [Fintype (NerodeState (reverseLang L))] :
    ALInv alpha L (initALState alpha mat) := by
  have hf := fillTableCacheAFA_spec alpha L mat hMQ [[]] [[]] []
    (fun _ h => False.elim (List.not_mem_nil h)) List.nodup_nil
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, hf.2.1, hf.1, hf.2.2.2.1, hf.2.2.2.2.1, ?_⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_self
  · intro s hs p hp
    simp only [initALState, ALState.toTable, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    subst hs
    rcases hp with ⟨t, ht⟩
    exact (List.append_eq_nil_iff.mp ht).1
  · intro e he q hq
    simp only [initALState, ALState.toTable, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    subst he
    rcases hq with ⟨t, ht⟩
    exact (List.append_eq_nil_iff.mp ht).2
  · exact List.nodup_singleton []
  · exact List.nodup_singleton []
  · simp [initALState, ALState.toTable]
  · intro p hp
    rcases hf.2.2.2.2.2 p hp with hnil | h1 | h2
    · exact False.elim (List.not_mem_nil hnil)
    · exact Or.inl h1
    · exact Or.inr h2

private theorem alCloseLoop_step_inv {α : Type} [DecidableEq α] (alpha : List α)
    (L : List α → Bool) (mat : AFAMAT α) (hMQ : ∀ w, mat.mq w = L w)
    [Fintype (NerodeState L)] [Fintype (NerodeState (reverseLang L))]
    {st : ALState α} (hinv : ALInv alpha L st) {ua : List α}
    (hfind : findUnclosedP alpha st.toTable = some ua) :
    ALInv alpha L ⟨st.U ++ [ua], st.V, fillTableCacheAFA alpha mat (st.U ++ [ua]) st.V st.cache,
      st.ceCount, st.eqCount⟩ := by
  obtain ⟨u, hu, a, ha, hua_eq, hnot_gen⟩ := findUnclosedP_some_spec alpha st.toTable hfind
  have hnot_mem : rowSig st.toTable ua ∉ distinctRowList st.toTable := by
    intro hm
    rw [hua_eq] at hm
    apply hnot_gen
    refine (isGenByBasis_iff_bP st.toTable (distinctRowList st.toTable)
      (rowSig st.toTable (u ++ [a])) (rowSig_length st.toTable (u ++ [a]))).mp
      ⟨.var (rowSig st.toTable (u ++ [a])), fun _ hp => by cases hp; exact hm, ?_⟩
    apply List.ext_getElem (by rw [evalRows_length, rowSig_length])
    intro j hj1 hj2
    have hj_E : j < st.toTable.E.length := by simpa [evalRows_length] using hj1
    have hj_map : j < (List.map (fun e => st.toTable.T ((u ++ [a]) ++ e)) st.toTable.E).length := by
      simpa using hj_E
    simp only [evalRows, evalRowAt, rowSig, PBool.eval, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_map, List.getElem_map,
        Option.getD_some]
  let U' := st.U ++ [ua]
  let c' := fillTableCacheAFA alpha mat U' st.V st.cache
  have hf := fillTableCacheAFA_spec alpha L mat hMQ U' st.V st.cache hinv.cacheSound hinv.nodupCache
  have hprefix_U' : PrefixClosed U' := by
    intro s hs p hp
    rcases List.mem_append.mp hs with hsU | hs_ua
    · exact List.mem_append_left _ (hinv.valid.2.2.1 s hsU p hp)
    · have hs_eq : s = u ++ [a] := by simpa [hua_eq] using List.mem_singleton.mp hs_ua
      subst hs_eq
      rcases hp with ⟨t, ht⟩
      cases t with
      | nil =>
          simp only [List.append_nil] at ht
          subst ht
          exact List.mem_append_right _ (by simp [hua_eq])
      | cons x xs =>
          have hpre : p <+: u := by
            have hlen : p.length ≤ u.length := by
              have hl := congrArg List.length ht
              simp only [List.length_append, List.length_cons, List.length_nil] at hl
              omega
            refine ⟨u.drop p.length, ?_⟩
            have htake : (p ++ x :: xs).take p.length = p := List.take_left
            rw [ht, List.take_append_of_le_length hlen] at htake
            calc p ++ u.drop p.length
                = u.take p.length ++ u.drop p.length := by rw [htake]
              _ = u := List.take_append_drop p.length u
          exact List.mem_append_left _ (hinv.valid.2.2.1 u hu p hpre)
  have hua_not_U : ua ∉ st.U := fun huaU =>
    hnot_mem ((mem_distinctRowList_iff st.toTable _).mpr ⟨ua, huaU, rfl⟩)
  have hnodupU' : U'.Nodup :=
    List.nodup_append.mpr ⟨hinv.nodupU, List.nodup_singleton ua,
      fun x hx y hy heq => by rw [List.mem_singleton.mp hy] at heq; subst heq; exact hua_not_U hx⟩
  let st' : ALState α := ⟨U', st.V, c', st.ceCount, st.eqCount⟩
  have hsig_eq_U : ∀ x ∈ st.U, rowSig st'.toTable x = rowSig st.toTable x := by
    intro x hx
    rw [alInv_rowSig_eq hinv (fun v hv => hinv.cacheCov1 x hx v hv)]
    apply List.map_congr_left
    intro v hv
    obtain ⟨b, hb⟩ := hf.2.2.2.1 x (List.mem_append_left _ hx) v hv
    exact cacheEval_eq_of_mem L hf.1 hb
  have hsig_eq_ua : rowSig st'.toTable ua = rowSig st.toTable ua := by
    have hcov_old : ∀ v ∈ st.V, ∃ b, (ua ++ v, b) ∈ st.cache := by
      intro v hv; rw [hua_eq]; exact hinv.cacheCov2 u hu a ha v hv
    rw [alInv_rowSig_eq hinv hcov_old]
    apply List.map_congr_left
    intro v hv
    obtain ⟨b, hb⟩ := hf.2.2.2.1 ua (List.mem_append_right _ List.mem_cons_self) v hv
    exact cacheEval_eq_of_mem L hf.1 hb
  have hnodupRows' : (U'.map (rowSig st'.toTable)).Nodup := by
    rw [show U' = st.U ++ [ua] from rfl, List.map_append, List.map_singleton, hsig_eq_ua]
    have hmap_eq : st.U.map (rowSig st'.toTable) = st.U.map (rowSig st.toTable) :=
      List.map_congr_left hsig_eq_U
    rw [hmap_eq]
    refine List.nodup_append.mpr ⟨hinv.nodupRows, List.nodup_singleton _, ?_⟩
    intro r hr1 r2 hr2 heq
    rw [List.mem_singleton] at hr2
    subst heq; subst hr2
    rw [List.mem_map] at hr1
    obtain ⟨s, hsU, hs_eq⟩ := hr1
    exact hnot_mem ((mem_distinctRowList_iff st.toTable _).mpr ⟨s, hsU, hs_eq⟩)
  have hvalid' : ValidTable st'.toTable :=
    ⟨List.mem_append_left _ hinv.valid.1, hinv.valid.2.1, hprefix_U', hinv.valid.2.2.2⟩
  refine ⟨hvalid', hnodupU', hinv.nodupV, hnodupRows', hf.2.1, hf.1,
    hf.2.2.2.1, hf.2.2.2.2.1, ?_⟩
  intro p hp
  rcases hf.2.2.2.2.2 p hp with hp_old | h1 | h2
  · rcases hinv.cacheBound p hp_old with ⟨x, hx, v, hv, hp1⟩ | ⟨x, hx, b, hb, v, hv, hp1⟩
    · exact Or.inl ⟨x, List.mem_append_left _ hx, v, hv, hp1⟩
    · exact Or.inr ⟨x, List.mem_append_left _ hx, b, hb, v, hv, hp1⟩
  · exact Or.inl h1
  · exact Or.inr h2

private theorem alCloseLoop_spec {α : Type} [DecidableEq α] (alpha : List α)
    (L : List α → Bool) (mat : AFAMAT α) (hMQ : ∀ w, mat.mq w = L w)
    [Fintype (NerodeState L)] [Fintype (NerodeState (reverseLang L))] :
    ∀ (fuel : Nat) (st : ALState α), ALInv alpha L st → nerodeIndex L ≤ st.U.length + fuel →
      let st1 := alCloseLoop fuel alpha mat st
      ALInv alpha L st1 ∧
      IsBasis alpha st1.toTable (distinctRowList st1.toTable) ∧
      st.U.length ≤ st1.U.length ∧
      st1.V = st.V ∧ st1.ceCount = st.ceCount ∧ st1.eqCount = st.eqCount := by
  intro fuel
  induction fuel with
  | zero =>
      intro st hinv hlen
      dsimp only [alCloseLoop]
      have hnone : findUnclosedP alpha st.toTable = none := by
        cases hf : findUnclosedP alpha st.toTable with
        | none => rfl
        | some ua =>
            exfalso
            have hinv' := alCloseLoop_step_inv alpha L mat hMQ hinv hf
            have hlen' := alInv_U_len_le hinv'
            simp only [List.length_append, List.length_singleton] at hlen'
            omega
      exact ⟨hinv, (findUnclosedP_none_iff alpha st.toTable).mp hnone, Nat.le_refl _, rfl, rfl, rfl⟩
  | succ fuel ih =>
      intro st hinv hlen
      dsimp only [alCloseLoop]
      cases hf : findUnclosedP alpha st.toTable with
      | none =>
          exact ⟨hinv, (findUnclosedP_none_iff alpha st.toTable).mp hf, Nat.le_refl _, rfl, rfl, rfl⟩
      | some ua =>
          have hinv' := alCloseLoop_step_inv alpha L mat hMQ hinv hf
          have hlen' : nerodeIndex L ≤ (st.U ++ [ua]).length + fuel := by
            simp only [List.length_append, List.length_singleton]
            omega
          have hrec := ih _ hinv' hlen'
          refine ⟨hrec.1, hrec.2.1, Nat.le_trans (by simp) hrec.2.2.1, hrec.2.2.2⟩

private theorem nodup_map_of_inj {β γ : Type} (l : List β) (f : β → γ)
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons]
      rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_xs⟩
      refine ⟨?_, ih hnd_xs (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha)
        b (List.mem_cons_of_mem _ hb))⟩
      intro hm
      obtain ⟨y, hy, hy_eq⟩ := List.mem_map.mp hm
      have heq := hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hy_eq
      subst heq
      exact hx_not hy

private theorem alInv_addSuffixes_step {α : Type} [DecidableEq α] (alpha : List α)
    (L : List α → Bool) (mat : AFAMAT α) (hMQ : ∀ w, mat.mq w = L w)
    [Fintype (NerodeState L)] [Fintype (NerodeState (reverseLang L))]
    (st : ALState α) (hinv : ALInv alpha L st) (w : List α) (ce eq : Nat) :
    let V' := addSuffixesList st.V w
    let c' := fillTableCacheAFA alpha mat st.U V' st.cache
    ALInv alpha L ⟨st.U, V', c', ce, eq⟩ := by
  intro V' c'
  have hV := addSuffixesList_spec st.V w hinv.valid.2.1 hinv.valid.2.2.2 hinv.nodupV
  have hf := fillTableCacheAFA_spec alpha L mat hMQ st.U V' st.cache hinv.cacheSound hinv.nodupCache
  let st' : ALState α := ⟨st.U, V', c', ce, eq⟩
  have hnodupRows' : (st.U.map (rowSig st'.toTable)).Nodup := by
    refine nodup_map_of_inj st.U (rowSig st'.toTable) hinv.nodupU ?_
    intro u₁ hu₁ u₂ hu₂ heq'
    have hrow_old : rowSig st.toTable u₁ = rowSig st.toTable u₂ := by
      unfold rowSig
      apply List.map_congr_left
      intro v hv
      have hv' : v ∈ V' := hV.1 v hv
      obtain ⟨b1, hb1⟩ := hf.2.2.2.1 u₁ hu₁ v hv'
      obtain ⟨b2, hb2⟩ := hf.2.2.2.1 u₂ hu₂ v hv'
      have hi1 : st'.toTable.T (u₁ ++ v) = L (u₁ ++ v) := cacheEval_eq_of_mem L hf.1 hb1
      have hj1 : st'.toTable.T (u₂ ++ v) = L (u₂ ++ v) := cacheEval_eq_of_mem L hf.1 hb2
      have hi0 : st.toTable.T (u₁ ++ v) = L (u₁ ++ v) := (alInv_agree hinv u₁ hu₁ v hv).1
      have hj0 : st.toTable.T (u₂ ++ v) = L (u₂ ++ v) := (alInv_agree hinv u₂ hu₂ v hv).1
      have hcol : L (u₁ ++ v) = L (u₂ ++ v) := by
        rw [← hi1, ← hj1]
        have hfind1 := congrArg (fun l => l.getD (V'.idxOf v) false) heq'
        have hv_lt : V'.idxOf v < V'.length := List.idxOf_lt_length_of_mem hv'
        have hidx1 : (rowSig st'.toTable u₁).getD (V'.idxOf v) false =
            st'.toTable.T (u₁ ++ v) := by
          rw [rowSig_getD st'.toTable u₁ hv_lt]
          exact congrArg (fun x => st'.toTable.T (u₁ ++ x)) (List.getElem_idxOf hv_lt)
        have hidx2 : (rowSig st'.toTable u₂).getD (V'.idxOf v) false =
            st'.toTable.T (u₂ ++ v) := by
          rw [rowSig_getD st'.toTable u₂ hv_lt]
          exact congrArg (fun x => st'.toTable.T (u₂ ++ x)) (List.getElem_idxOf hv_lt)
        rwa [hidx1, hidx2] at hfind1
      rw [hi0, hj0, hcol]
    obtain ⟨i₁, hi₁, h1⟩ := List.getElem_of_mem hu₁
    obtain ⟨i₂, hi₂, h2⟩ := List.getElem_of_mem hu₂
    have heq_map : (st.U.map (rowSig st.toTable))[i₁]'(by simp; exact hi₁) =
        (st.U.map (rowSig st.toTable))[i₂]'(by simp; exact hi₂) := by
      simp only [List.getElem_map, h1, h2, hrow_old]
    have hi_eq := hinv.nodupRows.getElem_inj_iff.mp heq_map
    subst hi_eq
    rw [← h1, ← h2]
  have hvalid' : ValidTable st'.toTable :=
    ⟨hinv.valid.1, hV.1 [] hinv.valid.2.1, hinv.valid.2.2.1, hV.2.2.1⟩
  refine ⟨hvalid', hinv.nodupU, hV.2.2.2.1, hnodupRows', hf.2.1, hf.1,
    hf.2.2.2.1, hf.2.2.2.2.1, ?_⟩
  intro p hp
  rcases hf.2.2.2.2.2 p hp with hp_old | h1 | h2
  · rcases hinv.cacheBound p hp_old with ⟨u, hu, v, hv, hp1⟩ | ⟨u, hu, a, ha, v, hv, hp1⟩
    · exact Or.inl ⟨u, hu, v, hV.1 v hv, hp1⟩
    · exact Or.inr ⟨u, hu, a, ha, v, hV.1 v hv, hp1⟩
  · exact Or.inl h1
  · exact Or.inr h2

private theorem alStarStarLoop_sound_spec {α : Type} [DecidableEq α] (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha) (L : List α → Bool) (mat : AFAMAT α)
    (hSound : SoundAFAMAT L mat)
    [Fintype (NerodeState L)] [Fintype (NerodeState (reverseLang L))] :
    ∀ (eqFuel closeFuel : Nat) (st : ALState α),
      nerodeIndex L ≤ st.U.length + closeFuel →
      ALInv alpha L st →
      st.eqCount ≤ 2 * st.ceCount →
      st.ceCount + 1 ≤ revClassCount L st.V →
      nerodeIndex (reverseLang L) ≤ st.ceCount + eqFuel →
      ∃ res, alStarStarLoop eqFuel closeFuel alpha mat st = some res ∧
        res.hyp.lang = L ∧
        IsResidual res.hyp ∧
        res.stateCount ≤ nerodeIndex L ∧
        res.finalState.ceCount ≤ nerodeIndex (reverseLang L) - 1 ∧
        res.finalState.eqCount ≤ 2 * nerodeIndex (reverseLang L) ∧
        res.finalState.U.length ≤ nerodeIndex L ∧
        res.finalState.cache.length ≤
          (1 + alpha.length) * nerodeIndex L * res.finalState.V.length ∧
        (∀ m : Nat,
          (∀ {k : Nat} (B : AFA α (Fin k)) {γ : List α}, mat.eq B = some γ → γ.length ≤ m) →
          st.V.length ≤ 1 + st.ceCount * m →
          res.finalState.V.length ≤ 1 + (nerodeIndex (reverseLang L) - 1) * m) := by
  intro eqFuel
  induction eqFuel with
  | zero =>
      intro closeFuel st _ _ _ hrev hcap
      exfalso
      have hbd := revClassCount_le_nerodeIndex L st.V
      omega
  | succ eqFuel ih =>
      intro closeFuel st hcf hinv heq hrev hcap
      dsimp only [alStarStarLoop]
      have hcl := alCloseLoop_spec alpha L mat hSound.1 closeFuel st hinv hcf
      set st1 := alCloseLoop closeFuel alpha mat st
      rcases hcl with ⟨hinv1, hB_full, hU_le1, hV1, hce1, heq1⟩
      set tbl := st1.toTable
      set P := findMinimalBasis alpha tbl
      set AP := tableToAFA tbl P
      have hMin := findMinimalBasis_spec alpha tbl hB_full
      have hCons1 := (rowSig_nodup_imp_consistent alpha tbl hinv1.nodupU hinv1.nodupRows).1
      have hAgree1 := alInv_agree hinv1
      cases hEqP : mat.eq AP with
      | some w =>
          have hce_w := hSound.2.2 AP hEqP
          have hrev' := revClassCount_addSuffixes_lt alpha halpha tbl P L hinv1.valid
            hinv1.nodupV hAgree1 hMin.1 hMin.2.2.1 hce_w
          let st' : ALState α := ⟨st1.U, addSuffixesList st1.V w,
            fillTableCacheAFA alpha mat st1.U (addSuffixesList st1.V w) st1.cache,
            st1.ceCount + 1, st1.eqCount + 1⟩
          have hinv' := alInv_addSuffixes_step alpha L mat hSound.1 st1 hinv1 w (st1.ceCount + 1)
            (st1.eqCount + 1)
          have hrev_next : st'.ceCount + 1 ≤ revClassCount L st'.V := by
            change (st1.ceCount + 1) + 1 ≤ revClassCount L (addSuffixesList st1.V w)
            change revClassCount L st1.V + 1 ≤ revClassCount L (addSuffixesList st1.V w) at hrev'
            rw [← hV1, ← hce1] at hrev
            exact Nat.le_trans (Nat.add_le_add_right hrev 1) hrev'
          have hcf' : nerodeIndex L ≤ st'.U.length + closeFuel := by
            change nerodeIndex L ≤ st1.U.length + closeFuel; omega
          have heq' : st'.eqCount ≤ 2 * st'.ceCount := by
            change st1.eqCount + 1 ≤ 2 * (st1.ceCount + 1); rw [heq1, hce1]; omega
          have hcap' : nerodeIndex (reverseLang L) ≤ st'.ceCount + eqFuel := by
            change nerodeIndex (reverseLang L) ≤ (st1.ceCount + 1) + eqFuel; omega
          obtain ⟨res, hres, hL, hR, hS, hCE, hEQ, hU, hC, hVfn⟩ :=
            ih closeFuel st' hcf' hinv' heq' hrev_next hcap'
          refine ⟨res, by dsimp only [alStarStarLoop]; exact hres,
            hL, hR, hS, hCE, hEQ, hU, hC, fun m hm hVlen => ?_⟩
          apply hVfn m hm
          have hspecV := addSuffixesList_spec st1.V w hinv1.valid.2.1 hinv1.valid.2.2.2
            hinv1.nodupV
          change (addSuffixesList st1.V w).length ≤ 1 + (st1.ceCount + 1) * m
          calc (addSuffixesList st1.V w).length
              ≤ st1.V.length + w.length := hspecV.2.2.2.2
            _ ≤ (1 + st1.ceCount * m) + m := Nat.add_le_add (hV1 ▸ hce1 ▸ hVlen) (hm AP hEqP)
            _ = 1 + (st1.ceCount + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
      | none =>
          have hL_P : AP.lang = L := (hSound.2.1 AP).mp hEqP
          set P' := distinctRowList tbl
          set AP' := tableToAFA tbl P'
          cases hEqP' : mat.eq AP' with
          | some w =>
              have hce_w := hSound.2.2 AP' hEqP'
              have hrev' := revClassCount_addSuffixes_lt alpha halpha tbl P' L hinv1.valid
                hinv1.nodupV hAgree1 (fun _ h => h) hB_full hce_w
              let st' : ALState α := ⟨st1.U, addSuffixesList st1.V w,
                fillTableCacheAFA alpha mat st1.U (addSuffixesList st1.V w) st1.cache,
                st1.ceCount + 1, st1.eqCount + 1 + 1⟩
              have hinv' := alInv_addSuffixes_step alpha L mat hSound.1 st1 hinv1 w (st1.ceCount + 1)
                (st1.eqCount + 1 + 1)
              have hrev_next : st'.ceCount + 1 ≤ revClassCount L st'.V := by
                change (st1.ceCount + 1) + 1 ≤ revClassCount L (addSuffixesList st1.V w)
                change revClassCount L st1.V + 1 ≤ revClassCount L (addSuffixesList st1.V w) at hrev'
                rw [← hV1, ← hce1] at hrev
                exact Nat.le_trans (Nat.add_le_add_right hrev 1) hrev'
              have hcf' : nerodeIndex L ≤ st'.U.length + closeFuel := by
                change nerodeIndex L ≤ st1.U.length + closeFuel; omega
              have heq' : st'.eqCount ≤ 2 * st'.ceCount := by
                change st1.eqCount + 1 + 1 ≤ 2 * (st1.ceCount + 1); rw [heq1, hce1]; omega
              have hcap' : nerodeIndex (reverseLang L) ≤ st'.ceCount + eqFuel := by
                change nerodeIndex (reverseLang L) ≤ (st1.ceCount + 1) + eqFuel; omega
              obtain ⟨res, hres, hL, hR, hS, hCE, hEQ, hU, hC, hVfn⟩ :=
                ih closeFuel st' hcf' hinv' heq' hrev_next hcap'
              refine ⟨res, by dsimp only [alStarStarLoop]; exact hres,
                hL, hR, hS, hCE, hEQ, hU, hC, fun m hm hVlen => ?_⟩
              apply hVfn m hm
              have hspecV := addSuffixesList_spec st1.V w hinv1.valid.2.1 hinv1.valid.2.2.2
                hinv1.nodupV
              change (addSuffixesList st1.V w).length ≤ 1 + (st1.ceCount + 1) * m
              calc (addSuffixesList st1.V w).length
                  ≤ st1.V.length + w.length := hspecV.2.2.2.2
                _ ≤ (1 + st1.ceCount * m) + m := Nat.add_le_add (hV1 ▸ hce1 ▸ hVlen) (hm AP' hEqP')
                _ = 1 + (st1.ceCount + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
          | none =>
              have hL_P' : AP'.lang = L := (hSound.2.1 AP').mp hEqP'
              have hRes := lemma9_double_eq_residual alpha halpha tbl P L hinv1.valid hCons1
                hAgree1 hMin.2.1 hMin.1 hMin.2.2.1 hB_full hL_P hL_P'
              have hbd := revClassCount_le_nerodeIndex L st1.V
              have hce_le : st1.ceCount ≤ nerodeIndex (reverseLang L) - 1 := by
                rw [← hV1, ← hce1] at hrev; omega
              have hpos : 1 ≤ nerodeIndex (reverseLang L) :=
                (revClassCount_pos_of_nil_mem L hinv1.valid.2.1).trans
                  (revClassCount_le_nerodeIndex L st1.V)
              have hEQ_le : st1.eqCount + 1 + 1 ≤ 2 * nerodeIndex (reverseLang L) := by
                rw [heq1, hce1] at *; omega
              refine ⟨⟨P.length, AP, ⟨st1.U, st1.V, st1.cache, st1.ceCount, st1.eqCount + 1 + 1⟩⟩,
                by dsimp only [alStarStarLoop], hL_P, hRes, ?_, hce_le, hEQ_le,
                by dsimp only; exact alInv_U_len_le hinv1,
                by dsimp only; exact alInv_cache_len_le hinv1, fun m _ hVlen => ?_⟩
              · have hsub_fin : P.toFinset ⊆ (distinctRowList tbl).toFinset := by
                  intro p hp
                  simp only [List.mem_toFinset] at hp ⊢
                  exact hMin.1 p hp
                have hc := Finset.card_le_card hsub_fin
                rw [List.toFinset_card_of_nodup hMin.2.1,
                    List.toFinset_card_of_nodup (distinctRowList_nodup tbl)] at hc
                have hlen_d : (distinctRowList tbl).length = st1.U.length :=
                  (rowSig_nodup_imp_consistent alpha tbl hinv1.nodupU hinv1.nodupRows).2.symm
                exact hc.trans (hlen_d ▸ alInv_U_len_le hinv1)
              · calc st1.V.length ≤ 1 + st1.ceCount * m := hV1 ▸ hce1 ▸ hVlen
                  _ ≤ 1 + (nerodeIndex (reverseLang L) - 1) * m :=
                      Nat.add_le_add_left (Nat.mul_le_mul_right m hce_le) 1

/-- Convergence, soundness, and residuality of `alStarStarLearn` under `SoundAFAMAT`. -/
theorem alStarStarLearn_sound {α : Type} [DecidableEq α] (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha) (L : List α → Bool) (hReg : AngDFA.IsRegularLang L)
    (mat : AFAMAT α) (hSound : SoundAFAMAT L mat) :
    ∃ res, alStarStarLearn (nerodeIndex (reverseLang L)) (nerodeIndex L) alpha mat = some res ∧
      res.hyp.lang = L ∧
      IsResidual res.hyp ∧
      res.stateCount ≤ nerodeIndex L ∧
      res.finalState.ceCount ≤ nerodeIndex (reverseLang L) - 1 ∧
      res.finalState.eqCount ≤ 2 * nerodeIndex (reverseLang L) ∧
      res.finalState.U.length ≤ nerodeIndex L := by
  obtain ⟨hfin, _⟩ := regular_nerodeState_finite hReg
  obtain ⟨hfinR, _, _⟩ := regular_reverseLang_bounds hReg
  let _inst : Fintype (NerodeState L) := Fintype.ofFinite (NerodeState L)
  let _instR : Fintype (NerodeState (reverseLang L)) := Fintype.ofFinite (NerodeState (reverseLang L))
  have hinv0 := initALState_inv alpha L mat hSound.1
  have hrev0 : 1 ≤ revClassCount L (initALState alpha mat).V :=
    revClassCount_pos_of_nil_mem L hinv0.valid.2.1
  obtain ⟨res, hres, hL, hR, hS, hCE, hEQ, hU, _, _⟩ :=
    alStarStarLoop_sound_spec alpha halpha L mat hSound
      (nerodeIndex (reverseLang L)) (nerodeIndex L) (initALState alpha mat)
      (by omega) hinv0 (by simp [initALState]) hrev0 (by simp [initALState])
  exact ⟨res, hres, hL, hR, hS, hCE, hEQ, hU⟩

/-- **Theorem 2 (`theorem2_alstarstar_learning`):** On any regular language `L` over finite
alphabet `alpha` with a sound `AFAMAT` returning counterexamples of length at most `m`,
`alStarStarLearn (nerodeIndex (reverseLang L)) (nerodeIndex L) alpha mat` terminates and returns
a residual AFA recognizing `L` with `stateCount ≤ κ_L`, `ceCount ≤ κ̂_L - 1`,
`eqCount ≤ 2 * κ̂_L`, `|V| ≤ 1 + (κ̂_L - 1) * m`, and
`|cache| ≤ (1 + |Σ|) * κ_L * (1 + (κ̂_L - 1) * m)`. -/
theorem theorem2_alstarstar_learning {α : Type} [DecidableEq α] (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha) (L : List α → Bool) (hReg : AngDFA.IsRegularLang L)
    (m : Nat) (mat : AFAMAT α) (hCorr : CorrectAFAMAT L m mat) :
    ∃ res, alStarStarLearn (nerodeIndex (reverseLang L)) (nerodeIndex L) alpha mat = some res ∧
      res.hyp.lang = L ∧
      IsResidual res.hyp ∧
      res.stateCount ≤ nerodeIndex L ∧
      res.finalState.ceCount ≤ nerodeIndex (reverseLang L) - 1 ∧
      res.finalState.eqCount ≤ 2 * nerodeIndex (reverseLang L) ∧
      res.finalState.U.length ≤ nerodeIndex L ∧
      res.finalState.V.length ≤ 1 + (nerodeIndex (reverseLang L) - 1) * m ∧
      res.finalState.cache.length ≤
        (1 + alpha.length) * nerodeIndex L * (1 + (nerodeIndex (reverseLang L) - 1) * m) := by
  obtain ⟨hfin, _⟩ := regular_nerodeState_finite hReg
  obtain ⟨hfinR, _, _⟩ := regular_reverseLang_bounds hReg
  let _inst : Fintype (NerodeState L) := Fintype.ofFinite (NerodeState L)
  let _instR : Fintype (NerodeState (reverseLang L)) := Fintype.ofFinite (NerodeState (reverseLang L))
  have hSound := correctAFAMAT_sound hCorr
  have hinv0 := initALState_inv alpha L mat hSound.1
  have hrev0 : 1 ≤ revClassCount L (initALState alpha mat).V :=
    revClassCount_pos_of_nil_mem L hinv0.valid.2.1
  obtain ⟨res, hres, hL, hR, hS, hCE, hEQ, hU, hC, hVfn⟩ :=
    alStarStarLoop_sound_spec alpha halpha L mat hSound
      (nerodeIndex (reverseLang L)) (nerodeIndex L) (initALState alpha mat)
      (by omega) hinv0 (by simp [initALState]) hrev0 (by simp [initALState])
  have hV := hVfn m (fun {_} B {_} hγ => (hCorr.2.2 B hγ).2) (by simp [initALState])
  exact ⟨res, hres, hL, hR, hS, hCE, hEQ, hU, hV,
    hC.trans (Nat.mul_le_mul_left _ hV)⟩

/-- **Optimality of `AL**` Bases (`theorem2_optimal_basis_minimal_rafa`):** For any regular
language `L` over `alpha` and any `k`-state residual AFA `A` recognizing `L`, there exists a
valid, consistent observation table `tbl` with `P ⊆ distinctRowList tbl` of size `|P| ≤ k`
such that `tableToAFA tbl P` is a residual AFA recognizing `L`. -/
theorem theorem2_optimal_basis_minimal_rafa {α : Type} [DecidableEq α] (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha) (L : List α → Bool) (hReg : AngDFA.IsRegularLang L)
    {Q : Type} [Fintype Q] (A : AFA α Q) (hA_lang : A.lang = L) (hA_res : IsResidual A) :
    ∃ (tbl : ObsTable α) (P : List (List Bool)),
      ValidTable tbl ∧
      IsConsistent alpha tbl ∧
      IsBasis alpha tbl P ∧
      P.Nodup ∧
      (∀ p ∈ P, p ∈ distinctRowList tbl) ∧
      P.length ≤ Fintype.card Q ∧
      (tableToAFA tbl P).lang = L ∧
      IsResidual (tableToAFA tbl P) := by
  classical
  obtain ⟨hfinR, _, _⟩ := regular_reverseLang_bounds hReg
  let _instR : Fintype (NerodeState (reverseLang L)) := Fintype.ofFinite (NerodeState (reverseLang L))
  choose wit hwit using hA_res
  let equivQ := Fintype.equivFin Q
  let witWords : List (List α) := (List.finRange (Fintype.card Q)).map (fun i => wit (equivQ.symm i))
  let initsOf (w : List α) : List (List α) := (List.range (w.length + 1)).map w.take
  let tailsOf (w : List α) : List (List α) := (List.range (w.length + 1)).map w.drop
  let U : List (List α) := (([] :: witWords).flatMap initsOf).dedup
  let rawV : List (List α) := [] :: (Finset.univ.toList.map fun (c : NerodeState (reverseLang L)) =>
    (Quotient.out c).reverse)
  let V : List (List α) := (rawV.flatMap tailsOf).dedup
  let tbl : ObsTable α := ⟨U, V, L⟩
  have hmem_inits : ∀ {w p : List α}, p ∈ initsOf w ↔ p <+: w := by
    intro w p
    simp only [initsOf, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact List.take_prefix k w
    · rintro ⟨t, rfl⟩
      refine ⟨p.length, by simp, ?_⟩
      exact List.take_left
  have hmem_tails : ∀ {w q : List α}, q ∈ tailsOf w ↔ q <:+ w := by
    intro w q
    simp only [tailsOf, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact List.drop_suffix k w
    · rintro ⟨t, rfl⟩
      refine ⟨t.length, by simp, ?_⟩
      exact List.drop_left
  have hnil_U : [] ∈ U := by
    rw [List.mem_dedup, List.mem_flatMap]
    exact ⟨[], List.mem_cons_self, hmem_inits.mpr List.nil_prefix⟩
  have hpre_U : PrefixClosed U := by
    intro s hs p hp
    rw [List.mem_dedup, List.mem_flatMap] at hs ⊢
    obtain ⟨w, hw, hsw⟩ := hs
    exact ⟨w, hw, hmem_inits.mpr (hp.trans (hmem_inits.mp hsw))⟩
  have hnil_V : [] ∈ V := by
    rw [List.mem_dedup, List.mem_flatMap]
    exact ⟨[], List.mem_cons_self, hmem_tails.mpr List.nil_suffix⟩
  have hsuf_V : SuffixClosed V := by
    intro e he q hq
    rw [List.mem_dedup, List.mem_flatMap] at he ⊢
    obtain ⟨w, hw, hew⟩ := he
    exact ⟨w, hw, hmem_tails.mpr (hq.trans (hmem_tails.mp hew))⟩
  have hValid : ValidTable tbl := ⟨hnil_U, hnil_V, hpre_U, hsuf_V⟩
  have hV_cov : ∀ w : List α, ∃ v ∈ V, ∀ u : List α, L (u ++ w) = L (u ++ v) := by
    intro w
    let c : NerodeState (reverseLang L) := Quotient.mk (nerodeSetoid (reverseLang L)) w.reverse
    let v := (Quotient.out c).reverse
    have hv_mem : v ∈ V := by
      rw [List.mem_dedup, List.mem_flatMap]
      refine ⟨v, List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), rfl⟩),
        hmem_tails.mpr (List.suffix_refl v)⟩
    have hneq : NerodeEquiv (reverseLang L) w.reverse v.reverse := by
      dsimp only [v]
      rw [List.reverse_reverse]
      exact Quotient.exact (Quotient.out_eq c).symm
    exact ⟨v, hv_mem, (nerodeEquiv_reverseLang_iff L w v).mp hneq⟩
  have hCons : IsConsistent alpha tbl := by
    intro s₁ _ s₂ _ hrow a _
    unfold rowSig at hrow ⊢
    apply List.map_congr_left
    intro e he
    obtain ⟨v, hv, hEq⟩ := hV_cov ([a] ++ e)
    dsimp only [tbl]
    rw [List.append_assoc, hEq s₁, List.append_assoc, hEq s₂]
    have hcongr := congrArg (fun l => l.getD (V.idxOf v) false) hrow
    have hv_lt : V.idxOf v < V.length := List.idxOf_lt_length_of_mem hv
    have hi1 : (List.map (fun x => L (s₁ ++ x)) V).getD (V.idxOf v) false = L (s₁ ++ v) := by
      simp [hv_lt, List.getElem_idxOf hv_lt]
    have hi2 : (List.map (fun x => L (s₂ ++ x)) V).getD (V.idxOf v) false = L (s₂ ++ v) := by
      simp [hv_lt, List.getElem_idxOf hv_lt]
    rwa [hi1, hi2] at hcongr
  have hwit_mem : ∀ q : Q, wit q ∈ U := by
    intro q
    rw [List.mem_dedup, List.mem_flatMap]
    refine ⟨wit q, List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨equivQ q, List.mem_finRange _, by simp⟩), hmem_inits.mpr (List.prefix_refl _)⟩
  let P_raw : List (List Bool) :=
    (List.finRange (Fintype.card Q)).map (fun i => rowSig tbl (wit (equivQ.symm i)))
  let P : List (List Bool) := P_raw.dedup
  have hP_nd : P.Nodup := List.nodup_dedup _
  have hP_sub : ∀ p ∈ P, p ∈ distinctRowList tbl := by
    intro p hp
    rw [List.mem_dedup, List.mem_map] at hp
    obtain ⟨i, _, rfl⟩ := hp
    exact (mem_distinctRowList_iff tbl _).mpr ⟨wit (equivQ.symm i), hwit_mem _, rfl⟩
  have hP_len : P.length ≤ Fintype.card Q := by
    calc P.length ≤ P_raw.length := List.Sublist.length_le (List.dedup_sublist P_raw)
      _ = Fintype.card Q := by simp [P_raw]
  have hhasVar_map : ∀ {Q₁ Q₂ : Type} (f : Q₁ → Q₂) (φ : PBool Q₁) (y : Q₂),
      (φ.map f).HasVar y → ∃ x, φ.HasVar x ∧ f x = y := by
    intro Q₁ Q₂ f φ y hy
    induction φ with
    | top | bot => cases hy
    | var x => cases hy; exact ⟨x, rfl, rfl⟩
    | and φ ψ ih1 ih2 =>
        rcases hy with hy1 | hy2
        · obtain ⟨x, hx, rfl⟩ := ih1 hy1; exact ⟨x, Or.inl hx, rfl⟩
        · obtain ⟨x, hx, rfl⟩ := ih2 hy2; exact ⟨x, Or.inr hx, rfl⟩
    | or φ ψ ih1 ih2 =>
        rcases hy with hy1 | hy2
        · obtain ⟨x, hx, rfl⟩ := ih1 hy1; exact ⟨x, Or.inl hx, rfl⟩
        · obtain ⟨x, hx, rfl⟩ := ih2 hy2; exact ⟨x, Or.inr hx, rfl⟩
  have hgen_all : ∀ w : List α, evalRows tbl (bP tbl P (rowSig tbl w)) = rowSig tbl w := by
    intro w
    apply (isGenByBasis_iff_bP tbl P (rowSig tbl w) (rowSig_length tbl w)).mp
    refine ⟨(A.stepWord A.Q0 w).map (fun q => rowSig tbl (wit q)), ?_, ?_⟩
    · intro p hp
      obtain ⟨q, _, rfl⟩ := hhasVar_map _ _ _ hp
      rw [List.mem_dedup, List.mem_map]
      exact ⟨equivQ q, List.mem_finRange _, by simp⟩
    · apply List.ext_getElem (by rw [evalRows_length, rowSig_length])
      intro j hj1 hj2
      rw [evalRows_length] at hj1
      simp only [evalRows, evalRowAt, List.getElem_map, List.getElem_range]
      rw [PBool.eval_map]
      have hcongr : (A.stepWord A.Q0 w).eval (fun q => (rowSig tbl (wit q)).getD j false) =
          (A.stepWord A.Q0 w).eval (fun q => A.evalConfig (.var q) tbl.E[j]) := by
        apply PBool.eval_congr_on
        intro q _
        have hcol : (rowSig tbl (wit q)).getD j false = L (wit q ++ tbl.E[j]) := by
          simp only [rowSig, List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hj1),
              List.getElem_map, Option.getD_some]
        rw [hcol, ← hA_lang]
        have hres_q := congrFun (hwit q) tbl.E[j]
        dsimp only [AFA.fromState, AFA.lang, AFA.eval, residualLang] at hres_q
        rw [AFA.fromConfig_evalConfig] at hres_q
        exact hres_q.symm
      rw [hcongr]
      have heval : (A.stepWord A.Q0 w).eval (fun q => A.evalConfig (.var q) tbl.E[j]) =
          A.eval (w ++ tbl.E[j]) :=
        (AFA.eval_append A w tbl.E[j]).symm
      rw [heval]
      change A.lang (w ++ tbl.E[j]) = (rowSig tbl w)[j]
      rw [hA_lang]
      simp only [rowSig, List.getElem_map]
      rfl
  have hB : IsBasis alpha tbl P :=
    ⟨hP_sub, fun s _ => hgen_all s, fun s _ a _ => hgen_all (s ++ [a])⟩
  have hB' : IsBasis alpha tbl (distinctRowList tbl) :=
    isBasis_mono alpha tbl hP_sub (fun _ h => h) hB
  have hAgree : ∀ s ∈ tbl.S, ∀ e ∈ tbl.E,
      tbl.T (s ++ e) = L (s ++ e) ∧ ∀ a ∈ alpha, tbl.T (s ++ [a] ++ e) = L (s ++ [a] ++ e) :=
    fun _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩
  have hL_P : (tableToAFA tbl P).lang = L := by
    funext w
    exact (tableToAFA_eval_eq_of_suffixes_covered alpha halpha tbl P L hValid hAgree hP_sub hB w
      (fun s _ => hV_cov s)).2
  have hL_P' : (tableToAFA tbl (distinctRowList tbl)).lang = L := by
    funext w
    exact (tableToAFA_eval_eq_of_suffixes_covered alpha halpha tbl (distinctRowList tbl) L
      hValid hAgree (fun _ h => h) hB' w (fun s _ => hV_cov s)).2
  have hRes := lemma9_double_eq_residual alpha halpha tbl P L hValid hCons hAgree hP_nd hP_sub
    hB hB' hL_P hL_P'
  exact ⟨tbl, P, hValid, hCons, hB, hP_nd, hP_sub, hP_len, hL_P, hRes⟩

private def packBits : ∀ {k : Nat}, (Fin k → Bool) → Nat
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * packBits (fun i => f i.succ)

private theorem packBits_lt : ∀ {k : Nat} (f : Fin k → Bool), packBits f < 2 ^ k
  | 0, _ => by simp [packBits]
  | k + 1, f => by
      have ih := packBits_lt (fun i : Fin k => f i.succ)
      dsimp only [packBits]
      rw [pow_succ']
      split_ifs <;> omega

private theorem testBit_packBits : ∀ {k : Nat} (f : Fin k → Bool) (i : Fin k),
    (packBits f).testBit i.val = f i
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i => by
      induction i using Fin.cases with
      | zero =>
          dsimp only [packBits, Fin.val_zero]
          cases f 0 <;> simp [Nat.testBit_zero, Nat.add_mul_mod_self_left]
      | succ j =>
          dsimp only [packBits, Fin.val_succ]
          have ih := testBit_packBits (fun x : Fin _ => f x.succ) j
          cases f 0
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
            exact ih
          · simp only [↓reduceIte]
            rw [Nat.add_comm, Nat.testBit_succ, Nat.mul_add_div (by decide : 0 < 2)]
            exact ih

/-- Reverse deterministic automaton `afaRevDFA A` over packed state `Fin (2 ^ k)` recognizing
`reverseLang A.lang`. -/
def afaRevDFA {α : Type} {k : Nat} (A : AFA α (Fin k)) : AngDFA α (Fin (2 ^ k)) where
  start := ⟨packBits A.F, packBits_lt A.F⟩
  step S a :=
    let val : Fin k → Bool := fun q => S.val.testBit q.val
    let next : Fin k → Bool := fun q => (A.delta q a).eval val
    ⟨packBits next, packBits_lt next⟩
  accept S := A.Q0.eval (fun q => S.val.testBit q.val)

private theorem afaRevDFA_runFrom {α : Type} {k : Nat} (A : AFA α (Fin k))
    (w : List α) :
    ∀ q : Fin k, ((afaRevDFA A).runFrom (afaRevDFA A).start w.reverse).val.testBit q.val =
      A.evalConfig (.var q) w := by
  induction w with
  | nil =>
      intro q
      simp [afaRevDFA, AngDFA.runFrom_nil, testBit_packBits, AFA.evalConfig]
  | cons a w' ih =>
      intro q
      rw [List.reverse_cons, AngDFA.runFrom_append, AngDFA.runFrom_cons, AngDFA.runFrom_nil]
      dsimp only [afaRevDFA]
      rw [testBit_packBits]
      rw [AFA.evalConfig_cons, AFA.evalConfig_eq_eval]
      dsimp only [AFA.stepFormula, PBool.subst]
      apply PBool.eval_congr_on
      intro q' _
      exact ih q'

private theorem afaRevDFA_lang {α : Type} {k : Nat} (A : AFA α (Fin k)) :
    (afaRevDFA A).lang = reverseLang A.lang := by
  funext w
  change A.Q0.eval (fun q => ((afaRevDFA A).runFrom (afaRevDFA A).start w).val.testBit q.val) =
    A.evalConfig A.Q0 w.reverse
  rw [AFA.evalConfig_eq_eval]
  apply PBool.eval_congr_on
  intro q _
  have hrun := afaRevDFA_runFrom A w.reverse q
  rwa [List.reverse_reverse] at hrun

private def fastReachAdd {α : Type} {n₁ n₂ : Nat}
    (acc : List ((Fin n₁ × Fin n₂) × List α)) (q' : Fin n₁ × Fin n₂) (w' : List α) :
    List ((Fin n₁ × Fin n₂) × List α) :=
  if acc.any (fun x => x.1 == q') then acc else acc ++ [(q', w')]

private def fastReachStep {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂))
    (visited : List ((Fin n₁ × Fin n₂) × List α)) : List ((Fin n₁ × Fin n₂) × List α) :=
  visited.foldl (fun acc e =>
    alpha.foldl (fun acc' a =>
      fastReachAdd acc' (M₁.step e.1.1 a, M₂.step e.1.2 a) (e.2 ++ [a])) acc) visited

private def fastReachLoop {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂)) :
    Nat → List ((Fin n₁ × Fin n₂) × List α) → List ((Fin n₁ × Fin n₂) × List α)
  | 0, visited => visited
  | fuel + 1, visited =>
      let next := fastReachStep alpha M₁ M₂ visited
      if next.length ≤ visited.length then visited
      else fastReachLoop alpha M₁ M₂ fuel next

private def fastDFAEquivCheck {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂)) : Option (List α) :=
  let table := fastReachLoop alpha M₁ M₂ (n₁ * n₂) [((M₁.start, M₂.start), [])]
  (table.find? fun e => M₁.accept e.1.1 != M₂.accept e.1.2).map Prod.snd

private theorem fastReachAdd_props {α : Type} {n₁ n₂ : Nat}
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂))
    (acc : List ((Fin n₁ × Fin n₂) × List α)) (q' : Fin n₁ × Fin n₂) (w' : List α)
    (hsound : ∀ e ∈ acc, M₁.run e.2 = e.1.1 ∧ M₂.run e.2 = e.1.2)
    (hnd : (acc.map Prod.fst).Nodup)
    (hw : M₁.run w' = q'.1 ∧ M₂.run w' = q'.2) :
    (∀ e ∈ fastReachAdd acc q' w', M₁.run e.2 = e.1.1 ∧ M₂.run e.2 = e.1.2) ∧
    ((fastReachAdd acc q' w').map Prod.fst).Nodup ∧
    (∀ e ∈ acc, e ∈ fastReachAdd acc q' w') ∧
    (∃ e ∈ fastReachAdd acc q' w', e.1 = q') ∧
    acc.length ≤ (fastReachAdd acc q' w').length ∧
    ((fastReachAdd acc q' w').length ≤ acc.length → fastReachAdd acc q' w' = acc) := by
  unfold fastReachAdd
  split_ifs with hany
  · obtain ⟨e, he_mem, he_eq⟩ := List.any_eq_true.mp hany
    exact ⟨hsound, hnd, fun _ h => h, ⟨e, he_mem, eq_of_beq he_eq⟩, Nat.le_refl _, fun _ => rfl⟩
  · have hnot : q' ∉ acc.map Prod.fst := by
      intro hm
      obtain ⟨e, he_mem, he_eq⟩ := List.mem_map.mp hm
      exact hany (List.any_eq_true.mpr ⟨e, he_mem, beq_iff_eq.mpr he_eq⟩)
    refine ⟨?_, ?_, fun _ h => List.mem_append_left _ h, ?_, by simp, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he1 | he2
      · exact hsound e he1
      · rw [List.mem_singleton.mp he2]; exact hw
    · rw [List.map_append, List.map_singleton]
      exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun x hx y hy heq => by
        rw [List.mem_singleton.mp hy] at heq; subst heq; exact hnot hx⟩
    · exact ⟨(q', w'), List.mem_append_right _ List.mem_cons_self, rfl⟩
    · intro hlen; simp at hlen

private theorem foldl_fast_monotone {β L : Type} (xs : List β) (step : L → β → L)
    (len : L → Nat)
    (hlen : ∀ acc x, len acc ≤ len (step acc x)) :
    ∀ acc₀, len acc₀ ≤ len (xs.foldl step acc₀) := by
  induction xs with
  | nil => intro acc₀; exact Nat.le_refl _
  | cons x xs ih =>
      intro acc₀
      rw [List.foldl_cons]
      exact Nat.le_trans (hlen acc₀ x) (ih (step acc₀ x))

private theorem foldl_fast_eq_of_le {β L : Type} (xs : List β) (step : L → β → L)
    (len : L → Nat)
    (hlen : ∀ acc x, len acc ≤ len (step acc x))
    (heq : ∀ acc x, len (step acc x) ≤ len acc → step acc x = acc) :
    ∀ acc₀, len (xs.foldl step acc₀) ≤ len acc₀ → xs.foldl step acc₀ = acc₀ := by
  induction xs with
  | nil => intro acc₀ _; rfl
  | cons x xs ih =>
      intro acc₀ hle
      rw [List.foldl_cons] at hle ⊢
      have h1 : len (step acc₀ x) ≤ len (xs.foldl step (step acc₀ x)) :=
        foldl_fast_monotone xs step len hlen (step acc₀ x)
      have h2 : len (step acc₀ x) ≤ len acc₀ := Nat.le_trans h1 hle
      have hstep_eq := heq acc₀ x h2
      rw [hstep_eq] at hle ⊢
      exact ih acc₀ hle

private theorem fastReachStep_props {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂))
    (visited : List ((Fin n₁ × Fin n₂) × List α))
    (hsound : ∀ e ∈ visited, M₁.run e.2 = e.1.1 ∧ M₂.run e.2 = e.1.2)
    (hnd : (visited.map Prod.fst).Nodup) :
    (∀ e ∈ fastReachStep alpha M₁ M₂ visited, M₁.run e.2 = e.1.1 ∧ M₂.run e.2 = e.1.2) ∧
    ((fastReachStep alpha M₁ M₂ visited).map Prod.fst).Nodup ∧
    (∀ e ∈ visited, e ∈ fastReachStep alpha M₁ M₂ visited) ∧
    visited.length ≤ (fastReachStep alpha M₁ M₂ visited).length ∧
    ((fastReachStep alpha M₁ M₂ visited).length ≤ visited.length →
      ∀ e ∈ visited, ∀ a ∈ alpha,
        ∃ e' ∈ visited, e'.1 = (M₁.step e.1.1 a, M₂.step e.1.2 a)) := by
  have hinner_add : ∀ (as : List α) (e : (Fin n₁ × Fin n₂) × List α)
      (he_run : M₁.run e.2 = e.1.1 ∧ M₂.run e.2 = e.1.2)
      (acc : List ((Fin n₁ × Fin n₂) × List α))
      (hs : ∀ x ∈ acc, M₁.run x.2 = x.1.1 ∧ M₂.run x.2 = x.1.2)
      (hd : (acc.map Prod.fst).Nodup),
      let res := as.foldl (fun acc' a =>
        fastReachAdd acc' (M₁.step e.1.1 a, M₂.step e.1.2 a) (e.2 ++ [a])) acc
      (∀ x ∈ res, M₁.run x.2 = x.1.1 ∧ M₂.run x.2 = x.1.2) ∧
      (res.map Prod.fst).Nodup ∧
      (∀ x ∈ acc, x ∈ res) ∧
      (∀ a ∈ as, ∃ e' ∈ res, e'.1 = (M₁.step e.1.1 a, M₂.step e.1.2 a)) ∧
      acc.length ≤ res.length := by
    intro as e he_run
    induction as with
    | nil =>
        intro acc hs hd
        exact ⟨hs, hd, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h), Nat.le_refl _⟩
    | cons a as ih =>
        intro acc hs hd
        rw [List.foldl_cons]
        have hw : M₁.run (e.2 ++ [a]) = M₁.step e.1.1 a ∧
            M₂.run (e.2 ++ [a]) = M₂.step e.1.2 a := by
          have h1 : M₁.runFrom M₁.start e.2 = e.1.1 := he_run.1
          have h2 : M₂.runFrom M₂.start e.2 = e.1.2 := he_run.2
          simp only [AngDFA.run, AngDFA.runFrom_append, AngDFA.runFrom_cons, AngDFA.runFrom_nil,
            h1, h2]
          trivial
        have ha := fastReachAdd_props M₁ M₂ acc (M₁.step e.1.1 a, M₂.step e.1.2 a)
          (e.2 ++ [a]) hs hd hw
        have hrec := ih _ ha.1 ha.2.1
        refine ⟨hrec.1, hrec.2.1, fun x hx => hrec.2.2.1 _ (ha.2.2.1 x hx), ?_,
          Nat.le_trans ha.2.2.2.2.1 hrec.2.2.2.2⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · obtain ⟨e', he', heq'⟩ := ha.2.2.2.1
          exact ⟨e', hrec.2.2.1 e' he', heq'⟩
        · exact hrec.2.2.2.1 b hb'
  have houter : ∀ (es : List ((Fin n₁ × Fin n₂) × List α))
      (hes : ∀ e ∈ es, M₁.run e.2 = e.1.1 ∧ M₂.run e.2 = e.1.2)
      (acc : List ((Fin n₁ × Fin n₂) × List α))
      (hs : ∀ x ∈ acc, M₁.run x.2 = x.1.1 ∧ M₂.run x.2 = x.1.2)
      (hd : (acc.map Prod.fst).Nodup),
      let res := es.foldl (fun acc0 e => alpha.foldl (fun acc' a =>
        fastReachAdd acc' (M₁.step e.1.1 a, M₂.step e.1.2 a) (e.2 ++ [a])) acc0) acc
      (∀ x ∈ res, M₁.run x.2 = x.1.1 ∧ M₂.run x.2 = x.1.2) ∧
      (res.map Prod.fst).Nodup ∧
      (∀ x ∈ acc, x ∈ res) ∧
      (∀ e ∈ es, ∀ a ∈ alpha, ∃ e' ∈ res, e'.1 = (M₁.step e.1.1 a, M₂.step e.1.2 a)) ∧
      acc.length ≤ res.length := by
    intro es hes
    induction es with
    | nil =>
        intro acc hs hd
        exact ⟨hs, hd, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h), Nat.le_refl _⟩
    | cons e es ih =>
        intro acc hs hd
        rw [List.foldl_cons]
        have hi := hinner_add alpha e (hes e List.mem_cons_self) acc hs hd
        have hrec := ih (fun x hx => hes x (List.mem_cons_of_mem _ hx)) _ hi.1 hi.2.1
        refine ⟨hrec.1, hrec.2.1, fun x hx => hrec.2.2.1 _ (hi.2.2.1 x hx), ?_,
          Nat.le_trans hi.2.2.2.2 hrec.2.2.2.2⟩
        intro e0 he0 a ha
        rcases List.mem_cons.mp he0 with rfl | he0'
        · obtain ⟨e', he', heq'⟩ := hi.2.2.2.1 a ha
          exact ⟨e', hrec.2.2.1 e' he', heq'⟩
        · exact hrec.2.2.2.1 e0 he0' a ha
  have ho := houter visited hsound visited hsound hnd
  refine ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.2, ?_⟩
  intro hle e he a ha
  dsimp only [fastReachStep] at hle
  have hadd_le : ∀ (acc : List ((Fin n₁ × Fin n₂) × List α)) (x : (Fin n₁ × Fin n₂) × List α) b,
      acc.length ≤ (fastReachAdd acc (M₁.step x.1.1 b, M₂.step x.1.2 b) (x.2 ++ [b])).length := by
    intro acc x b; unfold fastReachAdd; split_ifs <;> simp
  have hadd_eq : ∀ (acc : List ((Fin n₁ × Fin n₂) × List α)) (x : (Fin n₁ × Fin n₂) × List α) b,
      (fastReachAdd acc (M₁.step x.1.1 b, M₂.step x.1.2 b) (x.2 ++ [b])).length ≤ acc.length →
      fastReachAdd acc (M₁.step x.1.1 b, M₂.step x.1.2 b) (x.2 ++ [b]) = acc := by
    intro acc x b hl; unfold fastReachAdd at hl ⊢; split_ifs at hl ⊢ <;> [rfl; simp at hl]
  have hstep_eq : fastReachStep alpha M₁ M₂ visited = visited :=
    foldl_fast_eq_of_le visited
      (fun acc0 (x : (Fin n₁ × Fin n₂) × List α) => alpha.foldl (fun acc' b =>
        fastReachAdd acc' (M₁.step x.1.1 b, M₂.step x.1.2 b) (x.2 ++ [b])) acc0)
      List.length
      (fun acc x => foldl_fast_monotone alpha _ List.length (fun a b => hadd_le a x b) acc)
      (fun acc x hl => foldl_fast_eq_of_le alpha _ List.length
        (fun a b => hadd_le a x b) (fun a b => hadd_eq a x b) acc hl) visited hle
  have hmem : ∃ e' ∈ fastReachStep alpha M₁ M₂ visited,
      e'.1 = (M₁.step e.1.1 a, M₂.step e.1.2 a) := ho.2.2.2.1 e he a ha
  rwa [hstep_eq] at hmem

private theorem fastReachLoop_props {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha) (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂)) :
    ∀ (fuel : Nat) (visited : List ((Fin n₁ × Fin n₂) × List α)),
      (∀ e ∈ visited, M₁.run e.2 = e.1.1 ∧ M₂.run e.2 = e.1.2) →
      (visited.map Prod.fst).Nodup →
      (∃ e ∈ visited, e.1 = (M₁.start, M₂.start)) →
      n₁ * n₂ < visited.length + fuel →
      let table := fastReachLoop alpha M₁ M₂ fuel visited
      (∀ e ∈ table, M₁.run e.2 = e.1.1 ∧ M₂.run e.2 = e.1.2) ∧
      ∀ w : List α, ∃ e ∈ table, e.1 = (M₁.run w, M₂.run w) := by
  intro fuel
  induction fuel with
  | zero =>
      intro visited _ hnd _ hlen
      exfalso
      have hcard : (visited.map Prod.fst).toFinset.card ≤ Fintype.card (Fin n₁ × Fin n₂) :=
        Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup hnd, List.length_map, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin] at hcard
      omega
  | succ fuel ih =>
      intro visited hsound hnd hstart hlen
      dsimp only [fastReachLoop]
      have hst := fastReachStep_props alpha M₁ M₂ visited hsound hnd
      split_ifs with hle
      · refine ⟨hsound, fun w => ?_⟩
        induction w using List.reverseRecOn with
        | nil => exact hstart
        | append_singleton w' a ihw =>
            obtain ⟨e, he_mem, he_eq⟩ := ihw
            obtain ⟨e', he'_mem, he'_eq⟩ := hst.2.2.2.2 hle e he_mem a (halpha a)
            refine ⟨e', he'_mem, ?_⟩
            rw [he'_eq, he_eq]
            simp only [AngDFA.run, AngDFA.runFrom_append, AngDFA.runFrom_cons, AngDFA.runFrom_nil]
      · have hgt : visited.length + 1 ≤ (fastReachStep alpha M₁ M₂ visited).length := by omega
        obtain ⟨e0, he0, he0_eq⟩ := hstart
        exact ih _ hst.1 hst.2.1 ⟨e0, hst.2.2.1 e0 he0, he0_eq⟩ (by omega)

private theorem fastDFAEquivCheck_none_iff {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha) (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂)) :
    fastDFAEquivCheck alpha M₁ M₂ = none ↔ M₁.lang = M₂.lang := by
  have hpos1 : 0 < n₁ := Fin.pos M₁.start
  have hpos2 : 0 < n₂ := Fin.pos M₂.start
  have hloop := fastReachLoop_props alpha halpha M₁ M₂ (n₁ * n₂) [((M₁.start, M₂.start), [])]
    (by intro e he; rw [List.mem_singleton.mp he]; exact ⟨rfl, rfl⟩)
    (List.nodup_singleton _) ⟨_, List.mem_cons_self, rfl⟩
    (by simp)
  unfold fastDFAEquivCheck
  simp only [Option.map_eq_none_iff, List.find?_eq_none, bne_iff_ne]
  constructor
  · intro hnone
    funext w
    obtain ⟨e, he_mem, he_eq⟩ := hloop.2 w
    have heq_acc : M₁.accept e.1.1 = M₂.accept e.1.2 := not_not.mp (hnone e he_mem)
    change M₁.accept (M₁.run w) = M₂.accept (M₂.run w)
    have h1 : M₁.run w = e.1.1 := (congrArg Prod.fst he_eq).symm
    have h2 : M₂.run w = e.1.2 := (congrArg Prod.snd he_eq).symm
    rw [h1, h2]
    exact heq_acc
  · intro hL e he_mem hne
    have hrun := hloop.1 e he_mem
    have heq_acc : M₁.accept e.1.1 = M₂.accept e.1.2 := by
      rw [← hrun.1, ← hrun.2]
      exact congrFun hL e.2
    exact hne heq_acc

private theorem fastDFAEquivCheck_some_spec {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha) (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂))
    {γ : List α} (h : fastDFAEquivCheck alpha M₁ M₂ = some γ) :
    M₁.eval γ ≠ M₂.eval γ := by
  unfold fastDFAEquivCheck at h
  obtain ⟨e, he_find, rfl⟩ := Option.map_eq_some_iff.mp h
  have he_mem := List.mem_of_find?_eq_some he_find
  have he_acc : (M₁.accept e.1.1 != M₂.accept e.1.2) = true :=
    List.find?_some (p := fun (x : (Fin n₁ × Fin n₂) × List α) =>
      M₁.accept x.1.1 != M₂.accept x.1.2) he_find
  have hloop := fastReachLoop_props alpha halpha M₁ M₂ (n₁ * n₂) [((M₁.start, M₂.start), [])]
    (by intro x hx; rw [List.mem_singleton.mp hx]; exact ⟨rfl, rfl⟩)
    (List.nodup_singleton _) ⟨_, List.mem_cons_self, rfl⟩ (by simp)
  have hrun := hloop.1 e he_mem
  change M₁.accept (M₁.run e.2) ≠ M₂.accept (M₂.run e.2)
  rw [hrun.1, hrun.2]
  exact bne_iff_ne.mp he_acc

/-! ### Explicit Counterexample Refuting Literal `EQ ≤ κ_L` (`[BerndtLLR17-E2]`) -/

/-- Minimal 3-state DFA over `Bool` witnessing `κ_L = 3`, `κ̂_L = 8`, and `eqCount = 6 > κ_L`
under `alStarStarLearn` with an exact equivalence oracle (`[BerndtLLR17-E2]`). -/
def dfaCE : AngDFA Bool (Fin 3) where
  start := ⟨0, by decide⟩
  step q a :=
    match q.val, a with
    | 0, false => ⟨2, by decide⟩
    | 0, true => ⟨0, by decide⟩
    | 1, false => ⟨0, by decide⟩
    | 1, true => ⟨0, by decide⟩
    | _, false => ⟨1, by decide⟩
    | _, true => ⟨1, by decide⟩
  accept q := q.val != 2

/-- Target language recognized by `dfaCE`. -/
def langCE : List Bool → Bool := dfaCE.lang

/-- Explicit 8-state reverse powerset DFA recognizing `reverseLang langCE`. -/
def dfaRevCE : AngDFA Bool (Fin 8) where
  start := ⟨packBits dfaCE.accept, packBits_lt dfaCE.accept⟩
  step S a :=
    let next : Fin 3 → Bool := fun q => S.val.testBit (dfaCE.step q a).val
    ⟨packBits next, packBits_lt next⟩
  accept S := S.val.testBit dfaCE.start.val

-- Bit-level simulation between `dfaRevCE` and `revPowersetDFA dfaCE`.
private theorem dfaRevCE_runFrom (S : Fin 8) (w : List Bool) (q : Fin 3) :
    (dfaRevCE.runFrom S w).val.testBit q.val =
      ((revPowersetDFA dfaCE).runFrom (fun r => S.val.testBit r.val) w) q := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih =>
      rw [AngDFA.runFrom_cons, AngDFA.runFrom_cons, ih]
      have hfn : (fun r : Fin 3 => (dfaRevCE.step S a).val.testBit r.val) =
          (revPowersetDFA dfaCE).step (fun r => S.val.testBit r.val) a := by
        funext r; dsimp only [dfaRevCE, revPowersetDFA]; rw [testBit_packBits]
      rw [hfn]

/-- Exact language equality `dfaRevCE.lang = reverseLang langCE`. -/
theorem dfaRevCE_lang : dfaRevCE.lang = reverseLang langCE := by
  funext w
  have hrev := congrFun (revPowersetDFA_lang dfaCE) w
  change dfaRevCE.lang w = reverseLang dfaCE.lang w
  rw [← hrev]
  change (dfaRevCE.runFrom dfaRevCE.start w).val.testBit dfaCE.start.val =
    ((revPowersetDFA dfaCE).runFrom (revPowersetDFA dfaCE).start w) dfaCE.start
  rw [dfaRevCE_runFrom]
  have h0 : (fun r : Fin 3 => dfaRevCE.start.val.testBit r.val) = (revPowersetDFA dfaCE).start := by
    funext r; dsimp only [dfaRevCE, revPowersetDFA]; rw [testBit_packBits]
  rw [h0]

-- Decidable witness checker for `PairwiseDistinguishable`.
private theorem pairwiseDist_of_all (L : List Bool → Bool) (ws seps : List (List Bool))
    (hchk : (List.finRange ws.length).all (fun i' =>
      (List.finRange ws.length).all (fun j' =>
        (i' == j') || seps.any (fun s => L (ws[i'] ++ s) != L (ws[j'] ++ s)))) = true) :
    PairwiseDistinguishable L (fun i : Fin ws.length => ws[i.val]) := by
  intro i j hij
  rw [List.all_eq_true] at hchk
  have hi := List.all_eq_true.mp (hchk i (List.mem_finRange i)) j (List.mem_finRange j)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, bne_iff_ne] at hi
  rcases hi with heq | ⟨s, _, hs⟩
  · exact absurd heq hij
  · exact ⟨s, hs⟩

/-- Exact Myhill-Nerode indices for `langCE`: `κ_L = 3` and `κ̂_L = 8`. -/
theorem langCE_nerode_indices :
    nerodeIndex langCE = 3 ∧ nerodeIndex (reverseLang langCE) = 8 := by
  have h1 : nerodeIndex langCE = 3 := by
    have hc := dfa_card_ge_nerodeIndex dfaCE (show dfaCE.lang = langCE from rfl)
    have _f : Finite (NerodeState langCE) := hc.1
    have hu := hc.2.2
    rw [Fintype.card_fin] at hu
    let ws : List (List Bool) := [[], [false], [false, false]]
    let seps : List (List Bool) := [[], [false]]
    have hl := pairwiseDistinguishable_le_nerodeIndex (fun i : Fin ws.length => ws[i.val])
      (pairwiseDist_of_all langCE ws seps (by decide))
    change 3 ≤ nerodeIndex langCE at hl; omega
  have h2 : nerodeIndex (reverseLang langCE) = 8 := by
    have hc := dfa_card_ge_nerodeIndex dfaRevCE dfaRevCE_lang
    have _f : Finite (NerodeState (reverseLang langCE)) := hc.1
    have hu := hc.2.2; rw [Fintype.card_fin] at hu
    let ws : List (List Bool) := [[], [false], [true], [false, false], [false, true],
      [false, true, false], [false, true, true], [false, true, false, false]]
    let seps : List (List Bool) := [[], [false], [false, false]]
    have hl := pairwiseDistinguishable_le_nerodeIndex (fun i : Fin ws.length => ws[i.val])
      (pairwiseDist_of_all (reverseLang langCE) ws seps (by decide))
    change 8 ≤ nerodeIndex (reverseLang langCE) at hl; omega
  exact ⟨h1, h2⟩

/-- Genuine exact `AFAMAT` oracle for `langCE` backed by `fastDFAEquivCheck`. -/
def matCE : AFAMAT Bool where
  mq := langCE
  eq A := (fastDFAEquivCheck [false, true] (afaRevDFA A) dfaRevCE).map List.reverse

/-- `matCE` is a sound exact MAT oracle for `langCE`. -/
theorem matCE_sound : SoundAFAMAT langCE matCE := by
  have hBool : ∀ b : Bool, b ∈ [false, true] := fun b => by cases b <;> decide
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro k A
    dsimp only [matCE]
    simp only [Option.map_eq_none_iff]
    rw [fastDFAEquivCheck_none_iff [false, true] hBool (afaRevDFA A) dfaRevCE,
        afaRevDFA_lang, dfaRevCE_lang]
    constructor
    · intro hrev
      funext w
      have := congrFun hrev w.reverse
      simpa [reverseLang, List.reverse_reverse] using this
    · intro hL
      funext w
      simp [reverseLang, hL]
  · intro k A γ hγ
    dsimp only [matCE] at hγ
    obtain ⟨u, hu, hrev⟩ := Option.map_eq_some_iff.mp hγ
    have hdiff := fastDFAEquivCheck_some_spec [false, true] hBool (afaRevDFA A) dfaRevCE hu
    change (afaRevDFA A).lang u ≠ dfaRevCE.lang u at hdiff
    rw [afaRevDFA_lang, dfaRevCE_lang] at hdiff
    dsimp only [reverseLang] at hdiff
    rwa [← hrev]

-- Decidable equality proxy for concrete `ALState` replay.
private def alEq {α : Type} [BEq α] (a b : ALState α) : Bool :=
  a.U == b.U && a.V == b.V && a.cache == b.cache && a.ceCount == b.ceCount && a.eqCount == b.eqCount

private theorem eq_of_alEq {α : Type} [DecidableEq α] {a b : ALState α} (h : alEq a b = true) :
    a = b := by
  rcases a with ⟨U1, V1, c1, ce1, eq1⟩; rcases b with ⟨U2, V2, c2, ce2, eq2⟩
  simp only [alEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl

-- Incremental cache slices for the `matCE` trace (`S0 -> S1 -> C1 -> S2 -> C2 -> S3 -> S4`).
private abbrev ceB := List Bool × Bool
private abbrev bf := false
private abbrev bt := true
private def ceC0 : List ceB := [([bt], bt), ([bf], bf), ([], bt)]
private def ceC1' : List ceB := [([bt, bf], bf), ([bf, bf], bt)] ++ ceC0
private def ceD1 : List ceB := [([bf, bt], bt), ([bf, bt, bf], bt), ([bf, bf, bf], bt)] ++ ceC1'
private def ceC2a : List ceB := [([bf, bf, bf, bf], bf)] ++ ceD1
private def ceC2b : List ceB := [([bf, bf, bf, bf, bf], bt)] ++ ceC2a
private def ceC2c : List ceB := [([bt, bf, bf, bf, bf], bf), ([bt, bf, bf, bf], bt), ([bt, bf, bf], bt)] ++ ceC2b
private def ceC2 : List ceB :=
  [([bf, bt, bf, bf, bf, bf], bt), ([bf, bt, bf, bf, bf], bt),
   ([bf, bt, bf, bf], bf), ([bf, bf, bf, bf, bf, bf], bt)] ++ ceC2c
private def ceD2 : List ceB :=
  [([bf, bf, bt], bt), ([bf, bf, bt, bf], bf), ([bf, bf, bt, bf, bf, bf, bf], bf),
   ([bf, bf, bt, bf, bf, bf], bt), ([bf, bf, bt, bf, bf], bt), ([bf, bf, bf, bf, bf, bf, bf], bf)] ++ ceC2
private def ceC3a : List ceB := [([bf, bf, bf, bt, bf], bf)] ++ ceD2
private def ceC3b : List ceB := [([bt, bf, bt, bf], bt), ([bt, bt, bf], bf)] ++ ceC3a
private def ceC3c : List ceB := [([bf, bt, bf, bt, bf], bf), ([bf, bt, bt, bf], bf)] ++ ceC3b
private def ceC3 : List ceB :=
  [([bf, bf, bt, bf, bt, bf], bt), ([bf, bf, bt, bt, bf], bf), ([bf, bf, bf, bf, bt, bf], bt)] ++ ceC3c
private def ceC4a : List ceB := [([bf, bf, bf, bf, bf, bt, bf], bf)] ++ ceC3
private def ceC4b : List ceB := [([bf, bf, bf, bf, bf, bf, bt, bf], bf)] ++ ceC4a
private def ceC4c : List ceB :=
  [([bt, bf, bf, bf, bf, bt, bf], bt), ([bt, bf, bf, bf, bt, bf], bf), ([bt, bf, bf, bt, bf], bf)] ++ ceC4b
private def ceC4d : List ceB :=
  [([bf, bt, bf, bf, bf, bf, bt, bf], bf), ([bf, bt, bf, bf, bf, bt, bf], bf),
   ([bf, bt, bf, bf, bt, bf], bt)] ++ ceC4c
private def ceC4 : List ceB :=
  [([bf, bf, bt, bf, bf, bf, bf, bt, bf], bt), ([bf, bf, bt, bf, bf, bf, bt, bf], bf),
   ([bf, bf, bt, bf, bf, bt, bf], bf), ([bf, bf, bf, bf, bf, bf, bf, bt, bf], bt)] ++ ceC4d
private def ceV1 : List (List Bool) := [[bf], []]
private def ceV2 : List (List Bool) := [[bf, bf], [bf, bf, bf], [bf, bf, bf, bf]] ++ ceV1
private def ceV3 : List (List Bool) := [[bt, bf], [bf, bt, bf]] ++ ceV2
private def ceV4 : List (List Bool) := [[bf, bf, bt, bf], [bf, bf, bf, bt, bf], [bf, bf, bf, bf, bt, bf]] ++ ceV3
private def ceU2 : List (List Bool) := [[], [bf]]
private def ceU3 : List (List Bool) := [[], [bf], [bf, bf]]
private def ceS0 : ALState Bool := ⟨[[]], [[]], ceC0, 0, 0⟩
private def ceS1 : ALState Bool := ⟨[[]], ceV1, ceC1', 1, 1⟩
private def ceSt1 : ALState Bool := ⟨ceU2, ceV1, ceD1, 1, 1⟩
private def ceS2 : ALState Bool := ⟨ceU2, ceV2, ceC2, 2, 2⟩
private def ceSt2 : ALState Bool := ⟨ceU3, ceV2, ceD2, 2, 2⟩
private def ceS3 : ALState Bool := ⟨ceU3, ceV3, ceC3, 3, 3⟩
private def ceS4 : ALState Bool := ⟨ceU3, ceV4, ceC4, 4, 4⟩

-- Row-chunked `fillTableCacheAFA` lemmas keeping `decide` within default recursion limits.
private theorem eval_fill2 {α : Type} [DecidableEq α] (alpha : List α) (mat : AFAMAT α)
    (u0 u1 : List α) (V : List (List α)) (c0 c1 c2 d0 c3 : List (List α × Bool))
    (h1 : V.foldl (fun c' v => queryWordAFA mat c' (u0 ++ v)) c0 = c1)
    (h2 : V.foldl (fun c' v => queryWordAFA mat c' (u1 ++ v)) c1 = c2)
    (h3 : alpha.foldl (fun c' a => V.foldl (fun c'' v =>
      queryWordAFA mat c'' (u0 ++ [a] ++ v)) c') c2 = d0)
    (h4 : alpha.foldl (fun c' a => V.foldl (fun c'' v =>
      queryWordAFA mat c'' (u1 ++ [a] ++ v)) c') d0 = c3) :
    fillTableCacheAFA alpha mat [u0, u1] V c0 = c3 := by
  simp only [fillTableCacheAFA, List.foldl_cons, List.foldl_nil]; rw [h1, h2, h3, h4]

private theorem eval_fill3 {α : Type} [DecidableEq α] (alpha : List α) (mat : AFAMAT α)
    (u0 u1 u2 : List α) (V : List (List α)) (c0 c1 c2 c3 d0 d1 c4 : List (List α × Bool))
    (h1 : V.foldl (fun c' v => queryWordAFA mat c' (u0 ++ v)) c0 = c1)
    (h2 : V.foldl (fun c' v => queryWordAFA mat c' (u1 ++ v)) c1 = c2)
    (h3 : V.foldl (fun c' v => queryWordAFA mat c' (u2 ++ v)) c2 = c3)
    (h4 : alpha.foldl (fun c' a => V.foldl (fun c'' v =>
      queryWordAFA mat c'' (u0 ++ [a] ++ v)) c') c3 = d0)
    (h5 : alpha.foldl (fun c' a => V.foldl (fun c'' v =>
      queryWordAFA mat c'' (u1 ++ [a] ++ v)) c') d0 = d1)
    (h6 : alpha.foldl (fun c' a => V.foldl (fun c'' v =>
      queryWordAFA mat c'' (u2 ++ [a] ++ v)) c') d1 = c4) :
    fillTableCacheAFA alpha mat [u0, u1, u2] V c0 = c4 := by
  simp only [fillTableCacheAFA, List.foldl_cons, List.foldl_nil]; rw [h1, h2, h3, h4, h5, h6]

private theorem alCloseLoop_step_some {α : Type} [DecidableEq α] (fuel : Nat) (alpha : List α)
    (mat : AFAMAT α) (st : ALState α) (ua : List α) (c' : List (List α × Bool)) (res : ALState α)
    (hfind : findUnclosedP alpha st.toTable = some ua)
    (hc : fillTableCacheAFA alpha mat (st.U ++ [ua]) st.V st.cache = c')
    (hnext : alCloseLoop fuel alpha mat ⟨st.U ++ [ua], st.V, c', st.ceCount, st.eqCount⟩ = res) :
    alCloseLoop (fuel + 1) alpha mat st = res := by
  dsimp only [alCloseLoop]; rw [hfind]; dsimp only; rw [hc, hnext]

private theorem alCloseLoop_step_none {α : Type} [DecidableEq α] (fuel : Nat) (alpha : List α)
    (mat : AFAMAT α) (st : ALState α) (hfind : findUnclosedP alpha st.toTable = none) :
    alCloseLoop (fuel + 1) alpha mat st = st := by
  dsimp only [alCloseLoop]; rw [hfind]

private theorem alStarStarLoop_step_some {α : Type} [DecidableEq α] (eFuel cFuel : Nat)
    (alpha : List α) (mat : AFAMAT α) (st st1 : ALState α) (w : List α) (V' : List (List α))
    (c' : List (List α × Bool)) (eqN : Nat) (hcl : alCloseLoop cFuel alpha mat st = st1)
    (heq : mat.eq (tableToAFA st1.toTable (findMinimalBasis alpha st1.toTable)) = some w)
    (hV : addSuffixesList st1.V w = V') (hc : fillTableCacheAFA alpha mat st1.U V' st1.cache = c')
    (hnext : ∃ res : ALStarResult α,
      alStarStarLoop eFuel cFuel alpha mat
        ⟨st1.U, V', c', st1.ceCount + 1, st1.eqCount + 1⟩ = some res ∧
      mat.eq res.hyp = none ∧ res.finalState.eqCount = eqN) :
    ∃ res : ALStarResult α,
      alStarStarLoop (eFuel + 1) cFuel alpha mat st = some res ∧
      mat.eq res.hyp = none ∧ res.finalState.eqCount = eqN := by
  obtain ⟨res, hloop, hmat, heqc⟩ := hnext
  refine ⟨res, ?_, hmat, heqc⟩
  dsimp only [alStarStarLoop]; rw [hcl, heq]; dsimp only; rw [hV, hc, hloop]

private theorem alStarStarLoop_step_none {α : Type} [DecidableEq α] (eFuel cFuel : Nat)
    (alpha : List α) (mat : AFAMAT α) (st st1 : ALState α)
    (hcl : alCloseLoop cFuel alpha mat st = st1)
    (heq1 : mat.eq (tableToAFA st1.toTable (findMinimalBasis alpha st1.toTable)) = none)
    (heq2 : mat.eq (tableToAFA st1.toTable (distinctRowList st1.toTable)) = none) :
    ∃ res : ALStarResult α,
      alStarStarLoop (eFuel + 1) cFuel alpha mat st = some res ∧
      mat.eq res.hyp = none ∧
      res.finalState.eqCount = st1.eqCount + 2 := by
  dsimp only [alStarStarLoop]; rw [hcl, heq1, heq2]; exact ⟨_, rfl, heq1, rfl⟩

/-- Explicit counterexample refuting the literal `EQ ≤ κ_L` claim (`[BerndtLLR17-E2]`): on the
minimal 3-state DFA language `langCE` (`κ_L = 3`, `κ̂_L = 8`), `alStarStarLearn` with `matCE`
terminates correctly in `6` equivalence queries (`3 < 6 ≤ 2 * 8`). -/
theorem theorem2_eq_gt_kappa_counterexample :
    SoundAFAMAT langCE matCE ∧
    nerodeIndex langCE = 3 ∧
    nerodeIndex (reverseLang langCE) = 8 ∧
    ∃ res : ALStarResult Bool,
      alStarStarLearn (nerodeIndex (reverseLang langCE)) (nerodeIndex langCE)
        [false, true] matCE = some res ∧
      res.hyp.lang = langCE ∧
      res.finalState.eqCount = 6 ∧
      nerodeIndex langCE < res.finalState.eqCount ∧
      res.finalState.eqCount ≤ 2 * nerodeIndex (reverseLang langCE) := by
  obtain ⟨hK, hKhat⟩ := langCE_nerode_indices
  have hinit : initALState [false, true] matCE = ceS0 := eq_of_alEq (by decide)
  have hcl0 : alCloseLoop 3 [false, true] matCE ceS0 = ceS0 :=
    alCloseLoop_step_none 2 [false, true] matCE ceS0 (by decide)
  have heq0 : matCE.eq (tableToAFA ceS0.toTable (findMinimalBasis [false, true] ceS0.toTable)) =
      some [false] := by decide
  have hf1 : fillTableCacheAFA [false, true] matCE ceS0.U ceV1 ceS0.cache = ceC1' := by decide
  have hcl1 : alCloseLoop 3 [false, true] matCE ceS1 = ceSt1 := by
    refine alCloseLoop_step_some 2 [false, true] matCE ceS1 [false] ceD1 ceSt1 (by decide) ?_ ?_
    · exact eval_fill2 [false, true] matCE [] [false] ceV1 ceC1' ceC1' ceC1' ceC1' ceD1
        (by decide) (by decide) (by decide) (by decide)
    · exact alCloseLoop_step_none 1 [false, true] matCE ceSt1 (by decide)
  have heq1 : matCE.eq (tableToAFA ceSt1.toTable (findMinimalBasis [false, true] ceSt1.toTable)) =
      some [false, false, false, false] := by decide
  have hf2 : fillTableCacheAFA [false, true] matCE ceSt1.U ceV2 ceSt1.cache = ceC2 :=
    eval_fill2 [false, true] matCE [] [false] ceV2 ceD1 ceC2a ceC2b ceC2c ceC2
      (by decide) (by decide) (by decide) (by decide)
  have hcl2 : alCloseLoop 3 [false, true] matCE ceS2 = ceSt2 := by
    refine alCloseLoop_step_some 2 [false, true] matCE ceS2 [false, false] ceD2 ceSt2 (by decide) ?_ ?_
    · exact eval_fill3 [false, true] matCE [] [false] [false, false] ceV2 ceC2 ceC2 ceC2 ceC2 ceC2
        ceC2 ceD2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact alCloseLoop_step_none 1 [false, true] matCE ceSt2 (by decide)
  have heq2 : matCE.eq (tableToAFA ceSt2.toTable (findMinimalBasis [false, true] ceSt2.toTable)) =
      some [false, true, false] := by decide
  have hf3 : fillTableCacheAFA [false, true] matCE ceSt2.U ceV3 ceSt2.cache = ceC3 :=
    eval_fill3 [false, true] matCE [] [false] [false, false] ceV3 ceD2 ceD2 ceD2 ceC3a ceC3b ceC3c
      ceC3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcl3 := alCloseLoop_step_none 2 [false, true] matCE ceS3 (by decide)
  have heq3 : matCE.eq (tableToAFA ceS3.toTable (findMinimalBasis [false, true] ceS3.toTable)) =
      some [false, false, false, false, true, false] := by decide
  have hf4 : fillTableCacheAFA [false, true] matCE ceS3.U ceV4 ceS3.cache = ceC4 :=
    eval_fill3 [false, true] matCE [] [false] [false, false] ceV4 ceC3 ceC3 ceC4a ceC4b ceC4c ceC4d
      ceC4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcl4 := alCloseLoop_step_none 2 [false, true] matCE ceS4 (by decide)
  have heq4a : matCE.eq (tableToAFA ceS4.toTable (findMinimalBasis [false, true] ceS4.toTable)) = none := by decide
  have heq4b : matCE.eq (tableToAFA ceS4.toTable (distinctRowList ceS4.toTable)) = none := by decide
  have hstep4 := alStarStarLoop_step_none 3 3 [false, true] matCE ceS4 ceS4 hcl4 heq4a heq4b
  have hstep3 := alStarStarLoop_step_some 4 3 [false, true] matCE ceS3 ceS3
    [false, false, false, false, true, false] ceV4 ceC4 _ hcl3 heq3 (by decide) hf4 hstep4
  have hstep2 := alStarStarLoop_step_some 5 3 [false, true] matCE ceS2 ceSt2
    [false, true, false] ceV3 ceC3 _ hcl2 heq2 (by decide) hf3 hstep3
  have hstep1 := alStarStarLoop_step_some 6 3 [false, true] matCE ceS1 ceSt1
    [false, false, false, false] ceV2 ceC2 _ hcl1 heq1 (by decide) hf2 hstep2
  obtain ⟨res, hloop, hmat, heqc⟩ := alStarStarLoop_step_some 7 3 [false, true] matCE ceS0 ceS0
    [false] ceV1 ceC1' _ hcl0 heq0 (by decide) hf1 hstep1
  have hres_run : alStarStarLearn (nerodeIndex (reverseLang langCE)) (nerodeIndex langCE) [false, true] matCE =
      some res := by
    rw [hK, hKhat]; unfold alStarStarLearn; rw [hinit]; exact hloop
  have heqc6 : res.finalState.eqCount = 6 := heqc
  exact ⟨matCE_sound, hK, hKhat, res, hres_run, (matCE_sound.2.1 res.hyp).mp hmat,
    heqc6, by omega, by omega⟩

end PNP.BerndtLLR17ALStarStarLearningTheorem
