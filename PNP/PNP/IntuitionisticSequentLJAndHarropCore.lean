/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IntuitionisticFregeAndExtCore
import Mathlib.Order.Heyting.Basic

/-!
# Gentzen's `LJ`, Membership-Justified Hilbert Lines, Harrop Formulas, and the Kleene Slash

This module provides the sequent-calculus and slash infrastructure for the feasible disjunction
property of intuitionistic propositional logic (Buss and Mints, *Ann. Pure Appl. Logic*
99(1–3):93–104, 1999, `doi:10.1016/S0168-0072(99)00002-0`).

## Contents

1. **Membership-justified Hilbert lines (`HilbertSig`).** A Hilbert calculus is given by an
   implication constructor and a decidable axiom-instance recognizer. A list of lines is valid
   when every line is a hypothesis, an axiom instance, or follows by modus ponens from two
   earlier lines. Validity is monotone in the prefix, so concatenation and truncation of valid
   line lists are valid (`HilbertSig.valid_append`, `HilbertSig.valid_take`).
2. **The `IPC-Frege` instance (`ipcSig`).** The axiom recognizer `matchAx` is sound and complete
   for the nine schemas of `IPCAxiom`; valid line lists and `IPCFrege` derivations translate into
   each other with the same number of lines (`linesToIPCFrege`, `ipcFrege_run_valid`).
3. **Deduction gadgets.** Formula-level lifting of axioms and modus ponens under an
   implication prefix `wrapImp Δ`, with linear line counts in `Δ.length`.
4. **Gentzen's `LJ`.** Tree-like `LJ` (`LJ Γ C`, with an optional cut rule) and DAG-like `LJ`
   (`LJDAG Γ C`, a list of sequent lines with explicit rule references and general weakening),
   Kripke soundness for both, Heyting-algebra soundness for tree-like `LJ`, height-preserving
   weakening, and a linear compilation of tree-like into DAG-like derivations.
5. **Polynomial equivalence with `IPC-Frege` (`lj_cut_p_equiv_ipcFrege`).** `IPC-Frege`
   derivations compile into DAG-like `LJ` with cut using at most `10` sequent lines per Frege
   line, and DAG-like `LJ` (with or without cut) compiles back into `IPC-Frege` within
   `size * 50 * (symbolSize + 1)² + 2|Γ|` lines.
6. **Harrop formulas and the slash (`IsHarrop`, `Slash`).** A slash parameterized by a
   provability predicate `P` on a subformula-closed region. Its soundness for membership-justified
   lines is proved once (`slash_sound_lines`) under four closure conditions on `P`; instantiating
   `P` by full `IPC-Frege` provability gives the Kleene–Aczel slash and the theorem
   `kleene_slash_sound_ipcFrege`: for a context `Γ` of Harrop formulas, `Γ ⊢ A` implies `Γ | A`.
   The feasible instantiation (where `P` is membership in a polynomial saturation of a given
   proof) is developed in `PNP.BussMintsLocalSearchDPAlgorithm`.

## Prior-Art Attribution

Kleene's slash is due to Kleene (*J. Symbolic Logic* 27(1):11–18, 1962); the variant with an
explicit provability conjunct for implications is due to Aczel (*Proc. Logic Colloquium* 1968).
Harrop's theorem on disjunctions under Harrop hypotheses is due to Harrop (*J. Symbolic Logic*
25(1):27–32, 1960). `FormalizedFormalLogic/Foundation` contains a first-order `LJ` with
derivation trees but no proof-size bounds; here the systems are propositional and every
simulation carries an explicit line bound.
-/

namespace PNP.IntuitionisticSequentLJ

open PNP.IntuitionisticFrege

/-! ## Section 1: Membership-Justified Hilbert Lines -/

/-- A Hilbert calculus signature: an implication constructor and an axiom-instance recognizer. -/
structure HilbertSig (α : Type) where
  -- Implication constructor used by modus ponens.
  imp : α → α → α
  -- Decidable recognizer of axiom instances.
  isAx : α → Bool

namespace HilbertSig

variable {α : Type} [DecidableEq α] (H : HilbertSig α)

/-- A line `φ` is justified relative to hypotheses `Γ` and earlier lines `prev` if it is a
hypothesis, an axiom instance, or the conclusion of modus ponens from two earlier lines. -/
def lineOK (Γ prev : List α) (φ : α) : Bool :=
  decide (φ ∈ Γ) || H.isAx φ || prev.any (fun ψ => decide (H.imp ψ φ ∈ prev))

/-- Sequential justification of the lines `L` after the already-justified prefix `prev`. -/
def linesOK (Γ : List α) : List α → List α → Bool
  | _, [] => true
  | prev, φ :: L => H.lineOK Γ prev φ && linesOK Γ (prev ++ [φ]) L

/-- A list of lines is a valid derivation from `Γ` when every line is justified. -/
def Valid (Γ L : List α) : Prop :=
  H.linesOK Γ [] L = true

/-- Characterization of `lineOK` as a disjunction of the three justification forms. -/
theorem lineOK_iff (Γ prev : List α) (φ : α) :
    H.lineOK Γ prev φ = true ↔
      φ ∈ Γ ∨ H.isAx φ = true ∨ ∃ ψ ∈ prev, H.imp ψ φ ∈ prev := by
  simp only [lineOK, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, or_assoc]

/-- A hypothesis line is justified. -/
theorem lineOK_hyp {Γ : List α} (prev : List α) {φ : α} (h : φ ∈ Γ) : H.lineOK Γ prev φ = true :=
  (H.lineOK_iff Γ prev φ).2 (Or.inl h)

/-- An axiom-instance line is justified. -/
theorem lineOK_ax (Γ prev : List α) {φ : α} (h : H.isAx φ = true) : H.lineOK Γ prev φ = true :=
  (H.lineOK_iff Γ prev φ).2 (Or.inr (Or.inl h))

/-- A modus ponens line is justified. -/
theorem lineOK_mp (Γ : List α) {prev : List α} {ψ φ : α} (h₁ : ψ ∈ prev) (h₂ : H.imp ψ φ ∈ prev) :
    H.lineOK Γ prev φ = true :=
  (H.lineOK_iff Γ prev φ).2 (Or.inr (Or.inr ⟨ψ, h₁, h₂⟩))

/-- Justification is monotone in the set of earlier lines. -/
theorem lineOK_mono {Γ prev prev' : List α} {φ : α} (h : H.lineOK Γ prev φ = true)
    (hsub : ∀ x ∈ prev, x ∈ prev') : H.lineOK Γ prev' φ = true := by
  rcases (H.lineOK_iff Γ prev φ).1 h with h | h | ⟨ψ, h₁, h₂⟩
  · exact H.lineOK_hyp prev' h
  · exact H.lineOK_ax Γ prev' h
  · exact H.lineOK_mp Γ (hsub ψ h₁) (hsub _ h₂)

/-- Sequential justification is monotone in the prefix. -/
theorem linesOK_mono {Γ : List α} :
    ∀ (L prev prev' : List α), H.linesOK Γ prev L = true → (∀ x ∈ prev, x ∈ prev') →
      H.linesOK Γ prev' L = true
  | [], _, _, _, _ => rfl
  | φ :: L, prev, prev', h, hsub => by
      rw [linesOK, Bool.and_eq_true] at h ⊢
      refine ⟨H.lineOK_mono h.1 hsub, linesOK_mono L _ _ h.2 ?_⟩
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (hsub x hx)
      · exact List.mem_append_right _ hx

/-- Append law for `linesOK`. -/
theorem linesOK_append (Γ : List α) :
    ∀ (L₁ L₂ prev : List α),
      H.linesOK Γ prev (L₁ ++ L₂) = (H.linesOK Γ prev L₁ && H.linesOK Γ (prev ++ L₁) L₂)
  | [], L₂, prev => by simp [linesOK]
  | φ :: L₁, L₂, prev => by
      simp [linesOK, linesOK_append Γ L₁ L₂ (prev ++ [φ]), Bool.and_assoc]

/-- The empty derivation is valid. -/
theorem valid_nil (Γ : List α) : H.Valid Γ [] := rfl

/-- Appending a justified line to a valid derivation keeps it valid. -/
theorem valid_snoc {Γ L : List α} {φ : α} (hL : H.Valid Γ L) (hφ : H.lineOK Γ L φ = true) :
    H.Valid Γ (L ++ [φ]) := by
  unfold Valid at *
  rw [H.linesOK_append, hL, Bool.true_and, List.nil_append, linesOK, hφ, Bool.true_and]
  rfl

/-- Concatenation of valid derivations is valid. -/
theorem valid_append {Γ L₁ L₂ : List α} (h₁ : H.Valid Γ L₁) (h₂ : H.Valid Γ L₂) :
    H.Valid Γ (L₁ ++ L₂) := by
  unfold Valid at *
  rw [H.linesOK_append, h₁, Bool.true_and, List.nil_append]
  exact H.linesOK_mono L₂ [] L₁ h₂ (fun _ h => absurd h List.not_mem_nil)

/-- Every prefix of a valid derivation is valid. -/
theorem valid_take {Γ L : List α} (h : H.Valid Γ L) (n : Nat) : H.Valid Γ (L.take n) := by
  unfold Valid at *
  have h' := h
  rw [← List.take_append_drop n L, H.linesOK_append, Bool.and_eq_true] at h'
  exact h'.1

/-- Induction principle over a valid derivation: a predicate closed under justified extension
holds on every line. -/
theorem linesOK_induct {Γ : List α} (Q : α → Prop)
    (step : ∀ (prev : List α) (φ : α), (∀ x ∈ prev, Q x) → H.lineOK Γ prev φ = true → Q φ) :
    ∀ (L prev : List α), H.linesOK Γ prev L = true → (∀ x ∈ prev, Q x) → ∀ x ∈ prev ++ L, Q x
  | [], prev, _, hprev => by simpa using hprev
  | φ :: L, prev, h, hprev => by
      rw [linesOK, Bool.and_eq_true] at h
      have hφ : Q φ := step prev φ hprev h.1
      have hall := linesOK_induct Q step L (prev ++ [φ]) h.2 (by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hprev x hx
        · rw [List.mem_singleton.1 hx]; exact hφ)
      intro x hx
      exact hall x (by simpa using hx)

/-- Every line of a valid derivation satisfies any predicate closed under justified extension. -/
theorem valid_induct {Γ L : List α} (Q : α → Prop)
    (step : ∀ (prev : List α) (φ : α), (∀ x ∈ prev, Q x) → H.lineOK Γ prev φ = true → Q φ)
    (h : H.Valid Γ L) : ∀ x ∈ L, Q x := by
  intro x hx
  exact H.linesOK_induct Q step L [] h (fun _ h => absurd h List.not_mem_nil) x (by simpa using hx)

/-- `φ` is derivable from `Γ` by some valid list of lines. -/
def Provable (Γ : List α) (φ : α) : Prop :=
  ∃ L, H.Valid Γ L ∧ φ ∈ L

/-- `Grows Γ L L' k`: `L'` extends `L` by at most `k` lines and preserves validity. -/
def Grows (Γ L L' : List α) (k : Nat) : Prop :=
  (H.Valid Γ L → H.Valid Γ L') ∧ L <+: L' ∧ L'.length ≤ L.length + k

/-- Reflexivity of `Grows`. -/
theorem grows_refl (Γ L : List α) : H.Grows Γ L L 0 :=
  ⟨id, List.prefix_refl L, Nat.le_add_right _ _⟩

/-- Transitivity of `Grows`, adding the line budgets. -/
theorem grows_trans {Γ L₁ L₂ L₃ : List α} {k₁ k₂ : Nat} (h₁ : H.Grows Γ L₁ L₂ k₁)
    (h₂ : H.Grows Γ L₂ L₃ k₂) : H.Grows Γ L₁ L₃ (k₁ + k₂) :=
  ⟨fun h => h₂.1 (h₁.1 h), h₁.2.1.trans h₂.2.1, by have := h₁.2.2; have := h₂.2.2; omega⟩

/-- Weakening of the line budget of `Grows`. -/
theorem grows_mono {Γ L L' : List α} {k k' : Nat} (h : H.Grows Γ L L' k) (hk : k ≤ k') :
    H.Grows Γ L L' k' :=
  ⟨h.1, h.2.1, Nat.le_trans h.2.2 (Nat.add_le_add_left hk _)⟩

/-- Membership is preserved along `Grows`. -/
theorem mem_of_grows {Γ L L' : List α} {k : Nat} (h : H.Grows Γ L L' k) {x : α} (hx : x ∈ L) :
    x ∈ L' :=
  h.2.1.subset hx

/-- Appending one justified line is a one-line growth step. -/
theorem grows_snoc {Γ L : List α} {φ : α} (hφ : H.lineOK Γ L φ = true) :
    H.Grows Γ L (L ++ [φ]) 1 :=
  ⟨fun h => H.valid_snoc h hφ, List.prefix_append L [φ], by simp⟩

end HilbertSig

/-! ## Section 2: The `IPC-Frege` Instance -/

/-- Candidate axioms whose formula could equal `φ`, read off from the shape of `φ`. -/
def candAx : IPCForm → List IPCAxiom
  | .imp α β =>
      (match β with
        | .imp b _ => [IPCAxiom.k α b, IPCAxiom.conjI α b]
        | _ => []) ++
      (match α with
        | .imp a (.imp b c) => [IPCAxiom.s a b c]
        | _ => []) ++
      (match α with
        | .conj a b => [IPCAxiom.conjEL a b, IPCAxiom.conjER a b]
        | _ => []) ++
      (match β with
        | .disj a b => [IPCAxiom.disjIL α b, IPCAxiom.disjIR a α]
        | _ => []) ++
      (match α, β with
        | .imp a c, .imp (.imp b _) _ => [IPCAxiom.disjE a b c]
        | _, _ => []) ++
      (match α with
        | .bot => [IPCAxiom.efq β]
        | _ => [])
  | _ => []

/-- Every axiom is among the candidates read off from its own formula. -/
theorem mem_candAx (a : IPCAxiom) : a ∈ candAx a.formula := by
  cases a <;> simp [candAx, IPCAxiom.formula]

/-- Decidable recognizer of `IPCAxiom` instances. -/
def matchAx (φ : IPCForm) : Option IPCAxiom :=
  (candAx φ).find? (fun a => decide (a.formula = φ))

/-- Soundness of `matchAx`. -/
theorem matchAx_sound {φ : IPCForm} {a : IPCAxiom} (h : matchAx φ = some a) : a.formula = φ := by
  have h' := List.find?_some h
  exact of_decide_eq_true h'

/-- Completeness of `matchAx`. -/
theorem matchAx_complete (a : IPCAxiom) : (matchAx a.formula).isSome = true :=
  List.find?_isSome.2 ⟨a, mem_candAx a, decide_eq_true rfl⟩

/-- The `IPC-Frege` Hilbert signature. -/
def ipcSig : HilbertSig IPCForm :=
  ⟨IPCForm.imp, fun φ => (matchAx φ).isSome⟩

/-- Axiom instances of `ipcSig` are exactly the formulas of `IPCAxiom`s. -/
theorem ipcSig_isAx_iff (φ : IPCForm) : ipcSig.isAx φ = true ↔ ∃ a : IPCAxiom, a.formula = φ := by
  constructor
  · intro h
    change (matchAx φ).isSome = true at h
    cases hm : matchAx φ with
    | none => rw [hm] at h; cases h
    | some a => exact ⟨a, matchAx_sound hm⟩
  · rintro ⟨a, rfl⟩
    exact matchAx_complete a

/-- An `IPCAxiom` formula is an axiom instance of `ipcSig`. -/
theorem ipcSig_isAx (a : IPCAxiom) : ipcSig.isAx a.formula = true :=
  matchAx_complete a

/-- The `IPCFrege` step that justifies line `φ` after `prev`. -/
def stepFor (Γ prev : List IPCForm) (φ : IPCForm) : IPCFregeStep :=
  if φ ∈ Γ then .hyp φ else
    match matchAx φ with
    | some a => .ax a
    | none =>
        match prev.find? (fun ψ => decide (ψ.imp φ ∈ prev)) with
        | some ψ => .mp (prev.idxOf (ψ.imp φ)) (prev.idxOf ψ)
        | none => .hyp φ

/-- `stepFor` produces a valid step deriving `φ` whenever `φ` is justified. -/
theorem stepFor_spec {Γ prev : List IPCForm} {φ : IPCForm} (h : ipcSig.lineOK Γ prev φ = true) :
    (stepFor Γ prev φ).isValid Γ prev = true ∧ (stepFor Γ prev φ).formula prev = φ := by
  unfold stepFor
  by_cases hΓ : φ ∈ Γ
  · simp only [hΓ, ↓reduceIte]
    exact ⟨decide_eq_true hΓ, rfl⟩
  · simp only [hΓ, ↓reduceIte]
    cases hm : matchAx φ with
    | some a => exact ⟨rfl, matchAx_sound hm⟩
    | none =>
        have hmp : ∃ ψ ∈ prev, ψ.imp φ ∈ prev := by
          rcases (ipcSig.lineOK_iff Γ prev φ).1 h with h | h | h
          · exact absurd h hΓ
          · change (matchAx φ).isSome = true at h
            rw [hm] at h; cases h
          · exact h
        have hfs : (prev.find? (fun ψ => decide (ψ.imp φ ∈ prev))).isSome = true := by
          rcases hmp with ⟨ψ, h₁, h₂⟩
          exact List.find?_isSome.2 ⟨ψ, h₁, decide_eq_true h₂⟩
        cases hf : prev.find? (fun ψ => decide (ψ.imp φ ∈ prev)) with
        | none => rw [hf] at hfs; cases hfs
        | some ψ =>
            have hψ : ψ ∈ prev := List.mem_of_find?_eq_some hf
            have himp : ψ.imp φ ∈ prev := by
              have h' := List.find?_some hf
              exact of_decide_eq_true h'
            have hi := List.idxOf_lt_length_of_mem himp
            have hj := List.idxOf_lt_length_of_mem hψ
            have gi : prev.getD (prev.idxOf (ψ.imp φ)) .bot = ψ.imp φ := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
                List.getElem_idxOf]
            have gj : prev.getD (prev.idxOf ψ) .bot = ψ := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
                List.getElem_idxOf]
            refine ⟨?_, ?_⟩
            · simp only [IPCFregeStep.isValid, gi, gj, decide_eq_true hi, decide_eq_true hj,
                Bool.true_and, decide_true]
            · simp only [IPCFregeStep.formula, gi]

/-- The `IPCFrege` steps that justify `L` after `prev`, one step per line. -/
def toSteps (Γ : List IPCForm) : List IPCForm → List IPCForm → List IPCFregeStep
  | _, [] => []
  | prev, φ :: L => stepFor Γ prev φ :: toSteps Γ (prev ++ [φ]) L

/-- `toSteps` has one step per line. -/
theorem toSteps_length (Γ : List IPCForm) :
    ∀ (prev L : List IPCForm), (toSteps Γ prev L).length = L.length
  | _, [] => rfl
  | prev, _ :: L => by simp [toSteps, toSteps_length Γ (prev ++ _) L]

/-- `toSteps` produces valid `IPCFrege` steps whose run reproduces the lines. -/
theorem toSteps_spec (Γ : List IPCForm) :
    ∀ (L prev : List IPCForm), ipcSig.linesOK Γ prev L = true →
      ipcFregeStepsValid Γ prev (toSteps Γ prev L) = true ∧
        ipcFregeRun prev (toSteps Γ prev L) = prev ++ L
  | [], prev, _ => ⟨rfl, by simp [toSteps, ipcFregeRun]⟩
  | φ :: L, prev, h => by
      rw [HilbertSig.linesOK, Bool.and_eq_true] at h
      have hs := stepFor_spec h.1
      have ih := toSteps_spec Γ L (prev ++ [φ]) h.2
      refine ⟨?_, ?_⟩
      · simp only [toSteps, ipcFregeStepsValid, hs.1, hs.2, ih.1, Bool.and_self]
      · simp only [toSteps, ipcFregeRun, hs.2, ih.2, List.append_assoc, List.singleton_append]

/-- Convert a valid nonempty list of lines ending in `φ` into an `IPCFrege` derivation of `φ`
with exactly as many lines. -/
def linesToIPCFrege (Γ L : List IPCForm) (hv : ipcSig.Valid Γ L) (φ : IPCForm)
    (hlast : L.getLast? = some φ) : IPCFrege Γ φ where
  steps := toSteps Γ [] L
  valid := (toSteps_spec Γ L [] hv).1
  nonempty := by
    intro he
    have hl := toSteps_length Γ [] L
    rw [he, List.length_nil] at hl
    rw [List.eq_nil_of_length_eq_zero hl.symm] at hlast
    cases hlast
  last_form := by
    rw [(toSteps_spec Γ L [] hv).2, List.nil_append, toSteps_length,
      List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hlast, Option.getD_some]

/-- `linesToIPCFrege` preserves the number of lines exactly. -/
theorem linesToIPCFrege_lines (Γ L : List IPCForm) (hv : ipcSig.Valid Γ L) (φ : IPCForm)
    (hlast : L.getLast? = some φ) : (linesToIPCFrege Γ L hv φ hlast).lines = L.length :=
  toSteps_length Γ [] L

/-- Truncate a valid derivation containing `φ` to the prefix ending at the first occurrence of
`φ`; the result is an `IPCFrege` derivation of `φ` with at most `L.length` lines. -/
def extractIPCFrege (Γ L : List IPCForm) (hv : ipcSig.Valid Γ L) (φ : IPCForm) (h : φ ∈ L) :
    IPCFrege Γ φ :=
  linesToIPCFrege Γ (L.take (L.idxOf φ + 1)) (ipcSig.valid_take hv _) φ (by
    have hi := List.idxOf_lt_length_of_mem h
    rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega),
      Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hi,
      List.getElem_idxOf])

/-- `extractIPCFrege` uses at most as many lines as the source derivation. -/
theorem extractIPCFrege_lines (Γ L : List IPCForm) (hv : ipcSig.Valid Γ L) (φ : IPCForm)
    (h : φ ∈ L) : (extractIPCFrege Γ L hv φ h).lines ≤ L.length := by
  unfold extractIPCFrege
  rw [linesToIPCFrege_lines, List.length_take]
  exact Nat.min_le_right _ _

/-- The run of an `IPCFrege` derivation is a valid list of membership-justified lines. -/
theorem ipcFrege_linesOK (Γ : List IPCForm) :
    ∀ (ss : List IPCFregeStep) (pf : List IPCForm), ipcFregeStepsValid Γ pf ss = true →
      ipcSig.linesOK Γ [] pf = true → ipcSig.linesOK Γ [] (ipcFregeRun pf ss) = true
  | [], _, _, h => h
  | s :: ss, pf, hv, h => by
      rw [ipcFregeStepsValid, Bool.and_eq_true] at hv
      apply ipcFrege_linesOK Γ ss (pf ++ [s.formula pf]) hv.2
      apply ipcSig.valid_snoc h
      cases s with
      | hyp α => exact ipcSig.lineOK_hyp pf (of_decide_eq_true hv.1)
      | ax a => exact ipcSig.lineOK_ax Γ pf (ipcSig_isAx a)
      | mp u₀ u₁ =>
          have hs := hv.1
          simp only [IPCFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
          rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
          dsimp only [IPCFregeStep.formula]
          have mem₀ : pf.getD u₀ .bot ∈ pf := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu₀, Option.getD_some]
            exact List.getElem_mem hu₀
          have mem₁ : pf.getD u₁ .bot ∈ pf := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu₁, Option.getD_some]
            exact List.getElem_mem hu₁
          cases heq : pf.getD u₀ .bot with
          | imp α β =>
              rw [heq] at hm mem₀
              have hα : pf.getD u₁ .bot = α := of_decide_eq_true hm
              rw [hα] at mem₁
              exact ipcSig.lineOK_mp Γ mem₁ mem₀
          | var _ => rw [heq] at hm; cases hm
          | bot => rw [heq] at hm; cases hm
          | conj _ _ => rw [heq] at hm; cases hm
          | disj _ _ => rw [heq] at hm; cases hm

/-- The run of an `IPCFrege` derivation of `φ` is valid and contains `φ`. -/
theorem ipcFrege_run_valid {Γ : List IPCForm} {φ : IPCForm} (π : IPCFrege Γ φ) :
    ipcSig.Valid Γ (ipcFregeRun [] π.steps) ∧ φ ∈ ipcFregeRun [] π.steps ∧
      (ipcFregeRun [] π.steps).length = π.lines := by
  refine ⟨ipcFrege_linesOK Γ π.steps [] π.valid rfl, ?_, ?_⟩
  · have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt : π.steps.length - 1 < (ipcFregeRun [] π.steps).length := by
      rw [ipcFregeRun_length, List.length_nil, Nat.zero_add]; omega
    have hl := π.last_form
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hl
    have hm := List.getElem_mem hlt
    rwa [hl] at hm
  · rw [ipcFregeRun_length, List.length_nil, Nat.zero_add]; rfl

/-- `IPC-Frege` provability coincides with membership-justified provability. -/
theorem provable_iff_nonempty_ipcFrege (Γ : List IPCForm) (φ : IPCForm) :
    ipcSig.Provable Γ φ ↔ Nonempty (IPCFrege Γ φ) := by
  constructor
  · rintro ⟨L, hv, hφ⟩
    exact ⟨extractIPCFrege Γ L hv φ hφ⟩
  · rintro ⟨π⟩
    exact ⟨_, (ipcFrege_run_valid π).1, (ipcFrege_run_valid π).2.1⟩

/-! ## Section 3: Deduction Gadgets Under an Implication Prefix -/

/-- The implication constructor of `ipcSig` is `IPCForm.imp`. -/
@[simp] theorem ipcSig_imp : ipcSig.imp = IPCForm.imp := rfl

/-- Appending justified lines `G` after `L` is a growth step of `G.length` lines. -/
theorem grows_lines {Γ L G : List IPCForm} (h : ipcSig.linesOK Γ L G = true) :
    ipcSig.Grows Γ L (L ++ G) G.length := by
  refine ⟨fun hv => ?_, List.prefix_append _ _, by simp⟩
  unfold HilbertSig.Valid at *
  rw [ipcSig.linesOK_append, hv, Bool.true_and, List.nil_append, h]

/-- An axiom line is justified after any prefix. -/
theorem lineOK_axf (Γ prev : List IPCForm) (a : IPCAxiom) : ipcSig.lineOK Γ prev a.formula = true :=
  ipcSig.lineOK_ax Γ prev (ipcSig_isAx a)

/-- Five lines deriving `A → A` from the `K` and `S` schemas. -/
def gI (A : IPCForm) (L : List IPCForm) : List IPCForm :=
  L ++ [(IPCAxiom.s A (A.imp A) A).formula, (IPCAxiom.k A (A.imp A)).formula,
    (A.imp (A.imp A)).imp (A.imp A), (IPCAxiom.k A A).formula, A.imp A]

/-- Specification of `gI`. -/
theorem gI_spec (Γ L : List IPCForm) (A : IPCForm) :
    ipcSig.Grows Γ L (gI A L) 5 ∧ A.imp A ∈ gI A L := by
  refine ⟨grows_lines ?_, by simp [gI]⟩
  simp only [HilbertSig.linesOK, Bool.and_true, Bool.and_eq_true]
  refine ⟨lineOK_axf _ _ _, lineOK_axf _ _ _, ?_, lineOK_axf _ _ _, ?_⟩
  · exact ipcSig.lineOK_mp Γ (ψ := A.imp ((A.imp A).imp A)) (by simp [IPCAxiom.formula])
      (by simp [IPCAxiom.formula])
  · exact ipcSig.lineOK_mp Γ (ψ := A.imp (A.imp A)) (by simp [IPCAxiom.formula])
      (by simp [IPCAxiom.formula])

/-- Two lines deriving `d → X` from a derived `X`. -/
def gK (X d : IPCForm) (L : List IPCForm) : List IPCForm :=
  L ++ [(IPCAxiom.k X d).formula, d.imp X]

/-- Specification of `gK`. -/
theorem gK_spec {Γ L : List IPCForm} {X : IPCForm} (d : IPCForm) (hX : X ∈ L) :
    ipcSig.Grows Γ L (gK X d L) 2 ∧ d.imp X ∈ gK X d L := by
  refine ⟨grows_lines ?_, by simp [gK]⟩
  simp only [HilbertSig.linesOK, Bool.and_true, Bool.and_eq_true]
  exact ⟨lineOK_axf _ _ _, ipcSig.lineOK_mp Γ (ψ := X) (by simp [hX]) (by simp [IPCAxiom.formula])⟩

/-- Five lines composing derived implications `P → Q` and `Q → R` into `P → R`. -/
def gComp (P Q R : IPCForm) (L : List IPCForm) : List IPCForm :=
  L ++ [(IPCAxiom.k (Q.imp R) P).formula, P.imp (Q.imp R), (IPCAxiom.s P Q R).formula,
    (P.imp Q).imp (P.imp R), P.imp R]

/-- Specification of `gComp`. -/
theorem gComp_spec {Γ L : List IPCForm} {P Q R : IPCForm} (h₁ : P.imp Q ∈ L) (h₂ : Q.imp R ∈ L) :
    ipcSig.Grows Γ L (gComp P Q R L) 5 ∧ P.imp R ∈ gComp P Q R L := by
  refine ⟨grows_lines ?_, by simp [gComp]⟩
  simp only [HilbertSig.linesOK, Bool.and_true, Bool.and_eq_true]
  refine ⟨lineOK_axf _ _ _, ?_, lineOK_axf _ _ _, ?_, ?_⟩
  · exact ipcSig.lineOK_mp Γ (ψ := Q.imp R) (by simp [h₂]) (by simp [IPCAxiom.formula])
  · exact ipcSig.lineOK_mp Γ (ψ := P.imp (Q.imp R)) (by simp) (by simp [IPCAxiom.formula])
  · exact ipcSig.lineOK_mp Γ (ψ := P.imp Q) (by simp [h₁]) (by simp)

/-- Lift a derived formula `Z` under the implication prefix `Δ`, deriving `wrapImp Δ Z`. -/
def gLift (Z : IPCForm) : List IPCForm → List IPCForm → List IPCForm
  | [], L => L
  | d :: Δ, L => gK (IPCForm.wrapImp Δ Z) d (gLift Z Δ L)

/-- Specification of `gLift`: at most `2 * Δ.length` lines. -/
theorem gLift_spec {Γ L : List IPCForm} {Z : IPCForm} (hZ : Z ∈ L) :
    ∀ Δ : List IPCForm,
      ipcSig.Grows Γ L (gLift Z Δ L) (2 * Δ.length) ∧ IPCForm.wrapImp Δ Z ∈ gLift Z Δ L
  | [] => ⟨ipcSig.grows_refl Γ L, hZ⟩
  | d :: Δ => by
      have ih := gLift_spec (Γ := Γ) hZ Δ
      have hk := gK_spec (Γ := Γ) d ih.2
      refine ⟨ipcSig.grows_mono (ipcSig.grows_trans ih.1 hk.1) (by simp only [List.length_cons]; omega), hk.2⟩

/-- The prefix-lifted modus ponens theorem
`wrapImp Δ (X → Y) → (wrapImp Δ X → wrapImp Δ Y)`. -/
def tForm (Δ : List IPCForm) (X Y : IPCForm) : IPCForm :=
  (IPCForm.wrapImp Δ (X.imp Y)).imp ((IPCForm.wrapImp Δ X).imp (IPCForm.wrapImp Δ Y))

/-- Lines deriving `tForm Δ X Y`. -/
def gT (X Y : IPCForm) : List IPCForm → List IPCForm → List IPCForm
  | [], L => gI (X.imp Y) L
  | h :: Δ, L =>
      let A := IPCForm.wrapImp Δ (X.imp Y)
      let B := IPCForm.wrapImp Δ X
      let C := IPCForm.wrapImp Δ Y
      let T := A.imp (B.imp C)
      gComp (h.imp A) (h.imp (B.imp C)) ((h.imp B).imp (h.imp C))
        (gT X Y Δ L ++ [(IPCAxiom.k T h).formula, h.imp T, (IPCAxiom.s h A (B.imp C)).formula,
          (h.imp A).imp (h.imp (B.imp C)), (IPCAxiom.s h B C).formula])

/-- Specification of `gT`: at most `10 * Δ.length + 5` lines. -/
theorem gT_spec (Γ L : List IPCForm) (X Y : IPCForm) :
    ∀ Δ : List IPCForm,
      ipcSig.Grows Γ L (gT X Y Δ L) (10 * Δ.length + 5) ∧ tForm Δ X Y ∈ gT X Y Δ L
  | [] => by
      have h := gI_spec Γ L (X.imp Y)
      exact ⟨h.1, by simpa [tForm, gT] using h.2⟩
  | h :: Δ => by
      have ih := gT_spec Γ L X Y Δ
      set A := IPCForm.wrapImp Δ (X.imp Y)
      set B := IPCForm.wrapImp Δ X
      set C := IPCForm.wrapImp Δ Y
      have hT : A.imp (B.imp C) ∈ gT X Y Δ L := ih.2
      have hblock : ipcSig.linesOK Γ (gT X Y Δ L)
          [(IPCAxiom.k (A.imp (B.imp C)) h).formula, h.imp (A.imp (B.imp C)),
            (IPCAxiom.s h A (B.imp C)).formula, (h.imp A).imp (h.imp (B.imp C)),
            (IPCAxiom.s h B C).formula] = true := by
        simp only [HilbertSig.linesOK, Bool.and_true, Bool.and_eq_true]
        refine ⟨lineOK_axf _ _ _, ?_, lineOK_axf _ _ _, ?_, lineOK_axf _ _ _⟩
        · exact ipcSig.lineOK_mp Γ (ψ := A.imp (B.imp C)) (by simp [hT])
            (by simp [IPCAxiom.formula])
        · exact ipcSig.lineOK_mp Γ (ψ := h.imp (A.imp (B.imp C))) (by simp)
            (by simp [IPCAxiom.formula])
      have g1 := grows_lines hblock
      have hc := gComp_spec (Γ := Γ)
        (L := gT X Y Δ L ++ [(IPCAxiom.k (A.imp (B.imp C)) h).formula, h.imp (A.imp (B.imp C)),
            (IPCAxiom.s h A (B.imp C)).formula, (h.imp A).imp (h.imp (B.imp C)),
            (IPCAxiom.s h B C).formula])
        (P := h.imp A) (Q := h.imp (B.imp C)) (R := (h.imp B).imp (h.imp C))
        (by simp) (by simp [IPCAxiom.formula])
      refine ⟨ipcSig.grows_mono (ipcSig.grows_trans (ipcSig.grows_trans ih.1 g1) hc.1)
        (by simp only [List.length_cons, List.length_nil]; omega), ?_⟩
      simpa [gT, tForm] using hc.2

/-- Prefix-lifted modus ponens: from `wrapImp Δ (X → Y)` and `wrapImp Δ X` derive
`wrapImp Δ Y`. -/
def gPMP (Δ : List IPCForm) (X Y : IPCForm) (L : List IPCForm) : List IPCForm :=
  gT X Y Δ L ++ [(IPCForm.wrapImp Δ X).imp (IPCForm.wrapImp Δ Y), IPCForm.wrapImp Δ Y]

/-- Specification of `gPMP`: at most `10 * Δ.length + 7` lines. -/
theorem gPMP_spec {Γ L : List IPCForm} {Δ : List IPCForm} {X Y : IPCForm}
    (h₁ : IPCForm.wrapImp Δ (X.imp Y) ∈ L) (h₂ : IPCForm.wrapImp Δ X ∈ L) :
    ipcSig.Grows Γ L (gPMP Δ X Y L) (10 * Δ.length + 7) ∧ IPCForm.wrapImp Δ Y ∈ gPMP Δ X Y L := by
  have ht := gT_spec Γ L X Y Δ
  have m₁ := ipcSig.mem_of_grows ht.1 h₁
  have m₂ := ipcSig.mem_of_grows ht.1 h₂
  have hb : ipcSig.linesOK Γ (gT X Y Δ L)
      [(IPCForm.wrapImp Δ X).imp (IPCForm.wrapImp Δ Y), IPCForm.wrapImp Δ Y] = true := by
    simp only [HilbertSig.linesOK, Bool.and_true, Bool.and_eq_true]
    refine ⟨ipcSig.lineOK_mp Γ (ψ := IPCForm.wrapImp Δ (X.imp Y)) m₁ ht.2, ?_⟩
    exact ipcSig.lineOK_mp Γ (ψ := IPCForm.wrapImp Δ X) (by simp [m₂]) (by simp)
  have g := grows_lines hb
  exact ⟨ipcSig.grows_mono (ipcSig.grows_trans ht.1 g)
    (by simp only [List.length_cons, List.length_nil]; omega), by simp [gPMP]⟩

/-- Lines deriving `A → wrapImp Δ A`. -/
def gHead (A : IPCForm) : List IPCForm → List IPCForm → List IPCForm
  | [], L => gI A L
  | d :: Δ, L =>
      let W := IPCForm.wrapImp Δ A
      gComp A W (d.imp W) (gHead A Δ L ++ [(IPCAxiom.k W d).formula])

/-- Specification of `gHead`: at most `6 * Δ.length + 5` lines. -/
theorem gHead_spec (Γ L : List IPCForm) (A : IPCForm) :
    ∀ Δ : List IPCForm,
      ipcSig.Grows Γ L (gHead A Δ L) (6 * Δ.length + 5) ∧
        A.imp (IPCForm.wrapImp Δ A) ∈ gHead A Δ L
  | [] => by simpa [gHead] using gI_spec Γ L A
  | d :: Δ => by
      have ih := gHead_spec Γ L A Δ
      have g1 := ipcSig.grows_snoc (Γ := Γ) (L := gHead A Δ L)
        (lineOK_axf Γ _ (IPCAxiom.k (IPCForm.wrapImp Δ A) d))
      have hc := gComp_spec (Γ := Γ) (P := A) (Q := IPCForm.wrapImp Δ A)
        (R := d.imp (IPCForm.wrapImp Δ A)) (ipcSig.mem_of_grows g1 ih.2)
        (by simp [IPCAxiom.formula])
      exact ⟨ipcSig.grows_mono (ipcSig.grows_trans (ipcSig.grows_trans ih.1 g1) hc.1)
        (by simp only [List.length_cons]; omega), by simpa [gHead] using hc.2⟩

/-- Lines deriving the projection `wrapImp Δ A` for a member `A ∈ Δ`. -/
def gProj (A : IPCForm) : List IPCForm → List IPCForm → List IPCForm
  | [], L => L
  | d :: Δ, L => if d = A then gHead A Δ L else gK (IPCForm.wrapImp Δ A) d (gProj A Δ L)

/-- Specification of `gProj`: at most `6 * Δ.length + 5` lines. -/
theorem gProj_spec (Γ L : List IPCForm) (A : IPCForm) :
    ∀ Δ : List IPCForm, A ∈ Δ →
      ipcSig.Grows Γ L (gProj A Δ L) (6 * Δ.length + 5) ∧ IPCForm.wrapImp Δ A ∈ gProj A Δ L
  | [], h => absurd h List.not_mem_nil
  | d :: Δ, h => by
      by_cases hd : d = A
      · subst hd
        have hh := gHead_spec Γ L d Δ
        simp only [gProj, ↓reduceIte, IPCForm.wrapImp_cons]
        exact ⟨ipcSig.grows_mono hh.1 (by simp only [List.length_cons]; omega), hh.2⟩
      · have hA : A ∈ Δ := by
          rcases List.mem_cons.1 h with h | h
          · exact absurd h.symm hd
          · exact h
        have ih := gProj_spec Γ L A Δ hA
        have hk := gK_spec (Γ := Γ) d ih.2
        simp only [gProj, hd, ↓reduceIte, IPCForm.wrapImp_cons]
        exact ⟨ipcSig.grows_mono (ipcSig.grows_trans ih.1 hk.1) (by simp only [List.length_cons]; omega), hk.2⟩

/-- Add an axiom line and lift it under `Δ`. -/
def gLiftAx (Δ : List IPCForm) (a : IPCAxiom) (L : List IPCForm) : List IPCForm :=
  gLift a.formula Δ (L ++ [a.formula])

/-- Specification of `gLiftAx`: at most `2 * Δ.length + 1` lines. -/
theorem gLiftAx_spec (Γ L Δ : List IPCForm) (a : IPCAxiom) :
    ipcSig.Grows Γ L (gLiftAx Δ a L) (2 * Δ.length + 1) ∧
      IPCForm.wrapImp Δ a.formula ∈ gLiftAx Δ a L := by
  have g1 := ipcSig.grows_snoc (Γ := Γ) (L := L) (lineOK_axf Γ L a)
  have hl := gLift_spec (Γ := Γ) (L := L ++ [a.formula]) (Z := a.formula) (by simp) Δ
  exact ⟨ipcSig.grows_mono (ipcSig.grows_trans g1 hl.1) (by omega), hl.2⟩

/-- Strip the prefix `Δ'` from `wrapImp Δ (wrapImp Δ' C)` using projections of the members of
`Δ'` from `Δ`, deriving `wrapImp Δ C`. -/
def gStrip (Δ : List IPCForm) (C : IPCForm) : List IPCForm → List IPCForm → List IPCForm
  | [], L => L
  | x :: Δ', L => gStrip Δ C Δ' (gPMP Δ x (IPCForm.wrapImp Δ' C) (gProj x Δ L))

/-- Specification of `gStrip`. -/
theorem gStrip_spec (Γ Δ : List IPCForm) (C : IPCForm) :
    ∀ (Δ' L : List IPCForm), (∀ x ∈ Δ', x ∈ Δ) →
      IPCForm.wrapImp Δ (IPCForm.wrapImp Δ' C) ∈ L →
      ipcSig.Grows Γ L (gStrip Δ C Δ' L) (Δ'.length * (16 * Δ.length + 12)) ∧
        IPCForm.wrapImp Δ C ∈ gStrip Δ C Δ' L
  | [], L, _, h => ⟨ipcSig.grows_mono (ipcSig.grows_refl Γ L) (Nat.zero_le _), by simpa [gStrip] using h⟩
  | x :: Δ', L, hs, h => by
      have hx : x ∈ Δ := hs x (List.mem_cons_self ..)
      have hp := gProj_spec Γ L x Δ hx
      have hm := gPMP_spec (Γ := Γ) (L := gProj x Δ L) (Δ := Δ) (X := x)
        (Y := IPCForm.wrapImp Δ' C) (ipcSig.mem_of_grows hp.1 h) hp.2
      have ih := gStrip_spec Γ Δ C Δ' _ (fun y hy => hs y (List.mem_cons_of_mem _ hy)) hm.2
      refine ⟨ipcSig.grows_mono (ipcSig.grows_trans (ipcSig.grows_trans hp.1 hm.1) ih.1) ?_, ih.2⟩
      simp only [List.length_cons, Nat.succ_mul]
      omega

/-- General weakening under a prefix: from `wrapImp Δ' C` with `Δ' ⊆ Δ` derive `wrapImp Δ C`. -/
def gWk (Δ' Δ : List IPCForm) (C : IPCForm) (L : List IPCForm) : List IPCForm :=
  gStrip Δ C Δ' (gLift (IPCForm.wrapImp Δ' C) Δ L)

/-- Specification of `gWk`. -/
theorem gWk_spec {Γ L : List IPCForm} {Δ' Δ : List IPCForm} {C : IPCForm}
    (hs : ∀ x ∈ Δ', x ∈ Δ) (h : IPCForm.wrapImp Δ' C ∈ L) :
    ipcSig.Grows Γ L (gWk Δ' Δ C L) (2 * Δ.length + Δ'.length * (16 * Δ.length + 12)) ∧
      IPCForm.wrapImp Δ C ∈ gWk Δ' Δ C L := by
  have hl := gLift_spec (Γ := Γ) h Δ
  have hs' := gStrip_spec Γ Δ C Δ' _ hs hl.2
  exact ⟨ipcSig.grows_trans hl.1 hs'.1, hs'.2⟩

/-- Discharge the hypotheses `Δ ⊆ Γ` of `wrapImp Δ C` by hypothesis lines and modus ponens. -/
def gDischarge (C : IPCForm) : List IPCForm → List IPCForm → List IPCForm
  | [], L => L
  | γ :: Δ, L => gDischarge C Δ (L ++ [γ, IPCForm.wrapImp Δ C])

/-- Specification of `gDischarge`: at most `2 * Δ.length` lines. -/
theorem gDischarge_spec (Γ : List IPCForm) (C : IPCForm) :
    ∀ (Δ L : List IPCForm), (∀ x ∈ Δ, x ∈ Γ) → IPCForm.wrapImp Δ C ∈ L →
      ipcSig.Grows Γ L (gDischarge C Δ L) (2 * Δ.length) ∧ C ∈ gDischarge C Δ L
  | [], L, _, h => ⟨ipcSig.grows_refl Γ L, by simpa [gDischarge] using h⟩
  | γ :: Δ, L, hs, h => by
      have hb : ipcSig.linesOK Γ L [γ, IPCForm.wrapImp Δ C] = true := by
        simp only [HilbertSig.linesOK, Bool.and_true, Bool.and_eq_true]
        refine ⟨ipcSig.lineOK_hyp L (hs γ (List.mem_cons_self ..)), ?_⟩
        exact ipcSig.lineOK_mp Γ (ψ := γ) (by simp) (List.mem_append_left _ (by simpa using h))
      have g := grows_lines hb
      have ih := gDischarge_spec Γ C Δ _ (fun y hy => hs y (List.mem_cons_of_mem _ hy))
        (by simp : IPCForm.wrapImp Δ C ∈ L ++ [γ, IPCForm.wrapImp Δ C])
      refine ⟨ipcSig.grows_mono (ipcSig.grows_trans g ih.1) ?_, ih.2⟩
      simp only [List.length_cons, List.length_nil]
      omega

/-! ## Section 4: Tree-Like Gentzen `LJ` -/

/-- Tree-like propositional `LJ` with set-like (membership-based) contexts extended on the right.
Weakening, contraction, and exchange are admissible; `cut` is an explicit rule. -/
inductive LJ : List IPCForm → IPCForm → Type where
  -- Identity axiom `Γ, A ⇒ A`.
  | ax {Γ : List IPCForm} {A : IPCForm} (h : A ∈ Γ) : LJ Γ A
  -- Left falsum `Γ, ⊥ ⇒ C`.
  | botL {Γ : List IPCForm} {C : IPCForm} (h : IPCForm.bot ∈ Γ) : LJ Γ C
  -- Right implication.
  | impR {Γ : List IPCForm} {A B : IPCForm} (d : LJ (Γ ++ [A]) B) : LJ Γ (.imp A B)
  -- Left implication.
  | impL {Γ : List IPCForm} {A B C : IPCForm} (h : IPCForm.imp A B ∈ Γ) (d₁ : LJ Γ A)
      (d₂ : LJ (Γ ++ [B]) C) : LJ Γ C
  -- Right conjunction.
  | conjR {Γ : List IPCForm} {A B : IPCForm} (d₁ : LJ Γ A) (d₂ : LJ Γ B) : LJ Γ (.conj A B)
  -- Left conjunction.
  | conjL {Γ : List IPCForm} {A B C : IPCForm} (h : IPCForm.conj A B ∈ Γ)
      (d : LJ (Γ ++ [A, B]) C) : LJ Γ C
  -- Right disjunction, left disjunct.
  | disjR₁ {Γ : List IPCForm} {A B : IPCForm} (d : LJ Γ A) : LJ Γ (.disj A B)
  -- Right disjunction, right disjunct.
  | disjR₂ {Γ : List IPCForm} {A B : IPCForm} (d : LJ Γ B) : LJ Γ (.disj A B)
  -- Left disjunction.
  | disjL {Γ : List IPCForm} {A B C : IPCForm} (h : IPCForm.disj A B ∈ Γ)
      (d₁ : LJ (Γ ++ [A]) C) (d₂ : LJ (Γ ++ [B]) C) : LJ Γ C
  -- Cut on the formula `A`.
  | cut {Γ : List IPCForm} {A C : IPCForm} (d₁ : LJ Γ A) (d₂ : LJ (Γ ++ [A]) C) : LJ Γ C

namespace LJ

/-- Number of rule applications in a tree-like `LJ` derivation. -/
def size {Γ : List IPCForm} {C : IPCForm} : LJ Γ C → Nat
  | .ax _ => 1
  | .botL _ => 1
  | .impR d => d.size + 1
  | .impL _ d₁ d₂ => d₁.size + d₂.size + 1
  | .conjR d₁ d₂ => d₁.size + d₂.size + 1
  | .conjL _ d => d.size + 1
  | .disjR₁ d => d.size + 1
  | .disjR₂ d => d.size + 1
  | .disjL _ d₁ d₂ => d₁.size + d₂.size + 1
  | .cut d₁ d₂ => d₁.size + d₂.size + 1

/-- Every tree-like derivation has at least one rule application. -/
theorem size_pos {Γ : List IPCForm} {C : IPCForm} (d : LJ Γ C) : 1 ≤ d.size := by
  cases d <;> simp [size]

/-- Whether a tree-like derivation is cut-free. -/
def cutFree {Γ : List IPCForm} {C : IPCForm} : LJ Γ C → Bool
  | .ax _ => true
  | .botL _ => true
  | .impR d => d.cutFree
  | .impL _ d₁ d₂ => d₁.cutFree && d₂.cutFree
  | .conjR d₁ d₂ => d₁.cutFree && d₂.cutFree
  | .conjL _ d => d.cutFree
  | .disjR₁ d => d.cutFree
  | .disjR₂ d => d.cutFree
  | .disjL _ d₁ d₂ => d₁.cutFree && d₂.cutFree
  | .cut _ _ => false

/-- Context inclusion is preserved by appending the same formulas on the right. -/
theorem sub_append {Γ Δ : List IPCForm} (hs : ∀ x ∈ Γ, x ∈ Δ) (E : List IPCForm) :
    ∀ x ∈ Γ ++ E, x ∈ Δ ++ E := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact List.mem_append_left _ (hs x hx)
  · exact List.mem_append_right _ hx

/-- Height-preserving weakening: a derivation from `Γ` yields one from any `Δ ⊇ Γ`. -/
def weaken {Γ : List IPCForm} {C : IPCForm} :
    LJ Γ C → {Δ : List IPCForm} → (∀ x ∈ Γ, x ∈ Δ) → LJ Δ C
  | .ax h, _, hs => .ax (hs _ h)
  | .botL h, _, hs => .botL (hs _ h)
  | .impR d, _, hs => .impR (d.weaken (sub_append hs _))
  | .impL h d₁ d₂, _, hs => .impL (hs _ h) (d₁.weaken hs) (d₂.weaken (sub_append hs _))
  | .conjR d₁ d₂, _, hs => .conjR (d₁.weaken hs) (d₂.weaken hs)
  | .conjL h d, _, hs => .conjL (hs _ h) (d.weaken (sub_append hs _))
  | .disjR₁ d, _, hs => .disjR₁ (d.weaken hs)
  | .disjR₂ d, _, hs => .disjR₂ (d.weaken hs)
  | .disjL h d₁ d₂, _, hs =>
      .disjL (hs _ h) (d₁.weaken (sub_append hs _)) (d₂.weaken (sub_append hs _))
  | .cut d₁ d₂, _, hs => .cut (d₁.weaken hs) (d₂.weaken (sub_append hs _))

/-- Weakening preserves size exactly. -/
theorem size_weaken {Γ : List IPCForm} {C : IPCForm} :
    ∀ (d : LJ Γ C) {Δ : List IPCForm} (hs : ∀ x ∈ Γ, x ∈ Δ), (d.weaken hs).size = d.size
  | .ax _, _, _ => rfl
  | .botL _, _, _ => rfl
  | .impR d, _, hs => by simp [weaken, size, size_weaken d]
  | .impL _ d₁ d₂, _, hs => by simp [weaken, size, size_weaken d₁, size_weaken d₂]
  | .conjR d₁ d₂, _, hs => by simp [weaken, size, size_weaken d₁, size_weaken d₂]
  | .conjL _ d, _, hs => by simp [weaken, size, size_weaken d]
  | .disjR₁ d, _, hs => by simp [weaken, size, size_weaken d]
  | .disjR₂ d, _, hs => by simp [weaken, size, size_weaken d]
  | .disjL _ d₁ d₂, _, hs => by simp [weaken, size, size_weaken d₁, size_weaken d₂]
  | .cut d₁ d₂, _, hs => by simp [weaken, size, size_weaken d₁, size_weaken d₂]

/-- Forcing every member of `Γ ++ E` splits into forcing `Γ` and forcing `E`. -/
theorem forces_append {M : KripkeModel} {w : M.World} {Γ E : List IPCForm}
    (h₁ : ∀ x ∈ Γ, forces M w x) (h₂ : ∀ x ∈ E, forces M w x) : ∀ x ∈ Γ ++ E, forces M w x := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h₁ x hx
  · exact h₂ x hx

/-- **Kripke soundness of tree-like `LJ`** (with or without cut). -/
theorem sound {Γ : List IPCForm} {C : IPCForm} :
    LJ Γ C → ∀ (M : KripkeModel) (w : M.World), (∀ x ∈ Γ, forces M w x) → forces M w C
  | .ax h, _, _, hΓ => hΓ _ h
  | .botL h, _, _, hΓ => False.elim (hΓ _ h)
  | .impR d, M, w, hΓ => by
      intro v hv hA
      exact d.sound M v (forces_append (fun x hx => forces_mono M hv x (hΓ x hx))
        (by simpa using hA))
  | .impL h d₁ d₂, M, w, hΓ => by
      have hA := d₁.sound M w hΓ
      have hB := hΓ _ h w (M.le_refl w) hA
      exact d₂.sound M w (forces_append hΓ (by simpa using hB))
  | .conjR d₁ d₂, M, w, hΓ => ⟨d₁.sound M w hΓ, d₂.sound M w hΓ⟩
  | .conjL h d, M, w, hΓ => by
      have hAB : forces M w _ ∧ forces M w _ := hΓ _ h
      refine d.sound M w (forces_append hΓ ?_)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      exacts [hAB.1, hAB.2]
  | .disjR₁ d, M, w, hΓ => Or.inl (d.sound M w hΓ)
  | .disjR₂ d, M, w, hΓ => Or.inr (d.sound M w hΓ)
  | .disjL h d₁ d₂, M, w, hΓ => by
      rcases hΓ _ h with hA | hB
      · exact d₁.sound M w (forces_append hΓ (by simpa using hA))
      · exact d₂.sound M w (forces_append hΓ (by simpa using hB))
  | .cut d₁ d₂, M, w, hΓ => d₂.sound M w (forces_append hΓ (by simpa using d₁.sound M w hΓ))

end LJ

/-! ### Heyting-Algebra Semantics -/

/-- Interpretation of an `IPCForm` in a Heyting algebra under a valuation `v`. -/
def heval {H : Type _} [HeytingAlgebra H] (v : Nat → H) : IPCForm → H
  | .var p => v p
  | .bot => ⊥
  | .imp A B => heval v A ⇨ heval v B
  | .conj A B => heval v A ⊓ heval v B
  | .disj A B => heval v A ⊔ heval v B

/-- Interpretation of a context as the meet of its members. -/
def ctxVal {H : Type _} [HeytingAlgebra H] (v : Nat → H) (Γ : List IPCForm) : H :=
  (Γ.map (heval v)).foldr (· ⊓ ·) ⊤

/-- The context meet lies below each member. -/
theorem ctxVal_le_of_mem {H : Type _} [HeytingAlgebra H] (v : Nat → H) :
    ∀ {Γ : List IPCForm} {x : IPCForm}, x ∈ Γ → ctxVal v Γ ≤ heval v x
  | [], _, h => absurd h List.not_mem_nil
  | y :: Γ, x, h => by
      simp only [ctxVal, List.map_cons, List.foldr_cons]
      rcases List.mem_cons.1 h with rfl | h
      · exact inf_le_left
      · exact le_trans inf_le_right (ctxVal_le_of_mem v h)

/-- The context meet of an append is the meet of the context meets. -/
theorem ctxVal_append {H : Type _} [HeytingAlgebra H] (v : Nat → H) :
    ∀ Γ E : List IPCForm, ctxVal v (Γ ++ E) = ctxVal v Γ ⊓ ctxVal v E
  | [], E => by simp [ctxVal]
  | y :: Γ, E => by
      have ih := ctxVal_append v Γ E
      simp only [ctxVal, List.cons_append, List.map_cons, List.foldr_cons] at ih ⊢
      rw [ih, inf_assoc]

/-- Context meet of a singleton. -/
theorem ctxVal_singleton {H : Type _} [HeytingAlgebra H] (v : Nat → H) (A : IPCForm) :
    ctxVal v [A] = heval v A := by
  simp [ctxVal]

/-- **Heyting-algebra soundness of tree-like `LJ`**: `Γ ⇒ C` implies `⋀Γ ≤ C` in every Heyting
algebra under every valuation. -/
theorem LJ.heyting_sound {H : Type _} [HeytingAlgebra H] (v : Nat → H) {Γ : List IPCForm}
    {C : IPCForm} : LJ Γ C → ctxVal v Γ ≤ heval v C
  | .ax h => ctxVal_le_of_mem v h
  | .botL h => le_trans (ctxVal_le_of_mem v h) bot_le
  | .impR d => by
      have ih := LJ.heyting_sound v d
      rw [ctxVal_append, ctxVal_singleton] at ih
      exact le_himp_iff.2 ih
  | .impL h d₁ d₂ => by
      have h₁ := LJ.heyting_sound v d₁
      have h₂ := LJ.heyting_sound v d₂
      rw [ctxVal_append, ctxVal_singleton] at h₂
      have hAB : ctxVal v Γ ≤ heval v _ := ctxVal_le_of_mem v h
      have hB : ctxVal v Γ ≤ heval v _ := le_trans (le_inf h₁ hAB) inf_himp_le
      exact le_trans (le_inf le_rfl hB) h₂
  | .conjR d₁ d₂ => le_inf (LJ.heyting_sound v d₁) (LJ.heyting_sound v d₂)
  | .conjL h d => by
      have ih := LJ.heyting_sound v d
      have hAB : ctxVal v Γ ≤ heval v _ ⊓ heval v _ := ctxVal_le_of_mem v h
      have hpair : ∀ A B : IPCForm, ctxVal v [A, B] = heval v A ⊓ heval v B := by
        intro A B; simp [ctxVal]
      rw [ctxVal_append, hpair] at ih
      exact le_trans (le_inf le_rfl hAB) ih
  | .disjR₁ d => le_trans (LJ.heyting_sound v d) le_sup_left
  | .disjR₂ d => le_trans (LJ.heyting_sound v d) le_sup_right
  | .disjL h d₁ d₂ => by
      have h₁ := LJ.heyting_sound v d₁
      have h₂ := LJ.heyting_sound v d₂
      rw [ctxVal_append, ctxVal_singleton] at h₁ h₂
      have hAB : ctxVal v Γ ≤ heval v _ := ctxVal_le_of_mem v h
      simp only [heval] at hAB
      calc ctxVal v Γ = ctxVal v Γ ⊓ (heval v _ ⊔ heval v _) := (inf_eq_left.2 hAB).symm
        _ = (ctxVal v Γ ⊓ heval v _) ⊔ (ctxVal v Γ ⊓ heval v _) := inf_sup_left _ _ _
        _ ≤ _ := sup_le h₁ h₂
  | .cut d₁ d₂ => by
      have h₁ := LJ.heyting_sound v d₁
      have h₂ := LJ.heyting_sound v d₂
      rw [ctxVal_append, ctxVal_singleton] at h₂
      exact le_trans (le_inf le_rfl h₁) h₂

/-! ## Section 5: DAG-Like Gentzen `LJ` -/

/-- A sequent `Γ ⇒ C` with a single succedent. -/
abbrev Sequent := List IPCForm × IPCForm

/-- Rules of DAG-like `LJ`; premises are referenced by line index. -/
inductive LJRule where
  -- Identity axiom.
  | ax
  -- Left falsum.
  | botL
  -- Right implication from line `u`.
  | impR (u : Nat)
  -- Left implication on `A → B` from lines `u₀` and `u₁`.
  | impL (A B : IPCForm) (u₀ u₁ : Nat)
  -- Right conjunction from lines `u₀` and `u₁`.
  | conjR (u₀ u₁ : Nat)
  -- Left conjunction on `A ∧ B` from line `u`.
  | conjL (A B : IPCForm) (u : Nat)
  -- Right disjunction (left disjunct) from line `u`.
  | disjR₁ (u : Nat)
  -- Right disjunction (right disjunct) from line `u`.
  | disjR₂ (u : Nat)
  -- Left disjunction on `A ∨ B` from lines `u₀` and `u₁`.
  | disjL (A B : IPCForm) (u₀ u₁ : Nat)
  -- Cut on `A` from lines `u₀` and `u₁`.
  | cut (A : IPCForm) (u₀ u₁ : Nat)
  -- General weakening from line `u`.
  | wk (u : Nat)
  deriving DecidableEq, Repr

/-- Whether a rule is the cut rule. -/
def LJRule.isCut : LJRule → Bool
  | .cut _ _ _ => true
  | _ => false

/-- Local correctness of the sequent `S` justified by rule `r` relative to earlier sequents. -/
def LJRule.check (prev : List Sequent) (S : Sequent) : LJRule → Bool
  | .ax => decide (S.2 ∈ S.1)
  | .botL => decide (IPCForm.bot ∈ S.1)
  | .impR u =>
      match S.2 with
      | .imp A B => decide (prev[u]? = some (S.1 ++ [A], B))
      | _ => false
  | .impL A B u₀ u₁ =>
      decide (IPCForm.imp A B ∈ S.1) && decide (prev[u₀]? = some (S.1, A)) &&
        decide (prev[u₁]? = some (S.1 ++ [B], S.2))
  | .conjR u₀ u₁ =>
      match S.2 with
      | .conj A B => decide (prev[u₀]? = some (S.1, A)) && decide (prev[u₁]? = some (S.1, B))
      | _ => false
  | .conjL A B u =>
      decide (IPCForm.conj A B ∈ S.1) && decide (prev[u]? = some (S.1 ++ [A, B], S.2))
  | .disjR₁ u =>
      match S.2 with
      | .disj A _ => decide (prev[u]? = some (S.1, A))
      | _ => false
  | .disjR₂ u =>
      match S.2 with
      | .disj _ B => decide (prev[u]? = some (S.1, B))
      | _ => false
  | .disjL A B u₀ u₁ =>
      decide (IPCForm.disj A B ∈ S.1) && decide (prev[u₀]? = some (S.1 ++ [A], S.2)) &&
        decide (prev[u₁]? = some (S.1 ++ [B], S.2))
  | .cut A u₀ u₁ =>
      decide (prev[u₀]? = some (S.1, A)) && decide (prev[u₁]? = some (S.1 ++ [A], S.2))
  | .wk u =>
      match prev[u]? with
      | some (Δ, C) => decide (C = S.2) && Δ.all (fun x => decide (x ∈ S.1))
      | none => false

/-- Sequential correctness of DAG-like `LJ` lines after the sequents `prev`. -/
def ljLinesOK : List Sequent → List (Sequent × LJRule) → Bool
  | _, [] => true
  | prev, (S, r) :: L => r.check prev S && ljLinesOK (prev ++ [S]) L

/-- Append law for `ljLinesOK`. -/
theorem ljLinesOK_append :
    ∀ (L₁ L₂ : List (Sequent × LJRule)) (prev : List Sequent),
      ljLinesOK prev (L₁ ++ L₂) = (ljLinesOK prev L₁ && ljLinesOK (prev ++ L₁.map Prod.fst) L₂)
  | [], L₂, prev => by simp [ljLinesOK]
  | (S, r) :: L₁, L₂, prev => by
      simp [ljLinesOK, ljLinesOK_append L₁ L₂ (prev ++ [S]), Bool.and_assoc]

/-- A DAG-like `LJ` derivation of `Γ ⇒ C`. -/
structure LJDAG (Γ : List IPCForm) (C : IPCForm) where
  -- Sequent lines with their justifying rules.
  lines : List (Sequent × LJRule)
  -- Every line is correctly justified.
  valid : ljLinesOK [] lines = true
  -- The last line is the end sequent.
  last : (lines.map Prod.fst).getLast? = some (Γ, C)

/-- Number of sequent lines of a DAG-like derivation. -/
def LJDAG.size {Γ : List IPCForm} {C : IPCForm} (d : LJDAG Γ C) : Nat :=
  d.lines.length

/-- Whether a DAG-like derivation is cut-free. -/
def LJDAG.cutFree {Γ : List IPCForm} {C : IPCForm} (d : LJDAG Γ C) : Bool :=
  d.lines.all (fun l => !l.2.isCut)

/-- Symbol size of a sequent. -/
def Sequent.symbolSize (S : Sequent) : Nat :=
  IPCForm.listSize S.1 + S.2.size

/-- Total symbol size of a DAG-like derivation. -/
def LJDAG.symbolSize {Γ : List IPCForm} {C : IPCForm} (d : LJDAG Γ C) : Nat :=
  (d.lines.map (fun l => Sequent.symbolSize l.1)).sum

/-- Kripke validity of a sequent. -/
def SeqValid (S : Sequent) : Prop :=
  ∀ (M : KripkeModel) (w : M.World), (∀ x ∈ S.1, forces M w x) → forces M w S.2

/-- Each correctly justified line is Kripke-valid when its premises are. -/
theorem LJRule.check_sound {prev : List Sequent} {S : Sequent} {r : LJRule}
    (h : r.check prev S = true) (hprev : ∀ T ∈ prev, SeqValid T) : SeqValid S := by
  obtain ⟨Δ, C⟩ := S
  have get : ∀ {u : Nat} {T : Sequent}, prev[u]? = some T → SeqValid T :=
    fun hu => hprev _ (List.mem_of_getElem? hu)
  intro M w hΔ
  cases r with
  | ax => exact hΔ _ (of_decide_eq_true h)
  | botL => exact False.elim (hΔ _ (of_decide_eq_true h))
  | impR u =>
      cases C with
      | imp A B =>
          have hu : prev[u]? = some (Δ ++ [A], B) := of_decide_eq_true h
          intro v hv hA
          exact get hu M v (LJ.forces_append (fun x hx => forces_mono M hv x (hΔ x hx))
            (by simpa using hA))
      | _ => cases h
  | impL A B u₀ u₁ =>
      simp only [LJRule.check, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hm, h₀⟩, h₁⟩ := h
      have hA := get h₀ M w hΔ
      have hB := hΔ _ hm w (M.le_refl w) hA
      exact get h₁ M w (LJ.forces_append hΔ (by simpa using hB))
  | conjR u₀ u₁ =>
      cases C with
      | conj A B =>
          simp only [LJRule.check, Bool.and_eq_true, decide_eq_true_eq] at h
          exact ⟨get h.1 M w hΔ, get h.2 M w hΔ⟩
      | _ => cases h
  | conjL A B u =>
      simp only [LJRule.check, Bool.and_eq_true, decide_eq_true_eq] at h
      have hAB : forces M w A ∧ forces M w B := hΔ _ h.1
      refine get h.2 M w (LJ.forces_append hΔ ?_)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      exacts [hAB.1, hAB.2]
  | disjR₁ u =>
      cases C with
      | disj A B => exact Or.inl (get (of_decide_eq_true h) M w hΔ)
      | _ => cases h
  | disjR₂ u =>
      cases C with
      | disj A B => exact Or.inr (get (of_decide_eq_true h) M w hΔ)
      | _ => cases h
  | disjL A B u₀ u₁ =>
      simp only [LJRule.check, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hm, h₀⟩, h₁⟩ := h
      rcases (hΔ _ hm : forces M w A ∨ forces M w B) with hA | hB
      · exact get h₀ M w (LJ.forces_append hΔ (by simpa using hA))
      · exact get h₁ M w (LJ.forces_append hΔ (by simpa using hB))
  | cut A u₀ u₁ =>
      simp only [LJRule.check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact get h.2 M w (LJ.forces_append hΔ (by simpa using get h.1 M w hΔ))
  | wk u =>
      simp only [LJRule.check] at h
      cases hu : prev[u]? with
      | none => rw [hu] at h; cases h
      | some T =>
          obtain ⟨Δ', C'⟩ := T
          rw [hu] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
          obtain ⟨rfl, hs⟩ := h
          exact get hu M w (fun x hx => hΔ x (hs x hx))

/-- Every sequent of a correctly justified line list is Kripke-valid. -/
theorem ljLinesOK_sound :
    ∀ (L : List (Sequent × LJRule)) (prev : List Sequent), ljLinesOK prev L = true →
      (∀ T ∈ prev, SeqValid T) → ∀ T ∈ prev ++ L.map Prod.fst, SeqValid T
  | [], prev, _, hprev => by simpa using hprev
  | (S, r) :: L, prev, h, hprev => by
      simp only [ljLinesOK, Bool.and_eq_true] at h
      have hS := LJRule.check_sound h.1 hprev
      have ih := ljLinesOK_sound L (prev ++ [S]) h.2 (by
        intro T hT
        rcases List.mem_append.1 hT with hT | hT
        · exact hprev T hT
        · rw [List.mem_singleton.1 hT]; exact hS)
      intro T hT
      exact ih T (by simpa using hT)

/-- **Kripke soundness of DAG-like `LJ`** (with or without cut). -/
theorem LJDAG.sound {Γ : List IPCForm} {C : IPCForm} (d : LJDAG Γ C) : SeqValid (Γ, C) :=
  ljLinesOK_sound d.lines [] d.valid (fun _ h => absurd h List.not_mem_nil) _
    (by simpa using List.mem_of_getLast? d.last)

/-! ### Compiling Tree-Like into DAG-Like `LJ` -/

/-- Lookup of the last element of a nonempty middle block. -/
theorem getElem?_append_last {α : Type} (P X Y : List α) (hX : X ≠ []) :
    getElem? (P ++ X ++ Y) (P.length + X.length - 1) = X.getLast? := by
  have hlen : 0 < X.length := List.length_pos_of_ne_nil hX
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    show P.length + X.length - 1 - P.length = X.length - 1 by omega,
    List.getElem?_append_left (by omega), List.getLast?_eq_getElem?]

/-- Lookup of the last element of a nonempty final block. -/
theorem getElem?_append_last' {α : Type} (P X : List α) (hX : X ≠ []) :
    getElem? (P ++ X) (P.length + X.length - 1) = X.getLast? := by
  simpa using getElem?_append_last P X [] hX

/-- Compile a tree-like derivation into DAG lines placed after `n` earlier lines. -/
def LJ.toLines {Γ : List IPCForm} {C : IPCForm} : LJ Γ C → Nat → List (Sequent × LJRule)
  | .ax _, _ => [((Γ, C), .ax)]
  | .botL _, _ => [((Γ, C), .botL)]
  | .impR d, n => d.toLines n ++ [((Γ, C), .impR (n + d.size - 1))]
  | .impL (A := A) (B := B) _ d₁ d₂, n =>
      d₁.toLines n ++ d₂.toLines (n + d₁.size) ++
        [((Γ, C), .impL A B (n + d₁.size - 1) (n + d₁.size + d₂.size - 1))]
  | .conjR d₁ d₂, n =>
      d₁.toLines n ++ d₂.toLines (n + d₁.size) ++
        [((Γ, C), .conjR (n + d₁.size - 1) (n + d₁.size + d₂.size - 1))]
  | .conjL (A := A) (B := B) _ d, n => d.toLines n ++ [((Γ, C), .conjL A B (n + d.size - 1))]
  | .disjR₁ d, n => d.toLines n ++ [((Γ, C), .disjR₁ (n + d.size - 1))]
  | .disjR₂ d, n => d.toLines n ++ [((Γ, C), .disjR₂ (n + d.size - 1))]
  | .disjL (A := A) (B := B) _ d₁ d₂, n =>
      d₁.toLines n ++ d₂.toLines (n + d₁.size) ++
        [((Γ, C), .disjL A B (n + d₁.size - 1) (n + d₁.size + d₂.size - 1))]
  | .cut (A := A) d₁ d₂, n =>
      d₁.toLines n ++ d₂.toLines (n + d₁.size) ++
        [((Γ, C), .cut A (n + d₁.size - 1) (n + d₁.size + d₂.size - 1))]

/-- Specification of `LJ.toLines`: correct lines, last sequent `Γ ⇒ C`, exactly `d.size` lines. -/
theorem LJ.toLines_spec {Γ : List IPCForm} {C : IPCForm} :
    ∀ (d : LJ Γ C) (prev : List Sequent),
      ljLinesOK prev (d.toLines prev.length) = true ∧
        ((d.toLines prev.length).map Prod.fst).getLast? = some (Γ, C) ∧
        (d.toLines prev.length).length = d.size := by
  intro d
  induction d with
  | ax h =>
      intro prev
      simp [LJ.toLines, ljLinesOK, LJRule.check, h, LJ.size]
  | botL h =>
      intro prev
      simp [LJ.toLines, ljLinesOK, LJRule.check, h, LJ.size]
  | impR d ih =>
      intro prev
      obtain ⟨v, l, n⟩ := ih prev
      have hne : (d.toLines prev.length).map Prod.fst ≠ [] := by
        intro he; rw [he] at l; cases l
      have hidx := getElem?_append_last' prev _ hne
      rw [List.length_map, n, l] at hidx
      refine ⟨?_, by simp [LJ.toLines], by simp [LJ.toLines, n, LJ.size]⟩
      simp only [LJ.toLines, ljLinesOK_append, v, ljLinesOK, LJRule.check, hidx,
        decide_true, Bool.and_true]
  | impL h d₁ d₂ ih₁ ih₂ =>
      intro prev
      obtain ⟨v₁, l₁, n₁⟩ := ih₁ prev
      have hlen : (prev ++ (d₁.toLines prev.length).map Prod.fst).length = prev.length + d₁.size := by
        simp [n₁]
      obtain ⟨v₂, l₂, n₂⟩ := ih₂ (prev ++ (d₁.toLines prev.length).map Prod.fst)
      rw [hlen] at v₂ l₂ n₂
      have hne₁ : (d₁.toLines prev.length).map Prod.fst ≠ [] := by
        intro he; rw [he] at l₁; cases l₁
      have hne₂ : (d₂.toLines (prev.length + d₁.size)).map Prod.fst ≠ [] := by
        intro he; rw [he] at l₂; cases l₂
      have i₁ := getElem?_append_last prev _ ((d₂.toLines (prev.length + d₁.size)).map Prod.fst) hne₁
      have i₂ := getElem?_append_last' (prev ++ (d₁.toLines prev.length).map Prod.fst) _ hne₂
      rw [List.length_map, n₁, l₁] at i₁
      rw [hlen, List.length_map, n₂, l₂] at i₂
      refine ⟨?_, by simp [LJ.toLines], by simp [LJ.toLines, n₁, n₂, LJ.size, Nat.add_assoc]⟩
      simp only [LJ.toLines, ljLinesOK_append, v₁, v₂, ljLinesOK, LJRule.check,
        List.map_append, ← List.append_assoc, i₁, i₂, decide_true, Bool.and_true, h]
  | conjR d₁ d₂ ih₁ ih₂ =>
      intro prev
      obtain ⟨v₁, l₁, n₁⟩ := ih₁ prev
      have hlen : (prev ++ (d₁.toLines prev.length).map Prod.fst).length = prev.length + d₁.size := by
        simp [n₁]
      obtain ⟨v₂, l₂, n₂⟩ := ih₂ (prev ++ (d₁.toLines prev.length).map Prod.fst)
      rw [hlen] at v₂ l₂ n₂
      have hne₁ : (d₁.toLines prev.length).map Prod.fst ≠ [] := by
        intro he; rw [he] at l₁; cases l₁
      have hne₂ : (d₂.toLines (prev.length + d₁.size)).map Prod.fst ≠ [] := by
        intro he; rw [he] at l₂; cases l₂
      have i₁ := getElem?_append_last prev _ ((d₂.toLines (prev.length + d₁.size)).map Prod.fst) hne₁
      have i₂ := getElem?_append_last' (prev ++ (d₁.toLines prev.length).map Prod.fst) _ hne₂
      rw [List.length_map, n₁, l₁] at i₁
      rw [hlen, List.length_map, n₂, l₂] at i₂
      refine ⟨?_, by simp [LJ.toLines], by simp [LJ.toLines, n₁, n₂, LJ.size, Nat.add_assoc]⟩
      simp only [LJ.toLines, ljLinesOK_append, v₁, v₂, ljLinesOK, LJRule.check,
        List.map_append, ← List.append_assoc, i₁, i₂, decide_true, Bool.and_true]
  | conjL h d ih =>
      intro prev
      obtain ⟨v, l, n⟩ := ih prev
      have hne : (d.toLines prev.length).map Prod.fst ≠ [] := by
        intro he; rw [he] at l; cases l
      have hidx := getElem?_append_last' prev _ hne
      rw [List.length_map, n, l] at hidx
      refine ⟨?_, by simp [LJ.toLines], by simp [LJ.toLines, n, LJ.size]⟩
      simp only [LJ.toLines, ljLinesOK_append, v, ljLinesOK, LJRule.check, hidx,
        decide_true, Bool.and_true, h]
  | disjR₁ d ih =>
      intro prev
      obtain ⟨v, l, n⟩ := ih prev
      have hne : (d.toLines prev.length).map Prod.fst ≠ [] := by
        intro he; rw [he] at l; cases l
      have hidx := getElem?_append_last' prev _ hne
      rw [List.length_map, n, l] at hidx
      refine ⟨?_, by simp [LJ.toLines], by simp [LJ.toLines, n, LJ.size]⟩
      simp only [LJ.toLines, ljLinesOK_append, v, ljLinesOK, LJRule.check, hidx,
        decide_true, Bool.and_true]
  | disjR₂ d ih =>
      intro prev
      obtain ⟨v, l, n⟩ := ih prev
      have hne : (d.toLines prev.length).map Prod.fst ≠ [] := by
        intro he; rw [he] at l; cases l
      have hidx := getElem?_append_last' prev _ hne
      rw [List.length_map, n, l] at hidx
      refine ⟨?_, by simp [LJ.toLines], by simp [LJ.toLines, n, LJ.size]⟩
      simp only [LJ.toLines, ljLinesOK_append, v, ljLinesOK, LJRule.check, hidx,
        decide_true, Bool.and_true]
  | disjL h d₁ d₂ ih₁ ih₂ =>
      intro prev
      obtain ⟨v₁, l₁, n₁⟩ := ih₁ prev
      have hlen : (prev ++ (d₁.toLines prev.length).map Prod.fst).length = prev.length + d₁.size := by
        simp [n₁]
      obtain ⟨v₂, l₂, n₂⟩ := ih₂ (prev ++ (d₁.toLines prev.length).map Prod.fst)
      rw [hlen] at v₂ l₂ n₂
      have hne₁ : (d₁.toLines prev.length).map Prod.fst ≠ [] := by
        intro he; rw [he] at l₁; cases l₁
      have hne₂ : (d₂.toLines (prev.length + d₁.size)).map Prod.fst ≠ [] := by
        intro he; rw [he] at l₂; cases l₂
      have i₁ := getElem?_append_last prev _ ((d₂.toLines (prev.length + d₁.size)).map Prod.fst) hne₁
      have i₂ := getElem?_append_last' (prev ++ (d₁.toLines prev.length).map Prod.fst) _ hne₂
      rw [List.length_map, n₁, l₁] at i₁
      rw [hlen, List.length_map, n₂, l₂] at i₂
      refine ⟨?_, by simp [LJ.toLines], by simp [LJ.toLines, n₁, n₂, LJ.size, Nat.add_assoc]⟩
      simp only [LJ.toLines, ljLinesOK_append, v₁, v₂, ljLinesOK, LJRule.check,
        List.map_append, ← List.append_assoc, i₁, i₂, decide_true, Bool.and_true, h]
  | cut d₁ d₂ ih₁ ih₂ =>
      intro prev
      obtain ⟨v₁, l₁, n₁⟩ := ih₁ prev
      have hlen : (prev ++ (d₁.toLines prev.length).map Prod.fst).length = prev.length + d₁.size := by
        simp [n₁]
      obtain ⟨v₂, l₂, n₂⟩ := ih₂ (prev ++ (d₁.toLines prev.length).map Prod.fst)
      rw [hlen] at v₂ l₂ n₂
      have hne₁ : (d₁.toLines prev.length).map Prod.fst ≠ [] := by
        intro he; rw [he] at l₁; cases l₁
      have hne₂ : (d₂.toLines (prev.length + d₁.size)).map Prod.fst ≠ [] := by
        intro he; rw [he] at l₂; cases l₂
      have i₁ := getElem?_append_last prev _ ((d₂.toLines (prev.length + d₁.size)).map Prod.fst) hne₁
      have i₂ := getElem?_append_last' (prev ++ (d₁.toLines prev.length).map Prod.fst) _ hne₂
      rw [List.length_map, n₁, l₁] at i₁
      rw [hlen, List.length_map, n₂, l₂] at i₂
      refine ⟨?_, by simp [LJ.toLines], by simp [LJ.toLines, n₁, n₂, LJ.size, Nat.add_assoc]⟩
      simp only [LJ.toLines, ljLinesOK_append, v₁, v₂, ljLinesOK, LJRule.check,
        List.map_append, ← List.append_assoc, i₁, i₂, decide_true, Bool.and_true]

/-- Compilation preserves cut-freeness. -/
theorem LJ.toLines_cutFree {Γ : List IPCForm} {C : IPCForm} :
    ∀ (d : LJ Γ C), d.cutFree = true → ∀ n : Nat, (d.toLines n).all (fun l => !l.2.isCut) = true
  | .ax _, _, _ => rfl
  | .botL _, _, _ => rfl
  | .impR d, hd, n => by
      simp only [LJ.cutFree] at hd
      simp only [LJ.toLines, List.all_append, LJ.toLines_cutFree d hd n, Bool.true_and]; rfl
  | .impL _ d₁ d₂, hd, n => by
      simp only [LJ.cutFree, Bool.and_eq_true] at hd
      simp only [LJ.toLines, List.all_append, LJ.toLines_cutFree d₁ hd.1 n,
        LJ.toLines_cutFree d₂ hd.2 _, Bool.true_and]; rfl
  | .conjR d₁ d₂, hd, n => by
      simp only [LJ.cutFree, Bool.and_eq_true] at hd
      simp only [LJ.toLines, List.all_append, LJ.toLines_cutFree d₁ hd.1 n,
        LJ.toLines_cutFree d₂ hd.2 _, Bool.true_and]; rfl
  | .conjL _ d, hd, n => by
      simp only [LJ.cutFree] at hd
      simp only [LJ.toLines, List.all_append, LJ.toLines_cutFree d hd n, Bool.true_and]; rfl
  | .disjR₁ d, hd, n => by
      simp only [LJ.cutFree] at hd
      simp only [LJ.toLines, List.all_append, LJ.toLines_cutFree d hd n, Bool.true_and]; rfl
  | .disjR₂ d, hd, n => by
      simp only [LJ.cutFree] at hd
      simp only [LJ.toLines, List.all_append, LJ.toLines_cutFree d hd n, Bool.true_and]; rfl
  | .disjL _ d₁ d₂, hd, n => by
      simp only [LJ.cutFree, Bool.and_eq_true] at hd
      simp only [LJ.toLines, List.all_append, LJ.toLines_cutFree d₁ hd.1 n,
        LJ.toLines_cutFree d₂ hd.2 _, Bool.true_and]; rfl
  | .cut _ _, hd, _ => by simp [LJ.cutFree] at hd

/-- Compile a tree-like derivation into a DAG-like derivation with exactly `d.size` lines. -/
def LJ.toDAG {Γ : List IPCForm} {C : IPCForm} (d : LJ Γ C) : LJDAG Γ C where
  lines := d.toLines 0
  valid := (d.toLines_spec []).1
  last := (d.toLines_spec []).2.1

/-- **Tree-like `LJ` ≤ DAG-like `LJ`**: compilation is size-preserving and preserves
cut-freeness. -/
theorem LJ.toDAG_spec {Γ : List IPCForm} {C : IPCForm} (d : LJ Γ C) :
    d.toDAG.size = d.size ∧ (d.cutFree = true → d.toDAG.cutFree = true) :=
  ⟨(d.toLines_spec []).2.2, fun h => d.toLines_cutFree h 0⟩

/-! ## Section 6: Polynomial Equivalence of DAG-Like `LJ` with Cut and `IPC-Frege` -/

/-- Cut-free tree-like `LJ` derivations of the nine `IPC-Frege` axiom schemas. -/
def axiomLJ : (a : IPCAxiom) → LJ [] a.formula
  | .k α β => .impR (.impR (.ax (by simp)))
  | .s α β γ =>
      .impR (.impR (.impR
        (.impL (A := α) (B := β) (by simp) (.ax (by simp))
          (.impL (A := α) (B := β.imp γ) (by simp) (.ax (by simp))
            (.impL (A := β) (B := γ) (by simp) (.ax (by simp)) (.ax (by simp)))))))
  | .conjI α β => .impR (.impR (.conjR (.ax (by simp)) (.ax (by simp))))
  | .conjEL α β => .impR (.conjL (A := α) (B := β) (by simp) (.ax (by simp)))
  | .conjER α β => .impR (.conjL (A := α) (B := β) (by simp) (.ax (by simp)))
  | .disjIL _ _ => .impR (.disjR₁ (.ax (by simp)))
  | .disjIR _ _ => .impR (.disjR₂ (.ax (by simp)))
  | .disjE α β γ =>
      .impR (.impR (.impR (.disjL (A := α) (B := β) (by simp)
        (.impL (A := α) (B := γ) (by simp) (.ax (by simp)) (.ax (by simp)))
        (.impL (A := β) (B := γ) (by simp) (.ax (by simp)) (.ax (by simp))))))
  | .efq _ => .impR (.botL (by simp))

/-- Each axiom derivation has at most `10` rule applications and is cut-free. -/
theorem axiomLJ_spec (a : IPCAxiom) : (axiomLJ a).size ≤ 10 ∧ (axiomLJ a).cutFree = true := by
  cases a <;> simp [axiomLJ, LJ.size, LJ.cutFree]

/-- Search for a modus ponens antecedent `ψ` with `ψ` and `ψ → φ` among the earlier lines. -/
def findMP (prev : List IPCForm) (φ : IPCForm) : Option IPCForm :=
  prev.find? (fun ψ => decide (ψ.imp φ ∈ prev))

/-- Soundness of `findMP`. -/
theorem findMP_sound {prev : List IPCForm} {φ ψ : IPCForm} (h : findMP prev φ = some ψ) :
    ψ ∈ prev ∧ ψ.imp φ ∈ prev := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have h' := List.find?_some h
  exact of_decide_eq_true h'

/-- Completeness of `findMP`. -/
theorem findMP_isSome {prev : List IPCForm} {φ ψ : IPCForm} (h₁ : ψ ∈ prev) (h₂ : ψ.imp φ ∈ prev) :
    (findMP prev φ).isSome = true :=
  List.find?_isSome.2 ⟨ψ, h₁, decide_eq_true h₂⟩

/-- `IPC-Frege` justification of `φ` compiled into DAG `LJ` lines with end sequent `Γ ⇒ φ`. -/
def fregeLineToLJ (Γ prev : List IPCForm) (D : List (Sequent × LJRule)) (φ : IPCForm) :
    List (Sequent × LJRule) :=
  if φ ∈ Γ then [((Γ, φ), .ax)] else
    match matchAx φ with
    | some a => ((axiomLJ a).weaken (Δ := Γ) (fun _ h => absurd h List.not_mem_nil)).toLines D.length
    | none =>
        match findMP prev φ with
        | some ψ =>
            let n := D.length
            let i₀ := (D.map Prod.fst).idxOf (Γ, ψ.imp φ)
            let i₁ := (D.map Prod.fst).idxOf (Γ, ψ)
            [((Γ ++ [ψ.imp φ], ψ), .wk i₁), ((Γ ++ [ψ.imp φ, φ], φ), .ax),
              ((Γ ++ [ψ.imp φ], φ), .impL ψ φ n (n + 1)), ((Γ, φ), .cut (ψ.imp φ) i₀ (n + 2))]
        | none => []

/-- Lookup at the first index of a member. -/
theorem getElem?_idxOf_of_mem {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x : α} (h : x ∈ l) :
    l[l.idxOf x]? = some x := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]

/-- Specification of `fregeLineToLJ`: at most `10` correct lines ending in `Γ ⇒ φ`. -/
theorem fregeLineToLJ_spec {Γ prev : List IPCForm} {D : List (Sequent × LJRule)} {φ : IPCForm}
    (hφ : ipcSig.lineOK Γ prev φ = true) (hD : ljLinesOK [] D = true)
    (hinv : ∀ ψ ∈ prev, (Γ, ψ) ∈ D.map Prod.fst) :
    ljLinesOK [] (D ++ fregeLineToLJ Γ prev D φ) = true ∧
      (Γ, φ) ∈ (fregeLineToLJ Γ prev D φ).map Prod.fst ∧
      (fregeLineToLJ Γ prev D φ).length ≤ 10 := by
  rw [ljLinesOK_append, hD, Bool.true_and, List.nil_append]
  unfold fregeLineToLJ
  by_cases hΓ : φ ∈ Γ
  · simp [hΓ, ljLinesOK, LJRule.check]
  · simp only [hΓ, ↓reduceIte]
    cases hm : matchAx φ with
    | some a =>
        have ha := matchAx_sound hm
        subst ha
        set d := (axiomLJ a).weaken (Δ := Γ) (fun _ h => absurd h List.not_mem_nil)
        have hsp := d.toLines_spec (D.map Prod.fst)
        rw [List.length_map] at hsp
        refine ⟨hsp.1, List.mem_of_getLast? hsp.2.1, ?_⟩
        rw [hsp.2.2, LJ.size_weaken]
        exact (axiomLJ_spec a).1
    | none =>
        have hmp : ∃ ψ ∈ prev, ψ.imp φ ∈ prev := by
          rcases (ipcSig.lineOK_iff Γ prev φ).1 hφ with h | h | h
          · exact absurd h hΓ
          · change (matchAx φ).isSome = true at h
            rw [hm] at h; cases h
          · exact h
        have hfs : (findMP prev φ).isSome = true := by
          rcases hmp with ⟨ψ, h₁, h₂⟩
          exact findMP_isSome h₁ h₂
        cases hf : findMP prev φ with
        | none => rw [hf] at hfs; cases hfs
        | some ψ =>
            have hψ : ψ ∈ prev := (findMP_sound hf).1
            have himp : ψ.imp φ ∈ prev := (findMP_sound hf).2
            have g₀ := getElem?_idxOf_of_mem (hinv _ himp)
            have g₁ := getElem?_idxOf_of_mem (hinv _ hψ)
            refine ⟨?_, by simp, by simp⟩
            have e₀ : ∀ E : List Sequent,
                getElem? (D.map Prod.fst ++ E) ((D.map Prod.fst).idxOf (Γ, ψ.imp φ)) =
                  some (Γ, ψ.imp φ) := by
              intro E
              rw [List.getElem?_append_left (List.idxOf_lt_length_of_mem (hinv _ himp))]
              exact g₀
            have e₁ : ∀ E : List Sequent,
                getElem? (D.map Prod.fst ++ E) ((D.map Prod.fst).idxOf (Γ, ψ)) = some (Γ, ψ) := by
              intro E
              rw [List.getElem?_append_left (List.idxOf_lt_length_of_mem (hinv _ hψ))]
              exact g₁
            have hl : (D.map Prod.fst).length = D.length := List.length_map _
            simp only [ljLinesOK, LJRule.check, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨?_, ?_, ?_, ?_, trivial⟩
            · have := e₁ []
              rw [List.append_nil] at this
              rw [this]
              simp
              exact fun x hx => Or.inl hx
            · simp
            · refine ⟨⟨by simp, ?_⟩, ?_⟩
              · rw [List.append_assoc, List.getElem?_append_right (by omega)]
                simp [hl]
              · rw [List.append_assoc, List.getElem?_append_right (by omega)]
                simp [hl]
            · refine ⟨?_, ?_⟩
              · rw [List.append_assoc, List.append_assoc, e₀]
              · rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega)]
                simp [hl]

/-- Compile a list of `IPC-Frege` lines into DAG `LJ` lines, one block per Frege line. -/
def fregeToLJLines (Γ : List IPCForm) :
    List IPCForm → List IPCForm → List (Sequent × LJRule) → List (Sequent × LJRule)
  | _, [], D => D
  | prev, φ :: L, D => fregeToLJLines Γ (prev ++ [φ]) L (D ++ fregeLineToLJ Γ prev D φ)

/-- Specification of `fregeToLJLines`. -/
theorem fregeToLJLines_spec (Γ : List IPCForm) :
    ∀ (L prev : List IPCForm) (D : List (Sequent × LJRule)), ipcSig.linesOK Γ prev L = true →
      ljLinesOK [] D = true → (∀ ψ ∈ prev, (Γ, ψ) ∈ D.map Prod.fst) →
      ljLinesOK [] (fregeToLJLines Γ prev L D) = true ∧
        (∀ ψ ∈ prev ++ L, (Γ, ψ) ∈ (fregeToLJLines Γ prev L D).map Prod.fst) ∧
        (fregeToLJLines Γ prev L D).length ≤ D.length + 10 * L.length
  | [], prev, D, _, hD, hinv => ⟨hD, by simpa [fregeToLJLines] using hinv, by simp [fregeToLJLines]⟩
  | φ :: L, prev, D, hL, hD, hinv => by
      rw [HilbertSig.linesOK, Bool.and_eq_true] at hL
      have hs := fregeLineToLJ_spec hL.1 hD hinv
      have hinv' : ∀ ψ ∈ prev ++ [φ], (Γ, ψ) ∈ (D ++ fregeLineToLJ Γ prev D φ).map Prod.fst := by
        intro ψ hψ
        rw [List.map_append]
        rcases List.mem_append.1 hψ with hψ | hψ
        · exact List.mem_append_left _ (hinv ψ hψ)
        · rw [List.mem_singleton.1 hψ]; exact List.mem_append_right _ hs.2.1
      have ih := fregeToLJLines_spec Γ L (prev ++ [φ]) _ hL.2 hs.1 hinv'
      refine ⟨ih.1, fun ψ hψ => ih.2.1 ψ (by simpa using hψ), ?_⟩
      have := ih.2.2
      simp only [List.length_append, List.length_cons] at this ⊢
      have := hs.2.2
      unfold fregeToLJLines
      omega

/-- Truncate DAG lines just after the first line whose sequent is `S`. -/
def truncLJ (D : List (Sequent × LJRule)) (S : Sequent) : List (Sequent × LJRule) :=
  D.take ((D.map Prod.fst).idxOf S + 1)

/-- Specification of `truncLJ`. -/
theorem truncLJ_spec {D : List (Sequent × LJRule)} {S : Sequent} (hD : ljLinesOK [] D = true)
    (hS : S ∈ D.map Prod.fst) :
    ljLinesOK [] (truncLJ D S) = true ∧ ((truncLJ D S).map Prod.fst).getLast? = some S ∧
      (truncLJ D S).length ≤ D.length := by
  have hi := List.idxOf_lt_length_of_mem hS
  rw [List.length_map] at hi
  refine ⟨?_, ?_, List.length_take_le' _ _⟩
  · have h := hD
    rw [← List.take_append_drop ((D.map Prod.fst).idxOf S + 1) D, ljLinesOK_append,
      Bool.and_eq_true] at h
    exact h.1
  · rw [truncLJ, List.map_take, List.getLast?_eq_getElem?, List.length_take, List.length_map,
      Nat.min_eq_left (by omega), Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega)]
    exact getElem?_idxOf_of_mem hS

/-- Compile an `IPC-Frege` derivation into a DAG-like `LJ` derivation with cut. -/
def ipcFregeToLJDAG {Γ : List IPCForm} {C : IPCForm} (π : IPCFrege Γ C) : LJDAG Γ C :=
  let L := ipcFregeRun [] π.steps
  let hv := ipcFrege_run_valid π
  let hsp := fregeToLJLines_spec Γ L [] [] hv.1 rfl (fun _ h => absurd h List.not_mem_nil)
  let ht := truncLJ_spec hsp.1 (hsp.2.1 C (by simpa using hv.2.1))
  { lines := truncLJ (fregeToLJLines Γ [] L []) (Γ, C)
    valid := ht.1
    last := ht.2.1 }

/-- **`IPC-Frege` ≤ DAG-like `LJ` with cut**, with at most `10` sequent lines per Frege line. -/
theorem ipcFregeToLJDAG_size {Γ : List IPCForm} {C : IPCForm} (π : IPCFrege Γ C) :
    (ipcFregeToLJDAG π).size ≤ 10 * π.lines := by
  have hv := ipcFrege_run_valid π
  have hsp := fregeToLJLines_spec Γ (ipcFregeRun [] π.steps) [] [] hv.1 rfl
    (fun _ h => absurd h List.not_mem_nil)
  have ht := truncLJ_spec hsp.1 (hsp.2.1 C (by simpa using hv.2.1))
  have := hsp.2.2
  rw [hv.2.2] at this
  simp only [List.length_nil, Nat.zero_add] at this
  exact Nat.le_trans ht.2.2 this

/-- `wrapImp` over an append. -/
theorem wrapImp_append (Δ E : List IPCForm) (C : IPCForm) :
    IPCForm.wrapImp (Δ ++ E) C = IPCForm.wrapImp Δ (IPCForm.wrapImp E C) := by
  simp [IPCForm.wrapImp, List.foldr_append]

/-- Hilbert lines realizing one DAG `LJ` line `S` justified by `r`, as a formula
`wrapImp S.1 S.2`. -/
def ljLineToFrege (prev : List Sequent) (S : Sequent) (r : LJRule) (L : List IPCForm) :
    List IPCForm :=
  let Δ := S.1
  let C := S.2
  match r with
  | .ax => gProj C Δ L
  | .botL => gPMP Δ .bot C (gLiftAx Δ (.efq C) (gProj .bot Δ L))
  | .impR _ => L
  | .impL A B _ _ => gPMP Δ B C (gPMP Δ A B (gProj (A.imp B) Δ L))
  | .conjR _ _ =>
      match C with
      | .conj A B => gPMP Δ B (A.conj B) (gPMP Δ A (B.imp (A.conj B)) (gLiftAx Δ (.conjI A B) L))
      | _ => L
  | .conjL A B _ =>
      gPMP Δ B C (gPMP Δ A (B.imp C) (gPMP Δ (A.conj B) B (gLiftAx Δ (.conjER A B)
        (gPMP Δ (A.conj B) A (gLiftAx Δ (.conjEL A B) (gProj (A.conj B) Δ L))))))
  | .disjR₁ _ =>
      match C with
      | .disj A B => gPMP Δ A (A.disj B) (gLiftAx Δ (.disjIL A B) L)
      | _ => L
  | .disjR₂ _ =>
      match C with
      | .disj A B => gPMP Δ B (A.disj B) (gLiftAx Δ (.disjIR A B) L)
      | _ => L
  | .disjL A B _ _ =>
      gPMP Δ (A.disj B) C (gPMP Δ (B.imp C) ((A.disj B).imp C)
        (gPMP Δ (A.imp C) ((B.imp C).imp ((A.disj B).imp C))
          (gLiftAx Δ (.disjE A B C) (gProj (A.disj B) Δ L))))
  | .cut A _ _ => gPMP Δ A C L
  | .wk u =>
      match prev[u]? with
      | some (Δ', _) => gWk Δ' Δ C L
      | none => L

/-- Arithmetic bound used for the linear gadgets. -/
theorem lin_bound {m s : Nat} (h : m ≤ s) : 50 * m + 35 ≤ 50 * (s + 1) ^ 2 := by
  nlinarith

/-- Arithmetic bound used for the weakening gadget. -/
theorem wk_bound {m m' s : Nat} (h : m ≤ s) (h' : m' ≤ s) :
    2 * m + m' * (16 * m + 12) ≤ 50 * (s + 1) ^ 2 := by
  have : m' * (16 * m + 12) ≤ s * (16 * s + 12) := Nat.mul_le_mul h' (by omega)
  nlinarith

/-- Specification of `ljLineToFrege`: at most `50 * (s + 1) ^ 2` lines when every context has
length at most `s`. -/
theorem ljLineToFrege_spec {Γ : List IPCForm} {prev : List Sequent} {S : Sequent} {r : LJRule}
    {L : List IPCForm} {s : Nat} (hc : r.check prev S = true)
    (hL : ∀ T ∈ prev, IPCForm.wrapImp T.1 T.2 ∈ L) (hs : ∀ T ∈ prev, T.1.length ≤ s)
    (hS : S.1.length ≤ s) :
    ipcSig.Grows Γ L (ljLineToFrege prev S r L) (50 * (s + 1) ^ 2) ∧
      IPCForm.wrapImp S.1 S.2 ∈ ljLineToFrege prev S r L := by
  obtain ⟨Δ, C⟩ := S
  simp only at hS
  have get : ∀ {u : Nat} {T : Sequent}, prev[u]? = some T → IPCForm.wrapImp T.1 T.2 ∈ L :=
    fun hu => hL _ (List.mem_of_getElem? hu)
  have hlin := lin_bound hS
  generalize hK : 50 * (s + 1) ^ 2 = K at hlin ⊢
  cases r with
  | ax =>
      have g := gProj_spec Γ L C Δ (of_decide_eq_true hc)
      exact ⟨ipcSig.grows_mono g.1 (by omega), g.2⟩
  | botL =>
      have g1 := gProj_spec Γ L .bot Δ (of_decide_eq_true hc)
      have g2 := gLiftAx_spec Γ (gProj .bot Δ L) Δ (.efq C)
      have m2 : IPCForm.wrapImp Δ (IPCForm.bot.imp C) ∈ _ := g2.2
      have g3 := gPMP_spec (Γ := Γ) m2 (ipcSig.mem_of_grows g2.1 g1.2)
      exact ⟨ipcSig.grows_mono (ipcSig.grows_trans (ipcSig.grows_trans g1.1 g2.1) g3.1)
        (by omega), g3.2⟩
  | impR u =>
      cases C with
      | imp A B =>
          have hu : prev[u]? = some (Δ ++ [A], B) := of_decide_eq_true hc
          have h := get hu
          simp only [wrapImp_append, IPCForm.wrapImp_cons, IPCForm.wrapImp_nil] at h
          exact ⟨ipcSig.grows_mono (ipcSig.grows_refl Γ L) (Nat.zero_le _), h⟩
      | _ => cases hc
  | impL A B u₀ u₁ =>
      simp only [LJRule.check, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hm, h₀⟩, h₁⟩ := hc
      have p₀ := get h₀
      have p₁ := get h₁
      simp only [wrapImp_append, IPCForm.wrapImp_cons, IPCForm.wrapImp_nil] at p₀ p₁
      have g1 := gProj_spec Γ L (A.imp B) Δ hm
      have g2 := gPMP_spec (Γ := Γ) (X := A) (Y := B) g1.2 (ipcSig.mem_of_grows g1.1 p₀)
      have g3 := gPMP_spec (Γ := Γ) (X := B) (Y := C)
        (ipcSig.mem_of_grows g2.1 (ipcSig.mem_of_grows g1.1 p₁)) g2.2
      exact ⟨ipcSig.grows_mono (ipcSig.grows_trans (ipcSig.grows_trans g1.1 g2.1) g3.1)
        (by omega), g3.2⟩
  | conjR u₀ u₁ =>
      cases C with
      | conj A B =>
          simp only [LJRule.check, Bool.and_eq_true, decide_eq_true_eq] at hc
          have p₀ := get hc.1
          have p₁ := get hc.2
          simp only at p₀ p₁
          have g1 := gLiftAx_spec Γ L Δ (.conjI A B)
          have m1 : IPCForm.wrapImp Δ (A.imp (B.imp (A.conj B))) ∈ _ := g1.2
          have g2 := gPMP_spec (Γ := Γ) m1 (ipcSig.mem_of_grows g1.1 p₀)
          have g3 := gPMP_spec (Γ := Γ) g2.2 (ipcSig.mem_of_grows g2.1 (ipcSig.mem_of_grows g1.1 p₁))
          exact ⟨ipcSig.grows_mono (ipcSig.grows_trans (ipcSig.grows_trans g1.1 g2.1) g3.1)
            (by omega), g3.2⟩
      | _ => cases hc
  | conjL A B u =>
      simp only [LJRule.check, Bool.and_eq_true, decide_eq_true_eq] at hc
      have p := get hc.2
      simp only [wrapImp_append, IPCForm.wrapImp_cons, IPCForm.wrapImp_nil] at p
      have g1 := gProj_spec Γ L (A.conj B) Δ hc.1
      have g2 := gLiftAx_spec Γ (gProj (A.conj B) Δ L) Δ (.conjEL A B)
      have m2 : IPCForm.wrapImp Δ ((A.conj B).imp A) ∈ _ := g2.2
      have g3 := gPMP_spec (Γ := Γ) m2 (ipcSig.mem_of_grows g2.1 g1.2)
      have g4 := gLiftAx_spec Γ
        (gPMP Δ (A.conj B) A (gLiftAx Δ (.conjEL A B) (gProj (A.conj B) Δ L))) Δ (.conjER A B)
      have m4 : IPCForm.wrapImp Δ ((A.conj B).imp B) ∈ _ := g4.2
      have g5 := gPMP_spec (Γ := Γ) m4
        (ipcSig.mem_of_grows g4.1 (ipcSig.mem_of_grows g3.1 (ipcSig.mem_of_grows g2.1 g1.2)))
      have p' := ipcSig.mem_of_grows g5.1 (ipcSig.mem_of_grows g4.1 (ipcSig.mem_of_grows g3.1
        (ipcSig.mem_of_grows g2.1 (ipcSig.mem_of_grows g1.1 p))))
      have g6 := gPMP_spec (Γ := Γ) (X := A) (Y := B.imp C) p'
        (ipcSig.mem_of_grows g5.1 (ipcSig.mem_of_grows g4.1 g3.2))
      have g7 := gPMP_spec (Γ := Γ) (X := B) (Y := C) g6.2 (ipcSig.mem_of_grows g6.1 g5.2)
      refine ⟨ipcSig.grows_mono (ipcSig.grows_trans (ipcSig.grows_trans (ipcSig.grows_trans
        (ipcSig.grows_trans (ipcSig.grows_trans (ipcSig.grows_trans g1.1 g2.1) g3.1) g4.1) g5.1)
        g6.1) g7.1) (by omega), g7.2⟩
  | disjR₁ u =>
      cases C with
      | disj A B =>
          have p := get (of_decide_eq_true hc)
          simp only at p
          have g1 := gLiftAx_spec Γ L Δ (.disjIL A B)
          have m1 : IPCForm.wrapImp Δ (A.imp (A.disj B)) ∈ _ := g1.2
          have g2 := gPMP_spec (Γ := Γ) m1 (ipcSig.mem_of_grows g1.1 p)
          exact ⟨ipcSig.grows_mono (ipcSig.grows_trans g1.1 g2.1) (by omega), g2.2⟩
      | _ => cases hc
  | disjR₂ u =>
      cases C with
      | disj A B =>
          have p := get (of_decide_eq_true hc)
          simp only at p
          have g1 := gLiftAx_spec Γ L Δ (.disjIR A B)
          have m1 : IPCForm.wrapImp Δ (B.imp (A.disj B)) ∈ _ := g1.2
          have g2 := gPMP_spec (Γ := Γ) m1 (ipcSig.mem_of_grows g1.1 p)
          exact ⟨ipcSig.grows_mono (ipcSig.grows_trans g1.1 g2.1) (by omega), g2.2⟩
      | _ => cases hc
  | disjL A B u₀ u₁ =>
      simp only [LJRule.check, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hm, h₀⟩, h₁⟩ := hc
      have p₀ := get h₀
      have p₁ := get h₁
      simp only [wrapImp_append, IPCForm.wrapImp_cons, IPCForm.wrapImp_nil] at p₀ p₁
      have g1 := gProj_spec Γ L (A.disj B) Δ hm
      have g2 := gLiftAx_spec Γ (gProj (A.disj B) Δ L) Δ (.disjE A B C)
      have m2 : IPCForm.wrapImp Δ ((A.imp C).imp ((B.imp C).imp ((A.disj B).imp C))) ∈ _ := g2.2
      have g3 := gPMP_spec (Γ := Γ) m2 (ipcSig.mem_of_grows g2.1 (ipcSig.mem_of_grows g1.1 p₀))
      have g4 := gPMP_spec (Γ := Γ) g3.2
        (ipcSig.mem_of_grows g3.1 (ipcSig.mem_of_grows g2.1 (ipcSig.mem_of_grows g1.1 p₁)))
      have g5 := gPMP_spec (Γ := Γ) g4.2
        (ipcSig.mem_of_grows g4.1 (ipcSig.mem_of_grows g3.1 (ipcSig.mem_of_grows g2.1 g1.2)))
      exact ⟨ipcSig.grows_mono (ipcSig.grows_trans (ipcSig.grows_trans (ipcSig.grows_trans
        (ipcSig.grows_trans g1.1 g2.1) g3.1) g4.1) g5.1) (by omega), g5.2⟩
  | cut A u₀ u₁ =>
      simp only [LJRule.check, Bool.and_eq_true, decide_eq_true_eq] at hc
      have p₀ := get hc.1
      have p₁ := get hc.2
      simp only [wrapImp_append, IPCForm.wrapImp_cons, IPCForm.wrapImp_nil] at p₀ p₁
      have g := gPMP_spec (Γ := Γ) p₁ p₀
      exact ⟨ipcSig.grows_mono g.1 (by omega), g.2⟩
  | wk u =>
      simp only [LJRule.check] at hc
      cases hu : prev[u]? with
      | none => rw [hu] at hc; cases hc
      | some T =>
          obtain ⟨Δ', C'⟩ := T
          rw [hu] at hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
          obtain ⟨rfl, hsub⟩ := hc
          have p := get hu
          have hm' : Δ'.length ≤ s := hs _ (List.mem_of_getElem? hu)
          have g := gWk_spec (Γ := Γ) (Δ := Δ) hsub p
          have hw := wk_bound hS hm'
          rw [hK] at hw
          refine ⟨ipcSig.grows_mono ?_ hw, ?_⟩
          · simp only [ljLineToFrege, hu]; exact g.1
          · simp only [ljLineToFrege, hu]; exact g.2

/-- Translate DAG `LJ` lines into Hilbert lines, one gadget block per sequent line. -/
def ljToFregeLines : List Sequent → List (Sequent × LJRule) → List IPCForm → List IPCForm
  | _, [], L => L
  | prev, (S, r) :: D, L => ljToFregeLines (prev ++ [S]) D (ljLineToFrege prev S r L)

/-- Specification of `ljToFregeLines`. -/
theorem ljToFregeLines_spec (Γ : List IPCForm) (s : Nat) :
    ∀ (D : List (Sequent × LJRule)) (prev : List Sequent) (L : List IPCForm),
      ljLinesOK prev D = true → (∀ T ∈ prev, IPCForm.wrapImp T.1 T.2 ∈ L) →
      (∀ T ∈ prev ++ D.map Prod.fst, T.1.length ≤ s) →
      ipcSig.Grows Γ L (ljToFregeLines prev D L) (D.length * (50 * (s + 1) ^ 2)) ∧
        ∀ T ∈ prev ++ D.map Prod.fst, IPCForm.wrapImp T.1 T.2 ∈ ljToFregeLines prev D L
  | [], prev, L, _, hL, _ => ⟨ipcSig.grows_mono (ipcSig.grows_refl Γ L) (Nat.zero_le _),
      by simpa [ljToFregeLines] using hL⟩
  | (S, r) :: D, prev, L, hD, hL, hs => by
      simp only [ljLinesOK, Bool.and_eq_true] at hD
      have hs₀ : ∀ T ∈ prev, T.1.length ≤ s := fun T hT => hs T (List.mem_append_left _ hT)
      have hS : S.1.length ≤ s := hs S (by simp)
      have g := ljLineToFrege_spec (Γ := Γ) hD.1 hL hs₀ hS
      have hL' : ∀ T ∈ prev ++ [S], IPCForm.wrapImp T.1 T.2 ∈ ljLineToFrege prev S r L := by
        intro T hT
        rcases List.mem_append.1 hT with hT | hT
        · exact ipcSig.mem_of_grows g.1 (hL T hT)
        · rw [List.mem_singleton.1 hT]; exact g.2
      have ih := ljToFregeLines_spec Γ s D (prev ++ [S]) _ hD.2 hL' (fun T hT => hs T (by simpa using hT))
      refine ⟨ipcSig.grows_mono (ipcSig.grows_trans g.1 ih.1) ?_, fun T hT => ih.2 T (by simpa using hT)⟩
      simp only [List.length_cons, Nat.succ_mul]
      omega

/-- A list has length at most its total symbol size. -/
theorem length_le_listSize : ∀ Δ : List IPCForm, Δ.length ≤ IPCForm.listSize Δ
  | [] => Nat.le_refl _
  | A :: Δ => by
      have := length_le_listSize Δ
      have := IPCForm.size_pos A
      simp only [IPCForm.listSize, List.map_cons, List.sum_cons, List.length_cons] at *
      omega

/-- Every context of a DAG-like derivation has length at most its total symbol size. -/
theorem LJDAG.ctx_length_le {Γ : List IPCForm} {C : IPCForm} (d : LJDAG Γ C) :
    ∀ T ∈ d.lines.map Prod.fst, T.1.length ≤ d.symbolSize := by
  intro T hT
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hT
  have h₁ : l.1.1.length ≤ Sequent.symbolSize l.1 :=
    Nat.le_trans (length_le_listSize _) (Nat.le_add_right _ _)
  have h₂ : Sequent.symbolSize l.1 ≤ d.symbolSize :=
    List.le_sum_of_mem (List.mem_map_of_mem hl)
  exact Nat.le_trans h₁ h₂

/-- The Hilbert lines realizing a DAG-like `LJ` derivation, ending with hypothesis discharge. -/
def ljDAGFregeLines {Γ : List IPCForm} {C : IPCForm} (d : LJDAG Γ C) : List IPCForm :=
  gDischarge C Γ (ljToFregeLines [] d.lines [])

/-- Specification of `ljDAGFregeLines`. -/
theorem ljDAGFregeLines_spec {Γ : List IPCForm} {C : IPCForm} (d : LJDAG Γ C) :
    ipcSig.Valid Γ (ljDAGFregeLines d) ∧ C ∈ ljDAGFregeLines d ∧
      (ljDAGFregeLines d).length ≤ d.size * (50 * (d.symbolSize + 1) ^ 2) + 2 * Γ.length := by
  have h := ljToFregeLines_spec Γ d.symbolSize d.lines [] [] d.valid
    (fun _ h => absurd h List.not_mem_nil) (by simpa using d.ctx_length_le)
  have hlast : (Γ, C) ∈ [] ++ d.lines.map Prod.fst := by
    simpa using List.mem_of_getLast? d.last
  have hm := h.2 _ hlast
  have hd := gDischarge_spec Γ C Γ _ (fun _ h => h) hm
  have g := ipcSig.grows_trans h.1 hd.1
  refine ⟨g.1 (ipcSig.valid_nil Γ), hd.2, ?_⟩
  have := g.2.2
  simp only [List.length_nil, Nat.zero_add] at this
  exact this

/-- Compile a DAG-like `LJ` derivation (with or without cut) into an `IPC-Frege` derivation. -/
def ljDAGToIPCFrege {Γ : List IPCForm} {C : IPCForm} (d : LJDAG Γ C) : IPCFrege Γ C :=
  extractIPCFrege Γ (ljDAGFregeLines d) (ljDAGFregeLines_spec d).1 C (ljDAGFregeLines_spec d).2.1

/-- **DAG-like `LJ` with cut ≤ `IPC-Frege`**, with a polynomial line bound. -/
theorem ljDAGToIPCFrege_lines {Γ : List IPCForm} {C : IPCForm} (d : LJDAG Γ C) :
    (ljDAGToIPCFrege d).lines ≤ d.size * (50 * (d.symbolSize + 1) ^ 2) + 2 * Γ.length :=
  Nat.le_trans (extractIPCFrege_lines _ _ _ _ _) (ljDAGFregeLines_spec d).2.2

/-- **Polynomial equivalence `LJ + cut ≡ₚ IPC-Frege`.** `IPC-Frege` derivations compile into
DAG-like `LJ` with cut using at most `10` sequent lines per Frege line, and DAG-like `LJ` (with
or without cut) compiles into `IPC-Frege` within `size * 50 * (symbolSize + 1)² + 2|Γ|` lines.
Both translations are explicit functions. -/
theorem lj_cut_p_equiv_ipcFrege (Γ : List IPCForm) (C : IPCForm) :
    (∀ π : IPCFrege Γ C, (ipcFregeToLJDAG π).size ≤ 10 * π.lines) ∧
      (∀ d : LJDAG Γ C,
        (ljDAGToIPCFrege d).lines ≤ d.size * (50 * (d.symbolSize + 1) ^ 2) + 2 * Γ.length) :=
  ⟨ipcFregeToLJDAG_size, ljDAGToIPCFrege_lines⟩

/-- Tree-like `LJ` (with or without cut) also compiles into `IPC-Frege` polynomially, via the
size-preserving tree-to-DAG compilation. -/
theorem lj_tree_to_ipcFrege {Γ : List IPCForm} {C : IPCForm} (d : LJ Γ C) :
    (ljDAGToIPCFrege d.toDAG).lines ≤
      d.size * (50 * (d.toDAG.symbolSize + 1) ^ 2) + 2 * Γ.length := by
  have h := ljDAGToIPCFrege_lines d.toDAG
  rwa [d.toDAG_spec.1] at h

/-! ## Section 7: Harrop Formulas and the Slash -/

/-- Harrop formulas: formulas with no strictly positive disjunction. -/
def IsHarrop : IPCForm → Bool
  | .var _ => true
  | .bot => true
  | .imp _ B => IsHarrop B
  | .conj A B => IsHarrop A && IsHarrop B
  | .disj _ _ => false

/-- The slash relative to a provability predicate `P` (Aczel's variant of Kleene's slash): atoms
and `⊥` are slashed when `P`-provable, conjunction and disjunction are structural, and an
implication is slashed when it is `P`-provable and slashing transfers from antecedent to
consequent. -/
def Slash (P : IPCForm → Prop) : IPCForm → Prop
  | .var p => P (.var p)
  | .bot => P .bot
  | .imp A B => P (.imp A B) ∧ (Slash P A → Slash P B)
  | .conj A B => Slash P A ∧ Slash P B
  | .disj A B => Slash P A ∨ Slash P B

/-- Closure conditions on a provability predicate `P` over a subformula-closed region `F` that
suffice for the soundness of `Slash P`: closure under modus ponens and under one- and two-premise
axiom applications whose conclusion lies in `F`. -/
structure SlashClosed (P F : IPCForm → Prop) : Prop where
  -- `F` is closed under immediate subformulas of implications.
  subImp : ∀ {A B : IPCForm}, F (.imp A B) → F A ∧ F B
  -- `F` is closed under immediate subformulas of conjunctions.
  subConj : ∀ {A B : IPCForm}, F (.conj A B) → F A ∧ F B
  -- `F` is closed under immediate subformulas of disjunctions.
  subDisj : ∀ {A B : IPCForm}, F (.disj A B) → F A ∧ F B
  -- Closure under modus ponens.
  mp : ∀ {X Y : IPCForm}, F Y → F X → P X → P (.imp X Y) → P Y
  -- Closure under one-premise axiom applications.
  ax1 : ∀ {X Y : IPCForm} (a : IPCAxiom), F Y → F X → P X → a.formula = .imp X Y → P Y
  -- Closure under two-premise axiom applications.
  ax2 : ∀ {X X' Y : IPCForm} (a : IPCAxiom), F Y → F X → F X' → P X → P X' →
    a.formula = .imp X (.imp X' Y) → P Y

namespace SlashClosed

variable {P F : IPCForm → Prop} (hc : SlashClosed P F)
include hc

/-- Slashed formulas in `F` are `P`-provable. -/
theorem slash_to_P : ∀ X : IPCForm, F X → Slash P X → P X
  | .var _, _, h => h
  | .bot, _, h => h
  | .imp _ _, _, h => h.1
  | .conj A B, hF, h =>
      hc.ax2 (.conjI A B) hF (hc.subConj hF).1 (hc.subConj hF).2
        (slash_to_P A (hc.subConj hF).1 h.1) (slash_to_P B (hc.subConj hF).2 h.2) rfl
  | .disj A B, hF, h => by
      rcases h with h | h
      · exact hc.ax1 (.disjIL A B) hF (hc.subDisj hF).1 (slash_to_P A (hc.subDisj hF).1 h) rfl
      · exact hc.ax1 (.disjIR A B) hF (hc.subDisj hF).2 (slash_to_P B (hc.subDisj hF).2 h) rfl

/-- If `⊥ ∈ F` is `P`-provable then every formula of `F` is slashed. -/
theorem slash_of_bot (hFb : F .bot) (hb : P .bot) : ∀ X : IPCForm, F X → Slash P X
  | .var p, hF => hc.ax1 (.efq (.var p)) hF hFb hb rfl
  | .bot, _ => hb
  | .imp A B, hF =>
      ⟨hc.ax1 (.efq (.imp A B)) hF hFb hb rfl, fun _ => slash_of_bot hFb hb B (hc.subImp hF).2⟩
  | .conj A B, hF =>
      ⟨slash_of_bot hFb hb A (hc.subConj hF).1, slash_of_bot hFb hb B (hc.subConj hF).2⟩
  | .disj A _, hF => Or.inl (slash_of_bot hFb hb A (hc.subDisj hF).1)

/-- **Harrop lemma**: a `P`-provable Harrop formula of `F` is slashed. -/
theorem slash_harrop : ∀ H : IPCForm, IsHarrop H = true → F H → P H → Slash P H
  | .var _, _, _, h => h
  | .bot, _, _, h => h
  | .imp A B, hH, hF, h =>
      ⟨h, fun hA => slash_harrop B hH (hc.subImp hF).2
        (hc.mp (hc.subImp hF).2 (hc.subImp hF).1 (hc.slash_to_P A (hc.subImp hF).1 hA) h)⟩
  | .conj A B, hH, hF, h => by
      simp only [IsHarrop, Bool.and_eq_true] at hH
      exact ⟨slash_harrop A hH.1 (hc.subConj hF).1
          (hc.ax1 (.conjEL A B) (hc.subConj hF).1 hF h rfl),
        slash_harrop B hH.2 (hc.subConj hF).2 (hc.ax1 (.conjER A B) (hc.subConj hF).2 hF h rfl)⟩
  | .disj _ _, hH, _, _ => by simp [IsHarrop] at hH

/-- Every `P`-provable axiom instance of `F` is slashed. -/
theorem slash_axiom (a : IPCAxiom) (hF : F a.formula) (hP : P a.formula) : Slash P a.formula := by
  cases a with
  | k α β =>
      have h1 := hc.subImp hF
      refine ⟨hP, fun hα => ⟨hc.ax1 (.k α β) h1.2 h1.1 (hc.slash_to_P α h1.1 hα) rfl,
        fun _ => hα⟩⟩
  | s α β γ =>
      have h1 := hc.subImp hF
      have h2 := hc.subImp h1.2
      have h3 := hc.subImp h2.2
      refine ⟨hP, fun S1 => ⟨hc.ax1 (.s α β γ) h1.2 h1.1 S1.1 rfl, fun S2 => ?_⟩⟩
      exact ⟨hc.ax2 (.s α β γ) h2.2 h1.1 h2.1 S1.1 S2.1 rfl, fun hα => (S1.2 hα).2 (S2.2 hα)⟩
  | conjI α β =>
      have h1 := hc.subImp hF
      refine ⟨hP, fun hα => ⟨hc.ax1 (.conjI α β) h1.2 h1.1 (hc.slash_to_P α h1.1 hα) rfl,
        fun hβ => ⟨hα, hβ⟩⟩⟩
  | conjEL α β => exact ⟨hP, fun h => h.1⟩
  | conjER α β => exact ⟨hP, fun h => h.2⟩
  | disjIL α β => exact ⟨hP, fun h => Or.inl h⟩
  | disjIR α β => exact ⟨hP, fun h => Or.inr h⟩
  | disjE α β γ =>
      have h1 := hc.subImp hF
      have h2 := hc.subImp h1.2
      refine ⟨hP, fun S1 => ⟨hc.ax1 (.disjE α β γ) h1.2 h1.1 S1.1 rfl, fun S2 =>
        ⟨hc.ax2 (.disjE α β γ) h2.2 h1.1 h2.1 S1.1 S2.1 rfl, fun hd => ?_⟩⟩⟩
      rcases hd with hα | hβ
      · exact S1.2 hα
      · exact S2.2 hβ
  | efq α =>
      have h1 := hc.subImp hF
      exact ⟨hP, fun hb => hc.slash_of_bot h1.1 hb α h1.2⟩

end SlashClosed

/-- Induction over a valid derivation whose lines all lie in a universe `U`. -/
theorem linesOK_induct_within {Γ : List IPCForm} (U : List IPCForm) (Q : IPCForm → Prop)
    (step : ∀ (prev : List IPCForm) (φ : IPCForm), (∀ x ∈ prev, x ∈ U) → φ ∈ U →
      (∀ x ∈ prev, Q x) → ipcSig.lineOK Γ prev φ = true → Q φ) :
    ∀ (L prev : List IPCForm), ipcSig.linesOK Γ prev L = true → (∀ x ∈ prev ++ L, x ∈ U) →
      (∀ x ∈ prev, Q x) → ∀ x ∈ prev ++ L, Q x
  | [], prev, _, _, hprev => by simpa using hprev
  | φ :: L, prev, h, hU, hprev => by
      rw [HilbertSig.linesOK, Bool.and_eq_true] at h
      have hφ : Q φ := step prev φ (fun x hx => hU x (List.mem_append_left _ hx))
        (hU φ (by simp)) hprev h.1
      have hall := linesOK_induct_within U Q step L (prev ++ [φ]) h.2
        (fun x hx => hU x (by simpa using hx)) (by
          intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hprev x hx
          · rw [List.mem_singleton.1 hx]; exact hφ)
      intro x hx
      exact hall x (by simpa using hx)

/-- **Generic slash soundness for membership-justified `IPC-Frege` lines.** If `P` satisfies the
closure conditions over `F`, every line of a valid derivation `L` from `Γ` is `P`-provable and
lies in `F`, and every hypothesis is slashed, then every line of `L` is slashed. -/
theorem slash_sound_lines {P F : IPCForm → Prop} (hc : SlashClosed P F) {Γ L : List IPCForm}
    (hv : ipcSig.Valid Γ L) (hP : ∀ x ∈ L, P x) (hF : ∀ x ∈ L, F x)
    (hΓ : ∀ γ ∈ Γ, Slash P γ) : ∀ x ∈ L, Slash P x := by
  have := linesOK_induct_within L (Slash P) (fun prev φ hpU hφU hprev hok => by
    rcases (ipcSig.lineOK_iff Γ prev φ).1 hok with h | h | ⟨ψ, h₁, h₂⟩
    · exact hΓ φ h
    · obtain ⟨a, rfl⟩ := (ipcSig_isAx_iff φ).1 h
      exact hc.slash_axiom a (hF _ hφU) (hP _ hφU)
    · exact (hprev _ h₂).2 (hprev ψ h₁)) L [] hv (by simp)
    (fun _ h => absurd h List.not_mem_nil)
  intro x hx
  exact this x (by simpa using hx)

/-! ### The Kleene–Aczel Slash for Full `IPC-Frege` Provability -/

/-- Provability is closed under modus ponens. -/
theorem provable_mp {Γ : List IPCForm} {X Y : IPCForm} (h₁ : ipcSig.Provable Γ X)
    (h₂ : ipcSig.Provable Γ (X.imp Y)) : ipcSig.Provable Γ Y := by
  obtain ⟨L₁, v₁, m₁⟩ := h₁
  obtain ⟨L₂, v₂, m₂⟩ := h₂
  refine ⟨L₁ ++ L₂ ++ [Y], ipcSig.valid_snoc (ipcSig.valid_append v₁ v₂) ?_, by simp⟩
  exact ipcSig.lineOK_mp Γ (ψ := X) (by simp [m₁]) (by simp [m₂])

/-- Provability is closed under one-premise axiom applications. -/
theorem provable_ax1 {Γ : List IPCForm} {X Y : IPCForm} (a : IPCAxiom) (h : ipcSig.Provable Γ X)
    (ha : a.formula = X.imp Y) : ipcSig.Provable Γ Y := by
  have hv : ipcSig.Valid Γ [a.formula] := ipcSig.valid_snoc (ipcSig.valid_nil Γ) (lineOK_axf Γ [] a)
  rw [ha] at hv
  exact provable_mp h ⟨[X.imp Y], hv, by simp⟩

/-- Provability is closed under two-premise axiom applications. -/
theorem provable_ax2 {Γ : List IPCForm} {X X' Y : IPCForm} (a : IPCAxiom)
    (h : ipcSig.Provable Γ X) (h' : ipcSig.Provable Γ X') (ha : a.formula = X.imp (X'.imp Y)) :
    ipcSig.Provable Γ Y :=
  provable_mp h' (provable_ax1 a h ha)

/-- `IPC-Frege` provability satisfies the slash closure conditions over all formulas. -/
theorem provable_slashClosed (Γ : List IPCForm) :
    SlashClosed (ipcSig.Provable Γ) (fun _ => True) where
  subImp := fun _ => ⟨trivial, trivial⟩
  subConj := fun _ => ⟨trivial, trivial⟩
  subDisj := fun _ => ⟨trivial, trivial⟩
  mp := fun _ _ h₁ h₂ => provable_mp h₁ h₂
  ax1 := fun a _ _ h ha => provable_ax1 a h ha
  ax2 := fun a _ _ _ h h' ha => provable_ax2 a h h' ha

/-- The Kleene–Aczel slash `Γ | A` for `IPC-Frege`. -/
def KleeneSlash (Γ : List IPCForm) (A : IPCForm) : Prop :=
  Slash (ipcSig.Provable Γ) A

/-- **Kleene-slash soundness for `IPC-Frege` under Harrop hypotheses**: if every member of `Γ` is
a Harrop formula and `IPC-Frege ⊢ Γ → A`, then `Γ | A`. -/
theorem kleene_slash_sound_ipcFrege {Γ : List IPCForm} {A : IPCForm}
    (hΓ : ∀ γ ∈ Γ, IsHarrop γ = true) (π : IPCFrege Γ A) : KleeneSlash Γ A := by
  have hc := provable_slashClosed Γ
  have hv := ipcFrege_run_valid π
  have hhyp : ∀ γ ∈ Γ, Slash (ipcSig.Provable Γ) γ := by
    intro γ hγ
    refine hc.slash_harrop γ (hΓ γ hγ) trivial ⟨[γ], ?_, by simp⟩
    exact ipcSig.valid_snoc (ipcSig.valid_nil Γ) (ipcSig.lineOK_hyp [] hγ)
  exact slash_sound_lines hc hv.1 (fun x hx => ⟨_, hv.1, hx⟩) (fun _ _ => trivial) hhyp A hv.2.1

/-- **Harrop's disjunction property for `IPC-Frege`** (non-feasible form): a derivation of
`A ∨ B` from Harrop hypotheses yields a derivation of `A` or of `B`. The feasible version with
polynomial-size output is `PNP.BussMintsLocalSearchDPAlgorithm.bussMints_harrop_fdp`. -/
theorem ipcFrege_harrop_disjunction_property {Γ : List IPCForm} {A B : IPCForm}
    (hΓ : ∀ γ ∈ Γ, IsHarrop γ = true) (π : IPCFrege Γ (.disj A B)) :
    Nonempty (IPCFrege Γ A) ∨ Nonempty (IPCFrege Γ B) := by
  have hc := provable_slashClosed Γ
  rcases kleene_slash_sound_ipcFrege hΓ π with h | h
  · exact Or.inl ((provable_iff_nonempty_ipcFrege Γ A).1 (hc.slash_to_P A trivial h))
  · exact Or.inr ((provable_iff_nonempty_ipcFrege Γ B).1 (hc.slash_to_P B trivial h))

/-- Derivations of `⊥` from no hypotheses do not exist, by Kripke soundness. -/
theorem ipcFrege_consistent (π : IPCFrege [] .bot) : False :=
  ipcFrege_sound π (KripkeModel.singleton (fun _ => false)) () (fun _ h => absurd h List.not_mem_nil)

end PNP.IntuitionisticSequentLJ
