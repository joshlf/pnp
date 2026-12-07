/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Propositional Dynamic Logic (PDL): Syntax, Kripke Semantics & Bisimulation

This module formalizes the core syntax and standard Kripke relational semantics of
**Propositional Dynamic Logic (`PDL`)** as introduced by Michael J. Fischer and
Richard E. Ladner (*Propositional dynamic logic of regular programs*, JCSS 18(2):194–211,
1979, `doi:10.1016/0022-0000(79)90046-1`), building on Vaughan Pratt's dynamic logic (1976)
and Krister Segerberg's axiomatization (1977).

## Main Definitions

- `PDLForm` and `PDLProg`: mutually inductive abstract syntax of PDL formulas (`ff`, `atom p`,
  `imp φ ψ`, `box α φ`) and regular programs (`prog a`, `seq α β`, `choice α β`, `star α`,
  `test φ`), with derived connectives `tt`, `neg`, `and`, `or`, `iff`, `dia`, and iterated
  program execution `progPow`.
- `formSize` and `progSize`: structural size measures for formulas and programs.
- `PDLModel`: standard Kripke relational models `(W, V, R)` with atomic proposition valuation
  `V : ℕ → W → Prop` and atomic program transition relations `R : ℕ → W → W → Prop`.
- `pdlSat` and `pdlRel`: mutually defined formula satisfaction `M, w ⊨ φ` and regular-program
  accessibility relation `M ⊨ u —α→ v`, where `star α` is the exact reflexive-transitive
  closure `Relation.ReflTransGen` and `test φ` is the diagonal guarded by `pdlSat M u φ`.
- `PDLValid`, `PDLSat`, and `PDLSetSat`: semantic validity, satisfiability, and set
  satisfiability across all Kripke models (in `Type`).
- `PDLBisimulation`: standard modal/dynamic bisimulation between two Kripke models.

## Main Theorems

- All Segerberg semantic validities: `pdl_valid_K`, `pdl_valid_seq`, `pdl_valid_choice`,
  `pdl_valid_test`, `pdl_valid_mix`, and the **Segerberg Induction Validity** `pdl_valid_ind`
  (`φ ∧ [α*](φ → [α]φ) → [α*]φ`), together with soundness of modus ponens and necessitation.
- `pdl_bisimulation_invariance`: PDL formulas and regular programs are invariant under
  bisimulations (forward/backward forth-and-back lifting across all regular program constructs,
  including `star` and `test`).

## Prior Art & Attribution

Propositional Dynamic Logic grew out of Pratt (1976), Segerberg (1977), Fischer & Ladner
(1979), Kozen & Parikh (1981), and the textbook monograph by Harel, Kozen, and Tiuryn (2000).
Prior interactive-theorem-prover developments include Doczkal & Smolka's Coq formalization of
PDL completeness and decidability, Gattinger's Lean 4 `pdl` project, and the modal Kripke
semantics library in `FormalizedFormalLogic/Foundation`. This development is self-contained
for direct integration with the repository's automata, proof-theory, and complexity modules.
-/

namespace PNP.FL79PDLSyntaxKripkeCore

mutual
  /-- Formulas of Propositional Dynamic Logic (`PDL`), mutually inductive with regular
  programs `PDLProg`. Primitive connectives are falsity `ff`, propositional atoms `atom p`,
  implication `imp φ ψ`, and dynamic necessity `box α φ` (`[α]φ`). -/
  inductive PDLForm : Type
    | ff : PDLForm
    | atom : ℕ → PDLForm
    | imp : PDLForm → PDLForm → PDLForm
    | box : PDLProg → PDLForm → PDLForm
    deriving DecidableEq, Repr

  /-- Regular programs of Propositional Dynamic Logic (`PDL`): atomic programs `prog a`,
  sequential composition `seq α β` (`α; β`), nondeterministic choice `choice α β` (`α ∪ β`),
  Kleene iteration `star α` (`α*`), and formula tests `test φ` (`?φ`). -/
  inductive PDLProg : Type
    | prog : ℕ → PDLProg
    | seq : PDLProg → PDLProg → PDLProg
    | choice : PDLProg → PDLProg → PDLProg
    | star : PDLProg → PDLProg
    | test : PDLForm → PDLProg
    deriving DecidableEq, Repr
end

namespace PDLForm

/-- Derived logical truth `⊤ := ⊥ → ⊥`. -/
def tt : PDLForm := .imp .ff .ff

/-- Derived negation `¬φ := φ → ⊥`. -/
def neg (φ : PDLForm) : PDLForm := .imp φ .ff

/-- Derived conjunction `φ ∧ ψ := ¬(φ → ¬ψ)`. -/
def and (φ ψ : PDLForm) : PDLForm := neg (.imp φ (neg ψ))

/-- Derived disjunction `φ ∨ ψ := ¬φ → ψ`. -/
def or (φ ψ : PDLForm) : PDLForm := .imp (neg φ) ψ

/-- Derived biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : PDLForm) : PDLForm := and (.imp φ ψ) (.imp ψ φ)

/-- Derived dynamic possibility `⟨α⟩φ := ¬[α]¬φ`. -/
def dia (α : PDLProg) (φ : PDLForm) : PDLForm := neg (.box α (neg φ))

/-- Finite conjunction of a list of PDL formulas, with empty conjunction `⊤`. -/
def bigAnd : List PDLForm → PDLForm
  | [] => tt
  | φ :: rest => and φ (bigAnd rest)

/-- Finite disjunction of a list of PDL formulas, with empty disjunction `⊥`. -/
def bigOr : List PDLForm → PDLForm
  | [] => .ff
  | φ :: rest => or φ (bigOr rest)

end PDLForm

namespace PDLProg

/-- Identity (skip) program `skip := ?⊤`. -/
def skip : PDLProg := .test PDLForm.tt

/-- Diverging (fail) program `fail := ?⊥`. -/
def fail : PDLProg := .test .ff

/-- `n`-fold sequential iteration `α^n` of a regular program (`α^0 = ?⊤`, `α^{n+1} = α; α^n`). -/
def pow (α : PDLProg) : ℕ → PDLProg
  | 0 => skip
  | n + 1 => .seq α (pow α n)

end PDLProg

mutual
  /-- Structural size of a PDL formula (counting every formula and program AST constructor). -/
  def formSize : PDLForm → ℕ
    | .ff => 1
    | .atom _ => 1
    | .imp φ ψ => 1 + formSize φ + formSize ψ
    | .box α φ => 1 + progSize α + formSize φ

  /-- Structural size of a PDL regular program. -/
  def progSize : PDLProg → ℕ
    | .prog _ => 1
    | .seq α β => 1 + progSize α + progSize β
    | .choice α β => 1 + progSize α + progSize β
    | .star α => 1 + progSize α
    | .test φ => 1 + formSize φ
end

/-- Every PDL formula has strictly positive structural size (`1 ≤ formSize φ`). -/
theorem formSize_pos (φ : PDLForm) : 1 ≤ formSize φ := by
  cases φ <;> simp [formSize] <;> omega

/-- Every PDL regular program has strictly positive structural size (`1 ≤ progSize α`). -/
theorem progSize_pos (α : PDLProg) : 1 ≤ progSize α := by
  cases α <;> simp [progSize] <;> omega

/-- A standard Kripke relational model for Propositional Dynamic Logic over a state space `W`.
`val p w` assigns atomic propositions and `rel a u v` assigns atomic program transitions. -/
structure PDLModel (W : Type) where
  -- Valuation assigning to each propositional atom `p : ℕ` the set of states where `p` holds.
  val : ℕ → W → Prop
  -- Transition relation assigning to each atomic program `a : ℕ` a binary relation on `W`.
  rel : ℕ → W → W → Prop

/-- Mutually defined Kripke semantics: formula satisfaction `pdlSat M w φ` (`M, w ⊨ φ`) and
program accessibility `pdlRel M α u v` (`(u, v) ∈ R_M(α)`). We define `pdlSat` and `pdlRel`
by well-founded recursion on `formSize` / `progSize` so `Relation.ReflTransGen` can be used
directly in the `star` clause without positivity restrictions. -/
def pdlEval {W : Type} (M : PDLModel W) :
    (s : PDLForm ⊕ PDLProg) → (Sum.elim (fun _ => W → Prop) (fun _ => W → W → Prop) s)
  | .inl .ff => fun _ => False
  | .inl (.atom p) => fun w => M.val p w
  | .inl (.imp φ ψ) => fun w => pdlEval M (.inl φ) w → pdlEval M (.inl ψ) w
  | .inl (.box α φ) => fun w => ∀ v, pdlEval M (.inr α) w v → pdlEval M (.inl φ) v
  | .inr (.prog a) => fun u v => M.rel a u v
  | .inr (.seq α β) => fun u v => ∃ x, pdlEval M (.inr α) u x ∧ pdlEval M (.inr β) x v
  | .inr (.choice α β) => fun u v => pdlEval M (.inr α) u v ∨ pdlEval M (.inr β) u v
  | .inr (.star α) => fun u v => Relation.ReflTransGen (pdlEval M (.inr α)) u v
  | .inr (.test φ) => fun u v => u = v ∧ pdlEval M (.inl φ) u
termination_by s => Sum.elim formSize progSize s
decreasing_by
  all_goals simp [formSize, progSize] <;> omega

/-- Formula satisfaction `M, w ⊨ φ` in a Kripke model `M`. -/
def pdlSat {W : Type} (M : PDLModel W) (w : W) (φ : PDLForm) : Prop :=
  pdlEval M (.inl φ) w

/-- Regular program accessibility relation `(u, v) ∈ R_M(α)` in a Kripke model `M`. -/
def pdlRel {W : Type} (M : PDLModel W) (α : PDLProg) (u v : W) : Prop :=
  pdlEval M (.inr α) u v

/-- Satisfaction equation for falsity `⊥`. -/
@[simp] theorem pdlSat_ff {W : Type} (M : PDLModel W) (w : W) :
    pdlSat M w .ff ↔ False := by
  simp [pdlSat, pdlEval]

/-- Satisfaction equation for propositional atoms. -/
@[simp] theorem pdlSat_atom {W : Type} (M : PDLModel W) (w : W) (p : ℕ) :
    pdlSat M w (.atom p) ↔ M.val p w := by
  simp [pdlSat, pdlEval]

/-- Satisfaction equation for implication `φ → ψ`. -/
@[simp] theorem pdlSat_imp {W : Type} (M : PDLModel W) (w : W) (φ ψ : PDLForm) :
    pdlSat M w (.imp φ ψ) ↔ (pdlSat M w φ → pdlSat M w ψ) := by
  simp [pdlSat, pdlEval]

/-- Satisfaction equation for dynamic necessity `[α]φ`. -/
@[simp] theorem pdlSat_box {W : Type} (M : PDLModel W) (w : W) (α : PDLProg) (φ : PDLForm) :
    pdlSat M w (.box α φ) ↔ ∀ v, pdlRel M α w v → pdlSat M v φ := by
  simp [pdlSat, pdlRel, pdlEval]

/-- Transition equation for atomic programs. -/
@[simp] theorem pdlRel_prog {W : Type} (M : PDLModel W) (a : ℕ) (u v : W) :
    pdlRel M (.prog a) u v ↔ M.rel a u v := by
  simp [pdlRel, pdlEval]

/-- Transition equation for sequential composition `α; β`. -/
@[simp] theorem pdlRel_seq {W : Type} (M : PDLModel W) (α β : PDLProg) (u v : W) :
    pdlRel M (.seq α β) u v ↔ ∃ x, pdlRel M α u x ∧ pdlRel M β x v := by
  simp [pdlRel, pdlEval]

/-- Transition equation for nondeterministic choice `α ∪ β`. -/
@[simp] theorem pdlRel_choice {W : Type} (M : PDLModel W) (α β : PDLProg) (u v : W) :
    pdlRel M (.choice α β) u v ↔ pdlRel M α u v ∨ pdlRel M β u v := by
  simp [pdlRel, pdlEval]

/-- Transition equation for Kleene star `α*` (exact reflexive-transitive closure). -/
@[simp] theorem pdlRel_star {W : Type} (M : PDLModel W) (α : PDLProg) (u v : W) :
    pdlRel M (.star α) u v ↔ Relation.ReflTransGen (pdlRel M α) u v := by
  unfold pdlRel
  rw [pdlEval]

/-- Transition equation for formula test `?φ`. -/
@[simp] theorem pdlRel_test {W : Type} (M : PDLModel W) (φ : PDLForm) (u v : W) :
    pdlRel M (.test φ) u v ↔ u = v ∧ pdlSat M u φ := by
  simp [pdlRel, pdlSat, pdlEval]

/-- Satisfaction equation for derived truth `⊤`. -/
@[simp] theorem pdlSat_tt {W : Type} (M : PDLModel W) (w : W) :
    pdlSat M w PDLForm.tt ↔ True := by
  simp [PDLForm.tt]

/-- Satisfaction equation for derived negation `¬φ`. -/
@[simp] theorem pdlSat_neg {W : Type} (M : PDLModel W) (w : W) (φ : PDLForm) :
    pdlSat M w (PDLForm.neg φ) ↔ ¬ pdlSat M w φ := by
  simp [PDLForm.neg]

/-- Satisfaction equation for derived conjunction `φ ∧ ψ`. -/
@[simp] theorem pdlSat_and {W : Type} (M : PDLModel W) (w : W) (φ ψ : PDLForm) :
    pdlSat M w (PDLForm.and φ ψ) ↔ pdlSat M w φ ∧ pdlSat M w ψ := by
  simp only [PDLForm.and, pdlSat_neg, pdlSat_imp]
  tauto

/-- Satisfaction equation for derived disjunction `φ ∨ ψ`. -/
@[simp] theorem pdlSat_or {W : Type} (M : PDLModel W) (w : W) (φ ψ : PDLForm) :
    pdlSat M w (PDLForm.or φ ψ) ↔ pdlSat M w φ ∨ pdlSat M w ψ := by
  simp only [PDLForm.or, pdlSat_imp, pdlSat_neg]
  tauto

/-- Satisfaction equation for derived biconditional `φ ↔ ψ`. -/
@[simp] theorem pdlSat_iff {W : Type} (M : PDLModel W) (w : W) (φ ψ : PDLForm) :
    pdlSat M w (PDLForm.iff φ ψ) ↔ (pdlSat M w φ ↔ pdlSat M w ψ) := by
  simp only [PDLForm.iff, pdlSat_and, pdlSat_imp]
  tauto

/-- Satisfaction equation for derived dynamic possibility `⟨α⟩φ`. -/
@[simp] theorem pdlSat_dia {W : Type} (M : PDLModel W) (w : W) (α : PDLProg) (φ : PDLForm) :
    pdlSat M w (PDLForm.dia α φ) ↔ ∃ v, pdlRel M α w v ∧ pdlSat M v φ := by
  simp only [PDLForm.dia, pdlSat_neg, pdlSat_box]
  push Not
  rfl

/-- Satisfaction equation for finite list conjunction `bigAnd`. -/
@[simp] theorem pdlSat_bigAnd {W : Type} (M : PDLModel W) (w : W) (L : List PDLForm) :
    pdlSat M w (PDLForm.bigAnd L) ↔ ∀ φ ∈ L, pdlSat M w φ := by
  induction L with
  | nil => simp [PDLForm.bigAnd]
  | cons φ rest ih =>
    simp only [PDLForm.bigAnd, pdlSat_and, ih, List.mem_cons]
    constructor
    · rintro ⟨hφ, hrest⟩ ψ (rfl | hmem)
      · exact hφ
      · exact hrest ψ hmem
    · intro h
      exact ⟨h φ (Or.inl rfl), fun ψ hmem => h ψ (Or.inr hmem)⟩

/-- Satisfaction equation for finite list disjunction `bigOr`. -/
@[simp] theorem pdlSat_bigOr {W : Type} (M : PDLModel W) (w : W) (L : List PDLForm) :
    pdlSat M w (PDLForm.bigOr L) ↔ ∃ φ ∈ L, pdlSat M w φ := by
  induction L with
  | nil => simp [PDLForm.bigOr]
  | cons φ rest ih =>
    simp only [PDLForm.bigOr, pdlSat_or, ih, List.mem_cons]
    constructor
    · rintro (hφ | ⟨ψ, hmem, hψ⟩)
      · exact ⟨φ, Or.inl rfl, hφ⟩
      · exact ⟨ψ, Or.inr hmem, hψ⟩
    · rintro ⟨ψ, rfl | hmem, hψ⟩
      · exact Or.inl hψ
      · exact Or.inr ⟨ψ, hmem, hψ⟩

/-- Transition equation for `skip := ?⊤`. -/
@[simp] theorem pdlRel_skip {W : Type} (M : PDLModel W) (u v : W) :
    pdlRel M PDLProg.skip u v ↔ u = v := by
  simp [PDLProg.skip]

/-- Transition equation for `fail := ?⊥`. -/
@[simp] theorem pdlRel_fail {W : Type} (M : PDLModel W) (u v : W) :
    pdlRel M PDLProg.fail u v ↔ False := by
  simp [PDLProg.fail]

/-- Exact characterization of `star α` as union of finite powers `α^n` (`n : ℕ`). -/
theorem pdlRel_star_iff_exists_pow {W : Type} (M : PDLModel W) (α : PDLProg) (u v : W) :
    pdlRel M (.star α) u v ↔ ∃ n : ℕ, pdlRel M (PDLProg.pow α n) u v := by
  rw [pdlRel_star]
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, by simp [PDLProg.pow]⟩
    | head hstep _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, by rw [PDLProg.pow, pdlRel_seq]; exact ⟨_, hstep, hn⟩⟩
  · rintro ⟨n, hn⟩
    induction n generalizing u with
    | zero =>
      simp only [PDLProg.pow, pdlRel_skip] at hn
      subst hn
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [PDLProg.pow, pdlRel_seq] at hn
      rcases hn with ⟨x, hux, hxv⟩
      exact Relation.ReflTransGen.head hux (ih x hxv)

/-- A PDL formula is semantically valid (`PDLValid φ`) if it holds at every state of every
Kripke model (over any `Type`). -/
def PDLValid (φ : PDLForm) : Prop :=
  ∀ (W : Type) (M : PDLModel W) (w : W), pdlSat M w φ

/-- A PDL formula is semantically satisfiable (`PDLSat φ`) if it holds at some state of some
Kripke model. -/
def PDLSat (φ : PDLForm) : Prop :=
  ∃ (W : Type) (M : PDLModel W) (w : W), pdlSat M w φ

/-- A set of PDL formulas `Γ` is simultaneously satisfiable (`PDLSetSat Γ`) if some state of
some Kripke model satisfies every formula in `Γ`. -/
def PDLSetSat (Γ : Set PDLForm) : Prop :=
  ∃ (W : Type) (M : PDLModel W) (w : W), ∀ φ ∈ Γ, pdlSat M w φ

/-- Validity of `φ` is equivalent to unsatisfiability of `¬φ`. -/
theorem pdlValid_iff_not_sat_neg (φ : PDLForm) :
    PDLValid φ ↔ ¬ PDLSat (PDLForm.neg φ) := by
  simp only [PDLValid, PDLSat, pdlSat_neg]
  constructor
  · rintro h ⟨W, M, w, hnw⟩
    exact hnw (h W M w)
  · intro h W M w
    by_contra hnw
    exact h ⟨W, M, w, hnw⟩

/-- Satisfiability of `φ` is equivalent to non-validity of `¬φ`. -/
theorem pdlSat_iff_not_valid_neg (φ : PDLForm) :
    PDLSat φ ↔ ¬ PDLValid (PDLForm.neg φ) := by
  simp only [PDLValid, PDLSat, pdlSat_neg]
  push Not
  rfl

/-! ## Segerberg Semantic Validities -/

/-- Semantic soundness of propositional K-axiom `φ → ψ → φ`. -/
theorem pdl_valid_prop_k (φ ψ : PDLForm) :
    PDLValid (.imp φ (.imp ψ φ)) := by
  intro W M w
  simp only [pdlSat_imp]
  intro hφ _; exact hφ

/-- Semantic soundness of propositional S-axiom `(φ → ψ → χ) → (φ → ψ) → φ → χ`. -/
theorem pdl_valid_prop_s (φ ψ χ : PDLForm) :
    PDLValid (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))) := by
  intro W M w
  simp only [pdlSat_imp]
  intro h1 h2 hφ; exact h1 hφ (h2 hφ)

/-- Semantic soundness of classical double-negation elimination `((φ → ⊥) → ⊥) → φ`. -/
theorem pdl_valid_prop_dne (φ : PDLForm) :
    PDLValid (.imp (PDLForm.neg (PDLForm.neg φ)) φ) := by
  intro W M w
  simp only [pdlSat_imp, pdlSat_neg]
  intro h
  by_contra hφ
  exact h hφ

/-- Semantic validity of modal distribution axiom `K`: `[α](φ → ψ) → [α]φ → [α]ψ`. -/
theorem pdl_valid_K (α : PDLProg) (φ ψ : PDLForm) :
    PDLValid (.imp (.box α (.imp φ ψ)) (.imp (.box α φ) (.box α ψ))) := by
  intro W M w
  simp only [pdlSat_imp, pdlSat_box]
  intro h1 h2 v huv
  exact h1 v huv (h2 v huv)

/-- Semantic validity of sequential composition axiom: `[α; β]φ ↔ [α][β]φ`. -/
theorem pdl_valid_seq (α β : PDLProg) (φ : PDLForm) :
    PDLValid (PDLForm.iff (.box (.seq α β) φ) (.box α (.box β φ))) := by
  intro W M w
  simp only [pdlSat_iff, pdlSat_box, pdlRel_seq]
  constructor
  · intro h x hwx v hxv
    exact h v ⟨x, hwx, hxv⟩
  · rintro h v ⟨x, hwx, hxv⟩
    exact h x hwx v hxv

/-- Semantic validity of nondeterministic choice axiom: `[α ∪ β]φ ↔ [α]φ ∧ [β]φ`. -/
theorem pdl_valid_choice (α β : PDLProg) (φ : PDLForm) :
    PDLValid (PDLForm.iff (.box (.choice α β) φ) (PDLForm.and (.box α φ) (.box β φ))) := by
  intro W M w
  simp only [pdlSat_iff, pdlSat_and, pdlSat_box, pdlRel_choice]
  constructor
  · intro h
    exact ⟨fun v hα => h v (Or.inl hα), fun v hβ => h v (Or.inr hβ)⟩
  · rintro ⟨hα, hβ⟩ v (h | h)
    · exact hα v h
    · exact hβ v h

/-- Semantic validity of test axiom: `[?ψ]φ ↔ (ψ → φ)`. -/
theorem pdl_valid_test (ψ φ : PDLForm) :
    PDLValid (PDLForm.iff (.box (.test ψ) φ) (.imp ψ φ)) := by
  intro W M w
  simp only [pdlSat_iff, pdlSat_box, pdlSat_imp, pdlRel_test]
  constructor
  · intro h hψ
    exact h w ⟨rfl, hψ⟩
  · rintro h v ⟨rfl, hψ⟩
    exact h hψ

/-- Semantic validity of the Kleene star mix (unfolding) axiom: `[α*]φ ↔ φ ∧ [α][α*]φ`. -/
theorem pdl_valid_mix (α : PDLProg) (φ : PDLForm) :
    PDLValid (PDLForm.iff (.box (.star α) φ) (PDLForm.and φ (.box α (.box (.star α) φ)))) := by
  intro W M w
  simp only [pdlSat_iff, pdlSat_and, pdlSat_box, pdlRel_star]
  constructor
  · intro h
    refine ⟨h w Relation.ReflTransGen.refl, fun x hwx v hxv => ?_⟩
    exact h v (Relation.ReflTransGen.head hwx hxv)
  · rintro ⟨hφ, hstep⟩ v hwv
    cases hwv using Relation.ReflTransGen.head_induction_on with
    | refl => exact hφ
    | head hwx hxv => exact hstep _ hwx v hxv

/-- Semantic validity of **Segerberg's Induction Axiom**: `φ ∧ [α*](φ → [α]φ) → [α*]φ`. -/
theorem pdl_valid_ind (α : PDLProg) (φ : PDLForm) :
    PDLValid (.imp (PDLForm.and φ (.box (.star α) (.imp φ (.box α φ)))) (.box (.star α) φ)) := by
  intro W M w
  simp only [pdlSat_imp, pdlSat_and, pdlSat_box, pdlRel_star]
  rintro ⟨hφ, hinv⟩ v hwv
  induction hwv with
  | refl => exact hφ
  | @tail b c hwb hbc ih =>
    exact hinv b hwb ih c hbc

/-- Semantic soundness of modus ponens. -/
theorem pdl_valid_mp {φ ψ : PDLForm} (h1 : PDLValid (.imp φ ψ)) (h2 : PDLValid φ) :
    PDLValid ψ := by
  intro W M w
  exact (pdlSat_imp M w φ ψ).mp (h1 W M w) (h2 W M w)

/-- Semantic soundness of dynamic necessitation (`⊨ φ ⇒ ⊨ [α]φ`). -/
theorem pdl_valid_nec {φ : PDLForm} (α : PDLProg) (h : PDLValid φ) :
    PDLValid (.box α φ) := by
  intro W M w
  rw [pdlSat_box]
  intro v _
  exact h W M v

/-! ## Bisimulation Invariance of PDL -/

/-- A bisimulation between two PDL Kripke models `M₁` and `M₂` preserves all atomic valuations
(`atom_iff`) and satisfies the forth (`forth`) and back (`back`) conditions for every atomic
program. -/
structure PDLBisimulation {W₁ W₂ : Type} (M₁ : PDLModel W₁) (M₂ : PDLModel W₂)
    (Z : W₁ → W₂ → Prop) : Prop where
  -- Atomic propositions agree at bisimilar states.
  atom_iff : ∀ {w₁ w₂}, Z w₁ w₂ → ∀ p, M₁.val p w₁ ↔ M₂.val p w₂
  -- Forth condition for every atomic program.
  forth : ∀ {w₁ w₂ v₁}, Z w₁ w₂ → ∀ a, M₁.rel a w₁ v₁ → ∃ v₂, M₂.rel a w₂ v₂ ∧ Z v₁ v₂
  -- Back condition for every atomic program.
  back : ∀ {w₁ w₂ v₂}, Z w₁ w₂ → ∀ a, M₂.rel a w₂ v₂ → ∃ v₁, M₁.rel a w₁ v₁ ∧ Z v₁ v₂

/-- Combined invariance statement for mutually recursive induction over `PDLForm ⊕ PDLProg`. -/
private def bisimProp {W₁ W₂ : Type} (M₁ : PDLModel W₁) (M₂ : PDLModel W₂)
    (Z : W₁ → W₂ → Prop) : PDLForm ⊕ PDLProg → Prop
  | .inl φ => ∀ w₁ w₂, Z w₁ w₂ → (pdlSat M₁ w₁ φ ↔ pdlSat M₂ w₂ φ)
  | .inr α =>
      (∀ w₁ w₂ v₁, Z w₁ w₂ → pdlRel M₁ α w₁ v₁ → ∃ v₂, pdlRel M₂ α w₂ v₂ ∧ Z v₁ v₂) ∧
      (∀ w₁ w₂ v₂, Z w₁ w₂ → pdlRel M₂ α w₂ v₂ → ∃ v₁, pdlRel M₁ α w₁ v₁ ∧ Z v₁ v₂)

/-- Internal well-founded proof of mutual bisimulation invariance across all PDL formulas and
regular programs. -/
private theorem pdl_bisim_mutual {W₁ W₂ : Type} {M₁ : PDLModel W₁} {M₂ : PDLModel W₂}
    {Z : W₁ → W₂ → Prop} (hZ : PDLBisimulation M₁ M₂ Z) :
    ∀ s : PDLForm ⊕ PDLProg, bisimProp M₁ M₂ Z s
  | .inl .ff => by
    intro w₁ w₂ _; simp
  | .inl (.atom p) => by
    intro w₁ w₂ h; simp [hZ.atom_iff h p]
  | .inl (.imp φ ψ) => by
    have ihφ := pdl_bisim_mutual hZ (.inl φ)
    have ihψ := pdl_bisim_mutual hZ (.inl ψ)
    intro w₁ w₂ h
    simp only [pdlSat_imp, ihφ w₁ w₂ h, ihψ w₁ w₂ h]
  | .inl (.box α φ) => by
    have ihα := pdl_bisim_mutual hZ (.inr α)
    have ihφ := pdl_bisim_mutual hZ (.inl φ)
    intro w₁ w₂ h
    simp only [pdlSat_box]
    constructor
    · intro h1 v₂ hrel₂
      rcases ihα.2 w₁ w₂ v₂ h hrel₂ with ⟨v₁, hrel₁, hv⟩
      exact (ihφ v₁ v₂ hv).mp (h1 v₁ hrel₁)
    · intro h2 v₁ hrel₁
      rcases ihα.1 w₁ w₂ v₁ h hrel₁ with ⟨v₂, hrel₂, hv⟩
      exact (ihφ v₁ v₂ hv).mpr (h2 v₂ hrel₂)
  | .inr (.prog a) => by
    refine ⟨fun w₁ w₂ v₁ h hrel => ?_, fun w₁ w₂ v₂ h hrel => ?_⟩
    · rcases hZ.forth h a ((pdlRel_prog M₁ a _ _).mp hrel) with ⟨v₂, hr₂, hv⟩
      exact ⟨v₂, (pdlRel_prog M₂ a _ _).mpr hr₂, hv⟩
    · rcases hZ.back h a ((pdlRel_prog M₂ a _ _).mp hrel) with ⟨v₁, hr₁, hv⟩
      exact ⟨v₁, (pdlRel_prog M₁ a _ _).mpr hr₁, hv⟩
  | .inr (.seq α β) => by
    have ihα := pdl_bisim_mutual hZ (.inr α)
    have ihβ := pdl_bisim_mutual hZ (.inr β)
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ v₁ h hrel
      rw [pdlRel_seq] at hrel
      rcases hrel with ⟨x₁, h1, h2⟩
      rcases ihα.1 w₁ w₂ x₁ h h1 with ⟨x₂, h1', hx⟩
      rcases ihβ.1 x₁ x₂ v₁ hx h2 with ⟨v₂, h2', hv⟩
      exact ⟨v₂, (pdlRel_seq M₂ α β w₂ v₂).mpr ⟨x₂, h1', h2'⟩, hv⟩
    · intro w₁ w₂ v₂ h hrel
      rw [pdlRel_seq] at hrel
      rcases hrel with ⟨x₂, h1, h2⟩
      rcases ihα.2 w₁ w₂ x₂ h h1 with ⟨x₁, h1', hx⟩
      rcases ihβ.2 x₁ x₂ v₂ hx h2 with ⟨v₁, h2', hv⟩
      exact ⟨v₁, (pdlRel_seq M₁ α β w₁ v₁).mpr ⟨x₁, h1', h2'⟩, hv⟩
  | .inr (.choice α β) => by
    have ihα := pdl_bisim_mutual hZ (.inr α)
    have ihβ := pdl_bisim_mutual hZ (.inr β)
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ v₁ h hrel
      rw [pdlRel_choice] at hrel
      rcases hrel with hα | hβ
      · rcases ihα.1 w₁ w₂ v₁ h hα with ⟨v₂, hr, hv⟩
        exact ⟨v₂, (pdlRel_choice M₂ α β w₂ v₂).mpr (Or.inl hr), hv⟩
      · rcases ihβ.1 w₁ w₂ v₁ h hβ with ⟨v₂, hr, hv⟩
        exact ⟨v₂, (pdlRel_choice M₂ α β w₂ v₂).mpr (Or.inr hr), hv⟩
    · intro w₁ w₂ v₂ h hrel
      rw [pdlRel_choice] at hrel
      rcases hrel with hα | hβ
      · rcases ihα.2 w₁ w₂ v₂ h hα with ⟨v₁, hr, hv⟩
        exact ⟨v₁, (pdlRel_choice M₁ α β w₁ v₁).mpr (Or.inl hr), hv⟩
      · rcases ihβ.2 w₁ w₂ v₂ h hβ with ⟨v₁, hr, hv⟩
        exact ⟨v₁, (pdlRel_choice M₁ α β w₁ v₁).mpr (Or.inr hr), hv⟩
  | .inr (.star α) => by
    have ihα := pdl_bisim_mutual hZ (.inr α)
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ v₁ h hrel
      rw [pdlRel_star] at hrel
      induction hrel generalizing w₂ with
      | refl => exact ⟨w₂, (pdlRel_star M₂ α w₂ w₂).mpr Relation.ReflTransGen.refl, h⟩
      | @tail b₁ c₁ _ hbc ih =>
        rcases ih w₂ h with ⟨b₂, hwb₂, hb⟩
        rcases ihα.1 b₁ b₂ c₁ hb hbc with ⟨c₂, hbc₂, hc⟩
        rw [pdlRel_star] at hwb₂
        exact ⟨c₂, (pdlRel_star M₂ α w₂ c₂).mpr (Relation.ReflTransGen.tail hwb₂ hbc₂), hc⟩
    · intro w₁ w₂ v₂ h hrel
      rw [pdlRel_star] at hrel
      induction hrel generalizing w₁ with
      | refl => exact ⟨w₁, (pdlRel_star M₁ α w₁ w₁).mpr Relation.ReflTransGen.refl, h⟩
      | @tail b₂ c₂ _ hbc ih =>
        rcases ih w₁ h with ⟨b₁, hwb₁, hb⟩
        rcases ihα.2 b₁ b₂ c₂ hb hbc with ⟨c₁, hbc₁, hc⟩
        rw [pdlRel_star] at hwb₁
        exact ⟨c₁, (pdlRel_star M₁ α w₁ c₁).mpr (Relation.ReflTransGen.tail hwb₁ hbc₁), hc⟩
  | .inr (.test φ) => by
    have ihφ := pdl_bisim_mutual hZ (.inl φ)
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ v₁ h hrel
      rw [pdlRel_test] at hrel
      rcases hrel with ⟨rfl, hφ⟩
      exact ⟨w₂, (pdlRel_test M₂ φ w₂ w₂).mpr ⟨rfl, (ihφ w₁ w₂ h).mp hφ⟩, h⟩
    · intro w₁ w₂ v₂ h hrel
      rw [pdlRel_test] at hrel
      rcases hrel with ⟨rfl, hφ⟩
      exact ⟨w₁, (pdlRel_test M₁ φ w₁ w₁).mpr ⟨rfl, (ihφ w₁ w₂ h).mpr hφ⟩, h⟩
termination_by s => Sum.elim formSize progSize s
decreasing_by
  all_goals simp [formSize, progSize] <;> omega

/-- **Bisimulation Invariance of PDL Formulas:** Bisimilar states satisfy the exact same PDL
formulas. -/
theorem pdl_bisimulation_invariance {W₁ W₂ : Type} {M₁ : PDLModel W₁} {M₂ : PDLModel W₂}
    {Z : W₁ → W₂ → Prop} (hZ : PDLBisimulation M₁ M₂ Z) {w₁ : W₁} {w₂ : W₂}
    (hw : Z w₁ w₂) (φ : PDLForm) :
    pdlSat M₁ w₁ φ ↔ pdlSat M₂ w₂ φ :=
  pdl_bisim_mutual hZ (.inl φ) w₁ w₂ hw

/-- **Bisimulation Lifting for Regular Programs:** Any atomic bisimulation lifts to forth and
back simulation for every compound regular program `α`. -/
theorem pdl_bisimulation_prog {W₁ W₂ : Type} {M₁ : PDLModel W₁} {M₂ : PDLModel W₂}
    {Z : W₁ → W₂ → Prop} (hZ : PDLBisimulation M₁ M₂ Z) (α : PDLProg) :
    (∀ {w₁ w₂ v₁}, Z w₁ w₂ → pdlRel M₁ α w₁ v₁ → ∃ v₂, pdlRel M₂ α w₂ v₂ ∧ Z v₁ v₂) ∧
    (∀ {w₁ w₂ v₂}, Z w₁ w₂ → pdlRel M₂ α w₂ v₂ → ∃ v₁, pdlRel M₁ α w₁ v₁ ∧ Z v₁ v₂) := by
  have h := pdl_bisim_mutual hZ (.inr α)
  exact ⟨fun hz hr => h.1 _ _ _ hz hr, fun hz hr => h.2 _ _ _ hz hr⟩

/-- **Model Isomorphism Invariance:** A bijection `e : W₁ ≃ W₂` preserving atomic valuations
and atomic program transitions preserves all PDL formula truth values. -/
theorem pdl_iso_invariance {W₁ W₂ : Type} (M₁ : PDLModel W₁) (M₂ : PDLModel W₂)
    (e : W₁ ≃ W₂)
    (hval : ∀ p w, M₁.val p w ↔ M₂.val p (e w))
    (hrel : ∀ a u v, M₁.rel a u v ↔ M₂.rel a (e u) (e v))
    (w : W₁) (φ : PDLForm) :
    pdlSat M₁ w φ ↔ pdlSat M₂ (e w) φ := by
  have hZ : PDLBisimulation M₁ M₂ (fun u v => e u = v) :=
    { atom_iff := by rintro u _ rfl p; exact hval p u
      forth := by rintro u _ v₁ rfl a h; exact ⟨e v₁, (hrel a u v₁).mp h, rfl⟩
      back := by
        rintro u _ v₂ rfl a h
        refine ⟨e.symm v₂, (hrel a u (e.symm v₂)).mpr ?_, e.apply_symm_apply v₂⟩
        simpa [e.apply_symm_apply] using h }
  exact pdl_bisimulation_invariance hZ rfl φ

end PNP.FL79PDLSyntaxKripkeCore
