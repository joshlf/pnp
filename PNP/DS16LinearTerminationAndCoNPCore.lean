/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PNP.DS16LinearRewritingMintermsCore
import PNP.OptimalProofSystems

/-!
# Linear Rewriting Termination (`O(n^4)`) and `coNP`-Completeness (Das–Straßburger 2016, Sections 4–6)

This module formalizes Sections 4 (Corollary 4.9), 5 (polynomial termination of every nontrivial
linear rewrite chain), and 6 (`coNP`-completeness, `O(n^2)` trivialisation, and conditional
non-existence of a complete linear rewriting system for propositional logic) of:

- Anupam Das and Lutz Straßburger, *On linear rewriting systems for Boolean logic and some
  applications to proof theory*, *LMCS* 12(4:9):1–27, 2016 (`doi:10.2168/LMCS-12(4:9)2016`,
  `arXiv:1610.08772`; conference version *RTA 2015*, `doi:10.4230/LIPIcs.RTA.2015.127`),
- companion trivialisation and supermix proofs from Anupam Das, *Rewriting with Linear Inferences
  in Propositional Logic*, *RTA 2013*, `doi:10.4230/LIPIcs.RTA.2013.158`.

## Main Components

1. **`ACU` / `ACU'` Equivalence and Corollary 4.9:**
   - Negation-free linear `KSForm` normalization `ksNormACU'` modulo `ACU'` and exact semantic
     characterization `ds16_cor4_9` (`∀ α, φ.eval α = ψ.eval α ↔ ACU'Eq φ ψ`).
2. **Triviality, Supermix Exponential Chains (`[DS16-E6]`), and Polynomial Termination (`[DS16-E4]`):**
   - `ds16_prop5_3`: `l ≤ 2^n` for any strictly increasing Boolean chain.
   - `ds16_E6_das13_def20_supermix_unsound` (refutation of the swapped `∨`/`∧` supermix in Das 2013
     Definition 20), `das13_thm23_supermix_msu_deriv` (concrete `CoSDeriv .ks` in pure `ACU + {s, m}`),
     and `ds16_ex5_5_exp_chain` (length `2^n - 1` trivial linear chain `Λ_n`).
   - `ds16_rem5_6_hereditary` and `ds16_rem5_6_eq5_2_witness` (globally trivial, locally nontrivial).
   - `ds16_prop5_7`, repaired `ds16_lem5_8` (`[DS16-E4]`: fixed `MAX(f_i)` and same-index coupling),
     `ds16_obs5_10`, `ds16_prop5_11`, `ds16_prop5_12`, repaired `ds16_lem5_13` (`[DS16-E4]`: full
     `e_∧ <`, `e_∧ =`, `e_∧ >` split plus `n = 8` `e_∧ = 5 → 5` nontrivial witness), and exact
     `ds16_thm5_9` (`l ≤ (n^2 - n + 1) * (n * (n - 1) / 2 + 1) - 1`, `n ≤ 1 ⇒ l = 0`).
3. **`coNP`-Completeness (`Prop. 6.1`, `[DS16-E6]`) and Conditional Non-Existence of Complete Linear
   TRSs (`Cor. 6.9`):**
   - `ds16_prop6_1_unSat` and `ds16_prop6_1_coSat` (`SATCertificate.PolyPrimrecReduces` from
     `unSatWord` and `coSatWord` to `linValidWord`, eliminating unipolar variables via dummy
     clauses `[DS16-E6]`).
   - `ds16_cor6_9_polyPrimrec`, `ds16_cor6_9_binaryMachine`, and
     `ds16_cor6_9_no_poly_complete_linear_trs` wired directly to `PNP.OptimalProofSystems`.
   - The `O(n^2)` `MSU` trivialisation (`ds16_lem6_3`, `[DS16-E5]`), Propositions 6.5–6.7, and
     Theorem 6.8 live in `PNP.DS16MedialCanonicityAndBoundsTheorem` alongside Section 7's cubic
     upgrade (`Cor. 7.7`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DS16LinearRewriting

open PNP.DeepInference
open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.OptimalProofSystems

/-! ## Section 1: Negation-Free Linear `KSForm`, `ACU` / `ACU'`, and DS16 Corollary 4.9 -/

/-- Predicate asserting that a `KSForm` contains no negative atoms (`KSForm.neg`). -/
def ksIsNegFree : KSForm → Prop
  | .tt | .ff | .pos _ => True
  | .neg _ => False
  | .and a b | .or a b => ksIsNegFree a ∧ ksIsNegFree b

/-- Finset of variable indices occurring in a `KSForm` (ignoring polarity). -/
def ksVarSet : KSForm → Finset Nat
  | .tt | .ff => ∅
  | .pos v | .neg v => {v}
  | .and a b | .or a b => ksVarSet a ∪ ksVarSet b

/-- Linearity of a `KSForm`: every variable occurs at most once. -/
def ksIsLinearForm : KSForm → Prop
  | .tt | .ff | .pos _ | .neg _ => True
  | .and a b | .or a b =>
      ksIsLinearForm a ∧ ksIsLinearForm b ∧ Disjoint (ksVarSet a) (ksVarSet b)

/-- `LTerm.toKSForm` is always negation-free. -/
theorem LTerm.ksIsNegFree_toKSForm : ∀ t : LTerm, ksIsNegFree t.toKSForm
  | .var _ => trivial
  | .and a b | .or a b => ⟨ksIsNegFree_toKSForm a, ksIsNegFree_toKSForm b⟩

/-- `ksVarSet` of `LTerm.toKSForm` equals `LTerm.vars`. -/
@[simp] theorem LTerm.ksVarSet_toKSForm : ∀ t : LTerm, ksVarSet t.toKSForm = t.vars
  | .var _ => rfl
  | .and a b | .or a b => by simp [toKSForm, ksVarSet, vars, ksVarSet_toKSForm a, ksVarSet_toKSForm b]

/-- `ksIsLinearForm` on `LTerm.toKSForm` coincides with `LTerm.IsLinear`. -/
theorem LTerm.ksIsLinearForm_toKSForm : ∀ t : LTerm, ksIsLinearForm t.toKSForm ↔ t.IsLinear
  | .var _ => Iff.rfl
  | .and a b | .or a b => by
      simp [toKSForm, ksIsLinearForm, IsLinear, ksIsLinearForm_toKSForm a, ksIsLinearForm_toKSForm b]

/-- Evaluation of `KSForm` depends only on variables in `ksVarSet`. -/
theorem ksEval_congr {α β : Nat → Bool} :
    ∀ {φ : KSForm}, (∀ v ∈ ksVarSet φ, α v = β v) → φ.eval α = φ.eval β
  | .tt, _ | .ff, _ => rfl
  | .pos v, h => h v (Finset.mem_singleton_self v)
  | .neg v, h => by simp [KSForm.eval, h v (Finset.mem_singleton_self v)]
  | .and a b, h | .or a b, h => by
      simp only [KSForm.eval]
      rw [ksEval_congr (fun v hv => h v (Finset.mem_union_left _ hv)),
          ksEval_congr (fun v hv => h v (Finset.mem_union_right _ hv))]

/-- Monotonicity of negation-free `KSForm` evaluation. -/
theorem ksEval_mono {α β : Nat → Bool} (h : ∀ v, α v = true → β v = true) :
    ∀ {φ : KSForm}, ksIsNegFree φ → φ.eval α = true → φ.eval β = true
  | .tt, _, _ => rfl
  | .ff, _, h0 => by cases h0
  | .pos v, _, hv => h v hv
  | .and a b, ⟨ha, hb⟩, hab => by
      simp only [KSForm.eval, Bool.and_eq_true] at hab ⊢
      exact ⟨ksEval_mono h ha hab.1, ksEval_mono h hb hab.2⟩
  | .or a b, ⟨ha, hb⟩, hab => by
      simp only [KSForm.eval, Bool.or_eq_true] at hab ⊢
      exact hab.imp (ksEval_mono h ha) (ksEval_mono h hb)

/-- `ACU` structural equivalence on `KSForm` (exact unit/AC fragment of `CoSLocalRule`). -/
inductive ACUEq : KSForm → KSForm → Prop where
  | refl (A : KSForm) : ACUEq A A
  | symm {A B : KSForm} : ACUEq A B → ACUEq B A
  | trans {A B C : KSForm} : ACUEq A B → ACUEq B C → ACUEq A C
  | andCong {A₁ A₂ B₁ B₂ : KSForm} : ACUEq A₁ A₂ → ACUEq B₁ B₂ → ACUEq (.and A₁ B₁) (.and A₂ B₂)
  | orCong {A₁ A₂ B₁ B₂ : KSForm} : ACUEq A₁ A₂ → ACUEq B₁ B₂ → ACUEq (.or A₁ B₁) (.or A₂ B₂)
  | andComm (A B : KSForm) : ACUEq (.and A B) (.and B A)
  | orComm (A B : KSForm) : ACUEq (.or A B) (.or B A)
  | andAssoc (A B C : KSForm) : ACUEq (.and (.and A B) C) (.and A (.and B C))
  | orAssoc (A B C : KSForm) : ACUEq (.or (.or A B) C) (.or A (.or B C))
  | andUnit (A : KSForm) : ACUEq (.and A .tt) A
  | orUnit (A : KSForm) : ACUEq (.or A .ff) A
  | ttOr : ACUEq (.or .tt .tt) .tt
  | ffAnd : ACUEq (.and .ff .ff) .ff

/-- `ACU'` structural equivalence on `KSForm`, extending `ACUEq` with the absorbing unit laws
`A ∨ ⊤ = ⊤` and `A ∧ ⊥ = ⊥`. -/
inductive ACU'Eq : KSForm → KSForm → Prop where
  | ofACU {A B : KSForm} : ACUEq A B → ACU'Eq A B
  | refl (A : KSForm) : ACU'Eq A A
  | symm {A B : KSForm} : ACU'Eq A B → ACU'Eq B A
  | trans {A B C : KSForm} : ACU'Eq A B → ACU'Eq B C → ACU'Eq A C
  | andCong {A₁ A₂ B₁ B₂ : KSForm} : ACU'Eq A₁ A₂ → ACU'Eq B₁ B₂ → ACU'Eq (.and A₁ B₁) (.and A₂ B₂)
  | orCong {A₁ A₂ B₁ B₂ : KSForm} : ACU'Eq A₁ A₂ → ACU'Eq B₁ B₂ → ACU'Eq (.or A₁ B₁) (.or A₂ B₂)
  | andZero (A : KSForm) : ACU'Eq (.and A .ff) .ff
  | orOne (A : KSForm) : ACU'Eq (.or A .tt) .tt

/-- Every `ACEq` equivalence lifts to `ACUEq` on `LTerm.toKSForm`. -/
theorem ACEq.toACUEq {s t : LTerm} (h : ACEq s t) : ACUEq s.toKSForm t.toKSForm := by
  induction h with
  | refl a => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | andCong _ _ ih₁ ih₂ => exact ih₁.andCong ih₂
  | orCong _ _ ih₁ ih₂ => exact ih₁.orCong ih₂
  | andComm a b => exact .andComm _ _
  | orComm a b => exact .orComm _ _
  | andAssoc a b c => exact .andAssoc _ _ _
  | orAssoc a b c => exact .orAssoc _ _ _

/-- `ACUEq` preserves Boolean evaluation identically. -/
theorem ACUEq.eval_eq {A B : KSForm} (h : ACUEq A B) (α : Nat → Bool) :
    A.eval α = B.eval α := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | andCong _ _ ih₁ ih₂ => simp [KSForm.eval, ih₁, ih₂]
  | orCong _ _ ih₁ ih₂ => simp [KSForm.eval, ih₁, ih₂]
  | andComm _ _ => simp [KSForm.eval, Bool.and_comm]
  | orComm _ _ => simp [KSForm.eval, Bool.or_comm]
  | andAssoc _ _ _ => simp [KSForm.eval, Bool.and_assoc]
  | orAssoc _ _ _ => simp [KSForm.eval, Bool.or_assoc]
  | andUnit _ => simp [KSForm.eval]
  | orUnit _ => simp [KSForm.eval]
  | ttOr => rfl
  | ffAnd => rfl

/-- `ACU'Eq` preserves Boolean evaluation identically. -/
theorem ACU'Eq.eval_eq {A B : KSForm} (h : ACU'Eq A B) (α : Nat → Bool) :
    A.eval α = B.eval α := by
  induction h with
  | ofACU h0 => exact h0.eval_eq α
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | andCong _ _ ih₁ ih₂ => simp [KSForm.eval, ih₁, ih₂]
  | orCong _ _ ih₁ ih₂ => simp [KSForm.eval, ih₁, ih₂]
  | andZero _ => simp [KSForm.eval]
  | orOne _ => simp [KSForm.eval]

/-- Predicate picking out the pure `MSU` rules of `KS`: the 14 `ACU` rules plus `switch` and
`medial` (zero `ai↓`, `aw↓`, `uw↓`, `ac↓`). -/
def isMSURule : CoSLocalRule → Bool
  | .orComm _ _ | .andComm _ _ | .orAssocL _ _ _ | .orAssocR _ _ _
  | .andAssocL _ _ _ | .andAssocR _ _ _ | .orUnitIntro _ | .orUnitElim _
  | .andUnitIntro _ | .andUnitElim _ | .ttOrIntro | .ttOrElim | .ffAndIntro | .ffAndElim
  | .switch _ _ _ | .medial _ _ _ _ => true
  | _ => false

/-- Predicate asserting that every rule step in a `CoSDeriv .ks` belongs to `MSU = ACU + {s, m}`. -/
def isMSUDeriv : ∀ {A B : KSForm}, CoSDeriv .ks A B → Prop
  | _, _, .refl _ => True
  | _, _, .step _ r _ _ _ rest => isMSURule r = true ∧ isMSUDeriv rest

/-- `isMSUDeriv` is closed under `CoSDeriv.trans`. -/
theorem isMSUDeriv_trans {A B C : KSForm} {d₁ : CoSDeriv .ks A B} {d₂ : CoSDeriv .ks B C}
    (h₁ : isMSUDeriv d₁) (h₂ : isMSUDeriv d₂) : isMSUDeriv (d₁.trans d₂) := by
  induction d₁ with
  | refl _ => exact h₂
  | step _ _ _ _ _ _ ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

/-- `isMSUDeriv` is closed under `CoSDeriv.inCtx`. -/
theorem isMSUDeriv_inCtx (C : KSCtx) {A B : KSForm} {d : CoSDeriv .ks A B}
    (h : isMSUDeriv d) : isMSUDeriv (d.inCtx C) := by
  induction d with
  | refl _ => trivial
  | step _ _ _ _ _ _ ih => exact ⟨h.1, ih h.2⟩

/-- `isMSUDeriv` is closed under `CoSDeriv.andCong`. -/
theorem isMSUDeriv_andCong {A₁ A₂ B₁ B₂ : KSForm}
    {d₁ : CoSDeriv .ks A₁ A₂} {d₂ : CoSDeriv .ks B₁ B₂}
    (h₁ : isMSUDeriv d₁) (h₂ : isMSUDeriv d₂) : isMSUDeriv (d₁.andCong d₂) :=
  isMSUDeriv_trans (isMSUDeriv_inCtx _ h₁) (isMSUDeriv_inCtx _ h₂)

/-- `isMSUDeriv` is closed under `CoSDeriv.orCong`. -/
theorem isMSUDeriv_orCong {A₁ A₂ B₁ B₂ : KSForm}
    {d₁ : CoSDeriv .ks A₁ A₂} {d₂ : CoSDeriv .ks B₁ B₂}
    (h₁ : isMSUDeriv d₁) (h₂ : isMSUDeriv d₂) : isMSUDeriv (d₁.orCong d₂) :=
  isMSUDeriv_trans (isMSUDeriv_inCtx _ h₁) (isMSUDeriv_inCtx _ h₂)

/-- Helper: every `ACUEq A B` yields a reversible `MSU` `CoSDeriv .ks A B` (both directions). -/
theorem ACUEq.toMSUDeriv_both {A B : KSForm} (h : ACUEq A B) :
    (∃ d : CoSDeriv .ks A B, isMSUDeriv d) ∧ (∃ d : CoSDeriv .ks B A, isMSUDeriv d) := by
  induction h with
  | refl A => exact ⟨⟨.refl A, trivial⟩, ⟨.refl A, trivial⟩⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨⟨d₁, h₁⟩, ⟨d₁', h₁'⟩⟩ := ih₁
      obtain ⟨⟨d₂, h₂⟩, ⟨d₂', h₂'⟩⟩ := ih₂
      exact ⟨⟨d₁.trans d₂, isMSUDeriv_trans h₁ h₂⟩, ⟨d₂'.trans d₁', isMSUDeriv_trans h₂' h₁'⟩⟩
  | andCong _ _ ih₁ ih₂ =>
      obtain ⟨⟨d₁, h₁⟩, ⟨d₁', h₁'⟩⟩ := ih₁
      obtain ⟨⟨d₂, h₂⟩, ⟨d₂', h₂'⟩⟩ := ih₂
      exact ⟨⟨d₁.andCong d₂, isMSUDeriv_andCong h₁ h₂⟩, ⟨d₁'.andCong d₂', isMSUDeriv_andCong h₁' h₂'⟩⟩
  | orCong _ _ ih₁ ih₂ =>
      obtain ⟨⟨d₁, h₁⟩, ⟨d₁', h₁'⟩⟩ := ih₁
      obtain ⟨⟨d₂, h₂⟩, ⟨d₂', h₂'⟩⟩ := ih₂
      exact ⟨⟨d₁.orCong d₂, isMSUDeriv_orCong h₁ h₂⟩, ⟨d₁'.orCong d₂', isMSUDeriv_orCong h₁' h₂'⟩⟩
  | andComm A B => exact ⟨⟨ksStep (.andComm A B) rfl, ⟨rfl, trivial⟩⟩,
      ⟨ksStep (.andComm B A) rfl, ⟨rfl, trivial⟩⟩⟩
  | orComm A B => exact ⟨⟨ksStep (.orComm A B) rfl, ⟨rfl, trivial⟩⟩,
      ⟨ksStep (.orComm B A) rfl, ⟨rfl, trivial⟩⟩⟩
  | andAssoc A B C => exact ⟨⟨ksStep (.andAssocL A B C) rfl, ⟨rfl, trivial⟩⟩,
      ⟨ksStep (.andAssocR A B C) rfl, ⟨rfl, trivial⟩⟩⟩
  | orAssoc A B C => exact ⟨⟨ksStep (.orAssocL A B C) rfl, ⟨rfl, trivial⟩⟩,
      ⟨ksStep (.orAssocR A B C) rfl, ⟨rfl, trivial⟩⟩⟩
  | andUnit A => exact ⟨⟨ksStep (.andUnitElim A) rfl, ⟨rfl, trivial⟩⟩,
      ⟨ksStep (.andUnitIntro A) rfl, ⟨rfl, trivial⟩⟩⟩
  | orUnit A => exact ⟨⟨ksStep (.orUnitElim A) rfl, ⟨rfl, trivial⟩⟩,
      ⟨ksStep (.orUnitIntro A) rfl, ⟨rfl, trivial⟩⟩⟩
  | ttOr => exact ⟨⟨ksStep .ttOrElim rfl, ⟨rfl, trivial⟩⟩, ⟨ksStep .ttOrIntro rfl, ⟨rfl, trivial⟩⟩⟩
  | ffAnd => exact ⟨⟨ksStep .ffAndElim rfl, ⟨rfl, trivial⟩⟩, ⟨ksStep .ffAndIntro rfl, ⟨rfl, trivial⟩⟩⟩

/-- Normal form of a negation-free `KSForm` modulo `ACU'`: either `⊥`, `⊤`, or a constant-free
`LTerm`. -/
inductive ACU'Norm where
  | bot
  | top
  | term (t : LTerm)
  deriving DecidableEq, Repr

/-- Embed an `ACU'Norm` back into `KSForm`. -/
def ACU'Norm.toKSForm : ACU'Norm → KSForm
  | .bot => .ff
  | .top => .tt
  | .term t => t.toKSForm

/-- Compute the `ACU'` normal form of a `KSForm` (exact on negation-free forms). -/
def ksNormACU' : KSForm → ACU'Norm
  | .tt => .top
  | .ff => .bot
  | .pos v | .neg v => .term (.var v)
  | .and a b =>
      match ksNormACU' a, ksNormACU' b with
      | .bot, _ | _, .bot => .bot
      | .top, nb => nb
      | na, .top => na
      | .term ta, .term tb => .term (.and ta tb)
  | .or a b =>
      match ksNormACU' a, ksNormACU' b with
      | .top, _ | _, .top => .top
      | .bot, nb => nb
      | na, .bot => na
      | .term ta, .term tb => .term (.or ta tb)

/-- Every negation-free `KSForm` is `ACU'`-equivalent to its normal form `ksNormACU' φ`. -/
theorem ksNormACU'_acu'Eq : ∀ {φ : KSForm}, ksIsNegFree φ → ACU'Eq φ (ksNormACU' φ).toKSForm
  | .tt, _ | .ff, _ | .pos _, _ => .refl _
  | .and a b, ⟨ha, hb⟩ => by
      have iha := ksNormACU'_acu'Eq ha
      have ihb := ksNormACU'_acu'Eq hb
      dsimp only [ksNormACU']
      cases hna : ksNormACU' a <;> cases hnb : ksNormACU' b <;>
        rw [hna] at iha <;> rw [hnb] at ihb <;> dsimp only [ACU'Norm.toKSForm] at iha ihb ⊢
      · exact (iha.andCong ihb).trans (.andZero _)
      · exact (iha.andCong ihb).trans ((ACU'Eq.ofACU (.andComm _ _)).trans (.andZero _))
      · exact (iha.andCong ihb).trans ((ACU'Eq.ofACU (.andComm _ _)).trans (.andZero _))
      · exact (iha.andCong ihb).trans (.andZero _)
      · exact (iha.andCong ihb).trans (ACU'Eq.ofACU (.andUnit _))
      · exact (iha.andCong ihb).trans ((ACU'Eq.ofACU (.andComm _ _)).trans (ACU'Eq.ofACU (.andUnit _)))
      · exact (iha.andCong ihb).trans (.andZero _)
      · exact (iha.andCong ihb).trans (ACU'Eq.ofACU (.andUnit _))
      · exact iha.andCong ihb
  | .or a b, ⟨ha, hb⟩ => by
      have iha := ksNormACU'_acu'Eq ha
      have ihb := ksNormACU'_acu'Eq hb
      dsimp only [ksNormACU']
      cases hna : ksNormACU' a <;> cases hnb : ksNormACU' b <;>
        rw [hna] at iha <;> rw [hnb] at ihb <;> dsimp only [ACU'Norm.toKSForm] at iha ihb ⊢
      · exact (iha.orCong ihb).trans (ACU'Eq.ofACU (.orUnit _))
      · exact (iha.orCong ihb).trans (.orOne _)
      · exact (iha.orCong ihb).trans ((ACU'Eq.ofACU (.orComm _ _)).trans (ACU'Eq.ofACU (.orUnit _)))
      · exact (iha.orCong ihb).trans ((ACU'Eq.ofACU (.orComm _ _)).trans (.orOne _))
      · exact (iha.orCong ihb).trans (.orOne _)
      · exact (iha.orCong ihb).trans ((ACU'Eq.ofACU (.orComm _ _)).trans (.orOne _))
      · exact (iha.orCong ihb).trans (ACU'Eq.ofACU (.orUnit _))
      · exact (iha.orCong ihb).trans (.orOne _)
      · exact iha.orCong ihb

/-- If `φ` is negation-free and linear and `ksNormACU' φ = .term t`, then `t` is linear and
`t.vars ⊆ ksVarSet φ`. -/
theorem ksNormACU'_linear : ∀ {φ : KSForm} {t : LTerm},
    ksIsNegFree φ → ksIsLinearForm φ → ksNormACU' φ = .term t →
      t.IsLinear ∧ t.vars ⊆ ksVarSet φ
  | .tt, _, _, _, h => by cases h
  | .ff, _, _, _, h => by cases h
  | .pos v, t, _, _, h => by
      injection h with h; subst h; exact ⟨trivial, Finset.Subset.refl _⟩
  | .and a b, t, ⟨hfa, hfb⟩, ⟨hla, hlb, hd⟩, h => by
      dsimp only [ksNormACU'] at h
      cases hna : ksNormACU' a <;> cases hnb : ksNormACU' b <;> rw [hna, hnb] at h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · have ⟨hl, hs⟩ := ksNormACU'_linear hfb hlb (hnb.trans h)
        exact ⟨hl, hs.trans Finset.subset_union_right⟩
      · cases h
      · have ⟨hl, hs⟩ := ksNormACU'_linear hfa hla (hna.trans h)
        exact ⟨hl, hs.trans Finset.subset_union_left⟩
      · injection h with h; subst h
        have ⟨h1, s1⟩ := ksNormACU'_linear hfa hla hna
        have ⟨h2, s2⟩ := ksNormACU'_linear hfb hlb hnb
        exact ⟨⟨h1, h2, hd.mono s1 s2⟩, Finset.union_subset_union s1 s2⟩
  | .or a b, t, ⟨hfa, hfb⟩, ⟨hla, hlb, hd⟩, h => by
      dsimp only [ksNormACU'] at h
      cases hna : ksNormACU' a <;> cases hnb : ksNormACU' b <;> rw [hna, hnb] at h
      · cases h
      · cases h
      · have ⟨hl, hs⟩ := ksNormACU'_linear hfb hlb (hnb.trans h)
        exact ⟨hl, hs.trans Finset.subset_union_right⟩
      · cases h
      · cases h
      · cases h
      · have ⟨hl, hs⟩ := ksNormACU'_linear hfa hla (hna.trans h)
        exact ⟨hl, hs.trans Finset.subset_union_left⟩
      · cases h
      · injection h with h; subst h
        have ⟨h1, s1⟩ := ksNormACU'_linear hfa hla hna
        have ⟨h2, s2⟩ := ksNormACU'_linear hfb hlb hnb
        exact ⟨⟨h1, h2, hd.mono s1 s2⟩, Finset.union_subset_union s1 s2⟩

/-- **DS16 Corollary 4.9:** Two negation-free linear `KSForm`s compute the same Boolean function if
and only if they are `ACU'`-equivalent. -/
theorem ds16_cor4_9 {φ ψ : KSForm}
    (hφf : ksIsNegFree φ) (hψf : ksIsNegFree ψ)
    (hφl : ksIsLinearForm φ) (hψl : ksIsLinearForm ψ) :
    (∀ α : Nat → Bool, φ.eval α = ψ.eval α) ↔ ACU'Eq φ ψ := by
  constructor
  · intro heval
    have h1 := ksNormACU'_acu'Eq hφf
    have h2 := ksNormACU'_acu'Eq hψf
    have hne : ∀ α, (ksNormACU' φ).toKSForm.eval α = (ksNormACU' ψ).toKSForm.eval α := fun α => by
      rw [← h1.eval_eq α, ← h2.eval_eq α, heval α]
    cases hn1 : ksNormACU' φ <;> cases hn2 : ksNormACU' ψ <;>
      (rw [hn1] at hne h1; rw [hn2] at hne h2; dsimp only [ACU'Norm.toKSForm] at hne h1 h2)
    · exact h1.trans h2.symm
    · have := hne (fun _ => false); cases this
    · rename_i t
      have := hne (fun _ => true)
      have ht1 : t.evalSet t.vars = true := LTerm.evalSet_of_vars_subset (Finset.Subset.refl _)
      have ht2 : t.eval (fun _ => true) = true := by
        rw [← ht1]; exact LTerm.eval_congr t (fun v hv => by simp [hv])
      simp [KSForm.eval, LTerm.eval_toKSForm, ht2] at this
    · have := hne (fun _ => false); cases this
    · exact h1.trans h2.symm
    · rename_i t
      have := hne (fun _ => false)
      have ht0 : t.eval (fun _ => false) = false := by
        have := LTerm.evalSet_empty t
        simpa [LTerm.evalSet] using this
      simp [KSForm.eval, LTerm.eval_toKSForm, ht0] at this
    · rename_i s
      have := hne (fun _ => true)
      have hs1 : s.evalSet s.vars = true := LTerm.evalSet_of_vars_subset (Finset.Subset.refl _)
      have hs2 : s.eval (fun _ => true) = true := by
        rw [← hs1]; exact LTerm.eval_congr s (fun v hv => by simp [hv])
      simp [KSForm.eval, LTerm.eval_toKSForm, hs2] at this
    · rename_i s
      have := hne (fun _ => false)
      have hs0 : s.eval (fun _ => false) = false := by
        have := LTerm.evalSet_empty s
        simpa [LTerm.evalSet] using this
      simp [KSForm.eval, LTerm.eval_toKSForm, hs0] at this
    · rename_i s t
      have hsL := (ksNormACU'_linear hφf hφl hn1).1
      have htL := (ksNormACU'_linear hψf hψl hn2).1
      have hvars : s.vars = t.vars := by
        apply Finset.Subset.antisymm
        · intro v hvs
          by_contra hnt
          obtain ⟨Y, _, hY0, hY1⟩ := LTerm.var_essential hsL hvs
          have e0 := hne (fun u => decide (u ∈ Y))
          have e1 := hne (fun u => decide (u ∈ insert v Y))
          simp only [LTerm.eval_toKSForm] at e0 e1
          have ht_eq : t.eval (fun u => decide (u ∈ Y)) = t.eval (fun u => decide (u ∈ insert v Y)) :=
            LTerm.eval_congr t fun u hu => by
              have hne_uv : u ≠ v := fun heq => hnt (heq ▸ hu)
              simp [Finset.mem_insert, hne_uv]
          change s.evalSet Y = _ at e0
          change s.evalSet (insert v Y) = _ at e1
          rw [hY0] at e0; rw [hY1] at e1; rw [← e0, ← e1] at ht_eq; cases ht_eq
        · intro v hvt
          by_contra hns
          obtain ⟨Y, _, hY0, hY1⟩ := LTerm.var_essential htL hvt
          have e0 := hne (fun u => decide (u ∈ Y))
          have e1 := hne (fun u => decide (u ∈ insert v Y))
          simp only [LTerm.eval_toKSForm] at e0 e1
          have hs_eq : s.eval (fun u => decide (u ∈ Y)) = s.eval (fun u => decide (u ∈ insert v Y)) :=
            LTerm.eval_congr s fun u hu => by
              have hne_uv : u ≠ v := fun heq => hns (heq ▸ hu)
              simp [Finset.mem_insert, hne_uv]
          change _ = t.evalSet Y at e0
          change _ = t.evalSet (insert v Y) at e1
          rw [hY0] at e0; rw [hY1] at e1; rw [e0, e1] at hs_eq; cases hs_eq
      have hac : ACEq s t := (ds16_thm4_8 hsL htL hvars).mp fun Y _ => by
        simpa [LTerm.evalSet] using hne (fun u => decide (u ∈ Y))
      exact h1.trans ((ACU'Eq.ofACU hac.toACUEq).trans h2.symm)
  · intro h α; exact h.eval_eq α

/-! ## Section 2: Triviality, Exponential Supermix Chains (`[DS16-E6]`), and Termination (`[DS16-E4]`) -/

/-- A pair of Boolean functions `f → g` on `X` is **trivial at `x ∈ X`** iff `f[x := 1] ≤ g[x := 0]`
on `X \ {x}` (DS16 Definition 5.1). -/
def IsTrivialFnAt (X : Finset Nat) (f g : Finset Nat → Bool) (x : Nat) : Prop :=
  x ∈ X ∧ ∀ Y : Finset Nat, Y ⊆ X.erase x → f (insert x Y) = true → g Y = true

/-- A pair `f → g` on `X` is **trivial** iff it is trivial at some `x ∈ X`. -/
def IsTrivialFn (X : Finset Nat) (f g : Finset Nat → Bool) : Prop :=
  ∃ x : Nat, IsTrivialFnAt X f g x

/-- Triviality at `x` for linear terms `s, t` on `s.vars`. -/
abbrev IsTrivialAt (s t : LTerm) (x : Nat) : Prop :=
  IsTrivialFnAt s.vars s.evalSet t.evalSet x

/-- Triviality for linear terms `s, t` on `s.vars`. -/
abbrev IsTrivial (s t : LTerm) : Prop :=
  IsTrivialFn s.vars s.evalSet t.evalSet

/-- **DS16 Proposition 5.3:** Every strictly increasing chain `f 0 < f 1 < ··· < f l` of Boolean
functions on a finite set `X` (`|X| = n`) has length `l ≤ 2 ^ n`. -/
theorem ds16_prop5_3 {X : Finset Nat} {l : Nat} {f : Nat → Finset Nat → Bool}
    (hstrict : ∀ i < l, FnLt X (f i) (f (i + 1))) :
    l ≤ 2 ^ X.card := by
  let trueSets (i : Nat) : Finset (Finset Nat) := X.powerset.filter fun Y => f i Y = true
  have hstep : ∀ i < l, (trueSets i).card < (trueSets (i + 1)).card := by
    intro i hi
    obtain ⟨hle, ⟨Y₀, hY₀X, hf0, hf1⟩⟩ := hstrict i hi
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun Y hY => ?_, fun heq => ?_⟩
    · simp only [trueSets, Finset.mem_filter, Finset.mem_powerset] at hY ⊢
      exact ⟨hY.1, hle Y hY.1 hY.2⟩
    · have hmem : Y₀ ∈ trueSets (i + 1) := by
        simp [trueSets, Finset.mem_powerset, hY₀X, hf1]
      rw [← heq] at hmem
      simp [trueSets, hf0] at hmem
  have hge : ∀ i ≤ l, i ≤ (trueSets i).card := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
        intro hk
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := hstep k (Nat.lt_of_succ_le hk)
        omega
  have hle_pow : (trueSets l).card ≤ 2 ^ X.card := by
    calc (trueSets l).card ≤ X.powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ X.card := Finset.card_powerset X
  exact Nat.le_trans (hge l (Nat.le_refl l)) hle_pow

/-! ### Supermix (`[DS16-E6]` Das 2013 Def. 20 Refutation + `MSU` Derivation + DS16 Example 5.5) -/

/-- **Erratum `[DS16-E6]` Refutation (`Das13` Definition 20):** The printed supermix rule
`A ∨ (⋀ B_i) → A ∧ (⋁ B_i)` in Das (*RTA 2013*, Definition 20) swaps `∧` and `∨` and is
unsound at `(A, B_1, B_2) = (true, false, false)`. -/
theorem ds16_E6_das13_def20_supermix_unsound :
    let lhs := LTerm.or (.var 0) (.and (.var 1) (.var 2))
    let rhs := LTerm.and (.var 0) (.or (.var 1) (.var 2))
    ¬ FnLe {0, 1, 2} lhs.evalSet rhs.evalSet := by
  intro lhs rhs h
  have h1 := h {0} (by decide) (by decide)
  cases h1

/-- **Das 2013 Lemma 21 (`S/U`):** `⊥ ⊢_{MSU} ⊤` in pure `ACU + {switch}` (`7` steps). -/
def das13_lem21_su : CoSDeriv .ks .ff .tt :=
  (ksStep (.andUnitIntro .ff) rfl).trans <|
  ((ksStep (.orUnitIntro .tt) rfl).trans (ksStep (.orComm .tt .ff) rfl)).inCtx (.andR .ff .hole) |>.trans <|
  (ksSwitchR .ff .ff .tt).trans <|
  ((ksStep .ffAndElim rfl).inCtx (.orL .hole .tt)).trans <|
  (ksStep (.orComm .ff .tt) rfl).trans <|
  ksStep (.orUnitElim .tt) rfl

/-- `das13_lem21_su` uses only `MSU` rules (`ACU + {s}`). -/
theorem das13_lem21_su_isMSU : isMSUDeriv das13_lem21_su := by
  repeat constructor

/-- **Das 2013 Lemma 21 (`M/U`):** `⊥ ⊢_{MSU} ⊤` in pure `ACU + {medial}`. -/
def das13_lem21_mu : CoSDeriv .ks .ff .tt :=
  let hft : CoSDeriv .ks (.or .ff .tt) .tt :=
    (ksStep (.orComm .ff .tt) rfl).trans (ksStep (.orUnitElim .tt) rfl)
  let htf : CoSDeriv .ks (.or .tt .ff) .tt := ksStep (.orUnitElim .tt) rfl
  (ksStep (.orUnitIntro .ff) rfl).trans <|
  ((ksStep (.andUnitIntro .ff) rfl).orCong
    ((ksStep (.andUnitIntro .ff) rfl).trans (ksStep (.andComm .ff .tt) rfl))).trans <|
  (ksStep (.medial .ff .tt .tt .ff) rfl).trans <|
  (hft.andCong htf).trans (ksStep (.andUnitElim .tt) rfl)

/-- `das13_lem21_mu` uses only `MSU` rules (`ACU + {m}`). -/
theorem das13_lem21_mu_isMSU : isMSUDeriv das13_lem21_mu := by
  unfold das13_lem21_mu
  exact isMSUDeriv_trans ⟨rfl, trivial⟩ <|
    isMSUDeriv_trans (isMSUDeriv_orCong ⟨rfl, trivial⟩ (isMSUDeriv_trans ⟨rfl, trivial⟩ ⟨rfl, trivial⟩)) <|
    isMSUDeriv_trans ⟨rfl, trivial⟩ <|
    isMSUDeriv_trans (isMSUDeriv_andCong (isMSUDeriv_trans ⟨rfl, trivial⟩ ⟨rfl, trivial⟩) ⟨rfl, trivial⟩)
      ⟨rfl, trivial⟩

/-- Iterated `KSForm` conjunction of a nonempty list `head :: tail`. -/
def ksListAnd : KSForm → List KSForm → KSForm
  | a, [] => a
  | a, b :: bs => .and a (ksListAnd b bs)

/-- Iterated `KSForm` disjunction of a nonempty list `head :: tail`. -/
def ksListOr : KSForm → List KSForm → KSForm
  | a, [] => a
  | a, b :: bs => .or a (ksListOr b bs)

/-- **Das 2013 Lemma 22:** `⋁_{i} B_i ⊢_{MSU} ⊤ ∨ ⋀_{i} B_i` in pure `ACU + {s, m}`. -/
def das13_lem22_msu : (a : KSForm) → (bs : List KSForm) →
    CoSDeriv .ks (ksListOr a bs) (.or .tt (ksListAnd a bs))
  | a, [] =>
      (ksStep (.orUnitIntro a) rfl).trans <|
      (ksStep (.orComm a .ff) rfl).trans <|
      das13_lem21_su.inCtx (.orL .hole a)
  | a, b :: bs =>
      let ih := das13_lem22_msu b bs
      let C := ksListAnd b bs
      (ih.inCtx (.orR a .hole)).trans <|
      ((ksStep (.andUnitIntro a) rfl).orCong
        ((ksStep (.andUnitIntro (.or .tt C)) rfl).trans
          (ksStep (.andComm (.or .tt C) .tt) rfl))).trans <|
      (ksStep (.medial a .tt .tt (.or .tt C)) rfl).trans <|
      (((ksStep (.orAssocR .tt .tt C) rfl).trans
        ((ksStep .ttOrElim rfl).inCtx (.orL .hole C))).inCtx (.andR (.or a .tt) .hole)).trans <|
      (ksStep (.switch a .tt (.or .tt C)) rfl).trans <|
      ((ksSwitchRL a .tt C).inCtx (.orL .hole .tt)).trans <|
      (ksStep (.orAssocL .tt (.and a C) .tt) rfl).trans <|
      ((ksStep (.orComm (.and a C) .tt) rfl).inCtx (.orR .tt .hole)).trans <|
      (ksStep (.orAssocR .tt .tt (.and a C)) rfl).trans <|
      (ksStep .ttOrElim rfl).inCtx (.orL .hole (.and a C))

/-- `das13_lem22_msu` uses only `MSU` rules (`ACU + {s, m}`). -/
theorem das13_lem22_msu_isMSU : ∀ (a : KSForm) (bs : List KSForm),
    isMSUDeriv (das13_lem22_msu a bs)
  | a, [] => by
      dsimp only [das13_lem22_msu]
      exact isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_trans ⟨rfl, trivial⟩
        (isMSUDeriv_inCtx _ das13_lem21_su_isMSU))
  | a, b :: bs => by
      dsimp only [das13_lem22_msu]
      have ih := das13_lem22_msu_isMSU b bs
      have hswRL : isMSUDeriv (ksSwitchRL (frag := .ks) a .tt (ksListAnd b bs)) := by
        repeat constructor
      refine isMSUDeriv_trans (isMSUDeriv_inCtx _ ih) <|
        isMSUDeriv_trans (isMSUDeriv_orCong ⟨rfl, trivial⟩ (isMSUDeriv_trans ⟨rfl, trivial⟩ ⟨rfl, trivial⟩)) <|
        isMSUDeriv_trans ⟨rfl, trivial⟩ <|
        isMSUDeriv_trans (isMSUDeriv_inCtx _ (isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_inCtx _ ⟨rfl, trivial⟩))) <|
        isMSUDeriv_trans ⟨rfl, trivial⟩ <|
        isMSUDeriv_trans (isMSUDeriv_inCtx _ hswRL) <|
        isMSUDeriv_trans ⟨rfl, trivial⟩ <|
        isMSUDeriv_trans (isMSUDeriv_inCtx _ ⟨rfl, trivial⟩) <|
        isMSUDeriv_trans ⟨rfl, trivial⟩ (isMSUDeriv_inCtx _ ⟨rfl, trivial⟩)

/-- **Das 2013 Theorem 23 (Corrected DS16 Eq. 5.1 Supermix in `MSU`):**
`A ∧ (⋁ B_i) ⊢_{MSU} A ∨ (⋀ B_i)` in pure `ACU + {s, m}`. -/
def das13_thm23_supermix_msu_deriv (A a : KSForm) (bs : List KSForm) :
    CoSDeriv .ks (.and A (ksListOr a bs)) (.or A (ksListAnd a bs)) :=
  ((das13_lem22_msu a bs).inCtx (.andR A .hole)).trans <|
  (ksSwitchR A .tt (ksListAnd a bs)).trans <|
  (ksStep (.andUnitElim A) rfl).inCtx (.orL .hole (ksListAnd a bs))

/-- `das13_thm23_supermix_msu_deriv` uses only `MSU` rules (`ACU + {s, m}`). -/
theorem das13_thm23_supermix_msu_isMSU (A a : KSForm) (bs : List KSForm) :
    isMSUDeriv (das13_thm23_supermix_msu_deriv A a bs) :=
  isMSUDeriv_trans (isMSUDeriv_inCtx _ (das13_lem22_msu_isMSU a bs))
    (isMSUDeriv_trans (by repeat constructor) (isMSUDeriv_inCtx _ ⟨rfl, trivial⟩))

/-- Recursive construction of DS16 Example 5.5's exponential-length linear chain `Λ_n` on variables
`{0, ..., n}` (`2 ^ (n + 1)` terms, `2 ^ (n + 1) - 1` strict steps from `⋀_{i=0}^n x_i` to
`⋁_{i=0}^n x_i`). -/
def ds16ExpChain : Nat → List LTerm
  | 0 => [.var 0]
  | n + 1 =>
      let prev := ds16ExpChain n
      prev.map (LTerm.and (.var (n + 1))) ++ prev.map (LTerm.or (.var (n + 1)))

/-- Length of `ds16ExpChain n` is `2 ^ (n + 1) - 1 + 1 = 2 ^ n` terms (`2 ^ n - 1` steps). -/
theorem ds16ExpChain_length : ∀ n : Nat, (ds16ExpChain n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp [ds16ExpChain, ds16ExpChain_length n, Nat.pow_succ, Nat.mul_two]

private theorem ds16ExpChain_vars_linear : ∀ n : Nat,
    ∀ t ∈ ds16ExpChain n, t.IsLinear ∧ t.vars = Finset.range (n + 1)
  | 0, t, ht => by
      simp only [ds16ExpChain, List.mem_singleton] at ht; subst ht
      exact ⟨trivial, by decide⟩
  | n + 1, t, ht => by
      simp only [ds16ExpChain, List.mem_append, List.mem_map] at ht
      have hdisj : Disjoint ({n + 1} : Finset Nat) (Finset.range (n + 1)) := by
        simp [Finset.disjoint_singleton_left]
      have hunion : ({n + 1} : Finset Nat) ∪ Finset.range (n + 1) = Finset.range (n + 2) := by
        ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_range]; omega
      rcases ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · have ⟨hL, hV⟩ := ds16ExpChain_vars_linear n u hu
        exact ⟨⟨trivial, hL, hV ▸ hdisj⟩, by simp [LTerm.vars, hV, hunion]⟩
      · have ⟨hL, hV⟩ := ds16ExpChain_vars_linear n u hu
        exact ⟨⟨trivial, hL, hV ▸ hdisj⟩, by simp [LTerm.vars, hV, hunion]⟩

/-- **DS16 Example 5.5:** For every `n ≥ 0`, `ds16ExpChain n` is a strictly increasing chain of
`2 ^ n` constant-free negation-free linear terms on `n + 1` variables (`2 ^ n - 1` strict steps). -/
theorem ds16_ex5_5_exp_chain : ∀ n : Nat,
    (ds16ExpChain n).length = 2 ^ n ∧
    (∀ t ∈ ds16ExpChain n, t.IsLinear ∧ t.vars = Finset.range (n + 1)) ∧
    ∀ i (hi : i + 1 < (ds16ExpChain n).length),
      FnLt (Finset.range (n + 1))
        ((ds16ExpChain n).get ⟨i, Nat.lt_of_succ_lt hi⟩).evalSet
        ((ds16ExpChain n).get ⟨i + 1, hi⟩).evalSet := by
  intro n
  refine ⟨ds16ExpChain_length n, ds16ExpChain_vars_linear n, ?_⟩
  induction n with
  | zero => intro i hi; simp [ds16ExpChain] at hi
  | succ n ih =>
      intro i hi
      let prev := ds16ExpChain n
      have hplen : prev.length = 2 ^ n := ds16ExpChain_length n
      have hlen : (ds16ExpChain (n + 1)).length = prev.length + prev.length := by
        simp [ds16ExpChain, prev]
      by_cases hlt : i + 1 < prev.length
      · have h1 : (ds16ExpChain (n + 1)).get ⟨i, Nat.lt_of_succ_lt hi⟩ =
            .and (.var (n + 1)) (prev.get ⟨i, Nat.lt_of_succ_lt hlt⟩) := by
          simp only [ds16ExpChain, prev, List.get_eq_getElem]
          rw [List.getElem_append_left (by simp only [List.length_map]; exact Nat.lt_of_succ_lt hlt),
              List.getElem_map]
        have h2 : (ds16ExpChain (n + 1)).get ⟨i + 1, hi⟩ =
            .and (.var (n + 1)) (prev.get ⟨i + 1, hlt⟩) := by
          simp only [ds16ExpChain, prev, List.get_eq_getElem]
          rw [List.getElem_append_left (by simp only [List.length_map]; exact hlt),
              List.getElem_map]
        rw [h1, h2]
        obtain ⟨hle, ⟨Y, hY, hY0, hY1⟩⟩ := ih i hlt
        have hV1 := (ds16ExpChain_vars_linear n _ (List.get_mem _ ⟨i, Nat.lt_of_succ_lt hlt⟩)).2
        have hV2 := (ds16ExpChain_vars_linear n _ (List.get_mem _ ⟨i + 1, hlt⟩)).2
        refine ⟨fun Z hZ hZ1 => ?_, insert (n + 1) Y, ?_, ?_, ?_⟩
        · simp only [LTerm.evalSet_and, Bool.and_eq_true, LTerm.evalSet_var, decide_eq_true_eq] at hZ1 ⊢
          refine ⟨hZ1.1, ?_⟩
          rw [← LTerm.evalSet_inter_vars, hV2]
          apply hle (Z ∩ Finset.range (n + 1)) Finset.inter_subset_right
          rw [← hV1, LTerm.evalSet_inter_vars]; exact hZ1.2
        · exact Finset.insert_subset (Finset.mem_range.mpr (by omega))
            (hY.trans (Finset.range_mono (by omega)))
        · have hint : insert (n + 1) Y ∩ Finset.range (n + 1) = Y := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_range]
            exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => by omega) id,
              fun hx => ⟨Or.inr hx, Finset.mem_range.mp (hY hx)⟩⟩
          simp only [LTerm.evalSet_and, LTerm.evalSet_var, Finset.mem_insert_self, decide_true,
            Bool.true_and]
          rw [← LTerm.evalSet_inter_vars, hV1, hint]; exact hY0
        · have hint : insert (n + 1) Y ∩ Finset.range (n + 1) = Y := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_range]
            exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => by omega) id,
              fun hx => ⟨Or.inr hx, Finset.mem_range.mp (hY hx)⟩⟩
          simp only [LTerm.evalSet_and, LTerm.evalSet_var, Finset.mem_insert_self, decide_true,
            Bool.true_and]
          rw [← LTerm.evalSet_inter_vars, hV2, hint]; exact hY1
      · by_cases heq : i + 1 = prev.length
        · have hi_lt : i < prev.length := by omega
          have h1 : (ds16ExpChain (n + 1)).get ⟨i, Nat.lt_of_succ_lt hi⟩ =
              .and (.var (n + 1)) (prev.get ⟨i, hi_lt⟩) := by
            simp only [ds16ExpChain, prev, List.get_eq_getElem]
            rw [List.getElem_append_left (by simp only [List.length_map]; exact hi_lt), List.getElem_map]
          have h2 : (ds16ExpChain (n + 1)).get ⟨i + 1, hi⟩ =
              .or (.var (n + 1)) (prev.get ⟨0, by omega⟩) := by
            simp only [ds16ExpChain, List.get_eq_getElem]
            rw [List.getElem_append_right (by simp only [List.length_map]; change prev.length ≤ i + 1; omega),
                List.getElem_map]
            congr 2; simp only [List.length_map]; change i + 1 - prev.length = 0; omega
          rw [h1, h2]
          have hV1 := (ds16ExpChain_vars_linear n _ (List.get_mem _ ⟨i, hi_lt⟩)).2
          refine ⟨fun Z _ hZ1 => ?_, {n + 1}, Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega)), ?_, ?_⟩
          · simp only [LTerm.evalSet_and, Bool.and_eq_true, LTerm.evalSet_var, decide_eq_true_eq] at hZ1
            simp [LTerm.evalSet_or, LTerm.evalSet_var, hZ1.1]
          · simp only [LTerm.evalSet_and, LTerm.evalSet_var, Finset.mem_singleton_self, decide_true,
              Bool.true_and]
            rw [← LTerm.evalSet_inter_vars, hV1]
            have hemp : ({n + 1} : Finset Nat) ∩ Finset.range (n + 1) = ∅ := by
              ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_range,
                Finset.notMem_empty, iff_false]; rintro ⟨rfl, h⟩; omega
            rw [hemp, LTerm.evalSet_empty]
          · simp [LTerm.evalSet_or, LTerm.evalSet_var]
        · have hj : i - prev.length + 1 < prev.length := by omega
          have hge : prev.length ≤ i := by omega
          have h1 : (ds16ExpChain (n + 1)).get ⟨i, Nat.lt_of_succ_lt hi⟩ =
              .or (.var (n + 1)) (prev.get ⟨i - prev.length, Nat.lt_of_succ_lt hj⟩) := by
            simp only [ds16ExpChain, prev, List.get_eq_getElem]
            rw [List.getElem_append_right (by simp only [List.length_map]; exact hge), List.getElem_map]
            congr 2; simp only [List.length_map]
          have h2 : (ds16ExpChain (n + 1)).get ⟨i + 1, hi⟩ =
              .or (.var (n + 1)) (prev.get ⟨i - prev.length + 1, hj⟩) := by
            simp only [ds16ExpChain, List.get_eq_getElem]
            rw [List.getElem_append_right (by simp only [List.length_map]; change prev.length ≤ i + 1; omega),
                List.getElem_map]
            congr 2; simp only [List.length_map]; change i + 1 - prev.length = i - prev.length + 1; omega
          rw [h1, h2]
          obtain ⟨hle, ⟨Y, hY, hY0, hY1⟩⟩ := ih (i - prev.length) hj
          have hV1 := (ds16ExpChain_vars_linear n _ (List.get_mem _ ⟨i - prev.length, Nat.lt_of_succ_lt hj⟩)).2
          have hV2 := (ds16ExpChain_vars_linear n _ (List.get_mem _ ⟨i - prev.length + 1, hj⟩)).2
          have hnotin : n + 1 ∉ Y := fun hm => by have := Finset.mem_range.mp (hY hm); omega
          refine ⟨fun Z hZ hZ1 => ?_, Y, hY.trans (Finset.range_mono (by omega)), ?_, ?_⟩
          · simp only [LTerm.evalSet_or, Bool.or_eq_true, LTerm.evalSet_var, decide_eq_true_eq] at hZ1 ⊢
            rcases hZ1 with hn1 | hZ'
            · exact Or.inl hn1
            · right; rw [← LTerm.evalSet_inter_vars, hV2]
              apply hle (Z ∩ Finset.range (n + 1)) Finset.inter_subset_right
              rw [← hV1, LTerm.evalSet_inter_vars]; exact hZ'
          · simp only [LTerm.evalSet_or, LTerm.evalSet_var, decide_eq_true_eq, hnotin, decide_false,
              Bool.false_or]; exact hY0
          · simp only [LTerm.evalSet_or, LTerm.evalSet_var, decide_eq_true_eq, hnotin, decide_false,
              Bool.false_or]; exact hY1

/-- **DS16 Remark 5.6 (Hereditariness of Triviality):** If `f ≤ g ≤ h` on `X` and either `f → g` or
`g → h` is trivial at `x`, then `f → h` is trivial at `x`. -/
theorem ds16_rem5_6_hereditary {X : Finset Nat} {f g h : Finset Nat → Bool} {x : Nat}
    (hfg : FnLe X f g) (hgh : FnLe X g h) :
    (IsTrivialFnAt X f g x ∨ IsTrivialFnAt X g h x) → IsTrivialFnAt X f h x := by
  rintro (⟨hx, htr⟩ | ⟨hx, htr⟩)
  · exact ⟨hx, fun Y hY hf1 => hgh Y (hY.trans (Finset.erase_subset x X)) (htr Y hY hf1)⟩
  · exact ⟨hx, fun Y hY hf1 => htr Y hY (hfg (insert x Y)
      (Finset.insert_subset hx (hY.trans (Finset.erase_subset x X))) hf1)⟩

/-- **DS16 Remark 5.6 (Equation 5.2 Witness):** `(0 ∧ 1) ∨ (2 ∧ 3) → (0 ∨ 2) ∧ (1 ∨ 3) → 0 ∨ 1 ∨ (2 ∧ 3)`
is globally trivial (at `0` and `1`) while neither local step is trivial at any variable. -/
theorem ds16_rem5_6_eq5_2_witness :
    let t0 := LTerm.or (.and (.var 0) (.var 1)) (.and (.var 2) (.var 3))
    let t1 := LTerm.and (.or (.var 0) (.var 2)) (.or (.var 1) (.var 3))
    let t2 := LTerm.or (.var 0) (.or (.var 1) (.and (.var 2) (.var 3)))
    FnLt t0.vars t0.evalSet t1.evalSet ∧ FnLt t0.vars t1.evalSet t2.evalSet ∧
    IsTrivialAt t0 t2 0 ∧ IsTrivialAt t0 t2 1 ∧
    ¬ IsTrivial t0 t1 ∧ ¬ IsTrivial t1 t2 := by
  dsimp only
  have hv0 : (LTerm.or (.and (.var 0) (.var 1)) (.and (.var 2) (.var 3))).vars = {0, 1, 2, 3} := by decide
  have hv1 : (LTerm.and (.or (.var 0) (.var 2)) (.or (.var 1) (.var 3))).vars = {0, 1, 2, 3} := by decide
  refine ⟨⟨?_, {0, 3}, by decide, by decide, by decide⟩,
          ⟨?_, {0}, by decide, by decide, by decide⟩,
          ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ?_, ?_⟩
  · intro Y hY; rw [hv0] at hY; revert Y hY; decide
  · intro Y hY; rw [hv0] at hY; revert Y hY; decide
  · intro Y hY; rw [hv0] at hY; revert Y hY; decide
  · intro Y hY; rw [hv0] at hY; revert Y hY; decide
  · rintro ⟨x, hx, htr⟩
    rw [hv0] at hx htr
    fin_cases hx
    · exact absurd (htr {1} (by decide) (by decide)) (by decide)
    · exact absurd (htr {0} (by decide) (by decide)) (by decide)
    · exact absurd (htr {3} (by decide) (by decide)) (by decide)
    · exact absurd (htr {2} (by decide) (by decide)) (by decide)
  · rintro ⟨x, hx, htr⟩
    rw [hv1] at hx htr
    fin_cases hx
    · exact absurd (htr {3} (by decide) (by decide)) (by decide)
    · exact absurd (htr {2} (by decide) (by decide)) (by decide)
    · exact absurd (htr {3} (by decide) (by decide)) (by decide)
    · exact absurd (htr {2} (by decide) (by decide)) (by decide)

/-- **DS16 Proposition 5.7:** For monotone Boolean functions `f, g` on `X` and `x ∈ X`, triviality
at `x` is equivalent to both the minterm condition (`∀ S ∈ MIN(f), ∃ S' ∈ MIN(g), S' ⊆ S \ {x}`)
and the maxterm condition (`∀ T ∈ MAX(g), ∃ T' ∈ MAX(f), T' ⊆ T \ {x}`). -/
theorem ds16_prop5_7 {X : Finset Nat} {f g : Finset Nat → Bool} {x : Nat}
    (hmf : IsMonotoneOn X f) (hmg : IsMonotoneOn X g) (hx : x ∈ X) :
    (IsTrivialFnAt X f g x ↔ ∀ S, IsMinterm X f S → ∃ S', IsMinterm X g S' ∧ S' ⊆ S.erase x) ∧
    (IsTrivialFnAt X f g x ↔ ∀ T, IsMaxterm X g T → ∃ T', IsMaxterm X f T' ∧ T' ⊆ T.erase x) := by
  constructor
  · constructor
    · intro ⟨_, htr⟩ S hS
      have hsub : S.erase x ⊆ X.erase x := Finset.erase_subset_erase x hS.1
      have hf1 : f (insert x (S.erase x)) = true :=
        hmf S (insert x (S.erase x)) (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; exact Finset.mem_insert_self y _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyx, hy⟩))
          (Finset.insert_subset hx (hsub.trans (Finset.erase_subset x X))) hS.2.1
      have hg1 : g (S.erase x) = true := htr (S.erase x) hsub hf1
      exact exists_minterm_subset (hsub.trans (Finset.erase_subset x X)) hg1
    · intro hmin
      refine ⟨hx, fun Y hY hf1 => ?_⟩
      obtain ⟨S, hS, hSY⟩ := exists_minterm_subset
        (Finset.insert_subset hx (hY.trans (Finset.erase_subset x X))) hf1
      obtain ⟨S', hS', hS'S⟩ := hmin S hS
      have hS'Y : S' ⊆ Y := fun y hy => by
        have hyS := Finset.mem_erase.mp (hS'S hy)
        exact (Finset.mem_insert.mp (hSY hyS.2)).resolve_left hyS.1
      exact hmg S' Y hS'Y (hY.trans (Finset.erase_subset x X)) hS'.2.1
  · constructor
    · intro ⟨_, htr⟩ T hT
      have hsub : (X \ T).erase x ⊆ X.erase x := Finset.erase_subset_erase x Finset.sdiff_subset
      have hf0 : f (X \ T.erase x) = false := by
        cases h : f (X \ T.erase x) with
        | false => rfl
        | true =>
            have hins : X \ T.erase x = insert x (X \ T) := by
              ext y; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
              by_cases hyx : y = x
              · subst hyx; simp [hx]
              · simp [hyx]
            have hXT_sub : (X \ T).erase x ⊆ X.erase x := Finset.erase_subset_erase x Finset.sdiff_subset
            have hins2 : insert x ((X \ T).erase x) = insert x (X \ T) := by
              ext y; simp only [Finset.mem_insert, Finset.mem_erase]; by_cases hyx : y = x <;> simp [hyx]
            have hg1 := htr ((X \ T).erase x) hXT_sub (by rw [hins2, ← hins]; exact h)
            have hg2 := hmg _ (X \ T) (Finset.erase_subset x _) Finset.sdiff_subset hg1
            rw [hT.2.1] at hg2; cases hg2
      exact exists_maxterm_subset ((Finset.erase_subset x T).trans hT.1) hf0
    · intro hmax
      refine ⟨hx, fun Y hY hf1 => ?_⟩
      by_contra hg0
      have hgf : g Y = false := Bool.eq_false_iff.mpr hg0
      obtain ⟨T, hT, hdisjTY⟩ := exists_maxterm_disjoint (hY.trans (Finset.erase_subset x X)) hgf
      obtain ⟨T', hT', hT'T⟩ := hmax T hT
      have hsub : insert x Y ⊆ X \ T' := fun y hy => by
        refine Finset.mem_sdiff.mpr ⟨(Finset.insert_subset hx (hY.trans (Finset.erase_subset x X))) hy,
          fun hyT' => ?_⟩
        have hyT := Finset.mem_erase.mp (hT'T hyT')
        rcases Finset.mem_insert.mp hy with rfl | hyY
        · exact hyT.1 rfl
        · exact Finset.disjoint_left.mp hdisjTY hyT.2 hyY
      have hf2 := hmf _ _ hsub Finset.sdiff_subset hf1
      rw [hT'.2.1] at hf2; cases hf2

/-- Soundness transitivity along a chain `f 0 ≤ f 1 ≤ ··· ≤ f l`. -/
theorem fnLe_chain {X : Finset Nat} {l : Nat} {f : Nat → Finset Nat → Bool}
    (hstep : ∀ i < l, FnLe X (f i) (f (i + 1))) {i j : Nat} (hij : i ≤ j) (hj : j ≤ l) :
    FnLe X (f i) (f j) := by
  induction j with
  | zero =>
      have : i = 0 := by omega
      subst this; exact fun _ _ h => h
  | succ k ih =>
      by_cases hik : i ≤ k
      · exact fun Y hY h1 => hstep k (by omega) Y hY (ih hik (by omega) Y hY h1)
      · have : i = k + 1 := by omega
        subst this; exact fun _ _ h => h

/-- **Repaired DS16 Lemma 5.8 (`[DS16-E4]` — Subset and Intersection Lemma + Critical Chains):**
For any sound chain `f 0 ≤ f 1 ≤ ··· ≤ f l` of read-once monotone Boolean functions on `X` whose
endpoints `f 0 → f l` are NOT trivial, for every `x ∈ X` there exist critical chains
`S_0^x ⊇ S_1^x ⊇ ··· ⊇ S_l^x` (`S_i^x ∈ MIN(f_i)`) and `T_0^x ⊆ T_1^x ⊆ ··· ⊆ T_l^x`
(`T_i^x ∈ MAX(f_i)` — repairing DS16's misprint `MAX(g_i)`) with same-index intersection
`S_i^x ∩ T_i^x = {x}` for all `i ≤ l` (repairing DS16's missing index coupling). -/
theorem ds16_lem5_8 {X : Finset Nat} {l : Nat} {f : Nat → Finset Nat → Bool}
    (hmono : ∀ i ≤ l, IsMonotoneOn X (f i))
    (hro : ∀ i ≤ l, IsReadOnceOn X (f i))
    (hstep : ∀ i < l, FnLe X (f i) (f (i + 1)))
    (hnt : ¬ IsTrivialFn X (f 0) (f l)) :
    ∃ (S T : Nat → Nat → Finset Nat),
      (∀ x ∈ X, ∀ i ≤ l, IsMinterm X (f i) (S x i) ∧ IsMaxterm X (f i) (T x i)) ∧
      (∀ x ∈ X, ∀ i ≤ l, x ∈ S x i ∧ x ∈ T x i ∧ S x i ∩ T x i = {x}) ∧
      (∀ x ∈ X, ∀ i < l, S x (i + 1) ⊆ S x i ∧ T x i ⊆ T x (i + 1)) := by
  classical
  have hS0_ex : ∀ x ∈ X, ∃ S₀, IsMinterm X (f 0) S₀ ∧
      ∀ i ≤ l, ∀ Si, IsMinterm X (f i) Si → Si ⊆ S₀ → x ∈ Si := by
    intro x hx
    by_contra hno
    push Not at hno
    apply hnt
    refine ⟨x, (ds16_prop5_7 (hmono 0 (Nat.zero_le l)) (hmono l (Nat.le_refl l)) hx).1.mpr ?_⟩
    intro S₀ hS₀
    obtain ⟨i, hi, Si, hSi, hSiS₀, hxSi⟩ := hno S₀ hS₀
    obtain ⟨Sl, hSl, hSlSi⟩ :=
      (ds16_prop4_4 (hmono i hi) (hmono l (Nat.le_refl l))).1.mp
        (fnLe_chain hstep hi (Nat.le_refl l)) Si hSi
    refine ⟨Sl, hSl, fun y hy => Finset.mem_erase.mpr ⟨fun heq => hxSi (heq ▸ hSlSi hy), hSiS₀ (hSlSi hy)⟩⟩
  have hTl_ex : ∀ x ∈ X, ∃ Tl, IsMaxterm X (f l) Tl ∧
      ∀ i ≤ l, ∀ Ti, IsMaxterm X (f i) Ti → Ti ⊆ Tl → x ∈ Ti := by
    intro x hx
    by_contra hno
    push Not at hno
    apply hnt
    refine ⟨x, (ds16_prop5_7 (hmono 0 (Nat.zero_le l)) (hmono l (Nat.le_refl l)) hx).2.mpr ?_⟩
    intro Tl hTl
    obtain ⟨i, hi, Ti, hTi, hTiTl, hxTi⟩ := hno Tl hTl
    obtain ⟨T0, hT0, hT0Ti⟩ :=
      (ds16_prop4_4 (hmono 0 (Nat.zero_le l)) (hmono i hi)).2.mp
        (fnLe_chain hstep (Nat.zero_le i) hi) Ti hTi
    refine ⟨T0, hT0, fun y hy => Finset.mem_erase.mpr ⟨fun heq => hxTi (heq ▸ hT0Ti hy), hTiTl (hT0Ti hy)⟩⟩
  -- Build decreasing chain S x i (0 ≤ i ≤ l) forward by recursion from S₀
  have hS_chain : ∀ x ∈ X, ∃ seq : Nat → Finset Nat,
      (∀ i ≤ l, IsMinterm X (f i) (seq i) ∧ x ∈ seq i) ∧
      (∀ i < l, seq (i + 1) ⊆ seq i) := by
    intro x hx
    obtain ⟨S₀, hS₀, hS₀crit⟩ := hS0_ex x hx
    -- Inductively build prefix for k ≤ l
    have hpref : ∀ k ≤ l, ∃ seq : Nat → Finset Nat,
        (∀ i ≤ k, IsMinterm X (f i) (seq i) ∧ seq i ⊆ S₀) ∧
        (∀ i < k, seq (i + 1) ⊆ seq i) := by
      intro k
      induction k with
      | zero =>
          intro _
          exact ⟨fun _ => S₀, fun i hi => by
            obtain rfl : i = 0 := by omega
            exact ⟨hS₀, Finset.Subset.refl _⟩, fun i hi => by omega⟩
      | succ k ih =>
          intro hk
          obtain ⟨seq, hseq, hdec⟩ := ih (Nat.le_of_succ_le hk)
          have hk_min := (hseq k (Nat.le_refl k)).1
          have hk_sub := (hseq k (Nat.le_refl k)).2
          obtain ⟨Sk1, hSk1, hSk1sub⟩ :=
            (ds16_prop4_4 (hmono k (by omega)) (hmono (k + 1) hk)).1.mp (hstep k (by omega)) (seq k) hk_min
          refine ⟨fun i => if i ≤ k then seq i else Sk1, fun i hi => ?_, fun i hi => ?_⟩
          · by_cases hik : i ≤ k
            · simp only [hik, ↓reduceIte]; exact hseq i hik
            · obtain rfl : i = k + 1 := by omega
              simp only [show ¬ k + 1 ≤ k by omega, ↓reduceIte]
              exact ⟨hSk1, hSk1sub.trans hk_sub⟩
          · by_cases hik : i + 1 ≤ k
            · simp only [hik, show i ≤ k by omega, ↓reduceIte]; exact hdec i (by omega)
            · obtain rfl : i = k := by omega
              simp only [show ¬ i + 1 ≤ i by omega, Nat.le_refl, ↓reduceIte]
              exact hSk1sub
    obtain ⟨seq, hseq, hdec⟩ := hpref l (Nat.le_refl l)
    exact ⟨seq, fun i hi => ⟨(hseq i hi).1, hS₀crit i hi (seq i) (hseq i hi).1 (hseq i hi).2⟩, hdec⟩
  -- Build increasing chain T x i (0 ≤ i ≤ l) backward from Tl via d = l - i
  have hT_chain : ∀ x ∈ X, ∃ seq : Nat → Finset Nat,
      (∀ i ≤ l, IsMaxterm X (f i) (seq i) ∧ x ∈ seq i) ∧
      (∀ i < l, seq i ⊆ seq (i + 1)) := by
    intro x hx
    obtain ⟨Tl, hTl, hTlcrit⟩ := hTl_ex x hx
    have hsuf : ∀ d ≤ l, ∃ seq : Nat → Finset Nat,
        (∀ j ≤ d, IsMaxterm X (f (l - j)) (seq j) ∧ seq j ⊆ Tl) ∧
        (∀ j < d, seq (j + 1) ⊆ seq j) := by
      intro d
      induction d with
      | zero =>
          intro _
          exact ⟨fun _ => Tl, fun j hj => by
            obtain rfl : j = 0 := by omega
            exact ⟨hTl, Finset.Subset.refl _⟩, fun j hj => by omega⟩
      | succ d ih =>
          intro hd
          obtain ⟨seq, hseq, hdec⟩ := ih (Nat.le_of_succ_le hd)
          have hd_max := (hseq d (Nat.le_refl d)).1
          have hd_sub := (hseq d (Nat.le_refl d)).2
          have hstep_d : FnLe X (f (l - (d + 1))) (f (l - d)) := by
            have heq : l - (d + 1) + 1 = l - d := by omega
            simpa [heq] using hstep (l - (d + 1)) (by omega)
          obtain ⟨Td1, hTd1, hTd1sub⟩ :=
            (ds16_prop4_4 (hmono (l - (d + 1)) (by omega)) (hmono (l - d) (by omega))).2.mp
              hstep_d (seq d) hd_max
          refine ⟨fun j => if j ≤ d then seq j else Td1, fun j hj => ?_, fun j hj => ?_⟩
          · by_cases hjd : j ≤ d
            · simp only [hjd, ↓reduceIte]; exact hseq j hjd
            · obtain rfl : j = d + 1 := by omega
              simp only [show ¬ d + 1 ≤ d by omega, ↓reduceIte]
              exact ⟨hTd1, hTd1sub.trans hd_sub⟩
          · by_cases hjd : j + 1 ≤ d
            · simp only [hjd, show j ≤ d by omega, ↓reduceIte]; exact hdec j (by omega)
            · obtain rfl : j = d := by omega
              simp only [show ¬ j + 1 ≤ j by omega, Nat.le_refl, ↓reduceIte]
              exact hTd1sub
    obtain ⟨seq, hseq, hdec⟩ := hsuf l (Nat.le_refl l)
    refine ⟨fun i => seq (l - i), fun i hi => ?_, fun i hi => ?_⟩
    · have heq : l - (l - i) = i := by omega
      have h1 := hseq (l - i) (by omega)
      rw [heq] at h1
      exact ⟨h1.1, hTlcrit i hi (seq (l - i)) h1.1 h1.2⟩
    · dsimp only
      have heq : l - i = l - (i + 1) + 1 := by omega
      rw [heq]; exact hdec (l - (i + 1)) (by omega)
  have hS_all : ∀ x, ∃ seq : Nat → Finset Nat,
      x ∈ X → (∀ i ≤ l, IsMinterm X (f i) (seq i) ∧ x ∈ seq i) ∧ (∀ i < l, seq (i + 1) ⊆ seq i) :=
    fun x => if hx : x ∈ X then let ⟨seq, h1, h2⟩ := hS_chain x hx; ⟨seq, fun _ => ⟨h1, h2⟩⟩
      else ⟨fun _ => ∅, fun h => (hx h).elim⟩
  have hT_all : ∀ x, ∃ seq : Nat → Finset Nat,
      x ∈ X → (∀ i ≤ l, IsMaxterm X (f i) (seq i) ∧ x ∈ seq i) ∧ (∀ i < l, seq i ⊆ seq (i + 1)) :=
    fun x => if hx : x ∈ X then let ⟨seq, h1, h2⟩ := hT_chain x hx; ⟨seq, fun _ => ⟨h1, h2⟩⟩
      else ⟨fun _ => ∅, fun h => (hx h).elim⟩
  choose S hS using hS_all
  choose T hT using hT_all
  refine ⟨S, T, ?_, ?_, ?_⟩
  · intro x hx i hi
    exact ⟨((hS x hx).1 i hi).1, ((hT x hx).1 i hi).1⟩
  · intro x hx i hi
    have hxS := ((hS x hx).1 i hi).2
    have hxT := ((hT x hx).1 i hi).2
    have hgur : GurvichProp X (f i) := (ds16_thm4_10 (hmono i hi)).mp (hro i hi)
    have hcard := hgur (S x i) (T x i) ((hS x hx).1 i hi).1 ((hT x hx).1 i hi).1
    have hmem : x ∈ S x i ∩ T x i := Finset.mem_inter.mpr ⟨hxS, hxT⟩
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    have hxz : x = z := Finset.mem_singleton.mp (hz ▸ hmem)
    exact ⟨hxS, hxT, hxz ▸ hz⟩
  · intro x hx i hi
    exact ⟨(hS x hx).2 i hi, (hT x hx).2 i hi⟩

/-- Critical minterm size sum `ν(i) := ∑_{x ∈ X} |S_i^x|` (DS16 Eq. 5.3). -/
def ds16Nu (X : Finset Nat) (S : Nat → Nat → Finset Nat) (i : Nat) : Nat :=
  X.sum fun x => (S x i).card

/-- Critical maxterm size sum `μ(i) := ∑_{x ∈ X} |T_i^x|` (DS16 Eq. 5.3). -/
def ds16Mu (X : Finset Nat) (T : Nat → Nat → Finset Nat) (i : Nat) : Nat :=
  X.sum fun x => (T x i).card

/-- **DS16 Observation 5.10 (with exact lower bound `|X|`):** For any family of critical minterms
and maxterms on `X` (`x ∈ S_i^x ⊆ X`, `x ∈ T_i^x ⊆ X`), `n ≤ ν(i), μ(i) ≤ n ^ 2`. -/
theorem ds16_obs5_10 {X : Finset Nat} {S T : Nat → Nat → Finset Nat} {i : Nat}
    (hS : ∀ x ∈ X, x ∈ S x i ∧ S x i ⊆ X) (hT : ∀ x ∈ X, x ∈ T x i ∧ T x i ⊆ X) :
    X.card ≤ ds16Nu X S i ∧ ds16Nu X S i ≤ X.card ^ 2 ∧
    X.card ≤ ds16Mu X T i ∧ ds16Mu X T i ≤ X.card ^ 2 := by
  have hlo : ∀ F : Nat → Finset Nat, (∀ x ∈ X, x ∈ F x) → X.card ≤ X.sum fun x => (F x).card := by
    intro F hF
    calc X.card = X.sum (fun _ => 1) := by simp
      _ ≤ X.sum fun x => (F x).card :=
          Finset.sum_le_sum fun x hx => Finset.one_le_card.mpr ⟨x, hF x hx⟩
  have hhi : ∀ F : Nat → Finset Nat, (∀ x ∈ X, F x ⊆ X) →
      X.sum (fun x => (F x).card) ≤ X.card ^ 2 := by
    intro F hF
    calc X.sum (fun x => (F x).card) ≤ X.sum (fun _ => X.card) :=
          Finset.sum_le_sum fun x hx => Finset.card_le_card (hF x hx)
      _ = X.card * X.card := by simp
      _ = X.card ^ 2 := (Nat.pow_two _).symm
  exact ⟨hlo (fun x => S x i) (fun x hx => (hS x hx).1),
         hhi (fun x => S x i) (fun x hx => (hS x hx).2),
         hlo (fun x => T x i) (fun x hx => (hT x hx).1),
         hhi (fun x => T x i) (fun x hx => (hT x hx).2)⟩

/-- **DS16 Proposition 5.11:** If `s ≤ t` are linear terms on `X` and an `∧`-edge `(x, y)` of
`W(s)` becomes an `∨`-edge of `W(t)`, then some minterm `S ∈ MIN(s)` strictly contains a minterm
`S' ∈ MIN(t)` (`S' ⊂ S`). -/
theorem ds16_prop5_11 {s t : LTerm} (hs : s.IsLinear) (ht : t.IsLinear)
    (hvars : s.vars = t.vars) (hle : FnLe s.vars s.evalSet t.evalSet)
    {x y : Nat} (hand : s.andEdge x y) (hor : t.orEdge x y) :
    ∃ S S', IsMinterm s.vars s.evalSet S ∧ IsMinterm t.vars t.evalSet S' ∧ S' ⊂ S := by
  have hx := (LTerm.andEdge_mem_vars hand).1
  have hy := (LTerm.andEdge_mem_vars hand).2
  have hne : x ≠ y := fun heq => LTerm.andEdge_irrefl hs x (heq ▸ hand)
  have hcl : IsCliqueOn s.vars s.andEdge {x, y} := by
    refine ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy), fun a ha b hb hab => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hand
    · exact LTerm.andEdge_symm hand
    · exact (hab rfl).elim
  obtain ⟨S, hSmax, hxyS⟩ := exists_maxClique_superset hcl
  have hSmin : IsMinterm s.vars s.evalSet S := (ds16_thm4_6_minterm hs S).mpr hSmax
  have hm_s : IsMonotoneOn s.vars s.evalSet := fun _ _ h12 _ => LTerm.evalSet_mono h12
  have hm_t : IsMonotoneOn s.vars t.evalSet := fun _ _ h12 _ => LTerm.evalSet_mono h12
  obtain ⟨S', hS'min_s, hS'S⟩ := (ds16_prop4_4 hm_s hm_t).1.mp hle S hSmin
  have hS'min : IsMinterm t.vars t.evalSet S' := hvars ▸ hS'min_s
  have hS'cl : IsCliqueOn t.vars t.andEdge S' := ((ds16_thm4_6_minterm ht S').mp hS'min).1
  refine ⟨S, S', hSmin, hS'min, Finset.ssubset_iff_subset_ne.mpr ⟨hS'S, fun heq => ?_⟩⟩
  subst heq
  have hxS : x ∈ S' := hxyS (Finset.mem_insert_self x {y})
  have hyS : y ∈ S' := hxyS (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  exact (LTerm.orEdge_iff_not_andEdge ht (hvars ▸ hx) (hvars ▸ hy) hne).mp hor (hS'cl.2 x hxS y hyS hne)

/-- **DS16 Proposition 5.12:** If a minterm `S_i ∈ MIN(f_i)` strictly contains a minterm
`S_j ∈ MIN(f_j)` (`S_j ⊂ S_i`) for read-once functions `f_i, f_j` with monotone critical maxterms
`T_i^x ⊆ T_j^x` (`x ∈ T_i^x`), then for some `x ∈ X`, `T_i^x ⊂ T_j^x`. -/
theorem ds16_prop5_12 {X : Finset Nat} {fi fj : Finset Nat → Bool}
    (hmi : IsMonotoneOn X fi) (hmj : IsMonotoneOn X fj)
    (hroi : IsReadOnceOn X fi) (hroj : IsReadOnceOn X fj)
    {Ti Tj : Nat → Finset Nat}
    (hTmax : ∀ x ∈ X, IsMaxterm X fi (Ti x) ∧ IsMaxterm X fj (Tj x) ∧ x ∈ Ti x ∧ Ti x ⊆ Tj x)
    {Si Sj : Finset Nat} (hSi : IsMinterm X fi Si) (hSj : IsMinterm X fj Sj) (hss : Sj ⊂ Si) :
    ∃ x ∈ X, Ti x ⊂ Tj x := by
  obtain ⟨x, hxSi, hxSj⟩ := Finset.exists_of_ssubset hss
  have hxX : x ∈ X := hSi.1 hxSi
  obtain ⟨hTimax, hTjmax, hxTi, hTiTj⟩ := hTmax x hxX
  have hgi : GurvichProp X fi := (ds16_thm4_10 hmi).mp hroi
  have hgj : GurvichProp X fj := (ds16_thm4_10 hmj).mp hroj
  have hc_i : (Si ∩ Ti x).card = 1 := hgi Si (Ti x) hSi hTimax
  have hc_j : (Sj ∩ Tj x).card = 1 := hgj Sj (Tj x) hSj hTjmax
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc_j
  have hy_mem : y ∈ Sj ∩ Tj x := hy ▸ Finset.mem_singleton_self y
  have hySj : y ∈ Sj := (Finset.mem_inter.mp hy_mem).1
  have hyTj : y ∈ Tj x := (Finset.mem_inter.mp hy_mem).2
  have hySi : y ∈ Si := hss.subset hySj
  have hne : y ≠ x := fun heq => hxSj (heq ▸ hySj)
  have hyNTi : y ∉ Ti x := by
    intro hyTi
    have hsub : ({x, y} : Finset Nat) ⊆ Si ∩ Ti x :=
      Finset.insert_subset (Finset.mem_inter.mpr ⟨hxSi, hxTi⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hySi, hyTi⟩))
    have hc2 : 2 ≤ (Si ∩ Ti x).card := by
      calc 2 = ({x, y} : Finset Nat).card := (Finset.card_pair hne.symm).symm
        _ ≤ (Si ∩ Ti x).card := Finset.card_le_card hsub
    omega
  exact ⟨x, hxX, Finset.ssubset_iff_subset_ne.mpr ⟨hTiTj, fun heq => hyNTi (heq ▸ hyTj)⟩⟩

/-- Helper: if two linear terms `s, t` on the same variable set satisfy `s < t` and
`eAnd s ≥ eAnd t`, then at least one `∧`-edge of `s` becomes an `∨`-edge of `t`. -/
theorem exists_andEdge_flip_of_eAnd_ge {s t : LTerm} (hs : s.IsLinear) (ht : t.IsLinear)
    (hvars : s.vars = t.vars) (hlt : FnLt s.vars s.evalSet t.evalSet) (hge : t.eAnd ≤ s.eAnd) :
    ∃ x y, s.andEdge x y ∧ t.orEdge x y := by
  by_contra hno
  push Not at hno
  -- Every ∧-edge of s is also an ∧-edge of t
  have hsub : ((LTerm.webPairs s.vars).filter fun p => s.andEdgeB p.1 p.2) ⊆
      ((LTerm.webPairs t.vars).filter fun p => t.andEdgeB p.1 p.2) := by
    intro p hp
    simp only [Finset.mem_filter, LTerm.webPairs, Finset.mem_product] at hp ⊢
    refine ⟨⟨⟨hvars ▸ hp.1.1.1, hvars ▸ hp.1.1.2⟩, hp.1.2⟩, ?_⟩
    have hne : p.1 ≠ p.2 := Nat.ne_of_lt hp.1.2
    by_contra hna
    exact hno p.1 p.2 hp.2 ((LTerm.orEdge_iff_not_andEdge ht (hvars ▸ hp.1.1.1) (hvars ▸ hp.1.1.2) hne).mpr hna)
  have heq_set : ((LTerm.webPairs s.vars).filter fun p => s.andEdgeB p.1 p.2) =
      ((LTerm.webPairs t.vars).filter fun p => t.andEdgeB p.1 p.2) :=
    Finset.eq_of_subset_of_card_le hsub hge
  -- Therefore s and t have the exact same ∧-edges!
  have hedge : ∀ x y, s.andEdge x y ↔ t.andEdge x y := by
    intro x y
    have hpair : ∀ {a b : Nat}, a < b → (s.andEdge a b ↔ t.andEdge a b) := by
      intro a b hab
      by_cases ha : a ∈ s.vars
      · by_cases hb : b ∈ s.vars
        · have hmem := Finset.ext_iff.mp heq_set (a, b)
          simp only [Finset.mem_filter, LTerm.webPairs, Finset.mem_product, hvars, ha, hb, hab,
            true_and, and_true] at hmem
          have ha' : a ∈ t.vars := hvars ▸ ha
          have hb' : b ∈ t.vars := hvars ▸ hb
          simpa [LTerm.andEdge, ha', hb'] using hmem
        · exact ⟨fun h => (hb (LTerm.andEdge_mem_vars h).2).elim,
            fun h => (hb (hvars ▸ (LTerm.andEdge_mem_vars h).2)).elim⟩
      · exact ⟨fun h => (ha (LTerm.andEdge_mem_vars h).1).elim,
          fun h => (ha (hvars ▸ (LTerm.andEdge_mem_vars h).1)).elim⟩
    rcases lt_trichotomy x y with hlt' | rfl | hgt
    · exact hpair hlt'
    · exact ⟨fun h => (LTerm.andEdge_irrefl hs x h).elim, fun h => (LTerm.andEdge_irrefl ht x h).elim⟩
    · exact ⟨fun h => LTerm.andEdge_symm ((hpair hgt).mp (LTerm.andEdge_symm h)),
        fun h => LTerm.andEdge_symm ((hpair hgt).mpr (LTerm.andEdge_symm h))⟩
  have hac : ACEq s t := (LTerm.ds16_prop3_5 hs ht).mpr ⟨hvars, hedge⟩
  obtain ⟨_, Y, _, h0, h1⟩ := hlt
  rw [hac.evalSet_eq Y, h1] at h0; cases h0

/-- **Repaired DS16 Lemma 5.13 (`[DS16-E4]` — Increasing Measure `μ × e_∧`):** Along any strictly
increasing chain of linear terms `t 0 < t 1 < ··· < t l` on `X` with critical maxterm chains `T`,
`μ` is non-decreasing and at every step `i < l`:
- either `t i` and `t (i + 1)` have `eAnd (t i) < eAnd (t (i + 1))` (with `μ(i) ≤ μ(i + 1)`),
- or `eAnd (t i) = eAnd (t (i + 1))` (repaired branch omitted in DS16!) AND `μ(i) < μ(i + 1)`,
- or `eAnd (t (i + 1)) < eAnd (t i)` AND `μ(i) < μ(i + 1)`.
Hence `(μ(i), eAnd (t i))` is strictly lexicographically increasing at every step. -/
theorem ds16_lem5_13 {X : Finset Nat} {l : Nat} {t : Nat → LTerm}
    (hlin : ∀ i ≤ l, (t i).IsLinear ∧ (t i).vars = X)
    (hstrict : ∀ i < l, FnLt X (t i).evalSet (t (i + 1)).evalSet)
    {T : Nat → Nat → Finset Nat}
    (hTmax : ∀ x ∈ X, ∀ i ≤ l, IsMaxterm X (t i).evalSet (T x i) ∧ x ∈ T x i)
    (hTinc : ∀ x ∈ X, ∀ i < l, T x i ⊆ T x (i + 1))
    {i : Nat} (hi : i < l) :
    ds16Mu X T i < ds16Mu X T (i + 1) ∨
      (ds16Mu X T i = ds16Mu X T (i + 1) ∧ (t i).eAnd < (t (i + 1)).eAnd) := by
  have hle_mu : ds16Mu X T i ≤ ds16Mu X T (i + 1) :=
    Finset.sum_le_sum fun x hx => Finset.card_le_card (hTinc x hx i hi)
  by_cases he : (t i).eAnd < (t (i + 1)).eAnd
  · rcases Nat.lt_or_eq_of_le hle_mu with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, he⟩
  · -- Covers BOTH `eAnd (t i) = eAnd (t (i + 1))` AND `eAnd (t i) > eAnd (t (i + 1))`!
    left
    have hge : (t (i + 1)).eAnd ≤ (t i).eAnd := Nat.le_of_not_lt he
    have hli := hlin i (Nat.le_of_lt hi)
    have hli1 := hlin (i + 1) hi
    have hvars : (t i).vars = (t (i + 1)).vars := hli.2.trans hli1.2.symm
    have hlt_i : FnLt (t i).vars (t i).evalSet (t (i + 1)).evalSet := hli.2.symm ▸ hstrict i hi
    obtain ⟨x, y, hand, hor⟩ := exists_andEdge_flip_of_eAnd_ge hli.1 hli1.1 hvars hlt_i hge
    obtain ⟨S, S', hS, hS', hss⟩ := ds16_prop5_11 hli.1 hli1.1 hvars hlt_i.1 hand hor
    have hmi : IsMonotoneOn X (t i).evalSet := fun _ _ h12 _ => LTerm.evalSet_mono h12
    have hmj : IsMonotoneOn X (t (i + 1)).evalSet := fun _ _ h12 _ => LTerm.evalSet_mono h12
    have hroi : IsReadOnceOn X (t i).evalSet :=
      Or.inr (Or.inr ⟨t i, hli.1, hli.2 ▸ Finset.Subset.refl _, fun _ _ => rfl⟩)
    have hroj : IsReadOnceOn X (t (i + 1)).evalSet :=
      Or.inr (Or.inr ⟨t (i + 1), hli1.1, hli1.2 ▸ Finset.Subset.refl _, fun _ _ => rfl⟩)
    obtain ⟨z, hzX, hzss⟩ := ds16_prop5_12 hmi hmj hroi hroj
      (fun a ha => ⟨(hTmax a ha i (Nat.le_of_lt hi)).1, (hTmax a ha (i + 1) hi).1,
        (hTmax a ha i (Nat.le_of_lt hi)).2, hTinc a ha i hi⟩)
      (hli.2 ▸ hS) (hli1.2 ▸ hS') hss
    exact Finset.sum_lt_sum (fun a ha => Finset.card_le_card (hTinc a ha i hi))
      ⟨z, hzX, Finset.card_lt_card hzss⟩

/-- **Erratum `[DS16-E4]` Equal-`e_∧` Witness (`n = 8`, `e_∧ = 5 → 5`):** Explicit sound, strict,
nontrivial linear inference on `8` variables where `eAnd t0 = 5 = eAnd t1`, showing that the
`e_∧(t_i) = e_∧(t_{i+1})` branch omitted from DS16 Lemma 5.13's proof is nonempty. -/
theorem ds16_E4_equal_eAnd_nontrivial_witness :
    let t0 := LTerm.or (.or (.and (.var 0) (.var 1)) (.and (.var 2) (.var 3)))
                       (.and (.var 4) (.or (.var 5) (.or (.var 6) (.var 7))))
    let t1 := LTerm.or (.and (.or (.var 0) (.var 2)) (.or (.var 1) (.var 3)))
                       (.or (.and (.var 4) (.var 5)) (.or (.var 6) (.var 7)))
    t0.IsLinear ∧ t1.IsLinear ∧ t0.vars = t1.vars ∧ t0.vars.card = 8 ∧
    t0.eAnd = 5 ∧ t1.eAnd = 5 ∧
    FnLt t0.vars t0.evalSet t1.evalSet ∧ ¬ IsTrivial t0 t1 := by
  dsimp only
  have hv0 : (LTerm.or (.or (.and (.var 0) (.var 1)) (.and (.var 2) (.var 3)))
      (.and (.var 4) (.or (.var 5) (.or (.var 6) (.var 7))))).vars =
      {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  refine ⟨(LTerm.isLinearB_eq_true_iff _).mp (by decide),
    (LTerm.isLinearB_eq_true_iff _).mp (by decide), by decide, by decide, by decide, by decide,
    ⟨?_, {0, 3}, by decide, by decide, by decide⟩, ?_⟩
  · have hbool : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
        (((b0 && b1) || (b2 && b3)) || (b4 && (b5 || (b6 || b7)))) = true →
        (((b0 || b2) && (b1 || b3)) || ((b4 && b5) || (b6 || b7))) = true := by decide
    intro Y _ h1
    simpa [LTerm.evalSet, LTerm.eval] using
      hbool (decide (0 ∈ Y)) (decide (1 ∈ Y)) (decide (2 ∈ Y)) (decide (3 ∈ Y))
        (decide (4 ∈ Y)) (decide (5 ∈ Y)) (decide (6 ∈ Y)) (decide (7 ∈ Y))
        (by simpa [LTerm.evalSet, LTerm.eval] using h1)
  · rintro ⟨x, hx, htr⟩
    rw [hv0] at hx htr
    fin_cases hx
    · exact absurd (htr {1} (by decide) (by decide)) (by decide)
    · exact absurd (htr {0} (by decide) (by decide)) (by decide)
    · exact absurd (htr {3} (by decide) (by decide)) (by decide)
    · exact absurd (htr {2} (by decide) (by decide)) (by decide)
    · exact absurd (htr {5} (by decide) (by decide)) (by decide)
    · exact absurd (htr {4} (by decide) (by decide)) (by decide)
    · exact absurd (htr {4} (by decide) (by decide)) (by decide)
    · exact absurd (htr {4} (by decide) (by decide)) (by decide)

/-- Helper: general lexicographic length bound for a sequence `i ↦ (a i, b i)` on `0..l` where
`a i ≤ A`, `b i ≤ B`, and `(a i, b i)` strictly increases lexicographically at every step `i < l`. -/
theorem lex_strict_chain_bound {l A B : Nat} {a b : Nat → Nat}
    (ha : ∀ i ≤ l, a i ≤ A) (hb : ∀ i ≤ l, b i ≤ B)
    (hstep : ∀ i < l, a i < a (i + 1) ∨ (a i = a (i + 1) ∧ b i < b (i + 1))) :
    l ≤ (A + 1) * (B + 1) - 1 := by
  let Φ (i : Nat) : Nat := a i * (B + 1) + b i
  have hΦ_step : ∀ i < l, Φ i < Φ (i + 1) := by
    intro i hi
    rcases hstep i hi with h1 | ⟨h1, h2⟩
    · have hb_i := hb i (Nat.le_of_lt hi)
      have hmul : (a i + 1) * (B + 1) ≤ a (i + 1) * (B + 1) :=
        Nat.mul_le_mul_right (B + 1) h1
      dsimp only [Φ]; rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    · dsimp only [Φ]; rw [h1]; omega
  have hge : ∀ i ≤ l, i ≤ Φ i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
        intro hk
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := hΦ_step k (Nat.lt_of_succ_le hk)
        omega
  have hΦl : Φ l ≤ (A + 1) * (B + 1) - 1 := by
    have ha_l := ha l (Nat.le_refl l)
    have hb_l := hb l (Nat.le_refl l)
    have hmul : a l * (B + 1) ≤ A * (B + 1) := Nat.mul_le_mul_right (B + 1) ha_l
    have hexp : (A + 1) * (B + 1) = A * (B + 1) + B + 1 := by ring
    dsimp only [Φ]; omega
  exact Nat.le_trans (hge l (Nat.le_refl l)) hΦl

/-- **DS16 Theorem 5.9 (Exact Quartic Termination Bound, `[DS16-E4]`):** Every strictly increasing
nontrivial sequence `t 0 < t 1 < ··· < t l` of negation-free constant-free linear terms on a
variable set `X` of cardinality `n = |X|` satisfies
`l ≤ (n^2 - n + 1) * (n * (n - 1) / 2 + 1) - 1` (in particular, `n ≤ 1 → l = 0`, and
`l ≤ n ^ 4` for all `n`). -/
theorem ds16_thm5_9 {X : Finset Nat} {l : Nat} {t : Nat → LTerm}
    (hlin : ∀ i ≤ l, (t i).IsLinear ∧ (t i).vars = X)
    (hstrict : ∀ i < l, FnLt X (t i).evalSet (t (i + 1)).evalSet)
    (hnt : ¬ IsTrivialFn X (t 0).evalSet (t l).evalSet) :
    l ≤ (X.card ^ 2 - X.card + 1) * (X.card * (X.card - 1) / 2 + 1) - 1 := by
  have hmono : ∀ i ≤ l, IsMonotoneOn X (t i).evalSet :=
    fun i _ _ _ h12 _ => LTerm.evalSet_mono h12
  have hro : ∀ i ≤ l, IsReadOnceOn X (t i).evalSet := fun i hi =>
    Or.inr (Or.inr ⟨t i, (hlin i hi).1, (hlin i hi).2 ▸ Finset.Subset.refl _, fun _ _ => rfl⟩)
  obtain ⟨S, T, hST, hSTinter, hSTchain⟩ :=
    ds16_lem5_8 hmono hro (fun i hi => (hstrict i hi).1) hnt
  have hmu_bounds : ∀ i ≤ l, X.card ≤ ds16Mu X T i ∧ ds16Mu X T i ≤ X.card ^ 2 := fun i hi => by
    have hobs := ds16_obs5_10
      (fun x hx => ⟨(hSTinter x hx i hi).1, (hST x hx i hi).1.1⟩)
      (fun x hx => ⟨(hSTinter x hx i hi).2.1, (hST x hx i hi).2.1⟩)
    exact ⟨hobs.2.2.1, hobs.2.2.2⟩
  have he_bounds : ∀ i ≤ l, (t i).eAnd ≤ X.card * (X.card - 1) / 2 := fun i hi => by
    have h33 := LTerm.ds16_prop3_3 (hlin i hi).1
    rw [(hlin i hi).2] at h33; omega
  have ha : ∀ i ≤ l, ds16Mu X T i - X.card ≤ X.card ^ 2 - X.card := fun i hi =>
    Nat.sub_le_sub_right (hmu_bounds i hi).2 X.card
  have hlex : ∀ i < l,
      ds16Mu X T i - X.card < ds16Mu X T (i + 1) - X.card ∨
        (ds16Mu X T i - X.card = ds16Mu X T (i + 1) - X.card ∧ (t i).eAnd < (t (i + 1)).eAnd) := by
    intro i hi
    have h13 := ds16_lem5_13 hlin hstrict
      (fun x hx j hj => ⟨(hST x hx j hj).2, (hSTinter x hx j hj).2.1⟩)
      (fun x hx j hj => (hSTchain x hx j hj).2) hi
    have hlo1 := (hmu_bounds i (Nat.le_of_lt hi)).1
    have hlo2 := (hmu_bounds (i + 1) hi).1
    rcases h13 with hlt | ⟨heq, he⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, he⟩
  exact lex_strict_chain_bound ha he_bounds hlex

/-- Degenerate `n ≤ 1` guard for DS16 Theorem 5.9: when `|X| ≤ 1`, `l = 0`. -/
theorem ds16_thm5_9_card_le_one {X : Finset Nat} {l : Nat} {t : Nat → LTerm}
    (hlin : ∀ i ≤ l, (t i).IsLinear ∧ (t i).vars = X)
    (hstrict : ∀ i < l, FnLt X (t i).evalSet (t (i + 1)).evalSet)
    (hnt : ¬ IsTrivialFn X (t 0).evalSet (t l).evalSet)
    (hcard : X.card ≤ 1) : l = 0 := by
  have hb := ds16_thm5_9 hlin hstrict hnt
  have hpos : 0 < X.card := (hlin 0 (Nat.zero_le l)).2 ▸ (t 0).vars_card_pos
  have h1 : X.card = 1 := by omega
  rw [h1] at hb; simp at hb; exact hb


/-! ## Section 3: `coNP`-Completeness (`Prop. 6.1`, `[DS16-E6]`) and No Complete Linear TRS (`Cor. 6.9`) -/

/-- Self-delimiting Polish-prefix binary encoding of a constant-free linear term `LTerm`. -/
def encodeLTerm : LTerm → List Bool
  | .var v => true :: SATCertificate.unary v
  | .and a b => false :: false :: encodeLTerm a ++ encodeLTerm b
  | .or a b => false :: true :: encodeLTerm a ++ encodeLTerm b

/-- Every encoded `LTerm` has bit-length at least `2`. -/
theorem encodeLTerm_length_ge_two : ∀ t : LTerm, 2 ≤ (encodeLTerm t).length
  | .var _ => by simp [encodeLTerm, SATCertificate.unary]
  | .and _ _ | .or _ _ => by simp [encodeLTerm]

/-- Fuel-bounded Polish-prefix decoder for `LTerm`. -/
def decodeLTerm : Nat → List Bool → Option (LTerm × List Bool)
  | 0, _ => none
  | _ + 1, true :: rest => (SATCertificate.parseUnary rest).map fun p => (.var p.1, p.2)
  | fuel + 1, false :: false :: rest => do
      let (a, r₁) ← decodeLTerm fuel rest
      let (b, r₂) ← decodeLTerm fuel r₁
      pure (.and a b, r₂)
  | fuel + 1, false :: true :: rest => do
      let (a, r₁) ← decodeLTerm fuel rest
      let (b, r₂) ← decodeLTerm fuel r₁
      pure (.or a b, r₂)
  | _ + 1, _ => none

/-- Left inverse of `decodeLTerm` on `encodeLTerm t ++ rest` when `fuel ≥ (encodeLTerm t).length`. -/
theorem decodeLTerm_encodeLTerm : ∀ (t : LTerm) {fuel : Nat} (rest : List Bool),
    (encodeLTerm t).length ≤ fuel → decodeLTerm fuel (encodeLTerm t ++ rest) = some (t, rest)
  | .var v, 0, _, hf => by have := encodeLTerm_length_ge_two (.var v); omega
  | .var v, _ + 1, rest, _ => by simp [encodeLTerm, decodeLTerm, SATCertificate.parseUnary_append]
  | .and a b, 0, _, hf => by have := encodeLTerm_length_ge_two (.and a b); omega
  | .and a b, fuel + 1, rest, hf => by
      have h1 : (encodeLTerm a).length ≤ fuel := by simp [encodeLTerm] at hf; omega
      have h2 : (encodeLTerm b).length ≤ fuel := by simp [encodeLTerm] at hf; omega
      simp only [encodeLTerm, List.cons_append, List.append_assoc, decodeLTerm]
      simp [Bind.bind, Option.bind, decodeLTerm_encodeLTerm a (encodeLTerm b ++ rest) h1,
        decodeLTerm_encodeLTerm b rest h2]
  | .or a b, 0, _, hf => by have := encodeLTerm_length_ge_two (.or a b); omega
  | .or a b, fuel + 1, rest, hf => by
      have h1 : (encodeLTerm a).length ≤ fuel := by simp [encodeLTerm] at hf; omega
      have h2 : (encodeLTerm b).length ≤ fuel := by simp [encodeLTerm] at hf; omega
      simp only [encodeLTerm, List.cons_append, List.append_assoc, decodeLTerm]
      simp [Bind.bind, Option.bind, decodeLTerm_encodeLTerm a (encodeLTerm b ++ rest) h1,
        decodeLTerm_encodeLTerm b rest h2]

/-- Binary encoding of a candidate linear inference pair `(s, t)`. -/
def encodeLinPair (s t : LTerm) : List Bool := encodeLTerm s ++ encodeLTerm t

/-- Total binary decoder for a candidate linear inference pair `(s, t)`. -/
def decodeLinPair (w : List Bool) : Option (LTerm × LTerm) := do
  let (s, r₁) ← decodeLTerm w.length w
  let (t, r₂) ← decodeLTerm w.length r₁
  if r₂.isEmpty then some (s, t) else none

/-- `decodeLinPair` recovers `(s, t)` from `encodeLinPair s t`. -/
@[simp] theorem decodeLinPair_encodeLinPair (s t : LTerm) :
    decodeLinPair (encodeLinPair s t) = some (s, t) := by
  have hs : (encodeLTerm s).length ≤ (encodeLinPair s t).length := by simp [encodeLinPair]
  have ht : (encodeLTerm t).length ≤ (encodeLinPair s t).length := by simp [encodeLinPair]
  have hr2 : decodeLTerm (encodeLinPair s t).length (encodeLTerm t) = some (t, []) := by
    simpa using decodeLTerm_encodeLTerm t [] ht
  unfold decodeLinPair
  rw [show encodeLinPair s t = encodeLTerm s ++ encodeLTerm t from rfl]
  rw [show (encodeLTerm s ++ encodeLTerm t).length = (encodeLinPair s t).length from rfl]
  rw [decodeLTerm_encodeLTerm s (encodeLTerm t) hs]
  simp only [Bind.bind, Option.bind]
  rw [hr2]
  rfl

/-- Binary decision language `L` (`linValidWord`) of sound constant-free negation-free linear
inferences `(s, t)` on `s.vars = t.vars` (DS16 Section 6). -/
def linValidWord (w : List Bool) : Bool :=
  match decodeLinPair w with
  | none => false
  | some (s, t) =>
      s.isLinearB && t.isLinearB && decide (s.vars = t.vars) &&
      decide (∀ Y ∈ s.vars.powerset, s.evalSet Y = true → t.evalSet Y = true)

/-- Exact semantic characterization of `linValidWord` on `encodeLinPair s t`. -/
theorem linValidWord_encodeLinPair (s t : LTerm) :
    linValidWord (encodeLinPair s t) = true ↔
      s.IsLinear ∧ t.IsLinear ∧ s.vars = t.vars ∧ FnLe s.vars s.evalSet t.evalSet := by
  simp only [linValidWord, decodeLinPair_encodeLinPair, Bool.and_eq_true, decide_eq_true_eq,
    LTerm.isLinearB_eq_true_iff, Finset.mem_powerset, FnLe, and_assoc]

/-- Bottom-up RPN-to-NNF stack step on `SATCertificate.bodyTokens` (`0=and, 1=or, 2v+2=pos v,
2v+3=neg v`; `.falsum` expands to `pos n ∧ neg n` with zero constants). -/
def nnfStep (n : Nat) (stk : List (List Nat × List Nat)) (tok : Nat) : List (List Nat × List Nat) :=
  match tok with
  | 0 => ([0, 2 * n + 2, 2 * n + 3], [1, 2 * n + 2, 2 * n + 3]) :: stk
  | 1 => match stk with | (p, q) :: tl => (q, p) :: tl | [] => []
  | 2 => match stk with
      | (p₁, q₁) :: (p₂, q₂) :: tl => (0 :: (p₁ ++ p₂), 1 :: (q₁ ++ q₂)) :: tl
      | _ => []
  | k + 3 => ([2 * k + 2], [2 * k + 3]) :: stk

/-- Positive/negative Polish NNF token lists of a `Formula n` (`pol = true` for `f`, `false` for `¬f`). -/
def nnfToks (n : Nat) : Bool → Formula n → List Nat
  | true, .falsum => [0, 2 * n + 2, 2 * n + 3]
  | false, .falsum => [1, 2 * n + 2, 2 * n + 3]
  | b, .neg g => nnfToks n (!b) g
  | true, .conj g₁ g₂ => 0 :: (nnfToks n true g₁ ++ nnfToks n true g₂)
  | false, .conj g₁ g₂ => 1 :: (nnfToks n false g₁ ++ nnfToks n false g₂)
  | true, .var i => [2 * i.val + 2]
  | false, .var i => [2 * i.val + 3]

private theorem foldl_nnfStep_bodyTokens {n : Nat} (f : Formula n) :
    ∀ stk : List (List Nat × List Nat),
      (SATCertificate.bodyTokens f).reverse.foldl (nnfStep n) stk =
        (nnfToks n true f, nnfToks n false f) :: stk := by
  induction f with
  | falsum => intro stk; rfl
  | var i => intro stk; rfl
  | neg g ih =>
      intro stk
      simp only [SATCertificate.bodyTokens, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ih, nnfStep, nnfToks, Bool.not_true, Bool.not_false]
  | conj g₁ g₂ ih₁ ih₂ =>
      intro stk
      simp only [SATCertificate.bodyTokens, List.reverse_cons, List.reverse_append,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih₂, ih₁, nnfStep, nnfToks]

/-- Prepend dummy clauses `∨ (pos v ∧ neg v)` for every `v = 0..n` so EVERY variable `v ≤ n`
occurs both positively and negatively (`[DS16-E6]` unipolar-variable repair). -/
def wrapDummies (n : Nat) (ts : List Nat) : List Nat :=
  (List.range (n + 1)).foldl (fun acc v => 1 :: 0 :: (2 * v + 2) :: (2 * v + 3) :: acc) ts

/-- Injective fresh variable ID for DS16 Proposition 6.1 (`i, j < B`, `pol < 2`). -/
def varId61 (B v i j pol : Nat) : Nat := 2 * ((v * B + i) * B + j) + pol

/-- Injectivity of `varId61` when `i, j < B` and `pol < 2`. -/
theorem varId61_inj {B v₁ i₁ j₁ p₁ v₂ i₂ j₂ p₂ : Nat}
    (hi₁ : i₁ < B) (hj₁ : j₁ < B) (hp₁ : p₁ < 2)
    (hi₂ : i₂ < B) (hj₂ : j₂ < B) (hp₂ : p₂ < 2)
    (heq : varId61 B v₁ i₁ j₁ p₁ = varId61 B v₂ i₂ j₂ p₂) :
    v₁ = v₂ ∧ i₁ = i₂ ∧ j₁ = j₂ ∧ p₁ = p₂ := by
  unfold varId61 at heq
  have hp : p₁ = p₂ := by omega
  have h1 : (v₁ * B + i₁) * B + j₁ = (v₂ * B + i₂) * B + j₂ := by omega
  have hj : j₁ = j₂ := by
    have hmod := congrArg (· % B) h1
    rw [Nat.mul_comm (v₁ * B + i₁) B, Nat.mul_comm (v₂ * B + i₂) B,
      Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod
    exact hmod
  have h2 : v₁ * B + i₁ = v₂ * B + i₂ := by
    have hdiv := congrArg (· / B) h1
    have hB : 0 < B := by omega
    rw [Nat.mul_comm (v₁ * B + i₁) B, Nat.mul_comm (v₂ * B + i₂) B,
      Nat.mul_add_div hB, Nat.mul_add_div hB,
      Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂, Nat.add_zero, Nat.add_zero] at hdiv
    exact hdiv
  have hi : i₁ = i₂ := by
    have hmod := congrArg (· % B) h2
    rw [Nat.mul_comm v₁ B, Nat.mul_comm v₂ B,
      Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at hmod
    exact hmod
  have hv : v₁ = v₂ := by
    have hdiv := congrArg (· / B) h2
    have hB : 0 < B := by omega
    rw [Nat.mul_comm v₁ B, Nat.mul_comm v₂ B,
      Nat.mul_add_div hB, Nat.mul_add_div hB,
      Nat.div_eq_of_lt hi₁, Nat.div_eq_of_lt hi₂, Nat.add_zero, Nat.add_zero] at hdiv
    exact hdiv
  exact ⟨hv, hi, hj, hp⟩

/-- Left-folded Polish binary chain emitter matching `termBinChain`. -/
def emitBinChain (op : List Bool) : List (List Bool) → List Bool
  | [] => []
  | w :: ws => ws.foldl (fun acc x => op ++ x ++ acc) w

/-- Left-folded `LTerm` binary chain matching `emitBinChain`. -/
def termBinChain (mk : LTerm → LTerm → LTerm) : LTerm → List LTerm → LTerm
  | t0, ts => ts.foldl (fun acc t => mk t acc) t0

private theorem encodeLTerm_termBinChain_or (t0 : LTerm) (ts : List LTerm) :
    encodeLTerm (termBinChain LTerm.or t0 ts) =
      emitBinChain [false, true] (encodeLTerm t0 :: ts.map encodeLTerm) := by
  unfold termBinChain emitBinChain
  induction ts generalizing t0 with
  | nil => rfl
  | cons t1 rest ih =>
      simp only [List.foldl_cons, List.map_cons]
      have h := ih (.or t1 t0)
      simpa [encodeLTerm, List.append_assoc] using h

private theorem encodeLTerm_termBinChain_and (t0 : LTerm) (ts : List LTerm) :
    encodeLTerm (termBinChain LTerm.and t0 ts) =
      emitBinChain [false, false] (encodeLTerm t0 :: ts.map encodeLTerm) := by
  unfold termBinChain emitBinChain
  induction ts generalizing t0 with
  | nil => rfl
  | cons t1 rest ih =>
      simp only [List.foldl_cons, List.map_cons]
      have h := ih (.and t1 t0)
      simpa [encodeLTerm, List.append_assoc] using h

private theorem termBinChain_props (mk : LTerm → LTerm → LTerm)
    (hmk_vars : ∀ a b, (mk a b).vars = a.vars ∪ b.vars)
    (hmk_lin : ∀ a b, (mk a b).IsLinear ↔ a.IsLinear ∧ b.IsLinear ∧ Disjoint a.vars b.vars) :
    ∀ (t0 : LTerm) (ts : List LTerm),
      (termBinChain mk t0 ts).vars = t0.vars ∪ ts.foldr (fun t acc => t.vars ∪ acc) ∅ ∧
      ((t0.IsLinear ∧ (∀ t ∈ ts, t.IsLinear) ∧
        List.Pairwise (fun a b => Disjoint a.vars b.vars) (t0 :: ts)) →
        (termBinChain mk t0 ts).IsLinear) := by
  intro t0 ts
  induction ts generalizing t0 with
  | nil => simp [termBinChain]
  | cons t1 rest ih =>
      have ⟨hv, hl⟩ := ih (mk t1 t0)
      refine ⟨?_, fun ⟨h0, hts, hpw⟩ => ?_⟩
      · simp only [termBinChain, List.foldl_cons] at hv ⊢
        rw [hv, hmk_vars]
        ext x; simp only [List.foldr_cons, Finset.mem_union]; tauto
      · simp only [List.pairwise_cons] at hpw
        have h1 : t1.IsLinear := hts t1 List.mem_cons_self
        have hd01 : Disjoint t1.vars t0.vars := (hpw.1 t1 List.mem_cons_self).symm
        have hmkL : (mk t1 t0).IsLinear := (hmk_lin t1 t0).mpr ⟨h1, h0, hd01⟩
        apply hl ⟨hmkL, fun t ht => hts t (List.mem_cons_of_mem _ ht), ?_⟩
        rw [List.pairwise_cons]
        refine ⟨fun t ht => ?_, hpw.2.2⟩
        rw [hmk_vars, Finset.disjoint_union_left]
        exact ⟨hpw.2.1 t ht, hpw.1 t (List.mem_cons_of_mem _ ht)⟩

private theorem termBinChain_or_evalSet (t0 : LTerm) (ts : List LTerm) (Y : Finset Nat) :
    (termBinChain LTerm.or t0 ts).evalSet Y = true ↔
      t0.evalSet Y = true ∨ ∃ t ∈ ts, t.evalSet Y = true := by
  unfold termBinChain
  induction ts generalizing t0 with
  | nil => simp
  | cons t1 rest ih =>
      simp only [List.foldl_cons, ih, LTerm.evalSet_or, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((h1 | h0) | ⟨t, ht, he⟩)
        · exact Or.inr ⟨t1, Or.inl rfl, h1⟩
        · exact Or.inl h0
        · exact Or.inr ⟨t, Or.inr ht, he⟩
      · rintro (h0 | ⟨t, rfl | ht, he⟩)
        · exact Or.inl (Or.inr h0)
        · exact Or.inl (Or.inl he)
        · exact Or.inr ⟨t, ht, he⟩

private theorem termBinChain_and_evalSet (t0 : LTerm) (ts : List LTerm) (Y : Finset Nat) :
    (termBinChain LTerm.and t0 ts).evalSet Y = true ↔
      t0.evalSet Y = true ∧ ∀ t ∈ ts, t.evalSet Y = true := by
  unfold termBinChain
  induction ts generalizing t0 with
  | nil => simp
  | cons t1 rest ih =>
      simp only [List.foldl_cons, ih, LTerm.evalSet_and, Bool.and_eq_true, List.mem_cons]
      constructor
      · rintro ⟨⟨h1, h0⟩, hrest⟩
        exact ⟨h0, fun t ht => ht.elim (fun h => h ▸ h1) (hrest t)⟩
      · rintro ⟨h0, hall⟩
        exact ⟨⟨hall t1 (Or.inl rfl), h0⟩, fun t ht => hall t (Or.inr ht)⟩

/-- Emit the Polish bits for token index `k` of `ts` in DS16 Proposition 6.1. -/
def emitTok61 (ts : List Nat) (k : Nat) : List Bool :=
  let B := ts.length + 1
  match ts.getD k 0 with
  | 0 => [false, false]
  | 1 => [false, true]
  | m + 2 =>
      let v := m / 2
      if m % 2 == 0 then
        let i := (ts.take k).count (2 * v + 2)
        let q := ts.count (2 * v + 3)
        emitBinChain [false, true]
          ((List.range q).map fun j => true :: SATCertificate.unary (varId61 B v i j 0))
      else
        let j := (ts.take k).count (2 * v + 3)
        let p := ts.count (2 * v + 2)
        emitBinChain [false, true]
          ((List.range p).map fun i => true :: SATCertificate.unary (varId61 B v i j 1))

/-- Emit the complete DS16 Proposition 6.1 linear pair `(sWord, tWord)` from arity `n` and
dummy-wrapped NNF token stream `ts`. -/
def reduceToks61 (n : Nat) (ts : List Nat) : List Bool :=
  let B := ts.length + 1
  let sClauses := (List.range (n + 1)).flatMap fun v =>
    (List.range (ts.count (2 * v + 2))).flatMap fun i =>
      (List.range (ts.count (2 * v + 3))).map fun j =>
        false :: true :: (true :: SATCertificate.unary (varId61 B v i j 0)) ++
          (true :: SATCertificate.unary (varId61 B v i j 1))
  let sWord := emitBinChain [false, false] sClauses
  let tWord := (List.range ts.length).flatMap (emitTok61 ts)
  sWord ++ tWord

/-- Core DS16 Proposition 6.1 reduction from `unSatWord` to `linValidWord` (malformed words map to
`[]`, which `linValidWord` rejects). -/
def reduceUnSat61 (xs : List Bool) : List Bool :=
  if (SATCertificate.evalFormulaNat xs 0).isSome then
    let st := SATCertificate.tokenize xs
    let n := st.2.1
    let stk := st.2.2.2.foldl (nnfStep n) []
    let negToks := match stk with | (_, q) :: _ => q | [] => []
    reduceToks61 n (wrapDummies n negToks)
  else []

/-- Core DS16 Proposition 6.1 reduction from `coSatWord` to `linValidWord` (malformed words map to
`encodeLinPair (.var 0) (.var 0)`, which `linValidWord` accepts). -/
def reduceCoSat61 (xs : List Bool) : List Bool :=
  if (SATCertificate.evalFormulaNat xs 0).isSome then
    let st := SATCertificate.tokenize xs
    let n := st.2.1
    let stk := st.2.2.2.foldl (nnfStep n) []
    let negToks := match stk with | (_, q) :: _ => q | [] => []
    reduceToks61 n (wrapDummies n negToks)
  else encodeLinPair (.var 0) (.var 0)

private theorem wrapDummies_counts (n : Nat) (base : List Nat) :
    ∀ v ≤ n, 1 ≤ (wrapDummies n base).count (2 * v + 2) ∧ 1 ≤ (wrapDummies n base).count (2 * v + 3) := by
  have hgen : ∀ m, ∀ v < m,
      1 ≤ ((List.range m).foldl (fun acc u => 1 :: 0 :: (2 * u + 2) :: (2 * u + 3) :: acc) base).count (2 * v + 2) ∧
      1 ≤ ((List.range m).foldl (fun acc u => 1 :: 0 :: (2 * u + 2) :: (2 * u + 3) :: acc) base).count (2 * v + 3) := by
    intro m
    induction m with
    | zero => intro v hv; omega
    | succ m ih =>
        intro v hv
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases hvm : v < m
        · have ⟨h1, h2⟩ := ih v hvm
          simp only [List.count_cons]; omega
        · obtain rfl : v = m := by omega
          simp [List.count_cons]
  intro v hv; exact hgen (n + 1) v (by omega)

private theorem wrapDummies_length (n : Nat) (base : List Nat) :
    (wrapDummies n base).length = 4 * (n + 1) + base.length := by
  have hgen : ∀ m,
      ((List.range m).foldl (fun acc u => 1 :: 0 :: (2 * u + 2) :: (2 * u + 3) :: acc) base).length =
        4 * m + base.length := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp only [List.length_cons, ih]; omega
  exact hgen (n + 1)

private theorem nnfToks_length_le {n : Nat} : ∀ (b : Bool) (f : Formula n),
    (nnfToks n b f).length ≤ 3 * (SATCertificate.bodyTokens f).length
  | true, .falsum | false, .falsum => by simp [nnfToks, SATCertificate.bodyTokens]
  | b, .neg g => by
      have ih := nnfToks_length_le (!b) g
      simp only [nnfToks, SATCertificate.bodyTokens, List.length_cons]; omega
  | true, .conj g₁ g₂ => by
      have h1 := nnfToks_length_le true g₁
      have h2 := nnfToks_length_le true g₂
      simp only [nnfToks, SATCertificate.bodyTokens, List.length_cons, List.length_append]; omega
  | false, .conj g₁ g₂ => by
      have h1 := nnfToks_length_le false g₁
      have h2 := nnfToks_length_le false g₂
      simp only [nnfToks, SATCertificate.bodyTokens, List.length_cons, List.length_append]; omega
  | true, .var _ | false, .var _ => by simp [nnfToks, SATCertificate.bodyTokens]

private theorem bodyTokens_length_le_encodeBody {n : Nat} : ∀ f : Formula n,
    (SATCertificate.bodyTokens f).length ≤ (SATCertificate.encodeBody f).length
  | .falsum => by simp [SATCertificate.bodyTokens, SATCertificate.encodeBody]
  | .neg g => by
      have ih := bodyTokens_length_le_encodeBody g
      simp only [SATCertificate.bodyTokens, SATCertificate.encodeBody, List.length_cons, List.length_append]; omega
  | .conj g₁ g₂ => by
      have h1 := bodyTokens_length_le_encodeBody g₁
      have h2 := bodyTokens_length_le_encodeBody g₂
      simp only [SATCertificate.bodyTokens, SATCertificate.encodeBody, List.length_cons, List.length_append]; omega
  | .var i => by simp [SATCertificate.bodyTokens, SATCertificate.encodeBody, SATCertificate.unary]

private theorem emitBinChain_length_le (op : List Bool) (ws : List (List Bool)) (M : Nat)
    (hM : ∀ w ∈ ws, w.length ≤ M) :
    (emitBinChain op ws).length ≤ ws.length * (op.length + M) := by
  cases ws with
  | nil => simp [emitBinChain]
  | cons w0 rest =>
      have hfold : ∀ (acc : List Bool) (xs : List (List Bool)),
          (∀ w ∈ xs, w.length ≤ M) →
          (xs.foldl (fun a x => op ++ x ++ a) acc).length ≤ acc.length + xs.length * (op.length + M) := by
        intro acc xs hxs
        induction xs generalizing acc with
        | nil => simp
        | cons x tl ih =>
            simp only [List.foldl_cons, List.length_cons]
            have hx := hxs x List.mem_cons_self
            have h1 := ih (op ++ x ++ acc) (fun w hw => hxs w (List.mem_cons_of_mem _ hw))
            simp only [List.length_append] at h1
            have : (tl.length + 1) * (op.length + M) = tl.length * (op.length + M) + (op.length + M) := by ring
            omega
      have h0 := hM w0 List.mem_cons_self
      have h1 := hfold w0 rest (fun w hw => hM w (List.mem_cons_of_mem _ hw))
      simp only [emitBinChain, List.length_cons]
      have : (rest.length + 1) * (op.length + M) = rest.length * (op.length + M) + (op.length + M) := by ring
      omega

private theorem flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (M : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ M) : (l.flatMap f).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ha := h a List.mem_cons_self
      have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have : (tl.length + 1) * M = tl.length * M + M := by ring
      omega

private theorem nnfToks_lt {n : Nat} : ∀ (b : Bool) (f : Formula n),
    ∀ tok ∈ nnfToks n b f, tok < 2 * (n + 1) + 2
  | true, .falsum, tok, ht | false, .falsum, tok, ht => by
      simp only [nnfToks, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> omega
  | b, .neg g, tok, ht => by simp only [nnfToks] at ht; exact nnfToks_lt (!b) g tok ht
  | true, .conj g₁ g₂, tok, ht | false, .conj g₁ g₂, tok, ht => by
      simp only [nnfToks, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | h1 | h2
      · omega
      · exact nnfToks_lt _ g₁ tok h1
      · exact nnfToks_lt _ g₂ tok h2
  | true, .var i, tok, ht | false, .var i, tok, ht => by
      simp only [nnfToks, List.mem_singleton] at ht; subst ht; have := i.isLt; omega

private theorem wrapDummies_lt (n : Nat) (base : List Nat)
    (hb : ∀ tok ∈ base, tok < 2 * (n + 1) + 2) :
    ∀ tok ∈ wrapDummies n base, tok < 2 * (n + 1) + 2 := by
  have hgen : ∀ m ≤ n + 1, ∀ tok ∈ (List.range m).foldl
      (fun acc u => 1 :: 0 :: (2 * u + 2) :: (2 * u + 3) :: acc) base, tok < 2 * (n + 1) + 2 := by
    intro m; induction m with
    | zero => intro _ tok ht; exact hb tok ht
    | succ m ih =>
        intro hm tok ht
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | rfl | rfl | rfl | hrest
        · omega
        · omega
        · omega
        · omega
        · exact ih (by omega) tok hrest
  exact hgen (n + 1) (Nat.le_refl _)

private theorem reduceToks61_length_le {n : Nat} (f : Formula n) :
    (reduceToks61 n (wrapDummies n (nnfToks n false f))).length ≤
      60000 * ((SATCertificate.encodeFormula f).length + 1) ^ 6 := by
  let ts := wrapDummies n (nnfToks n false f)
  let B := ts.length + 1
  have hts_lt : ∀ tok ∈ ts, tok < 2 * (n + 1) + 2 :=
    wrapDummies_lt n _ (nnfToks_lt false f)
  have hcnt_le : ∀ tok, ts.count tok ≤ ts.length := fun tok => List.count_le_length
  set L := (SATCertificate.encodeFormula f).length + 1
  have hL1 : 1 ≤ L := by omega
  have hn_le : n + 1 ≤ L := by
    have : (SATCertificate.encodeFormula f).length = n + 1 + (SATCertificate.encodeBody f).length := by
      simp [SATCertificate.encodeFormula, SATCertificate.unary]; omega
    omega
  have hts_le : ts.length ≤ 7 * L := by
    have h1 : ts.length = 4 * (n + 1) + (nnfToks n false f).length :=
      wrapDummies_length n (nnfToks n false f)
    have h2 := nnfToks_length_le false f
    have h3 := bodyTokens_length_le_encodeBody f
    have h4 : (SATCertificate.encodeBody f).length ≤ L := by
      simp only [L, SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length]; omega
    omega
  have hB_le : B ≤ 8 * L := by dsimp only [B]; omega
  have hvid_le : ∀ v i j p, v < n + 1 → i < B → j < B → p < 2 →
      varId61 B v i j p + 2 ≤ 150 * L ^ 3 := by
    intro v i j p hv hi hj hp
    unfold varId61
    have h1 : v * B + i ≤ (n + 1) * B := by
      have : (v + 1) * B ≤ (n + 1) * B := Nat.mul_le_mul_right B hv
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h2 : (v * B + i) * B + j ≤ (n + 1) * B * B + B := by
      exact Nat.add_le_add (Nat.mul_le_mul_right B h1) (Nat.le_of_lt hj)
    have h3 : (n + 1) * B * B ≤ L * (8 * L) * (8 * L) :=
      Nat.mul_le_mul (Nat.mul_le_mul hn_le hB_le) hB_le
    have hL3 : L ≤ L ^ 3 := by
      calc L = L ^ 1 := (Nat.pow_one L).symm
        _ ≤ L ^ 3 := Nat.pow_le_pow_right hL1 (by omega)
    have h1L3 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL1
    have h64 : L * (8 * L) * (8 * L) = 64 * L ^ 3 := by ring
    omega
  let sClauses := (List.range (n + 1)).flatMap fun v =>
    (List.range (ts.count (2 * v + 2))).flatMap fun i =>
      (List.range (ts.count (2 * v + 3))).map fun j =>
        false :: true :: (true :: SATCertificate.unary (varId61 B v i j 0)) ++
          (true :: SATCertificate.unary (varId61 B v i j 1))
  have hsCl_each : ∀ w ∈ sClauses, w.length ≤ 302 * L ^ 3 := by
    intro w hw
    simp only [sClauses, List.mem_flatMap, List.mem_map, List.mem_range] at hw
    obtain ⟨v, hv, i, hi, j, hj, rfl⟩ := hw
    have hiB : i < B := by have := hcnt_le (2 * v + 2); omega
    have hjB : j < B := by have := hcnt_le (2 * v + 3); omega
    have h0 := hvid_le v i j 0 hv hiB hjB (by omega)
    have h1 := hvid_le v i j 1 hv hiB hjB (by omega)
    simp only [List.length_cons, List.length_append, SATCertificate.unary_length]; omega
  have hsCl_len : sClauses.length ≤ 49 * L ^ 3 := by
    have h1 : sClauses.length ≤ (n + 1) * (ts.length * ts.length) := by
      have houter := flatMap_length_le (List.range (n + 1)) (fun v =>
        (List.range (ts.count (2 * v + 2))).flatMap fun i =>
          (List.range (ts.count (2 * v + 3))).map fun j =>
            false :: true :: (true :: SATCertificate.unary (varId61 B v i j 0)) ++
              (true :: SATCertificate.unary (varId61 B v i j 1)))
        (ts.length * ts.length) (fun v _ => by
          have hmid := flatMap_length_le (List.range (ts.count (2 * v + 2))) (fun i =>
            (List.range (ts.count (2 * v + 3))).map fun j =>
              false :: true :: (true :: SATCertificate.unary (varId61 B v i j 0)) ++
                (true :: SATCertificate.unary (varId61 B v i j 1)))
            ts.length (fun i _ => by simp only [List.length_map, List.length_range]; exact hcnt_le _)
          simp only [List.length_range] at hmid
          exact Nat.le_trans hmid (Nat.mul_le_mul_right ts.length (hcnt_le _)))
      simpa only [sClauses, List.length_range] using houter
    have h2 : (n + 1) * (ts.length * ts.length) ≤ L * ((7 * L) * (7 * L)) :=
      Nat.mul_le_mul hn_le (Nat.mul_le_mul hts_le hts_le)
    have h3 : L * ((7 * L) * (7 * L)) = 49 * L ^ 3 := by ring
    omega
  have hsWord_le : (emitBinChain [false, false] sClauses).length ≤ 15000 * L ^ 6 := by
    have h1 := emitBinChain_length_le [false, false] sClauses (302 * L ^ 3) hsCl_each
    have h2 : sClauses.length * (2 + 302 * L ^ 3) ≤ (49 * L ^ 3) * (304 * L ^ 3) := by
      have : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL1
      exact Nat.mul_le_mul hsCl_len (by omega)
    have h3 : (49 * L ^ 3) * (304 * L ^ 3) = 14896 * L ^ 6 := by ring
    have h1' : (emitBinChain [false, false] sClauses).length ≤ sClauses.length * (2 + 302 * L ^ 3) := by
      simpa [show ([false, false] : List Bool).length = 2 from rfl] using h1
    omega
  have htTok_le : ∀ k ∈ List.range ts.length, (emitTok61 ts k).length ≤ 1100 * L ^ 4 := by
    intro k hk
    rw [List.mem_range] at hk
    unfold emitTok61
    have htk_mem : ts.getD k 0 ∈ ts := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
    have htk_lt := hts_lt _ htk_mem
    have hL4 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L hL1
    cases hm : ts.getD k 0 with
    | zero => simp; omega
    | succ r =>
        cases r with
        | zero => simp; omega
        | succ m =>
            rw [hm] at htk_lt
            have hv : m / 2 < n + 1 := by omega
            dsimp only
            split_ifs with hmod
            · have hiB : (ts.take k).count (2 * (m / 2) + 2) < B := by
                have : (ts.take k).count (2 * (m / 2) + 2) ≤ (ts.take k).length := List.count_le_length
                have : (ts.take k).length ≤ ts.length := by rw [List.length_take]; exact Nat.min_le_right _ _
                omega
              have heach : ∀ w ∈ (List.range (ts.count (2 * (m / 2) + 3))).map
                  (fun j => true :: SATCertificate.unary
                    (varId61 (ts.length + 1) (m / 2) ((ts.take k).count (2 * (m / 2) + 2)) j 0)),
                  w.length ≤ 150 * L ^ 3 := by
                intro w hw; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
                rw [List.mem_range] at hj
                have hjB : j < B := by have := hcnt_le (2 * (m / 2) + 3); omega
                have h0 := hvid_le (m / 2) _ j 0 hv hiB hjB (by omega)
                simp only [List.length_cons, SATCertificate.unary_length]
                dsimp only [B] at h0; omega
              have h1 := emitBinChain_length_le [false, true] _ (150 * L ^ 3) heach
              simp only [List.length_map, List.length_range,
                show ([false, true] : List Bool).length = 2 from rfl] at h1
              have h2 : ts.count (2 * (m / 2) + 3) * (2 + 150 * L ^ 3) ≤ (7 * L) * (152 * L ^ 3) := by
                have : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL1
                exact Nat.mul_le_mul (Nat.le_trans (hcnt_le _) hts_le) (by omega)
              have h3 : (7 * L) * (152 * L ^ 3) = 1064 * L ^ 4 := by ring
              omega
            · have hjB : (ts.take k).count (2 * (m / 2) + 3) < B := by
                have : (ts.take k).count (2 * (m / 2) + 3) ≤ (ts.take k).length := List.count_le_length
                have : (ts.take k).length ≤ ts.length := by rw [List.length_take]; exact Nat.min_le_right _ _
                omega
              have heach : ∀ w ∈ (List.range (ts.count (2 * (m / 2) + 2))).map
                  (fun i => true :: SATCertificate.unary
                    (varId61 (ts.length + 1) (m / 2) i ((ts.take k).count (2 * (m / 2) + 3)) 1)),
                  w.length ≤ 150 * L ^ 3 := by
                intro w hw; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
                rw [List.mem_range] at hi
                have hiB : i < B := by have := hcnt_le (2 * (m / 2) + 2); omega
                have h0 := hvid_le (m / 2) i _ 1 hv hiB hjB (by omega)
                simp only [List.length_cons, SATCertificate.unary_length]
                dsimp only [B] at h0; omega
              have h1 := emitBinChain_length_le [false, true] _ (150 * L ^ 3) heach
              simp only [List.length_map, List.length_range,
                show ([false, true] : List Bool).length = 2 from rfl] at h1
              have h2 : ts.count (2 * (m / 2) + 2) * (2 + 150 * L ^ 3) ≤ (7 * L) * (152 * L ^ 3) := by
                have : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL1
                exact Nat.mul_le_mul (Nat.le_trans (hcnt_le _) hts_le) (by omega)
              have h3 : (7 * L) * (152 * L ^ 3) = 1064 * L ^ 4 := by ring
              omega
  have htWord_le : ((List.range ts.length).flatMap (emitTok61 ts)).length ≤ 7700 * L ^ 6 := by
    have h1 := flatMap_length_le (List.range ts.length) (emitTok61 ts) (1100 * L ^ 4) htTok_le
    simp only [List.length_range] at h1
    have h2 : ts.length * (1100 * L ^ 4) ≤ (7 * L) * (1100 * L ^ 4) := Nat.mul_le_mul_right _ hts_le
    have h3 : (7 * L) * (1100 * L ^ 4) = 7700 * L ^ 5 := by ring
    have h56 : L ^ 5 ≤ L ^ 6 := Nat.pow_le_pow_right hL1 (by omega)
    have h4 : 7700 * L ^ 5 ≤ 7700 * L ^ 6 := Nat.mul_le_mul_left 7700 h56
    omega
  simp only [reduceToks61, List.length_append]
  change (emitBinChain [false, false] sClauses).length +
    ((List.range ts.length).flatMap (emitTok61 ts)).length ≤ 60000 * L ^ 6
  omega

private theorem buildS61_spec (n : Nat) (ts : List Nat)
    (hcnt_pos : ∀ v ≤ n, 1 ≤ ts.count (2 * v + 2) ∧ 1 ≤ ts.count (2 * v + 3)) :
    let B := ts.length + 1
    ∃ S : LTerm,
      encodeLTerm S = emitBinChain [false, false]
        ((List.range (n + 1)).flatMap fun v =>
          (List.range (ts.count (2 * v + 2))).flatMap fun i =>
            (List.range (ts.count (2 * v + 3))).map fun j =>
              false :: true :: (true :: SATCertificate.unary (varId61 B v i j 0)) ++
                (true :: SATCertificate.unary (varId61 B v i j 1))) ∧
      S.IsLinear ∧
      (∀ z, z ∈ S.vars ↔ ∃ v i j p, v < n + 1 ∧ i < ts.count (2 * v + 2) ∧
        j < ts.count (2 * v + 3) ∧ p < 2 ∧ z = varId61 B v i j p) ∧
      (∀ Y, S.evalSet Y = true ↔ ∀ v i j, v < n + 1 → i < ts.count (2 * v + 2) →
        j < ts.count (2 * v + 3) → varId61 B v i j 0 ∈ Y ∨ varId61 B v i j 1 ∈ Y) := by
  intro B
  have hcnt_le : ∀ tok, ts.count tok ≤ ts.length := fun tok => List.count_le_length
  -- Build S : LTerm directly matching `sWord`
  let sTriples : List (Nat × Nat × Nat) :=
    (List.range (n + 1)).flatMap fun v =>
      (List.range (ts.count (2 * v + 2))).flatMap fun i =>
        (List.range (ts.count (2 * v + 3))).map fun j => (v, i, j)
  let mkSClause : Nat × Nat × Nat → LTerm := fun ⟨v, i, j⟩ =>
    .or (.var (varId61 B v i j 0)) (.var (varId61 B v i j 1))
  have hsTriples_ne : sTriples ≠ [] := by
    intro h
    have hmem : (0, 0, 0) ∈ sTriples := by
      simp only [sTriples, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨0, by omega, 0, (hcnt_pos 0 (Nat.zero_le n)).1, 0, (hcnt_pos 0 (Nat.zero_le n)).2, rfl⟩
    rw [h] at hmem; cases hmem
  obtain ⟨tr0, trRest, hsTr_eq⟩ := List.exists_cons_of_ne_nil hsTriples_ne
  let S : LTerm := termBinChain LTerm.and (mkSClause tr0) (trRest.map mkSClause)
  have hS_enc : encodeLTerm S = emitBinChain [false, false]
      ((List.range (n + 1)).flatMap fun v =>
        (List.range (ts.count (2 * v + 2))).flatMap fun i =>
          (List.range (ts.count (2 * v + 3))).map fun j =>
            false :: true :: (true :: SATCertificate.unary (varId61 B v i j 0)) ++
              (true :: SATCertificate.unary (varId61 B v i j 1))) := by
    have hmap_eq : (sTriples.map (fun p => encodeLTerm (mkSClause p))) =
        ((List.range (n + 1)).flatMap fun v =>
          (List.range (ts.count (2 * v + 2))).flatMap fun i =>
            (List.range (ts.count (2 * v + 3))).map fun j =>
              false :: true :: (true :: SATCertificate.unary (varId61 B v i j 0)) ++
                (true :: SATCertificate.unary (varId61 B v i j 1))) := by
      simp [sTriples, mkSClause, encodeLTerm, List.map_flatMap, Function.comp_def]
    rw [← hmap_eq, hsTr_eq, List.map_cons]
    have hcomp : List.map (fun p => encodeLTerm (mkSClause p)) trRest =
        (trRest.map mkSClause).map encodeLTerm := by
      simp [List.map_map, Function.comp_def]
    rw [hcomp]
    exact encodeLTerm_termBinChain_and (mkSClause tr0) (trRest.map mkSClause)
  have hsTr_nodup : sTriples.Nodup := by
    have h1 : ∀ v, ((List.range (ts.count (2 * v + 2))).flatMap fun i =>
        (List.range (ts.count (2 * v + 3))).map fun j => (v, i, j)).Nodup := by
      intro v
      rw [List.nodup_flatMap]
      refine ⟨fun i _ => (List.nodup_range).map (fun j₁ j₂ h => by cases h; rfl), ?_⟩
      refine (List.nodup_range).imp fun {i₁ i₂} hne x hx₁ hx₂ => ?_
      simp only [List.mem_map] at hx₁ hx₂
      obtain ⟨j₁, _, rfl⟩ := hx₁; obtain ⟨j₂, _, heq⟩ := hx₂
      cases heq; exact hne rfl
    rw [List.nodup_flatMap]
    refine ⟨fun v _ => h1 v, (List.nodup_range).imp fun {v₁ v₂} hne x hx₁ hx₂ => ?_⟩
    simp only [List.mem_flatMap, List.mem_map] at hx₁ hx₂
    obtain ⟨_, _, _, _, rfl⟩ := hx₁; obtain ⟨_, _, _, _, heq⟩ := hx₂
    cases heq; exact hne rfl
  have hsTr_mem : ∀ v i j, (v, i, j) ∈ sTriples ↔
      v < n + 1 ∧ i < ts.count (2 * v + 2) ∧ j < ts.count (2 * v + 3) := by
    intro v i j; simp [sTriples]
  have hS_lin_vars : S.IsLinear ∧
      (∀ z, z ∈ S.vars ↔ ∃ v i j p, v < n + 1 ∧ i < ts.count (2 * v + 2) ∧
        j < ts.count (2 * v + 3) ∧ p < 2 ∧ z = varId61 B v i j p) ∧
      (∀ Y, S.evalSet Y = true ↔ ∀ v i j, v < n + 1 → i < ts.count (2 * v + 2) →
        j < ts.count (2 * v + 3) → varId61 B v i j 0 ∈ Y ∨ varId61 B v i j 1 ∈ Y) := by
    have ⟨hvS, hlS⟩ := termBinChain_props LTerm.and (fun _ _ => rfl) (fun _ _ => Iff.rfl)
      (mkSClause tr0) (trRest.map mkSClause)
    have hcl_lin : ∀ tr ∈ sTriples, (mkSClause tr).IsLinear := by
      rintro ⟨v, i, j⟩ htr
      obtain ⟨_, hi, hj⟩ := (hsTr_mem v i j).mp htr
      have hiB : i < B := by have := hcnt_le (2 * v + 2); omega
      have hjB : j < B := by have := hcnt_le (2 * v + 3); omega
      refine ⟨trivial, trivial, Finset.disjoint_singleton.mpr fun heq => ?_⟩
      have h4 := varId61_inj hiB hjB (by omega) hiB hjB (by omega) heq
      omega
    have hpw_S : List.Pairwise (fun a b => Disjoint a.vars b.vars) (mkSClause tr0 :: trRest.map mkSClause) := by
      rw [← List.map_cons, ← hsTr_eq, List.pairwise_map]
      exact List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
        have hne : sTriples[a] ≠ sTriples[b] := fun h =>
          (Nat.ne_of_lt hab) (congrArg Fin.val
            ((List.nodup_iff_injective_getElem.mp hsTr_nodup) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h))
        rcases ha_eq : sTriples[a] with ⟨v₁, i₁, j₁⟩
        rcases hb_eq : sTriples[b] with ⟨v₂, i₂, j₂⟩
        obtain ⟨_, hi₁, hj₁⟩ := (hsTr_mem v₁ i₁ j₁).mp (ha_eq ▸ List.getElem_mem ha)
        obtain ⟨_, hi₂, hj₂⟩ := (hsTr_mem v₂ i₂ j₂).mp (hb_eq ▸ List.getElem_mem hb)
        have hi₁B : i₁ < B := by have := hcnt_le (2 * v₁ + 2); omega
        have hj₁B : j₁ < B := by have := hcnt_le (2 * v₁ + 3); omega
        have hi₂B : i₂ < B := by have := hcnt_le (2 * v₂ + 2); omega
        have hj₂B : j₂ < B := by have := hcnt_le (2 * v₂ + 3); omega
        simp only [mkSClause, LTerm.vars, Finset.disjoint_left, Finset.mem_union, Finset.mem_singleton]
        rintro z (rfl | rfl) (h | h)
        all_goals
          have ⟨e1, e2, e3, e4⟩ := varId61_inj hi₁B hj₁B (by omega) hi₂B hj₂B (by omega) h
          first | omega | (subst e1 e2 e3; exact hne (ha_eq.trans hb_eq.symm))
    have hfoldr_mem : ∀ (l : List (Nat × Nat × Nat)) (z : Nat),
        z ∈ (l.map mkSClause).foldr (fun t acc => t.vars ∪ acc) ∅ ↔
          ∃ tr ∈ l, z ∈ (mkSClause tr).vars := by
      intro l z; induction l with
      | nil => simp
      | cons a tl ih => simp [ih]
    refine ⟨hlS ⟨hcl_lin tr0 (hsTr_eq ▸ List.mem_cons_self),
      fun t ht => by
        obtain ⟨tr, htr, rfl⟩ := List.mem_map.mp ht
        exact hcl_lin tr (hsTr_eq ▸ List.mem_cons_of_mem _ htr),
      hpw_S⟩, fun z => ?_, fun Y => ?_⟩
    · rw [hvS, Finset.mem_union, hfoldr_mem]
      constructor
      · rintro (hz0 | ⟨tr, htr, hztr⟩)
        · have hmem : tr0 ∈ sTriples := hsTr_eq ▸ List.mem_cons_self
          rcases tr0 with ⟨v, i, j⟩; obtain ⟨hv, hi, hj⟩ := (hsTr_mem v i j).mp hmem
          simp only [mkSClause, LTerm.vars, Finset.mem_union, Finset.mem_singleton] at hz0
          rcases hz0 with rfl | rfl
          · exact ⟨v, i, j, 0, hv, hi, hj, by omega, rfl⟩
          · exact ⟨v, i, j, 1, hv, hi, hj, by omega, rfl⟩
        · have hmem : tr ∈ sTriples := hsTr_eq ▸ List.mem_cons_of_mem _ htr
          rcases tr with ⟨v, i, j⟩; obtain ⟨hv, hi, hj⟩ := (hsTr_mem v i j).mp hmem
          simp only [mkSClause, LTerm.vars, Finset.mem_union, Finset.mem_singleton] at hztr
          rcases hztr with rfl | rfl
          · exact ⟨v, i, j, 0, hv, hi, hj, by omega, rfl⟩
          · exact ⟨v, i, j, 1, hv, hi, hj, by omega, rfl⟩
      · rintro ⟨v, i, j, p, hv, hi, hj, hp, rfl⟩
        have hmem : (v, i, j) ∈ sTriples := (hsTr_mem v i j).mpr ⟨hv, hi, hj⟩
        rw [hsTr_eq, List.mem_cons] at hmem
        have hzp : varId61 B v i j p ∈ (mkSClause (v, i, j)).vars := by
          have : p = 0 ∨ p = 1 := by omega
          rcases this with rfl | rfl <;> simp [mkSClause, LTerm.vars]
        rcases hmem with heq | hrest
        · exact Or.inl (heq ▸ hzp)
        · exact Or.inr ⟨(v, i, j), hrest, hzp⟩
    · rw [termBinChain_and_evalSet]
      constructor
      · rintro ⟨h0, hrest⟩ v i j hv hi hj
        have hmem : (v, i, j) ∈ sTriples := (hsTr_mem v i j).mpr ⟨hv, hi, hj⟩
        rw [hsTr_eq, List.mem_cons] at hmem
        have hev : (mkSClause (v, i, j)).evalSet Y = true :=
          hmem.elim (fun h => h ▸ h0) (fun h => hrest _ (List.mem_map_of_mem h))
        simpa [mkSClause, LTerm.evalSet_or, LTerm.evalSet_var] using hev
      · intro hall
        refine ⟨?_, fun t ht => ?_⟩
        · have hmem : tr0 ∈ sTriples := hsTr_eq ▸ List.mem_cons_self
          rcases tr0 with ⟨v, i, j⟩; obtain ⟨hv, hi, hj⟩ := (hsTr_mem v i j).mp hmem
          simpa [mkSClause, LTerm.evalSet_or, LTerm.evalSet_var] using hall v i j hv hi hj
        · obtain ⟨⟨v, i, j⟩, htr, rfl⟩ := List.mem_map.mp ht
          obtain ⟨hv, hi, hj⟩ := (hsTr_mem v i j).mp (hsTr_eq ▸ List.mem_cons_of_mem _ htr)
          simpa [mkSClause, LTerm.evalSet_or, LTerm.evalSet_var] using hall v i j hv hi hj
  exact ⟨S, hS_enc, hS_lin_vars⟩

private def tSlice61 (ts : List Nat) (off len : Nat) : List Bool :=
  (List.range len).flatMap fun r => emitTok61 ts (off + r)

private def mkPosLit61 (ts : List Nat) (v i : Nat) : LTerm :=
  let B := ts.length + 1
  termBinChain LTerm.or (.var (varId61 B v i 0 0))
    ((List.range (ts.count (2 * v + 3) - 1)).map fun j => .var (varId61 B v i (j + 1) 0))

private def mkNegLit61 (ts : List Nat) (v j : Nat) : LTerm :=
  let B := ts.length + 1
  termBinChain LTerm.or (.var (varId61 B v 0 j 1))
    ((List.range (ts.count (2 * v + 2) - 1)).map fun i => .var (varId61 B v (i + 1) j 1))

private def InSlice61 (n : Nat) (ts pre body : List Nat) (z : Nat) : Prop :=
  let B := ts.length + 1
  ∃ v i j p, v < n + 1 ∧ i < ts.count (2 * v + 2) ∧ j < ts.count (2 * v + 3) ∧ p < 2 ∧
    z = varId61 B v i j p ∧
    ((p = 0 ∧ pre.count (2 * v + 2) ≤ i ∧ i < (pre ++ body).count (2 * v + 2)) ∨
     (p = 1 ∧ pre.count (2 * v + 3) ≤ j ∧ j < (pre ++ body).count (2 * v + 3)))

private theorem mkLits61_spec (n : Nat) (ts : List Nat)
    (hcnt_pos : ∀ v ≤ n, 1 ≤ ts.count (2 * v + 2) ∧ 1 ≤ ts.count (2 * v + 3)) :
    let B := ts.length + 1
    (∀ (v : Nat) (_hv : v ≤ n) (i : Nat) (_hi : i < ts.count (2 * v + 2)),
      let t := mkPosLit61 ts v i
      t.IsLinear ∧
      (∀ z, z ∈ t.vars ↔ ∃ j < ts.count (2 * v + 3), z = varId61 B v i j 0) ∧
      (∀ Y, t.evalSet Y = true ↔ ∃ j < ts.count (2 * v + 3), varId61 B v i j 0 ∈ Y) ∧
      encodeLTerm t = emitBinChain [false, true]
        ((List.range (ts.count (2 * v + 3))).map fun j => true :: SATCertificate.unary (varId61 B v i j 0))) ∧
    (∀ (v : Nat) (_hv : v ≤ n) (j : Nat) (_hj : j < ts.count (2 * v + 3)),
      let t := mkNegLit61 ts v j
      t.IsLinear ∧
      (∀ z, z ∈ t.vars ↔ ∃ i < ts.count (2 * v + 2), z = varId61 B v i j 1) ∧
      (∀ Y, t.evalSet Y = true ↔ ∃ i < ts.count (2 * v + 2), varId61 B v i j 1 ∈ Y) ∧
      encodeLTerm t = emitBinChain [false, true]
        ((List.range (ts.count (2 * v + 2))).map fun i => true :: SATCertificate.unary (varId61 B v i j 1))) := by
  intro B
  have hcnt_le : ∀ tok, ts.count tok ≤ ts.length := fun tok => List.count_le_length
  let mkPosLit (v i : Nat) (_hq : 1 ≤ ts.count (2 * v + 3)) : LTerm := mkPosLit61 ts v i
  let mkNegLit (v j : Nat) (_hp : 1 ≤ ts.count (2 * v + 2)) : LTerm := mkNegLit61 ts v j
  have hmkPos_spec : ∀ (v : Nat) (hv : v ≤ n) (i : Nat) (hi : i < ts.count (2 * v + 2)),
      let t := mkPosLit v i (hcnt_pos v hv).2
      t.IsLinear ∧
      (∀ z, z ∈ t.vars ↔ ∃ j < ts.count (2 * v + 3), z = varId61 B v i j 0) ∧
      (∀ Y, t.evalSet Y = true ↔ ∃ j < ts.count (2 * v + 3), varId61 B v i j 0 ∈ Y) ∧
      encodeLTerm t = emitBinChain [false, true]
        ((List.range (ts.count (2 * v + 3))).map fun j => true :: SATCertificate.unary (varId61 B v i j 0)) := by
    intro v hv i hi
    dsimp only [mkPosLit, mkPosLit61]
    have hq := (hcnt_pos v hv).2
    have hq_eq : ts.count (2 * v + 3) = (ts.count (2 * v + 3) - 1) + 1 := by omega
    have hr_cons : List.range (ts.count (2 * v + 3)) = 0 :: (List.range (ts.count (2 * v + 3) - 1)).map (· + 1) := by
      conv_lhs => rw [hq_eq]
      exact List.range_succ_eq_map
    have ⟨hvT, hlT⟩ := termBinChain_props LTerm.or (fun _ _ => rfl) (fun _ _ => Iff.rfl)
      (.var (varId61 B v i 0 0))
      ((List.range (ts.count (2 * v + 3) - 1)).map fun j => .var (varId61 B v i (j + 1) 0))
    have hiB : i < B := by have := hcnt_le (2 * v + 2); omega
    have hqB : ts.count (2 * v + 3) ≤ ts.length := hcnt_le _
    refine ⟨hlT ⟨trivial, fun t ht => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht; trivial, ?_⟩,
      fun z => ?_, fun Y => ?_, ?_⟩
    · have hpw_r : List.Pairwise (· ≠ ·) (0 :: (List.range (ts.count (2 * v + 3) - 1)).map (· + 1)) := by
        rw [← hr_cons]; exact List.nodup_range
      have hlist_eq : (LTerm.var (varId61 B v i 0 0) ::
          (List.range (ts.count (2 * v + 3) - 1)).map fun j => .var (varId61 B v i (j + 1) 0)) =
          (List.range (ts.count (2 * v + 3))).map fun j => LTerm.var (varId61 B v i j 0) := by
        rw [hr_cons, List.map_cons, List.map_map]; rfl
      rw [hlist_eq, List.pairwise_map]
      exact List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
        simp only [LTerm.vars, Finset.disjoint_singleton, List.getElem_range]
        intro heq
        have ⟨_, _, ej, _⟩ := varId61_inj hiB (by simp at ha; omega) (by omega)
          hiB (by simp at hb; omega) (by omega) heq
        omega
    · have hfr : ∀ (m : Nat), z ∈ ((List.range m).map fun j => LTerm.var (varId61 B v i (j + 1) 0)).foldr
          (fun t acc => t.vars ∪ acc) ∅ ↔ ∃ j < m, z = varId61 B v i (j + 1) 0 := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
            rw [List.range_succ_eq_map, List.map_cons, List.foldr_cons, Finset.mem_union]
            simp only [LTerm.vars, Finset.mem_singleton, List.map_map, Function.comp_def]
            -- Easier: prove for any list l
            have : ∀ l : List Nat, z ∈ (l.map fun j => LTerm.var (varId61 B v i j 0)).foldr
                (fun t acc => t.vars ∪ acc) ∅ ↔ ∃ j ∈ l, z = varId61 B v i j 0 := by
              intro l; induction l with | nil => simp | cons a tl ih' => simp [LTerm.vars, ih']
            have h1 := this ((List.range m).map (· + 2))
            simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range] at h1
            rw [h1]
            constructor
            · rintro (rfl | ⟨_, ⟨k, hk, rfl⟩, rfl⟩)
              · exact ⟨0, by omega, rfl⟩
              · exact ⟨k + 1, by omega, rfl⟩
            · rintro ⟨j, hj, rfl⟩
              cases j with
              | zero => exact Or.inl rfl
              | succ k => exact Or.inr ⟨k + 2, ⟨k, by omega, rfl⟩, rfl⟩
      rw [hvT, Finset.mem_union, LTerm.vars, Finset.mem_singleton, hfr]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨0, hq, rfl⟩
        · exact ⟨j + 1, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        cases j with
        | zero => exact Or.inl rfl
        | succ k => exact Or.inr ⟨k, by omega, rfl⟩
    · rw [termBinChain_or_evalSet]
      simp only [LTerm.evalSet_var, decide_eq_true_eq, List.mem_map, List.mem_range]
      constructor
      · rintro (h0 | ⟨_, ⟨j, hj, rfl⟩, he⟩)
        · exact ⟨0, hq, h0⟩
        · exact ⟨j + 1, by omega, by simpa [LTerm.evalSet_var] using he⟩
      · rintro ⟨j, hj, hmem⟩
        cases j with
        | zero => exact Or.inl hmem
        | succ k => exact Or.inr ⟨_, ⟨k, by omega, rfl⟩, by simpa [LTerm.evalSet_var] using hmem⟩
    · rw [encodeLTerm_termBinChain_or, hr_cons, List.map_cons, List.map_map, List.map_map]
      rfl
  have hmkNeg_spec : ∀ (v : Nat) (hv : v ≤ n) (j : Nat) (hj : j < ts.count (2 * v + 3)),
      let t := mkNegLit v j (hcnt_pos v hv).1
      t.IsLinear ∧
      (∀ z, z ∈ t.vars ↔ ∃ i < ts.count (2 * v + 2), z = varId61 B v i j 1) ∧
      (∀ Y, t.evalSet Y = true ↔ ∃ i < ts.count (2 * v + 2), varId61 B v i j 1 ∈ Y) ∧
      encodeLTerm t = emitBinChain [false, true]
        ((List.range (ts.count (2 * v + 2))).map fun i => true :: SATCertificate.unary (varId61 B v i j 1)) := by
    intro v hv j hj
    dsimp only [mkNegLit, mkNegLit61]
    have hp := (hcnt_pos v hv).1
    have hp_eq : ts.count (2 * v + 2) = (ts.count (2 * v + 2) - 1) + 1 := by omega
    have hr_cons : List.range (ts.count (2 * v + 2)) = 0 :: (List.range (ts.count (2 * v + 2) - 1)).map (· + 1) := by
      conv_lhs => rw [hp_eq]
      exact List.range_succ_eq_map
    have ⟨hvT, hlT⟩ := termBinChain_props LTerm.or (fun _ _ => rfl) (fun _ _ => Iff.rfl)
      (.var (varId61 B v 0 j 1))
      ((List.range (ts.count (2 * v + 2) - 1)).map fun i => .var (varId61 B v (i + 1) j 1))
    have hjB : j < B := by have := hcnt_le (2 * v + 3); omega
    have hpB : ts.count (2 * v + 2) ≤ ts.length := hcnt_le _
    refine ⟨hlT ⟨trivial, fun t ht => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; trivial, ?_⟩,
      fun z => ?_, fun Y => ?_, ?_⟩
    · have hlist_eq : (LTerm.var (varId61 B v 0 j 1) ::
          (List.range (ts.count (2 * v + 2) - 1)).map fun i => .var (varId61 B v (i + 1) j 1)) =
          (List.range (ts.count (2 * v + 2))).map fun i => LTerm.var (varId61 B v i j 1) := by
        rw [hr_cons, List.map_cons, List.map_map]; rfl
      rw [hlist_eq, List.pairwise_map]
      exact List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
        simp only [LTerm.vars, Finset.disjoint_singleton, List.getElem_range]
        intro heq
        have ⟨_, ei, _, _⟩ := varId61_inj (by simp at ha; omega) hjB (by omega)
          (by simp at hb; omega) hjB (by omega) heq
        omega
    · have hlist : ∀ l : List Nat, z ∈ (l.map fun i => LTerm.var (varId61 B v i j 1)).foldr
          (fun t acc => t.vars ∪ acc) ∅ ↔ ∃ i ∈ l, z = varId61 B v i j 1 := by
        intro l; induction l with | nil => simp | cons a tl ih => simp [LTerm.vars, ih]
      rw [hvT, Finset.mem_union, LTerm.vars, Finset.mem_singleton]
      have h1 := hlist ((List.range (ts.count (2 * v + 2) - 1)).map (· + 1))
      simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range] at h1
      rw [h1]
      constructor
      · rintro (rfl | ⟨_, ⟨k, hk, rfl⟩, rfl⟩)
        · exact ⟨0, hp, rfl⟩
        · exact ⟨k + 1, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => exact Or.inl rfl
        | succ k => exact Or.inr ⟨k + 1, ⟨k, by omega, rfl⟩, rfl⟩
    · rw [termBinChain_or_evalSet]
      simp only [LTerm.evalSet_var, decide_eq_true_eq, List.mem_map, List.mem_range]
      constructor
      · rintro (h0 | ⟨_, ⟨i, hi, rfl⟩, he⟩)
        · exact ⟨0, hp, h0⟩
        · exact ⟨i + 1, by omega, by simpa [LTerm.evalSet_var] using he⟩
      · rintro ⟨i, hi, hmem⟩
        cases i with
        | zero => exact Or.inl hmem
        | succ k => exact Or.inr ⟨_, ⟨k, by omega, rfl⟩, by simpa [LTerm.evalSet_var] using hmem⟩
    · rw [encodeLTerm_termBinChain_or, hr_cons, List.map_cons, List.map_map, List.map_map]
      rfl
  exact ⟨hmkPos_spec, hmkNeg_spec⟩

private theorem sliceForm61_spec {n : Nat} (ts : List Nat)
    (hcnt_pos : ∀ v ≤ n, 1 ≤ ts.count (2 * v + 2) ∧ 1 ≤ ts.count (2 * v + 3)) :
    let B := ts.length + 1
    ∀ (g : Formula n) (b : Bool) (pre suf : List Nat),
      ts = pre ++ nnfToks n b g ++ suf →
      ∃ Tg : LTerm, Tg.IsLinear ∧ (∀ z, z ∈ Tg.vars ↔ InSlice61 n ts pre (nnfToks n b g) z) ∧
        tSlice61 ts pre.length (nnfToks n b g).length = encodeLTerm Tg ∧
        (∀ (Y : Finset Nat) (α : Fin n → Bool),
          (∀ v (hvn : v < n),
            (α ⟨v, hvn⟩ = true → ∀ i < ts.count (2 * v + 2), ∃ j < ts.count (2 * v + 3), varId61 B v i j 0 ∈ Y) ∧
            (α ⟨v, hvn⟩ = false → ∀ j < ts.count (2 * v + 3), ∃ i < ts.count (2 * v + 2), varId61 B v i j 1 ∈ Y)) →
          (∀ i < ts.count (2 * n + 2), ∀ j < ts.count (2 * n + 3), varId61 B n i j 0 ∈ Y ∨ varId61 B n i j 1 ∈ Y) →
          (if b then g.eval α else !(g.eval α)) = true → Tg.evalSet Y = true) ∧
        (∀ (α : Fin n → Bool) (Y : Finset Nat),
          (∀ v (hvn : v < n), ∀ i < ts.count (2 * v + 2), ∀ j < ts.count (2 * v + 3),
            (varId61 B v i j 0 ∈ Y ↔ α ⟨v, hvn⟩ = true) ∧
            (varId61 B v i j 1 ∈ Y ↔ α ⟨v, hvn⟩ = false)) →
          (∀ i < ts.count (2 * n + 2), ∀ j < ts.count (2 * n + 3),
            varId61 B n i j 0 ∉ Y ∧ varId61 B n i j 1 ∈ Y) →
          Tg.evalSet Y = (if b then g.eval α else !(g.eval α))) := by
  intro B
  have hcnt_le : ∀ tok, ts.count tok ≤ ts.length := fun tok => List.count_le_length
  let tSlice := tSlice61 ts
  have htSlice_add : ∀ off a b, tSlice off (a + b) = tSlice off a ++ tSlice (off + a) b := by
    intro off a b
    simp only [tSlice, tSlice61, List.range_add, List.flatMap_append, List.flatMap_map, Nat.add_assoc]
  have htSlice_one : ∀ off, tSlice off 1 = emitTok61 ts off := by
    intro off; simp [tSlice, tSlice61]
  let mkPosLit (v i : Nat) (_hq : 1 ≤ ts.count (2 * v + 3)) : LTerm := mkPosLit61 ts v i
  let mkNegLit (v j : Nat) (_hp : 1 ≤ ts.count (2 * v + 2)) : LTerm := mkNegLit61 ts v j
  have ⟨hmkPos_spec, hmkNeg_spec⟩ := mkLits61_spec n ts hcnt_pos
  let InSlice := InSlice61 n ts
  -- Structural induction on `g : Formula n` matching `tSlice` on `nnfToks n b g`!
  have hslice_form : ∀ (g : Formula n) (b : Bool) (pre suf : List Nat),
      ts = pre ++ nnfToks n b g ++ suf →
      ∃ Tg : LTerm, Tg.IsLinear ∧ (∀ z, z ∈ Tg.vars ↔ InSlice pre (nnfToks n b g) z) ∧
        tSlice pre.length (nnfToks n b g).length = encodeLTerm Tg ∧
        (∀ (Y : Finset Nat) (α : Fin n → Bool),
          (∀ v (hvn : v < n),
            (α ⟨v, hvn⟩ = true → ∀ i < ts.count (2 * v + 2), ∃ j < ts.count (2 * v + 3), varId61 B v i j 0 ∈ Y) ∧
            (α ⟨v, hvn⟩ = false → ∀ j < ts.count (2 * v + 3), ∃ i < ts.count (2 * v + 2), varId61 B v i j 1 ∈ Y)) →
          (∀ i < ts.count (2 * n + 2), ∀ j < ts.count (2 * n + 3), varId61 B n i j 0 ∈ Y ∨ varId61 B n i j 1 ∈ Y) →
          (if b then g.eval α else !(g.eval α)) = true → Tg.evalSet Y = true) ∧
        (∀ (α : Fin n → Bool) (Y : Finset Nat),
          (∀ v (hvn : v < n), ∀ i < ts.count (2 * v + 2), ∀ j < ts.count (2 * v + 3),
            (varId61 B v i j 0 ∈ Y ↔ α ⟨v, hvn⟩ = true) ∧
            (varId61 B v i j 1 ∈ Y ↔ α ⟨v, hvn⟩ = false)) →
          (∀ i < ts.count (2 * n + 2), ∀ j < ts.count (2 * n + 3),
            varId61 B n i j 0 ∉ Y ∧ varId61 B n i j 1 ∈ Y) →
          Tg.evalSet Y = (if b then g.eval α else !(g.eval α))) := by
    intro g
    induction g with
    | falsum =>
        intro b pre suf hts
        have hpos_i : pre.count (2 * n + 2) < ts.count (2 * n + 2) := by
          rw [hts]; cases b <;> simp [nnfToks, List.count_append]
        have hneg_j : pre.count (2 * n + 3) < ts.count (2 * n + 3) := by
          rw [hts]; cases b <;> simp [nnfToks, List.count_append]
        let tP := mkPosLit n (pre.count (2 * n + 2)) (hcnt_pos n (Nat.le_refl n)).2
        let tN := mkNegLit n (pre.count (2 * n + 3)) (hcnt_pos n (Nat.le_refl n)).1
        obtain ⟨hPL, hPV, hPE, hPenc⟩ := hmkPos_spec n (Nat.le_refl n) (pre.count (2 * n + 2)) hpos_i
        obtain ⟨hNL, hNV, hNE, hNenc⟩ := hmkNeg_spec n (Nat.le_refl n) (pre.count (2 * n + 3)) hneg_j
        have hdisjPN : Disjoint tP.vars tN.vars := by
          rw [Finset.disjoint_left]; intro z hzP hzN
          obtain ⟨j₁, hj₁, rfl⟩ := (hPV z).mp hzP
          obtain ⟨i₂, hi₂, heq⟩ := (hNV _).mp hzN
          have ⟨_, _, _, hp⟩ := varId61_inj (by have := hcnt_le (2 * n + 2); omega)
            (by have := hcnt_le (2 * n + 3); omega) (by omega)
            (by have := hcnt_le (2 * n + 2); omega) (by have := hcnt_le (2 * n + 3); omega) (by omega) heq
          omega
        have htk0 : ts.getD pre.length 0 = if b then 0 else 1 := by
          rw [hts]; cases b <;> simp [nnfToks, List.getD_eq_getElem?_getD]
        have htk1 : ts.getD (pre.length + 1) 0 = 2 * n + 2 := by
          rw [hts]; cases b <;> simp [nnfToks, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega : pre.length ≤ pre.length + 1)]
        have htk2 : ts.getD (pre.length + 2) 0 = 2 * n + 3 := by
          rw [hts]; cases b <;> simp [nnfToks, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega : pre.length ≤ pre.length + 2)]
        have hc1 : (ts.take (pre.length + 1)).count (2 * n + 2) = pre.count (2 * n + 2) := by
          rw [hts, List.append_assoc, List.take_append,
            List.take_of_length_le (by omega : pre.length ≤ pre.length + 1)]
          have hsub : pre.length + 1 - pre.length = 1 := by omega
          rw [hsub]; cases b <;> simp [nnfToks, List.count_append]
        have hc2 : (ts.take (pre.length + 2)).count (2 * n + 3) = pre.count (2 * n + 3) := by
          rw [hts, List.append_assoc, List.take_append,
            List.take_of_length_le (by omega : pre.length ≤ pre.length + 2)]
          have hsub : pre.length + 2 - pre.length = 2 := by omega
          rw [hsub]; cases b <;> simp [nnfToks, List.count_append]
        have hvars_PN : ∀ z, z ∈ tP.vars ∪ tN.vars ↔ InSlice pre (nnfToks n b .falsum) z := by
          intro z; rw [Finset.mem_union, hPV, hNV]
          constructor
          · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
            · refine ⟨n, pre.count (2 * n + 2), j, 0, by omega, hpos_i, hj, by omega, rfl,
                Or.inl ⟨rfl, Nat.le_refl _, ?_⟩⟩
              cases b <;> simp [nnfToks, List.count_append]
            · refine ⟨n, i, pre.count (2 * n + 3), 1, by omega, hi, hneg_j, by omega, rfl,
                Or.inr ⟨rfl, Nat.le_refl _, ?_⟩⟩
              cases b <;> simp [nnfToks, List.count_append]
          · rintro ⟨v, i, j, p, hv, hi, hj, hp, rfl, ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩⟩
            · have hvn : v = n := by
                by_contra hne
                have heq : (pre ++ nnfToks n b .falsum).count (2 * v + 2) = pre.count (2 * v + 2) := by
                  cases b <;> simp [nnfToks, List.count_append, List.count_cons,
                    beq_false_of_ne (show 0 ≠ 2 * v + 2 by omega),
                    beq_false_of_ne (show 1 ≠ 2 * v + 2 by omega),
                    beq_false_of_ne (show 2 * n + 2 ≠ 2 * v + 2 by omega),
                    beq_false_of_ne (show 2 * n + 3 ≠ 2 * v + 2 by omega)]
                omega
              rw [hvn] at h1 h2 hi hj ⊢
              have hi_eq : i = pre.count (2 * n + 2) := by
                have heq : (pre ++ nnfToks n b .falsum).count (2 * n + 2) = pre.count (2 * n + 2) + 1 := by
                  cases b <;> simp [nnfToks, List.count_append]
                omega
              subst hi_eq; exact Or.inl ⟨j, hj, rfl⟩
            · have hvn : v = n := by
                by_contra hne
                have heq : (pre ++ nnfToks n b .falsum).count (2 * v + 3) = pre.count (2 * v + 3) := by
                  cases b <;> simp [nnfToks, List.count_append, List.count_cons,
                    beq_false_of_ne (show 0 ≠ 2 * v + 3 by omega),
                    beq_false_of_ne (show 1 ≠ 2 * v + 3 by omega),
                    beq_false_of_ne (show 2 * n + 2 ≠ 2 * v + 3 by omega),
                    beq_false_of_ne (show 2 * n + 3 ≠ 2 * v + 3 by omega)]
                omega
              rw [hvn] at h1 h2 hi hj ⊢
              have hj_eq : j = pre.count (2 * n + 3) := by
                have heq : (pre ++ nnfToks n b .falsum).count (2 * n + 3) = pre.count (2 * n + 3) + 1 := by
                  cases b <;> simp [nnfToks, List.count_append]
                omega
              subst hj_eq; exact Or.inr ⟨i, hi, rfl⟩
        cases b with
        | true =>
            refine ⟨.and tP tN, ⟨hPL, hNL, hdisjPN⟩, hvars_PN, ?_, fun Y α _ _ h => by simp [Formula.eval] at h,
              fun α Y _ hY => ?_⟩
            · simp only [nnfToks, List.length_cons, List.length_nil]
              have h3 : tSlice pre.length 3 = emitTok61 ts pre.length ++ emitTok61 ts (pre.length + 1) ++
                  emitTok61 ts (pre.length + 2) := by
                rw [show (3 : Nat) = (1 + 1) + 1 by rfl, htSlice_add, htSlice_add, htSlice_one,
                  htSlice_one, htSlice_one]
              rw [h3]; simp only [emitTok61, htk0, htk1, htk2, ↓reduceIte]
              have hmod0 : (2 * n) % 2 = 0 := by omega
              have hdiv0 : (2 * n) / 2 = n := by omega
              have hmod1 : (2 * n + 1) % 2 = 1 := by omega
              have hdiv1 : (2 * n + 1) / 2 = n := by omega
              simp [hmod0, hdiv0, hmod1, hdiv1, hc1, hc2, encodeLTerm, List.append_assoc,
                show encodeLTerm tP = _ from hPenc, show encodeLTerm tN = _ from hNenc, B]
            · simp only [LTerm.evalSet_and, Formula.eval, ↓reduceIte]
              have hP0 : tP.evalSet Y = false := Bool.eq_false_iff.mpr fun h => by
                obtain ⟨j, hj, hmem⟩ := (hPE Y).mp h; exact (hY _ hpos_i j hj).1 hmem
              simp [hP0]
        | false =>
            refine ⟨.or tP tN, ⟨hPL, hNL, hdisjPN⟩, hvars_PN, ?_, fun Y α _ hYn _ => ?_,
              fun α Y _ hY => ?_⟩
            · simp only [nnfToks, List.length_cons, List.length_nil]
              have h3 : tSlice pre.length 3 = emitTok61 ts pre.length ++ emitTok61 ts (pre.length + 1) ++
                  emitTok61 ts (pre.length + 2) := by
                rw [show (3 : Nat) = (1 + 1) + 1 by rfl, htSlice_add, htSlice_add, htSlice_one,
                  htSlice_one, htSlice_one]
              rw [h3]; simp only [emitTok61, htk0, htk1, htk2, Bool.false_eq_true, ↓reduceIte]
              have hmod0 : (2 * n) % 2 = 0 := by omega
              have hdiv0 : (2 * n) / 2 = n := by omega
              have hmod1 : (2 * n + 1) % 2 = 1 := by omega
              have hdiv1 : (2 * n + 1) / 2 = n := by omega
              simp [hmod0, hdiv0, hmod1, hdiv1, hc1, hc2, encodeLTerm, List.append_assoc,
                show encodeLTerm tP = _ from hPenc, show encodeLTerm tN = _ from hNenc, B]
            · simp only [LTerm.evalSet_or, Bool.or_eq_true]
              rw [hPE Y, hNE Y]
              rcases hYn (pre.count (2 * n + 2)) hpos_i (pre.count (2 * n + 3)) hneg_j with h0 | h1
              · exact Or.inl ⟨pre.count (2 * n + 3), hneg_j, h0⟩
              · exact Or.inr ⟨pre.count (2 * n + 2), hpos_i, h1⟩
            · simp only [LTerm.evalSet_or, Formula.eval, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              have hN1 : tN.evalSet Y = true := (hNE Y).mpr ⟨pre.count (2 * n + 2), hpos_i, (hY _ hpos_i _ hneg_j).2⟩
              simp [hN1]
    | var idx =>
        intro b pre suf hts
        have hv : idx.val ≤ n := Nat.le_of_lt idx.isLt
        cases b with
        | true =>
            have hpos_i : pre.count (2 * idx.val + 2) < ts.count (2 * idx.val + 2) := by
              rw [hts]; simp [nnfToks, List.count_append]
            let tP := mkPosLit idx.val (pre.count (2 * idx.val + 2)) (hcnt_pos idx.val hv).2
            obtain ⟨hPL, hPV, hPE, hPenc⟩ := hmkPos_spec idx.val hv (pre.count (2 * idx.val + 2)) hpos_i
            refine ⟨tP, hPL, fun z => ?_, ?_, fun Y α hY _ h1 => ?_, fun α Y hY _ => ?_⟩
            · rw [hPV]; constructor
              · rintro ⟨j, hj, rfl⟩
                exact ⟨idx.val, pre.count (2 * idx.val + 2), j, 0, by omega, hpos_i, hj, by omega, rfl,
                  Or.inl ⟨rfl, Nat.le_refl _, by simp [nnfToks, List.count_append]⟩⟩
              · rintro ⟨v, i, j, p, _, hi, hj, _, rfl, ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩⟩
                · have hveq : v = idx.val := by
                    by_contra hne
                    have : (pre ++ nnfToks n true (.var idx)).count (2 * v + 2) = pre.count (2 * v + 2) := by
                      simp [nnfToks, List.count_append, List.count_cons,
                        beq_false_of_ne (show 2 * idx.val + 2 ≠ 2 * v + 2 by omega)]
                    omega
                  obtain rfl : v = idx.val := hveq
                  have hieq : i = pre.count (2 * idx.val + 2) := by
                    have : (pre ++ nnfToks n true (.var idx)).count (2 * idx.val + 2) =
                        pre.count (2 * idx.val + 2) + 1 := by
                      simp [nnfToks, List.count_append]
                    omega
                  subst hieq; exact ⟨j, hj, rfl⟩
                · exfalso
                  have : (pre ++ nnfToks n true (.var idx)).count (2 * v + 3) = pre.count (2 * v + 3) := by
                    simp [nnfToks, List.count_append, List.count_cons,
                      beq_false_of_ne (show 2 * idx.val + 2 ≠ 2 * v + 3 by omega)]
                  omega
            · simp only [nnfToks, List.length_singleton, htSlice_one, emitTok61]
              have htk : ts.getD pre.length 0 = 2 * idx.val + 2 := by
                rw [hts]; simp [nnfToks, List.getD_eq_getElem?_getD]
              have hc : (ts.take pre.length).count (2 * idx.val + 2) = pre.count (2 * idx.val + 2) := by
                rw [hts, List.append_assoc, List.take_left]
              rw [htk]
              simp [hc, show encodeLTerm tP = _ from hPenc, B,
                show (2 * idx.val) % 2 = 0 by omega, show (2 * idx.val) / 2 = idx.val by omega]
            · simp only [↓reduceIte, Formula.eval] at h1
              exact (hPE Y).mpr ((hY idx.val idx.isLt).1 h1 _ hpos_i)
            · simp only [↓reduceIte, Formula.eval]
              apply Bool.eq_iff_iff.mpr; rw [hPE]
              constructor
              · rintro ⟨j, hj, hmem⟩; exact ((hY idx.val idx.isLt _ hpos_i j hj).1).mp hmem
              · intro hα
                exact ⟨0, (hcnt_pos idx.val hv).2,
                  ((hY idx.val idx.isLt _ hpos_i 0 (hcnt_pos idx.val hv).2).1).mpr hα⟩
        | false =>
            have hneg_j : pre.count (2 * idx.val + 3) < ts.count (2 * idx.val + 3) := by
              rw [hts]; simp [nnfToks, List.count_append]
            let tN := mkNegLit idx.val (pre.count (2 * idx.val + 3)) (hcnt_pos idx.val hv).1
            obtain ⟨hNL, hNV, hNE, hNenc⟩ := hmkNeg_spec idx.val hv (pre.count (2 * idx.val + 3)) hneg_j
            refine ⟨tN, hNL, fun z => ?_, ?_, fun Y α hY _ h1 => ?_, fun α Y hY _ => ?_⟩
            · rw [hNV]; constructor
              · rintro ⟨i, hi, rfl⟩
                exact ⟨idx.val, i, pre.count (2 * idx.val + 3), 1, by omega, hi, hneg_j, by omega, rfl,
                  Or.inr ⟨rfl, Nat.le_refl _, by simp [nnfToks, List.count_append]⟩⟩
              · rintro ⟨v, i, j, p, _, hi, hj, _, rfl, ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩⟩
                · exfalso
                  have : (pre ++ nnfToks n false (.var idx)).count (2 * v + 2) = pre.count (2 * v + 2) := by
                    simp [nnfToks, List.count_append, List.count_cons,
                      beq_false_of_ne (show 2 * idx.val + 3 ≠ 2 * v + 2 by omega)]
                  omega
                · have hveq : v = idx.val := by
                    by_contra hne
                    have : (pre ++ nnfToks n false (.var idx)).count (2 * v + 3) = pre.count (2 * v + 3) := by
                      simp [nnfToks, List.count_append, List.count_cons,
                        beq_false_of_ne (show 2 * idx.val + 3 ≠ 2 * v + 3 by omega)]
                    omega
                  obtain rfl : v = idx.val := hveq
                  have hjeq : j = pre.count (2 * idx.val + 3) := by
                    have : (pre ++ nnfToks n false (.var idx)).count (2 * idx.val + 3) =
                        pre.count (2 * idx.val + 3) + 1 := by
                      simp [nnfToks, List.count_append]
                    omega
                  subst hjeq; exact ⟨i, hi, rfl⟩
            · simp only [nnfToks, List.length_singleton, htSlice_one, emitTok61]
              have htk : ts.getD pre.length 0 = 2 * idx.val + 3 := by
                rw [hts]; simp [nnfToks, List.getD_eq_getElem?_getD]
              have hc : (ts.take pre.length).count (2 * idx.val + 3) = pre.count (2 * idx.val + 3) := by
                rw [hts, List.append_assoc, List.take_left]
              rw [htk]
              simp [hc, show encodeLTerm tN = _ from hNenc, B,
                show (2 * idx.val + 1) % 2 = 1 by omega, show (2 * idx.val + 1) / 2 = idx.val by omega]
            · simp only [Bool.false_eq_true, ↓reduceIte, Formula.eval, Bool.not_eq_true'] at h1
              exact (hNE Y).mpr ((hY idx.val idx.isLt).2 h1 _ hneg_j)
            · simp only [Bool.false_eq_true, ↓reduceIte, Formula.eval, Bool.not_eq_true']
              apply Bool.eq_iff_iff.mpr; rw [hNE]; simp only [Bool.not_eq_true']
              constructor
              · rintro ⟨i, hi, hmem⟩; exact ((hY idx.val idx.isLt i hi _ hneg_j).2).mp hmem
              · intro hα
                exact ⟨0, (hcnt_pos idx.val hv).1,
                  ((hY idx.val idx.isLt 0 (hcnt_pos idx.val hv).1 _ hneg_j).2).mpr hα⟩
    | neg g ih =>
        intro b pre suf hts
        have hneg : nnfToks n b (.neg g) = nnfToks n (!b) g := by cases b <;> rfl
        rw [hneg] at hts ⊢
        obtain ⟨Tg, hL, hV, hEnc, hFwd, hBwd⟩ := ih (!b) pre suf hts
        refine ⟨Tg, hL, hV, hEnc, fun Y α hY hYn h1 => hFwd Y α hY hYn (by cases b <;> simpa [Formula.eval] using h1),
          fun α Y hY hYn => by rw [hBwd α Y hY hYn]; cases b <;> simp [Formula.eval]⟩
    | conj g₁ g₂ ih₁ ih₂ =>
        intro b pre suf hts
        let opTok : Nat := if b then 0 else 1
        have hts1 : ts = (pre ++ [opTok]) ++ nnfToks n b g₁ ++ (nnfToks n b g₂ ++ suf) := by
          rw [hts]; cases b <;> simp [opTok, nnfToks, List.append_assoc]
        have hts2 : ts = (pre ++ [opTok] ++ nnfToks n b g₁) ++ nnfToks n b g₂ ++ suf := by
          rw [hts]; cases b <;> simp [opTok, nnfToks, List.append_assoc]
        obtain ⟨T₁, hL₁, hV₁, hE₁, hF₁, hB₁⟩ := ih₁ b (pre ++ [opTok]) (nnfToks n b g₂ ++ suf) hts1
        obtain ⟨T₂, hL₂, hV₂, hE₂, hF₂, hB₂⟩ := ih₂ b (pre ++ [opTok] ++ nnfToks n b g₁) suf hts2
        have hdisj : Disjoint T₁.vars T₂.vars := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨v₁, i₁, j₁, p₁, _, hi₁, hj₁, hp₁, rfl, hI₁⟩ := (hV₁ z).mp hz1
          obtain ⟨v₂, i₂, j₂, p₂, _, hi₂, hj₂, hp₂, heq, hI₂⟩ := (hV₂ _).mp hz2
          have ⟨ev, ei, ej, ep⟩ := varId61_inj (by have := hcnt_le (2 * v₁ + 2); omega)
            (by have := hcnt_le (2 * v₁ + 3); omega) hp₁
            (by have := hcnt_le (2 * v₂ + 2); omega) (by have := hcnt_le (2 * v₂ + 3); omega) hp₂ heq
          subst ev ei ej ep
          rcases hI₁ with ⟨rfl, _, hlt1⟩ | ⟨rfl, _, hlt1⟩ <;> rcases hI₂ with ⟨h0, hge2, _⟩ | ⟨h0, hge2, _⟩
          all_goals omega
        have hvars_U : ∀ z, z ∈ T₁.vars ∪ T₂.vars ↔ InSlice pre (nnfToks n b (.conj g₁ g₂)) z := by
          intro z; rw [Finset.mem_union, hV₁, hV₂]
          have hkop : ∀ tok, 2 ≤ tok → (pre ++ [opTok]).count tok = pre.count tok := fun tok htok => by
            cases b <;> simp [opTok, List.count_append, List.count_cons,
              beq_false_of_ne (show 0 ≠ tok by omega), beq_false_of_ne (show 1 ≠ tok by omega)]
          have hlen_eq : ∀ tok, (pre ++ nnfToks n b (.conj g₁ g₂)).count tok =
              ((pre ++ [opTok] ++ nnfToks n b g₁) ++ nnfToks n b g₂).count tok := fun tok => by
            cases b <;> simp [opTok, nnfToks, List.count_append, Nat.add_assoc]
          constructor
          · rintro (⟨v, i, j, p, hv, hi, hj, hp, rfl, hI⟩ | ⟨v, i, j, p, hv, hi, hj, hp, rfl, hI⟩)
            · refine ⟨v, i, j, p, hv, hi, hj, hp, rfl, ?_⟩
              rcases hI with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
              · left; refine ⟨rfl, by rw [← hkop (2 * v + 2) (by omega)]; exact h1, ?_⟩
                rw [hlen_eq (2 * v + 2), List.count_append]; omega
              · right; refine ⟨rfl, by rw [← hkop (2 * v + 3) (by omega)]; exact h1, ?_⟩
                rw [hlen_eq (2 * v + 3), List.count_append]; omega
            · refine ⟨v, i, j, p, hv, hi, hj, hp, rfl, ?_⟩
              rcases hI with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
              · left; refine ⟨rfl, ?_, by rw [hlen_eq (2 * v + 2)]; exact h2⟩
                rw [List.count_append, hkop (2 * v + 2) (by omega)] at h1; omega
              · right; refine ⟨rfl, ?_, by rw [hlen_eq (2 * v + 3)]; exact h2⟩
                rw [List.count_append, hkop (2 * v + 3) (by omega)] at h1; omega
          · rintro ⟨v, i, j, p, hv, hi, hj, hp, rfl, ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩⟩
            · rw [hlen_eq (2 * v + 2)] at h2
              by_cases hlt : i < ((pre ++ [opTok]) ++ nnfToks n b g₁).count (2 * v + 2)
              · exact Or.inl ⟨v, i, j, 0, hv, hi, hj, by omega, rfl,
                  Or.inl ⟨rfl, by rw [hkop (2 * v + 2) (by omega)]; exact h1, hlt⟩⟩
              · exact Or.inr ⟨v, i, j, 0, hv, hi, hj, by omega, rfl, Or.inl ⟨rfl, by omega, h2⟩⟩
            · rw [hlen_eq (2 * v + 3)] at h2
              by_cases hlt : j < ((pre ++ [opTok]) ++ nnfToks n b g₁).count (2 * v + 3)
              · exact Or.inl ⟨v, i, j, 1, hv, hi, hj, by omega, rfl,
                  Or.inr ⟨rfl, by rw [hkop (2 * v + 3) (by omega)]; exact h1, hlt⟩⟩
              · exact Or.inr ⟨v, i, j, 1, hv, hi, hj, by omega, rfl, Or.inr ⟨rfl, by omega, h2⟩⟩
        have htk0 : ts.getD pre.length 0 = opTok := by
          rw [hts]; cases b <;> simp [opTok, nnfToks, List.getD_eq_getElem?_getD]
        have hsplit : tSlice pre.length (nnfToks n b (.conj g₁ g₂)).length =
            emitTok61 ts pre.length ++ encodeLTerm T₁ ++ encodeLTerm T₂ := by
          have hl : (nnfToks n b (.conj g₁ g₂)).length = 1 + (nnfToks n b g₁).length + (nnfToks n b g₂).length := by
            cases b <;> (simp only [nnfToks, List.length_cons, List.length_append]; omega)
          rw [hl, htSlice_add, htSlice_add, htSlice_one]
          have he1 : pre.length + 1 = (pre ++ [opTok]).length := by simp
          have he2 : pre.length + (1 + (nnfToks n b g₁).length) = (pre ++ [opTok] ++ nnfToks n b g₁).length := by
            simp; omega
          rw [he1, hE₁, he2, hE₂]
        cases b with
        | true =>
            refine ⟨.and T₁ T₂, ⟨hL₁, hL₂, hdisj⟩, hvars_U, ?_, fun Y α hY hYn h1 => ?_, fun α Y hY hYn => ?_⟩
            · rw [hsplit]; unfold emitTok61; rw [htk0]
              simp [opTok, encodeLTerm, List.append_assoc]
            · simp only [↓reduceIte, Formula.eval, Bool.and_eq_true] at h1
              simp [LTerm.evalSet_and, hF₁ Y α hY hYn h1.1, hF₂ Y α hY hYn h1.2]
            · simp [LTerm.evalSet_and, hB₁ α Y hY hYn, hB₂ α Y hY hYn, Formula.eval]
        | false =>
            refine ⟨.or T₁ T₂, ⟨hL₁, hL₂, hdisj⟩, hvars_U, ?_, fun Y α hY hYn h1 => ?_, fun α Y hY hYn => ?_⟩
            · rw [hsplit]; unfold emitTok61; rw [htk0]
              simp [opTok, encodeLTerm, List.append_assoc]
            · simp only [Bool.false_eq_true, ↓reduceIte, Formula.eval, Bool.not_and, Bool.or_eq_true] at h1
              simp only [LTerm.evalSet_or, Bool.or_eq_true]
              exact h1.imp (hF₁ Y α hY hYn) (hF₂ Y α hY hYn)
            · simp [LTerm.evalSet_or, hB₁ α Y hY hYn, hB₂ α Y hY hYn, Formula.eval]
  exact hslice_form

/-- Soundness, completeness, and polynomial bit-length of `reduceToks61` on any `Formula n`. -/
theorem reduceToks61_spec {n : Nat} (f : Formula n) :
    let ts := wrapDummies n (nnfToks n false f)
    linValidWord (reduceToks61 n ts) = !FiniteSearch.sat f ∧
    (reduceToks61 n ts).length ≤ 60000 * ((SATCertificate.encodeFormula f).length + 1) ^ 6 := by
  refine ⟨?_, reduceToks61_length_le f⟩
  let ts := wrapDummies n (nnfToks n false f)
  let B := ts.length + 1
  have hcnt_pos : ∀ v ≤ n, 1 ≤ ts.count (2 * v + 2) ∧ 1 ≤ ts.count (2 * v + 3) :=
    wrapDummies_counts n (nnfToks n false f)
  have hcnt_le : ∀ tok, ts.count tok ≤ ts.length := fun tok => List.count_le_length
  obtain ⟨S, hS_enc, hS_lin_vars⟩ := buildS61_spec n ts hcnt_pos
  let tSlice := tSlice61 ts
  have htSlice_add : ∀ off a b, tSlice off (a + b) = tSlice off a ++ tSlice (off + a) b := by
    intro off a b
    simp only [tSlice, tSlice61, List.range_add, List.flatMap_append, List.flatMap_map, Nat.add_assoc]
  have htSlice_one : ∀ off, tSlice off 1 = emitTok61 ts off := by
    intro off; simp [tSlice, tSlice61]
  let mkPosLit (v i : Nat) (_hq : 1 ≤ ts.count (2 * v + 3)) : LTerm := mkPosLit61 ts v i
  let mkNegLit (v j : Nat) (_hp : 1 ≤ ts.count (2 * v + 2)) : LTerm := mkNegLit61 ts v j
  have ⟨hmkPos_spec, hmkNeg_spec⟩ := mkLits61_spec n ts hcnt_pos
  let InSlice := InSlice61 n ts
  have hslice_form := sliceForm61_spec ts hcnt_pos
  -- Now fold `wrapDummies` on top of `nnfToks n false f`!
  let wrapBody (m : Nat) : List Nat :=
    (List.range m).foldl (fun acc v => 1 :: 0 :: (2 * v + 2) :: (2 * v + 3) :: acc) (nnfToks n false f)
  have hwrap_spec : ∀ (m : Nat) (hm : m ≤ n + 1) (pre : List Nat),
      ts = pre ++ wrapBody m →
      ∃ T : LTerm, T.IsLinear ∧ (∀ z, z ∈ T.vars ↔ InSlice pre (wrapBody m) z) ∧
        tSlice pre.length (wrapBody m).length = encodeLTerm T ∧
        (∀ (Y : Finset Nat) (α : Fin n → Bool),
          (∀ v (hvn : v < n),
            (α ⟨v, hvn⟩ = true → ∀ i < ts.count (2 * v + 2), ∃ j < ts.count (2 * v + 3), varId61 B v i j 0 ∈ Y) ∧
            (α ⟨v, hvn⟩ = false → ∀ j < ts.count (2 * v + 3), ∃ i < ts.count (2 * v + 2), varId61 B v i j 1 ∈ Y)) →
          (∀ i < ts.count (2 * n + 2), ∀ j < ts.count (2 * n + 3), varId61 B n i j 0 ∈ Y ∨ varId61 B n i j 1 ∈ Y) →
          !(f.eval α) = true → T.evalSet Y = true) ∧
        (∀ (α : Fin n → Bool) (Y : Finset Nat),
          (∀ v (hvn : v < n), ∀ i < ts.count (2 * v + 2), ∀ j < ts.count (2 * v + 3),
            (varId61 B v i j 0 ∈ Y ↔ α ⟨v, hvn⟩ = true) ∧
            (varId61 B v i j 1 ∈ Y ↔ α ⟨v, hvn⟩ = false)) →
          (∀ i < ts.count (2 * n + 2), ∀ j < ts.count (2 * n + 3),
            varId61 B n i j 0 ∉ Y ∧ varId61 B n i j 1 ∈ Y) →
          T.evalSet Y = !(f.eval α)) := by
    intro m
    induction m with
    | zero =>
        intro _ pre hts
        have h0 : wrapBody 0 = nnfToks n false f := rfl
        rw [h0] at hts ⊢
        obtain ⟨T, hL, hV, hE, hF, hB⟩ := hslice_form f false pre [] (by simpa using hts)
        exact ⟨T, hL, hV, hE, fun Y α hY hYn h1 => hF Y α hY hYn (by simpa using h1),
          fun α Y hY hYn => by simpa using hB α Y hY hYn⟩
    | succ m ih =>
        intro hm pre hts
        let prevBody := wrapBody m
        have hbody_eq : wrapBody (m + 1) = 1 :: 0 :: (2 * m + 2) :: (2 * m + 3) :: prevBody := by
          simp only [wrapBody, prevBody, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hbody_eq] at hts
        have hts_rec : ts = (pre ++ [1, 0, 2 * m + 2, 2 * m + 3]) ++ prevBody := by
          rw [hts]; simp [List.append_assoc]
        obtain ⟨Trest, hLr, hVr, hEr, hFr, hBr⟩ := ih (by omega) (pre ++ [1, 0, 2 * m + 2, 2 * m + 3]) hts_rec
        have hm_le : m ≤ n := by omega
        have hpos_i : pre.count (2 * m + 2) < ts.count (2 * m + 2) := by
          rw [hts]; simp [List.count_append]
        have hneg_j : pre.count (2 * m + 3) < ts.count (2 * m + 3) := by
          rw [hts]; simp [List.count_append]
        let tP := mkPosLit m (pre.count (2 * m + 2)) (hcnt_pos m hm_le).2
        let tN := mkNegLit m (pre.count (2 * m + 3)) (hcnt_pos m hm_le).1
        obtain ⟨hPL, hPV, hPE, hPenc⟩ := hmkPos_spec m hm_le (pre.count (2 * m + 2)) hpos_i
        obtain ⟨hNL, hNV, hNE, hNenc⟩ := hmkNeg_spec m hm_le (pre.count (2 * m + 3)) hneg_j
        have hdisjPN : Disjoint tP.vars tN.vars := by
          rw [Finset.disjoint_left]; intro z hzP hzN
          obtain ⟨j₁, hj₁, rfl⟩ := (hPV z).mp hzP
          obtain ⟨i₂, hi₂, heq⟩ := (hNV _).mp hzN
          have ⟨_, _, _, hp⟩ := varId61_inj (by have := hcnt_le (2 * m + 2); omega)
            (by have := hcnt_le (2 * m + 3); omega) (by omega)
            (by have := hcnt_le (2 * m + 2); omega) (by have := hcnt_le (2 * m + 3); omega) (by omega) heq
          omega
        have hdisj_all : Disjoint (LTerm.and tP tN).vars Trest.vars := by
          rw [Finset.disjoint_left]; intro z hzPN hzR
          obtain ⟨v₂, i₂, j₂, p₂, _, hi₂, hj₂, hp₂, heq, hI₂⟩ := (hVr z).mp hzR
          dsimp only [tP, tN, mkPosLit, mkNegLit] at hzPN
          simp only [LTerm.vars, Finset.mem_union, hPV, hNV] at hzPN
          rcases hzPN with ⟨j₁, hj₁, rfl⟩ | ⟨i₁, hi₁, rfl⟩
          · have ⟨ev, ei, ej, ep⟩ := varId61_inj (by have := hcnt_le (2 * m + 2); omega)
              (by have := hcnt_le (2 * m + 3); omega) (by omega)
              (by have := hcnt_le (2 * v₂ + 2); omega) (by have := hcnt_le (2 * v₂ + 3); omega) hp₂ heq
            subst ev ei ej ep
            rcases hI₂ with ⟨_, hge, _⟩ | ⟨h0, _, _⟩
            · simp [List.count_append] at hge
            · cases h0
          · have ⟨ev, ei, ej, ep⟩ := varId61_inj (by have := hcnt_le (2 * m + 2); omega)
              (by have := hcnt_le (2 * m + 3); omega) (by omega)
              (by have := hcnt_le (2 * v₂ + 2); omega) (by have := hcnt_le (2 * v₂ + 3); omega) hp₂ heq
            subst ev ei ej ep
            rcases hI₂ with ⟨h0, _, _⟩ | ⟨_, hge, _⟩
            · cases h0
            · simp [List.count_append] at hge
        refine ⟨.or (.and tP tN) Trest, ⟨⟨hPL, hNL, hdisjPN⟩, hLr, hdisj_all⟩, fun z => ?_, ?_,
          fun Y α hY hYn h1 => by simp [LTerm.evalSet_or, hFr Y α hY hYn h1],
          fun α Y hY hYn => ?_⟩
        · rw [hbody_eq]
          dsimp only [tP, tN, mkPosLit, mkNegLit]
          simp only [LTerm.vars, Finset.mem_union, hPV, hNV, hVr]
          have hcnt_ext : ∀ tok, (pre ++ 1 :: 0 :: (2 * m + 2) :: (2 * m + 3) :: prevBody).count tok =
              ((pre ++ [1, 0, 2 * m + 2, 2 * m + 3]) ++ prevBody).count tok := fun tok => by
            simp [List.count_append]
          constructor
          · rintro ((⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨v, i, j, p, hv, hi, hj, hp, rfl, hI⟩)
            · refine ⟨m, pre.count (2 * m + 2), j, 0, hm, hpos_i, hj, by omega, rfl,
                Or.inl ⟨rfl, Nat.le_refl _, ?_⟩⟩
              rw [hcnt_ext, List.count_append]; simp [List.count_append, List.count_cons]; omega
            · refine ⟨m, i, pre.count (2 * m + 3), 1, hm, hi, hneg_j, by omega, rfl,
                Or.inr ⟨rfl, Nat.le_refl _, ?_⟩⟩
              rw [hcnt_ext, List.count_append]; simp [List.count_append, List.count_cons]; omega
            · refine ⟨v, i, j, p, hv, hi, hj, hp, rfl, ?_⟩
              rcases hI with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
              · left; refine ⟨rfl, ?_, hcnt_ext _ ▸ h2⟩
                simp only [List.count_append] at h1; omega
              · right; refine ⟨rfl, ?_, hcnt_ext _ ▸ h2⟩
                simp only [List.count_append] at h1; omega
          · rintro ⟨v, i, j, p, hv, hi, hj, hp, rfl, ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩⟩
            · rw [hcnt_ext] at h2
              by_cases hlt : i < (pre ++ [1, 0, 2 * m + 2, 2 * m + 3]).count (2 * v + 2)
              · have hvm : v = m := by
                  by_contra hne
                  have : (pre ++ [1, 0, 2 * m + 2, 2 * m + 3]).count (2 * v + 2) = pre.count (2 * v + 2) := by
                    simp [List.count_append, List.count_cons,
                      beq_false_of_ne (show 1 ≠ 2 * v + 2 by omega),
                      beq_false_of_ne (show 0 ≠ 2 * v + 2 by omega),
                      beq_false_of_ne (show 2 * m + 2 ≠ 2 * v + 2 by omega),
                      beq_false_of_ne (show 2 * m + 3 ≠ 2 * v + 2 by omega)]
                  omega
                rw [hvm] at h1 h2 hi hj hlt ⊢
                have hieq : i = pre.count (2 * m + 2) := by
                  have : (pre ++ [1, 0, 2 * m + 2, 2 * m + 3]).count (2 * m + 2) = pre.count (2 * m + 2) + 1 := by
                    simp [List.count_append]
                  omega
                subst hieq; exact Or.inl (Or.inl ⟨j, hj, rfl⟩)
              · exact Or.inr ⟨v, i, j, 0, hv, hi, hj, by omega, rfl, Or.inl ⟨rfl, by omega, h2⟩⟩
            · rw [hcnt_ext] at h2
              by_cases hlt : j < (pre ++ [1, 0, 2 * m + 2, 2 * m + 3]).count (2 * v + 3)
              · have hvm : v = m := by
                  by_contra hne
                  have : (pre ++ [1, 0, 2 * m + 2, 2 * m + 3]).count (2 * v + 3) = pre.count (2 * v + 3) := by
                    simp [List.count_append, List.count_cons,
                      beq_false_of_ne (show 1 ≠ 2 * v + 3 by omega),
                      beq_false_of_ne (show 0 ≠ 2 * v + 3 by omega),
                      beq_false_of_ne (show 2 * m + 2 ≠ 2 * v + 3 by omega),
                      beq_false_of_ne (show 2 * m + 3 ≠ 2 * v + 3 by omega)]
                  omega
                rw [hvm] at h1 h2 hi hj hlt ⊢
                have hjeq : j = pre.count (2 * m + 3) := by
                  have : (pre ++ [1, 0, 2 * m + 2, 2 * m + 3]).count (2 * m + 3) = pre.count (2 * m + 3) + 1 := by
                    simp [List.count_append]
                  omega
                subst hjeq; exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
              · exact Or.inr ⟨v, i, j, 1, hv, hi, hj, by omega, rfl, Or.inr ⟨rfl, by omega, h2⟩⟩
        · rw [hbody_eq]
          have hl : (1 :: 0 :: (2 * m + 2) :: (2 * m + 3) :: prevBody).length = 4 + prevBody.length := by
            simp; omega
          rw [hl, htSlice_add]
          have h4 : tSlice pre.length 4 = emitTok61 ts pre.length ++ emitTok61 ts (pre.length + 1) ++
              emitTok61 ts (pre.length + 2) ++ emitTok61 ts (pre.length + 3) := by
            rw [show (4 : Nat) = ((1 + 1) + 1) + 1 by rfl, htSlice_add, htSlice_add, htSlice_add,
              htSlice_one, htSlice_one, htSlice_one, htSlice_one]
          have htk0 : ts.getD pre.length 0 = 1 := by rw [hts]; simp [List.getD_eq_getElem?_getD]
          have htk1 : ts.getD (pre.length + 1) 0 = 0 := by
            rw [hts]; simp [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega : pre.length ≤ pre.length + 1)]
          have htk2 : ts.getD (pre.length + 2) 0 = 2 * m + 2 := by
            rw [hts]; simp [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega : pre.length ≤ pre.length + 2)]
          have htk3 : ts.getD (pre.length + 3) 0 = 2 * m + 3 := by
            rw [hts]; simp [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega : pre.length ≤ pre.length + 3)]
          have hc2 : (ts.take (pre.length + 2)).count (2 * m + 2) = pre.count (2 * m + 2) := by
            rw [hts, List.take_append, List.take_of_length_le (by omega : pre.length ≤ pre.length + 2)]
            have hsub : pre.length + 2 - pre.length = 2 := by omega
            rw [hsub]; simp [List.count_append]
          have hc3 : (ts.take (pre.length + 3)).count (2 * m + 3) = pre.count (2 * m + 3) := by
            rw [hts, List.take_append, List.take_of_length_le (by omega : pre.length ≤ pre.length + 3)]
            have hsub : pre.length + 3 - pre.length = 3 := by omega
            rw [hsub]; simp [List.count_append]
          have hoff : pre.length + 4 = (pre ++ [1, 0, 2 * m + 2, 2 * m + 3]).length := by simp
          rw [h4, hoff, hEr]
          simp only [emitTok61, htk0, htk1, htk2, htk3]
          have hmod0 : (2 * m) % 2 = 0 := by omega
          have hdiv0 : (2 * m) / 2 = m := by omega
          have hmod1 : (2 * m + 1) % 2 = 1 := by omega
          have hdiv1 : (2 * m + 1) / 2 = m := by omega
          simp [hmod0, hdiv0, hmod1, hdiv1, hc2, hc3,
            show encodeLTerm tP = _ from hPenc, show encodeLTerm tN = _ from hNenc, B,
            encodeLTerm, List.append_assoc]
        · simp only [LTerm.evalSet_or, LTerm.evalSet_and, hBr α Y hY hYn]
          have hPN0 : (tP.evalSet Y && tN.evalSet Y) = false := by
            by_cases hmn : m < n
            · cases hα : α ⟨m, hmn⟩ with
              | false =>
                  have hP0 : tP.evalSet Y = false := Bool.eq_false_iff.mpr fun h => by
                    obtain ⟨j, hj, hmem⟩ := (hPE Y).mp h
                    have := ((hY m hmn _ hpos_i j hj).1).mp hmem; rw [hα] at this; cases this
                  simp [hP0]
              | true =>
                  have hN0 : tN.evalSet Y = false := Bool.eq_false_iff.mpr fun h => by
                    obtain ⟨i, hi, hmem⟩ := (hNE Y).mp h
                    have := ((hY m hmn i hi _ hneg_j).2).mp hmem; rw [hα] at this; cases this
                  simp [hN0]
            · obtain rfl : m = n := by omega
              have hP0 : tP.evalSet Y = false := Bool.eq_false_iff.mpr fun h => by
                obtain ⟨j, hj, hmem⟩ := (hPE Y).mp h; exact (hYn _ hpos_i j hj).1 hmem
              simp [hP0]
          simp [hPN0]
  obtain ⟨T, hTL, hTV, hTE, hTFwd, hTBwd⟩ := hwrap_spec (n + 1) (Nat.le_refl _) [] rfl
  have hvars_eq : S.vars = T.vars := by
    ext z; rw [hS_lin_vars.2.1, hTV]
    have hwb : wrapBody (n + 1) = ts := rfl
    simp only [InSlice, InSlice61, hwb, List.nil_append, List.count_nil, Nat.zero_le, true_and]
    constructor
    · rintro ⟨v, i, j, p, hv, hi, hj, hp, rfl⟩
      refine ⟨v, i, j, p, hv, hi, hj, hp, rfl, ?_⟩
      have : p = 0 ∨ p = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl ⟨rfl, hi⟩
      · exact Or.inr ⟨rfl, hj⟩
    · rintro ⟨v, i, j, p, hv, hi, hj, hp, rfl, _⟩
      exact ⟨v, i, j, p, hv, hi, hj, hp, rfl⟩
  have hred_eq : reduceToks61 n ts = encodeLinPair S T := by
    simp only [reduceToks61, encodeLinPair, hS_enc]
    congr 1
    have hwb : wrapBody (n + 1) = ts := rfl
    have hTE' : (List.range ts.length).flatMap (emitTok61 ts) = encodeLTerm T := by
      rw [hwb] at hTE
      simpa [tSlice, tSlice61] using hTE
    exact hTE'
  rw [hred_eq]
  apply Bool.eq_iff_iff.mpr
  rw [linValidWord_encodeLinPair, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    FiniteSearch.sat_iff_satisfiable]
  constructor
  · rintro ⟨_, _, _, hle⟩ ⟨α, hα⟩
    classical
    let Y : Finset Nat := S.vars.filter fun z =>
      ∃ v i j, v < n + 1 ∧ i < ts.count (2 * v + 2) ∧ j < ts.count (2 * v + 3) ∧
        ((∃ hvn : v < n, (α ⟨v, hvn⟩ = true ∧ z = varId61 B v i j 0) ∨
                         (α ⟨v, hvn⟩ = false ∧ z = varId61 B v i j 1)) ∨
         (v = n ∧ z = varId61 B n i j 1))
    have hY_spec_lt : ∀ v (hvn : v < n), ∀ i < ts.count (2 * v + 2), ∀ j < ts.count (2 * v + 3),
        (varId61 B v i j 0 ∈ Y ↔ α ⟨v, hvn⟩ = true) ∧
        (varId61 B v i j 1 ∈ Y ↔ α ⟨v, hvn⟩ = false) := by
      intro v hvn i hi j hj
      have hiB : i < B := by have := hcnt_le (2 * v + 2); omega
      have hjB : j < B := by have := hcnt_le (2 * v + 3); omega
      constructor
      · constructor
        · intro hm
          obtain ⟨_, v', i', j', hv', hi', hj', hbr⟩ := Finset.mem_filter.mp hm
          rcases hbr with ⟨hvn', ⟨h1, heq⟩ | ⟨_, heq⟩⟩ | ⟨hv'n, heq⟩
          · have ⟨ev, _, _, _⟩ := varId61_inj hiB hjB (by omega) (by have := hcnt_le (2 * v' + 2); omega)
              (by have := hcnt_le (2 * v' + 3); omega) (by omega) heq
            subst ev; exact h1
          · have ⟨_, _, _, ep⟩ := varId61_inj hiB hjB (by omega) (by have := hcnt_le (2 * v' + 2); omega)
              (by have := hcnt_le (2 * v' + 3); omega) (by omega) heq
            omega
          · have ⟨_, _, _, ep⟩ := varId61_inj hiB hjB (by omega) (by have := hcnt_le (2 * v' + 2); omega)
              (by have := hcnt_le (2 * v' + 3); omega) (by omega) (hv'n ▸ heq)
            omega
        · intro h1
          exact Finset.mem_filter.mpr ⟨(hS_lin_vars.2.1 _).mpr ⟨v, i, j, 0, by omega, hi, hj, by omega, rfl⟩,
            v, i, j, by omega, hi, hj, Or.inl ⟨hvn, Or.inl ⟨h1, rfl⟩⟩⟩
      · constructor
        · intro hm
          obtain ⟨_, v', i', j', hv', hi', hj', hbr⟩ := Finset.mem_filter.mp hm
          rcases hbr with ⟨hvn', ⟨_, heq⟩ | ⟨h1, heq⟩⟩ | ⟨hv'n, heq⟩
          · have ⟨_, _, _, ep⟩ := varId61_inj hiB hjB (by omega) (by have := hcnt_le (2 * v' + 2); omega)
              (by have := hcnt_le (2 * v' + 3); omega) (by omega) heq
            omega
          · have ⟨ev, _, _, _⟩ := varId61_inj hiB hjB (by omega) (by have := hcnt_le (2 * v' + 2); omega)
              (by have := hcnt_le (2 * v' + 3); omega) (by omega) heq
            subst ev; exact h1
          · have ⟨ev, _, _, _⟩ := varId61_inj hiB hjB (by omega) (by have := hcnt_le (2 * v' + 2); omega)
              (by have := hcnt_le (2 * v' + 3); omega) (by omega) (hv'n ▸ heq)
            omega
        · intro h1
          exact Finset.mem_filter.mpr ⟨(hS_lin_vars.2.1 _).mpr ⟨v, i, j, 1, by omega, hi, hj, by omega, rfl⟩,
            v, i, j, by omega, hi, hj, Or.inl ⟨hvn, Or.inr ⟨h1, rfl⟩⟩⟩
    have hY_spec_n : ∀ i < ts.count (2 * n + 2), ∀ j < ts.count (2 * n + 3),
        varId61 B n i j 0 ∉ Y ∧ varId61 B n i j 1 ∈ Y := by
      intro i hi j hj
      have hiB : i < B := by have := hcnt_le (2 * n + 2); omega
      have hjB : j < B := by have := hcnt_le (2 * n + 3); omega
      refine ⟨fun hm => ?_, Finset.mem_filter.mpr ⟨(hS_lin_vars.2.1 _).mpr
        ⟨n, i, j, 1, by omega, hi, hj, by omega, rfl⟩, n, i, j, by omega, hi, hj, Or.inr ⟨rfl, rfl⟩⟩⟩
      obtain ⟨_, v', i', j', _, hi', hj', hbr⟩ := Finset.mem_filter.mp hm
      rcases hbr with ⟨hvn', ⟨_, heq⟩ | ⟨_, heq⟩⟩ | ⟨hv'n, heq⟩
      · have ⟨ev, _, _, _⟩ := varId61_inj hiB hjB (by omega) (by have := hcnt_le (2 * v' + 2); omega)
          (by have := hcnt_le (2 * v' + 3); omega) (by omega) heq
        omega
      · have ⟨_, _, _, ep⟩ := varId61_inj hiB hjB (by omega) (by have := hcnt_le (2 * v' + 2); omega)
          (by have := hcnt_le (2 * v' + 3); omega) (by omega) heq
        omega
      · have ⟨_, _, _, ep⟩ := varId61_inj hiB hjB (by omega) (by have := hcnt_le (2 * v' + 2); omega)
          (by have := hcnt_le (2 * v' + 3); omega) (by omega) (hv'n ▸ heq)
        omega
    have hSY : S.evalSet Y = true := (hS_lin_vars.2.2 Y).mpr fun v i j hv hi hj => by
      by_cases hvn : v < n
      · cases h : α ⟨v, hvn⟩
        · exact Or.inr ((hY_spec_lt v hvn i hi j hj).2.mpr h)
        · exact Or.inl ((hY_spec_lt v hvn i hi j hj).1.mpr h)
      · obtain rfl : v = n := by omega
        exact Or.inr (hY_spec_n i hi j hj).2
    have hTY := hle Y (Finset.filter_subset _ _) hSY
    rw [hTBwd α Y hY_spec_lt hY_spec_n, hα] at hTY; cases hTY
  · intro hunsat
    refine ⟨hS_lin_vars.1, hTL, hvars_eq, fun Y _ hSY => ?_⟩
    have hSall := (hS_lin_vars.2.2 Y).mp hSY
    classical
    let α : Fin n → Bool := fun v =>
      decide (∀ i < ts.count (2 * v.val + 2), ∃ j < ts.count (2 * v.val + 3), varId61 B v.val i j 0 ∈ Y)
    have hα_f : f.eval α = false := Bool.eq_false_iff.mpr fun h => hunsat ⟨α, h⟩
    refine hTFwd Y α (fun v hvn => ⟨fun h1 => by simpa [α] using h1, fun h0 j hj => ?_⟩)
      (fun i hi j hj => hSall n i j (by omega) hi hj) (by simp [hα_f])
    simp only [α, decide_eq_false_iff_not] at h0
    push Not at h0
    obtain ⟨i₀, hi₀, hall0⟩ := h0
    exact ⟨i₀, hi₀, (hSall v i₀ j (by omega) hi₀ hj).resolve_left (hall0 j hj)⟩

section PrimrecProp61
open Primrec

private theorem list_count_nat_primrec : Primrec₂ (fun (l : List Nat) (a : Nat) => l.count a) := by
  refine (list_foldl fst (const 0)
    (Primrec.ite (Primrec.eq.comp (snd.comp snd) (snd.comp fst))
      (succ.comp (fst.comp snd)) (fst.comp snd)).to₂).of_eq fun ⟨l, a⟩ => ?_
  have hgen : ∀ acc : Nat, l.foldl (fun c x => if x = a then c + 1 else c) acc = acc + l.count a := by
    induction l with
    | nil => intro acc; simp
    | cons x tl ih =>
        intro acc; simp only [List.foldl_cons, List.count_cons, ih]
        by_cases hxa : x = a
        · subst hxa; simp; omega
        · simp [hxa, beq_false_of_ne hxa]
  simpa using hgen 0

private theorem list_flatMap_primrec {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {g : α → List β} {f : α → β → List γ} (hg : Primrec g) (hf : Primrec₂ f) :
    Primrec (fun a => (g a).flatMap (f a)) := by
  refine (list_foldl hg (const ([] : List γ))
    (list_append.comp (fst.comp snd) (hf.comp fst (snd.comp snd))).to₂).of_eq fun a => ?_
  have hgen : ∀ (l : List β) (acc : List γ),
      l.foldl (fun r x => r ++ f a x) acc = acc ++ l.flatMap (f a) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x tl ih => intro acc; simp [ih, List.append_assoc]
  simpa using hgen (g a) []

private theorem emitBinChain_primrec (op : List Bool) : Primrec (emitBinChain op) := by
  refine (Primrec.ite (Primrec.eq.comp (list_length) (const 0)) (const ([] : List Bool))
    (list_foldl list_tail (option_getD.comp list_head? (const ([] : List Bool)))
      (list_append.comp (list_append.comp (const op) (snd.comp snd)) (fst.comp snd)).to₂)).of_eq
    fun ws => ?_
  cases ws with
  | nil => simp [emitBinChain]
  | cons w tl => simp [emitBinChain]

private theorem tokStep_primrec' : Primrec₂ SATCertificate.tokStep := by
  have ph : Primrec (fun p : SATCertificate.TokState × Bool => p.1.1) := fst.comp fst
  have n : Primrec (fun p : SATCertificate.TokState × Bool => p.1.2.1) := fst.comp (snd.comp fst)
  have cur : Primrec (fun p : SATCertificate.TokState × Bool => p.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have rev : Primrec (fun p : SATCertificate.TokState × Bool => p.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  have b : Primrec (fun p : SATCertificate.TokState × Bool => p.2) := snd
  have mkSt (cph cn ccur : SATCertificate.TokState × Bool → Nat)
      (crev : SATCertificate.TokState × Bool → List Nat)
      (hph : Primrec cph) (hn : Primrec cn) (hcur : Primrec ccur) (hrev : Primrec crev) :
      Primrec (fun p => (cph p, (cn p, (ccur p, crev p)))) :=
    hph.pair (hn.pair (hcur.pair hrev))
  have err := mkSt _ _ _ _ (const 6) (const 0) (const 0) (const [])
  have br5 := cond b (mkSt _ _ _ _ (const 5) n (succ.comp cur) rev)
    (ite (nat_lt.comp cur n)
      (mkSt _ _ _ _ (const 1) n (const 0) (list_cons.comp (nat_add.comp cur (const 3)) rev)) err)
  have br4 := cond b (mkSt _ _ _ _ (const 5) n (const 0) rev) err
  have br3 := cond b (mkSt _ _ _ _ (const 4) n (const 0) rev)
    (mkSt _ _ _ _ (const 1) n (const 0) (list_cons.comp (const 2) rev))
  have br2 := cond b
    (mkSt _ _ _ _ (const 1) n (const 0) (list_cons.comp (const 1) rev))
    (mkSt _ _ _ _ (const 1) n (const 0) (list_cons.comp (const 0) rev))
  have br1 := cond b (mkSt _ _ _ _ (const 3) n (const 0) rev) (mkSt _ _ _ _ (const 2) n (const 0) rev)
  have br0 := cond b (mkSt _ _ _ _ (const 0) (succ.comp n) (const 0) (const []))
    (mkSt _ _ _ _ (const 1) n (const 0) (const []))
  refine (Primrec.ite (Primrec.eq.comp ph (const 0)) br0 <| Primrec.ite (Primrec.eq.comp ph (const 1)) br1 <|
    Primrec.ite (Primrec.eq.comp ph (const 2)) br2 <| Primrec.ite (Primrec.eq.comp ph (const 3)) br3 <|
    Primrec.ite (Primrec.eq.comp ph (const 4)) br4 <| Primrec.ite (Primrec.eq.comp ph (const 5)) br5 err).of_eq
    fun ⟨⟨phv, nv, curv, revv⟩, bit⟩ => ?_
  match phv with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [SATCertificate.tokStep, Bool.cond_eq_ite]
  | _ + 6 => simp [SATCertificate.tokStep]

private theorem tokenize_primrec' : Primrec SATCertificate.tokenize :=
  list_foldl Primrec.id (const (0, (0, (0, []))))
    (tokStep_primrec'.comp (fst.comp snd) (snd.comp snd)).to₂

private theorem evalFormulaNat0_isSome_primrec :
    Primrec (fun xs : List Bool => (SATCertificate.evalFormulaNat xs 0).isSome) := by
  have rpn0 : Primrec₂ (SATCertificate.rpnStep 0) := by
    have ok : Primrec (fun p : (Bool × List Bool) × Nat => p.1.1) := fst.comp fst
    have stk : Primrec (fun p : (Bool × List Bool) × Nat => p.1.2) := snd.comp fst
    have tok : Primrec (fun p : (Bool × List Bool) × Nat => p.2) := snd
    have hd1 := option_getD.comp (list_head?.comp stk) (const false)
    have tl1 := list_tail.comp stk
    have hd2 := option_getD.comp (list_head?.comp tl1) (const false)
    have tl2 := list_tail.comp tl1
    have fail : Primrec (fun _ : (Bool × List Bool) × Nat => (false, ([] : List Bool))) := const (false, [])
    have c1 := Primrec.ite (nat_le.comp (const 1) (list_length.comp stk))
      ((const true).pair (list_cons.comp (Primrec.not.comp hd1) tl1)) fail
    have c2 := Primrec.ite (nat_le.comp (const 2) (list_length.comp stk))
      ((const true).pair (list_cons.comp (Primrec.and.comp hd1 hd2) tl2)) fail
    have cvar := (const true).pair (list_cons.comp (const false) stk)
    refine (cond (Primrec.not.comp ok) fail <|
      Primrec.ite (Primrec.eq.comp tok (const 0)) ((const true).pair (list_cons.comp (const false) stk)) <|
      Primrec.ite (Primrec.eq.comp tok (const 1)) c1 <| Primrec.ite (Primrec.eq.comp tok (const 2)) c2 cvar).of_eq
      fun ⟨⟨okv, stkv⟩, tokv⟩ => ?_
    cases okv with
    | false => simp [SATCertificate.rpnStep]
    | true =>
        match tokv with
        | 0 => simp [SATCertificate.rpnStep]
        | 1 => rcases stkv with _ | ⟨_, _⟩ <;> simp [SATCertificate.rpnStep]
        | 2 => rcases stkv with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [SATCertificate.rpnStep]
        | _ + 3 => simp [SATCertificate.rpnStep]
  have st := tokenize_primrec'
  have rev := snd.comp (snd.comp (snd.comp st))
  have rpn := list_foldl rev (const (true, ([] : List Bool))) (rpn0.comp (fst.comp snd) (snd.comp snd)).to₂
  refine (Primrec.and.comp ((Primrec.eq.comp (fst.comp st) (const 1)).decide)
    (Primrec.and.comp (fst.comp rpn) ((Primrec.eq.comp (list_length.comp (snd.comp rpn)) (const 1)).decide))).of_eq
    fun xs => ?_
  simp only [SATCertificate.evalFormulaNat]
  by_cases h1 : (SATCertificate.tokenize xs).1 = 1
  · simp only [h1, ↓reduceIte, decide_true, Bool.true_and]
    rcases (SATCertificate.tokenize xs).2.2.2.foldl (SATCertificate.rpnStep 0) (true, []) with ⟨ok, stk⟩
    cases ok with
    | false => simp
    | true => rcases stk with _ | ⟨_, _ | _⟩ <;> simp
  · simp [h1]

private theorem nnfStep_primrec :
    Primrec (fun p : Nat × (List (List Nat × List Nat) × Nat) => nnfStep p.1 p.2.1 p.2.2) := by
  let D := Nat × (List (List Nat × List Nat) × Nat)
  have n : Primrec (fun p : D => p.1) := fst
  have stk : Primrec (fun p : D => p.2.1) := fst.comp snd
  have tok : Primrec (fun p : D => p.2.2) := snd.comp snd
  have hd1 := option_getD.comp (list_head?.comp stk) (const (([] : List Nat), ([] : List Nat)))
  have tl1 := list_tail.comp stk
  have hd2 := option_getD.comp (list_head?.comp tl1) (const (([] : List Nat), ([] : List Nat)))
  have tl2 := list_tail.comp tl1
  have p0 := list_cons.comp (const 0) (list_cons.comp (nat_add.comp (nat_mul.comp (const 2) n) (const 2))
    (list_cons.comp (nat_add.comp (nat_mul.comp (const 2) n) (const 3)) (const [])))
  have q0 := list_cons.comp (const 1) (list_cons.comp (nat_add.comp (nat_mul.comp (const 2) n) (const 2))
    (list_cons.comp (nat_add.comp (nat_mul.comp (const 2) n) (const 3)) (const [])))
  have br0 := list_cons.comp (p0.pair q0) stk
  have br1 := Primrec.ite (nat_le.comp (const 1) (list_length.comp stk))
    (list_cons.comp ((snd.comp hd1).pair (fst.comp hd1)) tl1) (const [])
  have br2 := Primrec.ite (nat_le.comp (const 2) (list_length.comp stk))
    (list_cons.comp
      ((list_cons.comp (const 0) (list_append.comp (fst.comp hd1) (fst.comp hd2))).pair
       (list_cons.comp (const 1) (list_append.comp (snd.comp hd1) (snd.comp hd2)))) tl2) (const [])
  have k := nat_sub.comp tok (const 3)
  have brV := list_cons.comp
    ((list_cons.comp (nat_add.comp (nat_mul.comp (const 2) k) (const 2)) (const [])).pair
     (list_cons.comp (nat_add.comp (nat_mul.comp (const 2) k) (const 3)) (const []))) stk
  refine (Primrec.ite (Primrec.eq.comp tok (const 0)) br0 <|
    Primrec.ite (Primrec.eq.comp tok (const 1)) br1 <|
    Primrec.ite (Primrec.eq.comp tok (const 2)) br2 brV).of_eq fun ⟨nv, stkv, tokv⟩ => ?_
  match tokv with
  | 0 => simp [nnfStep]
  | 1 => rcases stkv with _ | ⟨⟨_, _⟩, _⟩ <;> simp [nnfStep]
  | 2 => rcases stkv with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩ <;> simp [nnfStep]
  | kv + 3 => simp [nnfStep]

private theorem wrapDummies_primrec : Primrec₂ wrapDummies := by
  have hn : Primrec (fun p : Nat × List Nat => p.1) := fst
  have hts : Primrec (fun p : Nat × List Nat => p.2) := snd
  have hv : Primrec (fun p : (Nat × List Nat) × (List Nat × Nat) => p.2.2) := snd.comp snd
  have hacc : Primrec (fun p : (Nat × List Nat) × (List Nat × Nat) => p.2.1) := fst.comp snd
  exact list_foldl (list_range.comp (succ.comp hn)) hts
    (list_cons.comp (const 1) (list_cons.comp (const 0)
      (list_cons.comp (nat_add.comp (nat_mul.comp (const 2) hv) (const 2))
        (list_cons.comp (nat_add.comp (nat_mul.comp (const 2) hv) (const 3)) hacc)))).to₂

private theorem varId61_primrec :
    Primrec (fun p : (Nat × Nat) × (Nat × (Nat × Nat)) => varId61 p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) :=
  nat_add.comp
    (nat_mul.comp (const 2)
      (nat_add.comp
        (nat_mul.comp
          (nat_add.comp (nat_mul.comp (snd.comp fst) (fst.comp fst)) (fst.comp snd))
          (fst.comp fst))
        (fst.comp (snd.comp snd))))
    (snd.comp (snd.comp snd))

private theorem emitTok61_primrec : Primrec₂ emitTok61 := by
  have ts : Primrec (fun p : List Nat × Nat => p.1) := fst
  have k : Primrec (fun p : List Nat × Nat => p.2) := snd
  have B := succ.comp (list_length.comp ts)
  have tok := option_getD.comp (list_getElem?.comp ts k) (const 0)
  have m := nat_sub.comp tok (const 2)
  have v := nat_div.comp m (const 2)
  have pv := nat_add.comp (nat_mul.comp (const 2) v) (const 2)
  have qv := nat_add.comp (nat_mul.comp (const 2) v) (const 3)
  have icnt := list_count_nat_primrec.comp (list_take.comp k ts) pv
  have jcnt := list_count_nat_primrec.comp (list_take.comp k ts) qv
  have pcnt := list_count_nat_primrec.comp ts pv
  have qcnt := list_count_nat_primrec.comp ts qv
  have posMap := list_map (list_range.comp qcnt)
    (list_cons.comp (const true) (SATCertificate.unary_primrec.comp
      (varId61_primrec.comp
        (((B.comp fst).pair (v.comp fst)).pair ((icnt.comp fst).pair (snd.pair (const 0))))))).to₂
  have negMap := list_map (list_range.comp pcnt)
    (list_cons.comp (const true) (SATCertificate.unary_primrec.comp
      (varId61_primrec.comp
        (((B.comp fst).pair (v.comp fst)).pair (snd.pair ((jcnt.comp fst).pair (const 1))))))).to₂
  have brM := Primrec.ite (Primrec.eq.comp (nat_mod.comp m (const 2)) (const 0))
    ((emitBinChain_primrec [false, true]).comp posMap)
    ((emitBinChain_primrec [false, true]).comp negMap)
  refine (Primrec.ite (Primrec.eq.comp tok (const 0)) (const [false, false]) <|
    Primrec.ite (Primrec.eq.comp tok (const 1)) (const [false, true]) brM).of_eq fun ⟨tsv, kv⟩ => ?_
  unfold emitTok61
  rw [List.getD_eq_getElem?_getD]
  match h : tsv[kv]?.getD 0 with
  | 0 => simp
  | 1 => simp
  | mv + 2 => simp [h, beq_iff_eq]

private theorem reduceToks61_primrec : Primrec₂ reduceToks61 := by
  have n : Primrec (fun p : Nat × List Nat => p.1) := fst
  have ts : Primrec (fun p : Nat × List Nat => p.2) := snd
  have B := succ.comp (list_length.comp ts)
  have hInnerJ : Primrec (fun p : ((Nat × List Nat) × Nat) × Nat =>
      (List.range (p.1.1.2.count (2 * p.1.2 + 3))).map fun j =>
        false :: true :: (true :: SATCertificate.unary (varId61 (p.1.1.2.length + 1) p.1.2 p.2 j 0)) ++
          (true :: SATCertificate.unary (varId61 (p.1.1.2.length + 1) p.1.2 p.2 j 1))) := by
    have ts' : Primrec (fun p : ((Nat × List Nat) × Nat) × Nat => p.1.1.2) := snd.comp (fst.comp fst)
    have v' : Primrec (fun p : ((Nat × List Nat) × Nat) × Nat => p.1.2) := snd.comp fst
    have i' : Primrec (fun p : ((Nat × List Nat) × Nat) × Nat => p.2) := snd
    have B' := succ.comp (list_length.comp ts')
    have qcnt := list_count_nat_primrec.comp ts' (nat_add.comp (nat_mul.comp (const 2) v') (const 3))
    have e0 := list_cons.comp (const true) (SATCertificate.unary_primrec.comp
      (varId61_primrec.comp (((B'.comp fst).pair (v'.comp fst)).pair ((i'.comp fst).pair (snd.pair (const 0))))))
    have e1 := list_cons.comp (const true) (SATCertificate.unary_primrec.comp
      (varId61_primrec.comp (((B'.comp fst).pair (v'.comp fst)).pair ((i'.comp fst).pair (snd.pair (const 1))))))
    exact list_map (list_range.comp qcnt)
      (list_cons.comp (const false) (list_cons.comp (const true) (list_append.comp e0 e1))).to₂
  have hInnerI : Primrec (fun p : (Nat × List Nat) × Nat =>
      (List.range (p.1.2.count (2 * p.2 + 2))).flatMap fun i =>
        (List.range (p.1.2.count (2 * p.2 + 3))).map fun j =>
          false :: true :: (true :: SATCertificate.unary (varId61 (p.1.2.length + 1) p.2 i j 0)) ++
            (true :: SATCertificate.unary (varId61 (p.1.2.length + 1) p.2 i j 1))) :=
    list_flatMap_primrec
      (list_range.comp (list_count_nat_primrec.comp (snd.comp fst)
        (nat_add.comp (nat_mul.comp (const 2) snd) (const 2))))
      hInnerJ.to₂
  have sClauses := list_flatMap_primrec (list_range.comp (succ.comp n)) hInnerI.to₂
  have sWord := (emitBinChain_primrec [false, false]).comp sClauses
  have tWord := list_flatMap_primrec (list_range.comp (list_length.comp ts))
    (emitTok61_primrec.comp (ts.comp fst) snd).to₂
  exact list_append.comp sWord tWord

private theorem reduceCore61_primrec (fallback : List Bool) :
    Primrec (fun xs : List Bool =>
      if (SATCertificate.evalFormulaNat xs 0).isSome then
        let st := SATCertificate.tokenize xs
        let n := st.2.1
        let stk := st.2.2.2.foldl (nnfStep n) []
        let negToks := match stk with | (_, q) :: _ => q | [] => []
        reduceToks61 n (wrapDummies n negToks)
      else fallback) := by
  have st := tokenize_primrec'
  have n := fst.comp (snd.comp st)
  have rev := snd.comp (snd.comp (snd.comp st))
  have stk := list_foldl rev (const ([] : List (List Nat × List Nat)))
    (nnfStep_primrec.comp ((n.comp fst).pair snd)).to₂
  have negToks := snd.comp (option_getD.comp (list_head?.comp stk) (const (([] : List Nat), ([] : List Nat))))
  have body := reduceToks61_primrec.comp n (wrapDummies_primrec.comp n negToks)
  refine (cond evalFormulaNat0_isSome_primrec body (const fallback)).of_eq fun xs => ?_
  cases h : (SATCertificate.evalFormulaNat xs 0).isSome with
  | false => simp [h]
  | true =>
      simp only [h, ↓reduceIte, Bool.cond_true]
      cases (SATCertificate.tokenize xs).2.2.2.foldl (nnfStep (SATCertificate.tokenize xs).2.1) [] <;> rfl

end PrimrecProp61

private theorem tokenize_encodeFormula' {n : Nat} (f : Formula n) :
    SATCertificate.tokenize (SATCertificate.encodeFormula f) =
      (1, (n, (0, (SATCertificate.bodyTokens f).reverse))) := by
  have h1 : ∀ k m rest, (List.replicate k true ++ false :: rest).foldl SATCertificate.tokStep
      (0, (m, (0, []))) = rest.foldl SATCertificate.tokStep (1, (m + k, (0, []))) := by
    intro k; induction k with
    | zero => intro m rest; simp [SATCertificate.tokStep]
    | succ k ih =>
        intro m rest
        simpa [List.replicate_succ, SATCertificate.tokStep, Nat.add_assoc, Nat.add_comm 1 k] using ih (m + 1) rest
  have h5 : ∀ k cur rev rest, cur + k < n →
      (List.replicate k true ++ false :: rest).foldl SATCertificate.tokStep (5, (n, (cur, rev))) =
        rest.foldl SATCertificate.tokStep (1, (n, (0, (cur + k + 3) :: rev))) := by
    intro k; induction k with
    | zero => intro cur rev rest h; simp [SATCertificate.tokStep, show cur < n by omega]
    | succ k ih =>
        intro cur rev rest h
        simpa [List.replicate_succ, SATCertificate.tokStep, Nat.add_assoc, Nat.add_comm 1 k] using
          ih (cur + 1) rev rest (by omega)
  have hb : ∀ (g : Formula n) rev rest,
      (SATCertificate.encodeBody g ++ rest).foldl SATCertificate.tokStep (1, (n, (0, rev))) =
        rest.foldl SATCertificate.tokStep (1, (n, (0, (SATCertificate.bodyTokens g).reverse ++ rev))) := by
    intro g; induction g with
    | falsum => intro _ _; rfl
    | neg g ih =>
        intro rev rest
        simp only [SATCertificate.encodeBody, SATCertificate.bodyTokens, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        exact ih (1 :: rev) rest
    | conj g₁ g₂ ih₁ ih₂ =>
        intro rev rest
        simp only [SATCertificate.encodeBody, SATCertificate.bodyTokens, List.reverse_cons,
          List.reverse_append, List.append_assoc, List.singleton_append]
        change (SATCertificate.encodeBody g₁ ++ (SATCertificate.encodeBody g₂ ++ rest)).foldl
          SATCertificate.tokStep (1, (n, (0, 2 :: rev))) = _
        rw [ih₁ (2 :: rev) (SATCertificate.encodeBody g₂ ++ rest), ih₂ _ rest]
    | var i =>
        intro rev rest
        simpa only [SATCertificate.encodeBody, SATCertificate.unary, SATCertificate.bodyTokens,
          List.reverse_singleton, List.singleton_append, List.cons_append, List.nil_append,
          List.append_assoc, List.foldl_cons, SATCertificate.tokStep, ↓reduceIte, Nat.zero_add] using
          h5 i.val 0 rev rest (by simp [i.isLt])
  have hp0 := h1 n 0 (SATCertificate.encodeBody f)
  have hpb := hb f [] []
  simp only [Nat.zero_add, List.append_nil] at hp0 hpb
  simpa [SATCertificate.tokenize, SATCertificate.encodeFormula, SATCertificate.unary, List.append_assoc] using
    hp0.trans hpb

/-- **DS16 Proposition 6.1 (`unSatWord ≤_m linValidWord`, `[DS16-E6]`):** Proper unsatisfiability
`OptimalProofSystems.unSatWord` polynomial-size primitive-recursively reduces to `linValidWord`. -/
theorem ds16_prop6_1_unSat :
    SATCertificate.PolyPrimrecReduces OptimalProofSystems.unSatWord linValidWord := by
  refine ⟨reduceUnSat61, 60000, 6, reduceCore61_primrec [], fun xs => ?_, fun xs => ?_⟩
  · rcases hd : SATCertificate.decodeFormula xs with _ | ⟨n, f⟩
    · simp [reduceUnSat61, SATCertificate.evalFormulaNat_eq, hd]
    · obtain rfl := SATCertificate.decodeFormula_sound hd
      have hspec := (reduceToks61_spec f).2
      simp only [reduceUnSat61, SATCertificate.evalFormulaNat_eq, hd, Option.isSome_some, ↓reduceIte]
      rw [tokenize_encodeFormula']
      dsimp only
      rw [foldl_nnfStep_bodyTokens]
      exact hspec
  · rcases hd : SATCertificate.decodeFormula xs with _ | ⟨n, f⟩
    · simp [OptimalProofSystems.unSatWord_eq_false_of_malformed hd, reduceUnSat61,
        SATCertificate.evalFormulaNat_eq, hd, linValidWord, decodeLinPair, decodeLTerm]
    · obtain rfl := SATCertificate.decodeFormula_sound hd
      have hspec := (reduceToks61_spec f).1
      rw [OptimalProofSystems.unSatWord_encodeFormula]
      simp only [reduceUnSat61, SATCertificate.evalFormulaNat_eq, hd, Option.isSome_some, ↓reduceIte]
      rw [tokenize_encodeFormula']
      dsimp only
      rw [foldl_nnfStep_bodyTokens]
      exact hspec.symm

/-- **DS16 Proposition 6.1 (`coSatWord ≤_m linValidWord`, `[DS16-E6]`):** `OptimalProofSystems.coSatWord`
polynomial-size primitive-recursively reduces to `linValidWord`. -/
theorem ds16_prop6_1_coSat :
    SATCertificate.PolyPrimrecReduces OptimalProofSystems.coSatWord linValidWord := by
  refine ⟨reduceCoSat61, 60000, 6, reduceCore61_primrec (encodeLinPair (.var 0) (.var 0)),
    fun xs => ?_, fun xs => ?_⟩
  · rcases hd : SATCertificate.decodeFormula xs with _ | ⟨n, f⟩
    · have h6 : 1 ≤ (xs.length + 1) ^ 6 := Nat.one_le_pow 6 (xs.length + 1) (by omega)
      simp only [reduceCoSat61, SATCertificate.evalFormulaNat_eq, hd, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, encodeLinPair, encodeLTerm, SATCertificate.unary,
        List.length_append, List.length_cons, List.length_nil, List.length_replicate]
      omega
    · obtain rfl := SATCertificate.decodeFormula_sound hd
      have hspec := (reduceToks61_spec f).2
      simp only [reduceCoSat61, SATCertificate.evalFormulaNat_eq, hd, Option.isSome_some, ↓reduceIte]
      rw [tokenize_encodeFormula']
      dsimp only
      rw [foldl_nnfStep_bodyTokens]
      exact hspec
  · rcases hd : SATCertificate.decodeFormula xs with _ | ⟨n, f⟩
    · have hco : OptimalProofSystems.coSatWord xs = true := by
        simp [OptimalProofSystems.coSatWord, SATCertificate.satWord_malformed hd]
      have hlv : linValidWord (encodeLinPair (.var 0) (.var 0)) = true :=
        (linValidWord_encodeLinPair (.var 0) (.var 0)).mpr ⟨trivial, trivial, rfl, fun _ _ h => h⟩
      simp [hco, reduceCoSat61, SATCertificate.evalFormulaNat_eq, hd, hlv]
    · obtain rfl := SATCertificate.decodeFormula_sound hd
      have hspec := (reduceToks61_spec f).1
      rw [OptimalProofSystems.coSatWord_encodeFormula]
      simp only [reduceCoSat61, SATCertificate.evalFormulaNat_eq, hd, Option.isSome_some, ↓reduceIte]
      rw [tokenize_encodeFormula']
      dsimp only
      rw [foldl_nnfStep_bodyTokens]
      exact hspec.symm

/-- **DS16 Corollary 6.9 (`PolyPrimrecInNP` Collapse — Wired to `OptimalProofSystems`):**
If `linValidWord` belongs to `PolyPrimrecInNP` (e.g., via any primitive-recursively checkable
complete sound linear rewriting system combined with `ds16_thm6_8`'s `O(n^4)` derivation bound),
then BOTH `coSatWord` and `unSatWord` lie in `PolyPrimrecInNP` and every `SATCertificate.InNP`
language has its complement in `PolyPrimrecInNP`. -/
theorem ds16_cor6_9_polyPrimrec (hL : OptimalProofSystems.PolyPrimrecInNP linValidWord) :
    OptimalProofSystems.PolyPrimrecInNP OptimalProofSystems.coSatWord ∧
    OptimalProofSystems.PolyPrimrecInNP OptimalProofSystems.unSatWord ∧
    (∀ L : List Bool → Bool, SATCertificate.InNP L →
      OptimalProofSystems.PolyPrimrecInNP (fun x => !L x)) := by
  have hco : OptimalProofSystems.PolyPrimrecInNP OptimalProofSystems.coSatWord :=
    OptimalProofSystems.polyPrimrecInNP_of_polyPrimrecReduces ds16_prop6_1_coSat hL
  have hun : OptimalProofSystems.PolyPrimrecInNP OptimalProofSystems.unSatWord :=
    OptimalProofSystems.polyPrimrecInNP_of_polyPrimrecReduces ds16_prop6_1_unSat hL
  exact ⟨hco, hun, OptimalProofSystems.polyPrimrecInNP_complement_iff_coSatWord.mpr hco⟩

/-- **DS16 Corollary 6.9 (Physical `BinaryMachine` Cook–Reckhow Collapse — Wired to
`OptimalProofSystems`):** Under a `BinaryMachine` polynomial-time reduction `unSatWord ≤_p linValidWord`
and the `BinaryMachine` Cook–Levin hypothesis `hCL`, any polynomially bounded `ClockedVerifierFor
linValidWord` (a poly-bounded proof system for linear inferences) implies BOTH `NP = coNP` on
`BinaryMachine` and the existence of a polynomially bounded `CookReckhowSystem`. -/
theorem ds16_cor6_9_binaryMachine
    (hCL : ∀ L : List Bool → Bool, SATCertificate.InNP L → OptimalProofSystems.PolyTimeReduces L SATCertificate.satWord)
    (hred : OptimalProofSystems.PolyTimeReduces OptimalProofSystems.unSatWord linValidWord)
    (hV : ∃ V : OptimalProofSystems.ClockedVerifierFor linValidWord, OptimalProofSystems.PolyBoundedFor V) :
    (∀ L : List Bool → Bool, SATCertificate.InNP L → SATCertificate.InNP (fun x => !L x)) ∧
    (∃ S : OptimalProofSystems.CookReckhowSystem, OptimalProofSystems.PolyBoundedFor S) := by
  have hlinNP : SATCertificate.InNP linValidWord :=
    (OptimalProofSystems.inNP_iff_exists_polyBounded_verifier linValidWord).mpr hV
  have hunNP : SATCertificate.InNP OptimalProofSystems.unSatWord :=
    OptimalProofSystems.inNP_of_polyTimeReduces hred hlinNP
  have hS : ∃ S : OptimalProofSystems.CookReckhowSystem, OptimalProofSystems.PolyBoundedFor S :=
    OptimalProofSystems.inNP_unSatWord_iff_polyBounded_proofSystem.mp hunNP
  exact ⟨(OptimalProofSystems.np_closed_under_complement_iff_of_polyTimeReduces hCL).mpr hS, hS⟩

/-- **DS16 Corollary 6.9 (Contrapositive Separation):** Unless every `SATCertificate.InNP` language
has its complement in `PolyPrimrecInNP`, `linValidWord ∉ PolyPrimrecInNP` (so no
primitive-recursively checkable sound linear rewriting system can be complete for `L`). -/
theorem ds16_cor6_9_no_poly_complete_linear_trs
    (hsep : ¬ ∀ L : List Bool → Bool, SATCertificate.InNP L →
      OptimalProofSystems.PolyPrimrecInNP (fun x => !L x)) :
    ¬ OptimalProofSystems.PolyPrimrecInNP linValidWord :=
  fun hL => hsep (ds16_cor6_9_polyPrimrec hL).2.2

end PNP.DS16LinearRewriting
