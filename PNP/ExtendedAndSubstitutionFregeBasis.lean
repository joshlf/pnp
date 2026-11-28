import PNP.ExtendedAndSubstitutionFregeCore

/-!
# Boolean Basis Invariance and Cook–Reckhow Theorem 4.10 (`EF ≤_p SF₀₁ ≤_p SF`)

Constructive, choice-free (`[propext, Quot.sound]`) intermediate layer extending
`PNP.ExtendedAndSubstitutionFregeCore`:

1. **Basis Translation Invariance:** `{var, bot, imp} ↔ {¬, ∧, ∨}` Frege `p`-equivalence
   (`basisNegAndOr_frege_p_equiv`), generic cross-language `p`-simulation (`translateCrossLang`),
   and `{NAND}` Frege downward `p`-simulation (`pformFrege_p_simulates_nandFrege`).
2. **Substitution Frege & Cook–Reckhow (1979) Theorem 4.10 (`EF ≤_p SF₀₁ ≤_p SF`):**
   closed Substitution Frege (`SFDeriv`), `0/1`-Substitution Frege (`SF01Deriv`), soundness
   (`sfDeriv_sound`, `sf01Deriv_sound`), one-pass polynomial DAG implication wrapping
   (`dagWrapImp`), and zero-blowup top-down `0/1`-substitution elimination
   (`sf01_p_simulates_ef`, `sf_p_simulates_ef`) with explicit cubic formula-size bounds.
-/

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.ExtendedAndSubstitutionFrege

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing

/-! ### Reusable `GFBuilder` Push Lemmas -/

private theorem gfPush_len {L : FormulaLang} {rules : List (GenFregeRule L)} {hyps : List L.Form}
    {b : GFBuilder L rules hyps} {s : GenFregeStep L} {hv : s.isValid hyps rules b.lines = true} :
    (b.push s hv).steps.length = b.steps.length + 1 := by
  simp [GFBuilder.push]

private theorem gfPushHyp_len {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} {b : GFBuilder L rules hyps} {φ : L.Form} {hm : φ ∈ hyps} :
    (b.pushHyp φ hm).steps.length = b.steps.length + 1 := gfPush_len

private theorem gfPushHyp_old {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} {b : GFBuilder L rules hyps} {φ : L.Form} {hm : φ ∈ hyps}
    {k : Nat} (hk : k < b.steps.length) :
    (b.pushHyp φ hm).lines.getD k L.botForm = b.lines.getD k L.botForm :=
  b.push_getD_old _ _ hk

private theorem gfPushHyp_new {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} {b : GFBuilder L rules hyps} {φ : L.Form} {hm : φ ∈ hyps} :
    (b.pushHyp φ hm).lines.getD b.steps.length L.botForm = φ :=
  b.push_getD_new _ _

private theorem gfPushRule0_len {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} {b : GFBuilder L rules hyps} {idx : Nat} {σ : Nat → L.Form}
    {hidx : idx < rules.length} {hprem : rules[idx].premises = []} :
    (b.pushRule0 idx σ hidx hprem).steps.length = b.steps.length + 1 := gfPush_len

private theorem gfPushRule0_old {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} {b : GFBuilder L rules hyps} {idx : Nat} {σ : Nat → L.Form}
    {hidx : idx < rules.length} {hprem : rules[idx].premises = []}
    {k : Nat} (hk : k < b.steps.length) :
    (b.pushRule0 idx σ hidx hprem).lines.getD k L.botForm = b.lines.getD k L.botForm :=
  b.push_getD_old _ _ hk

private theorem gfPushRule0_new {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} {b : GFBuilder L rules hyps} {idx : Nat} {σ : Nat → L.Form}
    {hidx : idx < rules.length} {hprem : rules[idx].premises = []} :
    (b.pushRule0 idx σ hidx hprem).lines.getD b.steps.length L.botForm =
      L.subst σ rules[idx].concl := by
  dsimp only [GFBuilder.pushRule0]
  rw [b.push_getD_new]
  simp [GenFregeStep.formula, hidx]

private theorem gfPushRule1_len {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} {b : GFBuilder L rules hyps} {idx p0 : Nat} {σ : Nat → L.Form}
    {P0 : L.Form} {hidx : idx < rules.length} {hprem : rules[idx].premises = [P0]}
    {hp0 : p0 < b.steps.length} {hg0 : b.lines.getD p0 L.botForm = L.subst σ P0} :
    (b.pushRule1 idx p0 σ hidx hprem hp0 hg0).steps.length = b.steps.length + 1 := gfPush_len

private theorem gfPushRule1_old {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} {b : GFBuilder L rules hyps} {idx p0 : Nat} {σ : Nat → L.Form}
    {P0 : L.Form} {hidx : idx < rules.length} {hprem : rules[idx].premises = [P0]}
    {hp0 : p0 < b.steps.length} {hg0 : b.lines.getD p0 L.botForm = L.subst σ P0}
    {k : Nat} (hk : k < b.steps.length) :
    (b.pushRule1 idx p0 σ hidx hprem hp0 hg0).lines.getD k L.botForm = b.lines.getD k L.botForm :=
  b.push_getD_old _ _ hk

private theorem gfPushRule1_new {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} {b : GFBuilder L rules hyps} {idx p0 : Nat} {σ : Nat → L.Form}
    {P0 : L.Form} {hidx : idx < rules.length} {hprem : rules[idx].premises = [P0]}
    {hp0 : p0 < b.steps.length} {hg0 : b.lines.getD p0 L.botForm = L.subst σ P0} :
    (b.pushRule1 idx p0 σ hidx hprem hp0 hg0).lines.getD b.steps.length L.botForm =
      L.subst σ rules[idx].concl := by
  dsimp only [GFBuilder.pushRule1]
  rw [b.push_getD_new]
  simp [GenFregeStep.formula, hidx]

private theorem gfPushRule2_len {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} {b : GFBuilder L rules hyps} {idx p0 p1 : Nat} {σ : Nat → L.Form}
    {P0 P1 : L.Form} {hidx : idx < rules.length} {hprem : rules[idx].premises = [P0, P1]}
    {hp0 : p0 < b.steps.length} {hp1 : p1 < b.steps.length}
    {hg0 : b.lines.getD p0 L.botForm = L.subst σ P0}
    {hg1 : b.lines.getD p1 L.botForm = L.subst σ P1} :
    (b.pushRule2 idx p0 p1 σ hidx hprem hp0 hp1 hg0 hg1).steps.length = b.steps.length + 1 :=
  gfPush_len

private theorem gfPushRule2_old {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} {b : GFBuilder L rules hyps} {idx p0 p1 : Nat} {σ : Nat → L.Form}
    {P0 P1 : L.Form} {hidx : idx < rules.length} {hprem : rules[idx].premises = [P0, P1]}
    {hp0 : p0 < b.steps.length} {hp1 : p1 < b.steps.length}
    {hg0 : b.lines.getD p0 L.botForm = L.subst σ P0}
    {hg1 : b.lines.getD p1 L.botForm = L.subst σ P1}
    {k : Nat} (hk : k < b.steps.length) :
    (b.pushRule2 idx p0 p1 σ hidx hprem hp0 hp1 hg0 hg1).lines.getD k L.botForm =
      b.lines.getD k L.botForm :=
  b.push_getD_old _ _ hk

private theorem gfPushRule2_new {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} {b : GFBuilder L rules hyps} {idx p0 p1 : Nat} {σ : Nat → L.Form}
    {P0 P1 : L.Form} {hidx : idx < rules.length} {hprem : rules[idx].premises = [P0, P1]}
    {hp0 : p0 < b.steps.length} {hp1 : p1 < b.steps.length}
    {hg0 : b.lines.getD p0 L.botForm = L.subst σ P0}
    {hg1 : b.lines.getD p1 L.botForm = L.subst σ P1} :
    (b.pushRule2 idx p0 p1 σ hidx hprem hp0 hp1 hg0 hg1).lines.getD b.steps.length L.botForm =
      L.subst σ rules[idx].concl := by
  dsimp only [GFBuilder.pushRule2]
  rw [b.push_getD_new]
  simp [GenFregeStep.formula, hidx]

/-! ## Section 1: Boolean Basis Translation Invariance (`{¬, ∧, ∨}` and `{NAND}`) -/

/-- Propositional formulas over the complete De Morgan basis `{¬, ∧, ∨}`. -/
inductive NegAndOrForm where
  | var (v : Nat)
  | neg (φ : NegAndOrForm)
  | and (φ ψ : NegAndOrForm)
  | or (φ ψ : NegAndOrForm)
  deriving DecidableEq, Inhabited

namespace NegAndOrForm

/-- Syntactic symbol size of a `NegAndOrForm`. -/
def formSize : NegAndOrForm → Nat
  | .var _ => 1
  | .neg φ => 1 + formSize φ
  | .and φ ψ => 1 + formSize φ + formSize ψ
  | .or φ ψ => 1 + formSize φ + formSize ψ

/-- Positive symbol size (`≥ 1`). -/
theorem formSize_pos (φ : NegAndOrForm) : 1 ≤ φ.formSize := by
  cases φ <;> simp only [formSize] <;> omega

/-- Boolean evaluation of `NegAndOrForm`. -/
def eval (ρ : Nat → Bool) : NegAndOrForm → Bool
  | .var v => ρ v
  | .neg φ => !(eval ρ φ)
  | .and φ ψ => eval ρ φ && eval ρ ψ
  | .or φ ψ => eval ρ φ || eval ρ ψ

/-- Simultaneous substitution on `NegAndOrForm`. -/
def subst (σ : Nat → NegAndOrForm) : NegAndOrForm → NegAndOrForm
  | .var v => σ v
  | .neg φ => .neg (subst σ φ)
  | .and φ ψ => .and (subst σ φ) (subst σ ψ)
  | .or φ ψ => .or (subst σ φ) (subst σ ψ)

/-- Semantic substitution lemma for `NegAndOrForm`. -/
theorem eval_subst (σ : Nat → NegAndOrForm) (φ : NegAndOrForm) (ρ : Nat → Bool) :
    (φ.subst σ).eval ρ = φ.eval (fun v => (σ v).eval ρ) := by
  induction φ <;> simp only [subst, eval, *]

/-- Composition of substitutions on `NegAndOrForm`. -/
theorem subst_comp (σ τ : Nat → NegAndOrForm) (φ : NegAndOrForm) :
    (φ.subst σ).subst τ = φ.subst (fun v => (σ v).subst τ) := by
  induction φ <;> simp only [subst, *]

/-- Variable occurrence predicate on `NegAndOrForm`. -/
def occursIn (w : Nat) : NegAndOrForm → Bool
  | .var v => decide (v = w)
  | .neg φ => occursIn w φ
  | .and φ ψ => occursIn w φ || occursIn w ψ
  | .or φ ψ => occursIn w φ || occursIn w ψ

/-- Substitution congruence on occurring variables for `NegAndOrForm`. -/
theorem subst_congr_occurs {σ₁ σ₂ : Nat → NegAndOrForm} (φ : NegAndOrForm)
    (h : ∀ v, φ.occursIn v = true → σ₁ v = σ₂ v) :
    φ.subst σ₁ = φ.subst σ₂ := by
  induction φ with
  | var v => exact h v (decide_eq_true rfl)
  | neg φ ih => exact congrArg NegAndOrForm.neg (ih h)
  | and φ ψ ih₁ ih₂ =>
      simp only [subst]
      rw [ih₁ (fun v hv => h v (by simp only [occursIn, hv, Bool.true_or])),
          ih₂ (fun v hv => h v (by simp only [occursIn, hv, Bool.or_true]))]
  | or φ ψ ih₁ ih₂ =>
      simp only [subst]
      rw [ih₁ (fun v hv => h v (by simp only [occursIn, hv, Bool.true_or])),
          ih₂ (fun v hv => h v (by simp only [occursIn, hv, Bool.or_true]))]

/-- Evaluation congruence on occurring variables for `NegAndOrForm`. -/
theorem eval_congr_occurs {ρ₁ ρ₂ : Nat → Bool} (φ : NegAndOrForm)
    (h : ∀ v, φ.occursIn v = true → ρ₁ v = ρ₂ v) :
    φ.eval ρ₁ = φ.eval ρ₂ := by
  induction φ with
  | var v => exact h v (decide_eq_true rfl)
  | neg φ ih => exact congrArg Bool.not (ih h)
  | and φ ψ ih₁ ih₂ =>
      simp only [eval]
      rw [ih₁ (fun v hv => h v (by simp only [occursIn, hv, Bool.true_or])),
          ih₂ (fun v hv => h v (by simp only [occursIn, hv, Bool.or_true]))]
  | or φ ψ ih₁ ih₂ =>
      simp only [eval]
      rw [ih₁ (fun v hv => h v (by simp only [occursIn, hv, Bool.true_or])),
          ih₂ (fun v hv => h v (by simp only [occursIn, hv, Bool.or_true]))]

/-- Size upper bound under substitution for `NegAndOrForm`. -/
theorem formSize_subst_le (σ : Nat → NegAndOrForm) (φ : NegAndOrForm) (M : Nat) (hM : 1 ≤ M)
    (hbound : ∀ v, φ.occursIn v = true → (σ v).formSize ≤ M) :
    (φ.subst σ).formSize ≤ φ.formSize * M := by
  induction φ with
  | var v => simpa [subst, formSize] using hbound v (decide_eq_true rfl)
  | neg φ ih =>
      have h1 := ih hbound
      simp only [subst, formSize, Nat.add_mul, Nat.one_mul]; omega
  | and φ ψ ih₁ ih₂ =>
      have h1 := ih₁ (fun v hv => hbound v (by simp only [occursIn, hv, Bool.true_or]))
      have h2 := ih₂ (fun v hv => hbound v (by simp only [occursIn, hv, Bool.or_true]))
      simp only [subst, formSize, Nat.add_mul, Nat.one_mul]; omega
  | or φ ψ ih₁ ih₂ =>
      have h1 := ih₁ (fun v hv => hbound v (by simp only [occursIn, hv, Bool.true_or]))
      have h2 := ih₂ (fun v hv => hbound v (by simp only [occursIn, hv, Bool.or_true]))
      simp only [subst, formSize, Nat.add_mul, Nat.one_mul]; omega

/-- Derived implication `¬φ ∨ ψ` in `NegAndOrForm`. -/
def imp (φ ψ : NegAndOrForm) : NegAndOrForm := .or (.neg φ) ψ

/-- Derived biconditional `(φ → ψ) ∧ (ψ → φ)` in `NegAndOrForm`. -/
def iff (φ ψ : NegAndOrForm) : NegAndOrForm := .and (imp φ ψ) (imp ψ φ)

end NegAndOrForm

/-- Canonical `FormulaLang` instance for `{¬, ∧, ∨}` formulas. -/
def negAndOrLang : FormulaLang where
  Form := NegAndOrForm
  decEq := inferInstance
  inhab := inferInstance
  varForm := NegAndOrForm.var
  botForm := .and (.var 0) (.neg (.var 0))
  formSize := NegAndOrForm.formSize
  formSize_pos := NegAndOrForm.formSize_pos
  eval := NegAndOrForm.eval
  subst := NegAndOrForm.subst
  occursIn := NegAndOrForm.occursIn
  eval_subst := NegAndOrForm.eval_subst
  subst_comp := NegAndOrForm.subst_comp
  subst_varForm := fun φ => by induction φ <;> simp only [NegAndOrForm.subst, *]
  subst_congr_occurs := fun _ _ φ h => NegAndOrForm.subst_congr_occurs φ h
  formSize_subst_le := fun σ φ M hM hb => NegAndOrForm.formSize_subst_le σ φ M hM hb
  formSize_occurs_var_le := fun σ φ v hv => by
    induction φ with
    | var w =>
        have hw : w = v := of_decide_eq_true hv
        subst hw; exact Nat.le_refl _
    | neg φ ih =>
        have := ih hv; simp only [NegAndOrForm.subst, NegAndOrForm.formSize]; omega
    | and φ ψ ih₁ ih₂ =>
        simp only [NegAndOrForm.occursIn, Bool.or_eq_true] at hv
        simp only [NegAndOrForm.subst, NegAndOrForm.formSize]
        rcases hv with h₁ | h₂
        · have := ih₁ h₁; omega
        · have := ih₂ h₂; omega
    | or φ ψ ih₁ ih₂ =>
        simp only [NegAndOrForm.occursIn, Bool.or_eq_true] at hv
        simp only [NegAndOrForm.subst, NegAndOrForm.formSize]
        rcases hv with h₁ | h₂
        · have := ih₁ h₁; omega
        · have := ih₂ h₂; omega

/-- Linear-size semantic translation from `{¬, ∧, ∨}` to `{var, bot, imp}`. -/
def negAndOrToPForm : NegAndOrForm → PForm
  | .var v => PForm.var v
  | .neg φ => (negAndOrToPForm φ).neg
  | .and φ ψ => (negAndOrToPForm φ).and (negAndOrToPForm ψ)
  | .or φ ψ => (negAndOrToPForm φ).or (negAndOrToPForm ψ)

/-- `negAndOrToPForm` preserves Boolean truth values identically. -/
theorem negAndOrToPForm_eval (ρ : Nat → Bool) (φ : NegAndOrForm) :
    (negAndOrToPForm φ).eval ρ = φ.eval ρ := by
  induction φ with
  | var _ => rfl
  | neg _ ih => simp [negAndOrToPForm, PForm.eval_neg, NegAndOrForm.eval, ih]
  | and _ _ ih₁ ih₂ => simp [negAndOrToPForm, PForm.eval_and, NegAndOrForm.eval, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [negAndOrToPForm, PForm.eval_or, NegAndOrForm.eval, ih₁, ih₂]

/-- Linear size bound for `negAndOrToPForm`: `≤ 5 * φ.formSize`. -/
theorem negAndOrToPForm_formSize_le (φ : NegAndOrForm) :
    (negAndOrToPForm φ).formSize ≤ 5 * φ.formSize := by
  induction φ with
  | var _ => simp only [negAndOrToPForm, PForm.formSize, NegAndOrForm.formSize]; omega
  | neg φ ih =>
      simp only [negAndOrToPForm, PForm.neg, PForm.formSize, NegAndOrForm.formSize]; omega
  | and φ ψ ih₁ ih₂ =>
      simp only [negAndOrToPForm, PForm.and, PForm.neg, PForm.formSize, NegAndOrForm.formSize]
      omega
  | or φ ψ ih₁ ih₂ =>
      simp only [negAndOrToPForm, PForm.or, PForm.neg, PForm.formSize, NegAndOrForm.formSize]
      omega

/-- `negAndOrToPForm` commutes with simultaneous substitutions. -/
theorem negAndOrToPForm_subst (σ : Nat → NegAndOrForm) (φ : NegAndOrForm) :
    negAndOrToPForm (φ.subst σ) = (negAndOrToPForm φ).subst (fun v => negAndOrToPForm (σ v)) := by
  induction φ with
  | var _ => rfl
  | neg _ ih => simp [NegAndOrForm.subst, negAndOrToPForm, PForm.neg, PForm.subst, ih]
  | and _ _ ih₁ ih₂ =>
      simp [NegAndOrForm.subst, negAndOrToPForm, PForm.and, PForm.neg, PForm.subst, ih₁, ih₂]
  | or _ _ ih₁ ih₂ =>
      simp [NegAndOrForm.subst, negAndOrToPForm, PForm.or, PForm.neg, PForm.subst, ih₁, ih₂]

/-- Linear-size translation from `{var, bot, imp}` into `{¬, ∧, ∨}` parameterized by a false witness `W`. -/
def pFormToNegAndOrAt (W : NegAndOrForm) : PForm → NegAndOrForm
  | .var v => .var v
  | .bot => W
  | .imp φ ψ => NegAndOrForm.imp (pFormToNegAndOrAt W φ) (pFormToNegAndOrAt W ψ)

/-- Canonical linear-size translation from `{var, bot, imp}` to `{¬, ∧, ∨}`. -/
def pFormToNegAndOr : PForm → NegAndOrForm :=
  pFormToNegAndOrAt (.and (.var 0) (.neg (.var 0)))

/-- `pFormToNegAndOrAt W` preserves Boolean truth values whenever `W` evaluates to `false`. -/
theorem pFormToNegAndOrAt_eval (W : NegAndOrForm) (ρ : Nat → Bool) (hW : W.eval ρ = false)
    (φ : PForm) : (pFormToNegAndOrAt W φ).eval ρ = φ.eval ρ := by
  induction φ with
  | var _ => rfl
  | bot => exact hW
  | imp _ _ ih₁ ih₂ =>
      simp [pFormToNegAndOrAt, NegAndOrForm.imp, NegAndOrForm.eval, PForm.eval, ih₁, ih₂]

/-- `pFormToNegAndOr` preserves Boolean truth values identically. -/
theorem pFormToNegAndOr_eval (ρ : Nat → Bool) (φ : PForm) :
    (pFormToNegAndOr φ).eval ρ = φ.eval ρ :=
  pFormToNegAndOrAt_eval _ ρ (by simp only [NegAndOrForm.eval]; cases ρ 0 <;> rfl) φ

/-- Linear size bound for `pFormToNegAndOr`: `≤ 4 * φ.formSize`. -/
theorem pFormToNegAndOr_formSize_le (φ : PForm) :
    (pFormToNegAndOr φ).formSize ≤ 4 * φ.formSize := by
  induction φ with
  | var _ => simp only [pFormToNegAndOr, pFormToNegAndOrAt, NegAndOrForm.formSize, PForm.formSize]; omega
  | bot => simp only [pFormToNegAndOr, pFormToNegAndOrAt, NegAndOrForm.formSize, PForm.formSize]; omega
  | imp _ _ ih₁ ih₂ =>
      simp only [pFormToNegAndOr, pFormToNegAndOrAt, NegAndOrForm.imp, NegAndOrForm.formSize,
        PForm.formSize] at ih₁ ih₂ ⊢; omega

private theorem pFormToNegAndOrAt_subst (W : NegAndOrForm) (σ : Nat → PForm)
    (τ : Nat → NegAndOrForm) (hW : W.subst τ = .and (.var 0) (.neg (.var 0)))
    (hvar : ∀ v, τ v = pFormToNegAndOr (σ v)) (φ : PForm) :
    (pFormToNegAndOrAt W φ).subst τ = pFormToNegAndOr (φ.subst σ) := by
  induction φ with
  | var v => exact hvar v
  | bot => exact hW
  | imp _ _ ih₁ ih₂ =>
      simp only [pFormToNegAndOrAt, NegAndOrForm.imp, NegAndOrForm.subst, PForm.subst,
        pFormToNegAndOr] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]

/-- Canonical sound, implicationally complete `{¬, ∧, ∨}` Frege rule set (`13` rules). -/
def stdNegAndOrRules : List (GenFregeRule negAndOrLang) :=
  [ { premises := [],
      concl := NegAndOrForm.imp (NegAndOrForm.var 0)
        (NegAndOrForm.imp (NegAndOrForm.var 1) (NegAndOrForm.var 0)) }
  , { premises := [],
      concl := NegAndOrForm.imp
        (NegAndOrForm.imp (NegAndOrForm.var 0)
          (NegAndOrForm.imp (NegAndOrForm.var 1) (NegAndOrForm.var 2)))
        (NegAndOrForm.imp (NegAndOrForm.imp (NegAndOrForm.var 0) (NegAndOrForm.var 1))
          (NegAndOrForm.imp (NegAndOrForm.var 0) (NegAndOrForm.var 2))) }
  , { premises := [],
      concl := NegAndOrForm.imp
        (NegAndOrForm.imp
          (NegAndOrForm.imp (NegAndOrForm.var 0) (.and (NegAndOrForm.var 1) (.neg (NegAndOrForm.var 1))))
          (.and (NegAndOrForm.var 1) (.neg (NegAndOrForm.var 1))))
        (NegAndOrForm.var 0) }
  , { premises := [NegAndOrForm.imp (NegAndOrForm.var 0) (NegAndOrForm.var 1), NegAndOrForm.var 0],
      concl := NegAndOrForm.var 1 }
  , { premises := [],
      concl := NegAndOrForm.iff
        (pFormToNegAndOrAt (.and (NegAndOrForm.var 1) (.neg (NegAndOrForm.var 1)))
          (PForm.neg (PForm.var 0)))
        (.neg (NegAndOrForm.var 0)) }
  , { premises := [],
      concl := NegAndOrForm.iff
        (pFormToNegAndOrAt (.and (NegAndOrForm.var 2) (.neg (NegAndOrForm.var 2)))
          (PForm.and (PForm.var 0) (PForm.var 1)))
        (.and (NegAndOrForm.var 0) (NegAndOrForm.var 1)) }
  , { premises := [],
      concl := NegAndOrForm.iff
        (pFormToNegAndOrAt (.and (NegAndOrForm.var 2) (.neg (NegAndOrForm.var 2)))
          (PForm.or (PForm.var 0) (PForm.var 1)))
        (.or (NegAndOrForm.var 0) (NegAndOrForm.var 1)) }
  , { premises := [NegAndOrForm.iff (NegAndOrForm.var 0) (NegAndOrForm.var 1)],
      concl := NegAndOrForm.iff (.neg (NegAndOrForm.var 0)) (.neg (NegAndOrForm.var 1)) }
  , { premises := [NegAndOrForm.iff (NegAndOrForm.var 0) (NegAndOrForm.var 2),
                   NegAndOrForm.iff (NegAndOrForm.var 1) (NegAndOrForm.var 3)],
      concl := NegAndOrForm.iff (.and (NegAndOrForm.var 0) (NegAndOrForm.var 1))
        (.and (NegAndOrForm.var 2) (NegAndOrForm.var 3)) }
  , { premises := [NegAndOrForm.iff (NegAndOrForm.var 0) (NegAndOrForm.var 2),
                   NegAndOrForm.iff (NegAndOrForm.var 1) (NegAndOrForm.var 3)],
      concl := NegAndOrForm.iff (.or (NegAndOrForm.var 0) (NegAndOrForm.var 1))
        (.or (NegAndOrForm.var 2) (NegAndOrForm.var 3)) }
  , { premises := [NegAndOrForm.iff (NegAndOrForm.var 0) (NegAndOrForm.var 1),
                   NegAndOrForm.iff (NegAndOrForm.var 1) (NegAndOrForm.var 2)],
      concl := NegAndOrForm.iff (NegAndOrForm.var 0) (NegAndOrForm.var 2) }
  , { premises := [], concl := NegAndOrForm.iff (NegAndOrForm.var 0) (NegAndOrForm.var 0) }
  , { premises := [NegAndOrForm.iff (NegAndOrForm.var 0) (NegAndOrForm.var 1), NegAndOrForm.var 0],
      concl := NegAndOrForm.var 1 }
  ]

/-- Soundness of every rule in `stdNegAndOrRules`. -/
theorem stdNegAndOrRules_sound : ∀ r ∈ stdNegAndOrRules, r.IsSound := by
  intro r hr ρ σ hprems
  simp only [stdNegAndOrRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [negAndOrLang, NegAndOrForm.imp, NegAndOrForm.eval, NegAndOrForm.subst]
    cases (σ 0).eval ρ <;> cases (σ 1).eval ρ <;> rfl
  · simp only [negAndOrLang, NegAndOrForm.imp, NegAndOrForm.eval, NegAndOrForm.subst]
    cases (σ 0).eval ρ <;> cases (σ 1).eval ρ <;> cases (σ 2).eval ρ <;> rfl
  · simp only [negAndOrLang, NegAndOrForm.imp, NegAndOrForm.eval, NegAndOrForm.subst]
    cases (σ 0).eval ρ <;> cases (σ 1).eval ρ <;> rfl
  · have h1 := hprems (NegAndOrForm.imp (.var 0) (.var 1)) List.mem_cons_self
    have h2 := hprems (.var 0) (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [negAndOrLang, NegAndOrForm.imp, NegAndOrForm.eval, NegAndOrForm.subst] at h1 h2 ⊢
    rw [h2] at h1; simpa using h1
  · rw [negAndOrLang.eval_subst]
    have hrt := pFormToNegAndOrAt_eval (.and (.var 1) (.neg (.var 1))) (fun v => (σ v).eval ρ)
      (by simp only [NegAndOrForm.eval]; cases (σ 1).eval ρ <;> rfl) (PForm.neg (PForm.var 0))
    simp only [PForm.eval_neg, PForm.eval] at hrt
    simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.eval, hrt]
    cases (σ 0).eval ρ <;> rfl
  · rw [negAndOrLang.eval_subst]
    have hrt := pFormToNegAndOrAt_eval (.and (.var 2) (.neg (.var 2))) (fun v => (σ v).eval ρ)
      (by simp only [NegAndOrForm.eval]; cases (σ 2).eval ρ <;> rfl)
      (PForm.and (PForm.var 0) (PForm.var 1))
    simp only [PForm.eval_and, PForm.eval] at hrt
    simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.eval, hrt]
    cases (σ 0).eval ρ <;> cases (σ 1).eval ρ <;> rfl
  · rw [negAndOrLang.eval_subst]
    have hrt := pFormToNegAndOrAt_eval (.and (.var 2) (.neg (.var 2))) (fun v => (σ v).eval ρ)
      (by simp only [NegAndOrForm.eval]; cases (σ 2).eval ρ <;> rfl)
      (PForm.or (PForm.var 0) (PForm.var 1))
    simp only [PForm.eval_or, PForm.eval] at hrt
    simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.eval, hrt]
    cases (σ 0).eval ρ <;> cases (σ 1).eval ρ <;> rfl
  · have h1 := hprems (NegAndOrForm.iff (.var 0) (.var 1)) List.mem_cons_self
    simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.eval,
      NegAndOrForm.subst] at h1 ⊢
    cases h0 : (σ 0).eval ρ <;> cases h1' : (σ 1).eval ρ <;>
      simp only [h0, h1', Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or,
        Bool.true_and, Bool.false_and] at h1 ⊢ <;>
      first | rfl | exact absurd h1 Bool.false_ne_true
  · have h1 := hprems (NegAndOrForm.iff (.var 0) (.var 2)) List.mem_cons_self
    have h2 := hprems (NegAndOrForm.iff (.var 1) (.var 3))
      (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.eval,
      NegAndOrForm.subst] at h1 h2 ⊢
    cases h0 : (σ 0).eval ρ <;> cases h1' : (σ 1).eval ρ <;> cases h2' : (σ 2).eval ρ <;>
      cases h3 : (σ 3).eval ρ <;>
      simp only [h0, h1', h2', h3, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or,
        Bool.true_and, Bool.false_and] at h1 h2 ⊢ <;>
      first | rfl | exact absurd h1 Bool.false_ne_true | exact absurd h2 Bool.false_ne_true
  · have h1 := hprems (NegAndOrForm.iff (.var 0) (.var 2)) List.mem_cons_self
    have h2 := hprems (NegAndOrForm.iff (.var 1) (.var 3))
      (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.eval,
      NegAndOrForm.subst] at h1 h2 ⊢
    cases h0 : (σ 0).eval ρ <;> cases h1' : (σ 1).eval ρ <;> cases h2' : (σ 2).eval ρ <;>
      cases h3 : (σ 3).eval ρ <;>
      simp only [h0, h1', h2', h3, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or,
        Bool.true_and, Bool.false_and] at h1 h2 ⊢ <;>
      first | rfl | exact absurd h1 Bool.false_ne_true | exact absurd h2 Bool.false_ne_true
  · have h1 := hprems (NegAndOrForm.iff (.var 0) (.var 1)) List.mem_cons_self
    have h2 := hprems (NegAndOrForm.iff (.var 1) (.var 2))
      (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.eval,
      NegAndOrForm.subst] at h1 h2 ⊢
    cases h0 : (σ 0).eval ρ <;> cases h1' : (σ 1).eval ρ <;> cases h2' : (σ 2).eval ρ <;>
      simp only [h0, h1', h2', Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or,
        Bool.true_and, Bool.false_and] at h1 h2 ⊢ <;>
      first | rfl | exact absurd h1 Bool.false_ne_true | exact absurd h2 Bool.false_ne_true
  · simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.eval,
      NegAndOrForm.subst]
    cases (σ 0).eval ρ <;> rfl
  · have h1 := hprems (NegAndOrForm.iff (.var 0) (.var 1)) List.mem_cons_self
    have h2 := hprems (.var 0) (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.eval,
      NegAndOrForm.subst] at h1 h2 ⊢
    cases h0 : (σ 0).eval ρ <;> cases h1' : (σ 1).eval ρ <;>
      simp only [h0, h1', Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or,
        Bool.true_and, Bool.false_and] at h1 h2 ⊢ <;>
      first | rfl | exact absurd h1 Bool.false_ne_true | exact absurd h2 Bool.false_ne_true

private def pFormToNAOForm : pformLang.Form → negAndOrLang.Form := pFormToNegAndOr

private def mapStepStdPFormToNAO : GenFregeStep pformLang → GenFregeStep negAndOrLang
  | .hyp φ => .hyp (pFormToNAOForm φ)
  | .rule 0 _ σ => .rule 0 [] (fun v => pFormToNAOForm (σ v))
  | .rule 1 _ σ => .rule 1 [] (fun v => pFormToNAOForm (σ v))
  | .rule 2 _ σ => .rule 2 [] (fun v => if v = 0 then pFormToNAOForm (σ 0) else NegAndOrForm.var 0)
  | .rule 3 premIdxs σ => .rule 3 premIdxs (fun v => pFormToNAOForm (σ v))
  | .rule _ _ _ => .rule 11 [] (fun _ => NegAndOrForm.var 0)

private theorem mapStepsStdPFormToNAO_spec (hyps : List pformLang.Form) :
    ∀ (steps : List (GenFregeStep pformLang)) (prev : List pformLang.Form),
      genFregeStepsValid hyps stdPFormRules prev steps = true →
      genFregeStepsValid (hyps.map pFormToNAOForm) stdNegAndOrRules
        (prev.map pFormToNAOForm) (steps.map mapStepStdPFormToNAO) = true ∧
      genFregeRun stdNegAndOrRules (prev.map pFormToNAOForm)
        (steps.map mapStepStdPFormToNAO) =
        (genFregeRun stdPFormRules prev steps).map pFormToNAOForm
  | [], prev, _ => ⟨rfl, rfl⟩
  | s :: ss, prev, hv => by
      simp only [genFregeStepsValid, Bool.and_eq_true] at hv
      have hsVal : (mapStepStdPFormToNAO s).isValid (hyps.map pFormToNAOForm)
          stdNegAndOrRules (prev.map pFormToNAOForm) = true := by
        cases s with
        | hyp φ =>
            exact decide_eq_true (List.mem_map_of_mem (of_decide_eq_true hv.1))
        | rule idx premIdxs σ =>
            have h0 := hv.1
            dsimp only [GenFregeStep.isValid] at h0
            rcases idx with _ | _ | _ | _ | idx
            · rfl
            · rfl
            · rfl
            · have hr3 : stdPFormRules[3]'(by decide) =
                  { premises := [(PForm.var 0).imp (PForm.var 1), PForm.var 0],
                    concl := PForm.var 1 } := rfl
              simp only [show (3 : Nat) < stdPFormRules.length by decide, ↓reduceDIte, hr3,
                Bool.and_eq_true, decide_eq_true_eq] at h0
              rcases h0 with ⟨hlen, hall⟩
              rcases premIdxs with _ | ⟨i0, _ | ⟨i1, rest⟩⟩
              · cases hlen
              · cases hlen
              · rcases rest with _ | _
                · simp only [List.zip, List.zipWith, List.all_cons, List.all_nil, Bool.and_true,
                    Bool.and_eq_true, decide_eq_true_eq, pformLang, PForm.subst] at hall
                  have hr3n : stdNegAndOrRules[3]'(by decide) =
                      { premises := [NegAndOrForm.imp (.var 0) (.var 1), .var 0],
                        concl := .var 1 } := rfl
                  simp only [mapStepStdPFormToNAO, GenFregeStep.isValid,
                    show (3 : Nat) < stdNegAndOrRules.length by decide, ↓reduceDIte, hr3n,
                    List.length_cons, List.length_nil, List.zip, List.zipWith, List.all_cons,
                    List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
                  have hi0p : i0 < prev.length := of_decide_eq_true hall.1.1
                  have hi1p : i1 < prev.length := of_decide_eq_true hall.2.1
                  have hi0 : i0 < (prev.map pFormToNAOForm).length := by
                    rw [List.length_map]; exact hi0p
                  have hi1 : i1 < (prev.map pFormToNAOForm).length := by
                    rw [List.length_map]; exact hi1p
                  refine ⟨rfl, ⟨hi0, ?_⟩, ⟨hi1, ?_⟩⟩
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                      List.getElem?_eq_getElem hi0p, Option.map_some, Option.getD_some]
                    have hg0 : prev[i0]'hi0p = (σ 0).imp (σ 1) := by
                      have h2' := @of_decide_eq_true _ _ hall.1.2
                      have h2 : prev.getD i0 pformLang.botForm = (σ 0).imp (σ 1) := h2'
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0p,
                        Option.getD_some] at h2
                      exact h2
                    rw [hg0]; rfl
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                      List.getElem?_eq_getElem hi1p, Option.map_some, Option.getD_some]
                    have hg1 : prev[i1]'hi1p = σ 0 := by
                      have h2' : decide (prev.getD i1 PForm.bot = (σ 0 : PForm)) = true := hall.2.2
                      have h2 : prev.getD i1 pformLang.botForm = σ 0 := of_decide_eq_true h2'
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1p,
                        Option.getD_some] at h2
                      exact h2
                    rw [hg1]; rfl
                · cases hlen
            · have hge : ¬ (idx + 4 < stdPFormRules.length) := by
                simp only [stdPFormRules, List.length_cons, List.length_nil]; omega
              simp only [hge, ↓reduceDIte] at h0; cases h0
      have hsForm : (mapStepStdPFormToNAO s).formula stdNegAndOrRules =
          pFormToNAOForm (s.formula stdPFormRules) := by
        cases s with
        | hyp _ => rfl
        | rule idx _ σ =>
            have h0 := hv.1
            dsimp only [GenFregeStep.isValid] at h0
            rcases idx with _ | _ | _ | _ | idx
            · rfl
            · rfl
            · rfl
            · rfl
            · have hge : ¬ (idx + 4 < stdPFormRules.length) := by
                simp only [stdPFormRules, List.length_cons, List.length_nil]; omega
              simp only [hge, ↓reduceDIte] at h0; cases h0
      have ih := mapStepsStdPFormToNAO_spec hyps ss (prev ++ [s.formula stdPFormRules]) hv.2
      simp only [List.map_cons, List.map_append] at ih ⊢
      refine ⟨?_, ?_⟩
      · simp only [genFregeStepsValid, Bool.and_eq_true]
        exact ⟨hsVal, by rw [hsForm]; exact ih.1⟩
      · simp only [genFregeRun, hsForm]
        exact ih.2

/-- Direct 1-to-1 linear translation of `stdPFormFrege` derivations into `stdNegAndOrRules`. -/
def translateStdPFormToNAO {hyps : List PForm} {goal : PForm}
    (π : GenFregeDeriv stdPFormRules hyps goal) :
    GenFregeDeriv stdNegAndOrRules (hyps.map pFormToNegAndOr) (pFormToNegAndOr goal) :=
  have hs := mapStepsStdPFormToNAO_spec hyps π.steps [] π.valid
  { steps := π.steps.map mapStepStdPFormToNAO
    valid := hs.1
    nonempty := by
      intro h; exact π.nonempty (List.map_eq_nil_iff.mp h)
    last_eq := by
      let run := genFregeRun stdPFormRules [] π.steps
      have hpos : π.steps.length - 1 < run.length := by
        have h1 := List.length_pos_of_ne_nil π.nonempty
        dsimp only [run]; rw [genFregeRun_length, List.length_nil, Nat.zero_add]; omega
      change (genFregeRun stdNegAndOrRules ([] : List negAndOrLang.Form)
          (π.steps.map mapStepStdPFormToNAO)).getD
          ((π.steps.map mapStepStdPFormToNAO).length - 1) negAndOrLang.botForm =
        pFormToNAOForm goal
      rw [List.length_map,
        show ([] : List negAndOrLang.Form) = ([] : List pformLang.Form).map pFormToNAOForm from rfl,
        hs.2]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hpos, Option.map_some, Option.getD_some]
      have hlast : run[π.steps.length - 1]'hpos = goal := by
        simpa [run, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos] using π.last_eq
      exact congrArg pFormToNAOForm hlast }

private abbrev NAORes (hyps : List negAndOrLang.Form) (b : GFBuilder negAndOrLang stdNegAndOrRules hyps)
    (target : negAndOrLang.Form) :=
  { b' : GFBuilder negAndOrLang stdNegAndOrRules hyps //
    b.steps.length < b'.steps.length ∧
    (∀ k < b.steps.length, b'.lines.getD k negAndOrLang.botForm = b.lines.getD k negAndOrLang.botForm) ∧
    b'.lines.getD (b'.steps.length - 1) negAndOrLang.botForm = target }

private def naoForm (φ : NegAndOrForm) : negAndOrLang.Form := φ

private theorem stdNAO_r3_p : (stdNegAndOrRules[3]'(by decide)).premises =
    [naoForm (NegAndOrForm.imp (.var 0) (.var 1)), naoForm (.var 0)] := rfl
private theorem stdNAO_r3_c : (stdNegAndOrRules[3]'(by decide)).concl = .var 1 := rfl
private theorem stdNAO_r4_p : (stdNegAndOrRules[4]'(by decide)).premises = [] := rfl
private theorem stdNAO_r4_c : (stdNegAndOrRules[4]'(by decide)).concl =
    NegAndOrForm.iff (pFormToNegAndOrAt (.and (.var 1) (.neg (.var 1))) (PForm.neg (PForm.var 0)))
      (.neg (.var 0)) := rfl
private theorem stdNAO_r5_p : (stdNegAndOrRules[5]'(by decide)).premises = [] := rfl
private theorem stdNAO_r5_c : (stdNegAndOrRules[5]'(by decide)).concl =
    NegAndOrForm.iff (pFormToNegAndOrAt (.and (.var 2) (.neg (.var 2)))
      (PForm.and (PForm.var 0) (PForm.var 1))) (.and (.var 0) (.var 1)) := rfl
private theorem stdNAO_r6_p : (stdNegAndOrRules[6]'(by decide)).premises = [] := rfl
private theorem stdNAO_r6_c : (stdNegAndOrRules[6]'(by decide)).concl =
    NegAndOrForm.iff (pFormToNegAndOrAt (.and (.var 2) (.neg (.var 2)))
      (PForm.or (PForm.var 0) (PForm.var 1))) (.or (.var 0) (.var 1)) := rfl
private theorem stdNAO_r7_p : (stdNegAndOrRules[7]'(by decide)).premises =
    [naoForm (NegAndOrForm.iff (.var 0) (.var 1))] := rfl
private theorem stdNAO_r7_c : (stdNegAndOrRules[7]'(by decide)).concl =
    NegAndOrForm.iff (.neg (.var 0)) (.neg (.var 1)) := rfl
private theorem stdNAO_r8_p : (stdNegAndOrRules[8]'(by decide)).premises =
    [naoForm (NegAndOrForm.iff (.var 0) (.var 2)),
     naoForm (NegAndOrForm.iff (.var 1) (.var 3))] := rfl
private theorem stdNAO_r8_c : (stdNegAndOrRules[8]'(by decide)).concl =
    NegAndOrForm.iff (.and (.var 0) (.var 1)) (.and (.var 2) (.var 3)) := rfl
private theorem stdNAO_r9_p : (stdNegAndOrRules[9]'(by decide)).premises =
    [naoForm (NegAndOrForm.iff (.var 0) (.var 2)),
     naoForm (NegAndOrForm.iff (.var 1) (.var 3))] := rfl
private theorem stdNAO_r9_c : (stdNegAndOrRules[9]'(by decide)).concl =
    NegAndOrForm.iff (.or (.var 0) (.var 1)) (.or (.var 2) (.var 3)) := rfl
private theorem stdNAO_r10_p : (stdNegAndOrRules[10]'(by decide)).premises =
    [naoForm (NegAndOrForm.iff (.var 0) (.var 1)),
     naoForm (NegAndOrForm.iff (.var 1) (.var 2))] := rfl
private theorem stdNAO_r10_c : (stdNegAndOrRules[10]'(by decide)).concl =
    NegAndOrForm.iff (.var 0) (.var 2) := rfl
private theorem stdNAO_r11_p : (stdNegAndOrRules[11]'(by decide)).premises = [] := rfl
private theorem stdNAO_r11_c : (stdNegAndOrRules[11]'(by decide)).concl =
    NegAndOrForm.iff (.var 0) (.var 0) := rfl
private theorem stdNAO_r12_p : (stdNegAndOrRules[12]'(by decide)).premises =
    [naoForm (NegAndOrForm.iff (.var 0) (.var 1)), naoForm (.var 0)] := rfl
private theorem stdNAO_r12_c : (stdNegAndOrRules[12]'(by decide)).concl = .var 1 := rfl

private def naoPushBinRT (hyps : List negAndOrLang.Form)
    (op : NegAndOrForm → NegAndOrForm → NegAndOrForm) (pOp : PForm → PForm → PForm)
    (rCongr rRt : Nat) (hltC : rCongr < stdNegAndOrRules.length) (hltR : rRt < stdNegAndOrRules.length)
    (hPremC : (stdNegAndOrRules[rCongr]'hltC).premises =
      [naoForm (NegAndOrForm.iff (.var 0) (.var 2)),
       naoForm (NegAndOrForm.iff (.var 1) (.var 3))])
    (hConclC : (stdNegAndOrRules[rCongr]'hltC).concl =
      NegAndOrForm.iff (op (.var 0) (.var 1)) (op (.var 2) (.var 3)))
    (hPremR : (stdNegAndOrRules[rRt]'hltR).premises = [])
    (hConclR : (stdNegAndOrRules[rRt]'hltR).concl =
      NegAndOrForm.iff
        (pFormToNegAndOrAt (.and (.var 2) (.neg (.var 2))) (pOp (PForm.var 0) (PForm.var 1)))
        (op (.var 0) (.var 1)))
    (hsubOp : ∀ X Y : NegAndOrForm,
      (pOp (PForm.var 0) (PForm.var 1)).subst
        (fun v => if v = 0 then negAndOrToPForm X else if v = 1 then negAndOrToPForm Y else PForm.var 0) =
        negAndOrToPForm (op X Y))
    (hsubstOp : ∀ (σ : Nat → negAndOrLang.Form) (X Y : NegAndOrForm),
      (op X Y).subst σ = op (X.subst σ) (Y.subst σ))
    (φ ψ : NegAndOrForm) (b : GFBuilder negAndOrLang stdNegAndOrRules hyps)
    (res₁ : NAORes hyps b (NegAndOrForm.iff (pFormToNegAndOr (negAndOrToPForm φ)) φ))
    (res₂ : NAORes hyps res₁.1 (NegAndOrForm.iff (pFormToNegAndOr (negAndOrToPForm ψ)) ψ)) :
    NAORes hyps b (NegAndOrForm.iff (pFormToNegAndOr (negAndOrToPForm (op φ ψ))) (op φ ψ)) :=
  let b1 := res₁.1
  let b2 := res₂.1
  let A := pFormToNegAndOr (negAndOrToPForm φ)
  let B := pFormToNegAndOr (negAndOrToPForm ψ)
  let i1 := b1.steps.length - 1
  let i2 := b2.steps.length - 1
  have hi1_b1 : i1 < b1.steps.length := by have := res₁.2.1; dsimp only [i1, b1]; omega
  have hi1_b2 : i1 < b2.steps.length := Nat.lt_trans hi1_b1 res₂.2.1
  have hi2_b2 : i2 < b2.steps.length := by
    have := res₁.2.1; have := res₂.2.1; dsimp only [i2, b2, b1]; omega
  have hg1 : b2.lines.getD i1 negAndOrLang.botForm = NegAndOrForm.iff A φ := by
    rw [res₂.2.2.1 i1 hi1_b1]; exact res₁.2.2.2
  let σC : Nat → negAndOrLang.Form := fun v =>
    if v = 0 then A else if v = 1 then B else if v = 2 then φ else ψ
  have hσC0 : negAndOrLang.subst σC (NegAndOrForm.iff (.var 0) (.var 2)) = NegAndOrForm.iff A φ := by
    simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.subst, σC,
      ↓reduceIte, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]
  have hσC1 : negAndOrLang.subst σC (NegAndOrForm.iff (.var 1) (.var 3)) = NegAndOrForm.iff B ψ := by
    simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.subst, σC,
      ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 0 by decide,
      show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide]
  let b3 := b2.pushRule2 rCongr i1 i2 σC hltC hPremC hi1_b2 hi2_b2
    (hg1.trans hσC0.symm) (res₂.2.2.2.trans hσC1.symm)
  have hfC : b3.lines.getD b2.steps.length negAndOrLang.botForm = NegAndOrForm.iff (op A B) (op φ ψ) := by
    dsimp only [b3]; rw [gfPushRule2_new, hConclC]
    change (NegAndOrForm.iff (op (.var 0) (.var 1)) (op (.var 2) (.var 3))).subst σC = _
    simp only [NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.subst, hsubstOp, σC,
      ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 0 by decide,
      show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide]
  let σR : Nat → negAndOrLang.Form := fun v => if v = 0 then A else if v = 1 then B else NegAndOrForm.var 0
  let b4 := b3.pushRule0 rRt σR hltR hPremR
  have hfR : b4.lines.getD b3.steps.length negAndOrLang.botForm =
      NegAndOrForm.iff (pFormToNegAndOr (negAndOrToPForm (op φ ψ))) (op A B) := by
    dsimp only [b4]; rw [gfPushRule0_new, hConclR]
    change NegAndOrForm.iff ((pFormToNegAndOrAt (.and (.var 2) (.neg (.var 2)))
      (pOp (PForm.var 0) (PForm.var 1))).subst σR) ((op (.var 0) (.var 1)).subst σR) = _
    have hsub := pFormToNegAndOrAt_subst (.and (.var 2) (.neg (.var 2)))
      (fun v => if v = 0 then negAndOrToPForm φ else if v = 1 then negAndOrToPForm ψ else PForm.var 0)
      σR rfl
      (fun v => by
        rcases Decidable.em (v = 0) with h0 | h0
        · subst h0; rfl
        · rcases Decidable.em (v = 1) with h1 | h1
          · subst h1; rfl
          · simp only [σR, h0, h1, ↓reduceIte, pFormToNegAndOr, pFormToNegAndOrAt])
      (pOp (PForm.var 0) (PForm.var 1))
    rw [hsub, hsubOp φ ψ, hsubstOp]
    simp only [NegAndOrForm.subst, σR, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
  have hb3len : b3.steps.length = b2.steps.length + 1 := gfPushRule2_len
  have hb4len : b4.steps.length = b2.steps.length + 2 := by
    dsimp only [b4]; rw [gfPushRule0_len, hb3len]
  let σT : Nat → negAndOrLang.Form := fun v =>
    if v = 0 then pFormToNegAndOr (negAndOrToPForm (op φ ψ))
    else if v = 1 then op A B else op φ ψ
  have hσT0 : negAndOrLang.subst σT (NegAndOrForm.iff (.var 0) (.var 1)) =
      NegAndOrForm.iff (pFormToNegAndOr (negAndOrToPForm (op φ ψ))) (op A B) := by
    simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.subst, σT,
      ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
  have hσT1 : negAndOrLang.subst σT (NegAndOrForm.iff (.var 1) (.var 2)) =
      NegAndOrForm.iff (op A B) (op φ ψ) := by
    simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.subst, σT,
      ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 1 by decide]
  let b5 := b4.pushRule2 10 b3.steps.length b2.steps.length σT (by decide) stdNAO_r10_p
    (by omega) (by omega) (hfR.trans hσT0.symm)
    (by dsimp only [b4]; rw [gfPushRule0_old (by omega), hfC]; exact hσT1.symm)
  have hb5len : b5.steps.length = b2.steps.length + 3 := by
    dsimp only [b5]; rw [gfPushRule2_len, hb4len]
  have hpref : ∀ k < b.steps.length, b5.lines.getD k negAndOrLang.botForm =
      b.lines.getD k negAndOrLang.botForm := fun k hk => by
    have hk1 := Nat.lt_trans hk res₁.2.1
    have hk2 := Nat.lt_trans hk1 res₂.2.1
    dsimp only [b2] at hb3len hb4len hb5len
    dsimp only [b5]; rw [gfPushRule2_old (by omega)]
    dsimp only [b4]; rw [gfPushRule0_old (by omega)]
    dsimp only [b3]; rw [gfPushRule2_old hk2, res₂.2.2.1 k hk1, res₁.2.2.1 k hk]
  ⟨b5, by have := res₁.2.1; have := res₂.2.1; dsimp only [b2] at hb5len; omega, hpref, by
    rw [show b5.steps.length - 1 = b4.steps.length by omega]
    dsimp only [b5]; rw [gfPushRule2_new, stdNAO_r10_c]
    simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.subst, σT,
      ↓reduceIte, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]⟩

private def naoPushNegRT (hyps : List negAndOrLang.Form) (φ : NegAndOrForm)
    (b : GFBuilder negAndOrLang stdNegAndOrRules hyps)
    (r1 : NAORes hyps b (NegAndOrForm.iff (pFormToNegAndOr (negAndOrToPForm φ)) φ)) :
    NAORes hyps b (NegAndOrForm.iff (pFormToNegAndOr (negAndOrToPForm (.neg φ))) (.neg φ)) :=
  let b1 := r1.1
  let A := pFormToNegAndOr (negAndOrToPForm φ)
  have hpos1 : 0 < b1.steps.length := by have := r1.2.1; dsimp only [b1]; omega
  let σC : Nat → negAndOrLang.Form := fun v => if v = 0 then A else φ
  have hσC : negAndOrLang.subst σC (naoForm (NegAndOrForm.iff (.var 0) (.var 1))) =
      NegAndOrForm.iff A φ := by
    simp only [naoForm, negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.subst, σC,
      ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
  let b2 := b1.pushRule1 7 (b1.steps.length - 1) σC (by decide) stdNAO_r7_p (by omega)
    (r1.2.2.2.trans hσC.symm)
  have hfC : b2.lines.getD b1.steps.length negAndOrLang.botForm = NegAndOrForm.iff (.neg A) (.neg φ) := by
    dsimp only [b2]; rw [gfPushRule1_new, stdNAO_r7_c]
    simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.subst, σC,
      ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
  let σR : Nat → negAndOrLang.Form := fun v => if v = 0 then A else NegAndOrForm.var 0
  let b3 := b2.pushRule0 4 σR (by decide) stdNAO_r4_p
  have hfR : b3.lines.getD b2.steps.length negAndOrLang.botForm =
      NegAndOrForm.iff (pFormToNegAndOr (negAndOrToPForm (.neg φ))) (.neg A) := by
    dsimp only [b3]; rw [gfPushRule0_new, stdNAO_r4_c]
    change NegAndOrForm.iff ((pFormToNegAndOrAt (.and (.var 1) (.neg (.var 1)))
      (PForm.neg (PForm.var 0))).subst σR) ((NegAndOrForm.neg (.var 0)).subst σR) = _
    have hsub := pFormToNegAndOrAt_subst (.and (.var 1) (.neg (.var 1)))
      (fun v => if v = 0 then negAndOrToPForm φ else PForm.var 0) σR rfl
      (fun v => by
        rcases Decidable.em (v = 0) with h0 | h0
        · subst h0; rfl
        · simp only [σR, h0, ↓reduceIte, pFormToNegAndOr, pFormToNegAndOrAt])
      (PForm.neg (PForm.var 0))
    rw [hsub]
    have hPF : (PForm.neg (PForm.var 0)).subst
        (fun v => if v = 0 then negAndOrToPForm φ else PForm.var 0) =
        negAndOrToPForm (.neg φ) := by
      simp only [PForm.neg, PForm.subst, ↓reduceIte, negAndOrToPForm]
    rw [hPF]
    simp only [NegAndOrForm.subst, σR, ↓reduceIte]
  have hb2len : b2.steps.length = b1.steps.length + 1 := gfPushRule1_len
  have hb3len : b3.steps.length = b1.steps.length + 2 := by
    dsimp only [b3]; rw [gfPushRule0_len, hb2len]
  let σT : Nat → negAndOrLang.Form := fun v =>
    if v = 0 then pFormToNegAndOr (negAndOrToPForm (.neg φ))
    else if v = 1 then .neg A else .neg φ
  have hσT0 : negAndOrLang.subst σT (naoForm (NegAndOrForm.iff (.var 0) (.var 1))) =
      NegAndOrForm.iff (pFormToNegAndOr (negAndOrToPForm (.neg φ))) (.neg A) := by
    simp only [naoForm, negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.subst, σT,
      ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
  have hσT1 : negAndOrLang.subst σT (naoForm (NegAndOrForm.iff (.var 1) (.var 2))) =
      NegAndOrForm.iff (.neg A) (.neg φ) := by
    simp only [naoForm, negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.subst, σT,
      ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 1 by decide]
  let b4 := b3.pushRule2 10 b2.steps.length b1.steps.length σT (by decide) stdNAO_r10_p
    (by omega) (by omega) (hfR.trans hσT0.symm)
    (by dsimp only [b3]; rw [gfPushRule0_old (by omega), hfC]; exact hσT1.symm)
  have hb4len : b4.steps.length = b1.steps.length + 3 := by
    dsimp only [b4]; rw [gfPushRule2_len, hb3len]
  ⟨b4, by have := r1.2.1; dsimp only [b1] at hb4len; omega, fun k hk => by
    have hk1 := Nat.lt_trans hk r1.2.1
    dsimp only [b1] at hb2len hb3len hb4len
    dsimp only [b4]; rw [gfPushRule2_old (by omega)]
    dsimp only [b3]; rw [gfPushRule0_old (by omega)]
    dsimp only [b2]; rw [gfPushRule1_old hk1, r1.2.2.1 k hk], by
    rw [show b4.steps.length - 1 = b3.steps.length by omega]
    dsimp only [b4]; rw [gfPushRule2_new, stdNAO_r10_c]
    simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.subst, σT,
      ↓reduceIte, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]⟩

private def naoRoundTripBuild (hyps : List negAndOrLang.Form) :
    (φ : NegAndOrForm) → (b : GFBuilder negAndOrLang stdNegAndOrRules hyps) →
      NAORes hyps b (NegAndOrForm.iff (pFormToNegAndOr (negAndOrToPForm φ)) φ)
  | .var v, b =>
      let σV : Nat → negAndOrLang.Form := fun _ => naoForm (NegAndOrForm.var v)
      let b' := b.pushRule0 11 σV (by decide) stdNAO_r11_p
      ⟨b', by dsimp only [b']; rw [gfPushRule0_len]; exact Nat.lt_succ_self _,
        fun k hk => by dsimp only [b']; exact gfPushRule0_old hk, by
          have hlen : b'.steps.length = b.steps.length + 1 := gfPushRule0_len
          rw [show b'.steps.length - 1 = b.steps.length by omega]
          dsimp only [b']; rw [gfPushRule0_new, stdNAO_r11_c]; rfl⟩
  | .neg φ, b => naoPushNegRT hyps φ b (naoRoundTripBuild hyps φ b)
  | .and φ ψ, b =>
      let r1 := naoRoundTripBuild hyps φ b
      let r2 := naoRoundTripBuild hyps ψ r1.1
      naoPushBinRT hyps .and PForm.and 8 5 (by decide) (by decide)
        stdNAO_r8_p stdNAO_r8_c stdNAO_r5_p stdNAO_r5_c
        (fun X Y => by
          simp only [PForm.and, PForm.neg, PForm.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by decide,
            negAndOrToPForm])
        (fun _ _ _ => rfl) φ ψ b r1 r2
  | .or φ ψ, b =>
      let r1 := naoRoundTripBuild hyps φ b
      let r2 := naoRoundTripBuild hyps ψ r1.1
      naoPushBinRT hyps .or PForm.or 9 6 (by decide) (by decide)
        stdNAO_r9_p stdNAO_r9_c stdNAO_r6_p stdNAO_r6_c
        (fun X Y => by
          simp only [PForm.or, PForm.neg, PForm.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by decide,
            negAndOrToPForm])
        (fun _ _ _ => rfl) φ ψ b r1 r2

private def wrapImpNAO : List negAndOrLang.Form → negAndOrLang.Form → negAndOrLang.Form
  | [], goal => goal
  | H :: Hs, goal => naoForm (NegAndOrForm.imp H (wrapImpNAO Hs goal))

private theorem eval_wrapImpNAO (ρ : Nat → Bool) (goal : negAndOrLang.Form) :
    ∀ Hs : List negAndOrLang.Form,
      negAndOrLang.eval ρ (wrapImpNAO Hs goal) = true ↔
        ((∀ g ∈ Hs, negAndOrLang.eval ρ g = true) → negAndOrLang.eval ρ goal = true)
  | [] => by simp only [wrapImpNAO, List.not_mem_nil, false_implies, implies_true, true_implies]
  | H :: Hs => by
      have ih := eval_wrapImpNAO ρ goal Hs
      simp only [wrapImpNAO, naoForm, negAndOrLang, NegAndOrForm.imp, NegAndOrForm.eval,
        Bool.or_eq_true, Bool.not_eq_true', List.mem_cons] at ih ⊢
      rw [ih]
      constructor
      · intro h hall
        rcases h with hH | hrest
        · have := hall H List.mem_cons_self; rw [this] at hH; cases hH
        · exact hrest fun g hg => hall g (List.mem_cons_of_mem H hg)
      · intro h
        rcases Decidable.em (NegAndOrForm.eval ρ H = true) with hH | hH
        · right; intro hall'; exact h fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact hH
            · exact hall' g hg'
        · left; exact Bool.eq_false_iff.mpr hH

private def stripNAOHypsBuild (rPrems : List negAndOrLang.Form) :
    (xs : List negAndOrLang.Form) → {goal : negAndOrLang.Form} →
      (∀ x ∈ xs, x ∈ rPrems) →
      (b : GFBuilder negAndOrLang stdNegAndOrRules rPrems) →
      0 < b.steps.length →
      b.lines.getD (b.steps.length - 1) negAndOrLang.botForm = wrapImpNAO xs goal →
      { b' : GFBuilder negAndOrLang stdNegAndOrRules rPrems //
        b.steps.length ≤ b'.steps.length ∧
        b'.lines.getD (b'.steps.length - 1) negAndOrLang.botForm = goal }
  | [], _, _, b, _, heq => ⟨b, Nat.le_refl _, heq⟩
  | H :: xs, goal, hsub, b, hpos, heq =>
      let b1 := b.pushHyp H (hsub H List.mem_cons_self)
      have hb1len : b1.steps.length = b.steps.length + 1 := gfPushHyp_len
      let σMP : Nat → negAndOrLang.Form := fun v => if v = 0 then H else wrapImpNAO xs goal
      have hσ0 : negAndOrLang.subst σMP (naoForm (NegAndOrForm.imp (.var 0) (.var 1))) =
          naoForm (NegAndOrForm.imp H (wrapImpNAO xs goal)) := by
        simp only [naoForm, negAndOrLang, NegAndOrForm.imp, NegAndOrForm.subst, σMP, ↓reduceIte,
          show (1 : Nat) ≠ 0 by decide]
      have hσ1 : negAndOrLang.subst σMP (naoForm (.var 0)) = H := rfl
      let b2 := b1.pushRule2 3 (b.steps.length - 1) b.steps.length σMP (by decide) stdNAO_r3_p
        (by omega) (by omega)
        (by dsimp only [b1]; rw [gfPushHyp_old (by omega), heq]; exact hσ0.symm)
        (by dsimp only [b1]; rw [gfPushHyp_new]; exact hσ1.symm)
      have hb2len : b2.steps.length = b.steps.length + 2 := by
        dsimp only [b2]; rw [gfPushRule2_len, hb1len]
      have hlast2 : b2.lines.getD (b2.steps.length - 1) negAndOrLang.botForm = wrapImpNAO xs goal := by
        rw [show b2.steps.length - 1 = b1.steps.length by omega]
        dsimp only [b2]; rw [gfPushRule2_new, stdNAO_r3_c]
        simp only [negAndOrLang, NegAndOrForm.subst, σMP, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        rfl
      let res := stripNAOHypsBuild rPrems xs (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        b2 (by omega) hlast2
      ⟨res.1, Nat.le_trans (by omega) res.2.1, res.2.2⟩

private theorem genFregeStepsValid_weaken_hyps {L : FormulaLang} (rules : List (GenFregeRule L))
    {hyps₁ hyps₂ : List L.Form} (hsub : ∀ h ∈ hyps₁, h ∈ hyps₂) :
    ∀ (prev : List L.Form) (steps : List (GenFregeStep L)),
      genFregeStepsValid hyps₁ rules prev steps = true →
      genFregeStepsValid hyps₂ rules prev steps = true
  | _, [], hv => hv
  | prev, s :: ss, hv => by
      simp only [genFregeStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, genFregeStepsValid_weaken_hyps rules hsub _ ss hv.2⟩
      cases s with
      | hyp φ => exact decide_eq_true (hsub φ (of_decide_eq_true hv.1))
      | rule _ _ _ => exact hv.1

/-- Implicational completeness of `stdNegAndOrRules`. -/
def stdNegAndOrRules_complete : ImplicationallyComplete stdNegAndOrRules := by
  intro r hr
  let W := wrapImpNAO r.premises r.concl
  have hsemW : ∀ ρ : Nat → Bool, (negAndOrToPForm W).eval ρ = true := by
    intro ρ
    refine (negAndOrToPForm_eval ρ W).trans ?_
    change negAndOrLang.eval ρ (wrapImpNAO r.premises r.concl) = true
    rw [eval_wrapImpNAO]
    intro hg
    have hr' := hr ρ negAndOrLang.varForm fun p hp => by
      rw [negAndOrLang.subst_varForm]; exact hg p hp
    rwa [negAndOrLang.subst_varForm] at hr'
  let d0 := translateStdPFormToNAO (fDerivToGenFrege (fDeriv_complete (Γ := []) (fun ρ _ => hsemW ρ)))
  let b0 : GFBuilder negAndOrLang stdNegAndOrRules r.premises :=
    { steps := d0.steps,
      valid := genFregeStepsValid_weaken_hyps stdNegAndOrRules (fun _ h => by cases h)
        [] d0.steps d0.valid }
  have hpos0 : 0 < b0.steps.length := List.length_pos_of_ne_nil d0.nonempty
  let rt := naoRoundTripBuild r.premises W b0
  let b1 := rt.1
  have hpos1 : 0 < b1.steps.length := Nat.lt_trans hpos0 rt.2.1
  let σI : Nat → negAndOrLang.Form := fun v =>
    if v = 0 then pFormToNegAndOr (negAndOrToPForm W) else W
  have hσI0 : negAndOrLang.subst σI (NegAndOrForm.iff (.var 0) (.var 1)) =
      NegAndOrForm.iff (pFormToNegAndOr (negAndOrToPForm W)) W := by
    simp only [negAndOrLang, NegAndOrForm.iff, NegAndOrForm.imp, NegAndOrForm.subst, σI,
      ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
  let b2 := b1.pushRule2 12 (b1.steps.length - 1) (b0.steps.length - 1) σI (by decide) stdNAO_r12_p
    (by omega) (by have := rt.2.1; dsimp only [b1]; omega)
    (rt.2.2.2.trans hσI0.symm)
    (by
      have h0 := rt.2.2.1 (b0.steps.length - 1) (by omega)
      rw [h0]; exact d0.last_eq)
  have hb2len : b2.steps.length = b1.steps.length + 1 := gfPushRule2_len
  have hlast2 : b2.lines.getD (b2.steps.length - 1) negAndOrLang.botForm = W := by
    rw [show b2.steps.length - 1 = b1.steps.length by omega]
    dsimp only [b2]; rw [gfPushRule2_new, stdNAO_r12_c]
    simp only [negAndOrLang, NegAndOrForm.subst, σI, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    rfl
  let res := stripNAOHypsBuild r.premises r.premises (fun _ hx => hx) b2 (by omega) hlast2
  exact res.1.toDeriv (List.ne_nil_of_length_pos (by have := res.2.1; omega)) res.2.2

/-- Canonical `GenFregeSystem negAndOrLang` for `{¬, ∧, ∨}`. -/
def stdNegAndOrFrege : GenFregeSystem negAndOrLang where
  rules := stdNegAndOrRules
  rules_sound := stdNegAndOrRules_sound
  complete := stdNegAndOrRules_complete

/-- **Cook–Reckhow (1979) Basis Invariance Forward (`[propext, Quot.sound]`):**
any `{var, bot, imp}` Frege system `S₁` is `p`-simulated by any `{¬, ∧, ∨}` Frege system `S₂`. -/
theorem basisNegAndOr_frege_p_simulates_pform (S₁ : GenFregeSystem pformLang)
    (S₂ : GenFregeSystem negAndOrLang) {hyps : List PForm} {goal : PForm}
    (π : GenFregeDeriv S₁.rules hyps goal) :
    Nonempty (GenFregeDeriv S₂.rules (hyps.map pFormToNegAndOr) (pFormToNegAndOr goal)) ∧
    let π_std := translateStdPFormToNAO (translateGenFrege S₁ stdPFormFrege π)
    let π' := translateGenFrege stdNegAndOrFrege S₂ π_std
    π'.proofLines ≤
      (translationLineFactor stdNegAndOrFrege S₂ + 1) *
        ((translationLineFactor S₁ stdPFormFrege + 1) * π.proofLines) ∧
    π'.proofSize ≤
      (cookReckhowRuleSimConst stdNegAndOrFrege S₂ + 1) * maxRulePremises stdNegAndOrFrege *
        (4 * (cookReckhowRuleSimConst S₁ stdPFormFrege + 1) * maxRulePremises S₁ *
          (π.proofSize + 1) ^ 2 + 1) ^ 2 := by
  have h1 := cook_reckhow_frege_p_simulation S₁ stdPFormFrege π
  set π_mid := translateGenFrege S₁ stdPFormFrege π
  set π_std := translateStdPFormToNAO π_mid
  have hmidLines : π_std.proofLines = π_mid.proofLines := by
    simp [π_std, translateStdPFormToNAO, GenFregeDeriv.proofLines]
  have hmidSize : π_std.proofSize ≤ 4 * π_mid.proofSize := by
    have hs := mapStepsStdPFormToNAO_spec hyps π_mid.steps [] π_mid.valid
    dsimp only [GenFregeDeriv.proofSize, π_std, translateStdPFormToNAO, langListFormSize]
    rw [show ([] : List negAndOrLang.Form) = ([] : List pformLang.Form).map pFormToNAOForm from rfl,
      hs.2]
    have hsum : ∀ xs : List pformLang.Form,
        ((xs.map pFormToNAOForm).map negAndOrLang.formSize).sum ≤
          4 * (xs.map pformLang.formSize).sum := by
      intro xs; induction xs with
      | nil => exact Nat.le_refl 0
      | cons x xs ih =>
          have hx : negAndOrLang.formSize (pFormToNAOForm x) ≤ 4 * pformLang.formSize x :=
            pFormToNegAndOr_formSize_le x
          simp only [List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢; omega
    exact hsum (genFregeRun stdPFormRules [] π_mid.steps)
  have h2 := cook_reckhow_frege_p_simulation stdNegAndOrFrege S₂ π_std
  refine ⟨⟨translateGenFrege stdNegAndOrFrege S₂ π_std⟩, ?_, ?_⟩
  · calc (translateGenFrege stdNegAndOrFrege S₂ π_std).proofLines
        ≤ (translationLineFactor stdNegAndOrFrege S₂ + 1) * π_std.proofLines := h2.1
      _ = (translationLineFactor stdNegAndOrFrege S₂ + 1) * π_mid.proofLines := by rw [hmidLines]
      _ ≤ (translationLineFactor stdNegAndOrFrege S₂ + 1) *
            ((translationLineFactor S₁ stdPFormFrege + 1) * π.proofLines) :=
          Nat.mul_le_mul_left _ h1.1
  · have hsq : π_std.proofSize + 1 ≤
        4 * (cookReckhowRuleSimConst S₁ stdPFormFrege + 1) * maxRulePremises S₁ *
          (π.proofSize + 1) ^ 2 + 1 := by
      have h12 := h1.2
      have hmul4 : 4 * π_mid.proofSize ≤
          4 * ((cookReckhowRuleSimConst S₁ stdPFormFrege + 1) * maxRulePremises S₁ *
            (π.proofSize + 1) ^ 2) := Nat.mul_le_mul_left 4 h12
      simp only [Nat.mul_assoc] at hmul4 ⊢; omega
    calc (translateGenFrege stdNegAndOrFrege S₂ π_std).proofSize
        ≤ (cookReckhowRuleSimConst stdNegAndOrFrege S₂ + 1) * maxRulePremises stdNegAndOrFrege *
            (π_std.proofSize + 1) ^ 2 := h2.2
      _ ≤ (cookReckhowRuleSimConst stdNegAndOrFrege S₂ + 1) * maxRulePremises stdNegAndOrFrege *
            (4 * (cookReckhowRuleSimConst S₁ stdPFormFrege + 1) * maxRulePremises S₁ *
              (π.proofSize + 1) ^ 2 + 1) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsq 2)

/-! ### Generic Cross-Language Translation via Augmented Frege System (`S_mid`) -/

/-- Lift a schematic rule across a homomorphic translation `tr : L₁.Form → L₂.Form`. -/
def translateRule {L₁ L₂ : FormulaLang} (tr : L₁.Form → L₂.Form)
    (r : GenFregeRule L₁) : GenFregeRule L₂ where
  premises := r.premises.map tr
  concl := tr r.concl

/-- Lifting a sound rule across a semantic-preserving translation yields a sound rule. -/
theorem translateRule_sound {L₁ L₂ : FormulaLang} (tr : L₁.Form → L₂.Form)
    (htr_eval : ∀ ρ φ, L₂.eval ρ (tr φ) = L₁.eval ρ φ)
    (r : GenFregeRule L₁) (hr : r.IsSound) : (translateRule tr r).IsSound := by
  intro ρ σ hprems
  have h1 := hr (fun v => L₂.eval ρ (σ v)) L₁.varForm fun p hp => by
    rw [L₁.subst_varForm, ← htr_eval, ← L₂.eval_subst]
    exact hprems (tr p) (List.mem_map_of_mem hp)
  rw [L₁.subst_varForm, ← htr_eval, ← L₂.eval_subst] at h1
  exact h1

private def shiftRuleStep {L : FormulaLang} (off : Nat) : GenFregeStep L → GenFregeStep L
  | .hyp φ => .hyp φ
  | .rule idx ps σ => .rule (off + idx) ps σ

private theorem shiftRuleSteps_spec {L : FormulaLang} (pre rules₂ : List (GenFregeRule L))
    (hyps : List L.Form) :
    ∀ (ss : List (GenFregeStep L)) (prev : List L.Form),
      genFregeStepsValid hyps rules₂ prev ss = true →
      genFregeStepsValid hyps (pre ++ rules₂) prev (ss.map (shiftRuleStep pre.length)) = true ∧
      genFregeRun (pre ++ rules₂) prev (ss.map (shiftRuleStep pre.length)) =
        genFregeRun rules₂ prev ss
  | [], _, _ => ⟨rfl, rfl⟩
  | s :: ss, prev, hv => by
      simp only [genFregeStepsValid, Bool.and_eq_true] at hv
      have hsVal : (shiftRuleStep pre.length s).isValid hyps (pre ++ rules₂) prev = true := by
        cases s with
        | hyp φ => exact hv.1
        | rule idx ps σ =>
            have h0 := hv.1
            dsimp only [GenFregeStep.isValid] at h0
            rcases Decidable.em (idx < rules₂.length) with hlt | hlt
            · simp only [hlt, ↓reduceDIte] at h0
              let rs := pre ++ rules₂
              have hlt' : pre.length + idx < rs.length := by
                dsimp only [rs]; rw [List.length_append]; omega
              have hget : rs[pre.length + idx]'hlt' = rules₂[idx]'hlt := by
                dsimp only [rs]
                rw [List.getElem_append_right (Nat.le_add_right _ _)]
                congr 1; omega
              dsimp only [shiftRuleStep, GenFregeStep.isValid]
              rw [dite_eq_left_of_eq_true (eq_true hlt')]
              change (decide (ps.length = (rs[pre.length + idx]'hlt').premises.length) && _) = true
              rw [hget]; exact h0
            · simp only [hlt, ↓reduceDIte] at h0; cases h0
      have hsForm : (shiftRuleStep pre.length s).formula (pre ++ rules₂) = s.formula rules₂ := by
        cases s with
        | hyp _ => rfl
        | rule idx ps σ =>
            have h0 := hv.1
            dsimp only [GenFregeStep.isValid] at h0
            rcases Decidable.em (idx < rules₂.length) with hlt | hlt
            · let rs := pre ++ rules₂
              have hlt' : pre.length + idx < rs.length := by
                dsimp only [rs]; rw [List.length_append]; omega
              have hget : rs[pre.length + idx]'hlt' = rules₂[idx]'hlt := by
                dsimp only [rs]
                rw [List.getElem_append_right (Nat.le_add_right _ _)]
                congr 1; omega
              dsimp only [shiftRuleStep, GenFregeStep.formula]
              rw [dite_eq_left_of_eq_true (eq_true hlt'), dite_eq_left_of_eq_true (eq_true hlt)]
              change L.subst σ (rs[pre.length + idx]'hlt').concl = _
              rw [hget]
            · simp only [hlt, ↓reduceDIte] at h0; cases h0
      have ih := shiftRuleSteps_spec pre rules₂ hyps ss (prev ++ [s.formula rules₂]) hv.2
      simp only [List.map_cons, genFregeStepsValid, Bool.and_eq_true, genFregeRun, hsForm]
      exact ⟨⟨hsVal, ih.1⟩, ih.2⟩

private def mapCrossStep {L₁ L₂ : FormulaLang} (tr : L₁.Form → L₂.Form) :
    GenFregeStep L₁ → GenFregeStep L₂
  | .hyp φ => .hyp (tr φ)
  | .rule idx ps σ => .rule idx ps (fun v => tr (σ v))

private theorem mapCrossSteps_spec {L₁ L₂ : FormulaLang} (tr : L₁.Form → L₂.Form)
    (htr_subst : ∀ σ φ, tr (L₁.subst σ φ) = L₂.subst (fun v => tr (σ v)) (tr φ))
    (rules₁ : List (GenFregeRule L₁)) (rules₂ : List (GenFregeRule L₂)) (hyps : List L₁.Form) :
    ∀ (ss : List (GenFregeStep L₁)) (prev : List L₁.Form),
      genFregeStepsValid hyps rules₁ prev ss = true →
      genFregeStepsValid (hyps.map tr) (rules₁.map (translateRule tr) ++ rules₂) (prev.map tr)
        (ss.map (mapCrossStep tr)) = true ∧
      genFregeRun (rules₁.map (translateRule tr) ++ rules₂) (prev.map tr)
        (ss.map (mapCrossStep tr)) = (genFregeRun rules₁ prev ss).map tr
  | [], _, _ => ⟨rfl, rfl⟩
  | s :: ss, prev, hv => by
      simp only [genFregeStepsValid, Bool.and_eq_true] at hv
      let rulesM := rules₁.map (translateRule tr) ++ rules₂
      have hsVal : (mapCrossStep tr s).isValid (hyps.map tr) rulesM (prev.map tr) = true := by
        cases s with
        | hyp φ => exact decide_eq_true (List.mem_map_of_mem (of_decide_eq_true hv.1))
        | rule idx ps σ =>
            have h0 := hv.1
            dsimp only [GenFregeStep.isValid] at h0
            rcases Decidable.em (idx < rules₁.length) with hlt | hlt
            · simp only [hlt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at h0
              have hltM : idx < rulesM.length := by
                simp only [rulesM, List.length_append, List.length_map]; omega
              have hgetM : rulesM[idx]'hltM = translateRule tr (rules₁[idx]'hlt) := by
                have hlt1 : idx < (rules₁.map (translateRule tr)).length := by
                  rw [List.length_map]; exact hlt
                simp only [rulesM, List.getElem_append_left hlt1, List.getElem_map]
              dsimp only [mapCrossStep, GenFregeStep.isValid]
              rw [dite_eq_left_of_eq_true (eq_true hltM), hgetM]
              simp only [translateRule, List.length_map, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨h0.1, List.all_eq_true.mpr fun pair hpair => ?_⟩
              obtain ⟨k, hk, hpairEq⟩ := List.getElem_of_mem hpair
              have hk1 : k < ps.length := by
                rw [List.length_zip, List.length_map] at hk; omega
              have hk2 : k < rules₁[idx].premises.length := by
                rw [List.length_zip, List.length_map] at hk; omega
              let zp := List.zip ps rules₁[idx].premises
              have hzk : zp[k]'(by dsimp only [zp]; rw [List.length_zip]; omega) ∈ zp :=
                List.getElem_mem _
              have horig := List.all_eq_true.mp h0.2 _ hzk
              simp only [zp, List.getElem_zip, Bool.and_eq_true, decide_eq_true_eq] at horig
              rw [← hpairEq]
              simp only [List.getElem_zip, List.getElem_map, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨horig.1, ?_⟩
              rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem horig.1, Option.map_some, Option.getD_some, ← htr_subst]
              have hgetP : prev[ps[k]'hk1]'(horig.1) = L₁.subst σ (rules₁[idx].premises[k]'hk2) := by
                simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem horig.1] using horig.2
              rw [hgetP]
            · simp only [hlt, ↓reduceDIte] at h0; cases h0
      have hsForm : (mapCrossStep tr s).formula rulesM = tr (s.formula rules₁) := by
        cases s with
        | hyp _ => rfl
        | rule idx ps σ =>
            have h0 := hv.1
            dsimp only [GenFregeStep.isValid] at h0
            rcases Decidable.em (idx < rules₁.length) with hlt | hlt
            · have hltM : idx < rulesM.length := by
                simp only [rulesM, List.length_append, List.length_map]; omega
              have hgetM : rulesM[idx]'hltM = translateRule tr (rules₁[idx]'hlt) := by
                have hlt1 : idx < (rules₁.map (translateRule tr)).length := by
                  rw [List.length_map]; exact hlt
                simp only [rulesM, List.getElem_append_left hlt1, List.getElem_map]
              dsimp only [mapCrossStep, GenFregeStep.formula]
              rw [dite_eq_left_of_eq_true (eq_true hltM), dite_eq_left_of_eq_true (eq_true hlt),
                hgetM]
              exact (htr_subst σ rules₁[idx].concl).symm
            · simp only [hlt, ↓reduceDIte] at h0; cases h0
      have ih := mapCrossSteps_spec tr htr_subst rules₁ rules₂ hyps ss
        (prev ++ [s.formula rules₁]) hv.2
      dsimp only [rulesM] at hsVal hsForm
      simp only [List.map_cons, List.map_append, List.map_nil, genFregeStepsValid, Bool.and_eq_true,
        genFregeRun, hsForm] at ih ⊢
      exact ⟨⟨hsVal, ih.1⟩, ih.2⟩

/-- Augmented Frege system over `L₂` adjoining translated `S₁`-rules to `S₂`. -/
def crossMidSystem {L₁ L₂ : FormulaLang} (tr : L₁.Form → L₂.Form)
    (htr_eval : ∀ ρ φ, L₂.eval ρ (tr φ) = L₁.eval ρ φ)
    (S₁ : GenFregeSystem L₁) (S₂ : GenFregeSystem L₂) : GenFregeSystem L₂ where
  rules := S₁.rules.map (translateRule tr) ++ S₂.rules
  rules_sound := fun r hr => by
    rcases List.mem_append.mp hr with h1 | h2
    · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp h1
      exact translateRule_sound tr htr_eval r₀ (S₁.rules_sound r₀ hr₀)
    · exact S₂.rules_sound r h2
  complete := fun r hr =>
    let d := S₂.complete r hr
    let pre := S₁.rules.map (translateRule tr)
    have hs := shiftRuleSteps_spec pre S₂.rules r.premises d.steps [] d.valid
    { steps := d.steps.map (shiftRuleStep pre.length)
      valid := hs.1
      nonempty := fun h => d.nonempty (List.map_eq_nil_iff.mp h)
      last_eq := by
        change (genFregeRun (pre ++ S₂.rules) [] (d.steps.map (shiftRuleStep pre.length))).getD
          ((d.steps.map (shiftRuleStep pre.length)).length - 1) L₂.botForm = r.concl
        rw [List.length_map (f := shiftRuleStep pre.length), hs.2]; exact d.last_eq }

/-- Cross-language Frege translation from ANY `GenFregeSystem L₁` to ANY `GenFregeSystem L₂`
via `crossMidSystem` + Cook–Reckhow rule-set `p`-simulation (`translateGenFrege`). -/
def translateCrossLang {L₁ L₂ : FormulaLang} (tr : L₁.Form → L₂.Form)
    (htr_eval : ∀ ρ φ, L₂.eval ρ (tr φ) = L₁.eval ρ φ)
    (htr_subst : ∀ σ φ, tr (L₁.subst σ φ) = L₂.subst (fun v => tr (σ v)) (tr φ))
    (S₁ : GenFregeSystem L₁) (S₂ : GenFregeSystem L₂)
    {hyps : List L₁.Form} {goal : L₁.Form} (π : GenFregeDeriv S₁.rules hyps goal) :
    GenFregeDeriv S₂.rules (hyps.map tr) (tr goal) :=
  let Smid := crossMidSystem tr htr_eval S₁ S₂
  have hs := mapCrossSteps_spec tr htr_subst S₁.rules S₂.rules hyps π.steps [] π.valid
  let π_mid : GenFregeDeriv Smid.rules (hyps.map tr) (tr goal) :=
    { steps := π.steps.map (mapCrossStep tr)
      valid := hs.1
      nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
      last_eq := by
        let run := genFregeRun S₁.rules [] π.steps
        have hpos : π.steps.length - 1 < run.length := by
          have := List.length_pos_of_ne_nil π.nonempty
          dsimp only [run]; rw [genFregeRun_length, List.length_nil, Nat.zero_add]; omega
        dsimp only [Smid, crossMidSystem]
        rw [List.length_map, show ([] : List L₂.Form) = ([] : List L₁.Form).map tr from rfl, hs.2]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hpos, Option.map_some, Option.getD_some]
        have hlast : run[π.steps.length - 1]'hpos = goal := by
          simpa [run, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos] using π.last_eq
        exact congrArg tr hlast }
  translateGenFrege Smid S₂ π_mid

/-- Explicit polynomial size and linear line-count bounds for `translateCrossLang`. -/
theorem translateCrossLang_bounds {L₁ L₂ : FormulaLang} (tr : L₁.Form → L₂.Form)
    (htr_eval : ∀ ρ φ, L₂.eval ρ (tr φ) = L₁.eval ρ φ)
    (htr_subst : ∀ σ φ, tr (L₁.subst σ φ) = L₂.subst (fun v => tr (σ v)) (tr φ))
    {C : Nat} (htr_size : ∀ φ, L₂.formSize (tr φ) ≤ C * L₁.formSize φ)
    (S₁ : GenFregeSystem L₁) (S₂ : GenFregeSystem L₂)
    {hyps : List L₁.Form} {goal : L₁.Form} (π : GenFregeDeriv S₁.rules hyps goal) :
    let Smid := crossMidSystem tr htr_eval S₁ S₂
    let π' := translateCrossLang tr htr_eval htr_subst S₁ S₂ π
    π'.proofLines ≤ (translationLineFactor Smid S₂ + 1) * π.proofLines ∧
    π'.proofSize ≤ (cookReckhowRuleSimConst Smid S₂ + 1) * maxRulePremises Smid *
      (C * π.proofSize + 1) ^ 2 := by
  let Smid := crossMidSystem tr htr_eval S₁ S₂
  have hs := mapCrossSteps_spec tr htr_subst S₁.rules S₂.rules hyps π.steps [] π.valid
  let π_mid : GenFregeDeriv Smid.rules (hyps.map tr) (tr goal) :=
    { steps := π.steps.map (mapCrossStep tr)
      valid := hs.1
      nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
      last_eq := by
        let run := genFregeRun S₁.rules [] π.steps
        have hpos : π.steps.length - 1 < run.length := by
          have := List.length_pos_of_ne_nil π.nonempty
          dsimp only [run]; rw [genFregeRun_length, List.length_nil, Nat.zero_add]; omega
        dsimp only [Smid, crossMidSystem]
        rw [List.length_map, show ([] : List L₂.Form) = ([] : List L₁.Form).map tr from rfl, hs.2]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hpos, Option.map_some, Option.getD_some]
        have hlast : run[π.steps.length - 1]'hpos = goal := by
          simpa [run, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos] using π.last_eq
        exact congrArg tr hlast }
  have hsim := cook_reckhow_frege_p_simulation Smid S₂ π_mid
  have hmidLines : π_mid.proofLines = π.proofLines := by
    simp [π_mid, GenFregeDeriv.proofLines]
  have hmidSize : π_mid.proofSize ≤ C * π.proofSize := by
    dsimp only [GenFregeDeriv.proofSize, π_mid, Smid, crossMidSystem, langListFormSize]
    rw [show ([] : List L₂.Form) = ([] : List L₁.Form).map tr from rfl, hs.2]
    have hsum : ∀ xs : List L₁.Form,
        ((xs.map tr).map L₂.formSize).sum ≤ C * (xs.map L₁.formSize).sum := by
      intro xs; induction xs with
      | nil => exact Nat.le_refl 0
      | cons x xs ih =>
          have hx := htr_size x
          simp only [List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢; omega
    exact hsum (genFregeRun S₁.rules [] π.steps)
  refine ⟨by rw [← hmidLines]; exact hsim.1, ?_⟩
  exact Nat.le_trans hsim.2
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hmidSize 1) 2))

/-- **Cook–Reckhow (1979) Basis Translation `p`-Equivalence (`{var, bot, imp} ≡_p {¬, ∧, ∨}`):**
any Frege system over `{var, bot, imp}` and any Frege system over `{¬, ∧, ∨}` mutually
`p`-simulate each other with explicit polynomial symbol-size and linear line-count bounds. -/
theorem basisNegAndOr_frege_p_equiv (S_p : GenFregeSystem pformLang)
    (S_nao : GenFregeSystem negAndOrLang) :
    (∀ {hyps : List PForm} {goal : PForm} (π : GenFregeDeriv S_p.rules hyps goal),
      ∃ π' : GenFregeDeriv S_nao.rules (hyps.map pFormToNegAndOr) (pFormToNegAndOr goal),
        π'.proofSize ≤
          (cookReckhowRuleSimConst stdNegAndOrFrege S_nao + 1) * maxRulePremises stdNegAndOrFrege *
            (4 * (cookReckhowRuleSimConst S_p stdPFormFrege + 1) * maxRulePremises S_p *
              (π.proofSize + 1) ^ 2 + 1) ^ 2) ∧
    (∀ {hyps : List NegAndOrForm} {goal : NegAndOrForm} (π : GenFregeDeriv S_nao.rules hyps goal),
      ∃ π' : GenFregeDeriv S_p.rules (hyps.map negAndOrToPForm) (negAndOrToPForm goal),
        π'.proofSize ≤
          (cookReckhowRuleSimConst (crossMidSystem negAndOrToPForm negAndOrToPForm_eval S_nao S_p)
            S_p + 1) *
            maxRulePremises (crossMidSystem negAndOrToPForm negAndOrToPForm_eval S_nao S_p) *
            (5 * π.proofSize + 1) ^ 2) := by
  refine ⟨fun π => ?_, fun π => ?_⟩
  · have h := basisNegAndOr_frege_p_simulates_pform S_p S_nao π
    exact ⟨translateGenFrege stdNegAndOrFrege S_nao
      (translateStdPFormToNAO (translateGenFrege S_p stdPFormFrege π)), h.2.2⟩
  · refine ⟨translateCrossLang negAndOrToPForm negAndOrToPForm_eval negAndOrToPForm_subst S_nao S_p π,
      (translateCrossLang_bounds negAndOrToPForm negAndOrToPForm_eval negAndOrToPForm_subst
        negAndOrToPForm_formSize_le S_nao S_p π).2⟩

/-! ### Complete `{NAND}` Basis (`NandForm`) -/

/-- Propositional formulas over the single-connective complete basis `{NAND}`. -/
inductive NandForm where
  | var (v : Nat)
  | nand (φ ψ : NandForm)
  deriving DecidableEq, Inhabited

namespace NandForm

/-- Syntactic symbol size of a `NandForm`. -/
def formSize : NandForm → Nat
  | .var _ => 1
  | .nand φ ψ => 1 + formSize φ + formSize ψ

/-- Positive symbol size (`≥ 1`). -/
theorem formSize_pos (φ : NandForm) : 1 ≤ φ.formSize := by
  cases φ <;> simp only [formSize] <;> omega

/-- Boolean evaluation of `NandForm` (`NAND(a, b) = !(a && b)`). -/
def eval (ρ : Nat → Bool) : NandForm → Bool
  | .var v => ρ v
  | .nand φ ψ => !(eval ρ φ && eval ρ ψ)

/-- Simultaneous substitution on `NandForm`. -/
def subst (σ : Nat → NandForm) : NandForm → NandForm
  | .var v => σ v
  | .nand φ ψ => .nand (subst σ φ) (subst σ ψ)

/-- Semantic substitution lemma for `NandForm`. -/
theorem eval_subst (σ : Nat → NandForm) (φ : NandForm) (ρ : Nat → Bool) :
    (φ.subst σ).eval ρ = φ.eval (fun v => (σ v).eval ρ) := by
  induction φ <;> simp only [subst, eval, *]

/-- Composition of substitutions on `NandForm`. -/
theorem subst_comp (σ τ : Nat → NandForm) (φ : NandForm) :
    (φ.subst σ).subst τ = φ.subst (fun v => (σ v).subst τ) := by
  induction φ <;> simp only [subst, *]

/-- Variable occurrence predicate on `NandForm`. -/
def occursIn (w : Nat) : NandForm → Bool
  | .var v => decide (v = w)
  | .nand φ ψ => occursIn w φ || occursIn w ψ

/-- Substitution congruence on occurring variables for `NandForm`. -/
theorem subst_congr_occurs {σ₁ σ₂ : Nat → NandForm} (φ : NandForm)
    (h : ∀ v, φ.occursIn v = true → σ₁ v = σ₂ v) :
    φ.subst σ₁ = φ.subst σ₂ := by
  induction φ with
  | var v => exact h v (decide_eq_true rfl)
  | nand φ ψ ih₁ ih₂ =>
      simp only [subst]
      rw [ih₁ (fun v hv => h v (by simp only [occursIn, hv, Bool.true_or])),
          ih₂ (fun v hv => h v (by simp only [occursIn, hv, Bool.or_true]))]

/-- Size upper bound under substitution for `NandForm`. -/
theorem formSize_subst_le (σ : Nat → NandForm) (φ : NandForm) (M : Nat) (hM : 1 ≤ M)
    (hbound : ∀ v, φ.occursIn v = true → (σ v).formSize ≤ M) :
    (φ.subst σ).formSize ≤ φ.formSize * M := by
  induction φ with
  | var v => simpa [subst, formSize] using hbound v (decide_eq_true rfl)
  | nand φ ψ ih₁ ih₂ =>
      have h1 := ih₁ (fun v hv => hbound v (by simp only [occursIn, hv, Bool.true_or]))
      have h2 := ih₂ (fun v hv => hbound v (by simp only [occursIn, hv, Bool.or_true]))
      simp only [subst, formSize, Nat.add_mul, Nat.one_mul]; omega

/-- Highest variable index `+ 1` occurring in a `NandForm`. -/
def maxVarSucc : NandForm → Nat
  | .var v => v + 1
  | .nand φ ψ => max (maxVarSucc φ) (maxVarSucc ψ)

/-- Derived negation `¬φ := NAND(φ, φ)`. -/
def neg (φ : NandForm) : NandForm := .nand φ φ

/-- Derived implication `φ → ψ := NAND(φ, NAND(ψ, ψ))`. -/
def imp (φ ψ : NandForm) : NandForm := .nand φ (.nand ψ ψ)

/-- Derived truth constant `⊤ := NAND(x₀, NAND(x₀, x₀))`. -/
def top : NandForm := .nand (.var 0) (.nand (.var 0) (.var 0))

/-- Derived falsity constant `⊥ := NAND(⊤, ⊤)`. -/
def bot : NandForm := .nand top top

/-- Derived conjunction `φ ∧ ψ := NAND(NAND(φ, ψ), NAND(φ, ψ))`. -/
def and (φ ψ : NandForm) : NandForm := .nand (.nand φ ψ) (.nand φ ψ)

/-- Derived biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : NandForm) : NandForm := and (imp φ ψ) (imp ψ φ)

end NandForm

/-- Canonical `FormulaLang` instance for `{NAND}` formulas. -/
def nandLang : FormulaLang where
  Form := NandForm
  decEq := inferInstance
  inhab := inferInstance
  varForm := NandForm.var
  botForm := NandForm.bot
  formSize := NandForm.formSize
  formSize_pos := NandForm.formSize_pos
  eval := NandForm.eval
  subst := NandForm.subst
  occursIn := NandForm.occursIn
  eval_subst := NandForm.eval_subst
  subst_comp := NandForm.subst_comp
  subst_varForm := fun φ => by induction φ <;> simp only [NandForm.subst, *]
  subst_congr_occurs := fun _ _ φ h => NandForm.subst_congr_occurs φ h
  formSize_subst_le := fun σ φ M hM hb => NandForm.formSize_subst_le σ φ M hM hb
  formSize_occurs_var_le := fun σ φ v hv => by
    induction φ with
    | var w =>
        have hw : w = v := of_decide_eq_true hv
        subst hw; exact Nat.le_refl _
    | nand φ ψ ih₁ ih₂ =>
        simp only [NandForm.occursIn, Bool.or_eq_true] at hv
        simp only [NandForm.subst, NandForm.formSize]
        rcases hv with h₁ | h₂
        · have := ih₁ h₁; omega
        · have := ih₂ h₂; omega

/-- Linear-size homomorphic translation `NAND(φ, ψ) ↦ φ → (ψ → ⊥)` from `{NAND}` to `{var, bot, imp}`. -/
def nandToPForm : NandForm → PForm
  | .var v => PForm.var v
  | .nand φ ψ => (nandToPForm φ).imp ((nandToPForm ψ).imp PForm.bot)

/-- `nandToPForm` preserves Boolean truth values identically. -/
theorem nandToPForm_eval (ρ : Nat → Bool) (φ : NandForm) :
    (nandToPForm φ).eval ρ = φ.eval ρ := by
  induction φ with
  | var _ => rfl
  | nand _ _ ih₁ ih₂ =>
      simp only [nandToPForm, PForm.eval, NandForm.eval, ih₁, ih₂]
      cases (NandForm.eval ρ _) <;> cases (NandForm.eval ρ _) <;> rfl

/-- Linear size bound for `nandToPForm`: `≤ 3 * φ.formSize`. -/
theorem nandToPForm_formSize_le (φ : NandForm) :
    (nandToPForm φ).formSize ≤ 3 * φ.formSize := by
  induction φ with
  | var _ => simp only [nandToPForm, PForm.formSize, NandForm.formSize]; omega
  | nand _ _ ih₁ ih₂ =>
      simp only [nandToPForm, PForm.formSize, NandForm.formSize] at ih₁ ih₂ ⊢; omega

/-- `nandToPForm` commutes with simultaneous substitutions. -/
theorem nandToPForm_subst (σ : Nat → NandForm) (φ : NandForm) :
    nandToPForm (φ.subst σ) = (nandToPForm φ).subst (fun v => nandToPForm (σ v)) := by
  induction φ with
  | var _ => rfl
  | nand _ _ ih₁ ih₂ => simp only [NandForm.subst, nandToPForm, PForm.subst, ih₁, ih₂]

/-- **Downward `{NAND}` Basis Simulation (`[propext, Quot.sound]`):**
any `{NAND}` Frege system is `p`-simulated by any `{var, bot, imp}` Frege system. -/
theorem pformFrege_p_simulates_nandFrege (S_nand : GenFregeSystem nandLang)
    (S_p : GenFregeSystem pformLang) {hyps : List NandForm} {goal : NandForm}
    (π : GenFregeDeriv S_nand.rules hyps goal) :
    let Smid := crossMidSystem nandToPForm nandToPForm_eval S_nand S_p
    let π' := translateCrossLang nandToPForm nandToPForm_eval nandToPForm_subst S_nand S_p π
    π'.proofLines ≤ (translationLineFactor Smid S_p + 1) * π.proofLines ∧
    π'.proofSize ≤ (cookReckhowRuleSimConst Smid S_p + 1) * maxRulePremises Smid *
      (3 * π.proofSize + 1) ^ 2 :=
  translateCrossLang_bounds nandToPForm nandToPForm_eval nandToPForm_subst
    nandToPForm_formSize_le S_nand S_p π

/-! ## Section 2: Substitution Frege (`SF`, `SF₀₁`) and Cook–Reckhow Theorem 4.10 (`EF ≤_p SF₀₁ ≤_p SF`) -/

/-- Single inference step in closed **Substitution Frege (`SF`)**: Hilbert axioms `K`, `S`, `DN`,
Modus Ponens, or simultaneous propositional substitution `A ⊢ A[σ]`. -/
inductive SFStep where
  | axK (φ ψ : PForm)
  | axS (φ ψ χ : PForm)
  | axDN (φ : PForm)
  | mp (i j : Nat)
  | subst (i : Nat) (σ : Nat → PForm)

/-- Formula produced by a single `SFStep` given earlier derived lines `prev`. -/
def SFStep.formula (prev : List PForm) : SFStep → PForm
  | .axK φ ψ => φ.imp (ψ.imp φ)
  | .axS φ ψ χ => (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))
  | .axDN φ => φ.neg.neg.imp φ
  | .mp i _ =>
      match prev.getD i PForm.bot with
      | .imp _ ψ => ψ
      | _ => PForm.bot
  | .subst i σ => (prev.getD i PForm.bot).subst σ

/-- Boolean validity check for a single `SFStep` against earlier lines `prev`. -/
def SFStep.isValid (prev : List PForm) : SFStep → Bool
  | .axK _ _ => true
  | .axS _ _ _ => true
  | .axDN _ => true
  | .mp i j =>
      decide (i < prev.length) && decide (j < prev.length) &&
      match prev.getD i PForm.bot with
      | .imp φ _ => decide (prev.getD j PForm.bot = φ)
      | _ => false
  | .subst i _ => decide (i < prev.length)

/-- Execute a sequence of `SFStep`s appending each derived formula to `prev`. -/
def sfRun : List PForm → List SFStep → List PForm
  | prev, [] => prev
  | prev, s :: ss => sfRun (prev ++ [s.formula prev]) ss

/-- Validate every step in an `SF` derivation sequentially. -/
def sfStepsValid : List PForm → List SFStep → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid prev && sfStepsValid (prev ++ [s.formula prev]) ss

/-- Length of `sfRun prev ss` equals `prev.length + ss.length`. -/
theorem sfRun_length (prev : List PForm) (ss : List SFStep) :
    (sfRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => simp only [sfRun, List.length_nil, Nat.add_zero]
  | cons s ss ih =>
      simp only [sfRun, ih, List.length_append, List.length_singleton, List.length_cons,
        List.length_nil]
      omega

/-- `sfRun` decomposes cleanly across step-list concatenation. -/
theorem sfRun_append (prev : List PForm) (ss₁ ss₂ : List SFStep) :
    sfRun prev (ss₁ ++ ss₂) = sfRun (sfRun prev ss₁) ss₂ := by
  induction ss₁ generalizing prev with
  | nil => rfl
  | cons s ss₁ ih => simp only [List.cons_append, sfRun, ih]

/-- `sfStepsValid` decomposes cleanly across step-list concatenation. -/
theorem sfStepsValid_append (prev : List PForm) (ss₁ ss₂ : List SFStep) :
    sfStepsValid prev (ss₁ ++ ss₂) =
      (sfStepsValid prev ss₁ && sfStepsValid (sfRun prev ss₁) ss₂) := by
  induction ss₁ generalizing prev with
  | nil => simp [sfStepsValid, sfRun]
  | cons s ss₁ ih =>
      simp only [List.cons_append, sfStepsValid, sfRun, ih, Bool.and_assoc]

/-- Prefix lines of `prev` are preserved unchanged by subsequent `sfRun` steps. -/
theorem sfRun_getD_prefix (prev : List PForm) (ss : List SFStep) (k : Nat)
    (hk : k < prev.length) :
    (sfRun prev ss).getD k PForm.bot = prev.getD k PForm.bot := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hk' : k < (prev ++ [s.formula prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [sfRun, ih (prev ++ [s.formula prev]) hk']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- **Closed Substitution Frege (`SF`) Derivation** of a propositional tautology `goal`. -/
structure SFDeriv (goal : PForm) where
  steps : List SFStep
  valid : sfStepsValid [] steps = true
  nonempty : steps ≠ []
  last_eq : (sfRun [] steps).getD (steps.length - 1) PForm.bot = goal

/-- Number of lines in an `SFDeriv`. -/
def SFDeriv.proofLines {goal : PForm} (π : SFDeriv goal) : Nat :=
  π.steps.length

/-- Total formula-size (sum of `formSize` over all lines) of an `SFDeriv`. -/
def SFDeriv.proofSize {goal : PForm} (π : SFDeriv goal) : Nat :=
  PForm.listFormSize (sfRun [] π.steps)

/-- Every formula in `xs` has size `≥ 1`, so `xs.length ≤ PForm.listFormSize xs`. -/
theorem list_length_le_listFormSize (xs : List PForm) :
    xs.length ≤ PForm.listFormSize xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      have hx := PForm.formSize_pos x
      simp only [List.length_cons, PForm.listFormSize, List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- Line count of an `SFDeriv` is bounded by its formula-size. -/
theorem SFDeriv.proofLines_le_proofSize {goal : PForm} (π : SFDeriv goal) :
    π.proofLines ≤ π.proofSize := by
  have hlen : (sfRun [] π.steps).length = π.steps.length := by
    rw [sfRun_length, List.length_nil, Nat.zero_add]
  have h := list_length_le_listFormSize (sfRun [] π.steps)
  dsimp only [SFDeriv.proofLines, SFDeriv.proofSize]; omega

/-- Every `SFDeriv` has strictly positive formula-size (`≥ 1`). -/
theorem SFDeriv.proofSize_pos {goal : PForm} (π : SFDeriv goal) : 1 ≤ π.proofSize :=
  Nat.le_trans (List.length_pos_of_ne_nil π.nonempty) π.proofLines_le_proofSize

private theorem sfStep_sound (prev : List PForm) (s : SFStep)
    (hprev : ∀ φ ∈ prev, ∀ ρ : Nat → Bool, φ.eval ρ = true)
    (hval : s.isValid prev = true) :
    ∀ ρ : Nat → Bool, (s.formula prev).eval ρ = true := by
  intro ρ
  cases s with
  | axK φ ψ =>
      simp only [SFStep.formula, PForm.eval]
      cases φ.eval ρ <;> cases ψ.eval ρ <;> rfl
  | axS φ ψ χ =>
      simp only [SFStep.formula, PForm.eval]
      cases φ.eval ρ <;> cases ψ.eval ρ <;> cases χ.eval ρ <;> rfl
  | axDN φ =>
      simp only [SFStep.formula, PForm.neg, PForm.eval]
      cases φ.eval ρ <;> rfl
  | mp i j =>
      simp only [SFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      rcases hval with ⟨⟨hi, hj⟩, hm⟩
      have hmi : prev.getD i PForm.bot ∈ prev := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      have hmj : prev.getD j PForm.bot ∈ prev := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      have hevi := hprev _ hmi ρ
      have hevj := hprev _ hmj ρ
      dsimp only [SFStep.formula]
      cases hget : prev.getD i PForm.bot with
      | var _ => rw [hget] at hm; cases hm
      | bot => rw [hget] at hm; cases hm
      | imp α β =>
          rw [hget] at hm hevi
          have hα : prev.getD j PForm.bot = α := of_decide_eq_true hm
          rw [hα] at hevj
          simp only [PForm.eval, hevj, Bool.not_true, Bool.false_or] at hevi
          exact hevi
  | subst i σ =>
      have hi : i < prev.length := of_decide_eq_true hval
      have hmi : prev.getD i PForm.bot ∈ prev := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      dsimp only [SFStep.formula]
      rw [PForm.eval_subst]
      exact hprev _ hmi (fun v => (σ v).eval ρ)

private theorem sfRun_sound (prev : List PForm) (ss : List SFStep)
    (hprev : ∀ φ ∈ prev, ∀ ρ : Nat → Bool, φ.eval ρ = true)
    (hval : sfStepsValid prev ss = true) :
    ∀ φ ∈ sfRun prev ss, ∀ ρ : Nat → Bool, φ.eval ρ = true := by
  induction ss generalizing prev with
  | nil => exact hprev
  | cons s ss ih =>
      simp only [sfStepsValid, Bool.and_eq_true] at hval
      apply ih (prev ++ [s.formula prev]) _ hval.2
      intro φ hφ
      rcases List.mem_append.mp hφ with h1 | h2
      · exact hprev φ h1
      · rw [List.mem_singleton.mp h2]; exact sfStep_sound prev s hprev hval.1

/-- **Soundness of Substitution Frege (`[propext, Quot.sound]`):**
every formula derived by `SFDeriv goal` is a propositional tautology. -/
theorem sfDeriv_sound {goal : PForm} (π : SFDeriv goal) (ρ : Nat → Bool) :
    goal.eval ρ = true := by
  have hrun := sfRun_sound [] π.steps (fun _ h => by cases h) π.valid
  let run := sfRun [] π.steps
  have hpos : π.steps.length - 1 < run.length := by
    have := List.length_pos_of_ne_nil π.nonempty
    dsimp only [run]; rw [sfRun_length, List.length_nil, Nat.zero_add]; omega
  have hget : run[π.steps.length - 1]'hpos = goal := by
    simpa [run, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos] using π.last_eq
  have hmem : run[π.steps.length - 1]'hpos ∈ sfRun [] π.steps := List.getElem_mem hpos
  rw [hget] at hmem
  exact hrun goal hmem ρ

/-- Single inference step in closed **`0/1`-Substitution Frege (`SF₀₁`)**: Hilbert axioms,
Modus Ponens, or single-variable substitution with constant `⊤` (`true`) or `⊥` (`false`). -/
inductive SF01Step where
  | axK (φ ψ : PForm)
  | axS (φ ψ χ : PForm)
  | axDN (φ : PForm)
  | mp (i j : Nat)
  | subst01 (i : Nat) (v : Nat) (b : Bool)

/-- Embed an `SF01Step` directly as an `SFStep` (single-variable constant substitution). -/
def SF01Step.toSFStep : SF01Step → SFStep
  | .axK φ ψ => .axK φ ψ
  | .axS φ ψ χ => .axS φ ψ χ
  | .axDN φ => .axDN φ
  | .mp i j => .mp i j
  | .subst01 i v b =>
      .subst i (fun w => if w = v then (if b then PForm.top else PForm.bot) else PForm.var w)

/-- **Closed `0/1`-Substitution Frege (`SF₀₁`) Derivation** of `goal`. -/
structure SF01Deriv (goal : PForm) where
  steps : List SF01Step
  valid : sfStepsValid [] (steps.map SF01Step.toSFStep) = true
  nonempty : steps ≠ []
  last_eq : (sfRun [] (steps.map SF01Step.toSFStep)).getD (steps.length - 1) PForm.bot = goal

/-- Number of lines in an `SF01Deriv`. -/
def SF01Deriv.proofLines {goal : PForm} (π : SF01Deriv goal) : Nat :=
  π.steps.length

/-- Total formula-size of an `SF01Deriv`. -/
def SF01Deriv.proofSize {goal : PForm} (π : SF01Deriv goal) : Nat :=
  PForm.listFormSize (sfRun [] (π.steps.map SF01Step.toSFStep))

/-- Exact zero-overhead embedding `SF₀₁ ≤_p SF` preserving both `proofLines` and `proofSize`. -/
def sf01ToSF {goal : PForm} (π : SF01Deriv goal) : SFDeriv goal where
  steps := π.steps.map SF01Step.toSFStep
  valid := π.valid
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  last_eq := by rw [List.length_map]; exact π.last_eq

/-- `sf01ToSF` preserves `proofLines` identically. -/
theorem sf01ToSF_proofLines {goal : PForm} (π : SF01Deriv goal) :
    (sf01ToSF π).proofLines = π.proofLines := by
  simp only [sf01ToSF, SFDeriv.proofLines, SF01Deriv.proofLines, List.length_map]

/-- `sf01ToSF` preserves `proofSize` identically. -/
theorem sf01ToSF_proofSize {goal : PForm} (π : SF01Deriv goal) :
    (sf01ToSF π).proofSize = π.proofSize := rfl

/-- Soundness of `SF01Deriv`. -/
theorem sf01Deriv_sound {goal : PForm} (π : SF01Deriv goal) (ρ : Nat → Bool) :
    goal.eval ρ = true :=
  sfDeriv_sound (sf01ToSF π) ρ

/-! ### Incremental `SF01Builder` -/

/-- Incremental builder for `SF01Deriv` proofs with exact formula-size accounting. -/
structure SF01Builder where
  steps : List SF01Step
  valid : sfStepsValid [] (steps.map SF01Step.toSFStep) = true

/-- Sequence of formulas derived so far by `b : SF01Builder`. -/
def SF01Builder.lines (b : SF01Builder) : List PForm :=
  sfRun [] (b.steps.map SF01Step.toSFStep)

/-- Total formula-size accumulated in `b : SF01Builder`. -/
def SF01Builder.linesSize (b : SF01Builder) : Nat :=
  PForm.listFormSize b.lines

/-- Length of `b.lines` equals `b.steps.length`. -/
theorem SF01Builder.lines_length (b : SF01Builder) : b.lines.length = b.steps.length := by
  simp [SF01Builder.lines, sfRun_length]

/-- Append one validated `SF01Step` onto `b`. -/
def SF01Builder.push (b : SF01Builder) (s : SF01Step)
    (hv : s.toSFStep.isValid b.lines = true) : SF01Builder where
  steps := b.steps ++ [s]
  valid := by
    rw [List.map_append, List.map_singleton, sfStepsValid_append, b.valid]
    simp only [SF01Builder.lines] at hv
    simp only [sfStepsValid, hv, Bool.and_true]

private theorem sf01Push_len (b : SF01Builder) (s : SF01Step)
    (hv : s.toSFStep.isValid b.lines = true) :
    (b.push s hv).steps.length = b.steps.length + 1 := by
  simp [SF01Builder.push]

private theorem sf01Push_lines (b : SF01Builder) (s : SF01Step)
    (hv : s.toSFStep.isValid b.lines = true) :
    (b.push s hv).lines = b.lines ++ [s.toSFStep.formula b.lines] := by
  simp [SF01Builder.push, SF01Builder.lines, sfRun_append, sfRun]

private theorem sf01Push_getD_old (b : SF01Builder) (s : SF01Step)
    (hv : s.toSFStep.isValid b.lines = true) {k : Nat} (hk : k < b.steps.length) :
    (b.push s hv).lines.getD k PForm.bot = b.lines.getD k PForm.bot := by
  rw [sf01Push_lines, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (b.lines_length.symm ▸ hk)]

private theorem sf01Push_getD_new (b : SF01Builder) (s : SF01Step)
    (hv : s.toSFStep.isValid b.lines = true) :
    (b.push s hv).lines.getD b.steps.length PForm.bot = s.toSFStep.formula b.lines := by
  rw [sf01Push_lines, ← b.lines_length, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem sf01Push_linesSize (b : SF01Builder) (s : SF01Step)
    (hv : s.toSFStep.isValid b.lines = true) :
    (b.push s hv).linesSize = b.linesSize + (s.toSFStep.formula b.lines).formSize := by
  simp [SF01Builder.linesSize, sf01Push_lines, PForm.listFormSize]

private def SF01Builder.pushMP (b : SF01Builder) {A B : PForm} (iImp iAnt : Nat)
    (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp PForm.bot = A.imp B)
    (hg2 : b.lines.getD iAnt PForm.bot = A) : SF01Builder :=
  b.push (.mp iImp iAnt) (by
    have h1' : iImp < b.lines.length := b.lines_length.symm ▸ h1
    have h2' : iAnt < b.lines.length := b.lines_length.symm ▸ h2
    simp only [SF01Step.toSFStep, SFStep.isValid, hg1, hg2, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h1', h2'⟩, trivial⟩)

private theorem sf01PushMP_len (b : SF01Builder) {A B : PForm} (iImp iAnt : Nat)
    (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp PForm.bot = A.imp B) (hg2 : b.lines.getD iAnt PForm.bot = A) :
    (b.pushMP iImp iAnt h1 h2 hg1 hg2).steps.length = b.steps.length + 1 :=
  sf01Push_len _ _ _

private theorem sf01PushMP_old (b : SF01Builder) {A B : PForm} (iImp iAnt : Nat)
    (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp PForm.bot = A.imp B) (hg2 : b.lines.getD iAnt PForm.bot = A)
    {k : Nat} (hk : k < b.steps.length) :
    (b.pushMP iImp iAnt h1 h2 hg1 hg2).lines.getD k PForm.bot = b.lines.getD k PForm.bot :=
  sf01Push_getD_old _ _ _ hk

private theorem sf01PushMP_new (b : SF01Builder) {A B : PForm} (iImp iAnt : Nat)
    (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp PForm.bot = A.imp B) (hg2 : b.lines.getD iAnt PForm.bot = A) :
    (b.pushMP iImp iAnt h1 h2 hg1 hg2).lines.getD b.steps.length PForm.bot = B := by
  dsimp only [SF01Builder.pushMP]
  rw [sf01Push_getD_new]
  simp only [SF01Step.toSFStep, SFStep.formula, hg1]

private theorem sf01PushMP_linesSize (b : SF01Builder) {A B : PForm} (iImp iAnt : Nat)
    (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp PForm.bot = A.imp B) (hg2 : b.lines.getD iAnt PForm.bot = A) :
    (b.pushMP iImp iAnt h1 h2 hg1 hg2).linesSize = b.linesSize + B.formSize := by
  dsimp only [SF01Builder.pushMP]
  rw [sf01Push_linesSize]
  simp only [SF01Step.toSFStep, SFStep.formula, hg1]

private def SF01Builder.pushSubst01 (b : SF01Builder) (i v : Nat) (val : Bool)
    (hi : i < b.steps.length) : SF01Builder :=
  b.push (.subst01 i v val) (by
    have hi' : i < b.lines.length := b.lines_length.symm ▸ hi
    simp only [SF01Step.toSFStep, SFStep.isValid, decide_eq_true_eq]
    exact hi')

private theorem sf01PushSubst01_len (b : SF01Builder) (i v : Nat) (val : Bool)
    (hi : i < b.steps.length) :
    (b.pushSubst01 i v val hi).steps.length = b.steps.length + 1 :=
  sf01Push_len _ _ _

private theorem sf01PushSubst01_old (b : SF01Builder) (i v : Nat) (val : Bool)
    (hi : i < b.steps.length) {k : Nat} (hk : k < b.steps.length) :
    (b.pushSubst01 i v val hi).lines.getD k PForm.bot = b.lines.getD k PForm.bot :=
  sf01Push_getD_old _ _ _ hk

private theorem sf01PushSubst01_new (b : SF01Builder) (i v : Nat) (val : Bool)
    (hi : i < b.steps.length) :
    (b.pushSubst01 i v val hi).lines.getD b.steps.length PForm.bot =
      (b.lines.getD i PForm.bot).subst
        (fun w => if w = v then (if val then PForm.top else PForm.bot) else PForm.var w) := by
  dsimp only [SF01Builder.pushSubst01]
  rw [sf01Push_getD_new]; rfl

private theorem sf01PushSubst01_linesSize (b : SF01Builder) (i v : Nat) (val : Bool)
    (hi : i < b.steps.length) :
    (b.pushSubst01 i v val hi).linesSize =
      b.linesSize + ((b.lines.getD i PForm.bot).subst
        (fun w => if w = v then (if val then PForm.top else PForm.bot) else PForm.var w)).formSize := by
  dsimp only [SF01Builder.pushSubst01]
  rw [sf01Push_linesSize]; rfl

private def sf01PushFDerivMP (b : SF01Builder) {A B : PForm} {n1 n2 : Nat}
    (r1 : { b' : SF01Builder //
      b.steps.length < b'.steps.length ∧
      (∀ k < b.steps.length, b'.lines.getD k PForm.bot = b.lines.getD k PForm.bot) ∧
      b'.lines.getD (b'.steps.length - 1) PForm.bot = A.imp B ∧
      b'.linesSize = b.linesSize + n1 })
    (r2 : { b' : SF01Builder //
      r1.1.steps.length < b'.steps.length ∧
      (∀ k < r1.1.steps.length, b'.lines.getD k PForm.bot = r1.1.lines.getD k PForm.bot) ∧
      b'.lines.getD (b'.steps.length - 1) PForm.bot = A ∧
      b'.linesSize = r1.1.linesSize + n2 }) :
    { b' : SF01Builder //
      b.steps.length < b'.steps.length ∧
      (∀ k < b.steps.length, b'.lines.getD k PForm.bot = b.lines.getD k PForm.bot) ∧
      b'.lines.getD (b'.steps.length - 1) PForm.bot = B ∧
      b'.linesSize = b.linesSize + (n1 + n2 + B.formSize) } :=
  let b1 := r1.1
  let b2 := r2.1
  have hpos1 : 0 < b1.steps.length := by have := r1.2.1; dsimp only [b1]; omega
  have hi1_b1 : b1.steps.length - 1 < b1.steps.length := by omega
  have hi1_b2 : b1.steps.length - 1 < b2.steps.length := Nat.lt_trans hi1_b1 r2.2.1
  have hi2_b2 : b2.steps.length - 1 < b2.steps.length := by
    have := r2.2.1; dsimp only [b2, b1] at *; omega
  have hg1 : b2.lines.getD (b1.steps.length - 1) PForm.bot = A.imp B := by
    rw [r2.2.2.1 _ hi1_b1]; exact r1.2.2.2.1
  let b3 := b2.pushMP (b1.steps.length - 1) (b2.steps.length - 1) hi1_b2 hi2_b2 hg1 r2.2.2.2.1
  have hlen3 : b3.steps.length = b2.steps.length + 1 := sf01PushMP_len _ _ _ _ _ _ _
  ⟨b3, by have := r1.2.1; have := r2.2.1; dsimp only [b1, b2] at hlen3; omega,
    fun k hk => by
      have hk1 := Nat.lt_trans hk r1.2.1
      have hk2 := Nat.lt_trans hk1 r2.2.1
      rw [sf01PushMP_old _ _ _ _ _ _ _ hk2, r2.2.2.1 k hk1, r1.2.2.1 k hk],
    by
      rw [show b3.steps.length - 1 = b2.steps.length by omega]
      exact sf01PushMP_new _ _ _ _ _ _ _,
    by
      have hsz3 := sf01PushMP_linesSize b2 (b1.steps.length - 1) (b2.steps.length - 1)
        hi1_b2 hi2_b2 hg1 r2.2.2.2.1
      have hsz2 := r2.2.2.2.2
      have hsz1 := r1.2.2.2.2
      dsimp only [b3, b2, b1] at hsz3 hsz2 hsz1 ⊢
      omega⟩

private theorem sf01AxK_val (b : SF01Builder) (φ ψ : PForm) :
    (SF01Step.axK φ ψ).toSFStep.isValid b.lines = true := rfl

private theorem sf01AxS_val (b : SF01Builder) (φ ψ χ : PForm) :
    (SF01Step.axS φ ψ χ).toSFStep.isValid b.lines = true := rfl

private theorem sf01AxDN_val (b : SF01Builder) (φ : PForm) :
    (SF01Step.axDN φ).toSFStep.isValid b.lines = true := rfl

private def sf01PushFDeriv :
    (b : SF01Builder) → {φ : PForm} → (d : FDeriv [] φ) →
    { b' : SF01Builder //
      b.steps.length < b'.steps.length ∧
      (∀ k < b.steps.length, b'.lines.getD k PForm.bot = b.lines.getD k PForm.bot) ∧
      b'.lines.getD (b'.steps.length - 1) PForm.bot = φ ∧
      b'.linesSize = b.linesSize + d.treeSize }
  | _, _, .hyp _ _ hm => nomatch hm
  | b, _, .axK _ φ ψ =>
      let b' := b.push (.axK φ ψ) (sf01AxK_val b φ ψ)
      ⟨b', by dsimp only [b']; rw [sf01Push_len]; exact Nat.lt_succ_self _,
        fun k hk => sf01Push_getD_old _ _ _ hk,
        by
          have hlen := sf01Push_len b (.axK φ ψ) (sf01AxK_val b φ ψ)
          rw [show b'.steps.length - 1 = b.steps.length by dsimp only [b']; omega]
          exact sf01Push_getD_new _ _ _,
        by simpa [b', FDeriv.treeSize, SF01Step.toSFStep, SFStep.formula] using
          sf01Push_linesSize b (.axK φ ψ) (sf01AxK_val b φ ψ)⟩
  | b, _, .axS _ φ ψ χ =>
      let b' := b.push (.axS φ ψ χ) (sf01AxS_val b φ ψ χ)
      ⟨b', by dsimp only [b']; rw [sf01Push_len]; exact Nat.lt_succ_self _,
        fun k hk => sf01Push_getD_old _ _ _ hk,
        by
          have hlen := sf01Push_len b (.axS φ ψ χ) (sf01AxS_val b φ ψ χ)
          rw [show b'.steps.length - 1 = b.steps.length by dsimp only [b']; omega]
          exact sf01Push_getD_new _ _ _,
        by simpa [b', FDeriv.treeSize, SF01Step.toSFStep, SFStep.formula] using
          sf01Push_linesSize b (.axS φ ψ χ) (sf01AxS_val b φ ψ χ)⟩
  | b, _, .axDN _ φ =>
      let b' := b.push (.axDN φ) (sf01AxDN_val b φ)
      ⟨b', by dsimp only [b']; rw [sf01Push_len]; exact Nat.lt_succ_self _,
        fun k hk => sf01Push_getD_old _ _ _ hk,
        by
          have hlen := sf01Push_len b (.axDN φ) (sf01AxDN_val b φ)
          rw [show b'.steps.length - 1 = b.steps.length by dsimp only [b']; omega]
          exact sf01Push_getD_new _ _ _,
        by simpa [b', FDeriv.treeSize, PForm.neg, SF01Step.toSFStep, SFStep.formula] using
          sf01Push_linesSize b (.axDN φ) (sf01AxDN_val b φ)⟩
  | b, _, .mp d₁ d₂ =>
      let r1 := sf01PushFDeriv b d₁
      let r2 := sf01PushFDeriv r1.1 d₂
      sf01PushFDerivMP b r1 r2

/-! ### Exact Embedding of Closed `stdPFormRules` Proofs into `SF01Builder` -/

private def stdPFormStepToSF01 : GenFregeStep pformLang → SF01Step
  | .hyp _ => .axK PForm.bot PForm.bot
  | .rule idx ps σ =>
      match idx with
      | 0 => .axK (σ 0) (σ 1)
      | 1 => .axS (σ 0) (σ 1) (σ 2)
      | 2 => .axDN (σ 0)
      | 3 =>
          match ps with
          | [i0, i1] => .mp i0 i1
          | _ => .axK PForm.bot PForm.bot
      | _ => .axK PForm.bot PForm.bot

private theorem stdPFormStepsToSF01_spec :
    ∀ (ss : List (GenFregeStep pformLang)) (prev : List pformLang.Form),
      genFregeStepsValid [] stdPFormRules prev ss = true →
      sfStepsValid prev ((ss.map stdPFormStepToSF01).map SF01Step.toSFStep) = true ∧
      sfRun prev ((ss.map stdPFormStepToSF01).map SF01Step.toSFStep) =
        genFregeRun stdPFormRules prev ss
  | [], _, _ => ⟨rfl, rfl⟩
  | s :: ss, prev, hv => by
      simp only [genFregeStepsValid, Bool.and_eq_true] at hv
      have hsPair :
          ((stdPFormStepToSF01 s).toSFStep).isValid prev = true ∧
          ((stdPFormStepToSF01 s).toSFStep).formula prev = s.formula stdPFormRules := by
        cases s with
        | hyp φ =>
            have h0 := hv.1
            simp only [GenFregeStep.isValid, List.not_mem_nil, decide_false] at h0
            cases h0
        | rule idx ps σ =>
            have h0 := hv.1
            dsimp only [GenFregeStep.isValid] at h0
            rcases idx with _ | _ | _ | _ | idx
            · exact ⟨rfl, rfl⟩
            · exact ⟨rfl, rfl⟩
            · exact ⟨rfl, rfl⟩
            · have hr3 : stdPFormRules[3]'(by decide) =
                  { premises := [(PForm.var 0).imp (PForm.var 1), PForm.var 0],
                    concl := PForm.var 1 } := rfl
              simp only [show (3 : Nat) < stdPFormRules.length by decide, ↓reduceDIte, hr3,
                Bool.and_eq_true] at h0
              rcases h0 with ⟨hlen, hall⟩
              rcases ps with _ | ⟨i0, ps1⟩
              · cases hlen
              · rcases ps1 with _ | ⟨i1, ps2⟩
                · cases hlen
                · rcases ps2 with _ | ⟨_, _⟩
                  · simp only [List.zip, List.zipWith, List.all_cons, List.all_nil, Bool.and_true,
                      Bool.and_eq_true, pformLang, PForm.subst] at hall
                    have hi0 : i0 < prev.length := of_decide_eq_true hall.1.1
                    have hi1 : i1 < prev.length := of_decide_eq_true hall.2.1
                    let prevP : List PForm := prev
                    let s0 : PForm := σ 0
                    let s1 : PForm := σ 1
                    have hg0 : prevP.getD i0 PForm.bot = s0.imp s1 :=
                      of_decide_eq_true (show decide (prevP.getD i0 PForm.bot = s0.imp s1) = true from hall.1.2)
                    have hg1 : prevP.getD i1 PForm.bot = s0 :=
                      of_decide_eq_true (show decide (prevP.getD i1 PForm.bot = s0) = true from hall.2.2)
                    refine ⟨?_, ?_⟩
                    · change (decide (i0 < prevP.length) && decide (i1 < prevP.length) &&
                        match prevP.getD i0 PForm.bot with
                        | .imp φ _ => decide (prevP.getD i1 PForm.bot = φ)
                        | _ => false) = true
                      rw [hg0, hg1]
                      simp only [Bool.and_eq_true, decide_eq_true_eq]
                      exact ⟨⟨hi0, hi1⟩, trivial⟩
                    · change (match prevP.getD i0 PForm.bot with | .imp _ ψ => ψ | _ => PForm.bot) = _
                      rw [hg0]; rfl
                  · cases hlen
            · have hge : ¬ (idx + 4 < stdPFormRules.length) := by
                simp only [stdPFormRules, List.length_cons, List.length_nil]; omega
              simp only [hge, ↓reduceDIte] at h0; cases h0
      have ih := stdPFormStepsToSF01_spec ss (prev ++ [s.formula stdPFormRules]) hv.2
      simp only [List.map_cons, sfStepsValid, sfRun, Bool.and_eq_true, hsPair.2]
      exact ⟨⟨hsPair.1, ih.1⟩, ih.2⟩

/-- Convert any closed `stdPFormRules` derivation into an `SF01Builder` with identical lines. -/
def stdPFormToSF01Builder {goal : PForm} (π : GenFregeDeriv stdPFormRules [] goal) :
    { b : SF01Builder //
      b.steps.length = π.steps.length ∧
      b.lines = genFregeRun stdPFormRules [] π.steps ∧
      b.linesSize = π.proofSize } :=
  have hs := stdPFormStepsToSF01_spec π.steps [] π.valid
  ⟨{ steps := π.steps.map stdPFormStepToSF01, valid := hs.1 },
    by simp only [List.length_map], hs.2, by
      change PForm.listFormSize (sfRun [] ((π.steps.map stdPFormStepToSF01).map SF01Step.toSFStep)) =
        PForm.listFormSize (genFregeRun stdPFormRules [] π.steps)
      exact congrArg PForm.listFormSize hs.2⟩

/-! ### One-Pass Polynomial DAG Implication Wrapping (`dagWrapImp`) -/

private theorem formSize_getD_le_listFormSize (xs : List PForm) (k : Nat) (hk : k < xs.length) :
    (xs.getD k PForm.bot).formSize ≤ PForm.listFormSize xs := by
  induction xs generalizing k with
  | nil => cases hk
  | cons x xs ih =>
      cases k with
      | zero =>
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
            PForm.listFormSize, List.map_cons, List.sum_cons]
          exact Nat.le_add_right _ _
      | succ k' =>
          have hk' : k' < xs.length := Nat.lt_of_succ_lt_succ hk
          have h := ih k' hk'
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
            PForm.listFormSize, List.map_cons, List.sum_cons] at h ⊢
          omega

private theorem langListFormSize_pform_eq (xs : List pformLang.Form) :
    langListFormSize xs = PForm.listFormSize xs := rfl

private theorem pform_listFormSize_snoc (xs : List PForm) (x : PForm) :
    PForm.listFormSize (xs ++ [x]) = PForm.listFormSize xs + x.formSize := by
  simp only [PForm.listFormSize, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]

private theorem pform_listFormSize_le_run (prev : List pformLang.Form) :
    ∀ ss : List (GenFregeStep pformLang),
      PForm.listFormSize prev ≤ PForm.listFormSize (genFregeRun stdPFormRules prev ss)
  | [] => Nat.le_refl _
  | s :: ss => by
      let prevP : List PForm := prev
      let fP : PForm := s.formula stdPFormRules
      have h1 : PForm.listFormSize prevP ≤ PForm.listFormSize (prevP ++ [fP]) := by
        rw [pform_listFormSize_snoc prevP fP]
        exact Nat.le_add_right _ _
      exact Nat.le_trans h1 (pform_listFormSize_le_run _ ss)

private theorem pformPushMP_len {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) {A B : PForm} (iImp iAnt : Nat)
    (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp pformLang.botForm = A.imp B)
    (hg2 : b.lines.getD iAnt pformLang.botForm = A) :
    (b.pushMP iImp iAnt h1 h2 hg1 hg2).steps.length = b.steps.length + 1 := by
  simp only [GFBuilder.pushMP, GFBuilder.pushRule2, GFBuilder.push,
    List.length_append, List.length_singleton]

private theorem pformPushMP_old {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) {A B : PForm} (iImp iAnt : Nat)
    (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp pformLang.botForm = A.imp B)
    (hg2 : b.lines.getD iAnt pformLang.botForm = A) {k : Nat} (hk : k < b.steps.length) :
    (b.pushMP iImp iAnt h1 h2 hg1 hg2).lines.getD k pformLang.botForm =
      b.lines.getD k pformLang.botForm := by
  dsimp only [GFBuilder.pushMP, GFBuilder.pushRule2]
  exact b.push_getD_old _ _ hk

private def dagWrapImpPushLift (Γ hyps : List PForm) (S : Nat)
    (b : GFBuilder pformLang stdPFormRules hyps) {φ : PForm}
    (d₀ : FDeriv hyps φ) (htree : d₀.treeSize = φ.formSize) (hφS : φ.formSize ≤ S) :
    { b1 : GFBuilder pformLang stdPFormRules hyps //
      b.steps.length < b1.steps.length ∧
      (∀ k < b.steps.length, b1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm) ∧
      b1.lines.getD (b1.steps.length - 1) pformLang.botForm = PForm.wrapImp Γ φ ∧
      b1.linesSize ≤ b.linesSize + 76 * (PForm.listFormSize Γ + Γ.length + 1) *
        (PForm.listFormSize Γ + Γ.length + S + 2) } :=
  let d := fDeriv_wrapImp_lift hyps Γ d₀
  let b1 := b.pushFDeriv d
  ⟨b1, b.pushFDeriv_steps_gt d, fun k hk => b.pushFDeriv_getD_old d hk,
    b.pushFDeriv_getD_last d, by
      have hsz := fDeriv_wrapImp_lift_treeSize_le hyps Γ d₀
      rw [htree] at hsz
      rw [b.pushFDeriv_linesSize d]
      set W := PForm.listFormSize Γ + Γ.length
      have h1 : 6 * (W + 1) * (PForm.listFormSize Γ + φ.formSize + 1) ≤
          6 * (W + 1) * (W + S + 2) := Nat.mul_le_mul_left _ (by dsimp only [W]; omega)
      have h2 : φ.formSize ≤ 1 * (W + 1) * (W + S + 2) := by
        have := Nat.le_mul_of_pos_left (W + S + 2) (show 0 < 1 * (W + 1) by omega)
        omega
      have h3 : 6 * (W + 1) * (W + S + 2) + 1 * (W + 1) * (W + S + 2) =
          7 * (W + 1) * (W + S + 2) := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      have h4 : 7 * (W + 1) * (W + S + 2) ≤ 76 * (W + 1) * (W + S + 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      dsimp only [W, d] at hsz h1 h2 h3 h4 ⊢
      omega⟩

private def dagWrapImpStep (Γ hyps : List PForm) (S : Nat)
    (s : GenFregeStep pformLang) (prev : List pformLang.Form)
    (hv1 : s.isValid (Γ ++ hyps) stdPFormRules prev = true)
    (hPrevLe : PForm.listFormSize (prev ++ [s.formula stdPFormRules]) ≤ S)
    (b : GFBuilder pformLang stdPFormRules hyps)
    (idxMap : List Nat)
    (hinv : ∀ k < prev.length,
      idxMap.getD k 0 < b.steps.length ∧
      b.lines.getD (idxMap.getD k 0) pformLang.botForm =
        PForm.wrapImp Γ (prev.getD k pformLang.botForm)) :
    { b1 : GFBuilder pformLang stdPFormRules hyps //
      b.steps.length < b1.steps.length ∧
      (∀ k < b.steps.length, b1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm) ∧
      b1.lines.getD (b1.steps.length - 1) pformLang.botForm =
        PForm.wrapImp Γ (s.formula stdPFormRules) ∧
      b1.linesSize ≤ b.linesSize + 76 * (PForm.listFormSize Γ + Γ.length + 1) *
        (PForm.listFormSize Γ + Γ.length + S + 2) } := by
  have hPrevSplit : PForm.listFormSize (prev ++ [s.formula stdPFormRules]) =
      PForm.listFormSize prev + (s.formula stdPFormRules).formSize :=
    pform_listFormSize_snoc prev (s.formula stdPFormRules)
  have hFormLe : (s.formula stdPFormRules).formSize ≤ S := by omega
  have hPrevOnly : PForm.listFormSize prev ≤ S := by omega
  cases s with
  | hyp φ =>
      let φP : PForm := φ
      have hmem : φP ∈ Γ ++ hyps :=
        of_decide_eq_true (show decide (φP ∈ Γ ++ hyps) = true from hv1)
      if hG : φP ∈ Γ then
        let d := fDeriv_wrapImp_mem hyps Γ φP hG
        let b1 := b.pushFDeriv d
        have hsz := fDeriv_wrapImp_mem_treeSize_le hyps Γ φP hG
        have hφS : φP.formSize ≤ S := hFormLe
        refine ⟨b1, b.pushFDeriv_steps_gt d, fun k hk => b.pushFDeriv_getD_old d hk,
          b.pushFDeriv_getD_last d, ?_⟩
        rw [b.pushFDeriv_linesSize d]
        set W := PForm.listFormSize Γ + Γ.length
        have hmul : 72 * (W + 1) * (PForm.listFormSize Γ + φP.formSize + 1) ≤
            76 * (W + 1) * (W + S + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by dsimp only [W]; omega)
        dsimp only [W, d] at hsz hmul ⊢; omega
      else
        have hH : φP ∈ hyps := (List.mem_append.mp hmem).resolve_left hG
        exact dagWrapImpPushLift Γ hyps S b (.hyp hyps φP hH) rfl hFormLe
  | rule idx ps σ =>
      have h0 := hv1
      dsimp only [GenFregeStep.isValid] at h0
      rcases idx with _ | _ | _ | _ | idx
      · exact dagWrapImpPushLift Γ hyps S b (.axK hyps (σ 0) (σ 1)) rfl hFormLe
      · exact dagWrapImpPushLift Γ hyps S b (.axS hyps (σ 0) (σ 1) (σ 2)) rfl hFormLe
      · exact dagWrapImpPushLift Γ hyps S b (.axDN hyps (σ 0)) rfl hFormLe
      · have hr3 : stdPFormRules[3]'(by decide) =
            { premises := [(PForm.var 0).imp (PForm.var 1), PForm.var 0],
              concl := PForm.var 1 } := rfl
        simp only [show (3 : Nat) < stdPFormRules.length by decide, ↓reduceDIte, hr3,
          Bool.and_eq_true] at h0
        rcases h0 with ⟨hlen3, hall⟩
        rcases ps with _ | ⟨i0, ps1⟩
        · cases hlen3
        · rcases ps1 with _ | ⟨i1, ps2⟩
          · cases hlen3
          · rcases ps2 with _ | ⟨_, _⟩
            · simp only [List.zip, List.zipWith, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true, pformLang, PForm.subst] at hall
              have hi0 : i0 < prev.length := of_decide_eq_true hall.1.1
              have hi1 : i1 < prev.length := of_decide_eq_true hall.2.1
              let prevP : List PForm := prev
              let s0 : PForm := σ 0
              let s1 : PForm := σ 1
              have hg0 : prevP.getD i0 PForm.bot = s0.imp s1 :=
                of_decide_eq_true (show decide (prevP.getD i0 PForm.bot = s0.imp s1) = true from hall.1.2)
              have hg1 : prevP.getD i1 PForm.bot = s0 :=
                of_decide_eq_true (show decide (prevP.getD i1 PForm.bot = s0) = true from hall.2.2)
              have hPS : ((σ 0 : PForm).imp (σ 1)).formSize ≤ S := by
                have h1 := formSize_getD_le_listFormSize prevP i0 hi0
                rw [hg0] at h1
                exact Nat.le_trans h1 hPrevOnly
              have hPB : (σ 0 : PForm).formSize + (σ 1 : PForm).formSize ≤ S := by
                simp only [PForm.formSize] at hPS; omega
              let dS := fDeriv_wrapImp_mp_schema hyps Γ (σ 0) (σ 1)
              let b1 := b.pushFDeriv dS
              have hb1_gt := b.pushFDeriv_steps_gt dS
              have hmi0 := hinv i0 hi0
              have hmi1 := hinv i1 hi1
              have hmi0_b1 : idxMap.getD i0 0 < b1.steps.length := Nat.lt_trans hmi0.1 hb1_gt
              have hmi1_b1 : idxMap.getD i1 0 < b1.steps.length := Nat.lt_trans hmi1.1 hb1_gt
              have hg_i0_b1 : b1.lines.getD (idxMap.getD i0 0) pformLang.botForm =
                  PForm.wrapImp Γ ((σ 0 : PForm).imp (σ 1)) := by
                rw [b.pushFDeriv_getD_old dS hmi0.1, hmi0.2]; exact congrArg (PForm.wrapImp Γ) hg0
              let b2 := b1.pushMP (b1.steps.length - 1) (idxMap.getD i0 0)
                (by omega) hmi0_b1 (b.pushFDeriv_getD_last dS) hg_i0_b1
              have hb2len : b2.steps.length = b1.steps.length + 1 :=
                pformPushMP_len _ _ _ _ _ _ _
              have hg_i1_b2 : b2.lines.getD (idxMap.getD i1 0) pformLang.botForm =
                  PForm.wrapImp Γ (σ 0) :=
                (pformPushMP_old b1 (b1.steps.length - 1) (idxMap.getD i0 0)
                  (by omega) hmi0_b1 (b.pushFDeriv_getD_last dS) hg_i0_b1 hmi1_b1).trans
                  ((b.pushFDeriv_getD_old dS hmi1.1).trans
                    (hmi1.2.trans (congrArg (PForm.wrapImp Γ) hg1)))
              let b3 := b2.pushMP b1.steps.length (idxMap.getD i1 0)
                (by omega) (by omega)
                (b1.pushMP_getD_new _ _ _ _ _ _) hg_i1_b2
              have hb3len : b3.steps.length = b1.steps.length + 2 := by
                have h3 : b3.steps.length = b2.steps.length + 1 := pformPushMP_len _ _ _ _ _ _ _
                omega
              refine ⟨b3, by have := hb1_gt; dsimp only [b1] at hb3len; omega, fun k hk => ?_, ?_, ?_⟩
              · have hk1 : k < b1.steps.length := Nat.lt_trans hk hb1_gt
                have hk2 : k < b2.steps.length := by omega
                exact (pformPushMP_old b2 b1.steps.length (idxMap.getD i1 0)
                  (by omega) (by omega) (b1.pushMP_getD_new _ _ _ _ _ _) hg_i1_b2 hk2).trans
                  ((pformPushMP_old b1 (b1.steps.length - 1) (idxMap.getD i0 0)
                    (by omega) hmi0_b1 (b.pushFDeriv_getD_last dS) hg_i0_b1 hk1).trans
                    (b.pushFDeriv_getD_old dS hk))
              · rw [show b3.steps.length - 1 = b2.steps.length by omega]
                exact b2.pushMP_getD_new _ _ _ _ _ _
              · let W := PForm.listFormSize Γ + Γ.length
                have hsz3 := b2.pushMP_linesSize b1.steps.length (idxMap.getD i1 0)
                  (by omega) (by omega) (b1.pushMP_getD_new _ _ _ _ _ _) hg_i1_b2
                have hsz2 := b1.pushMP_linesSize (b1.steps.length - 1) (idxMap.getD i0 0)
                  (by omega) hmi0_b1 (b.pushFDeriv_getD_last dS) hg_i0_b1
                have hsz1 := b.pushFDeriv_linesSize dS
                have hds := fDeriv_wrapImp_mp_schema_treeSize_le hyps Γ s0 s1
                have hwf0 : (PForm.wrapImp Γ s0).formSize = W + s0.formSize := by
                  rw [PForm.formSize_wrapImp]; simp only [PForm.listFormSize, W]; omega
                have hwf2 : (PForm.wrapImp Γ s1).formSize = W + s1.formSize := by
                  rw [PForm.formSize_wrapImp]; simp only [PForm.listFormSize, W]; omega
                have hwf1 : ((PForm.wrapImp Γ s0).imp (PForm.wrapImp Γ s1)).formSize =
                    1 + (W + s0.formSize) + (W + s1.formSize) := by
                  simp only [PForm.formSize, hwf0, hwf2]
                have h1 : 72 * (W + 1) * (W + s0.formSize + s1.formSize + 2) ≤
                    72 * (W + 1) * (W + S + 2) := Nat.mul_le_mul_left _ (by dsimp only [s0, s1]; omega)
                have h2 : 1 + (W + s0.formSize) + (W + s1.formSize) +
                    (W + s1.formSize) ≤ 4 * (W + 1) * (W + S + 2) := by
                  have hpos := Nat.le_mul_of_pos_left (W + S + 2) (show 0 < W + 1 by omega)
                  have h4m : 4 * (W + 1) * (W + S + 2) = 4 * ((W + 1) * (W + S + 2)) :=
                    Nat.mul_assoc _ _ _
                  dsimp only [s0, s1] at hPB ⊢; omega
                have hsum : 72 * (W + 1) * (W + S + 2) + 4 * (W + 1) * (W + S + 2) =
                    76 * (W + 1) * (W + S + 2) := by
                  rw [← Nat.add_mul, ← Nat.add_mul]
                change b3.linesSize ≤ b.linesSize + 76 * (W + 1) * (W + S + 2)
                have hszTot : b3.linesSize =
                    b.linesSize + dS.treeSize +
                    ((PForm.wrapImp Γ s0).imp (PForm.wrapImp Γ s1)).formSize +
                    (PForm.wrapImp Γ s1).formSize := by
                  dsimp only [b3, b2, b1, s0, s1] at hsz3 hsz2 hsz1 ⊢; omega
                have hds' : dS.treeSize ≤ 72 * (W + 1) * (W + s0.formSize + s1.formSize + 2) := hds
                omega
            · cases hlen3
      · have hge : ¬ (idx + 4 < stdPFormRules.length) := by
          simp only [stdPFormRules, List.length_cons, List.length_nil]; omega
        simp only [hge, ↓reduceDIte] at h0; cases h0

private theorem dagWrapImpExtendInv (Γ hyps : List PForm) (prev : List pformLang.Form)
    (F : pformLang.Form) (b b1 : GFBuilder pformLang stdPFormRules hyps) (idxMap : List Nat)
    (hlen : idxMap.length = prev.length)
    (hinv : ∀ k < prev.length,
      idxMap.getD k 0 < b.steps.length ∧
      b.lines.getD (idxMap.getD k 0) pformLang.botForm =
        PForm.wrapImp Γ (prev.getD k pformLang.botForm))
    (hgt : b.steps.length < b1.steps.length)
    (hold : ∀ k < b.steps.length, b1.lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm)
    (hlast : b1.lines.getD (b1.steps.length - 1) pformLang.botForm = PForm.wrapImp Γ F) :
    ∀ k < (prev ++ [F]).length,
      (idxMap ++ [b1.steps.length - 1]).getD k 0 < b1.steps.length ∧
      b1.lines.getD ((idxMap ++ [b1.steps.length - 1]).getD k 0) pformLang.botForm =
        PForm.wrapImp Γ ((prev ++ [F]).getD k pformLang.botForm) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  rcases Decidable.em (k < prev.length) with hlt | hge
  · have hm := hinv k hlt
    have hgetI : (idxMap ++ [b1.steps.length - 1]).getD k 0 = idxMap.getD k 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen.symm ▸ hlt)]
    have hgetP : (prev ++ [F]).getD k pformLang.botForm = prev.getD k pformLang.botForm := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    rw [hgetI, hgetP]
    refine ⟨Nat.lt_trans hm.1 hgt, ?_⟩
    rw [hold _ hm.1, hm.2]
  · have heq : k = prev.length := by omega
    subst heq
    have hgetI : (idxMap ++ [b1.steps.length - 1]).getD prev.length 0 = b1.steps.length - 1 := by
      simp only [← hlen, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some]
    have hgetP : (prev ++ [F]).getD prev.length pformLang.botForm = F := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rw [hgetI, hgetP]
    exact ⟨by omega, hlast⟩

private def dagWrapImpCombine (Γ hyps : List PForm) (S : Nat)
    (s : GenFregeStep pformLang) (ss : List (GenFregeStep pformLang)) (prev : List pformLang.Form)
    (b b1 : GFBuilder pformLang stdPFormRules hyps)
    (hgt : b.steps.length < b1.steps.length)
    (hst : b1.linesSize ≤ b.linesSize + 76 * (PForm.listFormSize Γ + Γ.length + 1) *
      (PForm.listFormSize Γ + Γ.length + S + 2))
    (recRes : { r : GFBuilder pformLang stdPFormRules hyps × List Nat //
      b1.steps.length ≤ r.1.steps.length ∧
      r.2.length = (genFregeRun stdPFormRules (prev ++ [s.formula stdPFormRules]) ss).length ∧
      (∀ k < (genFregeRun stdPFormRules (prev ++ [s.formula stdPFormRules]) ss).length,
        r.2.getD k 0 < r.1.steps.length ∧
        r.1.lines.getD (r.2.getD k 0) pformLang.botForm =
          PForm.wrapImp Γ ((genFregeRun stdPFormRules (prev ++ [s.formula stdPFormRules]) ss).getD k
            pformLang.botForm)) ∧
      r.1.linesSize ≤
        b1.linesSize +
          ss.length * (76 * (PForm.listFormSize Γ + Γ.length + 1) *
            (PForm.listFormSize Γ + Γ.length + S + 2)) }) :
    { r : GFBuilder pformLang stdPFormRules hyps × List Nat //
      b.steps.length ≤ r.1.steps.length ∧
      r.2.length = (genFregeRun stdPFormRules prev (s :: ss)).length ∧
      (∀ k < (genFregeRun stdPFormRules prev (s :: ss)).length,
        r.2.getD k 0 < r.1.steps.length ∧
        r.1.lines.getD (r.2.getD k 0) pformLang.botForm =
          PForm.wrapImp Γ ((genFregeRun stdPFormRules prev (s :: ss)).getD k pformLang.botForm)) ∧
      r.1.linesSize ≤
        b.linesSize +
          (s :: ss).length * (76 * (PForm.listFormSize Γ + Γ.length + 1) *
            (PForm.listFormSize Γ + Γ.length + S + 2)) } :=
  ⟨recRes.1, Nat.le_trans (Nat.le_of_lt hgt) recRes.2.1, recRes.2.2.1, recRes.2.2.2.1, by
    have hrec := recRes.2.2.2.2
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hrec ⊢
    omega⟩

private def dagWrapImpLoop (Γ hyps : List PForm) (S : Nat) :
    (ss : List (GenFregeStep pformLang)) → (prev : List pformLang.Form) →
    genFregeStepsValid (Γ ++ hyps) stdPFormRules prev ss = true →
    PForm.listFormSize (genFregeRun stdPFormRules prev ss) ≤ S →
    (b : GFBuilder pformLang stdPFormRules hyps) →
    (idxMap : List Nat) →
    idxMap.length = prev.length →
    (∀ k < prev.length,
      idxMap.getD k 0 < b.steps.length ∧
      b.lines.getD (idxMap.getD k 0) pformLang.botForm =
        PForm.wrapImp Γ (prev.getD k pformLang.botForm)) →
    { r : GFBuilder pformLang stdPFormRules hyps × List Nat //
      b.steps.length ≤ r.1.steps.length ∧
      r.2.length = (genFregeRun stdPFormRules prev ss).length ∧
      (∀ k < (genFregeRun stdPFormRules prev ss).length,
        r.2.getD k 0 < r.1.steps.length ∧
        r.1.lines.getD (r.2.getD k 0) pformLang.botForm =
          PForm.wrapImp Γ ((genFregeRun stdPFormRules prev ss).getD k pformLang.botForm)) ∧
      r.1.linesSize ≤
        b.linesSize +
          ss.length * (76 * (PForm.listFormSize Γ + Γ.length + 1) *
            (PForm.listFormSize Γ + Γ.length + S + 2)) }
  | [], _, _, _, b, idxMap, hlen, hinv =>
      ⟨(b, idxMap), Nat.le_refl _, hlen, hinv, by simp⟩
  | s :: ss, prev, hv, hS, b, idxMap, hlen, hinv =>
      have hvSplit : s.isValid (Γ ++ hyps) stdPFormRules prev = true ∧
          genFregeStepsValid (Γ ++ hyps) stdPFormRules (prev ++ [s.formula stdPFormRules]) ss = true :=
        (Bool.and_eq_true _ _).mp hv
      have hPrevLe : PForm.listFormSize (prev ++ [s.formula stdPFormRules]) ≤ S :=
        Nat.le_trans (pform_listFormSize_le_run _ ss) hS
      let hstep := dagWrapImpStep Γ hyps S s prev hvSplit.1 hPrevLe b idxMap hinv
      let recRes := dagWrapImpLoop Γ hyps S ss (prev ++ [s.formula stdPFormRules]) hvSplit.2 hS
        hstep.1 (idxMap ++ [hstep.1.steps.length - 1])
        (by simp [hlen])
        (dagWrapImpExtendInv Γ hyps prev (s.formula stdPFormRules) b hstep.1 idxMap hlen hinv
          hstep.2.1 hstep.2.2.1 hstep.2.2.2.1)
      dagWrapImpCombine Γ hyps S s ss prev b hstep.1 hstep.2.1 hstep.2.2.2.2 recRes

/-- **One-Pass Polynomial DAG Implication Wrapping (`[propext, Quot.sound]`):**
discharges an entire hypothesis block `Γ` from a DAG `stdPFormRules` derivation in one linear pass
with polynomial formula-size `≤ π.proofLines * 121 * (W + 1) * (W + π.proofSize + 2)`. -/
def dagWrapImp (Γ hyps : List PForm) {goal : PForm}
    (π : GenFregeDeriv stdPFormRules (Γ ++ hyps) goal) :
    { π' : GenFregeDeriv stdPFormRules hyps (PForm.wrapImp Γ goal) //
      π'.proofSize ≤
        π.proofLines * (121 * (PForm.listFormSize Γ + Γ.length + 1) *
          (PForm.listFormSize Γ + Γ.length + π.proofSize + 2)) } :=
  let res := dagWrapImpLoop Γ hyps π.proofSize π.steps [] π.valid (Nat.le_refl _)
    (GFBuilder.empty pformLang stdPFormRules hyps) [] rfl (fun _ hk => by cases hk)
  have hrunLen : (genFregeRun stdPFormRules [] π.steps).length = π.steps.length := by
    rw [genFregeRun_length, List.length_nil, Nat.zero_add]
  have hpos : π.steps.length - 1 < (genFregeRun stdPFormRules [] π.steps).length := by
    have := List.length_pos_of_ne_nil π.nonempty; omega
  have hlastIdx := res.2.2.2.1 (π.steps.length - 1) hpos
  let bFinal := res.1.1
  let kGoal := res.1.2.getD (π.steps.length - 1) 0
  have hgoalLine : bFinal.lines.getD kGoal pformLang.botForm = PForm.wrapImp Γ goal := by
    rw [hlastIdx.2, π.last_eq]
  let bEnd := bFinal.pushFDeriv (fDeriv_id hyps (PForm.wrapImp Γ goal))
  have hbEnd_gt : bFinal.steps.length < bEnd.steps.length :=
    bFinal.pushFDeriv_steps_gt (fDeriv_id hyps (PForm.wrapImp Γ goal))
  have hIdLine : bEnd.lines.getD (bEnd.steps.length - 1) pformLang.botForm =
      (PForm.wrapImp Γ goal).imp (PForm.wrapImp Γ goal) :=
    bFinal.pushFDeriv_getD_last (fDeriv_id hyps (PForm.wrapImp Γ goal))
  have hGoalOld : bEnd.lines.getD kGoal pformLang.botForm = PForm.wrapImp Γ goal := by
    rw [bFinal.pushFDeriv_getD_old _ hlastIdx.1, hgoalLine]
  let bOut := bEnd.pushMP (bEnd.steps.length - 1) kGoal (by omega)
    (Nat.lt_trans hlastIdx.1 hbEnd_gt) hIdLine hGoalOld
  have hbOutLen : bOut.steps.length = bEnd.steps.length + 1 := pformPushMP_len _ _ _ _ _ _ _
  have hLastOut : bOut.lines.getD (bOut.steps.length - 1) pformLang.botForm = PForm.wrapImp Γ goal := by
    rw [show bOut.steps.length - 1 = bEnd.steps.length by omega]
    exact bEnd.pushMP_getD_new _ _ _ _ _ _
  ⟨bOut.toDeriv (List.ne_nil_of_length_pos (by omega)) hLastOut, by
    have hgoalSz : goal.formSize ≤ π.proofSize := by
      have h1 := formSize_getD_le_listFormSize (genFregeRun stdPFormRules [] π.steps)
        (π.steps.length - 1) hpos
      change ((genFregeRun stdPFormRules [] π.steps).getD (π.steps.length - 1) pformLang.botForm).formSize ≤
        π.proofSize at h1
      rw [π.last_eq] at h1; exact h1
    have hWgoal : (PForm.wrapImp Γ goal).formSize ≤
        PForm.listFormSize Γ + Γ.length + π.proofSize := by
      rw [PForm.formSize_wrapImp]; simp only [PForm.listFormSize]; omega
    have hOutSz : bOut.linesSize =
        bFinal.linesSize + (fDeriv_id hyps (PForm.wrapImp Γ goal)).treeSize +
          (PForm.wrapImp Γ goal).formSize := by
      have h1 := bEnd.pushMP_linesSize (bEnd.steps.length - 1) kGoal (by omega)
        (Nat.lt_trans hlastIdx.1 hbEnd_gt) hIdLine hGoalOld
      have h2 := bFinal.pushFDeriv_linesSize (fDeriv_id hyps (PForm.wrapImp Γ goal))
      dsimp only [bOut, bEnd] at h1 h2 ⊢; omega
    have hIdSz := fDeriv_id_treeSize_le hyps (PForm.wrapImp Γ goal)
    let W := PForm.listFormSize Γ + Γ.length
    let M := (W + 1) * (W + π.proofSize + 2)
    have hFinalSz : bFinal.linesSize ≤ π.proofLines * (76 * M) := by
      have hE : (GFBuilder.empty pformLang stdPFormRules hyps).linesSize = 0 := rfl
      have h76 : 76 * (W + 1) * (W + π.proofSize + 2) = 76 * M := Nat.mul_assoc 76 _ _
      exact Nat.le_trans res.2.2.2.2 (by
        rw [hE, Nat.zero_add, h76]
        exact Nat.le_refl _)
    have hAdd : (fDeriv_id hyps (PForm.wrapImp Γ goal)).treeSize +
        (PForm.wrapImp Γ goal).formSize ≤ 45 * M := by
      have h1 : W + π.proofSize + 2 ≤ M := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hLinesPos : 1 ≤ π.proofLines := List.length_pos_of_ne_nil π.nonempty
    have hAddScaled : 45 * M ≤ π.proofLines * (45 * M) := Nat.le_mul_of_pos_left _ hLinesPos
    have hComb : π.proofLines * (76 * M) + π.proofLines * (45 * M) =
        π.proofLines * (121 * M) := by
      rw [← Nat.mul_add, ← Nat.add_mul]
    change bOut.linesSize ≤ π.proofLines * (121 * (W + 1) * (W + π.proofSize + 2))
    rw [show 121 * (W + 1) * (W + π.proofSize + 2) = 121 * M by
      dsimp only [M]; rw [Nat.mul_assoc]]
    omega⟩

/-! ### Top-Down `0/1`-Substitution Elimination (Cook–Reckhow 1979 Theorem 4.10) -/

/-- Tiny direct Hilbert conjunction intro `A → B → (A ∧ B)` (no `fDeriv_complete`). -/
private def tinyAndIntro {Γ : List PForm} {A B : PForm}
    (dA : FDeriv Γ A) (dB : FDeriv Γ B) : FDeriv Γ (A.and B) :=
  let H := A.imp (B.imp PForm.bot)
  let hH : FDeriv (H :: Γ) H := .hyp (H :: Γ) H List.mem_cons_self
  let dA' : FDeriv (H :: Γ) A := dA.weaken (fun _ hx => List.mem_cons_of_mem _ hx)
  let dB' : FDeriv (H :: Γ) B := dB.weaken (fun _ hx => List.mem_cons_of_mem _ hx)
  fDeriv_deduction_cons H (.mp (.mp hH dA') dB')

/-- Closed Hilbert schema `((⊤ ↔ x₀) → x₁) → (x₀ → x₁)` (compact direct Hilbert proof). -/
private def elimTopSchema :
    FDeriv [] ((((PForm.top.iff (PForm.var 0)).imp (PForm.var 1))).imp ((PForm.var 0).imp (PForm.var 1))) :=
  let Γ := [PForm.var 0, (PForm.top.iff (PForm.var 0)).imp (PForm.var 1)]
  let h0 : FDeriv Γ (PForm.var 0) := .hyp Γ (PForm.var 0) List.mem_cons_self
  let h1 : FDeriv Γ ((PForm.top.iff (PForm.var 0)).imp (PForm.var 1)) :=
    .hyp Γ _ (List.mem_cons_of_mem _ List.mem_cons_self)
  let dFwd : FDeriv Γ (PForm.top.imp (PForm.var 0)) := .mp (.axK Γ (PForm.var 0) PForm.top) h0
  let dBwd : FDeriv Γ ((PForm.var 0).imp PForm.top) :=
    .mp (.axK Γ PForm.top (PForm.var 0)) (fDeriv_id Γ PForm.bot)
  let dX1 : FDeriv Γ (PForm.var 1) := .mp h1 (tinyAndIntro dFwd dBwd)
  fDeriv_deduction_cons _ (fDeriv_deduction_cons _ dX1)

/-- Closed Hilbert schema `((⊥ ↔ x₀) → x₁) → (¬x₀ → x₁)` (compact direct Hilbert proof). -/
private def elimBotSchema :
    FDeriv [] ((((PForm.bot.iff (PForm.var 0)).imp (PForm.var 1))).imp ((PForm.var 0).neg.imp (PForm.var 1))) :=
  let Γ := [(PForm.var 0).neg, (PForm.bot.iff (PForm.var 0)).imp (PForm.var 1)]
  let h0 : FDeriv Γ (PForm.var 0).neg := .hyp Γ _ List.mem_cons_self
  let h1 : FDeriv Γ ((PForm.bot.iff (PForm.var 0)).imp (PForm.var 1)) :=
    .hyp Γ _ (List.mem_cons_of_mem _ List.mem_cons_self)
  let dFwd : FDeriv Γ (PForm.bot.imp (PForm.var 0)) := fDeriv_efq Γ (PForm.var 0)
  let dX1 : FDeriv Γ (PForm.var 1) := .mp h1 (tinyAndIntro dFwd h0)
  fDeriv_deduction_cons _ (fDeriv_deduction_cons _ dX1)

/-- Closed Hilbert schema `(x₀ → x₁) → (¬x₀ → x₁) → x₁` (compact direct Hilbert proof). -/
private def caseSplitSchemaClosed :
    FDeriv [] (((PForm.var 0).imp (PForm.var 1)).imp (((PForm.var 0).neg.imp (PForm.var 1)).imp (PForm.var 1))) :=
  let A := PForm.var 0
  let B := PForm.var 1
  let Γ := [A.neg.imp B, A.imp B]
  let Γ' := B.neg :: Γ
  let hnb : FDeriv Γ' (B.imp PForm.bot) := .hyp Γ' _ List.mem_cons_self
  let h2 : FDeriv Γ' (A.neg.imp B) := .hyp Γ' _ (List.mem_cons_of_mem _ List.mem_cons_self)
  let h1 : FDeriv Γ' (A.imp B) :=
    .hyp Γ' _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let dNA : FDeriv Γ' A.neg := fDeriv_comp hnb h1
  let dBot : FDeriv Γ' PForm.bot := .mp hnb (.mp h2 dNA)
  let dB : FDeriv Γ B := .mp (.axDN Γ B) (fDeriv_deduction_cons B.neg dBot)
  fDeriv_deduction_cons _ (fDeriv_deduction_cons _ dB)

/-- Constant per-step size multiplier for `0/1`-substitution extension elimination. -/
def cr410ElimStepConst : Nat :=
  elimTopSchema.treeSize + elimBotSchema.treeSize + caseSplitSchemaClosed.treeSize + 32

private theorem occursIn_false_of_maxVarSucc_le {φ : PForm} {v : Nat} (h : φ.maxVarSucc ≤ v) :
    φ.occursIn v = false := by
  rcases Decidable.em (φ.occursIn v = true) with ht | hf
  · have hlt := PForm.lt_maxVarSucc_of_occursIn ht; omega
  · exact Bool.eq_false_iff.mpr hf

private theorem pefExtHyps_reverse_snoc (base : Nat) (init : List PForm) (D : PForm) :
    (pefExtHyps base (init ++ [D])).reverse =
      ((PForm.var (base + init.length)).iff D) :: (pefExtHyps base init).reverse := by
  rw [pefExtHyps_append, pefExtHyps, pefExtHyps, List.reverse_append, List.reverse_singleton,
    List.singleton_append]

private theorem maxVarSucc_pefExtHyps_le (base : Nat) (defs : List PForm)
    (hvalid : pefExtValid base defs) :
    ∀ h ∈ pefExtHyps base defs, h.maxVarSucc ≤ base + defs.length := by
  induction defs generalizing base with
  | nil => intro _ hm; cases hm
  | cons D rest ih =>
      rcases hvalid with ⟨hD, hrest⟩
      intro h hm
      simp only [pefExtHyps, List.mem_cons] at hm
      rcases hm with rfl | hmem
      · have hiff : ∀ A B : PForm, (A.iff B).maxVarSucc = max A.maxVarSucc B.maxVarSucc := by
          intro A B
          simp only [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc]
          omega
        rw [hiff, PForm.maxVarSucc]
        simp only [List.length_cons]; omega
      · have h1 := ih (base + 1) hrest h hmem
        simp only [List.length_cons] at h1 ⊢; omega

private theorem maxVarSucc_wrapImp_le (Γ : List PForm) (goal : PForm) (N : Nat)
    (hΓ : ∀ h ∈ Γ, h.maxVarSucc ≤ N) (hgoal : goal.maxVarSucc ≤ N) :
    (PForm.wrapImp Γ goal).maxVarSucc ≤ N := by
  induction Γ with
  | nil => exact hgoal
  | cons H rest ih =>
      simp only [PForm.wrapImp_cons, PForm.maxVarSucc, Nat.max_le]
      exact ⟨hΓ H List.mem_cons_self, ih (fun h hm => hΓ h (List.mem_cons_of_mem _ hm))⟩

private theorem listFormSize_reverse (xs : List PForm) :
    PForm.listFormSize xs.reverse = PForm.listFormSize xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.reverse_cons, PForm.listFormSize, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, List.map_cons, List.sum_cons,
        List.map_nil, List.sum_nil] at ih ⊢
      omega

private def elimOneExtVarCore
    (dTopS : FDeriv [] ((((PForm.top.iff (PForm.var 0)).imp (PForm.var 1))).imp ((PForm.var 0).imp (PForm.var 1))))
    (dBotS : FDeriv [] ((((PForm.bot.iff (PForm.var 0)).imp (PForm.var 1))).imp ((PForm.var 0).neg.imp (PForm.var 1))))
    (dCSS : FDeriv [] (((PForm.var 0).imp (PForm.var 1)).imp (((PForm.var 0).neg.imp (PForm.var 1)).imp (PForm.var 1))))
    (b : SF01Builder) (v : Nat) (D B : PForm)
    (hD : D.occursIn v = false) (hB : B.occursIn v = false)
    (hpos : 0 < b.steps.length)
    (hlast : b.lines.getD (b.steps.length - 1) PForm.bot = ((PForm.var v).iff D).imp B) :
    { b' : SF01Builder //
      b.steps.length < b'.steps.length ∧
      b'.lines.getD (b'.steps.length - 1) PForm.bot = B ∧
      b'.linesSize ≤ b.linesSize +
        (dTopS.treeSize + dBotS.treeSize + dCSS.treeSize + 32) * (D.formSize + B.formSize) } :=
  let i0 := b.steps.length - 1
  have hi0 : i0 < b.steps.length := by dsimp only [i0]; omega
  let σDB : Nat → PForm := fun w => if w = 0 then D else B
  have hσDB_le : ∀ w, (σDB w).formSize ≤ D.formSize + B.formSize := fun w => by
    dsimp only [σDB]; split <;> omega
  have hMpos : 1 ≤ D.formSize + B.formSize := by have := PForm.formSize_pos D; omega
  -- Step 1: substitute v := ⊤
  let b1 := b.pushSubst01 i0 v true hi0
  have hb1len : b1.steps.length = b.steps.length + 1 := sf01PushSubst01_len _ _ _ _ _
  have hb1last : b1.lines.getD b.steps.length PForm.bot = (PForm.top.iff D).imp B := by
    dsimp only [b1]; rw [sf01PushSubst01_new, hlast]
    simp only [PForm.subst, PForm.subst_single_iff, ↓reduceIte,
      PForm.subst_single_unused PForm.top hD, PForm.subst_single_unused PForm.top hB]
  -- Step 2: apply dTopS to derive D → B
  let dTop : FDeriv [] (((PForm.top.iff D).imp B).imp (D.imp B)) := dTopS.subst σDB
  let rTop := sf01PushFDeriv b1 dTop
  let b2 := rTop.1
  have hb2_gt : b1.steps.length < b2.steps.length := rTop.2.1
  have hb1_in_b2 : b.steps.length < b2.steps.length := by omega
  have hb2_old1 : b2.lines.getD b.steps.length PForm.bot = (PForm.top.iff D).imp B := by
    rw [rTop.2.2.1 b.steps.length (by omega), hb1last]
  let b3 := b2.pushMP (b2.steps.length - 1) b.steps.length (by omega) hb1_in_b2 rTop.2.2.2.1 hb2_old1
  have hb3len : b3.steps.length = b2.steps.length + 1 := sf01PushMP_len _ _ _ _ _ _ _
  have hb3_iD : b3.lines.getD b2.steps.length PForm.bot = D.imp B := sf01PushMP_new _ _ _ _ _ _ _
  -- Step 3: substitute v := ⊥ on original line i0
  have hi0_b3 : i0 < b3.steps.length := by omega
  have hb3_i0 : b3.lines.getD i0 PForm.bot = ((PForm.var v).iff D).imp B := by
    dsimp only [b3]; rw [sf01PushMP_old _ _ _ _ _ _ _ (by omega)]
    rw [rTop.2.2.1 i0 (by omega)]
    dsimp only [b1]; rw [sf01PushSubst01_old _ _ _ _ _ hi0, hlast]
  let b4 := b3.pushSubst01 i0 v false hi0_b3
  have hb4len : b4.steps.length = b3.steps.length + 1 := sf01PushSubst01_len _ _ _ _ _
  have hb4last : b4.lines.getD b3.steps.length PForm.bot = (PForm.bot.iff D).imp B := by
    dsimp only [b4]; rw [sf01PushSubst01_new, hb3_i0]
    simp only [PForm.subst, PForm.subst_single_iff, ↓reduceIte, Bool.false_eq_true,
      PForm.subst_single_unused PForm.bot hD, PForm.subst_single_unused PForm.bot hB]
  -- Step 4: apply dBotS to derive ¬D → B
  let dBot : FDeriv [] (((PForm.bot.iff D).imp B).imp (D.neg.imp B)) := dBotS.subst σDB
  let rBot := sf01PushFDeriv b4 dBot
  let b5 := rBot.1
  have hb5_gt : b4.steps.length < b5.steps.length := rBot.2.1
  have hb5_old4 : b5.lines.getD b3.steps.length PForm.bot = (PForm.bot.iff D).imp B := by
    rw [rBot.2.2.1 b3.steps.length (by omega), hb4last]
  let b6 := b5.pushMP (b5.steps.length - 1) b3.steps.length (by omega) (by omega) rBot.2.2.2.1 hb5_old4
  have hb6len : b6.steps.length = b5.steps.length + 1 := sf01PushMP_len _ _ _ _ _ _ _
  have hb6_iND : b6.lines.getD b5.steps.length PForm.bot = D.neg.imp B := sf01PushMP_new _ _ _ _ _ _ _
  -- Step 5: apply dCSS to derive B
  let dCS : FDeriv [] ((D.imp B).imp ((D.neg.imp B).imp B)) := dCSS.subst σDB
  let rCS := sf01PushFDeriv b6 dCS
  let b7 := rCS.1
  have hb7_gt : b6.steps.length < b7.steps.length := rCS.2.1
  have hb7_iD : b7.lines.getD b2.steps.length PForm.bot = D.imp B := by
    rw [rCS.2.2.1 b2.steps.length (by omega)]
    dsimp only [b6]; rw [sf01PushMP_old _ _ _ _ _ _ _ (by omega)]
    rw [rBot.2.2.1 b2.steps.length (by omega)]
    dsimp only [b4]; rw [sf01PushSubst01_old _ _ _ _ _ (by omega), hb3_iD]
  let b8 := b7.pushMP (b7.steps.length - 1) b2.steps.length (by omega) (by omega) rCS.2.2.2.1 hb7_iD
  have hb8len : b8.steps.length = b7.steps.length + 1 := sf01PushMP_len _ _ _ _ _ _ _
  have hb8_iND : b8.lines.getD b5.steps.length PForm.bot = D.neg.imp B := by
    dsimp only [b8]; rw [sf01PushMP_old _ _ _ _ _ _ _ (by omega)]
    rw [rCS.2.2.1 b5.steps.length (by omega), hb6_iND]
  let b9 := b8.pushMP b7.steps.length b5.steps.length (by omega) (by omega)
    (sf01PushMP_new _ _ _ _ _ _ _) hb8_iND
  have hb9len : b9.steps.length = b8.steps.length + 1 := sf01PushMP_len _ _ _ _ _ _ _
  ⟨b9, by omega, by
    rw [show b9.steps.length - 1 = b8.steps.length by omega]
    exact sf01PushMP_new _ _ _ _ _ _ _, by
    have hs1 : b1.linesSize = b.linesSize + ((PForm.top.iff D).imp B).formSize := by
      have h := sf01PushSubst01_linesSize b i0 v true hi0
      rw [hlast] at h
      simpa only [PForm.subst, PForm.subst_single_iff, ↓reduceIte,
        PForm.subst_single_unused PForm.top hD, PForm.subst_single_unused PForm.top hB] using h
    have hs2 : b2.linesSize = b1.linesSize + dTop.treeSize := rTop.2.2.2.2
    have hs3 : b3.linesSize = b2.linesSize + (D.imp B).formSize := sf01PushMP_linesSize _ _ _ _ _ _ _
    have hs4 : b4.linesSize = b3.linesSize + ((PForm.bot.iff D).imp B).formSize := by
      have h := sf01PushSubst01_linesSize b3 i0 v false hi0_b3
      rw [hb3_i0] at h
      simpa only [PForm.subst, PForm.subst_single_iff, ↓reduceIte, Bool.false_eq_true,
        PForm.subst_single_unused PForm.bot hD, PForm.subst_single_unused PForm.bot hB] using h
    have hs5 : b5.linesSize = b4.linesSize + dBot.treeSize := rBot.2.2.2.2
    have hs6 : b6.linesSize = b5.linesSize + (D.neg.imp B).formSize := sf01PushMP_linesSize _ _ _ _ _ _ _
    have hs7 : b7.linesSize = b6.linesSize + dCS.treeSize := rCS.2.2.2.2
    have hs8 : b8.linesSize = b7.linesSize + ((D.neg.imp B).imp B).formSize := sf01PushMP_linesSize _ _ _ _ _ _ _
    have hs9 : b9.linesSize = b8.linesSize + B.formSize := sf01PushMP_linesSize _ _ _ _ _ _ _
    have ht1 : dTop.treeSize ≤ dTopS.treeSize * (D.formSize + B.formSize) :=
      FDeriv.treeSize_subst_le σDB dTopS (D.formSize + B.formSize) hMpos hσDB_le
    have ht2 : dBot.treeSize ≤ dBotS.treeSize * (D.formSize + B.formSize) :=
      FDeriv.treeSize_subst_le σDB dBotS (D.formSize + B.formSize) hMpos hσDB_le
    have ht3 : dCS.treeSize ≤ dCSS.treeSize * (D.formSize + B.formSize) :=
      FDeriv.treeSize_subst_le σDB dCSS (D.formSize + B.formSize) hMpos hσDB_le
    have hfTop : ((PForm.top.iff D).imp B).formSize = 2 * D.formSize + B.formSize + 14 := by
      simp only [PForm.iff, PForm.and, PForm.neg, PForm.top, PForm.formSize]; omega
    have hfBot : ((PForm.bot.iff D).imp B).formSize = 2 * D.formSize + B.formSize + 10 := by
      simp only [PForm.iff, PForm.and, PForm.neg, PForm.formSize]; omega
    have hfRest : (D.imp B).formSize + (D.neg.imp B).formSize +
        ((D.neg.imp B).imp B).formSize + B.formSize = 3 * D.formSize + 5 * B.formSize + 8 := by
      simp only [PForm.neg, PForm.formSize]; omega
    have hDpos := PForm.formSize_pos D
    have hBpos := PForm.formSize_pos B
    have h32 : 7 * D.formSize + 7 * B.formSize + 32 ≤ 32 * (D.formSize + B.formSize) := by omega
    have hsumAll : b9.linesSize ≤
        b.linesSize +
          (dTopS.treeSize * (D.formSize + B.formSize) +
           dBotS.treeSize * (D.formSize + B.formSize) +
           dCSS.treeSize * (D.formSize + B.formSize) +
           32 * (D.formSize + B.formSize)) := by
      have htot : b9.linesSize =
          b.linesSize + ((PForm.top.iff D).imp B).formSize + dTop.treeSize + (D.imp B).formSize +
          ((PForm.bot.iff D).imp B).formSize + dBot.treeSize + (D.neg.imp B).formSize +
          dCS.treeSize + ((D.neg.imp B).imp B).formSize + B.formSize := by omega
      omega
    have hfac : dTopS.treeSize * (D.formSize + B.formSize) +
        dBotS.treeSize * (D.formSize + B.formSize) +
        dCSS.treeSize * (D.formSize + B.formSize) +
        32 * (D.formSize + B.formSize) =
        (dTopS.treeSize + dBotS.treeSize + dCSS.treeSize + 32) * (D.formSize + B.formSize) := by
      simp only [Nat.add_mul]
    rw [hfac] at hsumAll
    exact hsumAll⟩

private def elimOneExtVar (b : SF01Builder) (v : Nat) (D B : PForm)
    (hD : D.occursIn v = false) (hB : B.occursIn v = false)
    (hpos : 0 < b.steps.length)
    (hlast : b.lines.getD (b.steps.length - 1) PForm.bot = ((PForm.var v).iff D).imp B) :
    { b' : SF01Builder //
      b.steps.length < b'.steps.length ∧
      b'.lines.getD (b'.steps.length - 1) PForm.bot = B ∧
      b'.linesSize ≤ b.linesSize + cr410ElimStepConst * (D.formSize + B.formSize) } :=
  elimOneExtVarCore elimTopSchema elimBotSchema caseSplitSchemaClosed b v D B hD hB hpos hlast

private def elimExtLoop (base : Nat) (goal : PForm) (hgoal : goal.maxVarSucc ≤ base)
    (W : Nat) :
    (defs : List PForm) → pefExtValid base defs →
    PForm.listFormSize (pefExtHyps base defs) + defs.length + goal.formSize ≤ W →
    (b : SF01Builder) → 0 < b.steps.length →
    b.lines.getD (b.steps.length - 1) PForm.bot = PForm.wrapImp (pefExtHyps base defs).reverse goal →
    { b' : SF01Builder //
      b.steps.length ≤ b'.steps.length ∧
      b'.lines.getD (b'.steps.length - 1) PForm.bot = goal ∧
      b'.linesSize ≤ b.linesSize + defs.length * (cr410ElimStepConst * W) } := fun defs =>
  List.reverseRecOn defs
    (fun _ _ b _ hlast => ⟨b, Nat.le_refl _, hlast, by simp⟩)
    (fun init D ih hvalid hW b hpos hlast => by
      have hvSplit := (pefExtValid_append base init [D]).mp hvalid
      have hvInit : pefExtValid base init := hvSplit.1
      have hDmax : D.maxVarSucc ≤ base + init.length := hvSplit.2.1
      have hrev := pefExtHyps_reverse_snoc base init D
      rw [hrev, PForm.wrapImp_cons] at hlast
      let v := base + init.length
      let B := PForm.wrapImp (pefExtHyps base init).reverse goal
      have hDv : D.occursIn v = false := occursIn_false_of_maxVarSucc_le hDmax
      have hBmax : B.maxVarSucc ≤ v := by
        apply maxVarSucc_wrapImp_le _ _ v
        · intro h hm
          exact maxVarSucc_pefExtHyps_le base init hvInit h (List.mem_reverse.mp hm)
        · exact Nat.le_trans hgoal (Nat.le_add_right base init.length)
      have hBv : B.occursIn v = false := occursIn_false_of_maxVarSucc_le hBmax
      have hStep := elimOneExtVar b v D B hDv hBv hpos hlast
      have hExtApp : PForm.listFormSize (pefExtHyps base (init ++ [D])) =
          PForm.listFormSize (pefExtHyps base init) + ((PForm.var v).iff D).formSize := by
        rw [pefExtHyps_append, pefExtHyps, pefExtHyps]
        simp only [PForm.listFormSize, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
        rfl
      have hDB_le_W : D.formSize + B.formSize ≤ W := by
        have hBs : B.formSize =
            init.length + PForm.listFormSize (pefExtHyps base init) + goal.formSize := by
          dsimp only [B]
          rw [PForm.formSize_wrapImp, List.length_reverse, pefExtHyps_length]
          have hr := listFormSize_reverse (pefExtHyps base init)
          simp only [PForm.listFormSize] at hr ⊢; rw [hr]
        have hIffD : D.formSize ≤ ((PForm.var v).iff D).formSize := by
          simp only [PForm.iff, PForm.and, PForm.neg, PForm.formSize]; omega
        rw [hExtApp, List.length_append, List.length_singleton] at hW
        omega
      have hWinit : PForm.listFormSize (pefExtHyps base init) + init.length + goal.formSize ≤ W := by
        rw [hExtApp, List.length_append, List.length_singleton] at hW
        omega
      let recRes := ih hvInit hWinit hStep.1 (by have := hStep.2.1; omega) hStep.2.2.1
      refine ⟨recRes.1, Nat.le_trans (Nat.le_of_lt hStep.2.1) recRes.2.1, recRes.2.2.1, ?_⟩
      have h1 := hStep.2.2.2
      have h2 := recRes.2.2.2
      have hmul : cr410ElimStepConst * (D.formSize + B.formSize) ≤ cr410ElimStepConst * W :=
        Nat.mul_le_mul_left _ hDB_le_W
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul] at h2 ⊢
      omega)

/-- Explicit polynomial size constant for Cook–Reckhow Theorem 4.10 (`EF ≤_p SF₀₁ ≤_p SF`). -/
def cookReckhowEFToSFConst : Nat :=
  726 + 3 * cr410ElimStepConst

private def efToSF01WithBound {goal : PForm} (π : PEFDeriv [] goal) :
    { π' : SF01Deriv goal // π'.proofSize ≤ cookReckhowEFToSFConst * (π.proofSize + 1) ^ 3 } :=
  let extRev := (pefExtHyps π.base π.defs).reverse
  have hweaken : genFregeStepsValid (extRev ++ []) stdPFormRules [] π.proof.steps = true :=
    genFregeStepsValid_weaken_hyps stdPFormRules
      (fun h hm => by
        have hm' : (h : PForm) ∈ pefExtHyps π.base π.defs := by
          rcases List.mem_append.mp hm with h1 | h2
          · exact h1
          · cases h2
        exact List.mem_append_left [] (List.mem_reverse.mpr hm'))
      [] π.proof.steps π.proof.valid
  let π_rev : GenFregeDeriv stdPFormRules (extRev ++ []) goal :=
    { steps := π.proof.steps, valid := hweaken, nonempty := π.proof.nonempty, last_eq := π.proof.last_eq }
  let dWrap := dagWrapImp extRev [] π_rev
  let b0 := stdPFormToSF01Builder dWrap.1
  have hpos0 : 0 < b0.1.steps.length := by
    rw [b0.2.1]; exact List.length_pos_of_ne_nil dWrap.1.nonempty
  have hlast0 : b0.1.lines.getD (b0.1.steps.length - 1) PForm.bot = PForm.wrapImp extRev goal := by
    rw [b0.2.1, b0.2.2.1]; exact dWrap.1.last_eq
  let W := PForm.listFormSize (pefExtHyps π.base π.defs) + π.defs.length + goal.formSize
  let res := elimExtLoop π.base goal π.goal_lt W π.defs π.extValid (Nat.le_refl _) b0.1 hpos0 hlast0
  ⟨{ steps := res.1.steps
     valid := res.1.valid
     nonempty := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le hpos0 res.2.1)
     last_eq := res.2.2.1 }, by
    change res.1.linesSize ≤ cookReckhowEFToSFConst * (π.proofSize + 1) ^ 3
    set S := π.proofSize
    have hExtLe : PForm.listFormSize (pefExtHyps π.base π.defs) ≤ S := Nat.le_add_right _ _
    have hPrfLe : π.proof.proofSize ≤ S := Nat.le_add_left _ _
    have hDefsLen : π.defs.length ≤ PForm.listFormSize (pefExtHyps π.base π.defs) := by
      rw [← pefExtHyps_length π.base π.defs]; exact list_length_le_listFormSize _
    have hGoalLe : goal.formSize ≤ π.proof.proofSize := by
      have hrunLen : (genFregeRun stdPFormRules [] π.proof.steps).length = π.proof.steps.length := by
        rw [genFregeRun_length, List.length_nil, Nat.zero_add]
      have hpos : π.proof.steps.length - 1 < (genFregeRun stdPFormRules [] π.proof.steps).length := by
        have := List.length_pos_of_ne_nil π.proof.nonempty; omega
      have h1 := formSize_getD_le_listFormSize (genFregeRun stdPFormRules [] π.proof.steps)
        (π.proof.steps.length - 1) hpos
      change ((genFregeRun stdPFormRules [] π.proof.steps).getD (π.proof.steps.length - 1) pformLang.botForm).formSize ≤
        π.proof.proofSize at h1
      rw [π.proof.last_eq] at h1; exact h1
    have hWle : W ≤ 3 * S := by dsimp only [W]; omega
    have hRevSz : PForm.listFormSize extRev + extRev.length ≤ 2 * S := by
      dsimp only [extRev]
      rw [listFormSize_reverse, List.length_reverse, pefExtHyps_length]; omega
    have hLinesLe : π_rev.proofLines ≤ S :=
      Nat.le_trans π.proof.proofLines_le_proofSize hPrfLe
    have hWrapBound : b0.1.linesSize ≤ 726 * (S + 1) ^ 3 := by
      have h0 := b0.2.2.2
      have h1 : dWrap.1.proofSize ≤
          π_rev.proofLines * (121 * (PForm.listFormSize extRev + extRev.length + 1) *
            (PForm.listFormSize extRev + extRev.length + π.proof.proofSize + 2)) := dWrap.2
      have hf1 : PForm.listFormSize extRev + extRev.length + 1 ≤ 2 * (S + 1) := by omega
      have hf2 : PForm.listFormSize extRev + extRev.length + π.proof.proofSize + 2 ≤ 3 * (S + 1) := by
        omega
      have hf0 : π_rev.proofLines ≤ S + 1 := by omega
      have hprod1 : 121 * (PForm.listFormSize extRev + extRev.length + 1) *
          (PForm.listFormSize extRev + extRev.length + π.proof.proofSize + 2) ≤
          121 * (2 * (S + 1)) * (3 * (S + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 121 hf1) hf2
      have hprod2 : π_rev.proofLines *
          (121 * (PForm.listFormSize extRev + extRev.length + 1) *
            (PForm.listFormSize extRev + extRev.length + π.proof.proofSize + 2)) ≤
          (S + 1) * (121 * (2 * (S + 1)) * (3 * (S + 1))) :=
        Nat.mul_le_mul hf0 hprod1
      have halg : (S + 1) * (121 * (2 * (S + 1)) * (3 * (S + 1))) = 726 * (S + 1) ^ 3 := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
        simp only [Nat.mul_assoc]
        rw [Nat.mul_left_comm (S + 1) 121, Nat.mul_left_comm (S + 1) 2,
          Nat.mul_left_comm (S + 1) 3, Nat.mul_left_comm (S + 1) 3,
          ← Nat.mul_assoc 121 2, ← Nat.mul_assoc (121 * 2) 3]
      exact Nat.le_trans (Nat.le_of_eq h0) (Nat.le_trans h1 (Nat.le_trans hprod2 (Nat.le_of_eq halg)))
    have hElimBound : π.defs.length * (cr410ElimStepConst * W) ≤
        (3 * cr410ElimStepConst) * (S + 1) ^ 3 := by
      have h1 : π.defs.length ≤ S + 1 := by omega
      have h2 : cr410ElimStepConst * W ≤ cr410ElimStepConst * (3 * (S + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : π.defs.length * (cr410ElimStepConst * W) ≤
          (S + 1) * (cr410ElimStepConst * (3 * (S + 1))) :=
        Nat.mul_le_mul h1 h2
      have h4 : (S + 1) * (cr410ElimStepConst * (3 * (S + 1))) ≤
          (S + 1) * ((S + 1) * (cr410ElimStepConst * (3 * (S + 1)))) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have halg : (S + 1) * ((S + 1) * (cr410ElimStepConst * (3 * (S + 1)))) =
          (3 * cr410ElimStepConst) * (S + 1) ^ 3 := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
        simp only [Nat.mul_assoc]
        rw [Nat.mul_left_comm (S + 1) cr410ElimStepConst, Nat.mul_left_comm (S + 1) cr410ElimStepConst,
          Nat.mul_left_comm (S + 1) 3, Nat.mul_left_comm (S + 1) 3]
        exact Nat.mul_left_comm cr410ElimStepConst 3 _
      omega
    have hRes := res.2.2.2
    dsimp only [cookReckhowEFToSFConst]
    rw [Nat.add_mul]
    omega⟩

/-- Explicit constructive translation from any closed `PEFDeriv [] goal` to `SF01Deriv goal`
via DAG implication-wrapping and zero-blowup top-down `0/1`-substitution elimination. -/
def efToSF01 {goal : PForm} (π : PEFDeriv [] goal) : SF01Deriv goal :=
  (efToSF01WithBound π).1

/-- **Cook–Reckhow (1979) Theorem 4.10 (`EF ≤_p SF₀₁`, `[propext, Quot.sound]`):**
`0/1`-Substitution Frege `p`-simulates Extended Frege with an explicit cubic formula-size bound
`(efToSF01 π).proofSize ≤ cookReckhowEFToSFConst * (π.proofSize + 1) ^ 3`. -/
theorem sf01_p_simulates_ef {goal : PForm} (π : PEFDeriv [] goal) :
    (efToSF01 π).proofSize ≤ cookReckhowEFToSFConst * (π.proofSize + 1) ^ 3 :=
  (efToSF01WithBound π).2

/-- **Cook–Reckhow (1979) Theorem 4.10 (`EF ≤_p SF`, `[propext, Quot.sound]`):**
full Substitution Frege `p`-simulates Extended Frege with the same explicit cubic bound. -/
theorem sf_p_simulates_ef {goal : PForm} (π : PEFDeriv [] goal) :
    (sf01ToSF (efToSF01 π)).proofSize ≤ cookReckhowEFToSFConst * (π.proofSize + 1) ^ 3 := by
  rw [sf01ToSF_proofSize]
  exact sf01_p_simulates_ef π

end PNP.ExtendedAndSubstitutionFrege

