import PNP.ExtendedFregeTFNPWitnessing

/-!
# General Schematic Frege Systems, Hilbert Toolkit, and Extended Frege Core

Constructive, choice-free (`[propext, Quot.sound]`) core for Cook–Reckhow propositional proof
complexity (`Frege`, `Extended Frege`, and general schematic Frege systems), bridging to
`PNP.ExtendedFregeTFNPWitnessing` and `PNP.BoundedDepthFregeAndInterpolation`.

## Main Components

1. **Unbounded-Variable Formulas (`PForm`) & Substitution Algebra:**
   Formulas over `{var, bot, imp}` with derived `{¬, ⊤, ∧, ∨, ↔, ite}`, computable `formSize`,
   `occursIn`, `maxVarSucc`, `clampVars`, and substitution size bounds (`formSize_subst_le`).
2. **Abstract Schematic Frege Systems & Rule-Set Invariance (Cook–Reckhow, 1979):**
   `FormulaLang`, `GenFregeRule`, `GenFregeSystem`, `genFregeDeriv_sound`,
   `cook_reckhow_frege_p_simulation`, `cook_reckhow_frege_linear_simulation_of_stepWeight`,
   and `hilbert_to_genFrege_linear_simulation`.
3. **Concrete Hilbert Frege Toolkit (`FDeriv`), Kalmar Completeness & `GFBuilder`:**
   Choice-free Hilbert Frege (`K`, `S`, `DN`, `MP`), polynomial single/multi-hypothesis deduction
   (`fDeriv_deduction_app`, `fDeriv_multi_deduction`), `fDeriv_complete`, biconditional congruence,
   case splitting, `iteForm` lemmas, `fDerivToGenFrege`, and validated DAG builder `GFBuilder`.
4. **Extended Frege (`PEFDeriv`) & Variable Clamping:**
   Sequential acyclic extension blocks (`pefExtValid`, `pefExtHyps`, `pefExtEval`), `PEFDeriv`,
   `pefDeriv_sound`, `genFregeToPEFDeriv`, and size-preserving variable clamping (`clampVars`),
   ready for `EF ≡_p SF ≡_p CF` and the `ExtendedFregeTFNPWitnessing` bridge.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.ExtendedAndSubstitutionFrege

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing

/-! ## Section 1: Propositional Formulas (`PForm`), Size, Evaluation, and Substitution -/

/-- Unbounded-variable propositional formulas over the complete basis `{var, bot, imp}`. -/
inductive PForm where
  | var (v : Nat)
  | bot
  | imp (φ ψ : PForm)
  deriving DecidableEq, Repr, Inhabited

namespace PForm

/-- Implicational negation `¬φ := φ → ⊥`. -/
def neg (φ : PForm) : PForm :=
  .imp φ .bot

/-- Propositional truth constant `⊤ := ⊥ → ⊥`. -/
def top : PForm :=
  .imp .bot .bot

/-- Conjunction `φ ∧ ψ := ¬(φ → ¬ψ)`. -/
def and (φ ψ : PForm) : PForm :=
  (φ.imp ψ.neg).neg

/-- Disjunction `φ ∨ ψ := ¬φ → ψ`. -/
def or (φ ψ : PForm) : PForm :=
  φ.neg.imp ψ

/-- Biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : PForm) : PForm :=
  and (φ.imp ψ) (ψ.imp φ)

/-- Linear-size propositional if-then-else `iteForm c t e := (c → t) ∧ (¬c → e)`. -/
def iteForm (c t e : PForm) : PForm :=
  and (c.imp t) (c.neg.imp e)

/-- Syntactic AST size of a `PForm` (every node contributes `1`). -/
def formSize : PForm → Nat
  | .var _ => 1
  | .bot => 1
  | .imp φ ψ => 1 + formSize φ + formSize ψ

/-- Every `PForm` has positive syntactic size (`1 ≤ φ.formSize`). -/
theorem formSize_pos (φ : PForm) : 1 ≤ φ.formSize := by
  cases φ with
  | var _ => simp [formSize]
  | bot => simp [formSize]
  | imp _ _ => simp [formSize]; omega

/-- Syntactic size of `neg φ` is `φ.formSize + 2`. -/
@[simp] theorem formSize_neg (φ : PForm) : φ.neg.formSize = φ.formSize + 2 := by
  simp [neg, formSize]; omega

/-- Syntactic size of `top` is `3`. -/
@[simp] theorem formSize_top : top.formSize = 3 := rfl

/-- Syntactic size of `and φ ψ` is `φ.formSize + ψ.formSize + 5`. -/
@[simp] theorem formSize_and (φ ψ : PForm) :
    (and φ ψ).formSize = φ.formSize + ψ.formSize + 5 := by
  simp [and, neg, formSize]; omega

/-- Syntactic size of `or φ ψ` is `φ.formSize + ψ.formSize + 3`. -/
@[simp] theorem formSize_or (φ ψ : PForm) :
    (or φ ψ).formSize = φ.formSize + ψ.formSize + 3 := by
  simp [or, neg, formSize]; omega

/-- Syntactic size of `iff φ ψ` is `2 * φ.formSize + 2 * ψ.formSize + 7`. -/
@[simp] theorem formSize_iff (φ ψ : PForm) :
    (iff φ ψ).formSize = 2 * φ.formSize + 2 * ψ.formSize + 7 := by
  simp [iff, formSize_and, formSize]; omega

/-- Syntactic size of `iteForm c t e` is linear (`2 * c.formSize + t.formSize + e.formSize + 9`). -/
@[simp] theorem formSize_iteForm (c t e : PForm) :
    (iteForm c t e).formSize = 2 * c.formSize + t.formSize + e.formSize + 9 := by
  simp [iteForm, formSize_and, formSize_neg, formSize]; omega

/-- Classical Boolean evaluation of a `PForm` under valuation `ρ : Nat → Bool`. -/
def eval (ρ : Nat → Bool) : PForm → Bool
  | .var v => ρ v
  | .bot => false
  | .imp φ ψ => (!φ.eval ρ) || ψ.eval ρ

/-- Evaluation of `neg φ` equals `!φ.eval ρ`. -/
@[simp] theorem eval_neg (ρ : Nat → Bool) (φ : PForm) :
    φ.neg.eval ρ = !φ.eval ρ := by
  cases h : φ.eval ρ <;> simp only [neg, eval, h] <;> rfl

/-- Evaluation of `top` is always `true`. -/
@[simp] theorem eval_top (ρ : Nat → Bool) : top.eval ρ = true := rfl

/-- Evaluation of `and φ ψ` equals `φ.eval ρ && ψ.eval ρ`. -/
@[simp] theorem eval_and (ρ : Nat → Bool) (φ ψ : PForm) :
    (and φ ψ).eval ρ = (φ.eval ρ && ψ.eval ρ) := by
  cases h₁ : φ.eval ρ <;> cases h₂ : ψ.eval ρ <;> simp only [and, neg, eval, h₁, h₂] <;> rfl

/-- Evaluation of `or φ ψ` equals `φ.eval ρ || ψ.eval ρ`. -/
@[simp] theorem eval_or (ρ : Nat → Bool) (φ ψ : PForm) :
    (or φ ψ).eval ρ = (φ.eval ρ || ψ.eval ρ) := by
  cases h₁ : φ.eval ρ <;> cases h₂ : ψ.eval ρ <;> simp only [or, neg, eval, h₁, h₂] <;> rfl

/-- Evaluation of `iff φ ψ` equals `decide (φ.eval ρ = ψ.eval ρ)`. -/
@[simp] theorem eval_iff (ρ : Nat → Bool) (φ ψ : PForm) :
    (iff φ ψ).eval ρ = (φ.eval ρ == ψ.eval ρ) := by
  cases h₁ : φ.eval ρ <;> cases h₂ : ψ.eval ρ <;> simp only [iff, and, neg, eval, h₁, h₂] <;> rfl

/-- Evaluation of `iteForm c t e` equals `if c.eval ρ then t.eval ρ else e.eval ρ`. -/
@[simp] theorem eval_iteForm (ρ : Nat → Bool) (c t e : PForm) :
    (iteForm c t e).eval ρ = if c.eval ρ then t.eval ρ else e.eval ρ := by
  cases hc : c.eval ρ <;> cases ht : t.eval ρ <;> cases he : e.eval ρ <;>
    simp only [iteForm, and, neg, eval, hc, ht, he] <;> rfl

/-- Simultaneous propositional substitution `σ : Nat → PForm`. -/
def subst (σ : Nat → PForm) : PForm → PForm
  | .var v => σ v
  | .bot => .bot
  | .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)

/-- Semantic substitution lemma for `PForm`. -/
theorem eval_subst (σ : Nat → PForm) (φ : PForm) (ρ : Nat → Bool) :
    (φ.subst σ).eval ρ = φ.eval (fun v => (σ v).eval ρ) := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ => simp [subst, eval, ih₁, ih₂]

/-- Composition of substitutions on `PForm`. -/
theorem subst_comp (σ τ : Nat → PForm) (φ : PForm) :
    (φ.subst σ).subst τ = φ.subst (fun v => (σ v).subst τ) := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ => simp [subst, ih₁, ih₂]

/-- Substituting `.var` leaves every `PForm` unchanged. -/
@[simp] theorem subst_var (φ : PForm) : φ.subst .var = φ := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ => simp [subst, ih₁, ih₂]

/-- Decidable check for whether variable `v` occurs anywhere in `φ`. -/
def occursIn (v : Nat) : PForm → Bool
  | .var w => decide (v = w)
  | .bot => false
  | .imp φ ψ => occursIn v φ || occursIn v ψ

/-- Substituting two maps that agree on all variables occurring in `φ` produces identical results. -/
theorem subst_congr_occurs {σ₁ σ₂ : Nat → PForm} (φ : PForm)
    (h : ∀ v, φ.occursIn v = true → σ₁ v = σ₂ v) :
    φ.subst σ₁ = φ.subst σ₂ := by
  induction φ with
  | var w => exact h w (decide_eq_true rfl)
  | bot => rfl
  | imp α β ih₁ ih₂ =>
      simp only [subst]
      congr 1
      · exact ih₁ (fun v hv => h v (by simp [occursIn, hv]))
      · exact ih₂ (fun v hv => h v (by simp [occursIn, hv]))

/-- Evaluations agreeing on all variables occurring in `φ` give equal truth values. -/
theorem eval_congr_occurs {ρ₁ ρ₂ : Nat → Bool} (φ : PForm)
    (h : ∀ v, φ.occursIn v = true → ρ₁ v = ρ₂ v) :
    φ.eval ρ₁ = φ.eval ρ₂ := by
  induction φ with
  | var w => exact h w (decide_eq_true rfl)
  | bot => rfl
  | imp α β ih₁ ih₂ =>
      simp only [eval]
      rw [ih₁ (fun v hv => h v (by simp [occursIn, hv])),
          ih₂ (fun v hv => h v (by simp [occursIn, hv]))]

/-- If `v` does not occur in `φ`, substituting `v ↦ ψ` while keeping other variables fixes `φ`. -/
theorem subst_single_unused {v : Nat} (ψ : PForm) {φ : PForm} (h : φ.occursIn v = false) :
    φ.subst (fun w => if w = v then ψ else .var w) = φ := by
  calc φ.subst (fun w => if w = v then ψ else .var w)
      = φ.subst .var := subst_congr_occurs φ (fun w hw => by
          have hne : w ≠ v := fun heq => by subst heq; simp [hw] at h
          simp [hne])
    _ = φ := subst_var φ

/-- Substituting at variable `v` commutes properly inside derived connectives when `v` is fresh. -/
theorem subst_single_iff {v : Nat} (ψ φ₁ φ₂ : PForm) :
    (iff φ₁ φ₂).subst (fun w => if w = v then ψ else .var w) =
      iff (φ₁.subst (fun w => if w = v then ψ else .var w))
          (φ₂.subst (fun w => if w = v then ψ else .var w)) := rfl

/-- If `v` does not occur in `φ`, updating `ρ` at `v` preserves `φ.eval ρ`. -/
theorem eval_update_unused {v : Nat} (b : Bool) {φ : PForm} (h : φ.occursIn v = false)
    (ρ : Nat → Bool) :
    φ.eval (fun w => if w = v then b else ρ w) = φ.eval ρ :=
  eval_congr_occurs φ (fun w hw => by
    have hne : w ≠ v := fun heq => by subst heq; simp [hw] at h
    simp [hne])

/-- Every occurring variable `v` satisfies `(σ v).formSize ≤ (φ.subst σ).formSize`. -/
theorem formSize_occurs_var_le (σ : Nat → PForm) (φ : PForm) (v : Nat)
    (hv : φ.occursIn v = true) :
    (σ v).formSize ≤ (φ.subst σ).formSize := by
  induction φ with
  | var w =>
      have heq : v = w := of_decide_eq_true hv
      subst heq; exact Nat.le_refl _
  | bot => cases hv
  | imp α β ih₁ ih₂ =>
      simp only [occursIn, Bool.or_eq_true] at hv
      simp only [subst, formSize]
      rcases hv with h₁ | h₂
      · exact Nat.le_trans (ih₁ h₁) (by omega)
      · exact Nat.le_trans (ih₂ h₂) (by omega)

/-- Upper bound on `(φ.subst σ).formSize` in terms of `φ.formSize` and max substituted size. -/
theorem formSize_subst_le (σ : Nat → PForm) (φ : PForm) (M : Nat) (hM : 1 ≤ M)
    (hbound : ∀ v, φ.occursIn v = true → (σ v).formSize ≤ M) :
    (φ.subst σ).formSize ≤ φ.formSize * M := by
  induction φ with
  | var w =>
      simpa [subst, formSize] using hbound w (decide_eq_true rfl)
  | bot =>
      simpa [subst, formSize] using hM
  | imp α β ih₁ ih₂ =>
      have ha := ih₁ (fun v hv => hbound v (by simp [occursIn, hv]))
      have hb := ih₂ (fun v hv => hbound v (by simp [occursIn, hv]))
      simp only [subst, formSize] at ha hb ⊢
      calc 1 + (α.subst σ).formSize + (β.subst σ).formSize
          ≤ 1 + α.formSize * M + β.formSize * M := by omega
        _ ≤ M + α.formSize * M + β.formSize * M := by omega
        _ = (1 + α.formSize + β.formSize) * M := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]

/-- List of all variables occurring in `φ` (with possible duplicates). -/
def varsList : PForm → List Nat
  | .var v => [v]
  | .bot => []
  | .imp φ ψ => varsList φ ++ varsList ψ

/-- Membership in `varsList φ` characterizes `φ.occursIn v = true`. -/
theorem mem_varsList_iff (φ : PForm) (v : Nat) :
    v ∈ φ.varsList ↔ φ.occursIn v = true := by
  induction φ with
  | var w => simp [varsList, occursIn]
  | bot => simp [varsList, occursIn]
  | imp α β ih₁ ih₂ => simp [varsList, occursIn, ih₁, ih₂]

/-- Length of `varsList φ` is bounded by `φ.formSize`. -/
theorem varsList_length_le (φ : PForm) : φ.varsList.length ≤ φ.formSize := by
  induction φ with
  | var _ => simp [varsList, formSize]
  | bot => simp [varsList, formSize]
  | imp α β ih₁ ih₂ => simp [varsList, formSize]; omega

/-- Upper bound strictly above every variable index occurring in `φ`. -/
def maxVarSucc : PForm → Nat
  | .var v => v + 1
  | .bot => 0
  | .imp φ ψ => max (maxVarSucc φ) (maxVarSucc ψ)

/-- If `v` occurs in `φ`, then `v < φ.maxVarSucc`. -/
theorem lt_maxVarSucc_of_occursIn {φ : PForm} {v : Nat} (h : φ.occursIn v = true) :
    v < φ.maxVarSucc := by
  induction φ with
  | var w =>
      have heq : v = w := of_decide_eq_true h
      subst heq; exact Nat.lt_succ_self v
  | bot => cases h
  | imp α β ih₁ ih₂ =>
      simp only [occursIn, Bool.or_eq_true] at h
      simp only [maxVarSucc]
      rcases h with h₁ | h₂
      · exact Nat.lt_of_lt_of_le (ih₁ h₁) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (ih₂ h₂) (Nat.le_max_right _ _)

/-- If every variable in `φ` is `< k`, then `φ.maxVarSucc ≤ k`. -/
theorem maxVarSucc_le_of_all_lt {φ : PForm} {k : Nat}
    (h : ∀ v, φ.occursIn v = true → v < k) :
    φ.maxVarSucc ≤ k := by
  induction φ with
  | var w => exact h w (decide_eq_true rfl)
  | bot => exact Nat.zero_le k
  | imp α β ih₁ ih₂ =>
      exact Nat.max_le.mpr
        ⟨ih₁ (fun v hv => h v (by simp [occursIn, hv])),
         ih₂ (fun v hv => h v (by simp [occursIn, hv]))⟩

/-- Multi-implication wrapper `Γ.foldr PForm.imp goal`. -/
def wrapImp (Γ : List PForm) (goal : PForm) : PForm :=
  Γ.foldr PForm.imp goal

/-- Unfolding `wrapImp` on `cons`. -/
@[simp] theorem wrapImp_cons (A : PForm) (Γ : List PForm) (goal : PForm) :
    wrapImp (A :: Γ) goal = A.imp (wrapImp Γ goal) := rfl

/-- Unfolding `wrapImp` on `[]`. -/
@[simp] theorem wrapImp_nil (goal : PForm) : wrapImp [] goal = goal := rfl

/-- Syntactic size of `wrapImp Γ goal`. -/
theorem formSize_wrapImp (Γ : List PForm) (goal : PForm) :
    (wrapImp Γ goal).formSize = Γ.length + (Γ.map formSize).sum + goal.formSize := by
  induction Γ with
  | nil => simp
  | cons A Γ ih =>
      simp only [wrapImp_cons, formSize, ih, List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- Substitution distributes over `wrapImp`. -/
theorem subst_wrapImp (σ : Nat → PForm) (Γ : List PForm) (goal : PForm) :
    (wrapImp Γ goal).subst σ = wrapImp (Γ.map (subst σ)) (goal.subst σ) := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => simp [wrapImp_cons, subst, ih]

/-- Finite propositional substitution represented as an association list. -/
abbrev FinSubst := List (Nat × PForm)

/-- Apply a finite substitution `σ : FinSubst` to variable `v`, defaulting to `.var v`. -/
def FinSubst.apply : FinSubst → Nat → PForm
  | [], v => .var v
  | (w, ψ) :: rest, v => if v = w then ψ else FinSubst.apply rest v

/-- Sum of syntactic sizes of entries in a `FinSubst`. -/
def FinSubst.size (σ : FinSubst) : Nat :=
  (σ.map fun p => 1 + p.2.formSize).sum

/-- Sum of `formSize` across a list of formulas. -/
def listFormSize (fs : List PForm) : Nat :=
  (fs.map formSize).sum

/-- `listFormSize` distributes over list append. -/
theorem listFormSize_append (xs ys : List PForm) :
    listFormSize (xs ++ ys) = listFormSize xs + listFormSize ys := by
  simp [listFormSize, List.map_append, List.sum_append]

/-- Every element's `formSize` is bounded by `listFormSize`. -/
theorem formSize_le_listFormSize {xs : List PForm} {φ : PForm} (h : φ ∈ xs) :
    φ.formSize ≤ listFormSize xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
      simp only [listFormSize, List.map_cons, List.sum_cons] at ih ⊢
      rcases List.mem_cons.mp h with rfl | hm
      · omega
      · have := ih hm; omega

end PForm

/-- Abstract propositional formula language interface supporting rules, substitutions, and sizes. -/
structure FormulaLang where
  Form : Type
  decEq : DecidableEq Form
  inhab : Inhabited Form
  formSize : Form → Nat
  formSize_pos : ∀ φ, 1 ≤ formSize φ
  eval : (Nat → Bool) → Form → Bool
  subst : (Nat → Form) → Form → Form
  varForm : Nat → Form
  botForm : Form
  occursIn : Nat → Form → Bool
  eval_subst : ∀ σ φ ρ, eval ρ (subst σ φ) = eval (fun v => eval ρ (σ v)) φ
  subst_comp : ∀ σ τ φ, subst τ (subst σ φ) = subst (fun v => subst τ (σ v)) φ
  subst_varForm : ∀ φ, subst varForm φ = φ
  subst_congr_occurs : ∀ σ₁ σ₂ φ, (∀ v, occursIn v φ = true → σ₁ v = σ₂ v) → subst σ₁ φ = subst σ₂ φ
  formSize_subst_le : ∀ σ φ M, 1 ≤ M →
    (∀ v, occursIn v φ = true → formSize (σ v) ≤ M) → formSize (subst σ φ) ≤ formSize φ * M
  formSize_occurs_var_le : ∀ σ φ v, occursIn v φ = true → formSize (σ v) ≤ formSize (subst σ φ)

attribute [instance] FormulaLang.decEq FormulaLang.inhab

/-- Canonical `FormulaLang` instance for `PForm` (`{var, bot, imp}`). -/
def pformLang : FormulaLang where
  Form := PForm
  decEq := inferInstance
  inhab := inferInstance
  formSize := PForm.formSize
  formSize_pos := PForm.formSize_pos
  eval := PForm.eval
  subst := PForm.subst
  varForm := PForm.var
  botForm := PForm.bot
  occursIn := PForm.occursIn
  eval_subst := PForm.eval_subst
  subst_comp := PForm.subst_comp
  subst_varForm := PForm.subst_var
  subst_congr_occurs := fun _ _ φ h => PForm.subst_congr_occurs φ h
  formSize_subst_le := fun σ φ M hM hb => PForm.formSize_subst_le σ φ M hM hb
  formSize_occurs_var_le := PForm.formSize_occurs_var_le

/-! ## Section 2: General Schematic Frege Systems & Cook–Reckhow Rule-Set Invariance -/

/-- A schematic Frege rule over `L` with finite premise list and single conclusion schema. -/
structure GenFregeRule (L : FormulaLang) where
  premises : List L.Form
  concl : L.Form

/-- Semantic soundness of a schematic Frege rule across all valuations and instantiations. -/
def GenFregeRule.IsSound {L : FormulaLang} (r : GenFregeRule L) : Prop :=
  ∀ (ρ : Nat → Bool) (σ : Nat → L.Form),
    (∀ p ∈ r.premises, L.eval ρ (L.subst σ p) = true) →
      L.eval ρ (L.subst σ r.concl) = true

/-- Step in a general schematic Frege derivation over rule list `rules`. -/
inductive GenFregeStep (L : FormulaLang) where
  | hyp (φ : L.Form)
  | rule (ruleIdx : Nat) (premIdxs : List Nat) (σ : Nat → L.Form)

/-- Formula produced by a single `GenFregeStep` given `rules`. -/
def GenFregeStep.formula {L : FormulaLang} (rules : List (GenFregeRule L)) :
    GenFregeStep L → L.Form
  | .hyp φ => φ
  | .rule idx _ σ =>
      if h : idx < rules.length then L.subst σ rules[idx].concl else L.botForm

/-- Local validity check for a single `GenFregeStep` against hypotheses, rules, and prior lines. -/
def GenFregeStep.isValid {L : FormulaLang} (hyps : List L.Form) (rules : List (GenFregeRule L))
    (prev : List L.Form) : GenFregeStep L → Bool
  | .hyp φ => decide (φ ∈ hyps)
  | .rule idx premIdxs σ =>
      if h : idx < rules.length then
        let r := rules[idx]
        decide (premIdxs.length = r.premises.length) &&
          (List.zip premIdxs r.premises).all fun (pi, p) =>
            decide (pi < prev.length) && decide (prev.getD pi L.botForm = L.subst σ p)
      else false

/-- Execute a list of `GenFregeStep`s, accumulating all derived line formulas in order. -/
def genFregeRun {L : FormulaLang} (rules : List (GenFregeRule L))
    (prev : List L.Form) : List (GenFregeStep L) → List L.Form
  | [] => prev
  | s :: ss => genFregeRun rules (prev ++ [s.formula rules]) ss

/-- Sequential validity check for a list of `GenFregeStep`s. -/
def genFregeStepsValid {L : FormulaLang} (hyps : List L.Form) (rules : List (GenFregeRule L))
    (prev : List L.Form) : List (GenFregeStep L) → Bool
  | [] => true
  | s :: ss =>
      s.isValid hyps rules prev && genFregeStepsValid hyps rules (prev ++ [s.formula rules]) ss

/-- Length of `genFregeRun rules prev ss` equals `prev.length + ss.length`. -/
theorem genFregeRun_length {L : FormulaLang} (rules : List (GenFregeRule L))
    (prev : List L.Form) (ss : List (GenFregeStep L)) :
    (genFregeRun rules prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [genFregeRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Distributivity of `genFregeRun` over list concatenation. -/
theorem genFregeRun_append {L : FormulaLang} (rules : List (GenFregeRule L))
    (prev : List L.Form) (s₁ s₂ : List (GenFregeStep L)) :
    genFregeRun rules prev (s₁ ++ s₂) = genFregeRun rules (genFregeRun rules prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, genFregeRun, ih]

/-- Splitting `genFregeStepsValid` across `s₁ ++ s₂`. -/
theorem genFregeStepsValid_append {L : FormulaLang} (hyps : List L.Form)
    (rules : List (GenFregeRule L)) (prev : List L.Form) (s₁ s₂ : List (GenFregeStep L)) :
    genFregeStepsValid hyps rules prev (s₁ ++ s₂) =
      (genFregeStepsValid hyps rules prev s₁ &&
       genFregeStepsValid hyps rules (genFregeRun rules prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [genFregeStepsValid, genFregeRun]
  | cons s ss ih =>
      simp only [List.cons_append, genFregeStepsValid, genFregeRun, ih, Bool.and_assoc]

/-- Prefix lines in `prev` are preserved identically after `genFregeRun`. -/
theorem genFregeRun_getD_prefix {L : FormulaLang} (rules : List (GenFregeRule L))
    (prev : List L.Form) (ss : List (GenFregeStep L)) (k : Nat) (hk : k < prev.length) :
    (genFregeRun rules prev ss).getD k L.botForm = prev.getD k L.botForm := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hk' : k < (prev ++ [s.formula rules]).length := by
        rw [List.length_append, List.length_singleton]; omega
      dsimp only [genFregeRun]
      rw [ih _ hk']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Concrete Frege derivation over rule list `rules` from `hyps` to `goal`. -/
structure GenFregeDeriv {L : FormulaLang} (rules : List (GenFregeRule L))
    (hyps : List L.Form) (goal : L.Form) where
  steps : List (GenFregeStep L)
  valid : genFregeStepsValid hyps rules [] steps = true
  nonempty : steps ≠ []
  last_eq : (genFregeRun rules [] steps).getD (steps.length - 1) L.botForm = goal

/-- Number of lines in a `GenFregeDeriv`. -/
def GenFregeDeriv.proofLines {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} {goal : L.Form} (π : GenFregeDeriv rules hyps goal) : Nat :=
  π.steps.length

/-- Sum of formula AST sizes across all lines in a list. -/
def langListFormSize {L : FormulaLang} (fs : List L.Form) : Nat :=
  (fs.map L.formSize).sum

/-- Symbol-level proof size (`proofSize`) of a `GenFregeDeriv`: sum of `formSize` over all lines. -/
def GenFregeDeriv.proofSize {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} {goal : L.Form} (π : GenFregeDeriv rules hyps goal) : Nat :=
  langListFormSize (genFregeRun rules [] π.steps)

/-- Step-premise weight of a single `GenFregeStep` (conclusion size plus referenced premise sizes). -/
def GenFregeStep.stepWeight {L : FormulaLang} (rules : List (GenFregeRule L))
    (prev : List L.Form) (s : GenFregeStep L) : Nat :=
  let base := L.formSize (s.formula rules)
  match s with
  | .hyp _ => base
  | .rule _ premIdxs _ =>
      base + (premIdxs.map (fun pi => L.formSize (prev.getD pi L.botForm))).sum

/-- Cumulative step-premise weight over a `GenFregeStep` sequence. -/
def genFregeStepWeightAux {L : FormulaLang} (rules : List (GenFregeRule L))
    (prev : List L.Form) : List (GenFregeStep L) → Nat
  | [] => 0
  | s :: ss => s.stepWeight rules prev + genFregeStepWeightAux rules (prev ++ [s.formula rules]) ss

/-- Total step-premise weight of a `GenFregeDeriv` (`proofSize ≤ stepWeight`). -/
def GenFregeDeriv.stepWeight {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} {goal : L.Form} (π : GenFregeDeriv rules hyps goal) : Nat :=
  genFregeStepWeightAux rules [] π.steps

/-- Every line in a `GenFregeDeriv` has `1 ≤ L.formSize`, so `proofLines π ≤ proofSize π`. -/
theorem GenFregeDeriv.proofLines_le_proofSize {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} {goal : L.Form} (π : GenFregeDeriv rules hyps goal) :
    π.proofLines ≤ π.proofSize := by
  have hgo : ∀ (prev : List L.Form) (ss : List (GenFregeStep L)),
      prev.length + ss.length ≤ langListFormSize (genFregeRun rules prev ss) := by
    intro prev ss
    induction ss generalizing prev with
    | nil =>
        simp only [genFregeRun, List.length_nil, Nat.add_zero]
        induction prev with
        | nil => simp [langListFormSize]
        | cons x xs ih =>
            simp only [langListFormSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
            have := L.formSize_pos x
            omega
    | cons s ss ih =>
        have h1 := ih (prev ++ [s.formula rules])
        rw [List.length_append, List.length_singleton] at h1
        simp only [genFregeRun, List.length_cons]
        omega
  simpa [GenFregeDeriv.proofLines, GenFregeDeriv.proofSize] using hgo [] π.steps

/-- Implicational completeness of a rule set `rules`: every sound schematic rule admits a fixed
finite derivation of its conclusion from its premises. -/
def ImplicationallyComplete {L : FormulaLang} (rules : List (GenFregeRule L)) : Type :=
  ∀ r : GenFregeRule L, r.IsSound → GenFregeDeriv rules r.premises r.concl

/-- A general schematic Frege system over `L`: finite sound rule set with implicational completeness. -/
structure GenFregeSystem (L : FormulaLang) where
  rules : List (GenFregeRule L)
  rules_sound : ∀ r ∈ rules, r.IsSound
  complete : ImplicationallyComplete rules

/-- Soundness of a single valid `GenFregeStep` under any valuation satisfying `hyps` and `prev`. -/
theorem genFregeStep_sound {L : FormulaLang} {rules : List (GenFregeRule L)}
    (hrules : ∀ r ∈ rules, r.IsSound) {hyps : List L.Form} {prev : List L.Form}
    {s : GenFregeStep L} (hs : s.isValid hyps rules prev = true) {ρ : Nat → Bool}
    (hhyps : ∀ h ∈ hyps, L.eval ρ h = true)
    (hprev : ∀ i < prev.length, L.eval ρ (prev.getD i L.botForm) = true) :
    L.eval ρ (s.formula rules) = true := by
  cases s with
  | hyp φ =>
      have hm : φ ∈ hyps := of_decide_eq_true hs
      exact hhyps φ hm
  | rule idx premIdxs σ =>
      dsimp only [GenFregeStep.isValid, GenFregeStep.formula] at hs ⊢
      rcases Decidable.em (idx < rules.length) with hidx | hidx
      · rw [dite_eq_left_of_eq_true (eq_true hidx)] at hs ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        rcases hs with ⟨hlen, hall⟩
        refine hrules rules[idx] (List.getElem_mem hidx) ρ σ ?_
        intro p hp
        obtain ⟨k, hk_lt, hpk⟩ := List.mem_iff_getElem.mp hp
        let zp := List.zip premIdxs rules[idx].premises
        have hk_zip : k < zp.length := by simp [zp, List.length_zip, hlen, hk_lt]
        have hz := List.all_eq_true.mp hall zp[k] (List.getElem_mem hk_zip)
        simp only [zp, List.getElem_zip, Bool.and_eq_true, decide_eq_true_eq] at hz
        have hpi := hprev premIdxs[k] hz.1
        rw [hz.2] at hpi
        rw [← hpk]
        exact hpi
      · rw [dite_eq_right_of_eq_false (eq_false hidx)] at hs
        cases hs

private theorem genFregeSteps_sound_inv {L : FormulaLang} {rules : List (GenFregeRule L)}
    (hrules : ∀ r ∈ rules, r.IsSound) (hyps : List L.Form) (steps : List (GenFregeStep L)) :
    ∀ (prev : List L.Form) (ρ : Nat → Bool),
      (∀ h ∈ hyps, L.eval ρ h = true) →
      genFregeStepsValid hyps rules prev steps = true →
      (∀ i < prev.length, L.eval ρ (prev.getD i L.botForm) = true) →
      ∀ i < (genFregeRun rules prev steps).length,
        L.eval ρ ((genFregeRun rules prev steps).getD i L.botForm) = true := by
  induction steps with
  | nil =>
      intro prev ρ _ _ hprev i hi
      exact hprev i hi
  | cons s ss ih =>
      intro prev ρ hh hv hp i hi
      simp only [genFregeStepsValid, Bool.and_eq_true] at hv
      apply ih (prev ++ [s.formula rules]) ρ hh hv.2
      · intro k hk
        rw [List.length_append, List.length_singleton] at hk
        rcases Decidable.em (k < prev.length) with hlt | hlt
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          exact hp k hlt
        · have heq : k = prev.length := by omega
          subst heq
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact genFregeStep_sound hrules hv.1 hh hp
      · exact hi

/-- **Soundness of General Schematic Frege (`genFregeDeriv_sound`, `[propext, Quot.sound]`):**
any valid derivation `π : GenFregeDeriv S.rules hyps goal` guarantees `L.eval ρ goal = true`
whenever every hypothesis in `hyps` evaluates to `true` under `ρ`. -/
theorem genFregeDeriv_sound {L : FormulaLang} (S : GenFregeSystem L)
    {hyps : List L.Form} {goal : L.Form} (π : GenFregeDeriv S.rules hyps goal)
    (ρ : Nat → Bool) (hhyps : ∀ h ∈ hyps, L.eval ρ h = true) :
    L.eval ρ goal = true := by
  have hall := genFregeSteps_sound_inv S.rules_sound hyps π.steps [] ρ hhyps π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (genFregeRun S.rules [] π.steps).length := by
    rw [genFregeRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hev := hall (π.steps.length - 1) hlt
  rwa [π.last_eq] at hev

/-- Normalize substitution `σ` outside the variables appearing in rule `r` to `L.botForm`. -/
def normRuleSubst {L : FormulaLang} (r : GenFregeRule L) (σ : Nat → L.Form) (v : Nat) : L.Form :=
  if L.occursIn v r.concl || r.premises.any (fun p => L.occursIn v p) then σ v else L.botForm

/-- `normRuleSubst r σ` agrees with `σ` on `r.concl`. -/
theorem subst_normRuleSubst_concl {L : FormulaLang} (r : GenFregeRule L) (σ : Nat → L.Form) :
    L.subst (normRuleSubst r σ) r.concl = L.subst σ r.concl :=
  L.subst_congr_occurs _ _ r.concl (fun v hv => by simp [normRuleSubst, hv])

/-- `normRuleSubst r σ` agrees with `σ` on every premise `p ∈ r.premises`. -/
theorem subst_normRuleSubst_prem {L : FormulaLang} (r : GenFregeRule L) (σ : Nat → L.Form)
    {p : L.Form} (hp : p ∈ r.premises) :
    L.subst (normRuleSubst r σ) p = L.subst σ p :=
  L.subst_congr_occurs _ _ p (fun v hv => by
    have ha : r.premises.any (fun q => L.occursIn v q) = true :=
      List.any_eq_true.mpr ⟨p, hp, hv⟩
    simp [normRuleSubst, ha])

/-- Any formula belonging to a list `xs` has `L.formSize ≤ langListFormSize xs`. -/
theorem formSize_le_langListFormSize {L : FormulaLang} {xs : List L.Form} {x : L.Form}
    (hx : x ∈ xs) : L.formSize x ≤ langListFormSize xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [langListFormSize, List.map_cons, List.sum_cons] at ih ⊢
      rcases List.mem_cons.mp hx with rfl | hrest
      · omega
      · have := ih hrest; omega

/-- Maximum formula size of `normRuleSubst r σ v` is bounded by the instantiated conclusion and premises. -/
theorem formSize_normRuleSubst_le {L : FormulaLang} (r : GenFregeRule L) (σ : Nat → L.Form)
    (v : Nat) :
    L.formSize (normRuleSubst r σ v) ≤
      L.formSize (L.subst σ r.concl) +
        langListFormSize (r.premises.map (L.subst σ)) + L.formSize L.botForm := by
  dsimp only [normRuleSubst]
  split
  · rename_i hor
    simp only [Bool.or_eq_true, List.any_eq_true] at hor
    rcases hor with hc | ⟨p, hp, hvp⟩
    · have := L.formSize_occurs_var_le σ r.concl v hc
      omega
    · have h1 := L.formSize_occurs_var_le σ p v hvp
      have h2 : L.formSize (L.subst σ p) ≤ langListFormSize (r.premises.map (L.subst σ)) :=
        formSize_le_langListFormSize (List.mem_map.mpr ⟨p, hp, rfl⟩)
      omega
  · omega

private def lookupPremIdx {L : FormulaLang} (premIdxs : List Nat) (premises : List L.Form)
    (σ : Nat → L.Form) (φ : L.Form) : Option Nat :=
  match premIdxs, premises with
  | i :: is, p :: ps => if φ = L.subst σ p then some i else lookupPremIdx is ps σ φ
  | _, _ => none

private theorem lookupPremIdx_spec {L : FormulaLang} (premIdxs : List Nat) (premises : List L.Form)
    (σ : Nat → L.Form) (φ : L.Form) {i : Nat}
    (hlen : premIdxs.length = premises.length)
    (hmem : φ ∈ premises)
    (hres : lookupPremIdx premIdxs premises σ (L.subst σ φ) = some i) :
    ∃ k < premIdxs.length,
      premIdxs[k]! = i ∧ ∃ p ∈ premises, L.subst σ p = L.subst σ φ := by
  induction premIdxs generalizing premises with
  | nil => cases premises with | nil => cases hmem | cons _ _ => cases hlen
  | cons a as ih =>
      cases premises with
      | nil => cases hlen
      | cons p ps =>
          dsimp only [lookupPremIdx] at hres
          rcases Decidable.em (L.subst σ φ = L.subst σ p) with heq | heq
          · simp only [heq, ↓reduceIte, Option.some.injEq] at hres
            subst hres
            exact ⟨0, Nat.zero_lt_succ _, rfl, p, List.mem_cons_self, heq.symm⟩
          · simp only [heq, ↓reduceIte] at hres
            have hmem' : φ ∈ ps := by
              rcases List.mem_cons.mp hmem with rfl | hrest
              · exact absurd rfl heq
              · exact hrest
            obtain ⟨k, hk, hget, q, hqm, hqe⟩ := ih ps (by simpa using hlen) hmem' hres
            exact ⟨k + 1, Nat.succ_lt_succ hk, hget, q, List.mem_cons_of_mem _ hqm, hqe⟩

private theorem lookupPremIdx_mem_isSome {L : FormulaLang} (premIdxs : List Nat)
    (premises : List L.Form) (σ : Nat → L.Form) {φ : L.Form}
    (hlen : premIdxs.length = premises.length) (hmem : φ ∈ premises) :
    ∃ i, lookupPremIdx premIdxs premises σ (L.subst σ φ) = some i ∧
      ∃ (k : Nat) (hk : k < premIdxs.length),
        premIdxs[k] = i ∧ L.subst σ premises[k]! = L.subst σ φ := by
  induction premIdxs generalizing premises with
  | nil => cases premises with | nil => cases hmem | cons _ _ => cases hlen
  | cons a as ih =>
      cases premises with
      | nil => cases hlen
      | cons p ps =>
          dsimp only [lookupPremIdx]
          rcases Decidable.em (L.subst σ φ = L.subst σ p) with heq | heq
          · refine ⟨a, by simp [heq], 0, Nat.zero_lt_succ _, rfl, heq.symm⟩
          · have hmem' : φ ∈ ps := by
              rcases List.mem_cons.mp hmem with rfl | hrest
              · exact absurd rfl heq
              · exact hrest
            obtain ⟨i, hlu, k, hk, hget, hpk⟩ := ih ps (by simpa using hlen) hmem'
            refine ⟨i, by simp [heq, hlu], k + 1, Nat.succ_lt_succ hk, hget, ?_⟩
            simpa using hpk

private def spliceRuleSteps {L : FormulaLang} (rules₂ : List (GenFregeRule L))
    (premIdxs : List Nat) (premises : List L.Form) (σ : Nat → L.Form) :
    List (GenFregeStep L) → List Nat → List (GenFregeStep L) × List Nat
  | [], lineMap => ([], lineMap)
  | .hyp p :: ss, lineMap =>
      let targetIdx := (lookupPremIdx premIdxs premises σ (L.subst σ p)).getD 0
      spliceRuleSteps rules₂ premIdxs premises σ ss (lineMap ++ [targetIdx])
  | .rule idx₂ ps₂ τ₂ :: ss, lineMap =>
      let s' : GenFregeStep L :=
        .rule idx₂ (ps₂.map (fun q => lineMap.getD q 0)) (fun v => L.subst σ (τ₂ v))
      let res := spliceRuleSteps rules₂ premIdxs premises σ ss (lineMap ++ [0])
      (s' :: res.1, res.2)

private def spliceRuleStepsAt {L : FormulaLang} (rules₂ : List (GenFregeRule L))
    (premIdxs : List Nat) (premises : List L.Form) (σ : Nat → L.Form)
    (curLen : Nat) : List (GenFregeStep L) → List Nat → List (GenFregeStep L) × List Nat
  | [], lineMap => ([], lineMap)
  | .hyp p :: ss, lineMap =>
      let targetIdx := (lookupPremIdx premIdxs premises σ (L.subst σ p)).getD 0
      spliceRuleStepsAt rules₂ premIdxs premises σ curLen ss (lineMap ++ [targetIdx])
  | .rule idx₂ ps₂ τ₂ :: ss, lineMap =>
      let s' : GenFregeStep L :=
        .rule idx₂ (ps₂.map (fun q => lineMap.getD q 0)) (fun v => L.subst σ (τ₂ v))
      let res := spliceRuleStepsAt rules₂ premIdxs premises σ (curLen + 1) ss (lineMap ++ [curLen])
      (s' :: res.1, res.2)

private theorem mem_genFregeRun_of_mem {L : FormulaLang} (rules : List (GenFregeRule L))
    (ss : List (GenFregeStep L)) (acc : List L.Form) {x : L.Form} (hx : x ∈ acc) :
    x ∈ genFregeRun rules acc ss := by
  induction ss generalizing acc with
  | nil => exact hx
  | cons s ss ih => exact ih _ (List.mem_append.mpr (Or.inl hx))

private theorem langListFormSize_le_genFregeRun {L : FormulaLang} (rules : List (GenFregeRule L))
    (ss : List (GenFregeStep L)) (acc : List L.Form) :
    langListFormSize acc ≤ langListFormSize (genFregeRun rules acc ss) := by
  induction ss generalizing acc with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
      have h1 := ih (acc ++ [s.formula rules])
      have h2 : langListFormSize acc ≤ langListFormSize (acc ++ [s.formula rules]) := by
        simp only [langListFormSize, List.map_append, List.sum_append]
        exact Nat.le_add_right _ _
      exact Nat.le_trans h2 h1

private theorem spliceRuleStepsAt_spec {L : FormulaLang} (rules₂ : List (GenFregeRule L))
    (hyps₂ : List L.Form) (premIdxs : List Nat) (premises : List L.Form) (σ : Nat → L.Form)
    (_hlenP : premIdxs.length = premises.length) :
    ∀ (steps : List (GenFregeStep L)) (acc : List L.Form) (prev : List L.Form) (lineMap : List Nat),
      lineMap.length = acc.length →
      (∀ t < acc.length,
        lineMap.getD t 0 < prev.length ∧
        prev.getD (lineMap.getD t 0) L.botForm = L.subst σ (acc.getD t L.botForm)) →
      (∀ p ∈ premises, ∃ i, lookupPremIdx premIdxs premises σ (L.subst σ p) = some i ∧
        i < prev.length ∧ prev.getD i L.botForm = L.subst σ p) →
      genFregeStepsValid premises rules₂ acc steps = true →
      let out := spliceRuleStepsAt rules₂ premIdxs premises σ prev.length steps lineMap
      genFregeStepsValid hyps₂ rules₂ prev out.1 = true ∧
        out.1.length ≤ steps.length ∧
        (genFregeRun rules₂ prev out.1).length = prev.length + out.1.length ∧
        (∀ t < (genFregeRun rules₂ acc steps).length,
          out.2.getD t 0 < (genFregeRun rules₂ prev out.1).length ∧
          (genFregeRun rules₂ prev out.1).getD (out.2.getD t 0) L.botForm =
            L.subst σ ((genFregeRun rules₂ acc steps).getD t L.botForm)) ∧
        (∀ s' ∈ out.1, ∃ g ∈ genFregeRun rules₂ acc steps, s'.formula rules₂ = L.subst σ g) := by
  intro steps
  induction steps with
  | nil =>
      intro acc prev lineMap _ hagree _ _
      refine ⟨rfl, Nat.le_refl _, rfl, hagree, fun _ hs => by cases hs⟩
  | cons s ss ih =>
      intro acc prev lineMap hlenM hagree hprems hval
      simp only [genFregeStepsValid, Bool.and_eq_true] at hval
      cases s with
      | hyp p =>
          have hpMem : p ∈ premises := of_decide_eq_true hval.1
          obtain ⟨i, hlu, hi_lt, hi_eq⟩ := hprems p hpMem
          dsimp only [spliceRuleStepsAt]
          have htar : (lookupPremIdx premIdxs premises σ (L.subst σ p)).getD 0 = i := by
            rw [hlu]; rfl
          rw [htar]
          let f0 := (GenFregeStep.hyp p).formula rules₂
          have hagree' : ∀ t < (acc ++ [f0]).length,
              (lineMap ++ [i]).getD t 0 < prev.length ∧
              prev.getD ((lineMap ++ [i]).getD t 0) L.botForm =
                L.subst σ ((acc ++ [f0]).getD t L.botForm) := by
            intro t ht
            rw [List.length_append, List.length_singleton] at ht
            rcases Decidable.em (t < acc.length) with hlt | hlt
            · have hm1 : (lineMap ++ [i]).getD t 0 = lineMap.getD t 0 := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlenM ▸ hlt)]
              have ha1 : (acc ++ [f0]).getD t L.botForm = acc.getD t L.botForm := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
              rw [hm1, ha1]
              exact hagree t hlt
            · have hteq : t = acc.length := by omega
              subst hteq
              have hm2 : (lineMap ++ [i]).getD acc.length 0 = i := by
                simp only [List.getD_eq_getElem?_getD, ← hlenM,
                  List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              have ha2 : (acc ++ [f0]).getD acc.length L.botForm = p := by
                simp only [f0, GenFregeStep.formula, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              rw [hm2, ha2]
              exact ⟨hi_lt, hi_eq⟩
          have hih := ih (acc ++ [f0]) prev (lineMap ++ [i]) (by simp [hlenM]) hagree' hprems hval.2
          refine ⟨hih.1, Nat.le_trans hih.2.1 (Nat.le_succ _), hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2⟩
      | rule idx₂ ps₂ τ₂ =>
          dsimp only [spliceRuleStepsAt]
          let s' : GenFregeStep L :=
            .rule idx₂ (ps₂.map (fun q => lineMap.getD q 0)) (fun v => L.subst σ (τ₂ v))
          have hsVal : s'.isValid hyps₂ rules₂ prev = true := by
            have hv := hval.1
            dsimp only [GenFregeStep.isValid] at hv
            rcases Decidable.em (idx₂ < rules₂.length) with hidx | hidx
            · rw [dite_eq_left_of_eq_true (eq_true hidx)] at hv
              dsimp only [s', GenFregeStep.isValid]
              rw [dite_eq_left_of_eq_true (eq_true hidx)]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
              refine ⟨by simpa using hv.1, List.all_eq_true.mpr fun pair hpair => ?_⟩
              let zp := List.zip (ps₂.map (fun q => lineMap.getD q 0)) rules₂[idx₂].premises
              have hlenZ : zp.length = ps₂.length := by
                simp [zp, List.length_zip, hv.1]
              obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hpair
              have hk_ps : k < ps₂.length := by rw [← hlenZ]; exact hk_lt
              have hk_pr : k < rules₂[idx₂].premises.length := by rw [← hv.1]; exact hk_ps
              let zp0 := List.zip ps₂ rules₂[idx₂].premises
              have hk_zip0 : k < zp0.length := by
                simp only [zp0, List.length_zip]
                omega
              have hz0 := List.all_eq_true.mp hv.2 zp0[k] (List.getElem_mem hk_zip0)
              simp only [zp0, List.getElem_zip, Bool.and_eq_true, decide_eq_true_eq] at hz0
              simp only [zp, List.getElem_zip, List.getElem_map, Bool.and_eq_true, decide_eq_true_eq]
              have hag := hagree ps₂[k] hz0.1
              refine ⟨hag.1, ?_⟩
              rw [hag.2, hz0.2, L.subst_comp]
            · rw [dite_eq_right_of_eq_false (eq_false hidx)] at hv; cases hv
          have hsForm : s'.formula rules₂ =
              L.subst σ ((GenFregeStep.rule idx₂ ps₂ τ₂).formula rules₂) := by
            have hv := hval.1
            dsimp only [GenFregeStep.isValid] at hv
            rcases Decidable.em (idx₂ < rules₂.length) with hidx | hidx
            · dsimp only [s', GenFregeStep.formula]
              rw [dite_eq_left_of_eq_true (eq_true hidx),
                  dite_eq_left_of_eq_true (eq_true hidx), L.subst_comp]
            · rw [dite_eq_right_of_eq_false (eq_false hidx)] at hv; cases hv
          let f0 := (GenFregeStep.rule idx₂ ps₂ τ₂).formula rules₂
          let acc' := acc ++ [f0]
          let prev' := prev ++ [s'.formula rules₂]
          have hlenP' : prev'.length = prev.length + 1 := by simp [prev']
          have hagree' : ∀ t < acc'.length,
              (lineMap ++ [prev.length]).getD t 0 < prev'.length ∧
              prev'.getD ((lineMap ++ [prev.length]).getD t 0) L.botForm =
                L.subst σ (acc'.getD t L.botForm) := by
            intro t ht
            rw [List.length_append, List.length_singleton] at ht
            rcases Decidable.em (t < acc.length) with hlt | hlt
            · have hm1 : (lineMap ++ [prev.length]).getD t 0 = lineMap.getD t 0 := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlenM ▸ hlt)]
              have ha1 : acc'.getD t L.botForm = acc.getD t L.botForm := by
                simp only [acc', List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
              have hag := hagree t hlt
              rw [hm1, ha1]
              refine ⟨by omega, ?_⟩
              have hltP := hag.1
              dsimp only [prev']
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hltP,
                  ← List.getD_eq_getElem?_getD]
              exact hag.2
            · have hteq : t = acc.length := by omega
              subst hteq
              have hm2 : (lineMap ++ [prev.length]).getD acc.length 0 = prev.length := by
                simp only [List.getD_eq_getElem?_getD, ← hlenM,
                  List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              have ha2 : acc'.getD acc.length L.botForm = f0 := by
                simp only [acc', List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              have hp2 : prev'.getD prev.length L.botForm = s'.formula rules₂ := by
                simp only [prev', List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              rw [hm2, ha2, hp2, hsForm]
              exact ⟨by omega, rfl⟩
          have hprems' : ∀ p ∈ premises, ∃ i, lookupPremIdx premIdxs premises σ (L.subst σ p) = some i ∧
              i < prev'.length ∧ prev'.getD i L.botForm = L.subst σ p := by
            intro p hp
            obtain ⟨i, hlu, hilt, hieq⟩ := hprems p hp
            refine ⟨i, hlu, by omega, ?_⟩
            dsimp only [prev']
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt,
                ← List.getD_eq_getElem?_getD]
            exact hieq
          have hih := ih acc' prev' (lineMap ++ [prev.length]) (by simp [hlenM, acc']) hagree' hprems' hval.2
          rw [← hlenP']
          refine ⟨?_, ?_, ?_, hih.2.2.2.1, ?_⟩
          · simp only [genFregeStepsValid, Bool.and_eq_true]
            exact ⟨hsVal, hih.1⟩
          · simp only [List.length_cons]
            have hle := hih.2.1
            omega
          · simp only [genFregeRun, List.length_cons]
            rw [hih.2.2.1, hlenP']
            omega
          · intro s₀ hs₀
            rcases List.mem_cons.mp hs₀ with rfl | hs_rest
            · exact ⟨f0, mem_genFregeRun_of_mem rules₂ ss acc' (by simp [acc']), hsForm⟩
            · exact hih.2.2.2.2 s₀ hs_rest

/-- Constant overhead factor for translating `GenFregeDeriv S₁` into `S₂`:
maximum line count and symbol size across `S₂`-derivations of every rule in `S₁.rules`. -/
def translationLineFactor {L : FormulaLang} (S₁ S₂ : GenFregeSystem L) : Nat :=
  1 + ((List.finRange S₁.rules.length).map (fun i =>
    (S₂.complete S₁.rules[i.val] (S₁.rules_sound _ (List.getElem_mem i.isLt))).steps.length)).foldl max 0

/-- Maximum `proofSize` of `S₂`-derivations simulating each rule of `S₁` (plus `1`). -/
def translationRuleMaxSize {L : FormulaLang} (S₁ S₂ : GenFregeSystem L) : Nat :=
  1 + ((List.finRange S₁.rules.length).map (fun i =>
    (S₂.complete S₁.rules[i.val] (S₁.rules_sound _ (List.getElem_mem i.isLt))).proofSize)).foldl max 0

/-- Maximum premise count across all rules in `S₁` (plus `1`). -/
def maxRulePremises {L : FormulaLang} (S₁ : GenFregeSystem L) : Nat :=
  1 + (S₁.rules.map (fun r => r.premises.length)).foldl max 0

/-- Combined linear simulation constant `C(S₁, S₂)` for rule-set translation. -/
def cookReckhowRuleSimConst {L : FormulaLang} (S₁ S₂ : GenFregeSystem L) : Nat :=
  (translationLineFactor S₁ S₂ + 2) *
    (translationRuleMaxSize S₁ S₂ * (maxRulePremises S₁ + L.formSize L.botForm + 2))

private theorem foldl_max_le {xs : List Nat} {x : Nat} (init : Nat) (h : x ∈ xs) :
    x ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => cases h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | hm
      · have hmon : ∀ (zs : List Nat) (a : Nat), a ≤ zs.foldl max a := by
          intro zs a
          induction zs generalizing a with
          | nil => exact Nat.le_refl a
          | cons z zs ihz =>
              exact Nat.le_trans (Nat.le_max_left a z) (ihz (max a z))
        exact Nat.le_trans (Nat.le_max_right init x) (hmon ys (max init x))
      · exact ih (max init y) hm

private theorem sum_prem_eq_listFormSize {L : FormulaLang} (prev : List L.Form)
    (σ : Nat → L.Form) :
    ∀ (premIdxs : List Nat) (premises : List L.Form),
      premIdxs.length = premises.length →
      ((List.zip premIdxs premises).all fun (pi, p) =>
        decide (pi < prev.length) && decide (prev.getD pi L.botForm = L.subst σ p)) = true →
      langListFormSize (premises.map (L.subst σ)) =
        (premIdxs.map (fun pi => L.formSize (prev.getD pi L.botForm))).sum
  | [], [], _, _ => by simp [langListFormSize]
  | pi :: pis, p :: ps, hlen, hall => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      simp only [langListFormSize, List.map_cons, List.sum_cons]
      have ih := sum_prem_eq_listFormSize prev σ pis ps hlen hall.2
      simp only [langListFormSize] at ih
      rw [← hall.1.2, ih]
  | [], _ :: _, hlen, _ => by cases hlen
  | _ :: _, [], hlen, _ => by cases hlen

private def translateStepsLoop {L : FormulaLang} (S₁ S₂ : GenFregeSystem L)
    (hyps : List L.Form) :
    List (GenFregeStep L) → List L.Form → List L.Form → List Nat →
      List (GenFregeStep L) × List Nat
  | [], _, _, lineMap => ([], lineMap)
  | .hyp φ :: ss, origPrev, prev, lineMap =>
      let s' : GenFregeStep L := .hyp φ
      let nextOrig := origPrev ++ [φ]
      let nextPrev := prev ++ [φ]
      let res := translateStepsLoop S₁ S₂ hyps ss nextOrig nextPrev (lineMap ++ [prev.length])
      (s' :: res.1, res.2)
  | .rule idx premIdxs σ :: ss, origPrev, prev, lineMap =>
      if h : idx < S₁.rules.length then
        let r := S₁.rules[idx]
        let d_r := S₂.complete r (S₁.rules_sound r (List.getElem_mem h))
        let σ' := normRuleSubst r σ
        let mappedPrems := premIdxs.map (fun q => lineMap.getD q 0)
        let sp := spliceRuleStepsAt S₂.rules mappedPrems r.premises σ' prev.length d_r.steps []
        let nextOrig := origPrev ++ [L.subst σ r.concl]
        let nextPrev := genFregeRun S₂.rules prev sp.1
        let lastR := sp.2.getD (d_r.steps.length - 1) 0
        let res := translateStepsLoop S₁ S₂ hyps ss nextOrig nextPrev (lineMap ++ [lastR])
        (sp.1 ++ res.1, res.2)
      else ([], lineMap)

private theorem translateStepsLoop_spec {L : FormulaLang} (S₁ S₂ : GenFregeSystem L)
    (hyps : List L.Form) :
    ∀ (steps : List (GenFregeStep L)) (origPrev prev : List L.Form) (lineMap : List Nat),
      lineMap.length = origPrev.length →
      (∀ k < origPrev.length,
        lineMap.getD k 0 < prev.length ∧
        prev.getD (lineMap.getD k 0) L.botForm = origPrev.getD k L.botForm) →
      genFregeStepsValid hyps S₁.rules origPrev steps = true →
      let out := translateStepsLoop S₁ S₂ hyps steps origPrev prev lineMap
      genFregeStepsValid hyps S₂.rules prev out.1 = true ∧
        out.1.length ≤ translationLineFactor S₁ S₂ * steps.length ∧
        (∀ k < (genFregeRun S₁.rules origPrev steps).length,
          out.2.getD k 0 < (genFregeRun S₂.rules prev out.1).length ∧
          (genFregeRun S₂.rules prev out.1).getD (out.2.getD k 0) L.botForm =
            (genFregeRun S₁.rules origPrev steps).getD k L.botForm) ∧
        langListFormSize (genFregeRun S₂.rules prev out.1) - langListFormSize prev ≤
          cookReckhowRuleSimConst S₁ S₂ * genFregeStepWeightAux S₁.rules origPrev steps := by
  intro steps
  induction steps with
  | nil =>
      intro origPrev prev lineMap _ hagree _
      refine ⟨rfl, Nat.zero_le _, hagree, ?_⟩
      simp [translateStepsLoop, genFregeRun, genFregeStepWeightAux]
  | cons s ss ih =>
      intro origPrev prev lineMap hlenM hagree hval
      simp only [genFregeStepsValid, Bool.and_eq_true] at hval
      cases s with
      | hyp φ =>
          have hmem : φ ∈ hyps := of_decide_eq_true hval.1
          dsimp only [translateStepsLoop]
          let nextOrig := origPrev ++ [φ]
          let nextPrev := prev ++ [φ]
          have hagree' : ∀ k < nextOrig.length,
              (lineMap ++ [prev.length]).getD k 0 < nextPrev.length ∧
              nextPrev.getD ((lineMap ++ [prev.length]).getD k 0) L.botForm =
                nextOrig.getD k L.botForm := by
            intro k hk
            rw [List.length_append, List.length_singleton] at hk
            rcases Decidable.em (k < origPrev.length) with hlt | hlt
            · have hm1 : (lineMap ++ [prev.length]).getD k 0 = lineMap.getD k 0 := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlenM ▸ hlt)]
              have ho1 : nextOrig.getD k L.botForm = origPrev.getD k L.botForm := by
                simp only [nextOrig, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
              have hk0 := hagree k hlt
              rw [hm1, ho1]
              refine ⟨?_, ?_⟩
              · dsimp only [nextPrev]
                rw [List.length_append, List.length_singleton]
                have := hk0.1; omega
              dsimp only [nextPrev]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk0.1,
                ← List.getD_eq_getElem?_getD]
              exact hk0.2
            · have hkeq : k = origPrev.length := by omega
              subst hkeq
              have hm2 : (lineMap ++ [prev.length]).getD origPrev.length 0 = prev.length := by
                simp only [List.getD_eq_getElem?_getD, ← hlenM,
                  List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              have ho2 : nextOrig.getD origPrev.length L.botForm = φ := by
                simp only [nextOrig, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              have hp2 : nextPrev.getD prev.length L.botForm = φ := by
                simp only [nextPrev, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              rw [hm2, ho2, hp2]
              exact ⟨by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _,
                rfl⟩
          have hih := ih nextOrig nextPrev (lineMap ++ [prev.length])
            (by simp [nextOrig, hlenM]) hagree' hval.2
          have h1leC : 1 ≤ translationLineFactor S₁ S₂ := by
            dsimp only [translationLineFactor]; omega
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [genFregeStepsValid, Bool.and_eq_true]
            exact ⟨decide_eq_true hmem, hih.1⟩
          · simp only [List.length_cons]
            have h1 := hih.2.1
            dsimp only [nextOrig, nextPrev] at h1
            rw [Nat.mul_add, Nat.mul_one]
            omega
          · simpa only [genFregeRun, GenFregeStep.formula] using hih.2.2.1
          · have hdiff := hih.2.2.2
            simp only [genFregeRun, GenFregeStep.formula] at hdiff ⊢
            have hnp : langListFormSize nextPrev = langListFormSize prev + L.formSize φ := by
              simp [nextPrev, langListFormSize, List.map_append, List.sum_append]
            have h1c : 1 ≤ cookReckhowRuleSimConst S₁ S₂ := by
              dsimp only [cookReckhowRuleSimConst, translationLineFactor,
                translationRuleMaxSize, maxRulePremises]
              exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
            have hmono : langListFormSize nextPrev ≤
                langListFormSize (genFregeRun S₂.rules nextPrev
                  (translateStepsLoop S₁ S₂ hyps ss nextOrig nextPrev
                    (lineMap ++ [prev.length])).1) :=
              langListFormSize_le_genFregeRun S₂.rules _ nextPrev
            change langListFormSize (genFregeRun S₂.rules nextPrev
                  (translateStepsLoop S₁ S₂ hyps ss nextOrig nextPrev
                    (lineMap ++ [prev.length])).1) - langListFormSize prev ≤
              cookReckhowRuleSimConst S₁ S₂ *
                (L.formSize φ + genFregeStepWeightAux S₁.rules nextOrig ss)
            rw [Nat.mul_add]
            have h1w : L.formSize φ ≤ cookReckhowRuleSimConst S₁ S₂ * L.formSize φ :=
              Nat.le_mul_of_pos_left _ h1c
            omega
      | rule idx premIdxs σ =>
          have hv0 := hval.1
          dsimp only [GenFregeStep.isValid] at hv0
          rcases Decidable.em (idx < S₁.rules.length) with hidx | hidx
          · rw [dite_eq_left_of_eq_true (eq_true hidx)] at hv0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hv0
            rcases hv0 with ⟨hlenP, hallP⟩
            dsimp only [translateStepsLoop]
            rw [dite_eq_left_of_eq_true (eq_true hidx)]
            set r := S₁.rules[idx]
            set d_r := S₂.complete r (S₁.rules_sound r (List.getElem_mem hidx))
            set σ' := normRuleSubst r σ
            set mappedPrems := premIdxs.map (fun q => lineMap.getD q 0)
            have hmapLen : mappedPrems.length = r.premises.length := by
              simp [mappedPrems, hlenP]
            have hprems : ∀ p ∈ r.premises,
                ∃ i, lookupPremIdx mappedPrems r.premises σ' (L.subst σ' p) = some i ∧
                  i < prev.length ∧ prev.getD i L.botForm = L.subst σ' p := by
              intro p hp
              obtain ⟨i, hlu, k, hk_lt, hget, hpk⟩ :=
                lookupPremIdx_mem_isSome mappedPrems r.premises σ' hmapLen hp
              rw [List.length_map] at hk_lt
              let zp := List.zip premIdxs r.premises
              have hk_zip : k < zp.length := by
                simp only [zp, List.length_zip]
                omega
              have hz := List.all_eq_true.mp hallP zp[k] (List.getElem_mem hk_zip)
              simp only [zp, List.getElem_zip, Bool.and_eq_true, decide_eq_true_eq] at hz
              have hag := hagree premIdxs[k] hz.1
              have hi_eq : i = lineMap.getD premIdxs[k] 0 := by
                rw [← hget]; simp [mappedPrems]
              refine ⟨lineMap.getD premIdxs[k] 0, hi_eq ▸ hlu, hag.1, ?_⟩
              rw [hag.2, hz.2]
              have hk_r : k < r.premises.length := by omega
              have hmem_k : r.premises[k] ∈ r.premises := List.getElem_mem hk_r
              have hpk' : r.premises[k]! = r.premises[k] := getElem!_pos r.premises k hk_r
              rw [← subst_normRuleSubst_prem r σ hmem_k,
                show normRuleSubst r σ = σ' from rfl, ← hpk']
              exact hpk
            have hsp := spliceRuleStepsAt_spec S₂.rules hyps mappedPrems r.premises σ' hmapLen
              d_r.steps [] prev [] rfl (fun _ h => False.elim (Nat.not_lt_zero _ h)) hprems d_r.valid
            set sp := spliceRuleStepsAt S₂.rules mappedPrems r.premises σ' prev.length d_r.steps []
            set nextOrig := origPrev ++ [L.subst σ r.concl]
            set nextPrev := genFregeRun S₂.rules prev sp.1
            set lastR := sp.2.getD (d_r.steps.length - 1) 0
            have hposDr : 0 < d_r.steps.length := List.length_pos_of_ne_nil d_r.nonempty
            have hltDr : d_r.steps.length - 1 < (genFregeRun S₂.rules [] d_r.steps).length := by
              rw [genFregeRun_length, List.length_nil, Nat.zero_add]
              exact Nat.sub_lt hposDr Nat.one_pos
            have hlastSp := hsp.2.2.2.1 (d_r.steps.length - 1) hltDr
            rw [d_r.last_eq, subst_normRuleSubst_concl r σ] at hlastSp
            have hagree' : ∀ k < nextOrig.length,
                (lineMap ++ [lastR]).getD k 0 < nextPrev.length ∧
                nextPrev.getD ((lineMap ++ [lastR]).getD k 0) L.botForm =
                  nextOrig.getD k L.botForm := by
              intro k hk
              rw [List.length_append, List.length_singleton] at hk
              rcases Decidable.em (k < origPrev.length) with hlt | hlt
              · have hm1 : (lineMap ++ [lastR]).getD k 0 = lineMap.getD k 0 := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlenM ▸ hlt)]
                have ho1 : nextOrig.getD k L.botForm = origPrev.getD k L.botForm := by
                  simp only [nextOrig, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
                have hk0 := hagree k hlt
                rw [hm1, ho1]
                refine ⟨by rw [show nextPrev = genFregeRun S₂.rules prev sp.1 from rfl, hsp.2.2.1]; omega, ?_⟩
                dsimp only [nextPrev]
                rw [genFregeRun_getD_prefix S₂.rules prev sp.1 _ hk0.1]
                exact hk0.2
              · have hkeq : k = origPrev.length := by omega
                subst hkeq
                have hm2 : (lineMap ++ [lastR]).getD origPrev.length 0 = lastR := by
                  simp only [List.getD_eq_getElem?_getD, ← hlenM,
                    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                    List.getElem?_cons_zero, Option.getD_some]
                have ho2 : nextOrig.getD origPrev.length L.botForm = L.subst σ r.concl := by
                  simp only [nextOrig, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                    List.getElem?_cons_zero, Option.getD_some]
                rw [hm2, ho2]
                exact hlastSp
            have hformEq : (GenFregeStep.rule idx premIdxs σ).formula S₁.rules = L.subst σ r.concl := by
              dsimp only [GenFregeStep.formula]
              rw [dite_eq_left_of_eq_true (eq_true hidx)]
            have hih := ih nextOrig nextPrev (lineMap ++ [lastR]) (by simp [nextOrig, hlenM]) hagree'
              (by simpa [nextOrig, hformEq] using hval.2)
            have hdr_le_fac : d_r.steps.length ≤ translationLineFactor S₁ S₂ := by
              dsimp only [translationLineFactor]
              have hmemF : d_r.steps.length ∈ (List.finRange S₁.rules.length).map (fun i =>
                  (S₂.complete S₁.rules[i.val] (S₁.rules_sound _ (List.getElem_mem i.isLt))).steps.length) :=
                List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩
              exact Nat.le_trans (foldl_max_le 0 hmemF) (by omega)
            have hdr_sz_le : d_r.proofSize ≤ translationRuleMaxSize S₁ S₂ := by
              dsimp only [translationRuleMaxSize]
              have hmemF : d_r.proofSize ∈ (List.finRange S₁.rules.length).map (fun i =>
                  (S₂.complete S₁.rules[i.val] (S₁.rules_sound _ (List.getElem_mem i.isLt))).proofSize) :=
                List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩
              exact Nat.le_trans (foldl_max_le 0 hmemF) (by omega)
            set M := L.formSize (L.subst σ r.concl) +
              langListFormSize (r.premises.map (L.subst σ)) + L.formSize L.botForm
            have hM_pos : 1 ≤ M := by
              have := L.formSize_pos L.botForm; omega
            have hstepW : (GenFregeStep.rule idx premIdxs σ).stepWeight S₁.rules origPrev =
                L.formSize (L.subst σ r.concl) +
                  (premIdxs.map (fun pi => L.formSize (origPrev.getD pi L.botForm))).sum := by
              simp [GenFregeStep.stepWeight, hformEq]
            have hpremsSum : langListFormSize (r.premises.map (L.subst σ)) =
                (premIdxs.map (fun pi => L.formSize (origPrev.getD pi L.botForm))).sum :=
              sum_prem_eq_listFormSize origPrev σ premIdxs r.premises hlenP hallP
            have hM_eq : M = (GenFregeStep.rule idx premIdxs σ).stepWeight S₁.rules origPrev +
                L.formSize L.botForm := by
              omega
            have hsp_sum : langListFormSize nextPrev - langListFormSize prev ≤
                cookReckhowRuleSimConst S₁ S₂ *
                  (GenFregeStep.rule idx premIdxs σ).stepWeight S₁.rules origPrev := by
              have hdiff_run : ∀ (accP : List L.Form) (xs : List (GenFregeStep L)),
                  (∀ s ∈ xs, L.formSize (s.formula S₂.rules) ≤ translationRuleMaxSize S₁ S₂ * M) →
                  langListFormSize (genFregeRun S₂.rules accP xs) - langListFormSize accP ≤
                    xs.length * (translationRuleMaxSize S₁ S₂ * M) := by
                intro accP xs hxs
                induction xs generalizing accP with
                | nil => simp [genFregeRun]
                | cons y ys ihy =>
                    have hy_le : L.formSize (y.formula S₂.rules) ≤ translationRuleMaxSize S₁ S₂ * M :=
                      hxs y List.mem_cons_self
                    have htail := ihy (accP ++ [y.formula S₂.rules])
                      (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
                    have hacc : langListFormSize (accP ++ [y.formula S₂.rules]) =
                        langListFormSize accP + L.formSize (y.formula S₂.rules) := by
                      simp [langListFormSize, List.map_append, List.sum_append]
                    have hmono := langListFormSize_le_genFregeRun S₂.rules ys
                      (accP ++ [y.formula S₂.rules])
                    simp only [genFregeRun, List.length_cons]
                    rw [Nat.succ_mul]
                    omega
              have hxs_bound : ∀ s ∈ sp.1,
                  L.formSize (s.formula S₂.rules) ≤ translationRuleMaxSize S₁ S₂ * M := by
                intro s hs_mem
                obtain ⟨g, hg, hsg⟩ := hsp.2.2.2.2 s hs_mem
                rw [hsg]
                have hg_le : L.formSize g ≤ d_r.proofSize := formSize_le_langListFormSize hg
                have hsub_le := L.formSize_subst_le σ' g M hM_pos (fun v _ => formSize_normRuleSubst_le r σ v)
                calc L.formSize (L.subst σ' g)
                    ≤ L.formSize g * M := hsub_le
                  _ ≤ d_r.proofSize * M := Nat.mul_le_mul_right M hg_le
                  _ ≤ translationRuleMaxSize S₁ S₂ * M := Nat.mul_le_mul_right M hdr_sz_le
              have hd1 := hdiff_run prev sp.1 hxs_bound
              have hlen_sp : sp.1.length ≤ translationLineFactor S₁ S₂ := Nat.le_trans hsp.2.1 hdr_le_fac
              have hsw_pos : 0 < (GenFregeStep.rule idx premIdxs σ).stepWeight S₁.rules origPrev := by
                rw [hstepW]; have := L.formSize_pos (L.subst σ r.concl); omega
              have hM_le : M ≤ (1 + L.formSize L.botForm) *
                  (GenFregeStep.rule idx premIdxs σ).stepWeight S₁.rules origPrev := by
                rw [hM_eq, Nat.add_mul, Nat.one_mul]
                exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hsw_pos) _
              calc langListFormSize nextPrev - langListFormSize prev
                  ≤ sp.1.length * (translationRuleMaxSize S₁ S₂ * M) := hd1
                _ ≤ translationLineFactor S₁ S₂ * (translationRuleMaxSize S₁ S₂ * M) :=
                    Nat.mul_le_mul_right _ hlen_sp
                _ ≤ translationLineFactor S₁ S₂ * (translationRuleMaxSize S₁ S₂ *
                      ((1 + L.formSize L.botForm) *
                        (GenFregeStep.rule idx premIdxs σ).stepWeight S₁.rules origPrev)) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM_le)
                _ ≤ (translationLineFactor S₁ S₂ + 2) * (translationRuleMaxSize S₁ S₂ *
                      ((maxRulePremises S₁ + L.formSize L.botForm + 2) *
                        (GenFregeStep.rule idx premIdxs σ).stepWeight S₁.rules origPrev)) := by
                    apply Nat.mul_le_mul (by omega)
                    apply Nat.mul_le_mul_left
                    apply Nat.mul_le_mul_right
                    omega
                _ = cookReckhowRuleSimConst S₁ S₂ *
                      (GenFregeStep.rule idx premIdxs σ).stepWeight S₁.rules origPrev := by
                    dsimp only [cookReckhowRuleSimConst]
                    simp only [Nat.mul_assoc]
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [genFregeStepsValid_append, hsp.1, Bool.true_and]
              exact hih.1
            · rw [List.length_append]
              have h1 := hsp.2.1
              have h2 := hih.2.1
              simp only [List.length_cons]
              rw [Nat.mul_add, Nat.mul_one]
              omega
            · simp only [genFregeRun, hformEq]
              rw [genFregeRun_append]
              exact hih.2.2.1
            · rw [genFregeRun_append]
              have hdiff2 := hih.2.2.2
              simp only [genFregeStepWeightAux, hformEq] at hdiff2 ⊢
              have hle1 : langListFormSize prev ≤ langListFormSize nextPrev :=
                langListFormSize_le_genFregeRun S₂.rules sp.1 prev
              have hle2 : langListFormSize nextPrev ≤
                  langListFormSize (genFregeRun S₂.rules nextPrev
                    (translateStepsLoop S₁ S₂ hyps ss nextOrig nextPrev (lineMap ++ [lastR])).1) :=
                langListFormSize_le_genFregeRun S₂.rules _ nextPrev
              change langListFormSize (genFregeRun S₂.rules nextPrev
                  (translateStepsLoop S₁ S₂ hyps ss nextOrig nextPrev (lineMap ++ [lastR])).1) -
                langListFormSize prev ≤
                cookReckhowRuleSimConst S₁ S₂ *
                  ((GenFregeStep.rule idx premIdxs σ).stepWeight S₁.rules origPrev +
                    genFregeStepWeightAux S₁.rules nextOrig ss)
              rw [Nat.mul_add]
              omega
          · rw [dite_eq_right_of_eq_false (eq_false hidx)] at hv0; cases hv0

private theorem genFregeStep_isValid_mono {L : FormulaLang} {hyps : List L.Form}
    {rules : List (GenFregeRule L)} {pref prev : List L.Form} {s : GenFregeStep L}
    (hlen : pref.length ≤ prev.length)
    (hpref : ∀ k < pref.length, prev.getD k L.botForm = pref.getD k L.botForm)
    (hs : s.isValid hyps rules pref = true) :
    s.isValid hyps rules prev = true := by
  cases s with
  | hyp φ => exact hs
  | rule idx premIdxs σ =>
      dsimp only [GenFregeStep.isValid] at hs ⊢
      rcases Decidable.em (idx < rules.length) with hidx | hidx
      · rw [dite_eq_left_of_eq_true (eq_true hidx)] at hs ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
        refine ⟨hs.1, List.all_eq_true.mpr fun pair hpair => ?_⟩
        have hz := List.all_eq_true.mp hs.2 pair hpair
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hz ⊢
        refine ⟨by omega, ?_⟩
        rw [hpref pair.1 hz.1]
        exact hz.2
      · rw [dite_eq_right_of_eq_false (eq_false hidx)] at hs; cases hs

private theorem genFregeStepsValid_step_at {L : FormulaLang} {hyps : List L.Form}
    {rules : List (GenFregeRule L)} (prev : List L.Form) (steps : List (GenFregeStep L))
    (hv : genFregeStepsValid hyps rules prev steps = true) :
    ∀ (i : Nat) (hi : i < steps.length),
      let pref := genFregeRun rules prev (steps.take i)
      steps[i].isValid hyps rules pref = true ∧
      (genFregeRun rules prev steps).getD (prev.length + i) L.botForm = steps[i].formula rules := by
  induction steps generalizing prev with
  | nil => intro i hi; cases hi
  | cons s ss ih =>
      intro i hi
      simp only [genFregeStepsValid, Bool.and_eq_true] at hv
      cases i with
      | zero =>
          refine ⟨hv.1, ?_⟩
          simp only [genFregeRun, List.getElem_cons_zero, Nat.add_zero]
          rw [genFregeRun_getD_prefix rules (prev ++ [s.formula rules]) ss prev.length
            (by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _)]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      | succ i' =>
          have hih := ih (prev ++ [s.formula rules]) hv.2 i' (by simpa using Nat.succ_lt_succ_iff.mp hi)
          have hlen1 : (prev ++ [s.formula rules]).length + i' = prev.length + (i' + 1) := by
            simp; omega
          dsimp only at hih ⊢
          rw [hlen1] at hih
          exact hih

/-- Explicit computable translation turning any `S₁`-derivation into an `S₂`-derivation of the
exact same formula (`translateGenFrege`). -/
def translateGenFrege {L : FormulaLang} (S₁ S₂ : GenFregeSystem L)
    {hyps : List L.Form} {goal : L.Form} (π : GenFregeDeriv S₁.rules hyps goal) :
    GenFregeDeriv S₂.rules hyps goal :=
  let out := translateStepsLoop S₁ S₂ hyps π.steps [] [] []
  have hspec := translateStepsLoop_spec S₁ S₂ hyps π.steps [] [] [] rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) π.valid
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt1 : π.steps.length - 1 < (genFregeRun S₁.rules [] π.steps).length := by
    rw [genFregeRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hlast := hspec.2.2.1 (π.steps.length - 1) hlt1
  let lastIdx := out.2.getD (π.steps.length - 1) 0
  have hlt2 : lastIdx < out.1.length := by
    have hrunL : (genFregeRun S₂.rules [] out.1).length = out.1.length := by
      rw [genFregeRun_length, List.length_nil, Nat.zero_add]
    exact hrunL ▸ hlast.1
  let sLast := out.1.getD lastIdx (.hyp goal)
  have hsLast_eq : sLast = out.1[lastIdx] := by
    simp only [sLast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
  have hat := genFregeStepsValid_step_at [] out.1 hspec.1 lastIdx hlt2
  let run1 := genFregeRun S₂.rules [] out.1
  have hsLast_val : sLast.isValid hyps S₂.rules run1 = true := by
    rw [hsLast_eq]
    refine genFregeStep_isValid_mono ?_ ?_ hat.1
    · simp only [run1, genFregeRun_length, List.length_nil, Nat.zero_add, List.length_take]
      omega
    · intro k hk
      have htake : out.1 = out.1.take lastIdx ++ out.1.drop lastIdx := (List.take_append_drop lastIdx out.1).symm
      rw [show run1 = genFregeRun S₂.rules [] (out.1.take lastIdx ++ out.1.drop lastIdx) from
        congrArg (genFregeRun S₂.rules []) htake, genFregeRun_append]
      exact genFregeRun_getD_prefix S₂.rules _ _ k hk
  have hsLast_form : sLast.formula S₂.rules = goal := by
    have h1 := hat.2
    simp only [List.length_nil, Nat.zero_add] at h1
    rw [hsLast_eq, ← h1, show (genFregeRun S₂.rules [] out.1).getD lastIdx L.botForm =
      (genFregeRun S₁.rules [] π.steps).getD (π.steps.length - 1) L.botForm from hlast.2, π.last_eq]
  { steps := out.1 ++ [sLast]
    valid := by
      rw [genFregeStepsValid_append, hspec.1, Bool.true_and]
      simp only [genFregeStepsValid, Bool.and_true]
      exact hsLast_val
    nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    last_eq := by
      rw [genFregeRun_append, List.length_append, List.length_singleton, Nat.add_sub_cancel]
      have hrunL : run1.length = out.1.length := by
        simp [run1, genFregeRun_length]
      rw [← hrunL]
      dsimp only [genFregeRun]
      rw [show (run1 ++ [sLast.formula S₂.rules]).getD run1.length L.botForm = sLast.formula S₂.rules by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]]
      exact hsLast_form }

/-- Line-count bound for `translateGenFrege`: linear in `π.proofLines`. -/
theorem translateGenFrege_lines_le {L : FormulaLang} (S₁ S₂ : GenFregeSystem L)
    {hyps : List L.Form} {goal : L.Form} (π : GenFregeDeriv S₁.rules hyps goal) :
    (translateGenFrege S₁ S₂ π).proofLines ≤ (translationLineFactor S₁ S₂ + 1) * π.proofLines := by
  have hspec := translateStepsLoop_spec S₁ S₂ hyps π.steps [] [] [] rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) π.valid
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  dsimp only [translateGenFrege, GenFregeDeriv.proofLines]
  simp only [List.length_append, List.length_singleton]
  have h1 := hspec.2.1
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Step-weight bound for `translateGenFrege`: linear in `π.stepWeight`. -/
theorem translateGenFrege_size_le_stepWeight {L : FormulaLang} (S₁ S₂ : GenFregeSystem L)
    {hyps : List L.Form} {goal : L.Form} (π : GenFregeDeriv S₁.rules hyps goal) :
    (translateGenFrege S₁ S₂ π).proofSize ≤ (cookReckhowRuleSimConst S₁ S₂ + 1) * π.stepWeight := by
  have hspec := translateStepsLoop_spec S₁ S₂ hyps π.steps [] [] [] rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) π.valid
  have hdiff := hspec.2.2.2
  simp only [langListFormSize, List.map_nil, List.sum_nil, Nat.sub_zero] at hdiff
  have hlast_le : L.formSize goal ≤ π.proofSize := by
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    let run0 := genFregeRun S₁.rules [] π.steps
    have hlt : π.steps.length - 1 < run0.length := by
      dsimp only [run0]
      rw [genFregeRun_length, List.length_nil, Nat.zero_add]
      exact Nat.sub_lt hpos Nat.one_pos
    have hlastEq : run0[π.steps.length - 1] = goal := by
      have h1 := π.last_eq
      simpa [run0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] using h1
    have hmem : goal ∈ run0 := by
      rw [← hlastEq]
      exact List.getElem_mem hlt
    exact formSize_le_langListFormSize hmem
  have hpf_le_sw : π.proofSize ≤ π.stepWeight := by
    have go : ∀ (prev : List L.Form) (ss : List (GenFregeStep L)),
        langListFormSize (genFregeRun S₁.rules prev ss) - langListFormSize prev ≤
          genFregeStepWeightAux S₁.rules prev ss := by
      intro prev ss
      induction ss generalizing prev with
      | nil => dsimp only [genFregeRun, genFregeStepWeightAux]; omega
      | cons s ss ih =>
          have h1 := ih (prev ++ [s.formula S₁.rules])
          have hadd : langListFormSize (prev ++ [s.formula S₁.rules]) =
              langListFormSize prev + L.formSize (s.formula S₁.rules) := by
            simp only [langListFormSize, List.map_append, List.sum_append, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          have hsw : L.formSize (s.formula S₁.rules) ≤ s.stepWeight S₁.rules prev := by
            cases s with
            | hyp _ => exact Nat.le_refl _
            | rule _ _ _ => exact Nat.le_add_right _ _
          simp only [genFregeRun, genFregeStepWeightAux]
          omega
    simpa [GenFregeDeriv.proofSize, GenFregeDeriv.stepWeight, langListFormSize] using go [] π.steps
  dsimp only [GenFregeDeriv.proofSize]
  rw [show (translateGenFrege S₁ S₂ π).steps =
      (translateStepsLoop S₁ S₂ hyps π.steps [] [] []).1 ++
        [(translateStepsLoop S₁ S₂ hyps π.steps [] [] []).1.getD
          ((translateStepsLoop S₁ S₂ hyps π.steps [] [] []).2.getD (π.steps.length - 1) 0) (.hyp goal)] from rfl]
  rw [genFregeRun_append]
  set out := translateStepsLoop S₁ S₂ hyps π.steps [] [] []
  set run1 := genFregeRun S₂.rules [] out.1
  set lastIdx := out.2.getD (π.steps.length - 1) 0
  set sLast := out.1.getD lastIdx (.hyp goal)
  have hsLast_form : sLast.formula S₂.rules = goal := by
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt1 : π.steps.length - 1 < (genFregeRun S₁.rules [] π.steps).length := by
      rw [genFregeRun_length, List.length_nil, Nat.zero_add]
      exact Nat.sub_lt hpos Nat.one_pos
    have hlast := hspec.2.2.1 (π.steps.length - 1) hlt1
    have hrunL : run1.length = out.1.length := by simp [run1, genFregeRun_length]
    have hlt2 : lastIdx < out.1.length := hrunL ▸ hlast.1
    have hsLast_eq : sLast = out.1[lastIdx] := by
      simp only [sLast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
    have hat := genFregeStepsValid_step_at [] out.1 hspec.1 lastIdx hlt2
    have h1 := hat.2
    simp only [List.length_nil, Nat.zero_add] at h1
    rw [hsLast_eq, ← h1, hlast.2, π.last_eq]
  dsimp only [genFregeRun]
  simp only [langListFormSize, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  rw [hsLast_form]
  calc (List.map L.formSize run1).sum + L.formSize goal
      ≤ cookReckhowRuleSimConst S₁ S₂ * π.stepWeight + π.stepWeight := by
          exact Nat.add_le_add hdiff (Nat.le_trans hlast_le hpf_le_sw)
    _ = (cookReckhowRuleSimConst S₁ S₂ + 1) * π.stepWeight := by
          rw [Nat.add_mul, Nat.one_mul]

private theorem sum_prem_formSize_le_mul {L : FormulaLang} (prev : List L.Form) :
    ∀ (premIdxs : List Nat),
      (∀ pi ∈ premIdxs, L.formSize (prev.getD pi L.botForm) ≤ langListFormSize prev) →
      (premIdxs.map (fun pi => L.formSize (prev.getD pi L.botForm))).sum ≤
        premIdxs.length * langListFormSize prev
  | [], _ => by simp
  | q :: qs, h => by
      have h1 := h q List.mem_cons_self
      have h2 := sum_prem_formSize_le_mul prev qs (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Bound `stepWeight` quadratically by `proofSize` for any `GenFregeDeriv`. -/
theorem GenFregeDeriv.stepWeight_le_sq {L : FormulaLang} (S₁ : GenFregeSystem L)
    {hyps : List L.Form} {goal : L.Form} (π : GenFregeDeriv S₁.rules hyps goal) :
    π.stepWeight ≤ maxRulePremises S₁ * (π.proofSize + 1) ^ 2 := by
  have go : ∀ (prev : List L.Form) (ss : List (GenFregeStep L)),
      genFregeStepsValid hyps S₁.rules prev ss = true →
      genFregeStepWeightAux S₁.rules prev ss ≤
        (langListFormSize (genFregeRun S₁.rules prev ss) - langListFormSize prev) +
        ss.length * (maxRulePremises S₁ * langListFormSize (genFregeRun S₁.rules prev ss)) := by
    intro prev ss hval
    induction ss generalizing prev with
    | nil => dsimp only [genFregeStepWeightAux, genFregeRun]; omega
    | cons s ss ih =>
        simp only [genFregeStepsValid, Bool.and_eq_true] at hval
        have htail := ih (prev ++ [s.formula S₁.rules]) hval.2
        have hrun_eq : genFregeRun S₁.rules prev (s :: ss) =
            genFregeRun S₁.rules (prev ++ [s.formula S₁.rules]) ss := rfl
        have hmono : langListFormSize (prev ++ [s.formula S₁.rules]) ≤
            langListFormSize (genFregeRun S₁.rules (prev ++ [s.formula S₁.rules]) ss) :=
          langListFormSize_le_genFregeRun S₁.rules ss (prev ++ [s.formula S₁.rules])
        have hadd : langListFormSize (prev ++ [s.formula S₁.rules]) =
            langListFormSize prev + L.formSize (s.formula S₁.rules) := by
          simp [langListFormSize, List.map_append, List.sum_append]
        have hprev_le : langListFormSize prev ≤ langListFormSize (genFregeRun S₁.rules prev (s :: ss)) := by
          rw [hrun_eq]; exact Nat.le_trans (by omega) hmono
        have hs_extra : s.stepWeight S₁.rules prev - L.formSize (s.formula S₁.rules) ≤
            maxRulePremises S₁ * langListFormSize (genFregeRun S₁.rules prev (s :: ss)) := by
          cases s with
          | hyp _ => dsimp only [GenFregeStep.stepWeight]; omega
          | rule idx premIdxs σ =>
              have hv := hval.1
              dsimp only [GenFregeStep.isValid] at hv
              rcases Decidable.em (idx < S₁.rules.length) with hidx | hidx
              · rw [dite_eq_left_of_eq_true (eq_true hidx)] at hv
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
                have hlen_prem : premIdxs.length ≤ maxRulePremises S₁ := by
                  dsimp only [maxRulePremises]
                  have hmemP : S₁.rules[idx].premises.length ∈ S₁.rules.map (fun r => r.premises.length) :=
                    List.mem_map.mpr ⟨S₁.rules[idx], List.getElem_mem hidx, rfl⟩
                  have := foldl_max_le 0 hmemP
                  omega
                have hall_elem : ∀ pi ∈ premIdxs,
                    L.formSize (prev.getD pi L.botForm) ≤ langListFormSize prev := by
                  intro pi hpi
                  rcases Decidable.em (pi < prev.length) with hlt | hlt
                  · have hmem : prev.getD pi L.botForm ∈ prev := by
                      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                      exact List.getElem_mem hlt
                    exact formSize_le_langListFormSize hmem
                  · obtain ⟨k, hk, hpi_k⟩ := List.mem_iff_getElem.mp hpi
                    let zp := List.zip premIdxs S₁.rules[idx].premises
                    have hzk : k < zp.length := by
                      simp only [zp, List.length_zip, hv.1]
                      omega
                    have hz := List.all_eq_true.mp hv.2 zp[k] (List.getElem_mem hzk)
                    simp only [zp, List.getElem_zip, Bool.and_eq_true, decide_eq_true_eq, hpi_k] at hz
                    exact absurd hz.1 hlt
                have hsum_le := sum_prem_formSize_le_mul prev premIdxs hall_elem
                simp only [GenFregeStep.stepWeight]
                calc L.formSize ((GenFregeStep.rule idx premIdxs σ).formula S₁.rules) +
                      (premIdxs.map (fun pi => L.formSize (prev.getD pi L.botForm))).sum -
                      L.formSize ((GenFregeStep.rule idx premIdxs σ).formula S₁.rules)
                    = (premIdxs.map (fun pi => L.formSize (prev.getD pi L.botForm))).sum := by omega
                  _ ≤ premIdxs.length * langListFormSize prev := hsum_le
                  _ ≤ maxRulePremises S₁ *
                        langListFormSize (genFregeRun S₁.rules prev (.rule idx premIdxs σ :: ss)) :=
                      Nat.mul_le_mul hlen_prem hprev_le
              · rw [dite_eq_right_of_eq_false (eq_false hidx)] at hv; cases hv
        have hstep_pos : L.formSize (s.formula S₁.rules) ≤ s.stepWeight S₁.rules prev := by
          cases s with
          | hyp _ => exact Nat.le_refl _
          | rule _ _ _ => exact Nat.le_add_right _ _
        simp only [genFregeStepWeightAux, List.length_cons]
        rw [hrun_eq] at hprev_le hs_extra ⊢
        rw [hadd] at htail
        set T := langListFormSize (genFregeRun S₁.rules (prev ++ [s.formula S₁.rules]) ss)
        have hsw_eq : s.stepWeight S₁.rules prev =
            L.formSize (s.formula S₁.rules) + (s.stepWeight S₁.rules prev - L.formSize (s.formula S₁.rules)) := by
          omega
        have hterm : T - (langListFormSize prev + L.formSize (s.formula S₁.rules)) +
            L.formSize (s.formula S₁.rules) = T - langListFormSize prev := by
          have hleT : langListFormSize prev + L.formSize (s.formula S₁.rules) ≤ T := by
            rw [← hadd]; exact hmono
          omega
        have hmul1 : (ss.length + 1) * (maxRulePremises S₁ * T) =
            ss.length * (maxRulePremises S₁ * T) + maxRulePremises S₁ * T := by
          rw [Nat.add_mul, Nat.one_mul]
        calc s.stepWeight S₁.rules prev + genFregeStepWeightAux S₁.rules (prev ++ [s.formula S₁.rules]) ss
            ≤ (L.formSize (s.formula S₁.rules) + maxRulePremises S₁ * T) +
                ((T - (langListFormSize prev + L.formSize (s.formula S₁.rules))) +
                  ss.length * (maxRulePremises S₁ * T)) := by
                have := Nat.add_le_add (by omega : s.stepWeight S₁.rules prev ≤
                  L.formSize (s.formula S₁.rules) + maxRulePremises S₁ * T) htail
                exact this
          _ = (T - langListFormSize prev) + (ss.length + 1) * (maxRulePremises S₁ * T) := by
                rw [hmul1]; omega
  have h1 := go [] π.steps π.valid
  simp only [langListFormSize, List.map_nil, List.sum_nil, Nat.sub_zero] at h1
  have hlines : π.steps.length ≤ π.proofSize := π.proofLines_le_proofSize
  have h1m : 1 ≤ maxRulePremises S₁ := by dsimp only [maxRulePremises]; omega
  dsimp only [GenFregeDeriv.stepWeight, GenFregeDeriv.proofSize] at h1 ⊢
  set P := langListFormSize (genFregeRun S₁.rules [] π.steps)
  calc genFregeStepWeightAux S₁.rules [] π.steps
      ≤ P + π.steps.length * (maxRulePremises S₁ * P) := h1
    _ ≤ P + P * (maxRulePremises S₁ * P) := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlines) P
    _ ≤ maxRulePremises S₁ * P + maxRulePremises S₁ * (P * P) := by
        have hP1 : P ≤ maxRulePremises S₁ * P := Nat.le_mul_of_pos_left P h1m
        have hmul_eq : P * (maxRulePremises S₁ * P) = maxRulePremises S₁ * (P * P) := by
          rw [Nat.mul_left_comm]
        omega
    _ ≤ maxRulePremises S₁ * (P + 1) ^ 2 := by
        have hsq : P + P * P ≤ (P + 1) ^ 2 := by
          rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        calc maxRulePremises S₁ * P + maxRulePremises S₁ * (P * P)
            = maxRulePremises S₁ * (P + P * P) := (Nat.mul_add _ _ _).symm
          _ ≤ maxRulePremises S₁ * (P + 1) ^ 2 := Nat.mul_le_mul_left _ hsq

/-- **Cook–Reckhow (1979) Rule-Set Invariance (`cook_reckhow_frege_p_simulation`, `[propext, Quot.sound]`):**
for ANY two sound, implicationally complete Frege systems `S₁` and `S₂` over `L`,
`translateGenFrege S₁ S₂ π` derives the exact same formula in `S₂` with linear line count
and quadratic symbol size `≤ C(S₁, S₂) * (π.proofSize + 1) ^ 2`. -/
theorem cook_reckhow_frege_p_simulation {L : FormulaLang} (S₁ S₂ : GenFregeSystem L)
    {hyps : List L.Form} {goal : L.Form} (π : GenFregeDeriv S₁.rules hyps goal) :
    (translateGenFrege S₁ S₂ π).proofLines ≤ (translationLineFactor S₁ S₂ + 1) * π.proofLines ∧
    (translateGenFrege S₁ S₂ π).proofSize ≤
      (cookReckhowRuleSimConst S₁ S₂ + 1) * maxRulePremises S₁ * (π.proofSize + 1) ^ 2 := by
  refine ⟨translateGenFrege_lines_le S₁ S₂ π, ?_⟩
  have h1 := translateGenFrege_size_le_stepWeight S₁ S₂ π
  have h2 := π.stepWeight_le_sq S₁
  calc (translateGenFrege S₁ S₂ π).proofSize
      ≤ (cookReckhowRuleSimConst S₁ S₂ + 1) * π.stepWeight := h1
    _ ≤ (cookReckhowRuleSimConst S₁ S₂ + 1) * (maxRulePremises S₁ * (π.proofSize + 1) ^ 2) :=
        Nat.mul_le_mul_left _ h2
    _ = (cookReckhowRuleSimConst S₁ S₂ + 1) * maxRulePremises S₁ * (π.proofSize + 1) ^ 2 :=
        (Nat.mul_assoc _ _ _).symm

/-- Number of times line `k` is referenced as a premise in a `GenFregeStep` list. -/
def countPremRefs {L : FormulaLang} (k : Nat) : List (GenFregeStep L) → Nat
  | [] => 0
  | .hyp _ :: ss => countPremRefs k ss
  | .rule _ premIdxs _ :: ss => premIdxs.count k + countPremRefs k ss

/-- **Bounded-Fanout Linear Cook–Reckhow Rule-Set Simulation (`[propext, Quot.sound]`):**
if every line in `π` is referenced as a premise at most `B` times, then `translateGenFrege S₁ S₂ π`
has **strictly linear** symbol size `≤ C(S₁, S₂) * (B + 1) * π.proofSize` whenever
`π.stepWeight ≤ (B + 1) * π.proofSize`. -/
theorem cook_reckhow_frege_linear_simulation_of_stepWeight {L : FormulaLang}
    (S₁ S₂ : GenFregeSystem L) {hyps : List L.Form} {goal : L.Form}
    (π : GenFregeDeriv S₁.rules hyps goal) {B : Nat}
    (hfan : π.stepWeight ≤ (B + 1) * π.proofSize) :
    (translateGenFrege S₁ S₂ π).proofSize ≤
      (cookReckhowRuleSimConst S₁ S₂ + 1) * (B + 1) * π.proofSize := by
  have h1 := translateGenFrege_size_le_stepWeight S₁ S₂ π
  calc (translateGenFrege S₁ S₂ π).proofSize
      ≤ (cookReckhowRuleSimConst S₁ S₂ + 1) * π.stepWeight := h1
    _ ≤ (cookReckhowRuleSimConst S₁ S₂ + 1) * ((B + 1) * π.proofSize) :=
        Nat.mul_le_mul_left _ hfan
    _ = (cookReckhowRuleSimConst S₁ S₂ + 1) * (B + 1) * π.proofSize :=
        (Nat.mul_assoc _ _ _).symm

/-! ## Section 3: Concrete Hilbert Frege Toolkit, Completeness, and Basis Invariance -/

/-- Concrete choice-free Hilbert Frege derivation tree over `{var, bot, imp}` with
axioms `K`, `S`, double-negation elimination `DN`, and Modus Ponens. -/
inductive FDeriv : List PForm → PForm → Type where
  | hyp (Γ : List PForm) (φ : PForm) (h : φ ∈ Γ) : FDeriv Γ φ
  | axK (Γ : List PForm) (A B : PForm) : FDeriv Γ (A.imp (B.imp A))
  | axS (Γ : List PForm) (A B C : PForm) :
      FDeriv Γ ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | axDN (Γ : List PForm) (A : PForm) :
      FDeriv Γ (((A.imp .bot).imp .bot).imp A)
  | mp {Γ : List PForm} {A B : PForm} :
      FDeriv Γ (A.imp B) → FDeriv Γ A → FDeriv Γ B

/-- Total formula-symbol tree size of an `FDeriv` derivation. -/
def FDeriv.treeSize {Γ : List PForm} {φ : PForm} : FDeriv Γ φ → Nat
  | .hyp _ ψ _ => ψ.formSize
  | .axK _ A B => (A.imp (B.imp A)).formSize
  | .axS _ A B C =>
      ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))).formSize
  | .axDN _ A => (((A.imp .bot).imp .bot).imp A).formSize
  | .mp (B := B) d₁ d₂ => d₁.treeSize + d₂.treeSize + B.formSize

@[simp] private theorem FDeriv.treeSize_mp {Γ : List PForm} {A B : PForm}
    (d₁ : FDeriv Γ (A.imp B)) (d₂ : FDeriv Γ A) :
    (FDeriv.mp d₁ d₂).treeSize = d₁.treeSize + d₂.treeSize + B.formSize := rfl

/-- Every `FDeriv` derivation has positive tree size (`≥ 1`). -/
theorem FDeriv.treeSize_pos {Γ : List PForm} {φ : PForm} (d : FDeriv Γ φ) :
    1 ≤ d.treeSize := by
  cases d with
  | hyp _ => simp only [FDeriv.treeSize]; exact PForm.formSize_pos φ
  | axK A B => simp only [FDeriv.treeSize]; exact PForm.formSize_pos _
  | axS A B C => simp only [FDeriv.treeSize]; exact PForm.formSize_pos _
  | axDN A => simp only [FDeriv.treeSize]; exact PForm.formSize_pos _
  | mp _ d₂ =>
      simp only [FDeriv.treeSize]
      have h := PForm.formSize_pos φ
      omega

/-- The derived conclusion's `formSize` is bounded by `d.treeSize`. -/
theorem FDeriv.goal_formSize_le_treeSize {Γ : List PForm} {φ : PForm}
    (d : FDeriv Γ φ) : φ.formSize ≤ d.treeSize := by
  cases d with
  | hyp _ => simp only [FDeriv.treeSize]; exact Nat.le_refl _
  | axK _ _ => simp only [FDeriv.treeSize]; exact Nat.le_refl _
  | axS _ _ _ => simp only [FDeriv.treeSize]; exact Nat.le_refl _
  | axDN _ => simp only [FDeriv.treeSize]; exact Nat.le_refl _
  | mp _ _ =>
      simp only [FDeriv.treeSize]
      omega

/-- Semantic soundness of `FDeriv` under any Boolean assignment `ρ`. -/
theorem fDeriv_sound {Γ : List PForm} {φ : PForm} (d : FDeriv Γ φ)
    (ρ : Nat → Bool) (hΓ : ∀ h ∈ Γ, h.eval ρ = true) :
    φ.eval ρ = true := by
  induction d with
  | hyp ψ hmem => exact hΓ ψ hmem
  | axK A B =>
      simp only [PForm.eval]
      cases A.eval ρ <;> cases B.eval ρ <;> rfl
  | axS A B C =>
      simp only [PForm.eval]
      cases A.eval ρ <;> cases B.eval ρ <;> cases C.eval ρ <;> rfl
  | axDN A =>
      simp only [PForm.eval]
      cases A.eval ρ <;> rfl
  | mp _ _ ih₁ ih₂ =>
      have h1 := ih₁
      have h2 := ih₂
      simp only [PForm.eval] at h1
      rw [h2] at h1
      simpa using h1

/-- Monotonic weakening of hypotheses in `FDeriv` (preserving exact `treeSize`). -/
def FDeriv.weaken {Γ Γ' : List PForm} (hsub : ∀ x ∈ Γ, x ∈ Γ') :
    {φ : PForm} → FDeriv Γ φ → FDeriv Γ' φ
  | _, .hyp _ ψ hm => .hyp Γ' ψ (hsub ψ hm)
  | _, .axK _ A B => .axK Γ' A B
  | _, .axS _ A B C => .axS Γ' A B C
  | _, .axDN _ A => .axDN Γ' A
  | _, .mp d₁ d₂ => .mp (d₁.weaken hsub) (d₂.weaken hsub)

/-- Weakening preserves `FDeriv.treeSize` identically. -/
theorem FDeriv.treeSize_weaken {Γ Γ' : List PForm} (hsub : ∀ x ∈ Γ, x ∈ Γ')
    {φ : PForm} (d : FDeriv Γ φ) :
    (d.weaken hsub).treeSize = d.treeSize := by
  induction d with
  | hyp _ => simp [FDeriv.weaken, FDeriv.treeSize]
  | axK _ _ => simp [FDeriv.weaken, FDeriv.treeSize]
  | axS _ _ _ => simp [FDeriv.weaken, FDeriv.treeSize]
  | axDN _ => simp [FDeriv.weaken, FDeriv.treeSize]
  | mp d₁ d₂ ih₁ ih₂ => simp [FDeriv.weaken, FDeriv.treeSize, ih₁, ih₂]

/-- Simultaneous propositional substitution inside an `FDeriv` proof. -/
def FDeriv.subst (σ : Nat → PForm) {Γ : List PForm} {φ : PForm} :
    FDeriv Γ φ → FDeriv (Γ.map (PForm.subst σ)) (φ.subst σ)
  | .hyp _ ψ hm => .hyp _ (ψ.subst σ) (List.mem_map_of_mem hm)
  | .axK _ A B => .axK (Γ.map (PForm.subst σ)) (A.subst σ) (B.subst σ)
  | .axS _ A B C =>
      .axS (Γ.map (PForm.subst σ)) (A.subst σ) (B.subst σ) (C.subst σ)
  | .axDN _ A => .axDN (Γ.map (PForm.subst σ)) (A.subst σ)
  | .mp d₁ d₂ => .mp (d₁.subst σ) (d₂.subst σ)

/-- Substitution scales `FDeriv.treeSize` by at most the maximum substituted formula size. -/
theorem FDeriv.treeSize_subst_le (σ : Nat → PForm) {Γ : List PForm} {φ : PForm}
    (d : FDeriv Γ φ) (M : Nat) (hM : 1 ≤ M) (hσ : ∀ v, (σ v).formSize ≤ M) :
    (d.subst σ).treeSize ≤ d.treeSize * M := by
  induction d with
  | hyp ψ _ =>
      simpa [FDeriv.subst, FDeriv.treeSize] using
        PForm.formSize_subst_le σ ψ M hM (fun v _ => hσ v)
  | axK A B =>
      simpa [FDeriv.subst, FDeriv.treeSize, PForm.subst] using
        PForm.formSize_subst_le σ (A.imp (B.imp A)) M hM (fun v _ => hσ v)
  | axS A B C =>
      simpa [FDeriv.subst, FDeriv.treeSize, PForm.subst] using
        PForm.formSize_subst_le σ
          ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))) M hM (fun v _ => hσ v)
  | axDN A =>
      simpa [FDeriv.subst, FDeriv.treeSize, PForm.subst] using
        PForm.formSize_subst_le σ (((A.imp .bot).imp .bot).imp A) M hM
          (fun v _ => hσ v)
  | mp d₁ d₂ ih₁ ih₂ =>
      rename_i A B
      have hB := PForm.formSize_subst_le σ B M hM (fun v _ => hσ v)
      have hmp : (FDeriv.subst σ (FDeriv.mp d₁ d₂)).treeSize =
          (d₁.subst σ).treeSize + (d₂.subst σ).treeSize + (B.subst σ).formSize :=
        FDeriv.treeSize_mp (d₁.subst σ) (d₂.subst σ)
      rw [hmp]
      calc (d₁.subst σ).treeSize + (d₂.subst σ).treeSize + (B.subst σ).formSize
          ≤ d₁.treeSize * M + d₂.treeSize * M + B.formSize * M := by omega
        _ = (d₁.treeSize + d₂.treeSize + B.formSize) * M := by
            simp only [Nat.add_mul]

/-- Closed Hilbert identity combinator `A → A`. -/
def fDeriv_id (Γ : List PForm) (A : PForm) : FDeriv Γ (A.imp A) :=
  .mp (.mp (.axS Γ A (A.imp A) A) (.axK Γ A (A.imp A))) (.axK Γ A A)

/-- Tree-size bound on `fDeriv_id`. -/
theorem fDeriv_id_treeSize_le (Γ : List PForm) (A : PForm) :
    (fDeriv_id Γ A).treeSize ≤ 44 * A.formSize := by
  simp only [fDeriv_id, FDeriv.treeSize, PForm.formSize]
  have := PForm.formSize_pos A
  omega

/-- Prepending an implication guard `B ⊢ A → B` using `axK`. -/
def fDeriv_liftImp (A : PForm) {Γ : List PForm} {B : PForm} (d : FDeriv Γ B) :
    FDeriv Γ (A.imp B) :=
  .mp (.axK Γ B A) d

/-- Exact tree-size formula for `fDeriv_liftImp`. -/
theorem fDeriv_liftImp_treeSize (A : PForm) {Γ : List PForm} {B : PForm}
    (d : FDeriv Γ B) :
    (fDeriv_liftImp A d).treeSize =
      d.treeSize + 3 * B.formSize + 2 * A.formSize + 3 := by
  simp only [fDeriv_liftImp, FDeriv.treeSize, PForm.formSize]
  omega

/-- Hilbert composition combinator `(B → C) → (A → B) → (A → C)`. -/
def fDeriv_comp {Γ : List PForm} {A B C : PForm}
    (d₁ : FDeriv Γ (B.imp C)) (d₂ : FDeriv Γ (A.imp B)) :
    FDeriv Γ (A.imp C) :=
  .mp (.mp (.axS Γ A B C) (fDeriv_liftImp A d₁)) d₂

/-- Exact tree-size upper bound for `fDeriv_comp`. -/
theorem fDeriv_comp_treeSize_le {Γ : List PForm} {A B C : PForm}
    (d₁ : FDeriv Γ (B.imp C)) (d₂ : FDeriv Γ (A.imp B)) :
    (fDeriv_comp d₁ d₂).treeSize ≤
      d₁.treeSize + d₂.treeSize + 9 * A.formSize + 6 * B.formSize + 7 * C.formSize + 17 := by
  simp only [fDeriv_comp, FDeriv.treeSize, fDeriv_liftImp_treeSize, PForm.formSize]
  omega

/-- Single-hypothesis Deduction Theorem (`Γ ++ [A] ⊢ B` implies `Γ ⊢ A → B`). -/
def fDeriv_deduction_app {Γ : List PForm} (A : PForm) :
    {B : PForm} → FDeriv (Γ ++ [A]) B → FDeriv Γ (A.imp B)
  | _, .hyp _ φ hm =>
      if hEq : φ = A then
        hEq ▸ fDeriv_id Γ A
      else
        have hΓ : φ ∈ Γ := by
          rcases List.mem_append.mp hm with h1 | h2
          · exact h1
          · exact False.elim (hEq (List.mem_singleton.mp h2))
        fDeriv_liftImp A (.hyp Γ φ hΓ)
  | _, .axK _ X Y => fDeriv_liftImp A (.axK Γ X Y)
  | _, .axS _ X Y Z => fDeriv_liftImp A (.axS Γ X Y Z)
  | _, .axDN _ X => fDeriv_liftImp A (.axDN Γ X)
  | _, .mp d₁ d₂ =>
      .mp (.mp (.axS Γ A _ _) (fDeriv_deduction_app A d₁))
        (fDeriv_deduction_app A d₂)

private theorem fDeriv_deduction_app_shifted {Γ : List PForm} (A : PForm) :
    ∀ {B : PForm} (d : FDeriv (Γ ++ [A]) B),
      (fDeriv_deduction_app A d).treeSize + 8 * B.formSize ≤
        64 * (A.formSize + 1) * d.treeSize := by
  intro B d
  have hLeaf : ∀ x : Nat, 1 ≤ x →
      x + 3 * x + 2 * A.formSize + 3 + 8 * x ≤ 64 * (A.formSize + 1) * x := by
    intro x hx
    have hax : A.formSize ≤ A.formSize * x := Nat.le_mul_of_pos_right A.formSize hx
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
    omega
  induction d with
  | hyp ψ hm =>
      dsimp only [fDeriv_deduction_app]
      rcases Decidable.em (ψ = A) with hEq | hEq
      · subst hEq
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
        have h1 := fDeriv_id_treeSize_le Γ ψ
        simp only [FDeriv.treeSize]
        have hψ := PForm.formSize_pos ψ
        have hsq : ψ.formSize ≤ ψ.formSize * ψ.formSize := Nat.le_mul_of_pos_left _ hψ
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
        omega
      · rw [dite_eq_right_of_eq_false (eq_false hEq)]
        rw [fDeriv_liftImp_treeSize]
        simp only [FDeriv.treeSize]
        exact hLeaf ψ.formSize (PForm.formSize_pos ψ)
  | axK X Y =>
      simp only [fDeriv_deduction_app, fDeriv_liftImp_treeSize, FDeriv.treeSize]
      exact hLeaf _ (PForm.formSize_pos _)
  | axS X Y Z =>
      simp only [fDeriv_deduction_app, fDeriv_liftImp_treeSize, FDeriv.treeSize]
      exact hLeaf _ (PForm.formSize_pos _)
  | axDN X =>
      simp only [fDeriv_deduction_app, fDeriv_liftImp_treeSize, FDeriv.treeSize]
      exact hLeaf _ (PForm.formSize_pos _)
  | mp d₁ d₂ ih₁ ih₂ =>
      rename_i P Q
      simp only [fDeriv_deduction_app, FDeriv.treeSize]
      have hax :
          ((A.imp (P.imp Q)).imp ((A.imp P).imp (A.imp Q))).formSize =
            3 * A.formSize + 2 * P.formSize + 2 * Q.formSize + 6 := by
        simp only [PForm.formSize]; omega
      have hmid :
          ((A.imp P).imp (A.imp Q)).formSize =
            2 * A.formSize + P.formSize + Q.formSize + 3 := by
        simp only [PForm.formSize]; omega
      have hgoal : (A.imp Q).formSize = A.formSize + Q.formSize + 1 := by
        simp only [PForm.formSize]; omega
      have hPimp : (P.imp Q).formSize = 1 + P.formSize + Q.formSize := rfl
      rw [hax, hmid, hgoal]
      rw [hPimp] at ih₁
      have hQpos := PForm.formSize_pos Q
      have hAQ : A.formSize ≤ A.formSize * Q.formSize := Nat.le_mul_of_pos_right _ hQpos
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at ih₁ ih₂ ⊢
      omega

/-- Linear-in-`|d|` size bound for the single-hypothesis Deduction Theorem (`≤ 64 · (|A|+1) · |d|`). -/
theorem fDeriv_deduction_app_treeSize_le {Γ : List PForm} (A : PForm)
    {B : PForm} (d : FDeriv (Γ ++ [A]) B) :
    (fDeriv_deduction_app A d).treeSize ≤ 64 * (A.formSize + 1) * d.treeSize := by
  have h := fDeriv_deduction_app_shifted A d
  omega

/-- Deduction Theorem from a cons-list hypothesis (`A :: Γ ⊢ B` implies `Γ ⊢ A → B`). -/
def fDeriv_deduction_cons {Γ : List PForm} (A : PForm) {B : PForm}
    (d : FDeriv (A :: Γ) B) : FDeriv Γ (A.imp B) :=
  fDeriv_deduction_app A (d.weaken (fun _ h => by simpa [List.mem_append, List.mem_cons, or_comm] using h))

/-- Tree-size bound for `fDeriv_deduction_cons`. -/
theorem fDeriv_deduction_cons_treeSize_le {Γ : List PForm} (A : PForm)
    {B : PForm} (d : FDeriv (A :: Γ) B) :
    (fDeriv_deduction_cons A d).treeSize ≤ 64 * (A.formSize + 1) * d.treeSize := by
  dsimp only [fDeriv_deduction_cons]
  have h := fDeriv_deduction_app_treeSize_le A
    (d.weaken (fun _ h => by simpa [List.mem_append, List.mem_cons, or_comm] using h))
  rwa [FDeriv.treeSize_weaken] at h

/-- Wrap `Γ` as nested implication guards around `φ` in `FDeriv Δ`. -/
def fDeriv_wrapImp_lift (Δ : List PForm) :
    (Γ : List PForm) → {φ : PForm} → FDeriv Δ φ → FDeriv Δ (PForm.wrapImp Γ φ)
  | [], _, d => d
  | A :: Γ', _, d => fDeriv_liftImp A (fDeriv_wrapImp_lift Δ Γ' d)

private theorem nat_quad_le {a b c d : Nat} (ha : 1 ≤ a) :
    a ≤ a * a ∧ b ≤ b * a ∧ c ≤ c * a ∧ d ≤ a * d :=
  ⟨Nat.le_mul_of_pos_left _ ha, Nat.le_mul_of_pos_right _ ha,
   Nat.le_mul_of_pos_right _ ha, Nat.le_mul_of_pos_left _ ha⟩

/-- Size bound for `fDeriv_wrapImp_lift`. -/
theorem fDeriv_wrapImp_lift_treeSize_le (Δ : List PForm) :
    ∀ (Γ : List PForm) {φ : PForm} (d : FDeriv Δ φ),
      (fDeriv_wrapImp_lift Δ Γ d).treeSize ≤
        d.treeSize + 6 * (PForm.listFormSize Γ + Γ.length + 1) *
          (PForm.listFormSize Γ + φ.formSize + 1) := by
  intro Γ
  induction Γ with
  | nil => intro φ d; dsimp only [fDeriv_wrapImp_lift]; exact Nat.le_add_right _ _
  | cons A Γ' ih =>
      intro φ d
      have hlift := fDeriv_liftImp_treeSize A (fDeriv_wrapImp_lift Δ Γ' d)
      have hih := ih d
      have hws : (PForm.wrapImp Γ' φ).formSize = Γ'.length + PForm.listFormSize Γ' + φ.formSize := by
        simpa [PForm.listFormSize] using PForm.formSize_wrapImp Γ' φ
      change (fDeriv_liftImp A (fDeriv_wrapImp_lift Δ Γ' d)).treeSize ≤ _
      rw [hlift, hws]
      have hA := PForm.formSize_pos A; have hφ := PForm.formSize_pos φ
      have ⟨h1, h2, h3, h4⟩ := nat_quad_le (b := PForm.listFormSize Γ') (c := Γ'.length) (d := φ.formSize) hA
      change _ ≤ d.treeSize + 6 * (A.formSize + PForm.listFormSize Γ' + (Γ'.length + 1) + 1) *
        (A.formSize + PForm.listFormSize Γ' + φ.formSize + 1)
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at hih ⊢
      omega

/-- Derive `A → PForm.wrapImp Γ A` cleanly in `FDeriv Δ` without exponential deduction blowup. -/
def fDeriv_wrapImp_head (Δ : List PForm) :
    (Γ : List PForm) → (A : PForm) → FDeriv Δ (A.imp (PForm.wrapImp Γ A))
  | [], A => fDeriv_id Δ A
  | H :: Γ', A =>
      fDeriv_comp (.axK Δ (PForm.wrapImp Γ' A) H) (fDeriv_wrapImp_head Δ Γ' A)

/-- Quadratic size bound for `fDeriv_wrapImp_head`. -/
theorem fDeriv_wrapImp_head_treeSize_le (Δ : List PForm) :
    ∀ (Γ : List PForm) (A : PForm),
      (fDeriv_wrapImp_head Δ Γ A).treeSize ≤
        64 * (PForm.listFormSize Γ + Γ.length + 1) * (PForm.listFormSize Γ + A.formSize + 1) := by
  intro Γ A
  induction Γ with
  | nil =>
      have h := fDeriv_id_treeSize_le Δ A
      change (fDeriv_id Δ A).treeSize ≤
        64 * (PForm.listFormSize [] + ([] : List PForm).length + 1) *
          (PForm.listFormSize [] + A.formSize + 1)
      simp only [PForm.listFormSize, List.map_nil, List.sum_nil, List.length_nil]
      have := PForm.formSize_pos A; omega
  | cons H Γ' ih =>
      have hc := fDeriv_comp_treeSize_le
        (FDeriv.axK Δ (PForm.wrapImp Γ' A) H) (fDeriv_wrapImp_head Δ Γ' A)
      have hws : (PForm.wrapImp Γ' A).formSize = Γ'.length + PForm.listFormSize Γ' + A.formSize := by
        simpa [PForm.listFormSize] using PForm.formSize_wrapImp Γ' A
      have hax :
          (FDeriv.axK Δ (PForm.wrapImp Γ' A) H).treeSize =
            2 * (PForm.wrapImp Γ' A).formSize + H.formSize + 2 := by
        simp only [FDeriv.treeSize, PForm.formSize]; omega
      have hws' :
          (H.imp (PForm.wrapImp Γ' A)).formSize = 1 + H.formSize + (PForm.wrapImp Γ' A).formSize :=
        rfl
      have hlen : PForm.listFormSize (H :: Γ') = H.formSize + PForm.listFormSize Γ' := rfl
      have hlen2 : (H :: Γ').length = Γ'.length + 1 := rfl
      change (fDeriv_comp (FDeriv.axK Δ (PForm.wrapImp Γ' A) H)
          (fDeriv_wrapImp_head Δ Γ' A)).treeSize ≤ _
      rw [hax, hws', hws] at hc
      rw [hlen, hlen2]
      have hH := PForm.formSize_pos H; have hA := PForm.formSize_pos A
      have ⟨h1, h2, h3, h4⟩ := nat_quad_le (b := PForm.listFormSize Γ') (c := Γ'.length) (d := A.formSize) hH
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at ih hc ⊢
      omega

private def fDeriv_substEq {Γ : List PForm} {A B : PForm} (h : A = B)
    (d : FDeriv Γ A) : FDeriv Γ B := h ▸ d

private theorem fDeriv_substEq_treeSize {Γ : List PForm} {A B : PForm} (h : A = B)
    (d : FDeriv Γ A) : (fDeriv_substEq h d).treeSize = d.treeSize := by
  subst h; rfl

/-- Derive `PForm.wrapImp Γ x` in `FDeriv Δ` whenever `x ∈ Γ`. -/
def fDeriv_wrapImp_mem (Δ : List PForm) :
    (Γ : List PForm) → (x : PForm) → x ∈ Γ → FDeriv Δ (PForm.wrapImp Γ x)
  | [], _, hm => False.elim (List.not_mem_nil hm)
  | A :: Γ', x, hm =>
      if hEq : x = A then
        have hEq' : A.imp (PForm.wrapImp Γ' A) = PForm.wrapImp (A :: Γ') x := by
          rw [hEq]; rfl
        fDeriv_substEq hEq' (fDeriv_wrapImp_head Δ Γ' A)
      else
        have hmem : x ∈ Γ' := by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact False.elim (hEq h1)
          · exact h2
        fDeriv_liftImp A (fDeriv_wrapImp_mem Δ Γ' x hmem)

/-- Polynomial size bound for `fDeriv_wrapImp_mem`. -/
theorem fDeriv_wrapImp_mem_treeSize_le (Δ : List PForm) :
    ∀ (Γ : List PForm) (x : PForm) (hm : x ∈ Γ),
      (fDeriv_wrapImp_mem Δ Γ x hm).treeSize ≤
        72 * (PForm.listFormSize Γ + Γ.length + 1) * (PForm.listFormSize Γ + x.formSize + 1) := by
  intro Γ
  induction Γ with
  | nil => intro x hm; cases hm
  | cons A Γ' ih =>
      intro x hm
      dsimp only [fDeriv_wrapImp_mem]
      rcases Decidable.em (x = A) with hEq | hEq
      · simp only [hEq, ↓reduceDIte]
        rw [fDeriv_substEq_treeSize]
        subst hEq
        have h := fDeriv_wrapImp_head_treeSize_le Δ Γ' x
        have hlen : PForm.listFormSize (x :: Γ') = x.formSize + PForm.listFormSize Γ' := rfl
        have hlen2 : (x :: Γ').length = Γ'.length + 1 := rfl
        rw [hlen, hlen2]
        have hx := PForm.formSize_pos x
        have hle1 : PForm.listFormSize Γ' + Γ'.length + 1 ≤
            x.formSize + PForm.listFormSize Γ' + (Γ'.length + 1) + 1 := by omega
        have hle2 : PForm.listFormSize Γ' + x.formSize + 1 ≤
            x.formSize + PForm.listFormSize Γ' + x.formSize + 1 := by omega
        have hmul := Nat.mul_le_mul hle1 hle2
        simp only [Nat.mul_assoc] at h ⊢
        omega
      · simp only [hEq, ↓reduceDIte]
        have hlift := fDeriv_liftImp_treeSize A
          (fDeriv_wrapImp_mem Δ Γ' x ((List.mem_cons.mp hm).resolve_left hEq))
        have hih := ih x ((List.mem_cons.mp hm).resolve_left hEq)
        have hws : (PForm.wrapImp Γ' x).formSize = Γ'.length + PForm.listFormSize Γ' + x.formSize := by
          simpa [PForm.listFormSize] using PForm.formSize_wrapImp Γ' x
        have hlen : PForm.listFormSize (A :: Γ') = A.formSize + PForm.listFormSize Γ' := rfl
        have hlen2 : (A :: Γ').length = Γ'.length + 1 := rfl
        change (fDeriv_liftImp A (fDeriv_wrapImp_mem Δ Γ' x
          ((List.mem_cons.mp hm).resolve_left hEq))).treeSize ≤ _
        rw [hlift, hws, hlen, hlen2]
        have hA := PForm.formSize_pos A; have hx := PForm.formSize_pos x
        have ⟨h1, h2, h3, h4⟩ := nat_quad_le (b := PForm.listFormSize Γ') (c := Γ'.length) (d := x.formSize) hA
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at hih ⊢
        omega

/-- Distributivity schema of `PForm.wrapImp Γ` over Modus Ponens (`(Γ → P → B) → (Γ → P) → (Γ → B)`). -/
def fDeriv_wrapImp_mp_schema (Δ : List PForm) :
    (Γ : List PForm) → (P B : PForm) →
      FDeriv Δ ((PForm.wrapImp Γ (P.imp B)).imp ((PForm.wrapImp Γ P).imp (PForm.wrapImp Γ B)))
  | [], P, B => fDeriv_id Δ (P.imp B)
  | H :: Γ', P, B =>
      let d_ih := fDeriv_wrapImp_mp_schema Δ Γ' P B
      let d_lift := fDeriv_liftImp H d_ih
      let d_dist := FDeriv.mp (.axS Δ H _ _) d_lift
      fDeriv_comp (.axS Δ H (PForm.wrapImp Γ' P) (PForm.wrapImp Γ' B)) d_dist

/-- Polynomial size bound for `fDeriv_wrapImp_mp_schema`. -/
theorem fDeriv_wrapImp_mp_schema_treeSize_le (Δ : List PForm) :
    ∀ (Γ : List PForm) (P B : PForm),
      (fDeriv_wrapImp_mp_schema Δ Γ P B).treeSize ≤
        72 * (PForm.listFormSize Γ + Γ.length + 1) *
          (PForm.listFormSize Γ + Γ.length + P.formSize + B.formSize + 2) := by
  intro Γ
  induction Γ with
  | nil =>
      intro P B
      have h := fDeriv_id_treeSize_le Δ (P.imp B)
      rw [PForm.formSize] at h
      change (fDeriv_id Δ (P.imp B)).treeSize ≤
        72 * (PForm.listFormSize [] + ([] : List PForm).length + 1) *
          (PForm.listFormSize [] + ([] : List PForm).length + P.formSize + B.formSize + 2)
      simp only [PForm.listFormSize, List.map_nil, List.sum_nil, List.length_nil]
      have := PForm.formSize_pos P; have := PForm.formSize_pos B; omega
  | cons H Γ' ih =>
      intro P B
      dsimp only [fDeriv_wrapImp_mp_schema]
      have hc := fDeriv_comp_treeSize_le
        (.axS Δ H (PForm.wrapImp Γ' P) (PForm.wrapImp Γ' B))
        (.mp (.axS Δ H (PForm.wrapImp Γ' (P.imp B))
          ((PForm.wrapImp Γ' P).imp (PForm.wrapImp Γ' B)))
          (fDeriv_liftImp H (fDeriv_wrapImp_mp_schema Δ Γ' P B)))
      have hih := ih P B
      have hw1 :
          (PForm.wrapImp Γ' (P.imp B)).formSize =
            Γ'.length + PForm.listFormSize Γ' + P.formSize + B.formSize + 1 := by
        rw [PForm.formSize_wrapImp]; simp only [PForm.listFormSize, PForm.formSize]; omega
      have hw2 : (PForm.wrapImp Γ' P).formSize = Γ'.length + PForm.listFormSize Γ' + P.formSize := by
        simpa [PForm.listFormSize] using PForm.formSize_wrapImp Γ' P
      have hw3 : (PForm.wrapImp Γ' B).formSize = Γ'.length + PForm.listFormSize Γ' + B.formSize := by
        simpa [PForm.listFormSize] using PForm.formSize_wrapImp Γ' B
      simp only [FDeriv.treeSize, fDeriv_liftImp_treeSize, PForm.formSize] at hc
      change (fDeriv_comp
        (.axS Δ H (PForm.wrapImp Γ' P) (PForm.wrapImp Γ' B))
        (.mp (.axS Δ H (PForm.wrapImp Γ' (P.imp B))
          ((PForm.wrapImp Γ' P).imp (PForm.wrapImp Γ' B)))
          (fDeriv_liftImp H (fDeriv_wrapImp_mp_schema Δ Γ' P B)))).treeSize ≤ _
      rw [hw1, hw2, hw3] at hc
      have hlen : PForm.listFormSize (H :: Γ') = H.formSize + PForm.listFormSize Γ' := rfl
      have hlen2 : (H :: Γ').length = Γ'.length + 1 := rfl
      rw [hlen, hlen2]
      have hH := PForm.formSize_pos H; have hP := PForm.formSize_pos P; have hB := PForm.formSize_pos B
      have ⟨h1, h2, h3, _⟩ := nat_quad_le (b := PForm.listFormSize Γ') (c := Γ'.length) (d := 1) hH
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at hih hc ⊢
      omega

/-- **One-Pass Polynomial Multi-Hypothesis Deduction Theorem (`[propext, Quot.sound]`):**
discharges an entire hypothesis block `Γ` into `PForm.wrapImp Γ φ` in a single pass with
polynomial tree size `O((|Γ| + 1)^2 · |d|)` (zero `C^|Γ|` blowup). -/
def fDeriv_multi_deduction (Γ Δ : List PForm) :
    {φ : PForm} → FDeriv (Γ ++ Δ) φ → FDeriv Δ (PForm.wrapImp Γ φ)
  | _, .hyp _ ψ hm =>
      if hΓ : ψ ∈ Γ then
        fDeriv_wrapImp_mem Δ Γ ψ hΓ
      else
        have hΔ : ψ ∈ Δ := (List.mem_append.mp hm).resolve_left hΓ
        fDeriv_wrapImp_lift Δ Γ (.hyp Δ ψ hΔ)
  | _, .axK _ A B => fDeriv_wrapImp_lift Δ Γ (.axK Δ A B)
  | _, .axS _ A B C => fDeriv_wrapImp_lift Δ Γ (.axS Δ A B C)
  | _, .axDN _ A => fDeriv_wrapImp_lift Δ Γ (.axDN Δ A)
  | _, .mp d₁ d₂ =>
      .mp (.mp (fDeriv_wrapImp_mp_schema Δ Γ _ _) (fDeriv_multi_deduction Γ Δ d₁))
        (fDeriv_multi_deduction Γ Δ d₂)

private theorem fDeriv_multi_deduction_shifted (Γ Δ : List PForm) :
    ∀ {φ : PForm} (d : FDeriv (Γ ++ Δ) φ),
      (fDeriv_multi_deduction Γ Δ d).treeSize +
        200 * (PForm.listFormSize Γ + Γ.length + 2) ^ 2 * φ.formSize ≤
        400 * (PForm.listFormSize Γ + Γ.length + 2) ^ 2 * d.treeSize := by
  intro φ d
  have hKsq : (PForm.listFormSize Γ + Γ.length + 2) ^ 2 =
      (PForm.listFormSize Γ + Γ.length + 2) * (PForm.listFormSize Γ + Γ.length + 2) :=
    Nat.pow_two _
  have hKpos : 1 ≤ (PForm.listFormSize Γ + Γ.length + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hLiftBound : ∀ (P : PForm) (d0 : FDeriv Δ P), d0.treeSize = P.formSize →
      (fDeriv_wrapImp_lift Δ Γ d0).treeSize +
        200 * (PForm.listFormSize Γ + Γ.length + 2) ^ 2 * P.formSize ≤
        400 * (PForm.listFormSize Γ + Γ.length + 2) ^ 2 * P.formSize := by
    intro P d0 hd0
    have h := fDeriv_wrapImp_lift_treeSize_le Δ Γ d0
    rw [hd0] at h
    have hP := PForm.formSize_pos P
    have hle1 : PForm.listFormSize Γ + Γ.length + 1 ≤ PForm.listFormSize Γ + Γ.length + 2 := by
      omega
    have hle_r : PForm.listFormSize Γ + P.formSize + 1 ≤
        (PForm.listFormSize Γ + Γ.length + 2) * P.formSize := by
      have h1 : PForm.listFormSize Γ ≤ PForm.listFormSize Γ * P.formSize :=
        Nat.le_mul_of_pos_right _ hP
      simp only [Nat.add_mul]; omega
    have hle2 : (PForm.listFormSize Γ + Γ.length + 1) * (PForm.listFormSize Γ + P.formSize + 1) ≤
        (PForm.listFormSize Γ + Γ.length + 2) *
          ((PForm.listFormSize Γ + Γ.length + 2) * P.formSize) :=
      Nat.mul_le_mul hle1 hle_r
    have hleP : P.formSize ≤ (PForm.listFormSize Γ + Γ.length + 2) *
        ((PForm.listFormSize Γ + Γ.length + 2) * P.formSize) :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega))
        (Nat.le_mul_of_pos_left _ (by omega))
    rw [hKsq]
    simp only [Nat.mul_assoc] at *
    omega
  induction d with
  | hyp ψ hm =>
      dsimp only [fDeriv_multi_deduction]
      rcases Decidable.em (ψ ∈ Γ) with hΓ | hΓ
      · simp only [hΓ, ↓reduceDIte, FDeriv.treeSize]
        have h := fDeriv_wrapImp_mem_treeSize_le Δ Γ ψ hΓ
        have hψ := PForm.formSize_pos ψ
        have hle1 : PForm.listFormSize Γ + ψ.formSize + 1 ≤
            (PForm.listFormSize Γ + Γ.length + 2) * ψ.formSize := by
          have h1 : PForm.listFormSize Γ ≤ PForm.listFormSize Γ * ψ.formSize :=
            Nat.le_mul_of_pos_right _ hψ
          simp only [Nat.add_mul]; omega
        have hle2 : (PForm.listFormSize Γ + Γ.length + 1) * (PForm.listFormSize Γ + ψ.formSize + 1) ≤
            (PForm.listFormSize Γ + Γ.length + 2) *
              ((PForm.listFormSize Γ + Γ.length + 2) * ψ.formSize) :=
          Nat.mul_le_mul (by omega) hle1
        rw [hKsq]
        simp only [Nat.mul_assoc] at *
        omega
      · simp only [hΓ, ↓reduceDIte, FDeriv.treeSize]
        exact hLiftBound ψ (.hyp Δ ψ ((List.mem_append.mp hm).resolve_left hΓ)) rfl
  | axK A B =>
      dsimp only [fDeriv_multi_deduction, FDeriv.treeSize]
      exact hLiftBound _ (.axK Δ A B) rfl
  | axS A B C =>
      dsimp only [fDeriv_multi_deduction, FDeriv.treeSize]
      exact hLiftBound _ (.axS Δ A B C) rfl
  | axDN A =>
      dsimp only [fDeriv_multi_deduction, FDeriv.treeSize]
      exact hLiftBound _ (.axDN Δ A) rfl
  | mp d₁ d₂ ih₁ ih₂ =>
      rename_i P Q
      simp only [fDeriv_multi_deduction, FDeriv.treeSize]
      have hs := fDeriv_wrapImp_mp_schema_treeSize_le Δ Γ P Q
      have hgoal :
          (PForm.wrapImp Γ Q).formSize = Γ.length + PForm.listFormSize Γ + Q.formSize := by
        simpa [PForm.listFormSize] using PForm.formSize_wrapImp Γ Q
      have hPQimp : ((PForm.wrapImp Γ P).imp (PForm.wrapImp Γ Q)).formSize =
          1 + (Γ.length + PForm.listFormSize Γ + P.formSize) +
            (Γ.length + PForm.listFormSize Γ + Q.formSize) := by
        simp only [PForm.formSize, PForm.formSize_wrapImp, PForm.listFormSize]
      have hPimp : (P.imp Q).formSize = 1 + P.formSize + Q.formSize := rfl
      rw [hPimp] at ih₁
      rw [hgoal, hPQimp]
      have hQpos := PForm.formSize_pos Q
      have hPpos := PForm.formSize_pos P
      set K := PForm.listFormSize Γ + Γ.length + 2
      have hle1 : PForm.listFormSize Γ + Γ.length + P.formSize + Q.formSize + 2 ≤
          K * (1 + P.formSize + Q.formSize) := by
        have h1 : PForm.listFormSize Γ + Γ.length ≤
            (PForm.listFormSize Γ + Γ.length) * (1 + P.formSize + Q.formSize) :=
          Nat.le_mul_of_pos_right _ (by omega)
        rw [show K = (PForm.listFormSize Γ + Γ.length) + 2 from rfl, Nat.add_mul]; omega
      have hle2 : (PForm.listFormSize Γ + Γ.length + 1) *
            (PForm.listFormSize Γ + Γ.length + P.formSize + Q.formSize + 2) ≤
          K * (K * (1 + P.formSize + Q.formSize)) := Nat.mul_le_mul (by omega) hle1
      have hle3 : 3 * (PForm.listFormSize Γ + Γ.length) + P.formSize + 2 * Q.formSize + 1 ≤
          4 * (K * (K * (1 + P.formSize + Q.formSize))) := by
        have ha := Nat.le_mul_of_pos_left (K * (1 + P.formSize + Q.formSize)) (show 0 < K by omega)
        omega
      rw [hKsq] at ih₁ ih₂ ⊢
      have hih1 : (fDeriv_multi_deduction Γ Δ d₁).treeSize +
          200 * (K * (K * (1 + P.formSize + Q.formSize))) ≤ 400 * (K * (K * d₁.treeSize)) := by
        simpa only [Nat.mul_assoc] using ih₁
      have hih2 : (fDeriv_multi_deduction Γ Δ d₂).treeSize +
          200 * (K * (K * P.formSize)) ≤ 400 * (K * (K * d₂.treeSize)) := by
        simpa only [Nat.mul_assoc] using ih₂
      have hrhs : 400 * (K * K) * (d₁.treeSize + d₂.treeSize + Q.formSize) =
          400 * (K * (K * d₁.treeSize)) + 400 * (K * (K * d₂.treeSize)) +
          400 * (K * (K * Q.formSize)) := by simp only [Nat.mul_add, Nat.mul_assoc]
      have hlhsQ : 200 * (K * K) * Q.formSize = 200 * (K * (K * Q.formSize)) := by
        simp only [Nat.mul_assoc]
      change _ + 200 * (K * K) * Q.formSize ≤ 400 * (K * K) * (d₁.treeSize + d₂.treeSize + Q.formSize)
      rw [hlhsQ, hrhs]; simp only [Nat.mul_assoc] at hs; omega

/-- Linear-in-`|d|` (quadratic-in-`|Γ|`) tree-size bound for `fDeriv_multi_deduction`. -/
theorem fDeriv_multi_deduction_treeSize_le (Γ Δ : List PForm)
    {φ : PForm} (d : FDeriv (Γ ++ Δ) φ) :
    (fDeriv_multi_deduction Γ Δ d).treeSize ≤
      400 * (PForm.listFormSize Γ + Γ.length + 2) ^ 2 * d.treeSize := by
  have h := fDeriv_multi_deduction_shifted Γ Δ d
  omega

/-- Closed Hilbert Ex Falso Quodlibet `⊥ → A`. -/
def fDeriv_efq (Γ : List PForm) (A : PForm) : FDeriv Γ (PForm.bot.imp A) :=
  fDeriv_comp (.axDN Γ A) (.axK Γ .bot (A.imp .bot))

/-- Tree-size bound for `fDeriv_efq`. -/
theorem fDeriv_efq_treeSize_le (Γ : List PForm) (A : PForm) :
    (fDeriv_efq Γ A).treeSize ≤ 32 * A.formSize + 80 := by
  have hc := fDeriv_comp_treeSize_le (.axDN Γ A) (.axK Γ .bot (A.imp .bot))
  simp only [FDeriv.treeSize, PForm.formSize] at hc
  have := PForm.formSize_pos A
  dsimp only [fDeriv_efq]
  omega

private def caseSplitSchemaProof :
    FDeriv [] ((((PForm.var 0).imp (PForm.var 1)).imp
      ((((PForm.var 0).neg).imp (PForm.var 1)).imp (PForm.var 1)))) :=
  fDeriv_deduction_app ((PForm.var 0).imp (PForm.var 1)) <|
    fDeriv_deduction_app (((PForm.var 0).neg).imp (PForm.var 1)) <|
      .mp (.axDN _ (PForm.var 1)) <|
        fDeriv_deduction_app ((PForm.var 1).imp PForm.bot) <|
          have h1 : FDeriv ([] ++ [(PForm.var 0).imp (PForm.var 1)] ++
              [((PForm.var 0).neg).imp (PForm.var 1)] ++ [(PForm.var 1).imp PForm.bot])
              ((PForm.var 0).imp (PForm.var 1)) :=
            .hyp _ _ (by simp)
          have h2 : FDeriv ([] ++ [(PForm.var 0).imp (PForm.var 1)] ++
              [((PForm.var 0).neg).imp (PForm.var 1)] ++ [(PForm.var 1).imp PForm.bot])
              (((PForm.var 0).neg).imp (PForm.var 1)) :=
            .hyp _ _ (by simp)
          have hb : FDeriv ([] ++ [(PForm.var 0).imp (PForm.var 1)] ++
              [((PForm.var 0).neg).imp (PForm.var 1)] ++ [(PForm.var 1).imp PForm.bot])
              ((PForm.var 1).imp PForm.bot) :=
            .hyp _ _ (by simp)
          have hneg0 : FDeriv ([] ++ [(PForm.var 0).imp (PForm.var 1)] ++
              [((PForm.var 0).neg).imp (PForm.var 1)] ++ [(PForm.var 1).imp PForm.bot])
              (PForm.var 0).neg :=
            fDeriv_deduction_app (PForm.var 0) <|
              .mp (hb.weaken (fun _ hx => List.mem_append_left _ hx))
                (.mp (h1.weaken (fun _ hx => List.mem_append_left _ hx))
                  (.hyp _ (PForm.var 0) (by simp)))
          .mp hb (.mp h2 hneg0)

private def caseSplitSchemaSize : Nat := caseSplitSchemaProof.treeSize

/-- Case-split elimination `(A → B) → (¬A → B) → B` with linear `O(|A| + |B|)` overhead. -/
def fDeriv_case_split {Γ : List PForm} {A B : PForm}
    (d₁ : FDeriv Γ (A.imp B)) (d₂ : FDeriv Γ (A.neg.imp B)) :
    FDeriv Γ B :=
  let σ : Nat → PForm := fun v => if v = 0 then A else B
  let schema := (caseSplitSchemaProof.subst σ).weaken (Γ' := Γ) (fun _ h => by simp at h)
  .mp (.mp schema d₁) d₂

/-- Linear tree-size bound for `fDeriv_case_split`. -/
theorem fDeriv_case_split_treeSize_le {Γ : List PForm} {A B : PForm}
    (d₁ : FDeriv Γ (A.imp B)) (d₂ : FDeriv Γ (A.neg.imp B)) :
    (fDeriv_case_split d₁ d₂).treeSize ≤
      d₁.treeSize + d₂.treeSize + (caseSplitSchemaSize + 4) * (A.formSize + B.formSize + 1) := by
  let σ : Nat → PForm := fun v => if v = 0 then A else B
  have hσ : ∀ v, (σ v).formSize ≤ A.formSize + B.formSize := by
    intro v; dsimp only [σ]; split <;> omega
  have hM : 1 ≤ A.formSize + B.formSize := by
    have := PForm.formSize_pos A; omega
  have hs := FDeriv.treeSize_subst_le σ caseSplitSchemaProof (A.formSize + B.formSize) hM hσ
  have htree : (fDeriv_case_split d₁ d₂).treeSize =
      (caseSplitSchemaProof.subst σ).treeSize + d₁.treeSize +
        ((A.neg.imp B).imp B).formSize + d₂.treeSize + B.formSize := by
    dsimp only [fDeriv_case_split, FDeriv.treeSize]
    have hwk : ((caseSplitSchemaProof.subst σ).weaken (Γ' := Γ)
        (fun _ (h : _ ∈ ([] : List PForm).map (PForm.subst σ)) => by simp at h)).treeSize =
        (caseSplitSchemaProof.subst σ).treeSize :=
      FDeriv.treeSize_weaken _ (caseSplitSchemaProof.subst σ)
    have hmid : (PForm.subst σ ((PForm.var 0).neg.imp (PForm.var 1))).imp B =
        (A.neg.imp B).imp B := rfl
    calc
      _ = (caseSplitSchemaProof.subst σ).treeSize + d₁.treeSize +
            ((PForm.subst σ ((PForm.var 0).neg.imp (PForm.var 1))).imp B).formSize +
            d₂.treeSize + B.formSize := by
          exact congrArg (fun x => x + d₁.treeSize +
            ((PForm.subst σ ((PForm.var 0).neg.imp (PForm.var 1))).imp B).formSize +
            d₂.treeSize + B.formSize) hwk
      _ = _ := by rw [hmid]
  have hmidSz : ((A.neg.imp B).imp B).formSize = 4 + A.formSize + 2 * B.formSize := by
    simp only [PForm.neg, PForm.formSize]; omega
  rw [htree, hmidSz]
  dsimp only [caseSplitSchemaSize]
  have hmul : caseSplitSchemaProof.treeSize * (A.formSize + B.formSize) ≤
      caseSplitSchemaProof.treeSize * (A.formSize + B.formSize + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul]
  omega

private def negImpFalseSchema :
    FDeriv [] ((PForm.var 0).neg.imp ((PForm.var 0).imp (PForm.var 1))) :=
  fDeriv_deduction_app (PForm.var 0).neg <|
    fDeriv_deduction_app (PForm.var 0) <|
      .mp (fDeriv_efq _ (PForm.var 1))
        (.mp (.hyp _ (PForm.var 0).neg (by simp)) (.hyp _ (PForm.var 0) (by simp)))

private def trueFalseImpNegSchema :
    FDeriv [] ((PForm.var 0).imp ((PForm.var 1).neg.imp ((PForm.var 0).imp (PForm.var 1)).neg)) :=
  fDeriv_deduction_app (PForm.var 0) <|
    fDeriv_deduction_app (PForm.var 1).neg <|
      fDeriv_deduction_app ((PForm.var 0).imp (PForm.var 1)) <|
        .mp (.hyp _ (PForm.var 1).neg (by simp))
          (.mp (.hyp _ ((PForm.var 0).imp (PForm.var 1)) (by simp))
            (.hyp _ (PForm.var 0) (by simp)))

/-- Literal hypothesis list realizing Boolean assignment `ρ` on variable list `vs`. -/
def litHyps (ρ : Nat → Bool) : List Nat → List PForm
  | [] => []
  | v :: vs => (if ρ v then PForm.var v else (PForm.var v).neg) :: litHyps ρ vs

private theorem litHyps_congr (ρ₁ ρ₂ : Nat → Bool) :
    ∀ (vs : List Nat), (∀ v ∈ vs, ρ₁ v = ρ₂ v) → litHyps ρ₁ vs = litHyps ρ₂ vs
  | [], _ => rfl
  | v :: vs, h => by
      have hv : ρ₁ v = ρ₂ v := h v List.mem_cons_self
      have hvs := litHyps_congr ρ₁ ρ₂ vs (fun w hw => h w (List.mem_cons_of_mem _ hw))
      simp [litHyps, hv, hvs]

private theorem mem_litHyps_var (ρ : Nat → Bool) {v : Nat} :
    ∀ {vs : List Nat}, v ∈ vs →
      (if ρ v then PForm.var v else (PForm.var v).neg) ∈ litHyps ρ vs
  | [], h => False.elim (List.not_mem_nil h)
  | w :: ws, h => by
      rcases List.mem_cons.mp h with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_litHyps_var ρ hrest)

/-- Kalmar evaluation lemma: from `litHyps ρ vs`, derive `φ` if `φ.eval ρ = true` else `¬φ`. -/
def kalmarEval (vs : List Nat) (ρ : Nat → Bool) :
    (φ : PForm) → (∀ v, φ.occursIn v = true → v ∈ vs) →
      FDeriv (litHyps ρ vs) (if φ.eval ρ then φ else φ.neg)
  | .var v, hcov =>
      .hyp (litHyps ρ vs) _ (mem_litHyps_var ρ (hcov v (by simp [PForm.occursIn])))
  | .bot, _ => by
      simpa [PForm.eval, PForm.neg] using fDeriv_id (litHyps ρ vs) .bot
  | .imp φ ψ, hcov =>
      have d₁ := kalmarEval vs ρ φ (fun v hv =>
        hcov v (by simp only [PForm.occursIn, Bool.or_eq_true]; exact Or.inl hv))
      have d₂ := kalmarEval vs ρ ψ (fun v hv =>
        hcov v (by simp only [PForm.occursIn, Bool.or_eq_true]; exact Or.inr hv))
      match hφ : φ.eval ρ, hψ : ψ.eval ρ with
      | false, _ =>
          have hdn : FDeriv (litHyps ρ vs) φ.neg := by simpa [hφ] using d₁
          have hsch : FDeriv (litHyps ρ vs) (φ.neg.imp (φ.imp ψ)) :=
            (negImpFalseSchema.subst (fun v => if v = 0 then φ else ψ)).weaken
              (fun _ h => by simp at h)
          by simpa [PForm.eval, hφ] using FDeriv.mp hsch hdn
      | true, true =>
          have hd2 : FDeriv (litHyps ρ vs) ψ := by simpa [hψ] using d₂
          by simpa [PForm.eval, hφ, hψ] using fDeriv_liftImp φ hd2
      | true, false =>
          have hd1 : FDeriv (litHyps ρ vs) φ := by simpa [hφ] using d₁
          have hd2 : FDeriv (litHyps ρ vs) ψ.neg := by simpa [hψ] using d₂
          have hsch : FDeriv (litHyps ρ vs) (φ.imp (ψ.neg.imp (φ.imp ψ).neg)) :=
            (trueFalseImpNegSchema.subst (fun v => if v = 0 then φ else ψ)).weaken
              (fun _ h => by simp at h)
          by simpa [PForm.eval, hφ, hψ] using FDeriv.mp (.mp hsch hd1) hd2

/-- Deduplicate a list of `Nat`s preserving membership. -/
def dedupNats : List Nat → List Nat
  | [] => []
  | v :: vs => if v ∈ vs then dedupNats vs else v :: dedupNats vs

private theorem mem_dedupNats (v : Nat) : ∀ xs : List Nat, v ∈ dedupNats xs ↔ v ∈ xs
  | [] => Iff.rfl
  | x :: xs => by
      dsimp only [dedupNats]
      split
      · rename_i hx
        rw [mem_dedupNats v xs, List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => h.elim (fun he => he ▸ hx) id⟩
      · simp [mem_dedupNats v xs]

private theorem nodup_dedupNats : ∀ xs : List Nat, (dedupNats xs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
      dsimp only [dedupNats]
      split
      · exact nodup_dedupNats xs
      · rename_i hx
        exact List.nodup_cons.mpr ⟨fun h => hx ((mem_dedupNats x xs).mp h), nodup_dedupNats xs⟩

private def kalmarElimVars :
    (vs : List Nat) → vs.Nodup → (Γ : List PForm) → (goal : PForm) →
      ((ρ : Nat → Bool) → FDeriv (Γ ++ litHyps ρ vs) goal) →
      FDeriv Γ goal
  | [], _, Γ, _, h =>
      (h (fun _ => false)).weaken (fun _ hx => by simpa [litHyps] using hx)
  | v :: vs, hnd, Γ, goal, h =>
      let hnd' := (List.nodup_cons.mp hnd).2
      let hvnot : v ∉ vs := (List.nodup_cons.mp hnd).1
      kalmarElimVars vs hnd' Γ goal fun ρ =>
        let ρT : Nat → Bool := fun w => if w = v then true else ρ w
        let ρF : Nat → Bool := fun w => if w = v then false else ρ w
        have heqT : litHyps ρT vs = litHyps ρ vs :=
          litHyps_congr ρT ρ vs fun w hw => by
            have hne : w ≠ v := fun he => hvnot (he ▸ hw)
            simp [ρT, hne]
        have heqF : litHyps ρF vs = litHyps ρ vs :=
          litHyps_congr ρF ρ vs fun w hw => by
            have hne : w ≠ v := fun he => hvnot (he ▸ hw)
            simp [ρF, hne]
        have hlitT : litHyps ρT (v :: vs) = PForm.var v :: litHyps ρ vs := by
          dsimp only [litHyps]; rw [heqT]; simp [ρT]
        have hlitF : litHyps ρF (v :: vs) = (PForm.var v).neg :: litHyps ρ vs := by
          dsimp only [litHyps]; rw [heqF]; simp [ρF]
        have hT0 : FDeriv (Γ ++ (PForm.var v :: litHyps ρ vs)) goal := by
          have d := h ρT; rwa [hlitT] at d
        have hF0 : FDeriv (Γ ++ ((PForm.var v).neg :: litHyps ρ vs)) goal := by
          have d := h ρF; rwa [hlitF] at d
        have hperm : ∀ (L : PForm) (x : PForm),
            x ∈ Γ ++ (L :: litHyps ρ vs) → x ∈ (Γ ++ litHyps ρ vs) ++ [L] := by
          intro L x hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          rcases hx with h1 | rfl | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr h2)
        fDeriv_case_split (fDeriv_deduction_app (PForm.var v) (hT0.weaken (hperm _)))
          (fDeriv_deduction_app (PForm.var v).neg (hF0.weaken (hperm _)))

private def stripHyps :
    (Γbase : List PForm) → (Γ : List PForm) → {goal : PForm} →
      (∀ x ∈ Γ, x ∈ Γbase) →
      FDeriv Γbase (PForm.wrapImp Γ goal) → FDeriv Γbase goal
  | _, [], _, _, d => d
  | Γbase, H :: Γ', _, hsub, d =>
      stripHyps Γbase Γ' (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        (.mp d (.hyp Γbase H (hsub H List.mem_cons_self)))

private theorem eval_wrapImp (ρ : Nat → Bool) (φ : PForm) :
    ∀ (Γ : List PForm),
      (PForm.wrapImp Γ φ).eval ρ = true ↔
        ((∀ g ∈ Γ, g.eval ρ = true) → φ.eval ρ = true)
  | [] => by simp [PForm.wrapImp]
  | H :: Γ' => by
      have ih := eval_wrapImp ρ φ Γ'
      change (H.imp (PForm.wrapImp Γ' φ)).eval ρ = true ↔ _
      simp only [PForm.eval, Bool.or_eq_true, Bool.not_eq_true', List.mem_cons]
      rw [ih]
      constructor
      · intro h hall
        rcases h with hH | hrest
        · exact False.elim (by
            have := hall H (Or.inl rfl)
            rw [this] at hH
            cases hH)
        · exact hrest (fun g hg => hall g (Or.inr hg))
      · intro h
        rcases Decidable.em (H.eval ρ = true) with hH | hH
        · right
          intro hall'
          exact h fun g hg => hg.elim (fun he => he ▸ hH) (hall' g)
        · left
          exact Bool.eq_false_iff.mpr hH

/-- **Constructive Semantic Completeness of Hilbert Frege (`[propext, Quot.sound]`):**
any semantically valid finite inference `Γ ⊨ φ` has an explicit `FDeriv Γ φ`. -/
def fDeriv_complete {Γ : List PForm} {φ : PForm}
    (hsem : ∀ ρ : Nat → Bool, (∀ g ∈ Γ, g.eval ρ = true) → φ.eval ρ = true) :
    FDeriv Γ φ :=
  let G := PForm.wrapImp Γ φ
  let vs := dedupNats G.varsList
  have hnd : vs.Nodup := nodup_dedupNats G.varsList
  have hcov : ∀ v, G.occursIn v = true → v ∈ vs := fun v hv =>
    (mem_dedupNats v G.varsList).mpr ((PForm.mem_varsList_iff G v).mpr hv)
  have dClosed : FDeriv [] G :=
    kalmarElimVars vs hnd [] G fun ρ =>
      have hG : G.eval ρ = true := (eval_wrapImp ρ φ Γ).mpr (hsem ρ)
      have ke := kalmarEval vs ρ G hcov
      have d0 : FDeriv (litHyps ρ vs) G := by simpa [hG] using ke
      d0.weaken (fun _ hx => by simp [hx])
  stripHyps Γ Γ (fun _ hx => hx) (dClosed.weaken (fun _ hx => by simp at hx))

/-! ### Biconditional Algebra, Structural Congruence, and MUX (`iteForm`) -/

private def closedSchema (A : PForm) (hsem : ∀ ρ : Nat → Bool, A.eval ρ = true) :
    FDeriv [] A :=
  fDeriv_complete (fun ρ _ => hsem ρ)

private def iffReflSchema : FDeriv [] ((PForm.var 0).iff (PForm.var 0)) :=
  closedSchema _ fun ρ => by simp only [PForm.eval_iff, PForm.eval]; cases ρ 0 <;> rfl

private def iffSymmSchema :
    FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp ((PForm.var 1).iff (PForm.var 0))) :=
  closedSchema _ fun ρ => by
    simp only [PForm.eval, PForm.eval_iff]; cases ρ 0 <;> cases ρ 1 <;> rfl

private def iffTransSchema :
    FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp
      (((PForm.var 1).iff (PForm.var 2)).imp ((PForm.var 0).iff (PForm.var 2)))) :=
  closedSchema _ fun ρ => by
    simp only [PForm.eval, PForm.eval_iff]; cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl

private def iffMpSchema :
    FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp ((PForm.var 0).imp (PForm.var 1))) :=
  closedSchema _ fun ρ => by
    simp only [PForm.eval, PForm.eval_iff]; cases ρ 0 <;> cases ρ 1 <;> rfl

private def iffMprSchema :
    FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp ((PForm.var 1).imp (PForm.var 0))) :=
  closedSchema _ fun ρ => by
    simp only [PForm.eval, PForm.eval_iff]; cases ρ 0 <;> cases ρ 1 <;> rfl

private def iffIntroSchema :
    FDeriv [] (((PForm.var 0).imp (PForm.var 1)).imp
      (((PForm.var 1).imp (PForm.var 0)).imp ((PForm.var 0).iff (PForm.var 1)))) :=
  closedSchema _ fun ρ => by
    simp only [PForm.eval, PForm.eval_iff]; cases ρ 0 <;> cases ρ 1 <;> rfl

private def iffCongrImpSchema :
    FDeriv [] (((PForm.var 0).iff (PForm.var 2)).imp (((PForm.var 1).iff (PForm.var 3)).imp
      (((PForm.var 0).imp (PForm.var 1)).iff ((PForm.var 2).imp (PForm.var 3))))) :=
  closedSchema _ fun ρ => by
    simp only [PForm.eval, PForm.eval_iff]; cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> rfl

private def iffCongrNegSchema :
    FDeriv [] (((PForm.var 0).iff (PForm.var 1)).imp (((PForm.var 0).neg).iff ((PForm.var 1).neg))) :=
  closedSchema _ fun ρ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_neg]; cases ρ 0 <;> cases ρ 1 <;> rfl

private def iffCongrAndSchema :
    FDeriv [] (((PForm.var 0).iff (PForm.var 2)).imp (((PForm.var 1).iff (PForm.var 3)).imp
      (((PForm.var 0).and (PForm.var 1)).iff ((PForm.var 2).and (PForm.var 3))))) :=
  closedSchema _ fun ρ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_and]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> rfl

private def iffCongrOrSchema :
    FDeriv [] (((PForm.var 0).iff (PForm.var 2)).imp (((PForm.var 1).iff (PForm.var 3)).imp
      (((PForm.var 0).or (PForm.var 1)).iff ((PForm.var 2).or (PForm.var 3))))) :=
  closedSchema _ fun ρ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_or]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> rfl

private def iteTrueSchema :
    FDeriv [] ((PForm.var 0).imp
      ((PForm.iteForm (PForm.var 0) (PForm.var 1) (PForm.var 2)).iff (PForm.var 1))) :=
  closedSchema _ fun ρ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_iteForm]
    rcases Decidable.em (ρ 0 = true) with h0 | h0
    · simp only [h0, ↓reduceIte, Bool.not_true, Bool.false_or]; cases ρ 1 <;> rfl
    · have hf : ρ 0 = false := Bool.eq_false_iff.mpr h0
      simp only [hf, Bool.not_false, Bool.true_or]

private def iteFalseSchema :
    FDeriv [] (((PForm.var 0).neg).imp
      ((PForm.iteForm (PForm.var 0) (PForm.var 1) (PForm.var 2)).iff (PForm.var 2))) :=
  closedSchema _ fun ρ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_neg, PForm.eval_iteForm]
    rcases Decidable.em (ρ 0 = true) with h0 | h0
    · simp only [h0, Bool.not_true, Bool.not_false, Bool.true_or]
    · have hf : ρ 0 = false := Bool.eq_false_iff.mpr h0
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_or]
      cases ρ 2 <;> rfl

private def fDeriv_substList (Γ : List PForm) {T : PForm} (d : FDeriv [] T)
    (σ : Nat → PForm) : FDeriv Γ (T.subst σ) :=
  (d.subst σ).weaken (fun _ h => by simp at h)

/-- Biconditional reflexivity `A ↔ A`. -/
def fDeriv_iff_refl (Γ : List PForm) (A : PForm) : FDeriv Γ (A.iff A) :=
  fDeriv_substList Γ iffReflSchema (fun _ => A)

/-- Biconditional symmetry `(A ↔ B) ⊢ (B ↔ A)`. -/
def fDeriv_iff_symm {Γ : List PForm} {A B : PForm} (d : FDeriv Γ (A.iff B)) :
    FDeriv Γ (B.iff A) :=
  .mp (fDeriv_substList Γ iffSymmSchema (fun v => if v = 0 then A else B)) d

/-- Biconditional transitivity `(A ↔ B) ⊢ (B ↔ C) ⊢ (A ↔ C)`. -/
def fDeriv_iff_trans {Γ : List PForm} {A B C : PForm}
    (d₁ : FDeriv Γ (A.iff B)) (d₂ : FDeriv Γ (B.iff C)) :
    FDeriv Γ (A.iff C) :=
  .mp (.mp (fDeriv_substList Γ iffTransSchema
    (fun v => if v = 0 then A else if v = 1 then B else C)) d₁) d₂

/-- Left-to-right implication projection `(A ↔ B) ⊢ A → B`. -/
def fDeriv_iff_mp {Γ : List PForm} {A B : PForm} (d : FDeriv Γ (A.iff B)) :
    FDeriv Γ (A.imp B) :=
  .mp (fDeriv_substList Γ iffMpSchema (fun v => if v = 0 then A else B)) d

/-- Right-to-left implication projection `(A ↔ B) ⊢ B → A`. -/
def fDeriv_iff_mpr {Γ : List PForm} {A B : PForm} (d : FDeriv Γ (A.iff B)) :
    FDeriv Γ (B.imp A) :=
  .mp (fDeriv_substList Γ iffMprSchema (fun v => if v = 0 then A else B)) d

/-- Biconditional introduction from `A → B` and `B → A`. -/
def fDeriv_iff_intro {Γ : List PForm} {A B : PForm}
    (d₁ : FDeriv Γ (A.imp B)) (d₂ : FDeriv Γ (B.imp A)) :
    FDeriv Γ (A.iff B) :=
  .mp (.mp (fDeriv_substList Γ iffIntroSchema (fun v => if v = 0 then A else B)) d₁) d₂

/-- Implication congruence `(A ↔ A') ⊢ (B ↔ B') ⊢ ((A → B) ↔ (A' → B'))`. -/
def fDeriv_iff_congr_imp {Γ : List PForm} {A A' B B' : PForm}
    (d₁ : FDeriv Γ (A.iff A')) (d₂ : FDeriv Γ (B.iff B')) :
    FDeriv Γ ((A.imp B).iff (A'.imp B')) :=
  .mp (.mp (fDeriv_substList Γ iffCongrImpSchema
    (fun v => if v = 0 then A else if v = 1 then B else if v = 2 then A' else B')) d₁) d₂

/-- Negation congruence `(A ↔ A') ⊢ (¬A ↔ ¬A')`. -/
def fDeriv_iff_congr_neg {Γ : List PForm} {A A' : PForm}
    (d : FDeriv Γ (A.iff A')) :
    FDeriv Γ (A.neg.iff A'.neg) :=
  .mp (fDeriv_substList Γ iffCongrNegSchema (fun v => if v = 0 then A else A')) d

/-- Conjunction congruence `(A ↔ A') ⊢ (B ↔ B') ⊢ (A ∧ B ↔ A' ∧ B')`. -/
def fDeriv_iff_congr_and {Γ : List PForm} {A A' B B' : PForm}
    (d₁ : FDeriv Γ (A.iff A')) (d₂ : FDeriv Γ (B.iff B')) :
    FDeriv Γ ((A.and B).iff (A'.and B')) :=
  .mp (.mp (fDeriv_substList Γ iffCongrAndSchema
    (fun v => if v = 0 then A else if v = 1 then B else if v = 2 then A' else B')) d₁) d₂

/-- Disjunction congruence `(A ↔ A') ⊢ (B ↔ B') ⊢ (A ∨ B ↔ A' ∨ B')`. -/
def fDeriv_iff_congr_or {Γ : List PForm} {A A' B B' : PForm}
    (d₁ : FDeriv Γ (A.iff A')) (d₂ : FDeriv Γ (B.iff B')) :
    FDeriv Γ ((A.or B).iff (A'.or B')) :=
  .mp (.mp (fDeriv_substList Γ iffCongrOrSchema
    (fun v => if v = 0 then A else if v = 1 then B else if v = 2 then A' else B')) d₁) d₂

/-- MUX true-branch theorem `c → (iteForm c t e ↔ t)`. -/
def fDeriv_iteForm_true (Γ : List PForm) (c t e : PForm) :
    FDeriv Γ (c.imp ((PForm.iteForm c t e).iff t)) :=
  fDeriv_substList Γ iteTrueSchema (fun v => if v = 0 then c else if v = 1 then t else e)

/-- MUX false-branch theorem `¬c → (iteForm c t e ↔ e)`. -/
def fDeriv_iteForm_false (Γ : List PForm) (c t e : PForm) :
    FDeriv Γ (c.neg.imp ((PForm.iteForm c t e).iff e)) :=
  fDeriv_substList Γ iteFalseSchema (fun v => if v = 0 then c else if v = 1 then t else e)

/-- Structural biconditional replacement across `φ`. -/
def fDeriv_iff_subst_congr (Γ : List PForm) (σ₁ σ₂ : Nat → PForm) :
    (φ : PForm) →
      (∀ v, φ.occursIn v = true → FDeriv Γ ((σ₁ v).iff (σ₂ v))) →
      FDeriv Γ ((φ.subst σ₁).iff (φ.subst σ₂))
  | .var v, h => h v (by simp [PForm.occursIn])
  | .bot, _ => fDeriv_iff_refl Γ .bot
  | .imp φ ψ, h =>
      fDeriv_iff_congr_imp
        (fDeriv_iff_subst_congr Γ σ₁ σ₂ φ fun v hv =>
          h v (by simp only [PForm.occursIn, Bool.or_eq_true]; exact Or.inl hv))
        (fDeriv_iff_subst_congr Γ σ₁ σ₂ ψ fun v hv =>
          h v (by simp only [PForm.occursIn, Bool.or_eq_true]; exact Or.inr hv))

/-! ### Standard `PForm` GenFrege System and Linear `FDeriv` Compilation -/

/-- Canonical Hilbert Frege rules (`[K, S, DN, MP]`) over `pformLang`. -/
def stdPFormRules : List (GenFregeRule pformLang) :=
  [ { premises := [], concl := (PForm.var 0).imp ((PForm.var 1).imp (PForm.var 0)) }
  , { premises := [],
      concl := ((PForm.var 0).imp ((PForm.var 1).imp (PForm.var 2))).imp
        (((PForm.var 0).imp (PForm.var 1)).imp ((PForm.var 0).imp (PForm.var 2))) }
  , { premises := [], concl := (((PForm.var 0).imp PForm.bot).imp PForm.bot).imp (PForm.var 0) }
  , { premises := [(PForm.var 0).imp (PForm.var 1), PForm.var 0], concl := PForm.var 1 }
  ]

/-- Every rule in `stdPFormRules` is semantically sound. -/
theorem stdPFormRules_sound : ∀ r ∈ stdPFormRules, r.IsSound := by
  intro r hr ρ σ hprems
  simp only [stdPFormRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · simp only [pformLang, PForm.subst, PForm.eval]
    cases (σ 0).eval ρ <;> cases (σ 1).eval ρ <;> rfl
  · simp only [pformLang, PForm.subst, PForm.eval]
    cases (σ 0).eval ρ <;> cases (σ 1).eval ρ <;> cases (σ 2).eval ρ <;> rfl
  · simp only [pformLang, PForm.subst, PForm.eval]
    cases (σ 0).eval ρ <;> rfl
  · have h1 := hprems ((PForm.var 0).imp (PForm.var 1)) List.mem_cons_self
    have h2 := hprems (PForm.var 0) (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [pformLang, PForm.subst, PForm.eval] at h1 h2 ⊢
    rw [h2] at h1
    simpa using h1

private def compileFDerivFast (Γ : List PForm) :
    {φ : PForm} → FDeriv Γ φ → Nat → List (GenFregeStep pformLang)
  | φ, .hyp _ _ _, _ => [.hyp φ]
  | _, .axK _ A B, _ => [.rule 0 [] (fun v => if v = 0 then A else B)]
  | _, .axS _ A B C, _ => [.rule 1 [] (fun v => if v = 0 then A else if v = 1 then B else C)]
  | _, .axDN _ A, _ => [.rule 2 [] (fun v => if v = 0 then A else .bot)]
  | _, .mp (A := A) (B := B) d₁ d₂, off =>
      let s₁ := compileFDerivFast Γ d₁ off
      let s₂ := compileFDerivFast Γ d₂ (off + s₁.length)
      let σ : Nat → PForm := fun v => if v = 0 then A else B
      s₁ ++ s₂ ++ [.rule 3 [off + s₁.length - 1, off + s₁.length + s₂.length - 1] σ]

private theorem pform_genFregeRun_append (rules : List (GenFregeRule pformLang))
    (prev : List pformLang.Form) (s₁ s₂ : List (GenFregeStep pformLang)) :
    genFregeRun rules prev (s₁ ++ s₂) = genFregeRun rules (genFregeRun rules prev s₁) s₂ :=
  @genFregeRun_append pformLang rules prev s₁ s₂

private theorem pform_genFregeStepsValid_append (hyps : List PForm)
    (rules : List (GenFregeRule pformLang))
    (prev : List pformLang.Form) (s₁ s₂ : List (GenFregeStep pformLang)) :
    genFregeStepsValid hyps rules prev (s₁ ++ s₂) =
      (genFregeStepsValid hyps rules prev s₁ &&
        genFregeStepsValid hyps rules (genFregeRun rules prev s₁) s₂) :=
  @genFregeStepsValid_append pformLang hyps rules prev s₁ s₂

private theorem compileFDerivFast_rule0_spec (Γ : List PForm) (prev : List pformLang.Form)
    (idx : Nat) (σ : Nat → pformLang.Form) (φ : PForm)
    (hval : (GenFregeStep.rule (L := pformLang) idx [] σ).isValid Γ stdPFormRules prev = true)
    (hf : (GenFregeStep.rule (L := pformLang) idx [] σ).formula stdPFormRules =
      (φ : pformLang.Form)) :
    let ss : List (GenFregeStep pformLang) := [.rule idx [] σ]
    ss ≠ [] ∧
    genFregeStepsValid (Γ : List pformLang.Form) stdPFormRules prev ss = true ∧
    (genFregeRun stdPFormRules prev ss).getD (prev.length + ss.length - 1) pformLang.botForm = φ ∧
    @langListFormSize pformLang (genFregeRun stdPFormRules prev ss) -
      @langListFormSize pformLang prev = φ.formSize ∧
    genFregeStepWeightAux stdPFormRules prev ss + φ.formSize ≤ 3 * φ.formSize := by
  refine ⟨by simp, by simp [genFregeStepsValid, hval], ?_, ?_, ?_⟩
  · simp only [genFregeRun, List.length_singleton, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact hf
  · dsimp only [genFregeRun, langListFormSize]
    rw [List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_sub_cancel_left, hf]
    rfl
  · dsimp only [genFregeStepWeightAux, GenFregeStep.stepWeight]
    rw [hf]
    simp only [List.map_nil, List.sum_nil, Nat.add_zero, pformLang]
    omega

private theorem compileFDerivFast_spec (Γ : List PForm) :
    ∀ {φ : PForm} (d : FDeriv Γ φ) (prev : List pformLang.Form),
      let ss := compileFDerivFast Γ d prev.length
      ss ≠ [] ∧
      genFregeStepsValid (Γ : List pformLang.Form) stdPFormRules prev ss = true ∧
      (genFregeRun stdPFormRules prev ss).getD (prev.length + ss.length - 1) pformLang.botForm = φ ∧
      @langListFormSize pformLang (genFregeRun stdPFormRules prev ss) -
        @langListFormSize pformLang prev = d.treeSize ∧
      genFregeStepWeightAux stdPFormRules prev ss + φ.formSize ≤ 3 * d.treeSize := by
  intro φ d
  induction d with
  | hyp ψ hm =>
      intro prev
      refine ⟨by simp [compileFDerivFast], ?_, ?_, ?_, ?_⟩
      · simp only [compileFDerivFast, genFregeStepsValid, GenFregeStep.isValid, Bool.and_true,
          decide_eq_true_eq]
        exact hm
      · simp only [compileFDerivFast, genFregeRun, GenFregeStep.formula, List.length_singleton,
          Nat.add_sub_cancel]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · dsimp only [compileFDerivFast, genFregeRun, GenFregeStep.formula, langListFormSize,
          FDeriv.treeSize]
        rw [List.map_append, List.sum_append, Nat.add_sub_cancel_left]
        exact Nat.add_zero _
      · simp only [compileFDerivFast, genFregeStepWeightAux, GenFregeStep.stepWeight,
          GenFregeStep.formula, pformLang, FDeriv.treeSize, Nat.add_zero]
        omega
  | axK A B =>
      intro prev
      exact compileFDerivFast_rule0_spec Γ prev 0 (fun v => if v = 0 then A else B) _
        rfl (by simp only [GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst]; rfl)
  | axS A B C =>
      intro prev
      exact compileFDerivFast_rule0_spec Γ prev 1
        (fun v => if v = 0 then A else if v = 1 then B else C) _
        rfl (by simp only [GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst]; rfl)
  | axDN A =>
      intro prev
      exact compileFDerivFast_rule0_spec Γ prev 2 (fun v => if v = 0 then A else PForm.bot) _
        rfl (by simp only [GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst]; rfl)
  | mp d₁ d₂ ih₁ ih₂ =>
      rename_i A B
      intro prev
      set s₁ := compileFDerivFast Γ d₁ prev.length
      have h1 := ih₁ prev
      set prev₁ : List pformLang.Form := genFregeRun stdPFormRules prev s₁
      have hlen1 : prev₁.length = prev.length + s₁.length :=
        @genFregeRun_length pformLang stdPFormRules prev s₁
      have h2 := ih₂ prev₁
      rw [hlen1] at h2
      set s₂ := compileFDerivFast Γ d₂ (prev.length + s₁.length)
      set prev₂ : List pformLang.Form := genFregeRun stdPFormRules prev₁ s₂
      have hlen2 : prev₂.length = prev.length + s₁.length + s₂.length := by
        rw [genFregeRun_length, hlen1, Nat.add_assoc]
      set σ : Nat → pformLang.Form := fun v => if v = 0 then A else B
      set mpStep : GenFregeStep pformLang :=
        .rule 3 [prev.length + s₁.length - 1, prev.length + s₁.length + s₂.length - 1] σ
      have hpos1 : 0 < s₁.length := List.length_pos_of_ne_nil h1.1
      have hpos2 : 0 < s₂.length := List.length_pos_of_ne_nil h2.1
      have hlt1 : prev.length + s₁.length - 1 < prev₂.length := by omega
      have hlt2 : prev.length + s₁.length + s₂.length - 1 < prev₂.length := by omega
      have hget1 : prev₂.getD (prev.length + s₁.length - 1) pformLang.botForm = A.imp B := by
        dsimp only [prev₂]
        rw [genFregeRun_getD_prefix stdPFormRules prev₁ s₂ _ (by omega)]; exact h1.2.2.1
      have hget2 : prev₂.getD (prev.length + s₁.length + s₂.length - 1) pformLang.botForm = A :=
        h2.2.2.1
      have hmpVal : mpStep.isValid (Γ : List pformLang.Form) stdPFormRules prev₂ = true := by
        have hr3 : stdPFormRules[3]'(by decide) =
            { premises := [(PForm.var 0).imp (PForm.var 1), PForm.var 0], concl := PForm.var 1 } :=
          rfl
        simp only [mpStep, GenFregeStep.isValid, show (3 : Nat) < stdPFormRules.length by decide,
          ↓reduceDIte, hr3]
        simp only [List.length_cons, List.length_nil, decide_true, Bool.true_and, List.zip,
          List.zipWith, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          decide_eq_true_eq]
        refine ⟨rfl, ⟨hlt1, by simpa [pformLang, PForm.subst, σ] using hget1⟩,
          ⟨hlt2, by simpa [pformLang, PForm.subst, σ] using hget2⟩⟩
      have hmpForm : mpStep.formula stdPFormRules = B := by
        simp [mpStep, GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, σ]
      have hvalAll : genFregeStepsValid Γ stdPFormRules prev (s₁ ++ s₂ ++ [mpStep]) = true := by
        rw [pform_genFregeStepsValid_append, pform_genFregeStepsValid_append,
          pform_genFregeRun_append, h1.2.1]
        rw [show genFregeStepsValid Γ stdPFormRules (genFregeRun stdPFormRules prev s₁) s₂ = true
          from h2.2.1]
        simp only [genFregeStepsValid, Bool.true_and, Bool.and_true]; exact hmpVal
      have hlast :
          (genFregeRun stdPFormRules prev (s₁ ++ s₂ ++ [mpStep])).getD
            (prev.length + (s₁ ++ s₂ ++ [mpStep]).length - 1) pformLang.botForm = B := by
        rw [pform_genFregeRun_append, pform_genFregeRun_append]
        change (prev₂ ++ [mpStep.formula stdPFormRules]).getD
          (prev.length + (s₁ ++ s₂ ++ [mpStep]).length - 1) pformLang.botForm = B
        have hidx : prev.length + (s₁ ++ s₂ ++ [mpStep]).length - 1 = prev₂.length := by
          simp only [List.length_append, List.length_singleton]; omega
        rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]; exact hmpForm
      have hmono1 : @langListFormSize pformLang prev ≤ @langListFormSize pformLang prev₁ :=
        @langListFormSize_le_genFregeRun pformLang stdPFormRules s₁ prev
      have hmono2 : @langListFormSize pformLang prev₁ ≤ @langListFormSize pformLang prev₂ :=
        @langListFormSize_le_genFregeRun pformLang stdPFormRules s₂ prev₁
      have hszAll :
          @langListFormSize pformLang (genFregeRun stdPFormRules prev (s₁ ++ s₂ ++ [mpStep])) -
            @langListFormSize pformLang prev = d₁.treeSize + d₂.treeSize + B.formSize := by
        rw [pform_genFregeRun_append, pform_genFregeRun_append]
        change @langListFormSize pformLang (prev₂ ++ [mpStep.formula stdPFormRules]) -
            @langListFormSize pformLang prev = _
        have hadd : @langListFormSize pformLang (prev₂ ++ [mpStep.formula stdPFormRules]) =
            @langListFormSize pformLang prev₂ + B.formSize := by
          dsimp only [langListFormSize]
          rw [List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, Nat.add_zero, hmpForm]; rfl
        have hd1 : @langListFormSize pformLang prev₁ - @langListFormSize pformLang prev =
            d₁.treeSize := h1.2.2.2.1
        have hd2 : @langListFormSize pformLang prev₂ - @langListFormSize pformLang prev₁ =
            d₂.treeSize := h2.2.2.2.1
        rw [hadd]; omega
      have hswAll :
          genFregeStepWeightAux stdPFormRules prev (s₁ ++ s₂ ++ [mpStep]) + B.formSize ≤
            3 * (d₁.treeSize + d₂.treeSize + B.formSize) := by
        have hsw_app : ∀ (xs ys : List (GenFregeStep pformLang)) (acc : List pformLang.Form),
            genFregeStepWeightAux stdPFormRules acc (xs ++ ys) =
              genFregeStepWeightAux stdPFormRules acc xs +
                genFregeStepWeightAux stdPFormRules (genFregeRun stdPFormRules acc xs) ys := by
          intro xs; induction xs with
          | nil => intro ys acc; simp [genFregeStepWeightAux, genFregeRun]
          | cons x xs' ihx =>
              intro ys acc; simp only [List.cons_append, genFregeStepWeightAux, genFregeRun]
              rw [ihx ys (acc ++ [x.formula stdPFormRules])]; omega
        rw [hsw_app (s₁ ++ s₂) [mpStep] prev, hsw_app s₁ s₂ prev, pform_genFregeRun_append]
        simp only [genFregeStepWeightAux, GenFregeStep.stepWeight, Nat.add_zero, hmpForm,
          mpStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        have h1w := h1.2.2.2.2; have h2w := h2.2.2.2.2
        change genFregeStepWeightAux stdPFormRules prev s₁ +
            genFregeStepWeightAux stdPFormRules prev₁ s₂ +
            (B.formSize +
              (PForm.formSize (prev₂.getD (prev.length + s₁.length - 1) pformLang.botForm) +
               PForm.formSize
                 (prev₂.getD (prev.length + s₁.length + s₂.length - 1) pformLang.botForm))) +
            B.formSize ≤ _
        rw [hget1, hget2]; dsimp only [prev₁, s₂, s₁] at h1w h2w ⊢; omega
      refine ⟨by simp [compileFDerivFast], hvalAll, hlast, hszAll, hswAll⟩

/-- Compile any Hilbert tree `FDeriv Γ φ` to a DAG `GenFregeDeriv stdPFormRules Γ φ`
with **strictly equal** `proofSize = d.treeSize` and **linear** `stepWeight ≤ 3 * d.treeSize`. -/
def fDerivToGenFrege {Γ : List PForm} {φ : PForm} (d : FDeriv Γ φ) :
    GenFregeDeriv stdPFormRules Γ φ :=
  let sp := compileFDerivFast Γ d 0
  have hs := compileFDerivFast_spec Γ d []
  { steps := sp
    valid := hs.2.1
    nonempty := hs.1
    last_eq := by simpa [sp, pformLang] using hs.2.2.1 }

/-- Exact `proofSize` equality and linear `stepWeight` bound for `fDerivToGenFrege`. -/
theorem fDerivToGenFrege_bounds {Γ : List PForm} {φ : PForm} (d : FDeriv Γ φ) :
    (fDerivToGenFrege d).proofSize = d.treeSize ∧
    (fDerivToGenFrege d).proofLines ≤ d.treeSize ∧
    (fDerivToGenFrege d).stepWeight ≤ 3 * d.treeSize := by
  have hs := compileFDerivFast_spec Γ d []
  have hsz : (fDerivToGenFrege d).proofSize = d.treeSize := by
    have := hs.2.2.2.1
    simpa [GenFregeDeriv.proofSize, fDerivToGenFrege, langListFormSize, pformLang] using this
  refine ⟨hsz, hsz ▸ (fDerivToGenFrege d).proofLines_le_proofSize, ?_⟩
  have hsw := hs.2.2.2.2
  have : (fDerivToGenFrege d).stepWeight + φ.formSize ≤ 3 * d.treeSize := by
    simpa [GenFregeDeriv.stepWeight, fDerivToGenFrege, pformLang] using hsw
  omega

private theorem pform_subst_var (φ : PForm) : φ.subst PForm.var = φ := by
  induction φ <;> simp [PForm.subst, *]

/-- Implicational completeness of `stdPFormRules` via Kalmar completeness + `fDerivToGenFrege`. -/
def stdPFormRules_complete : ImplicationallyComplete stdPFormRules := by
  intro r hr
  have hsem : ∀ ρ : Nat → Bool,
      (∀ g ∈ r.premises, g.eval ρ = true) → r.concl.eval ρ = true := by
    intro ρ hg
    have h := hr ρ PForm.var (fun p hp => by
      dsimp only [pformLang]
      rw [pform_subst_var p]
      exact hg p hp)
    dsimp only [pformLang] at h
    rw [pform_subst_var r.concl] at h
    exact h
  exact fDerivToGenFrege (fDeriv_complete hsem)

/-- Canonical `GenFregeSystem pformLang` over `{var, bot, imp}` with `[K, S, DN, MP]`. -/
def stdPFormFrege : GenFregeSystem pformLang where
  rules := stdPFormRules
  rules_sound := stdPFormRules_sound
  complete := stdPFormRules_complete

/-- **Linear Simulation of Hilbert `FDeriv` into Any GenFrege System (`[propext, Quot.sound]`):**
any `FDeriv Γ φ` compiles to a `GenFregeDeriv S.rules Γ φ` with strictly linear symbol size. -/
theorem hilbert_to_genFrege_linear_simulation (S : GenFregeSystem pformLang)
    {Γ : List PForm} {φ : PForm} (d : FDeriv Γ φ) :
    (translateGenFrege stdPFormFrege S (fDerivToGenFrege d)).proofSize ≤
      (cookReckhowRuleSimConst stdPFormFrege S + 1) * 3 * d.treeSize := by
  have hb := fDerivToGenFrege_bounds d
  have h1 := translateGenFrege_size_le_stepWeight stdPFormFrege S (fDerivToGenFrege d)
  calc (translateGenFrege stdPFormFrege S (fDerivToGenFrege d)).proofSize
      ≤ (cookReckhowRuleSimConst stdPFormFrege S + 1) * (fDerivToGenFrege d).stepWeight := h1
    _ ≤ (cookReckhowRuleSimConst stdPFormFrege S + 1) * (3 * d.treeSize) :=
        Nat.mul_le_mul_left _ hb.2.2
    _ = (cookReckhowRuleSimConst stdPFormFrege S + 1) * 3 * d.treeSize :=
        (Nat.mul_assoc _ _ _).symm

/-! ## Section 4: Validated DAG Builder (`GFBuilder`) and Extended Frege (`PEFDeriv`) -/

/-- Incremental validated step accumulator for `GenFregeDeriv`. -/
structure GFBuilder (L : FormulaLang) (rules : List (GenFregeRule L))
    (hyps : List L.Form) where
  steps : List (GenFregeStep L)
  valid : genFregeStepsValid hyps rules [] steps = true

/-- Empty `GFBuilder`. -/
def GFBuilder.empty (L : FormulaLang) (rules : List (GenFregeRule L))
    (hyps : List L.Form) : GFBuilder L rules hyps where
  steps := []
  valid := rfl

/-- Derived line sequence of a `GFBuilder`. -/
def GFBuilder.lines {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} (b : GFBuilder L rules hyps) : List L.Form :=
  genFregeRun rules [] b.steps

/-- Length of `b.lines` equals `b.steps.length`. -/
theorem GFBuilder.lines_length {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} (b : GFBuilder L rules hyps) :
    b.lines.length = b.steps.length := by
  simp [GFBuilder.lines, genFregeRun_length]

/-- Append one validated step to a `GFBuilder`. -/
def GFBuilder.push {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} (b : GFBuilder L rules hyps) (s : GenFregeStep L)
    (hval : s.isValid hyps rules b.lines = true) :
    GFBuilder L rules hyps where
  steps := b.steps ++ [s]
  valid := by
    rw [genFregeStepsValid_append, b.valid]
    simpa [GFBuilder.lines, genFregeStepsValid, Bool.and_true] using hval

/-- Appending one step extends `b.lines` by `s.formula rules`. -/
theorem GFBuilder.push_lines {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} (b : GFBuilder L rules hyps) (s : GenFregeStep L)
    (hval : s.isValid hyps rules b.lines = true) :
    (b.push s hval).lines = b.lines ++ [s.formula rules] := by
  simp [GFBuilder.push, GFBuilder.lines, genFregeRun_append, genFregeRun]

/-- Pushing preserves all earlier lines in `b.lines`. -/
theorem GFBuilder.push_getD_old {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} (b : GFBuilder L rules hyps) (s : GenFregeStep L)
    (hval : s.isValid hyps rules b.lines = true) {k : Nat} (hk : k < b.steps.length) :
    (b.push s hval).lines.getD k L.botForm = b.lines.getD k L.botForm := by
  rw [b.push_lines s hval, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (b.lines_length.symm ▸ hk), ← List.getD_eq_getElem?_getD]

/-- The newly pushed line sits at index `b.steps.length`. -/
theorem GFBuilder.push_getD_new {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} (b : GFBuilder L rules hyps) (s : GenFregeStep L)
    (hval : s.isValid hyps rules b.lines = true) :
    (b.push s hval).lines.getD b.steps.length L.botForm = s.formula rules := by
  rw [b.push_lines s hval, List.getD_eq_getElem?_getD, ← b.lines_length,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

/-- Convert a non-empty `GFBuilder` into a `GenFregeDeriv`. -/
def GFBuilder.toDeriv {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} (b : GFBuilder L rules hyps) {goal : L.Form}
    (hne : b.steps ≠ []) (hlast : b.lines.getD (b.steps.length - 1) L.botForm = goal) :
    GenFregeDeriv rules hyps goal :=
  ⟨b.steps, b.valid, hne, hlast⟩

/-- Total formula size of all lines currently stored in `b`. -/
def GFBuilder.linesSize {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} (b : GFBuilder L rules hyps) : Nat :=
  langListFormSize b.lines

/-- Pushing a single step increases `linesSize` by the pushed formula's size. -/
theorem GFBuilder.push_linesSize {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} (b : GFBuilder L rules hyps) (s : GenFregeStep L)
    (hval : s.isValid hyps rules b.lines = true) :
    (b.push s hval).linesSize = b.linesSize + L.formSize (s.formula rules) := by
  simp [GFBuilder.linesSize, b.push_lines s hval, langListFormSize]

/-- Push a hypothesis line `φ ∈ hyps` onto `b`. -/
def GFBuilder.pushHyp {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} (b : GFBuilder L rules hyps) (φ : L.Form) (hm : φ ∈ hyps) :
    GFBuilder L rules hyps :=
  b.push (.hyp φ) (by simp [GenFregeStep.isValid, hm])

/-- Push a 0-premise rule (axiom schema) `rules[idx]` instantiated by `σ`. -/
def GFBuilder.pushRule0 {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} (b : GFBuilder L rules hyps) (idx : Nat) (σ : Nat → L.Form)
    (hidx : idx < rules.length) (hprem : rules[idx].premises = []) :
    GFBuilder L rules hyps :=
  b.push (.rule idx [] σ) (by simp [GenFregeStep.isValid, hidx, hprem])

/-- Push a 1-premise rule `rules[idx]` from line `p0` instantiated by `σ`. -/
def GFBuilder.pushRule1 {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} (b : GFBuilder L rules hyps) (idx p0 : Nat) (σ : Nat → L.Form)
    {P0 : L.Form} (hidx : idx < rules.length) (hprem : rules[idx].premises = [P0])
    (hp0 : p0 < b.steps.length) (hg0 : b.lines.getD p0 L.botForm = L.subst σ P0) :
    GFBuilder L rules hyps :=
  b.push (.rule idx [p0] σ) (by
    have hp0' : p0 < b.lines.length := b.lines_length.symm ▸ hp0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp0', Option.getD_some] at hg0
    simp [GenFregeStep.isValid, hidx, hprem, hp0', hg0])

/-- Push a 2-premise rule `rules[idx]` from lines `p0, p1` instantiated by `σ`. -/
def GFBuilder.pushRule2 {L : FormulaLang} {rules : List (GenFregeRule L)}
    {hyps : List L.Form} (b : GFBuilder L rules hyps) (idx p0 p1 : Nat) (σ : Nat → L.Form)
    {P0 P1 : L.Form} (hidx : idx < rules.length) (hprem : rules[idx].premises = [P0, P1])
    (hp0 : p0 < b.steps.length) (hp1 : p1 < b.steps.length)
    (hg0 : b.lines.getD p0 L.botForm = L.subst σ P0)
    (hg1 : b.lines.getD p1 L.botForm = L.subst σ P1) :
    GFBuilder L rules hyps :=
  b.push (.rule idx [p0, p1] σ) (by
    have hp0' : p0 < b.lines.length := b.lines_length.symm ▸ hp0
    have hp1' : p1 < b.lines.length := b.lines_length.symm ▸ hp1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp0', Option.getD_some] at hg0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1', Option.getD_some] at hg1
    simp [GenFregeStep.isValid, hidx, hprem, hp0', hp1', hg0, hg1])

/-- Append an entire Hilbert tree derivation `d : FDeriv hyps φ` into a standard `GFBuilder`
with zero overhead beyond `d.treeSize`. -/
def GFBuilder.pushFDeriv {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) {φ : PForm} (d : FDeriv hyps φ) :
    GFBuilder pformLang stdPFormRules hyps where
  steps := b.steps ++ compileFDerivFast hyps d b.steps.length
  valid := by
    rw [pform_genFregeStepsValid_append, b.valid]
    have hs := compileFDerivFast_spec hyps d b.lines
    rw [b.lines_length] at hs
    simpa [GFBuilder.lines, Bool.true_and] using hs.2.1

/-- Pushing `FDeriv` extends `b.steps.length` strictly. -/
theorem GFBuilder.pushFDeriv_steps_gt {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) {φ : PForm} (d : FDeriv hyps φ) :
    b.steps.length < (b.pushFDeriv d).steps.length := by
  have hs := compileFDerivFast_spec hyps d b.lines
  rw [b.lines_length] at hs
  have hpos := List.length_pos_of_ne_nil hs.1
  simp [GFBuilder.pushFDeriv, hpos]

/-- Pushing `FDeriv` preserves every earlier line in `b.lines`. -/
theorem GFBuilder.pushFDeriv_getD_old {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) {φ : PForm} (d : FDeriv hyps φ)
    {k : Nat} (hk : k < b.steps.length) :
    (b.pushFDeriv d).lines.getD k pformLang.botForm = b.lines.getD k pformLang.botForm := by
  dsimp only [GFBuilder.pushFDeriv, GFBuilder.lines]
  rw [pform_genFregeRun_append]
  exact genFregeRun_getD_prefix stdPFormRules b.lines _ k (b.lines_length.symm ▸ hk)

/-- The last line produced by `b.pushFDeriv d` is `φ`. -/
theorem GFBuilder.pushFDeriv_getD_last {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) {φ : PForm} (d : FDeriv hyps φ) :
    (b.pushFDeriv d).lines.getD ((b.pushFDeriv d).steps.length - 1) pformLang.botForm = φ := by
  have hs := compileFDerivFast_spec hyps d b.lines
  have hlast := hs.2.2.1
  rw [b.lines_length] at hlast
  dsimp only [GFBuilder.pushFDeriv, GFBuilder.lines]
  rw [pform_genFregeRun_append, List.length_append]
  exact hlast

/-- Pushing `FDeriv` increases `linesSize` by exact `d.treeSize`. -/
theorem GFBuilder.pushFDeriv_linesSize {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) {φ : PForm} (d : FDeriv hyps φ) :
    (b.pushFDeriv d).linesSize = b.linesSize + d.treeSize := by
  have hs := compileFDerivFast_spec hyps d b.lines
  have hsz := hs.2.2.2.1
  have hmono := @langListFormSize_le_genFregeRun pformLang stdPFormRules
    (compileFDerivFast hyps d b.lines.length) b.lines
  rw [b.lines_length] at hsz hmono
  dsimp only [GFBuilder.linesSize, GFBuilder.pushFDeriv, GFBuilder.lines] at *
  rw [pform_genFregeRun_append]
  omega

/-- Push a Modus Ponens step (`rule 3`) on `stdPFormRules` from `iImp` (`A → B`) and `iAnt` (`A`). -/
def GFBuilder.pushMP {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) {A B : PForm}
    (iImp iAnt : Nat) (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp pformLang.botForm = A.imp B)
    (hg2 : b.lines.getD iAnt pformLang.botForm = A) :
    GFBuilder pformLang stdPFormRules hyps :=
  b.pushRule2 3 iImp iAnt (fun v => if v = 0 then A else B)
    (P0 := (PForm.var 0).imp (PForm.var 1)) (P1 := PForm.var 0)
    (by decide) rfl h1 h2
    (by simpa [pformLang, PForm.subst] using hg1)
    (by simpa [pformLang, PForm.subst] using hg2)

/-- The line appended by `pushMP` is `B`. -/
theorem GFBuilder.pushMP_getD_new {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) {A B : PForm}
    (iImp iAnt : Nat) (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp pformLang.botForm = A.imp B)
    (hg2 : b.lines.getD iAnt pformLang.botForm = A) :
    (b.pushMP iImp iAnt h1 h2 hg1 hg2).lines.getD b.steps.length pformLang.botForm = B := by
  dsimp only [GFBuilder.pushMP, GFBuilder.pushRule2]
  rw [b.push_getD_new]
  simp [GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst]

/-- `pushMP` increases `linesSize` by `B.formSize`. -/
theorem GFBuilder.pushMP_linesSize {hyps : List PForm}
    (b : GFBuilder pformLang stdPFormRules hyps) {A B : PForm}
    (iImp iAnt : Nat) (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp pformLang.botForm = A.imp B)
    (hg2 : b.lines.getD iAnt pformLang.botForm = A) :
    (b.pushMP iImp iAnt h1 h2 hg1 hg2).linesSize = b.linesSize + B.formSize := by
  dsimp only [GFBuilder.pushMP, GFBuilder.pushRule2]
  rw [b.push_linesSize]
  simp [GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst]

/-! ### Extended Frege (`PEFDeriv`) and Variable Clamping -/

/-- Acyclic sequential freshness predicate for extension definitions `defs` starting at variable `base`:
definition `j` may only reference variables strictly below `base + j`. -/
def pefExtValid : Nat → List PForm → Prop
  | _, [] => True
  | base, D :: rest => D.maxVarSucc ≤ base ∧ pefExtValid (base + 1) rest

/-- Biconditional extension hypotheses `e_{base+j} ↔ defs[j]` associated to `(base, defs)`. -/
def pefExtHyps : Nat → List PForm → List PForm
  | _, [] => []
  | base, D :: rest => ((PForm.var base).iff D) :: pefExtHyps (base + 1) rest

/-- Length of `pefExtHyps base defs` equals `defs.length`. -/
theorem pefExtHyps_length (base : Nat) (defs : List PForm) :
    (pefExtHyps base defs).length = defs.length := by
  induction defs generalizing base with
  | nil => rfl
  | cons D rest ih => simp [pefExtHyps, ih]

/-- Splitting `pefExtValid` across list concatenation. -/
theorem pefExtValid_append (base : Nat) (d₁ d₂ : List PForm) :
    pefExtValid base (d₁ ++ d₂) ↔
      pefExtValid base d₁ ∧ pefExtValid (base + d₁.length) d₂ := by
  induction d₁ generalizing base with
  | nil => simp [pefExtValid]
  | cons D rest ih =>
      simp only [List.cons_append, pefExtValid, ih, List.length_cons]
      have : base + 1 + rest.length = base + (rest.length + 1) := by omega
      rw [this, and_assoc]

/-- Splitting `pefExtHyps` across list concatenation. -/
theorem pefExtHyps_append (base : Nat) (d₁ d₂ : List PForm) :
    pefExtHyps base (d₁ ++ d₂) = pefExtHyps base d₁ ++ pefExtHyps (base + d₁.length) d₂ := by
  induction d₁ generalizing base with
  | nil => simp [pefExtHyps]
  | cons D rest ih =>
      simp only [List.cons_append, pefExtHyps, ih, List.length_cons]
      have : base + 1 + rest.length = base + (rest.length + 1) := by omega
      rw [this]

/-- Membership characterization of `pefExtHyps base defs` by index `j < defs.length`. -/
theorem mem_pefExtHyps_getElem (base : Nat) (defs : List PForm) (j : Nat) (hj : j < defs.length) :
    ((PForm.var (base + j)).iff defs[j]) ∈ pefExtHyps base defs := by
  induction defs generalizing base j with
  | nil => cases hj
  | cons D rest ih =>
      cases j with
      | zero => simp [pefExtHyps]
      | succ j' =>
          have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
          have hmem := ih (base + 1) j' hj'
          have hidx : base + 1 + j' = base + (j' + 1) := by omega
          rw [hidx] at hmem
          exact List.mem_cons_of_mem _ hmem

/-- Constructive extension of Boolean assignment `ρ` setting `base + j := defs[j].eval` sequentially. -/
def pefExtEval : Nat → List PForm → (Nat → Bool) → (Nat → Bool)
  | _, [], ρ => ρ
  | base, D :: rest, ρ =>
      pefExtEval (base + 1) rest (fun v => if v = base then D.eval ρ else ρ v)

/-- `pefExtEval base defs ρ` agrees with `ρ` on every variable strictly below `base`. -/
theorem pefExtEval_lt (base : Nat) (defs : List PForm) (ρ : Nat → Bool) {v : Nat}
    (hv : v < base) : pefExtEval base defs ρ v = ρ v := by
  induction defs generalizing base ρ with
  | nil => rfl
  | cons D rest ih =>
      dsimp only [pefExtEval]
      rw [ih (base + 1) _ (by omega)]
      have hne : v ≠ base := by omega
      simp [hne]

/-- `pefExtEval` satisfies every biconditional extension axiom in `pefExtHyps base defs`. -/
theorem pefExtEval_satisfies (base : Nat) (defs : List PForm) (ρ : Nat → Bool)
    (hvalid : pefExtValid base defs) :
    ∀ h ∈ pefExtHyps base defs, h.eval (pefExtEval base defs ρ) = true := by
  induction defs generalizing base ρ with
  | nil => intro _ hm; cases hm
  | cons D rest ih =>
      rcases hvalid with ⟨hD, hrest⟩
      intro h hm
      simp only [pefExtHyps, List.mem_cons] at hm
      rcases hm with rfl | hmem
      · dsimp only [pefExtEval]
        simp only [PForm.eval_iff, PForm.eval]
        have hvar : pefExtEval (base + 1) rest
            (fun v => if v = base then D.eval ρ else ρ v) base = D.eval ρ := by
          rw [pefExtEval_lt (base + 1) rest _ (by omega)]
          simp
        have hDeval : D.eval (pefExtEval (base + 1) rest
            (fun v => if v = base then D.eval ρ else ρ v)) = D.eval ρ := by
          apply PForm.eval_congr_occurs
          intro v hv
          have hlt : v < base := Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) hD
          rw [pefExtEval_lt (base + 1) rest _ (by omega)]
          have hne : v ≠ base := by omega
          simp [hne]
        rw [hvar, hDeval]
        cases D.eval ρ <;> rfl
      · exact ih (base + 1) _ hrest h hmem

/-- **Extended Frege (`EF`) Derivation over `PForm`** with acyclic extension definitions
`e_{base+j} ↔ defs[j]` and standard Frege body proof. -/
structure PEFDeriv (hyps : List PForm) (goal : PForm) where
  base : Nat
  defs : List PForm
  hyps_lt : ∀ h ∈ hyps, h.maxVarSucc ≤ base
  goal_lt : goal.maxVarSucc ≤ base
  extValid : pefExtValid base defs
  proof : GenFregeDeriv stdPFormRules (pefExtHyps base defs ++ hyps) goal

/-- Total formula size of a `PEFDeriv` (all extension definitions plus all body lines). -/
def PEFDeriv.proofSize {hyps : List PForm} {goal : PForm} (π : PEFDeriv hyps goal) : Nat :=
  PForm.listFormSize (pefExtHyps π.base π.defs) + π.proof.proofSize

/-- Total line count of a `PEFDeriv` (number of extensions plus body lines). -/
def PEFDeriv.proofLines {hyps : List PForm} {goal : PForm} (π : PEFDeriv hyps goal) : Nat :=
  π.defs.length + π.proof.proofLines

/-- Every `PEFDeriv` has strictly positive `proofSize` (`≥ 1`). -/
theorem PEFDeriv.proofSize_pos {hyps : List PForm} {goal : PForm} (π : PEFDeriv hyps goal) :
    1 ≤ π.proofSize := by
  have h1 : 1 ≤ π.proof.proofLines := List.length_pos_of_ne_nil π.proof.nonempty
  have h2 := π.proof.proofLines_le_proofSize
  dsimp only [PEFDeriv.proofSize]; omega

/-- **Semantic Soundness of `PEFDeriv` (`[propext, Quot.sound]`):**
any assignment satisfying `hyps` satisfies `goal`. -/
theorem pefDeriv_sound {hyps : List PForm} {goal : PForm} (π : PEFDeriv hyps goal)
    (ρ : Nat → Bool) (hhyps : ∀ h ∈ hyps, h.eval ρ = true) :
    goal.eval ρ = true := by
  let ρ' := pefExtEval π.base π.defs ρ
  have hall : ∀ h ∈ pefExtHyps π.base π.defs ++ hyps, pformLang.eval ρ' h = true := by
    intro h hm
    rcases List.mem_append.mp hm with hext | hhyp
    · exact pefExtEval_satisfies π.base π.defs ρ π.extValid h hext
    · have hcongr : h.eval ρ' = h.eval ρ :=
        PForm.eval_congr_occurs h fun v hv =>
          pefExtEval_lt π.base π.defs ρ
            (Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) (π.hyps_lt h hhyp))
      rw [show pformLang.eval ρ' h = h.eval ρ' from rfl, hcongr]
      exact hhyps h hhyp
  have hgoal' : goal.eval ρ' = true :=
    genFregeDeriv_sound stdPFormFrege π.proof ρ' hall
  have hcongr : goal.eval ρ' = goal.eval ρ :=
    PForm.eval_congr_occurs goal fun v hv =>
      pefExtEval_lt π.base π.defs ρ
        (Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) π.goal_lt)
  rwa [← hcongr]

/-- Embed any standard `GenFregeDeriv` into `PEFDeriv` with zero extension definitions
and identical `proofSize`. -/
def genFregeToPEFDeriv {hyps : List PForm} {goal : PForm}
    (π : GenFregeDeriv stdPFormRules hyps goal) : PEFDeriv hyps goal where
  base := max goal.maxVarSucc (hyps.foldr (fun h acc => max h.maxVarSucc acc) 0)
  defs := []
  hyps_lt := by
    clear π
    intro h hm
    have hle : h.maxVarSucc ≤ hyps.foldr (fun x acc => max x.maxVarSucc acc) 0 := by
      induction hyps with
      | nil => cases hm
      | cons x xs ih =>
          rcases List.mem_cons.mp hm with rfl | hrest
          · exact Nat.le_max_left _ _
          · exact Nat.le_trans (ih hrest) (Nat.le_max_right _ _)
    exact Nat.le_trans hle (Nat.le_max_right _ _)
  goal_lt := Nat.le_max_left _ _
  extValid := trivial
  proof := π

/-- `genFregeToPEFDeriv` preserves `proofSize` identically. -/
theorem genFregeToPEFDeriv_proofSize {hyps : List PForm} {goal : PForm}
    (π : GenFregeDeriv stdPFormRules hyps goal) :
    (genFregeToPEFDeriv π).proofSize = π.proofSize := by
  simp [genFregeToPEFDeriv, PEFDeriv.proofSize, pefExtHyps, PForm.listFormSize]

/-- Substitution clamping all variables `≥ N` to `⊥` (preserving `formSize` and all vars `< N`). -/
def clampVars (N : Nat) : Nat → PForm :=
  fun v => if v < N then PForm.var v else PForm.bot

/-- Clamping strictly preserves `formSize`. -/
theorem PForm.formSize_subst_clampVars (N : Nat) (φ : PForm) :
    (φ.subst (clampVars N)).formSize = φ.formSize := by
  induction φ with
  | var v => simp only [PForm.subst, clampVars]; split <;> rfl
  | bot => rfl
  | imp α β ih₁ ih₂ => simp [PForm.subst, PForm.formSize, ih₁, ih₂]

/-- Clamping enforces `maxVarSucc ≤ N`. -/
theorem PForm.maxVarSucc_subst_clampVars (N : Nat) (φ : PForm) :
    (φ.subst (clampVars N)).maxVarSucc ≤ N := by
  induction φ with
  | var v =>
      simp only [PForm.subst, clampVars]
      split
      · rename_i hlt; simp only [PForm.maxVarSucc]; omega
      · simp [PForm.maxVarSucc]
  | bot => simp [PForm.subst, PForm.maxVarSucc]
  | imp α β ih₁ ih₂ => simp [PForm.subst, PForm.maxVarSucc, ih₁, ih₂]

/-- Clamping is the identity on any formula already satisfying `maxVarSucc ≤ N`. -/
theorem PForm.subst_clampVars_of_le (N : Nat) {φ : PForm} (h : φ.maxVarSucc ≤ N) :
    φ.subst (clampVars N) = φ := by
  induction φ with
  | var v =>
      simp only [PForm.maxVarSucc] at h
      have hlt : v < N := by omega
      simp [PForm.subst, clampVars, hlt]
  | bot => rfl
  | imp α β ih₁ ih₂ =>
      simp only [PForm.maxVarSucc, Nat.max_le] at h
      simp [PForm.subst, ih₁ h.1, ih₂ h.2]

end PNP.ExtendedAndSubstitutionFrege
