/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClassicalFregeCore

/-!
# Normal Modal Propositional Frege Calculi (`K`, `K4`, `S4`, `GL`) & Kripke Semantics

This module defines normal propositional modal syntax (`ModalForm`), finite computable Kripke
models (`FinKripkeFrame`, `FinKripkeModel`) alongside general Kripke models (`KripkeFrame`,
`KripkeModel`), and Hilbert-style normal modal Frege proof systems (`KFrege`, `K4Frege`, `S4Frege`,
`GLFrege`) supporting full classical propositional tautologies in `1` line (`propTaut`), Modus
Ponens (`mp`), Necessitation (`nec`), and modal axioms `K`, `4`, `T`, and Löb's axiom `GL`.

## Main Results

1. **Modal Syntax, Substitution, & Propositional Skeleton (`ModalForm`, `isPropTaut`):**
   - `ModalForm` over `{var, ⊥, →, ∧, ∨, □}` with derived `neg` (`φ → ⊥`) and `diam` (`¬□¬φ`),
     syntactic `size`, `modalDepth`, box-freeness `isBoxFree`, and `impChain`.
   - Computable tautology checker `isPropTaut : ModalForm → Bool` proved sound and complete
     (`isPropTaut_iff`) against all propositional-skeleton valuations `evalWithAtomVal`.
   - Erasure `dropBox : ModalForm → IPCForm` and embeddings `IPCForm.toModalForm`,
     `ImpForm.toModalForm`.
2. **Kripke Semantics & Finite Constructive Soundness (`FinKripkeModel`, `KripkeModel`):**
   - Finite Kripke frames covering `K` (arbitrary), `K4` (transitive), `S4` (reflexive-transitive),
     and `GL` (finite irreflexive transitive; proved converse-well-founded constructively via
     strictly decreasing reachable-world counts).
   - Constructive finite soundness `modalFrege_fin_sound` (`kFrege_fin_sound`, `k4Frege_fin_sound`,
     `s4Frege_fin_sound`, `glFrege_fin_sound`) and general Kripke soundness `modalFrege_sound`.
3. **Embeddings, De Jongh–Sambin `4` Derivation in `K + GL`, & Exact Classical Collapse:**
   - Exact line-preserving embeddings `kFrege_to_k4Frege`, `k4Frege_to_glFrege`,
     `kFrege_to_glFrege`, and `k4Frege_to_s4Frege`.
   - Explicit `18`-line derivation `glPure_derives_four` of axiom `4` (`□φ → □□φ`) from `K` and
     Löb's axiom `GL` alone.
   - Exact classical collapse `dropBox_sound` for `K`, `K4`, and `S4` contrasted with
     `gl_dropBox_unsound` for `GL`.

## References

* Pavel Hrubeš (2007), "Lower bounds for modal logics", *J. Symbolic Logic* 72(3):941–958,
  `doi:10.2178/jsl/1191333849`.
-/

set_option maxHeartbeats 1600000

namespace PNP.Modal

open PNP.IntuitionisticFrege

/-! ## Section 1: Modal Propositional Syntax, Translations, & Propositional Skeleton -/

/-- Normal modal propositional formulas over `{var, ⊥, →, ∧, ∨, □}`. -/
inductive ModalForm where
  | var (v : Nat)
  | bot
  | imp (α β : ModalForm)
  | and (α β : ModalForm)
  | or (α β : ModalForm)
  | box (α : ModalForm)
  deriving DecidableEq, Repr, Inhabited

namespace ModalForm

/-- Propositional negation `¬φ := φ → ⊥`. -/
def neg (φ : ModalForm) : ModalForm :=
  .imp φ .bot

/-- Possibility modality `◇φ := ¬□¬φ`. -/
def diam (φ : ModalForm) : ModalForm :=
  neg (.box (neg φ))

/-- Tautological constant `⊤ := ⊥ → ⊥`. -/
def top : ModalForm :=
  .imp .bot .bot

/-- Syntactic symbol size of a `ModalForm`. -/
def size : ModalForm → Nat
  | .var _ => 1
  | .bot => 1
  | .imp α β => 1 + α.size + β.size
  | .and α β => 1 + α.size + β.size
  | .or α β => 1 + α.size + β.size
  | .box α => 1 + α.size

/-- Every `ModalForm` has positive syntactic size (`1 ≤ φ.size`). -/
theorem size_pos (φ : ModalForm) : 1 ≤ φ.size := by
  cases φ <;> simp [size] <;> omega

/-- Nesting depth of `□` operators in a `ModalForm`. -/
def modalDepth : ModalForm → Nat
  | .var _ => 0
  | .bot => 0
  | .imp α β => max α.modalDepth β.modalDepth
  | .and α β => max α.modalDepth β.modalDepth
  | .or α β => max α.modalDepth β.modalDepth
  | .box α => α.modalDepth + 1

/-- Boolean predicate checking whether `φ` contains no `□` operators. -/
def isBoxFree : ModalForm → Bool
  | .var _ => true
  | .bot => true
  | .imp α β => α.isBoxFree && β.isBoxFree
  | .and α β => α.isBoxFree && β.isBoxFree
  | .or α β => α.isBoxFree && β.isBoxFree
  | .box _ => false

/-- `φ.isBoxFree = true` holds if and only if `φ.modalDepth = 0`. -/
theorem isBoxFree_iff_modalDepth_zero (φ : ModalForm) :
    φ.isBoxFree = true ↔ φ.modalDepth = 0 := by
  induction φ with
  | var _ => simp [isBoxFree, modalDepth]
  | bot => simp [isBoxFree, modalDepth]
  | imp α β ih₁ ih₂ =>
      simp only [isBoxFree, modalDepth, Bool.and_eq_true, Nat.max_eq_zero_iff]
      exact and_congr ih₁ ih₂
  | and α β ih₁ ih₂ =>
      simp only [isBoxFree, modalDepth, Bool.and_eq_true, Nat.max_eq_zero_iff]
      exact and_congr ih₁ ih₂
  | or α β ih₁ ih₂ =>
      simp only [isBoxFree, modalDepth, Bool.and_eq_true, Nat.max_eq_zero_iff]
      exact and_congr ih₁ ih₂
  | box _ => simp [isBoxFree, modalDepth]

/-- List of propositional variable indices occurring in a `ModalForm`. -/
def vars : ModalForm → List Nat
  | .var v => [v]
  | .bot => []
  | .imp α β => α.vars ++ β.vars
  | .and α β => α.vars ++ β.vars
  | .or α β => α.vars ++ β.vars
  | .box α => α.vars

/-- Simultaneous propositional variable substitution on `ModalForm`. -/
def subst (σ : Nat → ModalForm) : ModalForm → ModalForm
  | .var v => σ v
  | .bot => .bot
  | .imp α β => .imp (α.subst σ) (β.subst σ)
  | .and α β => .and (α.subst σ) (β.subst σ)
  | .or α β => .or (α.subst σ) (β.subst σ)
  | .box α => .box (α.subst σ)

/-- Substituting `.var` leaves every `ModalForm` unchanged. -/
@[simp] theorem subst_var (φ : ModalForm) : φ.subst .var = φ := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp α β ih₁ ih₂ => simp [subst, ih₁, ih₂]
  | and α β ih₁ ih₂ => simp [subst, ih₁, ih₂]
  | or α β ih₁ ih₂ => simp [subst, ih₁, ih₂]
  | box α ih => simp [subst, ih]

/-- Substitution depends only on variables in `φ.vars`. -/
theorem subst_eq_of_vars {σ₁ σ₂ : Nat → ModalForm} (φ : ModalForm)
    (h : ∀ v ∈ φ.vars, σ₁ v = σ₂ v) : φ.subst σ₁ = φ.subst σ₂ := by
  induction φ with
  | var v => exact h v List.mem_cons_self
  | bot => rfl
  | imp α β ih₁ ih₂ =>
      simp only [subst]
      congr 1
      · exact ih₁ (fun v hv => h v (List.mem_append_left _ hv))
      · exact ih₂ (fun v hv => h v (List.mem_append_right _ hv))
  | and α β ih₁ ih₂ =>
      simp only [subst]
      congr 1
      · exact ih₁ (fun v hv => h v (List.mem_append_left _ hv))
      · exact ih₂ (fun v hv => h v (List.mem_append_right _ hv))
  | or α β ih₁ ih₂ =>
      simp only [subst]
      congr 1
      · exact ih₁ (fun v hv => h v (List.mem_append_left _ hv))
      · exact ih₂ (fun v hv => h v (List.mem_append_right _ hv))
  | box α ih =>
      simp only [subst]
      congr 1
      exact ih (fun v hv => h v hv)

/-- Iterated right-associated implication `δ₁ → δ₂ → ... → δ_k → γ`. -/
def impChain : List ModalForm → ModalForm → ModalForm
  | [], γ => γ
  | δ :: Δ, γ => .imp δ (impChain Δ γ)

/-- Unfolding `impChain` on `[]`. -/
@[simp] theorem impChain_nil (γ : ModalForm) : impChain [] γ = γ := rfl

/-- Unfolding `impChain` on `δ :: Δ`. -/
@[simp] theorem impChain_cons (δ : ModalForm) (Δ : List ModalForm) (γ : ModalForm) :
    impChain (δ :: Δ) γ = .imp δ (impChain Δ γ) := rfl

/-- Append law for `impChain`. -/
theorem impChain_append (Δ₁ Δ₂ : List ModalForm) (γ : ModalForm) :
    impChain (Δ₁ ++ Δ₂) γ = impChain Δ₁ (impChain Δ₂ γ) := by
  induction Δ₁ with
  | nil => rfl
  | cons δ Δ₁ ih => simp [impChain_cons, ih]

/-- Syntactic size of `impChain Δ γ`. -/
theorem size_impChain :
    ∀ (Δ : List ModalForm) (γ : ModalForm),
      (impChain Δ γ).size = (Δ.map (fun δ => 1 + δ.size)).sum + γ.size
  | [], _ => by simp
  | δ :: Δ, γ => by
      simp only [impChain_cons, size, List.map_cons, List.sum_cons, size_impChain Δ γ]
      omega

/-- Conjunction over a list of `ModalForm`s (`[] ↦ top`). -/
def andList : List ModalForm → ModalForm
  | [] => top
  | x :: xs => .and x (andList xs)

/-- Disjunction over a list of `ModalForm`s (`[] ↦ bot`). -/
def orList : List ModalForm → ModalForm
  | [] => .bot
  | x :: xs => .or x (orList xs)

/-- Erase every `□` operator from a `ModalForm`, yielding an `IPCForm`. -/
def dropBox : ModalForm → IPCForm
  | .var v => .var v
  | .bot => .bot
  | .imp α β => .imp α.dropBox β.dropBox
  | .and α β => .conj α.dropBox β.dropBox
  | .or α β => .disj α.dropBox β.dropBox
  | .box α => α.dropBox

/-- `dropBox` does not increase syntactic formula size. -/
theorem dropBox_size_le (φ : ModalForm) : φ.dropBox.size ≤ φ.size := by
  induction φ with
  | var _ => exact Nat.le_refl _
  | bot => exact Nat.le_refl _
  | imp α β ih₁ ih₂ => simp only [dropBox, size, IPCForm.size]; omega
  | and α β ih₁ ih₂ => simp only [dropBox, size, IPCForm.size]; omega
  | or α β ih₁ ih₂ => simp only [dropBox, size, IPCForm.size]; omega
  | box α ih => simp only [dropBox, size]; omega

/-- `dropBox` commutes with `impChain`. -/
theorem dropBox_impChain (Δ : List ModalForm) (γ : ModalForm) :
    (impChain Δ γ).dropBox = (Δ.map dropBox).foldr IPCForm.imp γ.dropBox := by
  induction Δ with
  | nil => rfl
  | cons δ Δ ih => simp [impChain_cons, dropBox, ih]

/-- Classical Boolean evaluation of a `ModalForm` (treating `□` as the identity). -/
def classicalEval (ρ : Nat → Bool) : ModalForm → Bool
  | .var v => ρ v
  | .bot => false
  | .imp α β => !(α.classicalEval ρ) || β.classicalEval ρ
  | .and α β => α.classicalEval ρ && β.classicalEval ρ
  | .or α β => α.classicalEval ρ || β.classicalEval ρ
  | .box α => α.classicalEval ρ

/-- Classical evaluation of `φ` equals classical evaluation of `φ.dropBox`. -/
theorem classicalEval_eq_dropBox_eval (ρ : Nat → Bool) (φ : ModalForm) :
    φ.classicalEval ρ = φ.dropBox.eval ρ := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp α β ih₁ ih₂ => simp [classicalEval, dropBox, IPCForm.eval, ih₁, ih₂]
  | and α β ih₁ ih₂ => simp [classicalEval, dropBox, IPCForm.eval, ih₁, ih₂]
  | or α β ih₁ ih₂ => simp [classicalEval, dropBox, IPCForm.eval, ih₁, ih₂]
  | box α ih => simp [classicalEval, dropBox, ih]

/-- Classical evaluation depends only on variables occurring in `φ.vars`. -/
theorem classicalEval_eq_of_vars {φ : ModalForm} {ρ₁ ρ₂ : Nat → Bool}
    (h : ∀ v ∈ φ.vars, ρ₁ v = ρ₂ v) : φ.classicalEval ρ₁ = φ.classicalEval ρ₂ := by
  induction φ with
  | var v => exact h v List.mem_cons_self
  | bot => rfl
  | imp α β ih₁ ih₂ =>
      simp only [classicalEval,
        ih₁ (fun v hv => h v (List.mem_append_left _ hv)),
        ih₂ (fun v hv => h v (List.mem_append_right _ hv))]
  | and α β ih₁ ih₂ =>
      simp only [classicalEval,
        ih₁ (fun v hv => h v (List.mem_append_left _ hv)),
        ih₂ (fun v hv => h v (List.mem_append_right _ hv))]
  | or α β ih₁ ih₂ =>
      simp only [classicalEval,
        ih₁ (fun v hv => h v (List.mem_append_left _ hv)),
        ih₂ (fun v hv => h v (List.mem_append_right _ hv))]
  | box α ih => exact ih h

/-- Propositional-skeleton evaluation treating every `.var v` and top-level `.box α` as
an independent Boolean atom evaluated by `ρ : ModalForm → Bool`. -/
def evalWithAtomVal (ρ : ModalForm → Bool) : ModalForm → Bool
  | .var v => ρ (.var v)
  | .bot => false
  | .imp α β => !(α.evalWithAtomVal ρ) || β.evalWithAtomVal ρ
  | .and α β => α.evalWithAtomVal ρ && β.evalWithAtomVal ρ
  | .or α β => α.evalWithAtomVal ρ || β.evalWithAtomVal ρ
  | .box α => ρ (.box α)

/-- Propositional-skeleton evaluation of `impChain Δ γ`. -/
theorem evalWithAtomVal_impChain (ρ : ModalForm → Bool) (Δ : List ModalForm) (γ : ModalForm) :
    (impChain Δ γ).evalWithAtomVal ρ = true ↔
      ((∀ δ ∈ Δ, δ.evalWithAtomVal ρ = true) → γ.evalWithAtomVal ρ = true) := by
  induction Δ with
  | nil => simp [impChain_nil]
  | cons δ Δ ih =>
      simp only [impChain_cons, evalWithAtomVal, Bool.or_eq_true, Bool.not_eq_true',
        List.mem_cons]
      rw [ih]
      constructor
      · intro h hall
        rcases h with hδ | hrest
        · exfalso
          have hT := hall δ (Or.inl rfl)
          rw [hT] at hδ
          cases hδ
        · exact hrest (fun θ hθ => hall θ (Or.inr hθ))
      · intro h
        cases hδ : δ.evalWithAtomVal ρ with
        | false => exact Or.inl rfl
        | true =>
            right
            intro hall'
            exact h (fun θ hθ => hθ.elim (fun he => he ▸ hδ) (hall' θ))

/-- On box-free formulas, `evalWithAtomVal ρ φ` agrees with `classicalEval (fun v => ρ (.var v)) φ`. -/
theorem evalWithAtomVal_of_isBoxFree {φ : ModalForm} (hbf : φ.isBoxFree = true)
    (ρ : ModalForm → Bool) :
    φ.evalWithAtomVal ρ = φ.classicalEval (fun v => ρ (.var v)) := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp α β ih₁ ih₂ =>
      simp only [isBoxFree, Bool.and_eq_true] at hbf
      simp only [evalWithAtomVal, classicalEval, ih₁ hbf.1, ih₂ hbf.2]
  | and α β ih₁ ih₂ =>
      simp only [isBoxFree, Bool.and_eq_true] at hbf
      simp only [evalWithAtomVal, classicalEval, ih₁ hbf.1, ih₂ hbf.2]
  | or α β ih₁ ih₂ =>
      simp only [isBoxFree, Bool.and_eq_true] at hbf
      simp only [evalWithAtomVal, classicalEval, ih₁ hbf.1, ih₂ hbf.2]
  | box _ => simp [isBoxFree] at hbf

/-- Top-level propositional atoms (variables and outermost `□`-subformulas) of `φ`. -/
def propAtoms : ModalForm → List ModalForm
  | .var v => [.var v]
  | .bot => []
  | .imp α β => α.propAtoms ++ β.propAtoms
  | .and α β => α.propAtoms ++ β.propAtoms
  | .or α β => α.propAtoms ++ β.propAtoms
  | .box α => [.box α]

private theorem evalWithAtomVal_congr {ρ₁ ρ₂ : ModalForm → Bool} :
    ∀ φ : ModalForm, (∀ a ∈ φ.propAtoms, ρ₁ a = ρ₂ a) →
      φ.evalWithAtomVal ρ₁ = φ.evalWithAtomVal ρ₂
  | .var v, h => h (.var v) List.mem_cons_self
  | .bot, _ => rfl
  | .imp α β, h => by
      simp only [evalWithAtomVal]
      rw [evalWithAtomVal_congr α (fun a ha => h a (List.mem_append_left _ ha)),
        evalWithAtomVal_congr β (fun a ha => h a (List.mem_append_right _ ha))]
  | .and α β, h => by
      simp only [evalWithAtomVal]
      rw [evalWithAtomVal_congr α (fun a ha => h a (List.mem_append_left _ ha)),
        evalWithAtomVal_congr β (fun a ha => h a (List.mem_append_right _ ha))]
  | .or α β, h => by
      simp only [evalWithAtomVal]
      rw [evalWithAtomVal_congr α (fun a ha => h a (List.mem_append_left _ ha)),
        evalWithAtomVal_congr β (fun a ha => h a (List.mem_append_right _ ha))]
  | .box α, h => h (.box α) List.mem_cons_self

private def checkPropTautAux (φ : ModalForm) :
    List ModalForm → (ModalForm → Bool) → Bool
  | [], ρ => φ.evalWithAtomVal ρ
  | a :: rest, ρ =>
      checkPropTautAux φ rest (fun x => if x = a then false else ρ x) &&
      checkPropTautAux φ rest (fun x => if x = a then true else ρ x)

private theorem checkPropTautAux_iff (φ : ModalForm) :
    ∀ (atoms : List ModalForm) (ρ₀ : ModalForm → Bool),
      checkPropTautAux φ atoms ρ₀ = true ↔
        ∀ ρ : ModalForm → Bool, (∀ x, x ∉ atoms → ρ x = ρ₀ x) → φ.evalWithAtomVal ρ = true
  | [], ρ₀ => by
      simp only [checkPropTautAux, List.not_mem_nil, not_false_eq_true, forall_true_left]
      constructor
      · intro h ρ hρ
        have heq : ρ = ρ₀ := funext hρ
        rw [heq]; exact h
      · intro h
        exact h ρ₀ (fun _ => rfl)
  | a :: rest, ρ₀ => by
      simp only [checkPropTautAux, Bool.and_eq_true]
      let ρF : ModalForm → Bool := fun x => if x = a then false else ρ₀ x
      let ρT : ModalForm → Bool := fun x => if x = a then true else ρ₀ x
      have ihF := checkPropTautAux_iff φ rest ρF
      have ihT := checkPropTautAux_iff φ rest ρT
      constructor
      · rintro ⟨hF, hT⟩ ρ hρ
        cases ha : ρ a with
        | false =>
            refine ihF.mp hF ρ (fun x hx => ?_)
            by_cases hxa : x = a
            · subst hxa; simp [ρF, ha]
            · simp only [ρF, hxa, ↓reduceIte]
              exact hρ x (fun hm => (List.mem_cons.mp hm).elim hxa hx)
        | true =>
            refine ihT.mp hT ρ (fun x hx => ?_)
            by_cases hxa : x = a
            · subst hxa; simp [ρT, ha]
            · simp only [ρT, hxa, ↓reduceIte]
              exact hρ x (fun hm => (List.mem_cons.mp hm).elim hxa hx)
      · intro h
        refine ⟨ihF.mpr (fun ρ hρ => h ρ (fun x hx => ?_)),
          ihT.mpr (fun ρ hρ => h ρ (fun x hx => ?_))⟩
        · have hxa : x ≠ a := fun he => hx (he ▸ List.mem_cons_self)
          have hxr : x ∉ rest := fun hr => hx (List.mem_cons_of_mem _ hr)
          have h1 := hρ x hxr
          simpa [ρF, hxa] using h1
        · have hxa : x ≠ a := fun he => hx (he ▸ List.mem_cons_self)
          have hxr : x ∉ rest := fun hr => hx (List.mem_cons_of_mem _ hr)
          have h1 := hρ x hxr
          simpa [ρT, hxa] using h1

/-- Computable decision procedure testing whether `φ` is a classical propositional tautology
over its atomic variables and outermost `□`-subformulas (`1`-line tautology schema). -/
def isPropTaut (φ : ModalForm) : Bool :=
  checkPropTautAux φ φ.propAtoms (fun _ => false)

/-- Soundness and completeness of `isPropTaut`: `isPropTaut φ = true` if and only if
`φ.evalWithAtomVal ρ = true` for every Boolean atom valuation `ρ : ModalForm → Bool`. -/
theorem isPropTaut_iff (φ : ModalForm) :
    isPropTaut φ = true ↔ ∀ ρ : ModalForm → Bool, φ.evalWithAtomVal ρ = true := by
  have h := checkPropTautAux_iff φ φ.propAtoms (fun _ => false)
  constructor
  · intro ht ρ
    let ρ' : ModalForm → Bool := fun x => if x ∈ φ.propAtoms then ρ x else false
    have h1 := h.mp ht ρ' (fun x hx => by simp [ρ', hx])
    rw [@evalWithAtomVal_congr ρ' ρ φ (fun a ha => by simp [ρ', ha])] at h1
    exact h1
  · intro hall
    exact h.mpr (fun ρ _ => hall ρ)

/-- Any box-free formula that evaluates to `true` under all Boolean valuations satisfies `isPropTaut`. -/
theorem isPropTaut_of_classical_boxFree {φ : ModalForm} (hbf : φ.isBoxFree = true)
    (hval : ∀ ρ : Nat → Bool, φ.classicalEval ρ = true) : isPropTaut φ = true := by
  rw [isPropTaut_iff]
  intro ρ
  rw [evalWithAtomVal_of_isBoxFree hbf ρ]
  exact hval (fun v => ρ (.var v))

/-- Every propositional tautology remains classically valid after erasing all `□` operators. -/
theorem dropBox_eval_of_isPropTaut {φ : ModalForm} (ht : isPropTaut φ = true) (ρ : Nat → Bool) :
    φ.dropBox.eval ρ = true := by
  rw [← classicalEval_eq_dropBox_eval]
  have heq : ∀ ψ : ModalForm, ψ.classicalEval ρ = ψ.evalWithAtomVal (fun x => x.classicalEval ρ) := by
    intro ψ
    induction ψ with
    | var _ => rfl
    | bot => rfl
    | imp α β ih₁ ih₂ => simp [classicalEval, evalWithAtomVal, ih₁, ih₂]
    | and α β ih₁ ih₂ => simp [classicalEval, evalWithAtomVal, ih₁, ih₂]
    | or α β ih₁ ih₂ => simp [classicalEval, evalWithAtomVal, ih₁, ih₂]
    | box α => rfl
  rw [heq φ]
  exact (isPropTaut_iff φ).mp ht (fun x => x.classicalEval ρ)

end ModalForm

/-- Embed an `IPCForm` as a box-free `ModalForm`. -/
def _root_.PNP.IntuitionisticFrege.IPCForm.toModalForm : IPCForm → ModalForm
  | .var v => .var v
  | .bot => .bot
  | .imp α β => .imp α.toModalForm β.toModalForm
  | .conj α β => .and α.toModalForm β.toModalForm
  | .disj α β => .or α.toModalForm β.toModalForm

/-- Embed an `ImpForm` as a box-free `ModalForm`. -/
def _root_.PNP.IntuitionisticFrege.ImpForm.toModalForm (φ : ImpForm) : ModalForm :=
  φ.toIPCForm.toModalForm

/-- Every embedded `IPCForm` is box-free. -/
@[simp] theorem ipcForm_toModalForm_isBoxFree (φ : IPCForm) :
    φ.toModalForm.isBoxFree = true := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp α β ih₁ ih₂ => simp [IPCForm.toModalForm, ModalForm.isBoxFree, ih₁, ih₂]
  | conj α β ih₁ ih₂ => simp [IPCForm.toModalForm, ModalForm.isBoxFree, ih₁, ih₂]
  | disj α β ih₁ ih₂ => simp [IPCForm.toModalForm, ModalForm.isBoxFree, ih₁, ih₂]

/-- Every embedded `ImpForm` is box-free. -/
@[simp] theorem impForm_toModalForm_isBoxFree (φ : ImpForm) :
    φ.toModalForm.isBoxFree = true :=
  ipcForm_toModalForm_isBoxFree φ.toIPCForm

/-- `dropBox` is a left inverse to `IPCForm.toModalForm`. -/
@[simp] theorem dropBox_ipcForm_toModalForm (φ : IPCForm) :
    φ.toModalForm.dropBox = φ := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp α β ih₁ ih₂ => simp [IPCForm.toModalForm, ModalForm.dropBox, ih₁, ih₂]
  | conj α β ih₁ ih₂ => simp [IPCForm.toModalForm, ModalForm.dropBox, ih₁, ih₂]
  | disj α β ih₁ ih₂ => simp [IPCForm.toModalForm, ModalForm.dropBox, ih₁, ih₂]

/-- Classical evaluation of `φ.toModalForm` matches `IPCForm.eval`. -/
@[simp] theorem classicalEval_ipcForm_toModalForm (ρ : Nat → Bool) (φ : IPCForm) :
    φ.toModalForm.classicalEval ρ = φ.eval ρ := by
  rw [ModalForm.classicalEval_eq_dropBox_eval, dropBox_ipcForm_toModalForm]

/-- Classical evaluation of `φ.toModalForm` for `ImpForm` matches `ImpForm.eval`. -/
@[simp] theorem classicalEval_impForm_toModalForm (ρ : Nat → Bool) (φ : ImpForm) :
    φ.toModalForm.classicalEval ρ = φ.eval ρ := by
  simp [ImpForm.toModalForm, ImpForm.eval_toIPCForm]

/-- Variable list of `φ.toModalForm` equals `φ.vars` for `IPCForm`. -/
@[simp] theorem vars_ipcForm_toModalForm (φ : IPCForm) :
    φ.toModalForm.vars = φ.vars := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp α β ih₁ ih₂ => simp [IPCForm.toModalForm, ModalForm.vars, IPCForm.vars, ih₁, ih₂]
  | conj α β ih₁ ih₂ => simp [IPCForm.toModalForm, ModalForm.vars, IPCForm.vars, ih₁, ih₂]
  | disj α β ih₁ ih₂ => simp [IPCForm.toModalForm, ModalForm.vars, IPCForm.vars, ih₁, ih₂]

/-- Exact syntactic size preservation under `IPCForm.toModalForm`. -/
@[simp] theorem size_ipcForm_toModalForm (φ : IPCForm) :
    φ.toModalForm.size = φ.size := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp α β ih₁ ih₂ => simp [IPCForm.toModalForm, ModalForm.size, IPCForm.size, ih₁, ih₂]
  | conj α β ih₁ ih₂ => simp [IPCForm.toModalForm, ModalForm.size, IPCForm.size, ih₁, ih₂]
  | disj α β ih₁ ih₂ => simp [IPCForm.toModalForm, ModalForm.size, IPCForm.size, ih₁, ih₂]

/-- Exact syntactic size preservation under `ImpForm.toModalForm`. -/
@[simp] theorem size_impForm_toModalForm (φ : ImpForm) :
    φ.toModalForm.size = φ.size := by
  induction φ with
  | var _ => rfl
  | imp α β ih₁ ih₂ =>
      simp only [ImpForm.toModalForm, ImpForm.toIPCForm, IPCForm.toModalForm, ModalForm.size,
        ImpForm.size] at ih₁ ih₂ ⊢
      omega

/-! ## Section 2: Finite & General Kripke Frames for `K`, `K4`, `S4`, and `GL` -/

/-- Normal modal logics covered by our Frege calculi (`K`, `K4`, `S4`, and Gödel–Löb `GL`). -/
inductive ModalLogic where
  | K
  | K4
  | S4
  | GL
  deriving DecidableEq, Repr

/-- Finite computable Kripke frame `(Fin numWorlds, rel)`. -/
structure FinKripkeFrame where
  numWorlds : Nat
  rel : Fin numWorlds → Fin numWorlds → Bool

/-- Transitivity of a finite Kripke frame (`K4` / `S4` / `GL`). -/
def FinKripkeFrame.IsTransitive (F : FinKripkeFrame) : Prop :=
  ∀ u v w : Fin F.numWorlds, F.rel u v = true → F.rel v w = true → F.rel u w = true

/-- Reflexivity of a finite Kripke frame (`S4`). -/
def FinKripkeFrame.IsReflexive (F : FinKripkeFrame) : Prop :=
  ∀ w : Fin F.numWorlds, F.rel w w = true

/-- Irreflexivity of a finite Kripke frame (`GL` finite frames). -/
def FinKripkeFrame.IsIrreflexive (F : FinKripkeFrame) : Prop :=
  ∀ w : Fin F.numWorlds, F.rel w w = false

/-- Frame admissibility predicate on finite Kripke frames for each `ModalLogic`. -/
def FinKripkeFrame.Admits (F : FinKripkeFrame) : ModalLogic → Prop
  | .K => True
  | .K4 => F.IsTransitive
  | .S4 => F.IsReflexive ∧ F.IsTransitive
  | .GL => F.IsIrreflexive ∧ F.IsTransitive

/-- Finite computable Kripke model `(W, R, V)`. -/
structure FinKripkeModel where
  frame : FinKripkeFrame
  val : Fin frame.numWorlds → Nat → Bool

/-- Computable Boolean Kripke evaluation `M, w ⊨ φ` in a `FinKripkeModel`. -/
def evalModalBool (M : FinKripkeModel) (w : Fin M.frame.numWorlds) : ModalForm → Bool
  | .var p => M.val w p
  | .bot => false
  | .imp α β => !(evalModalBool M w α) || evalModalBool M w β
  | .and α β => evalModalBool M w α && evalModalBool M w β
  | .or α β => evalModalBool M w α || evalModalBool M w β
  | .box α => (List.finRange M.frame.numWorlds).all (fun v => !M.frame.rel w v || evalModalBool M v α)

/-- Universal characterization of `evalModalBool M w (.box α) = true`. -/
theorem evalModalBool_box_iff (M : FinKripkeModel) (w : Fin M.frame.numWorlds) (α : ModalForm) :
    evalModalBool M w (.box α) = true ↔
      ∀ v : Fin M.frame.numWorlds, M.frame.rel w v = true → evalModalBool M v α = true := by
  simp only [evalModalBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h v hv
    rcases h v (List.mem_finRange v) with hno | hok
    · rw [hv] at hno; cases hno
    · exact hok
  · intro h v _
    cases hr : M.frame.rel w v with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h v hr)

/-- On box-free formulas, `evalModalBool M w φ` reduces to `φ.classicalEval (M.val w)`. -/
theorem evalModalBool_of_isBoxFree (M : FinKripkeModel) (w : Fin M.frame.numWorlds)
    {φ : ModalForm} (hbf : φ.isBoxFree = true) :
    evalModalBool M w φ = φ.classicalEval (M.val w) := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp α β ih₁ ih₂ =>
      simp only [ModalForm.isBoxFree, Bool.and_eq_true] at hbf
      simp only [evalModalBool, ModalForm.classicalEval, ih₁ hbf.1, ih₂ hbf.2]
  | and α β ih₁ ih₂ =>
      simp only [ModalForm.isBoxFree, Bool.and_eq_true] at hbf
      simp only [evalModalBool, ModalForm.classicalEval, ih₁ hbf.1, ih₂ hbf.2]
  | or α β ih₁ ih₂ =>
      simp only [ModalForm.isBoxFree, Bool.and_eq_true] at hbf
      simp only [evalModalBool, ModalForm.classicalEval, ih₁ hbf.1, ih₂ hbf.2]
  | box _ => simp [ModalForm.isBoxFree] at hbf

/-- Every propositional tautology evaluates to `true` at every world of every `FinKripkeModel`. -/
theorem evalModalBool_propTaut (M : FinKripkeModel) (w : Fin M.frame.numWorlds)
    {φ : ModalForm} (ht : φ.isPropTaut = true) :
    evalModalBool M w φ = true := by
  have heq : ∀ ψ : ModalForm, evalModalBool M w ψ = ψ.evalWithAtomVal (evalModalBool M w) := by
    intro ψ
    induction ψ with
    | var _ => rfl
    | bot => rfl
    | imp α β ih₁ ih₂ => simp [evalModalBool, ModalForm.evalWithAtomVal, ih₁, ih₂]
    | and α β ih₁ ih₂ => simp [evalModalBool, ModalForm.evalWithAtomVal, ih₁, ih₂]
    | or α β ih₁ ih₂ => simp [evalModalBool, ModalForm.evalWithAtomVal, ih₁, ih₂]
    | box _ => rfl
  rw [heq φ]
  exact (ModalForm.isPropTaut_iff φ).mp ht (evalModalBool M w)

private def reachableCount (F : FinKripkeFrame) (w : Fin F.numWorlds) : Nat :=
  (List.finRange F.numWorlds).countP (fun u => F.rel w u)

private theorem countP_lt_of_imp_ne {α : Type} (p q : α → Bool) :
    ∀ xs : List α,
      (∀ x ∈ xs, p x = true → q x = true) →
      (∃ x ∈ xs, p x = false ∧ q x = true) →
      xs.countP p < xs.countP q
  | [], _, ⟨_, h, _⟩ => False.elim (List.not_mem_nil h)
  | x :: xs, himp, hex => by
      have himp_xs : ∀ y ∈ xs, p y = true → q y = true :=
        fun y hy => himp y (List.mem_cons_of_mem _ hy)
      have hle_tail : ∀ (ys : List α), (∀ y ∈ ys, p y = true → q y = true) →
          ys.countP p ≤ ys.countP q := by
        intro ys hys
        induction ys with
        | nil => exact Nat.le_refl 0
        | cons z zs ihz =>
            have hzt := ihz (fun u hu => hys u (List.mem_cons_of_mem _ hu))
            have hz0 := hys z List.mem_cons_self
            cases hpz : p z <;> cases hqz : q z
            · simp [hpz, hqz]; omega
            · simp [hpz, hqz]; omega
            · rw [hpz, hqz] at hz0; exact absurd (hz0 rfl) (by decide)
            · simp [hpz, hqz]; omega
      rcases hex with ⟨y, hy, hpy, hqy⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · have hle := hle_tail xs himp_xs
        simp [hpy, hqy]
        omega
      · have ih := countP_lt_of_imp_ne p q xs himp_xs ⟨y, hy', hpy, hqy⟩
        have hx0 := himp x List.mem_cons_self
        cases hpx : p x <;> cases hqx : q x
        · simp [hpx, hqx]; omega
        · simp [hpx, hqx]; omega
        · rw [hpx, hqx] at hx0; exact absurd (hx0 rfl) (by decide)
        · simp [hpx, hqx]; omega

private theorem reachableCount_lt {F : FinKripkeFrame} (hirr : F.IsIrreflexive)
    (htr : F.IsTransitive) {w v : Fin F.numWorlds} (hrel : F.rel w v = true) :
    reachableCount F v < reachableCount F w :=
  countP_lt_of_imp_ne (fun u => F.rel v u) (fun u => F.rel w u) (List.finRange F.numWorlds)
    (fun u _ hvu => htr w v u hrel hvu)
    ⟨v, List.mem_finRange v, hirr v, hrel⟩

/-- Finite converse-well-founded induction for `GL`: if a property `P` on worlds holds whenever
it holds at all `R`-successors, then `P` holds at every world of any finite irreflexive
transitive frame (strictly choice-free via `reachableCount`). -/
theorem finGL_induction {F : FinKripkeFrame} (hirr : F.IsIrreflexive) (htr : F.IsTransitive)
    (P : Fin F.numWorlds → Prop)
    (hstep : ∀ w : Fin F.numWorlds, (∀ v : Fin F.numWorlds, F.rel w v = true → P v) → P w) :
    ∀ w : Fin F.numWorlds, P w := by
  have hrank : ∀ n : Nat, ∀ w : Fin F.numWorlds, reachableCount F w = n → P w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro w hwn
        apply hstep w
        intro v hv
        have hlt : reachableCount F v < n := hwn ▸ reachableCount_lt hirr htr hv
        exact ih (reachableCount F v) hlt v rfl
  intro w
  exact hrank (reachableCount F w) w rfl

/-- General (possibly infinite) Kripke frame `(World, rel)`. -/
structure KripkeFrame where
  World : Type
  rel : World → World → Prop

/-- Transitivity of a general Kripke frame. -/
def KripkeFrame.IsTransitive (F : KripkeFrame) : Prop :=
  ∀ u v w : F.World, F.rel u v → F.rel v w → F.rel u w

/-- Reflexivity of a general Kripke frame. -/
def KripkeFrame.IsReflexive (F : KripkeFrame) : Prop :=
  ∀ w : F.World, F.rel w w

/-- Converse well-foundedness of a general Kripke frame (`GL`). -/
def KripkeFrame.IsConverseWF (F : KripkeFrame) : Prop :=
  WellFounded (fun v u => F.rel u v)

/-- Frame admissibility predicate on general Kripke frames for each `ModalLogic`. -/
def KripkeFrame.Admits (F : KripkeFrame) : ModalLogic → Prop
  | .K => True
  | .K4 => F.IsTransitive
  | .S4 => F.IsReflexive ∧ F.IsTransitive
  | .GL => F.IsConverseWF ∧ F.IsTransitive

/-- Every finite irreflexive transitive frame is converse well-founded (`IsGLFrame`). -/
theorem finKripkeFrame_isConverseWF {F : FinKripkeFrame} (hirr : F.IsIrreflexive)
    (htr : F.IsTransitive) : WellFounded (fun v u => F.rel u v = true) :=
  ⟨fun w => finGL_induction hirr htr (Acc (fun v u => F.rel u v = true))
    (fun u ih => ⟨u, fun v huv => ih v huv⟩) w⟩

/-- General Kripke model `(W, R, V)`. -/
structure KripkeModel where
  frame : KripkeFrame
  val : frame.World → Nat → Prop

/-- General Kripke forcing relation `M, w ⊩ φ`. -/
def forces (M : KripkeModel) (w : M.frame.World) : ModalForm → Prop
  | .var p => M.val w p
  | .bot => False
  | .imp α β => forces M w α → forces M w β
  | .and α β => forces M w α ∧ forces M w β
  | .or α β => forces M w α ∨ forces M w β
  | .box α => ∀ v : M.frame.World, M.frame.rel w v → forces M v α

/-- Embed a `FinKripkeFrame` as a general `KripkeFrame`. -/
def FinKripkeFrame.toKripkeFrame (F : FinKripkeFrame) : KripkeFrame where
  World := Fin F.numWorlds
  rel u v := F.rel u v = true

/-- Embed a `FinKripkeModel` as a general `KripkeModel`. -/
def FinKripkeModel.toKripkeModel (M : FinKripkeModel) : KripkeModel where
  frame := M.frame.toKripkeFrame
  val w p := M.val w p = true

/-- Exact agreement between `forces` and `evalModalBool` on embedded finite Kripke models. -/
theorem forces_toKripkeModel_iff (M : FinKripkeModel) (w : Fin M.frame.numWorlds) (φ : ModalForm) :
    forces M.toKripkeModel w φ ↔ evalModalBool M w φ = true := by
  induction φ generalizing w with
  | var p => rfl
  | bot => simp [forces, evalModalBool]
  | imp α β ih₁ ih₂ =>
      simp only [forces, evalModalBool, Bool.or_eq_true, Bool.not_eq_true']
      rw [ih₁ w, ih₂ w]
      cases evalModalBool M w α <;> cases evalModalBool M w β <;> simp
  | and α β ih₁ ih₂ =>
      simp only [forces, evalModalBool, Bool.and_eq_true]
      rw [ih₁ w, ih₂ w]
  | or α β ih₁ ih₂ =>
      simp only [forces, evalModalBool, Bool.or_eq_true]
      rw [ih₁ w, ih₂ w]
  | box α ih =>
      simp only [forces, FinKripkeModel.toKripkeModel, FinKripkeFrame.toKripkeFrame,
        evalModalBool_box_iff]
      constructor
      · intro h v hv; exact (ih v).mp (h v hv)
      · intro h v hv; exact (ih v).mpr (h v hv)

/-! ## Section 3: Modal Axioms, Hilbert Modal Frege Calculi, & Kripke Soundness -/

/-- Modal axiom schemas: distribution `K`, positive introspection `4`, reflexivity `T`, and
Löb's axiom `GL`. -/
inductive ModalAxiom where
  | k (α β : ModalForm)
  | four (α : ModalForm)
  | t (α : ModalForm)
  | lob (α : ModalForm)
  deriving DecidableEq, Repr

/-- Modal formula denoted by a `ModalAxiom`. -/
def ModalAxiom.formula : ModalAxiom → ModalForm
  | .k α β => .imp (.box (.imp α β)) (.imp (.box α) (.box β))
  | .four α => .imp (.box α) (.box (.box α))
  | .t α => .imp (.box α) α
  | .lob α => .imp (.box (.imp (.box α) α)) (.box α)

/-- Check whether `ModalAxiom` `a` is included in modal logic `L`.
Note that `GL` includes `K`, `4` (which is also derivable from `K + GL`), and `GL`. -/
def ModalAxiom.allowed : ModalLogic → ModalAxiom → Bool
  | .K, .k _ _ => true
  | .K, _ => false
  | .K4, .k _ _ => true
  | .K4, .four _ => true
  | .K4, _ => false
  | .S4, .k _ _ => true
  | .S4, .four _ => true
  | .S4, .t _ => true
  | .S4, _ => false
  | .GL, .k _ _ => true
  | .GL, .four _ => true
  | .GL, .lob _ => true
  | .GL, .t _ => false

private theorem evalModalBool_imp_iff (M : FinKripkeModel) (w : Fin M.frame.numWorlds)
    (α β : ModalForm) :
    evalModalBool M w (.imp α β) = true ↔
      (evalModalBool M w α = true → evalModalBool M w β = true) := by
  simp only [evalModalBool, Bool.or_eq_true, Bool.not_eq_true']
  cases evalModalBool M w α <;> cases evalModalBool M w β <;> simp

/-- Every axiom allowed in `L` evaluates to `true` at every world of every admissible `FinKripkeModel`. -/
theorem ModalAxiom.fin_sound {L : ModalLogic} {a : ModalAxiom} (ha : a.allowed L = true)
    (M : FinKripkeModel) (hF : M.frame.Admits L) (w : Fin M.frame.numWorlds) :
    evalModalBool M w a.formula = true := by
  cases a with
  | k α β =>
      rw [formula, evalModalBool_imp_iff, evalModalBool_imp_iff,
        evalModalBool_box_iff, evalModalBool_box_iff, evalModalBool_box_iff]
      intro h1 h2 v hv
      exact (evalModalBool_imp_iff M v α β).mp (h1 v hv) (h2 v hv)
  | four α =>
      have htr : M.frame.IsTransitive := by
        cases L with
        | K => simp [allowed] at ha
        | K4 => exact hF
        | S4 => exact hF.2
        | GL => exact hF.2
      rw [formula, evalModalBool_imp_iff, evalModalBool_box_iff, evalModalBool_box_iff]
      intro h1 v hv
      rw [evalModalBool_box_iff]
      intro u hu
      exact h1 u (htr w v u hv hu)
  | t α =>
      have href : M.frame.IsReflexive := by
        cases L with
        | K => simp [allowed] at ha
        | K4 => simp [allowed] at ha
        | S4 => exact hF.1
        | GL => simp [allowed] at ha
      rw [formula, evalModalBool_imp_iff, evalModalBool_box_iff]
      intro h1
      exact h1 w (href w)
  | lob α =>
      have hgl : M.frame.IsIrreflexive ∧ M.frame.IsTransitive := by
        cases L with
        | K => simp [allowed] at ha
        | K4 => simp [allowed] at ha
        | S4 => simp [allowed] at ha
        | GL => exact hF
      rw [formula, evalModalBool_imp_iff, evalModalBool_box_iff, evalModalBool_box_iff]
      intro h1
      have hkey : ∀ u : Fin M.frame.numWorlds,
          (∀ v : Fin M.frame.numWorlds, M.frame.rel u v = true →
            evalModalBool M v (.imp (.box α) α) = true) →
          ∀ v : Fin M.frame.numWorlds, M.frame.rel u v = true →
            evalModalBool M v α = true := by
        refine finGL_induction hgl.1 hgl.2 _ (fun u ih hbox v huv => ?_)
        have hbox_v : evalModalBool M v (.box α) = true := by
          rw [evalModalBool_box_iff]
          exact ih v huv (fun z hvz => hbox z (hgl.2 u v z huv hvz))
        exact (evalModalBool_imp_iff M v (.box α) α).mp (hbox v huv) hbox_v
      exact hkey w h1

/-- Every axiom allowed in `L` is forced at every world of every admissible general `KripkeModel`. -/
theorem ModalAxiom.sound {L : ModalLogic} {a : ModalAxiom} (ha : a.allowed L = true)
    (M : KripkeModel) (hF : M.frame.Admits L) (w : M.frame.World) :
    forces M w a.formula := by
  cases a with
  | k α β =>
      intro h1 h2 v hv
      exact h1 v hv (h2 v hv)
  | four α =>
      have htr : M.frame.IsTransitive := by
        cases L with
        | K => simp [allowed] at ha
        | K4 => exact hF
        | S4 => exact hF.2
        | GL => exact hF.2
      intro h1 v hv u hu
      exact h1 u (htr w v u hv hu)
  | t α =>
      have href : M.frame.IsReflexive := by
        cases L with
        | K => simp [allowed] at ha
        | K4 => simp [allowed] at ha
        | S4 => exact hF.1
        | GL => simp [allowed] at ha
      intro h1
      exact h1 w (href w)
  | lob α =>
      have hgl : M.frame.IsConverseWF ∧ M.frame.IsTransitive := by
        cases L with
        | K => simp [allowed] at ha
        | K4 => simp [allowed] at ha
        | S4 => simp [allowed] at ha
        | GL => exact hF
      intro hbox v hv
      have hind : ∀ u : M.frame.World,
          (∀ z : M.frame.World, M.frame.rel u z → forces M z (.imp (.box α) α)) →
          ∀ z : M.frame.World, M.frame.rel u z → forces M z α := by
        intro u
        induction u using hgl.1.induction with
        | h u ih =>
            intro hu z huz
            apply hu z huz
            intro y hzy
            exact ih z huz (fun y' hy' => hu y' (hgl.2 u z y' huz hy')) y hzy
      exact hind w hbox v hv

/-- Single proof line of a normal modal Frege derivation (`ModalFrege`).
`propTaut` treats every classical propositional tautology over atomic and `□`-subformulas as
a single `1`-line axiom schema. -/
inductive ModalFregeStep where
  | hyp (α : ModalForm)
  | propTaut (φ : ModalForm)
  | ax (a : ModalAxiom)
  | mp (u₀ u₁ : Nat)
  | nec (u : Nat)
  deriving DecidableEq, Repr

/-- Proof-line record `(formula, isPureTheorem)` tracking whether a line depends on zero local
hypotheses (allowing global Necessitation `.nec`). -/
abbrev ModalFregeNode := ModalForm × Bool

/-- Formula and purity flag produced by a `ModalFregeStep` relative to prior lines `prev`. -/
def ModalFregeStep.node (prev : List ModalFregeNode) : ModalFregeStep → ModalFregeNode
  | .hyp α => (α, false)
  | .propTaut φ => (φ, true)
  | .ax a => (a.formula, true)
  | .mp u₀ u₁ =>
      let n₀ := prev.getD u₀ (.bot, false)
      let n₁ := prev.getD u₁ (.bot, false)
      match n₀.1 with
      | .imp _ β => (β, n₀.2 && n₁.2)
      | _ => (.bot, false)
  | .nec u =>
      let nu := prev.getD u (.bot, false)
      (.box nu.1, nu.2)

/-- Local validity check for a `ModalFregeStep` in modal logic `L` with local context `Γ`. -/
def ModalFregeStep.isValid (L : ModalLogic) (Γ : List ModalForm) (prev : List ModalFregeNode) :
    ModalFregeStep → Bool
  | .hyp α => decide (α ∈ Γ)
  | .propTaut φ => φ.isPropTaut
  | .ax a => a.allowed L
  | .mp u₀ u₁ =>
      decide (u₀ < prev.length) && decide (u₁ < prev.length) &&
      match (prev.getD u₀ (.bot, false)).1 with
      | .imp α _ => decide ((prev.getD u₁ (.bot, false)).1 = α)
      | _ => false
  | .nec u =>
      decide (u < prev.length) && (prev.getD u (.bot, false)).2

/-- Execute a trace of `ModalFregeStep`s starting from `prev`. -/
def modalFregeRun (prev : List ModalFregeNode) : List ModalFregeStep → List ModalFregeNode
  | [] => prev
  | s :: ss => modalFregeRun (prev ++ [s.node prev]) ss

/-- Sequential validity check for a trace of `ModalFregeStep`s. -/
def modalFregeStepsValid (L : ModalLogic) (Γ : List ModalForm) (prev : List ModalFregeNode) :
    List ModalFregeStep → Bool
  | [] => true
  | s :: ss => s.isValid L Γ prev && modalFregeStepsValid L Γ (prev ++ [s.node prev]) ss

/-- Length of `modalFregeRun prev ss`. -/
theorem modalFregeRun_length (prev : List ModalFregeNode) (ss : List ModalFregeStep) :
    (modalFregeRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [modalFregeRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Prefix preservation of `modalFregeRun`. -/
theorem modalFregeRun_getD_prefix (prev : List ModalFregeNode) (ss : List ModalFregeStep) {k : Nat}
    (hk : k < prev.length) :
    (modalFregeRun prev ss).getD k (.bot, false) = prev.getD k (.bot, false) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hk1 : k < (prev ++ [s.node prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [modalFregeRun, ih (prev ++ [s.node prev]) hk1]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Append law for `modalFregeRun`. -/
theorem modalFregeRun_append (prev : List ModalFregeNode) (s₁ s₂ : List ModalFregeStep) :
    modalFregeRun prev (s₁ ++ s₂) = modalFregeRun (modalFregeRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, modalFregeRun, ih]

/-- Append law for `modalFregeStepsValid`. -/
theorem modalFregeStepsValid_append (L : ModalLogic) (Γ : List ModalForm)
    (prev : List ModalFregeNode) (s₁ s₂ : List ModalFregeStep) :
    modalFregeStepsValid L Γ prev (s₁ ++ s₂) =
      (modalFregeStepsValid L Γ prev s₁ &&
        modalFregeStepsValid L Γ (modalFregeRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, modalFregeStepsValid, modalFregeRun, Bool.true_and]
  | cons s ss ih =>
      simp only [List.cons_append, modalFregeStepsValid, modalFregeRun, ih, Bool.and_assoc]

/-- Hilbert-style normal modal Frege derivation in modal logic `L` of `goal` from local context `Γ`,
counting every classical propositional tautology instance as `1` line. -/
structure ModalFrege (L : ModalLogic) (Γ : List ModalForm) (goal : ModalForm) where
  steps : List ModalFregeStep
  valid : modalFregeStepsValid L Γ [] steps = true
  nonempty : steps ≠ []
  last_form : ((modalFregeRun [] steps).getD (steps.length - 1) (.bot, false)).1 = goal

/-- Normal modal Frege calculus `K-Frege`. -/
abbrev KFrege := ModalFrege .K

/-- Normal modal Frege calculus `K4-Frege`. -/
abbrev K4Frege := ModalFrege .K4

/-- Normal modal Frege calculus `S4-Frege`. -/
abbrev S4Frege := ModalFrege .S4

/-- Normal modal Frege calculus `GL-Frege` (Gödel–Löb provability logic). -/
abbrev GLFrege := ModalFrege .GL

/-- Proof line count of a `ModalFrege` derivation. -/
def ModalFrege.lines {L : ModalLogic} {Γ : List ModalForm} {goal : ModalForm}
    (π : ModalFrege L Γ goal) : Nat :=
  π.steps.length

/-- Total syntactic symbol size across all lines of a `ModalFrege` derivation. -/
def ModalFrege.symbolSize {L : ModalLogic} {Γ : List ModalForm} {goal : ModalForm}
    (π : ModalFrege L Γ goal) : Nat :=
  ((modalFregeRun [] π.steps).map (fun nd => nd.1.size)).sum

/-- Every `ModalFrege` derivation has at least `1` proof line. -/
theorem ModalFrege.lines_pos {L : ModalLogic} {Γ : List ModalForm} {goal : ModalForm}
    (π : ModalFrege L Γ goal) : 1 ≤ π.lines :=
  List.length_pos_of_ne_nil π.nonempty

/-- Line count never exceeds total symbol size (`π.lines ≤ π.symbolSize`). -/
theorem ModalFrege.lines_le_symbolSize {L : ModalLogic} {Γ : List ModalForm} {goal : ModalForm}
    (π : ModalFrege L Γ goal) : π.lines ≤ π.symbolSize := by
  have hlen : (modalFregeRun [] π.steps).length = π.steps.length := by
    rw [modalFregeRun_length, List.length_nil, Nat.zero_add]
  have hsum : ∀ xs : List ModalFregeNode, xs.length ≤ (xs.map (fun nd => nd.1.size)).sum := by
    intro xs
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
        have hpos := x.1.size_pos
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
  simpa [ModalFrege.lines, ModalFrege.symbolSize, hlen] using hsum (modalFregeRun [] π.steps)

/-- Cast the goal of a `ModalFrege` derivation along an equality, preserving steps and size. -/
def ModalFrege.castGoal {L : ModalLogic} {Γ : List ModalForm} {g₁ g₂ : ModalForm} (h : g₁ = g₂)
    (π : ModalFrege L Γ g₁) : ModalFrege L Γ g₂ :=
  h ▸ π

/-- Line count is invariant under `ModalFrege.castGoal`. -/
@[simp] theorem ModalFrege.lines_castGoal {L : ModalLogic} {Γ : List ModalForm} {g₁ g₂ : ModalForm}
    (h : g₁ = g₂) (π : ModalFrege L Γ g₁) : (π.castGoal h).lines = π.lines := by
  subst h; rfl

/-- In an empty local context `Γ = []`, every derived line in `modalFregeRun [] steps` is pure
(global, independent of hypotheses). -/
theorem modalFregeRun_emptyCtx_pure {L : ModalLogic} :
    ∀ (steps : List ModalFregeStep) (prev : List ModalFregeNode),
      modalFregeStepsValid L [] prev steps = true →
      (∀ nd ∈ prev, nd.2 = true) →
      ∀ nd ∈ modalFregeRun prev steps, nd.2 = true
  | [], prev, _, hp, nd, hnd => hp nd hnd
  | s :: ss, prev, hv, hp, nd, hnd => by
      rw [modalFregeStepsValid, Bool.and_eq_true] at hv
      refine modalFregeRun_emptyCtx_pure ss (prev ++ [s.node prev]) hv.2 ?_ nd hnd
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hp x h1
      · obtain rfl := List.mem_singleton.mp h2
        have hp_get : ∀ u, u < prev.length → (prev.getD u (.bot, false)).2 = true := by
          intro u hu
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
          exact hp _ (List.getElem_mem hu)
        cases s with
        | hyp α => simp [ModalFregeStep.isValid] at hv
        | propTaut _ => rfl
        | ax _ => rfl
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [ModalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [ModalFregeStep.node]
            cases heq : (prev.getD u₀ (.bot, false)).1 with
            | imp a b =>
                dsimp only
                have h0 := hp_get u₀ hs.1.1
                have h1 := hp_get u₁ hs.1.2
                rw [h0, h1]; rfl
            | var _ => rw [heq] at hs; cases hs.2
            | bot => rw [heq] at hs; cases hs.2
            | and _ _ => rw [heq] at hs; cases hs.2
            | or _ _ => rw [heq] at hs; cases hs.2
            | box _ => rw [heq] at hs; cases hs.2
        | nec u =>
            have hs := hv.1
            simp only [ModalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            exact hs.2

private theorem modalFregeSteps_fin_sound_inv (L : ModalLogic) (M : FinKripkeModel)
    (hF : M.frame.Admits L) (Γ : List ModalForm) (steps : List ModalFregeStep) :
    ∀ prev : List ModalFregeNode,
      modalFregeStepsValid L Γ prev steps = true →
      (∀ i < prev.length,
        ((prev.getD i (.bot, false)).2 = true →
          ∀ w : Fin M.frame.numWorlds, evalModalBool M w (prev.getD i (.bot, false)).1 = true) ∧
        (∀ w : Fin M.frame.numWorlds,
          (∀ α ∈ Γ, evalModalBool M w α = true) →
          evalModalBool M w (prev.getD i (.bot, false)).1 = true)) →
      ∀ i < (modalFregeRun prev steps).length,
        (((modalFregeRun prev steps).getD i (.bot, false)).2 = true →
          ∀ w : Fin M.frame.numWorlds,
            evalModalBool M w ((modalFregeRun prev steps).getD i (.bot, false)).1 = true) ∧
        (∀ w : Fin M.frame.numWorlds,
          (∀ α ∈ Γ, evalModalBool M w α = true) →
          evalModalBool M w ((modalFregeRun prev steps).getD i (.bot, false)).1 = true) := by
  induction steps with
  | nil => intro prev _ hprev; exact hprev
  | cons s ss ih =>
      intro prev hv hprev
      rw [modalFregeStepsValid, Bool.and_eq_true] at hv
      apply ih (prev ++ [s.node prev]) hv.2
      intro k hk
      rw [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact hprev k hlt
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        cases s with
        | hyp α =>
            exact ⟨fun h => Bool.noConfusion h, fun w hw => hw α (of_decide_eq_true hv.1)⟩
        | propTaut φ =>
            have hpt := fun w => evalModalBool_propTaut M w hv.1
            exact ⟨fun _ w => hpt w, fun w _ => hpt w⟩
        | ax a =>
            have ha := ModalAxiom.fin_sound hv.1 M hF
            exact ⟨fun _ w => ha w, fun w _ => ha w⟩
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [ModalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
            dsimp only [ModalFregeStep.node]
            cases heq : (prev.getD u₀ (.bot, false)).1 with
            | var _ => rw [heq] at hm; cases hm
            | bot => rw [heq] at hm; cases hm
            | and _ _ => rw [heq] at hm; cases hm
            | or _ _ => rw [heq] at hm; cases hm
            | box _ => rw [heq] at hm; cases hm
            | imp α β =>
                rw [heq] at hm
                have hα_eq : (prev.getD u₁ (.bot, false)).1 = α := of_decide_eq_true hm
                have h0 := hprev u₀ hu₀
                have h1 := hprev u₁ hu₁
                refine ⟨fun hpure w => ?_, fun w hΓ => ?_⟩
                · dsimp only at hpure
                  rw [Bool.and_eq_true] at hpure
                  have h0w := h0.1 hpure.1 w
                  have h1w := h1.1 hpure.2 w
                  rw [heq] at h0w
                  rw [hα_eq] at h1w
                  simp only [evalModalBool, Bool.or_eq_true, Bool.not_eq_true'] at h0w
                  rcases h0w with hf | ht
                  · rw [h1w] at hf; cases hf
                  · exact ht
                · have h0w := h0.2 w hΓ
                  have h1w := h1.2 w hΓ
                  rw [heq] at h0w
                  rw [hα_eq] at h1w
                  simp only [evalModalBool, Bool.or_eq_true, Bool.not_eq_true'] at h0w
                  rcases h0w with hf | ht
                  · rw [h1w] at hf; cases hf
                  · exact ht
        | nec u =>
            have hs := hv.1
            simp only [ModalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have hu_pure := hprev u hs.1
            have hall : ∀ w : Fin M.frame.numWorlds,
                evalModalBool M w (ModalForm.box (prev.getD u (.bot, false)).1) = true := fun w => by
              rw [evalModalBool_box_iff]
              intro v _
              exact hu_pure.1 hs.2 v
            exact ⟨fun _ w => hall w, fun w _ => hall w⟩

/-- **Finite Computable Kripke Soundness (`ModalFrege`):** every line in a `ModalFrege L Γ goal`
derivation holds at any world `w` of an admissible `FinKripkeModel` satisfying `Γ`
(strictly `Classical.choice`-free). -/
theorem modalFrege_fin_sound {L : ModalLogic} {Γ : List ModalForm} {goal : ModalForm}
    (π : ModalFrege L Γ goal) (M : FinKripkeModel) (hF : M.frame.Admits L)
    (w : Fin M.frame.numWorlds) (hΓ : ∀ α ∈ Γ, evalModalBool M w α = true) :
    evalModalBool M w goal = true := by
  have hall := modalFregeSteps_fin_sound_inv L M hF Γ π.steps [] π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (modalFregeRun [] π.steps).length := by
    rw [modalFregeRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
  have hlast := (hall (π.steps.length - 1) hlt).2 w hΓ
  rw [π.last_form] at hlast
  exact hlast

/-- Every line `i` of an empty-context `ModalFrege L [] goal` derivation holds at every world of
every admissible `FinKripkeModel`. -/
theorem modalFrege_emptyCtx_line_fin_sound {L : ModalLogic} {goal : ModalForm}
    (π : ModalFrege L [] goal) (M : FinKripkeModel) (hF : M.frame.Admits L)
    (i : Nat) (hi : i < (modalFregeRun [] π.steps).length) (w : Fin M.frame.numWorlds) :
    evalModalBool M w ((modalFregeRun [] π.steps).getD i (.bot, false)).1 = true := by
  have hall := modalFregeSteps_fin_sound_inv L M hF [] π.steps [] π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  exact (hall i hi).2 w (fun _ h => False.elim (List.not_mem_nil h))

/-- Finite computable Kripke soundness for `K-Frege`. -/
theorem kFrege_fin_sound {Γ : List ModalForm} {goal : ModalForm} (π : KFrege Γ goal)
    (M : FinKripkeModel) (w : Fin M.frame.numWorlds)
    (hΓ : ∀ α ∈ Γ, evalModalBool M w α = true) :
    evalModalBool M w goal = true :=
  modalFrege_fin_sound π M trivial w hΓ

/-- Finite computable Kripke soundness for `K4-Frege` on transitive frames. -/
theorem k4Frege_fin_sound {Γ : List ModalForm} {goal : ModalForm} (π : K4Frege Γ goal)
    (M : FinKripkeModel) (htr : M.frame.IsTransitive) (w : Fin M.frame.numWorlds)
    (hΓ : ∀ α ∈ Γ, evalModalBool M w α = true) :
    evalModalBool M w goal = true :=
  modalFrege_fin_sound π M htr w hΓ

/-- Finite computable Kripke soundness for `S4-Frege` on reflexive transitive frames. -/
theorem s4Frege_fin_sound {Γ : List ModalForm} {goal : ModalForm} (π : S4Frege Γ goal)
    (M : FinKripkeModel) (href : M.frame.IsReflexive) (htr : M.frame.IsTransitive)
    (w : Fin M.frame.numWorlds) (hΓ : ∀ α ∈ Γ, evalModalBool M w α = true) :
    evalModalBool M w goal = true :=
  modalFrege_fin_sound π M ⟨href, htr⟩ w hΓ

/-- Finite computable Kripke soundness for `GL-Frege` on finite irreflexive transitive frames. -/
theorem glFrege_fin_sound {Γ : List ModalForm} {goal : ModalForm} (π : GLFrege Γ goal)
    (M : FinKripkeModel) (hirr : M.frame.IsIrreflexive) (htr : M.frame.IsTransitive)
    (w : Fin M.frame.numWorlds) (hΓ : ∀ α ∈ Γ, evalModalBool M w α = true) :
    evalModalBool M w goal = true :=
  modalFrege_fin_sound π M ⟨hirr, htr⟩ w hΓ

private theorem forces_of_isPropTaut (M : KripkeModel) (w : M.frame.World)
    {φ : ModalForm} (ht : φ.isPropTaut = true) : forces M w φ := by
  classical
  let ρ : ModalForm → Bool := fun ψ => decide (forces M w ψ)
  have h1 := (ModalForm.isPropTaut_iff φ).mp ht ρ
  have heq : ∀ ψ : ModalForm, ψ.evalWithAtomVal ρ = true ↔ forces M w ψ := by
    intro ψ
    induction ψ with
    | var p => simp only [ρ, forces, ModalForm.evalWithAtomVal]; exact iff_of_eq decide_eq_true_eq
    | bot => simp [forces, ModalForm.evalWithAtomVal]
    | imp α β ih₁ ih₂ =>
        simp only [ModalForm.evalWithAtomVal, forces, Bool.or_eq_true, Bool.not_eq_true']
        rw [← ih₁, ← ih₂]
        cases α.evalWithAtomVal ρ <;> cases β.evalWithAtomVal ρ <;> simp
    | and α β ih₁ ih₂ =>
        simp only [ModalForm.evalWithAtomVal, forces, Bool.and_eq_true]
        rw [ih₁, ih₂]
    | or α β ih₁ ih₂ =>
        simp only [ModalForm.evalWithAtomVal, forces, Bool.or_eq_true]
        rw [ih₁, ih₂]
    | box α => simp only [ρ, forces, ModalForm.evalWithAtomVal]; exact iff_of_eq decide_eq_true_eq
  exact (heq φ).mp h1

private theorem modalFregeSteps_sound_inv (L : ModalLogic) (M : KripkeModel)
    (hF : M.frame.Admits L) (Γ : List ModalForm) (steps : List ModalFregeStep) :
    ∀ prev : List ModalFregeNode,
      modalFregeStepsValid L Γ prev steps = true →
      (∀ i < prev.length,
        ((prev.getD i (.bot, false)).2 = true →
          ∀ w : M.frame.World, forces M w (prev.getD i (.bot, false)).1) ∧
        (∀ w : M.frame.World,
          (∀ α ∈ Γ, forces M w α) →
          forces M w (prev.getD i (.bot, false)).1)) →
      ∀ i < (modalFregeRun prev steps).length,
        (((modalFregeRun prev steps).getD i (.bot, false)).2 = true →
          ∀ w : M.frame.World, forces M w ((modalFregeRun prev steps).getD i (.bot, false)).1) ∧
        (∀ w : M.frame.World,
          (∀ α ∈ Γ, forces M w α) →
          forces M w ((modalFregeRun prev steps).getD i (.bot, false)).1) := by
  induction steps with
  | nil => intro prev _ hprev; exact hprev
  | cons s ss ih =>
      intro prev hv hprev
      rw [modalFregeStepsValid, Bool.and_eq_true] at hv
      apply ih (prev ++ [s.node prev]) hv.2
      intro k hk
      rw [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact hprev k hlt
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        cases s with
        | hyp α =>
            exact ⟨fun h => Bool.noConfusion h, fun w hw => hw α (of_decide_eq_true hv.1)⟩
        | propTaut φ =>
            have hpt : ∀ w, forces M w φ := fun w => forces_of_isPropTaut M w hv.1
            exact ⟨fun _ w => hpt w, fun w _ => hpt w⟩
        | ax a =>
            have ha := ModalAxiom.sound hv.1 M hF
            exact ⟨fun _ w => ha w, fun w _ => ha w⟩
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [ModalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
            dsimp only [ModalFregeStep.node]
            cases heq : (prev.getD u₀ (.bot, false)).1 with
            | var _ => rw [heq] at hm; cases hm
            | bot => rw [heq] at hm; cases hm
            | and _ _ => rw [heq] at hm; cases hm
            | or _ _ => rw [heq] at hm; cases hm
            | box _ => rw [heq] at hm; cases hm
            | imp α β =>
                rw [heq] at hm
                have hα_eq : (prev.getD u₁ (.bot, false)).1 = α := of_decide_eq_true hm
                have h0 := hprev u₀ hu₀
                have h1 := hprev u₁ hu₁
                refine ⟨fun hpure w => ?_, fun w hΓ => ?_⟩
                · dsimp only at hpure
                  rw [Bool.and_eq_true] at hpure
                  have h0w := h0.1 hpure.1 w
                  have h1w := h1.1 hpure.2 w
                  rw [heq] at h0w
                  rw [hα_eq] at h1w
                  exact h0w h1w
                · have h0w := h0.2 w hΓ
                  have h1w := h1.2 w hΓ
                  rw [heq] at h0w
                  rw [hα_eq] at h1w
                  exact h0w h1w
        | nec u =>
            have hs := hv.1
            simp only [ModalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            have hu_pure := hprev u hs.1
            have hall : ∀ w : M.frame.World,
                forces M w (ModalForm.box (prev.getD u (.bot, false)).1) := fun w v _ =>
              hu_pure.1 hs.2 v
            exact ⟨fun _ w => hall w, fun w _ => hall w⟩

/-- **General Kripke Soundness (`ModalFrege`):** every theorem derivable in `ModalFrege L Γ goal`
is forced at every world `w` satisfying `Γ` in every admissible general `KripkeModel`. -/
theorem modalFrege_sound {L : ModalLogic} {Γ : List ModalForm} {goal : ModalForm}
    (π : ModalFrege L Γ goal) (M : KripkeModel) (hF : M.frame.Admits L)
    (w : M.frame.World) (hΓ : ∀ α ∈ Γ, forces M w α) :
    forces M w goal := by
  have hall := modalFregeSteps_sound_inv L M hF Γ π.steps [] π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (modalFregeRun [] π.steps).length := by
    rw [modalFregeRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
  have hlast := (hall (π.steps.length - 1) hlt).2 w hΓ
  rw [π.last_form] at hlast
  exact hlast

/-- General Kripke soundness for `K-Frege` across arbitrary Kripke frames. -/
theorem kFrege_sound {Γ : List ModalForm} {goal : ModalForm} (π : KFrege Γ goal)
    (M : KripkeModel) (w : M.frame.World) (hΓ : ∀ α ∈ Γ, forces M w α) :
    forces M w goal :=
  modalFrege_sound π M trivial w hΓ

/-- General Kripke soundness for `K4-Frege` across transitive Kripke frames. -/
theorem k4Frege_sound {Γ : List ModalForm} {goal : ModalForm} (π : K4Frege Γ goal)
    (M : KripkeModel) (htr : M.frame.IsTransitive) (w : M.frame.World)
    (hΓ : ∀ α ∈ Γ, forces M w α) :
    forces M w goal :=
  modalFrege_sound π M htr w hΓ

/-- General Kripke soundness for `S4-Frege` across reflexive transitive Kripke frames. -/
theorem s4Frege_sound {Γ : List ModalForm} {goal : ModalForm} (π : S4Frege Γ goal)
    (M : KripkeModel) (href : M.frame.IsReflexive) (htr : M.frame.IsTransitive)
    (w : M.frame.World) (hΓ : ∀ α ∈ Γ, forces M w α) :
    forces M w goal :=
  modalFrege_sound π M ⟨href, htr⟩ w hΓ

/-- General Kripke soundness for `GL-Frege` across converse-well-founded transitive frames. -/
theorem glFrege_sound {Γ : List ModalForm} {goal : ModalForm} (π : GLFrege Γ goal)
    (M : KripkeModel) (hcwf : M.frame.IsConverseWF) (htr : M.frame.IsTransitive)
    (w : M.frame.World) (hΓ : ∀ α ∈ Γ, forces M w α) :
    forces M w goal :=
  modalFrege_sound π M ⟨hcwf, htr⟩ w hΓ

/-! ## Section 4: Embeddings, De Jongh–Sambin `4` Derivation, Combinators, & Classical Collapse -/

/-- Exact inclusion relation between modal logics (`K ≤ K4 ≤ GL` and `K4 ≤ S4`). -/
def ModalLogic.Leq : ModalLogic → ModalLogic → Prop
  | .K, _ => True
  | .K4, .K4 => True
  | .K4, .S4 => True
  | .K4, .GL => True
  | .S4, .S4 => True
  | .GL, .GL => True
  | _, _ => False

private theorem modalAxiom_allowed_mono {L₁ L₂ : ModalLogic} (hle : L₁.Leq L₂)
    {a : ModalAxiom} (ha : a.allowed L₁ = true) : a.allowed L₂ = true := by
  cases L₁ <;> cases L₂ <;> cases a <;> simp_all [ModalLogic.Leq, ModalAxiom.allowed]

private theorem modalFregeStepsValid_mono {L₁ L₂ : ModalLogic} (hle : L₁.Leq L₂)
    (Γ : List ModalForm) (steps : List ModalFregeStep) :
    ∀ prev : List ModalFregeNode,
      modalFregeStepsValid L₁ Γ prev steps = true →
      modalFregeStepsValid L₂ Γ prev steps = true := by
  induction steps with
  | nil => intro _ h; exact h
  | cons s ss ih =>
      intro prev hv
      rw [modalFregeStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, ih _ hv.2⟩
      cases s with
      | hyp _ => exact hv.1
      | propTaut _ => exact hv.1
      | ax a => exact modalAxiom_allowed_mono hle hv.1
      | mp _ _ => exact hv.1
      | nec _ => exact hv.1

/-- Embed a `ModalFrege L₁ Γ goal` proof into `ModalFrege L₂ Γ goal` whenever `L₁.Leq L₂`,
preserving steps, line count, and symbol size identically. -/
def modalFrege_lift {L₁ L₂ : ModalLogic} (hle : L₁.Leq L₂) {Γ : List ModalForm}
    {goal : ModalForm} (π : ModalFrege L₁ Γ goal) : ModalFrege L₂ Γ goal where
  steps := π.steps
  valid := modalFregeStepsValid_mono hle Γ π.steps [] π.valid
  nonempty := π.nonempty
  last_form := π.last_form

/-- Line count is preserved identically by `modalFrege_lift`. -/
@[simp] theorem modalFrege_lift_lines {L₁ L₂ : ModalLogic} (hle : L₁.Leq L₂)
    {Γ : List ModalForm} {goal : ModalForm} (π : ModalFrege L₁ Γ goal) :
    (modalFrege_lift hle π).lines = π.lines := rfl

/-- Embed `KFrege` into `K4Frege` preserving lines and symbol size. -/
def kFrege_to_k4Frege {Γ : List ModalForm} {goal : ModalForm} (π : KFrege Γ goal) :
    K4Frege Γ goal :=
  modalFrege_lift (L₁ := .K) (L₂ := .K4) trivial π

/-- Embed `K4Frege` into `GLFrege` preserving lines and symbol size. -/
def k4Frege_to_glFrege {Γ : List ModalForm} {goal : ModalForm} (π : K4Frege Γ goal) :
    GLFrege Γ goal :=
  modalFrege_lift (L₁ := .K4) (L₂ := .GL) trivial π

/-- Embed `KFrege` into `GLFrege` preserving lines and symbol size. -/
def kFrege_to_glFrege {Γ : List ModalForm} {goal : ModalForm} (π : KFrege Γ goal) :
    GLFrege Γ goal :=
  modalFrege_lift (L₁ := .K) (L₂ := .GL) trivial π

/-- Embed `K4Frege` into `S4Frege` preserving lines and symbol size. -/
def k4Frege_to_s4Frege {Γ : List ModalForm} {goal : ModalForm} (π : K4Frege Γ goal) :
    S4Frege Γ goal :=
  modalFrege_lift (L₁ := .K4) (L₂ := .S4) trivial π

/-- Exact line-count preservation under `kFrege_to_k4Frege`. -/
@[simp] theorem kFrege_to_k4Frege_lines {Γ : List ModalForm} {goal : ModalForm}
    (π : KFrege Γ goal) : (kFrege_to_k4Frege π).lines = π.lines := rfl

/-- Exact line-count preservation under `k4Frege_to_glFrege`. -/
@[simp] theorem k4Frege_to_glFrege_lines {Γ : List ModalForm} {goal : ModalForm}
    (π : K4Frege Γ goal) : (k4Frege_to_glFrege π).lines = π.lines := rfl

/-- Exact line-count preservation under `kFrege_to_glFrege`. -/
@[simp] theorem kFrege_to_glFrege_lines {Γ : List ModalForm} {goal : ModalForm}
    (π : KFrege Γ goal) : (kFrege_to_glFrege π).lines = π.lines := rfl

/-- Exact line-count preservation under `k4Frege_to_s4Frege`. -/
@[simp] theorem k4Frege_to_s4Frege_lines {Γ : List ModalForm} {goal : ModalForm}
    (π : K4Frege Γ goal) : (k4Frege_to_s4Frege π).lines = π.lines := rfl

/-- Check whether every axiom step in a trace uses only `{K, GL}` (excluding `4` and `T`). -/
def ModalFregeStep.isPureGL : ModalFregeStep → Bool
  | .ax (.four _) => false
  | .ax (.t _) => false
  | _ => true

/-- **Exact Classical Collapse (`dropBox_sound`):**
Erasing all `□` operators maps every `K`, `K4`, and `S4` derivation to a classically valid
entailment under every Boolean assignment `ρ`. -/
theorem dropBox_sound {L : ModalLogic} (hL : L ≠ .GL) {Γ : List ModalForm} {goal : ModalForm}
    (π : ModalFrege L Γ goal) (ρ : Nat → Bool)
    (hΓ : ∀ α ∈ Γ, α.dropBox.eval ρ = true) :
    goal.dropBox.eval ρ = true := by
  let M : FinKripkeModel :=
    { frame := { numWorlds := 1, rel := fun _ _ => true }
      val := fun _ => ρ }
  have hF : M.frame.Admits L := by
    cases L with
    | K => trivial
    | K4 => intro _ _ _ _ _; rfl
    | S4 => exact ⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩
    | GL => exact absurd rfl hL
  have heq : ∀ (ψ : ModalForm) (w : Fin 1), evalModalBool M w ψ = ψ.dropBox.eval ρ := by
    intro ψ
    induction ψ with
    | var _ => intro _; rfl
    | bot => intro _; rfl
    | imp α β ih₁ ih₂ =>
        intro w
        simp only [evalModalBool, ModalForm.dropBox, IPCForm.eval, ih₁ w, ih₂ w]
    | and α β ih₁ ih₂ =>
        intro w
        simp only [evalModalBool, ModalForm.dropBox, IPCForm.eval, ih₁ w, ih₂ w]
    | or α β ih₁ ih₂ =>
        intro w
        simp only [evalModalBool, ModalForm.dropBox, IPCForm.eval, ih₁ w, ih₂ w]
    | box α ih =>
        intro w
        have h0 : evalModalBool M w (.box α) = true ↔ α.dropBox.eval ρ = true := by
          rw [evalModalBool_box_iff]
          constructor
          · intro h; rw [← ih 0]; exact h 0 rfl
          · intro h v _; rw [ih v]; exact h
        cases h1 : evalModalBool M w (.box α) <;> cases h2 : α.dropBox.eval ρ <;>
          simp_all [ModalForm.dropBox]
  have hs := modalFrege_fin_sound π M hF 0 (fun α hα => by rw [heq α 0]; exact hΓ α hα)
  rwa [heq goal 0] at hs

/-- Contrast witness: Gödel–Löb's axiom `□(□⊥ → ⊥) → □⊥` is `1`-line provable in `GLFrege`,
yet its `dropBox` erasure `(⊥ → ⊥) → ⊥` evaluates to `false` under every Boolean valuation. -/
theorem gl_dropBox_unsound :
    let φ : ModalForm := .imp (.box (.imp (.box .bot) .bot)) (.box .bot)
    (∃ π : GLFrege [] φ, π.lines = 1) ∧
    (∀ ρ : Nat → Bool, φ.dropBox.eval ρ = false) := by
  let φ : ModalForm := .imp (.box (.imp (.box .bot) .bot)) (.box .bot)
  let π : GLFrege [] φ :=
    { steps := [.ax (.lob .bot)]
      valid := rfl
      nonempty := by simp
      last_form := rfl }
  refine ⟨⟨π, rfl⟩, fun ρ => ?_⟩
  simp [ModalForm.dropBox, IPCForm.eval]

/-- Shift step indices of a `ModalFregeStep` by `offset`. -/
def shiftModalFregeStep (offset : Nat) : ModalFregeStep → ModalFregeStep
  | .hyp α => .hyp α
  | .propTaut φ => .propTaut φ
  | .ax a => .ax a
  | .mp u₀ u₁ => .mp (u₀ + offset) (u₁ + offset)
  | .nec u => .nec (u + offset)

/-- `shiftModalFregeStep` preserves `isPureGL`. -/
theorem shiftModalFregeStep_isPureGL (offset : Nat) (s : ModalFregeStep) :
    (shiftModalFregeStep offset s).isPureGL = s.isPureGL := by
  cases s <;> rfl

/-- Trace preservation and validity invariant for `shiftModalFregeStep`. -/
theorem shiftModalFrege_inv (L : ModalLogic) (Γ : List ModalForm) (p0 : List ModalFregeNode) :
    ∀ (steps : List ModalFregeStep) (prev : List ModalFregeNode),
      modalFregeStepsValid L Γ prev steps = true →
      modalFregeStepsValid L Γ (p0 ++ prev) (steps.map (shiftModalFregeStep p0.length)) = true ∧
      modalFregeRun (p0 ++ prev) (steps.map (shiftModalFregeStep p0.length)) =
        p0 ++ modalFregeRun prev steps
  | [], _, _ => ⟨rfl, rfl⟩
  | s :: ss, prev, hv => by
      rw [modalFregeStepsValid, Bool.and_eq_true] at hv
      have hval : (shiftModalFregeStep p0.length s).isValid L Γ (p0 ++ prev) = true := by
        cases s with
        | hyp _ => exact hv.1
        | propTaut _ => exact hv.1
        | ax _ => exact hv.1
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [ModalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [shiftModalFregeStep, ModalFregeStep.isValid]
            simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have h0 : (p0 ++ prev).getD (u₀ + p0.length) (.bot, false) =
                prev.getD u₀ (.bot, false) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₀ + p0.length)]
            have h1 : (p0 ++ prev).getD (u₁ + p0.length) (.bot, false) =
                prev.getD u₁ (.bot, false) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₁ + p0.length)]
            rw [h0, h1]; exact hs.2
        | nec u =>
            have hs := hv.1
            simp only [ModalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [shiftModalFregeStep, ModalFregeStep.isValid]
            simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq]
            have h0 : (p0 ++ prev).getD (u + p0.length) (.bot, false) =
                prev.getD u (.bot, false) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u + p0.length)]
            rw [h0]; exact ⟨by omega, hs.2⟩
      have hnode : (shiftModalFregeStep p0.length s).node (p0 ++ prev) = s.node prev := by
        cases s with
        | hyp _ => rfl
        | propTaut _ => rfl
        | ax _ => rfl
        | mp u₀ u₁ =>
            have h0 : (p0 ++ prev).getD (u₀ + p0.length) (.bot, false) =
                prev.getD u₀ (.bot, false) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₀ + p0.length)]
            have h1 : (p0 ++ prev).getD (u₁ + p0.length) (.bot, false) =
                prev.getD u₁ (.bot, false) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u₁ + p0.length)]
            dsimp only [shiftModalFregeStep, ModalFregeStep.node]
            rw [h0, h1]
        | nec u =>
            have h0 : (p0 ++ prev).getD (u + p0.length) (.bot, false) =
                prev.getD u (.bot, false) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : p0.length ≤ u + p0.length)]
            dsimp only [shiftModalFregeStep, ModalFregeStep.node]
            rw [h0]
      have ih := shiftModalFrege_inv L Γ p0 ss (prev ++ [s.node prev]) hv.2
      have ih1 : modalFregeStepsValid L Γ ((p0 ++ prev) ++ [(shiftModalFregeStep p0.length s).node (p0 ++ prev)])
          (ss.map (shiftModalFregeStep p0.length)) = true := by
        rw [List.append_assoc, hnode]; exact ih.1
      have ih2 : modalFregeRun ((p0 ++ prev) ++ [(shiftModalFregeStep p0.length s).node (p0 ++ prev)])
          (ss.map (shiftModalFregeStep p0.length)) =
          p0 ++ modalFregeRun (prev ++ [s.node prev]) ss := by
        rw [List.append_assoc, hnode]; exact ih.2
      rw [List.map_cons, modalFregeStepsValid, hval, Bool.true_and, modalFregeRun]
      exact ⟨ih1, ih2⟩

/-- One-line classical propositional tautology combinator in `ModalFrege`. -/
def mfPropTaut (L : ModalLogic) (Γ : List ModalForm) {φ : ModalForm}
    (ht : φ.isPropTaut = true) : ModalFrege L Γ φ where
  steps := [.propTaut φ]
  valid := by simp [modalFregeStepsValid, ModalFregeStep.isValid, ht]
  nonempty := by intro h; cases h
  last_form := rfl

/-- Exact line count of `mfPropTaut`. -/
@[simp] theorem mfPropTaut_lines (L : ModalLogic) (Γ : List ModalForm) {φ : ModalForm}
    (ht : φ.isPropTaut = true) : (mfPropTaut L Γ ht).lines = 1 := rfl

/-- One-line modal axiom combinator in `ModalFrege`. -/
def mfAx (L : ModalLogic) (Γ : List ModalForm) (a : ModalAxiom)
    (ha : a.allowed L = true) : ModalFrege L Γ a.formula where
  steps := [.ax a]
  valid := by simp [modalFregeStepsValid, ModalFregeStep.isValid, ha]
  nonempty := by intro h; cases h
  last_form := rfl

/-- Exact line count of `mfAx`. -/
@[simp] theorem mfAx_lines (L : ModalLogic) (Γ : List ModalForm) (a : ModalAxiom)
    (ha : a.allowed L = true) : (mfAx L Γ a ha).lines = 1 := rfl

/-- One-line hypothesis combinator in `ModalFrege`. -/
def mfHyp {L : ModalLogic} {Γ : List ModalForm} {α : ModalForm} (h : α ∈ Γ) :
    ModalFrege L Γ α where
  steps := [.hyp α]
  valid := by simp [modalFregeStepsValid, ModalFregeStep.isValid, h]
  nonempty := by intro h'; cases h'
  last_form := rfl

/-- Modus ponens combinator in `ModalFrege`. -/
def mfMP {L : ModalLogic} {Γ : List ModalForm} {α β : ModalForm}
    (p1 : ModalFrege L Γ (.imp α β)) (p2 : ModalFrege L Γ α) : ModalFrege L Γ β :=
  let n₁ := p1.steps.length
  let n₂ := p2.steps.length
  let shifted := p2.steps.map (shiftModalFregeStep n₁)
  let tail : ModalFregeStep := .mp (n₁ - 1) (n₁ + n₂ - 1)
  have hpos1 : 0 < n₁ := List.length_pos_of_ne_nil p1.nonempty
  have hpos2 : 0 < n₂ := List.length_pos_of_ne_nil p2.nonempty
  have hrun1_len : (modalFregeRun [] p1.steps).length = n₁ := by
    rw [modalFregeRun_length, List.length_nil, Nat.zero_add]
  have hsh := shiftModalFrege_inv L Γ (modalFregeRun [] p1.steps) p2.steps [] p2.valid
  have hrun12 : modalFregeRun [] (p1.steps ++ shifted) =
      modalFregeRun [] p1.steps ++ modalFregeRun [] p2.steps := by
    rw [modalFregeRun_append]
    simpa [shifted, hrun1_len] using hsh.2
  have hrun12_len : (modalFregeRun [] (p1.steps ++ shifted)).length = n₁ + n₂ := by
    rw [hrun12, List.length_append, hrun1_len, modalFregeRun_length, List.length_nil, Nat.zero_add]
  have hf1 : ((modalFregeRun [] (p1.steps ++ shifted)).getD (n₁ - 1) (.bot, false)).1 =
      .imp α β := by
    rw [hrun12, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hrun1_len]; omega), ← List.getD_eq_getElem?_getD]
    exact p1.last_form
  have hf2 : ((modalFregeRun [] (p1.steps ++ shifted)).getD (n₁ + n₂ - 1) (.bot, false)).1 = α := by
    have hrun2_len : (modalFregeRun [] p2.steps).length = n₂ := by
      rw [modalFregeRun_length, List.length_nil, Nat.zero_add]
    rw [hrun12, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hrun1_len]; omega),
      hrun1_len, show n₁ + n₂ - 1 - n₁ = n₂ - 1 from by omega, ← List.getD_eq_getElem?_getD]
    exact p2.last_form
  { steps := p1.steps ++ shifted ++ [tail]
    valid := by
      rw [modalFregeStepsValid_append, modalFregeStepsValid_append, p1.valid, Bool.true_and]
      have hv2 : modalFregeStepsValid L Γ (modalFregeRun [] p1.steps) shifted = true := by
        simpa [shifted, hrun1_len] using hsh.1
      rw [hv2, Bool.true_and]
      simp only [modalFregeStepsValid, Bool.and_true, ModalFregeStep.isValid, tail,
        hrun12_len, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      cases heq : ((modalFregeRun [] (p1.steps ++ shifted)).getD (n₁ - 1) (.bot, false)) with
      | mk fst snd =>
          rw [heq] at hf1
          dsimp only at hf1
          subst hf1
          exact decide_eq_true hf2
    nonempty := by intro h; simp at h
    last_form := by
      have hlen : (p1.steps ++ shifted ++ [tail]).length = n₁ + n₂ + 1 := by
        simp only [List.length_append, List.length_singleton, List.length_map, shifted, n₁, n₂]
      rw [hlen, Nat.add_sub_cancel, modalFregeRun_append, modalFregeRun, modalFregeRun,
        List.getD_eq_getElem?_getD, ← hrun12_len, List.getElem?_concat_length,
        Option.getD_some]
      dsimp only [tail, ModalFregeStep.node]
      cases heq : ((modalFregeRun [] (p1.steps ++ shifted)).getD (n₁ - 1) (.bot, false)) with
      | mk fst snd =>
          rw [heq] at hf1
          dsimp only at hf1
          subst hf1
          rfl }

/-- Exact line-count law for `mfMP`. -/
@[simp] theorem mfMP_lines {L : ModalLogic} {Γ : List ModalForm} {α β : ModalForm}
    (p1 : ModalFrege L Γ (.imp α β)) (p2 : ModalFrege L Γ α) :
    (mfMP p1 p2).lines = p1.lines + p2.lines + 1 := by
  simp [mfMP, ModalFrege.lines, Nat.add_assoc]

/-- Necessitation combinator on empty-context derivations `ModalFrege L [] α`. -/
def mfNec {L : ModalLogic} {α : ModalForm} (p : ModalFrege L [] α) :
    ModalFrege L [] (.box α) :=
  let n := p.steps.length
  let tail : ModalFregeStep := .nec (n - 1)
  have hpos : 0 < n := List.length_pos_of_ne_nil p.nonempty
  have hrun_len : (modalFregeRun [] p.steps).length = n := by
    rw [modalFregeRun_length, List.length_nil, Nat.zero_add]
  have hpure : ((modalFregeRun [] p.steps).getD (n - 1) (.bot, false)).2 = true := by
    have hlt : n - 1 < (modalFregeRun [] p.steps).length := by rw [hrun_len]; omega
    have hmem : (modalFregeRun [] p.steps).getD (n - 1) (.bot, false) ∈ modalFregeRun [] p.steps := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    exact modalFregeRun_emptyCtx_pure p.steps [] p.valid (fun _ h => by cases h) _ hmem
  { steps := p.steps ++ [tail]
    valid := by
      rw [modalFregeStepsValid_append, p.valid, Bool.true_and]
      simp only [modalFregeStepsValid, Bool.and_true, ModalFregeStep.isValid, tail,
        hrun_len, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hpure⟩
    nonempty := by intro h; simp at h
    last_form := by
      have hlen : (p.steps ++ [tail]).length = n + 1 := by simp [n]
      rw [hlen, Nat.add_sub_cancel, modalFregeRun_append, modalFregeRun, modalFregeRun,
        List.getD_eq_getElem?_getD, ← hrun_len, List.getElem?_concat_length, Option.getD_some]
      dsimp only [tail, ModalFregeStep.node]
      rw [p.last_form] }

/-- Exact line-count law for `mfNec`. -/
@[simp] theorem mfNec_lines {L : ModalLogic} {α : ModalForm} (p : ModalFrege L [] α) :
    (mfNec p).lines = p.lines + 1 := by
  simp [mfNec, ModalFrege.lines]

/-- Weakening context `Γ ⊆ Γ'` in `ModalFrege`, preserving steps and line count. -/
def ModalFrege.weaken {L : ModalLogic} {Γ Γ' : List ModalForm} (hsub : ∀ α ∈ Γ, α ∈ Γ')
    {goal : ModalForm} (π : ModalFrege L Γ goal) : ModalFrege L Γ' goal where
  steps := π.steps
  valid := by
    have hinv : ∀ ss prev, modalFregeStepsValid L Γ prev ss = true →
        modalFregeStepsValid L Γ' prev ss = true := by
      intro ss
      induction ss with
      | nil => intro _ h; exact h
      | cons s ss ih =>
          intro prev hv
          rw [modalFregeStepsValid, Bool.and_eq_true] at hv ⊢
          refine ⟨?_, ih _ hv.2⟩
          cases s with
          | hyp α => exact decide_eq_true (hsub α (of_decide_eq_true hv.1))
          | propTaut _ => exact hv.1
          | ax _ => exact hv.1
          | mp _ _ => exact hv.1
          | nec _ => exact hv.1
    exact hinv π.steps [] π.valid
  nonempty := π.nonempty
  last_form := π.last_form

/-- Weakening leaves line count unchanged. -/
@[simp] theorem ModalFrege.lines_weaken {L : ModalLogic} {Γ Γ' : List ModalForm}
    (hsub : ∀ α ∈ Γ, α ∈ Γ') {goal : ModalForm} (π : ModalFrege L Γ goal) :
    (π.weaken hsub).lines = π.lines := rfl

private theorem mfMP_pureGL {L : ModalLogic} {Γ : List ModalForm} {α β : ModalForm}
    {p1 : ModalFrege L Γ (.imp α β)} {p2 : ModalFrege L Γ α}
    (h1 : ∀ s ∈ p1.steps, s.isPureGL = true)
    (h2 : ∀ s ∈ p2.steps, s.isPureGL = true) :
    ∀ s ∈ (mfMP p1 p2).steps, s.isPureGL = true := by
  intro s hs
  dsimp only [mfMP] at hs
  rcases List.mem_append.mp hs with h12 | htail
  · rcases List.mem_append.mp h12 with hs1 | hs2
    · exact h1 s hs1
    · rw [List.mem_map] at hs2
      obtain ⟨s', hs', rfl⟩ := hs2
      rw [shiftModalFregeStep_isPureGL]
      exact h2 s' hs'
  · obtain rfl := List.mem_singleton.mp htail
    rfl

private theorem mfNec_pureGL {L : ModalLogic} {α : ModalForm} {p : ModalFrege L [] α}
    (hp : ∀ s ∈ p.steps, s.isPureGL = true) :
    ∀ s ∈ (mfNec p).steps, s.isPureGL = true := by
  intro s hs
  dsimp only [mfNec] at hs
  rcases List.mem_append.mp hs with h1 | htail
  · exact hp s h1
  · obtain rfl := List.mem_singleton.mp htail
    rfl

/-- **De Jongh–Sambin Theorem (`K + GL ⊢ □φ → □□φ`):**
Axiom `4` (`□φ → □□φ`) is derivable in `18` lines using ONLY `propTaut`, `mp`, `nec`,
distribution `K`, and Löb's axiom `GL` (without invoking `.ax (.four _)`). -/
def glPure_derives_four (φ : ModalForm) :
    { π : GLFrege [] (.imp (.box φ) (.box (.box φ))) //
      π.lines = 18 ∧ ∀ s ∈ π.steps, s.isPureGL = true } :=
  let ψ : ModalForm := .and φ (.box φ)
  let t1 : ModalForm := .imp ψ φ
  let t4 : ModalForm := .imp (.box ψ) (.box φ)
  let t5 : ModalForm := .imp t4 (.imp φ (.imp (.box ψ) ψ))
  let t6 : ModalForm := .imp φ (.imp (.box ψ) ψ)
  let t9 : ModalForm := .imp (.box φ) (.box (.imp (.box ψ) ψ))
  let axGL : ModalAxiom := .lob ψ
  let t11 : ModalForm := .imp ψ (.box φ)
  let t14 : ModalForm := .imp (.box ψ) (.box (.box φ))
  let t15 : ModalForm := .imp t9 (.imp axGL.formula (.imp t14 (.imp (.box φ) (.box (.box φ)))))
  have ht1 : t1.isPropTaut = true := by
    rw [ModalForm.isPropTaut_iff]
    intro ρ
    dsimp only [t1, ψ, ModalForm.evalWithAtomVal]
    cases φ.evalWithAtomVal ρ <;> cases ρ (.box φ) <;> rfl
  have ht5 : t5.isPropTaut = true := by
    rw [ModalForm.isPropTaut_iff]
    intro ρ
    dsimp only [t5, t4, ψ, ModalForm.evalWithAtomVal]
    cases ρ (.box ψ) <;> cases ρ (.box φ) <;> cases φ.evalWithAtomVal ρ <;> rfl
  have ht11 : t11.isPropTaut = true := by
    rw [ModalForm.isPropTaut_iff]
    intro ρ
    dsimp only [t11, ψ, ModalForm.evalWithAtomVal]
    cases φ.evalWithAtomVal ρ <;> cases ρ (.box φ) <;> rfl
  have ht15 : t15.isPropTaut = true := by
    rw [ModalForm.isPropTaut_iff]
    intro ρ
    simp only [t15, t9, t14, axGL, ModalAxiom.formula, ModalForm.evalWithAtomVal,
      Bool.or_eq_true, Bool.not_eq_true']
    cases ρ (.box φ) <;> cases ρ (.box (.imp (.box ψ) ψ)) <;>
      cases ρ (.box ψ) <;> cases ρ (.box (.box φ)) <;> simp
  let d1 : GLFrege [] t1 := mfPropTaut .GL [] ht1
  let d2 : GLFrege [] (.box t1) := mfNec d1
  let d3 : GLFrege [] (.imp (.box t1) t4) := mfAx .GL [] (.k ψ φ) rfl
  let d4 : GLFrege [] t4 := mfMP d3 d2
  let d5 : GLFrege [] t5 := mfPropTaut .GL [] ht5
  let d6 : GLFrege [] t6 := mfMP d5 d4
  let d7 : GLFrege [] (.box t6) := mfNec d6
  let d8 : GLFrege [] (.imp (.box t6) t9) := mfAx .GL [] (.k φ (.imp (.box ψ) ψ)) rfl
  let d9 : GLFrege [] t9 := mfMP d8 d7
  let d10 : GLFrege [] axGL.formula := mfAx .GL [] axGL rfl
  let d11 : GLFrege [] t11 := mfPropTaut .GL [] ht11
  let d12 : GLFrege [] (.box t11) := mfNec d11
  let d13 : GLFrege [] (.imp (.box t11) t14) := mfAx .GL [] (.k ψ (.box φ)) rfl
  let d14 : GLFrege [] t14 := mfMP d13 d12
  let d15 : GLFrege [] t15 := mfPropTaut .GL [] ht15
  let d16 : GLFrege [] (.imp axGL.formula (.imp t14 (.imp (.box φ) (.box (.box φ))))) := mfMP d15 d9
  let d17 : GLFrege [] (.imp t14 (.imp (.box φ) (.box (.box φ)))) := mfMP d16 d10
  let d18 : GLFrege [] (.imp (.box φ) (.box (.box φ))) := mfMP d17 d14
  have h1 : ∀ s ∈ d1.steps, s.isPureGL = true := by intro s hs; cases List.mem_singleton.mp hs; rfl
  have h2 : ∀ s ∈ d2.steps, s.isPureGL = true := mfNec_pureGL h1
  have h3 : ∀ s ∈ d3.steps, s.isPureGL = true := by intro s hs; cases List.mem_singleton.mp hs; rfl
  have h4 : ∀ s ∈ d4.steps, s.isPureGL = true := mfMP_pureGL h3 h2
  have h5 : ∀ s ∈ d5.steps, s.isPureGL = true := by intro s hs; cases List.mem_singleton.mp hs; rfl
  have h6 : ∀ s ∈ d6.steps, s.isPureGL = true := mfMP_pureGL h5 h4
  have h7 : ∀ s ∈ d7.steps, s.isPureGL = true := mfNec_pureGL h6
  have h8 : ∀ s ∈ d8.steps, s.isPureGL = true := by intro s hs; cases List.mem_singleton.mp hs; rfl
  have h9 : ∀ s ∈ d9.steps, s.isPureGL = true := mfMP_pureGL h8 h7
  have h10 : ∀ s ∈ d10.steps, s.isPureGL = true := by intro s hs; cases List.mem_singleton.mp hs; rfl
  have h11 : ∀ s ∈ d11.steps, s.isPureGL = true := by intro s hs; cases List.mem_singleton.mp hs; rfl
  have h12 : ∀ s ∈ d12.steps, s.isPureGL = true := mfNec_pureGL h11
  have h13 : ∀ s ∈ d13.steps, s.isPureGL = true := by intro s hs; cases List.mem_singleton.mp hs; rfl
  have h14 : ∀ s ∈ d14.steps, s.isPureGL = true := mfMP_pureGL h13 h12
  have h15 : ∀ s ∈ d15.steps, s.isPureGL = true := by intro s hs; cases List.mem_singleton.mp hs; rfl
  have h16 : ∀ s ∈ d16.steps, s.isPureGL = true := mfMP_pureGL h15 h9
  have h17 : ∀ s ∈ d17.steps, s.isPureGL = true := mfMP_pureGL h16 h10
  have h18 : ∀ s ∈ d18.steps, s.isPureGL = true := mfMP_pureGL h17 h14
  ⟨d18, by
      simp only [ModalFrege.lines, mfMP, mfNec, mfPropTaut, mfAx,
        List.length_append, List.length_map, List.length_singleton,
        d18, d17, d16, d15, d14, d13, d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1],
   h18⟩

end PNP.Modal
