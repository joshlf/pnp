/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussFregePHPPolyProof
import PNP.ExtendedAndSubstitutionFregeCore

/-!
# Monotone Sequent Calculus (`MLK`), Classical `LK`, and Monotone Extended Frege (`MEF`)

This module defines the propositional formulas and DAG sequent calculi needed for the
Atserias–Galesi–Pudlák (*J. Comput. System Sci.* 65(4):626–638, 2002,
`doi:10.1016/S0022-0000(02)00020-X`; preliminary *CCC 2001* / *ECCC* TR00-087) monotone
simulations of classical Frege and Extended Frege proofs. All definitions and theorems are
constructive and `Classical.choice`-free (`[propext, Quot.sound]`).

## Main Components

1. **Monotone vs. Classical Propositional Formulas (`MonoForm`, `ClassicalForm`):**
   - `MonoForm` has strictly monotone constructors (`var`, `bot`, `top`, `and`, `or`) with no
     negation or implication symbols anywhere in the AST, computable `eval`, `size`, `depth`,
     `maxVarSucc`, monotonicity (`MonoForm.eval_mono`), and faithful embedding
     `MonoForm.toClassical : MonoForm → ClassicalForm`.
   - `ClassicalForm` adds `neg`, with negation normal form `toNNF` (preserving semantics and
     at most doubling formula size) and `MonoForm.toClassical_toNNF` showing `toNNF` is the
     identity on monotone formulas.

2. **Classical Sequent Calculus (`LKProof`) & Monotone Sequent Calculus (`MLKProof`):**
   - `LKProof` is a DAG-structured Gentzen sequent calculus over `ClassicalForm` sequents
     `Γ ⊢ Δ` with rules `ax`, `botL`, `topR`, `struct` (simultaneous weakening, contraction,
     and exchange), `andL1`/`andL2`/`andR`, `orL`/`orR1`/`orR2`, `negL`/`negR`, and `cut`,
     tracking both `lineCount` and `symbolSize`.
   - `MLKProof` restricts sequents strictly to `MonoForm` with ONLY `ax`, `botL`, `topR`,
     `struct`, `andL1`/`andL2`/`andR`, `orL`/`orR1`/`orR2`, and monotone `cut` (zero negation
     rules).
   - Both systems ship with incremental validated builders (`LKBuilder`, `MLKBuilder`) and
     choice-free soundness (`lk_sound`, `mlk_sound`).

3. **Monotone Extended Frege (`MEFProof`) & Classical Extended Sequent Calculus (`EFSeqProof`):**
   - `MEFProof` extends `MLKProof` with acyclic monotone extension definitions
     `e_{base+j} ↔ A_j ∧ B_j` or `e_{base+j} ↔ A_j ∨ B_j` (plus constant/variable aliases)
     represented as pairs of defining sequents (`e ⊢ D` and `D ⊢ e`) over fresh variables
     `≥ base`, requiring the conclusion sequent to use only base variables `< base`.
   - `EFSeqProof` is the classical counterpart allowing arbitrary acyclic extension definitions
     `e_{base+j} ↔ D_j` over `ClassicalForm`.
   - Proves choice-free soundness (`mef_sound`, `efSeq_sound`) and exact embeddings
     `mlk_embeds_in_lk`, `mlk_embeds_in_mef`, `mef_embeds_in_efSeq`, and
     `efSeq_embeds_in_pef` (translating into `ExtendedAndSubstitutionFrege.PEFDeriv`).

4. **Bridge from Buss's `PK` Sequent Calculus (`BussFregePHP.FregeDerivation`):**
   - Translates XOR-free `AC02Formula n` formulas and `BussFregePHP.FregeDerivation` steps
     (from `PNP.BussFregePHPCountingCore`) into `LKProof` derivations (`pkFrege_to_lk`),
     preserving line and symbol complexity polynomially, and expresses `phpCNF n` as a
     purely monotone sequent `phpMonotoneSequent n` (`php_frege_to_lk_monotone`).
-/

namespace PNP.MonotoneSequentMLK

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
open PNP.ExtendedAndSubstitutionFrege

/-! ## Section 1: Monotone and Classical Propositional Formulas -/

/-- Strictly monotone propositional formulas over `Nat` variables: contains only variables,
`⊥`, `⊤`, binary conjunction, and binary disjunction (zero negation or implication connectives). -/
inductive MonoForm where
  | var (v : Nat)
  | bot
  | top
  | and (φ ψ : MonoForm)
  | or (φ ψ : MonoForm)
  deriving DecidableEq, Repr, Inhabited

/-- Classical propositional formulas over `Nat` variables: variables, `⊥`, `⊤`, negation `¬`,
binary conjunction `∧`, and binary disjunction `∨`. -/
inductive ClassicalForm where
  | var (v : Nat)
  | bot
  | top
  | neg (φ : ClassicalForm)
  | and (φ ψ : ClassicalForm)
  | or (φ ψ : ClassicalForm)
  deriving DecidableEq, Repr, Inhabited

namespace MonoForm

/-- Boolean evaluation of a `MonoForm` under assignment `α : Nat → Bool`. -/
def eval (α : Nat → Bool) : MonoForm → Bool
  | .var v => α v
  | .bot => false
  | .top => true
  | .and φ ψ => φ.eval α && ψ.eval α
  | .or φ ψ => φ.eval α || ψ.eval α

/-- Syntactic AST size of a `MonoForm` (every node counts `1`). -/
def size : MonoForm → Nat
  | .var _ => 1
  | .bot => 1
  | .top => 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1

/-- Every `MonoForm` has positive size (`1 ≤ φ.size`). -/
theorem size_pos : ∀ φ : MonoForm, 1 ≤ φ.size
  | .var _ | .bot | .top => Nat.le_refl 1
  | .and _ _ | .or _ _ => by dsimp only [size]; omega

/-- Syntactic depth of a `MonoForm`. -/
def depth : MonoForm → Nat
  | .var _ | .bot | .top => 0
  | .and φ ψ | .or φ ψ => max φ.depth ψ.depth + 1

/-- Strict upper bound on variable indices occurring in a `MonoForm` (`0` if closed). -/
def maxVarSucc : MonoForm → Nat
  | .var v => v + 1
  | .bot | .top => 0
  | .and φ ψ | .or φ ψ => max φ.maxVarSucc ψ.maxVarSucc

/-- Simultaneous variable substitution on `MonoForm`. -/
def subst (σ : Nat → MonoForm) : MonoForm → MonoForm
  | .var v => σ v
  | .bot => .bot
  | .top => .top
  | .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | .or φ ψ => .or (φ.subst σ) (ψ.subst σ)

/-- Semantic monotonicity of `MonoForm`: increasing the truth assignment pointwise can only
increase the evaluated truth value. -/
theorem eval_mono {α β : Nat → Bool} (h : ∀ v, α v = true → β v = true) :
    ∀ φ : MonoForm, φ.eval α = true → φ.eval β = true
  | .var v, hv => h v hv
  | .bot, hv => by cases hv
  | .top, _ => rfl
  | .and φ ψ, hv => by
      simp only [eval, Bool.and_eq_true] at hv ⊢
      exact ⟨eval_mono h φ hv.1, eval_mono h ψ hv.2⟩
  | .or φ ψ, hv => by
      simp only [eval, Bool.or_eq_true] at hv ⊢
      exact hv.elim (fun h1 => Or.inl (eval_mono h φ h1)) (fun h2 => Or.inr (eval_mono h ψ h2))

/-- Evaluation depends only on variables strictly below `φ.maxVarSucc`. -/
theorem eval_congr_lt {α β : Nat → Bool} :
    ∀ φ : MonoForm, (∀ v < φ.maxVarSucc, α v = β v) → φ.eval α = φ.eval β
  | .var v, h => h v (Nat.lt_succ_self v)
  | .bot, _ => rfl
  | .top, _ => rfl
  | .and φ ψ, h => by
      simp only [eval]
      rw [eval_congr_lt φ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))),
          eval_congr_lt ψ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))]
  | .or φ ψ, h => by
      simp only [eval]
      rw [eval_congr_lt φ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))),
          eval_congr_lt ψ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))]

/-- Semantic substitution lemma for `MonoForm`. -/
theorem eval_subst (σ : Nat → MonoForm) (α : Nat → Bool) :
    ∀ φ : MonoForm, (φ.subst σ).eval α = φ.eval (fun v => (σ v).eval α)
  | .var _ => rfl
  | .bot => rfl
  | .top => rfl
  | .and φ ψ => by simp only [subst, eval, eval_subst σ α φ, eval_subst σ α ψ]
  | .or φ ψ => by simp only [subst, eval, eval_subst σ α φ, eval_subst σ α ψ]

/-- Faithful embedding of a `MonoForm` into `ClassicalForm`. -/
def toClassical : MonoForm → ClassicalForm
  | .var v => .var v
  | .bot => .bot
  | .top => .top
  | .and φ ψ => .and φ.toClassical ψ.toClassical
  | .or φ ψ => .or φ.toClassical ψ.toClassical

/-- Faithful embedding of a `MonoForm` into `ExtendedAndSubstitutionFrege.PForm`. -/
def toPForm : MonoForm → PForm
  | .var v => .var v
  | .bot => .bot
  | .top => PForm.top
  | .and φ ψ => PForm.and φ.toPForm ψ.toPForm
  | .or φ ψ => PForm.or φ.toPForm ψ.toPForm

/-- `toClassical` is injective. -/
theorem toClassical_injective : ∀ {φ ψ : MonoForm}, φ.toClassical = ψ.toClassical → φ = ψ
  | .var _, .var _, h => by simp only [toClassical, ClassicalForm.var.injEq] at h; rw [h]
  | .bot, .bot, _ => rfl
  | .top, .top, _ => rfl
  | .and _ _, .and _ _, h => by
      simp only [toClassical, ClassicalForm.and.injEq] at h
      rw [toClassical_injective h.1, toClassical_injective h.2]
  | .or _ _, .or _ _, h => by
      simp only [toClassical, ClassicalForm.or.injEq] at h
      rw [toClassical_injective h.1, toClassical_injective h.2]

/-- Total symbol size of a list of `MonoForm`s. -/
def listSize : List MonoForm → Nat
  | [] => 0
  | φ :: fs => φ.size + listSize fs

/-- `listSize` over list append is additive. -/
@[simp] theorem listSize_append (xs ys : List MonoForm) :
    listSize (xs ++ ys) = listSize xs + listSize ys := by
  induction xs with
  | nil => simp [listSize]
  | cons x xs ih => simp [listSize, ih, Nat.add_assoc]

/-- Maximum `maxVarSucc` over a list of `MonoForm`s. -/
def listMaxVarSucc : List MonoForm → Nat
  | [] => 0
  | φ :: fs => max φ.maxVarSucc (listMaxVarSucc fs)

/-- Every member of `fs` has `maxVarSucc ≤ listMaxVarSucc fs`. -/
theorem maxVarSucc_le_listMaxVarSucc {φ : MonoForm} {fs : List MonoForm} (h : φ ∈ fs) :
    φ.maxVarSucc ≤ listMaxVarSucc fs := by
  induction fs with
  | nil => cases h
  | cons f fs ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

/-- Fold a list of monotone formulas into a left-associated disjunction (`⊥` on empty list). -/
def bigOr : List MonoForm → MonoForm
  | [] => .bot
  | [φ] => φ
  | φ :: rest => .or φ (bigOr rest)

/-- Fold a list of monotone formulas into a right-associated conjunction (`⊤` on empty list). -/
def bigAnd : List MonoForm → MonoForm
  | [] => .top
  | [φ] => φ
  | φ :: rest => .and φ (bigAnd rest)

/-- Evaluation of `bigOr fs` equals `fs.any (eval α)`. -/
theorem eval_bigOr (α : Nat → Bool) : ∀ fs : List MonoForm, (bigOr fs).eval α = fs.any (eval α)
  | [] => rfl
  | [φ] => by simp [bigOr, List.any]
  | φ :: ψ :: rest => by
      simp only [bigOr, eval, List.any_cons]
      rw [eval_bigOr α (ψ :: rest), List.any_cons]

/-- Evaluation of `bigAnd fs` equals `fs.all (eval α)`. -/
theorem eval_bigAnd (α : Nat → Bool) : ∀ fs : List MonoForm, (bigAnd fs).eval α = fs.all (eval α)
  | [] => rfl
  | [φ] => by simp [bigAnd, List.all]
  | φ :: ψ :: rest => by
      simp only [bigAnd, eval, List.all_cons]
      rw [eval_bigAnd α (ψ :: rest), List.all_cons]

/-- Size bound for `bigOr fs`: at most `listSize fs + fs.length + 1`. -/
theorem size_bigOr_le : ∀ fs : List MonoForm, (bigOr fs).size ≤ listSize fs + fs.length + 1
  | [] => by simp [bigOr, size, listSize]
  | [φ] => by simp [bigOr, listSize]; omega
  | φ :: ψ :: rest => by
      have ih := size_bigOr_le (ψ :: rest)
      simp only [bigOr, size, listSize, List.length_cons] at ih ⊢
      omega

/-- Size bound for `bigAnd fs`: at most `listSize fs + fs.length + 1`. -/
theorem size_bigAnd_le : ∀ fs : List MonoForm, (bigAnd fs).size ≤ listSize fs + fs.length + 1
  | [] => by simp [bigAnd, size, listSize]
  | [φ] => by simp [bigAnd, listSize]; omega
  | φ :: ψ :: rest => by
      have ih := size_bigAnd_le (ψ :: rest)
      simp only [bigAnd, size, listSize, List.length_cons] at ih ⊢
      omega

/-- `maxVarSucc` of `bigOr fs` is bounded by `listMaxVarSucc fs`. -/
theorem maxVarSucc_bigOr_le : ∀ fs : List MonoForm, (bigOr fs).maxVarSucc ≤ listMaxVarSucc fs
  | [] => Nat.le_refl 0
  | [φ] => Nat.le_max_left _ _
  | φ :: ψ :: rest => by
      have ih := maxVarSucc_bigOr_le (ψ :: rest)
      simp only [bigOr, maxVarSucc, listMaxVarSucc] at ih ⊢
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩

/-- `maxVarSucc` of `bigAnd fs` is bounded by `listMaxVarSucc fs`. -/
theorem maxVarSucc_bigAnd_le : ∀ fs : List MonoForm, (bigAnd fs).maxVarSucc ≤ listMaxVarSucc fs
  | [] => Nat.le_refl 0
  | [φ] => Nat.le_max_left _ _
  | φ :: ψ :: rest => by
      have ih := maxVarSucc_bigAnd_le (ψ :: rest)
      simp only [bigAnd, maxVarSucc, listMaxVarSucc] at ih ⊢
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩

end MonoForm

namespace ClassicalForm

/-- Boolean evaluation of a `ClassicalForm` under assignment `α : Nat → Bool`. -/
def eval (α : Nat → Bool) : ClassicalForm → Bool
  | .var v => α v
  | .bot => false
  | .top => true
  | .neg φ => !(φ.eval α)
  | .and φ ψ => φ.eval α && ψ.eval α
  | .or φ ψ => φ.eval α || ψ.eval α

/-- Syntactic AST size of a `ClassicalForm`. -/
def size : ClassicalForm → Nat
  | .var _ | .bot | .top => 1
  | .neg φ => φ.size + 1
  | .and φ ψ | .or φ ψ => φ.size + ψ.size + 1

/-- Every `ClassicalForm` has positive size (`1 ≤ φ.size`). -/
theorem size_pos : ∀ φ : ClassicalForm, 1 ≤ φ.size
  | .var _ | .bot | .top => Nat.le_refl 1
  | .neg _ | .and _ _ | .or _ _ => by dsimp only [size]; omega

/-- Strict upper bound on variable indices occurring in a `ClassicalForm`. -/
def maxVarSucc : ClassicalForm → Nat
  | .var v => v + 1
  | .bot | .top => 0
  | .neg φ => φ.maxVarSucc
  | .and φ ψ | .or φ ψ => max φ.maxVarSucc ψ.maxVarSucc

/-- Evaluation depends only on variables strictly below `φ.maxVarSucc`. -/
theorem eval_congr_lt {α β : Nat → Bool} :
    ∀ φ : ClassicalForm, (∀ v < φ.maxVarSucc, α v = β v) → φ.eval α = φ.eval β
  | .var v, h => h v (Nat.lt_succ_self v)
  | .bot, _ => rfl
  | .top, _ => rfl
  | .neg φ, h => by simp only [eval, eval_congr_lt φ h]
  | .and φ ψ, h => by
      simp only [eval]
      rw [eval_congr_lt φ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))),
          eval_congr_lt ψ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))]
  | .or φ ψ, h => by
      simp only [eval]
      rw [eval_congr_lt φ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))),
          eval_congr_lt ψ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))]

/-- Embedding `MonoForm.toClassical` preserves evaluation identically. -/
@[simp] theorem eval_toClassical (α : Nat → Bool) :
    ∀ φ : MonoForm, φ.toClassical.eval α = φ.eval α
  | .var _ | .bot | .top => rfl
  | .and φ ψ => by simp only [MonoForm.toClassical, eval, MonoForm.eval, eval_toClassical α φ, eval_toClassical α ψ]
  | .or φ ψ => by simp only [MonoForm.toClassical, eval, MonoForm.eval, eval_toClassical α φ, eval_toClassical α ψ]

/-- Embedding `MonoForm.toClassical` preserves syntactic size identically. -/
@[simp] theorem size_toClassical : ∀ φ : MonoForm, φ.toClassical.size = φ.size
  | .var _ | .bot | .top => rfl
  | .and φ ψ => by simp only [MonoForm.toClassical, size, MonoForm.size, size_toClassical φ, size_toClassical ψ]
  | .or φ ψ => by simp only [MonoForm.toClassical, size, MonoForm.size, size_toClassical φ, size_toClassical ψ]

/-- Embedding `MonoForm.toClassical` preserves `maxVarSucc` identically. -/
@[simp] theorem maxVarSucc_toClassical : ∀ φ : MonoForm, φ.toClassical.maxVarSucc = φ.maxVarSucc
  | .var _ | .bot | .top => rfl
  | .and φ ψ => by
      simp only [MonoForm.toClassical, maxVarSucc, MonoForm.maxVarSucc,
        maxVarSucc_toClassical φ, maxVarSucc_toClassical ψ]
  | .or φ ψ => by
      simp only [MonoForm.toClassical, maxVarSucc, MonoForm.maxVarSucc,
        maxVarSucc_toClassical φ, maxVarSucc_toClassical ψ]

/-- Total symbol size of a list of `ClassicalForm`s. -/
def listSize : List ClassicalForm → Nat
  | [] => 0
  | φ :: fs => φ.size + listSize fs

/-- `listSize` over list append is additive. -/
@[simp] theorem listSize_append (xs ys : List ClassicalForm) :
    listSize (xs ++ ys) = listSize xs + listSize ys := by
  induction xs with
  | nil => simp [listSize]
  | cons x xs ih => simp [listSize, ih, Nat.add_assoc]

/-- `listSize` is preserved by `List.map MonoForm.toClassical`. -/
@[simp] theorem listSize_map_toClassical (xs : List MonoForm) :
    listSize (xs.map MonoForm.toClassical) = MonoForm.listSize xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listSize, MonoForm.listSize, ih]

/-- Maximum `maxVarSucc` over a list of `ClassicalForm`s. -/
def listMaxVarSucc : List ClassicalForm → Nat
  | [] => 0
  | φ :: fs => max φ.maxVarSucc (listMaxVarSucc fs)

/-- Every member of `fs` has `maxVarSucc ≤ listMaxVarSucc fs`. -/
theorem maxVarSucc_le_listMaxVarSucc {φ : ClassicalForm} {fs : List ClassicalForm} (h : φ ∈ fs) :
    φ.maxVarSucc ≤ listMaxVarSucc fs := by
  induction fs with
  | nil => cases h
  | cons f fs ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

/-- Embedding of `ClassicalForm` into `ExtendedAndSubstitutionFrege.PForm`. -/
def toPForm : ClassicalForm → PForm
  | .var v => .var v
  | .bot => .bot
  | .top => PForm.top
  | .neg φ => φ.toPForm.neg
  | .and φ ψ => PForm.and φ.toPForm ψ.toPForm
  | .or φ ψ => PForm.or φ.toPForm ψ.toPForm

/-- `toPForm` preserves classical evaluation. -/
@[simp] theorem eval_toPForm (α : Nat → Bool) :
    ∀ φ : ClassicalForm, φ.toPForm.eval α = φ.eval α
  | .var _ => rfl
  | .bot => rfl
  | .top => rfl
  | .neg φ => by simp [toPForm, eval, eval_toPForm α φ]
  | .and φ ψ => by simp [toPForm, eval, eval_toPForm α φ, eval_toPForm α ψ]
  | .or φ ψ => by simp [toPForm, eval, eval_toPForm α φ, eval_toPForm α ψ]

/-- `toPForm` agrees with `MonoForm.toPForm` on embedded monotone formulas. -/
theorem toPForm_toClassical : ∀ φ : MonoForm, φ.toClassical.toPForm = φ.toPForm
  | .var _ | .bot | .top => rfl
  | .and φ ψ => by simp [MonoForm.toClassical, toPForm, MonoForm.toPForm, toPForm_toClassical φ, toPForm_toClassical ψ]
  | .or φ ψ => by simp [MonoForm.toClassical, toPForm, MonoForm.toPForm, toPForm_toClassical φ, toPForm_toClassical ψ]

/-- Linear size bound for `ClassicalForm.toPForm`: `φ.toPForm.formSize ≤ 5 * φ.size`. -/
theorem formSize_toPForm_le : ∀ φ : ClassicalForm, φ.toPForm.formSize ≤ 5 * φ.size
  | .var _ => by simp [toPForm, PForm.formSize, size]
  | .bot => by simp [toPForm, PForm.formSize, size]
  | .top => by simp [toPForm, PForm.formSize_top, size]
  | .neg φ => by
      have ih := formSize_toPForm_le φ
      simp only [toPForm, PForm.formSize_neg, size]; omega
  | .and φ ψ => by
      have ih1 := formSize_toPForm_le φ
      have ih2 := formSize_toPForm_le ψ
      simp only [toPForm, PForm.formSize_and, size]; omega
  | .or φ ψ => by
      have ih1 := formSize_toPForm_le φ
      have ih2 := formSize_toPForm_le ψ
      simp only [toPForm, PForm.formSize_or, size]; omega

/-- `toPForm` preserves `maxVarSucc`. -/
theorem maxVarSucc_toPForm : ∀ φ : ClassicalForm, φ.toPForm.maxVarSucc = φ.maxVarSucc
  | .var _ => rfl
  | .bot => rfl
  | .top => rfl
  | .neg φ => by
      simp [toPForm, PForm.neg, PForm.maxVarSucc, maxVarSucc, maxVarSucc_toPForm φ]
  | .and φ ψ => by
      simp [toPForm, PForm.and, PForm.neg, PForm.maxVarSucc, maxVarSucc,
        maxVarSucc_toPForm φ, maxVarSucc_toPForm ψ]
  | .or φ ψ => by
      simp [toPForm, PForm.or, PForm.neg, PForm.maxVarSucc, maxVarSucc,
        maxVarSucc_toPForm φ, maxVarSucc_toPForm ψ]

/-- Polarity-directed De Morgan negation normal form (`pol = true` means positive,
`pol = false` means negated). Only variables may appear immediately under `.neg`. -/
def toNNFPol : Bool → ClassicalForm → ClassicalForm
  | true, .var v => .var v
  | false, .var v => .neg (.var v)
  | true, .bot => .bot
  | false, .bot => .top
  | true, .top => .top
  | false, .top => .bot
  | pol, .neg φ => toNNFPol (!pol) φ
  | true, .and φ ψ => .and (toNNFPol true φ) (toNNFPol true ψ)
  | false, .and φ ψ => .or (toNNFPol false φ) (toNNFPol false ψ)
  | true, .or φ ψ => .or (toNNFPol true φ) (toNNFPol true ψ)
  | false, .or φ ψ => .and (toNNFPol false φ) (toNNFPol false ψ)

/-- Negation normal form of a `ClassicalForm`. -/
def toNNF (φ : ClassicalForm) : ClassicalForm :=
  toNNFPol true φ

/-- Semantic correctness of `toNNFPol`. -/
theorem eval_toNNFPol (α : Nat → Bool) :
    ∀ (pol : Bool) (φ : ClassicalForm),
      (toNNFPol pol φ).eval α = if pol then φ.eval α else !(φ.eval α)
  | true, .var _ => rfl
  | false, .var _ => rfl
  | true, .bot => rfl
  | false, .bot => rfl
  | true, .top => rfl
  | false, .top => rfl
  | pol, .neg φ => by
      cases pol <;> simp [toNNFPol, eval, eval_toNNFPol α]
  | true, .and φ ψ => by
      simp [toNNFPol, eval, eval_toNNFPol α true φ, eval_toNNFPol α true ψ]
  | false, .and φ ψ => by
      simp [toNNFPol, eval, eval_toNNFPol α false φ, eval_toNNFPol α false ψ]
  | true, .or φ ψ => by
      simp [toNNFPol, eval, eval_toNNFPol α true φ, eval_toNNFPol α true ψ]
  | false, .or φ ψ => by
      simp [toNNFPol, eval, eval_toNNFPol α false φ, eval_toNNFPol α false ψ]

/-- Semantic correctness of `toNNF`. -/
@[simp] theorem eval_toNNF (α : Nat → Bool) (φ : ClassicalForm) :
    φ.toNNF.eval α = φ.eval α := by
  simpa [toNNF] using eval_toNNFPol α true φ

/-- Size bound for `toNNFPol`: at most `2 * φ.size`. -/
theorem size_toNNFPol_le : ∀ (pol : Bool) (φ : ClassicalForm), (toNNFPol pol φ).size ≤ 2 * φ.size
  | true, .var _ | false, .var _ | true, .bot | false, .bot | true, .top | false, .top => by
      simp [toNNFPol, size]
  | pol, .neg φ => by
      have ih := size_toNNFPol_le (!pol) φ
      simp only [toNNFPol, size]; omega
  | true, .and φ ψ => by
      have ih1 := size_toNNFPol_le true φ
      have ih2 := size_toNNFPol_le true ψ
      simp only [toNNFPol, size]; omega
  | false, .and φ ψ => by
      have ih1 := size_toNNFPol_le false φ
      have ih2 := size_toNNFPol_le false ψ
      simp only [toNNFPol, size]; omega
  | true, .or φ ψ => by
      have ih1 := size_toNNFPol_le true φ
      have ih2 := size_toNNFPol_le true ψ
      simp only [toNNFPol, size]; omega
  | false, .or φ ψ => by
      have ih1 := size_toNNFPol_le false φ
      have ih2 := size_toNNFPol_le false ψ
      simp only [toNNFPol, size]; omega

/-- `toNNF` leaves every embedded `MonoForm` untouched. -/
@[simp] theorem toNNF_toClassical : ∀ φ : MonoForm, φ.toClassical.toNNF = φ.toClassical
  | .var _ | .bot | .top => rfl
  | .and φ ψ => by
      simp only [toNNF, MonoForm.toClassical, toNNFPol]
      exact congrArg₂ ClassicalForm.and (toNNF_toClassical φ) (toNNF_toClassical ψ)
  | .or φ ψ => by
      simp only [toNNF, MonoForm.toClassical, toNNFPol]
      exact congrArg₂ ClassicalForm.or (toNNF_toClassical φ) (toNNF_toClassical ψ)

/-- `toNNFPol` preserves `maxVarSucc`. -/
theorem maxVarSucc_toNNFPol :
    ∀ (pol : Bool) (φ : ClassicalForm), (toNNFPol pol φ).maxVarSucc = φ.maxVarSucc
  | true, .var _ | false, .var _ | true, .bot | false, .bot | true, .top | false, .top => rfl
  | pol, .neg φ => by
      simp only [toNNFPol, maxVarSucc, maxVarSucc_toNNFPol (!pol) φ]
  | true, .and φ ψ | false, .and φ ψ | true, .or φ ψ | false, .or φ ψ => by
      simp only [toNNFPol, maxVarSucc, maxVarSucc_toNNFPol _ φ, maxVarSucc_toNNFPol _ ψ]

end ClassicalForm

/-! ## Section 2: Sequents over `MonoForm` and `ClassicalForm` -/

/-- Two-sided monotone sequent `lhs ⊢ rhs` over `MonoForm`. -/
structure MonoSequent where
  lhs : List MonoForm
  rhs : List MonoForm
  deriving DecidableEq, Repr, Inhabited

/-- Two-sided classical sequent `lhs ⊢ rhs` over `ClassicalForm`. -/
structure ClassicalSequent where
  lhs : List ClassicalForm
  rhs : List ClassicalForm
  deriving DecidableEq, Repr, Inhabited

/-- Semantic truth of a `MonoSequent` under assignment `α`: `(⋀ lhs) → (⋁ rhs)`. -/
def MonoSequent.eval (α : Nat → Bool) (S : MonoSequent) : Bool :=
  !(S.lhs.all (MonoForm.eval α)) || S.rhs.any (MonoForm.eval α)

/-- Universal-to-existential characterization of `MonoSequent.eval`. -/
theorem MonoSequent.eval_eq_true_iff (α : Nat → Bool) (S : MonoSequent) :
    S.eval α = true ↔
      ((∀ φ ∈ S.lhs, φ.eval α = true) → ∃ ψ ∈ S.rhs, ψ.eval α = true) := by
  dsimp only [MonoSequent.eval]
  cases hl : S.lhs.all (MonoForm.eval α) <;> cases hr : S.rhs.any (MonoForm.eval α)
  · simp only [Bool.not_false, Bool.true_or, true_iff]
    intro hall
    have ht : S.lhs.all (MonoForm.eval α) = true := List.all_eq_true.mpr hall
    rw [ht] at hl; cases hl
  · simp only [Bool.not_false, Bool.true_or, true_iff]
    intro _; exact List.any_eq_true.mp hr
  · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, false_iff]
    intro h
    obtain ⟨ψ, hψ, hev⟩ := h (List.all_eq_true.mp hl)
    have ht : S.rhs.any (MonoForm.eval α) = true := List.any_eq_true.mpr ⟨ψ, hψ, hev⟩
    rw [ht] at hr; cases hr
  · simp only [Bool.not_true, Bool.false_or, true_iff]
    intro _; exact List.any_eq_true.mp hr

/-- Symbol size of a `MonoSequent`: total formula size of both sides plus `1`. -/
def MonoSequent.size (S : MonoSequent) : Nat :=
  MonoForm.listSize S.lhs + MonoForm.listSize S.rhs + 1

/-- Strict upper bound on variable indices occurring in a `MonoSequent`. -/
def MonoSequent.maxVarSucc (S : MonoSequent) : Nat :=
  max (MonoForm.listMaxVarSucc S.lhs) (MonoForm.listMaxVarSucc S.rhs)

/-- Faithful embedding of a `MonoSequent` into a `ClassicalSequent`. -/
def MonoSequent.toClassical (S : MonoSequent) : ClassicalSequent :=
  ⟨S.lhs.map MonoForm.toClassical, S.rhs.map MonoForm.toClassical⟩

/-- Semantic truth of a `ClassicalSequent` under assignment `α`: `(⋀ lhs) → (⋁ rhs)`. -/
def ClassicalSequent.eval (α : Nat → Bool) (S : ClassicalSequent) : Bool :=
  !(S.lhs.all (ClassicalForm.eval α)) || S.rhs.any (ClassicalForm.eval α)

/-- Universal-to-existential characterization of `ClassicalSequent.eval`. -/
theorem ClassicalSequent.eval_eq_true_iff (α : Nat → Bool) (S : ClassicalSequent) :
    S.eval α = true ↔
      ((∀ φ ∈ S.lhs, φ.eval α = true) → ∃ ψ ∈ S.rhs, ψ.eval α = true) := by
  dsimp only [ClassicalSequent.eval]
  cases hl : S.lhs.all (ClassicalForm.eval α) <;> cases hr : S.rhs.any (ClassicalForm.eval α)
  · simp only [Bool.not_false, Bool.true_or, true_iff]
    intro hall
    have ht : S.lhs.all (ClassicalForm.eval α) = true := List.all_eq_true.mpr hall
    rw [ht] at hl; cases hl
  · simp only [Bool.not_false, Bool.true_or, true_iff]
    intro _; exact List.any_eq_true.mp hr
  · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, false_iff]
    intro h
    obtain ⟨ψ, hψ, hev⟩ := h (List.all_eq_true.mp hl)
    have ht : S.rhs.any (ClassicalForm.eval α) = true := List.any_eq_true.mpr ⟨ψ, hψ, hev⟩
    rw [ht] at hr; cases hr
  · simp only [Bool.not_true, Bool.false_or, true_iff]
    intro _; exact List.any_eq_true.mp hr

/-- Symbol size of a `ClassicalSequent`: total formula size of both sides plus `1`. -/
def ClassicalSequent.size (S : ClassicalSequent) : Nat :=
  ClassicalForm.listSize S.lhs + ClassicalForm.listSize S.rhs + 1

/-- Strict upper bound on variable indices occurring in a `ClassicalSequent`. -/
def ClassicalSequent.maxVarSucc (S : ClassicalSequent) : Nat :=
  max (ClassicalForm.listMaxVarSucc S.lhs) (ClassicalForm.listMaxVarSucc S.rhs)

/-- `MonoSequent.toClassical` preserves evaluation identically. -/
@[simp] theorem ClassicalSequent.eval_toClassical (α : Nat → Bool) (S : MonoSequent) :
    S.toClassical.eval α = S.eval α := by
  have hf : ClassicalForm.eval α ∘ MonoForm.toClassical = MonoForm.eval α :=
    funext (ClassicalForm.eval_toClassical α)
  simp only [MonoSequent.toClassical, ClassicalSequent.eval, MonoSequent.eval,
    List.all_map, List.any_map, hf]

/-- `MonoSequent.toClassical` preserves symbol size identically. -/
@[simp] theorem ClassicalSequent.size_toClassical (S : MonoSequent) :
    S.toClassical.size = S.size := by
  simp [MonoSequent.toClassical, ClassicalSequent.size, MonoSequent.size]

/-- `MonoSequent.toClassical` preserves `maxVarSucc`. -/
theorem ClassicalSequent.maxVarSucc_toClassical (S : MonoSequent) :
    S.toClassical.maxVarSucc = S.maxVarSucc := by
  have hlist : ∀ fs : List MonoForm,
      ClassicalForm.listMaxVarSucc (fs.map MonoForm.toClassical) = MonoForm.listMaxVarSucc fs := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f fs ih =>
        simp [ClassicalForm.listMaxVarSucc, MonoForm.listMaxVarSucc, ih]
  simp [MonoSequent.toClassical, ClassicalSequent.maxVarSucc, MonoSequent.maxVarSucc, hlist]

private theorem list_all_congr_eq {α : Type} {f g : α → Bool} :
    ∀ xs : List α, (∀ x ∈ xs, f x = g x) → xs.all f = xs.all g
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.all_cons, h x List.mem_cons_self,
        list_all_congr_eq xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem list_any_congr_eq {α : Type} {f g : α → Bool} :
    ∀ xs : List α, (∀ x ∈ xs, f x = g x) → xs.any f = xs.any g
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.any_cons, h x List.mem_cons_self,
        list_any_congr_eq xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Evaluation of a `MonoSequent` depends only on variables `< S.maxVarSucc`. -/
theorem MonoSequent.eval_congr_lt {α β : Nat → Bool} (S : MonoSequent)
    (h : ∀ v < S.maxVarSucc, α v = β v) : S.eval α = S.eval β := by
  have hl : S.lhs.all (MonoForm.eval α) = S.lhs.all (MonoForm.eval β) :=
    list_all_congr_eq S.lhs fun φ hφ =>
      MonoForm.eval_congr_lt φ (fun v hv =>
        h v (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hv (MonoForm.maxVarSucc_le_listMaxVarSucc hφ))
          (Nat.le_max_left _ _)))
  have hr : S.rhs.any (MonoForm.eval α) = S.rhs.any (MonoForm.eval β) :=
    list_any_congr_eq S.rhs fun ψ hψ =>
      MonoForm.eval_congr_lt ψ (fun v hv =>
        h v (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hv (MonoForm.maxVarSucc_le_listMaxVarSucc hψ))
          (Nat.le_max_right _ _)))
  simp [MonoSequent.eval, hl, hr]

/-- Evaluation of a `ClassicalSequent` depends only on variables `< S.maxVarSucc`. -/
theorem ClassicalSequent.eval_congr_lt {α β : Nat → Bool} (S : ClassicalSequent)
    (h : ∀ v < S.maxVarSucc, α v = β v) : S.eval α = S.eval β := by
  have hl : S.lhs.all (ClassicalForm.eval α) = S.lhs.all (ClassicalForm.eval β) :=
    list_all_congr_eq S.lhs fun φ hφ =>
      ClassicalForm.eval_congr_lt φ (fun v hv =>
        h v (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hv (ClassicalForm.maxVarSucc_le_listMaxVarSucc hφ))
          (Nat.le_max_left _ _)))
  have hr : S.rhs.any (ClassicalForm.eval α) = S.rhs.any (ClassicalForm.eval β) :=
    list_any_congr_eq S.rhs fun ψ hψ =>
      ClassicalForm.eval_congr_lt ψ (fun v hv =>
        h v (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hv (ClassicalForm.maxVarSucc_le_listMaxVarSucc hψ))
          (Nat.le_max_right _ _)))
  simp [ClassicalSequent.eval, hl, hr]

/-- Encode a `ClassicalSequent` as a single `PForm` (`φ_1 → ⋯ → φ_k → (ψ_1 ∨ ⋯ ∨ ψ_m)`). -/
def ClassicalSequent.toPForm (S : ClassicalSequent) : PForm :=
  let rhsForm : PForm := S.rhs.foldr (fun ψ acc => PForm.or ψ.toPForm acc) .bot
  S.lhs.foldr (fun φ acc => φ.toPForm.imp acc) rhsForm

/-- `ClassicalSequent.toPForm` preserves semantic truth on all assignments. -/
theorem ClassicalSequent.eval_toPForm (α : Nat → Bool) (S : ClassicalSequent) :
    S.toPForm.eval α = S.eval α := by
  have hrhs : ∀ rs : List ClassicalForm,
      (rs.foldr (fun ψ acc => PForm.or ψ.toPForm acc) .bot).eval α =
        rs.any (ClassicalForm.eval α) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [List.foldr, ih]
  have hlhs : ∀ (ls : List ClassicalForm) (R : PForm),
      (ls.foldr (fun φ acc => φ.toPForm.imp acc) R).eval α =
        (!(ls.all (ClassicalForm.eval α)) || R.eval α) := by
    intro ls R
    induction ls with
    | nil => simp [List.foldr]
    | cons l ls ih =>
        simp only [List.foldr, PForm.eval, ClassicalForm.eval_toPForm, ih, List.all_cons,
          Bool.not_and, Bool.or_assoc]
  dsimp only [ClassicalSequent.toPForm, ClassicalSequent.eval]
  rw [hlhs, hrhs]

/-- `ClassicalSequent.toPForm` has `maxVarSucc ≤ S.maxVarSucc`. -/
theorem ClassicalSequent.maxVarSucc_toPForm_le (S : ClassicalSequent) :
    S.toPForm.maxVarSucc ≤ S.maxVarSucc := by
  have hrhs : ∀ rs : List ClassicalForm,
      (rs.foldr (fun ψ acc => PForm.or ψ.toPForm acc) .bot).maxVarSucc ≤
        ClassicalForm.listMaxVarSucc rs := by
    intro rs
    induction rs with
    | nil => simp [PForm.maxVarSucc, ClassicalForm.listMaxVarSucc]
    | cons r rs ih =>
        simp only [List.foldr, PForm.or, PForm.neg, PForm.maxVarSucc,
          ClassicalForm.maxVarSucc_toPForm, ClassicalForm.listMaxVarSucc]
        have h0 : max r.maxVarSucc 0 = r.maxVarSucc := Nat.max_zero r.maxVarSucc
        rw [h0]
        exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩
  have hlhs : ∀ (ls : List ClassicalForm) (R : PForm),
      (ls.foldr (fun φ acc => φ.toPForm.imp acc) R).maxVarSucc ≤
        max (ClassicalForm.listMaxVarSucc ls) R.maxVarSucc := by
    intro ls R
    induction ls with
    | nil => simp [ClassicalForm.listMaxVarSucc]
    | cons l ls ih =>
        simp only [List.foldr, PForm.maxVarSucc, ClassicalForm.maxVarSucc_toPForm,
          ClassicalForm.listMaxVarSucc]
        apply Nat.max_le.mpr
        constructor
        · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        · refine Nat.le_trans ih (Nat.max_le.mpr ⟨?_, Nat.le_max_right _ _⟩)
          exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  dsimp only [ClassicalSequent.toPForm, ClassicalSequent.maxVarSucc]
  exact Nat.le_trans (hlhs S.lhs _)
    (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (hrhs S.rhs) (Nat.le_max_right _ _)⟩)

/-! ## Section 3: Monotone Sequent Calculus (`MLK`) -/

/-- Decidable list inclusion `xs ⊆ ys` via `List.contains`. -/
def listSubset {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  xs.all fun x => ys.contains x

/-- Specification of `listSubset`: `true` iff every element of `xs` belongs to `ys`. -/
theorem listSubset_eq_true_iff {α : Type} [DecidableEq α] (xs ys : List α) :
    listSubset xs ys = true ↔ ∀ x ∈ xs, x ∈ ys := by
  dsimp only [listSubset]
  rw [List.all_eq_true]
  constructor
  · intro h x hx; exact List.elem_iff.mp (h x hx)
  · intro h x hx; exact List.elem_iff.mpr (h x hx)

/-- Single DAG derivation step in the Monotone Sequent Calculus (`MLK`): strictly over
`MonoForm`, with zero negation rules. Supports optional initial hypothesis sequents `hyps`. -/
inductive MLKStep where
  | hyp (S : MonoSequent)
  | ax (φ : MonoForm)
  | botL
  | topR
  | struct (i : Nat) (Γ' Δ' : List MonoForm)
  | andL1 (i : Nat) (φ ψ : MonoForm) (Γ Δ : List MonoForm)
  | andL2 (i : Nat) (φ ψ : MonoForm) (Γ Δ : List MonoForm)
  | andR (i j : Nat) (φ ψ : MonoForm) (Γ Δ : List MonoForm)
  | orL (i j : Nat) (φ ψ : MonoForm) (Γ Δ : List MonoForm)
  | orR1 (i : Nat) (φ ψ : MonoForm) (Γ Δ : List MonoForm)
  | orR2 (i : Nat) (φ ψ : MonoForm) (Γ Δ : List MonoForm)
  | cut (i j : Nat) (φ : MonoForm) (Γ Δ : List MonoForm)
  deriving DecidableEq, Repr

/-- Sequent derived by a single `MLKStep`. -/
def MLKStep.sequent : MLKStep → MonoSequent
  | .hyp S => S
  | .ax φ => ⟨[φ], [φ]⟩
  | .botL => ⟨[.bot], []⟩
  | .topR => ⟨[], [.top]⟩
  | .struct _ Γ' Δ' => ⟨Γ', Δ'⟩
  | .andL1 _ φ ψ Γ Δ => ⟨.and φ ψ :: Γ, Δ⟩
  | .andL2 _ φ ψ Γ Δ => ⟨.and φ ψ :: Γ, Δ⟩
  | .andR _ _ φ ψ Γ Δ => ⟨Γ, .and φ ψ :: Δ⟩
  | .orL _ _ φ ψ Γ Δ => ⟨.or φ ψ :: Γ, Δ⟩
  | .orR1 _ φ ψ Γ Δ => ⟨Γ, .or φ ψ :: Δ⟩
  | .orR2 _ φ ψ Γ Δ => ⟨Γ, .or φ ψ :: Δ⟩
  | .cut _ _ _ Γ Δ => ⟨Γ, Δ⟩

/-- Decidable local validity of an `MLKStep` relative to initial sequents `hyps` and prior lines. -/
def MLKStep.isValid (hyps : List MonoSequent) (prev : List MonoSequent) : MLKStep → Bool
  | .hyp S => decide (S ∈ hyps)
  | .ax _ | .botL | .topR => true
  | .struct i Γ' Δ' =>
      match prev[i]? with
      | some S => listSubset S.lhs Γ' && listSubset S.rhs Δ'
      | none => false
  | .andL1 i φ _ Γ Δ => decide (prev[i]? = some ⟨φ :: Γ, Δ⟩)
  | .andL2 i _ ψ Γ Δ => decide (prev[i]? = some ⟨ψ :: Γ, Δ⟩)
  | .andR i j φ ψ Γ Δ =>
      decide (prev[i]? = some ⟨Γ, φ :: Δ⟩) && decide (prev[j]? = some ⟨Γ, ψ :: Δ⟩)
  | .orL i j φ ψ Γ Δ =>
      decide (prev[i]? = some ⟨φ :: Γ, Δ⟩) && decide (prev[j]? = some ⟨ψ :: Γ, Δ⟩)
  | .orR1 i φ _ Γ Δ => decide (prev[i]? = some ⟨Γ, φ :: Δ⟩)
  | .orR2 i _ ψ Γ Δ => decide (prev[i]? = some ⟨Γ, ψ :: Δ⟩)
  | .cut i j φ Γ Δ =>
      decide (prev[i]? = some ⟨Γ, φ :: Δ⟩) && decide (prev[j]? = some ⟨φ :: Γ, Δ⟩)

/-- Execute a list of `MLKStep`s starting from trace `prev`. -/
def mlkRun (prev : List MonoSequent) : List MLKStep → List MonoSequent
  | [] => prev
  | s :: ss => mlkRun (prev ++ [s.sequent]) ss

/-- Check that every step in `ss` is valid relative to `hyps` and the running trace. -/
def mlkStepsValid (hyps : List MonoSequent) (prev : List MonoSequent) : List MLKStep → Bool
  | [] => true
  | s :: ss => s.isValid hyps prev && mlkStepsValid hyps (prev ++ [s.sequent]) ss

/-- `mlkRun` equals `prev ++ ss.map MLKStep.sequent`. -/
theorem mlkRun_eq_append_map (prev : List MonoSequent) (ss : List MLKStep) :
    mlkRun prev ss = prev ++ ss.map MLKStep.sequent := by
  induction ss generalizing prev with
  | nil => simp [mlkRun]
  | cons s ss ih => rw [mlkRun, ih, List.map_cons, List.append_assoc, List.singleton_append]

/-- Length of `mlkRun prev ss`. -/
theorem mlkRun_length (prev : List MonoSequent) (ss : List MLKStep) :
    (mlkRun prev ss).length = prev.length + ss.length := by
  rw [mlkRun_eq_append_map, List.length_append, List.length_map]

/-- Append law for `mlkRun`. -/
theorem mlkRun_append (prev : List MonoSequent) (s₁ s₂ : List MLKStep) :
    mlkRun prev (s₁ ++ s₂) = mlkRun (mlkRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, mlkRun, ih]

/-- Append law for `mlkStepsValid`. -/
theorem mlkStepsValid_append (hyps prev : List MonoSequent) (s₁ s₂ : List MLKStep) :
    mlkStepsValid hyps prev (s₁ ++ s₂) =
      (mlkStepsValid hyps prev s₁ && mlkStepsValid hyps (mlkRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [mlkStepsValid, mlkRun]
  | cons s ss ih => simp [mlkStepsValid, mlkRun, ih, Bool.and_assoc]

/-- DAG proof in the Monotone Sequent Calculus (`MLK`) of `target` from hypotheses `hyps`. -/
structure MLKDeriv (hyps : List MonoSequent) (target : MonoSequent) where
  steps : List MLKStep
  valid : mlkStepsValid hyps [] steps = true
  nonempty : steps ≠ []
  last_eq : (mlkRun [] steps).getD (steps.length - 1) ⟨[], []⟩ = target

/-- Pure (hypothesis-free) Monotone Sequent Calculus (`MLK`) proof of a monotone sequent. -/
abbrev MLKProof (target : MonoSequent) := MLKDeriv [] target

/-- Line count of an `MLKDeriv`. -/
def MLKDeriv.lineCount {hyps : List MonoSequent} {target : MonoSequent}
    (π : MLKDeriv hyps target) : Nat :=
  π.steps.length

/-- Total symbol size of an `MLKDeriv` (sum of sequent sizes across all lines, plus `1`). -/
def MLKDeriv.symbolSize {hyps : List MonoSequent} {target : MonoSequent}
    (π : MLKDeriv hyps target) : Nat :=
  (mlkRun [] π.steps).foldl (fun acc S => acc + S.size) 0 + 1

/-- Foldl accumulator shift lemma for sequent size sums. -/
theorem foldl_add_size {α : Type} (sz : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc S => acc + sz S) init = init + xs.foldl (fun acc S => acc + sz S) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + sz x), ih (sz x), Nat.add_assoc]

/-- Total symbol size of `mlkRun` is at most `lineCount * maxSeqSize + 1`. -/
theorem MLKDeriv.symbolSize_le_of_bound {hyps : List MonoSequent} {target : MonoSequent}
    (π : MLKDeriv hyps target) (W : Nat)
    (hW : ∀ S ∈ mlkRun [] π.steps, S.size ≤ W) :
    π.symbolSize ≤ π.lineCount * W + 1 := by
  have hfold : ∀ (ls : List MonoSequent), (∀ S ∈ ls, S.size ≤ W) →
      ls.foldl (fun acc S => acc + S.size) 0 ≤ ls.length * W := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons S rest ih =>
        simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
        rw [foldl_add_size MonoSequent.size rest S.size]
        have h1 := hls S List.mem_cons_self
        have h2 := ih (fun T hT => hls T (List.mem_cons_of_mem _ hT))
        rw [Nat.succ_mul]
        omega
  have h := hfold (mlkRun [] π.steps) hW
  rw [mlkRun_length, List.length_nil, Nat.zero_add] at h
  dsimp only [MLKDeriv.symbolSize, MLKDeriv.lineCount]
  omega

/-- Local soundness of a single `MLKStep`. -/
theorem mlkStep_sound {hyps prev : List MonoSequent} {s : MLKStep} {α : Nat → Bool}
    (hhyps : ∀ S ∈ hyps, S.eval α = true)
    (hprev : ∀ S ∈ prev, S.eval α = true)
    (hv : s.isValid hyps prev = true) :
    s.sequent.eval α = true := by
  rw [MonoSequent.eval_eq_true_iff]
  cases s with
  | hyp S =>
      have hm : S ∈ hyps := of_decide_eq_true hv
      exact (MonoSequent.eval_eq_true_iff α S).mp (hhyps S hm)
  | ax φ =>
      intro hall
      exact ⟨φ, List.mem_cons_self, hall φ List.mem_cons_self⟩
  | botL =>
      intro hall
      have hb := hall .bot List.mem_cons_self
      cases hb
  | topR =>
      intro _
      exact ⟨.top, List.mem_cons_self, rfl⟩
  | struct i Γ' Δ' =>
      dsimp only [MLKStep.isValid] at hv
      cases hi : prev[i]? with
      | none => rw [hi] at hv; cases hv
      | some S =>
          rw [hi, Bool.and_eq_true, listSubset_eq_true_iff, listSubset_eq_true_iff] at hv
          intro hall
          have hS := (MonoSequent.eval_eq_true_iff α S).mp (hprev S (List.mem_of_getElem? hi))
          obtain ⟨ψ, hψ, hev⟩ := hS (fun φ hφ => hall φ (hv.1 φ hφ))
          exact ⟨ψ, hv.2 ψ hψ, hev⟩
  | andL1 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hv
      have hS := (MonoSequent.eval_eq_true_iff α ⟨φ :: Γ, Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hi))
      intro hall
      have hand := hall (.and φ ψ) List.mem_cons_self
      simp only [MonoForm.eval, Bool.and_eq_true] at hand
      apply hS
      intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hΓ
      · exact hand.1
      · exact hall χ (List.mem_cons_of_mem _ hΓ)
  | andL2 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨ψ :: Γ, Δ⟩ := of_decide_eq_true hv
      have hS := (MonoSequent.eval_eq_true_iff α ⟨ψ :: Γ, Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hi))
      intro hall
      have hand := hall (.and φ ψ) List.mem_cons_self
      simp only [MonoForm.eval, Bool.and_eq_true] at hand
      apply hS
      intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hΓ
      · exact hand.2
      · exact hall χ (List.mem_cons_of_mem _ hΓ)
  | andR i j φ ψ Γ Δ =>
      simp only [MLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 := (MonoSequent.eval_eq_true_iff α ⟨Γ, φ :: Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hv.1))
      have h2 := (MonoSequent.eval_eq_true_iff α ⟨Γ, ψ :: Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hv.2))
      intro hall
      obtain ⟨χ₁, hχ₁, hev₁⟩ := h1 hall
      rcases List.mem_cons.mp hχ₁ with hχ₁_eq | hΔ₁
      · obtain ⟨χ₂, hχ₂, hev₂⟩ := h2 hall
        rcases List.mem_cons.mp hχ₂ with hχ₂_eq | hΔ₂
        · rw [hχ₁_eq] at hev₁
          rw [hχ₂_eq] at hev₂
          exact ⟨.and φ ψ, List.mem_cons_self, by simp [MonoForm.eval, hev₁, hev₂]⟩
        · exact ⟨χ₂, List.mem_cons_of_mem _ hΔ₂, hev₂⟩
      · exact ⟨χ₁, List.mem_cons_of_mem _ hΔ₁, hev₁⟩
  | orL i j φ ψ Γ Δ =>
      simp only [MLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 := (MonoSequent.eval_eq_true_iff α ⟨φ :: Γ, Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hv.1))
      have h2 := (MonoSequent.eval_eq_true_iff α ⟨ψ :: Γ, Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hv.2))
      intro hall
      have hor := hall (.or φ ψ) List.mem_cons_self
      simp only [MonoForm.eval, Bool.or_eq_true] at hor
      rcases hor with hφ | hψ
      · exact h1 (fun χ hχ => (List.mem_cons.mp hχ).elim (fun h => h ▸ hφ)
          (fun h => hall χ (List.mem_cons_of_mem _ h)))
      · exact h2 (fun χ hχ => (List.mem_cons.mp hχ).elim (fun h => h ▸ hψ)
          (fun h => hall χ (List.mem_cons_of_mem _ h)))
  | orR1 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hv
      have hS := (MonoSequent.eval_eq_true_iff α ⟨Γ, φ :: Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hi))
      intro hall
      obtain ⟨χ, hχ, hev⟩ := hS hall
      rcases List.mem_cons.mp hχ with hχ_eq | hΔ
      · rw [hχ_eq] at hev
        exact ⟨.or φ ψ, List.mem_cons_self, by simp [MonoForm.eval, hev]⟩
      · exact ⟨χ, List.mem_cons_of_mem _ hΔ, hev⟩
  | orR2 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, ψ :: Δ⟩ := of_decide_eq_true hv
      have hS := (MonoSequent.eval_eq_true_iff α ⟨Γ, ψ :: Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hi))
      intro hall
      obtain ⟨χ, hχ, hev⟩ := hS hall
      rcases List.mem_cons.mp hχ with hχ_eq | hΔ
      · rw [hχ_eq] at hev
        exact ⟨.or φ ψ, List.mem_cons_self, by simp [MonoForm.eval, hev]⟩
      · exact ⟨χ, List.mem_cons_of_mem _ hΔ, hev⟩
  | cut i j φ Γ Δ =>
      simp only [MLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 := (MonoSequent.eval_eq_true_iff α ⟨Γ, φ :: Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hv.1))
      have h2 := (MonoSequent.eval_eq_true_iff α ⟨φ :: Γ, Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hv.2))
      intro hall
      obtain ⟨χ, hχ, hev⟩ := h1 hall
      rcases List.mem_cons.mp hχ with rfl | hΔ
      · exact h2 (fun ψ hψ => (List.mem_cons.mp hψ).elim (fun h => h ▸ hev) (fun h => hall ψ h))
      · exact ⟨χ, hΔ, hev⟩

private theorem mlkSteps_sound_inv (hyps : List MonoSequent) (steps : List MLKStep)
    (α : Nat → Bool) (hhyps : ∀ S ∈ hyps, S.eval α = true) :
    ∀ prev : List MonoSequent,
      mlkStepsValid hyps prev steps = true →
      (∀ S ∈ prev, S.eval α = true) →
      ∀ S ∈ mlkRun prev steps, S.eval α = true := by
  induction steps with
  | nil => intro prev _ hprev S hS; exact hprev S hS
  | cons s ss ih =>
      intro prev hv hprev S hS
      simp only [mlkStepsValid, Bool.and_eq_true] at hv
      apply ih (prev ++ [s.sequent]) hv.2
      · intro T hT
        rcases List.mem_append.mp hT with h1 | h2
        · exact hprev T h1
        · obtain rfl := List.mem_singleton.mp h2
          exact mlkStep_sound hhyps hprev hv.1
      · exact hS

/-- **Soundness of `MLKDeriv` (`[propext, Quot.sound]`):** every assignment satisfying all
hypotheses in `hyps` satisfies the derived monotone sequent `target`. -/
theorem mlkDeriv_sound {hyps : List MonoSequent} {target : MonoSequent}
    (π : MLKDeriv hyps target) (α : Nat → Bool) (hhyps : ∀ S ∈ hyps, S.eval α = true) :
    target.eval α = true := by
  have hall := mlkSteps_sound_inv hyps π.steps α hhyps [] π.valid (fun _ h => nomatch h)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (mlkRun [] π.steps).length := by
    rw [mlkRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hmem : (mlkRun [] π.steps).getD (π.steps.length - 1) ⟨[], []⟩ ∈ mlkRun [] π.steps := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  rw [π.last_eq] at hmem
  exact hall target hmem

/-- **Soundness of pure `MLK` (`mlk_sound`, `[propext, Quot.sound]`):** every `MLKProof S`
certifies that `S` holds under every Boolean assignment. -/
theorem mlk_sound {S : MonoSequent} (π : MLKProof S) (α : Nat → Bool) :
    S.eval α = true :=
  mlkDeriv_sound π α (fun _ h => nomatch h)

/-! ### Incremental `MLK` Builder (`MLKBuilder`) -/

/-- Validated incremental DAG proof builder for `MLKDeriv hyps`. -/
structure MLKBuilder (hyps : List MonoSequent) where
  steps : List MLKStep
  valid : mlkStepsValid hyps [] steps = true

namespace MLKBuilder

/-- Derived sequent trace of an `MLKBuilder`. -/
def trace {hyps : List MonoSequent} (b : MLKBuilder hyps) : List MonoSequent :=
  mlkRun [] b.steps

/-- Length of `b.trace` equals `b.steps.length`. -/
@[simp] theorem trace_length {hyps : List MonoSequent} (b : MLKBuilder hyps) :
    b.trace.length = b.steps.length := by
  simp [trace, mlkRun_length]

/-- Empty `MLKBuilder`. -/
def empty (hyps : List MonoSequent) : MLKBuilder hyps :=
  ⟨[], rfl⟩

/-- Append one valid `MLKStep` to `b`. -/
def push {hyps : List MonoSequent} (b : MLKBuilder hyps) (s : MLKStep)
    (hv : s.isValid hyps b.trace = true) : MLKBuilder hyps where
  steps := b.steps ++ [s]
  valid := by
    rw [mlkStepsValid_append, b.valid]
    simp [mlkStepsValid, trace] at hv ⊢
    exact hv

/-- Pushing a step increments `steps.length` by `1`. -/
@[simp] theorem push_length {hyps : List MonoSequent} (b : MLKBuilder hyps) (s : MLKStep)
    (hv : s.isValid hyps b.trace = true) :
    (b.push s hv).steps.length = b.steps.length + 1 := by
  simp [push]

/-- Pushing a step appends `s.sequent` to `b.trace`. -/
theorem push_trace {hyps : List MonoSequent} (b : MLKBuilder hyps) (s : MLKStep)
    (hv : s.isValid hyps b.trace = true) :
    (b.push s hv).trace = b.trace ++ [s.sequent] := by
  simp [push, trace, mlkRun_append, mlkRun]

/-- Lookup of an existing index `< b.steps.length` is preserved after `push`. -/
theorem push_getElem?_old {hyps : List MonoSequent} (b : MLKBuilder hyps) (s : MLKStep)
    (hv : s.isValid hyps b.trace = true) {k : Nat} (hk : k < b.steps.length) :
    (b.push s hv).trace[k]? = b.trace[k]? := by
  rw [push_trace, List.getElem?_append_left (by rw [trace_length]; exact hk)]

/-- Lookup at index `b.steps.length` returns `some s.sequent`. -/
theorem push_getElem?_new {hyps : List MonoSequent} (b : MLKBuilder hyps) (s : MLKStep)
    (hv : s.isValid hyps b.trace = true) :
    (b.push s hv).trace[b.steps.length]? = some s.sequent := by
  rw [push_trace, ← b.trace_length]
  simp

/-- Extract an `MLKDeriv hyps target` from a builder whose last derived line is `target`. -/
def finish {hyps : List MonoSequent} (b : MLKBuilder hyps) {target : MonoSequent}
    (hne : b.steps ≠ []) (hlast : b.trace[b.steps.length - 1]? = some target) :
    MLKDeriv hyps target where
  steps := b.steps
  valid := b.valid
  nonempty := hne
  last_eq := by
    dsimp only [trace] at hlast
    rw [List.getD_eq_getElem?_getD, hlast]
    rfl

end MLKBuilder

/-! ## Section 4: Classical Sequent Calculus (`LK`) -/

/-- Single DAG derivation step in the Classical Sequent Calculus (`LK`) over `ClassicalForm`. -/
inductive LKStep where
  | hyp (S : ClassicalSequent)
  | ax (φ : ClassicalForm)
  | botL
  | topR
  | struct (i : Nat) (Γ' Δ' : List ClassicalForm)
  | andL1 (i : Nat) (φ ψ : ClassicalForm) (Γ Δ : List ClassicalForm)
  | andL2 (i : Nat) (φ ψ : ClassicalForm) (Γ Δ : List ClassicalForm)
  | andR (i j : Nat) (φ ψ : ClassicalForm) (Γ Δ : List ClassicalForm)
  | orL (i j : Nat) (φ ψ : ClassicalForm) (Γ Δ : List ClassicalForm)
  | orR1 (i : Nat) (φ ψ : ClassicalForm) (Γ Δ : List ClassicalForm)
  | orR2 (i : Nat) (φ ψ : ClassicalForm) (Γ Δ : List ClassicalForm)
  | negL (i : Nat) (φ : ClassicalForm) (Γ Δ : List ClassicalForm)
  | negR (i : Nat) (φ : ClassicalForm) (Γ Δ : List ClassicalForm)
  | cut (i j : Nat) (φ : ClassicalForm) (Γ Δ : List ClassicalForm)
  deriving DecidableEq, Repr

/-- Sequent derived by a single `LKStep`. -/
def LKStep.sequent : LKStep → ClassicalSequent
  | .hyp S => S
  | .ax φ => ⟨[φ], [φ]⟩
  | .botL => ⟨[.bot], []⟩
  | .topR => ⟨[], [.top]⟩
  | .struct _ Γ' Δ' => ⟨Γ', Δ'⟩
  | .andL1 _ φ ψ Γ Δ => ⟨.and φ ψ :: Γ, Δ⟩
  | .andL2 _ φ ψ Γ Δ => ⟨.and φ ψ :: Γ, Δ⟩
  | .andR _ _ φ ψ Γ Δ => ⟨Γ, .and φ ψ :: Δ⟩
  | .orL _ _ φ ψ Γ Δ => ⟨.or φ ψ :: Γ, Δ⟩
  | .orR1 _ φ ψ Γ Δ => ⟨Γ, .or φ ψ :: Δ⟩
  | .orR2 _ φ ψ Γ Δ => ⟨Γ, .or φ ψ :: Δ⟩
  | .negL _ φ Γ Δ => ⟨.neg φ :: Γ, Δ⟩
  | .negR _ φ Γ Δ => ⟨Γ, .neg φ :: Δ⟩
  | .cut _ _ _ Γ Δ => ⟨Γ, Δ⟩

/-- Decidable local validity of an `LKStep` relative to `hyps` and prior lines `prev`. -/
def LKStep.isValid (hyps : List ClassicalSequent) (prev : List ClassicalSequent) : LKStep → Bool
  | .hyp S => decide (S ∈ hyps)
  | .ax _ | .botL | .topR => true
  | .struct i Γ' Δ' =>
      match prev[i]? with
      | some S => listSubset S.lhs Γ' && listSubset S.rhs Δ'
      | none => false
  | .andL1 i φ _ Γ Δ => decide (prev[i]? = some ⟨φ :: Γ, Δ⟩)
  | .andL2 i _ ψ Γ Δ => decide (prev[i]? = some ⟨ψ :: Γ, Δ⟩)
  | .andR i j φ ψ Γ Δ =>
      decide (prev[i]? = some ⟨Γ, φ :: Δ⟩) && decide (prev[j]? = some ⟨Γ, ψ :: Δ⟩)
  | .orL i j φ ψ Γ Δ =>
      decide (prev[i]? = some ⟨φ :: Γ, Δ⟩) && decide (prev[j]? = some ⟨ψ :: Γ, Δ⟩)
  | .orR1 i φ _ Γ Δ => decide (prev[i]? = some ⟨Γ, φ :: Δ⟩)
  | .orR2 i _ ψ Γ Δ => decide (prev[i]? = some ⟨Γ, ψ :: Δ⟩)
  | .negL i φ Γ Δ => decide (prev[i]? = some ⟨Γ, φ :: Δ⟩)
  | .negR i φ Γ Δ => decide (prev[i]? = some ⟨φ :: Γ, Δ⟩)
  | .cut i j φ Γ Δ =>
      decide (prev[i]? = some ⟨Γ, φ :: Δ⟩) && decide (prev[j]? = some ⟨φ :: Γ, Δ⟩)

/-- Execute a list of `LKStep`s starting from trace `prev`. -/
def lkRun (prev : List ClassicalSequent) : List LKStep → List ClassicalSequent
  | [] => prev
  | s :: ss => lkRun (prev ++ [s.sequent]) ss

/-- Check that every step in `ss` is valid relative to `hyps` and the running trace. -/
def lkStepsValid (hyps : List ClassicalSequent) (prev : List ClassicalSequent) : List LKStep → Bool
  | [] => true
  | s :: ss => s.isValid hyps prev && lkStepsValid hyps (prev ++ [s.sequent]) ss

/-- `lkRun` equals `prev ++ ss.map LKStep.sequent`. -/
theorem lkRun_eq_append_map (prev : List ClassicalSequent) (ss : List LKStep) :
    lkRun prev ss = prev ++ ss.map LKStep.sequent := by
  induction ss generalizing prev with
  | nil => simp [lkRun]
  | cons s ss ih => rw [lkRun, ih, List.map_cons, List.append_assoc, List.singleton_append]

/-- Length of `lkRun prev ss`. -/
theorem lkRun_length (prev : List ClassicalSequent) (ss : List LKStep) :
    (lkRun prev ss).length = prev.length + ss.length := by
  rw [lkRun_eq_append_map, List.length_append, List.length_map]

/-- Append law for `lkRun`. -/
theorem lkRun_append (prev : List ClassicalSequent) (s₁ s₂ : List LKStep) :
    lkRun prev (s₁ ++ s₂) = lkRun (lkRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, lkRun, ih]

/-- Append law for `lkStepsValid`. -/
theorem lkStepsValid_append (hyps prev : List ClassicalSequent) (s₁ s₂ : List LKStep) :
    lkStepsValid hyps prev (s₁ ++ s₂) =
      (lkStepsValid hyps prev s₁ && lkStepsValid hyps (lkRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [lkStepsValid, lkRun]
  | cons s ss ih => simp [lkStepsValid, lkRun, ih, Bool.and_assoc]

/-- DAG proof in the Classical Sequent Calculus (`LK`) of `target` from hypotheses `hyps`. -/
structure LKDeriv (hyps : List ClassicalSequent) (target : ClassicalSequent) where
  steps : List LKStep
  valid : lkStepsValid hyps [] steps = true
  nonempty : steps ≠ []
  last_eq : (lkRun [] steps).getD (steps.length - 1) ⟨[], []⟩ = target

/-- Pure (hypothesis-free) Classical Sequent Calculus (`LK`) proof of `target`. -/
abbrev LKProof (target : ClassicalSequent) := LKDeriv [] target

/-- Line count of an `LKDeriv`. -/
def LKDeriv.lineCount {hyps : List ClassicalSequent} {target : ClassicalSequent}
    (π : LKDeriv hyps target) : Nat :=
  π.steps.length

/-- Total symbol size of an `LKDeriv` (sum of sequent sizes across all lines, plus `1`). -/
def LKDeriv.symbolSize {hyps : List ClassicalSequent} {target : ClassicalSequent}
    (π : LKDeriv hyps target) : Nat :=
  (lkRun [] π.steps).foldl (fun acc S => acc + S.size) 0 + 1

/-- Maximum variable index occurring anywhere in an `LKDeriv` trace (strict upper bound). -/
def LKDeriv.maxVarSucc {hyps : List ClassicalSequent} {target : ClassicalSequent}
    (π : LKDeriv hyps target) : Nat :=
  (lkRun [] π.steps).foldl (fun acc S => max acc S.maxVarSucc) 0

/-- Every line of `π` has `maxVarSucc ≤ π.maxVarSucc`. -/
theorem LKDeriv.line_maxVarSucc_le {hyps : List ClassicalSequent} {target : ClassicalSequent}
    (π : LKDeriv hyps target) {S : ClassicalSequent} (hS : S ∈ lkRun [] π.steps) :
    S.maxVarSucc ≤ π.maxVarSucc := by
  have hgen : ∀ (ls : List ClassicalSequent) (init : Nat),
      S ∈ ls → S.maxVarSucc ≤ ls.foldl (fun acc T => max acc T.maxVarSucc) init := by
    intro ls
    induction ls with
    | nil => intro _ h; cases h
    | cons T rest ih =>
        intro init hm
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hm with rfl | hrest
        · have hge : ∀ (xs : List ClassicalSequent) (a : Nat),
              a ≤ xs.foldl (fun acc U => max acc U.maxVarSucc) a := by
            intro xs
            induction xs with
            | nil => intro a; exact Nat.le_refl a
            | cons u us ihu =>
                intro a
                exact Nat.le_trans (Nat.le_max_left a u.maxVarSucc) (ihu (max a u.maxVarSucc))
          exact Nat.le_trans (Nat.le_max_right init S.maxVarSucc) (hge rest _)
        · exact ih (max init T.maxVarSucc) hrest
  exact hgen (lkRun [] π.steps) 0 hS

/-- Local soundness of a single `LKStep`. -/
theorem lkStep_sound {hyps prev : List ClassicalSequent} {s : LKStep} {α : Nat → Bool}
    (hhyps : ∀ S ∈ hyps, S.eval α = true)
    (hprev : ∀ S ∈ prev, S.eval α = true)
    (hv : s.isValid hyps prev = true) :
    s.sequent.eval α = true := by
  rw [ClassicalSequent.eval_eq_true_iff]
  cases s with
  | hyp S =>
      have hm : S ∈ hyps := of_decide_eq_true hv
      exact (ClassicalSequent.eval_eq_true_iff α S).mp (hhyps S hm)
  | ax φ =>
      intro hall
      exact ⟨φ, List.mem_cons_self, hall φ List.mem_cons_self⟩
  | botL =>
      intro hall
      have hb := hall .bot List.mem_cons_self
      cases hb
  | topR =>
      intro _
      exact ⟨.top, List.mem_cons_self, rfl⟩
  | struct i Γ' Δ' =>
      dsimp only [LKStep.isValid] at hv
      cases hi : prev[i]? with
      | none => rw [hi] at hv; cases hv
      | some S =>
          rw [hi, Bool.and_eq_true, listSubset_eq_true_iff, listSubset_eq_true_iff] at hv
          intro hall
          have hS := (ClassicalSequent.eval_eq_true_iff α S).mp (hprev S (List.mem_of_getElem? hi))
          obtain ⟨ψ, hψ, hev⟩ := hS (fun φ hφ => hall φ (hv.1 φ hφ))
          exact ⟨ψ, hv.2 ψ hψ, hev⟩
  | andL1 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hv
      have hS := (ClassicalSequent.eval_eq_true_iff α ⟨φ :: Γ, Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hi))
      intro hall
      have hand := hall (.and φ ψ) List.mem_cons_self
      simp only [ClassicalForm.eval, Bool.and_eq_true] at hand
      exact hS (fun χ hχ => (List.mem_cons.mp hχ).elim (fun h => h ▸ hand.1)
        (fun h => hall χ (List.mem_cons_of_mem _ h)))
  | andL2 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨ψ :: Γ, Δ⟩ := of_decide_eq_true hv
      have hS := (ClassicalSequent.eval_eq_true_iff α ⟨ψ :: Γ, Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hi))
      intro hall
      have hand := hall (.and φ ψ) List.mem_cons_self
      simp only [ClassicalForm.eval, Bool.and_eq_true] at hand
      exact hS (fun χ hχ => (List.mem_cons.mp hχ).elim (fun h => h ▸ hand.2)
        (fun h => hall χ (List.mem_cons_of_mem _ h)))
  | andR i j φ ψ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 := (ClassicalSequent.eval_eq_true_iff α ⟨Γ, φ :: Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hv.1))
      have h2 := (ClassicalSequent.eval_eq_true_iff α ⟨Γ, ψ :: Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hv.2))
      intro hall
      obtain ⟨χ₁, hχ₁, hev₁⟩ := h1 hall
      rcases List.mem_cons.mp hχ₁ with hχ₁_eq | hΔ₁
      · obtain ⟨χ₂, hχ₂, hev₂⟩ := h2 hall
        rcases List.mem_cons.mp hχ₂ with hχ₂_eq | hΔ₂
        · rw [hχ₁_eq] at hev₁
          rw [hχ₂_eq] at hev₂
          exact ⟨.and φ ψ, List.mem_cons_self, by simp [ClassicalForm.eval, hev₁, hev₂]⟩
        · exact ⟨χ₂, List.mem_cons_of_mem _ hΔ₂, hev₂⟩
      · exact ⟨χ₁, List.mem_cons_of_mem _ hΔ₁, hev₁⟩
  | orL i j φ ψ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 := (ClassicalSequent.eval_eq_true_iff α ⟨φ :: Γ, Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hv.1))
      have h2 := (ClassicalSequent.eval_eq_true_iff α ⟨ψ :: Γ, Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hv.2))
      intro hall
      have hor := hall (.or φ ψ) List.mem_cons_self
      simp only [ClassicalForm.eval, Bool.or_eq_true] at hor
      rcases hor with hφ | hψ
      · exact h1 (fun χ hχ => (List.mem_cons.mp hχ).elim (fun h => h ▸ hφ)
          (fun h => hall χ (List.mem_cons_of_mem _ h)))
      · exact h2 (fun χ hχ => (List.mem_cons.mp hχ).elim (fun h => h ▸ hψ)
          (fun h => hall χ (List.mem_cons_of_mem _ h)))
  | orR1 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hv
      have hS := (ClassicalSequent.eval_eq_true_iff α ⟨Γ, φ :: Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hi))
      intro hall
      obtain ⟨χ, hχ, hev⟩ := hS hall
      rcases List.mem_cons.mp hχ with hχ_eq | hΔ
      · rw [hχ_eq] at hev
        exact ⟨.or φ ψ, List.mem_cons_self, by simp [ClassicalForm.eval, hev]⟩
      · exact ⟨χ, List.mem_cons_of_mem _ hΔ, hev⟩
  | orR2 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, ψ :: Δ⟩ := of_decide_eq_true hv
      have hS := (ClassicalSequent.eval_eq_true_iff α ⟨Γ, ψ :: Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hi))
      intro hall
      obtain ⟨χ, hχ, hev⟩ := hS hall
      rcases List.mem_cons.mp hχ with hχ_eq | hΔ
      · rw [hχ_eq] at hev
        exact ⟨.or φ ψ, List.mem_cons_self, by simp [ClassicalForm.eval, hev]⟩
      · exact ⟨χ, List.mem_cons_of_mem _ hΔ, hev⟩
  | negL i φ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hv
      have hS := (ClassicalSequent.eval_eq_true_iff α ⟨Γ, φ :: Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hi))
      intro hall
      have hneg := hall (.neg φ) List.mem_cons_self
      simp only [ClassicalForm.eval, Bool.not_eq_true'] at hneg
      obtain ⟨χ, hχ, hev⟩ := hS (fun ψ hψ => hall ψ (List.mem_cons_of_mem _ hψ))
      rcases List.mem_cons.mp hχ with rfl | hΔ
      · rw [hneg] at hev; cases hev
      · exact ⟨χ, hΔ, hev⟩
  | negR i φ Γ Δ =>
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hv
      have hS := (ClassicalSequent.eval_eq_true_iff α ⟨φ :: Γ, Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hi))
      intro hall
      cases hφ : φ.eval α with
      | false =>
          exact ⟨.neg φ, List.mem_cons_self, by simp [ClassicalForm.eval, hφ]⟩
      | true =>
          obtain ⟨χ, hχ, hev⟩ := hS (fun ψ hψ =>
            (List.mem_cons.mp hψ).elim (fun h => h ▸ hφ) (fun h => hall ψ h))
          exact ⟨χ, List.mem_cons_of_mem _ hχ, hev⟩
  | cut i j φ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 := (ClassicalSequent.eval_eq_true_iff α ⟨Γ, φ :: Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hv.1))
      have h2 := (ClassicalSequent.eval_eq_true_iff α ⟨φ :: Γ, Δ⟩).mp
        (hprev _ (List.mem_of_getElem? hv.2))
      intro hall
      obtain ⟨χ, hχ, hev⟩ := h1 hall
      rcases List.mem_cons.mp hχ with rfl | hΔ
      · exact h2 (fun ψ hψ => (List.mem_cons.mp hψ).elim (fun h => h ▸ hev) (fun h => hall ψ h))
      · exact ⟨χ, hΔ, hev⟩

private theorem lkSteps_sound_inv (hyps : List ClassicalSequent) (steps : List LKStep)
    (α : Nat → Bool) (hhyps : ∀ S ∈ hyps, S.eval α = true) :
    ∀ prev : List ClassicalSequent,
      lkStepsValid hyps prev steps = true →
      (∀ S ∈ prev, S.eval α = true) →
      ∀ S ∈ lkRun prev steps, S.eval α = true := by
  induction steps with
  | nil => intro prev _ hprev S hS; exact hprev S hS
  | cons s ss ih =>
      intro prev hv hprev S hS
      simp only [lkStepsValid, Bool.and_eq_true] at hv
      apply ih (prev ++ [s.sequent]) hv.2
      · intro T hT
        rcases List.mem_append.mp hT with h1 | h2
        · exact hprev T h1
        · obtain rfl := List.mem_singleton.mp h2
          exact lkStep_sound hhyps hprev hv.1
      · exact hS

/-- **Soundness of `LKDeriv` (`[propext, Quot.sound]`):** every assignment satisfying all
hypotheses in `hyps` satisfies `target`. -/
theorem lkDeriv_sound {hyps : List ClassicalSequent} {target : ClassicalSequent}
    (π : LKDeriv hyps target) (α : Nat → Bool) (hhyps : ∀ S ∈ hyps, S.eval α = true) :
    target.eval α = true := by
  have hall := lkSteps_sound_inv hyps π.steps α hhyps [] π.valid (fun _ h => nomatch h)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (lkRun [] π.steps).length := by
    rw [lkRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hmem : (lkRun [] π.steps).getD (π.steps.length - 1) ⟨[], []⟩ ∈ lkRun [] π.steps := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  rw [π.last_eq] at hmem
  exact hall target hmem

/-- **Soundness of pure `LK` (`lk_sound`, `[propext, Quot.sound]`):** every `LKProof S`
certifies that `S` holds under every Boolean assignment. -/
theorem lk_sound {S : ClassicalSequent} (π : LKProof S) (α : Nat → Bool) :
    S.eval α = true :=
  lkDeriv_sound π α (fun _ h => nomatch h)

/-! ### Incremental `LK` Builder (`LKBuilder`) -/

/-- Validated incremental DAG proof builder for `LKDeriv hyps`. -/
structure LKBuilder (hyps : List ClassicalSequent) where
  steps : List LKStep
  valid : lkStepsValid hyps [] steps = true

namespace LKBuilder

/-- Derived sequent trace of an `LKBuilder`. -/
def trace {hyps : List ClassicalSequent} (b : LKBuilder hyps) : List ClassicalSequent :=
  lkRun [] b.steps

/-- Length of `b.trace` equals `b.steps.length`. -/
@[simp] theorem trace_length {hyps : List ClassicalSequent} (b : LKBuilder hyps) :
    b.trace.length = b.steps.length := by
  simp [trace, lkRun_length]

/-- Empty `LKBuilder`. -/
def empty (hyps : List ClassicalSequent) : LKBuilder hyps :=
  ⟨[], rfl⟩

/-- Append one valid `LKStep` to `b`. -/
def push {hyps : List ClassicalSequent} (b : LKBuilder hyps) (s : LKStep)
    (hv : s.isValid hyps b.trace = true) : LKBuilder hyps where
  steps := b.steps ++ [s]
  valid := by
    rw [lkStepsValid_append, b.valid]
    simp [lkStepsValid, trace] at hv ⊢
    exact hv

/-- Pushing a step increments `steps.length` by `1`. -/
@[simp] theorem push_length {hyps : List ClassicalSequent} (b : LKBuilder hyps) (s : LKStep)
    (hv : s.isValid hyps b.trace = true) :
    (b.push s hv).steps.length = b.steps.length + 1 := by
  simp [push]

/-- Pushing a step appends `s.sequent` to `b.trace`. -/
theorem push_trace {hyps : List ClassicalSequent} (b : LKBuilder hyps) (s : LKStep)
    (hv : s.isValid hyps b.trace = true) :
    (b.push s hv).trace = b.trace ++ [s.sequent] := by
  simp [push, trace, lkRun_append, lkRun]

/-- Lookup of an existing index `< b.steps.length` is preserved after `push`. -/
theorem push_getElem?_old {hyps : List ClassicalSequent} (b : LKBuilder hyps) (s : LKStep)
    (hv : s.isValid hyps b.trace = true) {k : Nat} (hk : k < b.steps.length) :
    (b.push s hv).trace[k]? = b.trace[k]? := by
  rw [push_trace, List.getElem?_append_left (by rw [trace_length]; exact hk)]

/-- Lookup at index `b.steps.length` returns `some s.sequent`. -/
theorem push_getElem?_new {hyps : List ClassicalSequent} (b : LKBuilder hyps) (s : LKStep)
    (hv : s.isValid hyps b.trace = true) :
    (b.push s hv).trace[b.steps.length]? = some s.sequent := by
  rw [push_trace, ← b.trace_length]
  simp

/-- Extract an `LKDeriv hyps target` from a builder whose last derived line is `target`. -/
def finish {hyps : List ClassicalSequent} (b : LKBuilder hyps) {target : ClassicalSequent}
    (hne : b.steps ≠ []) (hlast : b.trace[b.steps.length - 1]? = some target) :
    LKDeriv hyps target where
  steps := b.steps
  valid := b.valid
  nonempty := hne
  last_eq := by
    dsimp only [trace] at hlast
    rw [List.getD_eq_getElem?_getD, hlast]
    rfl

end LKBuilder

/-! ### Exact Embedding `MLK ≤_p LK` (Zero Overhead) -/

/-- Embed an `MLKStep` faithfully into an `LKStep` via `MonoForm.toClassical`. -/
def MLKStep.toLK : MLKStep → LKStep
  | .hyp S => .hyp S.toClassical
  | .ax φ => .ax φ.toClassical
  | .botL => .botL
  | .topR => .topR
  | .struct i Γ' Δ' => .struct i (Γ'.map MonoForm.toClassical) (Δ'.map MonoForm.toClassical)
  | .andL1 i φ ψ Γ Δ =>
      .andL1 i φ.toClassical ψ.toClassical (Γ.map MonoForm.toClassical) (Δ.map MonoForm.toClassical)
  | .andL2 i φ ψ Γ Δ =>
      .andL2 i φ.toClassical ψ.toClassical (Γ.map MonoForm.toClassical) (Δ.map MonoForm.toClassical)
  | .andR i j φ ψ Γ Δ =>
      .andR i j φ.toClassical ψ.toClassical (Γ.map MonoForm.toClassical) (Δ.map MonoForm.toClassical)
  | .orL i j φ ψ Γ Δ =>
      .orL i j φ.toClassical ψ.toClassical (Γ.map MonoForm.toClassical) (Δ.map MonoForm.toClassical)
  | .orR1 i φ ψ Γ Δ =>
      .orR1 i φ.toClassical ψ.toClassical (Γ.map MonoForm.toClassical) (Δ.map MonoForm.toClassical)
  | .orR2 i φ ψ Γ Δ =>
      .orR2 i φ.toClassical ψ.toClassical (Γ.map MonoForm.toClassical) (Δ.map MonoForm.toClassical)
  | .cut i j φ Γ Δ =>
      .cut i j φ.toClassical (Γ.map MonoForm.toClassical) (Δ.map MonoForm.toClassical)

/-- `MLKStep.toLK` commutes with `sequent`. -/
@[simp] theorem MLKStep.toLK_sequent (s : MLKStep) :
    s.toLK.sequent = s.sequent.toClassical := by
  cases s <;> rfl

private theorem listSubset_map_toClassical (xs ys : List MonoForm)
    (h : listSubset xs ys = true) :
    listSubset (xs.map MonoForm.toClassical) (ys.map MonoForm.toClassical) = true := by
  rw [listSubset_eq_true_iff] at h ⊢
  intro c hc
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc
  exact List.mem_map_of_mem (h m hm)

/-- `MLKStep.toLK` preserves step validity. -/
theorem MLKStep.toLK_valid (hyps prev : List MonoSequent) (s : MLKStep)
    (hv : s.isValid hyps prev = true) :
    s.toLK.isValid (hyps.map MonoSequent.toClassical) (prev.map MonoSequent.toClassical) = true := by
  cases s with
  | hyp S =>
      have hm : S ∈ hyps := of_decide_eq_true hv
      exact decide_eq_true (List.mem_map_of_mem hm)
  | ax _ | botL | topR => rfl
  | struct i Γ' Δ' =>
      dsimp only [MLKStep.isValid] at hv
      dsimp only [MLKStep.toLK, LKStep.isValid]
      rw [List.getElem?_map]
      cases hi : prev[i]? with
      | none => rw [hi] at hv; cases hv
      | some S =>
          rw [hi, Bool.and_eq_true] at hv
          simp only [Option.map_some, Bool.and_eq_true]
          exact ⟨listSubset_map_toClassical _ _ hv.1, listSubset_map_toClassical _ _ hv.2⟩
  | andL1 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hv
      simp [MLKStep.toLK, LKStep.isValid, List.getElem?_map, hi, MonoSequent.toClassical]
  | andL2 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨ψ :: Γ, Δ⟩ := of_decide_eq_true hv
      simp [MLKStep.toLK, LKStep.isValid, List.getElem?_map, hi, MonoSequent.toClassical]
  | andR i j φ ψ Γ Δ =>
      simp only [MLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp [MLKStep.toLK, LKStep.isValid, List.getElem?_map, hv.1, hv.2, MonoSequent.toClassical]
  | orL i j φ ψ Γ Δ =>
      simp only [MLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp [MLKStep.toLK, LKStep.isValid, List.getElem?_map, hv.1, hv.2, MonoSequent.toClassical]
  | orR1 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hv
      simp [MLKStep.toLK, LKStep.isValid, List.getElem?_map, hi, MonoSequent.toClassical]
  | orR2 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, ψ :: Δ⟩ := of_decide_eq_true hv
      simp [MLKStep.toLK, LKStep.isValid, List.getElem?_map, hi, MonoSequent.toClassical]
  | cut i j φ Γ Δ =>
      simp only [MLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp [MLKStep.toLK, LKStep.isValid, List.getElem?_map, hv.1, hv.2, MonoSequent.toClassical]

private theorem lkRun_map_toLK (prev : List MonoSequent) (ss : List MLKStep) :
    lkRun (prev.map MonoSequent.toClassical) (ss.map MLKStep.toLK) =
      (mlkRun prev ss).map MonoSequent.toClassical := by
  rw [lkRun_eq_append_map, mlkRun_eq_append_map, List.map_append, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  exact s.toLK_sequent

private theorem lkStepsValid_map_toLK (hyps prev : List MonoSequent) (ss : List MLKStep)
    (hv : mlkStepsValid hyps prev ss = true) :
    lkStepsValid (hyps.map MonoSequent.toClassical) (prev.map MonoSequent.toClassical)
      (ss.map MLKStep.toLK) = true := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      simp only [mlkStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, lkStepsValid, Bool.and_eq_true]
      refine ⟨MLKStep.toLK_valid hyps prev s hv.1, ?_⟩
      have hmap : prev.map MonoSequent.toClassical ++ [s.toLK.sequent] =
          (prev ++ [s.sequent]).map MonoSequent.toClassical := by
        simp [MLKStep.toLK_sequent]
      rw [hmap]
      exact ih (prev ++ [s.sequent]) hv.2

/-- **Exact embedding `MLK ≤_p LK`:** every `MLKDeriv hyps target` translates into an
`LKDeriv (hyps.map toClassical) target.toClassical` with identical line count and symbol size. -/
def mlkDeriv_to_lk {hyps : List MonoSequent} {target : MonoSequent}
    (π : MLKDeriv hyps target) :
    LKDeriv (hyps.map MonoSequent.toClassical) target.toClassical where
  steps := π.steps.map MLKStep.toLK
  valid := lkStepsValid_map_toLK hyps [] π.steps π.valid
  nonempty := by
    intro h
    exact π.nonempty (List.map_eq_nil_iff.mp h)
  last_eq := by
    have hrun := lkRun_map_toLK [] π.steps
    simp only [List.map_nil] at hrun
    rw [hrun, List.length_map]
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt : π.steps.length - 1 < (mlkRun [] π.steps).length := by
      rw [mlkRun_length, List.length_nil, Nat.zero_add]
      exact Nat.sub_lt hpos Nat.one_pos
    have hlast := π.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hlast
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
    simp [hlast]

/-- `mlkDeriv_to_lk` preserves line count identically. -/
@[simp] theorem mlkDeriv_to_lk_lineCount {hyps : List MonoSequent} {target : MonoSequent}
    (π : MLKDeriv hyps target) : (mlkDeriv_to_lk π).lineCount = π.lineCount := by
  simp [mlkDeriv_to_lk, LKDeriv.lineCount, MLKDeriv.lineCount]

/-- `mlkDeriv_to_lk` preserves symbol size identically. -/
@[simp] theorem mlkDeriv_to_lk_symbolSize {hyps : List MonoSequent} {target : MonoSequent}
    (π : MLKDeriv hyps target) : (mlkDeriv_to_lk π).symbolSize = π.symbolSize := by
  have hrun := lkRun_map_toLK [] π.steps
  simp only [List.map_nil] at hrun
  dsimp only [mlkDeriv_to_lk, LKDeriv.symbolSize, MLKDeriv.symbolSize]
  rw [hrun]
  have hfold : ∀ (ls : List MonoSequent) (init : Nat),
      (ls.map MonoSequent.toClassical).foldl (fun acc S => acc + S.size) init =
        ls.foldl (fun acc S => acc + S.size) init := by
    intro ls
    induction ls with
    | nil => intro init; rfl
    | cons S rest ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons, ClassicalSequent.size_toClassical]
        exact ih _
  rw [hfold]

/-- **Exact embedding of pure `MLK` into pure `LK`:** preserves line count and symbol size. -/
theorem mlk_embeds_in_lk {S : MonoSequent} (π : MLKProof S) :
    ∃ π' : LKProof S.toClassical,
      π'.lineCount = π.lineCount ∧ π'.symbolSize = π.symbolSize :=
  ⟨mlkDeriv_to_lk π, mlkDeriv_to_lk_lineCount π, mlkDeriv_to_lk_symbolSize π⟩

/-! ## Section 5: Monotone Extended Frege (`MEF`) & Classical Extended Sequent Calculus (`EFSeq`) -/

/-- Acyclic sequential freshness check for monotone extension definitions `defs` starting at
variable `base`: definition `j` (introducing `e_{base+j} ↔ defs[j]`) may only use variables
strictly below `base + j`. -/
def monoExtValid : Nat → List MonoForm → Prop
  | _, [] => True
  | base, D :: rest => D.maxVarSucc ≤ base ∧ monoExtValid (base + 1) rest

/-- Defining monotone sequents for extension definitions `defs` starting at `base`: each
definition `e_{base+j} ↔ D_j` contributes the two monotone sequents `e_{base+j} ⊢ D_j` and
`D_j ⊢ e_{base+j}`. -/
def monoExtHyps : Nat → List MonoForm → List MonoSequent
  | _, [] => []
  | base, D :: rest =>
      ⟨[.var base], [D]⟩ :: ⟨[D], [.var base]⟩ :: monoExtHyps (base + 1) rest

/-- Total symbol size of all defining sequents in `monoExtHyps base defs`. -/
def monoExtSize : Nat → List MonoForm → Nat
  | _, [] => 0
  | base, D :: rest => (D.size + 2) * 2 + monoExtSize (base + 1) rest

/-- Splitting `monoExtValid` across list append. -/
theorem monoExtValid_append (base : Nat) (d₁ d₂ : List MonoForm) :
    monoExtValid base (d₁ ++ d₂) ↔
      monoExtValid base d₁ ∧ monoExtValid (base + d₁.length) d₂ := by
  induction d₁ generalizing base with
  | nil => simp [monoExtValid]
  | cons D rest ih =>
      simp only [List.cons_append, monoExtValid, ih, List.length_cons]
      have h : base + 1 + rest.length = base + (rest.length + 1) := by omega
      rw [h, and_assoc]

/-- Splitting `monoExtHyps` across list append. -/
theorem monoExtHyps_append (base : Nat) (d₁ d₂ : List MonoForm) :
    monoExtHyps base (d₁ ++ d₂) =
      monoExtHyps base d₁ ++ monoExtHyps (base + d₁.length) d₂ := by
  induction d₁ generalizing base with
  | nil => simp [monoExtHyps]
  | cons D rest ih =>
      simp only [List.cons_append, monoExtHyps, ih, List.length_cons]
      have h : base + 1 + rest.length = base + (rest.length + 1) := by omega
      rw [h]

/-- Forward extension sequent `e_{base+j} ⊢ defs[j]` belongs to `monoExtHyps base defs`. -/
theorem mem_monoExtHyps_fwd (base : Nat) (defs : List MonoForm) (j : Nat) (hj : j < defs.length) :
    (⟨[.var (base + j)], [defs[j]]⟩ : MonoSequent) ∈ monoExtHyps base defs := by
  induction defs generalizing base j with
  | nil => cases hj
  | cons D rest ih =>
      cases j with
      | zero => simp [monoExtHyps]
      | succ j' =>
          have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
          have hm := ih (base + 1) j' hj'
          have hidx : base + 1 + j' = base + (j' + 1) := by omega
          rw [hidx] at hm
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

/-- Backward extension sequent `defs[j] ⊢ e_{base+j}` belongs to `monoExtHyps base defs`. -/
theorem mem_monoExtHyps_bwd (base : Nat) (defs : List MonoForm) (j : Nat) (hj : j < defs.length) :
    (⟨[defs[j]], [.var (base + j)]⟩ : MonoSequent) ∈ monoExtHyps base defs := by
  induction defs generalizing base j with
  | nil => cases hj
  | cons D rest ih =>
      cases j with
      | zero => simp [monoExtHyps]
      | succ j' =>
          have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
          have hm := ih (base + 1) j' hj'
          have hidx : base + 1 + j' = base + (j' + 1) := by omega
          rw [hidx] at hm
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

/-- Constructive extension of assignment `α` evaluating monotone extension definitions sequentially. -/
def monoExtEval : Nat → List MonoForm → (Nat → Bool) → (Nat → Bool)
  | _, [], α => α
  | base, D :: rest, α =>
      monoExtEval (base + 1) rest (fun v => if v = base then D.eval α else α v)

/-- `monoExtEval` preserves `α` on every base variable `< base`. -/
theorem monoExtEval_lt (base : Nat) (defs : List MonoForm) (α : Nat → Bool) {v : Nat}
    (hv : v < base) : monoExtEval base defs α v = α v := by
  induction defs generalizing base α with
  | nil => rfl
  | cons D rest ih =>
      dsimp only [monoExtEval]
      rw [ih (base + 1) _ (by omega)]
      have hne : v ≠ base := by omega
      simp [hne]

/-- `monoExtEval` satisfies every defining sequent in `monoExtHyps base defs`. -/
theorem monoExtEval_satisfies (base : Nat) (defs : List MonoForm) (α : Nat → Bool)
    (hv : monoExtValid base defs) :
    ∀ S ∈ monoExtHyps base defs, S.eval (monoExtEval base defs α) = true := by
  induction defs generalizing base α with
  | nil => intro _ hm; cases hm
  | cons D rest ih =>
      rcases hv with ⟨hD, hrest⟩
      intro S hm
      set α₁ : Nat → Bool := fun v => if v = base then D.eval α else α v
      set α' : Nat → Bool := monoExtEval (base + 1) rest α₁
      have hvar : α' base = D.eval α := by
        dsimp only [α']
        rw [monoExtEval_lt (base + 1) rest α₁ (by omega)]
        simp [α₁]
      have hDeval : D.eval α' = D.eval α := by
        apply MonoForm.eval_congr_lt
        intro v hvlt
        dsimp only [α']
        rw [monoExtEval_lt (base + 1) rest α₁ (by omega)]
        have hne : v ≠ base := by omega
        simp [α₁, hne]
      simp only [monoExtHyps, List.mem_cons] at hm
      rcases hm with rfl | rfl | hmem
      · rw [MonoSequent.eval_eq_true_iff]
        intro hall
        have h0 : α' base = true := hall (.var base) List.mem_cons_self
        refine ⟨D, List.mem_cons_self, ?_⟩
        change D.eval α' = true
        rw [hDeval, ← hvar]
        exact h0
      · rw [MonoSequent.eval_eq_true_iff]
        intro hall
        have h0 : D.eval α' = true := hall D List.mem_cons_self
        refine ⟨.var base, List.mem_cons_self, ?_⟩
        change α' base = true
        rw [hvar, ← hDeval]
        exact h0
      · exact ih (base + 1) α₁ hrest S hmem

/-- **Monotone Extended Frege (`MEF`) proof** of a monotone sequent `target`: introduces acyclic
monotone extension variables `e_{base+j} ↔ defs[j]` (where `target` uses only variables `< base`)
and derives `target` in `MLK` from the defining sequents. -/
structure MEFProof (target : MonoSequent) where
  base : Nat
  defs : List MonoForm
  target_lt : target.maxVarSucc ≤ base
  extValid : monoExtValid base defs
  proof : MLKDeriv (monoExtHyps base defs) target

/-- Total line count of an `MEFProof` (`defs.length + proof.lineCount`). -/
def MEFProof.lineCount {target : MonoSequent} (π : MEFProof target) : Nat :=
  π.defs.length + π.proof.lineCount

/-- Total symbol size of an `MEFProof` (extension definition sizes plus `MLK` body symbol size). -/
def MEFProof.symbolSize {target : MonoSequent} (π : MEFProof target) : Nat :=
  monoExtSize π.base π.defs + π.proof.symbolSize

/-- **Soundness of Monotone Extended Frege (`mef_sound`, `[propext, Quot.sound]`):** every
`MEFProof target` certifies that `target` holds under every Boolean assignment. -/
theorem mef_sound {target : MonoSequent} (π : MEFProof target) (α : Nat → Bool) :
    target.eval α = true := by
  let α' := monoExtEval π.base π.defs α
  have hsat := monoExtEval_satisfies π.base π.defs α π.extValid
  have ht' : target.eval α' = true := mlkDeriv_sound π.proof α' hsat
  have hcongr : target.eval α' = target.eval α :=
    MonoSequent.eval_congr_lt target fun v hv =>
      monoExtEval_lt π.base π.defs α (Nat.lt_of_lt_of_le hv π.target_lt)
  rwa [← hcongr]

/-- **Exact embedding `MLK ≤_p MEF`:** every pure `MLKProof S` is an `MEFProof S` with zero
extension definitions and identical line count and symbol size. -/
def mlkProof_to_mef {S : MonoSequent} (π : MLKProof S) : MEFProof S where
  base := S.maxVarSucc
  defs := []
  target_lt := Nat.le_refl _
  extValid := trivial
  proof := π

/-- `mlkProof_to_mef` preserves line count and symbol size identically. -/
theorem mlk_embeds_in_mef {S : MonoSequent} (π : MLKProof S) :
    ∃ π' : MEFProof S, π'.lineCount = π.lineCount ∧ π'.symbolSize = π.symbolSize :=
  ⟨mlkProof_to_mef π,
    by simp [mlkProof_to_mef, MEFProof.lineCount]; rfl,
    by simp [mlkProof_to_mef, MEFProof.symbolSize, monoExtSize]; rfl⟩

/-! ### Classical Extended Sequent Calculus (`EFSeqProof`) -/

/-- Acyclic sequential freshness check for classical extension definitions `defs` starting at `base`. -/
def classicalExtValid : Nat → List ClassicalForm → Prop
  | _, [] => True
  | base, D :: rest => D.maxVarSucc ≤ base ∧ classicalExtValid (base + 1) rest

/-- Defining classical sequents for extension definitions `defs` starting at `base`. -/
def classicalExtHyps : Nat → List ClassicalForm → List ClassicalSequent
  | _, [] => []
  | base, D :: rest =>
      ⟨[.var base], [D]⟩ :: ⟨[D], [.var base]⟩ :: classicalExtHyps (base + 1) rest

/-- Total symbol size of all defining sequents in `classicalExtHyps base defs`. -/
def classicalExtSize : Nat → List ClassicalForm → Nat
  | _, [] => 0
  | base, D :: rest => (D.size + 2) * 2 + classicalExtSize (base + 1) rest

/-- Constructive extension of assignment `α` evaluating classical extension definitions sequentially. -/
def classicalExtEval : Nat → List ClassicalForm → (Nat → Bool) → (Nat → Bool)
  | _, [], α => α
  | base, D :: rest, α =>
      classicalExtEval (base + 1) rest (fun v => if v = base then D.eval α else α v)

/-- `classicalExtEval` preserves `α` on every variable `< base`. -/
theorem classicalExtEval_lt (base : Nat) (defs : List ClassicalForm) (α : Nat → Bool) {v : Nat}
    (hv : v < base) : classicalExtEval base defs α v = α v := by
  induction defs generalizing base α with
  | nil => rfl
  | cons D rest ih =>
      dsimp only [classicalExtEval]
      rw [ih (base + 1) _ (by omega)]
      have hne : v ≠ base := by omega
      simp [hne]

/-- `classicalExtEval` satisfies every defining sequent in `classicalExtHyps base defs`. -/
theorem classicalExtEval_satisfies (base : Nat) (defs : List ClassicalForm) (α : Nat → Bool)
    (hv : classicalExtValid base defs) :
    ∀ S ∈ classicalExtHyps base defs, S.eval (classicalExtEval base defs α) = true := by
  induction defs generalizing base α with
  | nil => intro _ hm; cases hm
  | cons D rest ih =>
      rcases hv with ⟨hD, hrest⟩
      intro S hm
      set α₁ : Nat → Bool := fun v => if v = base then D.eval α else α v
      set α' : Nat → Bool := classicalExtEval (base + 1) rest α₁
      have hvar : α' base = D.eval α := by
        dsimp only [α']
        rw [classicalExtEval_lt (base + 1) rest α₁ (by omega)]
        simp [α₁]
      have hDeval : D.eval α' = D.eval α := by
        apply ClassicalForm.eval_congr_lt
        intro v hvlt
        dsimp only [α']
        rw [classicalExtEval_lt (base + 1) rest α₁ (by omega)]
        have hne : v ≠ base := by omega
        simp [α₁, hne]
      simp only [classicalExtHyps, List.mem_cons] at hm
      rcases hm with rfl | rfl | hmem
      · rw [ClassicalSequent.eval_eq_true_iff]
        intro hall
        have h0 : α' base = true := hall (.var base) List.mem_cons_self
        refine ⟨D, List.mem_cons_self, ?_⟩
        change D.eval α' = true
        rw [hDeval, ← hvar]
        exact h0
      · rw [ClassicalSequent.eval_eq_true_iff]
        intro hall
        have h0 : D.eval α' = true := hall D List.mem_cons_self
        refine ⟨.var base, List.mem_cons_self, ?_⟩
        change α' base = true
        rw [hvar, ← hDeval]
        exact h0
      · exact ih (base + 1) α₁ hrest S hmem

/-- **Classical Extended Sequent Calculus (`EFSeqProof`, Extended `LK`)** of a classical sequent
`target`: acyclic extension definitions `e_{base+j} ↔ defs[j]` over `ClassicalForm` plus an `LK`
derivation of `target`. -/
structure EFSeqProof (target : ClassicalSequent) where
  base : Nat
  defs : List ClassicalForm
  target_lt : target.maxVarSucc ≤ base
  extValid : classicalExtValid base defs
  proof : LKDeriv (classicalExtHyps base defs) target

/-- Total line count of an `EFSeqProof`. -/
def EFSeqProof.lineCount {target : ClassicalSequent} (π : EFSeqProof target) : Nat :=
  π.defs.length + π.proof.lineCount

/-- Total symbol size of an `EFSeqProof`. -/
def EFSeqProof.symbolSize {target : ClassicalSequent} (π : EFSeqProof target) : Nat :=
  classicalExtSize π.base π.defs + π.proof.symbolSize

/-- **Soundness of `EFSeqProof` (`efSeq_sound`, `[propext, Quot.sound]`):** every `EFSeqProof`
certifies that `target` holds under every Boolean assignment. -/
theorem efSeq_sound {target : ClassicalSequent} (π : EFSeqProof target) (α : Nat → Bool) :
    target.eval α = true := by
  let α' := classicalExtEval π.base π.defs α
  have hsat := classicalExtEval_satisfies π.base π.defs α π.extValid
  have ht' : target.eval α' = true := lkDeriv_sound π.proof α' hsat
  have hcongr : target.eval α' = target.eval α :=
    ClassicalSequent.eval_congr_lt target fun v hv =>
      classicalExtEval_lt π.base π.defs α (Nat.lt_of_lt_of_le hv π.target_lt)
  rwa [← hcongr]

/-- **Exact embedding `LK ≤_p EFSeq`:** every pure `LKProof` embeds into `EFSeqProof` with zero
extension definitions and identical size. -/
def lkProof_to_efSeq {S : ClassicalSequent} (π : LKProof S) : EFSeqProof S where
  base := S.maxVarSucc
  defs := []
  target_lt := Nat.le_refl _
  extValid := trivial
  proof := π

private theorem classicalExtValid_map_toClassical (base : Nat) (defs : List MonoForm)
    (hv : monoExtValid base defs) :
    classicalExtValid base (defs.map MonoForm.toClassical) := by
  induction defs generalizing base with
  | nil => trivial
  | cons D rest ih =>
      rcases hv with ⟨hD, hrest⟩
      exact ⟨by simpa using hD, ih (base + 1) hrest⟩

private theorem classicalExtHyps_map_toClassical (base : Nat) (defs : List MonoForm) :
    classicalExtHyps base (defs.map MonoForm.toClassical) =
      (monoExtHyps base defs).map MonoSequent.toClassical := by
  induction defs generalizing base with
  | nil => rfl
  | cons D rest ih =>
      simp [classicalExtHyps, monoExtHyps, MonoSequent.toClassical, MonoForm.toClassical, ih]

private theorem classicalExtSize_map_toClassical (base : Nat) (defs : List MonoForm) :
    classicalExtSize base (defs.map MonoForm.toClassical) = monoExtSize base defs := by
  induction defs generalizing base with
  | nil => rfl
  | cons D rest ih => simp [classicalExtSize, monoExtSize, ih]

/-- Transport an `LKDeriv` across an equality of hypothesis lists without changing steps. -/
def LKDeriv.castHyps {h₁ h₂ : List ClassicalSequent} {target : ClassicalSequent}
    (heq : h₁ = h₂) (d : LKDeriv h₁ target) : LKDeriv h₂ target where
  steps := d.steps
  valid := heq ▸ d.valid
  nonempty := d.nonempty
  last_eq := d.last_eq

/-- **Exact embedding `MEF ≤_p EFSeq`:** every `MEFProof S` embeds faithfully into
`EFSeqProof S.toClassical` with identical line count and symbol size. -/
def mefProof_to_efSeq {S : MonoSequent} (π : MEFProof S) : EFSeqProof S.toClassical where
  base := π.base
  defs := π.defs.map MonoForm.toClassical
  target_lt := by rw [ClassicalSequent.maxVarSucc_toClassical]; exact π.target_lt
  extValid := classicalExtValid_map_toClassical π.base π.defs π.extValid
  proof := (mlkDeriv_to_lk π.proof).castHyps (classicalExtHyps_map_toClassical π.base π.defs).symm

/-- `mefProof_to_efSeq` preserves line count and symbol size identically. -/
theorem mef_embeds_in_efSeq {S : MonoSequent} (π : MEFProof S) :
    ∃ π' : EFSeqProof S.toClassical,
      π'.lineCount = π.lineCount ∧ π'.symbolSize = π.symbolSize :=
  ⟨mefProof_to_efSeq π,
    by
      dsimp only [mefProof_to_efSeq, EFSeqProof.lineCount, MEFProof.lineCount,
        LKDeriv.castHyps, LKDeriv.lineCount]
      rw [List.length_map]
      exact congrArg (π.defs.length + ·) (mlkDeriv_to_lk_lineCount π.proof),
    by
      dsimp only [mefProof_to_efSeq, EFSeqProof.symbolSize, MEFProof.symbolSize,
        LKDeriv.castHyps, LKDeriv.symbolSize]
      rw [classicalExtSize_map_toClassical]
      exact congrArg (monoExtSize π.base π.defs + ·) (mlkDeriv_to_lk_symbolSize π.proof)⟩

/-! ## Section 6: Bridge from Buss's `PK` Frege (`BussFregePHP.FregeDerivation`) to `LK` -/

/-- Translate an `AC02Formula n` (XOR-free) into a `ClassicalForm` over variables `0 .. n-1`,
folding `andList`/`orList` linearly as right-associated binary connectives. -/
def ac02ToClassical {n : Nat} : AC02Formula n → ClassicalForm
  | .var v => .var v.val
  | .const false => .bot
  | .const true => .top
  | .neg φ => .neg (ac02ToClassical φ)
  | .andList fs => andListToClassical fs
  | .orList fs => orListToClassical fs
  | .xorList _ => .bot
where
  -- Right-associated conjunction of translated formulas (`⊤` on empty list).
  andListToClassical {n : Nat} : List (AC02Formula n) → ClassicalForm
    | [] => .top
    | f :: fs => .and (ac02ToClassical f) (andListToClassical fs)
  -- Right-associated disjunction of translated formulas (`⊥` on empty list).
  orListToClassical {n : Nat} : List (AC02Formula n) → ClassicalForm
    | [] => .bot
    | f :: fs => .or (ac02ToClassical f) (orListToClassical fs)

/-- Translate an `AC0Sequent n` into a `ClassicalSequent`. -/
def ac0SequentToClassical {n : Nat} (S : AC0Sequent n) : ClassicalSequent :=
  ⟨S.lhs.map ac02ToClassical, S.rhs.map ac02ToClassical⟩

mutual
  /-- Linear size bound for `ac02ToClassical`: `(ac02ToClassical φ).size + 1 ≤ 2 * φ.size`. -/
  theorem size_ac02ToClassical_le {n : Nat} :
      ∀ φ : AC02Formula n, (ac02ToClassical φ).size + 1 ≤ 2 * φ.size
    | .var _ => by simp [ac02ToClassical, ClassicalForm.size, AC02Formula.size]
    | .const false => by simp [ac02ToClassical, ClassicalForm.size, AC02Formula.size]
    | .const true => by simp [ac02ToClassical, ClassicalForm.size, AC02Formula.size]
    | .neg φ => by
        have ih := size_ac02ToClassical_le φ
        simp only [ac02ToClassical, ClassicalForm.size, AC02Formula.size]; omega
    | .andList fs => by
        have ih := size_andListToClassical_le fs
        simp only [ac02ToClassical, AC02Formula.size]; omega
    | .orList fs => by
        have ih := size_orListToClassical_le fs
        simp only [ac02ToClassical, AC02Formula.size]; omega
    | .xorList _ => by simp [ac02ToClassical, ClassicalForm.size, AC02Formula.size]

  private theorem size_andListToClassical_le {n : Nat} :
      ∀ fs : List (AC02Formula n),
        (ac02ToClassical.andListToClassical fs).size ≤ 2 * AC02Formula.size.sumSize fs + 1
    | [] => by simp [ac02ToClassical.andListToClassical, ClassicalForm.size, AC02Formula.size.sumSize]
    | f :: rest => by
        have hf := size_ac02ToClassical_le f
        have hr := size_andListToClassical_le rest
        simp only [ac02ToClassical.andListToClassical, ClassicalForm.size, AC02Formula.size.sumSize]
        omega

  private theorem size_orListToClassical_le {n : Nat} :
      ∀ fs : List (AC02Formula n),
        (ac02ToClassical.orListToClassical fs).size ≤ 2 * AC02Formula.size.sumSize fs + 1
    | [] => by simp [ac02ToClassical.orListToClassical, ClassicalForm.size, AC02Formula.size.sumSize]
    | f :: rest => by
        have hf := size_ac02ToClassical_le f
        have hr := size_orListToClassical_le rest
        simp only [ac02ToClassical.orListToClassical, ClassicalForm.size, AC02Formula.size.sumSize]
        omega
end

mutual
  /-- Every `ac02ToClassical φ` only references variables `< n`. -/
  theorem maxVarSucc_ac02ToClassical_le {n : Nat} :
      ∀ φ : AC02Formula n, (ac02ToClassical φ).maxVarSucc ≤ n
    | .var v => v.isLt
    | .const false => Nat.zero_le n
    | .const true => Nat.zero_le n
    | .neg φ => maxVarSucc_ac02ToClassical_le φ
    | .andList fs => maxVarSucc_andListToClassical_le fs
    | .orList fs => maxVarSucc_orListToClassical_le fs
    | .xorList _ => Nat.zero_le n

  private theorem maxVarSucc_andListToClassical_le {n : Nat} :
      ∀ fs : List (AC02Formula n), (ac02ToClassical.andListToClassical fs).maxVarSucc ≤ n
    | [] => Nat.zero_le n
    | f :: rest => Nat.max_le.mpr ⟨maxVarSucc_ac02ToClassical_le f, maxVarSucc_andListToClassical_le rest⟩

  private theorem maxVarSucc_orListToClassical_le {n : Nat} :
      ∀ fs : List (AC02Formula n), (ac02ToClassical.orListToClassical fs).maxVarSucc ≤ n
    | [] => Nat.zero_le n
    | f :: rest => Nat.max_le.mpr ⟨maxVarSucc_ac02ToClassical_le f, maxVarSucc_orListToClassical_le rest⟩
end

mutual
  /-- Semantic agreement of `ac02ToClassical` with `AC02Formula.eval` on XOR-free formulas. -/
  theorem eval_ac02ToClassical {n : Nat} (α : Nat → Bool) :
      ∀ φ : AC02Formula n, φ.hasNoXor = true →
        (ac02ToClassical φ).eval α = φ.eval (fun v : Fin n => α v.val)
    | .var _, _ => rfl
    | .const false, _ => rfl
    | .const true, _ => rfl
    | .neg φ, hnx => by
        simp only [ac02ToClassical, ClassicalForm.eval, AC02Formula.eval,
          eval_ac02ToClassical α φ hnx]
    | .andList fs, hnx => eval_andListToClassical α fs hnx
    | .orList fs, hnx => eval_orListToClassical α fs hnx
    | .xorList _, hnx => by cases hnx

  private theorem eval_andListToClassical {n : Nat} (α : Nat → Bool) :
      ∀ fs : List (AC02Formula n), AC02Formula.hasNoXor.allNoXor fs = true →
        (ac02ToClassical.andListToClassical fs).eval α =
          AC02Formula.eval.evalAnd (fun v : Fin n => α v.val) fs
    | [], _ => rfl
    | f :: rest, hall => by
        simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at hall
        simp only [ac02ToClassical.andListToClassical, ClassicalForm.eval, AC02Formula.eval.evalAnd,
          eval_ac02ToClassical α f hall.1, eval_andListToClassical α rest hall.2]

  private theorem eval_orListToClassical {n : Nat} (α : Nat → Bool) :
      ∀ fs : List (AC02Formula n), AC02Formula.hasNoXor.allNoXor fs = true →
        (ac02ToClassical.orListToClassical fs).eval α =
          AC02Formula.eval.evalOr (fun v : Fin n => α v.val) fs
    | [], _ => rfl
    | f :: rest, hall => by
        simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at hall
        simp only [ac02ToClassical.orListToClassical, ClassicalForm.eval, AC02Formula.eval.evalOr,
          eval_ac02ToClassical α f hall.1, eval_orListToClassical α rest hall.2]
end

/-- Size bound for `ac0SequentToClassical`: `(ac0SequentToClassical S).size ≤ 2 * S.size`. -/
theorem size_ac0SequentToClassical_le {n : Nat} (S : AC0Sequent n) :
    (ac0SequentToClassical S).size ≤ 2 * S.size := by
  have hlist : ∀ fs : List (AC02Formula n),
      ClassicalForm.listSize (fs.map ac02ToClassical) ≤ 2 * AC02Formula.size.sumSize fs := by
    intro fs
    induction fs with
    | nil => simp [ClassicalForm.listSize, AC02Formula.size.sumSize]
    | cons f rest ih =>
        have hf := size_ac02ToClassical_le f
        simp only [List.map_cons, ClassicalForm.listSize, AC02Formula.size.sumSize]
        omega
  dsimp only [ac0SequentToClassical, ClassicalSequent.size, AC0Sequent.size]
  have h1 := hlist S.lhs
  have h2 := hlist S.rhs
  omega

/-- Every `ac0SequentToClassical S` uses only variables `< n`. -/
theorem maxVarSucc_ac0SequentToClassical_le {n : Nat} (S : AC0Sequent n) :
    (ac0SequentToClassical S).maxVarSucc ≤ n := by
  have hlist : ∀ fs : List (AC02Formula n),
      ClassicalForm.listMaxVarSucc (fs.map ac02ToClassical) ≤ n := by
    intro fs
    induction fs with
    | nil => exact Nat.zero_le n
    | cons f rest ih =>
        exact Nat.max_le.mpr ⟨maxVarSucc_ac02ToClassical_le f, ih⟩
  exact Nat.max_le.mpr ⟨hlist S.lhs, hlist S.rhs⟩

/-! ### Budgeted `LK` Derivability Calculus & Simulation of `BussFregePHP.FregeDerivation` -/

/-- Budgeted `LK` derivability: every valid `LKBuilder hyps` whose trace contains all sequents in
`avail` extends by appending at most `steps` steps (each of sequent size `≤ w`) to a builder whose
trace contains `target`. -/
def LKDerives (hyps avail : List ClassicalSequent) (w : Nat) (target : ClassicalSequent)
    (steps : Nat) : Prop :=
  ∀ b : LKBuilder hyps,
    (∀ S ∈ avail, S ∈ b.trace) →
    ∃ b' : LKBuilder hyps,
      target ∈ b'.trace ∧
      b'.steps.length ≤ b.steps.length + steps ∧
      (∃ extra : List LKStep, b'.steps = b.steps ++ extra) ∧
      (∀ k, b.steps.length ≤ k → k < b'.steps.length →
        (b'.trace.getD k ⟨[], []⟩).size ≤ w)

namespace LKDerives

private theorem prefix_mem {hyps : List ClassicalSequent} {b b' : LKBuilder hyps}
    (hpref : ∃ extra : List LKStep, b'.steps = b.steps ++ extra) {S : ClassicalSequent}
    (hS : S ∈ b.trace) : S ∈ b'.trace := by
  obtain ⟨extra, heq⟩ := hpref
  dsimp only [LKBuilder.trace] at hS ⊢
  rw [heq, lkRun_append, lkRun_eq_append_map]
  exact List.mem_append_left _ hS

private theorem prefix_getElem? {hyps : List ClassicalSequent} {b b' : LKBuilder hyps}
    (hpref : ∃ extra : List LKStep, b'.steps = b.steps ++ extra) {k : Nat}
    (hk : k < b.steps.length) : b'.trace[k]? = b.trace[k]? := by
  obtain ⟨extra, heq⟩ := hpref
  dsimp only [LKBuilder.trace]
  rw [heq, lkRun_append, lkRun_eq_append_map, List.getElem?_append_left]
  rw [lkRun_length, List.length_nil, Nat.zero_add]
  exact hk

private theorem prefix_trans {hyps : List ClassicalSequent} {b b₁ b₂ : LKBuilder hyps}
    (h₁ : ∃ e₁ : List LKStep, b₁.steps = b.steps ++ e₁)
    (h₂ : ∃ e₂ : List LKStep, b₂.steps = b₁.steps ++ e₂) :
    ∃ e : List LKStep, b₂.steps = b.steps ++ e := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩

/-- Monotonicity of `LKDerives` in step budget and width budget. -/
theorem mono {hyps avail : List ClassicalSequent} {w w' k k' : Nat} {S : ClassicalSequent}
    (h : LKDerives hyps avail w S k) (hw : w ≤ w') (hk : k ≤ k') :
    LKDerives hyps avail w' S k' := by
  intro b hb
  obtain ⟨b', hmem, hlen, hpref, hsz⟩ := h b hb
  exact ⟨b', hmem, by omega, hpref, fun j hj1 hj2 => Nat.le_trans (hsz j hj1 hj2) hw⟩

/-- Weakening available sequents `avail₁ ⊆ avail₂`. -/
theorem mono_avail {hyps avail₁ avail₂ : List ClassicalSequent} {w k : Nat} {S : ClassicalSequent}
    (h : LKDerives hyps avail₁ w S k) (hsub : ∀ T ∈ avail₁, T ∈ avail₂) :
    LKDerives hyps avail₂ w S k :=
  fun b hb => h b (fun T hT => hb T (hsub T hT))

/-- A sequent already present in `avail` is derivable in `0` steps. -/
theorem of_mem {hyps avail : List ClassicalSequent} {w : Nat} {S : ClassicalSequent}
    (hm : S ∈ avail) : LKDerives hyps avail w S 0 := by
  intro b hb
  exact ⟨b, hb S hm, Nat.le_refl _, ⟨[], by simp⟩, fun k hk1 hk2 => by omega⟩

private theorem exists_index_of_mem {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ i : Nat, xs[i]? = some x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨0, rfl⟩
      · obtain ⟨i, hi⟩ := ih h'
        exact ⟨i + 1, hi⟩

private theorem push_one {hyps : List ClassicalSequent} (b : LKBuilder hyps) (s : LKStep)
    (hv : s.isValid hyps b.trace = true) {w : Nat} (hsz : s.sequent.size ≤ w) :
    ∃ b' : LKBuilder hyps,
      s.sequent ∈ b'.trace ∧
      b'.steps.length ≤ b.steps.length + 1 ∧
      (∃ extra : List LKStep, b'.steps = b.steps ++ extra) ∧
      (∀ k, b.steps.length ≤ k → k < b'.steps.length →
        (b'.trace.getD k ⟨[], []⟩).size ≤ w) := by
  refine ⟨b.push s hv, ?_, ?_, ⟨[s], rfl⟩, ?_⟩
  · rw [b.push_trace s hv]; exact List.mem_append_right _ List.mem_cons_self
  · simp
  · intro k hk1 hk2
    rw [b.push_length] at hk2
    have hkeq : k = b.steps.length := by omega
    subst hkeq
    rw [List.getD_eq_getElem?_getD, b.push_getElem?_new s hv, Option.getD_some]
    exact hsz

/-- Chain two `LKDerives` proofs sequentially. -/
theorem chain {hyps avail : List ClassicalSequent} {w k₁ k₂ : Nat} {S₁ S₂ : ClassicalSequent}
    (h₁ : LKDerives hyps avail w S₁ k₁)
    (h₂ : LKDerives hyps (S₁ :: avail) w S₂ k₂) :
    LKDerives hyps avail w S₂ (k₁ + k₂) := by
  intro b hb
  obtain ⟨b₁, hm₁, hl₁, hp₁, hs₁⟩ := h₁ b hb
  obtain ⟨b₂, hm₂, hl₂, hp₂, hs₂⟩ := h₂ b₁ (fun T hT =>
    (List.mem_cons.mp hT).elim (fun h => h ▸ hm₁) (fun h => prefix_mem hp₁ (hb T h)))
  refine ⟨b₂, hm₂, by omega, prefix_trans hp₁ hp₂, fun k hk1 hk2 => ?_⟩
  by_cases hlt : k < b₁.steps.length
  · rw [List.getD_eq_getElem?_getD, prefix_getElem? hp₂ hlt, ← List.getD_eq_getElem?_getD]
    exact hs₁ k hk1 hlt
  · exact hs₂ k (by omega) hk2

/-- Hypothesis rule in `LKDerives`. -/
theorem hyp {hyps avail : List ClassicalSequent} {w : Nat} {S : ClassicalSequent}
    (hm : S ∈ hyps) (hw : S.size ≤ w) : LKDerives hyps avail w S 1 :=
  fun b _ => push_one b (.hyp S) (decide_eq_true hm) hw

/-- Identity axiom `φ ⊢ φ` in `LKDerives`. -/
theorem ax {hyps avail : List ClassicalSequent} {w : Nat} (φ : ClassicalForm)
    (hw : (⟨[φ], [φ]⟩ : ClassicalSequent).size ≤ w) : LKDerives hyps avail w ⟨[φ], [φ]⟩ 1 :=
  fun b _ => push_one b (.ax φ) rfl hw

/-- Falsum-left axiom `⊥ ⊢` in `LKDerives`. -/
theorem botL {hyps avail : List ClassicalSequent} {w : Nat}
    (hw : (⟨[.bot], []⟩ : ClassicalSequent).size ≤ w) : LKDerives hyps avail w ⟨[.bot], []⟩ 1 :=
  fun b _ => push_one b .botL rfl hw

/-- Verum-right axiom `⊢ ⊤` in `LKDerives`. -/
theorem topR {hyps avail : List ClassicalSequent} {w : Nat}
    (hw : (⟨[], [.top]⟩ : ClassicalSequent).size ≤ w) : LKDerives hyps avail w ⟨[], [.top]⟩ 1 :=
  fun b _ => push_one b .topR rfl hw

/-- Structural rule (weakening/contraction/exchange) in `LKDerives`. -/
theorem struct {hyps avail : List ClassicalSequent} {w k : Nat} {S : ClassicalSequent}
    {Γ' Δ' : List ClassicalForm} (h : LKDerives hyps avail w S k)
    (hl : ∀ φ ∈ S.lhs, φ ∈ Γ') (hr : ∀ ψ ∈ S.rhs, ψ ∈ Δ')
    (hw : (⟨Γ', Δ'⟩ : ClassicalSequent).size ≤ w) :
    LKDerives hyps avail w ⟨Γ', Δ'⟩ (k + 1) := by
  refine chain h (fun b hb => ?_)
  obtain ⟨i, hi⟩ := exists_index_of_mem (hb S List.mem_cons_self)
  refine push_one b (.struct i Γ' Δ') ?_ hw
  simp only [LKStep.isValid, hi, Bool.and_eq_true, listSubset_eq_true_iff]
  exact ⟨hl, hr⟩

/-- `∧L1` rule in `LKDerives`. -/
theorem andL1 {hyps avail : List ClassicalSequent} {w k : Nat} {φ ψ : ClassicalForm}
    {Γ Δ : List ClassicalForm} (h : LKDerives hyps avail w ⟨φ :: Γ, Δ⟩ k)
    (hw : (⟨.and φ ψ :: Γ, Δ⟩ : ClassicalSequent).size ≤ w) :
    LKDerives hyps avail w ⟨.and φ ψ :: Γ, Δ⟩ (k + 1) := by
  refine chain h (fun b hb => ?_)
  obtain ⟨i, hi⟩ := exists_index_of_mem (hb ⟨φ :: Γ, Δ⟩ List.mem_cons_self)
  exact push_one b (.andL1 i φ ψ Γ Δ) (decide_eq_true hi) hw

/-- `∧L2` rule in `LKDerives`. -/
theorem andL2 {hyps avail : List ClassicalSequent} {w k : Nat} {φ ψ : ClassicalForm}
    {Γ Δ : List ClassicalForm} (h : LKDerives hyps avail w ⟨ψ :: Γ, Δ⟩ k)
    (hw : (⟨.and φ ψ :: Γ, Δ⟩ : ClassicalSequent).size ≤ w) :
    LKDerives hyps avail w ⟨.and φ ψ :: Γ, Δ⟩ (k + 1) := by
  refine chain h (fun b hb => ?_)
  obtain ⟨i, hi⟩ := exists_index_of_mem (hb ⟨ψ :: Γ, Δ⟩ List.mem_cons_self)
  exact push_one b (.andL2 i φ ψ Γ Δ) (decide_eq_true hi) hw

/-- `∧R` rule in `LKDerives`. -/
theorem andR {hyps avail : List ClassicalSequent} {w k₁ k₂ : Nat} {φ ψ : ClassicalForm}
    {Γ Δ : List ClassicalForm}
    (h₁ : LKDerives hyps avail w ⟨Γ, φ :: Δ⟩ k₁)
    (h₂ : LKDerives hyps avail w ⟨Γ, ψ :: Δ⟩ k₂)
    (hw : (⟨Γ, .and φ ψ :: Δ⟩ : ClassicalSequent).size ≤ w) :
    LKDerives hyps avail w ⟨Γ, .and φ ψ :: Δ⟩ (k₁ + k₂ + 1) := by
  have h12 : LKDerives hyps avail w ⟨Γ, ψ :: Δ⟩ (k₁ + k₂) :=
    chain h₁ (h₂.mono_avail (fun T hT => List.mem_cons_of_mem _ hT))
  intro b hb
  obtain ⟨b₁, hm₁, hl₁, hp₁, hs₁⟩ := h₁ b hb
  obtain ⟨b₂, hm₂, hl₂, hp₂, hs₂⟩ := h₂ b₁ (fun T hT => prefix_mem hp₁ (hb T hT))
  obtain ⟨i, hi⟩ := exists_index_of_mem (prefix_mem hp₂ hm₁)
  obtain ⟨j, hj⟩ := exists_index_of_mem hm₂
  have hv : (LKStep.andR i j φ ψ Γ Δ).isValid hyps b₂.trace = true := by
    simp [LKStep.isValid, hi, hj]
  obtain ⟨b₃, hm₃, hl₃, hp₃, hs₃⟩ := push_one b₂ (.andR i j φ ψ Γ Δ) hv hw
  refine ⟨b₃, hm₃, by omega, prefix_trans (prefix_trans hp₁ hp₂) hp₃, fun k hk1 hk2 => ?_⟩
  by_cases hlt1 : k < b₁.steps.length
  · rw [List.getD_eq_getElem?_getD, prefix_getElem? (prefix_trans hp₂ hp₃) hlt1,
      ← List.getD_eq_getElem?_getD]
    exact hs₁ k hk1 hlt1
  · by_cases hlt2 : k < b₂.steps.length
    · rw [List.getD_eq_getElem?_getD, prefix_getElem? hp₃ hlt2, ← List.getD_eq_getElem?_getD]
      exact hs₂ k (by omega) hlt2
    · exact hs₃ k (by omega) hk2

/-- `∨L` rule in `LKDerives`. -/
theorem orL {hyps avail : List ClassicalSequent} {w k₁ k₂ : Nat} {φ ψ : ClassicalForm}
    {Γ Δ : List ClassicalForm}
    (h₁ : LKDerives hyps avail w ⟨φ :: Γ, Δ⟩ k₁)
    (h₂ : LKDerives hyps avail w ⟨ψ :: Γ, Δ⟩ k₂)
    (hw : (⟨.or φ ψ :: Γ, Δ⟩ : ClassicalSequent).size ≤ w) :
    LKDerives hyps avail w ⟨.or φ ψ :: Γ, Δ⟩ (k₁ + k₂ + 1) := by
  intro b hb
  obtain ⟨b₁, hm₁, hl₁, hp₁, hs₁⟩ := h₁ b hb
  obtain ⟨b₂, hm₂, hl₂, hp₂, hs₂⟩ := h₂ b₁ (fun T hT => prefix_mem hp₁ (hb T hT))
  obtain ⟨i, hi⟩ := exists_index_of_mem (prefix_mem hp₂ hm₁)
  obtain ⟨j, hj⟩ := exists_index_of_mem hm₂
  have hv : (LKStep.orL i j φ ψ Γ Δ).isValid hyps b₂.trace = true := by
    simp [LKStep.isValid, hi, hj]
  obtain ⟨b₃, hm₃, hl₃, hp₃, hs₃⟩ := push_one b₂ (.orL i j φ ψ Γ Δ) hv hw
  refine ⟨b₃, hm₃, by omega, prefix_trans (prefix_trans hp₁ hp₂) hp₃, fun k hk1 hk2 => ?_⟩
  by_cases hlt1 : k < b₁.steps.length
  · rw [List.getD_eq_getElem?_getD, prefix_getElem? (prefix_trans hp₂ hp₃) hlt1,
      ← List.getD_eq_getElem?_getD]
    exact hs₁ k hk1 hlt1
  · by_cases hlt2 : k < b₂.steps.length
    · rw [List.getD_eq_getElem?_getD, prefix_getElem? hp₃ hlt2, ← List.getD_eq_getElem?_getD]
      exact hs₂ k (by omega) hlt2
    · exact hs₃ k (by omega) hk2

/-- `∨R1` rule in `LKDerives`. -/
theorem orR1 {hyps avail : List ClassicalSequent} {w k : Nat} {φ ψ : ClassicalForm}
    {Γ Δ : List ClassicalForm} (h : LKDerives hyps avail w ⟨Γ, φ :: Δ⟩ k)
    (hw : (⟨Γ, .or φ ψ :: Δ⟩ : ClassicalSequent).size ≤ w) :
    LKDerives hyps avail w ⟨Γ, .or φ ψ :: Δ⟩ (k + 1) := by
  refine chain h (fun b hb => ?_)
  obtain ⟨i, hi⟩ := exists_index_of_mem (hb ⟨Γ, φ :: Δ⟩ List.mem_cons_self)
  exact push_one b (.orR1 i φ ψ Γ Δ) (decide_eq_true hi) hw

/-- `∨R2` rule in `LKDerives`. -/
theorem orR2 {hyps avail : List ClassicalSequent} {w k : Nat} {φ ψ : ClassicalForm}
    {Γ Δ : List ClassicalForm} (h : LKDerives hyps avail w ⟨Γ, ψ :: Δ⟩ k)
    (hw : (⟨Γ, .or φ ψ :: Δ⟩ : ClassicalSequent).size ≤ w) :
    LKDerives hyps avail w ⟨Γ, .or φ ψ :: Δ⟩ (k + 1) := by
  refine chain h (fun b hb => ?_)
  obtain ⟨i, hi⟩ := exists_index_of_mem (hb ⟨Γ, ψ :: Δ⟩ List.mem_cons_self)
  exact push_one b (.orR2 i φ ψ Γ Δ) (decide_eq_true hi) hw

/-- `¬L` rule in `LKDerives`. -/
theorem negL {hyps avail : List ClassicalSequent} {w k : Nat} {φ : ClassicalForm}
    {Γ Δ : List ClassicalForm} (h : LKDerives hyps avail w ⟨Γ, φ :: Δ⟩ k)
    (hw : (⟨.neg φ :: Γ, Δ⟩ : ClassicalSequent).size ≤ w) :
    LKDerives hyps avail w ⟨.neg φ :: Γ, Δ⟩ (k + 1) := by
  refine chain h (fun b hb => ?_)
  obtain ⟨i, hi⟩ := exists_index_of_mem (hb ⟨Γ, φ :: Δ⟩ List.mem_cons_self)
  exact push_one b (.negL i φ Γ Δ) (decide_eq_true hi) hw

/-- `¬R` rule in `LKDerives`. -/
theorem negR {hyps avail : List ClassicalSequent} {w k : Nat} {φ : ClassicalForm}
    {Γ Δ : List ClassicalForm} (h : LKDerives hyps avail w ⟨φ :: Γ, Δ⟩ k)
    (hw : (⟨Γ, .neg φ :: Δ⟩ : ClassicalSequent).size ≤ w) :
    LKDerives hyps avail w ⟨Γ, .neg φ :: Δ⟩ (k + 1) := by
  refine chain h (fun b hb => ?_)
  obtain ⟨i, hi⟩ := exists_index_of_mem (hb ⟨φ :: Γ, Δ⟩ List.mem_cons_self)
  exact push_one b (.negR i φ Γ Δ) (decide_eq_true hi) hw

/-- `cut` rule in `LKDerives`. -/
theorem cut {hyps avail : List ClassicalSequent} {w k₁ k₂ : Nat} (φ : ClassicalForm)
    {Γ Δ : List ClassicalForm}
    (h₁ : LKDerives hyps avail w ⟨Γ, φ :: Δ⟩ k₁)
    (h₂ : LKDerives hyps avail w ⟨φ :: Γ, Δ⟩ k₂)
    (hw : (⟨Γ, Δ⟩ : ClassicalSequent).size ≤ w) :
    LKDerives hyps avail w ⟨Γ, Δ⟩ (k₁ + k₂ + 1) := by
  intro b hb
  obtain ⟨b₁, hm₁, hl₁, hp₁, hs₁⟩ := h₁ b hb
  obtain ⟨b₂, hm₂, hl₂, hp₂, hs₂⟩ := h₂ b₁ (fun T hT => prefix_mem hp₁ (hb T hT))
  obtain ⟨i, hi⟩ := exists_index_of_mem (prefix_mem hp₂ hm₁)
  obtain ⟨j, hj⟩ := exists_index_of_mem hm₂
  have hv : (LKStep.cut i j φ Γ Δ).isValid hyps b₂.trace = true := by
    simp [LKStep.isValid, hi, hj]
  obtain ⟨b₃, hm₃, hl₃, hp₃, hs₃⟩ := push_one b₂ (.cut i j φ Γ Δ) hv hw
  refine ⟨b₃, hm₃, by omega, prefix_trans (prefix_trans hp₁ hp₂) hp₃, fun k hk1 hk2 => ?_⟩
  by_cases hlt1 : k < b₁.steps.length
  · rw [List.getD_eq_getElem?_getD, prefix_getElem? (prefix_trans hp₂ hp₃) hlt1,
      ← List.getD_eq_getElem?_getD]
    exact hs₁ k hk1 hlt1
  · by_cases hlt2 : k < b₂.steps.length
    · rw [List.getD_eq_getElem?_getD, prefix_getElem? hp₃ hlt2, ← List.getD_eq_getElem?_getD]
      exact hs₂ k (by omega) hlt2
    · exact hs₃ k (by omega) hk2

/-- Extract a concrete `LKDeriv hyps target` with explicit line and symbol-size bounds from
`LKDerives hyps [] w target k`. -/
theorem toLKDeriv {hyps : List ClassicalSequent} {w k : Nat} {target : ClassicalSequent}
    (h : LKDerives hyps [] w target k) (hw : target.size ≤ w) :
    ∃ π : LKDeriv hyps target,
      π.lineCount ≤ k + 1 ∧ π.symbolSize ≤ (k + 1) * w + 1 := by
  obtain ⟨b₀, hm₀, hlen₀, _, hsz₀⟩ := h (LKBuilder.empty hyps) (fun _ hx => nomatch hx)
  obtain ⟨i₀, hi₀⟩ := exists_index_of_mem hm₀
  have hv₀ : (LKStep.struct i₀ target.lhs target.rhs).isValid hyps b₀.trace = true := by
    simp only [LKStep.isValid, hi₀, Bool.and_eq_true, listSubset_eq_true_iff]
    exact ⟨fun _ hx => hx, fun _ hx => hx⟩
  let bf := b₀.push (.struct i₀ target.lhs target.rhs) hv₀
  have hne : bf.steps ≠ [] := by
    intro heq
    have hlenf : bf.steps.length = b₀.steps.length + 1 := by simp [bf]
    rw [heq] at hlenf
    simp at hlenf
  have hlast : bf.trace[bf.steps.length - 1]? = some target := by
    have hlenf : bf.steps.length - 1 = b₀.steps.length := by simp [bf]
    rw [hlenf]
    exact b₀.push_getElem?_new (.struct i₀ target.lhs target.rhs) hv₀
  let π : LKDeriv hyps target := bf.finish hne hlast
  have hlc : π.lineCount ≤ k + 1 := by
    dsimp only [π, LKBuilder.finish, LKDeriv.lineCount, bf]
    simp only [LKBuilder.push_length, LKBuilder.empty, List.length_nil, Nat.zero_add] at hlen₀ ⊢
    omega
  have hmax : ∀ S ∈ lkRun [] π.steps, S.size ≤ w := by
    intro S hS
    obtain ⟨j, hj⟩ := exists_index_of_mem hS
    have hjlt : j < bf.steps.length := by
      have hlen : j < (lkRun [] π.steps).length := by
        by_contra hge
        let tr := lkRun [] π.steps
        have hnone : tr[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
        rw [hnone] at hj
        cases hj
      simpa [π, LKBuilder.finish, lkRun_length] using hlen
    by_cases hjb : j < b₀.steps.length
    · have hget := hsz₀ j (Nat.zero_le _) hjb
      have hsame : bf.trace[j]? = b₀.trace[j]? := b₀.push_getElem?_old _ hv₀ hjb
      have hj' : bf.trace[j]? = some S := hj
      rw [hsame] at hj'
      rw [List.getD_eq_getElem?_getD, hj', Option.getD_some] at hget
      exact hget
    · have hjeq : j = b₀.steps.length := by
        simp only [bf, LKBuilder.push_length] at hjlt; omega
      subst hjeq
      have hnew := b₀.push_getElem?_new (.struct i₀ target.lhs target.rhs) hv₀
      have hj' : bf.trace[b₀.steps.length]? = some S := hj
      rw [hnew, Option.some.injEq] at hj'
      subst hj'
      exact hw
  have hfold : ∀ (ls : List ClassicalSequent), (∀ S ∈ ls, S.size ≤ w) →
      ls.foldl (fun acc S => acc + S.size) 0 ≤ ls.length * w := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons S rest ih =>
        simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
        rw [foldl_add_size ClassicalSequent.size rest S.size]
        have h1' := hls S List.mem_cons_self
        have h2' := ih (fun T hT => hls T (List.mem_cons_of_mem _ hT))
        rw [Nat.succ_mul]
        omega
  have hsym : π.symbolSize ≤ (k + 1) * w + 1 := by
    dsimp only [LKDeriv.symbolSize]
    have hfl := hfold (lkRun [] π.steps) hmax
    rw [lkRun_length, List.length_nil, Nat.zero_add] at hfl
    have hmul : π.steps.length * w ≤ (k + 1) * w := Nat.mul_le_mul_right w hlc
    omega
  exact ⟨π, hlc, hsym⟩

end LKDerives

/-! ### Compiling `BussFregePHP.FregeDerivation` into `LKDeriv` -/

private theorem lkDerives_andL_index {n : Nat} {hyps avail : List ClassicalSequent} {w : Nat}
    {Γ Δ : List ClassicalForm} :
    ∀ (fs : List (AC02Formula n)) (k : Nat), k < fs.length →
      ⟨ac02ToClassical (fs.getD k (.const false)) :: Γ, Δ⟩ ∈ avail →
      (⟨ac02ToClassical.andListToClassical fs :: Γ, Δ⟩ : ClassicalSequent).size ≤ w →
      LKDerives hyps avail w ⟨ac02ToClassical.andListToClassical fs :: Γ, Δ⟩ (k + 1)
  | [], _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | f :: rest, 0, _, hmem, hw => by
      have h0 : LKDerives hyps avail w ⟨ac02ToClassical f :: Γ, Δ⟩ 0 :=
        LKDerives.of_mem (by simpa [List.getD] using hmem)
      exact LKDerives.andL1 h0 hw
  | f :: rest, k + 1, hk, hmem, hw => by
      have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
      have hmem' : ⟨ac02ToClassical (rest.getD k (.const false)) :: Γ, Δ⟩ ∈ avail := by
        simpa [List.getD] using hmem
      have hw' : (⟨ac02ToClassical.andListToClassical rest :: Γ, Δ⟩ : ClassicalSequent).size ≤ w := by
        simp only [ClassicalSequent.size, ClassicalForm.listSize,
          ac02ToClassical.andListToClassical, ClassicalForm.size] at hw ⊢
        omega
      have ih := lkDerives_andL_index (hyps := hyps) rest k hk' hmem' hw'
      exact LKDerives.andL2 ih hw

private theorem lkDerives_orR_index {n : Nat} {hyps avail : List ClassicalSequent} {w : Nat}
    {Γ Δ : List ClassicalForm} :
    ∀ (fs : List (AC02Formula n)) (k : Nat), k < fs.length →
      ⟨Γ, ac02ToClassical (fs.getD k (.const false)) :: Δ⟩ ∈ avail →
      (⟨Γ, ac02ToClassical.orListToClassical fs :: Δ⟩ : ClassicalSequent).size ≤ w →
      LKDerives hyps avail w ⟨Γ, ac02ToClassical.orListToClassical fs :: Δ⟩ (k + 1)
  | [], _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | f :: rest, 0, _, hmem, hw => by
      have h0 : LKDerives hyps avail w ⟨Γ, ac02ToClassical f :: Δ⟩ 0 :=
        LKDerives.of_mem (by simpa [List.getD] using hmem)
      exact LKDerives.orR1 h0 hw
  | f :: rest, k + 1, hk, hmem, hw => by
      have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
      have hmem' : ⟨Γ, ac02ToClassical (rest.getD k (.const false)) :: Δ⟩ ∈ avail := by
        simpa [List.getD] using hmem
      have hw' : (⟨Γ, ac02ToClassical.orListToClassical rest :: Δ⟩ : ClassicalSequent).size ≤ w := by
        simp only [ClassicalSequent.size, ClassicalForm.listSize,
          ac02ToClassical.orListToClassical, ClassicalForm.size] at hw ⊢
        omega
      have ih := lkDerives_orR_index (hyps := hyps) rest k hk' hmem' hw'
      exact LKDerives.orR2 ih hw

private theorem lkDerives_andR_list {n : Nat} {hyps avail : List ClassicalSequent} {w : Nat}
    {Γ Δ : List ClassicalForm} :
    ∀ fs : List (AC02Formula n),
      (∀ f ∈ fs, ⟨Γ, ac02ToClassical f :: Δ⟩ ∈ avail) →
      (⟨Γ, ac02ToClassical.andListToClassical fs :: Δ⟩ : ClassicalSequent).size ≤ w →
      LKDerives hyps avail w ⟨Γ, ac02ToClassical.andListToClassical fs :: Δ⟩ (fs.length + 2)
  | [], _, hw => by
      have htop : LKDerives hyps avail w ⟨[], [.top]⟩ 1 :=
        LKDerives.topR (by
          simp only [ClassicalSequent.size, ClassicalForm.listSize,
            ac02ToClassical.andListToClassical, ClassicalForm.size] at hw ⊢
          omega)
      exact LKDerives.struct htop (fun _ h => nomatch h)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self) hw
  | f :: rest, hall, hw => by
      have hf : LKDerives hyps avail w ⟨Γ, ac02ToClassical f :: Δ⟩ 0 :=
        LKDerives.of_mem (hall f List.mem_cons_self)
      have hw' : (⟨Γ, ac02ToClassical.andListToClassical rest :: Δ⟩ : ClassicalSequent).size ≤ w := by
        simp only [ClassicalSequent.size, ClassicalForm.listSize,
          ac02ToClassical.andListToClassical, ClassicalForm.size] at hw ⊢
        omega
      have hrest := lkDerives_andR_list (hyps := hyps) rest
        (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hw'
      exact (LKDerives.andR hf hrest hw).mono (Nat.le_refl _) (by simp only [List.length_cons]; omega)

private theorem lkDerives_orL_list {n : Nat} {hyps avail : List ClassicalSequent} {w : Nat}
    {Γ Δ : List ClassicalForm} :
    ∀ fs : List (AC02Formula n),
      (∀ f ∈ fs, ⟨ac02ToClassical f :: Γ, Δ⟩ ∈ avail) →
      (⟨ac02ToClassical.orListToClassical fs :: Γ, Δ⟩ : ClassicalSequent).size ≤ w →
      LKDerives hyps avail w ⟨ac02ToClassical.orListToClassical fs :: Γ, Δ⟩ (fs.length + 2)
  | [], _, hw => by
      have hbot : LKDerives hyps avail w ⟨[.bot], []⟩ 1 :=
        LKDerives.botL (by
          simp only [ClassicalSequent.size, ClassicalForm.listSize,
            ac02ToClassical.orListToClassical, ClassicalForm.size] at hw ⊢
          omega)
      exact LKDerives.struct hbot
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (fun _ h => nomatch h) hw
  | f :: rest, hall, hw => by
      have hf : LKDerives hyps avail w ⟨ac02ToClassical f :: Γ, Δ⟩ 0 :=
        LKDerives.of_mem (hall f List.mem_cons_self)
      have hw' : (⟨ac02ToClassical.orListToClassical rest :: Γ, Δ⟩ : ClassicalSequent).size ≤ w := by
        simp only [ClassicalSequent.size, ClassicalForm.listSize,
          ac02ToClassical.orListToClassical, ClassicalForm.size] at hw ⊢
        omega
      have hrest := lkDerives_orL_list (hyps := hyps) rest
        (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hw'
      exact (LKDerives.orL hf hrest hw).mono (Nat.le_refl _) (by simp only [List.length_cons]; omega)

/-- Convert a CNF `cnf` into its list of classical clause sequents `⊢ clauseToAC02 c`. -/
def cnfToClassicalHyps {n : Nat} (cnf : CNF n) : List ClassicalSequent :=
  cnf.map fun c => ⟨[], [ac02ToClassical (clauseToAC02 c)]⟩

private theorem list_mem_zip_of_idx {α β : Type} (xs : List α) (ys : List β)
    (hlen : xs.length = ys.length) (y : β) (hy : y ∈ ys) :
    ∃ x : α, (x, y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => cases hy
      | cons _ _ => simp at hlen
  | cons a as ih =>
      cases ys with
      | nil => simp at hlen
      | cons b bs =>
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨a, List.mem_cons_self⟩
          · obtain ⟨x, hx⟩ := ih bs (Nat.succ.inj hlen) hy'
            exact ⟨x, List.mem_cons_of_mem _ hx⟩

private theorem ac0FregeStep_to_lkDerives {n : Nat} {cnf : CNF n}
    {prev : List (AC0Sequent n)} {s : AC0FregeStep n} {w : Nat}
    (hv : s.isValid cnf prev = true) (hw : 2 * s.sequent.size + 4 ≤ w) :
    LKDerives (cnfToClassicalHyps cnf) (prev.map ac0SequentToClassical) w
      (ac0SequentToClassical s.sequent) (s.sequent.size + 2) := by
  have hsz_w : (ac0SequentToClassical s.sequent).size ≤ w :=
    Nat.le_trans (size_ac0SequentToClassical_le s.sequent) (by omega)
  cases s with
  | ax φ =>
      exact (LKDerives.ax (ac02ToClassical φ) hsz_w).mono (Nat.le_refl _) (by omega)
  | hyp c =>
      have hc : c ∈ cnf := of_decide_eq_true hv
      have hm : (⟨[], [ac02ToClassical (clauseToAC02 c)]⟩ : ClassicalSequent) ∈
          cnfToClassicalHyps cnf := List.mem_map_of_mem hc
      exact (LKDerives.hyp hm hsz_w).mono (Nat.le_refl _) (by omega)
  | constFalseL =>
      exact (LKDerives.botL hsz_w).mono (Nat.le_refl _) (by omega)
  | constTrueR =>
      exact (LKDerives.topR hsz_w).mono (Nat.le_refl _) (by omega)
  | struct i Γ' Δ' =>
      dsimp only [AC0FregeStep.isValid] at hv
      cases hi : prev[i]? with
      | none => rw [hi] at hv; cases hv
      | some S =>
          rw [hi, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
            listSubsetBool_ac0_eq_true_iff, listSubsetBool_ac0_eq_true_iff] at hv
          have hmem : ac0SequentToClassical S ∈ prev.map ac0SequentToClassical :=
            List.mem_map_of_mem (List.mem_of_getElem? hi)
          have hst : LKDerives (cnfToClassicalHyps cnf) (prev.map ac0SequentToClassical) w
              (ac0SequentToClassical (AC0FregeStep.struct i Γ' Δ').sequent) 1 :=
            LKDerives.struct (LKDerives.of_mem hmem)
              (fun x hx => by
                obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
                exact List.mem_map_of_mem (hv.1.1.1 f hf))
              (fun x hx => by
                obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
                exact List.mem_map_of_mem (hv.1.1.2 f hf))
              hsz_w
          exact hst.mono (Nat.le_refl _) (by omega)
  | cut i j φ Γ Δ =>
      simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 : ac0SequentToClassical ⟨Γ, φ :: Δ⟩ ∈ prev.map ac0SequentToClassical :=
        List.mem_map_of_mem (List.mem_of_getElem? hv.1)
      have h2 : ac0SequentToClassical ⟨φ :: Γ, Δ⟩ ∈ prev.map ac0SequentToClassical :=
        List.mem_map_of_mem (List.mem_of_getElem? hv.2)
      exact (LKDerives.cut (ac02ToClassical φ) (LKDerives.of_mem h1) (LKDerives.of_mem h2)
        hsz_w).mono (Nat.le_refl _) (by omega)
  | negL i φ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hv
      have h1 : ac0SequentToClassical ⟨Γ, φ :: Δ⟩ ∈ prev.map ac0SequentToClassical :=
        List.mem_map_of_mem (List.mem_of_getElem? hi)
      exact (LKDerives.negL (LKDerives.of_mem h1) hsz_w).mono (Nat.le_refl _) (by omega)
  | negR i φ Γ Δ =>
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hv
      have h1 : ac0SequentToClassical ⟨φ :: Γ, Δ⟩ ∈ prev.map ac0SequentToClassical :=
        List.mem_map_of_mem (List.mem_of_getElem? hi)
      exact (LKDerives.negR (LKDerives.of_mem h1) hsz_w).mono (Nat.le_refl _) (by omega)
  | andL i k fs Γ Δ =>
      simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 : ac0SequentToClassical ⟨fs.getD k (.const false) :: Γ, Δ⟩ ∈
          prev.map ac0SequentToClassical := List.mem_map_of_mem (List.mem_of_getElem? hv.2)
      have hlen_le : fs.length ≤ AC02Formula.size.sumSize fs := by
        clear * -
        induction fs with
        | nil => simp [AC02Formula.size.sumSize]
        | cons f rest ih =>
            have hf : 1 ≤ f.size := by cases f <;> simp [AC02Formula.size]
            simp only [List.length_cons, AC02Formula.size.sumSize]; omega
      have hsz_seq : fs.length < (AC0FregeStep.andL i k fs Γ Δ).sequent.size := by
        simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
        omega
      have hder := lkDerives_andL_index (hyps := cnfToClassicalHyps cnf) fs k hv.1.1 h1 hsz_w
      exact hder.mono (Nat.le_refl _) (by omega)
  | andR idxs fs Γ Δ =>
      simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hall : ∀ f ∈ fs,
          (⟨Γ.map ac02ToClassical, ac02ToClassical f :: Δ.map ac02ToClassical⟩ : ClassicalSequent) ∈
            prev.map ac0SequentToClassical := by
        intro f hf
        obtain ⟨idx, hpair⟩ := list_mem_zip_of_idx idxs fs hv.1.1.1 f hf
        have hcheck := List.all_eq_true.mp hv.2 (idx, f) hpair
        have hi : prev[idx]? = some ⟨Γ, f :: Δ⟩ := of_decide_eq_true hcheck
        exact List.mem_map_of_mem (List.mem_of_getElem? hi)
      have hlen_le : fs.length ≤ AC02Formula.size.sumSize fs := by
        clear * -
        induction fs with
        | nil => simp [AC02Formula.size.sumSize]
        | cons f rest ih =>
            have hf : 1 ≤ f.size := by cases f <;> simp [AC02Formula.size]
            simp only [List.length_cons, AC02Formula.size.sumSize]; omega
      have hsz_seq : fs.length ≤ (AC0FregeStep.andR idxs fs Γ Δ).sequent.size := by
        simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
        omega
      have hder := lkDerives_andR_list (hyps := cnfToClassicalHyps cnf) fs hall hsz_w
      exact hder.mono (Nat.le_refl _) (by omega)
  | orL idxs fs Γ Δ =>
      simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hall : ∀ f ∈ fs,
          (⟨ac02ToClassical f :: Γ.map ac02ToClassical, Δ.map ac02ToClassical⟩ : ClassicalSequent) ∈
            prev.map ac0SequentToClassical := by
        intro f hf
        obtain ⟨idx, hpair⟩ := list_mem_zip_of_idx idxs fs hv.1.1.1 f hf
        have hcheck := List.all_eq_true.mp hv.2 (idx, f) hpair
        have hi : prev[idx]? = some ⟨f :: Γ, Δ⟩ := of_decide_eq_true hcheck
        exact List.mem_map_of_mem (List.mem_of_getElem? hi)
      have hlen_le : fs.length ≤ AC02Formula.size.sumSize fs := by
        clear * -
        induction fs with
        | nil => simp [AC02Formula.size.sumSize]
        | cons f rest ih =>
            have hf : 1 ≤ f.size := by cases f <;> simp [AC02Formula.size]
            simp only [List.length_cons, AC02Formula.size.sumSize]; omega
      have hsz_seq : fs.length ≤ (AC0FregeStep.orL idxs fs Γ Δ).sequent.size := by
        simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
        omega
      have hder := lkDerives_orL_list (hyps := cnfToClassicalHyps cnf) fs hall hsz_w
      exact hder.mono (Nat.le_refl _) (by omega)
  | orR i k fs Γ Δ =>
      simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 : ac0SequentToClassical ⟨Γ, fs.getD k (.const false) :: Δ⟩ ∈
          prev.map ac0SequentToClassical := List.mem_map_of_mem (List.mem_of_getElem? hv.2)
      have hlen_le : fs.length ≤ AC02Formula.size.sumSize fs := by
        clear * -
        induction fs with
        | nil => simp [AC02Formula.size.sumSize]
        | cons f rest ih =>
            have hf : 1 ≤ f.size := by cases f <;> simp [AC02Formula.size]
            simp only [List.length_cons, AC02Formula.size.sumSize]; omega
      have hsz_seq : fs.length < (AC0FregeStep.orR i k fs Γ Δ).sequent.size := by
        simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
        omega
      have hder := lkDerives_orR_index (hyps := cnfToClassicalHyps cnf) fs k hv.1.1 h1 hsz_w
      exact hder.mono (Nat.le_refl _) (by omega)

private theorem ac0FregeSteps_to_lkBuilder {n : Nat} (cnf : CNF n) (w : Nat) :
    ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
      ac0FregeStepsValid cnf prev steps = true →
      (∀ s ∈ steps, 2 * s.sequent.size + 4 ≤ w) →
      ∀ b : LKBuilder (cnfToClassicalHyps cnf),
        (∀ S ∈ prev, ac0SequentToClassical S ∈ b.trace) →
        ∃ b' : LKBuilder (cnfToClassicalHyps cnf),
          (∀ S ∈ ac0FregeRun prev steps, ac0SequentToClassical S ∈ b'.trace) ∧
          b'.steps.length ≤ b.steps.length +
            (steps.map AC0FregeStep.sequent).foldl (fun acc S => acc + S.size) 0 +
            2 * steps.length ∧
          (∃ extra : List LKStep, b'.steps = b.steps ++ extra) ∧
          (∀ k, b.steps.length ≤ k → k < b'.steps.length →
            (b'.trace.getD k ⟨[], []⟩).size ≤ w)
  | [], prev, _, _, b, hb =>
      ⟨b, hb, by simp, ⟨[], by simp⟩, fun k hk1 hk2 => by omega⟩
  | s :: ss, prev, hv, hw, b, hb => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      have hs := ac0FregeStep_to_lkDerives hv.1 (hw s List.mem_cons_self)
      obtain ⟨b₁, hm₁, hl₁, hp₁, hsz₁⟩ := hs b (fun T hT => by
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
        exact hb S hS)
      have hb₁ : ∀ S ∈ prev ++ [s.sequent], ac0SequentToClassical S ∈ b₁.trace := by
        intro S hS
        rcases List.mem_append.mp hS with h1 | h2
        · exact LKDerives.prefix_mem hp₁ (hb S h1)
        · rw [List.mem_singleton.mp h2]; exact hm₁
      obtain ⟨b₂, hm₂, hl₂, hp₂, hsz₂⟩ := ac0FregeSteps_to_lkBuilder cnf w ss
        (prev ++ [s.sequent]) hv.2 (fun t ht => hw t (List.mem_cons_of_mem _ ht)) b₁ hb₁
      refine ⟨b₂, hm₂, ?_, LKDerives.prefix_trans hp₁ hp₂, fun k hk1 hk2 => ?_⟩
      · simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons]
        rw [foldl_add_size AC0Sequent.size (ss.map AC0FregeStep.sequent) s.sequent.size]
        omega
      · by_cases hlt : k < b₁.steps.length
        · rw [List.getD_eq_getElem?_getD, LKDerives.prefix_getElem? hp₂ hlt,
            ← List.getD_eq_getElem?_getD]
          exact hsz₁ k hk1 hlt
        · exact hsz₂ k (by omega) hk2

/-- **Bridge from Buss's `PK` Frege (`BussFregePHP.FregeDerivation`) to `LKDeriv`:** every
`FregeDerivation cnf target` translates constructively into an
`LKDeriv (cnfToClassicalHyps cnf) (ac0SequentToClassical target)` with at most `3 * π.symbolSize + 1`
lines and symbol size at most `(3 * π.symbolSize + 1) * (2 * π.symbolSize + 4) + 1`. -/
theorem pkFrege_to_lk {n : Nat} {cnf : CNF n} {target : AC0Sequent n}
    (π : FregeDerivation cnf target) :
    ∃ π' : LKDeriv (cnfToClassicalHyps cnf) (ac0SequentToClassical target),
      π'.lineCount ≤ 3 * π.symbolSize + 1 ∧
      π'.symbolSize ≤ (3 * π.symbolSize + 1) * (2 * π.symbolSize + 4) + 1 := by
  let S := π.symbolSize
  let w := 2 * S + 4
  have hfold_eq : (π.steps.map AC0FregeStep.sequent).foldl (fun acc T => acc + T.size) 0 + 1 = S := by
    dsimp only [S, FregeDerivation.symbolSize]
    rw [ac0FregeRun_nil_eq_map]
  have hlen_le : π.steps.length ≤ S := by
    have h1 : ∀ ls : List (AC0Sequent n),
        ls.length ≤ ls.foldl (fun acc T => acc + T.size) 0 := by
      intro ls
      induction ls with
      | nil => simp
      | cons T rest ih =>
          simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
          rw [foldl_add_size AC0Sequent.size rest T.size]
          have hpos : 1 ≤ T.size := by simp [AC0Sequent.size]
          omega
    have h2 := h1 (π.steps.map AC0FregeStep.sequent)
    rw [List.length_map] at h2
    omega
  have hstep_sz : ∀ s ∈ π.steps, 2 * s.sequent.size + 4 ≤ w := by
    intro s hs
    have hmem : s.sequent ∈ π.steps.map AC0FregeStep.sequent := List.mem_map_of_mem hs
    have hle : ∀ (ls : List (AC0Sequent n)) (T : AC0Sequent n),
        T ∈ ls → T.size ≤ ls.foldl (fun acc U => acc + U.size) 0 := by
      intro ls T hT
      induction ls with
      | nil => cases hT
      | cons U rest ih =>
          simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_add_size AC0Sequent.size rest U.size]
          rcases List.mem_cons.mp hT with rfl | hrest
          · omega
          · have := ih hrest; omega
    have h1 := hle _ _ hmem
    dsimp only [w]
    omega
  obtain ⟨b, hmem_all, hlen_b, _, hsz_b⟩ := ac0FregeSteps_to_lkBuilder cnf w π.steps [] π.valid
    hstep_sz (LKBuilder.empty _) (fun _ h => nomatch h)
  have htarget_mem_ac : target ∈ ac0FregeRun [] π.steps := by
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt : π.steps.length - 1 < (ac0FregeRun [] π.steps).length := by
      rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
      exact Nat.sub_lt hpos Nat.one_pos
    have hget : (ac0FregeRun [] π.steps).getD (π.steps.length - 1) ⟨[], []⟩ ∈
        ac0FregeRun [] π.steps := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    rwa [π.last_eq] at hget
  have htarget_mem : ac0SequentToClassical target ∈ b.trace := hmem_all target htarget_mem_ac
  have htarget_sz : (ac0SequentToClassical target).size ≤ w := by
    have h1 := size_ac0SequentToClassical_le target
    rw [ac0FregeRun_nil_eq_map] at htarget_mem_ac
    obtain ⟨s, hs, hseq⟩ := List.mem_map.mp htarget_mem_ac
    have h2 := hstep_sz s hs
    rw [hseq] at h2
    omega
  -- Clamp all variables `≥ n` to `⊥` (preserving size, line count, and all sequents with vars `< n`).
  have hex : ∃ i : Nat, b.trace[i]? = some (ac0SequentToClassical target) :=
    LKDerives.exists_index_of_mem htarget_mem
  obtain ⟨i, hi⟩ := hex
  have hv : (LKStep.struct i (ac0SequentToClassical target).lhs
      (ac0SequentToClassical target).rhs).isValid (cnfToClassicalHyps cnf) b.trace = true := by
    simp only [LKStep.isValid, hi, Bool.and_eq_true, listSubset_eq_true_iff]
    exact ⟨fun _ hx => hx, fun _ hx => hx⟩
  let bf := b.push (.struct i (ac0SequentToClassical target).lhs
      (ac0SequentToClassical target).rhs) hv
  have hne : bf.steps ≠ [] := by
    intro h
    have h1 : bf.steps.length = b.steps.length + 1 := by simp [bf]
    rw [h] at h1; simp at h1
  have hlast : bf.trace[bf.steps.length - 1]? = some (ac0SequentToClassical target) := by
    have h1 : bf.steps.length - 1 = b.steps.length := by simp [bf]
    rw [h1]
    exact b.push_getElem?_new _ hv
  let π' : LKDeriv (cnfToClassicalHyps cnf) (ac0SequentToClassical target) := bf.finish hne hlast
  have hlc : π'.lineCount ≤ 3 * S + 1 := by
    dsimp only [π', LKBuilder.finish, LKDeriv.lineCount, bf]
    simp only [LKBuilder.push_length, LKBuilder.empty, List.length_nil, Nat.zero_add] at hlen_b ⊢
    omega
  have hall_sz : ∀ T ∈ lkRun [] π'.steps, T.size ≤ w := by
    intro T hT
    obtain ⟨j, hj⟩ := LKDerives.exists_index_of_mem hT
    have hjlt : j < bf.steps.length := by
      have hlen : j < (lkRun [] π'.steps).length := by
        by_contra hge
        let tr := lkRun [] π'.steps
        have hnone : tr[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
        rw [hnone] at hj; cases hj
      simpa [π', LKBuilder.finish, lkRun_length] using hlen
    by_cases hjb : j < b.steps.length
    · have hget := hsz_b j (Nat.zero_le _) hjb
      have hsame : bf.trace[j]? = b.trace[j]? := b.push_getElem?_old _ hv hjb
      have hj' : bf.trace[j]? = some T := hj
      rw [hsame] at hj'
      rw [List.getD_eq_getElem?_getD, hj', Option.getD_some] at hget
      exact hget
    · have hjeq : j = b.steps.length := by simp only [bf, LKBuilder.push_length] at hjlt; omega
      subst hjeq
      have hnew := b.push_getElem?_new _ hv
      have hj' : bf.trace[b.steps.length]? = some T := hj
      rw [hnew, Option.some.injEq] at hj'
      subst hj'
      exact htarget_sz
  have hsym : π'.symbolSize ≤ (3 * S + 1) * w + 1 := by
    have hfold : ∀ (ls : List ClassicalSequent), (∀ T ∈ ls, T.size ≤ w) →
        ls.foldl (fun acc T => acc + T.size) 0 ≤ ls.length * w := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons T rest ih =>
          simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
          rw [foldl_add_size ClassicalSequent.size rest T.size]
          have h1 := hls T List.mem_cons_self
          have h2 := ih (fun U hU => hls U (List.mem_cons_of_mem _ hU))
          rw [Nat.succ_mul]; omega
    dsimp only [LKDeriv.symbolSize]
    have hfl := hfold (lkRun [] π'.steps) hall_sz
    rw [lkRun_length, List.length_nil, Nat.zero_add] at hfl
    have hmul : π'.steps.length * w ≤ (3 * S + 1) * w := Nat.mul_le_mul_right w hlc
    omega
  exact ⟨π', hlc, hsym⟩

/-! ### Monotone Sequent Form of a CNF & Monotone Pigeonhole Principle (`phpMonotoneSequent`) -/

/-- Positive variables of a clause `c` as a list of monotone variable formulas. -/
def clausePosMono {n : Nat} (c : Clause n) : List MonoForm :=
  (c.filter fun l => l.sign).map fun l => .var l.var.val

/-- Negative variables of a clause `c` as a list of monotone variable formulas. -/
def clauseNegMono {n : Nat} (c : Clause n) : List MonoForm :=
  (c.filter fun l => !l.sign).map fun l => .var l.var.val

/-- Monotone left-hand formula for a single CNF clause:
`bigAnd (clauseNegMono c) → bigOr (clausePosMono c)` is equivalent to `(⋀ negVars c) → (⋁ posVars c)`.
For the Pigeonhole Principle `phpCNF n`:
- Every pigeon totality clause is purely positive (`⋁_{j < n} p_{i, j}`), placed on the LHS!
- Every hole injectivity clause `¬p_{i₁, j} ∨ ¬p_{i₂, j}` is purely negative, so its negation
  `p_{i₁, j} ∧ p_{i₂, j}` is placed on the RHS!
Thus `phpMonotoneSequent n` is the purely monotone tautological sequent
`{ ⋁_{j < n} p_{i, j} }_{i ≤ n}  ⊢  { p_{i₁, j} ∧ p_{i₂, j} }_{i₁ < i₂, j < n}`! -/
def phpRowMono (n : Nat) (i : Fin (n + 1)) : MonoForm :=
  MonoForm.bigOr ((List.finRange n).map fun j => .var (phpVar n i j).val)

/-- Monotone collision formula `p_{i₁, j} ∧ p_{i₂, j}` for two pigeons `i₁ < i₂` in hole `j`. -/
def phpHoleCollisionMono (n : Nat) (i₁ i₂ : Fin (n + 1)) (j : Fin n) : MonoForm :=
  .and (.var (phpVar n i₁ j).val) (.var (phpVar n i₂ j).val)

/-- **Purely monotone Pigeonhole Principle sequent (`phpMonotoneSequent n`):**
`{ ⋁_{j < n} p_{i, j} }_{i ≤ n}  ⊢  { p_{i₁, j} ∧ p_{i₂, j} }_{i₁ < i₂, j < n}`.
Contains zero negations, uses only variables `< (n + 1) * n`, and is semantically valid iff
`phpCNF n` is unsatisfiable. -/
def phpMonotoneSequent (n : Nat) : MonoSequent where
  lhs := (List.finRange (n + 1)).map (phpRowMono n)
  rhs :=
    (List.finRange (n + 1)).flatMap fun i₁ =>
      ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
        (List.finRange n).map fun j => phpHoleCollisionMono n i₁ i₂ j

/-- Every variable in `phpMonotoneSequent n` is strictly below `(n + 1) * n`. -/
theorem phpMonotoneSequent_maxVarSucc (n : Nat) :
    (phpMonotoneSequent n).maxVarSucc ≤ (n + 1) * n := by
  have hrow : ∀ i : Fin (n + 1), (phpRowMono n i).maxVarSucc ≤ (n + 1) * n := by
    intro i
    refine Nat.le_trans (MonoForm.maxVarSucc_bigOr_le _) ?_
    have hlist : ∀ js : List (Fin n),
        MonoForm.listMaxVarSucc (js.map fun j => MonoForm.var (phpVar n i j).val) ≤ (n + 1) * n := by
      intro js
      induction js with
      | nil => exact Nat.zero_le _
      | cons j rest ih =>
          exact Nat.max_le.mpr ⟨(phpVar n i j).isLt, ih⟩
    exact hlist (List.finRange n)
  have hlhs : MonoForm.listMaxVarSucc (phpMonotoneSequent n).lhs ≤ (n + 1) * n := by
    have hlist : ∀ is : List (Fin (n + 1)),
        MonoForm.listMaxVarSucc (is.map (phpRowMono n)) ≤ (n + 1) * n := by
      intro is
      induction is with
      | nil => exact Nat.zero_le _
      | cons i rest ih => exact Nat.max_le.mpr ⟨hrow i, ih⟩
    exact hlist (List.finRange (n + 1))
  have hrhs_mem : ∀ φ ∈ (phpMonotoneSequent n).rhs, φ.maxVarSucc ≤ (n + 1) * n := by
    intro φ hφ
    dsimp only [phpMonotoneSequent] at hφ
    obtain ⟨i₁, _, hφ⟩ := List.mem_flatMap.mp hφ
    obtain ⟨i₂, _, hφ⟩ := List.mem_flatMap.mp hφ
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hφ
    exact Nat.max_le.mpr ⟨(phpVar n i₁ j).isLt, (phpVar n i₂ j).isLt⟩
  have hrhs : MonoForm.listMaxVarSucc (phpMonotoneSequent n).rhs ≤ (n + 1) * n := by
    have hgen : ∀ fs : List MonoForm, (∀ φ ∈ fs, φ.maxVarSucc ≤ (n + 1) * n) →
        MonoForm.listMaxVarSucc fs ≤ (n + 1) * n := by
      intro fs hfs
      induction fs with
      | nil => exact Nat.zero_le _
      | cons f rest ih =>
          exact Nat.max_le.mpr ⟨hfs f List.mem_cons_self,
            ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx))⟩
    exact hgen _ hrhs_mem
  exact Nat.max_le.mpr ⟨hlhs, hrhs⟩

/-! ### Variable Clamping (`LKDeriv.clampVars`) and Pure `LKProof` of `phpMonotoneSequent n` -/

/-- Clamp all variable indices `≥ N` in a `ClassicalForm` to `⊥` (preserving size). -/
def ClassicalForm.clampVars (N : Nat) : ClassicalForm → ClassicalForm
  | .var v => if v < N then .var v else .bot
  | .bot => .bot
  | .top => .top
  | .neg φ => .neg (φ.clampVars N)
  | .and φ ψ => .and (φ.clampVars N) (ψ.clampVars N)
  | .or φ ψ => .or (φ.clampVars N) (ψ.clampVars N)

/-- `ClassicalForm.clampVars` preserves syntactic size identically. -/
@[simp] theorem ClassicalForm.size_clampVars (N : Nat) :
    ∀ φ : ClassicalForm, (φ.clampVars N).size = φ.size
  | .var v => by simp only [clampVars]; split <;> rfl
  | .bot | .top => rfl
  | .neg φ => by simp [clampVars, size, size_clampVars N φ]
  | .and φ ψ => by simp [clampVars, size, size_clampVars N φ, size_clampVars N ψ]
  | .or φ ψ => by simp [clampVars, size, size_clampVars N φ, size_clampVars N ψ]

/-- `ClassicalForm.clampVars N` enforces `maxVarSucc ≤ N`. -/
theorem ClassicalForm.maxVarSucc_clampVars (N : Nat) :
    ∀ φ : ClassicalForm, (φ.clampVars N).maxVarSucc ≤ N
  | .var v => by
      simp only [clampVars]
      split
      · rename_i h; exact h
      · exact Nat.zero_le N
  | .bot | .top => Nat.zero_le N
  | .neg φ => maxVarSucc_clampVars N φ
  | .and φ ψ => Nat.max_le.mpr ⟨maxVarSucc_clampVars N φ, maxVarSucc_clampVars N ψ⟩
  | .or φ ψ => Nat.max_le.mpr ⟨maxVarSucc_clampVars N φ, maxVarSucc_clampVars N ψ⟩

/-- `ClassicalForm.clampVars N` is the identity when `φ.maxVarSucc ≤ N`. -/
theorem ClassicalForm.clampVars_of_le (N : Nat) :
    ∀ φ : ClassicalForm, φ.maxVarSucc ≤ N → φ.clampVars N = φ
  | .var v, h => by
      have hlt : v < N := h
      simp [clampVars, hlt]
  | .bot, _ | .top, _ => rfl
  | .neg φ, h => by simp [clampVars, clampVars_of_le N φ h]
  | .and φ ψ, h => by
      simp only [maxVarSucc, Nat.max_le] at h
      simp [clampVars, clampVars_of_le N φ h.1, clampVars_of_le N ψ h.2]
  | .or φ ψ, h => by
      simp only [maxVarSucc, Nat.max_le] at h
      simp [clampVars, clampVars_of_le N φ h.1, clampVars_of_le N ψ h.2]

/-- Clamp all variable indices `≥ N` in a `ClassicalSequent` to `⊥`. -/
def ClassicalSequent.clampVars (N : Nat) (S : ClassicalSequent) : ClassicalSequent :=
  ⟨S.lhs.map (ClassicalForm.clampVars N), S.rhs.map (ClassicalForm.clampVars N)⟩

/-- `ClassicalSequent.clampVars` preserves sequent size identically. -/
@[simp] theorem ClassicalSequent.size_clampVars (N : Nat) (S : ClassicalSequent) :
    (S.clampVars N).size = S.size := by
  have hlist : ∀ fs : List ClassicalForm,
      ClassicalForm.listSize (fs.map (ClassicalForm.clampVars N)) = ClassicalForm.listSize fs := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f rest ih => simp [ClassicalForm.listSize, ih]
  simp [clampVars, size, hlist]

/-- `ClassicalSequent.clampVars N` enforces `maxVarSucc ≤ N`. -/
theorem ClassicalSequent.maxVarSucc_clampVars (N : Nat) (S : ClassicalSequent) :
    (S.clampVars N).maxVarSucc ≤ N := by
  have hlist : ∀ fs : List ClassicalForm,
      ClassicalForm.listMaxVarSucc (fs.map (ClassicalForm.clampVars N)) ≤ N := by
    intro fs
    induction fs with
    | nil => exact Nat.zero_le N
    | cons f rest ih => exact Nat.max_le.mpr ⟨ClassicalForm.maxVarSucc_clampVars N f, ih⟩
  exact Nat.max_le.mpr ⟨hlist S.lhs, hlist S.rhs⟩

/-- `ClassicalSequent.clampVars N` is the identity when `S.maxVarSucc ≤ N`. -/
theorem ClassicalSequent.clampVars_of_le (N : Nat) (S : ClassicalSequent)
    (h : S.maxVarSucc ≤ N) : S.clampVars N = S := by
  have hlist : ∀ fs : List ClassicalForm,
      ClassicalForm.listMaxVarSucc fs ≤ N → fs.map (ClassicalForm.clampVars N) = fs := by
    intro fs hfs
    induction fs with
    | nil => rfl
    | cons f rest ih =>
        simp only [ClassicalForm.listMaxVarSucc, Nat.max_le] at hfs
        simp [ClassicalForm.clampVars_of_le N f hfs.1, ih hfs.2]
  rcases S with ⟨lhs, rhs⟩
  simp only [maxVarSucc, Nat.max_le] at h
  simp [clampVars, hlist lhs h.1, hlist rhs h.2]

/-- Clamp all variable indices `≥ N` in an `LKStep` to `⊥`. -/
def LKStep.clampVars (N : Nat) : LKStep → LKStep
  | .hyp S => .hyp (S.clampVars N)
  | .ax φ => .ax (φ.clampVars N)
  | .botL => .botL
  | .topR => .topR
  | .struct i Γ' Δ' =>
      .struct i (Γ'.map (ClassicalForm.clampVars N)) (Δ'.map (ClassicalForm.clampVars N))
  | .andL1 i φ ψ Γ Δ =>
      .andL1 i (φ.clampVars N) (ψ.clampVars N)
        (Γ.map (ClassicalForm.clampVars N)) (Δ.map (ClassicalForm.clampVars N))
  | .andL2 i φ ψ Γ Δ =>
      .andL2 i (φ.clampVars N) (ψ.clampVars N)
        (Γ.map (ClassicalForm.clampVars N)) (Δ.map (ClassicalForm.clampVars N))
  | .andR i j φ ψ Γ Δ =>
      .andR i j (φ.clampVars N) (ψ.clampVars N)
        (Γ.map (ClassicalForm.clampVars N)) (Δ.map (ClassicalForm.clampVars N))
  | .orL i j φ ψ Γ Δ =>
      .orL i j (φ.clampVars N) (ψ.clampVars N)
        (Γ.map (ClassicalForm.clampVars N)) (Δ.map (ClassicalForm.clampVars N))
  | .orR1 i φ ψ Γ Δ =>
      .orR1 i (φ.clampVars N) (ψ.clampVars N)
        (Γ.map (ClassicalForm.clampVars N)) (Δ.map (ClassicalForm.clampVars N))
  | .orR2 i φ ψ Γ Δ =>
      .orR2 i (φ.clampVars N) (ψ.clampVars N)
        (Γ.map (ClassicalForm.clampVars N)) (Δ.map (ClassicalForm.clampVars N))
  | .negL i φ Γ Δ =>
      .negL i (φ.clampVars N) (Γ.map (ClassicalForm.clampVars N))
        (Δ.map (ClassicalForm.clampVars N))
  | .negR i φ Γ Δ =>
      .negR i (φ.clampVars N) (Γ.map (ClassicalForm.clampVars N))
        (Δ.map (ClassicalForm.clampVars N))
  | .cut i j φ Γ Δ =>
      .cut i j (φ.clampVars N) (Γ.map (ClassicalForm.clampVars N))
        (Δ.map (ClassicalForm.clampVars N))

/-- `LKStep.clampVars` commutes with `sequent`. -/
@[simp] theorem LKStep.clampVars_sequent (N : Nat) (s : LKStep) :
    (s.clampVars N).sequent = s.sequent.clampVars N := by
  cases s <;> rfl

private theorem listSubset_map_clampVars (N : Nat) (xs ys : List ClassicalForm)
    (h : listSubset xs ys = true) :
    listSubset (xs.map (ClassicalForm.clampVars N)) (ys.map (ClassicalForm.clampVars N)) = true := by
  rw [listSubset_eq_true_iff] at h ⊢
  intro c hc
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
  exact List.mem_map_of_mem (h f hf)

/-- `LKStep.clampVars N` preserves step validity. -/
theorem LKStep.clampVars_valid (N : Nat) (hyps prev : List ClassicalSequent) (s : LKStep)
    (hv : s.isValid hyps prev = true) :
    (s.clampVars N).isValid (hyps.map (ClassicalSequent.clampVars N))
      (prev.map (ClassicalSequent.clampVars N)) = true := by
  cases s with
  | hyp S =>
      have hm : S ∈ hyps := of_decide_eq_true hv
      exact decide_eq_true (List.mem_map_of_mem hm)
  | ax _ | botL | topR => rfl
  | struct i Γ' Δ' =>
      dsimp only [LKStep.isValid] at hv
      dsimp only [LKStep.clampVars, LKStep.isValid]
      rw [List.getElem?_map]
      cases hi : prev[i]? with
      | none => rw [hi] at hv; cases hv
      | some S =>
          rw [hi, Bool.and_eq_true] at hv
          simp only [Option.map_some, Bool.and_eq_true]
          exact ⟨listSubset_map_clampVars N _ _ hv.1, listSubset_map_clampVars N _ _ hv.2⟩
  | andL1 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hv
      simp [LKStep.clampVars, LKStep.isValid, List.getElem?_map, hi, ClassicalSequent.clampVars]
  | andL2 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨ψ :: Γ, Δ⟩ := of_decide_eq_true hv
      simp [LKStep.clampVars, LKStep.isValid, List.getElem?_map, hi, ClassicalSequent.clampVars]
  | andR i j φ ψ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp [LKStep.clampVars, LKStep.isValid, List.getElem?_map, hv.1, hv.2,
        ClassicalSequent.clampVars]
  | orL i j φ ψ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp [LKStep.clampVars, LKStep.isValid, List.getElem?_map, hv.1, hv.2,
        ClassicalSequent.clampVars]
  | orR1 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hv
      simp [LKStep.clampVars, LKStep.isValid, List.getElem?_map, hi, ClassicalSequent.clampVars]
  | orR2 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, ψ :: Δ⟩ := of_decide_eq_true hv
      simp [LKStep.clampVars, LKStep.isValid, List.getElem?_map, hi, ClassicalSequent.clampVars]
  | negL i φ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hv
      simp [LKStep.clampVars, LKStep.isValid, List.getElem?_map, hi, ClassicalSequent.clampVars]
  | negR i φ Γ Δ =>
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hv
      simp [LKStep.clampVars, LKStep.isValid, List.getElem?_map, hi, ClassicalSequent.clampVars]
  | cut i j φ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp [LKStep.clampVars, LKStep.isValid, List.getElem?_map, hv.1, hv.2,
        ClassicalSequent.clampVars]

private theorem lkRun_map_clampVars (N : Nat) (prev : List ClassicalSequent) (ss : List LKStep) :
    lkRun (prev.map (ClassicalSequent.clampVars N)) (ss.map (LKStep.clampVars N)) =
      (lkRun prev ss).map (ClassicalSequent.clampVars N) := by
  rw [lkRun_eq_append_map, lkRun_eq_append_map, List.map_append, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  exact s.clampVars_sequent N

private theorem lkStepsValid_map_clampVars (N : Nat) (hyps prev : List ClassicalSequent)
    (ss : List LKStep) (hv : lkStepsValid hyps prev ss = true) :
    lkStepsValid (hyps.map (ClassicalSequent.clampVars N))
      (prev.map (ClassicalSequent.clampVars N)) (ss.map (LKStep.clampVars N)) = true := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      simp only [lkStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, lkStepsValid, Bool.and_eq_true]
      refine ⟨LKStep.clampVars_valid N hyps prev s hv.1, ?_⟩
      have hmap : prev.map (ClassicalSequent.clampVars N) ++ [(s.clampVars N).sequent] =
          (prev ++ [s.sequent]).map (ClassicalSequent.clampVars N) := by
        simp [LKStep.clampVars_sequent]
      rw [hmap]
      exact ih (prev ++ [s.sequent]) hv.2

/-- **Variable clamping for `LKProof`:** given any `LKProof target` with `target.maxVarSucc ≤ N`,
clamping every unused variable `≥ N` in the proof to `⊥` produces an `LKProof target` with
`maxVarSucc ≤ N`, identical `lineCount`, and identical `symbolSize`. -/
def LKProof.clampVars (N : Nat) {target : ClassicalSequent} (π : LKProof target)
    (ht : target.maxVarSucc ≤ N) : LKProof target where
  steps := π.steps.map (LKStep.clampVars N)
  valid := by
    have hv := lkStepsValid_map_clampVars N [] [] π.steps π.valid
    simpa using hv
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  last_eq := by
    have hrun := lkRun_map_clampVars N [] π.steps
    simp only [List.map_nil] at hrun
    rw [hrun, List.length_map]
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt : π.steps.length - 1 < (lkRun [] π.steps).length := by
      rw [lkRun_length, List.length_nil, Nat.zero_add]
      exact Nat.sub_lt hpos Nat.one_pos
    have hlast := π.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hlast
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
    simp [hlast, ClassicalSequent.clampVars_of_le N target ht]

/-- `LKProof.clampVars` preserves `lineCount`. -/
@[simp] theorem LKProof.clampVars_lineCount (N : Nat) {target : ClassicalSequent}
    (π : LKProof target) (ht : target.maxVarSucc ≤ N) :
    (π.clampVars N ht).lineCount = π.lineCount := by
  simp [clampVars, LKDeriv.lineCount]

/-- `LKProof.clampVars` preserves `symbolSize`. -/
@[simp] theorem LKProof.clampVars_symbolSize (N : Nat) {target : ClassicalSequent}
    (π : LKProof target) (ht : target.maxVarSucc ≤ N) :
    (π.clampVars N ht).symbolSize = π.symbolSize := by
  have hrun := lkRun_map_clampVars N [] π.steps
  simp only [List.map_nil] at hrun
  dsimp only [clampVars, LKDeriv.symbolSize]
  rw [hrun]
  have hfold : ∀ (ls : List ClassicalSequent) (init : Nat),
      (ls.map (ClassicalSequent.clampVars N)).foldl (fun acc S => acc + S.size) init =
        ls.foldl (fun acc S => acc + S.size) init := by
    intro ls
    induction ls with
    | nil => intro init; rfl
    | cons S rest ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons, ClassicalSequent.size_clampVars]
        exact ih _
  rw [hfold]

/-- `LKProof.clampVars N` enforces `maxVarSucc ≤ N`. -/
theorem LKProof.clampVars_maxVarSucc (N : Nat) {target : ClassicalSequent}
    (π : LKProof target) (ht : target.maxVarSucc ≤ N) :
    (π.clampVars N ht).maxVarSucc ≤ N := by
  have hrun := lkRun_map_clampVars N [] π.steps
  simp only [List.map_nil] at hrun
  dsimp only [clampVars, LKDeriv.maxVarSucc]
  rw [hrun]
  have hfold : ∀ (ls : List ClassicalSequent) (init : Nat), init ≤ N →
      (ls.map (ClassicalSequent.clampVars N)).foldl (fun acc S => max acc S.maxVarSucc) init ≤ N := by
    intro ls
    induction ls with
    | nil => intro init hinit; exact hinit
    | cons S rest ih =>
        intro init hinit
        simp only [List.map_cons, List.foldl_cons]
        exact ih _ (Nat.max_le.mpr ⟨hinit, ClassicalSequent.maxVarSucc_clampVars N S⟩)
  exact hfold (lkRun [] π.steps) 0 (Nat.zero_le N)

end PNP.MonotoneSequentMLK
