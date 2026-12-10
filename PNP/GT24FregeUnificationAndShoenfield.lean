/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import PNP.GeneralFregeSystemsAndBasesCore
import PNP.ReckhowBasisIndependenceTheorem

/-!
# GT '24 Foundations: Alternation Depth, Constructive MGU Unification (`Prop 3`), & Shoenfield Normalization (`Prop 4`)

Formalizes the propositional Frege syntax, alternation depth, distinct-subformula compression,
and fixed-basis Shoenfield normalization underlying Svyatoslav Gryaznov and Navid Talebanfard,
*"Bounded-Depth Frege Lower Bounds for Random 3-CNFs via Deterministic Restrictions"*
(`arXiv:2403.02275v3`, `https://doi.org/10.48550/arXiv.2403.02275`), Section 2.2 and Section 5:

1. **The `{¬, ∨, 0, 1}` Basis & True Alternation Depth (`Section 1`):**
   - Defines `gt24Basis : ConnectiveSig` with unary negation `¬`, binary disjunction `∨`, and
     nullary constants `0, 1`, together with `gt24Ops : BasisOps gt24Basis` and
     `gt24Basis_functionallyComplete`.
   - Defines strict connective-alternation depth `altDepth` (merging contiguous `∨` and `¬`
     blocks) and proves substitution monotonicity `altDepth φ ≤ altDepth (φ.subst τ)`,
     leaf-grounding invariance `altDepth (φ.subst g) = altDepth φ`, and subadditivity
     `altDepth (φ.subst σ) ≤ altDepth φ + M`.

2. **Shoenfield's Proof System & Completeness (`Section 2`):**
   - Formalizes Shoenfield's `{¬, ∨, 0, 1}` Frege system `shoenfieldRules` (`¬p ∨ p`,
     weakening `p ⊢ q ∨ p`, cut `p ∨ q, ¬p ∨ r ⊢ q ∨ r`, contraction `p ∨ p ⊢ p`,
     associativity `(p ∨ q) ∨ r ⊢ p ∨ (q ∨ r)`, `⊢ 1`, `⊢ ¬0`), proves `shoenfieldRules_sound`,
     establishes the deduction theorem `shDeduct`, and proves
     `shoenfieldFregeSystem : FregeSystem gt24Basis shoenfieldRules` via
     `implicationallyComplete_of_kalmar`.
   - Includes a formal witness (`gt24_shoenfield_em_polarity_witness`) showing that the printed
     excluded-middle order `p ∨ ¬p` preserves the invariant `rawEndsWithNeg` across all rules and
     therefore cannot derive `¬x ∨ x` without premises, justifying Shoenfield's canonical
     `¬p ∨ p` order.

3. **Constructive Robinson MGU Unification & Distinct-Subformula Bound (`Proposition 3`, `Section 3`):**
   - Mechanizes Krajíček's Lemma 4.4.6 (`https://doi.org/10.1017/CBO9780511529948`) inline with
     zero external black-boxes by solving the schematic rule-instance AST equations via
     well-founded Robinson unification witnessed by the original proof's substitution `τ₀`.
   - Maintains subformula closure `RawSubClosed S` across variable-elimination images
     `S.image (·.subst σ_vt)` (`|S'| ≤ |S|`) and grounds residual metavariables to leaves,
     yielding `gt24_prop3_mgu_distinct_subformulas`: every `d : DAGFregeDeriv B R Γ φ` compiles
     to `d' : DAGFregeDeriv B R Γ φ` with identical line count, distinct subformula count
     `≤ d.dagLines * (maxRuleSize R + 1) + |Sub(Γ)| + |Sub(φ)|`, and non-increasing depth
     (`dagMaxDepth` and `dagMaxAltDepth`, resolving `[P2-GT24-MGU-DEPTH-BOUND]`).

4. **Depth- & Width-Preserving Fixed-Basis Simulation (`Proposition 4`, `Section 4`):**
   - Extends `GeneralFregeSystemsAndBasesCore` and `ReckhowBasisIndependenceTheorem.translateDAGFrege`
     with `translateDAGFregeDepth`, proving linear line blow-up `O(κ(Π))`, additive constant
     formula-depth and alternation-depth overhead `k + O(1)`, and linear variable-width overhead
     `O(w(Π))` (`https://doi.org/10.1017/9781108242066`, Lemma 2.3.1).
   - Specializes via `gt24_prop4_normalize_to_shoenfield` to compile any fixed-basis
     `FregeSystem gt24Basis R` derivation into Shoenfield's system.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GT24FregeUnificationAndShoenfield

open PNP.GeneralFregeRobustness
open PNP.ReckhowBasisIndependence

/-! ## Section 1: The `{¬, ∨, 0, 1}` Basis (`gt24Basis`) & Alternation Depth (`altDepth`) -/

private abbrev gt24ArgAt {n : Nat} (args : Fin n → Bool) (k : Nat) : Bool :=
  if h : k < n then args ⟨k, h⟩ else false

private def gt24Arity : Fin 4 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

private def gt24Sem : (c : Fin 4) → (Fin (gt24Arity c) → Bool) → Bool
  | ⟨0, _⟩ => fun a => !(gt24ArgAt a 0)
  | ⟨1, _⟩ => fun a => gt24ArgAt a 0 || gt24ArgAt a 1
  | ⟨2, _⟩ => fun _ => false
  | ⟨3, _⟩ => fun _ => true

/-- Propositional connective signature `{¬, ∨, 0, 1}` used in Gryaznov–Talebanfard (GT '24):
index `0` is unary negation `¬`, `1` is binary disjunction `∨`, `2` is `0` (`⊥`), `3` is `1` (`⊤`). -/
def gt24Basis : ConnectiveSig where
  numConns := 4
  arity := gt24Arity
  sem := gt24Sem

/-- Negation constructor `¬φ` in `BasisForm gt24Basis`. -/
def gtNeg (φ : BasisForm gt24Basis) : BasisForm gt24Basis :=
  ⟨.app ⟨0, by decide⟩ [φ.val], by
    simp only [RawBasisForm.wf, RawBasisForm.wfList, gt24Basis, gt24Arity, List.length_cons,
      List.length_nil, decide_true, Bool.true_and, Bool.and_true]
    exact φ.property⟩

/-- Binary disjunction constructor `φ ∨ ψ` in `BasisForm gt24Basis`. -/
def gtOr (φ ψ : BasisForm gt24Basis) : BasisForm gt24Basis :=
  ⟨.app ⟨1, by decide⟩ [φ.val, ψ.val], by
    simp only [RawBasisForm.wf, RawBasisForm.wfList, gt24Basis, gt24Arity, List.length_cons,
      List.length_nil, decide_true, Bool.true_and, Bool.and_true, Bool.and_eq_true]
    exact ⟨φ.property, ψ.property⟩⟩

/-- Constant `0` (`⊥`) in `BasisForm gt24Basis`. -/
def gtZero : BasisForm gt24Basis :=
  ⟨.app ⟨2, by decide⟩ [], rfl⟩

/-- Constant `1` (`⊤`) in `BasisForm gt24Basis`. -/
def gtOne : BasisForm gt24Basis :=
  ⟨.app ⟨3, by decide⟩ [], rfl⟩

/-- Evaluation of `gtNeg φ`. -/
@[simp] theorem eval_gtNeg (ρ : Nat → Bool) (φ : BasisForm gt24Basis) :
    (gtNeg φ).eval ρ = !(φ.eval ρ) := rfl

/-- Evaluation of `gtOr φ ψ`. -/
@[simp] theorem eval_gtOr (ρ : Nat → Bool) (φ ψ : BasisForm gt24Basis) :
    (gtOr φ ψ).eval ρ = (φ.eval ρ || ψ.eval ρ) := rfl

/-- Evaluation of `gtZero`. -/
@[simp] theorem eval_gtZero (ρ : Nat → Bool) : gtZero.eval ρ = false := rfl

/-- Evaluation of `gtOne`. -/
@[simp] theorem eval_gtOne (ρ : Nat → Bool) : gtOne.eval ρ = true := rfl

/-- Substitution distributes over `gtNeg`. -/
@[simp] theorem subst_gtNeg (σ : Nat → BasisForm gt24Basis) (φ : BasisForm gt24Basis) :
    (gtNeg φ).subst σ = gtNeg (φ.subst σ) :=
  BasisForm.ext rfl

/-- Substitution distributes over `gtOr`. -/
@[simp] theorem subst_gtOr (σ : Nat → BasisForm gt24Basis) (φ ψ : BasisForm gt24Basis) :
    (gtOr φ ψ).subst σ = gtOr (φ.subst σ) (ψ.subst σ) :=
  BasisForm.ext rfl

/-- Substitution leaves `gtZero` unchanged. -/
@[simp] theorem subst_gtZero (σ : Nat → BasisForm gt24Basis) :
    gtZero.subst σ = gtZero :=
  BasisForm.ext rfl

/-- Substitution leaves `gtOne` unchanged. -/
@[simp] theorem subst_gtOne (σ : Nat → BasisForm gt24Basis) :
    gtOne.subst σ = gtOne :=
  BasisForm.ext rfl

private theorem occursIn_gtNeg (v : Nat) (φ : BasisForm gt24Basis) :
    (gtNeg φ).occursIn v = φ.occursIn v := by
  simp [gtNeg, BasisForm.occursIn, RawBasisForm.occursIn, RawBasisForm.occursInList]

private theorem occursIn_gtOr (v : Nat) (φ ψ : BasisForm gt24Basis) :
    (gtOr φ ψ).occursIn v = (φ.occursIn v || ψ.occursIn v) := by
  simp [gtOr, BasisForm.occursIn, RawBasisForm.occursIn, RawBasisForm.occursInList]

/-- Constructive `BasisOps gt24Basis` derived from primitive `¬` and `imp p q := ¬p ∨ q`. -/
def gt24Ops : BasisOps gt24Basis :=
  let negF : BasisForm gt24Basis := gtNeg (.var 0)
  let impF : BasisForm gt24Basis := gtOr (gtNeg (.var 0)) (.var 1)
  basisOpsOfImpNeg impF negF
    ⟨fun v hv => by
      rw [occursIn_gtOr, occursIn_gtNeg, BasisForm.occursIn_var, BasisForm.occursIn_var] at hv
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hv
      omega,
     fun ρ => by simp [impF]⟩
    ⟨fun v hv => by
      rw [occursIn_gtNeg, BasisForm.occursIn_var] at hv
      have := of_decide_eq_true hv
      omega,
     fun ρ => by simp [negF]⟩

/-- Functional completeness of `gt24Basis`. -/
theorem gt24Basis_functionallyComplete : FunctionallyComplete gt24Basis :=
  functionallyComplete_of_basisOps gt24Ops

/-- `gt24Ops.neg φ` equals primitive `gtNeg φ`. -/
theorem gt24Ops_neg_eq (φ : BasisForm gt24Basis) : gt24Ops.neg φ = gtNeg φ := by
  simp [gt24Ops, basisOpsOfImpNeg, BasisOps.neg]

/-- `gt24Ops.imp φ ψ` equals `gtOr (gtNeg φ) ψ`. -/
theorem gt24Ops_imp_eq (φ ψ : BasisForm gt24Basis) :
    gt24Ops.imp φ ψ = gtOr (gtNeg φ) ψ := by
  simp [gt24Ops, basisOpsOfImpNeg, BasisOps.imp]

/-! ### Strict Alternation Depth (`altDepth`) on `{¬, ∨, 0, 1}` Formulas -/

mutual
  /-- Alternation depth of a raw `gt24Basis` formula: `0` on variables and constants, merging
  adjacent `∨`-gates into unbounded fan-in disjunctions and adjacent `¬`-gates into single
  negation blocks. -/
  def rawAltDepth : RawBasisForm gt24Basis → Nat
    | .var _ => 0
    | .app ⟨0, _⟩ [a] => rawNegChildDepth a
    | .app ⟨1, _⟩ [a, b] => max (rawDisjChildDepth a) (rawDisjChildDepth b)
    | .app _ _ => 0

  /-- Depth contribution of a child directly below a `¬` gate (`¬`-chains do not alternate). -/
  def rawNegChildDepth : RawBasisForm gt24Basis → Nat
    | .app ⟨0, _⟩ [a] => rawNegChildDepth a
    | x => 1 + rawAltDepth x

  /-- Depth contribution of a child directly below a `∨` gate (`∨`-trees merge cleanly). -/
  def rawDisjChildDepth : RawBasisForm gt24Basis → Nat
    | .app ⟨1, _⟩ [a, b] => max (rawDisjChildDepth a) (rawDisjChildDepth b)
    | x => 1 + rawAltDepth x
end

/-- Alternation depth of a well-formed `BasisForm gt24Basis`. -/
def altDepth (φ : BasisForm gt24Basis) : Nat :=
  rawAltDepth φ.val

private theorem rawNegChildDepth_ge_one : ∀ x : RawBasisForm gt24Basis, 1 ≤ rawNegChildDepth x
  | .var _ => by simp [rawNegChildDepth]
  | .app ⟨0, _⟩ [a] => by simpa [rawNegChildDepth] using rawNegChildDepth_ge_one a
  | .app ⟨0, _⟩ [] => by simp [rawNegChildDepth]
  | .app ⟨0, _⟩ (_ :: _ :: _) => by simp [rawNegChildDepth]
  | .app ⟨1, _⟩ _ => by simp [rawNegChildDepth]
  | .app ⟨2, _⟩ _ => by simp [rawNegChildDepth]
  | .app ⟨3, _⟩ _ => by simp [rawNegChildDepth]

private theorem rawDisjChildDepth_ge_one : ∀ x : RawBasisForm gt24Basis, 1 ≤ rawDisjChildDepth x
  | .var _ => by simp [rawDisjChildDepth]
  | .app ⟨1, _⟩ [a, b] => by
      have ha := rawDisjChildDepth_ge_one a
      simp only [rawDisjChildDepth]
      omega
  | .app ⟨1, _⟩ [] => by simp [rawDisjChildDepth]
  | .app ⟨1, _⟩ [_] => by simp [rawDisjChildDepth]
  | .app ⟨1, _⟩ (_ :: _ :: _ :: _) => by simp [rawDisjChildDepth]
  | .app ⟨0, _⟩ _ => by simp [rawDisjChildDepth]
  | .app ⟨2, _⟩ _ => by simp [rawDisjChildDepth]
  | .app ⟨3, _⟩ _ => by simp [rawDisjChildDepth]

private theorem rawAltDepth_le_negChild :
    ∀ x : RawBasisForm gt24Basis, rawAltDepth x ≤ rawNegChildDepth x
  | .var _ => by simp [rawAltDepth, rawNegChildDepth]
  | .app ⟨0, _⟩ [a] => by simp [rawAltDepth, rawNegChildDepth]
  | .app ⟨0, _⟩ [] => by simp [rawAltDepth, rawNegChildDepth]
  | .app ⟨0, _⟩ (_ :: _ :: _) => by simp [rawAltDepth, rawNegChildDepth]
  | .app ⟨1, _⟩ _ => by simp [rawAltDepth, rawNegChildDepth]
  | .app ⟨2, _⟩ _ => by simp [rawAltDepth, rawNegChildDepth]
  | .app ⟨3, _⟩ _ => by simp [rawAltDepth, rawNegChildDepth]

private theorem rawAltDepth_le_disjChild :
    ∀ x : RawBasisForm gt24Basis, rawAltDepth x ≤ rawDisjChildDepth x
  | .var _ => by simp [rawAltDepth, rawDisjChildDepth]
  | .app ⟨1, _⟩ [a, b] => by simp [rawAltDepth, rawDisjChildDepth]
  | .app ⟨1, _⟩ [] => by simp [rawAltDepth, rawDisjChildDepth]
  | .app ⟨1, _⟩ [_] => by simp [rawAltDepth, rawDisjChildDepth]
  | .app ⟨1, _⟩ (_ :: _ :: _ :: _) => by simp [rawAltDepth, rawDisjChildDepth]
  | .app ⟨0, _⟩ _ => by simp [rawAltDepth, rawDisjChildDepth]
  | .app ⟨2, _⟩ _ => by simp [rawAltDepth, rawDisjChildDepth]
  | .app ⟨3, _⟩ _ => by simp [rawAltDepth, rawDisjChildDepth]

private theorem rawNegChildDepth_le_succ_altDepth :
    ∀ x : RawBasisForm gt24Basis, rawNegChildDepth x ≤ 1 + rawAltDepth x
  | .var _ => by simp [rawNegChildDepth, rawAltDepth]
  | .app ⟨0, _⟩ [a] => by simp [rawNegChildDepth, rawAltDepth]
  | .app ⟨0, _⟩ [] => by simp [rawNegChildDepth, rawAltDepth]
  | .app ⟨0, _⟩ (_ :: _ :: _) => by simp [rawNegChildDepth, rawAltDepth]
  | .app ⟨1, _⟩ _ => by simp [rawNegChildDepth, rawAltDepth]
  | .app ⟨2, _⟩ _ => by simp [rawNegChildDepth, rawAltDepth]
  | .app ⟨3, _⟩ _ => by simp [rawNegChildDepth, rawAltDepth]

private theorem rawDisjChildDepth_le_succ_altDepth :
    ∀ x : RawBasisForm gt24Basis, rawDisjChildDepth x ≤ 1 + rawAltDepth x
  | .var _ => by simp [rawDisjChildDepth, rawAltDepth]
  | .app ⟨1, _⟩ [a, b] => by simp [rawDisjChildDepth, rawAltDepth]
  | .app ⟨1, _⟩ [] => by simp [rawDisjChildDepth, rawAltDepth]
  | .app ⟨1, _⟩ [_] => by simp [rawDisjChildDepth, rawAltDepth]
  | .app ⟨1, _⟩ (_ :: _ :: _ :: _) => by simp [rawDisjChildDepth, rawAltDepth]
  | .app ⟨0, _⟩ _ => by simp [rawDisjChildDepth, rawAltDepth]
  | .app ⟨2, _⟩ _ => by simp [rawDisjChildDepth, rawAltDepth]
  | .app ⟨3, _⟩ _ => by simp [rawDisjChildDepth, rawAltDepth]

private theorem rawAltDepth_subst_mono_aux (τ : Nat → RawBasisForm gt24Basis) :
    ∀ φ : RawBasisForm gt24Basis,
      rawAltDepth φ ≤ rawAltDepth (φ.subst τ) ∧
      rawNegChildDepth φ ≤ rawNegChildDepth (φ.subst τ) ∧
      rawDisjChildDepth φ ≤ rawDisjChildDepth (φ.subst τ)
  | .var v => by
      simp only [RawBasisForm.subst, rawAltDepth, rawNegChildDepth, rawDisjChildDepth]
      exact ⟨Nat.zero_le _, rawNegChildDepth_ge_one (τ v), rawDisjChildDepth_ge_one (τ v)⟩
  | .app ⟨0, _⟩ [a] => by
      have iha := rawAltDepth_subst_mono_aux τ a
      simp only [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth, rawNegChildDepth,
        rawDisjChildDepth]
      exact ⟨iha.2.1, iha.2.1, by omega⟩
  | .app ⟨1, _⟩ [a, b] => by
      have iha := rawAltDepth_subst_mono_aux τ a
      have ihb := rawAltDepth_subst_mono_aux τ b
      simp only [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth, rawNegChildDepth,
        rawDisjChildDepth]
      have hmax : max (rawDisjChildDepth a) (rawDisjChildDepth b) ≤
          max (rawDisjChildDepth (a.subst τ)) (rawDisjChildDepth (b.subst τ)) := by
        have := iha.2.2; have := ihb.2.2; omega
      exact ⟨hmax, by omega, hmax⟩
  | .app ⟨0, _⟩ [] => by simp [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth,
      rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨0, _⟩ (_ :: _ :: _) => by simp [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth,
      rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨1, _⟩ [] => by simp [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth,
      rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨1, _⟩ [_] => by simp [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth,
      rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨1, _⟩ (_ :: _ :: _ :: _) => by simp [RawBasisForm.subst, RawBasisForm.substList,
      rawAltDepth, rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨2, _⟩ _ => by simp [RawBasisForm.subst, rawAltDepth, rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨3, _⟩ _ => by simp [RawBasisForm.subst, rawAltDepth, rawNegChildDepth, rawDisjChildDepth]

/-- **Substitution Monotonicity of `altDepth` (`[P2-GT24-MGU-DEPTH-BOUND]`):**
applying any substitution `τ` to a formula `φ` never decreases its alternation depth. -/
theorem altDepth_le_subst (τ : Nat → BasisForm gt24Basis) (φ : BasisForm gt24Basis) :
    altDepth φ ≤ altDepth (φ.subst τ) :=
  (rawAltDepth_subst_mono_aux (fun v => (τ v).val) φ.val).1

/-- A `gt24Basis` formula is a leaf if it is a variable or a nullary constant `0`/`1`. -/
def isGtLeaf (φ : BasisForm gt24Basis) : Prop :=
  (∃ v, φ = .var v) ∨ φ = gtZero ∨ φ = gtOne

private theorem rawAltDepth_subst_leaf_aux (g : Nat → BasisForm gt24Basis)
    (hg : ∀ v, isGtLeaf (g v)) :
    ∀ φ : RawBasisForm gt24Basis,
      rawAltDepth (φ.subst fun v => (g v).val) = rawAltDepth φ ∧
      rawNegChildDepth (φ.subst fun v => (g v).val) = rawNegChildDepth φ ∧
      rawDisjChildDepth (φ.subst fun v => (g v).val) = rawDisjChildDepth φ
  | .var v => by
      rcases hg v with ⟨w, hw⟩ | hw | hw <;>
        simp [RawBasisForm.subst, hw, BasisForm.var, gtZero, gtOne, rawAltDepth,
          rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨0, _⟩ [a] => by
      have iha := rawAltDepth_subst_leaf_aux g hg a
      simp [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth, rawNegChildDepth,
        rawDisjChildDepth, iha.2.1]
  | .app ⟨1, _⟩ [a, b] => by
      have iha := rawAltDepth_subst_leaf_aux g hg a
      have ihb := rawAltDepth_subst_leaf_aux g hg b
      simp [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth, rawNegChildDepth,
        rawDisjChildDepth, iha.2.2, ihb.2.2]
  | .app ⟨0, _⟩ [] => by simp [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth,
      rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨0, _⟩ (_ :: _ :: _) => by simp [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth,
      rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨1, _⟩ [] => by simp [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth,
      rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨1, _⟩ [_] => by simp [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth,
      rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨1, _⟩ (_ :: _ :: _ :: _) => by simp [RawBasisForm.subst, RawBasisForm.substList,
      rawAltDepth, rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨2, _⟩ _ => by simp [RawBasisForm.subst, rawAltDepth, rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨3, _⟩ _ => by simp [RawBasisForm.subst, rawAltDepth, rawNegChildDepth, rawDisjChildDepth]

/-- **Leaf-Grounding Depth Invariance (`[P2-GT24-MGU-DEPTH-BOUND]`):**
substituting every variable by a leaf (`var`, `gtZero`, or `gtOne`) preserves `altDepth` exactly. -/
theorem altDepth_subst_leaf (g : Nat → BasisForm gt24Basis) (hg : ∀ v, isGtLeaf (g v))
    (φ : BasisForm gt24Basis) : altDepth (φ.subst g) = altDepth φ :=
  (rawAltDepth_subst_leaf_aux g hg φ.val).1

private theorem rawAltDepth_subst_add_aux (σ : Nat → RawBasisForm gt24Basis) (M : Nat)
    (hσ : ∀ v, rawAltDepth (σ v) ≤ M) :
    ∀ φ : RawBasisForm gt24Basis,
      rawAltDepth (φ.subst σ) ≤ rawAltDepth φ + M ∧
      rawNegChildDepth (φ.subst σ) ≤ rawNegChildDepth φ + M ∧
      rawDisjChildDepth (φ.subst σ) ≤ rawDisjChildDepth φ + M
  | .var v => by
      have hv := hσ v
      have hn := rawNegChildDepth_le_succ_altDepth (σ v)
      have hd := rawDisjChildDepth_le_succ_altDepth (σ v)
      simp only [RawBasisForm.subst, rawAltDepth, rawNegChildDepth, rawDisjChildDepth]
      omega
  | .app ⟨0, _⟩ [a] => by
      have iha := rawAltDepth_subst_add_aux σ M hσ a
      simp only [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth, rawNegChildDepth,
        rawDisjChildDepth]
      exact ⟨iha.2.1, iha.2.1, by omega⟩
  | .app ⟨1, _⟩ [a, b] => by
      have iha := rawAltDepth_subst_add_aux σ M hσ a
      have ihb := rawAltDepth_subst_add_aux σ M hσ b
      simp only [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth, rawNegChildDepth,
        rawDisjChildDepth]
      have hmax : max (rawDisjChildDepth (a.subst σ)) (rawDisjChildDepth (b.subst σ)) ≤
          max (rawDisjChildDepth a) (rawDisjChildDepth b) + M := by
        have := iha.2.2; have := ihb.2.2; omega
      exact ⟨hmax, by omega, hmax⟩
  | .app ⟨0, _⟩ [] => by simp [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth,
      rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨0, _⟩ (_ :: _ :: _) => by simp [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth,
      rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨1, _⟩ [] => by simp [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth,
      rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨1, _⟩ [_] => by simp [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth,
      rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨1, _⟩ (_ :: _ :: _ :: _) => by simp [RawBasisForm.subst, RawBasisForm.substList,
      rawAltDepth, rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨2, _⟩ _ => by simp [RawBasisForm.subst, rawAltDepth, rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨3, _⟩ _ => by simp [RawBasisForm.subst, rawAltDepth, rawNegChildDepth, rawDisjChildDepth]

/-- Additive subadditivity of `altDepth` under substitution: if every `σ v` has `altDepth ≤ M`,
then `altDepth (φ.subst σ) ≤ altDepth φ + M`. -/
theorem altDepth_subst_le (σ : Nat → BasisForm gt24Basis) (M : Nat)
    (hσ : ∀ v, altDepth (σ v) ≤ M) (φ : BasisForm gt24Basis) :
    altDepth (φ.subst σ) ≤ altDepth φ + M :=
  (rawAltDepth_subst_add_aux (fun v => (σ v).val) M hσ φ.val).1

private theorem rawAltDepth_occurs_var_le (σ : Nat → RawBasisForm gt24Basis) :
    ∀ (φ : RawBasisForm gt24Basis), φ.wf = true → ∀ v : Nat, φ.occursIn v = true →
      rawAltDepth (σ v) ≤ rawAltDepth (φ.subst σ) ∧
      rawAltDepth (σ v) ≤ rawNegChildDepth (φ.subst σ) ∧
      rawAltDepth (σ v) ≤ rawDisjChildDepth (φ.subst σ)
  | .var w, _, v, hv => by
      have heq : v = w := of_decide_eq_true hv
      subst heq
      exact ⟨Nat.le_refl _, rawAltDepth_le_negChild (σ v), rawAltDepth_le_disjChild (σ v)⟩
  | .app ⟨0, _⟩ args, hwf, v, hv => by
      simp only [RawBasisForm.wf, gt24Basis, gt24Arity, Bool.and_eq_true, decide_eq_true_eq] at hwf
      rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩
      · have h := of_decide_eq_true hwf.1; exact absurd h (by decide)
      · have hawf : a.wf = true := by
          have h2 := hwf.2; simp only [RawBasisForm.wfList, Bool.and_true] at h2; exact h2
        have hva : a.occursIn v = true := by
          simpa [RawBasisForm.occursIn, RawBasisForm.occursInList] using hv
        have iha := rawAltDepth_occurs_var_le σ a hawf v hva
        simp only [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth, rawNegChildDepth,
          rawDisjChildDepth]
        exact ⟨iha.2.1, iha.2.1, by omega⟩
      · have h := of_decide_eq_true hwf.1; cases h
  | .app ⟨1, _⟩ args, hwf, v, hv => by
      simp only [RawBasisForm.wf, gt24Basis, gt24Arity, Bool.and_eq_true, decide_eq_true_eq] at hwf
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      · have h := of_decide_eq_true hwf.1; exact absurd h (by decide)
      · have h := of_decide_eq_true hwf.1; cases h
      · have hwf2 := hwf.2
        simp only [RawBasisForm.wfList, Bool.and_eq_true, Bool.and_true] at hwf2
        have hv' : a.occursIn v = true ∨ b.occursIn v = true := by
          simpa [RawBasisForm.occursIn, RawBasisForm.occursInList, Bool.or_eq_true] using hv
        simp only [RawBasisForm.subst, RawBasisForm.substList, rawAltDepth, rawNegChildDepth,
          rawDisjChildDepth]
        have hle : rawAltDepth (σ v) ≤
            max (rawDisjChildDepth (a.subst σ)) (rawDisjChildDepth (b.subst σ)) := by
          rcases hv' with hva | hvb
          · exact le_trans (rawAltDepth_occurs_var_le σ a hwf2.1 v hva).2.2 (Nat.le_max_left _ _)
          · exact le_trans (rawAltDepth_occurs_var_le σ b hwf2.2 v hvb).2.2 (Nat.le_max_right _ _)
        exact ⟨hle, by omega, hle⟩
      · have h := of_decide_eq_true hwf.1; cases h
  | .app ⟨2, _⟩ args, hwf, v, hv => by
      simp only [RawBasisForm.wf, gt24Basis, gt24Arity, Bool.and_eq_true, decide_eq_true_eq] at hwf
      rcases args with _ | ⟨_, _⟩
      · simp [RawBasisForm.occursIn, RawBasisForm.occursInList] at hv
      · have h := of_decide_eq_true hwf.1; cases h
  | .app ⟨3, _⟩ args, hwf, v, hv => by
      simp only [RawBasisForm.wf, gt24Basis, gt24Arity, Bool.and_eq_true, decide_eq_true_eq] at hwf
      rcases args with _ | ⟨_, _⟩
      · simp [RawBasisForm.occursIn, RawBasisForm.occursInList] at hv
      · have h := of_decide_eq_true hwf.1; cases h

/-- Any variable occurring in `φ : BasisForm gt24Basis` has its substituted `altDepth`
bounded above by `altDepth (φ.subst σ)`. -/
theorem altDepth_occurs_var_le (σ : Nat → BasisForm gt24Basis) (φ : BasisForm gt24Basis)
    (v : Nat) (hv : φ.occursIn v = true) :
    altDepth (σ v) ≤ altDepth (φ.subst σ) :=
  (rawAltDepth_occurs_var_le (fun w => (σ w).val) φ.val φ.property v hv).1

/-- Maximum value of an arbitrary formula measure `f` across all lines of a `DAGFregeDeriv`. -/
def dagMaxMeasure {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {φ : BasisForm B} (f : BasisForm B → Nat) (d : DAGFregeDeriv B R Γ φ) : Nat :=
  (d.lines.map (fun l => f l.formula)).foldl max 0

/-- Maximum alternation depth across all lines of a `gt24Basis` DAG Frege derivation. -/
def dagMaxAltDepth {R : List (FregeRule gt24Basis)} {Γ : List (BasisForm gt24Basis)}
    {φ : BasisForm gt24Basis} (d : DAGFregeDeriv gt24Basis R Γ φ) : Nat :=
  dagMaxMeasure altDepth d

private theorem foldl_max_le_iff {α : Type*} (f : α → Nat) (xs : List α) (init M : Nat) :
    (xs.map f).foldl max init ≤ M ↔ init ≤ M ∧ ∀ x ∈ xs, f x ≤ M := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, ih, Nat.max_le, List.mem_cons]
      constructor
      · rintro ⟨⟨hi, hx⟩, hxs⟩
        exact ⟨hi, fun y hy => by rcases hy with rfl | hr; exact hx; exact hxs y hr⟩
      · rintro ⟨hi, hall⟩
        exact ⟨⟨hi, hall x (Or.inl rfl)⟩, fun y hy => hall y (Or.inr hy)⟩

/-- Linewise characterization of `dagMaxMeasure f d ≤ M`. -/
theorem dagMaxMeasure_le_iff {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (f : BasisForm B → Nat)
    (d : DAGFregeDeriv B R Γ φ) (M : Nat) :
    dagMaxMeasure f d ≤ M ↔ ∀ l ∈ d.lines, f l.formula ≤ M := by
  simp [dagMaxMeasure, foldl_max_le_iff]

/-- Linewise characterization of `dagMaxAltDepth d ≤ M`. -/
theorem dagMaxAltDepth_le_iff {R : List (FregeRule gt24Basis)} {Γ : List (BasisForm gt24Basis)}
    {φ : BasisForm gt24Basis} (d : DAGFregeDeriv gt24Basis R Γ φ) (M : Nat) :
    dagMaxAltDepth d ≤ M ↔ ∀ l ∈ d.lines, altDepth l.formula ≤ M :=
  dagMaxMeasure_le_iff altDepth d M

/-- Linewise characterization of `d.dagMaxDepth ≤ M` for any basis `B`. -/
theorem dagMaxDepth_le_iff {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) (M : Nat) :
    d.dagMaxDepth ≤ M ↔ ∀ l ∈ d.lines, l.formula.formDepth ≤ M := by
  simp [DAGFregeDeriv.dagMaxDepth, foldl_max_le_iff]

/-! ## Section 2: Shoenfield's Proof System (`shoenfieldRules`) & Implicational Completeness -/

/-- Rule 0 (Excluded middle): `⊢ ¬p ∨ p`. -/
def shRuleEM : FregeRule gt24Basis := ⟨[], gtOr (gtNeg (.var 0)) (.var 0)⟩
/-- Rule 1 (Weakening): `p ⊢ q ∨ p`. -/
def shRuleWeak : FregeRule gt24Basis := ⟨[.var 0], gtOr (.var 1) (.var 0)⟩
/-- Rule 2 (Cut): `p ∨ q, ¬p ∨ r ⊢ q ∨ r`. -/
def shRuleCut : FregeRule gt24Basis :=
  ⟨[gtOr (.var 0) (.var 1), gtOr (gtNeg (.var 0)) (.var 2)], gtOr (.var 1) (.var 2)⟩
/-- Rule 3 (Contraction): `p ∨ p ⊢ p`. -/
def shRuleContr : FregeRule gt24Basis := ⟨[gtOr (.var 0) (.var 0)], .var 0⟩
/-- Rule 4 (Associativity): `(p ∨ q) ∨ r ⊢ p ∨ (q ∨ r)`. -/
def shRuleAssoc : FregeRule gt24Basis :=
  ⟨[gtOr (gtOr (.var 0) (.var 1)) (.var 2)], gtOr (.var 0) (gtOr (.var 1) (.var 2))⟩
/-- Rule 5 (Constant `1`): `⊢ 1`. -/
def shRuleOne : FregeRule gt24Basis := ⟨[], gtOne⟩
/-- Rule 6 (Negated `0`): `⊢ ¬0`. -/
def shRuleNotZero : FregeRule gt24Basis := ⟨[], gtNeg gtZero⟩

/-- Shoenfield's `{¬, ∨, 0, 1}` propositional Frege rules (Shoenfield 1967, p. 26; GT '24 Sec. 5). -/
def shoenfieldRules : List (FregeRule gt24Basis) :=
  [shRuleEM, shRuleWeak, shRuleCut, shRuleContr, shRuleAssoc, shRuleOne, shRuleNotZero]

/-- Every rule in `shoenfieldRules` is semantically valid. -/
theorem shoenfieldRules_sound : ruleSetSound shoenfieldRules := by
  intro r hr
  simp only [shoenfieldRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro ρ _; simp [shRuleEM]
  · intro ρ h
    have h0 := h (.var 0) List.mem_cons_self
    simp only [shRuleWeak, eval_gtOr, BasisForm.eval_var] at h0 ⊢
    rw [h0]; simp
  · intro ρ h
    have h0 := h _ List.mem_cons_self
    have h1 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [shRuleCut, eval_gtOr, eval_gtNeg, BasisForm.eval_var] at h0 h1 ⊢
    cases hρ : ρ 0 <;> simp_all
  · intro ρ h
    have h0 := h _ List.mem_cons_self
    simp only [shRuleContr, eval_gtOr, BasisForm.eval_var] at h0 ⊢
    cases hρ : ρ 0 <;> simp_all
  · intro ρ h
    have h0 := h _ List.mem_cons_self
    simp only [shRuleAssoc, eval_gtOr, BasisForm.eval_var] at h0 ⊢
    cases h0v : ρ 0 <;> cases h1v : ρ 1 <;> cases h2v : ρ 2 <;> simp_all
  · intro ρ _; simp [shRuleOne]
  · intro ρ _; simp [shRuleNotZero]

/-! ### Printed Excluded-Middle Order Incompleteness Witness -/

/-- The rule list printed in GT '24 Section 5 with `p ∨ ¬p` in place of Shoenfield's `¬p ∨ p`. -/
def gt24PrintedShoenfieldRules : List (FregeRule gt24Basis) :=
  [ ⟨[], gtOr (.var 0) (gtNeg (.var 0))⟩,
    shRuleWeak, shRuleCut, shRuleContr, shRuleAssoc ]

/-- Rightmost-disjunct-is-negation syntactic invariant for `gt24Basis`. -/
def rawEndsWithNeg : RawBasisForm gt24Basis → Bool
  | .app ⟨0, _⟩ [_] => true
  | .app ⟨1, _⟩ [_, b] => rawEndsWithNeg b
  | _ => false

/-- **Formal Incompleteness Witness (`gt24_shoenfield_em_polarity_witness`):**
Every premise-free `TreeFregeProof` in `gt24PrintedShoenfieldRules` (using `p ∨ ¬p` instead of
Shoenfield's `¬p ∨ p`) satisfies `rawEndsWithNeg φ.val = true`, so the valid tautology
`¬x₀ ∨ x₀` is **unprovable** in `gt24PrintedShoenfieldRules`. -/
theorem gt24_shoenfield_em_polarity_witness :
    (∀ {φ : BasisForm gt24Basis},
      TreeFregeProof gt24Basis gt24PrintedShoenfieldRules φ → rawEndsWithNeg φ.val = true) ∧
    IsEmpty (TreeFregeProof gt24Basis gt24PrintedShoenfieldRules (gtOr (gtNeg (.var 0)) (.var 0))) := by
  have hinv : ∀ {φ : BasisForm gt24Basis},
      TreeFregeProof gt24Basis gt24PrintedShoenfieldRules φ → rawEndsWithNeg φ.val = true := by
    intro φ d
    induction d with
    | hyp hmem => cases hmem
    | @rule r hr σ children ih =>
        simp only [gt24PrintedShoenfieldRules, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact ih ⟨0, by decide⟩
        · exact ih ⟨1, by decide⟩
        · exact ih ⟨0, by decide⟩
        · exact ih ⟨0, by decide⟩
  refine ⟨hinv, ⟨fun d => ?_⟩⟩
  have h := hinv d
  cases h

/-! ### Shoenfield Derived Rules, Deduction Theorem, & Kalmár Completeness -/

private abbrev ShTree (Γ : List (BasisForm gt24Basis)) (φ : BasisForm gt24Basis) :=
  TreeFregeDeriv gt24Basis shoenfieldRules Γ φ

private def shEM {Γ : List (BasisForm gt24Basis)} (A : BasisForm gt24Basis) :
    ShTree Γ (gtOr (gtNeg A) A) :=
  TreeFregeDeriv.castConcl (by simp [shRuleEM])
    (.rule (r := shRuleEM) (by simp [shoenfieldRules]) (fun _ => A) (fun i => Fin.elim0 i))

private def shWeak {Γ : List (BasisForm gt24Basis)} (B : BasisForm gt24Basis)
    {A : BasisForm gt24Basis} (d : ShTree Γ A) : ShTree Γ (gtOr B A) :=
  let σ : Nat → BasisForm gt24Basis := fun v => if v = 0 then A else B
  TreeFregeDeriv.castConcl (by simp [shRuleWeak, σ])
    (.rule (r := shRuleWeak) (by simp [shoenfieldRules]) σ (fun i =>
      match i with
      | ⟨0, _⟩ => TreeFregeDeriv.castConcl (by simp [shRuleWeak, σ]) d))

private def shCut {Γ : List (BasisForm gt24Basis)} {A B C : BasisForm gt24Basis}
    (d1 : ShTree Γ (gtOr A B)) (d2 : ShTree Γ (gtOr (gtNeg A) C)) : ShTree Γ (gtOr B C) :=
  let σ : Nat → BasisForm gt24Basis := fun v => if v = 0 then A else if v = 1 then B else C
  TreeFregeDeriv.castConcl (by simp [shRuleCut, σ])
    (.rule (r := shRuleCut) (by simp [shoenfieldRules]) σ (fun i =>
      match i with
      | ⟨0, _⟩ => TreeFregeDeriv.castConcl (by simp [shRuleCut, σ]) d1
      | ⟨1, _⟩ => TreeFregeDeriv.castConcl (by simp [shRuleCut, σ]) d2))

private def shContr {Γ : List (BasisForm gt24Basis)} {A : BasisForm gt24Basis}
    (d : ShTree Γ (gtOr A A)) : ShTree Γ A :=
  TreeFregeDeriv.castConcl (by simp [shRuleContr])
    (.rule (r := shRuleContr) (by simp [shoenfieldRules]) (fun _ => A) (fun i =>
      match i with
      | ⟨0, _⟩ => TreeFregeDeriv.castConcl (by simp [shRuleContr]) d))

private def shAssoc {Γ : List (BasisForm gt24Basis)} {A B C : BasisForm gt24Basis}
    (d : ShTree Γ (gtOr (gtOr A B) C)) : ShTree Γ (gtOr A (gtOr B C)) :=
  let σ : Nat → BasisForm gt24Basis := fun v => if v = 0 then A else if v = 1 then B else C
  TreeFregeDeriv.castConcl (by simp [shRuleAssoc, σ])
    (.rule (r := shRuleAssoc) (by simp [shoenfieldRules]) σ (fun i =>
      match i with
      | ⟨0, _⟩ => TreeFregeDeriv.castConcl (by simp [shRuleAssoc, σ]) d))

private def shOne {Γ : List (BasisForm gt24Basis)} : ShTree Γ gtOne :=
  TreeFregeDeriv.castConcl (by simp [shRuleOne])
    (.rule (r := shRuleOne) (by simp [shoenfieldRules]) BasisForm.var (fun i => Fin.elim0 i))

private def shNotZero {Γ : List (BasisForm gt24Basis)} : ShTree Γ (gtNeg gtZero) :=
  TreeFregeDeriv.castConcl (by simp [shRuleNotZero])
    (.rule (r := shRuleNotZero) (by simp [shoenfieldRules]) BasisForm.var (fun i => Fin.elim0 i))

private def shComm {Γ : List (BasisForm gt24Basis)} {A B : BasisForm gt24Basis}
    (d : ShTree Γ (gtOr A B)) : ShTree Γ (gtOr B A) :=
  shCut d (shEM A)

private def shWeakR {Γ : List (BasisForm gt24Basis)} (B : BasisForm gt24Basis)
    {A : BasisForm gt24Basis} (d : ShTree Γ A) : ShTree Γ (gtOr A B) :=
  shComm (shWeak B d)

private def shAssocR {Γ : List (BasisForm gt24Basis)} {A B C : BasisForm gt24Basis}
    (d : ShTree Γ (gtOr A (gtOr B C))) : ShTree Γ (gtOr (gtOr A B) C) :=
  shComm (shAssoc (shComm (shAssoc (shComm d))))

private def shMP {Γ : List (BasisForm gt24Basis)} {A B : BasisForm gt24Basis}
    (dA : ShTree Γ A) (dImp : ShTree Γ (gtOr (gtNeg A) B)) : ShTree Γ B :=
  shContr (shCut (shWeakR B dA) dImp)

private def shDNE {Γ : List (BasisForm gt24Basis)} {A : BasisForm gt24Basis}
    (d : ShTree Γ (gtNeg (gtNeg A))) : ShTree Γ A :=
  shContr (shCut (shEM A) (shWeakR A d))

private def shDNI {Γ : List (BasisForm gt24Basis)} {A : BasisForm gt24Basis}
    (d : ShTree Γ A) : ShTree Γ (gtNeg (gtNeg A)) :=
  shContr (shCut (shWeakR (gtNeg (gtNeg A)) d) (shComm (shEM (gtNeg A))))

private def shOrContrR {Γ : List (BasisForm gt24Basis)} {Y X : BasisForm gt24Basis}
    (d : ShTree Γ (gtOr Y (gtOr X X))) : ShTree Γ (gtOr Y X) :=
  let h1 : ShTree Γ (gtOr X (gtOr Y X)) := shComm (shAssocR d)
  let h2 : ShTree Γ (gtOr (gtNeg X) (gtOr Y X)) :=
    shComm (shAssocR (shWeak Y (shComm (shEM X))))
  shContr (shCut h1 h2)

private def shContr3 {Γ : List (BasisForm gt24Basis)} {X : BasisForm gt24Basis}
    (d : ShTree Γ (gtOr (gtOr X X) X)) : ShTree Γ X :=
  shContr (shOrContrR (shComm d))

private def shSwapLeft {Γ : List (BasisForm gt24Basis)} {A B C : BasisForm gt24Basis}
    (d : ShTree Γ (gtOr A (gtOr B C))) : ShTree Γ (gtOr B (gtOr A C)) :=
  let X := gtOr B (gtOr A C)
  let hA : ShTree Γ (gtOr (gtNeg A) X) :=
    shComm (shAssocR (shWeak B (shComm (shAssoc (shWeakR C (shEM A))))))
  let hB : ShTree Γ (gtOr (gtNeg B) X) := shAssoc (shWeakR (gtOr A C) (shEM B))
  let hC : ShTree Γ (gtOr (gtNeg C) X) :=
    shComm (shAssocR (shWeak B (shAssocR (shWeak A (shComm (shEM C))))))
  let c1 : ShTree Γ (gtOr B (gtOr C X)) := shAssoc (shCut d hA)
  let c2 : ShTree Γ (gtOr C (gtOr X X)) := shAssoc (shCut c1 hB)
  shContr3 (shCut c2 hC)

private def shPullDup {Γ : List (BasisForm gt24Basis)} {A B C : BasisForm gt24Basis}
    (d : ShTree Γ (gtOr A (gtOr B (gtOr A C)))) : ShTree Γ (gtOr A (gtOr B C)) :=
  let X := gtOr A (gtOr B C)
  let hA : ShTree Γ (gtOr (gtNeg A) X) := shAssoc (shWeakR (gtOr B C) (shEM A))
  let hB : ShTree Γ (gtOr (gtNeg B) X) := shSwapLeft (shWeak A (shAssoc (shWeakR C (shEM B))))
  let hC : ShTree Γ (gtOr (gtNeg C) X) := shSwapLeft (shWeak A (shSwapLeft (shWeak B (shEM C))))
  let u1 : ShTree Γ (gtOr B (gtOr (gtOr A C) X)) := shAssoc (shCut d hA)
  let u2 : ShTree Γ (gtOr (gtOr A C) X) := shOrContrR (shAssoc (shCut u1 hB))
  let u3 : ShTree Γ (gtOr A (gtOr C X)) := shAssoc u2
  let u4 : ShTree Γ (gtOr C X) := shOrContrR (shAssoc (shCut u3 hA))
  shContr (shCut u4 hC)

private def shPullOutR {Γ : List (BasisForm gt24Basis)} {P Q R S : BasisForm gt24Basis}
    (d : ShTree Γ (gtOr P (gtOr Q (gtOr R S)))) : ShTree Γ (gtOr S (gtOr P (gtOr Q R))) :=
  let X := gtOr S (gtOr P (gtOr Q R))
  let hP : ShTree Γ (gtOr (gtNeg P) X) :=
    shSwapLeft (shWeak S (shAssoc (shWeakR (gtOr Q R) (shEM P))))
  let hQ : ShTree Γ (gtOr (gtNeg Q) X) :=
    shSwapLeft (shWeak S (shSwapLeft (shWeak P (shAssoc (shWeakR R (shEM Q))))))
  let hR : ShTree Γ (gtOr (gtNeg R) X) :=
    shSwapLeft (shWeak S (shSwapLeft (shWeak P (shSwapLeft (shWeak Q (shEM R))))))
  let hS : ShTree Γ (gtOr (gtNeg S) X) := shAssoc (shWeakR (gtOr P (gtOr Q R)) (shEM S))
  let u1 : ShTree Γ (gtOr Q (gtOr (gtOr R S) X)) := shAssoc (shCut d hP)
  let u2 : ShTree Γ (gtOr (gtOr R S) X) := shOrContrR (shAssoc (shCut u1 hQ))
  let u3 : ShTree Γ (gtOr R (gtOr S X)) := shAssoc u2
  let u4 : ShTree Γ (gtOr S X) := shOrContrR (shAssoc (shCut u3 hR))
  shContr (shCut u4 hS)

/-- **Deduction Theorem for Shoenfield's System (`shDeduct`):**
any derivation `A :: Γ ⊢ B` compiles to `Γ ⊢ ¬A ∨ B`. -/
def shDeduct {Γ : List (BasisForm gt24Basis)} {A : BasisForm gt24Basis} :
    {B : BasisForm gt24Basis} → ShTree (A :: Γ) B → ShTree Γ (gtOr (gtNeg A) B)
  | B, .hyp hmem =>
      if h : B = A then TreeFregeDeriv.castConcl (by rw [h]) (shEM A)
      else
        have hΓ : B ∈ Γ := by
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact False.elim (h rfl)
          · exact hrest
        shWeak (gtNeg A) (.hyp hΓ)
  | _, @TreeFregeDeriv.rule _ _ _ r hr σ children =>
      if h0 : r = shRuleEM then
        TreeFregeDeriv.castConcl (by simp [h0, shRuleEM]) (shWeak (gtNeg A) (shEM (σ 0)))
      else if h1 : r = shRuleWeak then
        let d0 : ShTree Γ (gtOr (gtNeg A) (σ 0)) :=
          TreeFregeDeriv.castConcl (by simp [h1, shRuleWeak])
            (shDeduct (children ⟨0, by simp [h1, shRuleWeak]⟩))
        TreeFregeDeriv.castConcl (by simp [h1, shRuleWeak]) (shSwapLeft (shWeak (σ 1) d0))
      else if h2 : r = shRuleCut then
        let d0 : ShTree Γ (gtOr (gtNeg A) (gtOr (σ 0) (σ 1))) :=
          TreeFregeDeriv.castConcl (by simp [h2, shRuleCut])
            (shDeduct (children ⟨0, by simp [h2, shRuleCut]⟩))
        let d1 : ShTree Γ (gtOr (gtNeg A) (gtOr (gtNeg (σ 0)) (σ 2))) :=
          TreeFregeDeriv.castConcl (by simp [h2, shRuleCut])
            (shDeduct (children ⟨1, by simp [h2, shRuleCut]⟩))
        let c1 : ShTree Γ (gtOr (gtOr (gtNeg A) (σ 1)) (gtOr (gtNeg A) (σ 2))) :=
          shCut (shSwapLeft d0) (shSwapLeft d1)
        let c2 : ShTree Γ (gtOr (gtNeg A) (gtOr (σ 1) (gtOr (gtNeg A) (σ 2)))) := shAssoc c1
        TreeFregeDeriv.castConcl (by simp [h2, shRuleCut]) (shPullDup c2)
      else if h3 : r = shRuleContr then
        let d0 : ShTree Γ (gtOr (gtNeg A) (gtOr (σ 0) (σ 0))) :=
          TreeFregeDeriv.castConcl (by simp [h3, shRuleContr])
            (shDeduct (children ⟨0, by simp [h3, shRuleContr]⟩))
        TreeFregeDeriv.castConcl (by simp [h3, shRuleContr]) (shOrContrR d0)
      else if h4 : r = shRuleAssoc then
        let d0 : ShTree Γ (gtOr (gtNeg A) (gtOr (gtOr (σ 0) (σ 1)) (σ 2))) :=
          TreeFregeDeriv.castConcl (by simp [h4, shRuleAssoc])
            (shDeduct (children ⟨0, by simp [h4, shRuleAssoc]⟩))
        let e1 : ShTree Γ (gtOr (gtOr (σ 0) (σ 1)) (gtOr (σ 2) (gtNeg A))) :=
          shAssoc (shComm d0)
        let e2 : ShTree Γ (gtOr (σ 0) (gtOr (σ 1) (gtOr (σ 2) (gtNeg A)))) := shAssoc e1
        TreeFregeDeriv.castConcl (by simp [h4, shRuleAssoc]) (shPullOutR e2)
      else if h5 : r = shRuleOne then
        TreeFregeDeriv.castConcl (by simp [h5, shRuleOne]) (shWeak (gtNeg A) shOne)
      else if h6 : r = shRuleNotZero then
        TreeFregeDeriv.castConcl (by simp [h6, shRuleNotZero]) (shWeak (gtNeg A) shNotZero)
      else
        False.elim (by
          simp only [shoenfieldRules, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction)

private def shDeductImp {Γ : List (BasisForm gt24Basis)} {A B : BasisForm gt24Basis}
    (d : ShTree (A :: Γ) B) : ShTree Γ (gt24Ops.imp A B) :=
  TreeFregeDeriv.castConcl (gt24Ops_imp_eq A B).symm (shDeduct d)

private def shExFalso {Γ : List (BasisForm gt24Basis)} {A : BasisForm gt24Basis}
    (B : BasisForm gt24Basis) (dA : ShTree Γ A) (dNA : ShTree Γ (gtNeg A)) : ShTree Γ B :=
  shContr (shCut (shWeakR B dA) (shWeakR B dNA))

private def shoenfieldPureKernel : PureHilbertKernel gt24Basis shoenfieldRules gt24Ops where
  mp := shMP (.hyp List.mem_cons_self)
    (TreeFregeDeriv.castConcl (gt24Ops_imp_eq (.var 0) (.var 1))
      (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))
  kAxiom := shDeductImp (shDeductImp (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))
  sAxiom :=
    shDeductImp (shDeductImp (shDeductImp
      (shMP
        (shMP (.hyp List.mem_cons_self)
          (TreeFregeDeriv.castConcl (gt24Ops_imp_eq _ _)
            (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
        (TreeFregeDeriv.castConcl (gt24Ops_imp_eq _ _)
          (shMP (.hyp List.mem_cons_self)
            (TreeFregeDeriv.castConcl (gt24Ops_imp_eq _ _)
              (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
  contraAxiom := by
    refine shDeductImp (shDeductImp ?_)
    have h1 : ShTree [.var 1, gt24Ops.imp (gt24Ops.neg (.var 0)) (gt24Ops.neg (.var 1))]
        (.var 1) := .hyp List.mem_cons_self
    have h2 : ShTree [.var 1, gt24Ops.imp (gt24Ops.neg (.var 0)) (gt24Ops.neg (.var 1))]
        (gtOr (gtNeg (gtNeg (.var 0))) (gtNeg (.var 1))) :=
      TreeFregeDeriv.castConcl
        (by rw [gt24Ops_imp_eq, gt24Ops_neg_eq, gt24Ops_neg_eq])
        (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    exact shDNE (shContr (shCut (shComm h2) (shWeakR (gtNeg (gtNeg (.var 0))) (shDNI h1))))

private def shoenfieldConn0 (b : Fin (gt24Basis.arity ⟨0, by decide⟩) → Bool) :
    TreeFregeProof gt24Basis shoenfieldRules
      (gt24Ops.impChain
        (List.ofFn fun i : Fin (gt24Basis.arity ⟨0, by decide⟩) =>
          if b i then .var i.val else gt24Ops.neg (.var i.val))
        (if gt24Basis.sem ⟨0, by decide⟩ b then BasisForm.app ⟨0, by decide⟩ (fun i => .var i.val)
         else gt24Ops.neg (BasisForm.app ⟨0, by decide⟩ (fun i => .var i.val)))) := by
  have hlist : (List.ofFn fun i : Fin (gt24Basis.arity ⟨0, by decide⟩) =>
        if b i then BasisForm.var i.val else gt24Ops.neg (.var i.val)) =
      [if b ⟨0, by decide⟩ then .var 0 else gt24Ops.neg (.var 0)] := rfl
  have happ : BasisForm.app ⟨0, by decide⟩ (fun i => (.var i.val : BasisForm gt24Basis)) =
      gtNeg (.var 0) := BasisForm.ext rfl
  rw [hlist, happ]
  have hsem : gt24Basis.sem ⟨0, by decide⟩ b = !(b ⟨0, by decide⟩) := rfl
  rw [hsem]
  cases b ⟨0, by decide⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, BasisOps.impChain]
    exact shDeductImp (TreeFregeDeriv.castConcl (gt24Ops_neg_eq (.var 0)) (.hyp List.mem_cons_self))
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, BasisOps.impChain]
    exact shDeductImp
      (TreeFregeDeriv.castConcl (gt24Ops_neg_eq _).symm (shDNI (.hyp List.mem_cons_self)))

private def shoenfieldConn1 (b : Fin (gt24Basis.arity ⟨1, by decide⟩) → Bool) :
    TreeFregeProof gt24Basis shoenfieldRules
      (gt24Ops.impChain
        (List.ofFn fun i : Fin (gt24Basis.arity ⟨1, by decide⟩) =>
          if b i then .var i.val else gt24Ops.neg (.var i.val))
        (if gt24Basis.sem ⟨1, by decide⟩ b then BasisForm.app ⟨1, by decide⟩ (fun i => .var i.val)
         else gt24Ops.neg (BasisForm.app ⟨1, by decide⟩ (fun i => .var i.val)))) := by
  have hlist : (List.ofFn fun i : Fin (gt24Basis.arity ⟨1, by decide⟩) =>
        if b i then BasisForm.var i.val else gt24Ops.neg (.var i.val)) =
      [if b ⟨0, by decide⟩ then .var 0 else gt24Ops.neg (.var 0),
       if b ⟨1, by decide⟩ then .var 1 else gt24Ops.neg (.var 1)] := rfl
  have happ : BasisForm.app ⟨1, by decide⟩ (fun i => (.var i.val : BasisForm gt24Basis)) =
      gtOr (.var 0) (.var 1) := BasisForm.ext rfl
  rw [hlist, happ]
  have hsem : gt24Basis.sem ⟨1, by decide⟩ b = (b ⟨0, by decide⟩ || b ⟨1, by decide⟩) := rfl
  rw [hsem]
  cases b ⟨0, by decide⟩ <;> cases b ⟨1, by decide⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_self, BasisOps.impChain]
    refine shDeductImp (shDeductImp (TreeFregeDeriv.castConcl (gt24Ops_neg_eq _).symm ?_))
    have d0 : ShTree [gtOr (.var 0) (.var 1), gt24Ops.neg (.var 1), gt24Ops.neg (.var 0)]
        (gtNeg (.var 0)) :=
      TreeFregeDeriv.castConcl (gt24Ops_neg_eq (.var 0))
        (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have d1 : ShTree [gtOr (.var 0) (.var 1), gt24Ops.neg (.var 1), gt24Ops.neg (.var 0)]
        (gtNeg (.var 1)) :=
      TreeFregeDeriv.castConcl (gt24Ops_neg_eq (.var 1))
        (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    have hv1 : ShTree [gtOr (.var 0) (.var 1), gt24Ops.neg (.var 1), gt24Ops.neg (.var 0)]
        (.var 1) :=
      shContr (shCut (.hyp List.mem_cons_self) (shWeakR (.var 1) d0))
    exact shContr (shDeduct (shExFalso (gtNeg (gtOr (.var 0) (.var 1))) hv1 d1))
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, BasisOps.impChain]
    exact shDeductImp (shDeductImp (shWeak (.var 0) (.hyp List.mem_cons_self)))
  · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_or, BasisOps.impChain]
    exact shDeductImp (shDeductImp
      (shWeakR (.var 1) (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
  · simp only [↓reduceIte, Bool.or_self, BasisOps.impChain]
    exact shDeductImp (shDeductImp (shWeak (.var 0) (.hyp List.mem_cons_self)))

private def shoenfieldConn2 (b : Fin (gt24Basis.arity ⟨2, by decide⟩) → Bool) :
    TreeFregeProof gt24Basis shoenfieldRules
      (gt24Ops.impChain
        (List.ofFn fun i : Fin (gt24Basis.arity ⟨2, by decide⟩) =>
          if b i then .var i.val else gt24Ops.neg (.var i.val))
        (if gt24Basis.sem ⟨2, by decide⟩ b then BasisForm.app ⟨2, by decide⟩ (fun i => .var i.val)
         else gt24Ops.neg (BasisForm.app ⟨2, by decide⟩ (fun i => .var i.val)))) := by
  have hlist : (List.ofFn fun i : Fin (gt24Basis.arity ⟨2, by decide⟩) =>
        if b i then BasisForm.var i.val else gt24Ops.neg (.var i.val)) = [] := rfl
  have happ : BasisForm.app ⟨2, by decide⟩ (fun i => (.var i.val : BasisForm gt24Basis)) =
      gtZero := BasisForm.ext rfl
  rw [hlist, happ]
  have hsem : gt24Basis.sem ⟨2, by decide⟩ b = false := rfl
  rw [hsem]
  simp only [Bool.false_eq_true, ↓reduceIte, BasisOps.impChain]
  exact TreeFregeDeriv.castConcl (gt24Ops_neg_eq gtZero).symm shNotZero

private def shoenfieldConn3 (b : Fin (gt24Basis.arity ⟨3, by decide⟩) → Bool) :
    TreeFregeProof gt24Basis shoenfieldRules
      (gt24Ops.impChain
        (List.ofFn fun i : Fin (gt24Basis.arity ⟨3, by decide⟩) =>
          if b i then .var i.val else gt24Ops.neg (.var i.val))
        (if gt24Basis.sem ⟨3, by decide⟩ b then BasisForm.app ⟨3, by decide⟩ (fun i => .var i.val)
         else gt24Ops.neg (BasisForm.app ⟨3, by decide⟩ (fun i => .var i.val)))) := by
  have hlist : (List.ofFn fun i : Fin (gt24Basis.arity ⟨3, by decide⟩) =>
        if b i then BasisForm.var i.val else gt24Ops.neg (.var i.val)) = [] := rfl
  have happ : BasisForm.app ⟨3, by decide⟩ (fun i => (.var i.val : BasisForm gt24Basis)) =
      gtOne := BasisForm.ext rfl
  rw [hlist, happ]
  have hsem : gt24Basis.sem ⟨3, by decide⟩ b = true := rfl
  rw [hsem]
  simp only [↓reduceIte, BasisOps.impChain]
  exact shOne

/-- Constructive `KalmarKernel` proving implicational completeness of Shoenfield's system. -/
def shoenfieldKalmarKernel : KalmarKernel gt24Basis shoenfieldRules gt24Ops where
  toPureHilbertKernel := shoenfieldPureKernel
  connAx := fun ⟨c, hc⟩ => match c, hc with
    | 0, _ => shoenfieldConn0
    | 1, _ => shoenfieldConn1
    | 2, _ => shoenfieldConn2
    | 3, _ => shoenfieldConn3
    | n + 4, hc => False.elim (by exact absurd (show n + 4 < 4 from hc) (by omega))

/-- **Verified `FregeSystem` instance for Shoenfield's `{¬, ∨, 0, 1}` system.** -/
theorem shoenfieldFregeSystem : FregeSystem gt24Basis shoenfieldRules :=
  ⟨gt24Basis_functionallyComplete,
   shoenfieldRules_sound,
   implicationallyComplete_of_kalmar shoenfieldKalmarKernel⟩

/-! ## Section 3: Constructive Robinson MGU Unification (`Proposition 3`, Krajíček Lemma 4.4.6) -/

mutual
  /-- Finite set of all AST subformulas of a `RawBasisForm B`. -/
  def rawSubforms {B : ConnectiveSig} : RawBasisForm B → Finset (RawBasisForm B)
    | .var v => {.var v}
    | .app c args => insert (.app c args) (rawSubformsList args)

  /-- Union of `rawSubforms` across an argument list. -/
  def rawSubformsList {B : ConnectiveSig} : List (RawBasisForm B) → Finset (RawBasisForm B)
    | [] => ∅
    | x :: xs => rawSubforms x ∪ rawSubformsList xs
end

private theorem rawSubformsList_eq_biUnion {B : ConnectiveSig} (args : List (RawBasisForm B)) :
    ∀ ψ : RawBasisForm B, ψ ∈ rawSubformsList args ↔ ∃ a ∈ args, ψ ∈ rawSubforms a := by
  induction args with
  | nil => intro ψ; simp [rawSubformsList]
  | cons a as ih =>
      intro ψ
      simp only [rawSubformsList, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨b, hb, hψ⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨b, Or.inr hb, hψ⟩
      · rintro ⟨b, rfl | hb, hψ⟩
        · exact Or.inl hψ
        · exact Or.inr ⟨b, hb, hψ⟩

private theorem mem_rawSubforms_self {B : ConnectiveSig} (φ : RawBasisForm B) :
    φ ∈ rawSubforms φ := by
  cases φ <;> simp [rawSubforms]

private theorem rawSubforms_trans {B : ConnectiveSig} :
    ∀ (φ ψ χ : RawBasisForm B), ψ ∈ rawSubforms φ → χ ∈ rawSubforms ψ → χ ∈ rawSubforms φ
  | .var v, ψ, χ, h1, h2 => by
      simp only [rawSubforms, Finset.mem_singleton] at h1
      subst h1; exact h2
  | .app c args, ψ, χ, h1, h2 => by
      simp only [rawSubforms, Finset.mem_insert] at h1 ⊢
      rcases h1 with rfl | hmem
      · simpa [rawSubforms] using h2
      · rw [rawSubformsList_eq_biUnion] at hmem
        obtain ⟨a, ha, hψa⟩ := hmem
        exact Or.inr ((rawSubformsList_eq_biUnion args χ).mpr
          ⟨a, ha, rawSubforms_trans a ψ χ hψa h2⟩)
termination_by φ => sizeOf φ

private theorem rawSubforms_card_le_formSize {B : ConnectiveSig} :
    ∀ φ : RawBasisForm B, (rawSubforms φ).card ≤ φ.formSize
  | .var v => by simp [rawSubforms, RawBasisForm.formSize]
  | .app c args => by
      have hlist : ∀ xs : List (RawBasisForm B),
          (∀ x ∈ xs, (rawSubforms x).card ≤ x.formSize) →
          (rawSubformsList xs).card ≤ RawBasisForm.formSizeList xs := by
        intro xs
        induction xs with
        | nil => intro _; simp [rawSubformsList, RawBasisForm.formSizeList]
        | cons x xs ih =>
            intro hxs
            have hx := hxs x List.mem_cons_self
            have hrest := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
            have hun := Finset.card_union_le (rawSubforms x) (rawSubformsList xs)
            simp only [rawSubformsList, RawBasisForm.formSizeList]
            omega
      have hsub := hlist args (fun a _ => rawSubforms_card_le_formSize a)
      have hins := Finset.card_insert_le (.app c args) (rawSubformsList args)
      simp only [rawSubforms, RawBasisForm.formSize]
      omega
termination_by φ => sizeOf φ

private theorem occursIn_of_mem_rawSubforms {B : ConnectiveSig} :
    ∀ (φ ψ : RawBasisForm B) (v : Nat), ψ ∈ rawSubforms φ → ψ.occursIn v = true →
      φ.occursIn v = true
  | .var w, ψ, v, h1, h2 => by
      simp only [rawSubforms, Finset.mem_singleton] at h1
      subst h1; exact h2
  | .app c args, ψ, v, h1, h2 => by
      simp only [rawSubforms, Finset.mem_insert] at h1
      rcases h1 with rfl | hmem
      · exact h2
      · obtain ⟨a, ha, hψa⟩ := (rawSubformsList_eq_biUnion args ψ).mp hmem
        have hva := occursIn_of_mem_rawSubforms a ψ v hψa h2
        have hgo : ∀ xs : List (RawBasisForm B), a ∈ xs → RawBasisForm.occursInList v xs = true := by
          intro xs hax
          induction xs with
          | nil => cases hax
          | cons y ys ih =>
              rcases List.mem_cons.mp hax with rfl | hys
              · simp [RawBasisForm.occursInList, hva]
              · simp [RawBasisForm.occursInList, ih hys]
        exact hgo args ha
termination_by φ => sizeOf φ

/-- Subformula-closure predicate on a finite set of `RawBasisForm B`. -/
def RawSubClosed {B : ConnectiveSig} (S : Finset (RawBasisForm B)) : Prop :=
  ∀ φ ∈ S, ∀ ψ ∈ rawSubforms φ, ψ ∈ S

private theorem rawSubClosed_single {B : ConnectiveSig} (φ : RawBasisForm B) :
    RawSubClosed (rawSubforms φ) :=
  fun ψ hψ χ hχ => rawSubforms_trans φ ψ χ hψ hχ

private theorem rawSubClosed_union {B : ConnectiveSig} {S₁ S₂ : Finset (RawBasisForm B)}
    (h1 : RawSubClosed S₁) (h2 : RawSubClosed S₂) : RawSubClosed (S₁ ∪ S₂) := by
  intro φ hφ ψ hψ
  rcases Finset.mem_union.mp hφ with h | h
  · exact Finset.mem_union_left _ (h1 φ h ψ hψ)
  · exact Finset.mem_union_right _ (h2 φ h ψ hψ)

private theorem substList_eq_map_local {B : ConnectiveSig} (σ : Nat → RawBasisForm B) :
    ∀ xs : List (RawBasisForm B), RawBasisForm.substList σ xs = xs.map (RawBasisForm.subst σ)
  | [] => rfl
  | x :: xs => by simp [RawBasisForm.substList, substList_eq_map_local σ xs]

private theorem rawSubClosed_subst_single_aux {B : ConnectiveSig} {S : Finset (RawBasisForm B)}
    (hS : RawSubClosed S) (v : Nat) {t : RawBasisForm B} (htS : t ∈ S)
    (hno : t.occursIn v = false) :
    ∀ φ : RawBasisForm B, φ ∈ S →
      ∀ ψ ∈ rawSubforms (φ.subst (fun w => if w = v then t else .var w)),
        ψ ∈ S.image (RawBasisForm.subst (fun w => if w = v then t else .var w))
  | .var w, hφ, ψ, hψ => by
      let σ : Nat → RawBasisForm B := fun u => if u = v then t else .var u
      by_cases hw : w = v
      · subst hw
        simp only [RawBasisForm.subst, ↓reduceIte] at hψ
        have hψS : ψ ∈ S := hS t htS ψ hψ
        have hψno : ψ.occursIn w = false := by
          cases h : ψ.occursIn w with
          | false => rfl
          | true =>
              have := occursIn_of_mem_rawSubforms t ψ w hψ h
              rw [hno] at this; cases this
        have hfix : ψ.subst σ = ψ := by
          calc ψ.subst σ
              = ψ.subst RawBasisForm.var := RawBasisForm.subst_congr_occurs ψ (fun u hu => by
                  have hne : u ≠ w := by intro heq; subst heq; rw [hψno] at hu; cases hu
                  simp [σ, hne])
            _ = ψ := RawBasisForm.subst_var ψ
        exact Finset.mem_image.mpr ⟨ψ, hψS, hfix⟩
      · simp only [RawBasisForm.subst, hw, ↓reduceIte, rawSubforms, Finset.mem_singleton] at hψ
        subst hψ
        exact Finset.mem_image.mpr ⟨.var w, hφ, by simp [RawBasisForm.subst, hw]⟩
  | .app c args, hφ, ψ, hψ => by
      simp only [RawBasisForm.subst, rawSubforms, Finset.mem_insert] at hψ
      rcases hψ with rfl | hmem
      · exact Finset.mem_image.mpr ⟨.app c args, hφ, rfl⟩
      · obtain ⟨b, hb, hψb⟩ := (rawSubformsList_eq_biUnion _ ψ).mp hmem
        rw [substList_eq_map_local] at hb
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        have haS : a ∈ S := hS (.app c args) hφ a
          (by simp only [rawSubforms, Finset.mem_insert]
              exact Or.inr ((rawSubformsList_eq_biUnion args a).mpr
                ⟨a, ha, mem_rawSubforms_self a⟩))
        exact rawSubClosed_subst_single_aux hS v htS hno a haS ψ hψb
termination_by φ => sizeOf φ

private theorem rawSubClosed_subst_single {B : ConnectiveSig} {S : Finset (RawBasisForm B)}
    (hS : RawSubClosed S) (v : Nat) {t : RawBasisForm B} (htS : t ∈ S)
    (hno : t.occursIn v = false) :
    RawSubClosed (S.image (RawBasisForm.subst (fun w => if w = v then t else .var w))) := by
  intro φ hφ ψ hψ
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hφ
  exact rawSubClosed_subst_single_aux hS v htS hno u hu ψ hψ

private theorem rawSubClosed_subst_varMap_aux {B : ConnectiveSig} {S : Finset (RawBasisForm B)}
    (hS : RawSubClosed S) (f : Nat → Nat) :
    ∀ φ : RawBasisForm B, φ ∈ S →
      ∀ ψ ∈ rawSubforms (φ.subst (fun w => .var (f w))),
        ψ ∈ S.image (RawBasisForm.subst (fun w => .var (f w)))
  | .var w, hφ, ψ, hψ => by
      simp only [RawBasisForm.subst, rawSubforms, Finset.mem_singleton] at hψ
      subst hψ
      exact Finset.mem_image.mpr ⟨.var w, hφ, rfl⟩
  | .app c args, hφ, ψ, hψ => by
      simp only [RawBasisForm.subst, rawSubforms, Finset.mem_insert] at hψ
      rcases hψ with rfl | hmem
      · exact Finset.mem_image.mpr ⟨.app c args, hφ, rfl⟩
      · obtain ⟨b, hb, hψb⟩ := (rawSubformsList_eq_biUnion _ ψ).mp hmem
        rw [substList_eq_map_local] at hb
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        have haS : a ∈ S := hS (.app c args) hφ a
          (by simp only [rawSubforms, Finset.mem_insert]
              exact Or.inr ((rawSubformsList_eq_biUnion args a).mpr
                ⟨a, ha, mem_rawSubforms_self a⟩))
        exact rawSubClosed_subst_varMap_aux hS f a haS ψ hψb
termination_by φ => sizeOf φ

private theorem rawSubClosed_subst_varMap {B : ConnectiveSig} {S : Finset (RawBasisForm B)}
    (hS : RawSubClosed S) (f : Nat → Nat) :
    RawSubClosed (S.image (RawBasisForm.subst (fun w => .var (f w)))) := by
  intro φ hφ ψ hψ
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hφ
  exact rawSubClosed_subst_varMap_aux hS f u hu ψ hψ

/-! ### Variable Sets & Well-Founded Robinson Unification -/

mutual
  /-- Finite set of variable indices occurring in `RawBasisForm B`. -/
  def rawVars {B : ConnectiveSig} : RawBasisForm B → Finset Nat
    | .var v => {v}
    | .app _ args => rawVarsList args

  /-- Union of `rawVars` across an argument list. -/
  def rawVarsList {B : ConnectiveSig} : List (RawBasisForm B) → Finset Nat
    | [] => ∅
    | x :: xs => rawVars x ∪ rawVarsList xs
end

private theorem mem_rawVars_iff {B : ConnectiveSig} :
    ∀ (φ : RawBasisForm B) (v : Nat), v ∈ rawVars φ ↔ φ.occursIn v = true
  | .var w, v => by simp [rawVars, RawBasisForm.occursIn]
  | .app c args, v => by
      have hlist : ∀ xs : List (RawBasisForm B),
          (∀ x ∈ xs, v ∈ rawVars x ↔ x.occursIn v = true) →
          (v ∈ rawVarsList xs ↔ RawBasisForm.occursInList v xs = true) := by
        intro xs
        induction xs with
        | nil => intro _; simp [rawVarsList, RawBasisForm.occursInList]
        | cons x xs ih =>
            intro hxs
            simp only [rawVarsList, RawBasisForm.occursInList, Finset.mem_union, Bool.or_eq_true,
              hxs x List.mem_cons_self, ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
      exact hlist args (fun x _ => mem_rawVars_iff x v)
termination_by φ => sizeOf φ

private theorem rawVars_subst_subset {B : ConnectiveSig} (σ : Nat → RawBasisForm B)
    (v : Nat) (t : RawBasisForm B) (hσ : ∀ w, σ w = if w = v then t else .var w) :
    ∀ (φ : RawBasisForm B) (u : Nat), u ∈ rawVars (φ.subst σ) →
      (u ∈ rawVars φ ∧ u ≠ v) ∨ u ∈ rawVars t
  | .var w, u, hu => by
      rw [RawBasisForm.subst, hσ] at hu
      by_cases hw : w = v
      · simp only [hw, ↓reduceIte] at hu; exact Or.inr hu
      · simp only [hw, ↓reduceIte, rawVars, Finset.mem_singleton] at hu
        subst hu; exact Or.inl ⟨by simp [rawVars], hw⟩
  | .app c args, u, hu => by
      have hlist : ∀ xs : List (RawBasisForm B),
          (∀ x ∈ xs, u ∈ rawVars (x.subst σ) → (u ∈ rawVars x ∧ u ≠ v) ∨ u ∈ rawVars t) →
          u ∈ rawVarsList (RawBasisForm.substList σ xs) →
          (u ∈ rawVarsList xs ∧ u ≠ v) ∨ u ∈ rawVars t := by
        intro xs
        induction xs with
        | nil => intro _ h; simp [RawBasisForm.substList, rawVarsList] at h
        | cons x xs ih =>
            intro hxs h
            simp only [RawBasisForm.substList, rawVarsList, Finset.mem_union] at h ⊢
            rcases h with hx | hrest
            · rcases hxs x List.mem_cons_self hx with ⟨h1, h2⟩ | ht
              · exact Or.inl ⟨Or.inl h1, h2⟩
              · exact Or.inr ht
            · rcases ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hrest with ⟨h1, h2⟩ | ht
              · exact Or.inl ⟨Or.inr h1, h2⟩
              · exact Or.inr ht
      exact hlist args (fun x _ => rawVars_subst_subset σ v t hσ x u) hu
termination_by φ => sizeOf φ

private abbrev RawEqSys (B : ConnectiveSig) := List (RawBasisForm B × RawBasisForm B)

private def eqUnifies {B : ConnectiveSig} (τ : Nat → RawBasisForm B) (E : RawEqSys B) : Prop :=
  ∀ p ∈ E, p.1.subst τ = p.2.subst τ

private def eqVars {B : ConnectiveSig} : RawEqSys B → Finset Nat
  | [] => ∅
  | (a, b) :: rest => rawVars a ∪ rawVars b ∪ eqVars rest

private def eqMetaVars {B : ConnectiveSig} (V_base : Nat) (E : RawEqSys B) : Finset Nat :=
  (eqVars E).filter (fun v => V_base ≤ v)

private def eqSize {B : ConnectiveSig} : RawEqSys B → Nat
  | [] => 0
  | (a, b) :: rest => a.formSize + b.formSize + eqSize rest

private def eqSwapScore {B : ConnectiveSig} (V_base : Nat) : RawEqSys B → Nat
  | [] => 0
  | (.var v, _) :: rest => (if V_base ≤ v then 0 else 1) + eqSwapScore V_base rest
  | (.app _ _, _) :: rest => 1 + eqSwapScore V_base rest

private theorem formSize_lt_app_subst {B : ConnectiveSig} (τ : Nat → RawBasisForm B)
    (c : Fin B.numConns) (args : List (RawBasisForm B)) (v : Nat)
    (hv : (RawBasisForm.app c args).occursIn v = true) :
    (τ v).formSize < ((RawBasisForm.app c args).subst τ).formSize := by
  have hmem : ∃ a ∈ args, a.occursIn v = true := by
    have hgo : ∀ xs : List (RawBasisForm B),
        RawBasisForm.occursInList v xs = true → ∃ a ∈ xs, a.occursIn v = true := by
      intro xs h
      induction xs with
      | nil => cases h
      | cons y ys ih =>
          simp only [RawBasisForm.occursInList, Bool.or_eq_true] at h
          rcases h with hy | hys
          · exact ⟨y, List.mem_cons_self, hy⟩
          · obtain ⟨a, ha, hva⟩ := ih hys
            exact ⟨a, List.mem_cons_of_mem _ ha, hva⟩
    exact hgo args hv
  obtain ⟨a, ha, hva⟩ := hmem
  have hle := RawBasisForm.formSize_occurs_var_le τ a v hva
  have hsub_le : (a.subst τ).formSize ≤
      RawBasisForm.formSizeList (RawBasisForm.substList τ args) := by
    clear hv hva hle
    induction args with
    | nil => cases ha
    | cons y ys ih =>
        rcases List.mem_cons.mp ha with rfl | hys
        · simp only [RawBasisForm.substList, RawBasisForm.formSizeList]; omega
        · have := ih hys; simp only [RawBasisForm.substList, RawBasisForm.formSizeList]; omega
  simp only [RawBasisForm.subst, RawBasisForm.formSize]
  omega

private theorem eqVars_zip_subset {B : ConnectiveSig} :
    ∀ (xs ys : List (RawBasisForm B)),
      eqVars (List.zip xs ys) ⊆ rawVarsList xs ∪ rawVarsList ys
  | [], _ => by simp [eqVars]
  | _, [] => by simp [eqVars]
  | x :: xs, y :: ys => by
      intro u hu
      simp only [List.zip_cons_cons, eqVars, Finset.mem_union] at hu
      simp only [rawVarsList, Finset.mem_union]
      rcases hu with (hx | hy) | hrest
      · exact Or.inl (Or.inl hx)
      · exact Or.inr (Or.inl hy)
      · rcases Finset.mem_union.mp (eqVars_zip_subset xs ys hrest) with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h2)

private theorem eqSize_zip_le {B : ConnectiveSig} :
    ∀ (xs ys : List (RawBasisForm B)),
      eqSize (List.zip xs ys) ≤ RawBasisForm.formSizeList xs + RawBasisForm.formSizeList ys
  | [], _ => by simp [eqSize]
  | _, [] => by simp [eqSize]
  | x :: xs, y :: ys => by
      have ih := eqSize_zip_le xs ys
      simp only [List.zip_cons_cons, eqSize, RawBasisForm.formSizeList]
      omega

private theorem eqVars_append {B : ConnectiveSig} (E₁ E₂ : RawEqSys B) :
    eqVars (E₁ ++ E₂) = eqVars E₁ ∪ eqVars E₂ := by
  induction E₁ with
  | nil => simp [eqVars]
  | cons p ps ih => rcases p with ⟨a, b⟩; simp only [List.cons_append, eqVars, ih, Finset.union_assoc]

private theorem eqSize_append {B : ConnectiveSig} (E₁ E₂ : RawEqSys B) :
    eqSize (E₁ ++ E₂) = eqSize E₁ + eqSize E₂ := by
  induction E₁ with
  | nil => simp [eqSize]
  | cons p ps ih => rcases p with ⟨a, b⟩; simp only [List.cons_append, eqSize, ih]; omega

private theorem eqMetaVars_subst_card_lt {B : ConnectiveSig} (V_base : Nat) (v : Nat)
    (hv : V_base ≤ v) (b : RawBasisForm B) (hno : b.occursIn v = false) (rest : RawEqSys B) :
    let σ : Nat → RawBasisForm B := fun w => if w = v then b else .var w
    (eqMetaVars V_base (rest.map fun p => (p.1.subst σ, p.2.subst σ))).card <
      (eqMetaVars V_base ((.var v, b) :: rest)).card := by
  intro σ
  have hv_mem : v ∈ eqMetaVars V_base ((.var v, b) :: rest) := by
    simp [eqMetaVars, eqVars, rawVars, hv]
  have hv_nin : v ∉ eqMetaVars V_base (rest.map fun p => (p.1.subst σ, p.2.subst σ)) := by
    intro hmem
    have hvars : v ∈ eqVars (rest.map fun p => (p.1.subst σ, p.2.subst σ)) :=
      (Finset.mem_filter.mp hmem).1
    have hno_raw : v ∉ rawVars b := fun h => by
      have := (mem_rawVars_iff b v).mp h; rw [hno] at this; cases this
    have hgo : ∀ E : RawEqSys B, v ∉ eqVars (E.map fun p => (p.1.subst σ, p.2.subst σ)) := by
      intro E
      induction E with
      | nil => simp [eqVars]
      | cons p ps ih =>
          rcases p with ⟨x, y⟩
          simp only [List.map_cons, eqVars, Finset.mem_union, not_or]
          refine ⟨⟨fun hx => ?_, fun hy => ?_⟩, ih⟩
          · rcases rawVars_subst_subset σ v b (fun _ => rfl) x v hx with ⟨_, hne⟩ | hb
            · exact hne rfl
            · exact hno_raw hb
          · rcases rawVars_subst_subset σ v b (fun _ => rfl) y v hy with ⟨_, hne⟩ | hb
            · exact hne rfl
            · exact hno_raw hb
    exact hgo rest hvars
  have hsub : eqMetaVars V_base (rest.map fun p => (p.1.subst σ, p.2.subst σ)) ⊆
      eqMetaVars V_base ((.var v, b) :: rest) := by
    intro u hu
    obtain ⟨huv, huV⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨?_, huV⟩
    simp only [eqVars, Finset.mem_union]
    have hgo : ∀ E : RawEqSys B,
        u ∈ eqVars (E.map fun p => (p.1.subst σ, p.2.subst σ)) → u ∈ rawVars b ∨ u ∈ eqVars E := by
      intro E
      induction E with
      | nil => intro h; simp [eqVars] at h
      | cons p ps ih =>
          rcases p with ⟨x, y⟩
          intro h
          simp only [List.map_cons, eqVars, Finset.mem_union] at h ⊢
          rcases h with (hx | hy) | hps
          · rcases rawVars_subst_subset σ v b (fun _ => rfl) x u hx with ⟨h1, _⟩ | hb
            · exact Or.inr (Or.inl (Or.inl h1))
            · exact Or.inl hb
          · rcases rawVars_subst_subset σ v b (fun _ => rfl) y u hy with ⟨h1, _⟩ | hb
            · exact Or.inr (Or.inl (Or.inr h1))
            · exact Or.inl hb
          · rcases ih hps with hb | hr
            · exact Or.inl hb
            · exact Or.inr (Or.inr hr)
    rcases hgo rest huv with hb | hr
    · exact Or.inl (Or.inr hb)
    · exact Or.inr hr
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq =>
    hv_nin (heq ▸ hv_mem)⟩)

private theorem substList_inj {B : ConnectiveSig} (τ : Nat → RawBasisForm B) :
    ∀ (xs ys : List (RawBasisForm B)),
      RawBasisForm.substList τ xs = RawBasisForm.substList τ ys →
      xs.length = ys.length ∧ ∀ p ∈ List.zip xs ys, p.1.subst τ = p.2.subst τ
  | [], [], _ => ⟨rfl, fun _ h => by simp at h⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
      simp only [RawBasisForm.substList, List.cons.injEq] at h
      have ih := substList_inj τ xs ys h.2
      refine ⟨by simp [ih.1], fun p hp => ?_⟩
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hrest
      · exact h.1
      · exact ih.2 p hrest

private theorem substList_eq_of_zip {B : ConnectiveSig} (μ : Nat → RawBasisForm B) :
    ∀ (xs ys : List (RawBasisForm B)),
      xs.length = ys.length → (∀ p ∈ List.zip xs ys, p.1.subst μ = p.2.subst μ) →
      RawBasisForm.substList μ xs = RawBasisForm.substList μ ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, hlen, hzip => by
      simp only [RawBasisForm.substList, List.cons.injEq]
      refine ⟨hzip (x, y) (by simp),
        substList_eq_of_zip μ xs ys (by simp at hlen; exact hlen)
          (fun p hp => hzip p (by simp [hp]))⟩

private theorem wfList_mem {B : ConnectiveSig} :
    ∀ (xs : List (RawBasisForm B)), RawBasisForm.wfList xs = true → ∀ x ∈ xs, x.wf = true
  | [], _, _, hx => False.elim (List.not_mem_nil hx)
  | y :: ys, hw, x, hx => by
      simp only [RawBasisForm.wfList, Bool.and_eq_true] at hw
      rcases List.mem_cons.mp hx with rfl | hys
      · exact hw.1
      · exact wfList_mem ys hw.2 x hys

private theorem unify_lex_of_card_lt {B : ConnectiveSig} (V_base : Nat)
    (E₁ E₂ : RawEqSys B)
    (hcard : (eqMetaVars V_base E₁).card < (eqMetaVars V_base E₂).card) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
      ((eqMetaVars V_base E₁).card, eqSize E₁, eqSwapScore V_base E₁)
      ((eqMetaVars V_base E₂).card, eqSize E₂, eqSwapScore V_base E₂) :=
  Prod.Lex.left _ _ hcard

private theorem unify_lex_of_card_le_sz_lt {B : ConnectiveSig} (V_base : Nat)
    (E₁ E₂ : RawEqSys B)
    (hcard : (eqMetaVars V_base E₁).card ≤ (eqMetaVars V_base E₂).card)
    (hsz : eqSize E₁ < eqSize E₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
      ((eqMetaVars V_base E₁).card, eqSize E₁, eqSwapScore V_base E₁)
      ((eqMetaVars V_base E₂).card, eqSize E₂, eqSwapScore V_base E₂) := by
  by_cases hlt : (eqMetaVars V_base E₁).card < (eqMetaVars V_base E₂).card
  · exact Prod.Lex.left _ _ hlt
  · have heq : (eqMetaVars V_base E₁).card = (eqMetaVars V_base E₂).card := by omega
    exact heq ▸ Prod.Lex.right _ (Prod.Lex.left _ _ hsz)

private theorem unify_lex_of_swap {B : ConnectiveSig} (V_base : Nat)
    (E₁ E₂ : RawEqSys B)
    (hcard : (eqMetaVars V_base E₁).card = (eqMetaVars V_base E₂).card)
    (hsz : eqSize E₁ = eqSize E₂)
    (hsw : eqSwapScore V_base E₁ < eqSwapScore V_base E₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
      ((eqMetaVars V_base E₁).card, eqSize E₁, eqSwapScore V_base E₁)
      ((eqMetaVars V_base E₂).card, eqSize E₂, eqSwapScore V_base E₂) := by
  rw [hcard]; exact Prod.Lex.right _ (by rw [hsz]; exact Prod.Lex.right _ hsw)

private def unifyRec {B : ConnectiveSig} (V_base : Nat) (τ₀ : Nat → RawBasisForm B)
    (hRigid : ∀ v < V_base, τ₀ v = .var v)
    (E : RawEqSys B) (hUnif : eqUnifies τ₀ E)
    (hWf : ∀ p ∈ E, p.1.wf = true ∧ p.2.wf = true)
    (S : Finset (RawBasisForm B)) (hClosed : RawSubClosed S)
    (hInS : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ S) :
    { μ : Nat → RawBasisForm B //
      (∀ v, (μ v).wf = true) ∧
      (∀ v < V_base, μ v = .var v) ∧
      (∀ v, (μ v).subst τ₀ = τ₀ v) ∧
      eqUnifies μ E ∧
      RawSubClosed (S.image (RawBasisForm.subst μ)) } :=
  match E, hUnif, hWf, hInS with
  | [], _, _, _ =>
      ⟨RawBasisForm.var, fun _ => rfl, fun _ _ => rfl, fun _ => rfl,
       fun _ h => False.elim (List.not_mem_nil h),
       by have : S.image (RawBasisForm.subst RawBasisForm.var) = S := by ext x; simp
          rw [this]; exact hClosed⟩
  | (.var v, b') :: rest, hUnif, hWf, hInS =>
      if hab : RawBasisForm.var v = b' then
        have hlt_meta : (eqMetaVars V_base rest).card ≤
            (eqMetaVars V_base ((.var v, b') :: rest)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (fun _ hu => by simp [eqVars, hu]))
        have hlt_sz : eqSize rest < eqSize ((.var v, b') :: rest) := by
          simp only [eqSize, RawBasisForm.formSize]; omega
        have res := unifyRec V_base τ₀ hRigid rest
          (fun p hp => hUnif p (List.mem_cons_of_mem _ hp))
          (fun p hp => hWf p (List.mem_cons_of_mem _ hp))
          S hClosed (fun p hp => hInS p (List.mem_cons_of_mem _ hp))
        ⟨res.val, res.property.1, res.property.2.1, res.property.2.2.1,
         fun p hp => by
           rcases List.mem_cons.mp hp with rfl | hr
           · rw [hab]
           · exact res.property.2.2.2.1 p hr,
         res.property.2.2.2.2⟩
      else if hv : V_base ≤ v then
        have hτeq : τ₀ v = b'.subst τ₀ := hUnif (.var v, b') List.mem_cons_self
        have hno : b'.occursIn v = false := by
          cases hocc : b'.occursIn v with
          | false => rfl
          | true =>
              exfalso
              cases b' with
              | var w => exact hab (congrArg RawBasisForm.var (of_decide_eq_true hocc))
              | app c args =>
                  have hlt := formSize_lt_app_subst τ₀ c args v hocc
                  rw [← hτeq] at hlt; exact Nat.lt_irrefl _ hlt
        let σ : Nat → RawBasisForm B := fun w => if w = v then b' else .var w
        let rest' : RawEqSys B := rest.map fun p => (p.1.subst σ, p.2.subst σ)
        let S' : Finset (RawBasisForm B) := S.image (RawBasisForm.subst σ)
        have hbwf : b'.wf = true := (hWf (.var v, b') List.mem_cons_self).2
        have hbS : b' ∈ S := (hInS (.var v, b') List.mem_cons_self).2
        have hσwf : ∀ w, (σ w).wf = true := fun w => by
          dsimp only [σ]; split_ifs; exact hbwf; rfl
        have hστ : ∀ w, (σ w).subst τ₀ = τ₀ w := fun w => by
          dsimp only [σ]; split_ifs with hw
          · subst hw; exact hτeq.symm
          · rfl
        have hUnif' : eqUnifies τ₀ rest' := by
          intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          rw [RawBasisForm.subst_comp, RawBasisForm.subst_comp]
          have hcg : ∀ x : RawBasisForm B,
              x.subst (fun w => (σ w).subst τ₀) = x.subst τ₀ := fun x =>
            RawBasisForm.subst_congr_occurs x (fun w _ => hστ w)
          rw [hcg, hcg]; exact hUnif q (List.mem_cons_of_mem _ hq)
        have hWf' : ∀ p ∈ rest', p.1.wf = true ∧ p.2.wf = true := by
          intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          have hqwf := hWf q (List.mem_cons_of_mem _ hq)
          exact ⟨RawBasisForm.wf_subst σ hσwf q.1 hqwf.1,
                 RawBasisForm.wf_subst σ hσwf q.2 hqwf.2⟩
        have hClosed' : RawSubClosed S' := rawSubClosed_subst_single hClosed v hbS hno
        have hInS' : ∀ p ∈ rest', p.1 ∈ S' ∧ p.2 ∈ S' := by
          intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          have hqS := hInS q (List.mem_cons_of_mem _ hq)
          exact ⟨Finset.mem_image_of_mem _ hqS.1, Finset.mem_image_of_mem _ hqS.2⟩
        have hcard_lt : (eqMetaVars V_base (rest.map fun p => (p.1.subst σ, p.2.subst σ))).card <
            (eqMetaVars V_base ((.var v, b') :: rest)).card :=
          eqMetaVars_subst_card_lt V_base v hv b' hno rest
        have res := unifyRec V_base τ₀ hRigid rest' hUnif' hWf' S' hClosed' hInS'
        let μ : Nat → RawBasisForm B := fun w => (σ w).subst res.val
        ⟨μ,
         fun w => RawBasisForm.wf_subst res.val res.property.1 (σ w) (hσwf w),
         fun w hw => by
           have hne : w ≠ v := by omega
           simp only [μ, σ, hne, ↓reduceIte, RawBasisForm.subst]
           exact res.property.2.1 w hw,
         fun w => by
           dsimp only [μ]; rw [RawBasisForm.subst_comp]
           calc (σ w).subst (fun u => (res.val u).subst τ₀)
               = (σ w).subst τ₀ :=
                   RawBasisForm.subst_congr_occurs (σ w) (fun u _ => res.property.2.2.1 u)
             _ = τ₀ w := hστ w,
         fun p hp => by
           rcases List.mem_cons.mp hp with rfl | hr
           · have hbfix : b'.subst σ = b' := by
               calc b'.subst σ
                   = b'.subst RawBasisForm.var := RawBasisForm.subst_congr_occurs b'
                       (fun u hu => by
                         have hne : u ≠ v := by
                           intro heq; subst heq; rw [hno] at hu; cases hu
                         simp [σ, hne])
                 _ = b' := RawBasisForm.subst_var b'
             simp only [RawBasisForm.subst, μ, σ, ↓reduceIte]
             rw [← RawBasisForm.subst_comp, hbfix]
           · have heq := res.property.2.2.2.1 _ (List.mem_map.mpr ⟨p, hr, rfl⟩)
             simpa only [RawBasisForm.subst_comp, μ] using heq,
         by
           have himg : S.image (RawBasisForm.subst μ) =
               S'.image (RawBasisForm.subst res.val) := by
             ext x; simp only [S', Finset.mem_image]
             constructor
             · rintro ⟨u, hu, rfl⟩
               exact ⟨u.subst σ, ⟨u, hu, rfl⟩, RawBasisForm.subst_comp σ res.val u⟩
             · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
               exact ⟨u, hu, (RawBasisForm.subst_comp σ res.val u).symm⟩
           rw [himg]; exact res.property.2.2.2.2⟩
      else
        match b', hab, hUnif, hWf, hInS with
        | .var w, hab, hUnif, hWf, hInS =>
            if hw : V_base ≤ w then
              have hlt_meta : (eqMetaVars V_base ((.var w, .var v) :: rest)).card =
                  (eqMetaVars V_base ((.var v, .var w) :: rest)).card := by
                congr 1; ext u; simp [eqMetaVars, eqVars]; tauto
              have hlt_sz : eqSize ((.var w, .var v) :: rest) =
                  eqSize ((.var v, .var w) :: rest) := by simp [eqSize]; omega
              have hlt_sw : eqSwapScore V_base ((.var w, .var v) :: rest) <
                  eqSwapScore V_base ((.var v, .var w) :: rest) := by
                simp [eqSwapScore, hv, hw]
              have res := unifyRec V_base τ₀ hRigid ((.var w, .var v) :: rest)
                (fun p hp => by
                  rcases List.mem_cons.mp hp with rfl | hr
                  · exact (hUnif (.var v, .var w) List.mem_cons_self).symm
                  · exact hUnif p (List.mem_cons_of_mem _ hr))
                (fun p hp => by
                  rcases List.mem_cons.mp hp with rfl | hr
                  · exact ⟨rfl, rfl⟩
                  · exact hWf p (List.mem_cons_of_mem _ hr))
                S hClosed
                (fun p hp => by
                  rcases List.mem_cons.mp hp with rfl | hr
                  · have h := hInS (.var v, .var w) List.mem_cons_self; exact ⟨h.2, h.1⟩
                  · exact hInS p (List.mem_cons_of_mem _ hr))
              ⟨res.val, res.property.1, res.property.2.1, res.property.2.2.1,
               fun p hp => by
                 rcases List.mem_cons.mp hp with rfl | hr
                 · exact (res.property.2.2.2.1 (.var w, .var v) List.mem_cons_self).symm
                 · exact res.property.2.2.2.1 p (List.mem_cons_of_mem _ hr),
               res.property.2.2.2.2⟩
            else
              False.elim (by
                have h := hUnif (.var v, .var w) List.mem_cons_self
                simp only [RawBasisForm.subst] at h
                rw [hRigid v (by omega), hRigid w (by omega)] at h
                exact hab h)
        | .app c args, _, hUnif, _, _ =>
            False.elim (by
              have h := hUnif (.var v, .app c args) List.mem_cons_self
              simp only [RawBasisForm.subst] at h
              rw [hRigid v (by omega)] at h; cases h)
  | (.app c₁ args₁, .var w) :: rest, hUnif, hWf, hInS =>
      if hw : V_base ≤ w then
        have hlt_meta : (eqMetaVars V_base ((.var w, .app c₁ args₁) :: rest)).card =
            (eqMetaVars V_base ((.app c₁ args₁, .var w) :: rest)).card := by
          congr 1; ext u; simp [eqMetaVars, eqVars]; tauto
        have hlt_sz : eqSize ((.var w, .app c₁ args₁) :: rest) =
            eqSize ((.app c₁ args₁, .var w) :: rest) := by simp [eqSize]; omega
        have hlt_sw : eqSwapScore V_base ((.var w, .app c₁ args₁) :: rest) <
            eqSwapScore V_base ((.app c₁ args₁, .var w) :: rest) := by
          simp [eqSwapScore, hw]
        have res := unifyRec V_base τ₀ hRigid ((.var w, .app c₁ args₁) :: rest)
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hr
            · exact (hUnif (.app c₁ args₁, .var w) List.mem_cons_self).symm
            · exact hUnif p (List.mem_cons_of_mem _ hr))
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hr
            · have h := hWf (.app c₁ args₁, .var w) List.mem_cons_self; exact ⟨h.2, h.1⟩
            · exact hWf p (List.mem_cons_of_mem _ hr))
          S hClosed
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hr
            · have h := hInS (.app c₁ args₁, .var w) List.mem_cons_self; exact ⟨h.2, h.1⟩
            · exact hInS p (List.mem_cons_of_mem _ hr))
        ⟨res.val, res.property.1, res.property.2.1, res.property.2.2.1,
         fun p hp => by
           rcases List.mem_cons.mp hp with rfl | hr
           · exact (res.property.2.2.2.1 (.var w, .app c₁ args₁) List.mem_cons_self).symm
           · exact res.property.2.2.2.1 p (List.mem_cons_of_mem _ hr),
         res.property.2.2.2.2⟩
      else
        False.elim (by
          have h := hUnif (.app c₁ args₁, .var w) List.mem_cons_self
          simp only [RawBasisForm.subst] at h
          rw [hRigid w (by omega)] at h; cases h)
  | (.app c₁ args₁, .app c₂ args₂) :: rest, hUnif, hWf, hInS =>
      have hτapp : RawBasisForm.app c₁ (RawBasisForm.substList τ₀ args₁) =
          RawBasisForm.app c₂ (RawBasisForm.substList τ₀ args₂) :=
        hUnif (.app c₁ args₁, .app c₂ args₂) List.mem_cons_self
      have hc_eq : c₁ = c₂ := by injection hτapp
      have hargs_eq : RawBasisForm.substList τ₀ args₁ = RawBasisForm.substList τ₀ args₂ := by
        injection hτapp
      have hzip := substList_inj τ₀ args₁ args₂ hargs_eq
      have hwf_ab := hWf (.app c₁ args₁, .app c₂ args₂) List.mem_cons_self
      have hwf1 : ∀ x ∈ args₁, x.wf = true :=
        wfList_mem args₁ ((Bool.and_eq_true _ _).mp hwf_ab.1).2
      have hwf2 : ∀ x ∈ args₂, x.wf = true :=
        wfList_mem args₂ ((Bool.and_eq_true _ _).mp hwf_ab.2).2
      have hlt_meta : (eqMetaVars V_base (List.zip args₁ args₂ ++ rest)).card ≤
          (eqMetaVars V_base ((.app c₁ args₁, .app c₂ args₂) :: rest)).card := by
        refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
        intro u hu
        rw [eqVars_append, Finset.mem_union] at hu
        simp only [eqVars, rawVars, Finset.mem_union]
        rcases hu with hz | hr
        · exact Or.inl (Finset.mem_union.mp (eqVars_zip_subset args₁ args₂ hz))
        · exact Or.inr hr
      have hlt_sz : eqSize (List.zip args₁ args₂ ++ rest) <
          eqSize ((.app c₁ args₁, .app c₂ args₂) :: rest) := by
        rw [eqSize_append]
        have hz := eqSize_zip_le args₁ args₂
        simp only [eqSize, RawBasisForm.formSize]; omega
      have res := unifyRec V_base τ₀ hRigid (List.zip args₁ args₂ ++ rest)
        (fun p hp => by
          rcases List.mem_append.mp hp with hz | hr
          · exact hzip.2 p hz
          · exact hUnif p (List.mem_cons_of_mem _ hr))
        (fun p hp => by
          rcases List.mem_append.mp hp with hz | hr
          · exact ⟨hwf1 p.1 (List.of_mem_zip hz).1, hwf2 p.2 (List.of_mem_zip hz).2⟩
          · exact hWf p (List.mem_cons_of_mem _ hr))
        S hClosed
        (fun p hp => by
          rcases List.mem_append.mp hp with hz | hr
          · have habS := hInS (.app c₁ args₁, .app c₂ args₂) List.mem_cons_self
            refine ⟨hClosed _ habS.1 p.1 ?_, hClosed _ habS.2 p.2 ?_⟩
            · simp only [rawSubforms, Finset.mem_insert]
              exact Or.inr ((rawSubformsList_eq_biUnion args₁ p.1).mpr
                ⟨p.1, (List.of_mem_zip hz).1, mem_rawSubforms_self p.1⟩)
            · simp only [rawSubforms, Finset.mem_insert]
              exact Or.inr ((rawSubformsList_eq_biUnion args₂ p.2).mpr
                ⟨p.2, (List.of_mem_zip hz).2, mem_rawSubforms_self p.2⟩)
          · exact hInS p (List.mem_cons_of_mem _ hr))
      ⟨res.val, res.property.1, res.property.2.1, res.property.2.2.1,
       fun p hp => by
         rcases List.mem_cons.mp hp with rfl | hr
         · rw [hc_eq]; simp only [RawBasisForm.subst]; congr 1
           exact substList_eq_of_zip res.val args₁ args₂ hzip.1
             (fun q hq => res.property.2.2.2.1 q (List.mem_append_left _ hq))
         · exact res.property.2.2.2.1 p (List.mem_append_right _ hr),
       res.property.2.2.2.2⟩
termination_by ((eqMetaVars V_base E).card, eqSize E, eqSwapScore V_base E)
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | exact unify_lex_of_card_lt V_base _ _ hcard_lt
    | exact unify_lex_of_card_le_sz_lt V_base _ _ hlt_meta hlt_sz
    | exact unify_lex_of_swap V_base _ _ hlt_meta hlt_sz hlt_sw

/-! ### Proposition 3: Applying Robinson MGU to `DAGFregeDeriv` -/

/-- Finite set of distinct AST subformulas of a well-formed `BasisForm B`. -/
def formSubforms {B : ConnectiveSig} (φ : BasisForm B) : Finset (RawBasisForm B) :=
  rawSubforms φ.val

/-- Union of `formSubforms` across a list of formulas. -/
def listSubforms {B : ConnectiveSig} : List (BasisForm B) → Finset (RawBasisForm B)
  | [] => ∅
  | x :: xs => formSubforms x ∪ listSubforms xs

/-- Distinct AST subformulas appearing anywhere across all lines of a `DAGFregeDeriv`. -/
def dagSubforms {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) : Finset (RawBasisForm B) :=
  listSubforms (d.lines.map DAGFregeLine.formula)

/-- Maximum AST size `r.size` across a finite rule set `R`. -/
def maxRuleSize {B : ConnectiveSig} (R : List (FregeRule B)) : Nat :=
  (R.map FregeRule.size).foldl max 0

private theorem le_maxRuleSize {B : ConnectiveSig} {R : List (FregeRule B)} {r : FregeRule B}
    (hr : r ∈ R) : r.size ≤ maxRuleSize R :=
  ((foldl_max_le_iff FregeRule.size R 0 (maxRuleSize R)).mp (Nat.le_refl _)).2 r hr

/-- Maximum `maxVarSucc` across all formulas in `Γ` and `φ`. -/
def ctxMaxVarSucc {B : ConnectiveSig} (Γ : List (BasisForm B)) (φ : BasisForm B) : Nat :=
  max φ.maxVarSucc ((Γ.map BasisForm.maxVarSucc).foldl max 0)

private theorem lt_ctxMaxVarSucc_of_mem {B : ConnectiveSig} {Γ : List (BasisForm B)}
    {φ ψ : BasisForm B} (hψ : ψ ∈ Γ) {v : Nat} (hv : ψ.occursIn v = true) :
    v < ctxMaxVarSucc Γ φ := by
  have h1 := BasisForm.lt_maxVarSucc_of_occursIn hv
  have h2 := ((foldl_max_le_iff BasisForm.maxVarSucc Γ 0
    ((Γ.map BasisForm.maxVarSucc).foldl max 0)).mp (Nat.le_refl _)).2 ψ hψ
  dsimp only [ctxMaxVarSucc]; omega

private theorem lt_ctxMaxVarSucc_concl {B : ConnectiveSig} {Γ : List (BasisForm B)}
    {φ : BasisForm B} {v : Nat} (hv : φ.occursIn v = true) :
    v < ctxMaxVarSucc Γ φ := by
  have h1 := BasisForm.lt_maxVarSucc_of_occursIn hv
  dsimp only [ctxMaxVarSucc]; omega

private def maxRuleVarSucc {B : ConnectiveSig} (R : List (FregeRule B)) : Nat :=
  (R.map fun r => max r.concl.maxVarSucc ((r.prems.map BasisForm.maxVarSucc).foldl max 0)).foldl
    max 1

private theorem rule_var_lt_maxRuleVarSucc {B : ConnectiveSig} {R : List (FregeRule B)}
    {r : FregeRule B} (hr : r ∈ R) :
    (∀ v, r.concl.occursIn v = true → v < maxRuleVarSucc R) ∧
    (∀ p ∈ r.prems, ∀ v, p.occursIn v = true → v < maxRuleVarSucc R) := by
  have hle := ((foldl_max_le_iff
    (fun r : FregeRule B => max r.concl.maxVarSucc ((r.prems.map BasisForm.maxVarSucc).foldl max 0))
    R 1 (maxRuleVarSucc R)).mp (Nat.le_refl _)).2 r hr
  refine ⟨fun v hv => Nat.lt_of_lt_of_le (BasisForm.lt_maxVarSucc_of_occursIn hv)
            (le_trans (Nat.le_max_left _ _) hle),
          fun p hp v hv => ?_⟩
  have h1 := BasisForm.lt_maxVarSucc_of_occursIn hv
  have h2 := ((foldl_max_le_iff BasisForm.maxVarSucc r.prems 0
    ((r.prems.map BasisForm.maxVarSucc).foldl max 0)).mp (Nat.le_refl _)).2 p hp
  have h3 : (r.prems.map BasisForm.maxVarSucc).foldl max 0 ≤ maxRuleVarSucc R :=
    le_trans (Nat.le_max_right _ _) hle
  omega

private theorem rawFormDepth_le_subst {B : ConnectiveSig} (τ : Nat → RawBasisForm B) :
    ∀ φ : RawBasisForm B, φ.formDepth ≤ (φ.subst τ).formDepth
  | .var _ => Nat.zero_le _
  | .app c [] => Nat.zero_le _
  | .app c (x :: xs) => by
      have hlist : ∀ ys : List (RawBasisForm B),
          (∀ y ∈ ys, y.formDepth ≤ (y.subst τ).formDepth) →
          RawBasisForm.formDepthList ys ≤
            RawBasisForm.formDepthList (RawBasisForm.substList τ ys) := by
        intro ys
        induction ys with
        | nil => intro _; exact Nat.le_refl 0
        | cons y ys ih =>
            intro hys
            have hy := hys y List.mem_cons_self
            have hrest := ih (fun z hz => hys z (List.mem_cons_of_mem _ hz))
            simp only [RawBasisForm.substList, RawBasisForm.formDepthList]; omega
      have h1 := rawFormDepth_le_subst τ x
      have h2 := hlist xs (fun y _ => rawFormDepth_le_subst τ y)
      simp only [RawBasisForm.subst, RawBasisForm.substList, RawBasisForm.formDepth,
        RawBasisForm.formDepthList]; omega
termination_by φ => sizeOf φ

private theorem rawFormDepth_subst_varMap {B : ConnectiveSig} (f : Nat → Nat) :
    ∀ φ : RawBasisForm B, (φ.subst fun v => .var (f v)).formDepth = φ.formDepth
  | .var _ => rfl
  | .app c [] => rfl
  | .app c (x :: xs) => by
      have hlist : ∀ ys : List (RawBasisForm B),
          (∀ y ∈ ys, (y.subst fun v => .var (f v)).formDepth = y.formDepth) →
          RawBasisForm.formDepthList (RawBasisForm.substList (fun v => .var (f v)) ys) =
            RawBasisForm.formDepthList ys := by
        intro ys
        induction ys with
        | nil => intro _; rfl
        | cons y ys ih =>
            intro hys
            simp only [RawBasisForm.substList, RawBasisForm.formDepthList,
              hys y List.mem_cons_self, ih (fun z hz => hys z (List.mem_cons_of_mem _ hz))]
      simp only [RawBasisForm.subst, RawBasisForm.substList, RawBasisForm.formDepth,
        RawBasisForm.formDepthList, rawFormDepth_subst_varMap f x,
        hlist xs (fun y _ => rawFormDepth_subst_varMap f y)]
termination_by φ => sizeOf φ

private theorem rawFormDepth_occurs_var_le {B : ConnectiveSig} (σ : Nat → RawBasisForm B) :
    ∀ (φ : RawBasisForm B) (v : Nat), φ.occursIn v = true →
      (σ v).formDepth ≤ (φ.subst σ).formDepth
  | .var w, v, hv => by
      have heq : v = w := of_decide_eq_true hv; subst heq; exact Nat.le_refl _
  | .app c [], v, hv => by simp [RawBasisForm.occursIn, RawBasisForm.occursInList] at hv
  | .app c (x :: xs), v, hv => by
      have hlist : ∀ ys : List (RawBasisForm B),
          (∀ y ∈ ys, y.occursIn v = true → (σ v).formDepth ≤ (y.subst σ).formDepth) →
          RawBasisForm.occursInList v ys = true →
          (σ v).formDepth ≤ RawBasisForm.formDepthList (RawBasisForm.substList σ ys) := by
        intro ys
        induction ys with
        | nil => intro _ h; cases h
        | cons y ys ih =>
            intro hys h
            simp only [RawBasisForm.occursInList, Bool.or_eq_true] at h
            simp only [RawBasisForm.substList, RawBasisForm.formDepthList]
            rcases h with hy | hrest
            · exact le_trans (hys y List.mem_cons_self hy) (Nat.le_max_left _ _)
            · exact le_trans (ih (fun z hz => hys z (List.mem_cons_of_mem _ hz)) hrest)
                (Nat.le_max_right _ _)
      have h2 := hlist (x :: xs) (fun y _ => rawFormDepth_occurs_var_le σ y v) hv
      simp only [RawBasisForm.subst, RawBasisForm.substList, RawBasisForm.formDepth] at h2 ⊢; omega
termination_by φ => sizeOf φ

private theorem rawSubforms_varMap_card_le {B : ConnectiveSig} (f : Nat → Nat)
    (φ : RawBasisForm B) :
    (rawSubforms (φ.subst fun v => .var (f v))).card ≤ φ.formSize := by
  have h1 := rawSubforms_card_le_formSize (φ.subst fun v => .var (f v))
  have h2 := RawBasisForm.formSize_subst_le (fun v => (.var (f v) : RawBasisForm B)) φ 1
    (Nat.le_refl 1) (fun _ _ => Nat.le_refl 1)
  simpa using le_trans h1 h2

private theorem rawSubClosed_listSubforms {B : ConnectiveSig} (xs : List (BasisForm B)) :
    RawSubClosed (listSubforms xs) := by
  induction xs with
  | nil => intro φ hφ; simp [listSubforms] at hφ
  | cons x xs ih => exact rawSubClosed_union (rawSubClosed_single x.val) ih

private theorem mem_listSubforms_of_mem {B : ConnectiveSig} {xs : List (BasisForm B)}
    {x : BasisForm B} (hx : x ∈ xs) : x.val ∈ listSubforms xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hys
      · exact Finset.mem_union_left _ (mem_rawSubforms_self x.val)
      · exact Finset.mem_union_right _ (ih hys)

private def stepSkelEqs {B : ConnectiveSig} (R : List (FregeRule B)) (Γ : List (BasisForm B))
    (V_base W : Nat) (i : Nat) (line : DAGFregeLine B) : RawEqSys B :=
  let lineVar : Nat := V_base + i * (W + 1)
  let metaOf : Nat → RawBasisForm B := fun w => .var (V_base + i * (W + 1) + 1 + w)
  match line.just with
  | .hyp j =>
      match Γ[j]? with
      | some g => [(.var lineVar, g.val)]
      | none => []
  | .rule rIdx _ premLines =>
      match R[rIdx]? with
      | some r =>
          (.var lineVar, r.concl.val.subst metaOf) ::
            (List.zip premLines r.prems).map fun (p, prem) =>
              (.var (V_base + p * (W + 1)), prem.val.subst metaOf)
      | none => []

private def stepSkelSubforms {B : ConnectiveSig} (R : List (FregeRule B))
    (V_base W : Nat) (i : Nat) (line : DAGFregeLine B) : Finset (RawBasisForm B) :=
  let lineVar : Nat := V_base + i * (W + 1)
  let metaOf : Nat → RawBasisForm B := fun w => .var (V_base + i * (W + 1) + 1 + w)
  match line.just with
  | .hyp _ => rawSubforms (.var lineVar)
  | .rule rIdx _ _ =>
      match R[rIdx]? with
      | some r =>
          rawSubforms (.var lineVar) ∪
            (rawSubforms (r.concl.val.subst metaOf) ∪
              r.prems.foldl (fun acc prem => acc ∪ rawSubforms (prem.val.subst metaOf)) ∅)
      | none => rawSubforms (.var lineVar)

private theorem stepSkelSubforms_card_le {B : ConnectiveSig} (R : List (FregeRule B))
    (V_base W i : Nat) (line : DAGFregeLine B) :
    (stepSkelSubforms R V_base W i line).card ≤ maxRuleSize R + 1 := by
  dsimp only [stepSkelSubforms]
  cases hj : line.just with
  | hyp _ => simp [rawSubforms]
  | rule rIdx _ _ =>
      dsimp only
      cases hr : R[rIdx]? with
      | none => simp [rawSubforms]
      | some r =>
          dsimp only
          have hrmem : r ∈ R := List.mem_of_getElem? hr
          have hrle : r.size ≤ maxRuleSize R := le_maxRuleSize hrmem
          have hfold : ∀ (ps : List (BasisForm B)) (acc : Finset (RawBasisForm B)) (f : Nat → Nat),
              (ps.foldl (fun a p => a ∪ rawSubforms (p.val.subst fun w => .var (f w))) acc).card ≤
                acc.card + (ps.map BasisForm.formSize).sum := by
            intro ps
            induction ps with
            | nil => intro acc _; simp
            | cons p ps ih =>
                intro acc f
                simp only [List.foldl_cons, List.map_cons, List.sum_cons]
                have h1 := ih (acc ∪ rawSubforms (p.val.subst fun w => .var (f w))) f
                have h2 := Finset.card_union_le acc (rawSubforms (p.val.subst fun w => .var (f w)))
                have h3 := rawSubforms_varMap_card_le f p.val
                have hp : p.formSize = p.val.formSize := rfl
                omega
          have h1 := Finset.card_union_le
            (rawSubforms (.var (V_base + i * (W + 1))))
            (rawSubforms (r.concl.val.subst fun w => .var (V_base + i * (W + 1) + 1 + w)) ∪
              r.prems.foldl (fun acc prem =>
                acc ∪ rawSubforms (prem.val.subst fun w => .var (V_base + i * (W + 1) + 1 + w))) ∅)
          have h1c : (rawSubforms (.var (V_base + i * (W + 1)) : RawBasisForm B)).card = 1 := by
            simp [rawSubforms]
          have h2 := Finset.card_union_le
            (rawSubforms (r.concl.val.subst fun w => .var (V_base + i * (W + 1) + 1 + w)))
            (r.prems.foldl (fun acc prem =>
              acc ∪ rawSubforms (prem.val.subst fun w => .var (V_base + i * (W + 1) + 1 + w))) ∅)
          have h3 := rawSubforms_varMap_card_le (fun w => V_base + i * (W + 1) + 1 + w) r.concl.val
          have h4 := hfold r.prems ∅ (fun w => V_base + i * (W + 1) + 1 + w)
          simp only [Finset.card_empty, Nat.zero_add] at h4
          have hsz : r.size = r.concl.val.formSize + (r.prems.map BasisForm.formSize).sum := rfl
          rw [hsz] at hrle
          omega

private theorem stepSkelSubforms_closed {B : ConnectiveSig} (R : List (FregeRule B))
    (V_base W i : Nat) (line : DAGFregeLine B) :
    RawSubClosed (stepSkelSubforms R V_base W i line) := by
  dsimp only [stepSkelSubforms]
  cases hj : line.just with
  | hyp _ => exact rawSubClosed_single (.var _)
  | rule rIdx _ _ =>
      dsimp only
      cases hr : R[rIdx]? with
      | none => exact rawSubClosed_single (.var _)
      | some r =>
          dsimp only
          have hfold_cl : ∀ (ps : List (BasisForm B)) (acc : Finset (RawBasisForm B))
              (f : Nat → Nat), RawSubClosed acc →
              RawSubClosed (ps.foldl
                (fun a p => a ∪ rawSubforms (p.val.subst fun w => .var (f w))) acc) := by
            intro ps
            induction ps with
            | nil => intro acc _ h; exact h
            | cons p ps ih =>
                intro acc f h
                exact ih _ f (rawSubClosed_union h (rawSubClosed_single _))
          exact rawSubClosed_union (rawSubClosed_single _)
            (rawSubClosed_union (rawSubClosed_single _)
              (hfold_cl r.prems ∅ _ (fun _ h => False.elim (Finset.notMem_empty _ h))))

private theorem mem_foldl_union {α : Type*} [DecidableEq α] {β : Type*}
    (g : β → Finset α) (xs : List β) (acc : Finset α) :
    (∀ a ∈ acc, a ∈ xs.foldl (fun s x => s ∪ g x) acc) ∧
    (∀ x ∈ xs, ∀ a ∈ g x, a ∈ xs.foldl (fun s y => s ∪ g y) acc) := by
  induction xs generalizing acc with
  | nil => exact ⟨fun _ h => h, fun _ h => by cases h⟩
  | cons y ys ih =>
      simp only [List.foldl_cons]
      refine ⟨fun a ha => (ih (acc ∪ g y)).1 a (Finset.mem_union_left _ ha), fun x hx a ha => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hys
      · exact (ih (acc ∪ g x)).1 a (Finset.mem_union_right _ ha)
      · exact (ih (acc ∪ g y)).2 x hys a ha

/-- **Proposition 3 (Krajíček Lemma 4.4.6 + `[P2-GT24-MGU-DEPTH-BOUND]`):**
Every `DAGFregeDeriv B R Γ φ` compiles via constructive Robinson AST unification and leaf
grounding to a valid `DAGFregeDeriv B R Γ φ` with identical line count, distinct subformula
count `ℓ(Π') ≤ κ(Π) * (maxRuleSize R + 1) + |Sub(Γ)| + |Sub(φ)|`, and non-increasing value
under EVERY substitution-monotone, variable-renaming-invariant measure `D` (instantiating
simultaneously to both `formDepth` and `altDepth`). -/
def mguCompressDAGFrege {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) :
    { d' : DAGFregeDeriv B R Γ φ //
      d'.dagLines = d.dagLines ∧
      (dagSubforms d').card ≤
        d.dagLines * (maxRuleSize R + 1) + (listSubforms Γ).card + (formSubforms φ).card ∧
      ∀ (D : RawBasisForm B → Nat),
        (∀ (τ : Nat → RawBasisForm B) (x : RawBasisForm B), D x ≤ D (x.subst τ)) →
        (∀ (f : Nat → Nat) (x : RawBasisForm B), D (x.subst fun v => .var (f v)) = D x) →
        dagMaxMeasure (fun ψ => D ψ.val) d' ≤ dagMaxMeasure (fun ψ => D ψ.val) d } := by
  let V_base : Nat := ctxMaxVarSucc Γ φ
  let W : Nat := maxRuleVarSucc R
  let s : Nat := d.lines.length
  let lineVar : Nat → Nat := fun i => V_base + i * (W + 1)
  let τ₀ : Nat → RawBasisForm B := fun v =>
    if v < V_base then .var v
    else
      let off := v - V_base
      let idx := off / (W + 1)
      let rem := off % (W + 1)
      if hidx : idx < s then
        if rem = 0 then (d.lines[idx]'hidx).formula.val
        else
          match (d.lines[idx]'hidx).just with
          | .rule _ σ _ => (σ (rem - 1)).val
          | .hyp _ => .var v
      else .var v
  have hRigid : ∀ v < V_base, τ₀ v = .var v := fun v hv => by simp [τ₀, hv]
  have hτ_line : ∀ (i : Nat) (hi : i < s), τ₀ (lineVar i) = (d.lines[i]'hi).formula.val := by
    intro i hi
    have hnot : ¬ (lineVar i < V_base) := by dsimp only [lineVar]; omega
    have hoff : lineVar i - V_base = i * (W + 1) := by dsimp only [lineVar]; omega
    have hdiv : i * (W + 1) / (W + 1) = i := Nat.mul_div_cancel i (Nat.succ_pos W)
    have hmod : i * (W + 1) % (W + 1) = 0 := Nat.mul_mod_left i (W + 1)
    simp [τ₀, hnot, hoff, hdiv, hmod, hi]
  have hτ_meta : ∀ (i : Nat) (hi : i < s) (rIdx : Nat) (σ : Nat → BasisForm B) (ps : List Nat),
      (d.lines[i]'hi).just = .rule rIdx σ ps →
      ∀ w < W, τ₀ (V_base + i * (W + 1) + 1 + w) = (σ w).val := by
    intro i hi rIdx σ ps hjust w hw
    have hnot : ¬ (V_base + i * (W + 1) + 1 + w < V_base) := by omega
    have hoff : V_base + i * (W + 1) + 1 + w - V_base = (w + 1) + (W + 1) * i := by
      rw [Nat.mul_comm (W + 1) i]; omega
    have hdiv : ((w + 1) + (W + 1) * i) / (W + 1) = i := by
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos W), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod : ((w + 1) + (W + 1) * i) % (W + 1) = w + 1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hne : w + 1 ≠ 0 := Nat.succ_ne_zero w
    simp [τ₀, hnot, hoff, hdiv, hmod, hi, hne, hjust]
  let E : RawEqSys B :=
    (.var (lineVar d.outIdx), φ.val) ::
      (List.range s).flatMap fun i =>
        match d.lines[i]? with
        | some l => stepSkelEqs R Γ V_base W i l
        | none => []
  let stepS : Nat → Finset (RawBasisForm B) := fun i =>
    match d.lines[i]? with
    | some l => stepSkelSubforms R V_base W i l
    | none => ∅
  let S_steps : Finset (RawBasisForm B) := (List.range s).foldl (fun acc i => acc ∪ stepS i) ∅
  let S : Finset (RawBasisForm B) := S_steps ∪ listSubforms Γ ∪ formSubforms φ
  have hS_closed : RawSubClosed S := by
    have hsteps : RawSubClosed S_steps := by
      have hgo : ∀ (xs : List Nat) (acc : Finset (RawBasisForm B)), RawSubClosed acc →
          RawSubClosed (xs.foldl (fun a i => a ∪ stepS i) acc) := by
        intro xs
        induction xs with
        | nil => intro acc h; exact h
        | cons x xs ih =>
            intro acc h
            refine ih _ (rawSubClosed_union h ?_)
            dsimp only [stepS]
            cases d.lines[x]? with
            | none => intro _ h; exact False.elim (Finset.notMem_empty _ h)
            | some l => exact stepSkelSubforms_closed R V_base W x l
      exact hgo (List.range s) ∅ (fun _ h => False.elim (Finset.notMem_empty _ h))
    exact rawSubClosed_union (rawSubClosed_union hsteps (rawSubClosed_listSubforms Γ))
      (rawSubClosed_single φ.val)
  have hS_card : S.card ≤
      d.dagLines * (maxRuleSize R + 1) + (listSubforms Γ).card + (formSubforms φ).card := by
    have hsteps_card : S_steps.card ≤ s * (maxRuleSize R + 1) := by
      have hgo : ∀ (xs : List Nat) (acc : Finset (RawBasisForm B)),
          (xs.foldl (fun a i => a ∪ stepS i) acc).card ≤
            acc.card + xs.length * (maxRuleSize R + 1) := by
        intro xs
        induction xs with
        | nil => intro acc; simp
        | cons x xs ih =>
            intro acc
            simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
            have h1 := ih (acc ∪ stepS x)
            have h2 := Finset.card_union_le acc (stepS x)
            have h3 : (stepS x).card ≤ maxRuleSize R + 1 := by
              dsimp only [stepS]
              cases d.lines[x]? with
              | none => simp
              | some l => exact stepSkelSubforms_card_le R V_base W x l
            omega
      have := hgo (List.range s) ∅
      simpa [List.length_range] using this
    have h1 := Finset.card_union_le (S_steps ∪ listSubforms Γ) (formSubforms φ)
    have h2 := Finset.card_union_le S_steps (listSubforms Γ)
    change (S_steps ∪ listSubforms Γ ∪ formSubforms φ).card ≤
      s * (maxRuleSize R + 1) + (listSubforms Γ).card + (formSubforms φ).card
    omega
  have hstep_sub_S : ∀ (i : Nat) (hi : i < s),
      stepSkelSubforms R V_base W i (d.lines[i]'hi) ⊆ S := by
    intro i hi x hx
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    refine (mem_foldl_union stepS (List.range s) ∅).2 i (List.mem_range.mpr hi) x ?_
    dsimp only [stepS]; rw [List.getElem?_eq_getElem hi]; exact hx
  have hlineVar_in_S : ∀ (i : Nat) (hi : i < s), RawBasisForm.var (lineVar i) ∈ S := by
    intro i hi
    refine hstep_sub_S i hi ?_
    dsimp only [stepSkelSubforms]
    cases (d.lines[i]'hi).just with
    | hyp _ => exact mem_rawSubforms_self _
    | rule rIdx _ _ =>
        dsimp only
        cases R[rIdx]? with
        | none => exact mem_rawSubforms_self _
        | some _ => exact Finset.mem_union_left _ (mem_rawSubforms_self _)
  have hRigid_form : ∀ (ψ : BasisForm B), (∀ v, ψ.occursIn v = true → v < V_base) →
      ψ.val.subst τ₀ = ψ.val := fun ψ hψ => by
    calc ψ.val.subst τ₀
        = ψ.val.subst RawBasisForm.var :=
            RawBasisForm.subst_congr_occurs ψ.val (fun v hv => hRigid v (hψ v hv))
      _ = ψ.val := RawBasisForm.subst_var ψ.val
  have hUnif : eqUnifies τ₀ E := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hflat
    · simp only [RawBasisForm.subst, hτ_line d.outIdx d.out_lt, d.out_eq]
      exact (hRigid_form φ (fun v hv => lt_ctxMaxVarSucc_concl hv)).symm
    · obtain ⟨i, hi_mem, hp_step⟩ := List.mem_flatMap.mp hflat
      have hi : i < s := List.mem_range.mp hi_mem
      rw [List.getElem?_eq_getElem hi] at hp_step
      have hv := d.valid i hi
      dsimp only [DAGFregeLine.validAt] at hv
      rw [List.getElem?_eq_getElem hi] at hv
      dsimp only at hv
      dsimp only [stepSkelEqs] at hp_step
      cases hjust : (d.lines[i]'hi).just with
      | hyp j =>
          rw [hjust] at hv hp_step
          dsimp only at hv hp_step
          cases hgj : Γ[j]? with
          | none => rw [hgj] at hv; simp at hv
          | some g =>
              rw [hgj] at hv hp_step
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_step
              subst hp_step
              have heq : (d.lines[i]'hi).formula = g := of_decide_eq_true hv
              have hτi : τ₀ (V_base + i * (W + 1)) = g.val := by
                simpa [lineVar, heq] using hτ_line i hi
              simp only [RawBasisForm.subst, hτi]
              exact (hRigid_form g (fun v hv =>
                lt_ctxMaxVarSucc_of_mem (List.mem_of_getElem? hgj) hv)).symm
      | rule rIdx σ ps =>
          rw [hjust] at hv hp_step
          dsimp only at hv hp_step
          cases hr : R[rIdx]? with
          | none => rw [hr] at hv; simp at hv
          | some r =>
              rw [hr] at hv hp_step
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
              have hrW := rule_var_lt_maxRuleVarSucc (List.mem_of_getElem? hr)
              rcases List.mem_cons.mp hp_step with rfl | hpmap
              · have hτi : τ₀ (V_base + i * (W + 1)) = (r.concl.subst σ).val := by
                  simpa [lineVar, hv.1.1.1] using hτ_line i hi
                simp only [RawBasisForm.subst, hτi, BasisForm.subst, RawBasisForm.subst_comp]
                exact (RawBasisForm.subst_congr_occurs r.concl.val (fun w hw =>
                  hτ_meta i hi rIdx σ ps hjust w (hrW.1 w hw))).symm
              · obtain ⟨⟨q, prem⟩, hqzip, rfl⟩ := List.mem_map.mp hpmap
                have hqlt : q < i := hv.1.2 q (List.of_mem_zip hqzip).1
                have hqs : q < s := Nat.lt_trans hqlt hi
                have hqcheck := hv.2 (q, prem) hqzip
                rw [List.getElem?_eq_getElem hqs] at hqcheck
                have hqeq : (d.lines[q]'hqs).formula = prem.subst σ := of_decide_eq_true hqcheck
                have hτq : τ₀ (V_base + q * (W + 1)) = (prem.subst σ).val := by
                  simpa [lineVar, hqeq] using hτ_line q hqs
                simp only [RawBasisForm.subst, hτq, BasisForm.subst, RawBasisForm.subst_comp]
                exact (RawBasisForm.subst_congr_occurs prem.val (fun w hw =>
                  hτ_meta i hi rIdx σ ps hjust w
                    (hrW.2 prem (List.of_mem_zip hqzip).2 w hw))).symm
  have hWf : ∀ p ∈ E, p.1.wf = true ∧ p.2.wf = true := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hflat
    · exact ⟨rfl, φ.property⟩
    · obtain ⟨i, hi_mem, hp_step⟩ := List.mem_flatMap.mp hflat
      have hi : i < s := List.mem_range.mp hi_mem
      rw [List.getElem?_eq_getElem hi] at hp_step
      dsimp only [stepSkelEqs] at hp_step
      cases hjust : (d.lines[i]'hi).just with
      | hyp j =>
          rw [hjust] at hp_step; dsimp only at hp_step
          cases hgj : Γ[j]? with
          | none => rw [hgj] at hp_step; cases hp_step
          | some g =>
              rw [hgj] at hp_step
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_step
              subst hp_step; exact ⟨rfl, g.property⟩
      | rule rIdx _ ps =>
          rw [hjust] at hp_step; dsimp only at hp_step
          cases hr : R[rIdx]? with
          | none => rw [hr] at hp_step; cases hp_step
          | some r =>
              rw [hr] at hp_step
              rcases List.mem_cons.mp hp_step with rfl | hpmap
              · exact ⟨rfl, RawBasisForm.wf_subst _ (fun _ => rfl) r.concl.val r.concl.property⟩
              · obtain ⟨⟨_, prem⟩, _, rfl⟩ := List.mem_map.mp hpmap
                exact ⟨rfl, RawBasisForm.wf_subst _ (fun _ => rfl) prem.val prem.property⟩
  have hInS : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ S := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hflat
    · exact ⟨hlineVar_in_S d.outIdx d.out_lt,
             Finset.mem_union_right _ (mem_rawSubforms_self φ.val)⟩
    · obtain ⟨i, hi_mem, hp_step⟩ := List.mem_flatMap.mp hflat
      have hi : i < s := List.mem_range.mp hi_mem
      rw [List.getElem?_eq_getElem hi] at hp_step
      have hv := d.valid i hi
      dsimp only [DAGFregeLine.validAt] at hv
      rw [List.getElem?_eq_getElem hi] at hv
      dsimp only at hv
      dsimp only [stepSkelEqs] at hp_step
      cases hjust : (d.lines[i]'hi).just with
      | hyp j =>
          rw [hjust] at hv hp_step; dsimp only at hv hp_step
          cases hgj : Γ[j]? with
          | none => rw [hgj] at hp_step; cases hp_step
          | some g =>
              rw [hgj] at hp_step
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_step
              subst hp_step
              exact ⟨hlineVar_in_S i hi,
                     Finset.mem_union_left _ (Finset.mem_union_right _
                       (mem_listSubforms_of_mem (List.mem_of_getElem? hgj)))⟩
      | rule rIdx σ ps =>
          rw [hjust] at hv hp_step; dsimp only at hv hp_step
          cases hr : R[rIdx]? with
          | none => rw [hr] at hv; simp at hv
          | some r =>
              rw [hr] at hv hp_step
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
              rcases List.mem_cons.mp hp_step with rfl | hpmap
              · refine ⟨hlineVar_in_S i hi, hstep_sub_S i hi ?_⟩
                simp only [stepSkelSubforms, hjust, hr]
                exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_rawSubforms_self _))
              · obtain ⟨⟨q, prem⟩, hqzip, rfl⟩ := List.mem_map.mp hpmap
                have hqlt : q < i := hv.1.2 q (List.of_mem_zip hqzip).1
                refine ⟨hlineVar_in_S q (Nat.lt_trans hqlt hi), hstep_sub_S i hi ?_⟩
                simp only [stepSkelSubforms, hjust, hr]
                refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
                exact (mem_foldl_union (fun x : BasisForm B =>
                  rawSubforms (x.val.subst fun w => .var (V_base + i * (W + 1) + 1 + w)))
                  r.prems ∅).2 prem (List.of_mem_zip hqzip).2 _ (mem_rawSubforms_self _)
  let mgu := unifyRec V_base τ₀ hRigid E hUnif hWf S hS_closed hInS
  let gFun : Nat → Nat := fun v => if v < V_base then v else 0
  let gRaw : Nat → RawBasisForm B := fun v => .var (gFun v)
  let μg : Nat → BasisForm B := fun w =>
    ⟨(mgu.val w).subst gRaw,
     RawBasisForm.wf_subst gRaw (fun _ => rfl) (mgu.val w) (mgu.property.1 w)⟩
  have hμg_rigid : ∀ (ψ : BasisForm B), (∀ v, ψ.occursIn v = true → v < V_base) →
      ψ.val.subst (fun w => (μg w).val) = ψ.val := fun ψ hψ => by
    calc ψ.val.subst (fun w => (μg w).val)
        = ψ.val.subst RawBasisForm.var :=
            RawBasisForm.subst_congr_occurs ψ.val (fun v hv => by
              have hlt := hψ v hv
              simp only [μg, mgu.property.2.1 v hlt, RawBasisForm.subst, gRaw, gFun, hlt,
                ↓reduceIte])
      _ = ψ.val := RawBasisForm.subst_var ψ.val
  have hμg_unif : eqUnifies (fun w => (μg w).val) E := by
    intro p hp
    have heq : (p.1.subst mgu.val).subst gRaw = (p.2.subst mgu.val).subst gRaw :=
      congrArg (RawBasisForm.subst gRaw) (mgu.property.2.2.2.1 p hp)
    simpa only [RawBasisForm.subst_comp, μg] using heq
  let mkLine : Nat → DAGFregeLine B := fun i =>
    { formula := μg (lineVar i)
      just := match d.lines[i]? with
        | some l =>
            match l.just with
            | .hyp j => .hyp j
            | .rule rIdx _ ps => .rule rIdx (fun w => μg (V_base + i * (W + 1) + 1 + w)) ps
        | none => .hyp 0 }
  let newLines : List (DAGFregeLine B) := (List.range s).map mkLine
  have hnew_len : newLines.length = s := by simp [newLines]
  have hnew_get : ∀ (i : Nat) (hi : i < newLines.length), newLines[i]'hi = mkLine i := by
    intro i hi; have his : i < s := hnew_len ▸ hi; simp [newLines, his]
  let d' : DAGFregeDeriv B R Γ φ :=
    { lines := newLines
      outIdx := d.outIdx
      out_lt := hnew_len.symm ▸ d.out_lt
      out_eq := by
        rw [hnew_get d.outIdx (hnew_len.symm ▸ d.out_lt)]
        apply BasisForm.ext
        have h := hμg_unif (.var (lineVar d.outIdx), φ.val) List.mem_cons_self
        simpa only [mkLine, RawBasisForm.subst,
          hμg_rigid φ (fun v hv => lt_ctxMaxVarSucc_concl hv)] using h
      valid := fun i hi => by
        have his : i < s := hnew_len ▸ hi
        have hv := d.valid i his
        dsimp only [DAGFregeLine.validAt] at hv ⊢
        rw [List.getElem?_eq_getElem his] at hv
        rw [List.getElem?_eq_getElem hi, hnew_get i hi]
        dsimp only [mkLine] at hv ⊢
        rw [List.getElem?_eq_getElem his]
        dsimp only at hv ⊢
        cases hjust : (d.lines[i]'his).just with
        | hyp j =>
            rw [hjust] at hv; dsimp only at hv ⊢
            cases hgj : Γ[j]? with
            | none => rw [hgj] at hv; simp at hv
            | some g =>
                rw [hgj] at hv
                dsimp only
                have hmemE : (.var (lineVar i), g.val) ∈ E := by
                  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr
                    ⟨i, List.mem_range.mpr his, ?_⟩)
                  rw [List.getElem?_eq_getElem his]; simp [stepSkelEqs, hjust, hgj, lineVar]
                have heq_raw := hμg_unif _ hmemE
                rw [hμg_rigid g (fun v hv =>
                  lt_ctxMaxVarSucc_of_mem (List.mem_of_getElem? hgj) hv)] at heq_raw
                exact decide_eq_true (BasisForm.ext heq_raw)
        | rule rIdx σ ps =>
            rw [hjust] at hv; dsimp only at hv ⊢
            cases hr : R[rIdx]? with
            | none => rw [hr] at hv; simp at hv
            | some r =>
                rw [hr] at hv
                dsimp only
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv ⊢
                refine ⟨⟨⟨?_, hv.1.1.2⟩, hv.1.2⟩, ?_⟩
                · have hmemE : (.var (lineVar i), r.concl.val.subst
                      (fun w => .var (V_base + i * (W + 1) + 1 + w))) ∈ E := by
                    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr
                      ⟨i, List.mem_range.mpr his, ?_⟩)
                    rw [List.getElem?_eq_getElem his]; simp [stepSkelEqs, hjust, hr, lineVar]
                  have heq_raw := hμg_unif _ hmemE
                  apply BasisForm.ext
                  simpa only [BasisForm.subst, RawBasisForm.subst, RawBasisForm.subst_comp]
                    using heq_raw
                · intro ⟨q, prem⟩ hqzip
                  have hqlt : q < i := hv.1.2 q (List.of_mem_zip hqzip).1
                  have hqs : q < newLines.length := by rw [hnew_len]; exact Nat.lt_trans hqlt his
                  rw [List.getElem?_eq_getElem hqs, hnew_get q hqs]
                  dsimp only [mkLine]
                  have hmemE : (.var (lineVar q), prem.val.subst
                      (fun w => .var (V_base + i * (W + 1) + 1 + w))) ∈ E := by
                    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr
                      ⟨i, List.mem_range.mpr his, ?_⟩)
                    rw [List.getElem?_eq_getElem his]
                    simp only [stepSkelEqs, hjust, hr, List.mem_cons, lineVar]
                    exact Or.inr (List.mem_map.mpr ⟨(q, prem), hqzip, rfl⟩)
                  have heq_raw := hμg_unif _ hmemE
                  exact decide_eq_true (BasisForm.ext (by
                    simpa only [BasisForm.subst, RawBasisForm.subst, RawBasisForm.subst_comp]
                      using heq_raw)) }
  have hsub_bound : (dagSubforms d').card ≤
      d.dagLines * (maxRuleSize R + 1) + (listSubforms Γ).card + (formSubforms φ).card := by
    let S_final : Finset (RawBasisForm B) :=
      (S.image (RawBasisForm.subst mgu.val)).image (RawBasisForm.subst gRaw)
    have hSf_cl : RawSubClosed S_final := rawSubClosed_subst_varMap mgu.property.2.2.2.2 gFun
    have hsub_sub : dagSubforms d' ⊆ S_final := by
      have hgo : ∀ (xs : List (BasisForm B)), (∀ x ∈ xs, x.val ∈ S_final) →
          listSubforms xs ⊆ S_final := by
        intro xs hxs
        induction xs with
        | nil => intro _ h; simp [listSubforms] at h
        | cons x xs ih =>
            intro u hu
            rcases Finset.mem_union.mp hu with h1 | h2
            · exact hSf_cl x.val (hxs x List.mem_cons_self) u h1
            · exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) h2
      refine hgo _ (fun x hx => ?_)
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp hl
      have his : i < s := List.mem_range.mp hi_mem
      exact Finset.mem_image.mpr ⟨mgu.val (lineVar i),
        Finset.mem_image.mpr ⟨.var (lineVar i), hlineVar_in_S i his, rfl⟩, rfl⟩
    exact le_trans (Finset.card_le_card hsub_sub)
      (le_trans Finset.card_image_le (le_trans Finset.card_image_le hS_card))
  have hmeas_le : ∀ (D : RawBasisForm B → Nat),
      (∀ (τ : Nat → RawBasisForm B) (x : RawBasisForm B), D x ≤ D (x.subst τ)) →
      (∀ (f : Nat → Nat) (x : RawBasisForm B), D (x.subst fun v => .var (f v)) = D x) →
      dagMaxMeasure (fun ψ => D ψ.val) d' ≤ dagMaxMeasure (fun ψ => D ψ.val) d := by
    intro D hmono hleaf
    rw [dagMaxMeasure_le_iff]
    intro l hl
    obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp hl
    have his : i < s := List.mem_range.mp hi_mem
    have horig : D (d.lines[i]'his).formula.val ≤ dagMaxMeasure (fun ψ => D ψ.val) d :=
      (dagMaxMeasure_le_iff (fun ψ => D ψ.val) d _).mp (Nat.le_refl _) _ (List.getElem_mem his)
    have h1 : D (μg (lineVar i)).val = D (mgu.val (lineVar i)) := hleaf gFun (mgu.val (lineVar i))
    have h2 : D (mgu.val (lineVar i)) ≤ D ((mgu.val (lineVar i)).subst τ₀) :=
      hmono τ₀ (mgu.val (lineVar i))
    have h3 : (mgu.val (lineVar i)).subst τ₀ = (d.lines[i]'his).formula.val := by
      rw [mgu.property.2.2.1 (lineVar i), hτ_line i his]
    dsimp only [mkLine]
    rw [h1]
    exact le_trans h2 (by rw [h3]; exact horig)
  exact ⟨d', by simp [d', DAGFregeDeriv.dagLines, hnew_len, s], hsub_bound, hmeas_le⟩

/-- **Proposition 3 (`gt24_prop3_mgu_distinct_subformulas`):**
Given any `DAGFregeDeriv gt24Basis R Γ φ`, there exists `d' : DAGFregeDeriv gt24Basis R Γ φ`
with the same number of steps `κ(d') = κ(d)`, distinct subformula count
`ℓ(d') ≤ κ(d) * (maxRuleSize R + 1) + |Sub(Γ)| + |Sub(φ)|`, and non-increasing
formula and alternation depth (`d'.dagMaxDepth ≤ d.dagMaxDepth`,
`dagMaxAltDepth d' ≤ dagMaxAltDepth d`). -/
theorem gt24_prop3_mgu_distinct_subformulas {R : List (FregeRule gt24Basis)}
    {Γ : List (BasisForm gt24Basis)} {φ : BasisForm gt24Basis}
    (d : DAGFregeDeriv gt24Basis R Γ φ) :
    ∃ d' : DAGFregeDeriv gt24Basis R Γ φ,
      d'.dagLines = d.dagLines ∧
      (dagSubforms d').card ≤
        d.dagLines * (maxRuleSize R + 1) + (listSubforms Γ).card + (formSubforms φ).card ∧
      d'.dagMaxDepth ≤ d.dagMaxDepth ∧
      dagMaxAltDepth d' ≤ dagMaxAltDepth d := by
  let res := mguCompressDAGFrege d
  refine ⟨res.val, res.property.1, res.property.2.1, ?_, ?_⟩
  · exact res.property.2.2 RawBasisForm.formDepth rawFormDepth_le_subst rawFormDepth_subst_varMap
  · exact res.property.2.2 rawAltDepth (fun τ x => (rawAltDepth_subst_mono_aux τ x).1)
      (fun f x => (rawAltDepth_subst_leaf_aux (fun v => .var (f v))
        (fun v => Or.inl ⟨f v, rfl⟩) x).1)

/-! ## Section 4: Depth- & Width-Preserving Fixed-Basis Simulation (`Proposition 4`) -/

/-- Number of distinct propositional variables occurring in `φ : BasisForm B`. -/
def formVarWidth {B : ConnectiveSig} (φ : BasisForm B) : Nat :=
  (rawVars φ.val).card

/-- Maximum variable width across all lines of a `DAGFregeDeriv`. -/
def dagMaxVarWidth {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) : Nat :=
  dagMaxMeasure formVarWidth d

/-- Linewise characterization of `dagMaxVarWidth d ≤ M`. -/
theorem dagMaxVarWidth_le_iff {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) (M : Nat) :
    dagMaxVarWidth d ≤ M ↔ ∀ l ∈ d.lines, formVarWidth l.formula ≤ M :=
  dagMaxMeasure_le_iff formVarWidth d M

private theorem rawVars_subst_eq_biUnion {B : ConnectiveSig} (σ : Nat → RawBasisForm B) :
    ∀ φ : RawBasisForm B, rawVars (φ.subst σ) = (rawVars φ).biUnion (fun v => rawVars (σ v))
  | .var v => by simp [RawBasisForm.subst, rawVars]
  | .app c args => by
      have hlist : ∀ xs : List (RawBasisForm B),
          (∀ x ∈ xs, rawVars (x.subst σ) = (rawVars x).biUnion (fun v => rawVars (σ v))) →
          rawVarsList (RawBasisForm.substList σ xs) =
            (rawVarsList xs).biUnion (fun v => rawVars (σ v)) := by
        intro xs
        induction xs with
        | nil => intro _; simp [RawBasisForm.substList, rawVarsList]
        | cons x xs ih =>
            intro hxs
            rw [RawBasisForm.substList, rawVarsList, rawVarsList, Finset.union_biUnion,
              hxs x List.mem_cons_self, ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
      exact hlist args (fun x _ => rawVars_subst_eq_biUnion σ x)
termination_by φ => sizeOf φ

private theorem formVarWidth_subst_le {B : ConnectiveSig} (σ : Nat → BasisForm B)
    (M : Nat) (hσ : ∀ v, formVarWidth (σ v) ≤ M) (φ : BasisForm B) :
    formVarWidth (φ.subst σ) ≤ formVarWidth φ * M := by
  dsimp only [formVarWidth, BasisForm.subst]
  rw [rawVars_subst_eq_biUnion]
  have h1 := Finset.card_biUnion_le (s := rawVars φ.val) (t := fun v => rawVars (σ v).val)
  have h2 : (∑ v ∈ rawVars φ.val, (rawVars (σ v).val).card) ≤ ∑ _v ∈ rawVars φ.val, M :=
    Finset.sum_le_sum fun v _ => hσ v
  have h3 : (∑ _v ∈ rawVars φ.val, M) = (rawVars φ.val).card * M :=
    Finset.sum_const_nat (fun _ _ => rfl)
  exact le_trans h1 (h3 ▸ h2)

private theorem formVarWidth_occurs_var_le {B : ConnectiveSig} (σ : Nat → BasisForm B)
    (φ : BasisForm B) (v : Nat) (hv : φ.occursIn v = true) :
    formVarWidth (σ v) ≤ formVarWidth (φ.subst σ) := by
  dsimp only [formVarWidth, BasisForm.subst]
  rw [rawVars_subst_eq_biUnion]
  refine Finset.card_le_card (Finset.subset_biUnion_of_mem (fun w => rawVars (σ w).val) ?_)
  exact (mem_rawVars_iff φ.val v).mpr hv

private theorem rawFormDepth_subst_add_le {B : ConnectiveSig} (σ : Nat → RawBasisForm B) (M : Nat)
    (hσ : ∀ v, (σ v).formDepth ≤ M) :
    ∀ φ : RawBasisForm B, (φ.subst σ).formDepth ≤ φ.formDepth + M
  | .var v => by simpa [RawBasisForm.subst, RawBasisForm.formDepth] using hσ v
  | .app c [] => by simp [RawBasisForm.subst, RawBasisForm.substList, RawBasisForm.formDepth]
  | .app c (x :: xs) => by
      have hlist : ∀ ys : List (RawBasisForm B),
          (∀ y ∈ ys, (y.subst σ).formDepth ≤ y.formDepth + M) →
          RawBasisForm.formDepthList (RawBasisForm.substList σ ys) ≤
            RawBasisForm.formDepthList ys + M := by
        intro ys
        induction ys with
        | nil => intro _; simp [RawBasisForm.substList, RawBasisForm.formDepthList]
        | cons y ys ih =>
            intro hys
            have hy := hys y List.mem_cons_self
            have hrest := ih (fun z hz => hys z (List.mem_cons_of_mem _ hz))
            simp only [RawBasisForm.substList, RawBasisForm.formDepthList]; omega
      have h1 := rawFormDepth_subst_add_le σ M hσ x
      have h2 := hlist xs (fun y _ => rawFormDepth_subst_add_le σ M hσ y)
      simp only [RawBasisForm.subst, RawBasisForm.substList, RawBasisForm.formDepth,
        RawBasisForm.formDepthList]; omega
termination_by φ => sizeOf φ

private structure SimDAGState (B : ConnectiveSig) (R : List (FregeRule B))
    (Γ : List (BasisForm B)) where
  lines : List (DAGFregeLine B)
  valid : ∀ i : Nat, i < lines.length → DAGFregeLine.validAt R Γ lines i = true

private def SimDAGState.pushLine {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} (st : SimDAGState B R Γ) (l : DAGFregeLine B)
    (hl : DAGFregeLine.validAt R Γ (st.lines ++ [l]) st.lines.length = true) :
    SimDAGState B R Γ where
  lines := st.lines ++ [l]
  valid := fun i hi => by
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · have hv := st.valid i hlt
      dsimp only [DAGFregeLine.validAt] at hv ⊢
      rw [List.getElem?_append_left hlt]
      rw [List.getElem?_eq_getElem hlt] at hv ⊢
      dsimp only at hv ⊢
      cases hjust : (st.lines[i]'hlt).just with
      | hyp j => rw [hjust] at hv; exact hv
      | rule rIdx σ ps =>
          rw [hjust] at hv
          dsimp only at hv ⊢
          cases hr : R[rIdx]? with
          | none => rw [hr] at hv; simp at hv
          | some r =>
              rw [hr] at hv
              dsimp only at hv ⊢
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv ⊢
              refine ⟨hv.1, fun ⟨p, prem⟩ hzip => ?_⟩
              have hplt : p < st.lines.length :=
                Nat.lt_trans (hv.1.2 p (List.of_mem_zip hzip).1) hlt
              rw [List.getElem?_append_left hplt]
              exact hv.2 (p, prem) hzip
    · exact hl

private structure SimGoState (B : ConnectiveSig) (R : List (FregeRule B))
    (Γ : List (BasisForm B)) (k : Nat) where
  st : SimDAGState B R Γ
  pm : List Nat
  hlen : pm.length = k

private def simGraftSub {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ Δ : List (BasisForm B)} (st : SimDAGState B R Γ)
    {φ : BasisForm B} (sub : DAGFregeDeriv B R Δ φ)
    (resolve : ∀ (j : Nat) (hj : j < Δ.length),
      { q : Nat // q < st.lines.length ∧
        (st.lines[q]?).map DAGFregeLine.formula = some (Δ[j]'hj) }) :
    { p : SimDAGState B R Γ × Nat //
      p.2 < p.1.lines.length ∧
      (p.1.lines[p.2]?).map DAGFregeLine.formula = some φ ∧
      p.1.lines.length ≤ st.lines.length + sub.lines.length ∧
      (∀ i < st.lines.length, p.1.lines[i]? = st.lines[i]?) ∧
      (∀ l ∈ p.1.lines, l ∈ st.lines ∨ ∃ l₀ ∈ sub.lines, l.formula = l₀.formula) } := by
  let off := st.lines.length
  let go : (k : Nat) → k ≤ sub.lines.length →
      { p : SimGoState B R Γ k //
        p.st.lines.length ≤ off + k ∧
        (∀ q (hq : q < k),
          let idx := p.pm[q]'(p.hlen.symm ▸ hq)
          idx < p.st.lines.length ∧
          (p.st.lines[idx]?).map DAGFregeLine.formula =
            (sub.lines[q]?).map DAGFregeLine.formula) ∧
        (∀ i (hi : i < off), p.st.lines[i]? = st.lines[i]?) ∧
        (∀ l ∈ p.st.lines, l ∈ st.lines ∨ ∃ l₀ ∈ sub.lines, l.formula = l₀.formula) } := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨⟨st, [], rfl⟩, Nat.le_refl _, fun _ h => False.elim (Nat.not_lt_zero _ h),
          fun _ _ => rfl, fun _ h => Or.inl h⟩
    | succ k ih =>
        intro hk
        have hklt : k < sub.lines.length := hk
        let prev := ih (Nat.le_of_lt hk)
        let stP := prev.val.st
        let pm := prev.val.pm
        have hpm_len : pm.length = k := prev.val.hlen
        have hst_len := prev.property.1
        have hpm_spec := prev.property.2.1
        have hst_ext := prev.property.2.2.1
        have hst_mem := prev.property.2.2.2
        let ln := sub.lines[k]'hklt
        have hv := sub.valid k hklt
        dsimp only [DAGFregeLine.validAt] at hv
        rw [List.getElem?_eq_getElem hklt] at hv
        dsimp only at hv
        cases hjust : ln.just with
        | hyp j =>
            rw [hjust] at hv; dsimp only at hv
            cases hdj : Δ[j]? with
            | none => rw [hdj] at hv; simp at hv
            | some g =>
                have hj : j < Δ.length := by
                  by_contra hge; rw [List.getElem?_eq_none (by omega)] at hdj; cases hdj
                rw [hdj] at hv
                have hfeq : ln.formula = g := of_decide_eq_true hv
                have hgeq : Δ[j]'hj = g := by
                  rw [List.getElem?_eq_getElem hj] at hdj; exact Option.some.inj hdj
                let rq := resolve j hj
                have hrq_lt : rq.val < stP.lines.length := by
                  have hget := hst_ext rq.val rq.property.1
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
                  rw [List.getElem?_eq_getElem rq.property.1] at hget; cases hget
                let pm' := pm ++ [rq.val]
                have hpm'_len : pm'.length = k + 1 := by simp [pm', hpm_len]
                refine ⟨⟨stP, pm', hpm'_len⟩, by dsimp only [stP]; omega, ?_, hst_ext, hst_mem⟩
                intro q hq
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hq' | rfl
                · have hidx : pm'[q]'(hpm'_len.symm ▸ hq) = pm[q]'(hpm_len.symm ▸ hq') :=
                    List.getElem_append_left (hpm_len.symm ▸ hq')
                  simp only [hidx]; exact hpm_spec q hq'
                · have hidx : pm'[q]'(hpm'_len.symm ▸ hq) = rq.val := by
                    dsimp only [pm']; rw [List.getElem_append_right (by omega)]; simp [hpm_len]
                  simp only [hidx]; refine ⟨hrq_lt, ?_⟩
                  rw [hst_ext rq.val rq.property.1, rq.property.2, hgeq,
                    List.getElem?_eq_getElem hklt]
                  simp [ln, hfeq]
        | rule rIdx σ ps =>
            rw [hjust] at hv; dsimp only at hv
            cases hr : R[rIdx]? with
            | none => rw [hr] at hv; simp at hv
            | some r =>
                rw [hr] at hv
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
                let ps' : List Nat := ps.map fun p => pm[p]?.getD 0
                let newLn : DAGFregeLine B := { formula := ln.formula, just := .rule rIdx σ ps' }
                have hnew_valid :
                    DAGFregeLine.validAt R Γ (stP.lines ++ [newLn]) stP.lines.length = true := by
                  dsimp only [DAGFregeLine.validAt]
                  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                    List.getElem?_cons_zero]
                  dsimp only [newLn]; rw [hr]
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
                  refine ⟨⟨⟨hv.1.1.1, by simp [ps', hv.1.1.2]⟩, ?_⟩, ?_⟩
                  · intro p' hp'
                    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
                    have hpk : p < k := hv.1.2 p hp
                    have hpmp : pm[p]?.getD 0 = pm[p]'(hpm_len.symm ▸ hpk) := by
                      rw [List.getElem?_eq_getElem (hpm_len.symm ▸ hpk)]; rfl
                    rw [hpmp]; exact (hpm_spec p hpk).1
                  · intro ⟨p', prem⟩ hzip
                    obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hzip
                    have hmlen : m < ps.length ∧ m < r.prems.length := by
                      simp [ps', List.length_zip] at hm; exact hm
                    have hmzip : (ps[m]'(hmlen.1), r.prems[m]'(hmlen.2)) ∈ List.zip ps r.prems := by
                      have h1 := List.getElem_mem (show m < (List.zip ps r.prems).length by
                        simp [List.length_zip, hmlen.1, hmlen.2])
                      rwa [List.getElem_zip] at h1
                    have hp_eq : p' = pm[ps[m]'(hmlen.1)]?.getD 0 ∧ prem = r.prems[m]'(hmlen.2) := by
                      simp only [List.getElem_zip, ps', List.getElem_map, Prod.mk.injEq] at hget
                      exact ⟨hget.1.symm, hget.2.symm⟩
                    rcases hp_eq with ⟨rfl, rfl⟩
                    have hpk : ps[m]'(hmlen.1) < k := hv.1.2 _ (List.getElem_mem hmlen.1)
                    have hpmp : pm[ps[m]'(hmlen.1)]?.getD 0 =
                        pm[ps[m]'(hmlen.1)]'(hpm_len.symm ▸ hpk) := by
                      rw [List.getElem?_eq_getElem (hpm_len.symm ▸ hpk)]; rfl
                    rw [hpmp]
                    have hsp := hpm_spec _ hpk
                    rw [List.getElem?_append_left hsp.1]
                    have hcheck := hv.2 _ hmzip
                    have hplt : ps[m]'(hmlen.1) < sub.lines.length := Nat.lt_trans hpk hklt
                    rw [List.getElem?_eq_getElem hplt] at hcheck
                    have hfeq : (sub.lines[ps[m]'(hmlen.1)]'hplt).formula =
                        (r.prems[m]'(hmlen.2)).subst σ := of_decide_eq_true hcheck
                    have hsp2 : (stP.lines[pm[ps[m]'(hmlen.1)]'(hpm_len.symm ▸ hpk)]'hsp.1).formula =
                        (sub.lines[ps[m]'(hmlen.1)]'hplt).formula := by
                      have h1 : (stP.lines[pm[ps[m]'(hmlen.1)]'(hpm_len.symm ▸ hpk)]?).map
                          DAGFregeLine.formula =
                          some (stP.lines[pm[ps[m]'(hmlen.1)]'(hpm_len.symm ▸ hpk)]'hsp.1).formula := by
                        dsimp only [stP, pm]
                        simp only [List.getElem?_eq_getElem hsp.1, Option.map_some]
                      have h2 : (sub.lines[ps[m]'(hmlen.1)]?).map DAGFregeLine.formula =
                          some (sub.lines[ps[m]'(hmlen.1)]'hplt).formula := by
                        simp only [List.getElem?_eq_getElem hplt, Option.map_some]
                      exact Option.some.inj (h1.symm.trans (hsp.2.trans h2))
                    rw [List.getElem?_eq_getElem hsp.1]
                    exact decide_eq_true (hsp2.trans hfeq)
                let stN := stP.pushLine newLn hnew_valid
                let pm' := pm ++ [stP.lines.length]
                have hpm'_len : pm'.length = k + 1 := by simp [pm', hpm_len]
                refine ⟨⟨stN, pm', hpm'_len⟩,
                  by simp [stN, SimDAGState.pushLine, stP]; omega, ?_, ?_, ?_⟩
                · intro q hq
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hq' | rfl
                  · have hidx : pm'[q]'(hpm'_len.symm ▸ hq) = pm[q]'(hpm_len.symm ▸ hq') :=
                      List.getElem_append_left (hpm_len.symm ▸ hq')
                    simp only [hidx]
                    have hsp := hpm_spec q hq'
                    refine ⟨Nat.lt_trans hsp.1 (by simp [stN, SimDAGState.pushLine, stP]), ?_⟩
                    simpa [stN, SimDAGState.pushLine, stP, pm,
                      List.getElem?_append_left hsp.1] using hsp.2
                  · have hidx : pm'[q]'(hpm'_len.symm ▸ hq) = stP.lines.length := by
                      dsimp only [pm']; rw [List.getElem_append_right (by omega)]; simp [hpm_len]
                    simp only [hidx]
                    exact ⟨by simp [stN, SimDAGState.pushLine],
                      by simp [stN, SimDAGState.pushLine, newLn, ln, hklt]⟩
                · intro i hi
                  have hlt : i < stP.lines.length := by
                    have hget := hst_ext i hi
                    by_contra hge
                    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
                    rw [List.getElem?_eq_getElem hi] at hget; cases hget
                  rw [show stN.lines = stP.lines ++ [newLn] from rfl,
                    List.getElem?_append_left hlt]
                  exact hst_ext i hi
                · intro l hl
                  rcases List.mem_append.mp hl with h1 | h2
                  · exact hst_mem l h1
                  · simp only [List.mem_singleton] at h2; subst h2
                    exact Or.inr ⟨ln, List.getElem_mem hklt, rfl⟩
  let fin := go sub.lines.length (Nat.le_refl _)
  have hout := fin.property.2.1 sub.outIdx sub.out_lt
  refine ⟨⟨fin.val.st, fin.val.pm[sub.outIdx]'(fin.val.hlen.symm ▸ sub.out_lt)⟩,
    hout.1, ?_, fin.property.1, fin.property.2.2.1, fin.property.2.2.2⟩
  rw [hout.2, List.getElem?_eq_getElem sub.out_lt]; simp [sub.out_eq]

private theorem subst_clamp_occurs_eq {B : ConnectiveSig} (r : FregeRule B)
    (σ : Nat → BasisForm B) :
    let σ' : Nat → BasisForm B := fun v => if r.occursIn v then σ v else .var 0
    r.concl.subst σ' = r.concl.subst σ ∧
    ∀ p ∈ r.prems, p.subst σ' = p.subst σ := by
  intro σ'
  refine ⟨BasisForm.subst_congr_occurs r.concl (fun v hv => by simp [σ', FregeRule.occursIn, hv]),
    fun p hp => BasisForm.subst_congr_occurs p (fun v hv => by
      have hocc : r.occursIn v = true := by
        simp only [FregeRule.occursIn, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨p, hp, hv⟩
      simp [σ', hocc])⟩

/-- **Depth- & Width-Preserving Fixed-Basis DAG Simulation (`Proposition 4`, Krajíček Lemma 2.3.1):**
Extends `ReckhowBasisIndependenceTheorem.translateDAGFrege` with explicit line-count, variable-width,
and arbitrary subadditive depth-measure bounds (instantiating simultaneously to `formDepth` and
`altDepth`). -/
def translateDAGFregeDepth {B : ConnectiveSig} {R₁ R₂ : List (FregeRule B)}
    {Γ : List (BasisForm B)}
    (sim : (i : Fin R₁.length) → DAGFregeDeriv B R₂ R₁[i].prems R₁[i].concl)
    {φ : BasisForm B} (d : DAGFregeDeriv B R₁ Γ φ) :
    { d' : DAGFregeDeriv B R₂ Γ φ //
      d'.dagLines ≤ max 1 (finMax R₁.length fun i => (sim i).dagLines) * d.dagLines ∧
      dagMaxVarWidth d' ≤
        max 1 (finMax R₁.length fun i => dagMaxVarWidth (sim i)) * max 1 (dagMaxVarWidth d) ∧
      ∀ (D : BasisForm B → Nat),
        D (.var 0) = 0 →
        (∀ (σ : Nat → BasisForm B) (M : Nat),
          (∀ v, D (σ v) ≤ M) → ∀ (ψ : BasisForm B), D (ψ.subst σ) ≤ D ψ + M) →
        (∀ (σ : Nat → BasisForm B) (ψ : BasisForm B) (v : Nat),
          ψ.occursIn v = true → D (σ v) ≤ D (ψ.subst σ)) →
        dagMaxMeasure D d' ≤
          dagMaxMeasure D d + finMax R₁.length (fun i => dagMaxMeasure D (sim i)) } := by
  let ML := max 1 (finMax R₁.length fun i => (sim i).dagLines)
  let MW := max 1 (finMax R₁.length fun i => dagMaxVarWidth (sim i))
  let Wd := max 1 (dagMaxVarWidth d)
  let go : (k : Nat) → k ≤ d.lines.length →
      { p : SimGoState B R₂ Γ k //
        p.st.lines.length ≤ ML * k ∧
        (∀ q (hq : q < k),
          let idx := p.pm[q]'(p.hlen.symm ▸ hq)
          idx < p.st.lines.length ∧
          (p.st.lines[idx]?).map DAGFregeLine.formula = (d.lines[q]?).map DAGFregeLine.formula) ∧
        (∀ l ∈ p.st.lines, formVarWidth l.formula ≤ MW * Wd) ∧
        (∀ (D : BasisForm B → Nat),
          D (.var 0) = 0 →
          (∀ (σ : Nat → BasisForm B) (M : Nat),
            (∀ v, D (σ v) ≤ M) → ∀ (ψ : BasisForm B), D (ψ.subst σ) ≤ D ψ + M) →
          (∀ (σ : Nat → BasisForm B) (ψ : BasisForm B) (v : Nat),
            ψ.occursIn v = true → D (σ v) ≤ D (ψ.subst σ)) →
          ∀ l ∈ p.st.lines,
            D l.formula ≤
              dagMaxMeasure D d + finMax R₁.length (fun i => dagMaxMeasure D (sim i))) } := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨⟨⟨[], fun _ h => False.elim (Nat.not_lt_zero _ h)⟩, [], rfl⟩,
          Nat.zero_le _, fun _ h => False.elim (Nat.not_lt_zero _ h),
          fun _ h => False.elim (List.not_mem_nil h),
          fun _ _ _ _ _ h => False.elim (List.not_mem_nil h)⟩
    | succ k ih =>
        intro hk
        have hklt : k < d.lines.length := hk
        let prev := ih (Nat.le_of_lt hk)
        let stP := prev.val.st
        let pm := prev.val.pm
        have hpm_len : pm.length = k := prev.val.hlen
        have hst_len := prev.property.1
        have hpm_spec := prev.property.2.1
        have hst_wid := prev.property.2.2.1
        have hst_dep := prev.property.2.2.2
        let ln := d.lines[k]'hklt
        have hv := d.valid k hklt
        dsimp only [DAGFregeLine.validAt] at hv
        rw [List.getElem?_eq_getElem hklt] at hv
        dsimp only at hv
        cases hjust : ln.just with
        | hyp j =>
            rw [hjust] at hv
            have hnew_val :
                DAGFregeLine.validAt R₂ Γ (stP.lines ++ [ln]) stP.lines.length = true := by
              dsimp only [DAGFregeLine.validAt]
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
              dsimp only; rw [hjust]; exact hv
            let stN := stP.pushLine ln hnew_val
            let pm' := pm ++ [stP.lines.length]
            have hpm'_len : pm'.length = k + 1 := by simp [pm', hpm_len]
            refine ⟨⟨stN, pm', hpm'_len⟩, ?_, ?_, ?_, ?_⟩
            · have hML1 : 1 ≤ ML := Nat.le_max_left _ _
              simp only [stN, SimDAGState.pushLine, stP, List.length_append, List.length_singleton,
                Nat.mul_add, Nat.mul_one]; omega
            · intro q hq
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hq' | rfl
              · have hidx : pm'[q]'(hpm'_len.symm ▸ hq) = pm[q]'(hpm_len.symm ▸ hq') :=
                  List.getElem_append_left (hpm_len.symm ▸ hq')
                simp only [hidx]
                have hsp := hpm_spec q hq'
                refine ⟨Nat.lt_trans hsp.1 (by simp [stN, SimDAGState.pushLine, stP]), ?_⟩
                simpa [stN, SimDAGState.pushLine, stP, pm,
                  List.getElem?_append_left hsp.1] using hsp.2
              · have hidx : pm'[q]'(hpm'_len.symm ▸ hq) = stP.lines.length := by
                  dsimp only [pm']; rw [List.getElem_append_right (by omega)]; simp [hpm_len]
                simp only [hidx]
                exact ⟨by simp [stN, SimDAGState.pushLine],
                  by simp [stN, SimDAGState.pushLine, ln, hklt]⟩
            · intro l hl
              rcases List.mem_append.mp hl with h1 | h2
              · exact hst_wid l h1
              · simp only [List.mem_singleton] at h2; subst h2
                have hln := (dagMaxVarWidth_le_iff d (dagMaxVarWidth d)).mp (Nat.le_refl _) ln
                  (List.getElem_mem hklt)
                have hMW1 : 1 ≤ MW := Nat.le_max_left _ _
                have hleWd : formVarWidth ln.formula ≤ Wd := le_trans hln (Nat.le_max_right _ _)
                calc formVarWidth ln.formula ≤ 1 * Wd := by simpa using hleWd
                  _ ≤ MW * Wd := Nat.mul_le_mul_right Wd hMW1
            · intro D hD0 hDadd hDocc l hl
              rcases List.mem_append.mp hl with h1 | h2
              · exact hst_dep D hD0 hDadd hDocc l h1
              · simp only [List.mem_singleton] at h2; subst h2
                have hln := (dagMaxMeasure_le_iff D d (dagMaxMeasure D d)).mp (Nat.le_refl _) ln
                  (List.getElem_mem hklt)
                omega
        | rule rIdx σ ps =>
            rw [hjust] at hv
            dsimp only at hv
            have hri : rIdx < R₁.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hv; simp at hv
            let r := R₁[rIdx]'hri
            rw [List.getElem?_eq_getElem hri] at hv
            dsimp only at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
            let σ' : Nat → BasisForm B := fun v => if r.occursIn v then σ v else .var 0
            have hclamp := subst_clamp_occurs_eq r σ
            let sub0 := (sim ⟨rIdx, hri⟩).subst σ'
            let sub := sub0.castConcl (hclamp.1.trans hv.1.1.1.symm)
            have hσ'_wid : ∀ v, formVarWidth (σ' v) ≤ Wd := fun v => by
              dsimp only [σ']
              split_ifs with hocc
              · simp only [FregeRule.occursIn, Bool.or_eq_true, List.any_eq_true] at hocc
                rcases hocc with hc | ⟨prem, hprem, hpv⟩
                · have h1 := formVarWidth_occurs_var_le σ r.concl v hc
                  have h2 := (dagMaxVarWidth_le_iff d (dagMaxVarWidth d)).mp (Nat.le_refl _) ln
                    (List.getElem_mem hklt)
                  rw [hv.1.1.1] at h2
                  exact le_trans h1 (le_trans h2 (Nat.le_max_right _ _))
                · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hprem
                  have hmps : m < ps.length := hv.1.1.2.symm ▸ hm
                  have hpk : ps[m]'hmps < k := hv.1.2 _ (List.getElem_mem hmps)
                  have hplt : ps[m]'hmps < d.lines.length := Nat.lt_trans hpk hklt
                  have hmzip : (ps[m]'hmps, r.prems[m]'hm) ∈ List.zip ps r.prems := by
                    have h1 := List.getElem_mem (show m < (List.zip ps r.prems).length by
                      simp [List.length_zip, hmps, hm])
                    rwa [List.getElem_zip] at h1
                  have hch := hv.2 _ hmzip
                  rw [List.getElem?_eq_getElem hplt] at hch
                  have hpeq := of_decide_eq_true hch
                  have h1 := formVarWidth_occurs_var_le σ (r.prems[m]'hm) v hpv
                  have h2 := (dagMaxVarWidth_le_iff d (dagMaxVarWidth d)).mp (Nat.le_refl _) _
                    (List.getElem_mem hplt)
                  rw [hpeq] at h2
                  exact le_trans h1 (le_trans h2 (Nat.le_max_right _ _))
              · have : formVarWidth (.var 0 : BasisForm B) = 1 := by
                  simp [formVarWidth, BasisForm.var, rawVars]
                rw [this]; exact Nat.le_max_left _ _
            let gr := simGraftSub stP sub fun j hj => by
              have hj_prems : j < r.prems.length := by simpa [sub, sub0] using hj
              have hj_ps : j < ps.length := hv.1.1.2.symm ▸ hj_prems
              have hpk : ps[j]'hj_ps < k := hv.1.2 _ (List.getElem_mem hj_ps)
              have hplt : ps[j]'hj_ps < d.lines.length := Nat.lt_trans hpk hklt
              have hsp := hpm_spec (ps[j]'hj_ps) hpk
              have hmzip : (ps[j]'hj_ps, r.prems[j]'hj_prems) ∈ List.zip ps r.prems := by
                have h1 := List.getElem_mem (show j < (List.zip ps r.prems).length by
                  simp [List.length_zip, hj_ps, hj_prems])
                rwa [List.getElem_zip] at h1
              have hch := hv.2 _ hmzip
              rw [List.getElem?_eq_getElem hplt] at hch
              have hpeq := of_decide_eq_true hch
              refine ⟨pm[ps[j]'hj_ps]'(hpm_len.symm ▸ hpk), hsp.1, ?_⟩
              rw [hsp.2, List.getElem?_eq_getElem hplt]
              simp only [Option.map_some, List.getElem_map, hpeq]
              change some ((r.prems[j]'hj_prems).subst σ) = some ((r.prems[j]'hj_prems).subst σ')
              rw [hclamp.2 _ (List.getElem_mem hj_prems)]
            let outIdx := gr.val.2
            have hout_lt := gr.property.1
            have hout_eq := gr.property.2.1
            have hlen_gr := gr.property.2.2.1
            have hext_gr := gr.property.2.2.2.1
            have hmem_gr := gr.property.2.2.2.2
            let pm' := pm ++ [outIdx]
            have hpm'_len : pm'.length = k + 1 := by simp [pm', hpm_len]
            refine ⟨⟨gr.val.1, pm', hpm'_len⟩, ?_, ?_, ?_, ?_⟩
            · have hsub_len : sub.lines.length ≤ ML := by
                have h1 := le_finMax R₁.length (fun i => (sim i).dagLines) ⟨rIdx, hri⟩
                have h2 : sub.lines.length = (sim ⟨rIdx, hri⟩).dagLines := by
                  simp [sub, sub0, DAGFregeDeriv.castConcl, DAGFregeDeriv.subst,
                    DAGFregeDeriv.dagLines]
                rw [h2]; exact le_trans h1 (Nat.le_max_right _ _)
              dsimp only [stP] at hlen_gr ⊢
              rw [Nat.mul_add, Nat.mul_one]; omega
            · intro q hq
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hq' | rfl
              · have hidx : pm'[q]'(hpm'_len.symm ▸ hq) = pm[q]'(hpm_len.symm ▸ hq') :=
                  List.getElem_append_left (hpm_len.symm ▸ hq')
                simp only [hidx]
                have hsp := hpm_spec q hq'
                have hlt' : pm[q]'(hpm_len.symm ▸ hq') < gr.val.1.lines.length := by
                  have hget := hext_gr _ hsp.1
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
                  rw [List.getElem?_eq_getElem hsp.1] at hget; cases hget
                refine ⟨hlt', ?_⟩
                rw [hext_gr _ hsp.1]; exact hsp.2
              · have hidx : pm'[q]'(hpm'_len.symm ▸ hq) = outIdx := by
                  dsimp only [pm']; rw [List.getElem_append_right (by omega)]; simp [hpm_len]
                simp only [hidx]
                refine ⟨hout_lt, ?_⟩
                rw [hout_eq, List.getElem?_eq_getElem hklt]; rfl
            · intro l hl
              rcases hmem_gr l hl with h1 | ⟨l₀, hl₀, hfeq⟩
              · exact hst_wid l h1
              · rw [hfeq]
                obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp hl₀
                have h1 := formVarWidth_subst_le σ' Wd hσ'_wid l₁.formula
                have h2 := (dagMaxVarWidth_le_iff (sim ⟨rIdx, hri⟩)
                  (dagMaxVarWidth (sim ⟨rIdx, hri⟩))).mp (Nat.le_refl _) l₁ hl₁
                have h3 : dagMaxVarWidth (sim ⟨rIdx, hri⟩) ≤ MW :=
                  le_trans (le_finMax R₁.length (fun i => dagMaxVarWidth (sim i)) ⟨rIdx, hri⟩)
                    (Nat.le_max_right _ _)
                exact le_trans h1 (Nat.mul_le_mul_right Wd (le_trans h2 h3))
            · intro D hD0 hDadd hDocc l hl
              rcases hmem_gr l hl with h1 | ⟨l₀, hl₀, hfeq⟩
              · exact hst_dep D hD0 hDadd hDocc l h1
              · rw [hfeq]
                obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp hl₀
                have hσ'_D : ∀ v, D (σ' v) ≤ dagMaxMeasure D d := fun v => by
                  dsimp only [σ']
                  split_ifs with hocc
                  · simp only [FregeRule.occursIn, Bool.or_eq_true, List.any_eq_true] at hocc
                    rcases hocc with hc | ⟨prem, hprem, hpv⟩
                    · have h1 := hDocc σ r.concl v hc
                      have h2 := (dagMaxMeasure_le_iff D d (dagMaxMeasure D d)).mp (Nat.le_refl _)
                        ln (List.getElem_mem hklt)
                      rw [hv.1.1.1] at h2; exact le_trans h1 h2
                    · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hprem
                      have hmps : m < ps.length := hv.1.1.2.symm ▸ hm
                      have hpk : ps[m]'hmps < k := hv.1.2 _ (List.getElem_mem hmps)
                      have hplt : ps[m]'hmps < d.lines.length := Nat.lt_trans hpk hklt
                      have hmzip : (ps[m]'hmps, r.prems[m]'hm) ∈ List.zip ps r.prems := by
                        have h1 := List.getElem_mem (show m < (List.zip ps r.prems).length by
                          simp [List.length_zip, hmps, hm])
                        rwa [List.getElem_zip] at h1
                      have hch := hv.2 _ hmzip
                      rw [List.getElem?_eq_getElem hplt] at hch
                      have hpeq := of_decide_eq_true hch
                      have h1 := hDocc σ (r.prems[m]'hm) v hpv
                      have h2 := (dagMaxMeasure_le_iff D d (dagMaxMeasure D d)).mp (Nat.le_refl _)
                        _ (List.getElem_mem hplt)
                      rw [hpeq] at h2; exact le_trans h1 h2
                  · rw [hD0]; exact Nat.zero_le _
                have h1 := hDadd σ' (dagMaxMeasure D d) hσ'_D l₁.formula
                have h2 := (dagMaxMeasure_le_iff D (sim ⟨rIdx, hri⟩)
                  (dagMaxMeasure D (sim ⟨rIdx, hri⟩))).mp (Nat.le_refl _) l₁ hl₁
                have h3 := le_finMax R₁.length (fun i => dagMaxMeasure D (sim i)) ⟨rIdx, hri⟩
                dsimp only [DAGFregeLine.subst]; omega
  let fin := go d.lines.length (Nat.le_refl _)
  have hout := fin.property.2.1 d.outIdx d.out_lt
  let d' : DAGFregeDeriv B R₂ Γ φ :=
    { lines := fin.val.st.lines
      outIdx := fin.val.pm[d.outIdx]'(fin.val.hlen.symm ▸ d.out_lt)
      out_lt := hout.1
      valid := fin.val.st.valid
      out_eq := by
        have h1 : (fin.val.st.lines[fin.val.pm[d.outIdx]'(fin.val.hlen.symm ▸ d.out_lt)]?).map
            DAGFregeLine.formula =
            some (fin.val.st.lines[fin.val.pm[d.outIdx]'(fin.val.hlen.symm ▸ d.out_lt)]'hout.1).formula := by
          simp only [List.getElem?_eq_getElem hout.1, Option.map_some]
        have h2 : (d.lines[d.outIdx]?).map DAGFregeLine.formula = some φ := by
          simp only [List.getElem?_eq_getElem d.out_lt, Option.map_some, d.out_eq]
        exact Option.some.inj (h1.symm.trans (hout.2.trans h2)) }
  exact ⟨d', fin.property.1,
    (dagMaxVarWidth_le_iff d' _).mpr fin.property.2.2.1,
    fun D hD0 hDadd hDocc => (dagMaxMeasure_le_iff D d' _).mpr
      (fin.property.2.2.2 D hD0 hDadd hDocc)⟩

/-- **Proposition 4 (`gt24_prop4_normalize_to_shoenfield`):**
For any sound Frege rule set `R` over `gt24Basis`, there exist constants `C_lines, C_depth,
C_alt, C_width` (depending only on `R`) such that every `d : DAGFregeDeriv gt24Basis R Γ φ`
compiles to a Shoenfield derivation `d' : DAGFregeDeriv gt24Basis shoenfieldRules Γ φ` with
`d'.dagLines ≤ C_lines * d.dagLines`, `d'.dagMaxDepth ≤ d.dagMaxDepth + C_depth`,
`dagMaxAltDepth d' ≤ dagMaxAltDepth d + C_alt`, and
`dagMaxVarWidth d' ≤ C_width * max 1 (dagMaxVarWidth d)`. -/
theorem gt24_prop4_normalize_to_shoenfield (R : List (FregeRule gt24Basis))
    (hsound : ruleSetSound R) :
    ∃ (C_lines C_depth C_alt C_width : Nat),
      1 ≤ C_lines ∧ 1 ≤ C_width ∧
      ∀ {Γ : List (BasisForm gt24Basis)} {φ : BasisForm gt24Basis}
        (d : DAGFregeDeriv gt24Basis R Γ φ),
        ∃ d' : DAGFregeDeriv gt24Basis shoenfieldRules Γ φ,
          d'.dagLines ≤ C_lines * d.dagLines ∧
          d'.dagMaxDepth ≤ d.dagMaxDepth + C_depth ∧
          dagMaxAltDepth d' ≤ dagMaxAltDepth d + C_alt ∧
          dagMaxVarWidth d' ≤ C_width * max 1 (dagMaxVarWidth d) := by
  have hsim_ex : ∀ i : Fin R.length,
      Nonempty (DAGFregeDeriv gt24Basis shoenfieldRules R[i].prems R[i].concl) := by
    intro i
    have hval : R[i].Valid := hsound R[i] (List.getElem_mem i.isLt)
    obtain ⟨t⟩ := shoenfieldFregeSystem.complete R[i].prems R[i].concl hval
    exact ⟨DAGFregeDeriv.treeToDAG t⟩
  have ⟨sim⟩ : Nonempty ((i : Fin R.length) →
      DAGFregeDeriv gt24Basis shoenfieldRules R[i].prems R[i].concl) :=
    ⟨fun i => Classical.choice (hsim_ex i)⟩
  refine ⟨max 1 (finMax R.length fun i => (sim i).dagLines),
          finMax R.length (fun i => (sim i).dagMaxDepth),
          finMax R.length (fun i => dagMaxAltDepth (sim i)),
          max 1 (finMax R.length fun i => dagMaxVarWidth (sim i)),
          Nat.le_max_left _ _, Nat.le_max_left _ _, ?_⟩
  intro Γ φ d
  let res := translateDAGFregeDepth sim d
  refine ⟨res.val, res.property.1, ?_, ?_, res.property.2.1⟩
  · exact res.property.2.2 BasisForm.formDepth rfl
      (fun σ M hM ψ => rawFormDepth_subst_add_le (fun v => (σ v).val) M hM ψ.val)
      (fun σ ψ v hv => rawFormDepth_occurs_var_le (fun w => (σ w).val) ψ.val v hv)
  · exact res.property.2.2 altDepth (by simp [altDepth, rawAltDepth, BasisForm.var])
      altDepth_subst_le altDepth_occurs_var_le

/-- Direct bridge to `ReckhowBasisIndependenceTheorem.fixedBasis_ruleSet_p_simulates`
confirming polynomial-time / linear-line fixed-basis equivalence between any `FregeSystem`
over `gt24Basis` and Shoenfield's system. -/
theorem gt24_shoenfield_p_equiv_any_gt24_frege (R : List (FregeRule gt24Basis))
    (sys : FregeSystem gt24Basis R) :
    (∃ C_lines C_depth C_alt C_width,
      1 ≤ C_lines ∧ 1 ≤ C_width ∧
      ∀ {Γ : List (BasisForm gt24Basis)} {φ : BasisForm gt24Basis}
        (d : DAGFregeDeriv gt24Basis R Γ φ),
        ∃ d' : DAGFregeDeriv gt24Basis shoenfieldRules Γ φ,
          d'.dagLines ≤ C_lines * d.dagLines ∧
          d'.dagMaxDepth ≤ d.dagMaxDepth + C_depth ∧
          dagMaxAltDepth d' ≤ dagMaxAltDepth d + C_alt ∧
          dagMaxVarWidth d' ≤ C_width * max 1 (dagMaxVarWidth d)) ∧
    (∃ C_lines C_sym,
      ∀ {Γ : List (BasisForm gt24Basis)} {φ : BasisForm gt24Basis}
        (d : DAGFregeDeriv gt24Basis R Γ φ),
        ∃ d' : DAGFregeDeriv gt24Basis shoenfieldRules Γ φ,
          d'.dagLines ≤ C_lines * d.dagLines ∧
          d'.dagSymbolSize ≤ C_sym * (1 + maxRulePrems R * d.dagLines) * d.dagSymbolSize) :=
  ⟨gt24_prop4_normalize_to_shoenfield R sys.sound,
   by
     obtain ⟨C_l, C_s, _, _, hDAG, _, _⟩ :=
       fixedBasis_ruleSet_p_simulates (B := gt24Basis) (R₁ := R) (R₂ := shoenfieldRules)
         sys.sound shoenfieldFregeSystem
     exact ⟨C_l, C_s, hDAG⟩⟩

end PNP.GT24FregeUnificationAndShoenfield
