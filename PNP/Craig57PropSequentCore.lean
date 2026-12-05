/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic

/-!
# Craig (1957): Computable Propositional Cut-Free Sequent Calculus `LK⁻_prop` & Linear Interpolation

This helper module provides the computable propositional sub-calculus for the Craig (1957)
interpolation formalization (`PNP.Craig57SequentAndCutFreeCore`), covering:

1. **Propositional Syntax & Lyndon Polarity (`PropFormula`, `signedVocab`, `posVocab`, `negVocab`,
   `vocab`):** concrete Boolean formulas over `Nat`-indexed atoms with exact AST size and
   connective weight (`PropFormula.propSize`, `PropFormula.weight`).
2. **Cut-Free Propositional Sequent Calculus (`PropLKCutFree`, `propLKCutFree_sound`):**
   formula-consuming cut-free sequent calculus with proof-tree size `PropLKCutFree.size`.
3. **Computable Cut-Free Proof Search (`propSearch`, `propSearch_complete`):** terminating proof
   search producing either a cut-free `PropLKCutFree` derivation or an explicit falsifying
   Boolean valuation (`propSearch_none_countermodel`).
4. **Linear-Size Constructive Maehara–Craig–Lyndon Interpolation (`propMaeharaInterp`,
   `propMaeharaInterp_size_le`, `propMaeharaInterp_spec`, `propCraigInterp`,
   `propCraigInterp_spec`):** extracts an interpolant of AST size `≤ 2 * π.size` obeying both
   Craig vocabulary purity and Lyndon positive/negative polarity preservation.
-/

namespace PNP.Craig57PropSequentCore

/-! ## Section 5: Propositional Sub-Calculus, Computable Proof Search & Linear Interpolation -/

/-- Concrete propositional formulas over variables indexed by `Nat`. -/
inductive PropFormula : Type
  | var (v : Nat)
  | bot
  | neg (φ : PropFormula)
  | and (φ ψ : PropFormula)
  | or (φ ψ : PropFormula)
  | imp (φ ψ : PropFormula)
  deriving DecidableEq, Repr

/-- Derived propositional truth constant `⊤ := ¬⊥`. -/
def PropFormula.top : PropFormula := .neg .bot

/-- Structural formula size (number of AST nodes). -/
def PropFormula.propSize : PropFormula → Nat
  | .var _ => 1
  | .bot => 1
  | .neg φ => φ.propSize + 1
  | .and φ ψ => φ.propSize + ψ.propSize + 1
  | .or φ ψ => φ.propSize + ψ.propSize + 1
  | .imp φ ψ => φ.propSize + ψ.propSize + 1

/-- Connective weight of a propositional formula (`0` on atoms and `⊥`, strictly positive on
compound formulas), driving termination of computable cut-free proof search. -/
def PropFormula.weight : PropFormula → Nat
  | .var _ => 0
  | .bot => 0
  | .neg φ => φ.weight + 1
  | .and φ ψ => φ.weight + ψ.weight + 1
  | .or φ ψ => φ.weight + ψ.weight + 1
  | .imp φ ψ => φ.weight + ψ.weight + 1

/-- Signed variable occurrences in a propositional formula (`true` = positive,
`false` = negative), used to define Lyndon polarity without mutual recursion. -/
def PropFormula.signedVocab (pol : Bool) : PropFormula → List Nat
  | .var v => if pol then [v] else []
  | .bot => []
  | .neg φ => φ.signedVocab (!pol)
  | .and φ ψ => φ.signedVocab pol ++ ψ.signedVocab pol
  | .or φ ψ => φ.signedVocab pol ++ ψ.signedVocab pol
  | .imp φ ψ => φ.signedVocab (!pol) ++ ψ.signedVocab pol

/-- Positive variable occurrences in a propositional formula. -/
def PropFormula.posVocab (φ : PropFormula) : List Nat := φ.signedVocab true

/-- Negative variable occurrences in a propositional formula. -/
def PropFormula.negVocab (φ : PropFormula) : List Nat := φ.signedVocab false

/-- All variables occurring in a propositional formula. -/
def PropFormula.vocab : PropFormula → List Nat
  | .var v => [v]
  | .bot => []
  | .neg φ => φ.vocab
  | .and φ ψ => φ.vocab ++ ψ.vocab
  | .or φ ψ => φ.vocab ++ ψ.vocab
  | .imp φ ψ => φ.vocab ++ ψ.vocab

/-- Membership in `PropFormula.vocab` is equivalent to occurring positively or negatively. -/
theorem PropFormula.mem_vocab_iff (φ : PropFormula) (v : Nat) :
    v ∈ φ.vocab ↔ v ∈ φ.posVocab ∨ v ∈ φ.negVocab := by
  induction φ with
  | var _ | bot => simp [vocab, posVocab, negVocab, signedVocab]
  | neg _ ih => simp [vocab, posVocab, negVocab, signedVocab, ih, or_comm]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [vocab, posVocab, negVocab, signedVocab, List.mem_append] at ih1 ih2 ⊢; tauto
  | imp _ _ ih1 ih2 =>
      simp only [vocab, posVocab, negVocab, signedVocab, Bool.not_true, Bool.not_false,
        List.mem_append] at ih1 ih2 ⊢; tauto

/-- Boolean evaluation of a propositional formula under a truth assignment `ρ : Nat → Bool`. -/
def propEval (ρ : Nat → Bool) : PropFormula → Bool
  | .var v => ρ v
  | .bot => false
  | .neg φ => !propEval ρ φ
  | .and φ ψ => propEval ρ φ && propEval ρ ψ
  | .or φ ψ => propEval ρ φ || propEval ρ ψ
  | .imp φ ψ => !propEval ρ φ || propEval ρ ψ

/-- Semantic validity of a propositional sequent `Γ ⊢ Δ`. -/
def PropValidSeq (Γ Δ : List PropFormula) : Prop :=
  ∀ ρ : Nat → Bool, (∀ φ ∈ Γ, propEval ρ φ = true) → ∃ ψ ∈ Δ, propEval ρ ψ = true

/-- Evaluation depends only on variables occurring in `φ.vocab`. -/
theorem propEval_congr {ρ₁ ρ₂ : Nat → Bool} {φ : PropFormula}
    (h : ∀ v ∈ φ.vocab, ρ₁ v = ρ₂ v) : propEval ρ₁ φ = propEval ρ₂ φ := by
  induction φ with
  | var v => exact h v (by simp [PropFormula.vocab])
  | bot => rfl
  | neg _ ih => simp [propEval, ih h]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp [propEval, ih1 (fun v hv => h v (List.mem_append_left _ hv)),
        ih2 (fun v hv => h v (List.mem_append_right _ hv))]

/-- Formula-consuming cut-free propositional sequent calculus `LK⁻_prop` with explicit
principal-formula list splits so proof search terminates structurally and Maehara interpolation
extracts linear-size interpolants directly by recursion. -/
inductive PropLKCutFree : List PropFormula → List PropFormula → Type
  | ax {Γ₁ Γ₂ Δ₁ Δ₂ : List PropFormula} (v : Nat) :
      PropLKCutFree (Γ₁ ++ .var v :: Γ₂) (Δ₁ ++ .var v :: Δ₂)
  | botL {Γ₁ Γ₂ Δ : List PropFormula} :
      PropLKCutFree (Γ₁ ++ .bot :: Γ₂) Δ
  | negL {Γ₁ Γ₂ Δ : List PropFormula} {φ : PropFormula}
      (π : PropLKCutFree (Γ₁ ++ Γ₂) (φ :: Δ)) :
      PropLKCutFree (Γ₁ ++ .neg φ :: Γ₂) Δ
  | negR {Γ Δ₁ Δ₂ : List PropFormula} {φ : PropFormula}
      (π : PropLKCutFree (φ :: Γ) (Δ₁ ++ Δ₂)) :
      PropLKCutFree Γ (Δ₁ ++ .neg φ :: Δ₂)
  | andL {Γ₁ Γ₂ Δ : List PropFormula} {φ ψ : PropFormula}
      (π : PropLKCutFree (φ :: ψ :: (Γ₁ ++ Γ₂)) Δ) :
      PropLKCutFree (Γ₁ ++ .and φ ψ :: Γ₂) Δ
  | andR {Γ Δ₁ Δ₂ : List PropFormula} {φ ψ : PropFormula}
      (π₁ : PropLKCutFree Γ (φ :: (Δ₁ ++ Δ₂)))
      (π₂ : PropLKCutFree Γ (ψ :: (Δ₁ ++ Δ₂))) :
      PropLKCutFree Γ (Δ₁ ++ .and φ ψ :: Δ₂)
  | orL {Γ₁ Γ₂ Δ : List PropFormula} {φ ψ : PropFormula}
      (π₁ : PropLKCutFree (φ :: (Γ₁ ++ Γ₂)) Δ)
      (π₂ : PropLKCutFree (ψ :: (Γ₁ ++ Γ₂)) Δ) :
      PropLKCutFree (Γ₁ ++ .or φ ψ :: Γ₂) Δ
  | orR {Γ Δ₁ Δ₂ : List PropFormula} {φ ψ : PropFormula}
      (π : PropLKCutFree Γ (φ :: ψ :: (Δ₁ ++ Δ₂))) :
      PropLKCutFree Γ (Δ₁ ++ .or φ ψ :: Δ₂)
  | impL {Γ₁ Γ₂ Δ : List PropFormula} {φ ψ : PropFormula}
      (π₁ : PropLKCutFree (Γ₁ ++ Γ₂) (φ :: Δ))
      (π₂ : PropLKCutFree (ψ :: (Γ₁ ++ Γ₂)) Δ) :
      PropLKCutFree (Γ₁ ++ .imp φ ψ :: Γ₂) Δ
  | impR {Γ Δ₁ Δ₂ : List PropFormula} {φ ψ : PropFormula}
      (π : PropLKCutFree (φ :: Γ) (ψ :: (Δ₁ ++ Δ₂))) :
      PropLKCutFree Γ (Δ₁ ++ .imp φ ψ :: Δ₂)

/-- Proof-tree size (number of rule applications) of a `PropLKCutFree` derivation. -/
def PropLKCutFree.size : {Γ Δ : List PropFormula} → PropLKCutFree Γ Δ → Nat
  | _, _, .ax _ => 1
  | _, _, .botL => 1
  | _, _, .negL π => π.size + 1
  | _, _, .negR π => π.size + 1
  | _, _, .andL π => π.size + 1
  | _, _, .andR π₁ π₂ => π₁.size + π₂.size + 1
  | _, _, .orL π₁ π₂ => π₁.size + π₂.size + 1
  | _, _, .orR π => π.size + 1
  | _, _, .impL π₁ π₂ => π₁.size + π₂.size + 1
  | _, _, .impR π => π.size + 1

/-- Soundness of `PropLKCutFree`. -/
theorem propLKCutFree_sound {Γ Δ : List PropFormula} (π : PropLKCutFree Γ Δ) :
    PropValidSeq Γ Δ := by
  induction π with
  | ax v =>
      intro ρ hΓ
      exact ⟨.var v, List.mem_append_right _ List.mem_cons_self,
        hΓ _ (List.mem_append_right _ List.mem_cons_self)⟩
  | botL =>
      intro ρ hΓ
      have h := hΓ .bot (List.mem_append_right _ List.mem_cons_self)
      cases h
  | @negL Γ₁ Γ₂ Δ' φ _ ih =>
      intro ρ hΓ
      have hneg := hΓ (.neg φ) (List.mem_append_right _ List.mem_cons_self)
      simp only [propEval, Bool.not_eq_true'] at hneg
      rcases ih ρ (fun χ hχ => hΓ χ (by simp only [List.mem_append, List.mem_cons] at hχ ⊢; tauto)) with
        ⟨ψ, hψ, hs⟩
      rcases List.mem_cons.mp hψ with heq | hm
      · rw [heq] at hs; rw [hneg] at hs; cases hs
      · exact ⟨ψ, hm, hs⟩
  | @negR Γ' Δ₁ Δ₂ φ _ ih =>
      intro ρ hΓ
      by_cases hφ : propEval ρ φ = true
      · rcases ih ρ (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | hm; exact hφ; exact hΓ χ hm) with
          ⟨ψ, hψ, hs⟩
        exact ⟨ψ, by simp only [List.mem_append, List.mem_cons] at hψ ⊢; tauto, hs⟩
      · have hf : propEval ρ φ = false := Bool.eq_false_iff.mpr hφ
        exact ⟨.neg φ, List.mem_append_right _ List.mem_cons_self, by simp [propEval, hf]⟩
  | @andL Γ₁ Γ₂ Δ' φ ψ _ ih =>
      intro ρ hΓ
      have hand := hΓ (.and φ ψ) (List.mem_append_right _ List.mem_cons_self)
      simp only [propEval, Bool.and_eq_true] at hand
      exact ih ρ (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hm1; exact hand.1
        rcases List.mem_cons.mp hm1 with rfl | hm2; exact hand.2
        exact hΓ χ (by simp only [List.mem_append, List.mem_cons] at hm2 ⊢; tauto))
  | @andR Γ' Δ₁ Δ₂ φ ψ _ _ ih1 ih2 =>
      intro ρ hΓ
      rcases ih1 ρ hΓ with ⟨ψ₁, hψ₁, hs1⟩
      rcases List.mem_cons.mp hψ₁ with heq1 | hm1
      · rw [heq1] at hs1
        rcases ih2 ρ hΓ with ⟨ψ₂, hψ₂, hs2⟩
        rcases List.mem_cons.mp hψ₂ with heq2 | hm2
        · rw [heq2] at hs2
          exact ⟨.and φ ψ, List.mem_append_right _ List.mem_cons_self, by simp [propEval, hs1, hs2]⟩
        · exact ⟨ψ₂, by simp only [List.mem_append, List.mem_cons] at hm2 ⊢; tauto, hs2⟩
      · exact ⟨ψ₁, by simp only [List.mem_append, List.mem_cons] at hm1 ⊢; tauto, hs1⟩
  | @orL Γ₁ Γ₂ Δ' φ ψ _ _ ih1 ih2 =>
      intro ρ hΓ
      have hor := hΓ (.or φ ψ) (List.mem_append_right _ List.mem_cons_self)
      simp only [propEval, Bool.or_eq_true] at hor
      rcases hor with hs1 | hs2
      · exact ih1 ρ (fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hm; exact hs1
          exact hΓ χ (by simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto))
      · exact ih2 ρ (fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hm; exact hs2
          exact hΓ χ (by simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto))
  | @orR Γ' Δ₁ Δ₂ φ ψ _ ih =>
      intro ρ hΓ
      rcases ih ρ hΓ with ⟨θ, hθ, hs⟩
      rcases List.mem_cons.mp hθ with heq1 | hm1
      · rw [heq1] at hs
        exact ⟨.or φ ψ, List.mem_append_right _ List.mem_cons_self, by simp [propEval, hs]⟩
      · rcases List.mem_cons.mp hm1 with heq2 | hm2
        · rw [heq2] at hs
          exact ⟨.or φ ψ, List.mem_append_right _ List.mem_cons_self, by simp [propEval, hs]⟩
        · exact ⟨θ, by simp only [List.mem_append, List.mem_cons] at hm2 ⊢; tauto, hs⟩
  | @impL Γ₁ Γ₂ Δ' φ ψ _ _ ih1 ih2 =>
      intro ρ hΓ
      have himp := hΓ (.imp φ ψ) (List.mem_append_right _ List.mem_cons_self)
      simp only [propEval, Bool.or_eq_true, Bool.not_eq_true'] at himp
      rcases ih1 ρ (fun χ hχ => hΓ χ (by simp only [List.mem_append, List.mem_cons] at hχ ⊢; tauto)) with
        ⟨ψ₁, hψ₁, hs1⟩
      rcases List.mem_cons.mp hψ₁ with heq1 | hm1
      · rw [heq1] at hs1
        have hs2 : propEval ρ ψ = true := by
          rcases himp with hf | ht
          · rw [hf] at hs1; cases hs1
          · exact ht
        exact ih2 ρ (fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hm; exact hs2
          exact hΓ χ (by simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto))
      · exact ⟨ψ₁, hm1, hs1⟩
  | @impR Γ' Δ₁ Δ₂ φ ψ _ ih =>
      intro ρ hΓ
      by_cases hφ : propEval ρ φ = true
      · rcases ih ρ (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | hm; exact hφ; exact hΓ χ hm) with
          ⟨θ, hθ, hs⟩
        rcases List.mem_cons.mp hθ with heq | hm
        · rw [heq] at hs
          exact ⟨.imp φ ψ, List.mem_append_right _ List.mem_cons_self, by simp [propEval, hs]⟩
        · exact ⟨θ, by simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto, hs⟩
      · have hf : propEval ρ φ = false := Bool.eq_false_iff.mpr hφ
        exact ⟨.imp φ ψ, List.mem_append_right _ List.mem_cons_self, by simp [propEval, hf]⟩

/-- Total connective weight of a list of propositional formulas. -/
def listPropWeight : List PropFormula → Nat
  | [] => 0
  | φ :: xs => φ.weight + listPropWeight xs

private theorem listPropWeight_append (xs ys : List PropFormula) :
    listPropWeight (xs ++ ys) = listPropWeight xs + listPropWeight ys := by
  induction xs with
  | nil => simp [listPropWeight]
  | cons x xs ih => simp [listPropWeight, ih, Nat.add_assoc]

/-- Find the first compound (weight `> 0`) formula in a list, returning an exact split. -/
def findCompound : (xs : List PropFormula) →
    Option { p : List PropFormula × PropFormula × List PropFormula //
      xs = p.1 ++ p.2.1 :: p.2.2 ∧ 0 < p.2.1.weight }
  | [] => none
  | φ :: xs =>
      if h : 0 < φ.weight then
        some ⟨([], φ, xs), ⟨rfl, h⟩⟩
      else
        match findCompound xs with
        | none => none
        | some ⟨(l, ψ, r), ⟨heq, hw⟩⟩ =>
            some ⟨(φ :: l, ψ, r), ⟨by simp [heq], hw⟩⟩

private theorem findCompound_none_weight_zero {xs : List PropFormula}
    (h : findCompound xs = none) : ∀ φ ∈ xs, φ.weight = 0 := by
  induction xs with
  | nil => intro _ hm; cases hm
  | cons φ xs ih =>
      simp only [findCompound] at h
      by_cases hw : 0 < φ.weight
      · simp [hw] at h
      · simp only [hw, ↓reduceDIte] at h
        cases hfc : findCompound xs with
        | none =>
            intro χ hχ
            rcases List.mem_cons.mp hχ with rfl | hm
            · omega
            · exact ih hfc χ hm
        | some p =>
            rcases p with ⟨⟨l, ψ, r⟩, ⟨heq, hw'⟩⟩
            rw [hfc] at h; cases h

/-- Find a specific target formula `target` in `xs`, returning an exact split. -/
def findSplit (target : PropFormula) : (xs : List PropFormula) →
    Option { p : List PropFormula × List PropFormula // xs = p.1 ++ target :: p.2 }
  | [] => none
  | φ :: xs =>
      if h : φ = target then
        some ⟨([], xs), by simp [h]⟩
      else
        match findSplit target xs with
        | none => none
        | some ⟨(l, r), heq⟩ => some ⟨(φ :: l, r), by simp [heq]⟩

private theorem findSplit_none_not_mem {target : PropFormula} {xs : List PropFormula}
    (h : findSplit target xs = none) : target ∉ xs := by
  induction xs with
  | nil => simp
  | cons φ xs ih =>
      simp only [findSplit] at h
      by_cases heq : φ = target
      · simp [heq] at h
      · simp only [heq, ↓reduceDIte] at h
        cases hfs : findSplit target xs with
        | none =>
            intro hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact heq rfl
            · exact ih hfs hm'
        | some p =>
            rcases p with ⟨⟨l, r⟩, heq'⟩
            rw [hfs] at h; cases h

/-- Accumulator-based shared-variable axiom finder returning `PropLKCutFree (pre ++ Γ) Δ`. -/
def findSharedVarAux (pre : List PropFormula) :
    (Γ Δ : List PropFormula) → Option (PropLKCutFree (pre ++ Γ) Δ)
  | [], _ => none
  | .var v :: Γ₂, Δ =>
      match findSplit (.var v) Δ with
      | some ⟨(Δ₁, Δ₂), hΔ⟩ =>
          some (hΔ ▸ (@PropLKCutFree.ax pre Γ₂ Δ₁ Δ₂ v))
      | none =>
          (findSharedVarAux (pre ++ [.var v]) Γ₂ Δ).map fun π =>
            (List.append_assoc pre [.var v] Γ₂) ▸ π
  | φ :: Γ₂, Δ =>
      (findSharedVarAux (pre ++ [φ]) Γ₂ Δ).map fun π =>
        (List.append_assoc pre [φ] Γ₂) ▸ π

private theorem findSharedVarAux_none {pre Γ Δ : List PropFormula}
    (h : findSharedVarAux pre Γ Δ = none) :
    ∀ v, PropFormula.var v ∈ Γ → PropFormula.var v ∉ Δ := by
  induction Γ generalizing pre with
  | nil => intro _ hm; cases hm
  | cons φ Γ₂ ih =>
      cases φ with
      | var v₀ =>
          simp only [findSharedVarAux] at h
          cases hfs : findSplit (.var v₀) Δ with
          | some p =>
              rcases p with ⟨⟨Δ₁, Δ₂⟩, hΔ⟩
              rw [hfs] at h; cases h
          | none =>
              rw [hfs] at h
              have hrec : findSharedVarAux (pre ++ [.var v₀]) Γ₂ Δ = none :=
                Option.map_eq_none_iff.mp h
              intro v hv
              rcases List.mem_cons.mp hv with heq | hm
              · cases heq; exact findSplit_none_not_mem hfs
              · exact ih hrec v hm
      | bot | neg _ | and _ _ | or _ _ | imp _ _ =>
          simp only [findSharedVarAux] at h
          have hrec := Option.map_eq_none_iff.mp h
          intro v hv
          rcases List.mem_cons.mp hv with heq | hm
          · cases heq
          · exact ih hrec v hm

/-- Computable cut-free propositional sequent prover `propSearch Γ Δ` terminating by total
connective weight `listPropWeight Γ + listPropWeight Δ`. -/
def propSearch (Γ Δ : List PropFormula) : Option (PropLKCutFree Γ Δ) :=
  match findCompound Γ with
  | some ⟨(Γ₁, .neg α, Γ₂), ⟨hΓ, _⟩⟩ =>
      (propSearch (Γ₁ ++ Γ₂) (α :: Δ)).map fun π => hΓ ▸ PropLKCutFree.negL π
  | some ⟨(Γ₁, .and α β, Γ₂), ⟨hΓ, _⟩⟩ =>
      (propSearch (α :: β :: (Γ₁ ++ Γ₂)) Δ).map fun π => hΓ ▸ PropLKCutFree.andL π
  | some ⟨(Γ₁, .or α β, Γ₂), ⟨hΓ, _⟩⟩ =>
      match propSearch (α :: (Γ₁ ++ Γ₂)) Δ, propSearch (β :: (Γ₁ ++ Γ₂)) Δ with
      | some π₁, some π₂ => some (hΓ ▸ PropLKCutFree.orL π₁ π₂)
      | _, _ => none
  | some ⟨(Γ₁, .imp α β, Γ₂), ⟨hΓ, _⟩⟩ =>
      match propSearch (Γ₁ ++ Γ₂) (α :: Δ), propSearch (β :: (Γ₁ ++ Γ₂)) Δ with
      | some π₁, some π₂ => some (hΓ ▸ PropLKCutFree.impL π₁ π₂)
      | _, _ => none
  | some ⟨(_, .var _, _), _⟩ => none
  | some ⟨(_, .bot, _), _⟩ => none
  | none =>
      match findCompound Δ with
      | some ⟨(Δ₁, .neg α, Δ₂), ⟨hΔ, _⟩⟩ =>
          (propSearch (α :: Γ) (Δ₁ ++ Δ₂)).map fun π => hΔ ▸ PropLKCutFree.negR π
      | some ⟨(Δ₁, .and α β, Δ₂), ⟨hΔ, _⟩⟩ =>
          match propSearch Γ (α :: (Δ₁ ++ Δ₂)), propSearch Γ (β :: (Δ₁ ++ Δ₂)) with
          | some π₁, some π₂ => some (hΔ ▸ PropLKCutFree.andR π₁ π₂)
          | _, _ => none
      | some ⟨(Δ₁, .or α β, Δ₂), ⟨hΔ, _⟩⟩ =>
          (propSearch Γ (α :: β :: (Δ₁ ++ Δ₂))).map fun π => hΔ ▸ PropLKCutFree.orR π
      | some ⟨(Δ₁, .imp α β, Δ₂), ⟨hΔ, _⟩⟩ =>
          (propSearch (α :: Γ) (β :: (Δ₁ ++ Δ₂))).map fun π => hΔ ▸ PropLKCutFree.impR π
      | some ⟨(_, .var _, _), _⟩ => none
      | some ⟨(_, .bot, _), _⟩ => none
      | none =>
          match findSplit .bot Γ with
          | some ⟨(Γ₁, Γ₂), hΓ⟩ => some (hΓ ▸ PropLKCutFree.botL)
          | none => findSharedVarAux [] Γ Δ
termination_by listPropWeight Γ + listPropWeight Δ
decreasing_by
  all_goals
    simp_wf
    dsimp only at *
    subst_vars
    simp only [listPropWeight, listPropWeight_append, PropFormula.weight]
    omega

private theorem propSearch_atomic_none {Γ Δ : List PropFormula}
    (hfcΓ : findCompound Γ = none) (hfcΔ : findCompound Δ = none)
    (hbot : findSplit .bot Γ = none) (hsh : findSharedVarAux [] Γ Δ = none) :
    ¬ PropValidSeq Γ Δ := by
  intro hv
  have hnbot : PropFormula.bot ∉ Γ := findSplit_none_not_mem hbot
  have hdisj := findSharedVarAux_none hsh
  let ρ : Nat → Bool := fun v => decide (PropFormula.var v ∈ Γ)
  have hsatΓ : ∀ φ ∈ Γ, propEval ρ φ = true := by
    intro φ hφ
    have hw0 := findCompound_none_weight_zero hfcΓ φ hφ
    cases φ with
    | var v => simp [ρ, propEval, hφ]
    | bot => exact False.elim (hnbot hφ)
    | neg _ | and _ _ | or _ _ | imp _ _ => simp [PropFormula.weight] at hw0
  rcases hv ρ hsatΓ with ⟨ψ, hψ, hs⟩
  have hw0 := findCompound_none_weight_zero hfcΔ ψ hψ
  cases ψ with
  | var v =>
      simp only [propEval, ρ, decide_eq_true_eq] at hs
      exact hdisj v hs hψ
  | bot => cases hs
  | neg _ | and _ _ | or _ _ | imp _ _ => simp [PropFormula.weight] at hw0

/-- Whenever `propSearch Γ Δ` returns `none`, there exists an explicit Boolean countermodel
falsifying `Γ ⊢ Δ`. -/
theorem propSearch_none_countermodel (Γ Δ : List PropFormula)
    (hnone : propSearch Γ Δ = none) : ¬ PropValidSeq Γ Δ := by
  intro hval
  suffices h : ∀ (w : Nat) (Γ Δ : List PropFormula),
      listPropWeight Γ + listPropWeight Δ ≤ w → propSearch Γ Δ = none → ¬ PropValidSeq Γ Δ from
    h (listPropWeight Γ + listPropWeight Δ) Γ Δ (Nat.le_refl _) hnone hval
  intro w
  induction w with
  | zero =>
      intro Γ Δ hw hn hv
      have hfcΓ : findCompound Γ = none := by
        cases h : findCompound Γ with
        | none => rfl
        | some p =>
            rcases p with ⟨⟨Γ₁, φ, Γ₂⟩, ⟨hΓ, hφ⟩⟩
            dsimp only at hΓ hφ
            rw [hΓ, listPropWeight_append] at hw
            simp [listPropWeight] at hw; omega
      have hfcΔ : findCompound Δ = none := by
        cases h : findCompound Δ with
        | none => rfl
        | some p =>
            rcases p with ⟨⟨Δ₁, ψ, Δ₂⟩, ⟨hΔ, hψ⟩⟩
            dsimp only at hΔ hψ
            rw [hΔ, listPropWeight_append] at hw
            simp [listPropWeight] at hw; omega
      unfold propSearch at hn
      simp only [hfcΓ, hfcΔ] at hn
      cases hbot : findSplit .bot Γ with
      | some _ => rw [hbot] at hn; cases hn
      | none =>
          rw [hbot] at hn
          exact propSearch_atomic_none hfcΓ hfcΔ hbot hn hv
  | succ w ih =>
      intro Γ Δ hw hn hv
      unfold propSearch at hn
      cases hfcΓ : findCompound Γ with
      | some p =>
          rcases p with ⟨⟨Γ₁, φ, Γ₂⟩, ⟨hΓ, hφ⟩⟩
          dsimp only at hΓ hφ
          rw [hfcΓ] at hn
          cases φ with
          | var _ | bot => simp [PropFormula.weight] at hφ
          | neg α =>
              have hlt : listPropWeight (Γ₁ ++ Γ₂) + listPropWeight (α :: Δ) ≤ w := by
                rw [hΓ] at hw
                simp only [listPropWeight, listPropWeight_append, PropFormula.weight] at hw ⊢; omega
              have hsub : propSearch (Γ₁ ++ Γ₂) (α :: Δ) = none := by
                cases hs : propSearch (Γ₁ ++ Γ₂) (α :: Δ) with
                | none => rfl
                | some _ => simp [hs] at hn
              refine ih _ _ hlt hsub (fun ρ h1 => ?_)
              by_cases hα : propEval ρ α = true
              · exact ⟨α, List.mem_cons_self, hα⟩
              · have hf : propEval ρ α = false := Bool.eq_false_iff.mpr hα
                rcases hv ρ (fun χ hχ => by
                  rw [hΓ] at hχ
                  rcases List.mem_append.mp hχ with hl | hr
                  · exact h1 χ (List.mem_append_left _ hl)
                  · rcases List.mem_cons.mp hr with rfl | hr'
                    · simp [propEval, hf]
                    · exact h1 χ (List.mem_append_right _ hr')) with ⟨ψ, hψ, hs⟩
                exact ⟨ψ, List.mem_cons_of_mem _ hψ, hs⟩
          | and α β =>
              have hlt : listPropWeight (α :: β :: (Γ₁ ++ Γ₂)) + listPropWeight Δ ≤ w := by
                rw [hΓ] at hw
                simp only [listPropWeight, listPropWeight_append, PropFormula.weight] at hw ⊢; omega
              have hsub : propSearch (α :: β :: (Γ₁ ++ Γ₂)) Δ = none := by
                cases hs : propSearch (α :: β :: (Γ₁ ++ Γ₂)) Δ with
                | none => rfl
                | some _ => simp [hs] at hn
              refine ih _ _ hlt hsub (fun ρ h1 => hv ρ (fun χ hχ => ?_))
              rw [hΓ] at hχ
              rcases List.mem_append.mp hχ with hl | hr
              · exact h1 χ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hl)))
              · rcases List.mem_cons.mp hr with rfl | hr'
                · simp [propEval, h1 α List.mem_cons_self,
                    h1 β (List.mem_cons_of_mem _ List.mem_cons_self)]
                · exact h1 χ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr')))
          | or α β =>
              have hlt1 : listPropWeight (α :: (Γ₁ ++ Γ₂)) + listPropWeight Δ ≤ w := by
                rw [hΓ] at hw
                simp only [listPropWeight, listPropWeight_append, PropFormula.weight] at hw ⊢; omega
              have hlt2 : listPropWeight (β :: (Γ₁ ++ Γ₂)) + listPropWeight Δ ≤ w := by
                rw [hΓ] at hw
                simp only [listPropWeight, listPropWeight_append, PropFormula.weight] at hw ⊢; omega
              have hsub : propSearch (α :: (Γ₁ ++ Γ₂)) Δ = none ∨
                  propSearch (β :: (Γ₁ ++ Γ₂)) Δ = none := by
                cases hs1 : propSearch (α :: (Γ₁ ++ Γ₂)) Δ with
                | none => exact Or.inl rfl
                | some _ =>
                    cases hs2 : propSearch (β :: (Γ₁ ++ Γ₂)) Δ with
                    | none => exact Or.inr rfl
                    | some _ => simp [hs1, hs2] at hn
              rcases hsub with hs1 | hs2
              · refine ih _ _ hlt1 hs1 (fun ρ h1 => hv ρ (fun χ hχ => ?_))
                rw [hΓ] at hχ
                rcases List.mem_append.mp hχ with hl | hr
                · exact h1 χ (List.mem_cons_of_mem _ (List.mem_append_left _ hl))
                · rcases List.mem_cons.mp hr with rfl | hr'
                  · simp [propEval, h1 α List.mem_cons_self]
                  · exact h1 χ (List.mem_cons_of_mem _ (List.mem_append_right _ hr'))
              · refine ih _ _ hlt2 hs2 (fun ρ h1 => hv ρ (fun χ hχ => ?_))
                rw [hΓ] at hχ
                rcases List.mem_append.mp hχ with hl | hr
                · exact h1 χ (List.mem_cons_of_mem _ (List.mem_append_left _ hl))
                · rcases List.mem_cons.mp hr with rfl | hr'
                  · simp [propEval, h1 β List.mem_cons_self]
                  · exact h1 χ (List.mem_cons_of_mem _ (List.mem_append_right _ hr'))
          | imp α β =>
              have hlt1 : listPropWeight (Γ₁ ++ Γ₂) + listPropWeight (α :: Δ) ≤ w := by
                rw [hΓ] at hw
                simp only [listPropWeight, listPropWeight_append, PropFormula.weight] at hw ⊢; omega
              have hlt2 : listPropWeight (β :: (Γ₁ ++ Γ₂)) + listPropWeight Δ ≤ w := by
                rw [hΓ] at hw
                simp only [listPropWeight, listPropWeight_append, PropFormula.weight] at hw ⊢; omega
              have hsub : propSearch (Γ₁ ++ Γ₂) (α :: Δ) = none ∨
                  propSearch (β :: (Γ₁ ++ Γ₂)) Δ = none := by
                cases hs1 : propSearch (Γ₁ ++ Γ₂) (α :: Δ) with
                | none => exact Or.inl rfl
                | some _ =>
                    cases hs2 : propSearch (β :: (Γ₁ ++ Γ₂)) Δ with
                    | none => exact Or.inr rfl
                    | some _ => simp [hs1, hs2] at hn
              rcases hsub with hs1 | hs2
              · refine ih _ _ hlt1 hs1 (fun ρ h1 => ?_)
                by_cases hα : propEval ρ α = true
                · exact ⟨α, List.mem_cons_self, hα⟩
                · have hf : propEval ρ α = false := Bool.eq_false_iff.mpr hα
                  rcases hv ρ (fun χ hχ => by
                    rw [hΓ] at hχ
                    rcases List.mem_append.mp hχ with hl | hr
                    · exact h1 χ (List.mem_append_left _ hl)
                    · rcases List.mem_cons.mp hr with rfl | hr'
                      · simp [propEval, hf]
                      · exact h1 χ (List.mem_append_right _ hr')) with ⟨ψ, hψ, hs⟩
                  exact ⟨ψ, List.mem_cons_of_mem _ hψ, hs⟩
              · refine ih _ _ hlt2 hs2 (fun ρ h1 => hv ρ (fun χ hχ => ?_))
                rw [hΓ] at hχ
                rcases List.mem_append.mp hχ with hl | hr
                · exact h1 χ (List.mem_cons_of_mem _ (List.mem_append_left _ hl))
                · rcases List.mem_cons.mp hr with rfl | hr'
                  · simp [propEval, h1 β List.mem_cons_self]
                  · exact h1 χ (List.mem_cons_of_mem _ (List.mem_append_right _ hr'))
      | none =>
          rw [hfcΓ] at hn
          cases hfcΔ : findCompound Δ with
          | some p =>
              rcases p with ⟨⟨Δ₁, ψ, Δ₂⟩, ⟨hΔ, hψ⟩⟩
              dsimp only at hΔ hψ
              rw [hfcΔ] at hn
              cases ψ with
              | var _ | bot => simp [PropFormula.weight] at hψ
              | neg α =>
                  have hlt : listPropWeight (α :: Γ) + listPropWeight (Δ₁ ++ Δ₂) ≤ w := by
                    rw [hΔ] at hw
                    simp only [listPropWeight, listPropWeight_append, PropFormula.weight] at hw ⊢; omega
                  have hsub : propSearch (α :: Γ) (Δ₁ ++ Δ₂) = none := by
                    cases hs : propSearch (α :: Γ) (Δ₁ ++ Δ₂) with
                    | none => rfl
                    | some _ => simp [hs] at hn
                  refine ih _ _ hlt hsub (fun ρ h1 => ?_)
                  rcases hv ρ (fun χ hχ => h1 χ (List.mem_cons_of_mem _ hχ)) with ⟨θ, hθ, hst⟩
                  rw [hΔ] at hθ
                  rcases List.mem_append.mp hθ with hl | hr
                  · exact ⟨θ, List.mem_append_left _ hl, hst⟩
                  · rcases List.mem_cons.mp hr with rfl | hr'
                    · have hα := h1 α List.mem_cons_self
                      simp [propEval, hα] at hst
                    · exact ⟨θ, List.mem_append_right _ hr', hst⟩
              | and α β =>
                  have hlt1 : listPropWeight Γ + listPropWeight (α :: (Δ₁ ++ Δ₂)) ≤ w := by
                    rw [hΔ] at hw
                    simp only [listPropWeight, listPropWeight_append, PropFormula.weight] at hw ⊢; omega
                  have hlt2 : listPropWeight Γ + listPropWeight (β :: (Δ₁ ++ Δ₂)) ≤ w := by
                    rw [hΔ] at hw
                    simp only [listPropWeight, listPropWeight_append, PropFormula.weight] at hw ⊢; omega
                  have hsub : propSearch Γ (α :: (Δ₁ ++ Δ₂)) = none ∨
                      propSearch Γ (β :: (Δ₁ ++ Δ₂)) = none := by
                    cases hs1 : propSearch Γ (α :: (Δ₁ ++ Δ₂)) with
                    | none => exact Or.inl rfl
                    | some _ =>
                        cases hs2 : propSearch Γ (β :: (Δ₁ ++ Δ₂)) with
                        | none => exact Or.inr rfl
                        | some _ => simp [hs1, hs2] at hn
                  rcases hsub with hs1 | hs2
                  · refine ih _ _ hlt1 hs1 (fun ρ h1 => ?_)
                    rcases hv ρ h1 with ⟨θ, hθ, hst⟩
                    rw [hΔ] at hθ
                    rcases List.mem_append.mp hθ with hl | hr
                    · exact ⟨θ, List.mem_cons_of_mem _ (List.mem_append_left _ hl), hst⟩
                    · rcases List.mem_cons.mp hr with rfl | hr'
                      · simp only [propEval, Bool.and_eq_true] at hst
                        exact ⟨α, List.mem_cons_self, hst.1⟩
                      · exact ⟨θ, List.mem_cons_of_mem _ (List.mem_append_right _ hr'), hst⟩
                  · refine ih _ _ hlt2 hs2 (fun ρ h1 => ?_)
                    rcases hv ρ h1 with ⟨θ, hθ, hst⟩
                    rw [hΔ] at hθ
                    rcases List.mem_append.mp hθ with hl | hr
                    · exact ⟨θ, List.mem_cons_of_mem _ (List.mem_append_left _ hl), hst⟩
                    · rcases List.mem_cons.mp hr with rfl | hr'
                      · simp only [propEval, Bool.and_eq_true] at hst
                        exact ⟨β, List.mem_cons_self, hst.2⟩
                      · exact ⟨θ, List.mem_cons_of_mem _ (List.mem_append_right _ hr'), hst⟩
              | or α β =>
                  have hlt : listPropWeight Γ + listPropWeight (α :: β :: (Δ₁ ++ Δ₂)) ≤ w := by
                    rw [hΔ] at hw
                    simp only [listPropWeight, listPropWeight_append, PropFormula.weight] at hw ⊢; omega
                  have hsub : propSearch Γ (α :: β :: (Δ₁ ++ Δ₂)) = none := by
                    cases hs : propSearch Γ (α :: β :: (Δ₁ ++ Δ₂)) with
                    | none => rfl
                    | some _ => simp [hs] at hn
                  refine ih _ _ hlt hsub (fun ρ h1 => ?_)
                  rcases hv ρ h1 with ⟨θ, hθ, hst⟩
                  rw [hΔ] at hθ
                  rcases List.mem_append.mp hθ with hl | hr
                  · exact ⟨θ, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hl)), hst⟩
                  · rcases List.mem_cons.mp hr with rfl | hr'
                    · simp only [propEval, Bool.or_eq_true] at hst
                      rcases hst with ha | hb
                      · exact ⟨α, List.mem_cons_self, ha⟩
                      · exact ⟨β, List.mem_cons_of_mem _ List.mem_cons_self, hb⟩
                    · exact ⟨θ, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr')), hst⟩
              | imp α β =>
                  have hlt : listPropWeight (α :: Γ) + listPropWeight (β :: (Δ₁ ++ Δ₂)) ≤ w := by
                    rw [hΔ] at hw
                    simp only [listPropWeight, listPropWeight_append, PropFormula.weight] at hw ⊢; omega
                  have hsub : propSearch (α :: Γ) (β :: (Δ₁ ++ Δ₂)) = none := by
                    cases hs : propSearch (α :: Γ) (β :: (Δ₁ ++ Δ₂)) with
                    | none => rfl
                    | some _ => simp [hs] at hn
                  refine ih _ _ hlt hsub (fun ρ h1 => ?_)
                  rcases hv ρ (fun χ hχ => h1 χ (List.mem_cons_of_mem _ hχ)) with ⟨θ, hθ, hst⟩
                  rw [hΔ] at hθ
                  rcases List.mem_append.mp hθ with hl | hr
                  · exact ⟨θ, List.mem_cons_of_mem _ (List.mem_append_left _ hl), hst⟩
                  · rcases List.mem_cons.mp hr with rfl | hr'
                    · have hα := h1 α List.mem_cons_self
                      simp only [propEval, hα, Bool.not_true, Bool.false_or] at hst
                      exact ⟨β, List.mem_cons_self, hst⟩
                    · exact ⟨θ, List.mem_cons_of_mem _ (List.mem_append_right _ hr'), hst⟩
          | none =>
              rw [hfcΔ] at hn
              cases hbot : findSplit .bot Γ with
              | some _ => rw [hbot] at hn; cases hn
              | none =>
                  rw [hbot] at hn
                  exact propSearch_atomic_none hfcΓ hfcΔ hbot hn hv

/-- **Completeness of Computable Propositional Proof Search:** Every semantically valid
propositional sequent `Γ ⊢ Δ` yields a concrete cut-free derivation `propSearch Γ Δ = some π`. -/
theorem propSearch_complete {Γ Δ : List PropFormula} (hval : PropValidSeq Γ Δ) :
    ∃ π : PropLKCutFree Γ Δ, propSearch Γ Δ = some π := by
  cases h : propSearch Γ Δ with
  | some π => exact ⟨π, rfl⟩
  | none => exact False.elim (propSearch_none_countermodel Γ Δ h hval)

/-- Filter elements of `xs` whose matching Boolean tag equals `side`. -/
def filterBySide (side : Bool) : List PropFormula → List Bool → List PropFormula
  | [], _ => []
  | _, [] => []
  | φ :: xs, b :: bs => if b == side then φ :: filterBySide side xs bs else filterBySide side xs bs

private theorem mem_filterBySide_split (side : Bool) (xs ys : List PropFormula)
    (φ : PropFormula) (ts : List Bool) (hlen : ts.length = (xs ++ φ :: ys).length)
    (χ : PropFormula) :
    χ ∈ filterBySide side (xs ++ φ :: ys) ts ↔
      (ts.getD xs.length false = side ∧ χ = φ) ∨
      χ ∈ filterBySide side (xs ++ ys) (ts.take xs.length ++ ts.drop (xs.length + 1)) := by
  induction xs generalizing ts with
  | nil =>
      cases ts with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.nil_append, List.length_nil, List.take_zero, List.drop_succ_cons,
            List.drop_zero, List.getD_cons_zero, filterBySide]
          cases hb : (b == side)
          · have hne : b ≠ side := by intro h; subst h; simp at hb
            simp [hne]
          · have heq : b = side := beq_iff_eq.mp hb
            simp [heq]
  | cons x xs ih =>
      cases ts with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.cons_append, List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hrec := ih bs hlen
          simp only [List.cons_append, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
            List.getD_cons_succ, filterBySide]
          cases (b == side)
          · simp [hrec]
          · simp [hrec]; tauto

private theorem mem_filterBySide_same {side : Bool} {xs ys : List PropFormula}
    {φ : PropFormula} {ts : List Bool} (hlen : ts.length = (xs ++ φ :: ys).length)
    (hb : ts.getD xs.length false = side) {χ : PropFormula} :
    χ ∈ filterBySide side (xs ++ φ :: ys) ts ↔
      χ = φ ∨ χ ∈ filterBySide side (xs ++ ys) (ts.take xs.length ++ ts.drop (xs.length + 1)) := by
  rw [mem_filterBySide_split side xs ys φ ts hlen χ, hb]; simp

private theorem mem_filterBySide_diff {side : Bool} {xs ys : List PropFormula}
    {φ : PropFormula} {ts : List Bool} (hlen : ts.length = (xs ++ φ :: ys).length)
    (hb : ts.getD xs.length false ≠ side) {χ : PropFormula} :
    χ ∈ filterBySide side (xs ++ φ :: ys) ts ↔
      χ ∈ filterBySide side (xs ++ ys) (ts.take xs.length ++ ts.drop (xs.length + 1)) := by
  rw [mem_filterBySide_split side xs ys φ ts hlen χ]
  exact ⟨fun h => by rcases h with ⟨heq, _⟩ | hm; exact False.elim (hb heq); exact hm, Or.inr⟩

/-- **Linear-Size Propositional Maehara Interpolant Extractor (`propMaeharaInterp`):**
Given any cut-free propositional derivation `π : PropLKCutFree Γ Δ` and side-assignment tags
`tΓ, tΔ` (`true` = Side 1, `false` = Side 2), constructively extracts a Craig–Lyndon interpolant
of size `≤ 2 * π.size`. -/
def propMaeharaInterp : {Γ Δ : List PropFormula} → PropLKCutFree Γ Δ →
    List Bool → List Bool → PropFormula
  | _, _, @PropLKCutFree.ax Γ₁ _ Δ₁ _ v, tΓ, tΔ =>
      match tΓ.getD Γ₁.length false, tΔ.getD Δ₁.length false with
      | true, true => .bot
      | false, false => .top
      | true, false => .var v
      | false, true => .neg (.var v)
  | _, _, @PropLKCutFree.botL Γ₁ _ _, tΓ, _ =>
      if tΓ.getD Γ₁.length false then .bot else .top
  | _, _, @PropLKCutFree.negL Γ₁ _ _ _ π, tΓ, tΔ =>
      let b := tΓ.getD Γ₁.length false
      propMaeharaInterp π (tΓ.take Γ₁.length ++ tΓ.drop (Γ₁.length + 1)) (b :: tΔ)
  | _, _, @PropLKCutFree.negR _ Δ₁ _ _ π, tΓ, tΔ =>
      let b := tΔ.getD Δ₁.length false
      propMaeharaInterp π (b :: tΓ) (tΔ.take Δ₁.length ++ tΔ.drop (Δ₁.length + 1))
  | _, _, @PropLKCutFree.andL Γ₁ _ _ _ _ π, tΓ, tΔ =>
      let b := tΓ.getD Γ₁.length false
      propMaeharaInterp π (b :: b :: (tΓ.take Γ₁.length ++ tΓ.drop (Γ₁.length + 1))) tΔ
  | _, _, @PropLKCutFree.andR _ Δ₁ _ _ _ π₁ π₂, tΓ, tΔ =>
      let b := tΔ.getD Δ₁.length false
      let tΔ' := b :: (tΔ.take Δ₁.length ++ tΔ.drop (Δ₁.length + 1))
      let i₁ := propMaeharaInterp π₁ tΓ tΔ'
      let i₂ := propMaeharaInterp π₂ tΓ tΔ'
      if b then .or i₁ i₂ else .and i₁ i₂
  | _, _, @PropLKCutFree.orL Γ₁ _ _ _ _ π₁ π₂, tΓ, tΔ =>
      let b := tΓ.getD Γ₁.length false
      let tΓ' := b :: (tΓ.take Γ₁.length ++ tΓ.drop (Γ₁.length + 1))
      let i₁ := propMaeharaInterp π₁ tΓ' tΔ
      let i₂ := propMaeharaInterp π₂ tΓ' tΔ
      if b then .or i₁ i₂ else .and i₁ i₂
  | _, _, @PropLKCutFree.orR _ Δ₁ _ _ _ π, tΓ, tΔ =>
      let b := tΔ.getD Δ₁.length false
      propMaeharaInterp π tΓ (b :: b :: (tΔ.take Δ₁.length ++ tΔ.drop (Δ₁.length + 1)))
  | _, _, @PropLKCutFree.impL Γ₁ _ _ _ _ π₁ π₂, tΓ, tΔ =>
      let b := tΓ.getD Γ₁.length false
      let rest := tΓ.take Γ₁.length ++ tΓ.drop (Γ₁.length + 1)
      let i₁ := propMaeharaInterp π₁ rest (b :: tΔ)
      let i₂ := propMaeharaInterp π₂ (b :: rest) tΔ
      if b then .or i₁ i₂ else .and i₁ i₂
  | _, _, @PropLKCutFree.impR _ Δ₁ _ _ _ π, tΓ, tΔ =>
      let b := tΔ.getD Δ₁.length false
      let rest := tΔ.take Δ₁.length ++ tΔ.drop (Δ₁.length + 1)
      propMaeharaInterp π (b :: tΓ) (b :: rest)

/-- **Exact Linear Interpolant Size Bound:** For every cut-free propositional derivation `π`,
`propMaeharaInterp` produces an interpolant of AST size at most `2 * π.size`. -/
theorem propMaeharaInterp_size_le {Γ Δ : List PropFormula} (π : PropLKCutFree Γ Δ)
    (tΓ tΔ : List Bool) :
    (propMaeharaInterp π tΓ tΔ).propSize ≤ 2 * π.size := by
  induction π generalizing tΓ tΔ with
  | ax v =>
      dsimp only [propMaeharaInterp, PropLKCutFree.size]
      cases tΓ.getD _ false <;> cases tΔ.getD _ false <;>
        simp [PropFormula.propSize, PropFormula.top]
  | botL =>
      dsimp only [propMaeharaInterp, PropLKCutFree.size]
      cases tΓ.getD _ false <;> simp [PropFormula.propSize, PropFormula.top]
  | @negL Γ₁ _ _ _ _ ih =>
      have h := ih (tΓ.take Γ₁.length ++ tΓ.drop (Γ₁.length + 1)) (tΓ.getD Γ₁.length false :: tΔ)
      dsimp only [propMaeharaInterp, PropLKCutFree.size]; omega
  | @negR _ Δ₁ _ _ _ ih =>
      have h := ih (tΔ.getD Δ₁.length false :: tΓ) (tΔ.take Δ₁.length ++ tΔ.drop (Δ₁.length + 1))
      dsimp only [propMaeharaInterp, PropLKCutFree.size]; omega
  | @andL Γ₁ _ _ _ _ _ ih =>
      have h := ih (tΓ.getD Γ₁.length false :: tΓ.getD Γ₁.length false ::
        (tΓ.take Γ₁.length ++ tΓ.drop (Γ₁.length + 1))) tΔ
      dsimp only [propMaeharaInterp, PropLKCutFree.size]; omega
  | @andR _ Δ₁ _ _ _ _ _ ih1 ih2 =>
      have h1 := ih1 tΓ (tΔ.getD Δ₁.length false :: (tΔ.take Δ₁.length ++ tΔ.drop (Δ₁.length + 1)))
      have h2 := ih2 tΓ (tΔ.getD Δ₁.length false :: (tΔ.take Δ₁.length ++ tΔ.drop (Δ₁.length + 1)))
      dsimp only [propMaeharaInterp, PropLKCutFree.size]
      cases hb : tΔ.getD Δ₁.length false
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, PropFormula.propSize] at h1 h2 ⊢; omega
      · simp only [hb, ↓reduceIte, PropFormula.propSize] at h1 h2 ⊢; omega
  | @orL Γ₁ _ _ _ _ _ _ ih1 ih2 =>
      have h1 := ih1 (tΓ.getD Γ₁.length false :: (tΓ.take Γ₁.length ++ tΓ.drop (Γ₁.length + 1))) tΔ
      have h2 := ih2 (tΓ.getD Γ₁.length false :: (tΓ.take Γ₁.length ++ tΓ.drop (Γ₁.length + 1))) tΔ
      dsimp only [propMaeharaInterp, PropLKCutFree.size]
      cases hb : tΓ.getD Γ₁.length false
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, PropFormula.propSize] at h1 h2 ⊢; omega
      · simp only [hb, ↓reduceIte, PropFormula.propSize] at h1 h2 ⊢; omega
  | @orR _ Δ₁ _ _ _ _ ih =>
      have h := ih tΓ (tΔ.getD Δ₁.length false :: tΔ.getD Δ₁.length false ::
        (tΔ.take Δ₁.length ++ tΔ.drop (Δ₁.length + 1)))
      dsimp only [propMaeharaInterp, PropLKCutFree.size]; omega
  | @impL Γ₁ _ _ _ _ _ _ ih1 ih2 =>
      have h1 := ih1 (tΓ.take Γ₁.length ++ tΓ.drop (Γ₁.length + 1)) (tΓ.getD Γ₁.length false :: tΔ)
      have h2 := ih2 (tΓ.getD Γ₁.length false :: (tΓ.take Γ₁.length ++ tΓ.drop (Γ₁.length + 1))) tΔ
      dsimp only [propMaeharaInterp, PropLKCutFree.size]
      cases hb : tΓ.getD Γ₁.length false
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, PropFormula.propSize] at h1 h2 ⊢; omega
      · simp only [hb, ↓reduceIte, PropFormula.propSize] at h1 h2 ⊢; omega
  | @impR _ Δ₁ _ _ _ _ ih =>
      have h := ih (tΔ.getD Δ₁.length false :: tΓ)
        (tΔ.getD Δ₁.length false :: (tΔ.take Δ₁.length ++ tΔ.drop (Δ₁.length + 1)))
      dsimp only [propMaeharaInterp, PropLKCutFree.size]; omega

/-- Positive propositional vocabulary of a list of formulas. -/
def propListPosVocab (xs : List PropFormula) : List Nat :=
  xs.flatMap PropFormula.posVocab

/-- Negative propositional vocabulary of a list of formulas. -/
def propListNegVocab (xs : List PropFormula) : List Nat :=
  xs.flatMap PropFormula.negVocab

/-- Full propositional vocabulary of a list of formulas. -/
def propListVocab (xs : List PropFormula) : List Nat :=
  xs.flatMap PropFormula.vocab

private theorem len_drop_split {xs ys : List PropFormula} {φ : PropFormula} {ts : List Bool}
    (h : ts.length = (xs ++ φ :: ys).length) :
    (ts.take xs.length ++ ts.drop (xs.length + 1)).length = (xs ++ ys).length := by
  simp only [List.length_append, List.length_cons] at h ⊢
  simp only [List.length_take, List.length_drop]; omega

/-- Signed propositional vocabulary of a list of formulas (`true` = positive, `false` = negative). -/
def propListSignedVocab (pol : Bool) (xs : List PropFormula) : List Nat :=
  xs.flatMap (PropFormula.signedVocab pol)

private theorem propValid_ext {Γ₁ Γ₂ Δ₁ Δ₂ : List PropFormula}
    (hΓ : ∀ χ, χ ∈ Γ₁ ↔ χ ∈ Γ₂) (hΔ : ∀ χ, χ ∈ Δ₁ ↔ χ ∈ Δ₂) :
    PropValidSeq Γ₁ Δ₁ → PropValidSeq Γ₂ Δ₂ := fun hv ρ hsat => by
  rcases hv ρ (fun χ hχ => hsat χ ((hΓ χ).mp hχ)) with ⟨ψ, hψ, hs⟩
  exact ⟨ψ, (hΔ ψ).mp hψ, hs⟩

private theorem signed_ext {A B : List PropFormula} (h : ∀ χ, χ ∈ A ↔ χ ∈ B) (pol : Bool) (v : Nat) :
    v ∈ propListSignedVocab pol A ↔ v ∈ propListSignedVocab pol B := by
  simp only [propListSignedVocab, List.mem_flatMap, h]

private theorem signed_or_lift {P Q P' Q' : List PropFormula} {pol : Bool} {v : Nat}
    (hP : ∀ χ ∈ P, v ∈ χ.signedVocab pol →
      v ∈ propListSignedVocab pol P' ∨ v ∈ propListSignedVocab (!pol) Q')
    (hQ : ∀ χ ∈ Q, v ∈ χ.signedVocab (!pol) →
      v ∈ propListSignedVocab pol P' ∨ v ∈ propListSignedVocab (!pol) Q')
    (h : v ∈ propListSignedVocab pol P ∨ v ∈ propListSignedVocab (!pol) Q) :
    v ∈ propListSignedVocab pol P' ∨ v ∈ propListSignedVocab (!pol) Q' := by
  rcases h with h1 | h2
  · rcases List.mem_flatMap.mp h1 with ⟨χ, hχ, hv⟩; exact hP χ hχ hv
  · rcases List.mem_flatMap.mp h2 with ⟨χ, hχ, hv⟩; exact hQ χ hχ hv

private theorem signed_or_lift_side2 {P Q P' Q' : List PropFormula} {pol : Bool} {v : Nat}
    (hP : ∀ χ ∈ P, v ∈ χ.signedVocab (!pol) →
      v ∈ propListSignedVocab (!pol) P' ∨ v ∈ propListSignedVocab pol Q')
    (hQ : ∀ χ ∈ Q, v ∈ χ.signedVocab pol →
      v ∈ propListSignedVocab (!pol) P' ∨ v ∈ propListSignedVocab pol Q')
    (h : v ∈ propListSignedVocab (!pol) P ∨ v ∈ propListSignedVocab pol Q) :
    v ∈ propListSignedVocab (!pol) P' ∨ v ∈ propListSignedVocab pol Q' := by
  rcases h with h1 | h2
  · rcases List.mem_flatMap.mp h1 with ⟨χ, hχ, hv⟩; exact hP χ hχ hv
  · rcases List.mem_flatMap.mp h2 with ⟨χ, hχ, hv⟩; exact hQ χ hχ hv

private theorem signed_mem_of_mem {pol : Bool} {v : Nat} {φ : PropFormula} {xs : List PropFormula}
    (hφ : φ ∈ xs) (hv : v ∈ φ.signedVocab pol) : v ∈ propListSignedVocab pol xs :=
  List.mem_flatMap.mpr ⟨φ, hφ, hv⟩

private theorem propValid_consL {I : PropFormula} {Γ₁ Γ₂ Δ : List PropFormula}
    (hΓ : ∀ χ, χ ∈ Γ₂ ↔ χ ∈ Γ₁) (hv : PropValidSeq (I :: Γ₁) Δ) :
    PropValidSeq (I :: Γ₂) Δ :=
  propValid_ext (fun χ => by simp [hΓ]) (fun _ => Iff.rfl) hv

private theorem propValid_consR {I : PropFormula} {Γ Δ₁ Δ₂ : List PropFormula}
    (hΔ : ∀ χ, χ ∈ Δ₂ ↔ χ ∈ Δ₁) (hv : PropValidSeq Γ (I :: Δ₁)) :
    PropValidSeq Γ (I :: Δ₂) :=
  propValid_ext (fun _ => Iff.rfl) (fun χ => by simp [hΔ]) hv

private theorem propValid_andR_side1 {Γ Δ : List PropFormula} {I₁ I₂ : PropFormula}
    (h1 : PropValidSeq Γ (I₁ :: Δ)) (h2 : PropValidSeq Γ (I₂ :: Δ)) :
    PropValidSeq Γ (.and I₁ I₂ :: Δ) := fun ρ hs => by
  rcases h1 ρ hs with ⟨θ₁, hθ₁, hs1⟩
  rcases List.mem_cons.mp hθ₁ with heq1 | hm1
  · rw [heq1] at hs1
    rcases h2 ρ hs with ⟨θ₂, hθ₂, hs2⟩
    rcases List.mem_cons.mp hθ₂ with heq2 | hm2
    · rw [heq2] at hs2
      exact ⟨.and I₁ I₂, List.mem_cons_self, by simp [propEval, hs1, hs2]⟩
    · exact ⟨θ₂, List.mem_cons_of_mem _ hm2, hs2⟩
  · exact ⟨θ₁, List.mem_cons_of_mem _ hm1, hs1⟩

private theorem propValid_orL_side2 {Γ Δ : List PropFormula} {I₁ I₂ : PropFormula}
    (h1 : PropValidSeq (I₁ :: Γ) Δ) (h2 : PropValidSeq (I₂ :: Γ) Δ) :
    PropValidSeq (.or I₁ I₂ :: Γ) Δ := fun ρ hs => by
  have hor := hs (.or I₁ I₂) List.mem_cons_self
  simp only [propEval, Bool.or_eq_true] at hor
  rcases hor with s1 | s2
  · exact h1 ρ (fun χ hχ => by
      rcases List.mem_cons.mp hχ with heq | hm
      · rw [heq]; exact s1
      · exact hs χ (List.mem_cons_of_mem _ hm))
  · exact h2 ρ (fun χ hχ => by
      rcases List.mem_cons.mp hχ with heq | hm
      · rw [heq]; exact s2
      · exact hs χ (List.mem_cons_of_mem _ hm))

private theorem s1_sameG {G G' D : List PropFormula} {pol : Bool} {v : Nat}
    (h : ∀ χ, χ ∈ G' ↔ χ ∈ G)
    (hx : v ∈ propListSignedVocab pol G ∨ v ∈ propListSignedVocab (!pol) D) :
    v ∈ propListSignedVocab pol G' ∨ v ∈ propListSignedVocab (!pol) D := by
  rcases hx with a | b; exact Or.inl ((signed_ext h pol v).mpr a); exact Or.inr b

private theorem s1_sameD {G D D' : List PropFormula} {pol : Bool} {v : Nat}
    (h : ∀ χ, χ ∈ D' ↔ χ ∈ D)
    (hx : v ∈ propListSignedVocab pol G ∨ v ∈ propListSignedVocab (!pol) D) :
    v ∈ propListSignedVocab pol G ∨ v ∈ propListSignedVocab (!pol) D' := by
  rcases hx with a | b; exact Or.inl a; exact Or.inr ((signed_ext h (!pol) v).mpr b)

private theorem s2_sameG {G G' D : List PropFormula} {pol : Bool} {v : Nat}
    (h : ∀ χ, χ ∈ G' ↔ χ ∈ G)
    (hx : v ∈ propListSignedVocab (!pol) G ∨ v ∈ propListSignedVocab pol D) :
    v ∈ propListSignedVocab (!pol) G' ∨ v ∈ propListSignedVocab pol D := by
  rcases hx with a | b; exact Or.inl ((signed_ext h (!pol) v).mpr a); exact Or.inr b

private theorem s2_sameD {G D D' : List PropFormula} {pol : Bool} {v : Nat}
    (h : ∀ χ, χ ∈ D' ↔ χ ∈ D)
    (hx : v ∈ propListSignedVocab (!pol) G ∨ v ∈ propListSignedVocab pol D) :
    v ∈ propListSignedVocab (!pol) G ∨ v ∈ propListSignedVocab pol D' := by
  rcases hx with a | b; exact Or.inl a; exact Or.inr ((signed_ext h pol v).mpr b)

private theorem propMaeharaInterp_signed_spec {Γ Δ : List PropFormula} (π : PropLKCutFree Γ Δ)
    (tΓ tΔ : List Bool) (hL : tΓ.length = Γ.length) (hR : tΔ.length = Δ.length) :
    let I := propMaeharaInterp π tΓ tΔ
    let Γ₁ := filterBySide true Γ tΓ
    let Γ₂ := filterBySide false Γ tΓ
    let Δ₁ := filterBySide true Δ tΔ
    let Δ₂ := filterBySide false Δ tΔ
    PropValidSeq Γ₁ (I :: Δ₁) ∧
    PropValidSeq (I :: Γ₂) Δ₂ ∧
    (∀ (pol : Bool) (v : Nat), v ∈ I.signedVocab pol →
      (v ∈ propListSignedVocab pol Γ₁ ∨ v ∈ propListSignedVocab (!pol) Δ₁) ∧
      (v ∈ propListSignedVocab (!pol) Γ₂ ∨ v ∈ propListSignedVocab pol Δ₂)) := by
  induction π generalizing tΓ tΔ with
  | @ax Γ₁ Γ₂ Δ₁ Δ₂ v =>
      dsimp only [propMaeharaInterp]
      cases hbL : tΓ.getD Γ₁.length false <;> cases hbR : tΔ.getD Δ₁.length false
      · have hG2 : PropFormula.var v ∈ filterBySide false (Γ₁ ++ .var v :: Γ₂) tΓ :=
          (mem_filterBySide_same hL hbL).mpr (Or.inl rfl)
        have hD2 : PropFormula.var v ∈ filterBySide false (Δ₁ ++ .var v :: Δ₂) tΔ :=
          (mem_filterBySide_same hR hbR).mpr (Or.inl rfl)
        refine ⟨fun _ _ => ⟨.top, List.mem_cons_self, rfl⟩,
          fun ρ hs => ⟨.var v, hD2, hs _ (List.mem_cons_of_mem _ hG2)⟩,
          fun pol _ h => by cases pol <;> simp [PropFormula.top, PropFormula.signedVocab] at h⟩
      · have hG2 : PropFormula.var v ∈ filterBySide false (Γ₁ ++ .var v :: Γ₂) tΓ :=
          (mem_filterBySide_same hL hbL).mpr (Or.inl rfl)
        have hD1 : PropFormula.var v ∈ filterBySide true (Δ₁ ++ .var v :: Δ₂) tΔ :=
          (mem_filterBySide_same hR hbR).mpr (Or.inl rfl)
        refine ⟨fun ρ _ => ?_, fun ρ hs => ?_, fun pol w hw => ?_⟩
        · by_cases hv : ρ v = true
          · exact ⟨.var v, List.mem_cons_of_mem _ hD1, hv⟩
          · exact ⟨.neg (.var v), List.mem_cons_self,
              by simp [propEval, Bool.eq_false_iff.mpr hv]⟩
        · have hn := hs _ List.mem_cons_self
          have hv := hs _ (List.mem_cons_of_mem _ hG2)
          simp [propEval] at hn hv; rw [hv] at hn; cases hn
        · cases pol
          · simp only [PropFormula.signedVocab, Bool.not_false, ↓reduceIte,
              List.mem_singleton] at hw
            subst hw
            exact ⟨Or.inr (signed_mem_of_mem hD1 (by simp [PropFormula.signedVocab])),
              Or.inl (signed_mem_of_mem hG2 (by simp [PropFormula.signedVocab]))⟩
          · simp [PropFormula.signedVocab] at hw
      · have hG1 : PropFormula.var v ∈ filterBySide true (Γ₁ ++ .var v :: Γ₂) tΓ :=
          (mem_filterBySide_same hL hbL).mpr (Or.inl rfl)
        have hD2 : PropFormula.var v ∈ filterBySide false (Δ₁ ++ .var v :: Δ₂) tΔ :=
          (mem_filterBySide_same hR hbR).mpr (Or.inl rfl)
        refine ⟨fun ρ hs => ⟨.var v, List.mem_cons_self, hs _ hG1⟩,
          fun ρ hs => ⟨.var v, hD2, hs _ List.mem_cons_self⟩, fun pol w hw => ?_⟩
        cases pol
        · simp [PropFormula.signedVocab] at hw
        · simp only [PropFormula.signedVocab, ↓reduceIte, List.mem_singleton] at hw; subst hw
          exact ⟨Or.inl (signed_mem_of_mem hG1 (by simp [PropFormula.signedVocab])),
            Or.inr (signed_mem_of_mem hD2 (by simp [PropFormula.signedVocab]))⟩
      · have hG1 : PropFormula.var v ∈ filterBySide true (Γ₁ ++ .var v :: Γ₂) tΓ :=
          (mem_filterBySide_same hL hbL).mpr (Or.inl rfl)
        have hD1 : PropFormula.var v ∈ filterBySide true (Δ₁ ++ .var v :: Δ₂) tΔ :=
          (mem_filterBySide_same hR hbR).mpr (Or.inl rfl)
        refine ⟨fun ρ hs => ⟨.var v, List.mem_cons_of_mem _ hD1, hs _ hG1⟩,
          (fun ρ hs => by cases (hs .bot List.mem_cons_self)),
          fun pol _ h => by cases pol <;> simp [PropFormula.signedVocab] at h⟩
  | @botL Γ₁ Γ₂ Δ =>
      dsimp only [propMaeharaInterp]
      cases hbL : tΓ.getD Γ₁.length false
      · have hG2 : PropFormula.bot ∈ filterBySide false (Γ₁ ++ .bot :: Γ₂) tΓ :=
          (mem_filterBySide_same hL hbL).mpr (Or.inl rfl)
        refine ⟨fun _ _ => ⟨.top, List.mem_cons_self, rfl⟩,
          (fun ρ hs => by cases (hs .bot (List.mem_cons_of_mem _ hG2))),
          fun pol _ h => by cases pol <;> simp [PropFormula.top, PropFormula.signedVocab] at h⟩
      · have hG1 : PropFormula.bot ∈ filterBySide true (Γ₁ ++ .bot :: Γ₂) tΓ :=
          (mem_filterBySide_same hL hbL).mpr (Or.inl rfl)
        refine ⟨(fun ρ hs => by cases (hs .bot hG1)),
          (fun ρ hs => by cases (hs .bot List.mem_cons_self)),
          fun pol _ h => by cases pol <;> simp [PropFormula.signedVocab] at h⟩
  | @negL Γ₁ Γ₂ Δ φ _ ih =>
      let rest := tΓ.take Γ₁.length ++ tΓ.drop (Γ₁.length + 1)
      dsimp only [propMaeharaInterp]
      cases hb : tΓ.getD Γ₁.length false
      · have ⟨hv1, hv2, hpol⟩ := ih rest (false :: tΔ) (len_drop_split hL) (by simp [hR])
        simp only [filterBySide, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at hv1 hv2 hpol
        have h1 : ∀ χ, χ ∈ filterBySide true (Γ₁ ++ .neg φ :: Γ₂) tΓ ↔
            χ ∈ filterBySide true (Γ₁ ++ Γ₂) rest :=
          fun _ => mem_filterBySide_diff hL (by rw [hb]; decide)
        have h2 : ∀ χ, χ ∈ filterBySide false (Γ₁ ++ .neg φ :: Γ₂) tΓ ↔
            χ = .neg φ ∨ χ ∈ filterBySide false (Γ₁ ++ Γ₂) rest :=
          fun _ => mem_filterBySide_same hL hb
        refine ⟨propValid_ext (fun χ => (h1 χ).symm) (fun _ => Iff.rfl) hv1,
          fun ρ hs => ?_, fun pol v hv => ?_⟩
        · have hnf := hs (.neg φ) (List.mem_cons_of_mem _ ((h2 _).mpr (Or.inl rfl)))
          simp only [propEval, Bool.not_eq_true'] at hnf
          rcases hv2 ρ (fun χ hχ => by
            rcases List.mem_cons.mp hχ with rfl | hm; exact hs _ List.mem_cons_self
            exact hs χ (List.mem_cons_of_mem _ ((h2 χ).mpr (Or.inr hm)))) with ⟨ψ, hψ, hp⟩
          rcases List.mem_cons.mp hψ with heq | hm
          · rw [heq, hnf] at hp; cases hp
          · exact ⟨ψ, hm, hp⟩
        · rcases hpol pol v hv with ⟨a, b⟩
          refine ⟨s1_sameG h1 a, signed_or_lift_side2
            (fun χ hχ hc => Or.inl (signed_mem_of_mem ((h2 χ).mpr (Or.inr hχ)) hc))
            (fun χ hχ hc => by
              rcases List.mem_cons.mp hχ with heq | hm
              · rw [heq] at hc
                exact Or.inl (signed_mem_of_mem ((h2 _).mpr (Or.inl rfl))
                  (by simpa [PropFormula.signedVocab] using hc))
              · exact Or.inr (signed_mem_of_mem hm hc)) b⟩
      · have ⟨hv1, hv2, hpol⟩ := ih rest (true :: tΔ) (len_drop_split hL) (by simp [hR])
        simp only [filterBySide, beq_iff_eq, Bool.true_eq_false, ↓reduceIte] at hv1 hv2 hpol
        have h1 : ∀ χ, χ ∈ filterBySide true (Γ₁ ++ .neg φ :: Γ₂) tΓ ↔
            χ = .neg φ ∨ χ ∈ filterBySide true (Γ₁ ++ Γ₂) rest :=
          fun _ => mem_filterBySide_same hL hb
        have h2 : ∀ χ, χ ∈ filterBySide false (Γ₁ ++ .neg φ :: Γ₂) tΓ ↔
            χ ∈ filterBySide false (Γ₁ ++ Γ₂) rest :=
          fun _ => mem_filterBySide_diff hL (by rw [hb]; decide)
        refine ⟨fun ρ hs => ?_, propValid_consL h2 hv2, fun pol v hv => ?_⟩
        · have hnf := hs (.neg φ) ((h1 _).mpr (Or.inl rfl))
          simp only [propEval, Bool.not_eq_true'] at hnf
          rcases hv1 ρ (fun χ hχ => hs χ ((h1 χ).mpr (Or.inr hχ))) with ⟨ψ, hψ, hp⟩
          rcases List.mem_cons.mp hψ with rfl | hm1; exact ⟨_, List.mem_cons_self, hp⟩
          rcases List.mem_cons.mp hm1 with heq | hm2
          · rw [heq, hnf] at hp; cases hp
          · exact ⟨ψ, List.mem_cons_of_mem _ hm2, hp⟩
        · rcases hpol pol v hv with ⟨a, b⟩
          refine ⟨signed_or_lift
            (fun χ hχ hc => Or.inl (signed_mem_of_mem ((h1 χ).mpr (Or.inr hχ)) hc))
            (fun χ hχ hc => by
              rcases List.mem_cons.mp hχ with heq | hm
              · rw [heq] at hc
                exact Or.inl (signed_mem_of_mem ((h1 _).mpr (Or.inl rfl))
                  (by simpa [PropFormula.signedVocab] using hc))
              · exact Or.inr (signed_mem_of_mem hm hc)) a, s2_sameG h2 b⟩
  | @negR Γ Δ₁ Δ₂ φ _ ih =>
      let rest := tΔ.take Δ₁.length ++ tΔ.drop (Δ₁.length + 1)
      dsimp only [propMaeharaInterp]
      cases hb : tΔ.getD Δ₁.length false
      · have ⟨hv1, hv2, hpol⟩ := ih (false :: tΓ) rest (by simp [hL]) (len_drop_split hR)
        simp only [filterBySide, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at hv1 hv2 hpol
        have h1 : ∀ χ, χ ∈ filterBySide true (Δ₁ ++ .neg φ :: Δ₂) tΔ ↔
            χ ∈ filterBySide true (Δ₁ ++ Δ₂) rest :=
          fun _ => mem_filterBySide_diff hR (by rw [hb]; decide)
        have h2 : ∀ χ, χ ∈ filterBySide false (Δ₁ ++ .neg φ :: Δ₂) tΔ ↔
            χ = .neg φ ∨ χ ∈ filterBySide false (Δ₁ ++ Δ₂) rest :=
          fun _ => mem_filterBySide_same hR hb
        refine ⟨propValid_consR h1 hv1, fun ρ hs => ?_, fun pol v hv => ?_⟩
        · by_cases hφ : propEval ρ φ = true
          · rcases hv2 ρ (fun χ hχ => by
              rcases List.mem_cons.mp hχ with rfl | hm1; exact hs _ List.mem_cons_self
              rcases List.mem_cons.mp hm1 with heq | hm2
              · rw [heq]; exact hφ
              · exact hs χ (List.mem_cons_of_mem _ hm2)) with ⟨ψ, hψ, hp⟩
            exact ⟨ψ, (h2 ψ).mpr (Or.inr hψ), hp⟩
          · exact ⟨.neg φ, (h2 _).mpr (Or.inl rfl),
              by simp [propEval, Bool.eq_false_iff.mpr hφ]⟩
        · rcases hpol pol v hv with ⟨a, b⟩
          refine ⟨s1_sameD h1 a, signed_or_lift_side2
            (fun χ hχ hc => by
              rcases List.mem_cons.mp hχ with heq | hm
              · rw [heq] at hc
                exact Or.inr (signed_mem_of_mem ((h2 _).mpr (Or.inl rfl))
                  (by simpa [PropFormula.signedVocab] using hc))
              · exact Or.inl (signed_mem_of_mem hm hc))
            (fun χ hχ hc => Or.inr (signed_mem_of_mem ((h2 χ).mpr (Or.inr hχ)) hc)) b⟩
      · have ⟨hv1, hv2, hpol⟩ := ih (true :: tΓ) rest (by simp [hL]) (len_drop_split hR)
        simp only [filterBySide, beq_iff_eq, Bool.true_eq_false, ↓reduceIte] at hv1 hv2 hpol
        have h1 : ∀ χ, χ ∈ filterBySide true (Δ₁ ++ .neg φ :: Δ₂) tΔ ↔
            χ = .neg φ ∨ χ ∈ filterBySide true (Δ₁ ++ Δ₂) rest :=
          fun _ => mem_filterBySide_same hR hb
        have h2 : ∀ χ, χ ∈ filterBySide false (Δ₁ ++ .neg φ :: Δ₂) tΔ ↔
            χ ∈ filterBySide false (Δ₁ ++ Δ₂) rest :=
          fun _ => mem_filterBySide_diff hR (by rw [hb]; decide)
        refine ⟨fun ρ hs => ?_, propValid_ext (fun _ => Iff.rfl) (fun χ => (h2 χ).symm) hv2,
          fun pol v hv => ?_⟩
        · by_cases hφ : propEval ρ φ = true
          · rcases hv1 ρ (fun χ hχ => by
              rcases List.mem_cons.mp hχ with heq | hm
              · rw [heq]; exact hφ
              · exact hs χ hm) with ⟨ψ, hψ, hp⟩
            rcases List.mem_cons.mp hψ with rfl | hm; exact ⟨_, List.mem_cons_self, hp⟩
            exact ⟨ψ, List.mem_cons_of_mem _ ((h1 ψ).mpr (Or.inr hm)), hp⟩
          · exact ⟨.neg φ, List.mem_cons_of_mem _ ((h1 _).mpr (Or.inl rfl)),
              by simp [propEval, Bool.eq_false_iff.mpr hφ]⟩
        · rcases hpol pol v hv with ⟨a, b⟩
          refine ⟨signed_or_lift
            (fun χ hχ hc => by
              rcases List.mem_cons.mp hχ with heq | hm
              · rw [heq] at hc
                exact Or.inr (signed_mem_of_mem ((h1 _).mpr (Or.inl rfl))
                  (by simpa [PropFormula.signedVocab] using hc))
              · exact Or.inl (signed_mem_of_mem hm hc))
            (fun χ hχ hc => Or.inr (signed_mem_of_mem ((h1 χ).mpr (Or.inr hχ)) hc)) a, s2_sameD h2 b⟩
  | @andL Γ₁ Γ₂ Δ φ ψ _ ih =>
      let rest := tΓ.take Γ₁.length ++ tΓ.drop (Γ₁.length + 1)
      dsimp only [propMaeharaInterp]
      cases hb : tΓ.getD Γ₁.length false
      · have ⟨hv1, hv2, hpol⟩ :=
          ih (false :: false :: rest) tΔ (by simp [rest, len_drop_split hL]) hR
        simp only [filterBySide, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at hv1 hv2 hpol
        have h1 : ∀ χ, χ ∈ filterBySide true (Γ₁ ++ .and φ ψ :: Γ₂) tΓ ↔
            χ ∈ filterBySide true (Γ₁ ++ Γ₂) rest :=
          fun _ => mem_filterBySide_diff hL (by rw [hb]; decide)
        have h2 : ∀ χ, χ ∈ filterBySide false (Γ₁ ++ .and φ ψ :: Γ₂) tΓ ↔
            χ = .and φ ψ ∨ χ ∈ filterBySide false (Γ₁ ++ Γ₂) rest :=
          fun _ => mem_filterBySide_same hL hb
        refine ⟨propValid_ext (fun χ => (h1 χ).symm) (fun _ => Iff.rfl) hv1,
          fun ρ hs => ?_, fun pol v hv => ?_⟩
        · have hand := hs (.and φ ψ) (List.mem_cons_of_mem _ ((h2 _).mpr (Or.inl rfl)))
          simp only [propEval, Bool.and_eq_true] at hand
          exact hv2 ρ (fun χ hχ => by
            rcases List.mem_cons.mp hχ with rfl | hm1; exact hs _ List.mem_cons_self
            rcases List.mem_cons.mp hm1 with heq1 | hm2; rw [heq1]; exact hand.1
            rcases List.mem_cons.mp hm2 with heq2 | hm3; rw [heq2]; exact hand.2
            exact hs χ (List.mem_cons_of_mem _ ((h2 χ).mpr (Or.inr hm3))))
        · rcases hpol pol v hv with ⟨a, b⟩
          refine ⟨s1_sameG h1 a, signed_or_lift_side2 (fun χ hχ hc => by
            rcases List.mem_cons.mp hχ with heq1 | hm1
            · rw [heq1] at hc
              exact Or.inl (signed_mem_of_mem ((h2 _).mpr (Or.inl rfl))
                (by simp [PropFormula.signedVocab, hc]))
            · rcases List.mem_cons.mp hm1 with heq2 | hm2
              · rw [heq2] at hc
                exact Or.inl (signed_mem_of_mem ((h2 _).mpr (Or.inl rfl))
                  (by simp [PropFormula.signedVocab, hc]))
              · exact Or.inl (signed_mem_of_mem ((h2 χ).mpr (Or.inr hm2)) hc))
            (fun χ hχ hc => Or.inr (signed_mem_of_mem hχ hc)) b⟩
      · have ⟨hv1, hv2, hpol⟩ :=
          ih (true :: true :: rest) tΔ (by simp [rest, len_drop_split hL]) hR
        simp only [filterBySide, beq_iff_eq, Bool.true_eq_false, ↓reduceIte] at hv1 hv2 hpol
        have h1 : ∀ χ, χ ∈ filterBySide true (Γ₁ ++ .and φ ψ :: Γ₂) tΓ ↔
            χ = .and φ ψ ∨ χ ∈ filterBySide true (Γ₁ ++ Γ₂) rest :=
          fun _ => mem_filterBySide_same hL hb
        have h2 : ∀ χ, χ ∈ filterBySide false (Γ₁ ++ .and φ ψ :: Γ₂) tΓ ↔
            χ ∈ filterBySide false (Γ₁ ++ Γ₂) rest :=
          fun _ => mem_filterBySide_diff hL (by rw [hb]; decide)
        refine ⟨fun ρ hs => ?_, propValid_consL h2 hv2, fun pol v hv => ?_⟩
        · have hand := hs (.and φ ψ) ((h1 _).mpr (Or.inl rfl))
          simp only [propEval, Bool.and_eq_true] at hand
          exact hv1 ρ (fun χ hχ => by
            rcases List.mem_cons.mp hχ with heq1 | hm1; rw [heq1]; exact hand.1
            rcases List.mem_cons.mp hm1 with heq2 | hm2; rw [heq2]; exact hand.2
            exact hs χ ((h1 χ).mpr (Or.inr hm2)))
        · rcases hpol pol v hv with ⟨a, b⟩
          refine ⟨signed_or_lift (fun χ hχ hc => by
            rcases List.mem_cons.mp hχ with heq1 | hm1
            · rw [heq1] at hc
              exact Or.inl (signed_mem_of_mem ((h1 _).mpr (Or.inl rfl))
                (by simp [PropFormula.signedVocab, hc]))
            · rcases List.mem_cons.mp hm1 with heq2 | hm2
              · rw [heq2] at hc
                exact Or.inl (signed_mem_of_mem ((h1 _).mpr (Or.inl rfl))
                  (by simp [PropFormula.signedVocab, hc]))
              · exact Or.inl (signed_mem_of_mem ((h1 χ).mpr (Or.inr hm2)) hc))
            (fun χ hχ hc => Or.inr (signed_mem_of_mem hχ hc)) a, s2_sameG h2 b⟩
  | @andR Γ Δ₁ Δ₂ φ ψ _ _ ih1 ih2 =>
      let rest := tΔ.take Δ₁.length ++ tΔ.drop (Δ₁.length + 1)
      dsimp only [propMaeharaInterp]
      cases hb : tΔ.getD Δ₁.length false
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hv1a, hv2a, hpol1⟩ := ih1 tΓ (false :: rest) hL (by simp [rest, len_drop_split hR])
        have ⟨hv1b, hv2b, hpol2⟩ := ih2 tΓ (false :: rest) hL (by simp [rest, len_drop_split hR])
        simp only [filterBySide, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at hv1a hv2a hpol1 hv1b hv2b hpol2
        have h1 : ∀ χ, χ ∈ filterBySide true (Δ₁ ++ .and φ ψ :: Δ₂) tΔ ↔
            χ ∈ filterBySide true (Δ₁ ++ Δ₂) rest :=
          fun _ => mem_filterBySide_diff hR (by rw [hb]; decide)
        have h2 : ∀ χ, χ ∈ filterBySide false (Δ₁ ++ .and φ ψ :: Δ₂) tΔ ↔
            χ = .and φ ψ ∨ χ ∈ filterBySide false (Δ₁ ++ Δ₂) rest :=
          fun _ => mem_filterBySide_same hR hb
        refine ⟨propValid_andR_side1 (propValid_consR h1 hv1a) (propValid_consR h1 hv1b),
          fun ρ hs => ?_, fun pol v hv => ?_⟩
        · have hand := hs _ List.mem_cons_self; simp only [propEval, Bool.and_eq_true] at hand
          rcases hv2a ρ (fun χ hχ => by
            rcases List.mem_cons.mp hχ with heq | hm
            · rw [heq]; exact hand.1
            · exact hs χ (List.mem_cons_of_mem _ hm)) with ⟨θ₁, hθ₁, hs1⟩
          rcases List.mem_cons.mp hθ₁ with heq1 | hm1
          · rw [heq1] at hs1
            rcases hv2b ρ (fun χ hχ => by
              rcases List.mem_cons.mp hχ with heq | hm
              · rw [heq]; exact hand.2
              · exact hs χ (List.mem_cons_of_mem _ hm)) with ⟨θ₂, hθ₂, hs2⟩
            rcases List.mem_cons.mp hθ₂ with heq2 | hm2
            · rw [heq2] at hs2
              exact ⟨.and φ ψ, (h2 _).mpr (Or.inl rfl), by simp [propEval, hs1, hs2]⟩
            · exact ⟨θ₂, (h2 θ₂).mpr (Or.inr hm2), hs2⟩
          · exact ⟨θ₁, (h2 θ₁).mpr (Or.inr hm1), hs1⟩
        · rcases List.mem_append.mp hv with hv1 | hv2
          · rcases hpol1 pol v hv1 with ⟨a, b⟩
            refine ⟨s1_sameD h1 a, signed_or_lift_side2
              (fun χ hχ hc => Or.inl (signed_mem_of_mem hχ hc)) (fun χ hχ hc => by
                rcases List.mem_cons.mp hχ with heq | hm
                · rw [heq] at hc
                  exact Or.inr (signed_mem_of_mem ((h2 _).mpr (Or.inl rfl))
                    (by simp [PropFormula.signedVocab, hc]))
                · exact Or.inr (signed_mem_of_mem ((h2 χ).mpr (Or.inr hm)) hc)) b⟩
          · rcases hpol2 pol v hv2 with ⟨a, b⟩
            refine ⟨s1_sameD h1 a, signed_or_lift_side2
              (fun χ hχ hc => Or.inl (signed_mem_of_mem hχ hc)) (fun χ hχ hc => by
                rcases List.mem_cons.mp hχ with heq | hm
                · rw [heq] at hc
                  exact Or.inr (signed_mem_of_mem ((h2 _).mpr (Or.inl rfl))
                    (by simp [PropFormula.signedVocab, hc]))
                · exact Or.inr (signed_mem_of_mem ((h2 χ).mpr (Or.inr hm)) hc)) b⟩
      · simp only [↓reduceIte]
        have ⟨hv1a, hv2a, hpol1⟩ := ih1 tΓ (true :: rest) hL (by simp [rest, len_drop_split hR])
        have ⟨hv1b, hv2b, hpol2⟩ := ih2 tΓ (true :: rest) hL (by simp [rest, len_drop_split hR])
        simp only [filterBySide, beq_iff_eq, Bool.true_eq_false, ↓reduceIte] at hv1a hv2a hpol1 hv1b hv2b hpol2
        have h1 : ∀ χ, χ ∈ filterBySide true (Δ₁ ++ .and φ ψ :: Δ₂) tΔ ↔
            χ = .and φ ψ ∨ χ ∈ filterBySide true (Δ₁ ++ Δ₂) rest :=
          fun _ => mem_filterBySide_same hR hb
        have h2 : ∀ χ, χ ∈ filterBySide false (Δ₁ ++ .and φ ψ :: Δ₂) tΔ ↔
            χ ∈ filterBySide false (Δ₁ ++ Δ₂) rest :=
          fun _ => mem_filterBySide_diff hR (by rw [hb]; decide)
        refine ⟨fun ρ hs => ?_,
          propValid_orL_side2 (propValid_ext (fun _ => Iff.rfl) (fun χ => (h2 χ).symm) hv2a)
            (propValid_ext (fun _ => Iff.rfl) (fun χ => (h2 χ).symm) hv2b), fun pol v hv => ?_⟩
        · rcases hv1a ρ hs with ⟨θ₁, hθ₁, hs1⟩
          rcases List.mem_cons.mp hθ₁ with heq1 | hm1
          · rw [heq1] at hs1; exact ⟨_, List.mem_cons_self, by simp [propEval, rest, hs1]⟩
          · rcases List.mem_cons.mp hm1 with heqφ | hm1'
            · rw [heqφ] at hs1
              rcases hv1b ρ hs with ⟨θ₂, hθ₂, hs2⟩
              rcases List.mem_cons.mp hθ₂ with heq2 | hm2
              · rw [heq2] at hs2; exact ⟨_, List.mem_cons_self, by simp [propEval, rest, hs2]⟩
              · rcases List.mem_cons.mp hm2 with heqψ | hm2'
                · rw [heqψ] at hs2
                  exact ⟨.and φ ψ, List.mem_cons_of_mem _ ((h1 _).mpr (Or.inl rfl)),
                    by simp [propEval, hs1, hs2]⟩
                · exact ⟨θ₂, List.mem_cons_of_mem _ ((h1 θ₂).mpr (Or.inr hm2')), hs2⟩
            · exact ⟨θ₁, List.mem_cons_of_mem _ ((h1 θ₁).mpr (Or.inr hm1')), hs1⟩
        · rcases List.mem_append.mp hv with hv1 | hv2
          · rcases hpol1 pol v hv1 with ⟨a, b⟩
            refine ⟨signed_or_lift (fun χ hχ hc => Or.inl (signed_mem_of_mem hχ hc))
              (fun χ hχ hc => by
                rcases List.mem_cons.mp hχ with heq | hm
                · rw [heq] at hc
                  exact Or.inr (signed_mem_of_mem ((h1 _).mpr (Or.inl rfl))
                    (by simp [PropFormula.signedVocab, hc]))
                · exact Or.inr (signed_mem_of_mem ((h1 χ).mpr (Or.inr hm)) hc)) a, s2_sameD h2 b⟩
          · rcases hpol2 pol v hv2 with ⟨a, b⟩
            refine ⟨signed_or_lift (fun χ hχ hc => Or.inl (signed_mem_of_mem hχ hc))
              (fun χ hχ hc => by
                rcases List.mem_cons.mp hχ with heq | hm
                · rw [heq] at hc
                  exact Or.inr (signed_mem_of_mem ((h1 _).mpr (Or.inl rfl))
                    (by simp [PropFormula.signedVocab, hc]))
                · exact Or.inr (signed_mem_of_mem ((h1 χ).mpr (Or.inr hm)) hc)) a, s2_sameD h2 b⟩
  | @orL Γ₁ Γ₂ Δ φ ψ _ _ ih1 ih2 =>
      let rest := tΓ.take Γ₁.length ++ tΓ.drop (Γ₁.length + 1)
      dsimp only [propMaeharaInterp]
      cases hb : tΓ.getD Γ₁.length false
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hv1a, hv2a, hpol1⟩ := ih1 (false :: rest) tΔ (by simp [rest, len_drop_split hL]) hR
        have ⟨hv1b, hv2b, hpol2⟩ := ih2 (false :: rest) tΔ (by simp [rest, len_drop_split hL]) hR
        simp only [filterBySide, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at hv1a hv2a hpol1 hv1b hv2b hpol2
        have h1 : ∀ χ, χ ∈ filterBySide true (Γ₁ ++ .or φ ψ :: Γ₂) tΓ ↔
            χ ∈ filterBySide true (Γ₁ ++ Γ₂) rest :=
          fun _ => mem_filterBySide_diff hL (by rw [hb]; decide)
        have h2 : ∀ χ, χ ∈ filterBySide false (Γ₁ ++ .or φ ψ :: Γ₂) tΓ ↔
            χ = .or φ ψ ∨ χ ∈ filterBySide false (Γ₁ ++ Γ₂) rest :=
          fun _ => mem_filterBySide_same hL hb
        refine ⟨propValid_andR_side1 (propValid_ext (fun χ => (h1 χ).symm) (fun _ => Iff.rfl) hv1a)
            (propValid_ext (fun χ => (h1 χ).symm) (fun _ => Iff.rfl) hv1b),
          fun ρ hs => ?_, fun pol v hv => ?_⟩
        · have hand := hs _ List.mem_cons_self; simp only [propEval, Bool.and_eq_true] at hand
          have hor := hs (.or φ ψ) (List.mem_cons_of_mem _ ((h2 _).mpr (Or.inl rfl)))
          simp only [propEval, Bool.or_eq_true] at hor
          rcases hor with s1 | s2
          · exact hv2a ρ (fun χ hχ => by
              rcases List.mem_cons.mp hχ with heq1 | hm1; rw [heq1]; exact hand.1
              rcases List.mem_cons.mp hm1 with heq2 | hm2; rw [heq2]; exact s1
              exact hs χ (List.mem_cons_of_mem _ ((h2 χ).mpr (Or.inr hm2))))
          · exact hv2b ρ (fun χ hχ => by
              rcases List.mem_cons.mp hχ with heq1 | hm1; rw [heq1]; exact hand.2
              rcases List.mem_cons.mp hm1 with heq2 | hm2; rw [heq2]; exact s2
              exact hs χ (List.mem_cons_of_mem _ ((h2 χ).mpr (Or.inr hm2))))
        · rcases List.mem_append.mp hv with hv1 | hv2
          · rcases hpol1 pol v hv1 with ⟨a, b⟩
            refine ⟨s1_sameG h1 a, signed_or_lift_side2 (fun χ hχ hc => by
              rcases List.mem_cons.mp hχ with heq | hm
              · rw [heq] at hc
                exact Or.inl (signed_mem_of_mem ((h2 _).mpr (Or.inl rfl))
                  (by simp [PropFormula.signedVocab, hc]))
              · exact Or.inl (signed_mem_of_mem ((h2 χ).mpr (Or.inr hm)) hc))
              (fun χ hχ hc => Or.inr (signed_mem_of_mem hχ hc)) b⟩
          · rcases hpol2 pol v hv2 with ⟨a, b⟩
            refine ⟨s1_sameG h1 a, signed_or_lift_side2 (fun χ hχ hc => by
              rcases List.mem_cons.mp hχ with heq | hm
              · rw [heq] at hc
                exact Or.inl (signed_mem_of_mem ((h2 _).mpr (Or.inl rfl))
                  (by simp [PropFormula.signedVocab, hc]))
              · exact Or.inl (signed_mem_of_mem ((h2 χ).mpr (Or.inr hm)) hc))
              (fun χ hχ hc => Or.inr (signed_mem_of_mem hχ hc)) b⟩
      · simp only [↓reduceIte]
        have ⟨hv1a, hv2a, hpol1⟩ := ih1 (true :: rest) tΔ (by simp [rest, len_drop_split hL]) hR
        have ⟨hv1b, hv2b, hpol2⟩ := ih2 (true :: rest) tΔ (by simp [rest, len_drop_split hL]) hR
        simp only [filterBySide, beq_iff_eq, Bool.true_eq_false, ↓reduceIte] at hv1a hv2a hpol1 hv1b hv2b hpol2
        have h1 : ∀ χ, χ ∈ filterBySide true (Γ₁ ++ .or φ ψ :: Γ₂) tΓ ↔
            χ = .or φ ψ ∨ χ ∈ filterBySide true (Γ₁ ++ Γ₂) rest :=
          fun _ => mem_filterBySide_same hL hb
        have h2 : ∀ χ, χ ∈ filterBySide false (Γ₁ ++ .or φ ψ :: Γ₂) tΓ ↔
            χ ∈ filterBySide false (Γ₁ ++ Γ₂) rest :=
          fun _ => mem_filterBySide_diff hL (by rw [hb]; decide)
        refine ⟨fun ρ hs => ?_,
          propValid_orL_side2 (propValid_consL h2 hv2a) (propValid_consL h2 hv2b),
          fun pol v hv => ?_⟩
        · have hor := hs (.or φ ψ) ((h1 _).mpr (Or.inl rfl))
          simp only [propEval, Bool.or_eq_true] at hor
          rcases hor with s1 | s2
          · rcases hv1a ρ (fun χ hχ => by
              rcases List.mem_cons.mp hχ with heq | hm; rw [heq]; exact s1
              exact hs χ ((h1 χ).mpr (Or.inr hm))) with ⟨θ, hθ, ht⟩
            rcases List.mem_cons.mp hθ with heq | hm
            · rw [heq] at ht; exact ⟨_, List.mem_cons_self, by simp [propEval, rest, ht]⟩
            · exact ⟨θ, List.mem_cons_of_mem _ hm, ht⟩
          · rcases hv1b ρ (fun χ hχ => by
              rcases List.mem_cons.mp hχ with heq | hm; rw [heq]; exact s2
              exact hs χ ((h1 χ).mpr (Or.inr hm))) with ⟨θ, hθ, ht⟩
            rcases List.mem_cons.mp hθ with heq | hm
            · rw [heq] at ht; exact ⟨_, List.mem_cons_self, by simp [propEval, rest, ht]⟩
            · exact ⟨θ, List.mem_cons_of_mem _ hm, ht⟩
        · rcases List.mem_append.mp hv with hv1 | hv2
          · rcases hpol1 pol v hv1 with ⟨a, b⟩
            refine ⟨signed_or_lift (fun χ hχ hc => by
              rcases List.mem_cons.mp hχ with heq | hm
              · rw [heq] at hc
                exact Or.inl (signed_mem_of_mem ((h1 _).mpr (Or.inl rfl))
                  (by simp [PropFormula.signedVocab, hc]))
              · exact Or.inl (signed_mem_of_mem ((h1 χ).mpr (Or.inr hm)) hc))
              (fun χ hχ hc => Or.inr (signed_mem_of_mem hχ hc)) a, s2_sameG h2 b⟩
          · rcases hpol2 pol v hv2 with ⟨a, b⟩
            refine ⟨signed_or_lift (fun χ hχ hc => by
              rcases List.mem_cons.mp hχ with heq | hm
              · rw [heq] at hc
                exact Or.inl (signed_mem_of_mem ((h1 _).mpr (Or.inl rfl))
                  (by simp [PropFormula.signedVocab, hc]))
              · exact Or.inl (signed_mem_of_mem ((h1 χ).mpr (Or.inr hm)) hc))
              (fun χ hχ hc => Or.inr (signed_mem_of_mem hχ hc)) a, s2_sameG h2 b⟩
  | @orR Γ Δ₁ Δ₂ φ ψ _ ih =>
      let rest := tΔ.take Δ₁.length ++ tΔ.drop (Δ₁.length + 1)
      dsimp only [propMaeharaInterp]
      cases hb : tΔ.getD Δ₁.length false
      · have ⟨hv1, hv2, hpol⟩ :=
          ih tΓ (false :: false :: rest) hL (by simp [rest, len_drop_split hR])
        simp only [filterBySide, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at hv1 hv2 hpol
        have h1 : ∀ χ, χ ∈ filterBySide true (Δ₁ ++ .or φ ψ :: Δ₂) tΔ ↔
            χ ∈ filterBySide true (Δ₁ ++ Δ₂) rest :=
          fun _ => mem_filterBySide_diff hR (by rw [hb]; decide)
        have h2 : ∀ χ, χ ∈ filterBySide false (Δ₁ ++ .or φ ψ :: Δ₂) tΔ ↔
            χ = .or φ ψ ∨ χ ∈ filterBySide false (Δ₁ ++ Δ₂) rest :=
          fun _ => mem_filterBySide_same hR hb
        refine ⟨propValid_consR h1 hv1, fun ρ hs => ?_, fun pol v hv => ?_⟩
        · rcases hv2 ρ hs with ⟨θ, hθ, ht⟩
          rcases List.mem_cons.mp hθ with heq1 | hm1
          · rw [heq1] at ht; exact ⟨.or φ ψ, (h2 _).mpr (Or.inl rfl), by simp [propEval, ht]⟩
          · rcases List.mem_cons.mp hm1 with heq2 | hm2
            · rw [heq2] at ht; exact ⟨.or φ ψ, (h2 _).mpr (Or.inl rfl), by simp [propEval, ht]⟩
            · exact ⟨θ, (h2 θ).mpr (Or.inr hm2), ht⟩
        · rcases hpol pol v hv with ⟨a, b⟩
          refine ⟨s1_sameD h1 a, signed_or_lift_side2
            (fun χ hχ hc => Or.inl (signed_mem_of_mem hχ hc)) (fun χ hχ hc => by
              rcases List.mem_cons.mp hχ with heq1 | hm1
              · rw [heq1] at hc
                exact Or.inr (signed_mem_of_mem ((h2 _).mpr (Or.inl rfl))
                  (by simp [PropFormula.signedVocab, hc]))
              · rcases List.mem_cons.mp hm1 with heq2 | hm2
                · rw [heq2] at hc
                  exact Or.inr (signed_mem_of_mem ((h2 _).mpr (Or.inl rfl))
                    (by simp [PropFormula.signedVocab, hc]))
                · exact Or.inr (signed_mem_of_mem ((h2 χ).mpr (Or.inr hm2)) hc)) b⟩
      · have ⟨hv1, hv2, hpol⟩ :=
          ih tΓ (true :: true :: rest) hL (by simp [rest, len_drop_split hR])
        simp only [filterBySide, beq_iff_eq, Bool.true_eq_false, ↓reduceIte] at hv1 hv2 hpol
        have h1 : ∀ χ, χ ∈ filterBySide true (Δ₁ ++ .or φ ψ :: Δ₂) tΔ ↔
            χ = .or φ ψ ∨ χ ∈ filterBySide true (Δ₁ ++ Δ₂) rest :=
          fun _ => mem_filterBySide_same hR hb
        have h2 : ∀ χ, χ ∈ filterBySide false (Δ₁ ++ .or φ ψ :: Δ₂) tΔ ↔
            χ ∈ filterBySide false (Δ₁ ++ Δ₂) rest :=
          fun _ => mem_filterBySide_diff hR (by rw [hb]; decide)
        refine ⟨fun ρ hs => ?_, propValid_ext (fun _ => Iff.rfl) (fun χ => (h2 χ).symm) hv2,
          fun pol v hv => ?_⟩
        · rcases hv1 ρ hs with ⟨θ, hθ, ht⟩
          rcases List.mem_cons.mp hθ with rfl | hm1; exact ⟨_, List.mem_cons_self, ht⟩
          rcases List.mem_cons.mp hm1 with heq1 | hm2
          · rw [heq1] at ht
            exact ⟨.or φ ψ, List.mem_cons_of_mem _ ((h1 _).mpr (Or.inl rfl)),
              by simp [propEval, ht]⟩
          · rcases List.mem_cons.mp hm2 with heq2 | hm3
            · rw [heq2] at ht
              exact ⟨.or φ ψ, List.mem_cons_of_mem _ ((h1 _).mpr (Or.inl rfl)),
                by simp [propEval, ht]⟩
            · exact ⟨θ, List.mem_cons_of_mem _ ((h1 θ).mpr (Or.inr hm3)), ht⟩
        · rcases hpol pol v hv with ⟨a, b⟩
          refine ⟨signed_or_lift (fun χ hχ hc => Or.inl (signed_mem_of_mem hχ hc))
            (fun χ hχ hc => by
              rcases List.mem_cons.mp hχ with heq1 | hm1
              · rw [heq1] at hc
                exact Or.inr (signed_mem_of_mem ((h1 _).mpr (Or.inl rfl))
                  (by simp [PropFormula.signedVocab, hc]))
              · rcases List.mem_cons.mp hm1 with heq2 | hm2
                · rw [heq2] at hc
                  exact Or.inr (signed_mem_of_mem ((h1 _).mpr (Or.inl rfl))
                    (by simp [PropFormula.signedVocab, hc]))
                · exact Or.inr (signed_mem_of_mem ((h1 χ).mpr (Or.inr hm2)) hc)) a, s2_sameD h2 b⟩
  | @impL Γ₁ Γ₂ Δ φ ψ _ _ ih1 ih2 =>
      let rest := tΓ.take Γ₁.length ++ tΓ.drop (Γ₁.length + 1)
      dsimp only [propMaeharaInterp]
      cases hb : tΓ.getD Γ₁.length false
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hv1a, hv2a, hpol1⟩ := ih1 rest (false :: tΔ) (len_drop_split hL) (by simp [hR])
        have ⟨hv1b, hv2b, hpol2⟩ := ih2 (false :: rest) tΔ (by simp [rest, len_drop_split hL]) hR
        simp only [filterBySide, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at hv1a hv2a hpol1 hv1b hv2b hpol2
        have h1 : ∀ χ, χ ∈ filterBySide true (Γ₁ ++ .imp φ ψ :: Γ₂) tΓ ↔
            χ ∈ filterBySide true (Γ₁ ++ Γ₂) rest :=
          fun _ => mem_filterBySide_diff hL (by rw [hb]; decide)
        have h2 : ∀ χ, χ ∈ filterBySide false (Γ₁ ++ .imp φ ψ :: Γ₂) tΓ ↔
            χ = .imp φ ψ ∨ χ ∈ filterBySide false (Γ₁ ++ Γ₂) rest :=
          fun _ => mem_filterBySide_same hL hb
        refine ⟨propValid_andR_side1 (propValid_ext (fun χ => (h1 χ).symm) (fun _ => Iff.rfl) hv1a)
            (propValid_ext (fun χ => (h1 χ).symm) (fun _ => Iff.rfl) hv1b),
          fun ρ hs => ?_, fun pol v hv => ?_⟩
        · have hand := hs _ List.mem_cons_self; simp only [propEval, Bool.and_eq_true] at hand
          have himp := hs (.imp φ ψ) (List.mem_cons_of_mem _ ((h2 _).mpr (Or.inl rfl)))
          simp only [propEval, Bool.or_eq_true, Bool.not_eq_true'] at himp
          rcases hv2a ρ (fun χ hχ => by
            rcases List.mem_cons.mp hχ with heq | hm; rw [heq]; exact hand.1
            exact hs χ (List.mem_cons_of_mem _ ((h2 χ).mpr (Or.inr hm)))) with ⟨θ₁, hθ₁, hs1⟩
          rcases List.mem_cons.mp hθ₁ with heq1 | hm1
          · rw [heq1] at hs1
            have hψ : propEval ρ ψ = true := by
              rcases himp with hf | ht; rw [hf] at hs1; cases hs1; exact ht
            exact hv2b ρ (fun χ hχ => by
              rcases List.mem_cons.mp hχ with heq2 | hm1'; rw [heq2]; exact hand.2
              rcases List.mem_cons.mp hm1' with heq3 | hm2'; rw [heq3]; exact hψ
              exact hs χ (List.mem_cons_of_mem _ ((h2 χ).mpr (Or.inr hm2'))))
          · exact ⟨θ₁, hm1, hs1⟩
        · rcases List.mem_append.mp hv with hv1 | hv2
          · rcases hpol1 pol v hv1 with ⟨a, b⟩
            refine ⟨s1_sameG h1 a, signed_or_lift_side2
              (fun χ hχ hc => Or.inl (signed_mem_of_mem ((h2 χ).mpr (Or.inr hχ)) hc))
              (fun χ hχ hc => by
                rcases List.mem_cons.mp hχ with heq | hm
                · rw [heq] at hc
                  exact Or.inl (signed_mem_of_mem ((h2 _).mpr (Or.inl rfl))
                    (by simp [PropFormula.signedVocab, hc]))
                · exact Or.inr (signed_mem_of_mem hm hc)) b⟩
          · rcases hpol2 pol v hv2 with ⟨a, b⟩
            refine ⟨s1_sameG h1 a, signed_or_lift_side2 (fun χ hχ hc => by
              rcases List.mem_cons.mp hχ with heq | hm
              · rw [heq] at hc
                exact Or.inl (signed_mem_of_mem ((h2 _).mpr (Or.inl rfl))
                  (by simp [PropFormula.signedVocab, hc]))
              · exact Or.inl (signed_mem_of_mem ((h2 χ).mpr (Or.inr hm)) hc))
              (fun χ hχ hc => Or.inr (signed_mem_of_mem hχ hc)) b⟩
      · simp only [↓reduceIte]
        have ⟨hv1a, hv2a, hpol1⟩ := ih1 rest (true :: tΔ) (len_drop_split hL) (by simp [hR])
        have ⟨hv1b, hv2b, hpol2⟩ := ih2 (true :: rest) tΔ (by simp [rest, len_drop_split hL]) hR
        simp only [filterBySide, beq_iff_eq, Bool.true_eq_false, ↓reduceIte] at hv1a hv2a hpol1 hv1b hv2b hpol2
        have h1 : ∀ χ, χ ∈ filterBySide true (Γ₁ ++ .imp φ ψ :: Γ₂) tΓ ↔
            χ = .imp φ ψ ∨ χ ∈ filterBySide true (Γ₁ ++ Γ₂) rest :=
          fun _ => mem_filterBySide_same hL hb
        have h2 : ∀ χ, χ ∈ filterBySide false (Γ₁ ++ .imp φ ψ :: Γ₂) tΓ ↔
            χ ∈ filterBySide false (Γ₁ ++ Γ₂) rest :=
          fun _ => mem_filterBySide_diff hL (by rw [hb]; decide)
        refine ⟨fun ρ hs => ?_,
          propValid_orL_side2 (propValid_consL h2 hv2a) (propValid_consL h2 hv2b),
          fun pol v hv => ?_⟩
        · have himp := hs (.imp φ ψ) ((h1 _).mpr (Or.inl rfl))
          simp only [propEval, Bool.or_eq_true, Bool.not_eq_true'] at himp
          rcases hv1a ρ (fun χ hχ => hs χ ((h1 χ).mpr (Or.inr hχ))) with ⟨θ₁, hθ₁, hs1⟩
          rcases List.mem_cons.mp hθ₁ with heq1 | hm1
          · rw [heq1] at hs1; exact ⟨_, List.mem_cons_self, by simp [propEval, rest, hs1]⟩
          · rcases List.mem_cons.mp hm1 with heqφ | hm1'
            · rw [heqφ] at hs1
              have hψ : propEval ρ ψ = true := by
                rcases himp with hf | ht; rw [hf] at hs1; cases hs1; exact ht
              rcases hv1b ρ (fun χ hχ => by
                rcases List.mem_cons.mp hχ with heqψ | hm; rw [heqψ]; exact hψ
                exact hs χ ((h1 χ).mpr (Or.inr hm))) with ⟨θ₂, hθ₂, hs2⟩
              rcases List.mem_cons.mp hθ₂ with heq2 | hm2
              · rw [heq2] at hs2; exact ⟨_, List.mem_cons_self, by simp [propEval, rest, hs2]⟩
              · exact ⟨θ₂, List.mem_cons_of_mem _ hm2, hs2⟩
            · exact ⟨θ₁, List.mem_cons_of_mem _ hm1', hs1⟩
        · rcases List.mem_append.mp hv with hv1 | hv2
          · rcases hpol1 pol v hv1 with ⟨a, b⟩
            refine ⟨signed_or_lift
              (fun χ hχ hc => Or.inl (signed_mem_of_mem ((h1 χ).mpr (Or.inr hχ)) hc))
              (fun χ hχ hc => by
                rcases List.mem_cons.mp hχ with heq | hm
                · rw [heq] at hc
                  exact Or.inl (signed_mem_of_mem ((h1 _).mpr (Or.inl rfl))
                    (by simp [PropFormula.signedVocab, hc]))
                · exact Or.inr (signed_mem_of_mem hm hc)) a, s2_sameG h2 b⟩
          · rcases hpol2 pol v hv2 with ⟨a, b⟩
            refine ⟨signed_or_lift (fun χ hχ hc => by
              rcases List.mem_cons.mp hχ with heq | hm
              · rw [heq] at hc
                exact Or.inl (signed_mem_of_mem ((h1 _).mpr (Or.inl rfl))
                  (by simp [PropFormula.signedVocab, hc]))
              · exact Or.inl (signed_mem_of_mem ((h1 χ).mpr (Or.inr hm)) hc))
              (fun χ hχ hc => Or.inr (signed_mem_of_mem hχ hc)) a, s2_sameG h2 b⟩
  | @impR Γ Δ₁ Δ₂ φ ψ _ ih =>
      let rest := tΔ.take Δ₁.length ++ tΔ.drop (Δ₁.length + 1)
      dsimp only [propMaeharaInterp]
      cases hb : tΔ.getD Δ₁.length false
      · have ⟨hv1, hv2, hpol⟩ :=
          ih (false :: tΓ) (false :: rest) (by simp [hL]) (by simp [rest, len_drop_split hR])
        simp only [filterBySide, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at hv1 hv2 hpol
        have h1 : ∀ χ, χ ∈ filterBySide true (Δ₁ ++ .imp φ ψ :: Δ₂) tΔ ↔
            χ ∈ filterBySide true (Δ₁ ++ Δ₂) rest :=
          fun _ => mem_filterBySide_diff hR (by rw [hb]; decide)
        have h2 : ∀ χ, χ ∈ filterBySide false (Δ₁ ++ .imp φ ψ :: Δ₂) tΔ ↔
            χ = .imp φ ψ ∨ χ ∈ filterBySide false (Δ₁ ++ Δ₂) rest :=
          fun _ => mem_filterBySide_same hR hb
        refine ⟨propValid_consR h1 hv1, fun ρ hs => ?_, fun pol v hv => ?_⟩
        · by_cases hφ : propEval ρ φ = true
          · rcases hv2 ρ (fun χ hχ => by
              rcases List.mem_cons.mp hχ with rfl | hm1; exact hs _ List.mem_cons_self
              rcases List.mem_cons.mp hm1 with heq | hm2; rw [heq]; exact hφ
              exact hs χ (List.mem_cons_of_mem _ hm2)) with ⟨θ, hθ, ht⟩
            rcases List.mem_cons.mp hθ with heq | hm
            · rw [heq] at ht; exact ⟨.imp φ ψ, (h2 _).mpr (Or.inl rfl), by simp [propEval, ht]⟩
            · exact ⟨θ, (h2 θ).mpr (Or.inr hm), ht⟩
          · exact ⟨.imp φ ψ, (h2 _).mpr (Or.inl rfl),
              by simp [propEval, Bool.eq_false_iff.mpr hφ]⟩
        · rcases hpol pol v hv with ⟨a, b⟩
          refine ⟨s1_sameD h1 a, signed_or_lift_side2 (fun χ hχ hc => by
            rcases List.mem_cons.mp hχ with heq | hm
            · rw [heq] at hc
              exact Or.inr (signed_mem_of_mem ((h2 _).mpr (Or.inl rfl))
                (by simp [PropFormula.signedVocab, hc]))
            · exact Or.inl (signed_mem_of_mem hm hc)) (fun χ hχ hc => by
            rcases List.mem_cons.mp hχ with heq | hm
            · rw [heq] at hc
              exact Or.inr (signed_mem_of_mem ((h2 _).mpr (Or.inl rfl))
                (by simp [PropFormula.signedVocab, hc]))
            · exact Or.inr (signed_mem_of_mem ((h2 χ).mpr (Or.inr hm)) hc)) b⟩
      · have ⟨hv1, hv2, hpol⟩ :=
          ih (true :: tΓ) (true :: rest) (by simp [hL]) (by simp [rest, len_drop_split hR])
        simp only [filterBySide, beq_iff_eq, Bool.true_eq_false, ↓reduceIte] at hv1 hv2 hpol
        have h1 : ∀ χ, χ ∈ filterBySide true (Δ₁ ++ .imp φ ψ :: Δ₂) tΔ ↔
            χ = .imp φ ψ ∨ χ ∈ filterBySide true (Δ₁ ++ Δ₂) rest :=
          fun _ => mem_filterBySide_same hR hb
        have h2 : ∀ χ, χ ∈ filterBySide false (Δ₁ ++ .imp φ ψ :: Δ₂) tΔ ↔
            χ ∈ filterBySide false (Δ₁ ++ Δ₂) rest :=
          fun _ => mem_filterBySide_diff hR (by rw [hb]; decide)
        refine ⟨fun ρ hs => ?_, propValid_ext (fun _ => Iff.rfl) (fun χ => (h2 χ).symm) hv2,
          fun pol v hv => ?_⟩
        · by_cases hφ : propEval ρ φ = true
          · rcases hv1 ρ (fun χ hχ => by
              rcases List.mem_cons.mp hχ with heq | hm; rw [heq]; exact hφ; exact hs χ hm) with
              ⟨θ, hθ, ht⟩
            rcases List.mem_cons.mp hθ with rfl | hm1; exact ⟨_, List.mem_cons_self, ht⟩
            rcases List.mem_cons.mp hm1 with heq | hm2
            · rw [heq] at ht
              exact ⟨.imp φ ψ, List.mem_cons_of_mem _ ((h1 _).mpr (Or.inl rfl)),
                by simp [propEval, ht]⟩
            · exact ⟨θ, List.mem_cons_of_mem _ ((h1 θ).mpr (Or.inr hm2)), ht⟩
          · exact ⟨.imp φ ψ, List.mem_cons_of_mem _ ((h1 _).mpr (Or.inl rfl)),
              by simp [propEval, Bool.eq_false_iff.mpr hφ]⟩
        · rcases hpol pol v hv with ⟨a, b⟩
          refine ⟨signed_or_lift (fun χ hχ hc => by
            rcases List.mem_cons.mp hχ with heq | hm
            · rw [heq] at hc
              exact Or.inr (signed_mem_of_mem ((h1 _).mpr (Or.inl rfl))
                (by simp [PropFormula.signedVocab, hc]))
            · exact Or.inl (signed_mem_of_mem hm hc)) (fun χ hχ hc => by
            rcases List.mem_cons.mp hχ with heq | hm
            · rw [heq] at hc
              exact Or.inr (signed_mem_of_mem ((h1 _).mpr (Or.inl rfl))
                (by simp [PropFormula.signedVocab, hc]))
            · exact Or.inr (signed_mem_of_mem ((h1 χ).mpr (Or.inr hm)) hc)) a, s2_sameD h2 b⟩

/-- **Full Correctness & Lyndon Polarity Specification of `propMaeharaInterp`:**
For any cut-free propositional proof `π : PropLKCutFree Γ Δ` and matching tag lists `tΓ, tΔ`,
the extracted formula `I := propMaeharaInterp π tΓ tΔ` satisfies left validity `Γ₁ ⊨ Δ₁, I`,
right validity `I, Γ₂ ⊨ Δ₂`, and both positive and negative Lyndon polarity invariants. -/
theorem propMaeharaInterp_spec {Γ Δ : List PropFormula} (π : PropLKCutFree Γ Δ)
    (tΓ tΔ : List Bool) (hL : tΓ.length = Γ.length) (hR : tΔ.length = Δ.length) :
    let I := propMaeharaInterp π tΓ tΔ
    let Γ₁ := filterBySide true Γ tΓ
    let Γ₂ := filterBySide false Γ tΓ
    let Δ₁ := filterBySide true Δ tΔ
    let Δ₂ := filterBySide false Δ tΔ
    PropValidSeq Γ₁ (I :: Δ₁) ∧
    PropValidSeq (I :: Γ₂) Δ₂ ∧
    (∀ v ∈ I.posVocab,
      (v ∈ propListPosVocab Γ₁ ∨ v ∈ propListNegVocab Δ₁) ∧
      (v ∈ propListNegVocab Γ₂ ∨ v ∈ propListPosVocab Δ₂)) ∧
    (∀ v ∈ I.negVocab,
      (v ∈ propListNegVocab Γ₁ ∨ v ∈ propListPosVocab Δ₁) ∧
      (v ∈ propListPosVocab Γ₂ ∨ v ∈ propListNegVocab Δ₂)) := by
  rcases propMaeharaInterp_signed_spec π tΓ tΔ hL hR with ⟨h1, h2, hpol⟩
  exact ⟨h1, h2, fun v hv => hpol true v hv, fun v hv => hpol false v hv⟩

/-- Computable Craig–Lyndon propositional interpolant extraction for any implication `φ → ψ`,
combining `propSearch` with `propMaeharaInterp`. -/
def propCraigInterp (φ ψ : PropFormula) : Option PropFormula :=
  (propSearch [φ] [ψ]).map fun π => propMaeharaInterp π [true] [false]

/-- **Propositional Craig–Lyndon Interpolation Theorem (Constructive & Computable):**
Whenever `⊨ φ → ψ` propositionally, `propCraigInterp φ ψ` returns `some I` such that:
1. `⊨ φ → I` and `⊨ I → ψ`,
2. `I.posVocab ⊆ φ.posVocab ∩ ψ.posVocab` and `I.negVocab ⊆ φ.negVocab ∩ ψ.negVocab`,
3. `I.vocab ⊆ φ.vocab ∩ ψ.vocab`. -/
theorem propCraigInterp_spec {φ ψ : PropFormula}
    (himp : ∀ ρ : Nat → Bool, propEval ρ φ = true → propEval ρ ψ = true) :
    ∃ I : PropFormula,
      propCraigInterp φ ψ = some I ∧
      (∀ ρ, propEval ρ φ = true → propEval ρ I = true) ∧
      (∀ ρ, propEval ρ I = true → propEval ρ ψ = true) ∧
      (∀ v ∈ I.posVocab, v ∈ φ.posVocab ∧ v ∈ ψ.posVocab) ∧
      (∀ v ∈ I.negVocab, v ∈ φ.negVocab ∧ v ∈ ψ.negVocab) ∧
      (∀ v ∈ I.vocab, v ∈ φ.vocab ∧ v ∈ ψ.vocab) := by
  have hval : PropValidSeq [φ] [ψ] := fun ρ h =>
    ⟨ψ, List.mem_cons_self, himp ρ (h φ List.mem_cons_self)⟩
  rcases propSearch_complete hval with ⟨π, hπ⟩
  have hspec := propMaeharaInterp_spec π [true] [false] rfl rfl
  simp only [filterBySide, beq_iff_eq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at hspec
  rcases hspec with ⟨hv1, hv2, hpos, hneg⟩
  refine ⟨propMaeharaInterp π [true] [false], by simp [propCraigInterp, hπ], ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hφ
    rcases hv1 ρ (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | hm; exact hφ; cases hm) with
      ⟨θ, hθ, hs⟩
    rcases List.mem_cons.mp hθ with rfl | hm; exact hs; cases hm
  · intro ρ hI
    rcases hv2 ρ (fun χ hχ => by rcases List.mem_cons.mp hχ with rfl | hm; exact hI; cases hm) with
      ⟨θ, hθ, hs⟩
    rcases List.mem_cons.mp hθ with rfl | hm; exact hs; cases hm
  · intro v hv
    rcases hpos v hv with ⟨h1, h2⟩
    simp [propListPosVocab, propListNegVocab] at h1 h2
    exact ⟨h1, h2⟩
  · intro v hv
    rcases hneg v hv with ⟨h1, h2⟩
    simp [propListPosVocab, propListNegVocab] at h1 h2
    exact ⟨h1, h2⟩
  · intro v hv
    rcases (PropFormula.mem_vocab_iff _ v).mp hv with hp | hn
    · rcases hpos v hp with ⟨h1, h2⟩
      simp [propListPosVocab, propListNegVocab] at h1 h2
      exact ⟨(PropFormula.mem_vocab_iff φ v).mpr (Or.inl h1),
        (PropFormula.mem_vocab_iff ψ v).mpr (Or.inl h2)⟩
    · rcases hneg v hn with ⟨h1, h2⟩
      simp [propListPosVocab, propListNegVocab] at h1 h2
      exact ⟨(PropFormula.mem_vocab_iff φ v).mpr (Or.inr h1),
        (PropFormula.mem_vocab_iff ψ v).mpr (Or.inr h2)⟩


end PNP.Craig57PropSequentCore
