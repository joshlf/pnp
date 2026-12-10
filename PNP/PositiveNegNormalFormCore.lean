/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PositiveBranchingSequentCore

/-!
# Das–Delkos (2025) `§6.2`: Positive Normal Form (`eLNDT+_-`), `Theorem 6.3`, & `Corollary 6.5`

This module formalizes Section 6.2 of Anupam Das and Avgerinos Delkos,
*Proof complexity of positive branching programs*, *Logical Methods in Computer Science*
**21(1):23** (published `2025-03-11`, `https://doi.org/10.46298/lmcs-21(1:23)2025`):

1. **The `eLNDT+_-` Calculus & Buffers (`§6.2`):**
   - `PosNegENDTExtEnv`, `PosNegELNDTStep`, `PosNegELNDTProof`, `PosNegELNDTBuf`, unconditional
     soundness `posNegELNDT_sound`, and bottom-up identity prepass `posNegBuf_allExtId`.
2. **Positive Normal Form `·⁻`, `Theorem 6.3`, & `Corollary 6.5` (`§6.2`):**
   - `toPosNeg` (`Definition 6.2`), `posNegBuf_lemma64_1`–`posNegBuf_lemma64_4` (`Lemma 6.4`),
     `posNegELNDT_thm63` (`Theorem 6.3` from live `BDK20ExtendedBPCore.ELNDTProof`), and
     `posNegELNDT_cor65` (`Corollary 6.5` with explicit left-to-right `A ⊢ A⁻` and right-to-left
     `A⁻ ⊢ A` derivations, correcting the right-to-left heading and dropped `, p` in Eq. (6.9)).

## Literature Reference

- A. Das & A. Delkos, *Proof complexity of positive branching programs*, *Logical Methods in
  Computer Science* **21(1):23** (2025), `https://doi.org/10.46298/lmcs-21(1:23)2025`.
-/

set_option autoImplicit false

namespace PNP.PositiveNegNormalFormCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BDK20DecisionTreeSequentCore
open PNP.BDK20ExtendedBPCore
open PNP.PositiveBranchingSequentCore

/-! ## Section 1: The `eLNDT+_-` Calculus & Positive Normal Form (`§6.2`) -/

/-- Acyclic extension environment whose defining formulas all satisfy `isPosNegENDT`
(positive-shape decisions over positive or negative literals, `§6.2`). -/
structure PosNegENDTExtEnv (n : Nat) where
  env : ENDTExtEnv n
  posNeg : env.defs.all isPosNegENDT = true
  deriving DecidableEq, Repr

/-- Syntactic size of a `PosNegENDTExtEnv n`. -/
def PosNegENDTExtEnv.size {n : Nat} (env : PosNegENDTExtEnv n) : Nat :=
  env.env.size

/-- Every definition in a `PosNegENDTExtEnv` satisfies `isPosNegENDT`. -/
theorem PosNegENDTExtEnv.def_isPosNegENDT {n : Nat} (env : PosNegENDTExtEnv n) {i : Nat}
    {A : ENDTForm n} (hdef : env.env.defs[i]? = some A) : isPosNegENDT A = true :=
  (List.all_eq_true.mp env.posNeg) A (List.mem_of_getElem? hdef)

/-- Sequent well-formedness for `eLNDT+_-`: every formula satisfies `isPosNegENDT` and has all
extension variables bounded by `env.env.defs.length`. -/
def posNegSeqWF {n : Nat} (env : PosNegENDTExtEnv n) (S : BDKSeq (ENDTForm n)) : Bool :=
  S.allForm isPosNegENDT && S.allForm (ENDTForm.extVarsLt env.env.defs.length)

/-- Constructor lemma for `posNegSeqWF`. -/
theorem posNegSeqWF_mk {n : Nat} {env : PosNegENDTExtEnv n} {Γ Δ : List (ENDTForm n)}
    (hΓp : ∀ A ∈ Γ, isPosNegENDT A = true) (hΔp : ∀ B ∈ Δ, isPosNegENDT B = true)
    (hΓe : ∀ A ∈ Γ, A.extVarsLt env.env.defs.length = true)
    (hΔe : ∀ B ∈ Δ, B.extVarsLt env.env.defs.length = true) :
    posNegSeqWF env ⟨Γ, Δ⟩ = true := by
  simp only [posNegSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨hΓp, hΔp⟩, ⟨hΓe, hΔe⟩⟩

/-- Convenience constructor for `posNegSeqWF` on a singleton sequent `A ⊢ B`. -/
theorem posNegSeqWF_pair {n : Nat} {env : PosNegENDTExtEnv n} {A B : ENDTForm n}
    (hAp : isPosNegENDT A = true) (hBp : isPosNegENDT B = true)
    (hAe : A.extVarsLt env.env.defs.length = true)
    (hBe : B.extVarsLt env.env.defs.length = true) :
    posNegSeqWF env ⟨[A], [B]⟩ = true := by
  simp [posNegSeqWF, BDKSeq.allForm, hAp, hBp, hAe, hBe]

/-- Single inference step in DAG-like `eLNDT+_-` (Das–Delkos `§6.2`): `eLNDT+` extended with
negative literals in atoms and positive-shape decisions, plus initial sequents `¬-l` (`p, p̄ ⊢`)
and `¬-r` (`⊢ p, p̄`). -/
inductive PosNegELNDTStep (n : Nat) where
  | axId (l : Lit n) (S : BDKSeq (ENDTForm n))
  | axContra (v : Fin n) (S : BDKSeq (ENDTForm n))
  | axEM (v : Fin n) (S : BDKSeq (ENDTForm n))
  | axFalse (S : BDKSeq (ENDTForm n))
  | axTrue (S : BDKSeq (ENDTForm n))
  | struct (i : Nat) (S : BDKSeq (ENDTForm n))
  | cut (i₁ i₂ : Nat) (A : ENDTForm n) (S : BDKSeq (ENDTForm n))
  | pdecL (i₁ i₂ : Nat) (A B : ENDTForm n) (l : Lit n) (S : BDKSeq (ENDTForm n))
  | pdecR (i₁ i₂ : Nat) (A B : ENDTForm n) (l : Lit n) (S : BDKSeq (ENDTForm n))
  | orL (i₁ i₂ : Nat) (A B : ENDTForm n) (S : BDKSeq (ENDTForm n))
  | orR (i : Nat) (A B : ENDTForm n) (S : BDKSeq (ENDTForm n))
  | extL (k : Nat) (i : Nat) (S : BDKSeq (ENDTForm n))
  | extR (k : Nat) (i : Nat) (S : BDKSeq (ENDTForm n))
  deriving DecidableEq, Repr

/-- Conclusion sequent of a `PosNegELNDTStep`. -/
def PosNegELNDTStep.sequent {n : Nat} : PosNegELNDTStep n → BDKSeq (ENDTForm n)
  | .axId _ S | .axContra _ S | .axEM _ S | .axFalse S | .axTrue S
  | .struct _ S | .cut _ _ _ S | .pdecL _ _ _ _ _ S | .pdecR _ _ _ _ _ S
  | .orL _ _ _ _ S | .orR _ _ _ S | .extL _ _ S | .extR _ _ S => S

/-- Decidable local validity check for a `PosNegELNDTStep` relative to `env` and prior sequents
`prev`. -/
def PosNegELNDTStep.isValid {n : Nat} (env : PosNegENDTExtEnv n)
    (prev : List (BDKSeq (ENDTForm n))) (s : PosNegELNDTStep n) : Bool :=
  posNegSeqWF env s.sequent &&
  match s with
  | .axId l S => decide (.atom l ∈ S.ant) && decide (.atom l ∈ S.suc)
  | .axContra v S =>
      decide (.atom (posLit v) ∈ S.ant) && decide (.atom (negVarLit v) ∈ S.ant)
  | .axEM v S =>
      decide (.atom (posLit v) ∈ S.suc) && decide (.atom (negVarLit v) ∈ S.suc)
  | .axFalse S => decide (.const false ∈ S.ant)
  | .axTrue S => decide (.const true ∈ S.suc)
  | .struct i S =>
      match prev[i]? with
      | some S₁ => listSubBool S₁.ant S.ant && listSubBool S₁.suc S.suc
      | none => false
  | .cut i₁ i₂ A S =>
      isPosNegENDT A && A.extVarsLt env.env.defs.length &&
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: S.suc) &&
          listSubBool S₂.ant (A :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .pdecL i₁ i₂ A B l S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (pdecLitForm A l B ∈ S.ant) &&
          listSubBool S₁.ant (A :: S.ant) && listSubBool S₁.suc S.suc &&
          listSubBool S₂.ant (.atom l :: B :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .pdecR i₁ i₂ A B l S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (pdecLitForm A l B ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: .atom l :: S.suc) &&
          listSubBool S₂.ant S.ant && listSubBool S₂.suc (A :: B :: S.suc)
      | _, _ => false
  | .orL i₁ i₂ A B S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (.or A B ∈ S.ant) &&
          listSubBool S₁.ant (A :: S.ant) && listSubBool S₁.suc S.suc &&
          listSubBool S₂.ant (B :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .orR i A B S =>
      match prev[i]? with
      | some S₁ =>
          decide (.or A B ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: B :: S.suc)
      | none => false
  | .extL k i S =>
      match prev[k]?, env.env.defs[i]? with
      | some S₁, some A =>
          decide (.ext i ∈ S.ant) &&
          listSubBool S₁.ant (A :: S.ant) && listSubBool S₁.suc S.suc
      | _, _ => false
  | .extR k i S =>
      match prev[k]?, env.env.defs[i]? with
      | some S₁, some A =>
          decide (.ext i ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: S.suc)
      | _, _ => false

/-- Sequential validity checker for a list of `PosNegELNDTStep`s under `env`. -/
def posNegELNDTStepsValid {n : Nat} (env : PosNegENDTExtEnv n) :
    List (BDKSeq (ENDTForm n)) → List (PosNegELNDTStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid env prev && posNegELNDTStepsValid env (prev ++ [s.sequent]) ss

/-- Appending two step lists distributes `posNegELNDTStepsValid`. -/
theorem posNegELNDTStepsValid_append {n : Nat} (env : PosNegENDTExtEnv n)
    (prev : List (BDKSeq (ENDTForm n))) (s₁ s₂ : List (PosNegELNDTStep n)) :
    posNegELNDTStepsValid env prev (s₁ ++ s₂) =
      (posNegELNDTStepsValid env prev s₁ &&
        posNegELNDTStepsValid env (prev ++ s₁.map PosNegELNDTStep.sequent) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [posNegELNDTStepsValid]
  | cons hd tl ih =>
      simp only [List.cons_append, posNegELNDTStepsValid, List.map_cons, ih, Bool.and_assoc]
      rw [List.append_assoc, List.singleton_append]

/-- Valid DAG-like `eLNDT+_-` proof of a target sequent `goal`. -/
structure PosNegELNDTProof {n : Nat} (goal : BDKSeq (ENDTForm n)) where
  env : PosNegENDTExtEnv n
  steps : List (PosNegELNDTStep n)
  valid : posNegELNDTStepsValid env [] steps = true
  nonempty : steps ≠ []
  last_eq : (steps.getLast nonempty).sequent = goal

/-- Total symbol size of a `PosNegELNDTProof`. -/
def PosNegELNDTProof.size {n : Nat} {goal : BDKSeq (ENDTForm n)}
    (π : PosNegELNDTProof goal) : Nat :=
  π.env.size + (π.steps.map (fun s => s.sequent.size ENDTForm.size)).sum

/-- Evaluation semantics of `pdecLitForm A l B`: equivalent to `A ∨ (l ∧ B)`. -/
theorem evalWith_pdecLitForm {n : Nat} (α : Assignment n) (ρe : Nat → Bool)
    (A : ENDTForm n) (l : Lit n) (B : ENDTForm n) :
    (pdecLitForm A l B).evalWith α ρe = (A.evalWith α ρe || (l.eval α && B.evalWith α ρe)) := by
  dsimp only [pdecLitForm, ENDTForm.evalWith]
  cases l.eval α <;> simp

/-- `extVarsLt` characterization for `pdecLitForm`. -/
theorem extVarsLt_pdecLitForm {n : Nat} {bound : Nat} {A B : ENDTForm n} (l : Lit n)
    (hA : A.extVarsLt bound = true) (hB : B.extVarsLt bound = true) :
    (pdecLitForm A l B).extVarsLt bound = true := by
  simp [pdecLitForm, ENDTForm.extVarsLt, hA, hB]

/-- Soundness of a single `PosNegELNDTStep`. -/
theorem PosNegELNDTStep.sound {n : Nat} {env : PosNegENDTExtEnv n}
    {prev : List (BDKSeq (ENDTForm n))} {s : PosNegELNDTStep n}
    (hv : s.isValid env prev = true) (hprev : ∀ S ∈ prev, S.Valid (ENDTForm.eval env.env)) :
    s.sequent.Valid (ENDTForm.eval env.env) := by
  simp only [PosNegELNDTStep.isValid, Bool.and_eq_true] at hv
  have hv2 := hv.2
  intro α
  cases s with
  | axId l S =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv2
      simp only [PosNegELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
      cases hl : l.eval α
      · exact Or.inl ⟨.atom l, hv2.1, by simp [ENDTForm.eval, ENDTForm.evalWith, hl]⟩
      · exact Or.inr ⟨.atom l, hv2.2, by simp [ENDTForm.eval, ENDTForm.evalWith, hl]⟩
  | axContra v S =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv2
      simp only [PosNegELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
      cases hα : α v
      · exact Or.inl ⟨.atom (posLit v), hv2.1, by simp [ENDTForm.eval, ENDTForm.evalWith, hα]⟩
      · exact Or.inl ⟨.atom (negVarLit v), hv2.2, by simp [ENDTForm.eval, ENDTForm.evalWith, hα]⟩
  | axEM v S =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv2
      simp only [PosNegELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
      cases hα : α v
      · exact Or.inr ⟨.atom (negVarLit v), hv2.2, by simp [ENDTForm.eval, ENDTForm.evalWith, hα]⟩
      · exact Or.inr ⟨.atom (posLit v), hv2.1, by simp [ENDTForm.eval, ENDTForm.evalWith, hα]⟩
  | axFalse S =>
      simp only [decide_eq_true_eq] at hv2
      exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨.const false, hv2, rfl⟩))
  | axTrue S =>
      simp only [decide_eq_true_eq] at hv2
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨.const true, hv2, rfl⟩))
  | struct i S =>
      cases h1 : prev[i]? with | none => simp [h1] at hv2 | some S₁ =>
      simp only [h1, Bool.and_eq_true, listSubBool_eq_true_iff] at hv2
      exact BDKSeq.eval_mono hv2.1 hv2.2 (hprev S₁ (List.mem_of_getElem? h1) α)
  | cut i₁ i₂ A S =>
      simp only [Bool.and_eq_true] at hv2
      cases h1 : prev[i₁]? with | none => simp [h1] at hv2 | some S₁ =>
      cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv2 | some S₂ =>
      simp only [h1, h2, Bool.and_eq_true, listSubBool_eq_true_iff] at hv2
      exact BDKSeq.eval_cut hv2.2.1.1.1 (fun Y hY => List.mem_cons.mp (hv2.2.1.1.2 Y hY))
        (fun X hX => List.mem_cons.mp (hv2.2.1.2 X hX)) hv2.2.2
        (hprev S₁ (List.mem_of_getElem? h1) α) (hprev S₂ (List.mem_of_getElem? h2) α)
  | pdecL i₁ i₂ A B l S =>
      cases h1 : prev[i₁]? with | none => simp [h1] at hv2 | some S₁ =>
      cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv2 | some S₂ =>
      simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv2
      have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
      have hS2 := hprev S₂ (List.mem_of_getElem? h2) α
      simp only [PosNegELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
        at hS1 hS2 ⊢
      cases hA : A.eval env.env α
      · cases hl : l.eval α
        · exact Or.inl ⟨pdecLitForm A l B, hv2.1.1.1.1, by
            simp only [ENDTForm.eval] at hA ⊢; rw [evalWith_pdecLitForm]; simp [hA, hl]⟩
        · rcases hS2 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
          · rcases List.mem_cons.mp (hv2.1.2 X hX) with rfl | hX'
            · simp [ENDTForm.eval, ENDTForm.evalWith, hl] at hXf
            · rcases List.mem_cons.mp hX' with hEq | hXa
              · rw [hEq] at hXf
                exact Or.inl ⟨pdecLitForm A l B, hv2.1.1.1.1, by
                  simp only [ENDTForm.eval] at hA hXf ⊢
                  rw [evalWith_pdecLitForm]; simp [hA, hl, hXf]⟩
              · exact Or.inl ⟨X, hXa, hXf⟩
          · exact Or.inr ⟨Y, hv2.2 Y hY, hYt⟩
      · rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
        · rcases List.mem_cons.mp (hv2.1.1.1.2 X hX) with rfl | hXa
          · simp [hA] at hXf
          · exact Or.inl ⟨X, hXa, hXf⟩
        · exact Or.inr ⟨Y, hv2.1.1.2 Y hY, hYt⟩
  | pdecR i₁ i₂ A B l S =>
      cases h1 : prev[i₁]? with | none => simp [h1] at hv2 | some S₁ =>
      cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv2 | some S₂ =>
      simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv2
      have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
      have hS2 := hprev S₂ (List.mem_of_getElem? h2) α
      simp only [PosNegELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
        at hS1 hS2 ⊢
      cases hA : A.eval env.env α
      · rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
        · exact Or.inl ⟨X, hv2.1.1.1.2 X hX, hXf⟩
        · rcases List.mem_cons.mp (hv2.1.1.2 Y hY) with rfl | hY'
          · simp [hA] at hYt
          · rcases List.mem_cons.mp hY' with rfl | hYs
            · have hl : l.eval α = true := by simpa [ENDTForm.eval, ENDTForm.evalWith] using hYt
              rcases hS2 with ⟨X, hX, hXf⟩ | ⟨Z, hZ, hZt⟩
              · exact Or.inl ⟨X, hv2.1.2 X hX, hXf⟩
              · rcases List.mem_cons.mp (hv2.2 Z hZ) with rfl | hZ'
                · simp [hA] at hZt
                · rcases List.mem_cons.mp hZ' with hEq | hZs
                  · rw [hEq] at hZt
                    exact Or.inr ⟨pdecLitForm A l B, hv2.1.1.1.1, by
                      simp only [ENDTForm.eval] at hA hZt ⊢
                      rw [evalWith_pdecLitForm]; simp [hA, hl, hZt]⟩
                  · exact Or.inr ⟨Z, hZs, hZt⟩
            · exact Or.inr ⟨Y, hYs, hYt⟩
      · exact Or.inr ⟨pdecLitForm A l B, hv2.1.1.1.1, by
          simp only [ENDTForm.eval] at hA ⊢; rw [evalWith_pdecLitForm]; simp [hA]⟩
  | orL i₁ i₂ A B S =>
      cases h1 : prev[i₁]? with | none => simp [h1] at hv2 | some S₁ =>
      cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv2 | some S₂ =>
      simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv2
      have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
      have hS2 := hprev S₂ (List.mem_of_getElem? h2) α
      simp only [PosNegELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
        at hS1 hS2 ⊢
      cases hA : A.eval env.env α
      · cases hB : B.eval env.env α
        · exact Or.inl ⟨.or A B, hv2.1.1.1.1, by
            simp only [ENDTForm.eval, ENDTForm.evalWith] at hA hB ⊢; simp [hA, hB]⟩
        · rcases hS2 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
          · rcases List.mem_cons.mp (hv2.1.2 X hX) with rfl | hXa
            · simp [hB] at hXf
            · exact Or.inl ⟨X, hXa, hXf⟩
          · exact Or.inr ⟨Y, hv2.2 Y hY, hYt⟩
      · rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
        · rcases List.mem_cons.mp (hv2.1.1.1.2 X hX) with rfl | hXa
          · simp [hA] at hXf
          · exact Or.inl ⟨X, hXa, hXf⟩
        · exact Or.inr ⟨Y, hv2.1.1.2 Y hY, hYt⟩
  | orR i A B S =>
      cases h1 : prev[i]? with | none => simp [h1] at hv2 | some S₁ =>
      simp only [h1, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv2
      have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
      simp only [PosNegELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 ⊢
      rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
      · exact Or.inl ⟨X, hv2.1.2 X hX, hXf⟩
      · rcases List.mem_cons.mp (hv2.2 Y hY) with hEq | hY'
        · rw [hEq] at hYt
          exact Or.inr ⟨.or A B, hv2.1.1, by
            simp only [ENDTForm.eval, ENDTForm.evalWith] at hYt ⊢; simp [hYt]⟩
        · rcases List.mem_cons.mp hY' with hEq | hYs
          · rw [hEq] at hYt
            exact Or.inr ⟨.or A B, hv2.1.1, by
              simp only [ENDTForm.eval, ENDTForm.evalWith] at hYt ⊢; simp [hYt]⟩
          · exact Or.inr ⟨Y, hYs, hYt⟩
  | extL k i S =>
      cases h1 : prev[k]? with | none => simp [h1] at hv2 | some S₁ =>
      cases hd : env.env.defs[i]? with | none => simp [h1, hd] at hv2 | some A =>
      simp only [h1, hd, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv2
      have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
      simp only [PosNegELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 ⊢
      rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
      · rcases List.mem_cons.mp (hv2.1.2 X hX) with rfl | hXa
        · exact Or.inl ⟨.ext i, hv2.1.1, by rw [ENDTForm.eval_ext_eq env.env α hd]; exact hXf⟩
        · exact Or.inl ⟨X, hXa, hXf⟩
      · exact Or.inr ⟨Y, hv2.2 Y hY, hYt⟩
  | extR k i S =>
      cases h1 : prev[k]? with | none => simp [h1] at hv2 | some S₁ =>
      cases hd : env.env.defs[i]? with | none => simp [h1, hd] at hv2 | some A =>
      simp only [h1, hd, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv2
      have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
      simp only [PosNegELNDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 ⊢
      rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
      · exact Or.inl ⟨X, hv2.1.2 X hX, hXf⟩
      · rcases List.mem_cons.mp (hv2.2 Y hY) with rfl | hYs
        · exact Or.inr ⟨.ext i, hv2.1.1, by rw [ENDTForm.eval_ext_eq env.env α hd]; exact hYt⟩
        · exact Or.inr ⟨Y, hYs, hYt⟩

/-- Unconditional soundness of `PosNegELNDTProof`. -/
theorem posNegELNDT_sound {n : Nat} {goal : BDKSeq (ENDTForm n)}
    (π : PosNegELNDTProof goal) : goal.Valid (ENDTForm.eval π.env.env) := by
  have hwalk : ∀ (prev : List (BDKSeq (ENDTForm n))) (ss : List (PosNegELNDTStep n)),
      posNegELNDTStepsValid π.env prev ss = true →
      (∀ S ∈ prev, S.Valid (ENDTForm.eval π.env.env)) →
      ∀ s ∈ ss, s.sequent.Valid (ENDTForm.eval π.env.env) := by
    intro prev ss
    induction ss generalizing prev with
    | nil => intro _ _ _ h; cases h
    | cons hd tl ih =>
        intro hv hprev s hs
        simp only [posNegELNDTStepsValid, Bool.and_eq_true] at hv
        have hhd := PosNegELNDTStep.sound hv.1 hprev
        rcases List.mem_cons.mp hs with rfl | htl
        · exact hhd
        · refine ih (prev ++ [hd.sequent]) hv.2 ?_ s htl
          intro S hS
          rcases List.mem_append.mp hS with h1 | h2
          · exact hprev S h1
          · obtain rfl := List.mem_singleton.mp h2; exact hhd
  have hlast := hwalk [] π.steps π.valid (fun _ h => by cases h) _ (List.getLast_mem π.nonempty)
  rwa [π.last_eq] at hlast

/-! ### Append-Only `PosNegELNDTBuf` Builder API -/

/-- Append-only valid DAG `eLNDT+_-` proof buffer over a fixed `PosNegENDTExtEnv`. -/
structure PosNegELNDTBuf (n : Nat) (env : PosNegENDTExtEnv n) where
  steps : List (PosNegELNDTStep n)
  valid : posNegELNDTStepsValid env [] steps = true

/-- Empty `PosNegELNDTBuf`. -/
def PosNegELNDTBuf.empty {n : Nat} (env : PosNegENDTExtEnv n) : PosNegELNDTBuf n env :=
  ⟨[], rfl⟩

/-- Sequent at line `i` in a `PosNegELNDTBuf`. -/
def PosNegELNDTBuf.seqAt {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    (i : Nat) : Option (BDKSeq (ENDTForm n)) :=
  getElem? (b.steps.map PosNegELNDTStep.sequent) i

/-- Total symbol size of lines accumulated in a `PosNegELNDTBuf`. -/
def PosNegELNDTBuf.size {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env) : Nat :=
  (b.steps.map (fun s => s.sequent.size ENDTForm.size)).sum

/-- Extension preorder on `PosNegELNDTBuf` preserving all derived lines. -/
def PosNegELNDTBuf.Extends {n : Nat} {env : PosNegENDTExtEnv n}
    (b₁ b₂ : PosNegELNDTBuf n env) : Prop :=
  ∀ i S, b₁.seqAt i = some S → b₂.seqAt i = some S

/-- Reflexivity of `PosNegELNDTBuf.Extends`. -/
theorem PosNegELNDTBuf.Extends.refl {n : Nat} {env : PosNegENDTExtEnv n}
    (b : PosNegELNDTBuf n env) : b.Extends b := fun _ _ h => h

/-- Transitivity of `PosNegELNDTBuf.Extends`. -/
theorem PosNegELNDTBuf.Extends.trans {n : Nat} {env : PosNegENDTExtEnv n}
    {b₁ b₂ b₃ : PosNegELNDTBuf n env} (h1 : b₁.Extends b₂) (h2 : b₂.Extends b₃) :
    b₁.Extends b₃ := fun i S h => h2 i S (h1 i S h)

/-- Append one valid `PosNegELNDTStep` to a `PosNegELNDTBuf`. -/
def PosNegELNDTBuf.push {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    (s : PosNegELNDTStep n)
    (hs : s.isValid env (b.steps.map PosNegELNDTStep.sequent) = true) :
    PosNegELNDTBuf n env where
  steps := b.steps ++ [s]
  valid := by rw [posNegELNDTStepsValid_append]; simp [b.valid, posNegELNDTStepsValid, hs]

/-- `PosNegELNDTBuf.push` extends the original buffer. -/
theorem PosNegELNDTBuf.push_extends {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    (s : PosNegELNDTStep n) (hs) : b.Extends (b.push s hs) := by
  intro i S hi
  dsimp only [PosNegELNDTBuf.seqAt, PosNegELNDTBuf.push] at hi ⊢
  rw [List.map_append]; exact getElem?_append_left_some hi

/-- The newly pushed step sits at index `b.steps.length`. -/
theorem PosNegELNDTBuf.push_new {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    (s : PosNegELNDTStep n) (hs) : (b.push s hs).seqAt b.steps.length = some s.sequent := by
  dsimp only [PosNegELNDTBuf.seqAt, PosNegELNDTBuf.push]; rw [List.map_append]
  have hlen : (b.steps.map PosNegELNDTStep.sequent).length = b.steps.length := List.length_map _
  rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

/-- Symbol size update for `PosNegELNDTBuf.push`. -/
theorem PosNegELNDTBuf.push_size {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    (s : PosNegELNDTStep n) (hs) :
    (b.push s hs).size = b.size + s.sequent.size ENDTForm.size := by
  simp [PosNegELNDTBuf.size, PosNegELNDTBuf.push]

/-- Extract a `PosNegELNDTProof` from a buffer line. -/
def PosNegELNDTBuf.toProof {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    {idx : Nat} {goal : BDKSeq (ENDTForm n)} (hidx : b.seqAt idx = some goal)
    (hwf : posNegSeqWF env goal = true) : PosNegELNDTProof goal :=
  have hv : (PosNegELNDTStep.struct idx goal).isValid env
      (b.steps.map PosNegELNDTStep.sequent) = true := by
    dsimp only [PosNegELNDTBuf.seqAt] at hidx
    simp only [PosNegELNDTStep.isValid, PosNegELNDTStep.sequent, hwf, hidx, Bool.and_eq_true,
      listSubBool_eq_true_iff]
    exact ⟨trivial, fun _ h => h, fun _ h => h⟩
  let b' := b.push (.struct idx goal) hv
  { env := env
    steps := b'.steps
    valid := b'.valid
    nonempty := by simp [b', PosNegELNDTBuf.push]
    last_eq := by simp [b', PosNegELNDTBuf.push, PosNegELNDTStep.sequent] }

/-- Size of `PosNegELNDTBuf.toProof`. -/
theorem PosNegELNDTBuf.toProof_size {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    {idx : Nat} {goal : BDKSeq (ENDTForm n)} (hidx : b.seqAt idx = some goal)
    (hwf : posNegSeqWF env goal = true) :
    (b.toProof hidx hwf).size = env.size + b.size + goal.size ENDTForm.size := by
  simp [PosNegELNDTBuf.toProof, PosNegELNDTProof.size, PosNegELNDTBuf.push,
    PosNegELNDTBuf.size, PosNegELNDTStep.sequent]; omega

/-- Push `axId` into a `PosNegELNDTBuf`. -/
theorem posNegBuf_push_axId {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    (l : Lit n) (S : BDKSeq (ENDTForm n)) (hwf : posNegSeqWF env S = true)
    (hL : .atom l ∈ S.ant) (hR : .atom l ∈ S.suc) :
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosNegELNDTStep.axId l S).isValid env
      (b.steps.map PosNegELNDTStep.sequent) = true := by
    simp [PosNegELNDTStep.isValid, PosNegELNDTStep.sequent, hwf, hL, hR]
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Push `axContra` (`¬-l`) into a `PosNegELNDTBuf`. -/
theorem posNegBuf_push_axContra {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    (v : Fin n) (S : BDKSeq (ENDTForm n)) (hwf : posNegSeqWF env S = true)
    (h1 : .atom (posLit v) ∈ S.ant) (h2 : .atom (negVarLit v) ∈ S.ant) :
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosNegELNDTStep.axContra v S).isValid env
      (b.steps.map PosNegELNDTStep.sequent) = true := by
    simp [PosNegELNDTStep.isValid, PosNegELNDTStep.sequent, hwf, h1, h2]
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Push `axEM` (`¬-r`) into a `PosNegELNDTBuf`. -/
theorem posNegBuf_push_axEM {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    (v : Fin n) (S : BDKSeq (ENDTForm n)) (hwf : posNegSeqWF env S = true)
    (h1 : .atom (posLit v) ∈ S.suc) (h2 : .atom (negVarLit v) ∈ S.suc) :
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosNegELNDTStep.axEM v S).isValid env
      (b.steps.map PosNegELNDTStep.sequent) = true := by
    simp [PosNegELNDTStep.isValid, PosNegELNDTStep.sequent, hwf, h1, h2]
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Push `axFalse` into a `PosNegELNDTBuf`. -/
theorem posNegBuf_push_axFalse {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    (S : BDKSeq (ENDTForm n)) (hwf : posNegSeqWF env S = true) (hL : .const false ∈ S.ant) :
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosNegELNDTStep.axFalse S).isValid env
      (b.steps.map PosNegELNDTStep.sequent) = true := by
    simp [PosNegELNDTStep.isValid, PosNegELNDTStep.sequent, hwf, hL]
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Push `axTrue` into a `PosNegELNDTBuf`. -/
theorem posNegBuf_push_axTrue {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    (S : BDKSeq (ENDTForm n)) (hwf : posNegSeqWF env S = true) (hR : .const true ∈ S.suc) :
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosNegELNDTStep.axTrue S).isValid env
      (b.steps.map PosNegELNDTStep.sequent) = true := by
    simp [PosNegELNDTStep.isValid, PosNegELNDTStep.sequent, hwf, hR]
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Push `struct` into a `PosNegELNDTBuf`. -/
theorem posNegBuf_push_struct {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    {i : Nat} {S₁ : BDKSeq (ENDTForm n)} (S : BDKSeq (ENDTForm n))
    (h1 : b.seqAt i = some S₁) (hwf : posNegSeqWF env S = true)
    (hA : ∀ X ∈ S₁.ant, X ∈ S.ant) (hS : ∀ Y ∈ S₁.suc, Y ∈ S.suc) :
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosNegELNDTStep.struct i S).isValid env
      (b.steps.map PosNegELNDTStep.sequent) = true := by
    dsimp only [PosNegELNDTBuf.seqAt] at h1
    simp only [PosNegELNDTStep.isValid, PosNegELNDTStep.sequent, hwf, h1, Bool.and_eq_true,
      listSubBool_eq_true_iff]
    exact ⟨trivial, hA, hS⟩
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Push `cut` into a `PosNegELNDTBuf`. -/
theorem posNegBuf_push_cut {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    {i₁ i₂ : Nat} {S₁ S₂ : BDKSeq (ENDTForm n)} (A : ENDTForm n) (S : BDKSeq (ENDTForm n))
    (h1 : b.seqAt i₁ = some S₁) (h2 : b.seqAt i₂ = some S₂)
    (hAp : isPosNegENDT A = true) (hAe : A.extVarsLt env.env.defs.length = true)
    (hwf : posNegSeqWF env S = true)
    (h1a : ∀ X ∈ S₁.ant, X ∈ S.ant) (h1s : ∀ Y ∈ S₁.suc, Y ∈ A :: S.suc)
    (h2a : ∀ X ∈ S₂.ant, X ∈ A :: S.ant) (h2s : ∀ Y ∈ S₂.suc, Y ∈ S.suc) :
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosNegELNDTStep.cut i₁ i₂ A S).isValid env
      (b.steps.map PosNegELNDTStep.sequent) = true := by
    dsimp only [PosNegELNDTBuf.seqAt] at h1 h2
    simp only [PosNegELNDTStep.isValid, PosNegELNDTStep.sequent, hwf, hAp, hAe, h1, h2,
      Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨trivial, ⟨trivial, trivial⟩, ⟨⟨⟨h1a, h1s⟩, h2a⟩, h2s⟩⟩
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Push `pdecL` into a `PosNegELNDTBuf`. -/
theorem posNegBuf_push_pdecL {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    {i₁ i₂ : Nat} {S₁ S₂ : BDKSeq (ENDTForm n)} (A B : ENDTForm n) (l : Lit n)
    (S : BDKSeq (ENDTForm n)) (h1 : b.seqAt i₁ = some S₁) (h2 : b.seqAt i₂ = some S₂)
    (hwf : posNegSeqWF env S = true) (hmem : pdecLitForm A l B ∈ S.ant)
    (h1a : ∀ X ∈ S₁.ant, X ∈ A :: S.ant) (h1s : ∀ Y ∈ S₁.suc, Y ∈ S.suc)
    (h2a : ∀ X ∈ S₂.ant, X ∈ .atom l :: B :: S.ant) (h2s : ∀ Y ∈ S₂.suc, Y ∈ S.suc) :
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosNegELNDTStep.pdecL i₁ i₂ A B l S).isValid env
      (b.steps.map PosNegELNDTStep.sequent) = true := by
    dsimp only [PosNegELNDTBuf.seqAt] at h1 h2
    simp only [PosNegELNDTStep.isValid, PosNegELNDTStep.sequent, hwf, h1, h2, Bool.and_eq_true,
      decide_eq_true_eq, listSubBool_eq_true_iff]
    exact ⟨trivial, ⟨⟨⟨⟨hmem, h1a⟩, h1s⟩, h2a⟩, h2s⟩⟩
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Push `pdecR` into a `PosNegELNDTBuf`. -/
theorem posNegBuf_push_pdecR {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    {i₁ i₂ : Nat} {S₁ S₂ : BDKSeq (ENDTForm n)} (A B : ENDTForm n) (l : Lit n)
    (S : BDKSeq (ENDTForm n)) (h1 : b.seqAt i₁ = some S₁) (h2 : b.seqAt i₂ = some S₂)
    (hwf : posNegSeqWF env S = true) (hmem : pdecLitForm A l B ∈ S.suc)
    (h1a : ∀ X ∈ S₁.ant, X ∈ S.ant) (h1s : ∀ Y ∈ S₁.suc, Y ∈ A :: .atom l :: S.suc)
    (h2a : ∀ X ∈ S₂.ant, X ∈ S.ant) (h2s : ∀ Y ∈ S₂.suc, Y ∈ A :: B :: S.suc) :
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosNegELNDTStep.pdecR i₁ i₂ A B l S).isValid env
      (b.steps.map PosNegELNDTStep.sequent) = true := by
    dsimp only [PosNegELNDTBuf.seqAt] at h1 h2
    simp only [PosNegELNDTStep.isValid, PosNegELNDTStep.sequent, hwf, h1, h2, Bool.and_eq_true,
      decide_eq_true_eq, listSubBool_eq_true_iff]
    exact ⟨trivial, ⟨⟨⟨⟨hmem, h1a⟩, h1s⟩, h2a⟩, h2s⟩⟩
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Push `orL` into a `PosNegELNDTBuf`. -/
theorem posNegBuf_push_orL {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    {i₁ i₂ : Nat} {S₁ S₂ : BDKSeq (ENDTForm n)} (A B : ENDTForm n) (S : BDKSeq (ENDTForm n))
    (h1 : b.seqAt i₁ = some S₁) (h2 : b.seqAt i₂ = some S₂)
    (hwf : posNegSeqWF env S = true) (hmem : .or A B ∈ S.ant)
    (h1a : ∀ X ∈ S₁.ant, X ∈ A :: S.ant) (h1s : ∀ Y ∈ S₁.suc, Y ∈ S.suc)
    (h2a : ∀ X ∈ S₂.ant, X ∈ B :: S.ant) (h2s : ∀ Y ∈ S₂.suc, Y ∈ S.suc) :
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosNegELNDTStep.orL i₁ i₂ A B S).isValid env
      (b.steps.map PosNegELNDTStep.sequent) = true := by
    dsimp only [PosNegELNDTBuf.seqAt] at h1 h2
    simp only [PosNegELNDTStep.isValid, PosNegELNDTStep.sequent, hwf, h1, h2, Bool.and_eq_true,
      decide_eq_true_eq, listSubBool_eq_true_iff]
    exact ⟨trivial, ⟨⟨⟨⟨hmem, h1a⟩, h1s⟩, h2a⟩, h2s⟩⟩
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Push `orR` into a `PosNegELNDTBuf`. -/
theorem posNegBuf_push_orR {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    {i : Nat} {S₁ : BDKSeq (ENDTForm n)} (A B : ENDTForm n) (S : BDKSeq (ENDTForm n))
    (h1 : b.seqAt i = some S₁) (hwf : posNegSeqWF env S = true) (hmem : .or A B ∈ S.suc)
    (h1a : ∀ X ∈ S₁.ant, X ∈ S.ant) (h1s : ∀ Y ∈ S₁.suc, Y ∈ A :: B :: S.suc) :
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosNegELNDTStep.orR i A B S).isValid env
      (b.steps.map PosNegELNDTStep.sequent) = true := by
    dsimp only [PosNegELNDTBuf.seqAt] at h1
    simp only [PosNegELNDTStep.isValid, PosNegELNDTStep.sequent, hwf, h1, Bool.and_eq_true,
      decide_eq_true_eq, listSubBool_eq_true_iff]
    exact ⟨trivial, ⟨⟨hmem, h1a⟩, h1s⟩⟩
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Push `extL` into a `PosNegELNDTBuf`. -/
theorem posNegBuf_push_extL {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    {k i : Nat} {S₁ : BDKSeq (ENDTForm n)} {A : ENDTForm n} (S : BDKSeq (ENDTForm n))
    (h1 : b.seqAt k = some S₁) (hdef : env.env.defs[i]? = some A)
    (hwf : posNegSeqWF env S = true) (hmem : .ext i ∈ S.ant)
    (h1a : ∀ X ∈ S₁.ant, X ∈ A :: S.ant) (h1s : ∀ Y ∈ S₁.suc, Y ∈ S.suc) :
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosNegELNDTStep.extL k i S).isValid env
      (b.steps.map PosNegELNDTStep.sequent) = true := by
    dsimp only [PosNegELNDTBuf.seqAt] at h1
    simp only [PosNegELNDTStep.isValid, PosNegELNDTStep.sequent, hwf, h1, hdef, Bool.and_eq_true,
      decide_eq_true_eq, listSubBool_eq_true_iff]
    exact ⟨trivial, ⟨⟨hmem, h1a⟩, h1s⟩⟩
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-- Push `extR` into a `PosNegELNDTBuf`. -/
theorem posNegBuf_push_extR {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    {k i : Nat} {S₁ : BDKSeq (ENDTForm n)} {A : ENDTForm n} (S : BDKSeq (ENDTForm n))
    (h1 : b.seqAt k = some S₁) (hdef : env.env.defs[i]? = some A)
    (hwf : posNegSeqWF env S = true) (hmem : .ext i ∈ S.suc)
    (h1a : ∀ X ∈ S₁.ant, X ∈ S.ant) (h1s : ∀ Y ∈ S₁.suc, Y ∈ A :: S.suc) :
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some S ∧ b'.size = b.size + S.size ENDTForm.size := by
  have hv : (PosNegELNDTStep.extR k i S).isValid env
      (b.steps.map PosNegELNDTStep.sequent) = true := by
    dsimp only [PosNegELNDTBuf.seqAt] at h1
    simp only [PosNegELNDTStep.isValid, PosNegELNDTStep.sequent, hwf, h1, hdef, Bool.and_eq_true,
      decide_eq_true_eq, listSubBool_eq_true_iff]
    exact ⟨trivial, ⟨⟨hmem, h1a⟩, h1s⟩⟩
  exact ⟨b.push _ hv, b.steps.length, b.push_extends _ hv, b.push_new _ hv, b.push_size _ hv⟩

/-! ### General Identity & Truth Conditions inside `PosNegELNDTBuf` -/

/-- Deriving `A ⊢ A` inside a `PosNegELNDTBuf` given precomputed `e_i ⊢ e_i` for `i < bound`,
adding at most `14 * A.size ^ 2` symbols. -/
theorem posNegBuf_genId_of_extIds {n : Nat} {env : PosNegENDTExtEnv n} (bound : Nat)
    (hble : bound ≤ env.env.defs.length) :
    ∀ (sz : Nat) (A : ENDTForm n) (b : PosNegELNDTBuf n env),
      A.size ≤ sz →
      (∀ i < bound, ∃ idx, b.seqAt idx = some ⟨[.ext i], [.ext i]⟩) →
      isPosNegENDT A = true → A.extVarsLt bound = true →
      ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
        b.Extends b' ∧ b'.seqAt idx = some ⟨[A], [A]⟩ ∧
        b'.size ≤ b.size + 14 * A.size ^ 2 := by
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
      intro A b hsz hExt hp hlt
      cases A with
      | const c =>
          cases c with
          | false =>
              have hwf : posNegSeqWF env ⟨[.const false], [.const false]⟩ = true := by
                simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt]
              obtain ⟨b1, idx, h1e, h1s, h1z⟩ :=
                posNegBuf_push_axFalse b _ hwf List.mem_cons_self
              exact ⟨b1, idx, h1e, h1s, by simp [BDKSeq.size, ENDTForm.size] at h1z ⊢; omega⟩
          | true =>
              have hwf : posNegSeqWF env ⟨[.const true], [.const true]⟩ = true := by
                simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt]
              obtain ⟨b1, idx, h1e, h1s, h1z⟩ :=
                posNegBuf_push_axTrue b _ hwf List.mem_cons_self
              exact ⟨b1, idx, h1e, h1s, by simp [BDKSeq.size, ENDTForm.size] at h1z ⊢; omega⟩
      | atom l =>
          have hwf : posNegSeqWF env ⟨[.atom l], [.atom l]⟩ = true := by
            simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt]
          obtain ⟨b1, idx, h1e, h1s, h1z⟩ :=
            posNegBuf_push_axId b l _ hwf List.mem_cons_self List.mem_cons_self
          exact ⟨b1, idx, h1e, h1s, by simp [BDKSeq.size, ENDTForm.size] at h1z ⊢; omega⟩
      | ext i =>
          obtain ⟨idx, hidx⟩ := hExt i (of_decide_eq_true hlt)
          exact ⟨b, idx, PosNegELNDTBuf.Extends.refl b, hidx, by omega⟩
      | or A B =>
          simp only [isPosNegENDT, ENDTForm.extVarsLt, Bool.and_eq_true] at hp hlt
          have hAsz := A.size_pos; have hBsz := B.size_pos
          have hAlt : A.size < sz := by simp only [ENDTForm.size] at hsz; omega
          have hBlt : B.size < sz := by simp only [ENDTForm.size] at hsz; omega
          have hAe := A.extVarsLt_mono hble hlt.1; have hBe := B.extVarsLt_mono hble hlt.2
          obtain ⟨b1, iA, h1e, h1s, h1z⟩ := ih A.size hAlt A b (Nat.le_refl _) hExt hp.1 hlt.1
          obtain ⟨b2, iB, h2e, h2s, h2z⟩ := ih B.size hBlt B b1 (Nat.le_refl _)
            (fun i hi => by obtain ⟨k, hk⟩ := hExt i hi; exact ⟨k, h1e _ _ hk⟩) hp.2 hlt.2
          have hwf1 : posNegSeqWF env ⟨[.or A B], [A, B]⟩ = true := by
            simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt,
              hp.1, hp.2, hAe, hBe]
          obtain ⟨b3, i3, h3e, h3s, h3z⟩ := posNegBuf_push_orL b2 A B ⟨[.or A B], [A, B]⟩
            (h2e _ _ h1s) h2s hwf1 List.mem_cons_self
            (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
            (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
            (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
            (fun Y hY => by
              obtain rfl := List.mem_singleton.mp hY
              exact List.mem_cons_of_mem _ List.mem_cons_self)
          have hwf2 : posNegSeqWF env ⟨[.or A B], [.or A B]⟩ = true := by
            simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt,
              hp.1, hp.2, hAe, hBe]
          obtain ⟨b4, i4, h4e, h4s, h4z⟩ := posNegBuf_push_orR b3 A B ⟨[.or A B], [.or A B]⟩
            h3s hwf2 List.mem_cons_self (fun _ h => h)
            (fun Y hY => by
              rcases List.mem_cons.mp hY with rfl | hY'
              · exact List.mem_cons_self
              · obtain rfl := List.mem_singleton.mp hY'
                exact List.mem_cons_of_mem _ List.mem_cons_self)
          refine ⟨b4, i4, h1e.trans (h2e.trans (h3e.trans h4e)), h4s, ?_⟩
          simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, ENDTForm.size] at h3z h4z ⊢
          nlinarith only [h1z, h2z, h3z, h4z, hAsz, hBsz]
      | ite A l hi =>
          cases hi with
          | const _ | atom _ | ext _ | ite _ _ _ => simp [isPosNegENDT] at hp
          | or A' B =>
              simp only [isPosNegENDT, ENDTForm.extVarsLt, Bool.and_eq_true,
                decide_eq_true_eq] at hp hlt
              obtain ⟨⟨rfl, hAp⟩, hBp⟩ := hp
              have hAb := hlt.1; have hBb := hlt.2.2
              have hAe := A.extVarsLt_mono hble hAb; have hBe := B.extVarsLt_mono hble hBb
              have hAsz := A.size_pos; have hBsz := B.size_pos
              have hAlt : A.size < sz := by simp only [ENDTForm.size] at hsz; omega
              have hBlt : B.size < sz := by simp only [ENDTForm.size] at hsz; omega
              let P := pdecLitForm A l B
              have hPp : isPosNegENDT P = true := isPosNegENDT_pdecLitForm l hAp hBp
              have hPe : P.extVarsLt env.env.defs.length = true := extVarsLt_pdecLitForm l hAe hBe
              obtain ⟨b1, iA, h1e, h1s, h1z⟩ := ih A.size hAlt A b (Nat.le_refl _) hExt hAp hAb
              obtain ⟨b2, iB, h2e, h2s, h2z⟩ := ih B.size hBlt B b1 (Nat.le_refl _)
                (fun i hi => by obtain ⟨k, hk⟩ := hExt i hi; exact ⟨k, h1e _ _ hk⟩) hBp hBb
              have hwfV : posNegSeqWF env ⟨[.atom l], [.atom l]⟩ = true := by
                simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt]
              obtain ⟨b3, iV, h3e, h3s, h3z⟩ :=
                posNegBuf_push_axId b2 l _ hwfV List.mem_cons_self List.mem_cons_self
              have hwfL : posNegSeqWF env ⟨[A], [P]⟩ = true := posNegSeqWF_pair hAp hPp hAe hPe
              obtain ⟨b4, iL, h4e, h4s, h4z⟩ := posNegBuf_push_pdecR b3 A B l ⟨[A], [P]⟩
                ((h2e.trans h3e) _ _ h1s) ((h2e.trans h3e) _ _ h1s) hwfL List.mem_cons_self
                (fun _ h => h)
                (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
                (fun _ h => h)
                (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
              have hwfR : posNegSeqWF env ⟨[.atom l, B], [P]⟩ = true := by
                simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt,
                  hBp, hPp, hBe, hPe]
              obtain ⟨b5, iR, h5e, h5s, h5z⟩ := posNegBuf_push_pdecR b4 A B l
                ⟨[.atom l, B], [P]⟩ (h4e _ _ h3s) ((h3e.trans h4e) _ _ h2s) hwfR List.mem_cons_self
                (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
                (fun Y hY => by
                  obtain rfl := List.mem_singleton.mp hY
                  exact List.mem_cons_of_mem _ List.mem_cons_self)
                (fun X hX => by
                  obtain rfl := List.mem_singleton.mp hX
                  exact List.mem_cons_of_mem _ List.mem_cons_self)
                (fun Y hY => by
                  obtain rfl := List.mem_singleton.mp hY
                  exact List.mem_cons_of_mem _ List.mem_cons_self)
              have hwfF : posNegSeqWF env ⟨[P], [P]⟩ = true := posNegSeqWF_pair hPp hPp hPe hPe
              obtain ⟨b6, iF, h6e, h6s, h6z⟩ := posNegBuf_push_pdecL b5 A B l ⟨[P], [P]⟩
                (h5e _ _ h4s) h5s hwfF List.mem_cons_self
                (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
                (fun _ h => h)
                (fun X hX => by
                  rcases List.mem_cons.mp hX with rfl | hX'
                  · exact List.mem_cons_self
                  · obtain rfl := List.mem_singleton.mp hX'
                    exact List.mem_cons_of_mem _ List.mem_cons_self)
                (fun _ h => h)
              refine ⟨b6, iF, h1e.trans (h2e.trans (h3e.trans (h4e.trans (h5e.trans h6e)))),
                h6s, ?_⟩
              simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                Nat.add_zero, P, pdecLitForm, ENDTForm.size] at h3z h4z h5z h6z ⊢
              nlinarith only [h1z, h2z, h3z, h4z, h5z, h6z, hAsz, hBsz]

/-- Bottom-up prepass deriving `e_i ⊢ e_i` for every `i < env.env.defs.length` inside a
`PosNegELNDTBuf`, with symbol size `≤ 20 * env.size ^ 2`. -/
theorem posNegBuf_allExtId {n : Nat} (env : PosNegENDTExtEnv n) :
    ∃ b : PosNegELNDTBuf n env,
      (∀ i < env.env.defs.length, ∃ idx, b.seqAt idx = some ⟨[.ext i], [.ext i]⟩) ∧
      b.size ≤ 20 * env.size ^ 2 := by
  have hwalk : ∀ bound : Nat, bound ≤ env.env.defs.length →
      ∃ b : PosNegELNDTBuf n env,
        (∀ i < bound, ∃ idx, b.seqAt idx = some ⟨[.ext i], [.ext i]⟩) ∧
        b.size ≤ 20 * ((env.env.defs.take bound).map (fun A => A.size + 1)).sum ^ 2 := by
    intro bound
    induction bound with
    | zero =>
        intro _
        exact ⟨PosNegELNDTBuf.empty env, (fun _ hi => absurd hi (Nat.not_lt_zero _)), Nat.le_refl 0⟩
    | succ k ih =>
        intro hk
        obtain ⟨b0, hExt0, hsz0⟩ := ih (Nat.le_of_succ_le hk)
        have hdef : env.env.defs[k]? = some env.env.defs[k] := List.getElem?_eq_getElem hk
        set A := env.env.defs[k]
        have hAp := env.def_isPosNegENDT hdef
        have hAk := (acyclicENDTDefs_iff env.env.defs).mp env.env.acyclic k A hdef
        have hAe := A.extVarsLt_mono (Nat.le_of_lt hk) hAk
        obtain ⟨b1, iA, h1e, h1s, h1z⟩ := posNegBuf_genId_of_extIds k (Nat.le_of_succ_le hk)
          A.size A b0 (Nat.le_refl _) hExt0 hAp hAk
        have hklt : k < env.env.defs.length := Nat.lt_of_succ_le hk
        have hwf1 : posNegSeqWF env ⟨[.ext k], [A]⟩ = true := by
          simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hAp, hAe, hklt]
        obtain ⟨b2, i2, h2e, h2s, h2z⟩ := posNegBuf_push_extL b1 ⟨[.ext k], [A]⟩ h1s hdef hwf1
          List.mem_cons_self
          (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
          (fun _ h => h)
        have hwf2 : posNegSeqWF env ⟨[.ext k], [.ext k]⟩ = true := by
          simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hklt]
        obtain ⟨b3, i3, h3e, h3s, h3z⟩ := posNegBuf_push_extR b2 ⟨[.ext k], [.ext k]⟩ h2s hdef hwf2
          List.mem_cons_self (fun _ h => h)
          (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
        refine ⟨b3, ?_, ?_⟩
        · intro i hi
          by_cases hik : i = k
          · subst hik; exact ⟨i3, h3s⟩
          · obtain ⟨idx, hidx⟩ := hExt0 i (by omega)
            exact ⟨idx, (h1e.trans (h2e.trans h3e)) _ _ hidx⟩
        · have htake : env.env.defs.take (k + 1) = env.env.defs.take k ++ [A] := by
            rw [List.take_add_one, hdef]; simp [A]
          rw [htake, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero]
          have hAsz := A.size_pos
          simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, ENDTForm.size] at h2z h3z
          set S := ((env.env.defs.take k).map (fun D => D.size + 1)).sum
          have hexp : 20 * (S + (A.size + 1)) ^ 2 =
              20 * S ^ 2 + 40 * S * (A.size + 1) + 20 * (A.size + 1) ^ 2 := by ring
          have hquad : 20 * S ^ 2 + 14 * A.size ^ 2 + A.size + 5 ≤ 20 * (S + (A.size + 1)) ^ 2 := by
            rw [hexp]; nlinarith only [hAsz]
          omega
  obtain ⟨b, hExt, hsz⟩ := hwalk env.env.defs.length (Nat.le_refl _)
  rw [List.take_length] at hsz
  exact ⟨b, hExt, hsz⟩

/-! ### Definition 6.2 (`toPosNeg`), Lemma 6.4, Theorem 6.3, & Corollary 6.5 (`§6.2`) -/

/-- **Definition 6.2 (Das–Delkos 2025 — Positive Normal Form Translation `·⁻`):**
Translates any `eNDT` formula into `eLNDT+_-` by replacing each general decision `A p B` with
`(0 p̄ (0 ∨ A⁻)) ∨ (0 p (0 ∨ B⁻))`, clamping out-of-bounds extension indices `i ≥ bound` to `0`
(`false`), matching `ENDTForm.eval`. -/
def toPosNeg {n : Nat} (bound : Nat) : ENDTForm n → ENDTForm n
  | .const b => .const b
  | .atom p => .atom p
  | .ext i => if i < bound then .ext i else .const false
  | .or A B => .or (toPosNeg bound A) (toPosNeg bound B)
  | .ite A p B =>
      .or (pdecLitForm (.const false) (negLit p) (toPosNeg bound A))
          (pdecLitForm (.const false) p (toPosNeg bound B))

/-- Every `toPosNeg`-translated formula satisfies `isPosNegENDT`. -/
theorem isPosNegENDT_toPosNeg {n : Nat} (bound : Nat) :
    ∀ A : ENDTForm n, isPosNegENDT (toPosNeg bound A) = true
  | .const _ => rfl
  | .atom _ => rfl
  | .ext i => by dsimp only [toPosNeg]; split <;> rfl
  | .or A B => by
      simp [toPosNeg, isPosNegENDT, isPosNegENDT_toPosNeg bound A, isPosNegENDT_toPosNeg bound B]
  | .ite A p B => by
      simp only [toPosNeg, isPosNegENDT, Bool.and_eq_true]
      exact ⟨isPosNegENDT_pdecLitForm (negLit p) rfl (isPosNegENDT_toPosNeg bound A),
        isPosNegENDT_pdecLitForm p rfl (isPosNegENDT_toPosNeg bound B)⟩

/-- Every `toPosNeg bound A` has all extension variables `< bound`. -/
theorem extVarsLt_toPosNeg {n : Nat} (bound : Nat) :
    ∀ A : ENDTForm n, (toPosNeg bound A).extVarsLt bound = true
  | .const _ => rfl
  | .atom _ => rfl
  | .ext i => by
      dsimp only [toPosNeg]; split
      · rename_i h; simp [ENDTForm.extVarsLt, h]
      · rfl
  | .or A B => by
      simp [toPosNeg, ENDTForm.extVarsLt, extVarsLt_toPosNeg bound A, extVarsLt_toPosNeg bound B]
  | .ite A p B => by
      simp only [toPosNeg, ENDTForm.extVarsLt, Bool.and_eq_true]
      exact ⟨extVarsLt_pdecLitForm (negLit p) rfl (extVarsLt_toPosNeg bound A),
        extVarsLt_pdecLitForm p rfl (extVarsLt_toPosNeg bound B)⟩

/-- `toPosNeg` preserves any extension-variable bound `k` already satisfied by `A`. -/
theorem extVarsLt_toPosNeg_of_lt {n : Nat} (bound k : Nat) :
    ∀ A : ENDTForm n, A.extVarsLt k = true → (toPosNeg bound A).extVarsLt k = true
  | .const _, _ => rfl
  | .atom _, _ => rfl
  | .ext i, h => by
      dsimp only [toPosNeg]; split
      · exact h
      · rfl
  | .or A B, h => by
      simp only [toPosNeg, ENDTForm.extVarsLt, Bool.and_eq_true] at h ⊢
      exact ⟨extVarsLt_toPosNeg_of_lt bound k A h.1, extVarsLt_toPosNeg_of_lt bound k B h.2⟩
  | .ite A p B, h => by
      simp only [toPosNeg, ENDTForm.extVarsLt, pdecLitForm, Bool.and_eq_true, Bool.true_and] at h ⊢
      exact ⟨extVarsLt_toPosNeg_of_lt bound k A h.1, extVarsLt_toPosNeg_of_lt bound k B h.2⟩

/-- Linear syntactic size bound for `toPosNeg`: `(toPosNeg bound A).size ≤ 9 * A.size`. -/
theorem size_toPosNeg {n : Nat} (bound : Nat) :
    ∀ A : ENDTForm n, (toPosNeg bound A).size ≤ 9 * A.size
  | .const _ => by simp [toPosNeg, ENDTForm.size]
  | .atom _ => by simp [toPosNeg, ENDTForm.size]
  | .ext i => by dsimp only [toPosNeg]; split <;> simp [ENDTForm.size]
  | .or A B => by
      have h1 := size_toPosNeg bound A; have h2 := size_toPosNeg bound B
      simp only [toPosNeg, ENDTForm.size] at h1 h2 ⊢; omega
  | .ite A p B => by
      have h1 := size_toPosNeg bound A; have h2 := size_toPosNeg bound B
      simp only [toPosNeg, pdecLitForm, ENDTForm.size] at h1 h2 ⊢; omega

/-- Pointwise `toPosNeg` translation of an `ENDTExtEnv` into a `PosNegENDTExtEnv`. -/
def envToPosNeg {n : Nat} (env : ENDTExtEnv n) : PosNegENDTExtEnv n where
  env :=
    { defs := env.defs.map (toPosNeg env.defs.length)
      acyclic := by
        rw [acyclicENDTDefs_iff]
        intro i X hX
        rw [List.getElem?_map] at hX
        cases hdef : env.defs[i]? with
        | none => rw [hdef] at hX; cases hX
        | some D =>
            rw [hdef] at hX; cases hX
            exact extVarsLt_toPosNeg_of_lt env.defs.length i D
              ((acyclicENDTDefs_iff env.defs).mp env.acyclic i D hdef) }
  posNeg := by
    rw [List.all_eq_true]
    intro X hX
    obtain ⟨D, _, rfl⟩ := List.mem_map.mp hX
    exact isPosNegENDT_toPosNeg env.defs.length D

/-- Linear size bound for `envToPosNeg`: `(envToPosNeg env).size ≤ 9 * env.size`. -/
theorem size_envToPosNeg {n : Nat} (env : ENDTExtEnv n) :
    (envToPosNeg env).size ≤ 9 * env.size := by
  dsimp only [PosNegENDTExtEnv.size, ENDTExtEnv.size, envToPosNeg]
  have hgen : ∀ ds : List (ENDTForm n),
      ((ds.map (toPosNeg env.defs.length)).map (fun A => A.size + 1)).sum ≤
        9 * (ds.map (fun A => A.size + 1)).sum := by
    intro ds; induction ds with
    | nil => simp
    | cons A rest ih =>
        have hA := size_toPosNeg env.defs.length A
        simp only [List.map_cons, List.sum_cons]; omega
  exact hgen env.defs

/-- Semantic equivalence of `toPosNeg` with `ENDTForm.eval`. -/
theorem eval_toPosNeg {n : Nat} (env : ENDTExtEnv n) (α : Assignment n) (A : ENDTForm n) :
    (toPosNeg env.defs.length A).eval (envToPosNeg env).env α = A.eval env α := by
  have hstep : ∀ (ρ₁ ρ₂ : Nat → Bool),
      (∀ j < env.defs.length, ρ₁ j = ρ₂ j) →
      (∀ j, env.defs.length ≤ j → ρ₂ j = false) →
      ∀ X : ENDTForm n, (toPosNeg env.defs.length X).evalWith α ρ₁ = X.evalWith α ρ₂ := by
    intro ρ₁ ρ₂ hlt hge X
    induction X with
    | const _ => rfl
    | atom _ => rfl
    | ext i =>
        dsimp only [toPosNeg, ENDTForm.evalWith]
        split
        · rename_i hi; exact hlt i hi
        · rename_i hi; exact (hge i (Nat.le_of_not_lt hi)).symm
    | or X Y ihX ihY => simp only [toPosNeg, ENDTForm.evalWith, ihX, ihY]
    | ite X p Y ihX ihY =>
        simp only [toPosNeg, ENDTForm.evalWith, evalWith_pdecLitForm, ihX, ihY]
        rcases p with ⟨v, (_ | _)⟩ <;> simp [Lit.eval, negLit] <;> cases α v <;> simp
  have hval : ∀ i, evalENDTExtVal α (envToPosNeg env).env.defs i = evalENDTExtVal α env.defs i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
        rw [evalENDTExtVal.eq_def, evalENDTExtVal.eq_def]
        dsimp only [envToPosNeg]
        rw [List.getElem?_map]
        cases hdef : env.defs[i]? with
        | none => rfl
        | some D =>
            dsimp only [Option.map_some]
            have hiLt : i < env.defs.length := (List.getElem?_eq_some_iff.mp hdef).1
            exact hstep
              (fun j => if j < i then evalENDTExtVal α (env.defs.map (toPosNeg env.defs.length)) j
                else false)
              (fun j => if j < i then evalENDTExtVal α env.defs j else false)
              (fun j _ => by
                split
                · exact ih j ‹_›
                · rfl)
              (fun j hj => by
                have hnot : ¬ j < i := by omega
                simp [hnot])
              D
  have hge0 : ∀ j, env.defs.length ≤ j → evalENDTExtVal α env.defs j = false := by
    intro j hj
    rw [evalENDTExtVal.eq_def]
    have hnone : env.defs[j]? = none := List.getElem?_eq_none hj
    simp [hnone]
  exact hstep _ _ (fun j _ => hval j) hge0 A

/-- Pointwise `toPosNeg` translation on sequents. -/
def seqToPosNeg {n : Nat} (bound : Nat) (S : BDKSeq (ENDTForm n)) : BDKSeq (ENDTForm n) :=
  ⟨S.ant.map (toPosNeg bound), S.suc.map (toPosNeg bound)⟩

/-- Every `seqToPosNeg`-translated sequent is well-formed in `envToPosNeg env`. -/
theorem posNegSeqWF_seqToPosNeg {n : Nat} (env : ENDTExtEnv n) (S : BDKSeq (ENDTForm n)) :
    posNegSeqWF (envToPosNeg env) (seqToPosNeg env.defs.length S) = true := by
  apply posNegSeqWF_mk
  · intro X hX; obtain ⟨A, _, rfl⟩ := List.mem_map.mp hX; exact isPosNegENDT_toPosNeg _ A
  · intro Y hY; obtain ⟨B, _, rfl⟩ := List.mem_map.mp hY; exact isPosNegENDT_toPosNeg _ B
  · intro X hX
    obtain ⟨A, _, rfl⟩ := List.mem_map.mp hX
    simpa [envToPosNeg] using extVarsLt_toPosNeg env.defs.length A
  · intro Y hY
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp hY
    simpa [envToPosNeg] using extVarsLt_toPosNeg env.defs.length B

/-- Linear size bound for `seqToPosNeg`: at most `9 * S.size ENDTForm.size`. -/
theorem size_seqToPosNeg {n : Nat} (bound : Nat) (S : BDKSeq (ENDTForm n)) :
    (seqToPosNeg bound S).size ENDTForm.size ≤ 9 * S.size ENDTForm.size := by
  have hlist : ∀ xs : List (ENDTForm n),
      ((xs.map (toPosNeg bound)).map ENDTForm.size).sum ≤ 9 * (xs.map ENDTForm.size).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons A rest ih =>
        have hA := size_toPosNeg bound A
        simp only [List.map_cons, List.sum_cons]; omega
  dsimp only [seqToPosNeg, BDKSeq.size]
  have h1 := hlist S.ant; have h2 := hlist S.suc; omega

/-- Helper splitting any literal `p` and its negation `negLit p` into `{posLit p.var, negVarLit p.var}`. -/
private theorem lit_pos_neg_cases {n : Nat} (p : Lit n) :
    (p = posLit p.var ∧ negLit p = negVarLit p.var) ∨
    (p = negVarLit p.var ∧ negLit p = posLit p.var) := by
  rcases p with ⟨v, (_ | _)⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- **Lemma 6.4(1) (Das–Delkos 2025):** Given `A' ⊢ A'` in `b`, derives
`(0 p̄ (0 ∨ A')) ∨ (0 p (0 ∨ B')) ⊢ A', p` in 5 steps (`≤ 10 * (A'.size + B'.size) + 30` symbols). -/
theorem posNegBuf_lemma64_1 {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    {iA : Nat} (A' B' : ENDTForm n) (p : Lit n)
    (hA : b.seqAt iA = some ⟨[A'], [A']⟩)
    (hAp : isPosNegENDT A' = true) (hBp : isPosNegENDT B' = true)
    (hAe : A'.extVarsLt env.env.defs.length = true)
    (hBe : B'.extVarsLt env.env.defs.length = true) :
    let D := ENDTForm.or (pdecLitForm (.const false) (negLit p) A')
      (pdecLitForm (.const false) p B')
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨[D], [A', .atom p]⟩ ∧
      b'.size ≤ b.size + 10 * (A'.size + B'.size) + 30 := by
  intro D
  let L₁ := pdecLitForm (.const false) (negLit p) A'
  let L₂ := pdecLitForm (.const false) p B'
  have hL1p : isPosNegENDT L₁ = true := isPosNegENDT_pdecLitForm (negLit p) rfl hAp
  have hL2p : isPosNegENDT L₂ = true := isPosNegENDT_pdecLitForm p rfl hBp
  have hL1e : L₁.extVarsLt env.env.defs.length = true := extVarsLt_pdecLitForm (negLit p) rfl hAe
  have hL2e : L₂.extVarsLt env.env.defs.length = true := extVarsLt_pdecLitForm p rfl hBe
  have hwf0 : posNegSeqWF env ⟨[.const false], [A', .atom p]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hAp, hAe]
  obtain ⟨b1, j0, h1e, h1s, h1z⟩ := posNegBuf_push_axFalse b _ hwf0 List.mem_cons_self
  have hwf1 : posNegSeqWF env ⟨[L₁], [A', .atom p]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hL1p, hL1e, hAp, hAe]
  obtain ⟨b2, j1, h2e, h2s, h2z⟩ := posNegBuf_push_pdecL b1 (.const false) A' (negLit p)
    ⟨[L₁], [A', .atom p]⟩ h1s (h1e _ _ hA) hwf1 List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun _ h => h)
    (fun X hX => by
      obtain rfl := List.mem_singleton.mp hX
      exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  have hwfP : posNegSeqWF env ⟨[.atom p], [.atom p]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt]
  obtain ⟨b3, jP, h3e, h3s, h3z⟩ :=
    posNegBuf_push_axId b2 p _ hwfP List.mem_cons_self List.mem_cons_self
  have hwf2 : posNegSeqWF env ⟨[L₂], [A', .atom p]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hL2p, hL2e, hAp, hAe]
  obtain ⟨b4, j2, h4e, h4s, h4z⟩ := posNegBuf_push_pdecL b3 (.const false) B' p
    ⟨[L₂], [A', .atom p]⟩ ((h2e.trans h3e) _ _ h1s) h3s hwf2 List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun _ h => h)
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY
      exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hDp : isPosNegENDT D = true := by
    simp only [D, isPosNegENDT, Bool.and_eq_true]; exact ⟨hL1p, hL2p⟩
  have hDe : D.extVarsLt env.env.defs.length = true := by
    simp only [D, ENDTForm.extVarsLt, Bool.and_eq_true]; exact ⟨hL1e, hL2e⟩
  have hwfD : posNegSeqWF env ⟨[D], [A', .atom p]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hDp, hDe, hAp, hAe]
  obtain ⟨b5, jD, h5e, h5s, h5z⟩ := posNegBuf_push_orL b4 L₁ L₂ ⟨[D], [A', .atom p]⟩
    ((h3e.trans h4e) _ _ h2s) h4s hwfD List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun _ h => h)
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun _ h => h)
  refine ⟨b5, jD, h1e.trans (h2e.trans (h3e.trans (h4e.trans h5e))), h5s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    D, L₁, L₂, pdecLitForm, ENDTForm.size] at h1z h2z h3z h4z h5z
  omega

/-- **Lemma 6.4(2) (Das–Delkos 2025):** Given `B' ⊢ B'` in `b`, derives
`(0 p̄ (0 ∨ A')) ∨ (0 p (0 ∨ B')), p ⊢ B'` in 5 steps (`≤ 10 * (A'.size + B'.size) + 30` symbols). -/
theorem posNegBuf_lemma64_2 {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    {iB : Nat} (A' B' : ENDTForm n) (p : Lit n)
    (hB : b.seqAt iB = some ⟨[B'], [B']⟩)
    (hAp : isPosNegENDT A' = true) (hBp : isPosNegENDT B' = true)
    (hAe : A'.extVarsLt env.env.defs.length = true)
    (hBe : B'.extVarsLt env.env.defs.length = true) :
    let D := ENDTForm.or (pdecLitForm (.const false) (negLit p) A')
      (pdecLitForm (.const false) p B')
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨[D, .atom p], [B']⟩ ∧
      b'.size ≤ b.size + 10 * (A'.size + B'.size) + 30 := by
  intro D
  let L₁ := pdecLitForm (.const false) (negLit p) A'
  let L₂ := pdecLitForm (.const false) p B'
  have hL1p : isPosNegENDT L₁ = true := isPosNegENDT_pdecLitForm (negLit p) rfl hAp
  have hL2p : isPosNegENDT L₂ = true := isPosNegENDT_pdecLitForm p rfl hBp
  have hL1e : L₁.extVarsLt env.env.defs.length = true := extVarsLt_pdecLitForm (negLit p) rfl hAe
  have hL2e : L₂.extVarsLt env.env.defs.length = true := extVarsLt_pdecLitForm p rfl hBe
  have hwf0 : posNegSeqWF env ⟨[.const false], []⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt]
  obtain ⟨b1, j0, h1e, h1s, h1z⟩ := posNegBuf_push_axFalse b _ hwf0 List.mem_cons_self
  have hwfC : posNegSeqWF env ⟨[.atom (posLit p.var), .atom (negVarLit p.var)], []⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt]
  obtain ⟨b2, jC, h2e, h2s, h2z⟩ := posNegBuf_push_axContra b1 p.var _ hwfC List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have hwf1 : posNegSeqWF env ⟨[L₁, .atom p], [B']⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hL1p, hL1e, hBp, hBe]
  obtain ⟨b3, j1, h3e, h3s, h3z⟩ := posNegBuf_push_pdecL b2 (.const false) A' (negLit p)
    ⟨[L₁, .atom p], [B']⟩ (h2e _ _ h1s) h2s hwf1 List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun _ h => by cases h)
    (fun X hX => by
      rcases lit_pos_neg_cases p with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · rcases List.mem_cons.mp hX with rfl | hX'
        · rw [← hp1]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))
        · obtain rfl := List.mem_singleton.mp hX'
          rw [← hp2]; exact List.mem_cons_self
      · rcases List.mem_cons.mp hX with rfl | hX'
        · rw [← hp2]; exact List.mem_cons_self
        · obtain rfl := List.mem_singleton.mp hX'
          rw [← hp1]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
    (fun _ h => by cases h)
  have hwf2 : posNegSeqWF env ⟨[L₂, .atom p], [B']⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hL2p, hL2e, hBp, hBe]
  obtain ⟨b4, j2, h4e, h4s, h4z⟩ := posNegBuf_push_pdecL b3 (.const false) B' p
    ⟨[L₂, .atom p], [B']⟩ ((h2e.trans h3e) _ _ h1s) ((h1e.trans (h2e.trans h3e)) _ _ hB)
    hwf2 List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun _ h => by cases h)
    (fun X hX => by
      obtain rfl := List.mem_singleton.mp hX
      exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ h => h)
  have hDp : isPosNegENDT D = true := by
    simp only [D, isPosNegENDT, Bool.and_eq_true]; exact ⟨hL1p, hL2p⟩
  have hDe : D.extVarsLt env.env.defs.length = true := by
    simp only [D, ENDTForm.extVarsLt, Bool.and_eq_true]; exact ⟨hL1e, hL2e⟩
  have hwfD : posNegSeqWF env ⟨[D, .atom p], [B']⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hDp, hDe, hBp, hBe]
  obtain ⟨b5, jD, h5e, h5s, h5z⟩ := posNegBuf_push_orL b4 L₁ L₂ ⟨[D, .atom p], [B']⟩
    (h4e _ _ h3s) h4s hwfD List.mem_cons_self
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hX'
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun _ h => h)
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hX'
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun _ h => h)
  refine ⟨b5, jD, h1e.trans (h2e.trans (h3e.trans (h4e.trans h5e))), h5s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    D, L₁, L₂, pdecLitForm, ENDTForm.size] at h1z h2z h3z h4z h5z
  omega

/-- **Lemma 6.4(3) (Das–Delkos 2025):** Given `A' ⊢ A'` in `b`, derives
`A' ⊢ (0 p̄ (0 ∨ A')) ∨ (0 p (0 ∨ B')), p` in 3 steps (`≤ 10 * (A'.size + B'.size) + 30` symbols). -/
theorem posNegBuf_lemma64_3 {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    {iA : Nat} (A' B' : ENDTForm n) (p : Lit n)
    (hA : b.seqAt iA = some ⟨[A'], [A']⟩)
    (hAp : isPosNegENDT A' = true) (hBp : isPosNegENDT B' = true)
    (hAe : A'.extVarsLt env.env.defs.length = true)
    (hBe : B'.extVarsLt env.env.defs.length = true) :
    let D := ENDTForm.or (pdecLitForm (.const false) (negLit p) A')
      (pdecLitForm (.const false) p B')
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨[A'], [D, .atom p]⟩ ∧
      b'.size ≤ b.size + 10 * (A'.size + B'.size) + 30 := by
  intro D
  let L₁ := pdecLitForm (.const false) (negLit p) A'
  let L₂ := pdecLitForm (.const false) p B'
  have hL1p : isPosNegENDT L₁ = true := isPosNegENDT_pdecLitForm (negLit p) rfl hAp
  have hL2p : isPosNegENDT L₂ = true := isPosNegENDT_pdecLitForm p rfl hBp
  have hL1e : L₁.extVarsLt env.env.defs.length = true := extVarsLt_pdecLitForm (negLit p) rfl hAe
  have hL2e : L₂.extVarsLt env.env.defs.length = true := extVarsLt_pdecLitForm p rfl hBe
  have hwfE : posNegSeqWF env ⟨[], [.atom (posLit p.var), .atom (negVarLit p.var)]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt]
  obtain ⟨b1, jE, h1e, h1s, h1z⟩ := posNegBuf_push_axEM b p.var _ hwfE List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have hwf1 : posNegSeqWF env ⟨[A'], [L₁, .atom p]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hAp, hAe, hL1p, hL1e]
  obtain ⟨b2, j1, h2e, h2s, h2z⟩ := posNegBuf_push_pdecR b1 (.const false) A' (negLit p)
    ⟨[A'], [L₁, .atom p]⟩ h1s (h1e _ _ hA) hwf1 List.mem_cons_self
    (fun _ h => by cases h)
    (fun Y hY => by
      rcases lit_pos_neg_cases p with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · rcases List.mem_cons.mp hY with rfl | hY'
        · rw [← hp1]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))
        · obtain rfl := List.mem_singleton.mp hY'
          rw [← hp2]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hY with rfl | hY'
        · rw [← hp2]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain rfl := List.mem_singleton.mp hY'
          rw [← hp1]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
    (fun _ h => h)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY
      exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hDp : isPosNegENDT D = true := by
    simp only [D, isPosNegENDT, Bool.and_eq_true]; exact ⟨hL1p, hL2p⟩
  have hDe : D.extVarsLt env.env.defs.length = true := by
    simp only [D, ENDTForm.extVarsLt, Bool.and_eq_true]; exact ⟨hL1e, hL2e⟩
  have hwfD : posNegSeqWF env ⟨[A'], [D, .atom p]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hAp, hAe, hDp, hDe]
  obtain ⟨b3, jD, h3e, h3s, h3z⟩ := posNegBuf_push_orR b2 L₁ L₂ ⟨[A'], [D, .atom p]⟩
    h2s hwfD List.mem_cons_self (fun _ h => h)
    (fun Y hY => by
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hY'
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine ⟨b3, jD, h1e.trans (h2e.trans h3e), h3s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    D, L₁, pdecLitForm, ENDTForm.size] at h1z h2z h3z
  omega

/-- **Lemma 6.4(4) (Das–Delkos 2025):** Given `B' ⊢ B'` in `b`, derives
`p, B' ⊢ (0 p̄ (0 ∨ A')) ∨ (0 p (0 ∨ B'))` in 3 steps (`≤ 10 * (A'.size + B'.size) + 30` symbols). -/
theorem posNegBuf_lemma64_4 {n : Nat} {env : PosNegENDTExtEnv n} (b : PosNegELNDTBuf n env)
    {iB : Nat} (A' B' : ENDTForm n) (p : Lit n)
    (hB : b.seqAt iB = some ⟨[B'], [B']⟩)
    (hAp : isPosNegENDT A' = true) (hBp : isPosNegENDT B' = true)
    (hAe : A'.extVarsLt env.env.defs.length = true)
    (hBe : B'.extVarsLt env.env.defs.length = true) :
    let D := ENDTForm.or (pdecLitForm (.const false) (negLit p) A')
      (pdecLitForm (.const false) p B')
    ∃ (b' : PosNegELNDTBuf n env) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some ⟨[.atom p, B'], [D]⟩ ∧
      b'.size ≤ b.size + 10 * (A'.size + B'.size) + 30 := by
  intro D
  let L₁ := pdecLitForm (.const false) (negLit p) A'
  let L₂ := pdecLitForm (.const false) p B'
  have hL1p : isPosNegENDT L₁ = true := isPosNegENDT_pdecLitForm (negLit p) rfl hAp
  have hL2p : isPosNegENDT L₂ = true := isPosNegENDT_pdecLitForm p rfl hBp
  have hL1e : L₁.extVarsLt env.env.defs.length = true := extVarsLt_pdecLitForm (negLit p) rfl hAe
  have hL2e : L₂.extVarsLt env.env.defs.length = true := extVarsLt_pdecLitForm p rfl hBe
  have hwfP : posNegSeqWF env ⟨[.atom p], [.atom p]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt]
  obtain ⟨b1, jP, h1e, h1s, h1z⟩ :=
    posNegBuf_push_axId b p _ hwfP List.mem_cons_self List.mem_cons_self
  have hwf2 : posNegSeqWF env ⟨[.atom p, B'], [L₂]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hBp, hBe, hL2p, hL2e]
  obtain ⟨b2, j2, h2e, h2s, h2z⟩ := posNegBuf_push_pdecR b1 (.const false) B' p
    ⟨[.atom p, B'], [L₂]⟩ h1s (h1e _ _ hB) hwf2 List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY
      exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun X hX => by
      obtain rfl := List.mem_singleton.mp hX
      exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY
      exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hDp : isPosNegENDT D = true := by
    simp only [D, isPosNegENDT, Bool.and_eq_true]; exact ⟨hL1p, hL2p⟩
  have hDe : D.extVarsLt env.env.defs.length = true := by
    simp only [D, ENDTForm.extVarsLt, Bool.and_eq_true]; exact ⟨hL1e, hL2e⟩
  have hwfD : posNegSeqWF env ⟨[.atom p, B'], [D]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hBp, hBe, hDp, hDe]
  obtain ⟨b3, jD, h3e, h3s, h3z⟩ := posNegBuf_push_orR b2 L₁ L₂ ⟨[.atom p, B'], [D]⟩
    h2s hwfD List.mem_cons_self (fun _ h => h)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY
      exact List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨b3, jD, h1e.trans (h2e.trans h3e), h3s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    D, L₂, pdecLitForm, ENDTForm.size] at h1z h2z h3z
  omega

/-- Helper: size of one element in a list is bounded by the list's size sum. -/
private theorem mem_size_le_sum {α : Type} (sz : α → Nat) {x : α} {xs : List α} (h : x ∈ xs) :
    sz x ≤ (xs.map sz).sum := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · omega
      · have := ih h'; omega

/-- Helper: simulating one `ELNDTStep.decL` in `PosNegELNDTBuf`. -/
private theorem posNegBuf_sim_decL {n : Nat} {env : ENDTExtEnv n}
    (b : PosNegELNDTBuf n (envToPosNeg env))
    (hExt : ∀ i < (envToPosNeg env).env.defs.length,
      ∃ idx, b.seqAt idx = some ⟨[.ext i], [.ext i]⟩)
    {j₁ j₂ : Nat} {S₁ S₂ S : BDKSeq (ENDTForm n)} (A B : ENDTForm n) (p : Lit n)
    (h1 : b.seqAt j₁ = some (seqToPosNeg env.defs.length S₁))
    (h2 : b.seqAt j₂ = some (seqToPosNeg env.defs.length S₂))
    (hmem : .ite A p B ∈ S.ant)
    (h1a : ∀ X ∈ S₁.ant, X ∈ A :: S.ant) (h1s : ∀ Y ∈ S₁.suc, Y ∈ .atom p :: S.suc)
    (h2a : ∀ X ∈ S₂.ant, X ∈ .atom p :: B :: S.ant) (h2s : ∀ Y ∈ S₂.suc, Y ∈ S.suc) :
    ∃ (b' : PosNegELNDTBuf n (envToPosNeg env)) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some (seqToPosNeg env.defs.length S) ∧
      b'.size ≤ b.size + 1500 * (S.size ENDTForm.size) ^ 2 := by
  let bound := env.defs.length
  let env' := envToPosNeg env
  let A' := toPosNeg bound A
  let B' := toPosNeg bound B
  let S' := seqToPosNeg bound S
  have hAp : isPosNegENDT A' = true := isPosNegENDT_toPosNeg bound A
  have hBp : isPosNegENDT B' = true := isPosNegENDT_toPosNeg bound B
  have hAe : A'.extVarsLt env'.env.defs.length = true := by
    simpa [env', envToPosNeg] using extVarsLt_toPosNeg bound A
  have hBe : B'.extVarsLt env'.env.defs.length = true := by
    simpa [env', envToPosNeg] using extVarsLt_toPosNeg bound B
  obtain ⟨b1, iA, h1e, h1id, h1z⟩ := posNegBuf_genId_of_extIds env'.env.defs.length (Nat.le_refl _)
    A'.size A' b (Nat.le_refl _) hExt hAp hAe
  obtain ⟨b2, iB, h2e, h2id, h2z⟩ := posNegBuf_genId_of_extIds env'.env.defs.length (Nat.le_refl _)
    B'.size B' b1 (Nat.le_refl _)
    (fun i hi => by obtain ⟨k, hk⟩ := hExt i hi; exact ⟨k, h1e _ _ hk⟩) hBp hBe
  obtain ⟨b3, iL1, h3e, h3s, h3z⟩ :=
    posNegBuf_lemma64_1 b2 A' B' p (h2e _ _ h1id) hAp hBp hAe hBe
  obtain ⟨b4, iL2, h4e, h4s, h4z⟩ :=
    posNegBuf_lemma64_2 b3 A' B' p (h3e _ _ h2id) hAp hBp hAe hBe
  have hwfS' : posNegSeqWF env' S' = true := posNegSeqWF_seqToPosNeg env S
  have hDmem : toPosNeg bound (.ite A p B) ∈ S'.ant := List.mem_map_of_mem hmem
  have hwfMid1 : posNegSeqWF env' ⟨S'.ant, .atom p :: S'.suc⟩ = true := by
    simp only [posNegSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_cons, isPosNegENDT,
      ENDTForm.extVarsLt, Bool.true_and] at hwfS' ⊢
    exact hwfS'
  have hwfMid2 : posNegSeqWF env' ⟨.atom p :: S'.ant, S'.suc⟩ = true := by
    simp only [posNegSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_cons, isPosNegENDT,
      ENDTForm.extVarsLt, Bool.true_and] at hwfS' ⊢
    exact hwfS'
  obtain ⟨b5, iM1, h5e, h5s, h5z⟩ := posNegBuf_push_cut b4 A' ⟨S'.ant, .atom p :: S'.suc⟩
    (h4e _ _ h3s) ((h1e.trans (h2e.trans (h3e.trans h4e))) _ _ h1) hAp hAe hwfMid1
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact hDmem)
    (fun Y hY => by
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hY'
        exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun X hX => by
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
      rcases List.mem_cons.mp (h1a U hU) with rfl | hUa
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hUa))
    (fun Y hY => by
      obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
      rcases List.mem_cons.mp (h1s V hV) with rfl | hVs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hVs))
  obtain ⟨b6, iM2, h6e, h6s, h6z⟩ := posNegBuf_push_cut b5 B' ⟨.atom p :: S'.ant, S'.suc⟩
    (h5e _ _ h4s) ((h1e.trans (h2e.trans (h3e.trans (h4e.trans h5e)))) _ _ h2) hBp hBe hwfMid2
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_of_mem _ hDmem
      · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun X hX => by
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
      rcases List.mem_cons.mp (h2a U hU) with rfl | hU'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hU' with rfl | hUa
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hUa)))
    (fun Y hY => by
      obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY; exact List.mem_map_of_mem (h2s V hV))
  obtain ⟨b7, iF, h7e, h7s, h7z⟩ := posNegBuf_push_cut b6 (.atom p) S'
    (h6e _ _ h5s) h6s rfl rfl hwfS'
    (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
  refine ⟨b7, iF, h1e.trans (h2e.trans (h3e.trans (h4e.trans (h5e.trans (h6e.trans h7e))))),
    h7s, ?_⟩
  have hAB : A.size + B.size + 1 ≤ S.size ENDTForm.size := by
    have hm := mem_size_le_sum ENDTForm.size hmem
    simp only [BDKSeq.size, ENDTForm.size] at hm ⊢; omega
  have hA'sz := size_toPosNeg bound A
  have hB'sz := size_toPosNeg bound B
  have hS'sz := size_seqToPosNeg bound S
  have hSpos : 1 ≤ S.size ENDTForm.size := by simp only [BDKSeq.size]; omega
  dsimp only [A', B', S', bound] at h1z h2z h3z h4z h5z h6z h7z hA'sz hB'sz hS'sz
  have h5' : b5.size = b4.size + (seqToPosNeg env.defs.length S).size ENDTForm.size + 1 := by
    simp only [BDKSeq.size, List.map_cons, List.sum_cons, ENDTForm.size] at h5z ⊢; omega
  have h6' : b6.size = b5.size + (seqToPosNeg env.defs.length S).size ENDTForm.size + 1 := by
    simp only [BDKSeq.size, List.map_cons, List.sum_cons, ENDTForm.size] at h6z ⊢; omega
  nlinarith only [h1z, h2z, h3z, h4z, h5', h6', h7z, hAB, hA'sz, hB'sz, hS'sz, hSpos]

/-- Helper: simulating one `ELNDTStep.decR` in `PosNegELNDTBuf`. -/
private theorem posNegBuf_sim_decR {n : Nat} {env : ENDTExtEnv n}
    (b : PosNegELNDTBuf n (envToPosNeg env))
    (hExt : ∀ i < (envToPosNeg env).env.defs.length,
      ∃ idx, b.seqAt idx = some ⟨[.ext i], [.ext i]⟩)
    {j₁ j₂ : Nat} {S₁ S₂ S : BDKSeq (ENDTForm n)} (A B : ENDTForm n) (p : Lit n)
    (h1 : b.seqAt j₁ = some (seqToPosNeg env.defs.length S₁))
    (h2 : b.seqAt j₂ = some (seqToPosNeg env.defs.length S₂))
    (hmem : .ite A p B ∈ S.suc)
    (h1a : ∀ X ∈ S₁.ant, X ∈ S.ant) (h1s : ∀ Y ∈ S₁.suc, Y ∈ A :: .atom p :: S.suc)
    (h2a : ∀ X ∈ S₂.ant, X ∈ .atom p :: S.ant) (h2s : ∀ Y ∈ S₂.suc, Y ∈ B :: S.suc) :
    ∃ (b' : PosNegELNDTBuf n (envToPosNeg env)) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some (seqToPosNeg env.defs.length S) ∧
      b'.size ≤ b.size + 1500 * (S.size ENDTForm.size) ^ 2 := by
  let bound := env.defs.length
  let env' := envToPosNeg env
  let A' := toPosNeg bound A
  let B' := toPosNeg bound B
  let S' := seqToPosNeg bound S
  have hAp : isPosNegENDT A' = true := isPosNegENDT_toPosNeg bound A
  have hBp : isPosNegENDT B' = true := isPosNegENDT_toPosNeg bound B
  have hAe : A'.extVarsLt env'.env.defs.length = true := by
    simpa [env', envToPosNeg] using extVarsLt_toPosNeg bound A
  have hBe : B'.extVarsLt env'.env.defs.length = true := by
    simpa [env', envToPosNeg] using extVarsLt_toPosNeg bound B
  obtain ⟨b1, iA, h1e, h1id, h1z⟩ := posNegBuf_genId_of_extIds env'.env.defs.length (Nat.le_refl _)
    A'.size A' b (Nat.le_refl _) hExt hAp hAe
  obtain ⟨b2, iB, h2e, h2id, h2z⟩ := posNegBuf_genId_of_extIds env'.env.defs.length (Nat.le_refl _)
    B'.size B' b1 (Nat.le_refl _)
    (fun i hi => by obtain ⟨k, hk⟩ := hExt i hi; exact ⟨k, h1e _ _ hk⟩) hBp hBe
  obtain ⟨b3, iL3, h3e, h3s, h3z⟩ :=
    posNegBuf_lemma64_3 b2 A' B' p (h2e _ _ h1id) hAp hBp hAe hBe
  obtain ⟨b4, iL4, h4e, h4s, h4z⟩ :=
    posNegBuf_lemma64_4 b3 A' B' p (h3e _ _ h2id) hAp hBp hAe hBe
  have hwfS' : posNegSeqWF env' S' = true := posNegSeqWF_seqToPosNeg env S
  have hDmem : toPosNeg bound (.ite A p B) ∈ S'.suc := List.mem_map_of_mem hmem
  have hwfMid1 : posNegSeqWF env' ⟨S'.ant, .atom p :: S'.suc⟩ = true := by
    simp only [posNegSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_cons, isPosNegENDT,
      ENDTForm.extVarsLt, Bool.true_and] at hwfS' ⊢
    exact hwfS'
  have hwfMid2 : posNegSeqWF env' ⟨.atom p :: S'.ant, S'.suc⟩ = true := by
    simp only [posNegSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_cons, isPosNegENDT,
      ENDTForm.extVarsLt, Bool.true_and] at hwfS' ⊢
    exact hwfS'
  obtain ⟨b5, iM1, h5e, h5s, h5z⟩ := posNegBuf_push_cut b4 A' ⟨S'.ant, .atom p :: S'.suc⟩
    ((h1e.trans (h2e.trans (h3e.trans h4e))) _ _ h1) (h4e _ _ h3s) hAp hAe hwfMid1
    (fun X hX => by
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX; exact List.mem_map_of_mem (h1a U hU))
    (fun Y hY => by
      obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
      rcases List.mem_cons.mp (h1s V hV) with rfl | hV'
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hV' with rfl | hVs
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hVs)))
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact List.mem_cons_of_mem _ hDmem
      · obtain rfl := List.mem_singleton.mp hY'; exact List.mem_cons_self)
  obtain ⟨b6, iM2, h6e, h6s, h6z⟩ := posNegBuf_push_cut b5 B' ⟨.atom p :: S'.ant, S'.suc⟩
    ((h1e.trans (h2e.trans (h3e.trans (h4e.trans h5e)))) _ _ h2) (h5e _ _ h4s) hBp hBe hwfMid2
    (fun X hX => by
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
      rcases List.mem_cons.mp (h2a U hU) with rfl | hUa
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hUa))
    (fun Y hY => by
      obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
      rcases List.mem_cons.mp (h2s V hV) with rfl | hVs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hVs))
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact hDmem)
  obtain ⟨b7, iF, h7e, h7s, h7z⟩ := posNegBuf_push_cut b6 (.atom p) S'
    (h6e _ _ h5s) h6s rfl rfl hwfS'
    (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
  refine ⟨b7, iF, h1e.trans (h2e.trans (h3e.trans (h4e.trans (h5e.trans (h6e.trans h7e))))),
    h7s, ?_⟩
  have hAB : A.size + B.size + 1 ≤ S.size ENDTForm.size := by
    have hm := mem_size_le_sum ENDTForm.size hmem
    simp only [BDKSeq.size, ENDTForm.size] at hm ⊢; omega
  have hA'sz := size_toPosNeg bound A
  have hB'sz := size_toPosNeg bound B
  have hS'sz := size_seqToPosNeg bound S
  have hSpos : 1 ≤ S.size ENDTForm.size := by simp only [BDKSeq.size]; omega
  dsimp only [A', B', S', bound] at h1z h2z h3z h4z h5z h6z h7z hA'sz hB'sz hS'sz
  have h5' : b5.size = b4.size + (seqToPosNeg env.defs.length S).size ENDTForm.size + 1 := by
    simp only [BDKSeq.size, List.map_cons, List.sum_cons, ENDTForm.size] at h5z ⊢; omega
  have h6' : b6.size = b5.size + (seqToPosNeg env.defs.length S).size ENDTForm.size + 1 := by
    simp only [BDKSeq.size, List.map_cons, List.sum_cons, ENDTForm.size] at h6z ⊢; omega
  nlinarith only [h1z, h2z, h3z, h4z, h5', h6', h7z, hAB, hA'sz, hB'sz, hS'sz, hSpos]

/-- Helper bounding a single `seqToPosNeg` sequent size by `1500 * S.size ^ 2`. -/
private theorem seqToPosNeg_size_le_quad {n : Nat} (bound : Nat) (S : BDKSeq (ENDTForm n)) :
    (seqToPosNeg bound S).size ENDTForm.size ≤ 1500 * (S.size ENDTForm.size) ^ 2 := by
  have h1 : 1 ≤ S.size ENDTForm.size := by simp only [BDKSeq.size]; omega
  have h2 := size_seqToPosNeg bound S
  nlinarith only [h1, h2]

/-- Helper translating a single valid `ELNDTStep` into a `PosNegELNDTBuf`, preserving all prior
translated sequents and adding at most `1500 * (s.sequent.size ENDTForm.size) ^ 2` symbols. -/
private theorem posNegBuf_sim_step {n : Nat} {env : ENDTExtEnv n}
    (prev : List (BDKSeq (ENDTForm n))) (b : PosNegELNDTBuf n (envToPosNeg env))
    (hExt : ∀ i < (envToPosNeg env).env.defs.length,
      ∃ idx, b.seqAt idx = some ⟨[.ext i], [.ext i]⟩)
    (hprev : ∀ (j : Nat) S, prev[j]? = some S →
      ∃ idx, b.seqAt idx = some (seqToPosNeg env.defs.length S))
    (s : ELNDTStep n) (hv : s.isValid env prev = true) :
    ∃ (b' : PosNegELNDTBuf n (envToPosNeg env)) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some (seqToPosNeg env.defs.length s.sequent) ∧
      b'.size ≤ b.size + 1500 * (s.sequent.size ENDTForm.size) ^ 2 := by
  let bound := env.defs.length
  let env' := envToPosNeg env
  have h1step : ∀ S : BDKSeq (ENDTForm n),
      (seqToPosNeg bound S).size ENDTForm.size ≤ 1500 * (S.size ENDTForm.size) ^ 2 :=
    seqToPosNeg_size_le_quad bound
  cases s with
  | axId p S =>
      simp only [ELNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨b1, idx, he, hs, hz⟩ := posNegBuf_push_axId b p (seqToPosNeg bound S)
        (posNegSeqWF_seqToPosNeg env S) (List.mem_map_of_mem hv.1) (List.mem_map_of_mem hv.2)
      exact ⟨b1, idx, he, hs, by have := h1step S; dsimp only [ELNDTStep.sequent]; omega⟩
  | axEM p S =>
      simp only [ELNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hmem1 : .atom (posLit p.var) ∈ (seqToPosNeg bound S).suc := by
        rcases lit_pos_neg_cases p with ⟨hp1, _⟩ | ⟨_, hp2⟩
        · rw [← hp1]; exact List.mem_map_of_mem hv.1
        · rw [← hp2]; exact List.mem_map_of_mem hv.2
      have hmem2 : .atom (negVarLit p.var) ∈ (seqToPosNeg bound S).suc := by
        rcases lit_pos_neg_cases p with ⟨_, hp2⟩ | ⟨hp1, _⟩
        · rw [← hp2]; exact List.mem_map_of_mem hv.2
        · rw [← hp1]; exact List.mem_map_of_mem hv.1
      obtain ⟨b1, idx, he, hs, hz⟩ := posNegBuf_push_axEM b p.var (seqToPosNeg bound S)
        (posNegSeqWF_seqToPosNeg env S) hmem1 hmem2
      exact ⟨b1, idx, he, hs, by have := h1step S; dsimp only [ELNDTStep.sequent]; omega⟩
  | axContra p S =>
      simp only [ELNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hmem1 : .atom (posLit p.var) ∈ (seqToPosNeg bound S).ant := by
        rcases lit_pos_neg_cases p with ⟨hp1, _⟩ | ⟨_, hp2⟩
        · rw [← hp1]; exact List.mem_map_of_mem hv.1
        · rw [← hp2]; exact List.mem_map_of_mem hv.2
      have hmem2 : .atom (negVarLit p.var) ∈ (seqToPosNeg bound S).ant := by
        rcases lit_pos_neg_cases p with ⟨_, hp2⟩ | ⟨hp1, _⟩
        · rw [← hp2]; exact List.mem_map_of_mem hv.2
        · rw [← hp1]; exact List.mem_map_of_mem hv.1
      obtain ⟨b1, idx, he, hs, hz⟩ := posNegBuf_push_axContra b p.var (seqToPosNeg bound S)
        (posNegSeqWF_seqToPosNeg env S) hmem1 hmem2
      exact ⟨b1, idx, he, hs, by have := h1step S; dsimp only [ELNDTStep.sequent]; omega⟩
  | axFalse S =>
      simp only [ELNDTStep.isValid, decide_eq_true_eq] at hv
      obtain ⟨b1, idx, he, hs, hz⟩ := posNegBuf_push_axFalse b (seqToPosNeg bound S)
        (posNegSeqWF_seqToPosNeg env S) (List.mem_map_of_mem hv)
      exact ⟨b1, idx, he, hs, by have := h1step S; dsimp only [ELNDTStep.sequent]; omega⟩
  | axTrue S =>
      simp only [ELNDTStep.isValid, decide_eq_true_eq] at hv
      obtain ⟨b1, idx, he, hs, hz⟩ := posNegBuf_push_axTrue b (seqToPosNeg bound S)
        (posNegSeqWF_seqToPosNeg env S) (List.mem_map_of_mem hv)
      exact ⟨b1, idx, he, hs, by have := h1step S; dsimp only [ELNDTStep.sequent]; omega⟩
  | struct i S =>
      dsimp only [ELNDTStep.isValid] at hv
      cases h1 : prev[i]? with | none => simp [h1] at hv | some S₁ =>
      simp only [h1, Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      obtain ⟨j1, hj1⟩ := hprev i S₁ h1
      obtain ⟨b1, idx, he, hs, hz⟩ := posNegBuf_push_struct b (seqToPosNeg bound S) hj1
        (posNegSeqWF_seqToPosNeg env S)
        (fun X hX => by
          obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX; exact List.mem_map_of_mem (hv.1 U hU))
        (fun Y hY => by
          obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY; exact List.mem_map_of_mem (hv.2 V hV))
      exact ⟨b1, idx, he, hs, by have := h1step S; dsimp only [ELNDTStep.sequent]; omega⟩
  | cut i₁ i₂ A S =>
      dsimp only [ELNDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => simp [h1] at hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv | some S₂ =>
      simp only [h1, h2, Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      obtain ⟨j1, hj1⟩ := hprev i₁ S₁ h1
      obtain ⟨j2, hj2⟩ := hprev i₂ S₂ h2
      by_cases hmem : A ∈ S₁.suc
      · obtain ⟨b1, idx, he, hs, hz⟩ := posNegBuf_push_cut b (toPosNeg bound A)
          (seqToPosNeg bound S) hj1 hj2 (isPosNegENDT_toPosNeg bound A)
          (by simpa [env', envToPosNeg] using extVarsLt_toPosNeg bound A)
          (posNegSeqWF_seqToPosNeg env S)
          (fun X hX => by
            obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
            exact List.mem_map_of_mem (hv.1.1.1 U hU))
          (fun Y hY => by
            obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
            rcases List.mem_cons.mp (hv.1.1.2 V hV) with rfl | hVs
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hVs))
          (fun X hX => by
            obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
            rcases List.mem_cons.mp (hv.1.2 U hU) with rfl | hUa
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hUa))
          (fun Y hY => by
            obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY; exact List.mem_map_of_mem (hv.2 V hV))
        exact ⟨b1, idx, he, hs, by have := h1step S; dsimp only [ELNDTStep.sequent]; omega⟩
      · obtain ⟨b1, idx, he, hs, hz⟩ := posNegBuf_push_struct b (seqToPosNeg bound S) hj1
          (posNegSeqWF_seqToPosNeg env S)
          (fun X hX => by
            obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
            exact List.mem_map_of_mem (hv.1.1.1 U hU))
          (fun Y hY => by
            obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
            rcases List.mem_cons.mp (hv.1.1.2 V hV) with rfl | hVs
            · exact absurd hV hmem
            · exact List.mem_map_of_mem hVs)
        exact ⟨b1, idx, he, hs, by have := h1step S; dsimp only [ELNDTStep.sequent]; omega⟩
  | decL i₁ i₂ A B p S =>
      dsimp only [ELNDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => simp [h1] at hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv | some S₂ =>
      simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      obtain ⟨j1, hj1⟩ := hprev i₁ S₁ h1
      obtain ⟨j2, hj2⟩ := hprev i₂ S₂ h2
      exact posNegBuf_sim_decL b hExt A B p hj1 hj2 hv.1.1.1.1 hv.1.1.1.2 hv.1.1.2 hv.1.2 hv.2
  | decR i₁ i₂ A B p S =>
      dsimp only [ELNDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => simp [h1] at hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv | some S₂ =>
      simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      obtain ⟨j1, hj1⟩ := hprev i₁ S₁ h1
      obtain ⟨j2, hj2⟩ := hprev i₂ S₂ h2
      exact posNegBuf_sim_decR b hExt A B p hj1 hj2 hv.1.1.1.1 hv.1.1.1.2 hv.1.1.2 hv.1.2 hv.2
  | orL i₁ i₂ A B S =>
      dsimp only [ELNDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => simp [h1] at hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv | some S₂ =>
      simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      obtain ⟨j1, hj1⟩ := hprev i₁ S₁ h1
      obtain ⟨j2, hj2⟩ := hprev i₂ S₂ h2
      obtain ⟨b1, idx, he, hs, hz⟩ := posNegBuf_push_orL b (toPosNeg bound A) (toPosNeg bound B)
        (seqToPosNeg bound S) hj1 hj2 (posNegSeqWF_seqToPosNeg env S)
        (List.mem_map_of_mem hv.1.1.1.1)
        (fun X hX => by
          obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
          rcases List.mem_cons.mp (hv.1.1.1.2 U hU) with rfl | hUa
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hUa))
        (fun Y hY => by
          obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY; exact List.mem_map_of_mem (hv.1.1.2 V hV))
        (fun X hX => by
          obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
          rcases List.mem_cons.mp (hv.1.2 U hU) with rfl | hUa
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hUa))
        (fun Y hY => by
          obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY; exact List.mem_map_of_mem (hv.2 V hV))
      exact ⟨b1, idx, he, hs, by have := h1step S; dsimp only [ELNDTStep.sequent]; omega⟩
  | orR i A B S =>
      dsimp only [ELNDTStep.isValid] at hv
      cases h1 : prev[i]? with | none => simp [h1] at hv | some S₁ =>
      simp only [h1, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      obtain ⟨j1, hj1⟩ := hprev i S₁ h1
      obtain ⟨b1, idx, he, hs, hz⟩ := posNegBuf_push_orR b (toPosNeg bound A) (toPosNeg bound B)
        (seqToPosNeg bound S) hj1 (posNegSeqWF_seqToPosNeg env S) (List.mem_map_of_mem hv.1.1)
        (fun X hX => by
          obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX; exact List.mem_map_of_mem (hv.1.2 U hU))
        (fun Y hY => by
          obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
          rcases List.mem_cons.mp (hv.2 V hV) with rfl | hV'
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hV' with rfl | hVs
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hVs)))
      exact ⟨b1, idx, he, hs, by have := h1step S; dsimp only [ELNDTStep.sequent]; omega⟩
  | extL k i S =>
      dsimp only [ELNDTStep.isValid] at hv
      cases h1 : prev[k]? with | none => simp [h1] at hv | some S₁ =>
      cases hd : env.defs[i]? with | none => simp [h1, hd] at hv | some A =>
      simp only [h1, hd, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      obtain ⟨j1, hj1⟩ := hprev k S₁ h1
      have hilt : i < bound := (List.getElem?_eq_some_iff.mp hd).1
      have hd' : env'.env.defs[i]? = some (toPosNeg bound A) := by
        dsimp only [env', envToPosNeg]; rw [List.getElem?_map, hd]; rfl
      have hmem' : .ext i ∈ (seqToPosNeg bound S).ant := by
        have hm := List.mem_map_of_mem (f := toPosNeg bound) hv.1.1
        simpa [seqToPosNeg, toPosNeg, hilt] using hm
      obtain ⟨b1, idx, he, hs, hz⟩ := posNegBuf_push_extL b (seqToPosNeg bound S) hj1 hd'
        (posNegSeqWF_seqToPosNeg env S) hmem'
        (fun X hX => by
          obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
          rcases List.mem_cons.mp (hv.1.2 U hU) with rfl | hUa
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hUa))
        (fun Y hY => by
          obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY; exact List.mem_map_of_mem (hv.2 V hV))
      exact ⟨b1, idx, he, hs, by have := h1step S; dsimp only [ELNDTStep.sequent]; omega⟩
  | extR k i S =>
      dsimp only [ELNDTStep.isValid] at hv
      cases h1 : prev[k]? with | none => simp [h1] at hv | some S₁ =>
      cases hd : env.defs[i]? with | none => simp [h1, hd] at hv | some A =>
      simp only [h1, hd, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      obtain ⟨j1, hj1⟩ := hprev k S₁ h1
      have hilt : i < bound := (List.getElem?_eq_some_iff.mp hd).1
      have hd' : env'.env.defs[i]? = some (toPosNeg bound A) := by
        dsimp only [env', envToPosNeg]; rw [List.getElem?_map, hd]; rfl
      have hmem' : .ext i ∈ (seqToPosNeg bound S).suc := by
        have hm := List.mem_map_of_mem (f := toPosNeg bound) hv.1.1
        simpa [seqToPosNeg, toPosNeg, hilt] using hm
      obtain ⟨b1, idx, he, hs, hz⟩ := posNegBuf_push_extR b (seqToPosNeg bound S) hj1 hd'
        (posNegSeqWF_seqToPosNeg env S) hmem'
        (fun X hX => by
          obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX; exact List.mem_map_of_mem (hv.1.2 U hU))
        (fun Y hY => by
          obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
          rcases List.mem_cons.mp (hv.2 V hV) with rfl | hVs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hVs))
      exact ⟨b1, idx, he, hs, by have := h1step S; dsimp only [ELNDTStep.sequent]; omega⟩

/-- **Theorem 6.3 (Das–Delkos 2025 — Positive Normal Form of `eLNDT` Proofs):**
Every live `BDK20ExtendedBPCore.ELNDTProof goal` compiles into a `PosNegELNDTProof` of
`seqToPosNeg π.env.defs.length goal` over `envToPosNeg π.env` of quadratic size
`≤ 2000 * π.size ^ 2`. -/
theorem posNegELNDT_thm63 {n : Nat} {goal : BDKSeq (ENDTForm n)} (π : ELNDTProof goal) :
    ∃ (P : PosNegELNDTProof (seqToPosNeg π.env.defs.length goal)),
      P.env = envToPosNeg π.env ∧ P.size ≤ 2000 * π.size ^ 2 := by
  let bound := π.env.defs.length
  let env' := envToPosNeg π.env
  obtain ⟨b0, hExt0, hsz0⟩ := posNegBuf_allExtId env'
  have hwalk : ∀ (prev : List (BDKSeq (ENDTForm n))) (ss : List (ELNDTStep n))
      (b : PosNegELNDTBuf n env'),
      (∀ i < env'.env.defs.length, ∃ idx, b.seqAt idx = some ⟨[.ext i], [.ext i]⟩) →
      (∀ (j : Nat) S, prev[j]? = some S → ∃ idx, b.seqAt idx = some (seqToPosNeg bound S)) →
      elndtStepsValid π.env prev ss = true →
      ∃ b' : PosNegELNDTBuf n env',
        b.Extends b' ∧
        (∀ (j : Nat) S, getElem? (prev ++ ss.map ELNDTStep.sequent) j = some S →
          ∃ idx, b'.seqAt idx = some (seqToPosNeg bound S)) ∧
        b'.size ≤ b.size + 1500 * ((ss.map (fun s => s.sequent.size ENDTForm.size)).sum) ^ 2 := by
    intro prev ss
    induction ss generalizing prev with
    | nil =>
        intro b _ hprev _
        exact ⟨b, PosNegELNDTBuf.Extends.refl b, by simpa using hprev, by simp⟩
    | cons s rest ih =>
        intro b hExt hprev hv
        simp only [elndtStepsValid, Bool.and_eq_true] at hv
        obtain ⟨b1, jS, h1e, h1s, h1z⟩ := posNegBuf_sim_step prev b hExt hprev s hv.1
        have hExt1 : ∀ i < env'.env.defs.length,
            ∃ idx, b1.seqAt idx = some ⟨[.ext i], [.ext i]⟩ :=
          fun i hi => by obtain ⟨k, hk⟩ := hExt i hi; exact ⟨k, h1e _ _ hk⟩
        have hprev1 : ∀ (j : Nat) S, getElem? (prev ++ [s.sequent]) j = some S →
            ∃ idx, b1.seqAt idx = some (seqToPosNeg bound S) := by
          intro j S hj
          by_cases hlt : j < prev.length
          · rw [List.getElem?_append_left hlt] at hj
            obtain ⟨idx, hidx⟩ := hprev j S hj
            exact ⟨idx, h1e _ _ hidx⟩
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hj
            cases hk : j - prev.length with
            | zero => simp [hk] at hj; subst hj; exact ⟨jS, h1s⟩
            | succ _ => simp [hk] at hj
        obtain ⟨b2, h2e, h2p, h2z⟩ := ih (prev ++ [s.sequent]) b1 hExt1 hprev1 hv.2
        refine ⟨b2, h1e.trans h2e, ?_, ?_⟩
        · simpa [List.append_assoc] using h2p
        · simp only [List.map_cons, List.sum_cons]
          set a := s.sequent.size ENDTForm.size
          set c := (rest.map (fun t => t.sequent.size ENDTForm.size)).sum
          have hsq : a ^ 2 + c ^ 2 ≤ (a + c) ^ 2 := by
            have hring : (a + c) ^ 2 = a ^ 2 + 2 * a * c + c ^ 2 := by ring
            omega
          omega
  obtain ⟨b1, _, h1p, h1z⟩ := hwalk [] π.steps b0 hExt0 (fun _ _ h => by simp at h) π.valid
  have hlast : getElem? ([] ++ π.steps.map ELNDTStep.sequent) (π.steps.length - 1) = some goal := by
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt : π.steps.length - 1 < (π.steps.map ELNDTStep.sequent).length := by simp; omega
    simp only [List.nil_append, List.getElem?_eq_getElem hlt, List.getElem_map]
    rw [← List.getLast_eq_getElem π.nonempty, π.last_eq]
  obtain ⟨idxG, hidxG⟩ := h1p (π.steps.length - 1) goal hlast
  have hwfG := posNegSeqWF_seqToPosNeg π.env goal
  refine ⟨b1.toProof hidxG hwfG, rfl, ?_⟩
  rw [b1.toProof_size hidxG hwfG]
  have hEnvSz := size_envToPosNeg π.env
  have hGoalMem : goal.size ENDTForm.size ≤
      (π.steps.map (fun s => s.sequent.size ENDTForm.size)).sum := by
    have hmem : π.steps.getLast π.nonempty ∈ π.steps := List.getLast_mem π.nonempty
    have h := mem_size_le_sum (fun s : ELNDTStep n => s.sequent.size ENDTForm.size) hmem
    rwa [π.last_eq] at h
  have hGoalPos : 1 ≤ goal.size ENDTForm.size := by simp only [BDKSeq.size]; omega
  have hGoal' := size_seqToPosNeg bound goal
  have hPiDef : π.size = π.env.size +
      (π.steps.map (fun s => s.sequent.size ENDTForm.size)).sum := rfl
  nlinarith only [hsz0, h1z, hEnvSz, hGoalMem, hGoalPos, hGoal', hPiDef]

/-! ### Corollary 6.5 (`posNegBuf_cor65_equiv` & `posNegELNDT_cor65`) -/

/-- Truth conditions `Proposition 3.21(1)–(4)` inside `PosNegELNDTBuf` for positive decisions
`pdecForm A v B`. -/
private theorem posNegBuf_prop321_all {n : Nat} {env : PosNegENDTExtEnv n}
    (b : PosNegELNDTBuf n env) {iA iB : Nat} (A B : ENDTForm n) (v : Fin n)
    (hA : b.seqAt iA = some ⟨[A], [A]⟩) (hB : b.seqAt iB = some ⟨[B], [B]⟩)
    (hAp : isPosNegENDT A = true) (hBp : isPosNegENDT B = true)
    (hAe : A.extVarsLt env.env.defs.length = true)
    (hBe : B.extVarsLt env.env.defs.length = true) :
    let P := pdecForm A v B
    ∃ (b' : PosNegELNDTBuf n env) (j1 j2 j3 j4 : Nat),
      b.Extends b' ∧
      b'.seqAt j1 = some ⟨[P], [A, .atom (posLit v)]⟩ ∧
      b'.seqAt j2 = some ⟨[P], [.or A B]⟩ ∧
      b'.seqAt j3 = some ⟨[A], [P]⟩ ∧
      b'.seqAt j4 = some ⟨[.atom (posLit v), B], [P]⟩ ∧
      b'.size ≤ b.size + 40 * (A.size + B.size + 1) := by
  intro P
  have hPp : isPosNegENDT P = true := isPosNegENDT_pdecLitForm (posLit v) hAp hBp
  have hPe : P.extVarsLt env.env.defs.length = true := extVarsLt_pdecLitForm (posLit v) hAe hBe
  have hwfV : posNegSeqWF env ⟨[.atom (posLit v)], [.atom (posLit v)]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt]
  obtain ⟨b1, iV, h1e, h1s, h1z⟩ :=
    posNegBuf_push_axId b (posLit v) _ hwfV List.mem_cons_self List.mem_cons_self
  have hwf1 : posNegSeqWF env ⟨[P], [A, .atom (posLit v)]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hPp, hPe, hAp, hAe]
  obtain ⟨b2, j1, h2e, h2s, h2z⟩ := posNegBuf_push_pdecL b1 A B (posLit v)
    ⟨[P], [A, .atom (posLit v)]⟩ (h1e _ _ hA) h1s hwf1 List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY
      exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hwf2a : posNegSeqWF env ⟨[P], [A, B]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, hPp, hPe, hAp, hAe, hBp, hBe]
  obtain ⟨b3, j2a, h3e, h3s, h3z⟩ := posNegBuf_push_pdecL b2 A B (posLit v) ⟨[P], [A, B]⟩
    ((h1e.trans h2e) _ _ hA) ((h1e.trans h2e) _ _ hB) hwf2a List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun X hX => by
      obtain rfl := List.mem_singleton.mp hX
      exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY
      exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hwf2 : posNegSeqWF env ⟨[P], [.or A B]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt,
      hPp, hPe, hAp, hAe, hBp, hBe]
  obtain ⟨b4, j2, h4e, h4s, h4z⟩ := posNegBuf_push_orR b3 A B ⟨[P], [.or A B]⟩
    h3s hwf2 List.mem_cons_self (fun _ h => h)
    (fun Y hY => by
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hY'
        exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hwf3 : posNegSeqWF env ⟨[A], [P]⟩ = true := posNegSeqWF_pair hAp hPp hAe hPe
  obtain ⟨b5, j3, h5e, h5s, h5z⟩ := posNegBuf_push_pdecR b4 A B (posLit v) ⟨[A], [P]⟩
    ((h1e.trans (h2e.trans (h3e.trans h4e))) _ _ hA)
    ((h1e.trans (h2e.trans (h3e.trans h4e))) _ _ hA) hwf3 List.mem_cons_self
    (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  have hwf4 : posNegSeqWF env ⟨[.atom (posLit v), B], [P]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hBp, hBe, hPp, hPe]
  obtain ⟨b6, j4, h6e, h6s, h6z⟩ := posNegBuf_push_pdecR b5 A B (posLit v)
    ⟨[.atom (posLit v), B], [P]⟩
    ((h2e.trans (h3e.trans (h4e.trans h5e))) _ _ h1s)
    ((h1e.trans (h2e.trans (h3e.trans (h4e.trans h5e)))) _ _ hB) hwf4 List.mem_cons_self
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY
      exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun X hX => by
      obtain rfl := List.mem_singleton.mp hX
      exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun Y hY => by
      obtain rfl := List.mem_singleton.mp hY
      exact List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨b6, j1, j2, j3, j4,
    h1e.trans (h2e.trans (h3e.trans (h4e.trans (h5e.trans h6e)))),
    (h3e.trans (h4e.trans (h5e.trans h6e))) _ _ h2s,
    (h5e.trans h6e) _ _ h4s, h6e _ _ h5s, h6s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    P, pdecForm, ENDTForm.size] at h1z h2z h3z h4z h5z h6z
  omega

/-- Helper deriving the `P ⊢ P⁻` direction of `Corollary 6.5` from `Proposition 3.21` and
`Lemma 6.4(3)–(4)` via 5 cuts. -/
private theorem posNegBuf_cor65_pdec_fwd {n : Nat} {env : PosNegENDTExtEnv n} (bound : Nat)
    (b : PosNegELNDTBuf n env) (X Y : ENDTForm n) (v : Fin n)
    {iXf iOf j62 j63 jL3 jL4 : Nat}
    (hXf : b.seqAt iXf = some ⟨[X], [toPosNeg bound X]⟩)
    (hOf : b.seqAt iOf = some ⟨[.or X Y], [.or (toPosNeg bound X) (toPosNeg bound Y)]⟩)
    (h62 : b.seqAt j62 = some ⟨[pdecForm X v Y], [X, .atom (posLit v)]⟩)
    (h63 : b.seqAt j63 = some ⟨[pdecForm X v Y], [.or X Y]⟩)
    (hL3 : b.seqAt jL3 = some ⟨[toPosNeg bound X], [toPosNeg bound (pdecForm X v Y), .atom (posLit v)]⟩)
    (hL4 : b.seqAt jL4 = some ⟨[.atom (posLit v), .or (toPosNeg bound X) (toPosNeg bound Y)],
      [toPosNeg bound (pdecForm X v Y)]⟩)
    (hXpn : isPosNegENDT X = true) (hOpn : isPosNegENDT (.or X Y) = true)
    (hX'pn : isPosNegENDT (toPosNeg bound X) = true)
    (hO'pn : isPosNegENDT (.or (toPosNeg bound X) (toPosNeg bound Y)) = true)
    (hPpn : isPosNegENDT (pdecForm X v Y) = true)
    (hP'pn : isPosNegENDT (toPosNeg bound (pdecForm X v Y)) = true)
    (hXe : X.extVarsLt env.env.defs.length = true)
    (hOe : (ENDTForm.or X Y).extVarsLt env.env.defs.length = true)
    (hX'e : (toPosNeg bound X).extVarsLt env.env.defs.length = true)
    (hO'e : (ENDTForm.or (toPosNeg bound X) (toPosNeg bound Y)).extVarsLt env.env.defs.length = true)
    (hPe : (pdecForm X v Y).extVarsLt env.env.defs.length = true)
    (hP'e : (toPosNeg bound (pdecForm X v Y)).extVarsLt env.env.defs.length = true) :
    ∃ (b' : PosNegELNDTBuf n env) (jF : Nat),
      b.Extends b' ∧ b'.seqAt jF = some ⟨[pdecForm X v Y], [toPosNeg bound (pdecForm X v Y)]⟩ ∧
      b'.size ≤ b.size + 300 * (X.size + Y.size + 1) := by
  let X' := toPosNeg bound X; let O := ENDTForm.or X Y
  let O' := ENDTForm.or (toPosNeg bound X) (toPosNeg bound Y)
  let P := pdecForm X v Y; let P' := toPosNeg bound (pdecForm X v Y)
  change isPosNegENDT O = true at hOpn; change isPosNegENDT P = true at hPpn
  change isPosNegENDT P' = true at hP'pn; change O.extVarsLt env.env.defs.length = true at hOe
  change P.extVarsLt env.env.defs.length = true at hPe
  change P'.extVarsLt env.env.defs.length = true at hP'e
  have hwf64 : posNegSeqWF env ⟨[X], [P', .atom (posLit v)]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hXpn, hXe, hP'pn, hP'e]
  obtain ⟨b1, j64, h1e, h64, h1z⟩ := posNegBuf_push_cut b X' ⟨[X], [P', .atom (posLit v)]⟩
    hXf hL3 hX'pn hX'e hwf64 (fun _ h => h)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self) (fun _ h => h)
  have hwf65 : posNegSeqWF env ⟨[.atom (posLit v), O], [P']⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hOpn, hOe, hP'pn, hP'e]
  obtain ⟨b2, j65, h2e, h65, h2z⟩ := posNegBuf_push_cut b1 O' ⟨[.atom (posLit v), O], [P']⟩
    (h1e _ _ hOf) (h1e _ _ hL4) hO'pn hO'e hwf65
    (fun Z hZ => by
      obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by
      rcases List.mem_cons.mp hZ with rfl | hZ'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hZ'; exact List.mem_cons_self)
    (fun _ h => h)
  have hwfF1 : posNegSeqWF env ⟨[P], [P', .atom (posLit v)]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hPpn, hPe, hP'pn, hP'e]
  obtain ⟨b3, jF1, h3e, hF1, h3z⟩ := posNegBuf_push_cut b2 X ⟨[P], [P', .atom (posLit v)]⟩
    ((h1e.trans h2e) _ _ h62) (h2e _ _ h64) hXpn hXe hwfF1 (fun _ h => h)
    (fun Z hZ => by
      rcases List.mem_cons.mp hZ with rfl | hZ'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hZ'
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self) (fun _ h => h)
  have hwfF2 : posNegSeqWF env ⟨[P, .atom (posLit v)], [P']⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hPpn, hPe, hP'pn, hP'e]
  obtain ⟨b4, jF2, h4e, hF2, h4z⟩ := posNegBuf_push_cut b3 O ⟨[P, .atom (posLit v)], [P']⟩
    ((h1e.trans (h2e.trans h3e)) _ _ h63) (h3e _ _ h65) hOpn hOe hwfF2
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by
      rcases List.mem_cons.mp hZ with rfl | hZ'
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · obtain rfl := List.mem_singleton.mp hZ'; exact List.mem_cons_self)
    (fun _ h => h)
  obtain ⟨b5, jF, h5e, hF, h5z⟩ := posNegBuf_push_cut b4 (.atom (posLit v)) ⟨[P], [P']⟩
    (h4e _ _ hF1) hF2 rfl rfl (posNegSeqWF_pair hPpn hP'pn hPe hP'e) (fun _ h => h)
    (fun Z hZ => by
      rcases List.mem_cons.mp hZ with rfl | hZ'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hZ'; exact List.mem_cons_self)
    (fun Z hZ => by
      rcases List.mem_cons.mp hZ with rfl | hZ'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hZ'; exact List.mem_cons_self)
    (fun _ h => h)
  refine ⟨b5, jF, h1e.trans (h2e.trans (h3e.trans (h4e.trans h5e))), hF, ?_⟩
  have hPsz : P.size = 2 * X.size + Y.size + 2 := by simp [P, pdecForm, ENDTForm.size]; omega
  have hP'sz : P'.size ≤ 9 * P.size := size_toPosNeg bound P
  have hOsz : O.size = X.size + Y.size + 1 := rfl
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    ENDTForm.size] at h1z h2z h3z h4z h5z
  omega

/-- Helper deriving the right-to-left `P⁻ ⊢ P` direction of `Corollary 6.5` (with explicit `, p`
in Eq. (6.9): `P⁻, p ⊢ X ∨ Y`) from `Proposition 3.21(3)–(4)` and `Lemma 6.4(1)–(2)`. -/
private theorem posNegBuf_cor65_pdec_bwd {n : Nat} {env : PosNegENDTExtEnv n} (bound : Nat)
    (b : PosNegELNDTBuf n env) (X Y : ENDTForm n) (v : Fin n)
    {iXb iOb j66 j67 jL1 jL2 : Nat}
    (hXb : b.seqAt iXb = some ⟨[toPosNeg bound X], [X]⟩)
    (hOb : b.seqAt iOb = some ⟨[.or (toPosNeg bound X) (toPosNeg bound Y)], [.or X Y]⟩)
    (h66 : b.seqAt j66 = some ⟨[X], [pdecForm X v Y]⟩)
    (h67 : b.seqAt j67 = some ⟨[.atom (posLit v), Y], [pdecForm X v Y]⟩)
    (hL1 : b.seqAt jL1 = some ⟨[toPosNeg bound (pdecForm X v Y)], [toPosNeg bound X, .atom (posLit v)]⟩)
    (hL2 : b.seqAt jL2 = some ⟨[toPosNeg bound (pdecForm X v Y), .atom (posLit v)],
      [.or (toPosNeg bound X) (toPosNeg bound Y)]⟩)
    (hXpn : isPosNegENDT X = true) (hOpn : isPosNegENDT (.or X Y) = true)
    (hX'pn : isPosNegENDT (toPosNeg bound X) = true)
    (hO'pn : isPosNegENDT (.or (toPosNeg bound X) (toPosNeg bound Y)) = true)
    (hPpn : isPosNegENDT (pdecForm X v Y) = true)
    (hP'pn : isPosNegENDT (toPosNeg bound (pdecForm X v Y)) = true)
    (hXe : X.extVarsLt env.env.defs.length = true)
    (hOe : (ENDTForm.or X Y).extVarsLt env.env.defs.length = true)
    (hX'e : (toPosNeg bound X).extVarsLt env.env.defs.length = true)
    (hO'e : (ENDTForm.or (toPosNeg bound X) (toPosNeg bound Y)).extVarsLt env.env.defs.length = true)
    (hPe : (pdecForm X v Y).extVarsLt env.env.defs.length = true)
    (hP'e : (toPosNeg bound (pdecForm X v Y)).extVarsLt env.env.defs.length = true) :
    ∃ (b' : PosNegELNDTBuf n env) (jB : Nat),
      b.Extends b' ∧ b'.seqAt jB = some ⟨[toPosNeg bound (pdecForm X v Y)], [pdecForm X v Y]⟩ ∧
      b'.size ≤ b.size + 350 * (X.size + Y.size + 1) := by
  let X' := toPosNeg bound X; let O := ENDTForm.or X Y
  let O' := ENDTForm.or (toPosNeg bound X) (toPosNeg bound Y)
  let P := pdecForm X v Y; let P' := toPosNeg bound (pdecForm X v Y)
  change isPosNegENDT O = true at hOpn; change isPosNegENDT P = true at hPpn
  change isPosNegENDT P' = true at hP'pn; change O.extVarsLt env.env.defs.length = true at hOe
  change P.extVarsLt env.env.defs.length = true at hPe
  change P'.extVarsLt env.env.defs.length = true at hP'e
  have hwf68 : posNegSeqWF env ⟨[P'], [X, .atom (posLit v)]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hP'pn, hP'e, hXpn, hXe]
  obtain ⟨b1, j68, h1e, h68, h1z⟩ := posNegBuf_push_cut b X' ⟨[P'], [X, .atom (posLit v)]⟩
    hL1 hXb hX'pn hX'e hwf68 (fun _ h => h)
    (fun Z hZ => by
      rcases List.mem_cons.mp hZ with rfl | hZ'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hZ'
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
  have hwf69 : posNegSeqWF env ⟨[P', .atom (posLit v)], [O]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hP'pn, hP'e, hOpn, hOe]
  obtain ⟨b2, j69, h2e, h69, h2z⟩ := posNegBuf_push_cut b1 O' ⟨[P', .atom (posLit v)], [O]⟩
    (h1e _ _ hL2) (h1e _ _ hOb) hO'pn hO'e hwf69 (fun _ h => h)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self) (fun _ h => h)
  have hwfOp : posNegSeqWF env ⟨[O, .atom (posLit v)], [P]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hOpn, hOe, hPpn, hPe]
  obtain ⟨b3, jOp, h3e, hOp, h3z⟩ := posNegBuf_push_orL b2 X Y ⟨[O, .atom (posLit v)], [P]⟩
    ((h1e.trans h2e) _ _ h66) ((h1e.trans h2e) _ _ h67) hwfOp List.mem_cons_self
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self) (fun _ h => h)
    (fun Z hZ => by
      rcases List.mem_cons.mp hZ with rfl | hZ'
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · obtain rfl := List.mem_singleton.mp hZ'; exact List.mem_cons_self)
    (fun _ h => h)
  have hwfB1 : posNegSeqWF env ⟨[P'], [P, .atom (posLit v)]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hP'pn, hP'e, hPpn, hPe]
  obtain ⟨b4, jB1, h4e, hB1, h4z⟩ := posNegBuf_push_cut b3 X ⟨[P'], [P, .atom (posLit v)]⟩
    ((h2e.trans h3e) _ _ h68) ((h1e.trans (h2e.trans h3e)) _ _ h66) hXpn hXe hwfB1 (fun _ h => h)
    (fun Z hZ => by
      rcases List.mem_cons.mp hZ with rfl | hZ'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hZ'
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
  have hwfB2 : posNegSeqWF env ⟨[P', .atom (posLit v)], [P]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt, hP'pn, hP'e, hPpn, hPe]
  obtain ⟨b5, jB2, h5e, hB2, h5z⟩ := posNegBuf_push_cut b4 O ⟨[P', .atom (posLit v)], [P]⟩
    ((h3e.trans h4e) _ _ h69) (h4e _ _ hOp) hOpn hOe hwfB2 (fun _ h => h)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by
      rcases List.mem_cons.mp hZ with rfl | hZ'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hZ'
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun _ h => h)
  obtain ⟨b6, jB, h6e, hB, h6z⟩ := posNegBuf_push_cut b5 (.atom (posLit v)) ⟨[P'], [P]⟩
    (h5e _ _ hB1) hB2 rfl rfl (posNegSeqWF_pair hP'pn hPpn hP'e hPe) (fun _ h => h)
    (fun Z hZ => by
      rcases List.mem_cons.mp hZ with rfl | hZ'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hZ'; exact List.mem_cons_self)
    (fun Z hZ => by
      rcases List.mem_cons.mp hZ with rfl | hZ'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hZ'; exact List.mem_cons_self)
    (fun _ h => h)
  refine ⟨b6, jB, h1e.trans (h2e.trans (h3e.trans (h4e.trans (h5e.trans h6e)))), hB, ?_⟩
  have hPsz : P.size = 2 * X.size + Y.size + 2 := by simp [P, pdecForm, ENDTForm.size]; omega
  have hP'sz : P'.size ≤ 9 * P.size := size_toPosNeg bound P
  have hOsz : O.size = X.size + Y.size + 1 := rfl
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    ENDTForm.size] at h1z h2z h3z h4z h5z h6z
  omega

/-- Helper: inductive `pdecForm` step of `Corollary 6.5` deriving both left-to-right
`pdecForm X v Y ⊢ (pdecForm X v Y)⁻` and right-to-left `(pdecForm X v Y)⁻ ⊢ pdecForm X v Y`
(with explicit `, p` in Eq. (6.9): `P⁻, p ⊢ X ∨ Y`). -/
private theorem posNegBuf_cor65_pdec_step {n : Nat} {env : PosNegENDTExtEnv n} (bound : Nat)
    (hble : bound ≤ env.env.defs.length) (b : PosNegELNDTBuf n env)
    {iXf iXb iYf iYb : Nat} (X Y : ENDTForm n) (v : Fin n)
    (hXf : b.seqAt iXf = some ⟨[X], [toPosNeg bound X]⟩)
    (hXb : b.seqAt iXb = some ⟨[toPosNeg bound X], [X]⟩)
    (hYf : b.seqAt iYf = some ⟨[Y], [toPosNeg bound Y]⟩)
    (hYb : b.seqAt iYb = some ⟨[toPosNeg bound Y], [Y]⟩)
    (hXp : isPosENDT X = true) (hYp : isPosENDT Y = true)
    (hXe : X.extVarsLt 0 = true) (hYe : Y.extVarsLt 0 = true) :
    let P := pdecForm X v Y
    ∃ (b' : PosNegELNDTBuf n env) (iF iB : Nat),
      b.Extends b' ∧
      b'.seqAt iF = some ⟨[P], [toPosNeg bound P]⟩ ∧
      b'.seqAt iB = some ⟨[toPosNeg bound P], [P]⟩ ∧
      b'.size ≤ b.size + 1800 * (X.size + Y.size + 1) := by
  intro P
  let X' := toPosNeg bound X; let Y' := toPosNeg bound Y
  let O := ENDTForm.or X Y; let O' := ENDTForm.or X' Y'
  let P' := toPosNeg bound P
  have hXpn := isPosNegENDT_of_isPosENDT X hXp
  have hYpn := isPosNegENDT_of_isPosENDT Y hYp
  have hX'pn : isPosNegENDT X' = true := isPosNegENDT_toPosNeg bound X
  have hY'pn : isPosNegENDT Y' = true := isPosNegENDT_toPosNeg bound Y
  have hXe' := X.extVarsLt_mono (Nat.zero_le env.env.defs.length) hXe
  have hYe' := Y.extVarsLt_mono (Nat.zero_le env.env.defs.length) hYe
  have hX'e : X'.extVarsLt env.env.defs.length = true :=
    X'.extVarsLt_mono hble (extVarsLt_toPosNeg bound X)
  have hY'e : Y'.extVarsLt env.env.defs.length = true :=
    Y'.extVarsLt_mono hble (extVarsLt_toPosNeg bound Y)
  have hOpn : isPosNegENDT O = true := by simp [O, isPosNegENDT, hXpn, hYpn]
  have hO'pn : isPosNegENDT O' = true := by simp [O', isPosNegENDT, hX'pn, hY'pn]
  have hOe : O.extVarsLt env.env.defs.length = true := by simp [O, ENDTForm.extVarsLt, hXe', hYe']
  have hO'e : O'.extVarsLt env.env.defs.length = true := by simp [O', ENDTForm.extVarsLt, hX'e, hY'e]
  have hPpn : isPosNegENDT P = true := isPosNegENDT_pdecLitForm (posLit v) hXpn hYpn
  have hP'pn : isPosNegENDT P' = true := isPosNegENDT_toPosNeg bound P
  have hPe : P.extVarsLt env.env.defs.length = true := extVarsLt_pdecLitForm (posLit v) hXe' hYe'
  have hP'e : P'.extVarsLt env.env.defs.length = true :=
    P'.extVarsLt_mono hble (extVarsLt_toPosNeg bound P)
  obtain ⟨b1, idX, h1e, h1s, h1z⟩ := posNegBuf_push_cut b X' ⟨[X], [X]⟩ hXf hXb hX'pn hX'e
    (posNegSeqWF_pair hXpn hXpn hXe' hXe')
    (fun _ h => h) (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self) (fun _ h => h)
  obtain ⟨b2, idY, h2e, h2s, h2z⟩ := posNegBuf_push_cut b1 Y' ⟨[Y], [Y]⟩
    (h1e _ _ hYf) (h1e _ _ hYb) hY'pn hY'e (posNegSeqWF_pair hYpn hYpn hYe' hYe')
    (fun _ h => h) (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self) (fun _ h => h)
  obtain ⟨b3, idX', h3e, h3s, h3z⟩ := posNegBuf_push_cut b2 X ⟨[X'], [X']⟩
    ((h1e.trans h2e) _ _ hXb) ((h1e.trans h2e) _ _ hXf) hXpn hXe'
    (posNegSeqWF_pair hX'pn hX'pn hX'e hX'e)
    (fun _ h => h) (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self) (fun _ h => h)
  have hwfOf1 : posNegSeqWF env ⟨[O], [X', Y']⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, hOpn, hOe, hX'pn, hX'e, hY'pn, hY'e]
  obtain ⟨b4, iOf1, h4e, h4s, h4z⟩ := posNegBuf_push_orL b3 X Y ⟨[O], [X', Y']⟩
    ((h1e.trans (h2e.trans h3e)) _ _ hXf) ((h1e.trans (h2e.trans h3e)) _ _ hYf)
    hwfOf1 List.mem_cons_self
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by
      obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨b5, iOf, h5e, h5s, h5z⟩ := posNegBuf_push_orR b4 X' Y' ⟨[O], [O']⟩
    h4s (posNegSeqWF_pair hOpn hO'pn hOe hO'e) List.mem_cons_self (fun _ h => h)
    (fun Z hZ => by
      rcases List.mem_cons.mp hZ with rfl | hZ'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hZ'; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hwfOb1 : posNegSeqWF env ⟨[O'], [X, Y]⟩ = true := by
    simp [posNegSeqWF, BDKSeq.allForm, hO'pn, hO'e, hXpn, hXe', hYpn, hYe']
  obtain ⟨b6, iOb1, h6e, h6s, h6z⟩ := posNegBuf_push_orL b5 X' Y' ⟨[O'], [X, Y]⟩
    ((h1e.trans (h2e.trans (h3e.trans (h4e.trans h5e)))) _ _ hXb)
    ((h1e.trans (h2e.trans (h3e.trans (h4e.trans h5e)))) _ _ hYb)
    hwfOb1 List.mem_cons_self
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by
      obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨b7, iOb, h7e, h7s, h7z⟩ := posNegBuf_push_orR b6 X Y ⟨[O'], [O]⟩
    h6s (posNegSeqWF_pair hO'pn hOpn hO'e hOe) List.mem_cons_self (fun _ h => h)
    (fun Z hZ => by
      rcases List.mem_cons.mp hZ with rfl | hZ'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hZ'; exact List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨b8, idO', h8e, h8s, h8z⟩ := posNegBuf_push_cut b7 O ⟨[O'], [O']⟩
    h7s ((h6e.trans h7e) _ _ h5s) hOpn hOe (posNegSeqWF_pair hO'pn hO'pn hO'e hO'e)
    (fun _ h => h) (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self) (fun _ h => h)
  have he18 : b1.Extends b8 :=
    h2e.trans (h3e.trans (h4e.trans (h5e.trans (h6e.trans (h7e.trans h8e)))))
  have he28 : b2.Extends b8 := h3e.trans (h4e.trans (h5e.trans (h6e.trans (h7e.trans h8e))))
  have he38 : b3.Extends b8 := h4e.trans (h5e.trans (h6e.trans (h7e.trans h8e)))
  obtain ⟨b9, j62, j63, j66, j67, h9e, h62, h63, h66, h67, h9z⟩ :=
    posNegBuf_prop321_all b8 X Y v (he18 _ _ h1s) (he28 _ _ h2s) hXpn hYpn hXe' hYe'
  obtain ⟨b10, jL1, h10e, hL1, h10z⟩ := posNegBuf_lemma64_1 b9 X' O' (posLit v)
    ((he38.trans h9e) _ _ h3s) hX'pn hO'pn hX'e hO'e
  obtain ⟨b11, jL2, h11e, hL2, h11z⟩ := posNegBuf_lemma64_2 b10 X' O' (posLit v)
    ((h9e.trans h10e) _ _ h8s) hX'pn hO'pn hX'e hO'e
  obtain ⟨b12, jL3, h12e, hL3, h12z⟩ := posNegBuf_lemma64_3 b11 X' O' (posLit v)
    ((he38.trans (h9e.trans (h10e.trans h11e))) _ _ h3s) hX'pn hO'pn hX'e hO'e
  obtain ⟨b13, jL4, h13e, hL4, h13z⟩ := posNegBuf_lemma64_4 b12 X' O' (posLit v)
    ((h9e.trans (h10e.trans (h11e.trans h12e))) _ _ h8s) hX'pn hO'pn hX'e hO'e
  have h013 : b.Extends b13 := h1e.trans (he18.trans (h9e.trans (h10e.trans (h11e.trans
    (h12e.trans h13e)))))
  have h513 : b5.Extends b13 := h6e.trans (h7e.trans (h8e.trans (h9e.trans (h10e.trans
    (h11e.trans (h12e.trans h13e))))))
  have h713 : b7.Extends b13 := h8e.trans (h9e.trans (h10e.trans (h11e.trans (h12e.trans h13e))))
  have h913 : b9.Extends b13 := h10e.trans (h11e.trans (h12e.trans h13e))
  obtain ⟨b14, jF, h14e, hF, h14z⟩ := posNegBuf_cor65_pdec_fwd bound b13 X Y v
    (h013 _ _ hXf) (h513 _ _ h5s) (h913 _ _ h62) (h913 _ _ h63) (h13e _ _ hL3) hL4
    hXpn hOpn hX'pn hO'pn hPpn hP'pn hXe' hOe hX'e hO'e hPe hP'e
  obtain ⟨b15, jB, h15e, hB, h15z⟩ := posNegBuf_cor65_pdec_bwd bound b14 X Y v
    ((h013.trans h14e) _ _ hXb) ((h713.trans h14e) _ _ h7s)
    ((h913.trans h14e) _ _ h66) ((h913.trans h14e) _ _ h67)
    ((h11e.trans (h12e.trans (h13e.trans h14e))) _ _ hL1)
    ((h12e.trans (h13e.trans h14e)) _ _ hL2)
    hXpn hOpn hX'pn hO'pn hPpn hP'pn hXe' hOe hX'e hO'e hPe hP'e
  refine ⟨b15, jF, jB, h013.trans (h14e.trans h15e), h15e _ _ hF, hB, ?_⟩
  have hX'sz : X'.size ≤ 9 * X.size := size_toPosNeg bound X
  have hY'sz : Y'.size ≤ 9 * Y.size := size_toPosNeg bound Y
  have hOsz : O.size = X.size + Y.size + 1 := rfl
  have hO'sz : O'.size = X'.size + Y'.size + 1 := rfl
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero] at h1z h2z h3z h4z h5z h6z h7z h8z
  have hb8 : b8.size ≤ b.size + 100 * (X.size + Y.size + 1) := by
    linarith only [h1z, h2z, h3z, h4z, h5z, h6z, h7z, h8z, hX'sz, hY'sz, hOsz, hO'sz]
  linarith only [hb8, h9z, h10z, h11z, h12z, h13z, h14z, h15z, hX'sz, hY'sz, hO'sz]

/-- **Corollary 6.5 (Equivalence `A ↔ A⁻`, Eq. 6.1):** For every positive extension-free formula
`A`, derives both `A ⊢ toPosNeg bound A` and `toPosNeg bound A ⊢ A` inside `b`, adding at most
`600 * A.size ^ 2` symbols. -/
theorem posNegBuf_cor65_equiv {n : Nat} {env : PosNegENDTExtEnv n} (bound : Nat)
    (hble : bound ≤ env.env.defs.length) :
    ∀ (sz : Nat) (A : ENDTForm n) (b : PosNegELNDTBuf n env),
      A.size ≤ sz → isPosENDT A = true → A.extVarsLt 0 = true →
      ∃ (b' : PosNegELNDTBuf n env) (iF iB : Nat),
        b.Extends b' ∧
        b'.seqAt iF = some ⟨[A], [toPosNeg bound A]⟩ ∧
        b'.seqAt iB = some ⟨[toPosNeg bound A], [A]⟩ ∧
        b'.size ≤ b.size + 600 * A.size ^ 2 := by
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
      intro A b hsz hAp hAe
      cases A with
      | const c =>
          cases c with
          | false =>
              have hwf : posNegSeqWF env ⟨[.const false], [.const false]⟩ = true := by
                simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt]
              obtain ⟨b1, j, he, hs, hz⟩ := posNegBuf_push_axFalse b _ hwf List.mem_cons_self
              exact ⟨b1, j, j, he, hs, hs, by simp [BDKSeq.size, ENDTForm.size] at hz ⊢; omega⟩
          | true =>
              have hwf : posNegSeqWF env ⟨[.const true], [.const true]⟩ = true := by
                simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt]
              obtain ⟨b1, j, he, hs, hz⟩ := posNegBuf_push_axTrue b _ hwf List.mem_cons_self
              exact ⟨b1, j, j, he, hs, hs, by simp [BDKSeq.size, ENDTForm.size] at hz ⊢; omega⟩
      | atom l =>
          have hwf : posNegSeqWF env ⟨[.atom l], [.atom l]⟩ = true := by
            simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt]
          obtain ⟨b1, j, he, hs, hz⟩ :=
            posNegBuf_push_axId b l _ hwf List.mem_cons_self List.mem_cons_self
          exact ⟨b1, j, j, he, hs, hs, by simp [BDKSeq.size, ENDTForm.size] at hz ⊢; omega⟩
      | ext i => simp [ENDTForm.extVarsLt] at hAe
      | or X Y =>
          simp only [isPosENDT, ENDTForm.extVarsLt, Bool.and_eq_true] at hAp hAe
          have hXsz := X.size_pos; have hYsz := Y.size_pos
          have hXlt : X.size < sz := by simp only [ENDTForm.size] at hsz; omega
          have hYlt : Y.size < sz := by simp only [ENDTForm.size] at hsz; omega
          obtain ⟨b1, iXf, iXb, h1e, hXf, hXb, h1z⟩ := ih X.size hXlt X b (Nat.le_refl _) hAp.1 hAe.1
          obtain ⟨b2, iYf, iYb, h2e, hYf, hYb, h2z⟩ := ih Y.size hYlt Y b1 (Nat.le_refl _) hAp.2 hAe.2
          let X' := toPosNeg bound X; let Y' := toPosNeg bound Y
          have hXpn := isPosNegENDT_of_isPosENDT X hAp.1
          have hYpn := isPosNegENDT_of_isPosENDT Y hAp.2
          have hX'pn : isPosNegENDT X' = true := isPosNegENDT_toPosNeg bound X
          have hY'pn : isPosNegENDT Y' = true := isPosNegENDT_toPosNeg bound Y
          have hXe := X.extVarsLt_mono (Nat.zero_le env.env.defs.length) hAe.1
          have hYe := Y.extVarsLt_mono (Nat.zero_le env.env.defs.length) hAe.2
          have hX'e : X'.extVarsLt env.env.defs.length = true :=
            X'.extVarsLt_mono hble (extVarsLt_toPosNeg bound X)
          have hY'e : Y'.extVarsLt env.env.defs.length = true :=
            Y'.extVarsLt_mono hble (extVarsLt_toPosNeg bound Y)
          have hwf1 : posNegSeqWF env ⟨[.or X Y], [X', Y']⟩ = true := by
            simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt,
              hXpn, hYpn, hX'pn, hY'pn, hXe, hYe, hX'e, hY'e]
          obtain ⟨b3, j1, h3e, h3s, h3z⟩ := posNegBuf_push_orL b2 X Y ⟨[.or X Y], [X', Y']⟩
            (h2e _ _ hXf) hYf hwf1 List.mem_cons_self
            (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
            (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
            (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
            (fun Z hZ => by
              obtain rfl := List.mem_singleton.mp hZ
              exact List.mem_cons_of_mem _ List.mem_cons_self)
          have hwf2 : posNegSeqWF env ⟨[.or X Y], [.or X' Y']⟩ = true := by
            simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt,
              hXpn, hYpn, hX'pn, hY'pn, hXe, hYe, hX'e, hY'e]
          obtain ⟨b4, jF, h4e, h4s, h4z⟩ := posNegBuf_push_orR b3 X' Y' ⟨[.or X Y], [.or X' Y']⟩
            h3s hwf2 List.mem_cons_self (fun _ h => h)
            (fun Z hZ => by
              rcases List.mem_cons.mp hZ with rfl | hZ'
              · exact List.mem_cons_self
              · obtain rfl := List.mem_singleton.mp hZ'
                exact List.mem_cons_of_mem _ List.mem_cons_self)
          have hwf3 : posNegSeqWF env ⟨[.or X' Y'], [X, Y]⟩ = true := by
            simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt,
              hXpn, hYpn, hX'pn, hY'pn, hXe, hYe, hX'e, hY'e]
          obtain ⟨b5, j3, h5e, h5s, h5z⟩ := posNegBuf_push_orL b4 X' Y' ⟨[.or X' Y'], [X, Y]⟩
            ((h2e.trans (h3e.trans h4e)) _ _ hXb) ((h3e.trans h4e) _ _ hYb) hwf3 List.mem_cons_self
            (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
            (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
            (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
            (fun Z hZ => by
              obtain rfl := List.mem_singleton.mp hZ
              exact List.mem_cons_of_mem _ List.mem_cons_self)
          have hwf4 : posNegSeqWF env ⟨[.or X' Y'], [.or X Y]⟩ = true := by
            simp [posNegSeqWF, BDKSeq.allForm, isPosNegENDT, ENDTForm.extVarsLt,
              hXpn, hYpn, hX'pn, hY'pn, hXe, hYe, hX'e, hY'e]
          obtain ⟨b6, jB, h6e, h6s, h6z⟩ := posNegBuf_push_orR b5 X Y ⟨[.or X' Y'], [.or X Y]⟩
            h5s hwf4 List.mem_cons_self (fun _ h => h)
            (fun Z hZ => by
              rcases List.mem_cons.mp hZ with rfl | hZ'
              · exact List.mem_cons_self
              · obtain rfl := List.mem_singleton.mp hZ'
                exact List.mem_cons_of_mem _ List.mem_cons_self)
          refine ⟨b6, jF, jB, h1e.trans (h2e.trans (h3e.trans (h4e.trans (h5e.trans h6e)))),
            (h5e.trans h6e) _ _ h4s, h6s, ?_⟩
          have hX'sz := size_toPosNeg bound X; have hY'sz := size_toPosNeg bound Y
          simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, X', Y', ENDTForm.size] at h3z h4z h5z h6z hX'sz hY'sz ⊢
          nlinarith only [h1z, h2z, h3z, h4z, h5z, h6z, hXsz, hYsz, hX'sz, hY'sz]
      | ite X l hi =>
          cases hi with
          | const _ | atom _ | ext _ | ite _ _ _ => simp [isPosENDT] at hAp
          | or X' Y =>
              rcases l with ⟨v, (_ | _)⟩
              · simp [isPosENDT] at hAp
              · simp only [isPosENDT, ENDTForm.extVarsLt, Bool.and_eq_true,
                  decide_eq_true_eq] at hAp hAe
                obtain ⟨⟨⟨_, rfl⟩, hXp⟩, hYp⟩ := hAp
                have hXsz := X.size_pos; have hYsz := Y.size_pos
                have hXlt : X.size < sz := by simp only [ENDTForm.size] at hsz; omega
                have hYlt : Y.size < sz := by simp only [ENDTForm.size] at hsz; omega
                obtain ⟨b1, iXf, iXb, h1e, hXf, hXb, h1z⟩ :=
                  ih X.size hXlt X b (Nat.le_refl _) hXp hAe.1
                obtain ⟨b2, iYf, iYb, h2e, hYf, hYb, h2z⟩ :=
                  ih Y.size hYlt Y b1 (Nat.le_refl _) hYp hAe.2.2
                obtain ⟨b3, iF, iB, h3e, hF, hB, h3z⟩ := posNegBuf_cor65_pdec_step bound hble b2
                  X Y v (h2e _ _ hXf) (h2e _ _ hXb) hYf hYb hXp hYp hAe.1 hAe.2.2
                refine ⟨b3, iF, iB, h1e.trans (h2e.trans h3e), hF, hB, ?_⟩
                simp only [ENDTForm.size] at hsz ⊢
                nlinarith only [h1z, h2z, h3z, hXsz, hYsz]

/-- Helper: pointwise `toPosNeg` scales list formula-size sums by at most `9`. -/
private theorem map_toPosNeg_size_sum {n : Nat} (bound : Nat) (xs : List (ENDTForm n)) :
    ((xs.map (toPosNeg bound)).map ENDTForm.size).sum ≤ 9 * (xs.map ENDTForm.size).sum := by
  induction xs with
  | nil => simp
  | cons Z zs ihz =>
      have hZ := size_toPosNeg bound Z
      simp only [List.map_cons, List.sum_cons]; omega

/-- **Corollary 6.5 (Das–Delkos 2025 — `eLNDT+_- ≤_p eLNDT` over Positive Sequents):**
Every live `BDK20ExtendedBPCore.ELNDTProof goal` of a positive extension-free sequent `goal`
compiles into a `PosNegELNDTProof goal` of size `≤ 4000 * π.size ^ 2`. -/
theorem posNegELNDT_cor65 {n : Nat} {goal : BDKSeq (ENDTForm n)}
    (π : ELNDTProof goal)
    (hpos : goal.allForm isPosENDT = true)
    (hfree : goal.allForm (ENDTForm.extVarsLt 0) = true) :
    ∃ (P : PosNegELNDTProof goal), P.env = envToPosNeg π.env ∧ P.size ≤ 4000 * π.size ^ 2 := by
  let bound := π.env.defs.length
  let env' := envToPosNeg π.env
  obtain ⟨P₀, hP0env, hP0sz⟩ := posNegELNDT_thm63 π
  have hble : bound ≤ env'.env.defs.length := by simp [bound, env', envToPosNeg]
  -- Rewrap `P₀` as a `PosNegELNDTBuf` over `env'`.
  let b0 : PosNegELNDTBuf n env' :=
    { steps := P₀.steps
      valid := by dsimp only [env']; rw [← hP0env]; exact P₀.valid }
  have hb0_last : b0.seqAt (P₀.steps.length - 1) = some (seqToPosNeg bound goal) := by
    have hpos_len : 0 < P₀.steps.length := List.length_pos_of_ne_nil P₀.nonempty
    have hlt : P₀.steps.length - 1 < (b0.steps.map PosNegELNDTStep.sequent).length := by
      simp [b0]; omega
    dsimp only [PosNegELNDTBuf.seqAt]
    rw [List.getElem?_eq_getElem hlt, List.getElem_map]
    change some ((P₀.steps[P₀.steps.length - 1]).sequent) = some (seqToPosNeg bound goal)
    rw [← List.getLast_eq_getElem P₀.nonempty, P₀.last_eq]
  have hb0_sz : env'.size + b0.size = P₀.size := by
    simp only [PosNegELNDTProof.size, PosNegELNDTBuf.size, b0, hP0env, env']
  simp only [BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at hpos hfree
  -- Helper replacing each `A⁻` in antecedent with `A` via `A ⊢ A⁻` cuts.
  have hcutAnt : ∀ (pre suf : List (ENDTForm n)) (Δ' : List (ENDTForm n))
      (b : PosNegELNDTBuf n env') (idx : Nat),
      b.seqAt idx = some ⟨pre ++ suf.map (toPosNeg bound), Δ'⟩ →
      (∀ A ∈ pre, isPosENDT A = true ∧ A.extVarsLt 0 = true) →
      (∀ A ∈ suf, isPosENDT A = true ∧ A.extVarsLt 0 = true) →
      (∀ Y ∈ Δ', isPosNegENDT Y = true ∧ Y.extVarsLt env'.env.defs.length = true) →
      ∃ (b' : PosNegELNDTBuf n env') (idx' : Nat),
        b.Extends b' ∧ b'.seqAt idx' = some ⟨pre ++ suf, Δ'⟩ ∧
        b'.size ≤ b.size + 600 * (suf.map ENDTForm.size).sum ^ 2 +
          suf.length * (9 * ((pre ++ suf).map ENDTForm.size).sum +
            (Δ'.map ENDTForm.size).sum + 1) := by
    intro pre suf
    induction suf generalizing pre with
    | nil =>
        intro Δ' b idx hidx _ _ _
        exact ⟨b, idx, PosNegELNDTBuf.Extends.refl b, by simpa using hidx, by simp⟩
    | cons A rest ih =>
        intro Δ' b idx hidx hpre hsuf hΔ'
        have hA := hsuf A List.mem_cons_self
        obtain ⟨b1, iF, _, h1e, hF, _, h1z⟩ :=
          posNegBuf_cor65_equiv bound hble A.size A b (Nat.le_refl _) hA.1 hA.2
        have hwfMid : posNegSeqWF env' ⟨(pre ++ [A]) ++ rest.map (toPosNeg bound), Δ'⟩ = true := by
          apply posNegSeqWF_mk
          · intro X hX
            rcases List.mem_append.mp hX with h1 | h2
            · rcases List.mem_append.mp h1 with h1a | h1b
              · exact isPosNegENDT_of_isPosENDT X (hpre X h1a).1
              · rw [List.mem_singleton.mp h1b]; exact isPosNegENDT_of_isPosENDT A hA.1
            · obtain ⟨U, _, rfl⟩ := List.mem_map.mp h2; exact isPosNegENDT_toPosNeg bound U
          · intro Y hY; exact (hΔ' Y hY).1
          · intro X hX
            rcases List.mem_append.mp hX with h1 | h2
            · rcases List.mem_append.mp h1 with h1a | h1b
              · exact X.extVarsLt_mono (Nat.zero_le env'.env.defs.length) (hpre X h1a).2
              · rw [List.mem_singleton.mp h1b]
                exact A.extVarsLt_mono (Nat.zero_le env'.env.defs.length) hA.2
            · obtain ⟨U, _, rfl⟩ := List.mem_map.mp h2
              exact (toPosNeg bound U).extVarsLt_mono hble (extVarsLt_toPosNeg bound U)
          · intro Y hY; exact (hΔ' Y hY).2
        obtain ⟨b2, idx1, h2e, h2s, h2z⟩ := posNegBuf_push_cut b1 (toPosNeg bound A)
          ⟨(pre ++ [A]) ++ rest.map (toPosNeg bound), Δ'⟩ hF (h1e _ _ hidx)
          (isPosNegENDT_toPosNeg bound A)
          ((toPosNeg bound A).extVarsLt_mono hble (extVarsLt_toPosNeg bound A)) hwfMid
          (fun X hX => by
            obtain rfl := List.mem_singleton.mp hX
            exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
          (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
          (fun X hX => by
            rcases List.mem_append.mp hX with h1 | h2
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h1))
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ h2'))
          (fun _ h => h)
        obtain ⟨b3, idx2, h3e, h3s, h3z⟩ := ih (pre ++ [A]) Δ' b2 idx1 h2s
          (fun X hX => by
            rcases List.mem_append.mp hX with h1 | h2
            · exact hpre X h1
            · obtain rfl := List.mem_singleton.mp h2; exact hA)
          (fun X hX => hsuf X (List.mem_cons_of_mem _ hX)) hΔ'
        refine ⟨b3, idx2, h1e.trans (h2e.trans h3e), by simpa [List.append_assoc] using h3s, ?_⟩
        have hrestMap := map_toPosNeg_size_sum bound rest
        simp only [BDKSeq.size, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, List.length_cons] at h2z h3z ⊢
        set Psum := (pre.map ENDTForm.size).sum
        set Rsum := (rest.map ENDTForm.size).sum
        set Dsum := (Δ'.map ENDTForm.size).sum
        have hsq : A.size ^ 2 + Rsum ^ 2 ≤ (A.size + Rsum) ^ 2 := by
          have hring : (A.size + Rsum) ^ 2 = A.size ^ 2 + 2 * A.size * Rsum + Rsum ^ 2 := by ring
          omega
        have hmul : (rest.length + 1) * (9 * (Psum + (A.size + Rsum)) + Dsum + 1) =
            rest.length * (9 * (Psum + A.size + Rsum) + Dsum + 1) +
            (9 * (Psum + (A.size + Rsum)) + Dsum + 1) := by ring
        nlinarith only [h1z, h2z, h3z, hrestMap, hsq, hmul]
  -- Helper replacing each `B⁻` in succedent with `B` via `B⁻ ⊢ B` cuts.
  have hcutSuc : ∀ (Γ pre suf : List (ENDTForm n))
      (b : PosNegELNDTBuf n env') (idx : Nat),
      b.seqAt idx = some ⟨Γ, pre ++ suf.map (toPosNeg bound)⟩ →
      (∀ X ∈ Γ, isPosENDT X = true ∧ X.extVarsLt 0 = true) →
      (∀ B ∈ pre, isPosENDT B = true ∧ B.extVarsLt 0 = true) →
      (∀ B ∈ suf, isPosENDT B = true ∧ B.extVarsLt 0 = true) →
      ∃ (b' : PosNegELNDTBuf n env') (idx' : Nat),
        b.Extends b' ∧ b'.seqAt idx' = some ⟨Γ, pre ++ suf⟩ ∧
        b'.size ≤ b.size + 600 * (suf.map ENDTForm.size).sum ^ 2 +
          suf.length * ((Γ.map ENDTForm.size).sum +
            9 * ((pre ++ suf).map ENDTForm.size).sum + 1) := by
    intro Γ pre suf
    induction suf generalizing pre with
    | nil =>
        intro b idx hidx _ _ _
        exact ⟨b, idx, PosNegELNDTBuf.Extends.refl b, by simpa using hidx, by simp⟩
    | cons B rest ih =>
        intro b idx hidx hΓ hpre hsuf
        have hB := hsuf B List.mem_cons_self
        obtain ⟨b1, _, iB, h1e, _, hBseq, h1z⟩ :=
          posNegBuf_cor65_equiv bound hble B.size B b (Nat.le_refl _) hB.1 hB.2
        have hwfMid : posNegSeqWF env' ⟨Γ, (pre ++ [B]) ++ rest.map (toPosNeg bound)⟩ = true := by
          apply posNegSeqWF_mk
          · intro X hX; exact isPosNegENDT_of_isPosENDT X (hΓ X hX).1
          · intro Y hY
            rcases List.mem_append.mp hY with h1 | h2
            · rcases List.mem_append.mp h1 with h1a | h1b
              · exact isPosNegENDT_of_isPosENDT Y (hpre Y h1a).1
              · rw [List.mem_singleton.mp h1b]; exact isPosNegENDT_of_isPosENDT B hB.1
            · obtain ⟨U, _, rfl⟩ := List.mem_map.mp h2; exact isPosNegENDT_toPosNeg bound U
          · intro X hX; exact X.extVarsLt_mono (Nat.zero_le env'.env.defs.length) (hΓ X hX).2
          · intro Y hY
            rcases List.mem_append.mp hY with h1 | h2
            · rcases List.mem_append.mp h1 with h1a | h1b
              · exact Y.extVarsLt_mono (Nat.zero_le env'.env.defs.length) (hpre Y h1a).2
              · rw [List.mem_singleton.mp h1b]
                exact B.extVarsLt_mono (Nat.zero_le env'.env.defs.length) hB.2
            · obtain ⟨U, _, rfl⟩ := List.mem_map.mp h2
              exact (toPosNeg bound U).extVarsLt_mono hble (extVarsLt_toPosNeg bound U)
        obtain ⟨b2, idx1, h2e, h2s, h2z⟩ := posNegBuf_push_cut b1 (toPosNeg bound B)
          ⟨Γ, (pre ++ [B]) ++ rest.map (toPosNeg bound)⟩ (h1e _ _ hidx) hBseq
          (isPosNegENDT_toPosNeg bound B)
          ((toPosNeg bound B).extVarsLt_mono hble (extVarsLt_toPosNeg bound B)) hwfMid
          (fun _ h => h)
          (fun Y hY => by
            rcases List.mem_append.mp hY with h1 | h2
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h1))
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ h2'))
          (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
          (fun Y hY => by
            obtain rfl := List.mem_singleton.mp hY
            exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
        obtain ⟨b3, idx2, h3e, h3s, h3z⟩ := ih (pre ++ [B]) b2 idx1 h2s hΓ
          (fun Y hY => by
            rcases List.mem_append.mp hY with h1 | h2
            · exact hpre Y h1
            · obtain rfl := List.mem_singleton.mp h2; exact hB)
          (fun Y hY => hsuf Y (List.mem_cons_of_mem _ hY))
        refine ⟨b3, idx2, h1e.trans (h2e.trans h3e), by simpa [List.append_assoc] using h3s, ?_⟩
        have hrestMap := map_toPosNeg_size_sum bound rest
        simp only [BDKSeq.size, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, List.length_cons] at h2z h3z ⊢
        set Gsum := (Γ.map ENDTForm.size).sum
        set Psum := (pre.map ENDTForm.size).sum
        set Rsum := (rest.map ENDTForm.size).sum
        have hsq : B.size ^ 2 + Rsum ^ 2 ≤ (B.size + Rsum) ^ 2 := by
          have hring : (B.size + Rsum) ^ 2 = B.size ^ 2 + 2 * B.size * Rsum + Rsum ^ 2 := by ring
          omega
        have hmul : (rest.length + 1) * (Gsum + 9 * (Psum + (B.size + Rsum)) + 1) =
            rest.length * (Gsum + 9 * (Psum + B.size + Rsum) + 1) +
            (Gsum + 9 * (Psum + (B.size + Rsum)) + 1) := by ring
        nlinarith only [h1z, h2z, h3z, hrestMap, hsq, hmul]
  obtain ⟨b1, idx1, _, h1s, h1z⟩ := hcutAnt [] goal.ant (goal.suc.map (toPosNeg bound)) b0
    (P₀.steps.length - 1) (by simpa [seqToPosNeg] using hb0_last)
    (fun _ h => by cases h) (fun A hA => ⟨hpos.1 A hA, hfree.1 A hA⟩)
    (fun Y hY => by
      obtain ⟨U, _, rfl⟩ := List.mem_map.mp hY
      exact ⟨isPosNegENDT_toPosNeg bound U,
        (toPosNeg bound U).extVarsLt_mono hble (extVarsLt_toPosNeg bound U)⟩)
  obtain ⟨b2, idx2, _, h2s, h2z⟩ := hcutSuc goal.ant [] goal.suc b1 idx1 (by simpa using h1s)
    (fun A hA => ⟨hpos.1 A hA, hfree.1 A hA⟩) (fun _ h => by cases h)
    (fun B hB => ⟨hpos.2 B hB, hfree.2 B hB⟩)
  have h2s' : b2.seqAt idx2 = some goal := by simpa using h2s
  have hwfG : posNegSeqWF env' goal = true := by
    apply posNegSeqWF_mk
    · intro A hA; exact isPosNegENDT_of_isPosENDT A (hpos.1 A hA)
    · intro B hB; exact isPosNegENDT_of_isPosENDT B (hpos.2 B hB)
    · intro A hA; exact A.extVarsLt_mono (Nat.zero_le env'.env.defs.length) (hfree.1 A hA)
    · intro B hB; exact B.extVarsLt_mono (Nat.zero_le env'.env.defs.length) (hfree.2 B hB)
  refine ⟨b2.toProof h2s' hwfG, rfl, ?_⟩
  rw [b2.toProof_size h2s' hwfG]
  have hlen_le_sum : ∀ xs : List (ENDTForm n), xs.length ≤ (xs.map ENDTForm.size).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons X rest ihr =>
        have hX := X.size_pos
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have hAntLen := hlen_le_sum goal.ant
  have hSucLen := hlen_le_sum goal.suc
  have hSucMap := map_toPosNeg_size_sum bound goal.suc
  have hGoalMem : goal.size ENDTForm.size ≤ π.size := by
    have hmem : π.steps.getLast π.nonempty ∈ π.steps := List.getLast_mem π.nonempty
    have h := mem_size_le_sum (fun s : ELNDTStep n => s.sequent.size ENDTForm.size) hmem
    rw [π.last_eq] at h
    dsimp only [ELNDTProof.size]; omega
  have hGoalDef : goal.size ENDTForm.size =
      (goal.ant.map ENDTForm.size).sum + (goal.suc.map ENDTForm.size).sum + 1 := rfl
  simp only [List.nil_append] at h1z h2z
  nlinarith only [hb0_sz, hP0sz, h1z, h2z, hAntLen, hSucLen, hSucMap, hGoalMem, hGoalDef]

end PNP.PositiveNegNormalFormCore
