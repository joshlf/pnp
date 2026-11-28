import PNP.T12PLSCore

/-!
# `KPT` Student–Teacher Witnessing for `PV₁` and `T¹₂` ↔ `PLS` Characterization

This module completes the `PV₁` `KPT` Student–Teacher witnessing and Buss–Krajíček (1994)
`T¹₂` ↔ `PLS` bidirectional characterization suite
(`PNP.KPTStudentTeacherCore` → `PNP.T12PLSCore` → `PNP.KPTStudentTeacherAndT12PLS`).

## Contents

- **Canonical Witness Trimming & Structural Permutations:** `Sigma1bFormula.trimWit` trims any
  valid `Σᵇ₁` witness into `≤ witBound` while preserving validity, and `swapConjTerm`/`swapDisjTerm`
  implement `PV₁` witness exchange for `listConj`/`listDisj`.
- **Five Modular `PLS` Combinators:** `plsTrivial`, `plsSubst`/`plsMapProj`, `plsBranch`,
  `plsSeqCompose` (lexicographic cost packing via `packCostTerm` for `Σᵇ₁`-cut and `conjR`), and
  `plsIndCompose` (two-phase potential descent via `bitNotLenTerm` and `trimWit` for full linear
  `Σᵇ₁-IND`).
- **Buss–Krajíček (1994) Direction 2 (`t12_sequent_pls_witnessing`, `t12_sigma1b_witnessing_pls`):**
  Every `T¹₂`-provable `Σᵇ₁` bounded existential `∃ y ≤ b, φ(y, ρ)` is constructively witnessed by
  an explicit `PV1PLSInstance` whose every local optimum projects to a valid witness.
- **Exact Bidirectional Characterization & Synthesis:** Packages `t12_iff_pls_witnessing` and the
  unified `kpt_and_t12_pls_synthesis` combining Part 1 (`KPT` Student–Teacher witnessing +
  `BinaryMachine` extraction) with Part 2 (`T¹₂` ↔ `PLS`).

## Scope Note

All witnessing and provability results are established unconditionally inside the explicit Gentzen
sequent calculi `PV1KPTProof` and `T12Proof` defined in this suite. No unrelativized complexity
separation (`P ≠ NP`, `NP ≠ coNP`, or `FP ≠ PLS`) is claimed.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KPTStudentTeacherAndT12PLS

open PNP.PV1BoundedArithmetic
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
open PNP.ClockedSearch

/-! ## Section 4: Buss–Krajíček (1994) `T¹₂` → `PLS` Witnessing, Exact Equivalence, & Synthesis

This section proves Buss–Krajíček (1994) Direction 2: every `T¹₂` sequent derivation (`T12Proof`)
constructively yields a `PV₁`-computable `PLS` instance (`PV1PLSInstance`) whose every local
optimum projects to a valid `Σᵇ₁` witness of the succedent. All rules reduce cleanly to five
modular `PLS` combinators:
1. `plsTrivial`: one-state constant-projection `PLS` for axioms and identity rules;
2. `plsSubst` & `plsMapProj`: parameter substitution and projection post-composition;
3. `plsBranch`: `PV₁`-decidable branching on a `PV1SharpFormula`;
4. `plsSeqCompose`: two-stage lexicographic `PLS` composition via `packCostTerm` (handling both
   `Σᵇ₁`-cut and `Σᵇ₁` conjunction-right);
5. `plsIndCompose`: two-phase descending-potential `PLS` via `bitNotLenTerm`, `packCostTerm`, and
   canonical witness trimming `Sigma1bFormula.trimWit` (handling full linear `Σᵇ₁-IND`). -/

/-- Evaluation of a variable term `PV1Term.var i`. -/
@[simp] theorem evalTerm_var (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (i : Fin ctx) : evalTerm α ρ (PV1Term.var (b := b) i) = ρ i := rfl

/-- Conditional term branching on a sharply bounded formula `c : PV1SharpFormula ctx`. -/
def condSharp {ctx : Nat} (c : PV1SharpFormula ctx) (t e : PV1Term false ctx) :
    PV1Term false ctx :=
  condTerm c.toTerm t e

/-- Evaluation of `condSharp`: returns `t` when `evalSharp ρ c = true` and `e` otherwise. -/
theorem evalTermPure_condSharp {ctx : Nat} (ρ : Fin ctx → Nat) (c : PV1SharpFormula ctx)
    (t e : PV1Term false ctx) :
    evalTermPure ρ (condSharp c t e) =
      if evalSharp ρ c = true then evalTermPure ρ t else evalTermPure ρ e := by
  simp only [condSharp, condTerm, evalTermPure, evalTerm, evalPV1, vec3, Fin.val_zero, Fin.val_one,
    Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]
  have hc : evalTerm defaultOracleFamily ρ c.toTerm = if evalSharp ρ c = true then 1 else 0 :=
    evalTermPure_sharpToTerm ρ c
  rw [hc]
  cases h : evalSharp ρ c <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero]

/-- Canonical `PV₁` witness-trimming term `φ.trimWit : PV1Term false (ctx + 1)`: maps any
candidate witness `w` (variable `0`) into `≤ φ.witBound(ρ)` while preserving validity under
`φ.checkWitForm`. -/
def Sigma1bFormula.trimWit {ctx : Nat} : Sigma1bFormula ctx → PV1Term false (ctx + 1)
  | .sharp _ => zeroTerm
  | .conj φ ψ =>
      pairTerm
        (φ.trimWit.subst (substZeroInPlace (fstTerm (.var 0))))
        (ψ.trimWit.subst (substZeroInPlace (sndTerm (.var 0))))
  | .disj φ ψ =>
      condSharp (.eq (fstTerm (.var 0)) zeroTerm)
        (pairTerm zeroTerm (φ.trimWit.subst (substZeroInPlace (sndTerm (.var 0)))))
        (pairTerm oneTerm (ψ.trimWit.subst (substZeroInPlace (sndTerm (.var 0)))))
  | .bEx b body =>
      let yCap := minTerm (fstTerm (.var 0)) (b.rename Fin.succ)
      pairTerm yCap
        (body.trimWit.subst (Fin.cases (sndTerm (.var 0)) (Fin.cases yCap (fun i => .var i.succ))))

/-- Uniform polynomial bound for `trimWit`: holds for EVERY `w : Nat`, valid or invalid. -/
theorem evalTermPure_trimWit_le {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (φ : Sigma1bFormula ctx) (w : Nat),
      evalTermPure (consEnv w ρ) φ.trimWit ≤ evalTermPure ρ φ.witBound
  | .sharp _, _ => Nat.le_refl 0
  | .conj φ ψ, w => by
      simp only [Sigma1bFormula.trimWit, Sigma1bFormula.witBound]
      rw [evalTermPure, evalTerm_pairTerm]
      apply pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ φ.witBound ψ.witBound
      · change evalTermPure (consEnv w ρ) (φ.trimWit.subst (substZeroInPlace (fstTerm (.var 0)))) ≤ _
        rw [evalTermPure_subst, env_substZero_fst]
        exact evalTermPure_trimWit_le ρ φ (fstNat w)
      · change evalTermPure (consEnv w ρ) (ψ.trimWit.subst (substZeroInPlace (sndTerm (.var 0)))) ≤ _
        rw [evalTermPure_subst, env_substZero_snd]
        exact evalTermPure_trimWit_le ρ ψ (sndNat w)
  | .disj φ ψ, w => by
      simp only [Sigma1bFormula.trimWit, Sigma1bFormula.witBound, evalTermPure_condSharp]
      split
      · rw [evalTermPure, evalTerm_pairTerm]
        apply pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ oneTerm
          (maxTerm φ.witBound ψ.witBound) (Nat.zero_le 1)
        change evalTermPure (consEnv w ρ) (φ.trimWit.subst (substZeroInPlace (sndTerm (.var 0)))) ≤ _
        rw [evalTermPure_subst, env_substZero_snd, evalTermPure, evalTerm_maxTerm]
        exact Nat.le_trans (evalTermPure_trimWit_le ρ φ (sndNat w)) (Nat.le_max_left _ _)
      · rw [evalTermPure, evalTerm_pairTerm]
        apply pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ oneTerm
          (maxTerm φ.witBound ψ.witBound) (Nat.le_refl 1)
        change evalTermPure (consEnv w ρ) (ψ.trimWit.subst (substZeroInPlace (sndTerm (.var 0)))) ≤ _
        rw [evalTermPure_subst, env_substZero_snd, evalTermPure, evalTerm_maxTerm]
        exact Nat.le_trans (evalTermPure_trimWit_le ρ ψ (sndNat w)) (Nat.le_max_right _ _)
  | .bEx b body, w => by
      simp only [Sigma1bFormula.trimWit, Sigma1bFormula.witBound]
      rw [evalTermPure, evalTerm_pairTerm]
      have hy : evalTermPure (consEnv w ρ) (minTerm (fstTerm (.var 0)) (b.rename Fin.succ)) ≤
          evalTermPure ρ b := by
        simp only [evalTermPure, evalTerm_minTerm, evalTerm_weaken]; exact Nat.min_le_right _ _
      apply pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ b (termUpperBound b body.witBound) hy
      set yCap := minTerm (fstTerm (.var 0)) (b.rename Fin.succ)
      change evalTermPure (consEnv w ρ)
        (body.trimWit.subst (Fin.cases (sndTerm (.var 0)) (Fin.cases yCap (fun i => .var i.succ)))) ≤ _
      rw [evalTermPure_subst]
      have henv : (fun i => evalTermPure (consEnv w ρ)
          (Fin.cases (sndTerm (.var 0)) (Fin.cases yCap (fun j => .var j.succ)) i)) =
          consEnv (sndNat w) (consEnv (evalTermPure (consEnv w ρ) yCap) ρ) := by
        funext i; cases i using Fin.cases with
        | zero => exact evalTerm_sndTerm defaultOracleFamily (consEnv w ρ) (.var 0)
        | succ j => cases j using Fin.cases <;> rfl
      rw [henv]
      exact Nat.le_trans (evalTermPure_trimWit_le (consEnv (evalTermPure (consEnv w ρ) yCap) ρ)
        body (sndNat w)) (evalTermPure_le_termUpperBound ρ b body.witBound hy)

/-- Validity preservation for `trimWit`: trimming a valid `Σᵇ₁` witness yields a valid witness. -/
theorem evalSharp_checkWit_trimWit {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (φ : Sigma1bFormula ctx) (w : Nat),
      evalSharp (consEnv w ρ) φ.checkWitForm = true →
      evalSharp (consEnv (evalTermPure (consEnv w ρ) φ.trimWit) ρ) φ.checkWitForm = true
  | .sharp q, w, h => by
      simp only [Sigma1bFormula.checkWitForm, evalSharp_weaken] at h ⊢; exact h
  | .conj φ ψ, w, h => by
      simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true, evalSharp_subst,
        env_substZero_fst, env_substZero_snd] at h ⊢
      have hpair : evalTermPure (consEnv w ρ) (Sigma1bFormula.conj φ ψ).trimWit =
          pairNat (evalTermPure (consEnv (fstNat w) ρ) φ.trimWit)
            (evalTermPure (consEnv (sndNat w) ρ) ψ.trimWit) := by
        simp only [Sigma1bFormula.trimWit]
        rw [evalTermPure, evalTerm_pairTerm]
        congr 1
        · change evalTermPure (consEnv w ρ) (φ.trimWit.subst (substZeroInPlace (fstTerm (.var 0)))) = _
          rw [evalTermPure_subst, env_substZero_fst]
        · change evalTermPure (consEnv w ρ) (ψ.trimWit.subst (substZeroInPlace (sndTerm (.var 0)))) = _
          rw [evalTermPure_subst, env_substZero_snd]
      rw [hpair, fstNat_pairNat, sndNat_pairNat]
      exact ⟨evalSharp_checkWit_trimWit ρ φ (fstNat w) h.1,
        evalSharp_checkWit_trimWit ρ ψ (sndNat w) h.2⟩
  | .disj φ ψ, w, h => by
      simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
        evalSharp_subst, env_substZero_snd] at h ⊢
      have hfstw : evalTermPure (consEnv w ρ) (fstTerm (.var 0)) = fstNat w :=
        evalTerm_fstTerm defaultOracleFamily (consEnv w ρ) (.var 0)
      have hz0 : evalTermPure (consEnv w ρ) zeroTerm = 0 := rfl
      rw [hfstw, hz0] at h
      rcases h with ⟨htag, h1⟩ | ⟨htag, h2⟩
      · have ht0 : fstNat w = 0 := of_decide_eq_true htag
        have htrim : evalTermPure (consEnv w ρ) (Sigma1bFormula.disj φ ψ).trimWit =
            pairNat 0 (evalTermPure (consEnv (sndNat w) ρ) φ.trimWit) := by
          simp only [Sigma1bFormula.trimWit, evalTermPure_condSharp, evalSharp, hfstw, hz0, ht0,
            decide_true, ↓reduceIte]
          rw [evalTermPure, evalTerm_pairTerm, evalTerm_zeroTerm]
          congr 1
          change evalTermPure (consEnv w ρ) (φ.trimWit.subst (substZeroInPlace (sndTerm (.var 0)))) = _
          rw [evalTermPure_subst, env_substZero_snd]
        rw [htrim, sndNat_pairNat]
        left
        refine ⟨?_, evalSharp_checkWit_trimWit ρ φ (sndNat w) h1⟩
        have hf0 : evalTermPure (consEnv (pairNat 0 (evalTermPure (consEnv (sndNat w) ρ) φ.trimWit)) ρ)
            (fstTerm (.var 0)) = 0 := by
          rw [evalTermPure, evalTerm_fstTerm]; exact fstNat_pairNat _ _
        rw [hf0]; rfl
      · have hne : fstNat w ≠ 0 := by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at htag; exact htag
        have htrim : evalTermPure (consEnv w ρ) (Sigma1bFormula.disj φ ψ).trimWit =
            pairNat 1 (evalTermPure (consEnv (sndNat w) ρ) ψ.trimWit) := by
          simp only [Sigma1bFormula.trimWit, evalTermPure_condSharp, evalSharp, hfstw, hz0, hne,
            decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm]
          congr 1
          change evalTermPure (consEnv w ρ) (ψ.trimWit.subst (substZeroInPlace (sndTerm (.var 0)))) = _
          rw [evalTermPure_subst, env_substZero_snd]
        rw [htrim, sndNat_pairNat]
        right
        refine ⟨?_, evalSharp_checkWit_trimWit ρ ψ (sndNat w) h2⟩
        have hf1 : evalTermPure (consEnv (pairNat 1 (evalTermPure (consEnv (sndNat w) ρ) ψ.trimWit)) ρ)
            (fstTerm (.var 0)) = 1 := by
          rw [evalTermPure, evalTerm_fstTerm]; exact fstNat_pairNat _ _
        rw [hf1]; rfl
  | .bEx b body, w, h => by
      simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true, decide_eq_true_eq,
        evalSharp_subst, env_substBEx] at h ⊢
      have hfstw : evalTermPure (consEnv w ρ) (fstTerm (.var 0)) = fstNat w :=
        evalTerm_fstTerm defaultOracleFamily (consEnv w ρ) (.var 0)
      have hb : evalTermPure (consEnv w ρ) (b.rename Fin.succ) = evalTermPure ρ b :=
        evalTermPure_weaken w ρ b
      rw [hfstw, hb] at h
      have hycap : evalTermPure (consEnv w ρ) (minTerm (fstTerm (.var 0)) (b.rename Fin.succ)) =
          fstNat w := by
        simp only [evalTermPure, evalTerm_minTerm, evalTerm_fstTerm, evalTerm_weaken, consEnv_zero]
        exact nat_min_eq_left h.1
      have htrim : evalTermPure (consEnv w ρ) (Sigma1bFormula.bEx b body).trimWit =
          pairNat (fstNat w) (evalTermPure (consEnv (sndNat w) (consEnv (fstNat w) ρ)) body.trimWit) := by
        simp only [Sigma1bFormula.trimWit]
        rw [evalTermPure, evalTerm_pairTerm]
        change pairNat (evalTermPure (consEnv w ρ) (minTerm (fstTerm (.var 0)) (b.rename Fin.succ))) _ = _
        rw [hycap]
        congr 1
        set yCap := minTerm (fstTerm (.var 0)) (b.rename Fin.succ)
        change evalTermPure (consEnv w ρ)
          (body.trimWit.subst (Fin.cases (sndTerm (.var 0)) (Fin.cases yCap (fun i => .var i.succ)))) = _
        rw [evalTermPure_subst]
        congr 1; funext i; cases i using Fin.cases with
        | zero => exact evalTerm_sndTerm defaultOracleFamily (consEnv w ρ) (.var 0)
        | succ j =>
            cases j using Fin.cases with
            | zero => exact hycap
            | succ k => rfl
      rw [htrim, fstNat_pairNat, sndNat_pairNat]
      have hf' : evalTermPure (consEnv (pairNat (fstNat w)
          (evalTermPure (consEnv (sndNat w) (consEnv (fstNat w) ρ)) body.trimWit)) ρ)
          (fstTerm (.var 0)) = fstNat w := by
        rw [evalTermPure, evalTerm_fstTerm]; exact fstNat_pairNat _ _
      have hb' : evalTermPure (consEnv (pairNat (fstNat w)
          (evalTermPure (consEnv (sndNat w) (consEnv (fstNat w) ρ)) body.trimWit)) ρ)
          (b.rename Fin.succ) = evalTermPure ρ b := evalTermPure_weaken _ ρ b
      rw [hf', hb']
      exact ⟨h.1, evalSharp_checkWit_trimWit (consEnv (fstNat w) ρ) body (sndNat w) h.2⟩

/-- Recursive `PV₁` term swapping positions `n` and `n + 1` in a `listConj` witness. -/
def swapConjTerm {ctx : Nat} : Nat → PV1Term false ctx → PV1Term false ctx
  | 0, w => pairTerm (fstTerm (sndTerm w)) (pairTerm (fstTerm w) (sndTerm (sndTerm w)))
  | n + 1, w => pairTerm (fstTerm w) (swapConjTerm n (sndTerm w))

/-- Soundness of `swapConjTerm`: transforms a witness of `Γ₁ ++ ψ :: φ :: Γ₂` into a witness of
`Γ₁ ++ φ :: ψ :: Γ₂`. -/
theorem evalSharp_swapConjTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (Γ₁ Γ₂ : List (Sigma1bFormula ctx)) (φ ψ : Sigma1bFormula ctx) (w : PV1Term false ctx)
    (hw : evalSharp (consEnv (evalTermPure ρ w) ρ)
      (listConj (Γ₁ ++ ψ :: φ :: Γ₂)).checkWitForm = true) :
    evalSharp (consEnv (evalTermPure ρ (swapConjTerm Γ₁.length w)) ρ)
      (listConj (Γ₁ ++ φ :: ψ :: Γ₂)).checkWitForm = true := by
  induction Γ₁ generalizing w with
  | nil =>
      simp only [List.nil_append, List.length_nil, swapConjTerm, listConj,
        Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true, evalSharp_subst,
        env_substZero_fst, env_substZero_snd] at hw ⊢
      have hp : evalTermPure ρ (pairTerm (fstTerm (sndTerm w))
          (pairTerm (fstTerm w) (sndTerm (sndTerm w)))) =
          pairNat (fstNat (sndNat (evalTermPure ρ w)))
            (pairNat (fstNat (evalTermPure ρ w)) (sndNat (sndNat (evalTermPure ρ w)))) := by
        simp only [evalTermPure, evalTerm_pairTerm, evalTerm_fstTerm, evalTerm_sndTerm]
      rw [hp, fstNat_pairNat, sndNat_pairNat, fstNat_pairNat, sndNat_pairNat]
      exact ⟨hw.2.1, hw.1, hw.2.2⟩
  | cons γ Γ₁ ih =>
      simp only [List.cons_append, List.length_cons, swapConjTerm, listConj,
        Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true, evalSharp_subst,
        env_substZero_fst, env_substZero_snd] at hw ⊢
      have hp : evalTermPure ρ (pairTerm (fstTerm w) (swapConjTerm Γ₁.length (sndTerm w))) =
          pairNat (fstNat (evalTermPure ρ w))
            (evalTermPure ρ (swapConjTerm Γ₁.length (sndTerm w))) := by
        simp only [evalTermPure, evalTerm_pairTerm, evalTerm_fstTerm]
      rw [hp, fstNat_pairNat, sndNat_pairNat]
      refine ⟨hw.1, ih (sndTerm w) ?_⟩
      have hs : evalTermPure ρ (sndTerm w) = sndNat (evalTermPure ρ w) :=
        evalTerm_sndTerm defaultOracleFamily ρ w
      rw [hs]; exact hw.2

/-- Recursive `PV₁` term swapping positions `n` and `n + 1` in a `listDisj` witness. -/
def swapDisjTerm {ctx : Nat} : Nat → PV1Term false ctx → PV1Term false ctx
  | 0, w =>
      condSharp (.eq (fstTerm w) zeroTerm)
        (pairTerm oneTerm (pairTerm zeroTerm (sndTerm w)))
        (condSharp (.eq (fstTerm (sndTerm w)) zeroTerm)
          (pairTerm zeroTerm (sndTerm (sndTerm w)))
          (pairTerm oneTerm (pairTerm oneTerm (sndTerm (sndTerm w)))))
  | n + 1, w =>
      condSharp (.eq (fstTerm w) zeroTerm) w (pairTerm oneTerm (swapDisjTerm n (sndTerm w)))

/-- Soundness of `swapDisjTerm`: transforms a witness of `Δ₁ ++ φ :: ψ :: Δ₂` into a witness of
`Δ₁ ++ ψ :: φ :: Δ₂`. -/
theorem evalSharp_swapDisjTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (Δ₁ Δ₂ : List (Sigma1bFormula ctx)) (φ ψ : Sigma1bFormula ctx) (w : PV1Term false ctx)
    (hw : evalSharp (consEnv (evalTermPure ρ w) ρ)
      (listDisj (Δ₁ ++ φ :: ψ :: Δ₂)).checkWitForm = true) :
    evalSharp (consEnv (evalTermPure ρ (swapDisjTerm Δ₁.length w)) ρ)
      (listDisj (Δ₁ ++ ψ :: φ :: Δ₂)).checkWitForm = true := by
  induction Δ₁ generalizing w with
  | nil =>
      simp only [List.nil_append, List.length_nil, swapDisjTerm, listDisj,
        Sigma1bFormula.checkWitForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
        evalSharp_subst, env_substZero_snd] at hw ⊢
      have hfw : evalTermPure ρ (fstTerm w) = fstNat (evalTermPure ρ w) :=
        evalTerm_fstTerm defaultOracleFamily ρ w
      have hsw : evalTermPure ρ (sndTerm w) = sndNat (evalTermPure ρ w) :=
        evalTerm_sndTerm defaultOracleFamily ρ w
      have hfsw : evalTermPure ρ (fstTerm (sndTerm w)) = fstNat (sndNat (evalTermPure ρ w)) := by
        rw [evalTermPure, evalTerm_fstTerm, evalTerm_sndTerm]; rfl
      have hz0 : evalTermPure ρ zeroTerm = 0 := rfl
      have hfw0 : evalTermPure (consEnv (evalTermPure ρ w) ρ) (fstTerm (.var 0)) =
          fstNat (evalTermPure ρ w) := evalTerm_fstTerm defaultOracleFamily _ (.var 0)
      have hfsw0 : evalTermPure (consEnv (sndNat (evalTermPure ρ w)) ρ) (fstTerm (.var 0)) =
          fstNat (sndNat (evalTermPure ρ w)) := evalTerm_fstTerm defaultOracleFamily _ (.var 0)
      rw [hfw0, hfsw0] at hw
      change (decide (fstNat (evalTermPure ρ w) = 0) = true ∧ _) ∨
        ((!decide (fstNat (evalTermPure ρ w) = 0)) = true ∧
          ((decide (fstNat (sndNat (evalTermPure ρ w)) = 0) = true ∧ _) ∨
            ((!decide (fstNat (sndNat (evalTermPure ρ w)) = 0)) = true ∧ _))) at hw
      rcases hw with ⟨ht0, hφ⟩ | ⟨hne0, ⟨ht1, hψ⟩ | ⟨hne1, hΔ⟩⟩
      · have h0 : fstNat (evalTermPure ρ w) = 0 := of_decide_eq_true ht0
        have hout : evalTermPure ρ (condSharp (.eq (fstTerm w) zeroTerm)
            (pairTerm oneTerm (pairTerm zeroTerm (sndTerm w)))
            (condSharp (.eq (fstTerm (sndTerm w)) zeroTerm)
              (pairTerm zeroTerm (sndTerm (sndTerm w)))
              (pairTerm oneTerm (pairTerm oneTerm (sndTerm (sndTerm w)))))) =
            pairNat 1 (pairNat 0 (sndNat (evalTermPure ρ w))) := by
          rw [evalTermPure_condSharp]
          simp only [evalSharp, hfw, hz0, h0, decide_true, ↓reduceIte]
          simp only [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm, evalTerm_zeroTerm,
            evalTerm_sndTerm]
        rw [hout, sndNat_pairNat, sndNat_pairNat]
        right
        have h1' : evalTermPure (consEnv (pairNat 1 (pairNat 0 (sndNat (evalTermPure ρ w)))) ρ)
            (fstTerm (.var 0)) = 1 := by
          rw [evalTermPure, evalTerm_fstTerm]; exact fstNat_pairNat _ _
        have h2' : evalTermPure (consEnv (pairNat 0 (sndNat (evalTermPure ρ w))) ρ)
            (fstTerm (.var 0)) = 0 := by
          rw [evalTermPure, evalTerm_fstTerm]; exact fstNat_pairNat _ _
        rw [h1', h2']
        exact ⟨rfl, Or.inl ⟨rfl, hφ⟩⟩
      · have h0 : fstNat (evalTermPure ρ w) ≠ 0 := by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hne0; exact hne0
        have h1 : fstNat (sndNat (evalTermPure ρ w)) = 0 := of_decide_eq_true ht1
        have hout : evalTermPure ρ (condSharp (.eq (fstTerm w) zeroTerm)
            (pairTerm oneTerm (pairTerm zeroTerm (sndTerm w)))
            (condSharp (.eq (fstTerm (sndTerm w)) zeroTerm)
              (pairTerm zeroTerm (sndTerm (sndTerm w)))
              (pairTerm oneTerm (pairTerm oneTerm (sndTerm (sndTerm w)))))) =
            pairNat 0 (sndNat (sndNat (evalTermPure ρ w))) := by
          rw [evalTermPure_condSharp]
          simp only [evalSharp, hfw, hz0, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [evalTermPure_condSharp]
          simp only [evalSharp, hfsw, hz0, h1, decide_true, ↓reduceIte]
          simp only [evalTermPure, evalTerm_pairTerm, evalTerm_zeroTerm, evalTerm_sndTerm]
        rw [hout, sndNat_pairNat]
        left
        have h1' : evalTermPure (consEnv (pairNat 0 (sndNat (sndNat (evalTermPure ρ w)))) ρ)
            (fstTerm (.var 0)) = 0 := by
          rw [evalTermPure, evalTerm_fstTerm]; exact fstNat_pairNat _ _
        rw [h1']; exact ⟨rfl, hψ⟩
      · have h0 : fstNat (evalTermPure ρ w) ≠ 0 := by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hne0; exact hne0
        have h1 : fstNat (sndNat (evalTermPure ρ w)) ≠ 0 := by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hne1; exact hne1
        have hout : evalTermPure ρ (condSharp (.eq (fstTerm w) zeroTerm)
            (pairTerm oneTerm (pairTerm zeroTerm (sndTerm w)))
            (condSharp (.eq (fstTerm (sndTerm w)) zeroTerm)
              (pairTerm zeroTerm (sndTerm (sndTerm w)))
              (pairTerm oneTerm (pairTerm oneTerm (sndTerm (sndTerm w)))))) =
            pairNat 1 (pairNat 1 (sndNat (sndNat (evalTermPure ρ w)))) := by
          rw [evalTermPure_condSharp]
          simp only [evalSharp, hfw, hz0, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [evalTermPure_condSharp]
          simp only [evalSharp, hfsw, hz0, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
          simp only [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm, evalTerm_sndTerm]
        rw [hout, sndNat_pairNat, sndNat_pairNat]
        right
        have h1' : evalTermPure (consEnv (pairNat 1 (pairNat 1 (sndNat (sndNat (evalTermPure ρ w))))) ρ)
            (fstTerm (.var 0)) = 1 := by
          rw [evalTermPure, evalTerm_fstTerm]; exact fstNat_pairNat _ _
        have h2' : evalTermPure (consEnv (pairNat 1 (sndNat (sndNat (evalTermPure ρ w)))) ρ)
            (fstTerm (.var 0)) = 1 := by
          rw [evalTermPure, evalTerm_fstTerm]; exact fstNat_pairNat _ _
        rw [h1', h2']
        exact ⟨rfl, Or.inr ⟨rfl, hΔ⟩⟩
  | cons δ Δ₁ ih =>
      simp only [List.cons_append, List.length_cons, swapDisjTerm, listDisj,
        Sigma1bFormula.checkWitForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
        evalSharp_subst, env_substZero_snd] at hw ⊢
      have hfw : evalTermPure ρ (fstTerm w) = fstNat (evalTermPure ρ w) :=
        evalTerm_fstTerm defaultOracleFamily ρ w
      have hz0 : evalTermPure ρ zeroTerm = 0 := rfl
      have hfw0 : evalTermPure (consEnv (evalTermPure ρ w) ρ) (fstTerm (.var 0)) =
          fstNat (evalTermPure ρ w) := evalTerm_fstTerm defaultOracleFamily _ (.var 0)
      rw [hfw0] at hw
      change (decide (fstNat (evalTermPure ρ w) = 0) = true ∧ _) ∨
        ((!decide (fstNat (evalTermPure ρ w) = 0)) = true ∧ _) at hw
      rcases hw with ⟨ht0, hδ⟩ | ⟨hne0, hrest⟩
      · have h0 : fstNat (evalTermPure ρ w) = 0 := of_decide_eq_true ht0
        have hout : evalTermPure ρ (condSharp (.eq (fstTerm w) zeroTerm) w
            (pairTerm oneTerm (swapDisjTerm Δ₁.length (sndTerm w)))) = evalTermPure ρ w := by
          rw [evalTermPure_condSharp]
          simp only [evalSharp, hfw, hz0, h0, decide_true, ↓reduceIte]
        rw [hout, hfw0]
        exact Or.inl ⟨ht0, hδ⟩
      · have h0 : fstNat (evalTermPure ρ w) ≠ 0 := by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hne0; exact hne0
        have hout : evalTermPure ρ (condSharp (.eq (fstTerm w) zeroTerm) w
            (pairTerm oneTerm (swapDisjTerm Δ₁.length (sndTerm w)))) =
            pairNat 1 (evalTermPure ρ (swapDisjTerm Δ₁.length (sndTerm w))) := by
          rw [evalTermPure_condSharp]
          simp only [evalSharp, hfw, hz0, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
          simp only [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm]
        rw [hout, sndNat_pairNat]
        right
        have h1' : evalTermPure (consEnv (pairNat 1 (evalTermPure ρ
            (swapDisjTerm Δ₁.length (sndTerm w)))) ρ) (fstTerm (.var 0)) = 1 := by
          rw [evalTermPure, evalTerm_fstTerm]; exact fstNat_pairNat _ _
        rw [h1']
        refine ⟨rfl, ih (sndTerm w) ?_⟩
        have hs : evalTermPure ρ (sndTerm w) = sndNat (evalTermPure ρ w) :=
          evalTerm_sndTerm defaultOracleFamily ρ w
        rw [hs]; exact hrest

/-- Semantic witnessing predicate for a `T¹₂` sequent `Γ ⊢ Δ`: a `PV1PLSInstance (ctx + 1)`
taking `(wΓ, ρ)` witnesses `Γ ⊢ Δ` when for every valid `listConj Γ` witness `wΓ` and every
local optimum `s`, `P.proj(s, wΓ, ρ)` is a valid `listDisj Δ` witness. -/
def WitnessesSequent {ctx : Nat} (Γ Δ : List (Sigma1bFormula ctx))
    (P : PV1PLSInstance (ctx + 1)) : Prop :=
  ∀ (ρ : Fin ctx → Nat) (wΓ : Nat) (s : Nat),
    evalSharp (consEnv wΓ ρ) (listConj Γ).checkWitForm = true →
    P.IsLocalOpt (consEnv wΓ ρ) s →
    evalSharp (consEnv (evalTermPure (consEnv s (consEnv wΓ ρ)) P.proj) ρ)
      (listDisj Δ).checkWitForm = true

/-- **Combinator 1 (`plsTrivial`):** One-state constant-projection `PLS` instance returning `wOut`. -/
def plsTrivial {ctx : Nat} (wOut : PV1Term false ctx) : PV1PLSInstance ctx where
  bound := zeroTerm
  initRaw := zeroTerm
  cost := zeroTerm
  nextRaw := zeroTerm
  proj := wOut.rename Fin.succ

/-- Projection value of `plsTrivial` at any state `s`. -/
theorem plsTrivial_proj {ctx : Nat} (wOut : PV1Term false ctx) (ρ : Fin ctx → Nat) (s : Nat) :
    evalTermPure (consEnv s ρ) (plsTrivial wOut).proj = evalTermPure ρ wOut :=
  evalTermPure_weaken s ρ wOut

/-- **Combinator 2a (`plsSubst`):** Parameter substitution into a `PV1PLSInstance`. -/
def plsSubst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (P : PV1PLSInstance ctx₁) : PV1PLSInstance ctx₂ where
  bound := P.bound.subst σ
  initRaw := P.initRaw.subst σ
  cost := P.cost.subst (liftSubst σ)
  nextRaw := P.nextRaw.subst (liftSubst σ)
  proj := P.proj.subst (liftSubst σ)

/-- Helper evaluating a lifted substitution in `consEnv s ρ`. -/
private theorem env_liftSubst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (ρ : Fin ctx₂ → Nat) (s : Nat) :
    (fun i => evalTermPure (consEnv s ρ) (liftSubst σ i)) =
      consEnv s (fun i => evalTermPure ρ (σ i)) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => exact evalTermPure_weaken s ρ (σ j)

/-- `plsSubst` preserves local optimality under environment pullback. -/
theorem plsSubst_isLocalOpt {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (P : PV1PLSInstance ctx₁) (ρ : Fin ctx₂ → Nat) (s : Nat) :
    (plsSubst σ P).IsLocalOpt ρ s ↔ P.IsLocalOpt (fun i => evalTermPure ρ (σ i)) s := by
  simp only [PV1PLSInstance.IsLocalOpt, plsSubst, PV1PLSInstance.next, evalTermPure_subst,
    env_liftSubst]
  have hnext : evalTermPure (consEnv s ρ) (minTerm (P.nextRaw.subst (liftSubst σ))
      ((P.bound.subst σ).rename Fin.succ)) =
      evalTermPure (consEnv s (fun i => evalTermPure ρ (σ i)))
        (minTerm P.nextRaw (P.bound.rename Fin.succ)) := by
    simp only [evalTermPure, evalTerm_minTerm, evalTerm_subst, evalTerm_weaken]
    change Nat.min (evalTermPure (fun i => evalTermPure (consEnv s ρ) (liftSubst σ i)) P.nextRaw) _ = _
    rw [env_liftSubst]; rfl
  rw [hnext]

/-- Projection value of `plsSubst`. -/
theorem plsSubst_proj {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (P : PV1PLSInstance ctx₁) (ρ : Fin ctx₂ → Nat) (s : Nat) :
    evalTermPure (consEnv s ρ) (plsSubst σ P).proj =
      evalTermPure (consEnv s (fun i => evalTermPure ρ (σ i))) P.proj := by
  simp only [plsSubst, evalTermPure_subst, env_liftSubst]

/-- **Combinator 2b (`plsMapProj`):** Post-compose a `PV₁` term `f(out, ρ)` onto `P.proj`. -/
def plsMapProj {ctx : Nat} (f : PV1Term false (ctx + 1)) (P : PV1PLSInstance ctx) :
    PV1PLSInstance ctx where
  bound := P.bound
  initRaw := P.initRaw
  cost := P.cost
  nextRaw := P.nextRaw
  proj := f.subst (substZeroInPlace P.proj)

/-- `plsMapProj` leaves local optimality unchanged. -/
theorem plsMapProj_isLocalOpt {ctx : Nat} (f : PV1Term false (ctx + 1)) (P : PV1PLSInstance ctx)
    (ρ : Fin ctx → Nat) (s : Nat) :
    (plsMapProj f P).IsLocalOpt ρ s ↔ P.IsLocalOpt ρ s := Iff.rfl

/-- Projection value of `plsMapProj`. -/
theorem plsMapProj_proj {ctx : Nat} (f : PV1Term false (ctx + 1)) (P : PV1PLSInstance ctx)
    (ρ : Fin ctx → Nat) (s : Nat) :
    evalTermPure (consEnv s ρ) (plsMapProj f P).proj =
      evalTermPure (consEnv (evalTermPure (consEnv s ρ) P.proj) ρ) f := by
  simp only [plsMapProj, evalTermPure_subst]
  congr 1; funext i; cases i using Fin.cases <;> rfl

/-- **Combinator 3 (`plsBranch`):** Branch between two `PV1PLSInstance`s on a sharply bounded
condition `c : PV1SharpFormula ctx`. -/
def plsBranch {ctx : Nat} (c : PV1SharpFormula ctx) (P₁ P₂ : PV1PLSInstance ctx) :
    PV1PLSInstance ctx where
  bound := condSharp c P₁.bound P₂.bound
  initRaw := condSharp c P₁.initRaw P₂.initRaw
  cost := condSharp (c.rename Fin.succ) P₁.cost P₂.cost
  nextRaw := condSharp (c.rename Fin.succ) P₁.nextRaw P₂.nextRaw
  proj := condSharp (c.rename Fin.succ) P₁.proj P₂.proj

/-- Specification of `plsBranch`: behaves identically to `P₁` when `c` holds and `P₂` otherwise. -/
theorem plsBranch_spec {ctx : Nat} (c : PV1SharpFormula ctx) (P₁ P₂ : PV1PLSInstance ctx)
    (ρ : Fin ctx → Nat) (s : Nat) :
    (evalSharp ρ c = true →
      ((plsBranch c P₁ P₂).IsLocalOpt ρ s ↔ P₁.IsLocalOpt ρ s) ∧
      evalTermPure (consEnv s ρ) (plsBranch c P₁ P₂).proj = evalTermPure (consEnv s ρ) P₁.proj) ∧
    (evalSharp ρ c = false →
      ((plsBranch c P₁ P₂).IsLocalOpt ρ s ↔ P₂.IsLocalOpt ρ s) ∧
      evalTermPure (consEnv s ρ) (plsBranch c P₁ P₂).proj = evalTermPure (consEnv s ρ) P₂.proj) := by
  constructor
  · intro hc
    have hnext : evalTermPure (consEnv s ρ) (plsBranch c P₁ P₂).next =
        evalTermPure (consEnv s ρ) P₁.next := by
      simp only [PV1PLSInstance.next, plsBranch, evalTermPure, evalTerm_minTerm, evalTerm_weaken]
      change Nat.min (evalTermPure (consEnv s ρ) (condSharp (c.rename Fin.succ) P₁.nextRaw P₂.nextRaw))
        (evalTermPure ρ (condSharp c P₁.bound P₂.bound)) = _
      simp only [evalTermPure_condSharp, evalSharp_weaken, hc, ↓reduceIte]; rfl
    refine ⟨?_, ?_⟩
    · simp only [PV1PLSInstance.IsLocalOpt]
      rw [hnext]
      simp only [plsBranch, evalTermPure_condSharp, evalSharp_weaken, hc, ↓reduceIte]
    · simp only [plsBranch, evalTermPure_condSharp, evalSharp_weaken, hc, ↓reduceIte]
  · intro hc
    have hnext : evalTermPure (consEnv s ρ) (plsBranch c P₁ P₂).next =
        evalTermPure (consEnv s ρ) P₂.next := by
      simp only [PV1PLSInstance.next, plsBranch, evalTermPure, evalTerm_minTerm, evalTerm_weaken]
      change Nat.min (evalTermPure (consEnv s ρ) (condSharp (c.rename Fin.succ) P₁.nextRaw P₂.nextRaw))
        (evalTermPure ρ (condSharp c P₁.bound P₂.bound)) = _
      simp only [evalTermPure_condSharp, evalSharp_weaken, hc, Bool.false_eq_true, ↓reduceIte]; rfl
    refine ⟨?_, ?_⟩
    · simp only [PV1PLSInstance.IsLocalOpt]
      rw [hnext]
      simp only [plsBranch, evalTermPure_condSharp, evalSharp_weaken, hc, Bool.false_eq_true,
        ↓reduceIte]
    · simp only [plsBranch, evalTermPure_condSharp, evalSharp_weaken, hc, Bool.false_eq_true,
        ↓reduceIte]

/-- **Combinator 4 (`plsSeqCompose`):** Two-stage lexicographic `PLS` composition via
`packCostTerm` (shared engine for `Σᵇ₁`-cut and `Σᵇ₁` conjunction-right).
Stage 0 solves `P₁`; at a local optimum `s₁` where `stopCond(P₁.proj(s₁))` fails, it transitions
to Stage 1 carrying `v = passVal(P₁.proj(s₁))` (validated by `validV`) and solves `P₂(v, ρ)`.
Invalid states receive top cost `2` and jump to Stage 0's `init`, so no invalid state is ever
locally optimal. -/
def plsSeqCompose {ctx : Nat}
    (P₁ : PV1PLSInstance ctx)
    (stopCond : PV1SharpFormula (ctx + 1))
    (passVal : PV1Term false (ctx + 1))
    (validV : PV1SharpFormula (ctx + 1))
    (P₂ : PV1PLSInstance (ctx + 1))
    (proj0 : PV1Term false (ctx + 1))
    (proj1 : PV1Term false (ctx + 2)) : PV1PLSInstance ctx :=
  let vMax : PV1Term false ctx := termUpperBound P₁.bound (passVal.subst (substZeroInPlace P₁.proj))
  let b2Max : PV1Term false ctx := termUpperBound vMax P₂.bound
  let wRef : PV1Term false ctx := maxTerm P₁.costBound (termUpperBound vMax P₂.costBound)
  -- State unpacking in context (s, ρ)
  let st : PV1Term false (ctx + 1) := fstTerm (.var 0)
  let pay : PV1Term false (ctx + 1) := sndTerm (.var 0)
  let vTerm : PV1Term false (ctx + 1) := fstTerm pay
  let s2Term : PV1Term false (ctx + 1) := sndTerm pay
  let sub1 : Fin (ctx + 1) → PV1Term false (ctx + 1) := substZeroInPlace pay
  let subV : Fin (ctx + 1) → PV1Term false (ctx + 1) := substZeroInPlace vTerm
  let sub2 : Fin (ctx + 2) → PV1Term false (ctx + 1) :=
    Fin.cases s2Term (Fin.cases vTerm (fun i => .var i.succ))
  let valid0 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq st zeroTerm) (.le pay (P₁.bound.rename Fin.succ))
  let valid1 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq st oneTerm)
      (.conj (.le vTerm (vMax.rename Fin.succ))
        (.conj (validV.subst subV) (.le s2Term (P₂.bound.subst subV))))
  let out1 : PV1Term false (ctx + 1) := P₁.proj.subst sub1
  let vPass : PV1Term false (ctx + 1) := passVal.subst (substZeroInPlace out1)
  let subPass : Fin (ctx + 1) → PV1Term false (ctx + 1) := substZeroInPlace vPass
  let initPair : PV1Term false ctx := pairTerm zeroTerm P₁.init
  { bound := pairBoundTerm oneTerm (maxTerm P₁.bound (pairBoundTerm vMax b2Max))
    initRaw := initPair
    cost :=
      condSharp valid0
        (packCostTerm (wRef.rename Fin.succ) oneTerm (P₁.cost.subst sub1))
        (condSharp valid1
          (packCostTerm (wRef.rename Fin.succ) zeroTerm (P₂.cost.subst sub2))
          (packCostTerm (wRef.rename Fin.succ) (succTerm oneTerm) zeroTerm))
    nextRaw :=
      condSharp valid0
        (condSharp (P₁.isLocalOptForm.subst sub1)
          (condSharp (stopCond.subst (substZeroInPlace out1))
            (.var 0)
            (pairTerm oneTerm (pairTerm vPass (P₂.init.subst subPass))))
          (pairTerm zeroTerm (P₁.next.subst sub1)))
        (condSharp valid1
          (pairTerm oneTerm (pairTerm vTerm (P₂.next.subst sub2)))
          (initPair.rename Fin.succ))
    proj :=
      condSharp (.eq st zeroTerm)
        (proj0.subst (substZeroInPlace out1))
        (proj1.subst (Fin.cases (P₂.proj.subst sub2) (Fin.cases vTerm (fun i => .var i.succ)))) }

/-- Helper evaluating `fst(.var 0)` in `consEnv x ρ`. -/
private theorem evalTermPure_fst0 {ctx : Nat} (x : Nat) (ρ : Fin ctx → Nat) :
    evalTermPure (consEnv x ρ) (fstTerm (.var 0)) = fstNat x := by
  simp only [evalTermPure, evalTerm_fstTerm, evalTerm_var, consEnv_zero]

/-- Helper evaluating `snd(.var 0)` in `consEnv x ρ`. -/
private theorem evalTermPure_snd0 {ctx : Nat} (x : Nat) (ρ : Fin ctx → Nat) :
    evalTermPure (consEnv x ρ) (sndTerm (.var 0)) = sndNat x := by
  simp only [evalTermPure, evalTerm_sndTerm, evalTerm_var, consEnv_zero]

/-- Helper evaluating `fst(snd(.var 0))` in `consEnv x ρ`. -/
private theorem evalTermPure_fstSnd0 {ctx : Nat} (x : Nat) (ρ : Fin ctx → Nat) :
    evalTermPure (consEnv x ρ) (fstTerm (sndTerm (.var 0))) = fstNat (sndNat x) := by
  simp only [evalTermPure, evalTerm_fstTerm, evalTerm_sndTerm, evalTerm_var, consEnv_zero]

/-- Helper evaluating `snd(snd(.var 0))` in `consEnv x ρ`. -/
private theorem evalTermPure_sndSnd0 {ctx : Nat} (x : Nat) (ρ : Fin ctx → Nat) :
    evalTermPure (consEnv x ρ) (sndTerm (sndTerm (.var 0))) = sndNat (sndNat x) := by
  simp only [evalTermPure, evalTerm_sndTerm, evalTerm_var, consEnv_zero]

/-- Pure-evaluation wrapper for `evalTerm_packCostTerm`. -/
private theorem evalTermPure_packCostTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (wRef hi lo : PV1Term false ctx) (hlo : evalTermPure ρ lo < 2 ^ bitLen (evalTermPure ρ wRef)) :
    evalTermPure ρ (packCostTerm wRef hi lo) =
      evalTermPure ρ hi * 2 ^ bitLen (evalTermPure ρ wRef) + evalTermPure ρ lo :=
  evalTerm_packCostTerm defaultOracleFamily ρ wRef hi lo hlo

/-- **Specification of `plsSeqCompose`:** Every local optimum `s` of `plsSeqCompose` is either
a Stage-0 local optimum `s₁` of `P₁` satisfying `stopCond(P₁.proj(s₁))` (with output `proj0`),
or a Stage-1 local optimum `(v, s₂)` satisfying `validV(v)` and `P₂.IsLocalOpt (consEnv v ρ) s₂`
(with output `proj1`), provided `P₁`'s non-stopping local optima always satisfy `validV(passVal)`. -/
theorem plsSeqCompose_spec {ctx : Nat}
    (P₁ : PV1PLSInstance ctx)
    (stopCond : PV1SharpFormula (ctx + 1))
    (passVal : PV1Term false (ctx + 1))
    (validV : PV1SharpFormula (ctx + 1))
    (P₂ : PV1PLSInstance (ctx + 1))
    (proj0 : PV1Term false (ctx + 1))
    (proj1 : PV1Term false (ctx + 2))
    (ρ : Fin ctx → Nat)
    (hBridge : ∀ s₁ : Nat, P₁.IsLocalOpt ρ s₁ →
      evalSharp (consEnv (evalTermPure (consEnv s₁ ρ) P₁.proj) ρ) stopCond = false →
      evalSharp (consEnv (evalTermPure (consEnv (evalTermPure (consEnv s₁ ρ) P₁.proj) ρ) passVal) ρ)
        validV = true)
    {s : Nat}
    (hOpt : (plsSeqCompose P₁ stopCond passVal validV P₂ proj0 proj1).IsLocalOpt ρ s) :
    (∃ s₁ : Nat, P₁.IsLocalOpt ρ s₁ ∧
      evalSharp (consEnv (evalTermPure (consEnv s₁ ρ) P₁.proj) ρ) stopCond = true ∧
      evalTermPure (consEnv s ρ) (plsSeqCompose P₁ stopCond passVal validV P₂ proj0 proj1).proj =
        evalTermPure (consEnv (evalTermPure (consEnv s₁ ρ) P₁.proj) ρ) proj0) ∨
    (∃ v s₂ : Nat,
      evalSharp (consEnv v ρ) validV = true ∧
      P₂.IsLocalOpt (consEnv v ρ) s₂ ∧
      evalTermPure (consEnv s ρ) (plsSeqCompose P₁ stopCond passVal validV P₂ proj0 proj1).proj =
        evalTermPure (consEnv (evalTermPure (consEnv s₂ (consEnv v ρ)) P₂.proj) (consEnv v ρ)) proj1) := by
  let P := plsSeqCompose P₁ stopCond passVal validV P₂ proj0 proj1
  let vMax : PV1Term false ctx := termUpperBound P₁.bound (passVal.subst (substZeroInPlace P₁.proj))
  let b2Max : PV1Term false ctx := termUpperBound vMax P₂.bound
  let wRef : PV1Term false ctx := maxTerm P₁.costBound (termUpperBound vMax P₂.costBound)
  let B := evalTermPure ρ P.bound
  have hB_stage0 : ∀ s₁ ≤ evalTermPure ρ P₁.bound, pairNat 0 s₁ ≤ B := by
    intro s₁ hs₁
    apply pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ oneTerm
      (maxTerm P₁.bound (pairBoundTerm vMax b2Max)) (Nat.zero_le 1)
    simp only [evalTermPure, evalTerm_maxTerm]; exact Nat.le_trans hs₁ (Nat.le_max_left _ _)
  have hB_stage1 : ∀ v ≤ evalTermPure ρ vMax, ∀ s₂ ≤ evalTermPure (consEnv v ρ) P₂.bound,
      pairNat 1 (pairNat v s₂) ≤ B := by
    intro v hv s₂ hs₂
    apply pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ oneTerm
      (maxTerm P₁.bound (pairBoundTerm vMax b2Max)) (Nat.le_refl 1)
    simp only [evalTermPure, evalTerm_maxTerm]
    apply Nat.le_trans _ (Nat.le_max_right _ _)
    exact pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ vMax b2Max hv
      (Nat.le_trans hs₂ (evalTermPure_le_termUpperBound ρ vMax P₂.bound hv))
  have hwRef1 : ∀ s₁ ≤ evalTermPure ρ P₁.bound,
      evalTermPure (consEnv s₁ ρ) P₁.cost < 2 ^ bitLen (evalTermPure ρ wRef) := by
    intro s₁ hs₁
    have h1 := P₁.eval_cost_le_costBound ρ hs₁
    have h2 : evalTermPure ρ P₁.costBound ≤ evalTermPure ρ wRef := by
      simp only [wRef, evalTermPure, evalTerm_maxTerm]; exact Nat.le_max_left _ _
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (lt_two_pow_bitLen _)
  have hwRef2 : ∀ v ≤ evalTermPure ρ vMax, ∀ s₂ ≤ evalTermPure (consEnv v ρ) P₂.bound,
      evalTermPure (consEnv s₂ (consEnv v ρ)) P₂.cost < 2 ^ bitLen (evalTermPure ρ wRef) := by
    intro v hv s₂ hs₂
    have h1 := P₂.eval_cost_le_costBound (consEnv v ρ) hs₂
    have h2 := evalTermPure_le_termUpperBound ρ vMax P₂.costBound hv
    have h3 : evalTermPure ρ (termUpperBound vMax P₂.costBound) ≤ evalTermPure ρ wRef := by
      simp only [wRef, evalTermPure, evalTerm_maxTerm]; exact Nat.le_max_right _ _
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans h2 h3)) (lt_two_pow_bitLen _)
  have hwRef_pos : 0 < 2 ^ bitLen (evalTermPure ρ wRef) := Nat.two_pow_pos _
  -- Helper evaluating P.cost at any state x
  have hcost_stage0 : ∀ x : Nat, fstNat x = 0 → sndNat x ≤ evalTermPure ρ P₁.bound →
      evalTermPure (consEnv x ρ) P.cost =
        1 * 2 ^ bitLen (evalTermPure ρ wRef) + evalTermPure (consEnv (sndNat x) ρ) P₁.cost := by
    intro x hf hs1
    simp only [P, plsSeqCompose, evalTermPure_condSharp]
    have hv0 : evalSharp (consEnv x ρ)
        (.conj (.eq (fstTerm (.var 0)) zeroTerm) (.le (sndTerm (.var 0)) (P₁.bound.rename Fin.succ))) =
        true := by
      simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_fst0,
        evalTermPure_snd0, evalTermPure_weaken]
      exact ⟨hf, hs1⟩
    rw [hv0]; simp only [↓reduceIte]
    have hsub : evalTermPure (consEnv x ρ) (P₁.cost.subst (substZeroInPlace (sndTerm (.var 0)))) =
        evalTermPure (consEnv (sndNat x) ρ) P₁.cost := by
      rw [evalTermPure_subst, env_substZero_snd]
    have hpack := evalTermPure_packCostTerm (consEnv x ρ)
      (wRef.rename Fin.succ) oneTerm (P₁.cost.subst (substZeroInPlace (sndTerm (.var 0))))
      (by rw [evalTermPure_weaken, hsub]; exact hwRef1 (sndNat x) hs1)
    rw [evalTermPure_weaken, hsub] at hpack
    exact hpack
  have hcost_stage1 : ∀ x : Nat, fstNat x = 1 →
      fstNat (sndNat x) ≤ evalTermPure ρ vMax →
      evalSharp (consEnv (fstNat (sndNat x)) ρ) validV = true →
      sndNat (sndNat x) ≤ evalTermPure (consEnv (fstNat (sndNat x)) ρ) P₂.bound →
      evalTermPure (consEnv x ρ) P.cost =
        0 * 2 ^ bitLen (evalTermPure ρ wRef) +
          evalTermPure (consEnv (sndNat (sndNat x)) (consEnv (fstNat (sndNat x)) ρ)) P₂.cost := by
    intro x hf hv hval hs2
    have henvV : (fun i => evalTermPure (consEnv x ρ)
        (substZeroInPlace (fstTerm (sndTerm (.var 0))) i)) = consEnv (fstNat (sndNat x)) ρ := by
      funext i; cases i using Fin.cases with
      | zero => exact evalTermPure_fstSnd0 x ρ
      | succ j => rfl
    have henv2 : (fun i => evalTermPure (consEnv x ρ)
        (Fin.cases (sndTerm (sndTerm (.var 0)))
          (Fin.cases (fstTerm (sndTerm (.var 0))) (fun j => .var j.succ)) i)) =
        consEnv (sndNat (sndNat x)) (consEnv (fstNat (sndNat x)) ρ) := by
      funext i; cases i using Fin.cases with
      | zero => exact evalTermPure_sndSnd0 x ρ
      | succ j =>
          cases j using Fin.cases with
          | zero => exact evalTermPure_fstSnd0 x ρ
          | succ k => rfl
    simp only [P, plsSeqCompose, evalTermPure_condSharp]
    have hv0 : evalSharp (consEnv x ρ)
        (.conj (.eq (fstTerm (.var 0)) zeroTerm) (.le (sndTerm (.var 0)) (P₁.bound.rename Fin.succ))) =
        false := by
      simp only [evalSharp, evalTermPure_fst0, hf]
      rfl
    have hv1 : evalSharp (consEnv x ρ)
        (.conj (.eq (fstTerm (.var 0)) oneTerm)
          (.conj (.le (fstTerm (sndTerm (.var 0))) (vMax.rename Fin.succ))
            (.conj (validV.subst (substZeroInPlace (fstTerm (sndTerm (.var 0)))))
              (.le (sndTerm (sndTerm (.var 0)))
                (P₂.bound.subst (substZeroInPlace (fstTerm (sndTerm (.var 0))))))))) = true := by
      simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalSharp_subst,
        evalTermPure_subst, henvV, evalTermPure_fst0, evalTermPure_fstSnd0, evalTermPure_sndSnd0,
        evalTermPure_weaken]
      exact ⟨hf, hv, hval, hs2⟩
    dsimp only [vMax] at hv1
    rw [hv0, hv1]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub : evalTermPure (consEnv x ρ) (P₂.cost.subst
        (Fin.cases (sndTerm (sndTerm (.var 0)))
          (Fin.cases (fstTerm (sndTerm (.var 0))) (fun j => .var j.succ)))) =
        evalTermPure (consEnv (sndNat (sndNat x)) (consEnv (fstNat (sndNat x)) ρ)) P₂.cost := by
      rw [evalTermPure_subst, henv2]
    have hpack := evalTermPure_packCostTerm (consEnv x ρ)
      (wRef.rename Fin.succ) zeroTerm
      (P₂.cost.subst (Fin.cases (sndTerm (sndTerm (.var 0)))
        (Fin.cases (fstTerm (sndTerm (.var 0))) (fun j => .var j.succ))))
      (by rw [evalTermPure_weaken, hsub]; exact hwRef2 _ hv _ hs2)
    rw [evalTermPure_weaken, hsub] at hpack
    exact hpack
  -- Case split on whether s is valid Stage 0, valid Stage 1, or invalid
  by_cases h0 : fstNat s = 0 ∧ sndNat s ≤ evalTermPure ρ P₁.bound
  · -- Stage 0 valid: s1 = sndNat s
    let s₁ := sndNat s
    have hcost_s := hcost_stage0 s h0.1 h0.2
    have hsub1 : (fun i => evalTermPure (consEnv s ρ) (substZeroInPlace (sndTerm (.var 0)) i)) =
        consEnv s₁ ρ := env_substZero_snd s ρ
    have hout1 : evalTermPure (consEnv s ρ) (P₁.proj.subst (substZeroInPlace (sndTerm (.var 0)))) =
        evalTermPure (consEnv s₁ ρ) P₁.proj := by
      rw [evalTermPure_subst, hsub1]
    have hv0_true : evalSharp (consEnv s ρ)
        (.conj (.eq (fstTerm (.var 0)) zeroTerm) (.le (sndTerm (.var 0)) (P₁.bound.rename Fin.succ))) =
        true := by
      simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_fst0,
        evalTermPure_snd0, evalTermPure_weaken]
      exact h0
    have hisopt1 : evalSharp (consEnv s ρ) (P₁.isLocalOptForm.subst (substZeroInPlace (sndTerm (.var 0)))) =
        true := by
      cases hlo : evalSharp (consEnv s ρ) (P₁.isLocalOptForm.subst (substZeroInPlace (sndTerm (.var 0)))) with
      | true => rfl
      | false =>
          -- Not a local opt of P₁ -> P.next steps to pair(0, P₁.next(s₁)) with strictly lower cost!
          have hlt : evalTermPure (consEnv (evalTermPure (consEnv s₁ ρ) P₁.next) ρ) P₁.cost <
              evalTermPure (consEnv s₁ ρ) P₁.cost := by
            rw [evalSharp_subst, hsub1] at hlo
            simp only [PV1PLSInstance.isLocalOptForm, evalSharp, decide_eq_false_iff_not,
              PV1PLSInstance.eval_nextCost] at hlo
            omega
          have hnext_s : evalTermPure (consEnv s ρ) P.next =
              pairNat 0 (evalTermPure (consEnv s₁ ρ) P₁.next) := by
            have hraw : evalTermPure (consEnv s ρ) P.nextRaw =
                pairNat 0 (evalTermPure (consEnv s₁ ρ) P₁.next) := by
              simp only [P, plsSeqCompose, evalTermPure_condSharp, hv0_true, hlo, ↓reduceIte,
                Bool.false_eq_true]
              rw [evalTermPure, evalTerm_pairTerm, evalTerm_zeroTerm]
              congr 1; rw [← evalTermPure, evalTermPure_subst, hsub1]
            have hmin : evalTermPure (consEnv s ρ) P.next =
                Nat.min (evalTermPure (consEnv s ρ) P.nextRaw) B := by
              simp only [PV1PLSInstance.next, evalTermPure, evalTerm_minTerm, evalTerm_weaken]; rfl
            rw [hmin, hraw]; exact nat_min_eq_left (hB_stage0 _ (P₁.eval_next_le ρ s₁))
          have hcost_next := hcost_stage0 (evalTermPure (consEnv s ρ) P.next)
            (by rw [hnext_s, fstNat_pairNat]) (by rw [hnext_s, sndNat_pairNat]; exact P₁.eval_next_le ρ s₁)
          rw [hnext_s, sndNat_pairNat] at hcost_next
          have hle := hOpt.2
          change evalTermPure (consEnv s ρ) P.cost ≤
            evalTermPure (consEnv (evalTermPure (consEnv s ρ) P.next) ρ) P.cost at hle
          rw [hnext_s, hcost_s, hcost_next] at hle
          dsimp only [s₁] at hlt hle
          omega
    have hOpt1 : P₁.IsLocalOpt ρ s₁ := by
      refine ⟨h0.2, ?_⟩
      rw [evalSharp_subst, hsub1] at hisopt1
      simp only [PV1PLSInstance.isLocalOptForm, evalSharp, decide_eq_true_eq,
        PV1PLSInstance.eval_nextCost] at hisopt1
      exact hisopt1
    have hstop : evalSharp (consEnv (evalTermPure (consEnv s₁ ρ) P₁.proj) ρ) stopCond = true := by
      cases hst : evalSharp (consEnv (evalTermPure (consEnv s₁ ρ) P₁.proj) ρ) stopCond with
      | true => rfl
      | false =>
          -- Jumping to Stage 1 strictly decreases top cost from 1 to 0!
          let v := evalTermPure (consEnv (evalTermPure (consEnv s₁ ρ) P₁.proj) ρ) passVal
          have hv_le : v ≤ evalTermPure ρ vMax := by
            have h1 := evalTermPure_le_termUpperBound ρ P₁.bound
              (passVal.subst (substZeroInPlace P₁.proj)) h0.2
            have h2 : evalTermPure (consEnv s₁ ρ) (passVal.subst (substZeroInPlace P₁.proj)) = v := by
              rw [evalTermPure_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
            rwa [h2] at h1
          have hv_val : evalSharp (consEnv v ρ) validV = true := hBridge s₁ hOpt1 hst
          have hst_eval : evalSharp (consEnv s ρ) (stopCond.subst
              (substZeroInPlace (P₁.proj.subst (substZeroInPlace (sndTerm (.var 0)))))) = false := by
            rw [evalSharp_subst]
            convert hst using 2
            funext i; cases i using Fin.cases with
            | zero => exact hout1
            | succ j => rfl
          have hvPass_eval : evalTermPure (consEnv s ρ) (passVal.subst
              (substZeroInPlace (P₁.proj.subst (substZeroInPlace (sndTerm (.var 0)))))) = v := by
            rw [evalTermPure_subst]
            congr 1; funext i; cases i using Fin.cases with
            | zero => exact hout1
            | succ j => rfl
          have hnext_s : evalTermPure (consEnv s ρ) P.next =
              pairNat 1 (pairNat v (evalTermPure (consEnv v ρ) P₂.init)) := by
            have hraw : evalTermPure (consEnv s ρ) P.nextRaw =
                pairNat 1 (pairNat v (evalTermPure (consEnv v ρ) P₂.init)) := by
              simp only [P, plsSeqCompose, evalTermPure_condSharp, hv0_true, hisopt1, hst_eval,
                ↓reduceIte, Bool.false_eq_true]
              rw [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm, evalTerm_pairTerm]
              change pairNat 1 (pairNat (evalTermPure (consEnv s ρ) _) _) = _
              rw [hvPass_eval]
              congr 2
              change evalTermPure (consEnv s ρ) (P₂.init.subst _) = _
              rw [evalTermPure_subst]
              congr 1; funext i; cases i using Fin.cases with
              | zero => exact hvPass_eval
              | succ j => rfl
            have hmin : evalTermPure (consEnv s ρ) P.next =
                Nat.min (evalTermPure (consEnv s ρ) P.nextRaw) B := by
              simp only [PV1PLSInstance.next, evalTermPure, evalTerm_minTerm, evalTerm_weaken]; rfl
            rw [hmin, hraw]; exact nat_min_eq_left (hB_stage1 v hv_le _ (P₂.eval_init_le (consEnv v ρ)))
          have hcost_next := hcost_stage1 (evalTermPure (consEnv s ρ) P.next)
            (by rw [hnext_s, fstNat_pairNat])
            (by rw [hnext_s, sndNat_pairNat, fstNat_pairNat]; exact hv_le)
            (by rw [hnext_s, sndNat_pairNat, fstNat_pairNat]; exact hv_val)
            (by rw [hnext_s, sndNat_pairNat, fstNat_pairNat, sndNat_pairNat]; exact P₂.eval_init_le _)
          rw [hnext_s, sndNat_pairNat, fstNat_pairNat, sndNat_pairNat] at hcost_next
          have hlt := packCost_lt_of_hi_lt (wRef := evalTermPure ρ wRef) (hi₁ := 0) (hi₂ := 1)
            (lo₁ := evalTermPure (consEnv (evalTermPure (consEnv v ρ) P₂.init) (consEnv v ρ)) P₂.cost)
            (lo₂ := evalTermPure (consEnv s₁ ρ) P₁.cost) (by omega)
            (hwRef2 v hv_le _ (P₂.eval_init_le (consEnv v ρ)))
          have hle := hOpt.2
          change evalTermPure (consEnv s ρ) P.cost ≤
            evalTermPure (consEnv (evalTermPure (consEnv s ρ) P.next) ρ) P.cost at hle
          rw [hnext_s, hcost_s, hcost_next] at hle
          dsimp only [s₁] at hlt hle
          omega
    left
    refine ⟨s₁, hOpt1, hstop, ?_⟩
    simp only [P, plsSeqCompose, evalTermPure_condSharp]
    have hf0 : evalSharp (consEnv s ρ) (.eq (fstTerm (.var 0)) zeroTerm) = true := by
      simp only [evalSharp, decide_eq_true_eq, evalTermPure_fst0]; exact h0.1
    rw [hf0]; simp only [↓reduceIte]
    change evalTermPure (consEnv s ρ) (proj0.subst _) = _
    rw [evalTermPure_subst]
    congr 1; funext i; cases i using Fin.cases with
    | zero => exact hout1
    | succ j => rfl
  · -- Not valid Stage 0: check whether valid Stage 1
    by_cases h1 : fstNat s = 1 ∧ fstNat (sndNat s) ≤ evalTermPure ρ vMax ∧
        evalSharp (consEnv (fstNat (sndNat s)) ρ) validV = true ∧
        sndNat (sndNat s) ≤ evalTermPure (consEnv (fstNat (sndNat s)) ρ) P₂.bound
    · -- Stage 1 valid: v = fst(snd s), s2 = snd(snd s)
      obtain ⟨hf1, hv_le, hv_val, hs2_le⟩ := h1
      let v := fstNat (sndNat s)
      let s₂ := sndNat (sndNat s)
      have hcost_s := hcost_stage1 s hf1 hv_le hv_val hs2_le
      have henvV : (fun i => evalTermPure (consEnv s ρ)
          (substZeroInPlace (fstTerm (sndTerm (.var 0))) i)) = consEnv v ρ := by
        funext i; cases i using Fin.cases with
        | zero => exact evalTermPure_fstSnd0 s ρ
        | succ j => rfl
      have henv2 : (fun i => evalTermPure (consEnv s ρ)
          (Fin.cases (sndTerm (sndTerm (.var 0)))
            (Fin.cases (fstTerm (sndTerm (.var 0))) (fun j => .var j.succ)) i)) =
          consEnv s₂ (consEnv v ρ) := by
        funext i; cases i using Fin.cases with
        | zero => exact evalTermPure_sndSnd0 s ρ
        | succ j =>
            cases j using Fin.cases with
            | zero => exact evalTermPure_fstSnd0 s ρ
            | succ k => rfl
      have hv0_false : evalSharp (consEnv s ρ)
          (.conj (.eq (fstTerm (.var 0)) zeroTerm) (.le (sndTerm (.var 0)) (P₁.bound.rename Fin.succ))) =
          false := by
        simp only [evalSharp, evalTermPure_fst0, hf1]; rfl
      have hv1_true : evalSharp (consEnv s ρ)
          (.conj (.eq (fstTerm (.var 0)) oneTerm)
            (.conj (.le (fstTerm (sndTerm (.var 0))) (vMax.rename Fin.succ))
              (.conj (validV.subst (substZeroInPlace (fstTerm (sndTerm (.var 0)))))
                (.le (sndTerm (sndTerm (.var 0)))
                  (P₂.bound.subst (substZeroInPlace (fstTerm (sndTerm (.var 0))))))))) = true := by
        simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalSharp_subst,
          evalTermPure_subst, henvV, evalTermPure_fst0, evalTermPure_fstSnd0,
          evalTermPure_sndSnd0, evalTermPure_weaken]
        exact ⟨hf1, hv_le, hv_val, hs2_le⟩
      dsimp only [vMax] at hv1_true
      have hnext_s : evalTermPure (consEnv s ρ) P.next =
          pairNat 1 (pairNat v (evalTermPure (consEnv s₂ (consEnv v ρ)) P₂.next)) := by
        have hraw : evalTermPure (consEnv s ρ) P.nextRaw =
            pairNat 1 (pairNat v (evalTermPure (consEnv s₂ (consEnv v ρ)) P₂.next)) := by
          simp only [P, plsSeqCompose, evalTermPure_condSharp, hv0_false, hv1_true,
            Bool.false_eq_true, ↓reduceIte]
          rw [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm, evalTerm_pairTerm]
          congr 1; congr 1
          · exact evalTermPure_fstSnd0 s ρ
          · change evalTermPure (consEnv s ρ) (P₂.next.subst _) = _
            rw [evalTermPure_subst, henv2]
        have hmin : evalTermPure (consEnv s ρ) P.next =
            Nat.min (evalTermPure (consEnv s ρ) P.nextRaw) B := by
          simp only [PV1PLSInstance.next, evalTermPure, evalTerm_minTerm, evalTerm_weaken]; rfl
        rw [hmin, hraw]; exact nat_min_eq_left (hB_stage1 v hv_le _ (P₂.eval_next_le (consEnv v ρ) s₂))
      have hcost_next := hcost_stage1 (evalTermPure (consEnv s ρ) P.next)
        (by rw [hnext_s, fstNat_pairNat])
        (by rw [hnext_s, sndNat_pairNat, fstNat_pairNat]; exact hv_le)
        (by rw [hnext_s, sndNat_pairNat, fstNat_pairNat]; exact hv_val)
        (by rw [hnext_s, sndNat_pairNat, fstNat_pairNat, sndNat_pairNat]; exact P₂.eval_next_le _ s₂)
      rw [hnext_s, sndNat_pairNat, fstNat_pairNat, sndNat_pairNat] at hcost_next
      have hOpt2 : P₂.IsLocalOpt (consEnv v ρ) s₂ := by
        refine ⟨hs2_le, ?_⟩
        have hle := hOpt.2
        change evalTermPure (consEnv s ρ) P.cost ≤
          evalTermPure (consEnv (evalTermPure (consEnv s ρ) P.next) ρ) P.cost at hle
        rw [hnext_s, hcost_s, hcost_next] at hle
        dsimp only [v, s₂] at hle ⊢
        omega
      right
      refine ⟨v, s₂, hv_val, hOpt2, ?_⟩
      simp only [P, plsSeqCompose, evalTermPure_condSharp]
      have hf0 : evalSharp (consEnv s ρ) (.eq (fstTerm (.var 0)) zeroTerm) = false := by
        simp only [evalSharp, evalTermPure_fst0, hf1]; rfl
      rw [hf0]; simp only [Bool.false_eq_true, ↓reduceIte]
      change evalTermPure (consEnv s ρ) (proj1.subst _) = _
      rw [evalTermPure_subst]
      congr 1; funext i; cases i using Fin.cases with
      | zero => simp only [Fin.cases_zero, consEnv_zero]; rw [evalTermPure_subst, henv2]
      | succ j =>
          cases j using Fin.cases with
          | zero => exact evalTermPure_fstSnd0 s ρ
          | succ k => rfl
    · -- Invalid state: cost is 2 * 2^|wRef|, next is pair(0, P₁.init) with cost < 2 * 2^|wRef|!
      exfalso
      have hv0_false : evalSharp (consEnv s ρ)
          (.conj (.eq (fstTerm (.var 0)) zeroTerm) (.le (sndTerm (.var 0)) (P₁.bound.rename Fin.succ))) =
          false := by
        cases h : evalSharp (consEnv s ρ)
            (.conj (.eq (fstTerm (.var 0)) zeroTerm) (.le (sndTerm (.var 0)) (P₁.bound.rename Fin.succ))) with
        | false => rfl
        | true =>
            simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_fst0,
              evalTermPure_snd0, evalTermPure_weaken] at h
            exact (h0 h).elim
      have hv1_false : evalSharp (consEnv s ρ)
          (.conj (.eq (fstTerm (.var 0)) oneTerm)
            (.conj (.le (fstTerm (sndTerm (.var 0))) (vMax.rename Fin.succ))
              (.conj (validV.subst (substZeroInPlace (fstTerm (sndTerm (.var 0)))))
                (.le (sndTerm (sndTerm (.var 0)))
                  (P₂.bound.subst (substZeroInPlace (fstTerm (sndTerm (.var 0))))))))) = false := by
        cases h : evalSharp (consEnv s ρ)
            (.conj (.eq (fstTerm (.var 0)) oneTerm)
              (.conj (.le (fstTerm (sndTerm (.var 0))) (vMax.rename Fin.succ))
                (.conj (validV.subst (substZeroInPlace (fstTerm (sndTerm (.var 0)))))
                  (.le (sndTerm (sndTerm (.var 0)))
                    (P₂.bound.subst (substZeroInPlace (fstTerm (sndTerm (.var 0))))))))) with
        | false => rfl
        | true =>
            have henvV : (fun i => evalTermPure (consEnv s ρ)
                (substZeroInPlace (fstTerm (sndTerm (.var 0))) i)) =
                consEnv (fstNat (sndNat s)) ρ := by
              funext i; cases i using Fin.cases with
              | zero => exact evalTermPure_fstSnd0 s ρ
              | succ j => rfl
            simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalSharp_subst,
              evalTermPure_subst, henvV, evalTermPure_fst0, evalTermPure_fstSnd0,
              evalTermPure_sndSnd0, evalTermPure_weaken] at h
            exact (h1 h).elim
      dsimp only [vMax] at hv1_false
      have hcost_s : evalTermPure (consEnv s ρ) P.cost =
          2 * 2 ^ bitLen (evalTermPure ρ wRef) + 0 := by
        simp only [P, plsSeqCompose, evalTermPure_condSharp, hv0_false, hv1_false,
          Bool.false_eq_true, ↓reduceIte]
        have hpack := evalTermPure_packCostTerm (consEnv s ρ)
          (wRef.rename Fin.succ) (succTerm oneTerm) zeroTerm
          (by rw [evalTermPure_weaken]; exact hwRef_pos)
        rw [evalTermPure_weaken] at hpack
        simpa only [evalTermPure, evalTerm_succTerm, evalTerm_oneTerm, evalTerm_zeroTerm] using hpack
      have hnext_s : evalTermPure (consEnv s ρ) P.next = pairNat 0 (evalTermPure ρ P₁.init) := by
        have hraw : evalTermPure (consEnv s ρ) P.nextRaw = pairNat 0 (evalTermPure ρ P₁.init) := by
          simp only [P, plsSeqCompose, evalTermPure_condSharp, hv0_false, hv1_false,
            Bool.false_eq_true, ↓reduceIte]
          rw [evalTermPure_weaken]
          simp only [evalTermPure, evalTerm_pairTerm, evalTerm_zeroTerm]
        simp only [PV1PLSInstance.next, evalTermPure, evalTerm_minTerm, evalTerm_weaken]
        change Nat.min (evalTermPure (consEnv s ρ) P.nextRaw) B = _
        rw [hraw]; exact nat_min_eq_left (hB_stage0 _ (P₁.eval_init_le ρ))
      have hcost_next := hcost_stage0 (evalTermPure (consEnv s ρ) P.next)
        (by rw [hnext_s, fstNat_pairNat])
        (by rw [hnext_s, sndNat_pairNat]; exact P₁.eval_init_le ρ)
      rw [hnext_s, sndNat_pairNat] at hcost_next
      have hlt := packCost_lt_of_hi_lt (wRef := evalTermPure ρ wRef) (hi₁ := 1) (hi₂ := 2)
        (lo₁ := evalTermPure (consEnv (evalTermPure ρ P₁.init) ρ) P₁.cost) (lo₂ := 0) (by omega)
        (hwRef1 _ (P₁.eval_init_le ρ))
      have hle := hOpt.2
      change evalTermPure (consEnv s ρ) P.cost ≤
        evalTermPure (consEnv (evalTermPure (consEnv s ρ) P.next) ρ) P.cost at hle
      rw [hnext_s, hcost_s, hcost_next] at hle
      omega

/-- Helper evaluating `fst(snd(snd(.var 0)))` in `consEnv x ρ`. -/
private theorem evalTermPure_fstSndSnd0 {ctx : Nat} (x : Nat) (ρ : Fin ctx → Nat) :
    evalTermPure (consEnv x ρ) (fstTerm (sndTerm (sndTerm (.var 0)))) =
      fstNat (sndNat (sndNat x)) := by
  simp only [evalTermPure, evalTerm_fstTerm, evalTerm_sndTerm, evalTerm_var, consEnv_zero]

/-- Helper evaluating `snd(snd(snd(.var 0)))` in `consEnv x ρ`. -/
private theorem evalTermPure_sndSndSnd0 {ctx : Nat} (x : Nat) (ρ : Fin ctx → Nat) :
    evalTermPure (consEnv x ρ) (sndTerm (sndTerm (sndTerm (.var 0)))) =
      sndNat (sndNat (sndNat x)) := by
  simp only [evalTermPure, evalTerm_sndTerm, evalTerm_var, consEnv_zero]

/-- **Combinator 5 (`plsIndCompose`):** Two-phase descending-potential `PLS` composition for full
linear `Σᵇ₁-IND` via `bitNotLenTerm`, `packCostTerm`, and canonical witness trimming `trimW`.
- Invalid states receive top cost `onesWord(|t|) + 2` and jump to Phase 0's `init`.
- Phase 0 (`st = 0`) solves `P_base` at top cost `onesWord(|t|) + 1`; if a local optimum does not
  already witness the side succedent (`fst(out₀) = 0`) and `t > 0`, it trims the base witness and
  jumps to Phase 1 at counter `a = 0` (`bitNotLen(t, 0) = onesWord(|t|) < onesWord(|t|) + 1`).
- Phase 1 (`st = 1`) carries `(a, w, s₁)` with `a + 1 ≤ t` and `validW(w, a, ρ) = true`, solving
  `P_step(w, a, ρ)` at top cost `bitNotLen(t, a) = onesWord(|t|) - a`; if a local optimum outputs
  a witness for `a + 1 < t`, it trims and advances to `a + 1` (`onesWord(|t|) - (a + 1)`). -/
def plsIndCompose {k : Nat}
    (t : PV1Term false k)
    (wBound : PV1Term false (k + 1))
    (validW : PV1SharpFormula (k + 2))
    (trimW : PV1Term false (k + 2))
    (P_base : PV1PLSInstance k)
    (P_step : PV1PLSInstance (k + 2)) : PV1PLSInstance k :=
  let wMax : PV1Term false k := termUpperBound t wBound
  let sMax : PV1Term false k :=
    termUpperBound t (termUpperBound (wMax.rename Fin.succ) P_step.bound)
  let cMax : PV1Term false k :=
    termUpperBound t (termUpperBound (wMax.rename Fin.succ) P_step.costBound)
  let wRef : PV1Term false k := maxTerm P_base.costBound cMax
  let t1 : PV1Term false (k + 1) := t.rename Fin.succ
  let st : PV1Term false (k + 1) := fstTerm (.var 0)
  let pay : PV1Term false (k + 1) := sndTerm (.var 0)
  let aT : PV1Term false (k + 1) := fstTerm pay
  let wT : PV1Term false (k + 1) := fstTerm (sndTerm pay)
  let sStT : PV1Term false (k + 1) := sndTerm (sndTerm pay)
  let subBase : Fin (k + 1) → PV1Term false (k + 1) := substZeroInPlace pay
  let subAW : Fin (k + 2) → PV1Term false (k + 1) :=
    Fin.cases wT (Fin.cases aT (fun i => .var i.succ))
  let subStep : Fin (k + 3) → PV1Term false (k + 1) :=
    Fin.cases sStT (Fin.cases wT (Fin.cases aT (fun i => .var i.succ)))
  let valid0 : PV1SharpFormula (k + 1) :=
    .conj (.eq st zeroTerm) (.le pay (P_base.bound.rename Fin.succ))
  let valid1 : PV1SharpFormula (k + 1) :=
    .conj (.eq st oneTerm)
      (.conj (.le (succTerm aT) t1)
        (.conj (.le wT (wMax.rename Fin.succ))
          (.conj (validW.subst subAW) (.le sStT (P_step.bound.subst subAW)))))
  let out0 : PV1Term false (k + 1) := P_base.proj.subst subBase
  let w0Trim : PV1Term false (k + 1) :=
    trimW.subst (Fin.cases (sndTerm out0) (Fin.cases zeroTerm (fun i => .var i.succ)))
  let initStep0 : PV1Term false (k + 1) :=
    P_step.init.subst (Fin.cases w0Trim (Fin.cases zeroTerm (fun i => .var i.succ)))
  let out1 : PV1Term false (k + 1) := P_step.proj.subst subStep
  let wNextTrim : PV1Term false (k + 1) :=
    trimW.subst (Fin.cases (sndTerm out1) (Fin.cases (succTerm aT) (fun i => .var i.succ)))
  let initStepNext : PV1Term false (k + 1) :=
    P_step.init.subst (Fin.cases wNextTrim (Fin.cases (succTerm aT) (fun i => .var i.succ)))
  let initPair : PV1Term false k := pairTerm zeroTerm P_base.init
  { bound :=
      pairBoundTerm oneTerm (maxTerm P_base.bound (pairBoundTerm t (pairBoundTerm wMax sMax)))
    initRaw := initPair
    cost :=
      condSharp valid0
        (packCostTerm (wRef.rename Fin.succ) (succTerm (onesLenTerm t1)) (P_base.cost.subst subBase))
        (condSharp valid1
          (packCostTerm (wRef.rename Fin.succ) (bitNotLenTerm t1 aT) (P_step.cost.subst subStep))
          (packCostTerm (wRef.rename Fin.succ) (succTerm (succTerm (onesLenTerm t1))) zeroTerm))
    nextRaw :=
      condSharp valid0
        (condSharp (P_base.isLocalOptForm.subst subBase)
          (condSharp (.disj (.neg (.eq (fstTerm out0) zeroTerm)) (.eq t1 zeroTerm))
            (.var 0)
            (pairTerm oneTerm (pairTerm zeroTerm (pairTerm w0Trim initStep0))))
          (pairTerm zeroTerm (P_base.next.subst subBase)))
        (condSharp valid1
          (condSharp (P_step.isLocalOptForm.subst subStep)
            (condSharp (.disj (.neg (.eq (fstTerm out1) zeroTerm)) (.eq (succTerm aT) t1))
              (.var 0)
              (pairTerm oneTerm (pairTerm (succTerm aT) (pairTerm wNextTrim initStepNext))))
            (pairTerm oneTerm (pairTerm aT (pairTerm wT (P_step.next.subst subStep)))))
          (initPair.rename Fin.succ))
    proj := condSharp (.eq st zeroTerm) out0 out1 }

/-- **Specification of `plsIndCompose`:** Every local optimum `s` of `plsIndCompose` is either
a Phase-0 base optimum that already witnesses the side succedent or holds at `t = 0`, or a
Phase-1 step optimum at `(a, w, s₁)` with `a + 1 ≤ t` and `validW(w, a, ρ) = true` that either
witnesses the side succedent or reaches `a + 1 = t`. -/
theorem plsIndCompose_spec {k : Nat}
    (t : PV1Term false k)
    (wBound : PV1Term false (k + 1))
    (validW : PV1SharpFormula (k + 2))
    (trimW : PV1Term false (k + 2))
    (P_base : PV1PLSInstance k)
    (P_step : PV1PLSInstance (k + 2))
    (ρ : Fin k → Nat)
    (hTrimLe : ∀ (a w : Nat), evalTermPure (consEnv w (consEnv a ρ)) trimW ≤
      evalTermPure (consEnv a ρ) wBound)
    (hTrimOk : ∀ (a w : Nat), evalSharp (consEnv w (consEnv a ρ)) validW = true →
      evalSharp (consEnv (evalTermPure (consEnv w (consEnv a ρ)) trimW) (consEnv a ρ)) validW =
        true)
    (hBaseOk : ∀ s₀ : Nat, P_base.IsLocalOpt ρ s₀ →
      fstNat (evalTermPure (consEnv s₀ ρ) P_base.proj) = 0 →
      evalSharp (consEnv (sndNat (evalTermPure (consEnv s₀ ρ) P_base.proj)) (consEnv 0 ρ))
        validW = true)
    (hStepOk : ∀ (a w s₁ : Nat), a + 1 ≤ evalTermPure ρ t →
      evalSharp (consEnv w (consEnv a ρ)) validW = true →
      P_step.IsLocalOpt (consEnv w (consEnv a ρ)) s₁ →
      fstNat (evalTermPure (consEnv s₁ (consEnv w (consEnv a ρ))) P_step.proj) = 0 →
      evalSharp
        (consEnv (sndNat (evalTermPure (consEnv s₁ (consEnv w (consEnv a ρ))) P_step.proj))
          (consEnv (a + 1) ρ))
        validW = true)
    {s : Nat}
    (hOpt : (plsIndCompose t wBound validW trimW P_base P_step).IsLocalOpt ρ s) :
    (∃ s₀ : Nat, P_base.IsLocalOpt ρ s₀ ∧
      (fstNat (evalTermPure (consEnv s₀ ρ) P_base.proj) ≠ 0 ∨ evalTermPure ρ t = 0) ∧
      evalTermPure (consEnv s ρ) (plsIndCompose t wBound validW trimW P_base P_step).proj =
        evalTermPure (consEnv s₀ ρ) P_base.proj) ∨
    (∃ a w s₁ : Nat, a + 1 ≤ evalTermPure ρ t ∧
      evalSharp (consEnv w (consEnv a ρ)) validW = true ∧
      P_step.IsLocalOpt (consEnv w (consEnv a ρ)) s₁ ∧
      (fstNat (evalTermPure (consEnv s₁ (consEnv w (consEnv a ρ))) P_step.proj) ≠ 0 ∨
        a + 1 = evalTermPure ρ t) ∧
      evalTermPure (consEnv s ρ) (plsIndCompose t wBound validW trimW P_base P_step).proj =
        evalTermPure (consEnv s₁ (consEnv w (consEnv a ρ))) P_step.proj) := by
  let P := plsIndCompose t wBound validW trimW P_base P_step
  let wMax : PV1Term false k := termUpperBound t wBound
  let sMax : PV1Term false k :=
    termUpperBound t (termUpperBound (wMax.rename Fin.succ) P_step.bound)
  let cMax : PV1Term false k :=
    termUpperBound t (termUpperBound (wMax.rename Fin.succ) P_step.costBound)
  let wRef : PV1Term false k := maxTerm P_base.costBound cMax
  let B := evalTermPure ρ P.bound
  let tv := evalTermPure ρ t
  have htv_ones : tv ≤ onesWord (bitLen tv) := by
    have hlt := lt_two_pow_bitLen tv; simp only [onesWord]; omega
  have hwMax_of : ∀ {a w : Nat}, a ≤ tv → w ≤ evalTermPure (consEnv a ρ) wBound →
      w ≤ evalTermPure ρ wMax := fun ha hw =>
    Nat.le_trans hw (evalTermPure_le_termUpperBound ρ t wBound ha)
  have hsMax_of : ∀ {a w s₁ : Nat}, a ≤ tv → w ≤ evalTermPure ρ wMax →
      s₁ ≤ evalTermPure (consEnv w (consEnv a ρ)) P_step.bound → s₁ ≤ evalTermPure ρ sMax := by
    intro a w s₁ ha hw hs₁
    have h1 := evalTermPure_le_termUpperBound (consEnv a ρ) (wMax.rename Fin.succ) P_step.bound
      (y := w) (by rw [evalTermPure_weaken]; exact hw)
    have h2 := evalTermPure_le_termUpperBound ρ t
      (termUpperBound (wMax.rename Fin.succ) P_step.bound) ha
    exact Nat.le_trans hs₁ (Nat.le_trans h1 h2)
  have hB0 : ∀ s₀ ≤ evalTermPure ρ P_base.bound, pairNat 0 s₀ ≤ B := by
    intro s₀ hs₀
    apply pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ oneTerm
      (maxTerm P_base.bound (pairBoundTerm t (pairBoundTerm wMax sMax))) (Nat.zero_le 1)
    simp only [evalTermPure, evalTerm_maxTerm]; exact Nat.le_trans hs₀ (Nat.le_max_left _ _)
  have hB1 : ∀ {a w s₁ : Nat}, a ≤ tv → w ≤ evalTermPure ρ wMax →
      s₁ ≤ evalTermPure (consEnv w (consEnv a ρ)) P_step.bound →
      pairNat 1 (pairNat a (pairNat w s₁)) ≤ B := by
    intro a w s₁ ha hw hs₁
    apply pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ oneTerm
      (maxTerm P_base.bound (pairBoundTerm t (pairBoundTerm wMax sMax))) (Nat.le_refl 1)
    simp only [evalTermPure, evalTerm_maxTerm]
    apply Nat.le_trans _ (Nat.le_max_right _ _)
    exact pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ t (pairBoundTerm wMax sMax) ha
      (pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ wMax sMax hw (hsMax_of ha hw hs₁))
  have hwRef0 : ∀ s₀ ≤ evalTermPure ρ P_base.bound,
      evalTermPure (consEnv s₀ ρ) P_base.cost < 2 ^ bitLen (evalTermPure ρ wRef) := by
    intro s₀ hs₀
    have h1 := P_base.eval_cost_le_costBound ρ hs₀
    have h2 : evalTermPure ρ P_base.costBound ≤ evalTermPure ρ wRef := by
      simp only [wRef, evalTermPure, evalTerm_maxTerm]; exact Nat.le_max_left _ _
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (lt_two_pow_bitLen _)
  have hwRef1 : ∀ {a w s₁ : Nat}, a ≤ tv → w ≤ evalTermPure ρ wMax →
      s₁ ≤ evalTermPure (consEnv w (consEnv a ρ)) P_step.bound →
      evalTermPure (consEnv s₁ (consEnv w (consEnv a ρ))) P_step.cost <
        2 ^ bitLen (evalTermPure ρ wRef) := by
    intro a w s₁ ha hw hs₁
    have h1 := P_step.eval_cost_le_costBound (consEnv w (consEnv a ρ)) hs₁
    have h2 := evalTermPure_le_termUpperBound (consEnv a ρ) (wMax.rename Fin.succ) P_step.costBound
      (y := w) (by rw [evalTermPure_weaken]; exact hw)
    have h3 := evalTermPure_le_termUpperBound ρ t
      (termUpperBound (wMax.rename Fin.succ) P_step.costBound) ha
    have h4 : evalTermPure ρ cMax ≤ evalTermPure ρ wRef := by
      simp only [wRef, evalTermPure, evalTerm_maxTerm]; exact Nat.le_max_right _ _
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4)))
      (lt_two_pow_bitLen _)
  have hwRef_pos : 0 < 2 ^ bitLen (evalTermPure ρ wRef) := Nat.two_pow_pos _
  have henvAW : ∀ x : Nat,
      (fun i => evalTermPure (consEnv x ρ)
        (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
          (Fin.cases (fstTerm (sndTerm (.var 0))) (fun j => .var j.succ)) i)) =
      consEnv (fstNat (sndNat (sndNat x))) (consEnv (fstNat (sndNat x)) ρ) := by
    intro x; funext i; cases i using Fin.cases with
    | zero => exact evalTermPure_fstSndSnd0 x ρ
    | succ j =>
        cases j using Fin.cases with
        | zero => exact evalTermPure_fstSnd0 x ρ
        | succ r => rfl
  have henvStep : ∀ x : Nat,
      (fun i => evalTermPure (consEnv x ρ)
        (Fin.cases (sndTerm (sndTerm (sndTerm (.var 0))))
          (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
            (Fin.cases (fstTerm (sndTerm (.var 0))) (fun j => .var j.succ))) i)) =
      consEnv (sndNat (sndNat (sndNat x)))
        (consEnv (fstNat (sndNat (sndNat x))) (consEnv (fstNat (sndNat x)) ρ)) := by
    intro x; funext i; cases i using Fin.cases with
    | zero => exact evalTermPure_sndSndSnd0 x ρ
    | succ j =>
        cases j using Fin.cases with
        | zero => exact evalTermPure_fstSndSnd0 x ρ
        | succ r =>
            cases r using Fin.cases with
            | zero => exact evalTermPure_fstSnd0 x ρ
            | succ q => rfl
  -- Cost evaluator for Phase 0
  have hcost0 : ∀ x : Nat, fstNat x = 0 → sndNat x ≤ evalTermPure ρ P_base.bound →
      evalTermPure (consEnv x ρ) P.cost =
        (onesWord (bitLen tv) + 1) * 2 ^ bitLen (evalTermPure ρ wRef) +
          evalTermPure (consEnv (sndNat x) ρ) P_base.cost := by
    intro x hf hs0
    simp only [P, plsIndCompose, evalTermPure_condSharp]
    have hv0 : evalSharp (consEnv x ρ)
        (.conj (.eq (fstTerm (.var 0)) zeroTerm)
          (.le (sndTerm (.var 0)) (P_base.bound.rename Fin.succ))) = true := by
      simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_fst0,
        evalTermPure_snd0, evalTermPure_weaken]; exact ⟨hf, hs0⟩
    rw [hv0]; simp only [↓reduceIte]
    have hsub : evalTermPure (consEnv x ρ) (P_base.cost.subst (substZeroInPlace (sndTerm (.var 0)))) =
        evalTermPure (consEnv (sndNat x) ρ) P_base.cost := by
      rw [evalTermPure_subst, env_substZero_snd]
    have hpack := evalTermPure_packCostTerm (consEnv x ρ)
      (wRef.rename Fin.succ) (succTerm (onesLenTerm (t.rename Fin.succ)))
      (P_base.cost.subst (substZeroInPlace (sndTerm (.var 0))))
      (by rw [evalTermPure_weaken, hsub]; exact hwRef0 (sndNat x) hs0)
    rw [evalTermPure_weaken, hsub] at hpack
    simpa only [evalTermPure, evalTerm_succTerm, evalTerm_onesLenTerm, evalTerm_weaken, tv] using hpack
  -- Cost evaluator for Phase 1
  have hcost1 : ∀ x : Nat, fstNat x = 1 →
      fstNat (sndNat x) + 1 ≤ tv →
      fstNat (sndNat (sndNat x)) ≤ evalTermPure ρ wMax →
      evalSharp (consEnv (fstNat (sndNat (sndNat x))) (consEnv (fstNat (sndNat x)) ρ)) validW = true →
      sndNat (sndNat (sndNat x)) ≤
        evalTermPure (consEnv (fstNat (sndNat (sndNat x))) (consEnv (fstNat (sndNat x)) ρ))
          P_step.bound →
      evalTermPure (consEnv x ρ) P.cost =
        (onesWord (bitLen tv) - fstNat (sndNat x)) * 2 ^ bitLen (evalTermPure ρ wRef) +
          evalTermPure (consEnv (sndNat (sndNat (sndNat x)))
            (consEnv (fstNat (sndNat (sndNat x))) (consEnv (fstNat (sndNat x)) ρ))) P_step.cost := by
    intro x hf ha hw hval hs1
    simp only [P, plsIndCompose, evalTermPure_condSharp]
    have hv0 : evalSharp (consEnv x ρ)
        (.conj (.eq (fstTerm (.var 0)) zeroTerm)
          (.le (sndTerm (.var 0)) (P_base.bound.rename Fin.succ))) = false := by
      simp only [evalSharp, evalTermPure_fst0, hf]; rfl
    have hv1 : evalSharp (consEnv x ρ)
        (.conj (.eq (fstTerm (.var 0)) oneTerm)
          (.conj (.le (succTerm (fstTerm (sndTerm (.var 0)))) (t.rename Fin.succ))
            (.conj (.le (fstTerm (sndTerm (sndTerm (.var 0)))) (wMax.rename Fin.succ))
              (.conj (validW.subst (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
                  (Fin.cases (fstTerm (sndTerm (.var 0))) (fun i => .var i.succ))))
                (.le (sndTerm (sndTerm (sndTerm (.var 0))))
                  (P_step.bound.subst (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
                    (Fin.cases (fstTerm (sndTerm (.var 0))) (fun i => .var i.succ))))))))) = true := by
      simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalSharp_subst,
        evalTermPure_subst, henvAW, evalTermPure_fst0, evalTermPure_fstSndSnd0,
        evalTermPure_sndSndSnd0, evalTermPure_weaken]
      have hsucc : evalTermPure (consEnv x ρ) (succTerm (fstTerm (sndTerm (.var 0)))) =
          fstNat (sndNat x) + 1 := by
        rw [evalTermPure, evalTerm_succTerm]; exact congrArg (· + 1) (evalTermPure_fstSnd0 x ρ)
      rw [hsucc]; exact ⟨hf, ha, hw, hval, hs1⟩
    dsimp only [wMax] at hv1
    rw [hv0, hv1]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub : evalTermPure (consEnv x ρ) (P_step.cost.subst
        (Fin.cases (sndTerm (sndTerm (sndTerm (.var 0))))
          (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
            (Fin.cases (fstTerm (sndTerm (.var 0))) (fun j => .var j.succ))))) =
        evalTermPure (consEnv (sndNat (sndNat (sndNat x)))
          (consEnv (fstNat (sndNat (sndNat x))) (consEnv (fstNat (sndNat x)) ρ))) P_step.cost := by
      rw [evalTermPure_subst, henvStep]
    have hbn : evalTermPure (consEnv x ρ) (bitNotLenTerm (t.rename Fin.succ) (fstTerm (sndTerm (.var 0)))) =
        onesWord (bitLen tv) - fstNat (sndNat x) := by
      have hle : evalTerm defaultOracleFamily (consEnv x ρ)
          (fstTerm (sndTerm (PV1Term.var (b := false) 0))) ≤
          evalTerm defaultOracleFamily (consEnv x ρ) (t.rename Fin.succ) := by
        change evalTermPure (consEnv x ρ) (fstTerm (sndTerm (.var 0))) ≤
          evalTermPure (consEnv x ρ) (t.rename Fin.succ)
        rw [evalTermPure_fstSnd0, evalTermPure_weaken]; omega
      have h := evalTerm_bitNotLenTerm defaultOracleFamily (consEnv x ρ)
        (t.rename Fin.succ) (fstTerm (sndTerm (.var 0))) hle
      change evalTermPure (consEnv x ρ) _ = _ at h
      rw [evalTerm_weaken] at h
      have hf2 : evalTerm defaultOracleFamily (consEnv x ρ)
          (fstTerm (sndTerm (PV1Term.var (b := false) 0))) =
          fstNat (sndNat x) := evalTermPure_fstSnd0 x ρ
      rw [hf2] at h; exact h
    have hpack := evalTermPure_packCostTerm (consEnv x ρ)
      (wRef.rename Fin.succ) (bitNotLenTerm (t.rename Fin.succ) (fstTerm (sndTerm (.var 0))))
      (P_step.cost.subst (Fin.cases (sndTerm (sndTerm (sndTerm (.var 0))))
        (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
          (Fin.cases (fstTerm (sndTerm (.var 0))) (fun j => .var j.succ)))))
      (by rw [evalTermPure_weaken, hsub]; exact hwRef1 (by omega) hw hs1)
    rw [evalTermPure_weaken, hbn, hsub] at hpack
    exact hpack
  -- Case split on whether s is valid Phase 0, valid Phase 1, or invalid
  by_cases h0 : fstNat s = 0 ∧ sndNat s ≤ evalTermPure ρ P_base.bound
  · -- Phase 0 valid: s₀ = sndNat s
    let s₀ := sndNat s
    have hcost_s := hcost0 s h0.1 h0.2
    have hsub0 : (fun i => evalTermPure (consEnv s ρ) (substZeroInPlace (sndTerm (.var 0)) i)) =
        consEnv s₀ ρ := env_substZero_snd s ρ
    have hout0 : evalTermPure (consEnv s ρ) (P_base.proj.subst (substZeroInPlace (sndTerm (.var 0)))) =
        evalTermPure (consEnv s₀ ρ) P_base.proj := by
      rw [evalTermPure_subst, hsub0]
    have hv0_true : evalSharp (consEnv s ρ)
        (.conj (.eq (fstTerm (.var 0)) zeroTerm)
          (.le (sndTerm (.var 0)) (P_base.bound.rename Fin.succ))) = true := by
      simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_fst0,
        evalTermPure_snd0, evalTermPure_weaken]; exact h0
    have hisopt0 : evalSharp (consEnv s ρ)
        (P_base.isLocalOptForm.subst (substZeroInPlace (sndTerm (.var 0)))) = true := by
      cases hlo : evalSharp (consEnv s ρ)
          (P_base.isLocalOptForm.subst (substZeroInPlace (sndTerm (.var 0)))) with
      | true => rfl
      | false =>
          have hlt : evalTermPure (consEnv (evalTermPure (consEnv s₀ ρ) P_base.next) ρ) P_base.cost <
              evalTermPure (consEnv s₀ ρ) P_base.cost := by
            rw [evalSharp_subst, hsub0] at hlo
            simp only [PV1PLSInstance.isLocalOptForm, evalSharp, decide_eq_false_iff_not,
              PV1PLSInstance.eval_nextCost] at hlo
            omega
          have hnext_s : evalTermPure (consEnv s ρ) P.next =
              pairNat 0 (evalTermPure (consEnv s₀ ρ) P_base.next) := by
            have hraw : evalTermPure (consEnv s ρ) P.nextRaw =
                pairNat 0 (evalTermPure (consEnv s₀ ρ) P_base.next) := by
              simp only [P, plsIndCompose, evalTermPure_condSharp, hv0_true, hlo, ↓reduceIte,
                Bool.false_eq_true]
              rw [evalTermPure, evalTerm_pairTerm, evalTerm_zeroTerm]
              congr 1; rw [← evalTermPure, evalTermPure_subst, hsub0]
            have hmin : evalTermPure (consEnv s ρ) P.next =
                Nat.min (evalTermPure (consEnv s ρ) P.nextRaw) B := by
              simp only [PV1PLSInstance.next, evalTermPure, evalTerm_minTerm, evalTerm_weaken]; rfl
            rw [hmin, hraw]; exact nat_min_eq_left (hB0 _ (P_base.eval_next_le ρ s₀))
          have hcost_next := hcost0 (evalTermPure (consEnv s ρ) P.next)
            (by rw [hnext_s, fstNat_pairNat])
            (by rw [hnext_s, sndNat_pairNat]; exact P_base.eval_next_le ρ s₀)
          rw [hnext_s, sndNat_pairNat] at hcost_next
          have hle := hOpt.2
          change evalTermPure (consEnv s ρ) P.cost ≤
            evalTermPure (consEnv (evalTermPure (consEnv s ρ) P.next) ρ) P.cost at hle
          rw [hnext_s, hcost_s, hcost_next] at hle
          dsimp only [s₀] at hlt hle
          omega
    have hOpt0 : P_base.IsLocalOpt ρ s₀ := by
      refine ⟨h0.2, ?_⟩
      rw [evalSharp_subst, hsub0] at hisopt0
      simp only [PV1PLSInstance.isLocalOptForm, evalSharp, decide_eq_true_eq,
        PV1PLSInstance.eval_nextCost] at hisopt0
      exact hisopt0
    have hdone0 : fstNat (evalTermPure (consEnv s₀ ρ) P_base.proj) ≠ 0 ∨ tv = 0 := by
      by_cases hf : fstNat (evalTermPure (consEnv s₀ ρ) P_base.proj) = 0
      · by_cases ht : tv = 0
        · exact Or.inr ht
        · exfalso
          -- Jump to Phase 1 at a = 0 drops top cost from onesWord(|t|) + 1 to onesWord(|t|)!
          let w0 := evalTermPure (consEnv (sndNat (evalTermPure (consEnv s₀ ρ) P_base.proj))
            (consEnv 0 ρ)) trimW
          have hw0_val : evalSharp (consEnv w0 (consEnv 0 ρ)) validW = true :=
            hTrimOk 0 _ (hBaseOk s₀ hOpt0 hf)
          have hw0_le : w0 ≤ evalTermPure ρ wMax := hwMax_of (Nat.zero_le tv) (hTrimLe 0 _)
          have hcond_false : evalSharp (consEnv s ρ)
              (.disj (.neg (.eq (fstTerm (P_base.proj.subst (substZeroInPlace (sndTerm (.var 0)))))
                zeroTerm)) (.eq (t.rename Fin.succ) zeroTerm)) = false := by
            simp only [evalSharp, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
              decide_eq_false_iff_not, evalTermPure_weaken]
            have h1 : evalTermPure (consEnv s ρ)
                (fstTerm (P_base.proj.subst (substZeroInPlace (sndTerm (.var 0))))) = 0 := by
              rw [evalTermPure, evalTerm_fstTerm]; change fstNat (evalTermPure (consEnv s ρ) _) = 0
              rw [hout0]; exact hf
            exact ⟨h1, ht⟩
          have hw0_eval : evalTermPure (consEnv s ρ)
              (trimW.subst (Fin.cases (sndTerm (P_base.proj.subst (substZeroInPlace (sndTerm (.var 0)))))
                (Fin.cases zeroTerm (fun i => .var i.succ)))) = w0 := by
            rw [evalTermPure_subst]
            congr 1; funext i; cases i using Fin.cases with
            | zero =>
                rw [Fin.cases_zero, evalTermPure, evalTerm_sndTerm]
                change sndNat (evalTermPure (consEnv s ρ) _) = _
                rw [hout0]; rfl
            | succ j => cases j using Fin.cases <;> rfl
          have hnext_s : evalTermPure (consEnv s ρ) P.next =
              pairNat 1 (pairNat 0 (pairNat w0 (evalTermPure (consEnv w0 (consEnv 0 ρ)) P_step.init))) := by
            have hraw : evalTermPure (consEnv s ρ) P.nextRaw =
                pairNat 1 (pairNat 0 (pairNat w0 (evalTermPure (consEnv w0 (consEnv 0 ρ)) P_step.init))) := by
              simp only [P, plsIndCompose, evalTermPure_condSharp, hv0_true, hisopt0, hcond_false,
                ↓reduceIte, Bool.false_eq_true]
              rw [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm, evalTerm_pairTerm,
                evalTerm_zeroTerm, evalTerm_pairTerm]
              change pairNat 1 (pairNat 0 (pairNat (evalTermPure (consEnv s ρ) _) _)) = _
              rw [hw0_eval]; congr 3
              change evalTermPure (consEnv s ρ) (P_step.init.subst _) = _
              rw [evalTermPure_subst]
              congr 1; funext i; cases i using Fin.cases with
              | zero => exact hw0_eval
              | succ j => cases j using Fin.cases <;> rfl
            have hmin : evalTermPure (consEnv s ρ) P.next =
                Nat.min (evalTermPure (consEnv s ρ) P.nextRaw) B := by
              simp only [PV1PLSInstance.next, evalTermPure, evalTerm_minTerm, evalTerm_weaken]; rfl
            rw [hmin, hraw]
            exact nat_min_eq_left (hB1 (Nat.zero_le tv) hw0_le (P_step.eval_init_le _))
          have hcost_next := hcost1 (evalTermPure (consEnv s ρ) P.next)
            (by rw [hnext_s, fstNat_pairNat])
            (by rw [hnext_s, sndNat_pairNat, fstNat_pairNat]; omega)
            (by rw [hnext_s, sndNat_pairNat, sndNat_pairNat, fstNat_pairNat]; exact hw0_le)
            (by rw [hnext_s, sndNat_pairNat, fstNat_pairNat, sndNat_pairNat, fstNat_pairNat]; exact hw0_val)
            (by rw [hnext_s, sndNat_pairNat, fstNat_pairNat, sndNat_pairNat, fstNat_pairNat,
                  sndNat_pairNat]; exact P_step.eval_init_le _)
          rw [hnext_s, sndNat_pairNat, fstNat_pairNat, sndNat_pairNat, fstNat_pairNat,
            sndNat_pairNat] at hcost_next
          have hlt := packCost_lt_of_hi_lt (wRef := evalTermPure ρ wRef)
            (hi₁ := onesWord (bitLen tv) - 0) (hi₂ := onesWord (bitLen tv) + 1)
            (lo₁ := evalTermPure (consEnv (evalTermPure (consEnv w0 (consEnv 0 ρ)) P_step.init)
              (consEnv w0 (consEnv 0 ρ))) P_step.cost)
            (lo₂ := evalTermPure (consEnv s₀ ρ) P_base.cost) (by omega)
            (hwRef1 (Nat.zero_le tv) hw0_le (P_step.eval_init_le _))
          have hle := hOpt.2
          change evalTermPure (consEnv s ρ) P.cost ≤
            evalTermPure (consEnv (evalTermPure (consEnv s ρ) P.next) ρ) P.cost at hle
          rw [hnext_s, hcost_s, hcost_next] at hle
          dsimp only [s₀] at hlt hle
          omega
      · exact Or.inl hf
    left
    refine ⟨s₀, hOpt0, hdone0, ?_⟩
    simp only [P, plsIndCompose, evalTermPure_condSharp]
    have hf0 : evalSharp (consEnv s ρ) (.eq (fstTerm (.var 0)) zeroTerm) = true := by
      simp only [evalSharp, decide_eq_true_eq, evalTermPure_fst0]; exact h0.1
    rw [hf0]; simp only [↓reduceIte]; exact hout0
  · -- Not Phase 0 valid: check Phase 1 valid
    by_cases h1 : fstNat s = 1 ∧ fstNat (sndNat s) + 1 ≤ tv ∧
        fstNat (sndNat (sndNat s)) ≤ evalTermPure ρ wMax ∧
        evalSharp (consEnv (fstNat (sndNat (sndNat s))) (consEnv (fstNat (sndNat s)) ρ)) validW = true ∧
        sndNat (sndNat (sndNat s)) ≤
          evalTermPure (consEnv (fstNat (sndNat (sndNat s))) (consEnv (fstNat (sndNat s)) ρ))
            P_step.bound
    · -- Phase 1 valid: a, w, s₁
      obtain ⟨hf1, ha_lt, hw_le, hw_val, hs1_le⟩ := h1
      let a := fstNat (sndNat s)
      let w := fstNat (sndNat (sndNat s))
      let s₁ := sndNat (sndNat (sndNat s))
      have hcost_s := hcost1 s hf1 ha_lt hw_le hw_val hs1_le
      have hv0_false : evalSharp (consEnv s ρ)
          (.conj (.eq (fstTerm (.var 0)) zeroTerm)
            (.le (sndTerm (.var 0)) (P_base.bound.rename Fin.succ))) = false := by
        simp only [evalSharp, evalTermPure_fst0, hf1]; rfl
      have hv1_true : evalSharp (consEnv s ρ)
          (.conj (.eq (fstTerm (.var 0)) oneTerm)
            (.conj (.le (succTerm (fstTerm (sndTerm (.var 0)))) (t.rename Fin.succ))
              (.conj (.le (fstTerm (sndTerm (sndTerm (.var 0)))) (wMax.rename Fin.succ))
                (.conj (validW.subst (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
                    (Fin.cases (fstTerm (sndTerm (.var 0))) (fun i => .var i.succ))))
                  (.le (sndTerm (sndTerm (sndTerm (.var 0))))
                    (P_step.bound.subst (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
                      (Fin.cases (fstTerm (sndTerm (.var 0))) (fun i => .var i.succ))))))))) = true := by
        simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalSharp_subst,
          evalTermPure_subst, henvAW, evalTermPure_fst0, evalTermPure_fstSndSnd0,
          evalTermPure_sndSndSnd0, evalTermPure_weaken]
        have hsucc : evalTermPure (consEnv s ρ) (succTerm (fstTerm (sndTerm (.var 0)))) = a + 1 := by
          rw [evalTermPure, evalTerm_succTerm]; exact congrArg (· + 1) (evalTermPure_fstSnd0 s ρ)
        rw [hsucc]; exact ⟨hf1, ha_lt, hw_le, hw_val, hs1_le⟩
      dsimp only [wMax] at hv1_true
      have hout1 : evalTermPure (consEnv s ρ)
          (P_step.proj.subst (Fin.cases (sndTerm (sndTerm (sndTerm (.var 0))))
            (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
              (Fin.cases (fstTerm (sndTerm (.var 0))) (fun j => .var j.succ))))) =
          evalTermPure (consEnv s₁ (consEnv w (consEnv a ρ))) P_step.proj := by
        rw [evalTermPure_subst, henvStep]
      have hisopt1 : evalSharp (consEnv s ρ)
          (P_step.isLocalOptForm.subst (Fin.cases (sndTerm (sndTerm (sndTerm (.var 0))))
            (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
              (Fin.cases (fstTerm (sndTerm (.var 0))) (fun j => .var j.succ))))) = true := by
        cases hlo : evalSharp (consEnv s ρ)
            (P_step.isLocalOptForm.subst (Fin.cases (sndTerm (sndTerm (sndTerm (.var 0))))
              (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
                (Fin.cases (fstTerm (sndTerm (.var 0))) (fun j => .var j.succ))))) with
        | true => rfl
        | false =>
            have hlt : evalTermPure (consEnv (evalTermPure (consEnv s₁ (consEnv w (consEnv a ρ))) P_step.next)
                (consEnv w (consEnv a ρ))) P_step.cost <
                evalTermPure (consEnv s₁ (consEnv w (consEnv a ρ))) P_step.cost := by
              rw [evalSharp_subst, henvStep] at hlo
              simp only [PV1PLSInstance.isLocalOptForm, evalSharp, decide_eq_false_iff_not,
                PV1PLSInstance.eval_nextCost] at hlo
              dsimp only [a, w, s₁]
              omega
            have hnext_s : evalTermPure (consEnv s ρ) P.next =
                pairNat 1 (pairNat a (pairNat w
                  (evalTermPure (consEnv s₁ (consEnv w (consEnv a ρ))) P_step.next))) := by
              have hraw : evalTermPure (consEnv s ρ) P.nextRaw =
                  pairNat 1 (pairNat a (pairNat w
                    (evalTermPure (consEnv s₁ (consEnv w (consEnv a ρ))) P_step.next))) := by
                simp only [P, plsIndCompose, evalTermPure_condSharp, hv0_false, hv1_true, hlo,
                  Bool.false_eq_true, ↓reduceIte]
                rw [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm, evalTerm_pairTerm,
                  evalTerm_pairTerm]
                change pairNat 1 (pairNat (evalTermPure (consEnv s ρ) _)
                  (pairNat (evalTermPure (consEnv s ρ) _) _)) = _
                rw [evalTermPure_fstSnd0, evalTermPure_fstSndSnd0]
                congr 3
                change evalTermPure (consEnv s ρ) (P_step.next.subst _) = _
                rw [evalTermPure_subst, henvStep]
              have hmin : evalTermPure (consEnv s ρ) P.next =
                  Nat.min (evalTermPure (consEnv s ρ) P.nextRaw) B := by
                simp only [PV1PLSInstance.next, evalTermPure, evalTerm_minTerm, evalTerm_weaken]; rfl
              rw [hmin, hraw]
              exact nat_min_eq_left (hB1 (by omega) hw_le (P_step.eval_next_le _ s₁))
            have hcost_next := hcost1 (evalTermPure (consEnv s ρ) P.next)
              (by rw [hnext_s, fstNat_pairNat])
              (by rw [hnext_s, sndNat_pairNat, fstNat_pairNat]; exact ha_lt)
              (by rw [hnext_s, sndNat_pairNat, sndNat_pairNat, fstNat_pairNat]; exact hw_le)
              (by rw [hnext_s, sndNat_pairNat, fstNat_pairNat, sndNat_pairNat, fstNat_pairNat]; exact hw_val)
              (by rw [hnext_s, sndNat_pairNat, fstNat_pairNat, sndNat_pairNat, fstNat_pairNat,
                    sndNat_pairNat]; exact P_step.eval_next_le _ s₁)
            rw [hnext_s, sndNat_pairNat, fstNat_pairNat, sndNat_pairNat, fstNat_pairNat,
              sndNat_pairNat] at hcost_next
            have hle := hOpt.2
            change evalTermPure (consEnv s ρ) P.cost ≤
              evalTermPure (consEnv (evalTermPure (consEnv s ρ) P.next) ρ) P.cost at hle
            dsimp only [a, w, s₁] at hcost_s hcost_next hlt
            rw [hnext_s, hcost_s, hcost_next] at hle
            omega
      have hOpt1 : P_step.IsLocalOpt (consEnv w (consEnv a ρ)) s₁ := by
        refine ⟨hs1_le, ?_⟩
        rw [evalSharp_subst, henvStep] at hisopt1
        simp only [PV1PLSInstance.isLocalOptForm, evalSharp, decide_eq_true_eq,
          PV1PLSInstance.eval_nextCost] at hisopt1
        exact hisopt1
      have hdone1 : fstNat (evalTermPure (consEnv s₁ (consEnv w (consEnv a ρ))) P_step.proj) ≠ 0 ∨
          a + 1 = tv := by
        by_cases hf : fstNat (evalTermPure (consEnv s₁ (consEnv w (consEnv a ρ))) P_step.proj) = 0
        · by_cases hat : a + 1 = tv
          · exact Or.inr hat
          · exfalso
            -- Advance to a + 1: bitNotLen(t, a + 1) < bitNotLen(t, a)!
            let w' := evalTermPure (consEnv
              (sndNat (evalTermPure (consEnv s₁ (consEnv w (consEnv a ρ))) P_step.proj))
              (consEnv (a + 1) ρ)) trimW
            have hw'_val : evalSharp (consEnv w' (consEnv (a + 1) ρ)) validW = true :=
              hTrimOk (a + 1) _ (hStepOk a w s₁ ha_lt hw_val hOpt1 hf)
            have hw'_le : w' ≤ evalTermPure ρ wMax := hwMax_of (by omega) (hTrimLe (a + 1) _)
            have hcond_false : evalSharp (consEnv s ρ)
                (.disj (.neg (.eq (fstTerm (P_step.proj.subst
                    (Fin.cases (sndTerm (sndTerm (sndTerm (.var 0))))
                      (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
                        (Fin.cases (fstTerm (sndTerm (.var 0))) (fun j => .var j.succ))))))
                  zeroTerm))
                  (.eq (succTerm (fstTerm (sndTerm (.var 0)))) (t.rename Fin.succ))) = false := by
              simp only [evalSharp, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
                decide_eq_false_iff_not, evalTermPure_weaken]
              have h1 : evalTermPure (consEnv s ρ) (fstTerm (P_step.proj.subst
                  (Fin.cases (sndTerm (sndTerm (sndTerm (.var 0))))
                    (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
                      (Fin.cases (fstTerm (sndTerm (.var 0))) (fun j => .var j.succ)))))) = 0 := by
                rw [evalTermPure, evalTerm_fstTerm]
                change fstNat (evalTermPure (consEnv s ρ) _) = 0
                rw [hout1]; exact hf
              have h2 : evalTermPure (consEnv s ρ) (succTerm (fstTerm (sndTerm (.var 0)))) = a + 1 := by
                rw [evalTermPure, evalTerm_succTerm]; exact congrArg (· + 1) (evalTermPure_fstSnd0 s ρ)
              rw [h1, h2]; exact ⟨rfl, hat⟩
            have hw'_eval : evalTermPure (consEnv s ρ)
                (trimW.subst (Fin.cases (sndTerm (P_step.proj.subst
                    (Fin.cases (sndTerm (sndTerm (sndTerm (.var 0))))
                      (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
                        (Fin.cases (fstTerm (sndTerm (.var 0))) (fun j => .var j.succ))))))
                  (Fin.cases (succTerm (fstTerm (sndTerm (.var 0)))) (fun i => .var i.succ)))) = w' := by
              rw [evalTermPure_subst]
              congr 1; funext i; cases i using Fin.cases with
              | zero =>
                  rw [Fin.cases_zero, evalTermPure, evalTerm_sndTerm]
                  change sndNat (evalTermPure (consEnv s ρ) _) = _
                  rw [hout1]; rfl
              | succ j =>
                  cases j using Fin.cases with
                  | zero =>
                      simp only [Fin.cases_succ, Fin.cases_zero, consEnv_succ, consEnv_zero,
                        evalTermPure, evalTerm_succTerm]
                      exact congrArg (· + 1) (evalTermPure_fstSnd0 s ρ)
                  | succ r => rfl
            have hnext_s : evalTermPure (consEnv s ρ) P.next =
                pairNat 1 (pairNat (a + 1) (pairNat w'
                  (evalTermPure (consEnv w' (consEnv (a + 1) ρ)) P_step.init))) := by
              have hraw : evalTermPure (consEnv s ρ) P.nextRaw =
                  pairNat 1 (pairNat (a + 1) (pairNat w'
                    (evalTermPure (consEnv w' (consEnv (a + 1) ρ)) P_step.init))) := by
                simp only [P, plsIndCompose, evalTermPure_condSharp, hv0_false, hv1_true, hisopt1,
                  hcond_false, Bool.false_eq_true, ↓reduceIte]
                rw [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm, evalTerm_pairTerm,
                  evalTerm_pairTerm]
                change pairNat 1 (pairNat (evalTermPure (consEnv s ρ) _)
                  (pairNat (evalTermPure (consEnv s ρ) _) _)) = _
                have hsucc : evalTermPure (consEnv s ρ) (succTerm (fstTerm (sndTerm (.var 0)))) =
                    a + 1 := by
                  rw [evalTermPure, evalTerm_succTerm]
                  exact congrArg (· + 1) (evalTermPure_fstSnd0 s ρ)
                rw [hsucc, hw'_eval]; congr 3
                change evalTermPure (consEnv s ρ) (P_step.init.subst _) = _
                rw [evalTermPure_subst]
                congr 1; funext i; cases i using Fin.cases with
                | zero => exact hw'_eval
                | succ j =>
                    cases j using Fin.cases with
                    | zero => exact hsucc
                    | succ r => rfl
              have hmin : evalTermPure (consEnv s ρ) P.next =
                  Nat.min (evalTermPure (consEnv s ρ) P.nextRaw) B := by
                simp only [PV1PLSInstance.next, evalTermPure, evalTerm_minTerm, evalTerm_weaken]; rfl
              rw [hmin, hraw]
              exact nat_min_eq_left (hB1 (by omega) hw'_le (P_step.eval_init_le _))
            have hcost_next := hcost1 (evalTermPure (consEnv s ρ) P.next)
              (by rw [hnext_s, fstNat_pairNat])
              (by rw [hnext_s, sndNat_pairNat, fstNat_pairNat]; omega)
              (by rw [hnext_s, sndNat_pairNat, sndNat_pairNat, fstNat_pairNat]; exact hw'_le)
              (by rw [hnext_s, sndNat_pairNat, fstNat_pairNat, sndNat_pairNat, fstNat_pairNat]; exact hw'_val)
              (by rw [hnext_s, sndNat_pairNat, fstNat_pairNat, sndNat_pairNat, fstNat_pairNat,
                    sndNat_pairNat]; exact P_step.eval_init_le _)
            rw [hnext_s, sndNat_pairNat, fstNat_pairNat, sndNat_pairNat, fstNat_pairNat,
              sndNat_pairNat] at hcost_next
            have hlt := packCost_lt_of_hi_lt (wRef := evalTermPure ρ wRef)
              (hi₁ := onesWord (bitLen tv) - (a + 1)) (hi₂ := onesWord (bitLen tv) - a)
              (lo₁ := evalTermPure (consEnv (evalTermPure (consEnv w' (consEnv (a + 1) ρ)) P_step.init)
                (consEnv w' (consEnv (a + 1) ρ))) P_step.cost)
              (lo₂ := evalTermPure (consEnv s₁ (consEnv w (consEnv a ρ))) P_step.cost)
              (by omega) (hwRef1 (by omega) hw'_le (P_step.eval_init_le _))
            have hle := hOpt.2
            change evalTermPure (consEnv s ρ) P.cost ≤
              evalTermPure (consEnv (evalTermPure (consEnv s ρ) P.next) ρ) P.cost at hle
            dsimp only [a, w, s₁] at hcost_s hcost_next hlt
            rw [hnext_s, hcost_s, hcost_next] at hle
            omega
        · exact Or.inl hf
      right
      refine ⟨a, w, s₁, ha_lt, hw_val, hOpt1, hdone1, ?_⟩
      simp only [P, plsIndCompose, evalTermPure_condSharp]
      have hf0 : evalSharp (consEnv s ρ) (.eq (fstTerm (.var 0)) zeroTerm) = false := by
        simp only [evalSharp, evalTermPure_fst0, hf1]; rfl
      rw [hf0]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hout1
    · -- Invalid state: cost is (onesWord(|t|) + 2) * 2^|wRef|, next is pair(0, P_base.init)!
      exfalso
      have hv0_false : evalSharp (consEnv s ρ)
          (.conj (.eq (fstTerm (.var 0)) zeroTerm)
            (.le (sndTerm (.var 0)) (P_base.bound.rename Fin.succ))) = false := by
        cases h : evalSharp (consEnv s ρ)
            (.conj (.eq (fstTerm (.var 0)) zeroTerm)
              (.le (sndTerm (.var 0)) (P_base.bound.rename Fin.succ))) with
        | false => rfl
        | true =>
            simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_fst0,
              evalTermPure_snd0, evalTermPure_weaken] at h
            exact (h0 h).elim
      have hv1_false : evalSharp (consEnv s ρ)
          (.conj (.eq (fstTerm (.var 0)) oneTerm)
            (.conj (.le (succTerm (fstTerm (sndTerm (.var 0)))) (t.rename Fin.succ))
              (.conj (.le (fstTerm (sndTerm (sndTerm (.var 0)))) (wMax.rename Fin.succ))
                (.conj (validW.subst (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
                    (Fin.cases (fstTerm (sndTerm (.var 0))) (fun i => .var i.succ))))
                  (.le (sndTerm (sndTerm (sndTerm (.var 0))))
                    (P_step.bound.subst (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
                      (Fin.cases (fstTerm (sndTerm (.var 0))) (fun i => .var i.succ))))))))) = false := by
        cases h : evalSharp (consEnv s ρ)
            (.conj (.eq (fstTerm (.var 0)) oneTerm)
              (.conj (.le (succTerm (fstTerm (sndTerm (.var 0)))) (t.rename Fin.succ))
                (.conj (.le (fstTerm (sndTerm (sndTerm (.var 0)))) (wMax.rename Fin.succ))
                  (.conj (validW.subst (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
                      (Fin.cases (fstTerm (sndTerm (.var 0))) (fun i => .var i.succ))))
                    (.le (sndTerm (sndTerm (sndTerm (.var 0))))
                      (P_step.bound.subst (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
                        (Fin.cases (fstTerm (sndTerm (.var 0))) (fun i => .var i.succ))))))))) with
        | false => rfl
        | true =>
            simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalSharp_subst,
              evalTermPure_subst, henvAW, evalTermPure_fst0, evalTermPure_fstSndSnd0,
              evalTermPure_sndSndSnd0, evalTermPure_weaken] at h
            have hsucc : evalTermPure (consEnv s ρ) (succTerm (fstTerm (sndTerm (.var 0)))) =
                fstNat (sndNat s) + 1 := by
              rw [evalTermPure, evalTerm_succTerm]
              exact congrArg (· + 1) (evalTermPure_fstSnd0 s ρ)
            rw [hsucc] at h
            exact (h1 h).elim
      dsimp only [wMax] at hv1_false
      have hcost_s : evalTermPure (consEnv s ρ) P.cost =
          (onesWord (bitLen tv) + 2) * 2 ^ bitLen (evalTermPure ρ wRef) + 0 := by
        simp only [P, plsIndCompose, evalTermPure_condSharp, hv0_false, hv1_false,
          Bool.false_eq_true, ↓reduceIte]
        have hpack := evalTermPure_packCostTerm (consEnv s ρ)
          (wRef.rename Fin.succ) (succTerm (succTerm (onesLenTerm (t.rename Fin.succ)))) zeroTerm
          (by rw [evalTermPure_weaken]; exact hwRef_pos)
        rw [evalTermPure_weaken] at hpack
        simpa only [evalTermPure, evalTerm_succTerm, evalTerm_onesLenTerm, evalTerm_weaken,
          evalTerm_zeroTerm, tv] using hpack
      have hnext_s : evalTermPure (consEnv s ρ) P.next = pairNat 0 (evalTermPure ρ P_base.init) := by
        have hraw : evalTermPure (consEnv s ρ) P.nextRaw = pairNat 0 (evalTermPure ρ P_base.init) := by
          simp only [P, plsIndCompose, evalTermPure_condSharp, hv0_false, hv1_false,
            Bool.false_eq_true, ↓reduceIte]
          rw [evalTermPure_weaken]
          simp only [evalTermPure, evalTerm_pairTerm, evalTerm_zeroTerm]
        have hmin : evalTermPure (consEnv s ρ) P.next =
            Nat.min (evalTermPure (consEnv s ρ) P.nextRaw) B := by
          simp only [PV1PLSInstance.next, evalTermPure, evalTerm_minTerm, evalTerm_weaken]; rfl
        rw [hmin, hraw]; exact nat_min_eq_left (hB0 _ (P_base.eval_init_le ρ))
      have hcost_next := hcost0 (evalTermPure (consEnv s ρ) P.next)
        (by rw [hnext_s, fstNat_pairNat])
        (by rw [hnext_s, sndNat_pairNat]; exact P_base.eval_init_le ρ)
      rw [hnext_s, sndNat_pairNat] at hcost_next
      have hlt := packCost_lt_of_hi_lt (wRef := evalTermPure ρ wRef)
        (hi₁ := onesWord (bitLen tv) + 1) (hi₂ := onesWord (bitLen tv) + 2)
        (lo₁ := evalTermPure (consEnv (evalTermPure ρ P_base.init) ρ) P_base.cost) (lo₂ := 0)
        (by omega) (hwRef0 _ (P_base.eval_init_le ρ))
      have hle := hOpt.2
      change evalTermPure (consEnv s ρ) P.cost ≤
        evalTermPure (consEnv (evalTermPure (consEnv s ρ) P.next) ρ) P.cost at hle
      rw [hnext_s, hcost_s, hcost_next] at hle
      omega

/-- Pure evaluation of `zeroTerm`. -/
private theorem evalTermPure_zero {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalTermPure ρ zeroTerm = 0 := rfl

/-- Pure evaluation of `pairTerm zeroTerm zeroTerm`. -/
private theorem evalTermPure_pair00 {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalTermPure ρ (pairTerm zeroTerm zeroTerm) = pairNat 0 0 := by
  simp only [evalTermPure, evalTerm_pairTerm, evalTerm_zeroTerm]

/-- Witness check for `listConj (φ :: Γ)` decomposes into `fst` and `snd`. -/
private theorem checkWit_listConj_cons {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ : Sigma1bFormula ctx) (Γ : List (Sigma1bFormula ctx)) (w : Nat) :
    evalSharp (consEnv w ρ) (listConj (φ :: Γ)).checkWitForm = true ↔
      evalSharp (consEnv (fstNat w) ρ) φ.checkWitForm = true ∧
      evalSharp (consEnv (sndNat w) ρ) (listConj Γ).checkWitForm = true := by
  simp only [listConj, Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true, evalSharp_subst,
    env_substZero_fst, env_substZero_snd]

/-- Pairing witnesses `w₁` for `φ` and `w₂` for `listConj Γ` witnesses `listConj (φ :: Γ)`. -/
private theorem checkWit_listConj_pair {ctx : Nat} (ρ : Fin ctx → Nat)
    {φ : Sigma1bFormula ctx} {Γ : List (Sigma1bFormula ctx)} {w₁ w₂ : Nat}
    (h₁ : evalSharp (consEnv w₁ ρ) φ.checkWitForm = true)
    (h₂ : evalSharp (consEnv w₂ ρ) (listConj Γ).checkWitForm = true) :
    evalSharp (consEnv (pairNat w₁ w₂) ρ) (listConj (φ :: Γ)).checkWitForm = true := by
  rw [checkWit_listConj_cons, fstNat_pairNat, sndNat_pairNat]; exact ⟨h₁, h₂⟩

/-- Witness check for `listDisj (φ :: Δ)` decomposes by tag `fstNat w = 0` vs `≠ 0`. -/
private theorem checkWit_listDisj_cons {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ : Sigma1bFormula ctx) (Δ : List (Sigma1bFormula ctx)) (w : Nat) :
    evalSharp (consEnv w ρ) (listDisj (φ :: Δ)).checkWitForm = true ↔
      (fstNat w = 0 ∧ evalSharp (consEnv (sndNat w) ρ) φ.checkWitForm = true) ∨
      (fstNat w ≠ 0 ∧ evalSharp (consEnv (sndNat w) ρ) (listDisj Δ).checkWitForm = true) := by
  simp only [listDisj, Sigma1bFormula.checkWitForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, evalSharp_subst,
    env_substZero_snd, evalTermPure_fst0]
  rfl

/-- Left-tagged witness `pairNat 0 w` validates `listDisj (φ :: Δ)`. -/
private theorem checkWit_listDisj_inl {ctx : Nat} (ρ : Fin ctx → Nat)
    {φ : Sigma1bFormula ctx} {Δ : List (Sigma1bFormula ctx)} {w : Nat}
    (h : evalSharp (consEnv w ρ) φ.checkWitForm = true) :
    evalSharp (consEnv (pairNat 0 w) ρ) (listDisj (φ :: Δ)).checkWitForm = true := by
  rw [checkWit_listDisj_cons, fstNat_pairNat, sndNat_pairNat]; exact Or.inl ⟨rfl, h⟩

/-- Right-tagged witness `pairNat 1 w` validates `listDisj (φ :: Δ)`. -/
private theorem checkWit_listDisj_inr {ctx : Nat} (ρ : Fin ctx → Nat)
    {φ : Sigma1bFormula ctx} {Δ : List (Sigma1bFormula ctx)} {w : Nat}
    (h : evalSharp (consEnv w ρ) (listDisj Δ).checkWitForm = true) :
    evalSharp (consEnv (pairNat 1 w) ρ) (listDisj (φ :: Δ)).checkWitForm = true := by
  rw [checkWit_listDisj_cons, fstNat_pairNat, sndNat_pairNat]
  exact Or.inr ⟨Nat.one_ne_zero, h⟩

/-- Witness check for a sharply bounded formula `.sharp q` ignores the witness slot. -/
private theorem checkWit_sharp {ctx : Nat} (ρ : Fin ctx → Nat) (q : PV1SharpFormula ctx) (w : Nat) :
    evalSharp (consEnv w ρ) (Sigma1bFormula.sharp q).checkWitForm = evalSharp ρ q :=
  evalSharp_weaken w ρ q

/-- **Buss–Krajíček (1994) Direction 2 — Sequent Witnessing (`t12_sequent_pls_witnessing`):**
Every `T¹₂` sequent derivation `π : T12Proof Γ Δ` constructively yields a `PV₁`-computable `PLS`
instance `P : PV1PLSInstance (ctx + 1)` witnessing `Γ ⊢ Δ`: for every parameter environment `ρ`,
every antecedent witness `wΓ` of `listConj Γ`, and every local optimum `s` of `P(wΓ, ρ)`,
`P.proj(s, wΓ, ρ)` is a valid `Σᵇ₁` witness of `listDisj Δ`. -/
theorem t12_sequent_pls_witnessing {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
    (π : T12Proof Γ Δ) :
    ∃ P : PV1PLSInstance (ctx + 1), WitnessesSequent Γ Δ P := by
  induction π with
  | @ax ctx Γ Δ φ =>
      refine ⟨plsTrivial (pairTerm zeroTerm (fstTerm (.var 0))), fun ρ wΓ s hΓ _ => ?_⟩
      rw [plsTrivial_proj]
      have hpair : evalTermPure (consEnv wΓ ρ) (pairTerm zeroTerm (fstTerm (.var 0))) =
          pairNat 0 (fstNat wΓ) := by
        simp only [evalTermPure, evalTerm_pairTerm, evalTerm_zeroTerm, evalTerm_fstTerm,
          evalTerm_var, consEnv_zero]
      rw [hpair]; exact checkWit_listDisj_inl ρ ((checkWit_listConj_cons ρ φ Γ wΓ).mp hΓ).1
  | @basicAx ctx Γ Δ q hax =>
      refine ⟨plsTrivial (pairTerm zeroTerm zeroTerm), fun ρ wΓ s _ _ => ?_⟩
      rw [plsTrivial_proj, evalTermPure_pair00]
      exact checkWit_listDisj_inl ρ (by rw [checkWit_sharp]; exact t12BasicAx_sound ρ hax)
  | @botL ctx Γ Δ =>
      refine ⟨plsTrivial zeroTerm, fun ρ wΓ _ hΓ _ => ?_⟩
      have hbot := ((checkWit_listConj_cons ρ (.sharp .bot) Γ wΓ).mp hΓ).1
      rw [checkWit_sharp] at hbot; cases hbot
  | @topR ctx Γ Δ =>
      refine ⟨plsTrivial (pairTerm zeroTerm zeroTerm), fun ρ wΓ s _ _ => ?_⟩
      rw [plsTrivial_proj, evalTermPure_pair00]
      exact checkWit_listDisj_inl ρ (by rw [checkWit_sharp]; rfl)
  | @eqRefl ctx Γ Δ t =>
      refine ⟨plsTrivial (pairTerm zeroTerm zeroTerm), fun ρ wΓ s _ _ => ?_⟩
      rw [plsTrivial_proj, evalTermPure_pair00]
      exact checkWit_listDisj_inl ρ (by rw [checkWit_sharp]; simp [evalSharp])
  | @eqSubst ctx Γ Δ t₁ t₂ φ =>
      refine ⟨plsTrivial (pairTerm zeroTerm (fstTerm (sndTerm (.var 0)))), fun ρ wΓ s hΓ _ => ?_⟩
      rw [plsTrivial_proj]
      have hpair : evalTermPure (consEnv wΓ ρ) (pairTerm zeroTerm (fstTerm (sndTerm (.var 0)))) =
          pairNat 0 (fstNat (sndNat wΓ)) := by
        simp only [evalTermPure, evalTerm_pairTerm, evalTerm_zeroTerm, evalTerm_fstTerm,
          evalTerm_sndTerm, evalTerm_var, consEnv_zero]
      rw [hpair]
      obtain ⟨heq, hrest⟩ := (checkWit_listConj_cons ρ (.sharp (.eq t₁ t₂)) _ wΓ).mp hΓ
      obtain ⟨hφ, _⟩ := (checkWit_listConj_cons ρ (φ.subst (substOne t₁)) Γ (sndNat wΓ)).mp hrest
      rw [checkWit_sharp] at heq
      have ht : evalTermPure ρ t₁ = evalTermPure ρ t₂ := of_decide_eq_true heq
      apply checkWit_listDisj_inl ρ
      rw [evalSharp_checkWit_subst] at hφ ⊢
      have henv : (fun i => evalTermPure ρ (substOne t₁ i)) =
          (fun i => evalTermPure ρ (substOne t₂ i)) := by
        funext i; cases i using Fin.cases with
        | zero => exact ht
        | succ j => rfl
      rwa [← henv]
  | @weakenL ctx Γ Δ φ _ ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨plsSubst (substZeroInPlace (sndTerm (.var 0))) P, fun ρ wΓ s hΓ hOpt => ?_⟩
      rw [plsSubst_isLocalOpt, env_substZero_snd] at hOpt
      rw [plsSubst_proj, env_substZero_snd]
      exact hP ρ (sndNat wΓ) s ((checkWit_listConj_cons ρ φ Γ wΓ).mp hΓ).2 hOpt
  | @weakenR ctx Γ Δ φ _ ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨plsMapProj (pairTerm oneTerm (.var 0)) P, fun ρ wΓ s hΓ hOpt => ?_⟩
      rw [plsMapProj_isLocalOpt] at hOpt
      rw [plsMapProj_proj]
      have hp : evalTermPure (consEnv (evalTermPure (consEnv s (consEnv wΓ ρ)) P.proj)
          (consEnv wΓ ρ)) (pairTerm oneTerm (.var 0)) =
          pairNat 1 (evalTermPure (consEnv s (consEnv wΓ ρ)) P.proj) := by
        simp only [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm, evalTerm_var, consEnv_zero]
      rw [hp]; exact checkWit_listDisj_inr ρ (hP ρ wΓ s hΓ hOpt)
  | @contractL ctx Γ Δ φ _ ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨plsSubst (substZeroInPlace (pairTerm (fstTerm (.var 0)) (.var 0))) P,
        fun ρ wΓ s hΓ hOpt => ?_⟩
      have henv : (fun i => evalTermPure (consEnv wΓ ρ)
          (substZeroInPlace (pairTerm (fstTerm (.var 0)) (.var 0)) i)) =
          consEnv (pairNat (fstNat wΓ) wΓ) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp only [substZeroInPlace, Fin.cases_zero, evalTermPure, evalTerm_pairTerm,
            evalTerm_fstTerm, evalTerm_var, consEnv_zero]
        | succ j => rfl
      rw [plsSubst_isLocalOpt, henv] at hOpt
      rw [plsSubst_proj, henv]
      exact hP ρ (pairNat (fstNat wΓ) wΓ) s
        (checkWit_listConj_pair ρ ((checkWit_listConj_cons ρ φ Γ wΓ).mp hΓ).1 hΓ) hOpt
  | @contractR ctx Γ Δ φ _ ih =>
      obtain ⟨P, hP⟩ := ih
      let merge : PV1Term false (ctx + 2) :=
        condSharp (.eq (fstTerm (.var 0)) zeroTerm) (.var 0) (sndTerm (.var 0))
      refine ⟨plsMapProj merge P, fun ρ wΓ s hΓ hOpt => ?_⟩
      rw [plsMapProj_isLocalOpt] at hOpt
      rw [plsMapProj_proj]
      have hout := hP ρ wΓ s hΓ hOpt
      set o := evalTermPure (consEnv s (consEnv wΓ ρ)) P.proj
      simp only [merge, evalTermPure_condSharp, evalSharp, evalTermPure_fst0, evalTermPure_zero]
      rcases (checkWit_listDisj_cons ρ φ (φ :: Δ) o).mp hout with ⟨h0, hφ⟩ | ⟨hne, hrest⟩
      · simp only [h0, decide_true, ↓reduceIte]
        change evalSharp (consEnv o ρ) (listDisj (φ :: Δ)).checkWitForm = true
        rw [checkWit_listDisj_cons]; exact Or.inl ⟨h0, hφ⟩
      · simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [evalTermPure_snd0]; exact hrest
  | @exchangeL ctx Γ₁ Γ₂ Δ φ ψ _ ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨plsSubst (substZeroInPlace (swapConjTerm Γ₁.length (.var 0))) P,
        fun ρ wΓ s hΓ hOpt => ?_⟩
      have henv : (fun i => evalTermPure (consEnv wΓ ρ)
          (substZeroInPlace (swapConjTerm Γ₁.length (.var 0)) i)) =
          consEnv (evalTermPure (consEnv wΓ ρ) (swapConjTerm Γ₁.length (.var 0))) ρ := by
        funext i; cases i using Fin.cases <;> rfl
      rw [plsSubst_isLocalOpt, henv] at hOpt
      rw [plsSubst_proj, henv]
      have hswap : evalSharp (consEnv (evalTermPure (consEnv wΓ ρ)
          (swapConjTerm Γ₁.length (.var 0))) ρ) (listConj (Γ₁ ++ φ :: ψ :: Γ₂)).checkWitForm = true := by
        have hΓ' : evalSharp (consEnv (evalTermPure (consEnv wΓ ρ) (.var 0)) (consEnv wΓ ρ))
            (listConj ((Γ₁ ++ ψ :: φ :: Γ₂).map (Sigma1bFormula.rename Fin.succ))).checkWitForm = true := by
          rw [listConj_map_rename, evalSharp_checkWit_rename]; exact hΓ
        have hres := evalSharp_swapConjTerm (consEnv wΓ ρ)
          (Γ₁.map (Sigma1bFormula.rename Fin.succ)) (Γ₂.map (Sigma1bFormula.rename Fin.succ))
          (φ.rename Fin.succ) (ψ.rename Fin.succ) (.var 0)
          (by simpa only [List.map_append, List.map_cons] using hΓ')
        simp only [List.length_map] at hres
        rw [← List.map_cons, ← List.map_cons, ← List.map_append, listConj_map_rename,
          evalSharp_checkWit_rename] at hres
        exact hres
      exact hP ρ _ s hswap hOpt
  | @exchangeR ctx Γ Δ₁ Δ₂ φ ψ _ ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨plsMapProj (swapDisjTerm Δ₁.length (.var 0)) P, fun ρ wΓ s hΓ hOpt => ?_⟩
      rw [plsMapProj_isLocalOpt] at hOpt
      rw [plsMapProj_proj]
      have hout := hP ρ wΓ s hΓ hOpt
      set o := evalTermPure (consEnv s (consEnv wΓ ρ)) P.proj
      have hout' : evalSharp (consEnv (evalTermPure (consEnv o (consEnv wΓ ρ)) (.var 0))
          (consEnv o (consEnv wΓ ρ)))
          (listDisj ((Δ₁ ++ φ :: ψ :: Δ₂).map (Sigma1bFormula.rename (fun i => i.succ.succ)))).checkWitForm =
          true := by
        rw [listDisj_map_rename, evalSharp_checkWit_rename]; exact hout
      have hres := evalSharp_swapDisjTerm (consEnv o (consEnv wΓ ρ))
        (Δ₁.map (Sigma1bFormula.rename (fun i => i.succ.succ)))
        (Δ₂.map (Sigma1bFormula.rename (fun i => i.succ.succ)))
        (φ.rename (fun i => i.succ.succ)) (ψ.rename (fun i => i.succ.succ)) (.var 0)
        (by simpa only [List.map_append, List.map_cons] using hout')
      simp only [List.length_map] at hres
      rw [← List.map_cons, ← List.map_cons, ← List.map_append, listDisj_map_rename,
        evalSharp_checkWit_rename] at hres
      exact hres
  | @sharpNegL ctx Γ Δ q _ ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨plsMapProj (sndTerm (.var 0)) (plsSubst (substZeroInPlace (sndTerm (.var 0))) P),
        fun ρ wΓ s hΓ hOpt => ?_⟩
      rw [plsMapProj_isLocalOpt, plsSubst_isLocalOpt, env_substZero_snd] at hOpt
      rw [plsMapProj_proj, plsSubst_proj, env_substZero_snd, evalTermPure_snd0]
      obtain ⟨hneg, hΓ0⟩ := (checkWit_listConj_cons ρ (.sharp (.neg q)) Γ wΓ).mp hΓ
      rw [checkWit_sharp] at hneg
      have hq : evalSharp ρ q = false := by simp only [evalSharp, Bool.not_eq_true'] at hneg; exact hneg
      have hout := hP ρ (sndNat wΓ) s hΓ0 hOpt
      rcases (checkWit_listDisj_cons ρ (.sharp q) Δ _).mp hout with ⟨_, hqt⟩ | ⟨_, hΔ⟩
      · rw [checkWit_sharp, hq] at hqt; cases hqt
      · exact hΔ
  | @sharpNegR ctx Γ Δ q _ ih =>
      obtain ⟨P, hP⟩ := ih
      let P₁ := plsMapProj (pairTerm oneTerm (.var 0))
        (plsSubst (substZeroInPlace (pairTerm zeroTerm (.var 0))) P)
      let P₂ := plsTrivial (ctx := ctx + 1) (pairTerm zeroTerm zeroTerm)
      refine ⟨plsBranch (q.rename Fin.succ) P₁ P₂, fun ρ wΓ s hΓ hOpt => ?_⟩
      cases hq : evalSharp ρ q with
      | true =>
          have hq' : evalSharp (consEnv wΓ ρ) (q.rename Fin.succ) = true := by rw [evalSharp_weaken]; exact hq
          have ⟨hlo, hpr⟩ := (plsBranch_spec (q.rename Fin.succ) P₁ P₂ (consEnv wΓ ρ) s).1 hq'
          rw [hlo] at hOpt; rw [hpr]
          dsimp only [P₁] at hOpt ⊢
          rw [plsMapProj_isLocalOpt, plsSubst_isLocalOpt] at hOpt
          rw [plsMapProj_proj, plsSubst_proj]
          have henv : (fun i => evalTermPure (consEnv wΓ ρ)
              (substZeroInPlace (pairTerm zeroTerm (.var 0)) i)) = consEnv (pairNat 0 wΓ) ρ := by
            funext i; cases i using Fin.cases with
            | zero => simp only [substZeroInPlace, Fin.cases_zero, evalTermPure, evalTerm_pairTerm,
                evalTerm_zeroTerm, evalTerm_var, consEnv_zero]
            | succ j => rfl
          rw [henv] at hOpt ⊢
          have hp : evalTermPure (consEnv (evalTermPure (consEnv s (consEnv (pairNat 0 wΓ) ρ)) P.proj)
              (consEnv wΓ ρ)) (pairTerm oneTerm (.var 0)) =
              pairNat 1 (evalTermPure (consEnv s (consEnv (pairNat 0 wΓ) ρ)) P.proj) := by
            simp only [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm, evalTerm_var, consEnv_zero]
          rw [hp]
          exact checkWit_listDisj_inr ρ (hP ρ (pairNat 0 wΓ) s
            (checkWit_listConj_pair ρ (by rw [checkWit_sharp]; exact hq) hΓ) hOpt)
      | false =>
          have hq' : evalSharp (consEnv wΓ ρ) (q.rename Fin.succ) = false := by rw [evalSharp_weaken]; exact hq
          have ⟨_, hpr⟩ := (plsBranch_spec (q.rename Fin.succ) P₁ P₂ (consEnv wΓ ρ) s).2 hq'
          rw [hpr]; dsimp only [P₂]; rw [plsTrivial_proj, evalTermPure_pair00]
          exact checkWit_listDisj_inl ρ (by rw [checkWit_sharp]; simp [evalSharp, hq])
  | @sharpConjL ctx Γ Δ q₁ q₂ _ ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨plsSubst (substZeroInPlace (pairTerm zeroTerm (pairTerm zeroTerm (sndTerm (.var 0))))) P,
        fun ρ wΓ s hΓ hOpt => ?_⟩
      have henv : (fun i => evalTermPure (consEnv wΓ ρ)
          (substZeroInPlace (pairTerm zeroTerm (pairTerm zeroTerm (sndTerm (.var 0)))) i)) =
          consEnv (pairNat 0 (pairNat 0 (sndNat wΓ))) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp only [substZeroInPlace, Fin.cases_zero, evalTermPure, evalTerm_pairTerm,
            evalTerm_zeroTerm, evalTerm_sndTerm, evalTerm_var, consEnv_zero]
        | succ j => rfl
      rw [plsSubst_isLocalOpt, henv] at hOpt
      rw [plsSubst_proj, henv]
      obtain ⟨hc, hΓ0⟩ := (checkWit_listConj_cons ρ (.sharp (.conj q₁ q₂)) Γ wΓ).mp hΓ
      rw [checkWit_sharp] at hc; simp only [evalSharp, Bool.and_eq_true] at hc
      exact hP ρ _ s (checkWit_listConj_pair ρ (by rw [checkWit_sharp]; exact hc.1)
        (checkWit_listConj_pair ρ (by rw [checkWit_sharp]; exact hc.2) hΓ0)) hOpt
  | @sharpConjR ctx Γ Δ q₁ q₂ _ _ ih₁ ih₂ =>
      obtain ⟨P₁, hP₁⟩ := ih₁; obtain ⟨P₂, hP₂⟩ := ih₂
      refine ⟨plsBranch (q₁.rename Fin.succ) P₂ P₁, fun ρ wΓ s hΓ hOpt => ?_⟩
      cases h1 : evalSharp ρ q₁ with
      | true =>
          have h1' : evalSharp (consEnv wΓ ρ) (q₁.rename Fin.succ) = true := by rw [evalSharp_weaken]; exact h1
          have ⟨hlo, hpr⟩ := (plsBranch_spec (q₁.rename Fin.succ) P₂ P₁ (consEnv wΓ ρ) s).1 h1'
          rw [hlo] at hOpt; rw [hpr]
          rcases (checkWit_listDisj_cons ρ (.sharp q₂) Δ _).mp (hP₂ ρ wΓ s hΓ hOpt) with
            ⟨ht0, h2⟩ | ⟨hne, hΔ⟩
          · rw [checkWit_sharp] at h2
            rw [checkWit_listDisj_cons]; exact Or.inl ⟨ht0, by rw [checkWit_sharp]; simp [evalSharp, h1, h2]⟩
          · rw [checkWit_listDisj_cons]; exact Or.inr ⟨hne, hΔ⟩
      | false =>
          have h1' : evalSharp (consEnv wΓ ρ) (q₁.rename Fin.succ) = false := by rw [evalSharp_weaken]; exact h1
          have ⟨hlo, hpr⟩ := (plsBranch_spec (q₁.rename Fin.succ) P₂ P₁ (consEnv wΓ ρ) s).2 h1'
          rw [hlo] at hOpt; rw [hpr]
          rcases (checkWit_listDisj_cons ρ (.sharp q₁) Δ _).mp (hP₁ ρ wΓ s hΓ hOpt) with
            ⟨_, h1t⟩ | ⟨hne, hΔ⟩
          · rw [checkWit_sharp, h1] at h1t; cases h1t
          · rw [checkWit_listDisj_cons]; exact Or.inr ⟨hne, hΔ⟩
  | @sharpDisjL ctx Γ Δ q₁ q₂ _ _ ih₁ ih₂ =>
      obtain ⟨P₁, hP₁⟩ := ih₁; obtain ⟨P₂, hP₂⟩ := ih₂
      refine ⟨plsBranch (q₁.rename Fin.succ) P₁ P₂, fun ρ wΓ s hΓ hOpt => ?_⟩
      obtain ⟨hd, hΓ0⟩ := (checkWit_listConj_cons ρ (.sharp (.disj q₁ q₂)) Γ wΓ).mp hΓ
      rw [checkWit_sharp] at hd; simp only [evalSharp, Bool.or_eq_true] at hd
      cases h1 : evalSharp ρ q₁ with
      | true =>
          have h1' : evalSharp (consEnv wΓ ρ) (q₁.rename Fin.succ) = true := by rw [evalSharp_weaken]; exact h1
          have ⟨hlo, hpr⟩ := (plsBranch_spec (q₁.rename Fin.succ) P₁ P₂ (consEnv wΓ ρ) s).1 h1'
          rw [hlo] at hOpt; rw [hpr]
          exact hP₁ ρ wΓ s ((checkWit_listConj_cons ρ (.sharp q₁) Γ wΓ).mpr
            ⟨by rw [checkWit_sharp]; exact h1, hΓ0⟩) hOpt
      | false =>
          have h1' : evalSharp (consEnv wΓ ρ) (q₁.rename Fin.succ) = false := by rw [evalSharp_weaken]; exact h1
          have ⟨hlo, hpr⟩ := (plsBranch_spec (q₁.rename Fin.succ) P₁ P₂ (consEnv wΓ ρ) s).2 h1'
          rw [hlo] at hOpt; rw [hpr]
          have h2 : evalSharp ρ q₂ = true := by
            rcases hd with h | h
            · rw [h1] at h; cases h
            · exact h
          exact hP₂ ρ wΓ s ((checkWit_listConj_cons ρ (.sharp q₂) Γ wΓ).mpr
            ⟨by rw [checkWit_sharp]; exact h2, hΓ0⟩) hOpt
  | @sharpDisjR ctx Γ Δ q₁ q₂ _ ih =>
      obtain ⟨P, hP⟩ := ih
      let merge : PV1Term false (ctx + 2) :=
        condSharp (.eq (fstTerm (.var 0)) zeroTerm) (pairTerm zeroTerm zeroTerm)
          (condSharp (.eq (fstTerm (sndTerm (.var 0))) zeroTerm) (pairTerm zeroTerm zeroTerm)
            (pairTerm oneTerm (sndTerm (sndTerm (.var 0)))))
      refine ⟨plsMapProj merge P, fun ρ wΓ s hΓ hOpt => ?_⟩
      rw [plsMapProj_isLocalOpt] at hOpt; rw [plsMapProj_proj]
      have hout := hP ρ wΓ s hΓ hOpt
      set o := evalTermPure (consEnv s (consEnv wΓ ρ)) P.proj
      rcases (checkWit_listDisj_cons ρ (.sharp q₁) (.sharp q₂ :: Δ) o).mp hout with
        ⟨h0, hq1⟩ | ⟨hne0, hrest⟩
      · rw [checkWit_sharp] at hq1
        simp only [merge, evalTermPure_condSharp, evalSharp, evalTermPure_fst0, evalTermPure_zero,
          h0, decide_true, ↓reduceIte, evalTermPure_pair00]
        exact checkWit_listDisj_inl ρ (by rw [checkWit_sharp]; simp [evalSharp, hq1])
      · rcases (checkWit_listDisj_cons ρ (.sharp q₂) Δ (sndNat o)).mp hrest with
          ⟨h1, hq2⟩ | ⟨hne1, hΔ⟩
        · rw [checkWit_sharp] at hq2
          simp only [merge, evalTermPure_condSharp, evalSharp, evalTermPure_fst0,
            evalTermPure_fstSnd0, evalTermPure_zero, hne0, h1, decide_false, decide_true,
            Bool.false_eq_true, ↓reduceIte, evalTermPure_pair00]
          exact checkWit_listDisj_inl ρ (by rw [checkWit_sharp]; simp [evalSharp, hq2])
        · simp only [merge, evalTermPure_condSharp, evalSharp, evalTermPure_fst0,
            evalTermPure_fstSnd0, evalTermPure_zero, hne0, hne1, decide_false, Bool.false_eq_true,
            ↓reduceIte]
          have hp : evalTermPure (consEnv o (consEnv wΓ ρ))
              (pairTerm oneTerm (sndTerm (sndTerm (.var 0)))) = pairNat 1 (sndNat (sndNat o)) := by
            simp only [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm, evalTerm_sndTerm,
              evalTerm_var, consEnv_zero]
          rw [hp]; exact checkWit_listDisj_inr ρ hΔ
  | @sharpImplL ctx Γ Δ q₁ q₂ _ _ ih₁ ih₂ =>
      obtain ⟨P₁, hP₁⟩ := ih₁; obtain ⟨P₂, hP₂⟩ := ih₂
      let P₁' := plsMapProj (sndTerm (.var 0)) (plsSubst (substZeroInPlace (sndTerm (.var 0))) P₁)
      refine ⟨plsBranch (q₁.rename Fin.succ) P₂ P₁', fun ρ wΓ s hΓ hOpt => ?_⟩
      obtain ⟨himp, hΓ0⟩ := (checkWit_listConj_cons ρ (.sharp (.impl q₁ q₂)) Γ wΓ).mp hΓ
      rw [checkWit_sharp] at himp
      cases h1 : evalSharp ρ q₁ with
      | true =>
          have h1' : evalSharp (consEnv wΓ ρ) (q₁.rename Fin.succ) = true := by rw [evalSharp_weaken]; exact h1
          have ⟨hlo, hpr⟩ := (plsBranch_spec (q₁.rename Fin.succ) P₂ P₁' (consEnv wΓ ρ) s).1 h1'
          rw [hlo] at hOpt; rw [hpr]
          have h2 : evalSharp ρ q₂ = true := by
            simp only [evalSharp, h1, Bool.not_true, Bool.false_or] at himp; exact himp
          exact hP₂ ρ wΓ s ((checkWit_listConj_cons ρ (.sharp q₂) Γ wΓ).mpr
            ⟨by rw [checkWit_sharp]; exact h2, hΓ0⟩) hOpt
      | false =>
          have h1' : evalSharp (consEnv wΓ ρ) (q₁.rename Fin.succ) = false := by rw [evalSharp_weaken]; exact h1
          have ⟨hlo, hpr⟩ := (plsBranch_spec (q₁.rename Fin.succ) P₂ P₁' (consEnv wΓ ρ) s).2 h1'
          rw [hlo] at hOpt; rw [hpr]; dsimp only [P₁'] at hOpt ⊢
          rw [plsMapProj_isLocalOpt, plsSubst_isLocalOpt, env_substZero_snd] at hOpt
          rw [plsMapProj_proj, plsSubst_proj, env_substZero_snd, evalTermPure_snd0]
          rcases (checkWit_listDisj_cons ρ (.sharp q₁) Δ _).mp (hP₁ ρ (sndNat wΓ) s hΓ0 hOpt) with
            ⟨_, h1t⟩ | ⟨_, hΔ⟩
          · rw [checkWit_sharp, h1] at h1t; cases h1t
          · exact hΔ
  | @sharpImplR ctx Γ Δ q₁ q₂ _ ih =>
      obtain ⟨P, hP⟩ := ih
      let P₁ := plsSubst (substZeroInPlace (pairTerm zeroTerm (.var 0))) P
      let P₂ := plsTrivial (ctx := ctx + 1) (pairTerm zeroTerm zeroTerm)
      refine ⟨plsBranch (q₁.rename Fin.succ) P₁ P₂, fun ρ wΓ s hΓ hOpt => ?_⟩
      cases h1 : evalSharp ρ q₁ with
      | true =>
          have h1' : evalSharp (consEnv wΓ ρ) (q₁.rename Fin.succ) = true := by rw [evalSharp_weaken]; exact h1
          have ⟨hlo, hpr⟩ := (plsBranch_spec (q₁.rename Fin.succ) P₁ P₂ (consEnv wΓ ρ) s).1 h1'
          have henv : (fun i => evalTermPure (consEnv wΓ ρ)
              (substZeroInPlace (pairTerm zeroTerm (.var 0)) i)) = consEnv (pairNat 0 wΓ) ρ := by
            funext i; cases i using Fin.cases with
            | zero => simp only [substZeroInPlace, Fin.cases_zero, evalTermPure, evalTerm_pairTerm,
                evalTerm_zeroTerm, evalTerm_var, consEnv_zero]
            | succ j => rfl
          rw [hlo] at hOpt; rw [hpr]; dsimp only [P₁] at hOpt ⊢
          rw [plsSubst_isLocalOpt, henv] at hOpt
          rw [plsSubst_proj, henv]
          rcases (checkWit_listDisj_cons ρ (.sharp q₂) Δ _).mp
              (hP ρ (pairNat 0 wΓ) s (checkWit_listConj_pair ρ (by rw [checkWit_sharp]; exact h1) hΓ) hOpt) with
            ⟨h0, h2⟩ | ⟨hne, hΔ⟩
          · rw [checkWit_sharp] at h2
            rw [checkWit_listDisj_cons]; exact Or.inl ⟨h0, by rw [checkWit_sharp]; simp [evalSharp, h2]⟩
          · rw [checkWit_listDisj_cons]; exact Or.inr ⟨hne, hΔ⟩
      | false =>
          have h1' : evalSharp (consEnv wΓ ρ) (q₁.rename Fin.succ) = false := by rw [evalSharp_weaken]; exact h1
          have ⟨_, hpr⟩ := (plsBranch_spec (q₁.rename Fin.succ) P₁ P₂ (consEnv wΓ ρ) s).2 h1'
          rw [hpr]; dsimp only [P₂]; rw [plsTrivial_proj, evalTermPure_pair00]
          exact checkWit_listDisj_inl ρ (by rw [checkWit_sharp]; simp [evalSharp, h1])
  | @sAllL ctx Γ Δ b q t _ ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨plsSubst (substZeroInPlace (pairTerm zeroTerm (sndTerm (sndTerm (.var 0))))) P,
        fun ρ wΓ s hΓ hOpt => ?_⟩
      have henv : (fun i => evalTermPure (consEnv wΓ ρ)
          (substZeroInPlace (pairTerm zeroTerm (sndTerm (sndTerm (.var 0)))) i)) =
          consEnv (pairNat 0 (sndNat (sndNat wΓ))) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp only [substZeroInPlace, Fin.cases_zero, evalTermPure, evalTerm_pairTerm,
            evalTerm_zeroTerm, evalTerm_sndTerm, evalTerm_var, consEnv_zero]
        | succ j => rfl
      rw [plsSubst_isLocalOpt, henv] at hOpt; rw [plsSubst_proj, henv]
      obtain ⟨hle, hrest⟩ := (checkWit_listConj_cons ρ (.sharp (.le t (bitLenTerm b))) _ wΓ).mp hΓ
      obtain ⟨hall, hΓ0⟩ := (checkWit_listConj_cons ρ (.sharp (.sAll b q)) Γ (sndNat wΓ)).mp hrest
      rw [checkWit_sharp] at hle hall
      have hle' : evalTermPure ρ t ≤ bitLen (evalTermPure ρ b) := by
        simp only [evalSharp, decide_eq_true_eq, evalTermPure, evalTerm_bitLenTerm] at hle; exact hle
      have hqt : evalSharp ρ (q.subst (substOne t)) = true := by
        rw [evalSharp_substOne]; exact (evalSharp_sAll_iff ρ b q).mp hall (evalTermPure ρ t) hle'
      exact hP ρ _ s (checkWit_listConj_pair ρ (by rw [checkWit_sharp]; exact hqt) hΓ0) hOpt
  | @sAllR ctx Γ Δ b q _ ih =>
      obtain ⟨P, hP⟩ := ih
      let yCex : PV1Term false (ctx + 1) := (sAllCounterexTerm b q).rename Fin.succ
      let σ : Fin (ctx + 2) → PV1Term false (ctx + 1) :=
        Fin.cases (pairTerm zeroTerm (.var 0)) (Fin.cases yCex (fun i => .var i.succ))
      let P₁ := plsTrivial (ctx := ctx + 1) (pairTerm zeroTerm zeroTerm)
      let P₂ := plsMapProj (pairTerm oneTerm (sndTerm (.var 0))) (plsSubst σ P)
      refine ⟨plsBranch ((PV1SharpFormula.sAll b q).rename Fin.succ) P₁ P₂,
        fun ρ wΓ s hΓ hOpt => ?_⟩
      cases hall : evalSharp ρ (.sAll b q) with
      | true =>
          have h' : evalSharp (consEnv wΓ ρ) ((PV1SharpFormula.sAll b q).rename Fin.succ) = true := by
            rw [evalSharp_weaken]; exact hall
          have ⟨_, hpr⟩ := (plsBranch_spec ((PV1SharpFormula.sAll b q).rename Fin.succ) P₁ P₂
            (consEnv wΓ ρ) s).1 h'
          rw [hpr]; dsimp only [P₁]; rw [plsTrivial_proj, evalTermPure_pair00]
          exact checkWit_listDisj_inl ρ (by rw [checkWit_sharp]; exact hall)
      | false =>
          have h' : evalSharp (consEnv wΓ ρ) ((PV1SharpFormula.sAll b q).rename Fin.succ) = false := by
            rw [evalSharp_weaken]; exact hall
          have ⟨hlo, hpr⟩ := (plsBranch_spec ((PV1SharpFormula.sAll b q).rename Fin.succ) P₁ P₂
            (consEnv wΓ ρ) s).2 h'
          let yv := evalTermPure ρ (sAllCounterexTerm b q)
          have henv : (fun i => evalTermPure (consEnv wΓ ρ) (σ i)) =
              consEnv (pairNat 0 wΓ) (consEnv yv ρ) := by
            funext i; cases i using Fin.cases with
            | zero => simp only [σ, Fin.cases_zero, evalTermPure, evalTerm_pairTerm,
                evalTerm_zeroTerm, evalTerm_var, consEnv_zero]
            | succ j =>
                cases j using Fin.cases with
                | zero => exact evalTermPure_weaken wΓ ρ (sAllCounterexTerm b q)
                | succ r => rfl
          rw [hlo] at hOpt; rw [hpr]; dsimp only [P₂] at hOpt ⊢
          rw [plsMapProj_isLocalOpt, plsSubst_isLocalOpt, henv] at hOpt
          rw [plsMapProj_proj, plsSubst_proj, henv]
          obtain ⟨hyle, hybad⟩ := evalSharp_sAllCounterexTerm ρ b q hall
          have hΓ' : evalSharp (consEnv (pairNat 0 wΓ) (consEnv yv ρ))
              (listConj (.sharp (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) ::
                Γ.map (Sigma1bFormula.rename Fin.succ))).checkWitForm = true := by
            apply checkWit_listConj_pair
            · rw [checkWit_sharp]
              simp only [evalSharp, decide_eq_true_eq, evalTermPure, evalTerm_var,
                evalTerm_bitLenTerm, evalTerm_weaken, consEnv_zero]
              exact hyle
            · rw [listConj_map_rename, evalSharp_checkWit_rename]; exact hΓ
          have hout := hP (consEnv yv ρ) (pairNat 0 wΓ) s hΓ' hOpt
          rcases (checkWit_listDisj_cons (consEnv yv ρ) (.sharp q) _ _).mp hout with
            ⟨_, hqt⟩ | ⟨_, hΔ⟩
          · rw [checkWit_sharp, hybad] at hqt; cases hqt
          · rw [listDisj_map_rename, evalSharp_checkWit_rename] at hΔ
            have hp : evalTermPure (consEnv (evalTermPure (consEnv s (consEnv (pairNat 0 wΓ)
                (consEnv yv ρ))) P.proj) (consEnv wΓ ρ)) (pairTerm oneTerm (sndTerm (.var 0))) =
                pairNat 1 (sndNat (evalTermPure (consEnv s (consEnv (pairNat 0 wΓ) (consEnv yv ρ)))
                  P.proj)) := by
              simp only [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm, evalTerm_sndTerm,
                evalTerm_var, consEnv_zero]
            rw [hp]; exact checkWit_listDisj_inr ρ hΔ
  | @sExL ctx Γ Δ b q _ ih =>
      obtain ⟨P, hP⟩ := ih
      let yWit : PV1Term false (ctx + 1) := (sExWitnessTerm b q).rename Fin.succ
      let σ : Fin (ctx + 2) → PV1Term false (ctx + 1) :=
        Fin.cases (pairTerm zeroTerm (pairTerm zeroTerm (sndTerm (.var 0))))
          (Fin.cases yWit (fun i => .var i.succ))
      refine ⟨plsSubst σ P, fun ρ wΓ s hΓ hOpt => ?_⟩
      let yv := evalTermPure ρ (sExWitnessTerm b q)
      have henv : (fun i => evalTermPure (consEnv wΓ ρ) (σ i)) =
          consEnv (pairNat 0 (pairNat 0 (sndNat wΓ))) (consEnv yv ρ) := by
        funext i; cases i using Fin.cases with
        | zero => simp only [σ, Fin.cases_zero, evalTermPure, evalTerm_pairTerm,
            evalTerm_zeroTerm, evalTerm_sndTerm, evalTerm_var, consEnv_zero]
        | succ j =>
            cases j using Fin.cases with
            | zero => exact evalTermPure_weaken wΓ ρ (sExWitnessTerm b q)
            | succ r => rfl
      rw [plsSubst_isLocalOpt, henv] at hOpt; rw [plsSubst_proj, henv]
      obtain ⟨hex, hΓ0⟩ := (checkWit_listConj_cons ρ (.sharp (.sEx b q)) Γ wΓ).mp hΓ
      rw [checkWit_sharp] at hex
      obtain ⟨hyle, hyok⟩ := evalSharp_sExWitnessTerm ρ b q hex
      have hΓ' : evalSharp (consEnv (pairNat 0 (pairNat 0 (sndNat wΓ))) (consEnv yv ρ))
          (listConj (.sharp (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) :: .sharp q ::
            Γ.map (Sigma1bFormula.rename Fin.succ))).checkWitForm = true := by
        apply checkWit_listConj_pair
        · rw [checkWit_sharp]
          simp only [evalSharp, decide_eq_true_eq, evalTermPure, evalTerm_var,
            evalTerm_bitLenTerm, evalTerm_weaken, consEnv_zero]
          exact hyle
        · apply checkWit_listConj_pair (consEnv yv ρ) (by rw [checkWit_sharp]; exact hyok)
          rw [listConj_map_rename, evalSharp_checkWit_rename]; exact hΓ0
      have hout := hP (consEnv yv ρ) _ s hΓ' hOpt
      rw [listDisj_map_rename, evalSharp_checkWit_rename] at hout
      exact hout
  | @sExR ctx Γ Δ b q t _ ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨plsSubst (substZeroInPlace (sndTerm (.var 0))) P, fun ρ wΓ s hΓ hOpt => ?_⟩
      rw [plsSubst_isLocalOpt, env_substZero_snd] at hOpt
      rw [plsSubst_proj, env_substZero_snd]
      obtain ⟨hle, hΓ0⟩ := (checkWit_listConj_cons ρ (.sharp (.le t (bitLenTerm b))) Γ wΓ).mp hΓ
      rw [checkWit_sharp] at hle
      have hle' : evalTermPure ρ t ≤ bitLen (evalTermPure ρ b) := by
        simp only [evalSharp, decide_eq_true_eq, evalTermPure, evalTerm_bitLenTerm] at hle; exact hle
      rcases (checkWit_listDisj_cons ρ (.sharp (q.subst (substOne t))) Δ _).mp
          (hP ρ (sndNat wΓ) s hΓ0 hOpt) with ⟨h0, hqt⟩ | ⟨hne, hΔ⟩
      · rw [checkWit_sharp, evalSharp_substOne] at hqt
        rw [checkWit_listDisj_cons]
        exact Or.inl ⟨h0, by rw [checkWit_sharp, evalSharp_sEx_iff]; exact ⟨evalTermPure ρ t, hle', hqt⟩⟩
      · rw [checkWit_listDisj_cons]; exact Or.inr ⟨hne, hΔ⟩
  | @conjL ctx Γ Δ φ ψ _ ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨plsSubst (substZeroInPlace
          (pairTerm (fstTerm (fstTerm (.var 0))) (pairTerm (sndTerm (fstTerm (.var 0))) (sndTerm (.var 0))))) P,
        fun ρ wΓ s hΓ hOpt => ?_⟩
      have henv : (fun i => evalTermPure (consEnv wΓ ρ)
          (substZeroInPlace (pairTerm (fstTerm (fstTerm (.var 0)))
            (pairTerm (sndTerm (fstTerm (.var 0))) (sndTerm (.var 0)))) i)) =
          consEnv (pairNat (fstNat (fstNat wΓ)) (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ))) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp only [substZeroInPlace, Fin.cases_zero, evalTermPure, evalTerm_pairTerm,
            evalTerm_fstTerm, evalTerm_sndTerm, evalTerm_var, consEnv_zero]
        | succ j => rfl
      rw [plsSubst_isLocalOpt, henv] at hOpt; rw [plsSubst_proj, henv]
      obtain ⟨hconj, hΓ0⟩ := (checkWit_listConj_cons ρ (.conj φ ψ) Γ wΓ).mp hΓ
      simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true, evalSharp_subst,
        env_substZero_fst, env_substZero_snd] at hconj
      exact hP ρ _ s (checkWit_listConj_pair ρ hconj.1 (checkWit_listConj_pair ρ hconj.2 hΓ0)) hOpt
  | @conjR ctx Γ Δ φ ψ _ _ ih₁ ih₂ =>
      obtain ⟨P₁, hP₁⟩ := ih₁; obtain ⟨P₂, hP₂⟩ := ih₂
      let stopCond : PV1SharpFormula (ctx + 2) := .neg (.eq (fstTerm (.var 0)) zeroTerm)
      let passVal : PV1Term false (ctx + 2) := sndTerm (.var 0)
      let validV : PV1SharpFormula (ctx + 2) :=
        φ.checkWitForm.rename (Fin.cases 0 (fun i => i.succ.succ))
      let P₂Lift : PV1PLSInstance (ctx + 2) :=
        plsSubst (fun i => .var i.succ) P₂
      let proj0 : PV1Term false (ctx + 2) := pairTerm oneTerm (sndTerm (.var 0))
      let proj1 : PV1Term false (ctx + 3) :=
        condSharp (.eq (fstTerm (.var 0)) zeroTerm)
          (pairTerm zeroTerm (pairTerm (.var 1) (sndTerm (.var 0))))
          (pairTerm oneTerm (sndTerm (.var 0)))
      refine ⟨plsSeqCompose P₁ stopCond passVal validV P₂Lift proj0 proj1,
        fun ρ wΓ s hΓ hOpt => ?_⟩
      have hBridge : ∀ s₁ : Nat, P₁.IsLocalOpt (consEnv wΓ ρ) s₁ →
          evalSharp (consEnv (evalTermPure (consEnv s₁ (consEnv wΓ ρ)) P₁.proj) (consEnv wΓ ρ))
            stopCond = false →
          evalSharp (consEnv (evalTermPure (consEnv (evalTermPure (consEnv s₁ (consEnv wΓ ρ)) P₁.proj)
            (consEnv wΓ ρ)) passVal) (consEnv wΓ ρ)) validV = true := by
        intro s₁ hOpt1 hst
        simp only [stopCond, evalSharp, Bool.not_eq_false', decide_eq_true_eq, evalTermPure_fst0] at hst
        have hout := hP₁ ρ wΓ s₁ hΓ hOpt1
        rcases (checkWit_listDisj_cons ρ φ Δ _).mp hout with ⟨_, hφ⟩ | ⟨hne, _⟩
        · simp only [validV, evalSharp_rename, passVal, evalTermPure_snd0]
          convert hφ using 2; funext i; cases i using Fin.cases <;> rfl
        · exact (hne hst).elim
      rcases plsSeqCompose_spec P₁ stopCond passVal validV P₂Lift proj0 proj1 (consEnv wΓ ρ) hBridge hOpt with
        ⟨s₁, hOpt1, hstop, hproj⟩ | ⟨v, s₂, hv_val, hOpt2, hproj⟩
      · rw [hproj]
        simp only [stopCond, evalSharp, Bool.not_eq_true', decide_eq_false_iff_not,
          evalTermPure_fst0] at hstop
        rcases (checkWit_listDisj_cons ρ φ Δ _).mp (hP₁ ρ wΓ s₁ hΓ hOpt1) with ⟨h0, _⟩ | ⟨_, hΔ⟩
        · exact (hstop h0).elim
        · have hp : evalTermPure (consEnv (evalTermPure (consEnv s₁ (consEnv wΓ ρ)) P₁.proj)
              (consEnv wΓ ρ)) proj0 =
              pairNat 1 (sndNat (evalTermPure (consEnv s₁ (consEnv wΓ ρ)) P₁.proj)) := by
            simp only [proj0, evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm, evalTerm_sndTerm,
              evalTerm_var, consEnv_zero]
          rw [hp]; exact checkWit_listDisj_inr ρ hΔ
      · rw [hproj]
        have hv_φ : evalSharp (consEnv v ρ) φ.checkWitForm = true := by
          simp only [validV, evalSharp_rename] at hv_val
          convert hv_val using 2; funext i; cases i using Fin.cases <;> rfl
        rw [plsSubst_isLocalOpt] at hOpt2; rw [plsSubst_proj]
        have henv2 : (fun i : Fin (ctx + 1) => evalTermPure (consEnv v (consEnv wΓ ρ)) (.var i.succ)) =
            consEnv wΓ ρ := funext fun _ => rfl
        rw [henv2] at hOpt2 ⊢
        have hout2 := hP₂ ρ wΓ s₂ hΓ hOpt2
        set o2 := evalTermPure (consEnv s₂ (consEnv wΓ ρ)) P₂.proj
        rcases (checkWit_listDisj_cons ρ ψ Δ o2).mp hout2 with ⟨h0, hψ⟩ | ⟨hne, hΔ⟩
        · simp only [proj1, evalTermPure_condSharp, evalSharp, evalTermPure_fst0, evalTermPure_zero,
            h0, decide_true, ↓reduceIte]
          have hp : evalTermPure (consEnv o2 (consEnv v (consEnv wΓ ρ)))
              (pairTerm zeroTerm (pairTerm (.var 1) (sndTerm (.var 0)))) =
              pairNat 0 (pairNat v (sndNat o2)) := by
            simp only [evalTermPure, evalTerm_pairTerm, evalTerm_zeroTerm, evalTerm_sndTerm,
              evalTerm_var, consEnv_zero, consEnv_succ]; rfl
          rw [hp]
          apply checkWit_listDisj_inl ρ
          simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true, evalSharp_subst,
            env_substZero_fst, env_substZero_snd, fstNat_pairNat, sndNat_pairNat]
          exact ⟨hv_φ, hψ⟩
        · simp only [proj1, evalTermPure_condSharp, evalSharp, evalTermPure_fst0, evalTermPure_zero,
            hne, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hp : evalTermPure (consEnv o2 (consEnv v (consEnv wΓ ρ)))
              (pairTerm oneTerm (sndTerm (.var 0))) = pairNat 1 (sndNat o2) := by
            simp only [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm, evalTerm_sndTerm,
              evalTerm_var, consEnv_zero]
          rw [hp]; exact checkWit_listDisj_inr ρ hΔ
  | @disjL ctx Γ Δ φ ψ _ _ ih₁ ih₂ =>
      obtain ⟨P₁, hP₁⟩ := ih₁; obtain ⟨P₂, hP₂⟩ := ih₂
      let unpack : Fin (ctx + 1) → PV1Term false (ctx + 1) :=
        substZeroInPlace (pairTerm (sndTerm (fstTerm (.var 0))) (sndTerm (.var 0)))
      refine ⟨plsBranch (.eq (fstTerm (fstTerm (.var 0))) zeroTerm)
        (plsSubst unpack P₁) (plsSubst unpack P₂), fun ρ wΓ s hΓ hOpt => ?_⟩
      have henv : (fun i => evalTermPure (consEnv wΓ ρ) (unpack i)) =
          consEnv (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ)) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp only [unpack, substZeroInPlace, Fin.cases_zero, evalTermPure,
            evalTerm_pairTerm, evalTerm_fstTerm, evalTerm_sndTerm, evalTerm_var, consEnv_zero]
        | succ j => rfl
      obtain ⟨hdisj, hΓ0⟩ := (checkWit_listConj_cons ρ (.disj φ ψ) Γ wΓ).mp hΓ
      simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, evalSharp_subst,
        env_substZero_snd, evalTermPure_fst0] at hdisj
      have hff : evalTermPure (consEnv wΓ ρ) (fstTerm (fstTerm (.var 0))) = fstNat (fstNat wΓ) := by
        simp only [evalTermPure, evalTerm_fstTerm, evalTerm_var, consEnv_zero]
      rcases hdisj with ⟨h0, hφ⟩ | ⟨hne, hψ⟩
      · have hc : evalSharp (consEnv wΓ ρ) (.eq (fstTerm (fstTerm (.var 0))) zeroTerm) = true := by
          simp only [evalSharp, hff, h0]; rfl
        have ⟨hlo, hpr⟩ := (plsBranch_spec (.eq (fstTerm (fstTerm (.var 0))) zeroTerm)
          (plsSubst unpack P₁) (plsSubst unpack P₂) (consEnv wΓ ρ) s).1 hc
        rw [hlo, plsSubst_isLocalOpt, henv] at hOpt; rw [hpr, plsSubst_proj, henv]
        exact hP₁ ρ _ s (checkWit_listConj_pair ρ hφ hΓ0) hOpt
      · have hc : evalSharp (consEnv wΓ ρ) (.eq (fstTerm (fstTerm (.var 0))) zeroTerm) = false := by
          simp only [evalSharp, hff, decide_eq_false_iff_not]; exact hne
        have ⟨hlo, hpr⟩ := (plsBranch_spec (.eq (fstTerm (fstTerm (.var 0))) zeroTerm)
          (plsSubst unpack P₁) (plsSubst unpack P₂) (consEnv wΓ ρ) s).2 hc
        rw [hlo, plsSubst_isLocalOpt, henv] at hOpt; rw [hpr, plsSubst_proj, henv]
        exact hP₂ ρ _ s (checkWit_listConj_pair ρ hψ hΓ0) hOpt
  | @disjR ctx Γ Δ φ ψ _ ih =>
      obtain ⟨P, hP⟩ := ih
      let pack : PV1Term false (ctx + 2) :=
        condSharp (.eq (fstTerm (.var 0)) zeroTerm)
          (pairTerm zeroTerm (pairTerm zeroTerm (sndTerm (.var 0))))
          (condSharp (.eq (fstTerm (sndTerm (.var 0))) zeroTerm)
            (pairTerm zeroTerm (pairTerm oneTerm (sndTerm (sndTerm (.var 0)))))
            (pairTerm oneTerm (sndTerm (sndTerm (.var 0)))))
      refine ⟨plsMapProj pack P, fun ρ wΓ s hΓ hOpt => ?_⟩
      rw [plsMapProj_isLocalOpt] at hOpt; rw [plsMapProj_proj]
      have hout := hP ρ wΓ s hΓ hOpt
      set o := evalTermPure (consEnv s (consEnv wΓ ρ)) P.proj
      rcases (checkWit_listDisj_cons ρ φ (ψ :: Δ) o).mp hout with ⟨h0, hφ⟩ | ⟨hne0, hrest⟩
      · simp only [pack, evalTermPure_condSharp, evalSharp, evalTermPure_fst0, evalTermPure_zero,
          h0, decide_true, ↓reduceIte]
        have hp : evalTermPure (consEnv o (consEnv wΓ ρ))
            (pairTerm zeroTerm (pairTerm zeroTerm (sndTerm (.var 0)))) =
            pairNat 0 (pairNat 0 (sndNat o)) := by
          simp only [evalTermPure, evalTerm_pairTerm, evalTerm_zeroTerm, evalTerm_sndTerm,
            evalTerm_var, consEnv_zero]
        rw [hp]; apply checkWit_listDisj_inl ρ
        simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
          evalSharp_subst, env_substZero_snd, evalTermPure_fst0, fstNat_pairNat, sndNat_pairNat]
        exact Or.inl ⟨rfl, hφ⟩
      · rcases (checkWit_listDisj_cons ρ ψ Δ (sndNat o)).mp hrest with ⟨h1, hψ⟩ | ⟨hne1, hΔ⟩
        · simp only [pack, evalTermPure_condSharp, evalSharp, evalTermPure_fst0,
            evalTermPure_fstSnd0, evalTermPure_zero, hne0, h1, decide_false, decide_true,
            Bool.false_eq_true, ↓reduceIte]
          have hp : evalTermPure (consEnv o (consEnv wΓ ρ))
              (pairTerm zeroTerm (pairTerm oneTerm (sndTerm (sndTerm (.var 0))))) =
              pairNat 0 (pairNat 1 (sndNat (sndNat o))) := by
            simp only [evalTermPure, evalTerm_pairTerm, evalTerm_zeroTerm, evalTerm_oneTerm,
              evalTerm_sndTerm, evalTerm_var, consEnv_zero]
          rw [hp]; apply checkWit_listDisj_inl ρ
          simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
            evalSharp_subst, env_substZero_snd, evalTermPure_fst0, fstNat_pairNat, sndNat_pairNat]
          exact Or.inr ⟨rfl, hψ⟩
        · simp only [pack, evalTermPure_condSharp, evalSharp, evalTermPure_fst0,
            evalTermPure_fstSnd0, evalTermPure_zero, hne0, hne1, decide_false, Bool.false_eq_true,
            ↓reduceIte]
          have hp : evalTermPure (consEnv o (consEnv wΓ ρ))
              (pairTerm oneTerm (sndTerm (sndTerm (.var 0)))) = pairNat 1 (sndNat (sndNat o)) := by
            simp only [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm, evalTerm_sndTerm,
              evalTerm_var, consEnv_zero]
          rw [hp]; exact checkWit_listDisj_inr ρ hΔ
  | @bExL ctx Γ Δ b φ _ ih =>
      obtain ⟨P, hP⟩ := ih
      let yT : PV1Term false (ctx + 1) := fstTerm (fstTerm (.var 0))
      let wφT : PV1Term false (ctx + 1) := sndTerm (fstTerm (.var 0))
      let σ : Fin (ctx + 2) → PV1Term false (ctx + 1) :=
        Fin.cases (pairTerm zeroTerm (pairTerm wφT (sndTerm (.var 0))))
          (Fin.cases yT (fun i => .var i.succ))
      refine ⟨plsSubst σ P, fun ρ wΓ s hΓ hOpt => ?_⟩
      let yv := fstNat (fstNat wΓ)
      let wφ := sndNat (fstNat wΓ)
      have henv : (fun i => evalTermPure (consEnv wΓ ρ) (σ i)) =
          consEnv (pairNat 0 (pairNat wφ (sndNat wΓ))) (consEnv yv ρ) := by
        funext i; cases i using Fin.cases with
        | zero => simp only [σ, wφT, Fin.cases_zero, evalTermPure, evalTerm_pairTerm,
            evalTerm_zeroTerm, evalTerm_fstTerm, evalTerm_sndTerm, evalTerm_var, consEnv_zero]; rfl
        | succ j =>
            cases j using Fin.cases with
            | zero => simp only [σ, yT, Fin.cases_succ, Fin.cases_zero, evalTermPure,
                evalTerm_fstTerm, evalTerm_var, consEnv_zero, consEnv_succ]; rfl
            | succ r => rfl
      rw [plsSubst_isLocalOpt, henv] at hOpt; rw [plsSubst_proj, henv]
      obtain ⟨hbex, hΓ0⟩ := (checkWit_listConj_cons ρ (.bEx b φ) Γ wΓ).mp hΓ
      simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true, decide_eq_true_eq,
        evalSharp_subst, env_substBEx, evalTermPure_fst0, evalTermPure_weaken] at hbex
      have hΓ' : evalSharp (consEnv (pairNat 0 (pairNat wφ (sndNat wΓ))) (consEnv yv ρ))
          (listConj (.sharp (.le (.var 0) (b.rename Fin.succ)) :: φ ::
            Γ.map (Sigma1bFormula.rename Fin.succ))).checkWitForm = true := by
        apply checkWit_listConj_pair
        · rw [checkWit_sharp]
          simp only [evalSharp, decide_eq_true_eq, evalTermPure, evalTerm_var, evalTerm_weaken,
            consEnv_zero]
          exact hbex.1
        · apply checkWit_listConj_pair (consEnv yv ρ) hbex.2
          rw [listConj_map_rename, evalSharp_checkWit_rename]; exact hΓ0
      have hout := hP (consEnv yv ρ) _ s hΓ' hOpt
      rw [listDisj_map_rename, evalSharp_checkWit_rename] at hout
      exact hout
  | @bExR ctx Γ Δ b φ t _ _ ih₁ ih₂ =>
      obtain ⟨P₁, hP₁⟩ := ih₁; obtain ⟨P₂, hP₂⟩ := ih₂
      let t1 : PV1Term false (ctx + 2) := (t.rename Fin.succ).rename Fin.succ
      let wrap : PV1Term false (ctx + 2) :=
        condSharp (.eq (fstTerm (.var 0)) zeroTerm)
          (pairTerm zeroTerm (pairTerm t1 (sndTerm (.var 0))))
          (pairTerm oneTerm (sndTerm (.var 0)))
      let Q₁ := plsMapProj wrap P₂
      let Q₂ := plsMapProj (pairTerm oneTerm (sndTerm (.var 0))) P₁
      refine ⟨plsBranch ((PV1SharpFormula.le t b).rename Fin.succ) Q₁ Q₂,
        fun ρ wΓ s hΓ hOpt => ?_⟩
      cases hle : evalSharp ρ (.le t b) with
      | true =>
          have hle' : evalSharp (consEnv wΓ ρ) ((PV1SharpFormula.le t b).rename Fin.succ) = true := by
            rw [evalSharp_weaken]; exact hle
          have ⟨hlo, hpr⟩ := (plsBranch_spec ((PV1SharpFormula.le t b).rename Fin.succ) Q₁ Q₂
            (consEnv wΓ ρ) s).1 hle'
          rw [hlo] at hOpt; rw [hpr]; dsimp only [Q₁] at hOpt ⊢
          rw [plsMapProj_isLocalOpt] at hOpt; rw [plsMapProj_proj]
          have hout := hP₂ ρ wΓ s hΓ hOpt
          set o := evalTermPure (consEnv s (consEnv wΓ ρ)) P₂.proj
          rcases (checkWit_listDisj_cons ρ (φ.subst (substOne t)) Δ o).mp hout with
            ⟨h0, hφ⟩ | ⟨hne, hΔ⟩
          · simp only [wrap, evalTermPure_condSharp, evalSharp, evalTermPure_fst0,
              evalTermPure_zero, h0, decide_true, ↓reduceIte]
            have hp : evalTermPure (consEnv o (consEnv wΓ ρ))
                (pairTerm zeroTerm (pairTerm t1 (sndTerm (.var 0)))) =
                pairNat 0 (pairNat (evalTermPure ρ t) (sndNat o)) := by
              simp only [t1, evalTermPure, evalTerm_pairTerm, evalTerm_zeroTerm, evalTerm_sndTerm,
                evalTerm_weaken, evalTerm_var, consEnv_zero]
            rw [hp]; apply checkWit_listDisj_inl ρ
            simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true, decide_eq_true_eq,
              evalSharp_subst, env_substBEx, evalTermPure_fst0, evalTermPure_weaken,
              fstNat_pairNat, sndNat_pairNat]
            refine ⟨of_decide_eq_true hle, ?_⟩
            rw [evalSharp_checkWit_subst] at hφ
            have henv : (fun i => evalTermPure ρ (substOne t i)) = consEnv (evalTermPure ρ t) ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rwa [henv] at hφ
          · simp only [wrap, evalTermPure_condSharp, evalSharp, evalTermPure_fst0,
              evalTermPure_zero, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hp : evalTermPure (consEnv o (consEnv wΓ ρ))
                (pairTerm oneTerm (sndTerm (.var 0))) = pairNat 1 (sndNat o) := by
              simp only [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm, evalTerm_sndTerm,
                evalTerm_var, consEnv_zero]
            rw [hp]; exact checkWit_listDisj_inr ρ hΔ
      | false =>
          have hle' : evalSharp (consEnv wΓ ρ) ((PV1SharpFormula.le t b).rename Fin.succ) = false := by
            rw [evalSharp_weaken]; exact hle
          have ⟨hlo, hpr⟩ := (plsBranch_spec ((PV1SharpFormula.le t b).rename Fin.succ) Q₁ Q₂
            (consEnv wΓ ρ) s).2 hle'
          rw [hlo] at hOpt; rw [hpr]; dsimp only [Q₂] at hOpt ⊢
          rw [plsMapProj_isLocalOpt] at hOpt; rw [plsMapProj_proj]
          rcases (checkWit_listDisj_cons ρ (.sharp (.le t b)) Δ _).mp (hP₁ ρ wΓ s hΓ hOpt) with
            ⟨_, hlet⟩ | ⟨_, hΔ⟩
          · rw [checkWit_sharp, hle] at hlet; cases hlet
          · have hp : evalTermPure (consEnv (evalTermPure (consEnv s (consEnv wΓ ρ)) P₁.proj)
                (consEnv wΓ ρ)) (pairTerm oneTerm (sndTerm (.var 0))) =
                pairNat 1 (sndNat (evalTermPure (consEnv s (consEnv wΓ ρ)) P₁.proj)) := by
              simp only [evalTermPure, evalTerm_pairTerm, evalTerm_oneTerm, evalTerm_sndTerm,
                evalTerm_var, consEnv_zero]
            rw [hp]; exact checkWit_listDisj_inr ρ hΔ
  | @cut ctx Γ Δ A _ _ ih₁ ih₂ =>
      obtain ⟨P₁, hP₁⟩ := ih₁; obtain ⟨P₂, hP₂⟩ := ih₂
      let stopCond : PV1SharpFormula (ctx + 2) := .neg (.eq (fstTerm (.var 0)) zeroTerm)
      let passVal : PV1Term false (ctx + 2) := sndTerm (.var 0)
      let validV : PV1SharpFormula (ctx + 2) :=
        A.checkWitForm.rename (Fin.cases 0 (fun i => i.succ.succ))
      let P₂Lift : PV1PLSInstance (ctx + 2) :=
        plsSubst (Fin.cases (pairTerm (.var 0) (.var 1)) (fun i => .var i.succ.succ)) P₂
      let proj0 : PV1Term false (ctx + 2) := sndTerm (.var 0)
      let proj1 : PV1Term false (ctx + 3) := .var 0
      refine ⟨plsSeqCompose P₁ stopCond passVal validV P₂Lift proj0 proj1,
        fun ρ wΓ s hΓ hOpt => ?_⟩
      have hBridge : ∀ s₁ : Nat, P₁.IsLocalOpt (consEnv wΓ ρ) s₁ →
          evalSharp (consEnv (evalTermPure (consEnv s₁ (consEnv wΓ ρ)) P₁.proj) (consEnv wΓ ρ))
            stopCond = false →
          evalSharp (consEnv (evalTermPure (consEnv (evalTermPure (consEnv s₁ (consEnv wΓ ρ)) P₁.proj)
            (consEnv wΓ ρ)) passVal) (consEnv wΓ ρ)) validV = true := by
        intro s₁ hOpt1 hst
        simp only [stopCond, evalSharp, Bool.not_eq_false', decide_eq_true_eq, evalTermPure_fst0] at hst
        rcases (checkWit_listDisj_cons ρ A Δ _).mp (hP₁ ρ wΓ s₁ hΓ hOpt1) with ⟨_, hA⟩ | ⟨hne, _⟩
        · simp only [validV, evalSharp_rename, passVal, evalTermPure_snd0]
          convert hA using 2; funext i; cases i using Fin.cases <;> rfl
        · exact (hne hst).elim
      rcases plsSeqCompose_spec P₁ stopCond passVal validV P₂Lift proj0 proj1 (consEnv wΓ ρ) hBridge hOpt with
        ⟨s₁, hOpt1, hstop, hproj⟩ | ⟨v, s₂, hv_val, hOpt2, hproj⟩
      · rw [hproj, evalTermPure_snd0]
        simp only [stopCond, evalSharp, Bool.not_eq_true', decide_eq_false_iff_not,
          evalTermPure_fst0] at hstop
        rcases (checkWit_listDisj_cons ρ A Δ _).mp (hP₁ ρ wΓ s₁ hΓ hOpt1) with ⟨h0, _⟩ | ⟨_, hΔ⟩
        · exact (hstop h0).elim
        · exact hΔ
      · rw [hproj]
        have hv_A : evalSharp (consEnv v ρ) A.checkWitForm = true := by
          simp only [validV, evalSharp_rename] at hv_val
          convert hv_val using 2; funext i; cases i using Fin.cases <;> rfl
        have henv2 : (fun i => evalTermPure (consEnv v (consEnv wΓ ρ))
            (Fin.cases (pairTerm (.var 0) (.var 1)) (fun j => .var j.succ.succ) i)) =
            consEnv (pairNat v wΓ) ρ := by
          funext i; cases i using Fin.cases with
          | zero => simp only [Fin.cases_zero, evalTermPure, evalTerm_pairTerm, evalTerm_var,
              consEnv_zero, consEnv_succ]; rfl
          | succ j => rfl
        rw [plsSubst_isLocalOpt, henv2] at hOpt2
        have hpr2 : evalTermPure (consEnv (evalTermPure (consEnv s₂ (consEnv v (consEnv wΓ ρ)))
            P₂Lift.proj) (consEnv v (consEnv wΓ ρ))) proj1 =
            evalTermPure (consEnv s₂ (consEnv (pairNat v wΓ) ρ)) P₂.proj := by
          change evalTermPure (consEnv s₂ (consEnv v (consEnv wΓ ρ))) P₂Lift.proj = _
          rw [plsSubst_proj, henv2]
        rw [hpr2]
        exact hP₂ ρ (pairNat v wΓ) s₂ (checkWit_listConj_pair ρ hv_A hΓ) hOpt2
  | @ind ctx Γ Δ φ t _ _ ihBase ihStep =>
      obtain ⟨P_base, hBase⟩ := ihBase; obtain ⟨P_step, hStep⟩ := ihStep
      let t1 : PV1Term false (ctx + 1) := t.rename Fin.succ
      let wBound : PV1Term false (ctx + 2) :=
        φ.witBound.rename (Fin.cases 0 (fun i => i.succ.succ))
      let validW : PV1SharpFormula (ctx + 3) :=
        φ.checkWitForm.rename (Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ)))
      let trimW : PV1Term false (ctx + 3) :=
        φ.trimWit.rename (Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ)))
      -- Flatten P_step from (wStep, a, ρ) to (w_a, a, wΓ, ρ)
      let σStep : Fin (ctx + 2) → PV1Term false (ctx + 3) :=
        Fin.cases (pairTerm zeroTerm (pairTerm (.var 0) (.var 2)))
          (Fin.cases (.var 1) (fun i => .var i.succ.succ.succ))
      let P_stepFlat : PV1PLSInstance (ctx + 3) := plsSubst σStep P_step
      refine ⟨plsIndCompose t1 wBound validW trimW P_base P_stepFlat, fun ρ wΓ s hΓ hOpt => ?_⟩
      have hvalid_iff : ∀ a w : Nat,
          evalSharp (consEnv w (consEnv a (consEnv wΓ ρ))) validW =
            evalSharp (consEnv w (consEnv a ρ)) φ.checkWitForm := by
        intro a w; simp only [validW, evalSharp_rename]
        congr 1; funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => cases j using Fin.cases <;> rfl
      have htrim_eq : ∀ a w : Nat,
          evalTermPure (consEnv w (consEnv a (consEnv wΓ ρ))) trimW =
            evalTermPure (consEnv w (consEnv a ρ)) φ.trimWit := by
        intro a w; simp only [trimW, evalTermPure_rename]
        congr 1; funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => cases j using Fin.cases <;> rfl
      have hwBound_eq : ∀ a : Nat,
          evalTermPure (consEnv a (consEnv wΓ ρ)) wBound =
            evalTermPure (consEnv a ρ) φ.witBound := by
        intro a; simp only [wBound, evalTermPure_rename]
        congr 1; funext i; cases i using Fin.cases <;> rfl
      have hStepEnv : ∀ a w : Nat,
          (fun i => evalTermPure (consEnv w (consEnv a (consEnv wΓ ρ))) (σStep i)) =
            consEnv (pairNat 0 (pairNat w wΓ)) (consEnv a ρ) := by
        intro a w; funext i; cases i using Fin.cases with
        | zero => simp only [σStep, Fin.cases_zero, evalTermPure, evalTerm_pairTerm,
            evalTerm_zeroTerm, evalTerm_var, consEnv_zero, consEnv_succ]; rfl
        | succ j => cases j using Fin.cases <;> rfl
      have hTrimLe : ∀ a w : Nat,
          evalTermPure (consEnv w (consEnv a (consEnv wΓ ρ))) trimW ≤
            evalTermPure (consEnv a (consEnv wΓ ρ)) wBound := fun a w => by
        rw [htrim_eq, hwBound_eq]; exact evalTermPure_trimWit_le (consEnv a ρ) φ w
      have hTrimOk : ∀ a w : Nat,
          evalSharp (consEnv w (consEnv a (consEnv wΓ ρ))) validW = true →
          evalSharp (consEnv (evalTermPure (consEnv w (consEnv a (consEnv wΓ ρ))) trimW)
            (consEnv a (consEnv wΓ ρ))) validW = true := fun a w h => by
        rw [hvalid_iff, htrim_eq]; rw [hvalid_iff] at h
        exact evalSharp_checkWit_trimWit (consEnv a ρ) φ w h
      have hBaseOk : ∀ s₀ : Nat, P_base.IsLocalOpt (consEnv wΓ ρ) s₀ →
          fstNat (evalTermPure (consEnv s₀ (consEnv wΓ ρ)) P_base.proj) = 0 →
          evalSharp (consEnv (sndNat (evalTermPure (consEnv s₀ (consEnv wΓ ρ)) P_base.proj))
            (consEnv 0 (consEnv wΓ ρ))) validW = true := by
        intro s₀ hOpt0 hf0
        rw [hvalid_iff]
        rcases (checkWit_listDisj_cons ρ (φ.subst (substOne zeroTerm)) Δ _).mp
            (hBase ρ wΓ s₀ hΓ hOpt0) with ⟨_, hφ0⟩ | ⟨hne, _⟩
        · rw [evalSharp_checkWit_subst] at hφ0
          have henv0 : (fun i => evalTermPure ρ (substOne zeroTerm i)) = consEnv 0 ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rwa [henv0] at hφ0
        · exact (hne hf0).elim
      have hStepOk : ∀ a w s₁ : Nat, a + 1 ≤ evalTermPure (consEnv wΓ ρ) t1 →
          evalSharp (consEnv w (consEnv a (consEnv wΓ ρ))) validW = true →
          P_stepFlat.IsLocalOpt (consEnv w (consEnv a (consEnv wΓ ρ))) s₁ →
          fstNat (evalTermPure (consEnv s₁ (consEnv w (consEnv a (consEnv wΓ ρ)))) P_stepFlat.proj) = 0 →
          evalSharp (consEnv (sndNat (evalTermPure (consEnv s₁ (consEnv w (consEnv a (consEnv wΓ ρ))))
            P_stepFlat.proj)) (consEnv (a + 1) (consEnv wΓ ρ))) validW = true := by
        intro a w s₁ ha hw hOpt1 hf0
        rw [hvalid_iff] at hw ⊢
        rw [evalTermPure_weaken] at ha
        rw [plsSubst_isLocalOpt, hStepEnv] at hOpt1
        rw [plsSubst_proj, hStepEnv] at hf0 ⊢
        have hΓ' : evalSharp (consEnv (pairNat 0 (pairNat w wΓ)) (consEnv a ρ))
            (listConj (.sharp (.le (succTerm (.var 0)) (t.rename Fin.succ)) :: φ ::
              Γ.map (Sigma1bFormula.rename Fin.succ))).checkWitForm = true := by
          apply checkWit_listConj_pair
          · rw [checkWit_sharp]
            simp only [evalSharp, decide_eq_true_eq, evalTermPure, evalTerm_succTerm, evalTerm_var,
              evalTerm_weaken, consEnv_zero]
            exact ha
          · apply checkWit_listConj_pair (consEnv a ρ) hw
            rw [listConj_map_rename, evalSharp_checkWit_rename]; exact hΓ
        rcases (checkWit_listDisj_cons (consEnv a ρ) (φ.subst (substZeroInPlace (succTerm (.var 0))))
            (Δ.map (Sigma1bFormula.rename Fin.succ)) _).mp (hStep (consEnv a ρ) _ s₁ hΓ' hOpt1) with
          ⟨_, hφ1⟩ | ⟨hne, _⟩
        · rw [evalSharp_checkWit_subst] at hφ1
          have henv1 : (fun i => evalTermPure (consEnv a ρ)
              (substZeroInPlace (succTerm (.var 0)) i)) = consEnv (a + 1) ρ := by
            funext i; cases i using Fin.cases with
            | zero => simp only [substZeroInPlace, Fin.cases_zero, evalTermPure, evalTerm_succTerm,
                evalTerm_var, consEnv_zero]
            | succ j => rfl
          rwa [henv1] at hφ1
        · exact (hne hf0).elim
      rcases plsIndCompose_spec t1 wBound validW trimW P_base P_stepFlat (consEnv wΓ ρ)
          hTrimLe hTrimOk hBaseOk hStepOk hOpt with
        ⟨s₀, hOpt0, hdone0, hproj⟩ | ⟨a, w, s₁, ha, hw, hOpt1, hdone1, hproj⟩
      · rw [hproj]
        have hout := hBase ρ wΓ s₀ hΓ hOpt0
        rcases (checkWit_listDisj_cons ρ (φ.subst (substOne zeroTerm)) Δ _).mp hout with
          ⟨hf0, hφ0⟩ | ⟨hne, hΔ⟩
        · rcases hdone0 with hne0 | ht0
          · exact (hne0 hf0).elim
          · rw [evalTermPure_weaken] at ht0
            rw [checkWit_listDisj_cons]; left; refine ⟨hf0, ?_⟩
            rw [evalSharp_checkWit_subst] at hφ0 ⊢
            have henv : (fun i => evalTermPure ρ (substOne t i)) =
                (fun i => evalTermPure ρ (substOne zeroTerm i)) := by
              funext i; cases i using Fin.cases with
              | zero => exact ht0
              | succ j => rfl
            rwa [henv]
        · rw [checkWit_listDisj_cons]; exact Or.inr ⟨hne, hΔ⟩
      · rw [hproj, plsSubst_proj, hStepEnv]
        rw [plsSubst_isLocalOpt, hStepEnv] at hOpt1
        rw [plsSubst_proj, hStepEnv] at hdone1
        rw [evalTermPure_weaken] at ha
        rw [hvalid_iff] at hw
        have hΓ' : evalSharp (consEnv (pairNat 0 (pairNat w wΓ)) (consEnv a ρ))
            (listConj (.sharp (.le (succTerm (.var 0)) (t.rename Fin.succ)) :: φ ::
              Γ.map (Sigma1bFormula.rename Fin.succ))).checkWitForm = true := by
          apply checkWit_listConj_pair
          · rw [checkWit_sharp]
            simp only [evalSharp, decide_eq_true_eq, evalTermPure, evalTerm_succTerm, evalTerm_var,
              evalTerm_weaken, consEnv_zero]
            exact ha
          · apply checkWit_listConj_pair (consEnv a ρ) hw
            rw [listConj_map_rename, evalSharp_checkWit_rename]; exact hΓ
        have hout := hStep (consEnv a ρ) _ s₁ hΓ' hOpt1
        rcases (checkWit_listDisj_cons (consEnv a ρ) (φ.subst (substZeroInPlace (succTerm (.var 0))))
            (Δ.map (Sigma1bFormula.rename Fin.succ)) _).mp hout with
          ⟨hf0, hφ1⟩ | ⟨hne, hΔ⟩
        · rcases hdone1 with hne0 | hat
          · exact (hne0 hf0).elim
          · rw [evalTermPure_weaken] at hat
            rw [checkWit_listDisj_cons]; left; refine ⟨hf0, ?_⟩
            rw [evalSharp_checkWit_subst] at hφ1 ⊢
            have henv : (fun i => evalTermPure ρ (substOne t i)) =
                (fun i => evalTermPure (consEnv a ρ) (substZeroInPlace (succTerm (.var 0)) i)) := by
              funext i; cases i using Fin.cases with
              | zero =>
                  simp only [substOne, substZeroInPlace, Fin.cases_zero, evalTermPure,
                    evalTerm_succTerm, evalTerm_var, consEnv_zero]
                  exact hat.symm
              | succ j => rfl
            rwa [henv]
        · rw [listDisj_map_rename, evalSharp_checkWit_rename] at hΔ
          rw [checkWit_listDisj_cons]; exact Or.inr ⟨hne, hΔ⟩

/-- **Buss–Krajíček (1994) `T¹₂` `Σᵇ₁`-Witnessing Theorem (`t12_sigma1b_witnessing_pls`):**
Every `T¹₂`-provable bounded existential `[] ⊢ [∃ y ≤ b(ρ), φ(y, ρ)]` (`φ ∈ Σᵇ₁`) is constructively
witnessed by a `PV₁`-computable Polynomial Local Search instance `P : PV1PLSInstance ctx` such that
for every input `ρ : Fin ctx → Nat` and every local optimum `s` of `P` at `ρ`, `y = P.proj(s, ρ)`
satisfies `y ≤ b(ρ)` and `evalSigma1b (consEnv y ρ) φ`. -/
theorem t12_sigma1b_witnessing_pls {ctx : Nat} {b : PV1Term false ctx}
    {φ : Sigma1bFormula (ctx + 1)} (π : T12Proof [] [.bEx b φ]) :
    ∃ P : PV1PLSInstance ctx,
      ∀ (ρ : Fin ctx → Nat) (s : Nat),
        P.IsLocalOpt ρ s →
        evalTermPure (consEnv s ρ) P.proj ≤ evalTermPure ρ b ∧
        evalSigma1b (consEnv (evalTermPure (consEnv s ρ) P.proj) ρ) φ := by
  obtain ⟨P₀, hP₀⟩ := t12_sequent_pls_witnessing π
  let P₁ : PV1PLSInstance ctx := plsSubst (Fin.cases zeroTerm PV1Term.var) P₀
  let P : PV1PLSInstance ctx := plsMapProj (fstTerm (sndTerm (.var 0))) P₁
  refine ⟨P, fun ρ s hOpt => ?_⟩
  have henv : (fun i => evalTermPure ρ (Fin.cases zeroTerm PV1Term.var i)) = consEnv 0 ρ := by
    funext i; cases i using Fin.cases <;> rfl
  rw [plsMapProj_isLocalOpt, plsSubst_isLocalOpt, henv] at hOpt
  have hproj : evalTermPure (consEnv s ρ) P.proj =
      fstNat (sndNat (evalTermPure (consEnv s (consEnv 0 ρ)) P₀.proj)) := by
    dsimp only [P, P₁]; rw [plsMapProj_proj, evalTermPure_fstSnd0, plsSubst_proj, henv]
  have hout := hP₀ ρ 0 s rfl hOpt
  rcases (checkWit_listDisj_cons ρ (.bEx b φ) [] _).mp hout with ⟨_, hbex⟩ | ⟨_, hbot⟩
  · rw [hproj]
    have hsem := evalSigma1b_of_checkWit ρ (.bEx b φ) _ hbex
    simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true, decide_eq_true_eq,
      evalSharp_subst, env_substBEx, evalTermPure_fst0, evalTermPure_weaken] at hbex
    exact ⟨hbex.1, evalSigma1b_of_checkWit (consEnv _ ρ) φ _ hbex.2⟩
  · rw [listDisj, checkWit_sharp] at hbot; cases hbot

/-- **Buss–Krajíček (1994) Exact Bidirectional Characterization (`t12_iff_pls_witnessing`):**
Establishes the exact bidirectional equivalence between `T¹₂` and `PLS`:
1. **Totality (`PLS → T¹₂`):** Every `PV1PLSInstance P` has a concrete syntactic `T12Proof` of
   totality `[] ⊢ [∃ s ≤ P.bound, IsLocalOpt(s)]` (via `Σᵇ₁-IND`), AND every component of `P`
   compiles to a clocked polynomial-time `BinaryMachine` (`BMPolyTimeFn`).
2. **Witnessing (`T¹₂ → PLS`):** Every `T¹₂`-provable `∃ y ≤ b, φ(y, ρ)` (`φ ∈ Σᵇ₁`) is
   constructively witnessed by a `PV1PLSInstance P` whose every local optimum `s` projects to a
   valid bounded witness `y ≤ b(ρ)` satisfying `φ(y, ρ)`. -/
theorem t12_iff_pls_witnessing :
    (∀ {ctx : Nat} (P : PV1PLSInstance ctx),
      Nonempty (T12Proof [] [P.totalityFormula]) ∧
      (∀ ρ : Fin ctx → Nat, ∃ s : Nat, P.IsLocalOpt ρ s) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.bound)) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.init)) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.cost)) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.next)) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.proj))) ∧
    (∀ {ctx : Nat} {b : PV1Term false ctx} {φ : Sigma1bFormula (ctx + 1)},
      T12Proof [] [.bEx b φ] →
      ∃ P : PV1PLSInstance ctx,
        (∀ (ρ : Fin ctx → Nat) (s : Nat), P.IsLocalOpt ρ s →
          evalTermPure (consEnv s ρ) P.proj ≤ evalTermPure ρ b ∧
          evalSigma1b (consEnv (evalTermPure (consEnv s ρ) P.proj) ρ) φ) ∧
        BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.bound)) ∧
        BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.init)) ∧
        BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.cost)) ∧
        BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.next)) ∧
        BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.proj))) := by
  refine ⟨fun P => ?_, fun π => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := pls_compiles_to_bm P
    exact ⟨⟨pls_totality_provable_in_t12 P⟩, pls_has_local_opt P, h1, h2, h3, h4, h5⟩
  · obtain ⟨P, hP⟩ := t12_sigma1b_witnessing_pls π
    obtain ⟨h1, h2, h3, h4, h5⟩ := pls_compiles_to_bm P
    exact ⟨P, hP, h1, h2, h3, h4, h5⟩

/-- **Unified Synthesis (`kpt_and_t12_pls_synthesis`):**
Packages both landmark witnessing theorems of Bounded Arithmetic × `TFNP` proved in this suite:
1. **Krajíček–Pudlák–Takeuti (1991) `KPT` Witnessing for `PV₁`:** Every `PV1KPTProof` of
   `∀x̄ ∃y ∀z, target(z, y, x̄)` (`target` open `PV₁`) constructively yields a fixed `k`-round `PV₁`
   Student winning against every Teacher tuple and every adaptive Teacher, with every round move
   compiled to a physical polynomial-time clocked `BinaryMachine` (`BMPolyTimeFn`).
2. **Buss–Krajíček (1994) `T¹₂` ↔ `PLS` Characterization:** Every `PV1PLSInstance` has a concrete
   `T12Proof` of totality via `Σᵇ₁-IND`, and conversely every `T¹₂`-provable `Σᵇ₁` bounded
   existential `∃ y ≤ b, φ(y, ρ)` is constructively witnessed by a `PV1PLSInstance` compiling to
   clocked polynomial-time `BinaryMachine` transducers.

*Honest scope note:* All results are proved unconditionally inside the explicit Gentzen sequent
calculi `PV1KPTProof` and `T12Proof` defined in this suite; no unrelativized complexity separation
(`P ≠ NP`, `NP ≠ coNP`, or `FP ≠ PLS`) is claimed. -/
theorem kpt_and_t12_pls_synthesis :
    (∀ {ctx : Nat} {target : PV1QFFormula false (ctx + 2)},
      PV1KPTProof false [] [] [] target →
      ∃ (k : Nat) (S : PV1StudentStrategy false ctx k),
        (∀ (ρ : Fin ctx → Nat) (zs : Fin k → Nat), S.WinsOnTuple defaultOracleFamily ρ target zs) ∧
        (∀ (ρ : Fin ctx → Nat) (T : List Nat → Nat → Nat),
          ∃ (i : Fin k) (y z : Nat),
            S.runAdaptive defaultOracleFamily ρ target T [] = some (i, y) ∧
            evalQFPure (consEnv z (consEnv y ρ)) target = true) ∧
        (∀ i : Fin k, BMPolyTimeFn (fun w => natToBits (evalPV1Pure (S.roundFunc i) (decodeNatVec w))))) ∧
    (∀ {ctx : Nat} (P : PV1PLSInstance ctx),
      Nonempty (T12Proof [] [P.totalityFormula]) ∧
      (∀ ρ : Fin ctx → Nat, ∃ s : Nat, P.IsLocalOpt ρ s)) ∧
    (∀ {ctx : Nat} {b : PV1Term false ctx} {φ : Sigma1bFormula (ctx + 1)},
      T12Proof [] [.bEx b φ] →
      ∃ P : PV1PLSInstance ctx,
        (∀ (ρ : Fin ctx → Nat) (s : Nat), P.IsLocalOpt ρ s →
          evalTermPure (consEnv s ρ) P.proj ≤ evalTermPure ρ b ∧
          evalSigma1b (consEnv (evalTermPure (consEnv s ρ) P.proj) ρ) φ) ∧
        BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.bound)) ∧
        BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.init)) ∧
        BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.cost)) ∧
        BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.next)) ∧
        BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.proj))) :=
  ⟨fun π => kpt_pv1_extracts_bm_student π,
   fun P => ⟨⟨pls_totality_provable_in_t12 P⟩, pls_has_local_opt P⟩,
   t12_iff_pls_witnessing.2⟩

end PNP.KPTStudentTeacherAndT12PLS
