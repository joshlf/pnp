/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Parigot92LambdaMuSyntaxCore

/-!
# Parigot's `λμ`-Calculus: Subject Reduction and Takahashi Church–Rosser Confluence

This module establishes the two core operational metatheorems for Michel Parigot's classical
`λμ`-calculus (*"λμ-Calculus: An algorithmic interpretation of classical natural deduction"*,
LPAR '92, LNCS 624, pp. 190–201, 1992, `doi:10.1007/bfb0013061`):

1. **Flagship Theorem 1 — Subject Reduction (`parigot92_subject_reduction`):**
   - Proves typing preservation under parallel and single `λ`-substitution (`hasType_substL`,
     `hasType_substL0`) and under Parigot's structural `μ`-substitution
     (`hasType_substStruct1`, `hasTypeCmd_substStruct1`), where substituting `[α ⇐ · u]` updates
     continuation `α : B → C` in `Δ` to `α : C`.
   - Proves that ALL Parigot reduction rules—`β`-arrow, `β`-sum (`caseInl`/`caseInr`),
     structural `μ`-reduction `(μ α. c) u → μ α. c[α ⇐ · u]`, renaming `[β] (μ α. c) → c[α := β]`,
     and simplification `μ α. [α] t → t` (`α ∉ fn(t)`)—strictly preserve multi-conclusion
     classical typing `Γ ⊢ t : A | Δ`, together with multi-step corollaries
     (`parigot92_subject_reduction_star`, `parigot92_subject_reduction_core_star`).
2. **Flagship Theorem 2 — Unconditional Church–Rosser Confluence (`parigot92_church_rosser`):**
   - Constructs spine-aware Takahashi parallel reduction (`ParTerm`, `ParCmd`, `ParList`)
     handling `β`-arrow, `β`-sum, structural `μ`-spines, and `ρ`-renaming simultaneously so that
     the critical pair `(μ α. [α] (μ β. c)) u₁ … u_k` closes in a single parallel step (following
     Takahashi 1995 and Baba–Hirokawa–Fujita 2001).
   - Proves reflexivity, `λ`/`μ`-renaming monotonicity, `λ`-substitution preservation
     (`par_substLAt`), and structural `μ`-substitution preservation (`par_substStruct`).
   - Defines the computable complete development functions (`devT`, `devC`), proves the exact
     **Takahashi Triangle Property** (`par_triangle`), derives the **Diamond Property**
     (`par_diamond`), sandwiches `StepCore ⊆ Par ⊆ StepCore*`, and establishes **Unconditional
     Church–Rosser Confluence** (`parigot92_church_rosser`, `parigot92_church_rosser_cmd`) and
     **Uniqueness of Normal Forms** (`parigot92_normal_form_unique`).

## Prior Art Credit

Subject reduction and confluence for Parigot's `λμ`-calculus originate in Parigot (LPAR '92,
`doi:10.1007/bfb0013061`). The confluence subtleties with simplification and critical pairs were
analyzed by Walter Py (1998), and the parallel-reduction Takahashi-style confluence proof for
`β + μ + ρ` was formulated by Kensuke Baba, Sachio Hirokawa, and Ken-etsu Fujita (2001),
adapting Masako Takahashi's complete-development method (1995). Prior mechanizations of variants
of `λμ` subject reduction and confluence exist in Coq, Agda, and Lean.
-/

namespace PNP.Parigot92SubjectRedConfluenceCore

open PNP.Parigot92LambdaMuSyntaxCore

/-! ## Section 1: Typing Preservation under `λ`- and Structural `μ`-Substitution -/

mutual
  /-- Parallel `λ`-substitution preserves multi-conclusion typing on terms. -/
  theorem hasType_substL {Γ Γ' : Ctx} {t : LMTerm} {A : Ty} {Δ : CoCtx} {σ : Nat → LMTerm}
      (ht : HasType Γ t A Δ)
      (hσ : ∀ x T, Γ[x]? = some T → HasType Γ' (σ x) T Δ) :
      HasType Γ' (substLTerm σ t) A Δ := by
    cases ht with
    | var hx => exact hσ _ _ hx
    | lam ht =>
        refine .lam (hasType_substL ht ?_)
        intro x T hx
        cases x with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
            subst hx
            exact .var (by simp)
        | succ x =>
            exact hasType_shiftL1 (hσ x T hx)
    | app ht hu => exact .app (hasType_substL ht hσ) (hasType_substL hu hσ)
    | mu hc =>
        refine .mu (hasTypeCmd_substL hc ?_)
        intro x T hx
        exact hasType_shiftM1 (hσ x T hx)
    | inl ht => exact .inl (hasType_substL ht hσ)
    | inr ht => exact .inr (hasType_substL ht hσ)
    | case hs ht₁ ht₂ =>
        refine .case (hasType_substL hs hσ) (hasType_substL ht₁ ?_) (hasType_substL ht₂ ?_)
        · intro x T hx
          cases x with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
              subst hx
              exact .var (by simp)
          | succ x => exact hasType_shiftL1 (hσ x T hx)
        · intro x T hx
          cases x with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
              subst hx
              exact .var (by simp)
          | succ x => exact hasType_shiftL1 (hσ x T hx)

  /-- Parallel `λ`-substitution preserves multi-conclusion typing on commands. -/
  theorem hasTypeCmd_substL {Γ Γ' : Ctx} {c : LMCmd} {Δ : CoCtx} {σ : Nat → LMTerm}
      (hc : HasTypeCmd Γ c Δ)
      (hσ : ∀ x T, Γ[x]? = some T → HasType Γ' (σ x) T Δ) :
      HasTypeCmd Γ' (substLCmd σ c) Δ := by
    cases hc with
    | cmd hα ht => exact .cmd hα (hasType_substL ht hσ)
    | bot ht => exact .bot (hasType_substL ht hσ)
end

/-- Single-variable `β`-substitution preserves multi-conclusion typing. -/
theorem hasType_substL0 {Γ : Ctx} {t u : LMTerm} {A B : Ty} {Δ : CoCtx}
    (ht : HasType (B :: Γ) t A Δ) (hu : HasType Γ u B Δ) :
    HasType Γ (substL0 t u) A Δ := by
  refine hasType_substL ht ?_
  intro x T hx
  cases x with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      simpa [substLAtFn] using hu
  | succ x =>
      simp only [substLAtFn]
      exact .var hx

mutual
  /-- Parigot's single-argument structural `μ`-substitution preserves multi-conclusion typing on
  terms, updating continuation `α : B → C` in `Δ` to `α : C`. -/
  theorem hasType_substStruct1 {Γ : Ctx} {t u : LMTerm} {A B C : Ty} {Δ : CoCtx} {α : Nat}
      (ht : HasType Γ t A Δ)
      (hα : Δ[α]? = some (.arr B C))
      (hu : HasType Γ u B (Δ.set α C)) :
      HasType Γ (substStruct1Term α u t) A (Δ.set α C) := by
    cases ht with
    | var hx => exact .var hx
    | lam ht =>
        exact .lam (hasType_substStruct1 ht hα (hasType_shiftL1 hu))
    | app ht₁ ht₂ =>
        exact .app (hasType_substStruct1 ht₁ hα hu) (hasType_substStruct1 ht₂ hα hu)
    | mu hc =>
        have hα' : (A :: Δ)[α + 1]? = some (.arr B C) := hα
        have hu' : HasType Γ (shiftMTerm 1 u) B ((A :: Δ).set (α + 1) C) :=
          hasType_shiftM1 hu
        exact .mu (hasTypeCmd_substStruct1 hc hα' hu')
    | inl ht => exact .inl (hasType_substStruct1 ht hα hu)
    | inr ht => exact .inr (hasType_substStruct1 ht hα hu)
    | case hs ht₁ ht₂ =>
        exact .case (hasType_substStruct1 hs hα hu)
          (hasType_substStruct1 ht₁ hα (hasType_shiftL1 hu))
          (hasType_substStruct1 ht₂ hα (hasType_shiftL1 hu))

  /-- Parigot's single-argument structural `μ`-substitution preserves multi-conclusion typing on
  commands, updating continuation `α : B → C` in `Δ` to `α : C`. -/
  theorem hasTypeCmd_substStruct1 {Γ : Ctx} {c : LMCmd} {u : LMTerm} {B C : Ty}
      {Δ : CoCtx} {α : Nat}
      (hc : HasTypeCmd Γ c Δ)
      (hα : Δ[α]? = some (.arr B C))
      (hu : HasType Γ u B (Δ.set α C)) :
      HasTypeCmd Γ (substStruct1Cmd α u c) (Δ.set α C) := by
    cases hc with
    | @cmd _ _ β _ T hβ ht =>
        simp only [substStruct1Cmd, substStructCmd]
        by_cases h : β = α
        · subst h
          rw [hα] at hβ
          injection hβ with hT
          subst hT
          simp only [↓reduceIte, applySpine]
          have hlt : β < Δ.length := by
            cases hlen : Δ[β]? with
            | none => rw [hlen] at hα; cases hα
            | some _ => exact (List.getElem?_eq_some_iff.mp hlen).1
          have hset : (Δ.set β C)[β]? = some C := by
            simp [List.getElem?_set_self hlt]
          exact .cmd hset (.app (hasType_substStruct1 ht hα hu) hu)
        · simp only [h, ↓reduceIte]
          have hset : (Δ.set α C)[β]? = some T := by
            rw [List.getElem?_set_ne (Ne.symm h)]
            exact hβ
          exact .cmd hset (hasType_substStruct1 ht hα hu)
    | bot ht =>
        exact .bot (hasType_substStruct1 ht hα hu)
end

/-! ## Section 2: Flagship Theorem 1 — Subject Reduction -/

mutual
  /-- **Flagship Theorem 1 (Parigot 1992 — Subject Reduction, Terms):**
  Every full Parigot reduction rule (`β`-arrow, `β`-sum, structural `μ`, renaming `ρ`, and
  simplification `θ`) preserves multi-conclusion classical typing `Γ ⊢ t : A | Δ`. -/
  theorem parigot92_subject_reduction {Γ : Ctx} {t t' : LMTerm} {A : Ty} {Δ : CoCtx}
      (ht : HasType Γ t A Δ) (hstep : StepFullT t t') :
      HasType Γ t' A Δ := by
    cases hstep with
    | beta body u =>
        cases ht with
        | app hf hu =>
            cases hf with
            | lam hbody => exact hasType_substL0 hbody hu
    | caseInl v t₁ t₂ =>
        cases ht with
        | case hs ht₁ _ =>
            cases hs with
            | inl hv => exact hasType_substL0 ht₁ hv
    | caseInr v t₁ t₂ =>
        cases ht with
        | case hs _ ht₂ =>
            cases hs with
            | inr hv => exact hasType_substL0 ht₂ hv
    | muApp c u =>
        cases ht with
        | app hf hu =>
            cases hf with
            | mu hc =>
                rename_i B
                have hα : ((.arr B A) :: Δ)[0]? = some (.arr B A) := rfl
                have hu' : HasType Γ (shiftMTerm 1 u) B (((.arr B A) :: Δ).set 0 A) :=
                  hasType_shiftM1 hu
                exact .mu (hasTypeCmd_substStruct1 hc hα hu')
    | simpMu body hfree =>
        cases ht with
        | mu hc =>
            cases hc with
            | cmd h0 hbody =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
                subst h0
                exact hasType_unshiftM hbody hfree
    | lam h =>
        cases ht with
        | lam hbody => exact .lam (parigot92_subject_reduction hbody h)
    | appL h =>
        cases ht with
        | app hf hu => exact .app (parigot92_subject_reduction hf h) hu
    | appR h =>
        cases ht with
        | app hf hu => exact .app hf (parigot92_subject_reduction hu h)
    | mu h =>
        cases ht with
        | mu hc => exact .mu (parigot92_subject_reduction_cmd hc h)
    | inl h =>
        cases ht with
        | inl hbody => exact .inl (parigot92_subject_reduction hbody h)
    | inr h =>
        cases ht with
        | inr hbody => exact .inr (parigot92_subject_reduction hbody h)
    | caseS h =>
        cases ht with
        | case hs ht₁ ht₂ => exact .case (parigot92_subject_reduction hs h) ht₁ ht₂
    | caseL h =>
        cases ht with
        | case hs ht₁ ht₂ => exact .case hs (parigot92_subject_reduction ht₁ h) ht₂
    | caseR h =>
        cases ht with
        | case hs ht₁ ht₂ => exact .case hs ht₁ (parigot92_subject_reduction ht₂ h)

  /-- **Flagship Theorem 1 (Parigot 1992 — Subject Reduction, Commands):**
  Every full Parigot command reduction (`ρ` and congruences) preserves `Γ ⊢ c | Δ`. -/
  theorem parigot92_subject_reduction_cmd {Γ : Ctx} {c c' : LMCmd} {Δ : CoCtx}
      (hc : HasTypeCmd Γ c Δ) (hstep : StepFullC c c') :
      HasTypeCmd Γ c' Δ := by
    cases hstep with
    | rho α d =>
        cases hc with
        | cmd hα ht =>
            cases ht with
            | mu hd => exact hasTypeCmd_renM0 hd hα
    | cmd h =>
        cases hc with
        | cmd hα ht => exact .cmd hα (parigot92_subject_reduction ht h)
    | bot h =>
        cases hc with
        | bot ht => exact .bot (parigot92_subject_reduction ht h)
end

/-- Multi-step Subject Reduction for full Parigot reduction (`StepFullStarT`). -/
theorem parigot92_subject_reduction_star {Γ : Ctx} {t t' : LMTerm} {A : Ty} {Δ : CoCtx}
    (ht : HasType Γ t A Δ) (hstar : StepFullStarT t t') :
    HasType Γ t' A Δ := by
  induction hstar with
  | refl => exact ht
  | head hstep _ ih => exact ih (parigot92_subject_reduction ht hstep)

/-- Multi-step Subject Reduction for full Parigot command reduction (`StepFullStarC`). -/
theorem parigot92_subject_reduction_cmd_star {Γ : Ctx} {c c' : LMCmd} {Δ : CoCtx}
    (hc : HasTypeCmd Γ c Δ) (hstar : StepFullStarC c c') :
    HasTypeCmd Γ c' Δ := by
  induction hstar with
  | refl => exact hc
  | head hstep _ ih => exact ih (parigot92_subject_reduction_cmd hc hstep)

/-- Multi-step Subject Reduction for core Parigot reduction (`StepCoreStarT`). -/
theorem parigot92_subject_reduction_core_star {Γ : Ctx} {t t' : LMTerm} {A : Ty} {Δ : CoCtx}
    (ht : HasType Γ t A Δ) (hstar : StepCoreStarT t t') :
    HasType Γ t' A Δ :=
  parigot92_subject_reduction_star ht (stepCoreStarT_to_stepFullStarT hstar)

/-! ## Section 3: Spine-Aware Takahashi Parallel Reduction (`ParTerm`, `ParCmd`, `ParList`) -/

mutual
  /-- Spine-aware Takahashi parallel reduction on `λμ`-terms handling `β`-arrow, `β`-sum, and
  arbitrary-length structural `μ`-spines simultaneously. -/
  inductive ParTerm : LMTerm → LMTerm → Prop where
    -- Variable reflexivity.
    | var (x : Nat) : ParTerm (.var x) (.var x)
    -- Parallel reduction under `λ`.
    | lam {t t' : LMTerm} : ParTerm t t' → ParTerm (.lam t) (.lam t')
    -- Parallel reduction of application subterms.
    | app {t t' u u' : LMTerm} : ParTerm t t' → ParTerm u u' → ParTerm (.app t u) (.app t' u')
    -- Parallel reduction under `μ`.
    | mu {c c' : LMCmd} : ParCmd c c' → ParTerm (.mu c) (.mu c')
    -- Parallel reduction under `inl`.
    | inl {t t' : LMTerm} : ParTerm t t' → ParTerm (.inl t) (.inl t')
    -- Parallel reduction under `inr`.
    | inr {t t' : LMTerm} : ParTerm t t' → ParTerm (.inr t) (.inr t')
    -- Parallel reduction of `case` subterms.
    | case {s s' t₁ t₁' t₂ t₂' : LMTerm} :
        ParTerm s s' → ParTerm t₁ t₁' → ParTerm t₂ t₂' →
        ParTerm (.case s t₁ t₂) (.case s' t₁' t₂')
    -- Simultaneous arrow `β`-contraction.
    | beta {t t' u u' : LMTerm} :
        ParTerm t t' → ParTerm u u' → ParTerm (.app (.lam t) u) (substL0 t' u')
    -- Simultaneous left sum `β`-contraction.
    | caseInl {v v' t₁ t₁' t₂ : LMTerm} :
        ParTerm v v' → ParTerm t₁ t₁' → ParTerm (.case (.inl v) t₁ t₂) (substL0 t₁' v')
    -- Simultaneous right sum `β`-contraction.
    | caseInr {v v' t₁ t₂ t₂' : LMTerm} :
        ParTerm v v' → ParTerm t₂ t₂' → ParTerm (.case (.inr v) t₁ t₂) (substL0 t₂' v')
    -- Simultaneous structural `μ`-spine contraction:
    -- `(μ. c) u₁ … u_k ⇒ μ. c'[0 ⇐ · (shiftM 1 u₁') … (shiftM 1 u_k')]`.
    | muSpine {c c' : LMCmd} {us us' : List LMTerm} :
        ParCmd c c' → ParList us us' →
        ParTerm (applySpine (.mu c) us)
          (.mu (substStructCmd 0 (us'.map (shiftMTerm 1)) c'))

  /-- Spine-aware Takahashi parallel reduction on `λμ`-commands. -/
  inductive ParCmd : LMCmd → LMCmd → Prop where
    -- Parallel reduction inside `[α] t`.
    | cmd {α : Nat} {t t' : LMTerm} : ParTerm t t' → ParCmd (.cmd α t) (.cmd α t')
    -- Parallel reduction inside `[⊥] t`.
    | bot {t t' : LMTerm} : ParTerm t t' → ParCmd (.bot t) (.bot t')
    -- Simultaneous structural `μ`-spine + `ρ`-renaming contraction:
    -- `[α] ((μ. c) u₁ … u_k) ⇒ (c'[0 ⇐ · (shiftM 1 u₁') … (shiftM 1 u_k')])[0 := α]`.
    | rhoSpine {α : Nat} {c c' : LMCmd} {us us' : List LMTerm} :
        ParCmd c c' → ParList us us' →
        ParCmd (.cmd α (applySpine (.mu c) us))
          (renM0Cmd α (substStructCmd 0 (us'.map (shiftMTerm 1)) c'))

  /-- Pointwise parallel reduction on argument spines. -/
  inductive ParList : List LMTerm → List LMTerm → Prop where
    -- Empty spine.
    | nil : ParList [] []
    -- Cons spine step.
    | cons {u u' : LMTerm} {us us' : List LMTerm} :
        ParTerm u u' → ParList us us' → ParList (u :: us) (u' :: us')
end

/-- `ParList` is closed under list concatenation. -/
theorem ParList.append {us us' vs vs' : List LMTerm}
    (hu : ParList us us') (hv : ParList vs vs') :
    ParList (us ++ vs) (us' ++ vs') := by
  cases hu with
  | nil => exact hv
  | cons h hus => exact .cons h (ParList.append hus hv)

/-- `ParTerm` is closed under `applySpine`. -/
theorem parTerm_applySpine {us us' : List LMTerm} (hus : ParList us us') :
    ∀ {f f' : LMTerm}, ParTerm f f' → ParTerm (applySpine f us) (applySpine f' us') := by
  cases hus with
  | nil => intro f f' hf; exact hf
  | cons hu hus' => intro f f' hf; exact parTerm_applySpine hus' (.app hf hu)

mutual
  /-- Reflexivity of parallel reduction on terms. -/
  theorem parTerm_refl (t : LMTerm) : ParTerm t t := by
    cases t with
    | var x => exact .var x
    | lam t => exact .lam (parTerm_refl t)
    | app t u => exact .app (parTerm_refl t) (parTerm_refl u)
    | mu c => exact .mu (parCmd_refl c)
    | inl t => exact .inl (parTerm_refl t)
    | inr t => exact .inr (parTerm_refl t)
    | case s t₁ t₂ => exact .case (parTerm_refl s) (parTerm_refl t₁) (parTerm_refl t₂)

  /-- Reflexivity of parallel reduction on commands. -/
  theorem parCmd_refl (c : LMCmd) : ParCmd c c := by
    cases c with
    | cmd α t => exact .cmd (parTerm_refl t)
    | bot t => exact .bot (parTerm_refl t)
end

/-- Reflexivity of parallel reduction on argument spines. -/
theorem parList_refl (us : List LMTerm) : ParList us us := by
  induction us with
  | nil => exact .nil
  | cons u us ih => exact .cons (parTerm_refl u) ih

mutual
  /-- Structural AST size of a `λμ`-term, used as termination measure for parallel-reduction
  metatheory, `devT`, and strong induction in Takahashi's triangle lemma. -/
  def sizeT : LMTerm → Nat
    | .var _ => 1
    | .lam t => sizeT t + 1
    | .app t u => sizeT t + sizeT u + 1
    | .mu c => sizeC c + 1
    | .inl t => sizeT t + 1
    | .inr t => sizeT t + 1
    | .case s t₁ t₂ => sizeT s + sizeT t₁ + sizeT t₂ + 1

  /-- Structural AST size of a `λμ`-command. -/
  def sizeC : LMCmd → Nat
    | .cmd _ t => sizeT t + 1
    | .bot t => sizeT t + 1
end

/-- Sum of sizes of a list of terms. -/
def sizeList : List LMTerm → Nat
  | [] => 0
  | u :: us => sizeT u + sizeList us

/-- Every term has positive size. -/
theorem sizeT_pos (t : LMTerm) : 0 < sizeT t := by
  cases t <;> simp [sizeT]

/-- Every command has positive size. -/
theorem sizeC_pos (c : LMCmd) : 0 < sizeC c := by
  cases c <;> simp [sizeC]

/-- Exact size formula for `applySpine f us`. -/
theorem sizeT_applySpine (f : LMTerm) (us : List LMTerm) :
    sizeT (applySpine f us) = sizeT f + sizeList us + us.length := by
  induction us generalizing f with
  | nil => simp [applySpine, sizeList]
  | cons u us ih =>
      simp only [applySpine, sizeList, List.length_cons, ih (.app f u), sizeT]
      omega

/-- Every element in a spine has size at most the spine's `sizeList`. -/
theorem sizeT_le_sizeList {u : LMTerm} {us : List LMTerm} (h : u ∈ us) :
    sizeT u ≤ sizeList us := by
  induction us with
  | nil => cases h
  | cons a us ih =>
      simp only [List.mem_cons] at h
      simp only [sizeList]
      rcases h with rfl | h
      · omega
      · have := ih h; omega

/-- Spine size bound for `decomposeApp`: head and every spine argument are smaller than `t`. -/
theorem decomposeApp_size_le (t : LMTerm) :
    sizeT (decomposeApp t).1 + sizeList (decomposeApp t).2 + (decomposeApp t).2.length =
      sizeT t := by
  have h := applySpine_decomposeApp t
  rw [← sizeT_applySpine (decomposeApp t).1 (decomposeApp t).2, h]

/-- `λ`-renaming commutes with `substL0`. -/
private theorem renLTerm_substL0 (ρ : Nat → Nat) (t u : LMTerm) :
    renLTerm ρ (substL0 t u) = substL0 (renLTerm (liftRen ρ) t) (renLTerm ρ u) := by
  simp only [substL0, substLAt]
  rw [renLTerm_substLTerm, substLTerm_renLTerm]
  congr 1; funext n; cases n <;> rfl

mutual
  /-- Monotonicity of `ParTerm` under `λ`-renaming. -/
  theorem parTerm_renL (ρ : Nat → Nat) {t t' : LMTerm} (h : ParTerm t t') :
      ParTerm (renLTerm ρ t) (renLTerm ρ t') := by
    cases h with
    | var x => exact .var (ρ x)
    | lam ht => exact .lam (parTerm_renL (liftRen ρ) ht)
    | app ht hu => exact .app (parTerm_renL ρ ht) (parTerm_renL ρ hu)
    | mu hc => exact .mu (parCmd_renL ρ hc)
    | inl ht => exact .inl (parTerm_renL ρ ht)
    | inr ht => exact .inr (parTerm_renL ρ ht)
    | case hs ht₁ ht₂ =>
        exact .case (parTerm_renL ρ hs)
          (parTerm_renL (liftRen ρ) ht₁) (parTerm_renL (liftRen ρ) ht₂)
    | beta ht hu =>
        rw [renLTerm_substL0]
        exact .beta (parTerm_renL (liftRen ρ) ht) (parTerm_renL ρ hu)
    | caseInl hv ht₁ =>
        rw [renLTerm_substL0]
        exact .caseInl (parTerm_renL ρ hv) (parTerm_renL (liftRen ρ) ht₁)
    | caseInr hv ht₂ =>
        rw [renLTerm_substL0]
        exact .caseInr (parTerm_renL ρ hv) (parTerm_renL (liftRen ρ) ht₂)
    | muSpine hc hus =>
        rename_i c c' us us'
        rw [renLTerm_applySpine]
        simp only [renLTerm, renLCmd_substStructCmd, List.map_map]
        have hmap :
            us'.map (renLTerm ρ ∘ shiftMTerm 1) = (us'.map (renLTerm ρ)).map (shiftMTerm 1) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro u _
          simp only [Function.comp_apply, renLTerm_renMTerm]
        rw [hmap]
        exact .muSpine (parCmd_renL ρ hc) (parList_renL ρ hus)
  termination_by sizeT t
  decreasing_by
    all_goals simp_wf
    all_goals simp [sizeT, sizeT_applySpine]
    all_goals omega

  /-- Monotonicity of `ParCmd` under `λ`-renaming. -/
  theorem parCmd_renL (ρ : Nat → Nat) {c c' : LMCmd} (h : ParCmd c c') :
      ParCmd (renLCmd ρ c) (renLCmd ρ c') := by
    cases h with
    | cmd ht => exact .cmd (parTerm_renL ρ ht)
    | bot ht => exact .bot (parTerm_renL ρ ht)
    | rhoSpine hc hus =>
        rename_i α c c' us us'
        simp only [renLCmd, renLTerm_applySpine, renLTerm]
        rw [renLCmd_renMCmd, renLCmd_substStructCmd, List.map_map]
        have hmap :
            us'.map (renLTerm ρ ∘ shiftMTerm 1) = (us'.map (renLTerm ρ)).map (shiftMTerm 1) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro u _
          simp only [Function.comp_apply, renLTerm_renMTerm]
        rw [hmap]
        exact .rhoSpine (parCmd_renL ρ hc) (parList_renL ρ hus)
  termination_by sizeC c
  decreasing_by
    all_goals simp_wf
    all_goals simp [sizeT, sizeC, sizeT_applySpine]
    all_goals omega

  /-- Monotonicity of `ParList` under `λ`-renaming. -/
  theorem parList_renL (ρ : Nat → Nat) {us us' : List LMTerm} (h : ParList us us') :
      ParList (us.map (renLTerm ρ)) (us'.map (renLTerm ρ)) := by
    cases h with
    | nil => exact .nil
    | cons hu hus => exact .cons (parTerm_renL ρ hu) (parList_renL ρ hus)
  termination_by sizeList us + us.length
  decreasing_by
    all_goals simp_wf
    all_goals simp [sizeList]
    all_goals omega
end

/-- `k`-fold lifting of an index renaming `ρ` under `k` binders. -/
def liftRenN : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, ρ => ρ
  | k + 1, ρ => liftRen (liftRenN k ρ)

mutual
  /-- Helper for `renMCmd_lift_substStruct0` on terms. -/
  private theorem renMTerm_lift_substStruct_aux (ρ : Nat → Nat) (k : Nat) (us : List LMTerm)
      (t : LMTerm) :
      renMTerm (liftRenN (k + 1) ρ)
          (substStructTerm k (us.map (renMTerm (shiftAtFn k 1))) t) =
        substStructTerm k ((us.map (renMTerm (liftRenN k ρ))).map (renMTerm (shiftAtFn k 1)))
          (renMTerm (liftRenN (k + 1) ρ) t) := by
    cases t with
    | var _ => rfl
    | lam t =>
        simp only [renMTerm, substStructTerm, List.map_map]
        have hmap1 :
            us.map (shiftLTerm 1 ∘ renMTerm (shiftAtFn k 1)) =
              (us.map (shiftLTerm 1)).map (renMTerm (shiftAtFn k 1)) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro u _; simp only [Function.comp_apply, renLTerm_renMTerm]
        have hmap2 :
            us.map (shiftLTerm 1 ∘ renMTerm (shiftAtFn k 1) ∘ renMTerm (liftRenN k ρ)) =
              ((us.map (shiftLTerm 1)).map (renMTerm (liftRenN k ρ))).map
                (renMTerm (shiftAtFn k 1)) := by
          rw [List.map_map, List.map_map]
          apply List.map_congr_left
          intro u _
          simp only [Function.comp_apply, renLTerm_renMTerm]
        rw [hmap1, renMTerm_lift_substStruct_aux ρ k (us.map (shiftLTerm 1)) t, ← hmap2]
    | app t u =>
        simp [renMTerm, substStructTerm, renMTerm_lift_substStruct_aux ρ k]
    | mu c =>
        simp only [renMTerm, substStructTerm, List.map_map]
        have hmap1 :
            us.map (shiftMTerm 1 ∘ renMTerm (shiftAtFn k 1)) =
              (us.map (shiftMTerm 1)).map (renMTerm (shiftAtFn (k + 1) 1)) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro u _
          simp only [Function.comp_apply, shiftMTerm, renMTerm_comp, shiftFn1_comp_shiftAtFn]
        have hmap2 :
            us.map (shiftMTerm 1 ∘ renMTerm (shiftAtFn k 1) ∘ renMTerm (liftRenN k ρ)) =
              ((us.map (shiftMTerm 1)).map (renMTerm (liftRenN (k + 1) ρ))).map
                (renMTerm (shiftAtFn (k + 1) 1)) := by
          rw [List.map_map, List.map_map]
          apply List.map_congr_left
          intro u _
          simp only [Function.comp_apply, shiftMTerm, renMTerm_comp]
          congr 1
          funext n
          simp only [Function.comp_apply, shiftFn, shiftAtFn, liftRenN, liftRen]
          by_cases h : liftRenN k ρ n < k <;> simp [h] <;> omega
        change LMTerm.mu (renMCmd (liftRenN (k + 2) ρ) _) =
          LMTerm.mu (substStructCmd (k + 1) _ (renMCmd (liftRenN (k + 2) ρ) c))
        rw [hmap1, renMCmd_lift_substStruct_aux ρ (k + 1) (us.map (shiftMTerm 1)) c, ← hmap2]
    | inl t => simp [renMTerm, substStructTerm, renMTerm_lift_substStruct_aux ρ k]
    | inr t => simp [renMTerm, substStructTerm, renMTerm_lift_substStruct_aux ρ k]
    | case s t₁ t₂ =>
        simp only [renMTerm, substStructTerm, List.map_map]
        have hmap1 :
            us.map (shiftLTerm 1 ∘ renMTerm (shiftAtFn k 1)) =
              (us.map (shiftLTerm 1)).map (renMTerm (shiftAtFn k 1)) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro u _; simp only [Function.comp_apply, renLTerm_renMTerm]
        have hmap2 :
            us.map (shiftLTerm 1 ∘ renMTerm (shiftAtFn k 1) ∘ renMTerm (liftRenN k ρ)) =
              ((us.map (shiftLTerm 1)).map (renMTerm (liftRenN k ρ))).map
                (renMTerm (shiftAtFn k 1)) := by
          rw [List.map_map, List.map_map]
          apply List.map_congr_left
          intro u _
          simp only [Function.comp_apply, renLTerm_renMTerm]
        rw [renMTerm_lift_substStruct_aux ρ k us s, hmap1,
          renMTerm_lift_substStruct_aux ρ k (us.map (shiftLTerm 1)) t₁,
          renMTerm_lift_substStruct_aux ρ k (us.map (shiftLTerm 1)) t₂, ← hmap2]
        simp only [List.map_map]

  /-- Helper for `renMCmd_lift_substStruct0` on commands. -/
  private theorem renMCmd_lift_substStruct_aux (ρ : Nat → Nat) (k : Nat) (us : List LMTerm)
      (c : LMCmd) :
      renMCmd (liftRenN (k + 1) ρ)
          (substStructCmd k (us.map (renMTerm (shiftAtFn k 1))) c) =
        substStructCmd k ((us.map (renMTerm (liftRenN k ρ))).map (renMTerm (shiftAtFn k 1)))
          (renMCmd (liftRenN (k + 1) ρ) c) := by
    have hfix : ∀ n, liftRenN (k + 1) ρ n = k ↔ n = k := by
      clear c
      induction k with
      | zero =>
          intro n; cases n <;> simp [liftRenN, liftRen]
      | succ k ih =>
          intro n
          cases n with
          | zero => simp [liftRenN, liftRen]
          | succ n =>
              simp only [liftRenN, liftRen, Nat.succ.injEq]
              exact ih n
    have hcomm_shift :
        liftRenN (k + 1) ρ ∘ shiftAtFn k 1 =
          shiftAtFn k 1 ∘ liftRenN k ρ := by
      clear c hfix
      induction k with
      | zero =>
          funext n; simp [liftRenN, liftRen, shiftFn]
      | succ k ih =>
          funext n
          cases n with
          | zero => simp [liftRenN, liftRen, shiftAtFn]
          | succ n =>
              have h1 : shiftAtFn (k + 1) 1 (n + 1) = shiftAtFn k 1 n + 1 := by
                simp only [shiftAtFn]
                by_cases h : n < k <;> simp [h] <;> omega
              have h2 : shiftAtFn (k + 1) 1 (liftRenN k ρ n + 1) =
                  shiftAtFn k 1 (liftRenN k ρ n) + 1 := by
                simp only [shiftAtFn]
                by_cases h : liftRenN k ρ n < k <;> simp [h] <;> omega
              simp only [Function.comp_apply, liftRenN, liftRen, h1, h2]
              exact congrArg Nat.succ (congrFun ih n)
    cases c with
    | cmd β t =>
        simp only [renMCmd, substStructCmd]
        by_cases h : β = k
        · subst h
          have hβ : liftRenN (β + 1) ρ β = β := (hfix β).mpr rfl
          simp only [↓reduceIte, hβ, renMCmd, renMTerm_applySpine, List.map_map]
          rw [renMTerm_lift_substStruct_aux ρ β us t]
          have hmap :
              us.map (renMTerm (liftRenN (β + 1) ρ) ∘ renMTerm (shiftAtFn β 1)) =
                us.map (renMTerm (shiftAtFn β 1) ∘ renMTerm (liftRenN β ρ)) := by
            apply List.map_congr_left
            intro u _
            simp only [Function.comp_apply, renMTerm_comp, hcomm_shift]
          rw [hmap]
          simp only [List.map_map]
        · have hβ : liftRenN (k + 1) ρ β ≠ k := fun heq => h ((hfix β).mp heq)
          simp only [h, hβ, ↓reduceIte, renMCmd]
          rw [renMTerm_lift_substStruct_aux ρ k us t]
    | bot t =>
        simp [renMCmd, substStructCmd, renMTerm_lift_substStruct_aux ρ k us t]
end

/-- Commutation helper: `renMCmd (liftRen ρ)` commutes with `substStructCmd 0 (us.map (shiftMTerm 1))`. -/
private theorem renMCmd_lift_substStruct0 (ρ : Nat → Nat) (us : List LMTerm) (c : LMCmd) :
    renMCmd (liftRen ρ) (substStructCmd 0 (us.map (shiftMTerm 1)) c) =
      substStructCmd 0 ((us.map (renMTerm ρ)).map (shiftMTerm 1)) (renMCmd (liftRen ρ) c) := by
  simpa [liftRenN, shiftAtFn_zero, shiftMTerm] using renMCmd_lift_substStruct_aux ρ 0 us c

/-- Renaming interaction: `ρ ∘ renM0Fn α = renM0Fn (ρ α) ∘ liftRen ρ`. -/
theorem comp_renM0Fn (ρ : Nat → Nat) (α : Nat) :
    ρ ∘ renM0Fn α = renM0Fn (ρ α) ∘ liftRen ρ := by
  funext n; cases n <;> rfl

mutual
  /-- Monotonicity of `ParTerm` under arbitrary `μ`-renaming. -/
  theorem parTerm_renM (ρ : Nat → Nat) {t t' : LMTerm} (h : ParTerm t t') :
      ParTerm (renMTerm ρ t) (renMTerm ρ t') := by
    cases h with
    | var x => exact .var x
    | lam ht => exact .lam (parTerm_renM ρ ht)
    | app ht hu => exact .app (parTerm_renM ρ ht) (parTerm_renM ρ hu)
    | mu hc => exact .mu (parCmd_renM (liftRen ρ) hc)
    | inl ht => exact .inl (parTerm_renM ρ ht)
    | inr ht => exact .inr (parTerm_renM ρ ht)
    | case hs ht₁ ht₂ =>
        exact .case (parTerm_renM ρ hs) (parTerm_renM ρ ht₁) (parTerm_renM ρ ht₂)
    | beta ht hu =>
        rw [renMTerm_substLAt]
        exact .beta (parTerm_renM ρ ht) (parTerm_renM ρ hu)
    | caseInl hv ht₁ =>
        rw [renMTerm_substLAt]
        exact .caseInl (parTerm_renM ρ hv) (parTerm_renM ρ ht₁)
    | caseInr hv ht₂ =>
        rw [renMTerm_substLAt]
        exact .caseInr (parTerm_renM ρ hv) (parTerm_renM ρ ht₂)
    | muSpine hc hus =>
        rw [renMTerm_applySpine]
        simp only [renMTerm, renMCmd_lift_substStruct0]
        exact .muSpine (parCmd_renM (liftRen ρ) hc) (parList_renM ρ hus)
  termination_by sizeT t
  decreasing_by
    all_goals simp_wf
    all_goals simp [sizeT, sizeT_applySpine]
    all_goals omega

  /-- Monotonicity of `ParCmd` under arbitrary `μ`-renaming. -/
  theorem parCmd_renM (ρ : Nat → Nat) {c c' : LMCmd} (h : ParCmd c c') :
      ParCmd (renMCmd ρ c) (renMCmd ρ c') := by
    cases h with
    | cmd ht => exact .cmd (parTerm_renM ρ ht)
    | bot ht => exact .bot (parTerm_renM ρ ht)
    | rhoSpine hc hus =>
        rename_i α c c' us us'
        simp only [renMCmd, renMTerm_applySpine, renMTerm, renM0Cmd]
        rw [renMCmd_comp, comp_renM0Fn, ← renMCmd_comp, renMCmd_lift_substStruct0]
        exact .rhoSpine (parCmd_renM (liftRen ρ) hc) (parList_renM ρ hus)
  termination_by sizeC c
  decreasing_by
    all_goals simp_wf
    all_goals simp [sizeT, sizeC, sizeT_applySpine]
    all_goals omega

  /-- Monotonicity of `ParList` under arbitrary `μ`-renaming. -/
  theorem parList_renM (ρ : Nat → Nat) {us us' : List LMTerm} (h : ParList us us') :
      ParList (us.map (renMTerm ρ)) (us'.map (renMTerm ρ)) := by
    cases h with
    | nil => exact .nil
    | cons hu hus => exact .cons (parTerm_renM ρ hu) (parList_renM ρ hus)
  termination_by sizeList us + us.length
  decreasing_by
    all_goals simp_wf
    all_goals simp [sizeList]
    all_goals omega
end

mutual
  /-- General commutation: `substLTerm σ` commutes with `substStructTerm α ws` whenever `α` does
  not occur free in `σ n` for any `n`. -/
  private theorem substLTerm_substStruct_free (α : Nat) (σ : Nat → LMTerm) (ws : List LMTerm)
      (t : LMTerm) (hfree : ∀ n, hasFreeM α (σ n) = false) :
      substLTerm σ (substStructTerm α ws t) =
        substStructTerm α (ws.map (substLTerm σ)) (substLTerm σ t) := by
    cases t with
    | var x =>
        exact (substStructTerm_of_not_free α _ (σ x) (hfree x)).symm
    | lam t =>
        simp only [substLTerm, substStructTerm]
        have hfL : ∀ n, hasFreeM α (liftSubstL σ n) = false := by
          intro n; cases n with
          | zero => rfl
          | succ n => simpa [liftSubstL] using hfree n
        rw [substLTerm_substStruct_free α (liftSubstL σ) (ws.map (shiftLTerm 1)) t hfL]
        congr 2
        simp only [List.map_map]
        apply List.map_congr_left
        intro w _
        simp only [Function.comp_apply, shiftLTerm, substLTerm_renLTerm, renLTerm_substLTerm]
        rfl
    | app t₁ t₂ =>
        simp [substLTerm, substStructTerm, substLTerm_substStruct_free α σ ws t₁ hfree,
          substLTerm_substStruct_free α σ ws t₂ hfree]
    | mu c =>
        simp only [substLTerm, substStructTerm]
        have hfM : ∀ n, hasFreeM (α + 1) (shiftMSubstL σ n) = false := by
          intro n
          exact hasFreeM_shiftMTerm1_succ α (σ n) (hfree n)
        rw [substLCmd_substStruct_free (α + 1) (shiftMSubstL σ) (ws.map (shiftMTerm 1)) c hfM]
        congr 2
        simp only [List.map_map]
        apply List.map_congr_left
        intro w _
        simp only [Function.comp_apply, shiftMTerm, renMTerm_substLTerm]
        rfl
    | inl t =>
        simp [substLTerm, substStructTerm, substLTerm_substStruct_free α σ ws t hfree]
    | inr t =>
        simp [substLTerm, substStructTerm, substLTerm_substStruct_free α σ ws t hfree]
    | case s t₁ t₂ =>
        simp only [substLTerm, substStructTerm]
        have hfL : ∀ n, hasFreeM α (liftSubstL σ n) = false := by
          intro n; cases n with
          | zero => rfl
          | succ n => simpa [liftSubstL] using hfree n
        have hmap :
            (ws.map (shiftLTerm 1)).map (substLTerm (liftSubstL σ)) =
              (ws.map (substLTerm σ)).map (shiftLTerm 1) := by
          simp only [List.map_map]
          apply List.map_congr_left
          intro w _
          simp only [Function.comp_apply, shiftLTerm, substLTerm_renLTerm, renLTerm_substLTerm]
          rfl
        rw [substLTerm_substStruct_free α σ ws s hfree,
          substLTerm_substStruct_free α (liftSubstL σ) (ws.map (shiftLTerm 1)) t₁ hfL,
          substLTerm_substStruct_free α (liftSubstL σ) (ws.map (shiftLTerm 1)) t₂ hfL,
          hmap]

  /-- General commutation on commands for `substLCmd σ` past `substStructCmd α ws`. -/
  private theorem substLCmd_substStruct_free (α : Nat) (σ : Nat → LMTerm) (ws : List LMTerm)
      (c : LMCmd) (hfree : ∀ n, hasFreeM α (σ n) = false) :
      substLCmd σ (substStructCmd α ws c) =
        substStructCmd α (ws.map (substLTerm σ)) (substLCmd σ c) := by
    cases c with
    | cmd β t =>
        simp only [substLCmd, substStructCmd]
        split
        · simp [substLCmd, substLTerm_applySpine, substLTerm_substStruct_free α σ ws t hfree]
        · simp [substLCmd, substLTerm_substStruct_free α σ ws t hfree]
    | bot t =>
        simp [substLCmd, substStructCmd, substLTerm_substStruct_free α σ ws t hfree]
end

/-- Commutation of `substLCmdAt k` with `substStructCmd 0` when the substituted term is
`shiftMTerm 1 u'` (so `0 ∉ fn(shiftMTerm 1 u')`). -/
private theorem substLCmdAt_substStruct0 (k : Nat) (c : LMCmd) (us : List LMTerm) (u : LMTerm) :
    substLCmdAt k (substStructCmd 0 (us.map (shiftMTerm 1)) c) (shiftMTerm 1 u) =
      substStructCmd 0 ((us.map (fun w => substLAt k w u)).map (shiftMTerm 1))
        (substLCmdAt k c (shiftMTerm 1 u)) := by
  have h := substLCmd_substStruct_free 0 (substLAtFn k (shiftMTerm 1 u)) (us.map (shiftMTerm 1)) c
    (fun n => by
      simp only [substLAtFn]
      by_cases h1 : n < k
      · simp [h1, hasFreeM]
      · by_cases h2 : n = k
        · simp [h2]
        · simp [h1, h2, hasFreeM])
  rw [substLCmdAt, h]
  congr 1
  simp only [List.map_map]
  apply List.map_congr_left
  intro w _
  simp only [Function.comp_apply, shiftMTerm, substLAt]
  exact (renMTerm_substLAt (shiftFn 1) k w u).symm

mutual
  /-- Single-variable `λ`-substitution preserves `ParTerm`. -/
  theorem parTerm_substLAt (k : Nat) {t t' u u' : LMTerm}
      (ht : ParTerm t t') (hu : ParTerm u u') :
      ParTerm (substLAt k t u) (substLAt k t' u') := by
    cases ht with
    | var x =>
        simp only [substLAt, substLTerm, substLAtFn]
        by_cases h1 : x < k
        · simp [h1]; exact .var x
        · by_cases h2 : x = k
          · simp [h2]; exact hu
          · simp [h1, h2]; exact .var (x - 1)
    | lam ht =>
        simp only [substLAt, substLTerm, liftSubstL_substLAtFn]
        exact .lam (parTerm_substLAt (k + 1) ht (parTerm_renL (shiftFn 1) hu))
    | app ht₁ ht₂ =>
        exact .app (parTerm_substLAt k ht₁ hu) (parTerm_substLAt k ht₂ hu)
    | mu hc =>
        simp only [substLAt, substLTerm, shiftMSubstL_substLAtFn]
        exact .mu (parCmd_substLCmdAt k hc (parTerm_renM (shiftFn 1) hu))
    | inl ht => exact .inl (parTerm_substLAt k ht hu)
    | inr ht => exact .inr (parTerm_substLAt k ht hu)
    | case hs ht₁ ht₂ =>
        simp only [substLAt, substLTerm, liftSubstL_substLAtFn]
        exact .case (parTerm_substLAt k hs hu)
          (parTerm_substLAt (k + 1) ht₁ (parTerm_renL (shiftFn 1) hu))
          (parTerm_substLAt (k + 1) ht₂ (parTerm_renL (shiftFn 1) hu))
    | beta ht hv =>
        rw [substLAt_substL0]
        simp only [substLAt, substLTerm, liftSubstL_substLAtFn]
        exact .beta (parTerm_substLAt (k + 1) ht (parTerm_renL (shiftFn 1) hu))
          (parTerm_substLAt k hv hu)
    | caseInl hv ht₁ =>
        rw [substLAt_substL0]
        simp only [substLAt, substLTerm, liftSubstL_substLAtFn]
        exact .caseInl (parTerm_substLAt k hv hu)
          (parTerm_substLAt (k + 1) ht₁ (parTerm_renL (shiftFn 1) hu))
    | caseInr hv ht₂ =>
        rw [substLAt_substL0]
        simp only [substLAt, substLTerm, liftSubstL_substLAtFn]
        exact .caseInr (parTerm_substLAt k hv hu)
          (parTerm_substLAt (k + 1) ht₂ (parTerm_renL (shiftFn 1) hu))
    | @muSpine c c' us us' hc hus =>
        simp only [substLAt, substLTerm_applySpine, substLTerm, shiftMSubstL_substLAtFn]
        change ParTerm
          (applySpine (.mu (substLCmdAt k c (shiftMTerm 1 u)))
            (us.map (fun w => substLAt k w u)))
          (.mu (substLCmdAt k (substStructCmd 0 (us'.map (shiftMTerm 1)) c') (shiftMTerm 1 u')))
        rw [substLCmdAt_substStruct0 k c' us' u']
        exact .muSpine (parCmd_substLCmdAt k hc (parTerm_renM (shiftFn 1) hu))
          (parList_substLAt k hus hu)
  termination_by sizeT t
  decreasing_by
    all_goals simp_wf
    all_goals simp [sizeT, sizeT_applySpine]
    all_goals omega

  /-- Single-variable `λ`-substitution preserves `ParCmd`. -/
  theorem parCmd_substLCmdAt (k : Nat) {c c' : LMCmd} {u u' : LMTerm}
      (hc : ParCmd c c') (hu : ParTerm u u') :
      ParCmd (substLCmdAt k c u) (substLCmdAt k c' u') := by
    cases hc with
    | cmd ht => exact .cmd (parTerm_substLAt k ht hu)
    | bot ht => exact .bot (parTerm_substLAt k ht hu)
    | @rhoSpine α c c' us us' hc hus =>
        simp only [substLCmdAt, substLCmd, substLTerm_applySpine, substLTerm,
          shiftMSubstL_substLAtFn]
        change ParCmd
          (.cmd α (applySpine (.mu (substLCmdAt k c (shiftMTerm 1 u)))
            (us.map (fun w => substLAt k w u))))
          (substLCmdAt k (renM0Cmd α (substStructCmd 0 (us'.map (shiftMTerm 1)) c')) u')
        have hren :
            substLCmdAt k (renM0Cmd α (substStructCmd 0 (us'.map (shiftMTerm 1)) c')) u' =
              renM0Cmd α (substLCmdAt k (substStructCmd 0 (us'.map (shiftMTerm 1)) c')
                (shiftMTerm 1 u')) := by
          have h := renMCmd_substLCmdAt (renM0Fn α) k
            (substStructCmd 0 (us'.map (shiftMTerm 1)) c') (shiftMTerm 1 u')
          rw [renMTerm_renM0Fn_shiftMTerm1] at h
          exact h.symm
        rw [hren, substLCmdAt_substStruct0 k c' us' u']
        exact .rhoSpine (parCmd_substLCmdAt k hc (parTerm_renM (shiftFn 1) hu))
          (parList_substLAt k hus hu)
  termination_by sizeC c
  decreasing_by
    all_goals simp_wf
    all_goals simp [sizeT, sizeC, sizeT_applySpine]
    all_goals omega

  /-- Single-variable `λ`-substitution preserves `ParList`. -/
  theorem parList_substLAt (k : Nat) {us us' : List LMTerm} {u u' : LMTerm}
      (hus : ParList us us') (hu : ParTerm u u') :
      ParList (us.map (fun w => substLAt k w u)) (us'.map (fun w => substLAt k w u')) := by
    cases hus with
    | nil => exact .nil
    | cons hv hvs => exact .cons (parTerm_substLAt k hv hu) (parList_substLAt k hvs hu)
  termination_by sizeList us + us.length
  decreasing_by
    all_goals simp_wf
    all_goals simp [sizeList]
    all_goals omega
end

/-- `β`-substitution `substL0` preserves `ParTerm`. -/
theorem parTerm_substL0 {t t' u u' : LMTerm} (ht : ParTerm t t') (hu : ParTerm u u') :
    ParTerm (substL0 t u) (substL0 t' u') :=
  parTerm_substLAt 0 ht hu

mutual
  /-- Cutoff-generalized commutation of `substStructTerm α ws` past `renMTerm (renMAtFn c β)`
  when `β ≠ α`. -/
  private theorem substStructTerm_renMAt_ne (c α β : Nat) (hne : β ≠ α) (ws : List LMTerm)
      (t : LMTerm) :
      substStructTerm α ws (renMTerm (renMAtFn c β) t) =
        renMTerm (renMAtFn c β)
          (substStructTerm (shiftAtFn c 1 α) (ws.map (renMTerm (shiftAtFn c 1))) t) := by
    cases t with
    | var _ => rfl
    | lam t =>
        simp only [renMTerm, substStructTerm, substStructTerm_renMAt_ne c α β hne, List.map_map]
        have hmap :
            ws.map (renMTerm (shiftAtFn c 1) ∘ shiftLTerm 1) =
              ws.map (shiftLTerm 1 ∘ renMTerm (shiftAtFn c 1)) := by
          apply List.map_congr_left
          intro w _; simp only [Function.comp_apply, renLTerm_renMTerm]
        rw [hmap]
    | app t u =>
        simp [renMTerm, substStructTerm, substStructTerm_renMAt_ne c α β hne]
    | mu d =>
        have hne' : β + 1 ≠ α + 1 := by omega
        simp only [renMTerm, substStructTerm, liftRen_renMAtFn,
          substStructCmd_renMAt_ne (c + 1) (α + 1) (β + 1) hne', List.map_map]
        have hshift : shiftAtFn c 1 α + 1 = shiftAtFn (c + 1) 1 (α + 1) := by
          simp only [shiftAtFn]
          by_cases hlt : α < c <;> simp [hlt] <;> omega
        have hmap :
            ws.map (renMTerm (shiftAtFn (c + 1) 1) ∘ shiftMTerm 1) =
              ws.map (shiftMTerm 1 ∘ renMTerm (shiftAtFn c 1)) := by
          apply List.map_congr_left
          intro w _
          simp only [Function.comp_apply, shiftMTerm, renMTerm_comp]
          rw [← shiftFn1_comp_shiftAtFn c]
        rw [hshift, hmap]
    | inl t => simp [renMTerm, substStructTerm, substStructTerm_renMAt_ne c α β hne]
    | inr t => simp [renMTerm, substStructTerm, substStructTerm_renMAt_ne c α β hne]
    | case s t₁ t₂ =>
        simp only [renMTerm, substStructTerm, substStructTerm_renMAt_ne c α β hne, List.map_map]
        have hmap :
            ws.map (renMTerm (shiftAtFn c 1) ∘ shiftLTerm 1) =
              ws.map (shiftLTerm 1 ∘ renMTerm (shiftAtFn c 1)) := by
          apply List.map_congr_left
          intro w _; simp only [Function.comp_apply, renLTerm_renMTerm]
        rw [hmap]

  /-- Cutoff-generalized commutation on commands of `substStructCmd α ws` past
  `renMCmd (renMAtFn c β)` when `β ≠ α`. -/
  private theorem substStructCmd_renMAt_ne (c α β : Nat) (hne : β ≠ α) (ws : List LMTerm)
      (d : LMCmd) :
      substStructCmd α ws (renMCmd (renMAtFn c β) d) =
        renMCmd (renMAtFn c β)
          (substStructCmd (shiftAtFn c 1 α) (ws.map (renMTerm (shiftAtFn c 1))) d) := by
    cases d with
    | cmd γ t =>
        simp only [renMCmd, substStructCmd]
        have hiff : renMAtFn c β γ = α ↔ γ = shiftAtFn c 1 α := by
          simp only [renMAtFn, shiftAtFn]
          by_cases h1 : γ < c
          · by_cases h2 : α < c <;> simp [h1, h2] <;> omega
          · by_cases hγc : γ = c
            · rw [hγc]
              by_cases h2 : α < c <;> simp [h2, hne] <;> omega
            · by_cases h2 : α < c <;> simp [h1, hγc, h2] <;> omega
        by_cases hγ : γ = shiftAtFn c 1 α
        · have hren : renMAtFn c β γ = α := hiff.mpr hγ
          simp only [hren, ↓reduceIte, ite_eq_left_iff.mpr (fun hn => False.elim (hn hγ))]
          simp only [renMCmd, renMTerm_applySpine, List.map_map]
          have hmap : ws.map (renMTerm (renMAtFn c β) ∘ renMTerm (shiftAtFn c 1)) = ws := by
            induction ws with
            | nil => rfl
            | cons w ws ih =>
                simp only [List.map_cons, Function.comp_apply, renMTerm_renMAtFn_shiftAtFn, ih]
          rw [hmap, substStructTerm_renMAt_ne c α β hne ws t, hren]
        · have hren : renMAtFn c β γ ≠ α := fun heq => hγ (hiff.mp heq)
          simp only [hγ, hren, ↓reduceIte, renMCmd]
          rw [substStructTerm_renMAt_ne c α β hne ws t]
    | bot t =>
        simp [renMCmd, substStructCmd, substStructTerm_renMAt_ne c α β hne]
end

/-- Helper: when `β ≠ α`, `substStructCmd α ws` commutes past `renM0Cmd β` and
`substStructCmd 0 (us.map (shiftMTerm 1))`. -/
private theorem substStructCmd_renM0_ne (α β : Nat) (h : β ≠ α) (us ws : List LMTerm)
    (d : LMCmd) :
    substStructCmd α ws (renM0Cmd β (substStructCmd 0 (us.map (shiftMTerm 1)) d)) =
      renM0Cmd β
        (substStructCmd 0 ((us.map (substStructTerm α ws)).map (shiftMTerm 1))
          (substStructCmd (α + 1) (ws.map (shiftMTerm 1)) d)) := by
  have h1 := substStructCmd_renMAt_ne 0 α β (by simpa [shiftAtFn] using h) ws
    (substStructCmd 0 (us.map (shiftMTerm 1)) d)
  simp only [renMAtFn_zero, shiftAtFn_zero, shiftFn] at h1
  rw [h1, substStructCmd_comm_zero_succ α us ws d]

mutual
  /-- Parigot's structural `μ`-substitution preserves `ParTerm`. -/
  theorem parTerm_substStruct (α : Nat) {t t' : LMTerm} {ws ws' : List LMTerm}
      (ht : ParTerm t t') (hws : ParList ws ws') :
      ParTerm (substStructTerm α ws t) (substStructTerm α ws' t') := by
    cases ht with
    | var x => exact .var x
    | lam ht =>
        exact .lam (parTerm_substStruct α ht (parList_renL (shiftFn 1) hws))
    | app ht₁ ht₂ =>
        exact .app (parTerm_substStruct α ht₁ hws) (parTerm_substStruct α ht₂ hws)
    | mu hc =>
        exact .mu (parCmd_substStruct (α + 1) hc (parList_renM (shiftFn 1) hws))
    | inl ht => exact .inl (parTerm_substStruct α ht hws)
    | inr ht => exact .inr (parTerm_substStruct α ht hws)
    | case hs ht₁ ht₂ =>
        exact .case (parTerm_substStruct α hs hws)
          (parTerm_substStruct α ht₁ (parList_renL (shiftFn 1) hws))
          (parTerm_substStruct α ht₂ (parList_renL (shiftFn 1) hws))
    | beta ht hu =>
        rw [substStructTerm_substL0]
        exact .beta (parTerm_substStruct α ht (parList_renL (shiftFn 1) hws))
          (parTerm_substStruct α hu hws)
    | caseInl hv ht₁ =>
        rw [substStructTerm_substL0]
        exact .caseInl (parTerm_substStruct α hv hws)
          (parTerm_substStruct α ht₁ (parList_renL (shiftFn 1) hws))
    | caseInr hv ht₂ =>
        rw [substStructTerm_substL0]
        exact .caseInr (parTerm_substStruct α hv hws)
          (parTerm_substStruct α ht₂ (parList_renL (shiftFn 1) hws))
    | @muSpine c c' us us' hc hus =>
        rw [substStructTerm_applySpine]
        simp only [substStructTerm]
        rw [substStructCmd_comm_zero_succ α us' ws' c']
        exact .muSpine (parCmd_substStruct (α + 1) hc (parList_renM (shiftFn 1) hws))
          (parList_substStruct α hus hws)
  termination_by sizeT t
  decreasing_by
    all_goals simp_wf
    all_goals simp [sizeT, sizeT_applySpine]
    all_goals omega

  /-- Parigot's structural `μ`-substitution preserves `ParCmd`. -/
  theorem parCmd_substStruct (α : Nat) {c c' : LMCmd} {ws ws' : List LMTerm}
      (hc : ParCmd c c') (hws : ParList ws ws') :
      ParCmd (substStructCmd α ws c) (substStructCmd α ws' c') := by
    cases hc with
    | @cmd β _ _ ht =>
        simp only [substStructCmd]
        by_cases h : β = α
        · simp only [h, ↓reduceIte]
          exact .cmd (parTerm_applySpine hws (parTerm_substStruct α ht hws))
        · simp only [h, ↓reduceIte]
          exact .cmd (parTerm_substStruct α ht hws)
    | bot ht =>
        exact .bot (parTerm_substStruct α ht hws)
    | @rhoSpine β d d' us us' hd hus =>
        simp only [substStructCmd]
        by_cases h : β = α
        · subst h
          simp only [↓reduceIte, substStructTerm_applySpine, substStructTerm, ← applySpine_append]
          rw [substStructCmd_renM0_spine_fusion β us' ws' d']
          exact .rhoSpine (parCmd_substStruct (β + 1) hd (parList_renM (shiftFn 1) hws))
            (ParList.append (parList_substStruct β hus hws) hws)
        · simp only [h, ↓reduceIte, substStructTerm_applySpine, substStructTerm]
          rw [substStructCmd_renM0_ne α β h us' ws' d']
          exact .rhoSpine
            (parCmd_substStruct (α + 1) hd (parList_renM (shiftFn 1) hws))
            (parList_substStruct α hus hws)
  termination_by sizeC c
  decreasing_by
    all_goals simp_wf
    all_goals simp [sizeT, sizeC, sizeT_applySpine]
    all_goals omega

  /-- Parigot's structural `μ`-substitution preserves `ParList`. -/
  theorem parList_substStruct (α : Nat) {us us' ws ws' : List LMTerm}
      (hus : ParList us us') (hws : ParList ws ws') :
      ParList (us.map (substStructTerm α ws)) (us'.map (substStructTerm α ws')) := by
    cases hus with
    | nil => exact .nil
    | cons hu hus => exact .cons (parTerm_substStruct α hu hws) (parList_substStruct α hus hws)
  termination_by sizeList us + us.length
  decreasing_by
    all_goals simp_wf
    all_goals simp [sizeList]
    all_goals omega
end

/-! ## Section 4: Complete Development (`devT`, `devC`) and Takahashi Triangle Property -/

/-- Helper decomposing `ParTerm (applySpine (.mu c) us) s'` into a prefix spine absorbed by
`muSpine` and a remaining suffix spine preserved by `app`. -/
theorem parTerm_applySpine_mu_inv :
    ∀ (n : Nat) (c : LMCmd) (us : List LMTerm), us.length = n →
    ∀ {s' : LMTerm}, ParTerm (applySpine (.mu c) us) s' →
      ∃ (us₁ us₂ : List LMTerm) (c' : LMCmd) (us₁' vs' : List LMTerm),
        us = us₁ ++ us₂ ∧
        ParCmd c c' ∧
        ParList us₁ us₁' ∧
        ParList us₂ vs' ∧
        s' = applySpine (.mu (substStructCmd 0 (us₁'.map (shiftMTerm 1)) c')) vs' := by
  intro n
  induction n with
  | zero =>
      intro c us hlen s' h
      cases us with
      | cons _ _ => simp at hlen
      | nil =>
          simp only [applySpine] at h
          generalize heq : LMTerm.mu c = lhs at h
          cases h with
          | mu hc =>
              cases heq
              exact ⟨[], [], _, [], [], rfl, hc, .nil, .nil, by simp [applySpine]⟩
          | @muSpine c₀ c' us₀ us₀' hc₀ hus₀ =>
              have hinj := applySpine_mu_inj (by simpa [applySpine] using heq.symm :
                applySpine (.mu c₀) us₀ = applySpine (.mu c) [])
              rcases hinj with ⟨rfl, rfl⟩
              cases hus₀ with
              | nil =>
                  exact ⟨[], [], c', [], [], rfl, hc₀, .nil, .nil, by simp [applySpine]⟩
          | _ => cases heq
  | succ n ih =>
      intro c us hlen s' h
      have hne : us ≠ [] := by intro he; subst he; simp at hlen
      have hsplit : ∃ init u, us = init ++ [u] := by
        cases hrev : us.reverse with
        | nil => exact False.elim (hne (List.reverse_eq_nil_iff.mp hrev))
        | cons u rest =>
            refine ⟨rest.reverse, u, ?_⟩
            rw [← List.reverse_reverse us, hrev, List.reverse_cons]
      rcases hsplit with ⟨init, u, rfl⟩
      have hinit_len : init.length = n := by simp at hlen; omega
      rw [applySpine_concat] at h
      generalize heq : LMTerm.app (applySpine (.mu c) init) u = lhs at h
      cases h with
      | app hf hu =>
          injection heq with hf_eq hu_eq
          subst hf_eq; subst hu_eq
          rcases ih c init hinit_len hf with
            ⟨us₁, us₂, c', us₁', vs', rfl, hc', hus₁', hvs', rfl⟩
          exact ⟨us₁, us₂ ++ [u], c', us₁', vs' ++ [_],
            by simp [List.append_assoc], hc', hus₁',
            ParList.append hvs' (.cons hu .nil), by simp⟩
      | beta =>
          injection heq with hf_eq _
          have hbad := congrArg (fun x => (decomposeApp x).1) hf_eq
          simp only [decomposeApp, decomposeApp_applySpine_mu] at hbad
          cases hbad
      | @muSpine c₀ c' us₀ us₀' hc₀ hus₀ =>
          rw [← applySpine_concat] at heq
          rcases applySpine_mu_inj heq with ⟨rfl, rfl⟩
          exact ⟨init ++ [u], [], c', us₀', [], by simp, hc₀, hus₀, .nil, rfl⟩
      | _ => cases heq

mutual
  /-- Complete development of a `λμ`-term, contracting all simultaneous `β`-arrow, `β`-sum,
  and structural `μ`-spine redexes present in `t`. -/
  def devT (t : LMTerm) : LMTerm :=
    match hdec : decomposeApp t with
    | (.mu c, u :: us) =>
        have hc_lt : sizeC c < sizeT t := by
          have hsz := decomposeApp_size_le t
          rw [hdec] at hsz
          simp only [sizeT, sizeList, List.length_cons] at hsz
          omega
        have hu_lt : sizeT u < sizeT t := by
          have hsz := decomposeApp_size_le t
          rw [hdec] at hsz
          simp only [sizeT, sizeList, List.length_cons] at hsz
          omega
        let u' := devT u
        let us' := us.attach.map (fun ⟨w, hw⟩ =>
          have hw_lt : sizeT w < sizeT t := by
            have hsz := decomposeApp_size_le t
            rw [hdec] at hsz
            have hwle := sizeT_le_sizeList hw
            simp only [sizeT, sizeList, List.length_cons] at hsz
            omega
          devT w)
        .mu (substStructCmd 0 ((u' :: us').map (shiftMTerm 1)) (devC c))
    | _ =>
        match t with
        | .var x => .var x
        | .lam body => .lam (devT body)
        | .app (.lam body) u => substL0 (devT body) (devT u)
        | .app t₁ t₂ => .app (devT t₁) (devT t₂)
        | .mu c => .mu (devC c)
        | .inl v => .inl (devT v)
        | .inr v => .inr (devT v)
        | .case (.inl v) t₁ _ => substL0 (devT t₁) (devT v)
        | .case (.inr v) _ t₂ => substL0 (devT t₂) (devT v)
        | .case s t₁ t₂ => .case (devT s) (devT t₁) (devT t₂)
  termination_by sizeT t
  decreasing_by
    all_goals first | assumption | (simp_wf; simp [sizeT]; try omega)

  /-- Complete development of a `λμ`-command, contracting all simultaneous `ρ`-spine and
  subterm redexes present in `c`. -/
  def devC (c : LMCmd) : LMCmd :=
    match c with
    | .cmd α t =>
        match hdec : decomposeApp t with
        | (.mu d, us) =>
            have hd_lt : sizeC d < sizeC (.cmd α t) := by
              have hsz := decomposeApp_size_le t
              rw [hdec] at hsz
              simp only [sizeT, sizeC] at hsz ⊢
              omega
            let us' := us.attach.map (fun ⟨w, hw⟩ =>
              have hw_lt : sizeT w < sizeC (.cmd α t) := by
                have hsz := decomposeApp_size_le t
                rw [hdec] at hsz
                have hwle := sizeT_le_sizeList hw
                simp only [sizeT, sizeC] at hsz ⊢
                omega
              devT w)
            renM0Cmd α (substStructCmd 0 (us'.map (shiftMTerm 1)) (devC d))
        | _ => .cmd α (devT t)
    | .bot t => .bot (devT t)
  termination_by sizeC c
  decreasing_by
    all_goals first | assumption | (simp_wf; simp [sizeC]; try omega)
end

/-- Simplification helper removing `List.attach` on mapped functions. -/
private theorem list_attach_map_eq {α β : Type} (l : List α) (f : α → β) :
    l.attach.map (fun ⟨x, _⟩ => f x) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp [List.attach_cons, List.map_map, Function.comp_def, ih]

/-- Equation for `devT` on `applySpine (.mu c) us` for any spine `us`. -/
theorem devT_applySpine_mu (c : LMCmd) (us : List LMTerm) :
    devT (applySpine (.mu c) us) =
      .mu (substStructCmd 0 ((us.map devT).map (shiftMTerm 1)) (devC c)) := by
  cases us with
  | nil =>
      rw [devT]
      simp [applySpine, decomposeApp]
  | cons u us =>
      rw [devT]
      split
      · rename_i c₀ u₀ us₀ hdec
        rw [decomposeApp_applySpine_mu] at hdec
        cases hdec
        simp only [List.map_cons]
        rw [list_attach_map_eq]
      · rename_i hne
        exact False.elim (hne c u us (decomposeApp_applySpine_mu c (u :: us)))

/-- Equation for `devC` on `.cmd α (applySpine (.mu d) us)` for any spine `us`. -/
theorem devC_cmd_applySpine_mu (α : Nat) (d : LMCmd) (us : List LMTerm) :
    devC (.cmd α (applySpine (.mu d) us)) =
      renM0Cmd α (substStructCmd 0 ((us.map devT).map (shiftMTerm 1)) (devC d)) := by
  rw [devC]
  split
  · rename_i d₀ us₀ hdec
    rw [decomposeApp_applySpine_mu] at hdec
    cases hdec
    rw [list_attach_map_eq]
  · rename_i hne
    exact False.elim (hne d us (decomposeApp_applySpine_mu d us))

/-- Equation for `devT` on `.app (.lam body) u`. -/
theorem devT_app_lam (body u : LMTerm) :
    devT (.app (.lam body) u) = substL0 (devT body) (devT u) := by
  rw [devT]
  simp [decomposeApp]

/-- Equation for `devT` on `.app t₁ t₂` when the head is neither `.lam` nor `.mu`. -/
theorem devT_app_other (t₁ t₂ : LMTerm)
    (hlam : ∀ b, t₁ ≠ .lam b) (hmu : ∀ c, (decomposeApp t₁).1 ≠ .mu c) :
    devT (.app t₁ t₂) = .app (devT t₁) (devT t₂) := by
  rw [devT]
  have hdec : ∀ c us, decomposeApp (.app t₁ t₂) ≠ (.mu c, us) := by
    intro c us heq
    simp only [decomposeApp, Prod.mk.injEq] at heq
    exact hmu c heq.1
  split
  · rename_i c u us heq
    exact False.elim (hdec c (u :: us) heq)
  · cases t₁ with
    | lam b => exact False.elim (hlam b rfl)
    | _ => rfl

/-- Equation for `devT` on `.case (.inl v) t₁ t₂`. -/
theorem devT_case_inl (v t₁ t₂ : LMTerm) :
    devT (.case (.inl v) t₁ t₂) = substL0 (devT t₁) (devT v) := by
  rw [devT]; simp [decomposeApp]

/-- Equation for `devT` on `.case (.inr v) t₁ t₂`. -/
theorem devT_case_inr (v t₁ t₂ : LMTerm) :
    devT (.case (.inr v) t₁ t₂) = substL0 (devT t₂) (devT v) := by
  rw [devT]; simp [decomposeApp]

/-- Equation for `devT` on `.case s t₁ t₂` when `s` is neither `inl` nor `inr`. -/
theorem devT_case_other (s t₁ t₂ : LMTerm)
    (hinl : ∀ v, s ≠ .inl v) (hinr : ∀ v, s ≠ .inr v) :
    devT (.case s t₁ t₂) = .case (devT s) (devT t₁) (devT t₂) := by
  rw [devT]
  cases s with
  | inl v => exact False.elim (hinl v rfl)
  | inr v => exact False.elim (hinr v rfl)
  | _ => simp [decomposeApp]

/-- Equation for `devC` on `.cmd α t` when `(decomposeApp t).1` is not a `μ`-abstraction. -/
theorem devC_cmd_other (α : Nat) (t : LMTerm) (hmu : ∀ d, (decomposeApp t).1 ≠ .mu d) :
    devC (.cmd α t) = .cmd α (devT t) := by
  rw [devC]
  split
  · rename_i d us heq
    exact False.elim (hmu d (by rw [heq]))
  · rfl

/-- Helper: `applySpine (.mu c) us` never has a non-`μ` head under `decomposeApp`. -/
private theorem ne_applySpine_mu_of_head_ne {t : LMTerm}
    (hnotmu : ∀ c, (decomposeApp t).1 ≠ .mu c) (c₀ : LMCmd) (us₀ : List LMTerm) :
    applySpine (.mu c₀) us₀ ≠ t := by
  intro heq
  have hhd := congrArg (fun z => (decomposeApp z).1) heq
  simp only [decomposeApp_applySpine_mu] at hhd
  exact hnotmu c₀ hhd.symm

/-- Inversion of `ParTerm` on a variable `.var x`. -/
private theorem parTerm_var_inv {x : Nat} {t' : LMTerm} (h : ParTerm (.var x) t') :
    t' = .var x := by
  generalize hlhs : LMTerm.var x = lhs at h
  cases h with
  | var _ => cases hlhs; rfl
  | muSpine =>
      exact False.elim
        (ne_applySpine_mu_of_head_ne (fun _ h' => by simp [decomposeApp] at h') _ _ hlhs.symm)
  | _ => cases hlhs

/-- Inversion of `ParTerm` on a `λ`-abstraction `.lam body`. -/
private theorem parTerm_lam_inv {body t' : LMTerm} (h : ParTerm (.lam body) t') :
    ∃ body', t' = .lam body' ∧ ParTerm body body' := by
  generalize hlhs : LMTerm.lam body = lhs at h
  cases h with
  | lam hb => cases hlhs; exact ⟨_, rfl, hb⟩
  | muSpine =>
      exact False.elim
        (ne_applySpine_mu_of_head_ne (fun _ h' => by simp [decomposeApp] at h') _ _ hlhs.symm)
  | _ => cases hlhs

/-- Inversion of `ParTerm` on `.inl v`. -/
private theorem parTerm_inl_inv {v t' : LMTerm} (h : ParTerm (.inl v) t') :
    ∃ v', t' = .inl v' ∧ ParTerm v v' := by
  generalize hlhs : LMTerm.inl v = lhs at h
  cases h with
  | inl hv => cases hlhs; exact ⟨_, rfl, hv⟩
  | muSpine =>
      exact False.elim
        (ne_applySpine_mu_of_head_ne (fun _ h' => by simp [decomposeApp] at h') _ _ hlhs.symm)
  | _ => cases hlhs

/-- Inversion of `ParTerm` on `.inr v`. -/
private theorem parTerm_inr_inv {v t' : LMTerm} (h : ParTerm (.inr v) t') :
    ∃ v', t' = .inr v' ∧ ParTerm v v' := by
  generalize hlhs : LMTerm.inr v = lhs at h
  cases h with
  | inr hv => cases hlhs; exact ⟨_, rfl, hv⟩
  | muSpine =>
      exact False.elim
        (ne_applySpine_mu_of_head_ne (fun _ h' => by simp [decomposeApp] at h') _ _ hlhs.symm)
  | _ => cases hlhs

/-- Inversion of `ParTerm` on `.app (.lam body) u`. -/
private theorem parTerm_app_lam_inv {body u t' : LMTerm}
    (h : ParTerm (.app (.lam body) u) t') :
    (∃ body' u', t' = substL0 body' u' ∧ ParTerm body body' ∧ ParTerm u u') ∨
    (∃ body' u', t' = .app (.lam body') u' ∧ ParTerm body body' ∧ ParTerm u u') := by
  generalize hlhs : LMTerm.app (.lam body) u = lhs at h
  cases h with
  | beta hb hu =>
      cases hlhs
      exact Or.inl ⟨_, _, rfl, hb, hu⟩
  | app hf hu =>
      cases hlhs
      rcases parTerm_lam_inv hf with ⟨body', rfl, hb⟩
      exact Or.inr ⟨body', _, rfl, hb, hu⟩
  | muSpine =>
      exact False.elim
        (ne_applySpine_mu_of_head_ne (fun _ h' => by simp [decomposeApp] at h') _ _ hlhs.symm)
  | _ => cases hlhs

/-- Inversion of `ParTerm` on `.app t₁ t₂` when `t₁` is neither `.lam` nor `μ`-headed. -/
private theorem parTerm_app_other_inv {t₁ t₂ t' : LMTerm}
    (hlam : ∀ b, t₁ ≠ .lam b)
    (hnotmu : ∀ c, (decomposeApp (.app t₁ t₂)).1 ≠ .mu c)
    (h : ParTerm (.app t₁ t₂) t') :
    ∃ t₁' t₂', t' = .app t₁' t₂' ∧ ParTerm t₁ t₁' ∧ ParTerm t₂ t₂' := by
  generalize hlhs : LMTerm.app t₁ t₂ = lhs at h
  cases h with
  | app hf hu => cases hlhs; exact ⟨_, _, rfl, hf, hu⟩
  | beta => cases hlhs; exact False.elim (hlam _ rfl)
  | muSpine => exact False.elim (ne_applySpine_mu_of_head_ne hnotmu _ _ hlhs.symm)
  | _ => cases hlhs

/-- Inversion of `ParTerm` on `.case (.inl v) t₁ t₂`. -/
private theorem parTerm_case_inl_inv {v t₁ t₂ t' : LMTerm}
    (h : ParTerm (.case (.inl v) t₁ t₂) t') :
    (∃ v' t₁', t' = substL0 t₁' v' ∧ ParTerm v v' ∧ ParTerm t₁ t₁') ∨
    (∃ v' t₁' t₂', t' = .case (.inl v') t₁' t₂' ∧ ParTerm v v' ∧ ParTerm t₁ t₁' ∧ ParTerm t₂ t₂') := by
  generalize hlhs : LMTerm.case (.inl v) t₁ t₂ = lhs at h
  cases h with
  | caseInl hv hb => cases hlhs; exact Or.inl ⟨_, _, rfl, hv, hb⟩
  | case hs hb₁ hb₂ =>
      cases hlhs
      rcases parTerm_inl_inv hs with ⟨v', rfl, hv⟩
      exact Or.inr ⟨v', _, _, rfl, hv, hb₁, hb₂⟩
  | muSpine =>
      exact False.elim
        (ne_applySpine_mu_of_head_ne (fun _ h' => by simp [decomposeApp] at h') _ _ hlhs.symm)
  | _ => cases hlhs

/-- Inversion of `ParTerm` on `.case (.inr v) t₁ t₂`. -/
private theorem parTerm_case_inr_inv {v t₁ t₂ t' : LMTerm}
    (h : ParTerm (.case (.inr v) t₁ t₂) t') :
    (∃ v' t₂', t' = substL0 t₂' v' ∧ ParTerm v v' ∧ ParTerm t₂ t₂') ∨
    (∃ v' t₁' t₂', t' = .case (.inr v') t₁' t₂' ∧ ParTerm v v' ∧ ParTerm t₁ t₁' ∧ ParTerm t₂ t₂') := by
  generalize hlhs : LMTerm.case (.inr v) t₁ t₂ = lhs at h
  cases h with
  | caseInr hv hb => cases hlhs; exact Or.inl ⟨_, _, rfl, hv, hb⟩
  | case hs hb₁ hb₂ =>
      cases hlhs
      rcases parTerm_inr_inv hs with ⟨v', rfl, hv⟩
      exact Or.inr ⟨v', _, _, rfl, hv, hb₁, hb₂⟩
  | muSpine =>
      exact False.elim
        (ne_applySpine_mu_of_head_ne (fun _ h' => by simp [decomposeApp] at h') _ _ hlhs.symm)
  | _ => cases hlhs

/-- Inversion of `ParTerm` on `.case s t₁ t₂` when `s` is neither `.inl` nor `.inr`. -/
private theorem parTerm_case_other_inv {s t₁ t₂ t' : LMTerm}
    (hinl : ∀ v, s ≠ .inl v) (hinr : ∀ v, s ≠ .inr v)
    (h : ParTerm (.case s t₁ t₂) t') :
    ∃ s' t₁' t₂', t' = .case s' t₁' t₂' ∧ ParTerm s s' ∧ ParTerm t₁ t₁' ∧ ParTerm t₂ t₂' := by
  generalize hlhs : LMTerm.case s t₁ t₂ = lhs at h
  cases h with
  | case hs hb₁ hb₂ => cases hlhs; exact ⟨_, _, _, rfl, hs, hb₁, hb₂⟩
  | caseInl => cases hlhs; exact False.elim (hinl _ rfl)
  | caseInr => cases hlhs; exact False.elim (hinr _ rfl)
  | muSpine =>
      exact False.elim
        (ne_applySpine_mu_of_head_ne (fun _ h' => by simp [decomposeApp] at h') _ _ hlhs.symm)
  | _ => cases hlhs

/-- Inversion of `ParCmd` on `.cmd α (applySpine (.mu d) us)`. -/
private theorem parCmd_cmd_muSpine_inv {α : Nat} {d : LMCmd} {us : List LMTerm} {c' : LMCmd}
    (h : ParCmd (.cmd α (applySpine (.mu d) us)) c') :
    (∃ d' us', c' = renM0Cmd α (substStructCmd 0 (us'.map (shiftMTerm 1)) d') ∧
      ParCmd d d' ∧ ParList us us') ∨
    (∃ t', c' = .cmd α t' ∧ ParTerm (applySpine (.mu d) us) t') := by
  generalize hlhs : LMCmd.cmd α (applySpine (.mu d) us) = lhs at h
  cases h with
  | rhoSpine hd hus =>
      injection hlhs with hα hsp
      subst hα
      rcases applySpine_mu_inj hsp.symm with ⟨rfl, rfl⟩
      exact Or.inl ⟨_, _, rfl, hd, hus⟩
  | cmd ht =>
      cases hlhs
      exact Or.inr ⟨_, rfl, ht⟩
  | bot => cases hlhs

/-- Inversion of `ParCmd` on `.cmd α t` when `t` is not `μ`-headed. -/
private theorem parCmd_cmd_other_inv {α : Nat} {t : LMTerm} {c' : LMCmd}
    (hnotmu : ∀ d, (decomposeApp t).1 ≠ .mu d)
    (h : ParCmd (.cmd α t) c') :
    ∃ t', c' = .cmd α t' ∧ ParTerm t t' := by
  generalize hlhs : LMCmd.cmd α t = lhs at h
  cases h with
  | cmd ht => cases hlhs; exact ⟨_, rfl, ht⟩
  | rhoSpine =>
      injection hlhs with _ ht_eq
      exact False.elim (ne_applySpine_mu_of_head_ne hnotmu _ _ ht_eq.symm)
  | bot => cases hlhs

/-- Strong-induction core for Takahashi's Triangle Property on terms and commands simultaneously. -/
private theorem par_triangle_strong (n : Nat) :
    (∀ t, sizeT t ≤ n → ∀ t', ParTerm t t' → ParTerm t' (devT t)) ∧
    (∀ c, sizeC c ≤ n → ∀ c', ParCmd c c' → ParCmd c' (devC c)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      have ihT : ∀ {t t' : LMTerm}, sizeT t < n → ParTerm t t' → ParTerm t' (devT t) :=
        fun hlt h => (ih _ hlt).1 _ (Nat.le_refl _) _ h
      have ihC : ∀ {c c' : LMCmd}, sizeC c < n → ParCmd c c' → ParCmd c' (devC c) :=
        fun hlt h => (ih _ hlt).2 _ (Nat.le_refl _) _ h
      have ihL : ∀ {us us' : List LMTerm},
          (∀ u ∈ us, sizeT u < n) → ParList us us' → ParList us' (us.map devT) := by
        intro us
        induction us with
        | nil =>
            intro us' _ hus
            cases hus
            exact .nil
        | cons u us ihu =>
            intro us' hsz hus
            cases hus with
            | cons hu hus' =>
                exact .cons (ihT (hsz u (by simp)) hu)
                  (ihu (fun w hw => hsz w (by simp [hw])) hus')
      constructor
      · intro t hsz t' h
        cases hdec : decomposeApp t with
        | mk hd us =>
            cases hd with
            | mu c =>
                have ht_eq : t = applySpine (.mu c) us := by
                  have hrec := applySpine_decomposeApp t
                  rw [hdec] at hrec
                  exact hrec.symm
                subst ht_eq
                rw [devT_applySpine_mu]
                have hc_lt : sizeC c < n := by
                  have := sizeT_applySpine (.mu c) us
                  simp only [sizeT] at this
                  omega
                have hus_lt : ∀ u ∈ us, sizeT u < n := by
                  intro u hu
                  have := sizeT_applySpine (.mu c) us
                  have hle := sizeT_le_sizeList hu
                  have hpos := sizeC_pos c
                  simp only [sizeT] at this
                  omega
                rcases parTerm_applySpine_mu_inv us.length c us rfl h with
                  ⟨us₁, us₂, c', us₁', vs', rfl, hc', hus₁', hvs', rfl⟩
                have hc_dev : ParCmd c' (devC c) := ihC hc_lt hc'
                have hus₁_dev : ParList us₁' (us₁.map devT) :=
                  ihL (fun u hu => hus_lt u (by simp [hu])) hus₁'
                have hus₂_dev : ParList vs' (us₂.map devT) :=
                  ihL (fun u hu => hus_lt u (by simp [hu])) hvs'
                have hbody :
                    ParCmd (substStructCmd 0 (us₁'.map (shiftMTerm 1)) c')
                      (substStructCmd 0 ((us₁.map devT).map (shiftMTerm 1)) (devC c)) :=
                  parCmd_substStruct 0 hc_dev (parList_renM (shiftFn 1) hus₁_dev)
                have hstep := ParTerm.muSpine hbody hus₂_dev
                rw [substStructCmd_zero_fusion, ← List.map_append] at hstep
                exact hstep
            | _ =>
                have hnotmu : ∀ c, (decomposeApp t).1 ≠ .mu c := by
                  intro c hc; rw [hdec] at hc; cases hc
                cases t with
                | var x =>
                    rcases parTerm_var_inv h with rfl
                    rw [devT]; simp [decomposeApp]; exact .var x
                | lam body =>
                    rcases parTerm_lam_inv h with ⟨body', rfl, hb⟩
                    have hdev : devT (.lam body) = .lam (devT body) := by
                      rw [devT]; simp [decomposeApp]
                    rw [hdev]
                    exact .lam (ihT (by simp [sizeT] at hsz; omega) hb)
                | inl v =>
                    rcases parTerm_inl_inv h with ⟨v', rfl, hv⟩
                    have hdev : devT (.inl v) = .inl (devT v) := by
                      rw [devT]; simp [decomposeApp]
                    rw [hdev]
                    exact .inl (ihT (by simp [sizeT] at hsz; omega) hv)
                | inr v =>
                    rcases parTerm_inr_inv h with ⟨v', rfl, hv⟩
                    have hdev : devT (.inr v) = .inr (devT v) := by
                      rw [devT]; simp [decomposeApp]
                    rw [hdev]
                    exact .inr (ihT (by simp [sizeT] at hsz; omega) hv)
                | mu c =>
                    exact False.elim (hnotmu c (by simp [decomposeApp]))
                | app t₁ t₂ =>
                    have hnotmu1 : ∀ c, (decomposeApp t₁).1 ≠ .mu c := by
                      intro c hc; exact hnotmu c (by simp [decomposeApp, hc])
                    by_cases hlam_ex : ∃ body, t₁ = .lam body
                    · rcases hlam_ex with ⟨body, rfl⟩
                      rw [devT_app_lam]
                      have hbody_lt : sizeT body < n := by simp [sizeT] at hsz; omega
                      have ht₂_lt : sizeT t₂ < n := by simp [sizeT] at hsz; omega
                      rcases parTerm_app_lam_inv h with
                        ⟨body', u', rfl, hb, hu⟩ | ⟨body', u', rfl, hb, hu⟩
                      · exact parTerm_substL0 (ihT hbody_lt hb) (ihT ht₂_lt hu)
                      · exact .beta (ihT hbody_lt hb) (ihT ht₂_lt hu)
                    · have hlam : ∀ b, t₁ ≠ LMTerm.lam b := fun b he => hlam_ex ⟨b, he⟩
                      rw [devT_app_other t₁ t₂ hlam hnotmu1]
                      have ht₁_lt : sizeT t₁ < n := by simp [sizeT] at hsz; omega
                      have ht₂_lt : sizeT t₂ < n := by simp [sizeT] at hsz; omega
                      rcases parTerm_app_other_inv hlam hnotmu h with ⟨f', u', rfl, hf, hu⟩
                      exact .app (ihT ht₁_lt hf) (ihT ht₂_lt hu)
                | case s t₁ t₂ =>
                    by_cases hinl_ex : ∃ v, s = .inl v
                    · rcases hinl_ex with ⟨v, rfl⟩
                      rw [devT_case_inl]
                      have hv_lt : sizeT v < n := by simp [sizeT] at hsz; omega
                      have ht₁_lt : sizeT t₁ < n := by simp [sizeT] at hsz; omega
                      rcases parTerm_case_inl_inv h with
                        ⟨v', t₁', rfl, hv, hb⟩ | ⟨v', t₁', _, rfl, hv, hb, _⟩
                      · exact parTerm_substL0 (ihT ht₁_lt hb) (ihT hv_lt hv)
                      · exact .caseInl (ihT hv_lt hv) (ihT ht₁_lt hb)
                    · by_cases hinr_ex : ∃ v, s = .inr v
                      · rcases hinr_ex with ⟨v, rfl⟩
                        rw [devT_case_inr]
                        have hv_lt : sizeT v < n := by simp [sizeT] at hsz; omega
                        have ht₂_lt : sizeT t₂ < n := by simp [sizeT] at hsz; omega
                        rcases parTerm_case_inr_inv h with
                          ⟨v', t₂', rfl, hv, hb⟩ | ⟨v', _, t₂', rfl, hv, _, hb⟩
                        · exact parTerm_substL0 (ihT ht₂_lt hb) (ihT hv_lt hv)
                        · exact .caseInr (ihT hv_lt hv) (ihT ht₂_lt hb)
                      · have hinl : ∀ v, s ≠ LMTerm.inl v := fun v he => hinl_ex ⟨v, he⟩
                        have hinr : ∀ v, s ≠ LMTerm.inr v := fun v he => hinr_ex ⟨v, he⟩
                        rw [devT_case_other s t₁ t₂ hinl hinr]
                        have hs_lt : sizeT s < n := by simp [sizeT] at hsz; omega
                        have ht₁_lt : sizeT t₁ < n := by simp [sizeT] at hsz; omega
                        have ht₂_lt : sizeT t₂ < n := by simp [sizeT] at hsz; omega
                        rcases parTerm_case_other_inv hinl hinr h with
                          ⟨s', t₁', t₂', rfl, hs, hb₁, hb₂⟩
                        exact .case (ihT hs_lt hs) (ihT ht₁_lt hb₁) (ihT ht₂_lt hb₂)
      · intro c hsz c' h
        cases c with
        | bot t =>
            have hdev : devC (.bot t) = .bot (devT t) := by rw [devC]
            rw [hdev]
            cases h with
            | bot ht => exact .bot (ihT (by simp [sizeC] at hsz; omega) ht)
        | cmd α t =>
            cases hdec : decomposeApp t with
            | mk hd us =>
                cases hd with
                | mu d =>
                    have ht_eq : t = applySpine (.mu d) us := by
                      have hrec := applySpine_decomposeApp t
                      rw [hdec] at hrec
                      exact hrec.symm
                    subst ht_eq
                    rw [devC_cmd_applySpine_mu]
                    have hd_lt : sizeC d < n := by
                      have := sizeT_applySpine (.mu d) us
                      simp only [sizeC, sizeT] at hsz this
                      omega
                    have hus_lt : ∀ u ∈ us, sizeT u < n := by
                      intro u hu
                      have := sizeT_applySpine (.mu d) us
                      have hle := sizeT_le_sizeList hu
                      simp only [sizeC, sizeT] at hsz this
                      omega
                    rcases parCmd_cmd_muSpine_inv h with
                      ⟨d', us', rfl, hd', hus'⟩ | ⟨t', rfl, ht⟩
                    · have hd_dev := ihC hd_lt hd'
                      have hus_dev := ihL hus_lt hus'
                      exact parCmd_renM (renM0Fn α)
                        (parCmd_substStruct 0 hd_dev (parList_renM (shiftFn 1) hus_dev))
                    · rcases parTerm_applySpine_mu_inv us.length d us rfl ht with
                        ⟨us₁, us₂, d', us₁', vs', rfl, hd', hus₁', hvs', rfl⟩
                      have hd_dev := ihC hd_lt hd'
                      have hus₁_dev := ihL (fun u hu => hus_lt u (by simp [hu])) hus₁'
                      have hus₂_dev := ihL (fun u hu => hus_lt u (by simp [hu])) hvs'
                      have hbody :
                          ParCmd (substStructCmd 0 (us₁'.map (shiftMTerm 1)) d')
                            (substStructCmd 0 ((us₁.map devT).map (shiftMTerm 1)) (devC d)) :=
                        parCmd_substStruct 0 hd_dev (parList_renM (shiftFn 1) hus₁_dev)
                      have hstep := ParCmd.rhoSpine (α := α) hbody hus₂_dev
                      rw [substStructCmd_zero_fusion, ← List.map_append] at hstep
                      exact hstep
                | _ =>
                    have hnotmu : ∀ d, (decomposeApp t).1 ≠ .mu d := by
                      intro d hd; rw [hdec] at hd; cases hd
                    rw [devC_cmd_other α t hnotmu]
                    rcases parCmd_cmd_other_inv hnotmu h with ⟨t', rfl, ht⟩
                    exact .cmd (ihT (by simp [sizeC] at hsz; omega) ht)

/-- **Takahashi Triangle Property (Terms):** Every parallel reduct `t'` of `t` parallel-reduces
in a single step to the complete development `devT t`. -/
theorem par_triangle {t t' : LMTerm} (h : ParTerm t t') : ParTerm t' (devT t) :=
  (par_triangle_strong (sizeT t)).1 t (Nat.le_refl _) t' h

/-- **Takahashi Triangle Property (Commands):** Every parallel reduct `c'` of `c` parallel-reduces
in a single step to the complete development `devC c`. -/
theorem par_triangle_cmd {c c' : LMCmd} (h : ParCmd c c') : ParCmd c' (devC c) :=
  (par_triangle_strong (sizeC c)).2 c (Nat.le_refl _) c' h

/-- **Diamond Property of Parallel Reduction (Terms):** -/
theorem par_diamond {t t₁ t₂ : LMTerm} (h₁ : ParTerm t t₁) (h₂ : ParTerm t t₂) :
    ∃ t₃, ParTerm t₁ t₃ ∧ ParTerm t₂ t₃ :=
  ⟨devT t, par_triangle h₁, par_triangle h₂⟩

/-- **Diamond Property of Parallel Reduction (Commands):** -/
theorem par_diamond_cmd {c c₁ c₂ : LMCmd} (h₁ : ParCmd c c₁) (h₂ : ParCmd c c₂) :
    ∃ c₃, ParCmd c₁ c₃ ∧ ParCmd c₂ c₃ :=
  ⟨devC c, par_triangle_cmd h₁, par_triangle_cmd h₂⟩

/-! ## Section 5: Flagship Theorem 2 — Unconditional Church–Rosser Confluence -/

mutual
  /-- Every core one-step term reduction is a parallel reduction step. -/
  theorem stepCoreT_to_parTerm {t t' : LMTerm} (h : StepCoreT t t') : ParTerm t t' := by
    cases h with
    | beta t u => exact .beta (parTerm_refl t) (parTerm_refl u)
    | caseInl v t₁ t₂ => exact .caseInl (parTerm_refl v) (parTerm_refl t₁)
    | caseInr v t₁ t₂ => exact .caseInr (parTerm_refl v) (parTerm_refl t₂)
    | muApp c u =>
        simpa [applySpine, substStruct1Cmd] using
          ParTerm.muSpine (parCmd_refl c) (.cons (parTerm_refl u) .nil)
    | lam h => exact .lam (stepCoreT_to_parTerm h)
    | appL h => exact .app (stepCoreT_to_parTerm h) (parTerm_refl _)
    | appR h => exact .app (parTerm_refl _) (stepCoreT_to_parTerm h)
    | mu h => exact .mu (stepCoreC_to_parCmd h)
    | inl h => exact .inl (stepCoreT_to_parTerm h)
    | inr h => exact .inr (stepCoreT_to_parTerm h)
    | caseS h => exact .case (stepCoreT_to_parTerm h) (parTerm_refl _) (parTerm_refl _)
    | caseL h => exact .case (parTerm_refl _) (stepCoreT_to_parTerm h) (parTerm_refl _)
    | caseR h => exact .case (parTerm_refl _) (parTerm_refl _) (stepCoreT_to_parTerm h)

  /-- Every core one-step command reduction is a parallel reduction step. -/
  theorem stepCoreC_to_parCmd {c c' : LMCmd} (h : StepCoreC c c') : ParCmd c c' := by
    cases h with
    | rho α c =>
        simpa [applySpine, substStructCmd_nil] using
          ParCmd.rhoSpine (α := α) (parCmd_refl c) .nil
    | cmd h => exact .cmd (stepCoreT_to_parTerm h)
    | bot h => exact .bot (stepCoreT_to_parTerm h)
end

/-- Multi-step congruence of `StepCoreStarT` under `applySpine` in head position. -/
theorem stepCoreStarT_applySpine_head {f f' : LMTerm} (us : List LMTerm)
    (hf : StepCoreStarT f f') :
    StepCoreStarT (applySpine f us) (applySpine f' us) := by
  induction us generalizing f f' with
  | nil => exact hf
  | cons u us ih =>
      exact ih (RTC.map (fun x => LMTerm.app x u) (fun h => StepCoreT.appL h) hf)

/-- Multi-step congruence of `StepCoreStarT` under `app` in both positions. -/
theorem stepCoreStarT_app {t t' u u' : LMTerm}
    (ht : StepCoreStarT t t') (hu : StepCoreStarT u u') :
    StepCoreStarT (.app t u) (.app t' u') :=
  RTC.trans
    (RTC.map (fun x => LMTerm.app x u) (fun h => StepCoreT.appL h) ht)
    (RTC.map (fun y => LMTerm.app t' y) (fun h => StepCoreT.appR h) hu)

/-- Multi-step congruence of `StepCoreStarT` under `case`. -/
theorem stepCoreStarT_case {s s' t₁ t₁' t₂ t₂' : LMTerm}
    (hs : StepCoreStarT s s') (h₁ : StepCoreStarT t₁ t₁') (h₂ : StepCoreStarT t₂ t₂') :
    StepCoreStarT (.case s t₁ t₂) (.case s' t₁' t₂') :=
  RTC.trans
    (RTC.map (fun x => LMTerm.case x t₁ t₂) (fun h => StepCoreT.caseS h) hs)
    (RTC.trans
      (RTC.map (fun x => LMTerm.case s' x t₂) (fun h => StepCoreT.caseL h) h₁)
      (RTC.map (fun x => LMTerm.case s' t₁' x) (fun h => StepCoreT.caseR h) h₂))

/-- Pointwise multi-step core reduction on argument spines. -/
inductive StepCoreStarList : List LMTerm → List LMTerm → Prop where
  -- Empty spine.
  | nil : StepCoreStarList [] []
  -- Cons spine step.
  | cons {u u' : LMTerm} {us us' : List LMTerm} :
      StepCoreStarT u u' → StepCoreStarList us us' → StepCoreStarList (u :: us) (u' :: us')

/-- Iterated structural `μ`-reduction contracts an entire argument spine `applySpine (.mu c) us`
into `.mu (substStructCmd 0 (us'.map (shiftMTerm 1)) c)` via `StepCoreStarT`. -/
theorem stepCoreStarT_muSpine_aux {us us' : List LMTerm} (hus : StepCoreStarList us us') :
    ∀ (c : LMCmd),
      StepCoreStarT (applySpine (.mu c) us)
        (.mu (substStructCmd 0 (us'.map (shiftMTerm 1)) c)) := by
  induction hus with
  | nil =>
      intro c; simp [applySpine]; exact .refl _
  | @cons u u' us us' hu _ ih =>
      intro c
      simp only [applySpine]
      have h1 : StepCoreStarT (applySpine (.app (.mu c) u) us)
          (applySpine (.app (.mu c) u') us) :=
        stepCoreStarT_applySpine_head us
          (RTC.map (fun y => LMTerm.app (.mu c) y) (fun h => StepCoreT.appR h) hu)
      have h2 : StepCoreStarT (applySpine (.app (.mu c) u') us)
          (applySpine (.mu (substStruct1Cmd 0 (shiftMTerm 1 u') c)) us) :=
        stepCoreStarT_applySpine_head us (RTC.single (.muApp c u'))
      have h3 := ih (substStruct1Cmd 0 (shiftMTerm 1 u') c)
      have hfus :
          substStructCmd 0 (us'.map (shiftMTerm 1)) (substStruct1Cmd 0 (shiftMTerm 1 u') c) =
            substStructCmd 0 ((u' :: us').map (shiftMTerm 1)) c := by
        simpa [substStruct1Cmd] using substStructCmd_zero_fusion c [u'] us'
      rw [hfus] at h3
      exact RTC.trans h1 (RTC.trans h2 h3)

mutual
  /-- Every parallel term reduction step is realized by zero or more core reduction steps. -/
  theorem parTerm_to_stepCoreStarT {t t' : LMTerm} (h : ParTerm t t') : StepCoreStarT t t' := by
    cases h with
    | var x => exact .refl (LMTerm.var x)
    | lam ht =>
        exact RTC.map LMTerm.lam (fun h => StepCoreT.lam h) (parTerm_to_stepCoreStarT ht)
    | app ht hu =>
        exact stepCoreStarT_app (parTerm_to_stepCoreStarT ht) (parTerm_to_stepCoreStarT hu)
    | mu hc =>
        exact RTC.map LMTerm.mu (fun h => StepCoreT.mu h) (parCmd_to_stepCoreStarC hc)
    | inl ht =>
        exact RTC.map LMTerm.inl (fun h => StepCoreT.inl h) (parTerm_to_stepCoreStarT ht)
    | inr ht =>
        exact RTC.map LMTerm.inr (fun h => StepCoreT.inr h) (parTerm_to_stepCoreStarT ht)
    | case hs ht₁ ht₂ =>
        exact stepCoreStarT_case (parTerm_to_stepCoreStarT hs)
          (parTerm_to_stepCoreStarT ht₁) (parTerm_to_stepCoreStarT ht₂)
    | beta ht hu =>
        exact RTC.trans
          (stepCoreStarT_app
            (RTC.map LMTerm.lam (fun h => StepCoreT.lam h) (parTerm_to_stepCoreStarT ht))
            (parTerm_to_stepCoreStarT hu))
          (RTC.single (.beta _ _))
    | caseInl hv ht₁ =>
        exact RTC.trans
          (stepCoreStarT_case
            (RTC.map LMTerm.inl (fun h => StepCoreT.inl h) (parTerm_to_stepCoreStarT hv))
            (parTerm_to_stepCoreStarT ht₁) (.refl _))
          (RTC.single (.caseInl _ _ _))
    | caseInr hv ht₂ =>
        exact RTC.trans
          (stepCoreStarT_case
            (RTC.map LMTerm.inr (fun h => StepCoreT.inr h) (parTerm_to_stepCoreStarT hv))
            (.refl _) (parTerm_to_stepCoreStarT ht₂))
          (RTC.single (.caseInr _ _ _))
    | @muSpine c c' us us' hc hus =>
        have h1 : StepCoreStarT (applySpine (.mu c) us) (applySpine (.mu c') us) :=
          stepCoreStarT_applySpine_head us
            (RTC.map LMTerm.mu (fun h => StepCoreT.mu h) (parCmd_to_stepCoreStarC hc))
        exact RTC.trans h1 (stepCoreStarT_muSpine_aux (parList_to_stepCoreStarList hus) c')
  termination_by sizeT t
  decreasing_by
    all_goals simp_wf
    all_goals simp [sizeT, sizeT_applySpine]
    all_goals omega

  /-- Every parallel command reduction step is realized by zero or more core command steps. -/
  theorem parCmd_to_stepCoreStarC {c c' : LMCmd} (h : ParCmd c c') : StepCoreStarC c c' := by
    cases h with
    | @cmd α _ _ ht =>
        exact RTC.map (LMCmd.cmd α) (fun h => StepCoreC.cmd h) (parTerm_to_stepCoreStarT ht)
    | bot ht =>
        exact RTC.map LMCmd.bot (fun h => StepCoreC.bot h) (parTerm_to_stepCoreStarT ht)
    | @rhoSpine α c c' us us' hc hus =>
        have h1 : StepCoreStarT (applySpine (.mu c) us)
            (.mu (substStructCmd 0 (us'.map (shiftMTerm 1)) c')) :=
          RTC.trans
            (stepCoreStarT_applySpine_head us
              (RTC.map LMTerm.mu (fun h => StepCoreT.mu h) (parCmd_to_stepCoreStarC hc)))
            (stepCoreStarT_muSpine_aux (parList_to_stepCoreStarList hus) c')
        exact RTC.trans
          (RTC.map (LMCmd.cmd α) (fun h => StepCoreC.cmd h) h1)
          (RTC.single (.rho α _))
  termination_by sizeC c
  decreasing_by
    all_goals simp_wf
    all_goals simp [sizeT, sizeC, sizeT_applySpine]
    all_goals omega

  /-- Every `ParList` step lifts to `StepCoreStarList`. -/
  theorem parList_to_stepCoreStarList {us us' : List LMTerm} (h : ParList us us') :
      StepCoreStarList us us' := by
    cases h with
    | nil => exact .nil
    | cons hu hus => exact .cons (parTerm_to_stepCoreStarT hu) (parList_to_stepCoreStarList hus)
  termination_by sizeList us + us.length
  decreasing_by
    all_goals simp_wf
    all_goals simp [sizeList]
    all_goals omega
end

/-- Generic strip lemma: if `P` has the diamond property, then `P` vs `RTC P` closes. -/
theorem rtc_strip_of_diamond {α : Type} {P : α → α → Prop}
    (hdiam : ∀ {a b c}, P a b → P a c → ∃ d, P b d ∧ P c d)
    {a b c : α} (hab : P a b) (hac : RTC P a c) :
    ∃ d, RTC P b d ∧ P c d := by
  induction hac generalizing b with
  | refl => exact ⟨b, .refl b, hab⟩
  | head hax _ ih =>
      rcases hdiam hab hax with ⟨y, hby, hxy⟩
      rcases ih hxy with ⟨d, hyd, hcd⟩
      exact ⟨d, .head hby hyd, hcd⟩

/-- Generic Church–Rosser theorem for `RTC P` when `P` has the diamond property. -/
theorem rtc_confluent_of_diamond {α : Type} {P : α → α → Prop}
    (hdiam : ∀ {a b c}, P a b → P a c → ∃ d, P b d ∧ P c d)
    {a b c : α} (hab : RTC P a b) (hac : RTC P a c) :
    ∃ d, RTC P b d ∧ RTC P c d := by
  induction hab generalizing c with
  | refl => exact ⟨c, hac, .refl c⟩
  | head hax _ ih =>
      rcases rtc_strip_of_diamond hdiam hax hac with ⟨y, hxy, hcy⟩
      rcases ih hxy with ⟨d, hbd, hyd⟩
      exact ⟨d, hbd, .head hcy hyd⟩

/-- **Flagship Theorem 2 (Parigot 1992 — Unconditional Church–Rosser Confluence, Terms):**
Core Parigot reduction (`β`-arrow + `β`-sum + structural `μ` + renaming `ρ`) is unconditionally
confluent on all (including untyped) `λμ`-terms. -/
theorem parigot92_church_rosser {t t₁ t₂ : LMTerm}
    (h₁ : StepCoreStarT t t₁) (h₂ : StepCoreStarT t t₂) :
    ∃ t₃, StepCoreStarT t₁ t₃ ∧ StepCoreStarT t₂ t₃ := by
  have hp₁ : RTC ParTerm t t₁ := RTC.map id (fun h => stepCoreT_to_parTerm h) h₁
  have hp₂ : RTC ParTerm t t₂ := RTC.map id (fun h => stepCoreT_to_parTerm h) h₂
  rcases rtc_confluent_of_diamond (fun ha hb => par_diamond ha hb) hp₁ hp₂ with ⟨t₃, hr₁, hr₂⟩
  have hconv : ∀ {x y}, RTC ParTerm x y → StepCoreStarT x y := by
    intro x y h
    induction h with
    | refl => exact .refl _
    | head hp _ ih => exact RTC.trans (parTerm_to_stepCoreStarT hp) ih
  exact ⟨t₃, hconv hr₁, hconv hr₂⟩

/-- **Flagship Theorem 2 (Parigot 1992 — Unconditional Church–Rosser Confluence, Commands):**
Core Parigot reduction is unconditionally confluent on all `λμ`-commands. -/
theorem parigot92_church_rosser_cmd {c c₁ c₂ : LMCmd}
    (h₁ : StepCoreStarC c c₁) (h₂ : StepCoreStarC c c₂) :
    ∃ c₃, StepCoreStarC c₁ c₃ ∧ StepCoreStarC c₂ c₃ := by
  have hp₁ : RTC ParCmd c c₁ := RTC.map id (fun h => stepCoreC_to_parCmd h) h₁
  have hp₂ : RTC ParCmd c c₂ := RTC.map id (fun h => stepCoreC_to_parCmd h) h₂
  rcases rtc_confluent_of_diamond (fun ha hb => par_diamond_cmd ha hb) hp₁ hp₂ with ⟨c₃, hr₁, hr₂⟩
  have hconv : ∀ {x y}, RTC ParCmd x y → StepCoreStarC x y := by
    intro x y h
    induction h with
    | refl => exact .refl _
    | head hp _ ih => exact RTC.trans (parCmd_to_stepCoreStarC hp) ih
  exact ⟨c₃, hconv hr₁, hconv hr₂⟩

/-- Normal form predicate for core Parigot reduction (`StepCoreT`). -/
def IsCoreNormal (t : LMTerm) : Prop := ∀ t', ¬ StepCoreT t t'

/-- A normal form reduces under `StepCoreStarT` only to itself. -/
theorem isCoreNormal_eq_of_star {t t' : LMTerm}
    (hnf : IsCoreNormal t) (hstar : StepCoreStarT t t') : t = t' := by
  cases hstar with
  | refl => rfl
  | head hstep _ => exact False.elim (hnf _ hstep)

/-- **Uniqueness of Normal Forms (Corollary of Church–Rosser Confluence):**
If a `λμ`-term reduces to two `StepCore`-normal forms `n₁` and `n₂`, then `n₁ = n₂`. -/
theorem parigot92_normal_form_unique {t n₁ n₂ : LMTerm}
    (h₁ : StepCoreStarT t n₁) (h₂ : StepCoreStarT t n₂)
    (hnf₁ : IsCoreNormal n₁) (hnf₂ : IsCoreNormal n₂) :
    n₁ = n₂ := by
  rcases parigot92_church_rosser h₁ h₂ with ⟨t₃, hr₁, hr₂⟩
  have heq₁ := isCoreNormal_eq_of_star hnf₁ hr₁
  have heq₂ := isCoreNormal_eq_of_star hnf₂ hr₂
  exact heq₁.trans heq₂.symm

end PNP.Parigot92SubjectRedConfluenceCore
