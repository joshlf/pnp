/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HHP93DependentLambdaPiCore

/-!
# Edinburgh `LF` Metatheory, Canonical Forms, Hereditary Substitution, & Decidable Checking
(`PNP.HHP93CanonicalFormsAndDecideCore`)

This module builds on `PNP.HHP93DependentLambdaPiCore` to establish the two core metatheoretic
pillars of Harper, Honsell, and Plotkin (1993, *A framework for defining logics*, JACM
**40**(1):143–184, `doi:10.1145/138027.138060`) together with the canonical-forms and
hereditary-substitution formulation of Watkins, Cervesato, Pfenning, and Walker (2002) and
Harper and Licata (2007):

1. **Flagship Theorem 1 (`hhp93_lambda_pi_metatheory`) — Core Metatheory of `λΠ`:**
   - Capture-avoiding renaming (`hhp93_renaming_*`) and weakening (`hhp93_weakening`).
   - Dependent simultaneous and single-variable substitution (`hhp93_subst_sim_*`,
     `hhp93_subst`: substituting `N : A` into `M : B` yields `M[N/x] : B[N/x]`).
   - Context conversion (`hhp93_ctx_conv`), generation/inversion lemmas, kind/type validity
     (`hhp93_kind_valid`, `hhp93_type_valid`: `Γ ⊢ M : A → Γ ⊢ A : Type`), uniqueness of
     kinds and types up to `β`-conversion (`hhp93_kind_unique`, `hhp93_type_unique`), and
     subject reduction / preservation across all three levels (`hhp93_subject_reduction`,
     `hhp93_subject_reduction_steps`).
2. **Canonical `LF` & Structurally Terminating Hereditary Substitution:**
   - Mutually stratified normal (`CanObj`) and atomic (`AtomObj`) canonical objects, atomic
     and canonical type families (`AtomFam`, `CanFam`), and canonical kinds (`CanKind`),
     structurally enforcing `β`-normality and `η`-longness.
   - Simple-type spine erasure (`SimpleTy`, `eraseCanFam`) and structurally terminating
     hereditary substitution (`hsubstCan`, `hsubstAtom`, `hsubstAtomFam`, `hsubstCanFam`,
     `hsubstCanKind`) with lexicographic termination on `(α.size, term_size)`, verified
     type-size preservation (`hsubstAtom_ty_size_le`), closed-term invariance, erasure
     invariance, and `β`-conversion soundness (`hsubstCan_sound_beta`).
3. **Flagship Theorem 2 (`hhp93_canonical_check_decidable`) — Decidable Proof Checking:**
   - Bidirectional declarative judgments (`CanCheck`, `CanSynth`, `CanAtomHasKind`,
     `CanHasKind`, `CanValidKind`, `CanValidCtx`) and verified executable checkers
     (`checkCanObj`, `synthAtomObj`, `synthAtomFam`, `checkCanFam`, `checkCanKind`,
     `checkCanCtx`), proved sound and complete (`checkCanObj_iff_canCheck`,
     `synthAtomObj_iff_canSynth`), yielding kernel-computable `Decidable` instances proving
     that proof checking in Canonical `LF` is decidable for every signature `S`.

## Prior Art Credit

The metatheory of `λΠ` (weakening, substitution, type validity, uniqueness of types, and
subject reduction) originates in Harper, Honsell, and Plotkin (1987, 1993). Canonical `LF`
with simple-type-indexed hereditary substitution originates in Watkins, Cervesato, Pfenning,
and Walker (2002) and Harper and Licata (2007), realized in Twelf and Beluga, with prior
mechanizations in Coq, Agda, Abella, and Lean.
-/

namespace PNP.HHP93CanonicalFormsAndDecideCore

open PNP.HHP93DependentLambdaPiCore

/-! ### 1. Renaming and Weakening for `λΠ` -/

mutual
  /-- Capture-avoiding renaming preserves kind validity in `λΠ`. -/
  theorem hhp93_renaming_validKind {S : Sig} (hS : ValidSig S) {Γ Δ : Ctx} {ρ : Ren}
      {K : Kind} (h : ValidKind S Γ K) (hρ : CtxRen ρ Γ Δ) (hΔ : ValidCtx S Δ) :
      ValidKind S Δ (renKind ρ K) :=
    match h with
    | .type _ => .type hΔ
    | .piK hA hK =>
        have hA' : HasKind S Δ (renFam ρ _) .type := hhp93_renaming_hasKind hS hA hρ hΔ
        .piK hA' (hhp93_renaming_validKind hS hK (ctxRen_cons hρ _) (.cons hΔ hA'))

  /-- Capture-avoiding renaming preserves type-family kinding in `λΠ`. -/
  theorem hhp93_renaming_hasKind {S : Sig} (hS : ValidSig S) {Γ Δ : Ctx} {ρ : Ren}
      {A : Fam} {K : Kind} (h : HasKind S Γ A K) (hρ : CtxRen ρ Γ Δ) (hΔ : ValidCtx S Δ) :
      HasKind S Δ (renFam ρ A) (renKind ρ K) :=
    match h with
    | .constF _ ha => by
        rw [renFam, renKind_of_scoped_zero (validSig_famKind_scoped hS ha) ρ]
        exact .constF hΔ ha
    | .piF hA hB =>
        have hA' := hhp93_renaming_hasKind hS hA hρ hΔ
        have hB' := hhp93_renaming_hasKind hS hB (ctxRen_cons hρ _) (.cons hΔ hA')
        .piF hA' hB'
    | .appF hP hM => by
        have hP' := hhp93_renaming_hasKind hS hP hρ hΔ
        have hM' := hhp93_renaming_hasType hS hM hρ hΔ
        rw [renFam, renKind_substKind0]
        exact .appF hP' hM'
    | .conv hA hK₂ hconv =>
        .conv (hhp93_renaming_hasKind hS hA hρ hΔ)
              (hhp93_renaming_validKind hS hK₂ hρ hΔ)
              (kindConv_ren ρ hconv)

  /-- Capture-avoiding renaming preserves object typing in `λΠ`. -/
  theorem hhp93_renaming_hasType {S : Sig} (hS : ValidSig S) {Γ Δ : Ctx} {ρ : Ren}
      {M : Obj} {A : Fam} (h : HasType S Γ M A) (hρ : CtxRen ρ Γ Δ) (hΔ : ValidCtx S Δ) :
      HasType S Δ (renObj ρ M) (renFam ρ A) :=
    match h with
    | .var _ hlook => .var hΔ (hρ _ _ hlook)
    | .constO _ hc => by
        rw [renObj, renFam_of_scoped_zero (validSig_objType_scoped hS hc) ρ]
        exact .constO hΔ hc
    | .lam hA hM =>
        have hA' := hhp93_renaming_hasKind hS hA hρ hΔ
        have hM' := hhp93_renaming_hasType hS hM (ctxRen_cons hρ _) (.cons hΔ hA')
        .lam hA' hM'
    | .app hM hN => by
        have hM' := hhp93_renaming_hasType hS hM hρ hΔ
        have hN' := hhp93_renaming_hasType hS hN hρ hΔ
        rw [renObj, renFam_substFam0]
        exact .app hM' hN'
    | .conv hM hB hconv =>
        .conv (hhp93_renaming_hasType hS hM hρ hΔ)
              (hhp93_renaming_hasKind hS hB hρ hΔ)
              (famConv_ren ρ hconv)
end

/-- Single-binder weakening for kind validity in `λΠ`. -/
theorem hhp93_weakening_validKind {S : Sig} (hS : ValidSig S) {Γ : Ctx} {A : Fam} {K : Kind}
    (hK : ValidKind S Γ K) (hA : HasKind S Γ A .type) :
    ValidKind S (A :: Γ) (shiftKind K) :=
  hhp93_renaming_validKind hS hK (ctxRen_shift A Γ) (.cons (validCtx_of_hasKind hA) hA)

/-- Single-binder weakening for type-family kinding in `λΠ`. -/
theorem hhp93_weakening_hasKind {S : Sig} (hS : ValidSig S) {Γ : Ctx} {A B : Fam} {K : Kind}
    (hB : HasKind S Γ B K) (hA : HasKind S Γ A .type) :
    HasKind S (A :: Γ) (shiftFam B) (shiftKind K) :=
  hhp93_renaming_hasKind hS hB (ctxRen_shift A Γ) (.cons (validCtx_of_hasKind hA) hA)

/-- Single-binder weakening for object typing in `λΠ` (`hhp93_weakening`). -/
theorem hhp93_weakening {S : Sig} (hS : ValidSig S) {Γ : Ctx} {M : Obj} {A B : Fam}
    (hM : HasType S Γ M B) (hA : HasKind S Γ A .type) :
    HasType S (A :: Γ) (shiftObj M) (shiftFam B) :=
  hhp93_renaming_hasType hS hM (ctxRen_shift A Γ) (.cons (validCtx_of_hasKind hA) hA)

/-- Weakening a closed valid kind from `[]` to any valid context `Γ`. -/
theorem weaken_validKind_nil {S : Sig} (hS : ValidSig S) {Γ : Ctx} {K : Kind}
    (hK : ValidKind S [] K) (hΓ : ValidCtx S Γ) : ValidKind S Γ K := by
  have hsc := scopedKind_of_validKind hK
  have hren := hhp93_renaming_validKind hS hK (ctxRen_nil id Γ) hΓ
  rwa [renKind_of_scoped_zero hsc id] at hren

/-- Weakening a closed well-kinded type family from `[]` to any valid context `Γ`. -/
theorem weaken_hasKind_nil {S : Sig} (hS : ValidSig S) {Γ : Ctx} {A : Fam} {K : Kind}
    (hA : HasKind S [] A K) (hΓ : ValidCtx S Γ) : HasKind S Γ A (renKind id K) := by
  have hsc := scopedFam_of_hasKind hA
  have hren := hhp93_renaming_hasKind hS hA (ctxRen_nil id Γ) hΓ
  rwa [renFam_of_scoped_zero hsc id] at hren

/-! ### 2. Dependent Simultaneous and Single-Variable Substitution for `λΠ` -/

/-- Lifting a well-typed context substitution under a bound type family `A`. -/
theorem ctxSubst_cons {S : Sig} (hS : ValidSig S) {σ : Subst} {Γ Δ : Ctx} {A : Fam}
    (hσ : CtxSubst S σ Γ Δ) (hA' : HasKind S Δ (substFam σ A) .type) :
    CtxSubst S (liftSubst σ) (A :: Γ) (substFam σ A :: Δ) := by
  intro k B hlook
  cases k with
  | zero =>
      simp only [ctxLookup, Option.some.injEq] at hlook
      subst hlook
      rw [liftSubst, substFam_liftSubst_shift]
      exact .var (.cons (validCtx_of_hasKind hA') hA') rfl
  | succ j =>
      simp only [ctxLookup, Option.map_eq_some_iff] at hlook
      rcases hlook with ⟨B₀, hB₀, rfl⟩
      rw [liftSubst, substFam_liftSubst_shift]
      exact hhp93_weakening hS (hσ j B₀ hB₀) hA'

mutual
  /-- Dependent simultaneous substitution preserves kind validity in `λΠ`. -/
  theorem hhp93_subst_sim_validKind {S : Sig} (hS : ValidSig S) {Γ Δ : Ctx} {σ : Subst}
      {K : Kind} (h : ValidKind S Γ K) (hσ : CtxSubst S σ Γ Δ) (hΔ : ValidCtx S Δ) :
      ValidKind S Δ (substKind σ K) :=
    match h with
    | .type _ => .type hΔ
    | .piK hA hK =>
        have hA' := hhp93_subst_sim_hasKind hS hA hσ hΔ
        .piK hA' (hhp93_subst_sim_validKind hS hK (ctxSubst_cons hS hσ hA') (.cons hΔ hA'))

  /-- Dependent simultaneous substitution preserves type-family kinding in `λΠ`. -/
  theorem hhp93_subst_sim_hasKind {S : Sig} (hS : ValidSig S) {Γ Δ : Ctx} {σ : Subst}
      {A : Fam} {K : Kind} (h : HasKind S Γ A K) (hσ : CtxSubst S σ Γ Δ)
      (hΔ : ValidCtx S Δ) : HasKind S Δ (substFam σ A) (substKind σ K) :=
    match h with
    | .constF _ ha => by
        rw [substFam, substKind_of_scoped_zero (validSig_famKind_scoped hS ha) σ]
        exact .constF hΔ ha
    | .piF hA hB =>
        have hA' := hhp93_subst_sim_hasKind hS hA hσ hΔ
        have hB' := hhp93_subst_sim_hasKind hS hB (ctxSubst_cons hS hσ hA') (.cons hΔ hA')
        .piF hA' hB'
    | .appF hP hM => by
        have hP' := hhp93_subst_sim_hasKind hS hP hσ hΔ
        have hM' := hhp93_subst_sim_hasType hS hM hσ hΔ
        rw [substFam, substKind_substKind0]
        exact .appF hP' hM'
    | .conv hA hK₂ hconv =>
        .conv (hhp93_subst_sim_hasKind hS hA hσ hΔ)
              (hhp93_subst_sim_validKind hS hK₂ hσ hΔ)
              (kindConv_subst σ hconv)

  /-- Dependent simultaneous substitution preserves object typing in `λΠ`. -/
  theorem hhp93_subst_sim_hasType {S : Sig} (hS : ValidSig S) {Γ Δ : Ctx} {σ : Subst}
      {M : Obj} {A : Fam} (h : HasType S Γ M A) (hσ : CtxSubst S σ Γ Δ)
      (hΔ : ValidCtx S Δ) : HasType S Δ (substObj σ M) (substFam σ A) :=
    match h with
    | .var _ hlook => hσ _ _ hlook
    | .constO _ hc => by
        rw [substObj, substFam_of_scoped_zero (validSig_objType_scoped hS hc) σ]
        exact .constO hΔ hc
    | .lam hA hM =>
        have hA' := hhp93_subst_sim_hasKind hS hA hσ hΔ
        have hM' := hhp93_subst_sim_hasType hS hM (ctxSubst_cons hS hσ hA') (.cons hΔ hA')
        .lam hA' hM'
    | .app hM hN => by
        have hM' := hhp93_subst_sim_hasType hS hM hσ hΔ
        have hN' := hhp93_subst_sim_hasType hS hN hσ hΔ
        rw [substObj, substFam_substFam0]
        exact .app hM' hN'
    | .conv hM hB hconv =>
        .conv (hhp93_subst_sim_hasType hS hM hσ hΔ)
              (hhp93_subst_sim_hasKind hS hB hσ hΔ)
              (famConv_subst σ hconv)
end

/-- Single-variable substitution `subst0 N` is a well-typed context substitution from
`A :: Γ` to `Γ` whenever `Γ ⊢ N : A`. -/
theorem ctxSubst_subst0 {S : Sig} {Γ : Ctx} {N : Obj} {A : Fam}
    (hN : HasType S Γ N A) : CtxSubst S (subst0 N) (A :: Γ) Γ := by
  intro k B hlook
  cases k with
  | zero =>
      simp only [ctxLookup, Option.some.injEq] at hlook
      subst hlook
      change HasType S Γ N (substFam0 (shiftFam A) N)
      rw [substFam0_shiftFam]
      exact hN
  | succ j =>
      simp only [ctxLookup, Option.map_eq_some_iff] at hlook
      rcases hlook with ⟨B₀, hB₀, rfl⟩
      change HasType S Γ (.var j) (substFam0 (shiftFam B₀) N)
      rw [substFam0_shiftFam]
      exact .var (validCtx_of_hasType hN) hB₀

/-- Dependent single-variable substitution for kind validity (`K[N/x] kind`). -/
theorem hhp93_subst_validKind {S : Sig} (hS : ValidSig S) {Γ : Ctx} {A : Fam} {K : Kind}
    {N : Obj} (hK : ValidKind S (A :: Γ) K) (hN : HasType S Γ N A) :
    ValidKind S Γ (substKind0 K N) :=
  hhp93_subst_sim_validKind hS hK (ctxSubst_subst0 hN) (validCtx_of_hasType hN)

/-- Dependent single-variable substitution for type-family kinding (`B[N/x] : K[N/x]`). -/
theorem hhp93_subst_hasKind {S : Sig} (hS : ValidSig S) {Γ : Ctx} {A B : Fam} {K : Kind}
    {N : Obj} (hB : HasKind S (A :: Γ) B K) (hN : HasType S Γ N A) :
    HasKind S Γ (substFam0 B N) (substKind0 K N) :=
  hhp93_subst_sim_hasKind hS hB (ctxSubst_subst0 hN) (validCtx_of_hasType hN)

/-- **Dependent Substitution for `λΠ` Objects (`hhp93_subst`):**
Substituting `Γ ⊢ N : A` into `A :: Γ ⊢ M : B` yields `Γ ⊢ M[N/x] : B[N/x]`. -/
theorem hhp93_subst {S : Sig} (hS : ValidSig S) {Γ : Ctx} {A B : Fam} {M N : Obj}
    (hM : HasType S (A :: Γ) M B) (hN : HasType S Γ N A) :
    HasType S Γ (substObj0 M N) (substFam0 B N) :=
  hhp93_subst_sim_hasType hS hM (ctxSubst_subst0 hN) (validCtx_of_hasType hN)

/-! ### 3. Context Conversion and Generation / Inversion Lemmas -/

/-- Context inversion: `ValidCtx S (A :: Γ)` implies `ValidCtx S Γ` and `HasKind S Γ A Type`. -/
theorem inv_validCtx_cons {S : Sig} {Γ : Ctx} {A : Fam}
    (h : ValidCtx S (A :: Γ)) : ValidCtx S Γ ∧ HasKind S Γ A .type := by
  cases h with
  | cons hΓ hA => exact ⟨hΓ, hA⟩

/-- Identity substitution maps every variable from `Γ` into any pointwise `β`-convertible
valid context `Δ`. -/
theorem ctxSubst_id_of_ctxConv {S : Sig} (hS : ValidSig S) {Γ Δ : Ctx}
    (hconv : CtxConv Γ Δ) (hΓ : ValidCtx S Γ) (hΔ : ValidCtx S Δ) :
    CtxSubst S Obj.var Γ Δ := by
  induction hconv with
  | nil =>
      intro k A hlook
      cases hlook
  | @cons A B Γ Δ hAB hΓΔ ih =>
      rcases inv_validCtx_cons hΓ with ⟨hΓ', hA⟩
      rcases inv_validCtx_cons hΔ with ⟨hΔ', hB⟩
      have hσ : CtxSubst S Obj.var Γ Δ := ih hΓ' hΔ'
      have hA_in_Δ : HasKind S Δ A .type := by
        have h' := hhp93_subst_sim_hasKind hS hA hσ hΔ'
        rwa [substFam_id, substKind] at h'
      intro k C hlook
      cases k with
      | zero =>
          simp only [ctxLookup, Option.some.injEq] at hlook
          subst hlook
          rw [substFam_id]
          have hvarB : HasType S (B :: Δ) (.var 0) (shiftFam B) := .var hΔ rfl
          have hshiftA : HasKind S (B :: Δ) (shiftFam A) .type :=
            hhp93_weakening_hasKind hS hA_in_Δ hB
          exact .conv hvarB hshiftA (famConv_ren Nat.succ (.symm _ _ hAB))
      | succ j =>
          simp only [ctxLookup, Option.map_eq_some_iff] at hlook
          rcases hlook with ⟨C₀, hC₀, rfl⟩
          rw [substFam_id]
          have hvarC₀ : HasType S Δ (.var j) C₀ := by
            have h' := hσ j C₀ hC₀
            rwa [substFam_id] at h'
          exact hhp93_weakening hS hvarC₀ hB

/-- Context conversion for kind validity. -/
theorem hhp93_ctx_conv_validKind {S : Sig} (hS : ValidSig S) {Γ Δ : Ctx} {K : Kind}
    (hK : ValidKind S Γ K) (hconv : CtxConv Γ Δ) (hΔ : ValidCtx S Δ) :
    ValidKind S Δ K := by
  have hσ := ctxSubst_id_of_ctxConv hS hconv (validCtx_of_validKind hK) hΔ
  have h' := hhp93_subst_sim_validKind hS hK hσ hΔ
  rwa [substKind_id] at h'

/-- Context conversion for type-family kinding. -/
theorem hhp93_ctx_conv_hasKind {S : Sig} (hS : ValidSig S) {Γ Δ : Ctx} {A : Fam} {K : Kind}
    (hA : HasKind S Γ A K) (hconv : CtxConv Γ Δ) (hΔ : ValidCtx S Δ) :
    HasKind S Δ A K := by
  have hσ := ctxSubst_id_of_ctxConv hS hconv (validCtx_of_hasKind hA) hΔ
  have h' := hhp93_subst_sim_hasKind hS hA hσ hΔ
  rwa [substFam_id, substKind_id] at h'

/-- Context conversion for object typing (`hhp93_ctx_conv`). -/
theorem hhp93_ctx_conv {S : Sig} (hS : ValidSig S) {Γ Δ : Ctx} {M : Obj} {A : Fam}
    (hM : HasType S Γ M A) (hconv : CtxConv Γ Δ) (hΔ : ValidCtx S Δ) :
    HasType S Δ M A := by
  have hσ := ctxSubst_id_of_ctxConv hS hconv (validCtx_of_hasType hM) hΔ
  have h' := hhp93_subst_sim_hasType hS hM hσ hΔ
  rwa [substObj_id, substFam_id] at h'

/-- Reflexivity of pointwise context `β`-conversion. -/
theorem ctxConv_refl : ∀ Γ : Ctx, CtxConv Γ Γ
  | [] => .nil
  | _ :: Γ => .cons (.refl _) (ctxConv_refl Γ)

/-- Kind validity inversion for `piK`. -/
theorem inv_validKind_piK {S : Sig} {Γ : Ctx} {A : Fam} {K : Kind}
    (h : ValidKind S Γ (.piK A K)) : HasKind S Γ A .type ∧ ValidKind S (A :: Γ) K := by
  cases h with
  | piK hA hK => exact ⟨hA, hK⟩

private theorem inv_hasKind_constF_aux {S : Sig} {Γ : Ctx} {a : Nat} :
    ∀ {F : Fam} {K : Kind}, HasKind S Γ F K → F = .constF a →
      ∃ K₀, S.famKind a = some K₀ ∧ KindConv K₀ K
  | _, _, .constF _ ha, hEq => by
      injection hEq with hId; subst hId; exact ⟨_, ha, .refl _⟩
  | _, _, .piF _ _, hEq => by cases hEq
  | _, _, .appF _ _, hEq => by cases hEq
  | _, _, .conv hA _ hconv, hEq =>
      let ⟨K₀, ha, hK₀⟩ := inv_hasKind_constF_aux hA hEq
      ⟨K₀, ha, .trans _ _ _ hK₀ hconv⟩

/-- Generation lemma for base type-family constants `constF a`. -/
theorem inv_hasKind_constF {S : Sig} {Γ : Ctx} {a : Nat} {K : Kind}
    (h : HasKind S Γ (.constF a) K) :
    ∃ K₀, S.famKind a = some K₀ ∧ KindConv K₀ K :=
  inv_hasKind_constF_aux h rfl

private theorem inv_hasKind_piF_aux {S : Sig} {Γ : Ctx} {A B : Fam} :
    ∀ {F : Fam} {K : Kind}, HasKind S Γ F K → F = .piF A B →
      HasKind S Γ A .type ∧ HasKind S (A :: Γ) B .type ∧ KindConv .type K
  | _, _, .constF _ _, hEq => by cases hEq
  | _, _, .piF hA hB, hEq => by
      injection hEq with hAEq hBEq; subst hAEq; subst hBEq; exact ⟨hA, hB, .refl _⟩
  | _, _, .appF _ _, hEq => by cases hEq
  | _, _, .conv hF _ hconv, hEq =>
      let ⟨hA, hB, hK⟩ := inv_hasKind_piF_aux hF hEq
      ⟨hA, hB, .trans _ _ _ hK hconv⟩

/-- Generation lemma for dependent function types `piF A B`. -/
theorem inv_hasKind_piF {S : Sig} {Γ : Ctx} {A B : Fam} {K : Kind}
    (h : HasKind S Γ (.piF A B) K) :
    HasKind S Γ A .type ∧ HasKind S (A :: Γ) B .type ∧ KindConv .type K :=
  inv_hasKind_piF_aux h rfl

private theorem inv_hasKind_appF_aux {S : Sig} {Γ : Ctx} {P : Fam} {M : Obj} :
    ∀ {F : Fam} {K : Kind}, HasKind S Γ F K → F = .appF P M →
      ∃ A K', HasKind S Γ P (.piK A K') ∧ HasType S Γ M A ∧ KindConv (substKind0 K' M) K
  | _, _, .constF _ _, hEq => by cases hEq
  | _, _, .piF _ _, hEq => by cases hEq
  | _, _, .appF hP hM, hEq => by
      injection hEq with hPEq hMEq; subst hPEq; subst hMEq; exact ⟨_, _, hP, hM, .refl _⟩
  | _, _, .conv hF _ hconv, hEq =>
      let ⟨A, K', hP, hM, hK⟩ := inv_hasKind_appF_aux hF hEq
      ⟨A, K', hP, hM, .trans _ _ _ hK hconv⟩

/-- Generation lemma for family-level applications `appF P M`. -/
theorem inv_hasKind_appF {S : Sig} {Γ : Ctx} {P : Fam} {M : Obj} {K : Kind}
    (h : HasKind S Γ (.appF P M) K) :
    ∃ A K', HasKind S Γ P (.piK A K') ∧ HasType S Γ M A ∧ KindConv (substKind0 K' M) K :=
  inv_hasKind_appF_aux h rfl

private theorem inv_hasType_var_aux {S : Sig} {Γ : Ctx} {k : Nat} :
    ∀ {T : Obj} {A : Fam}, HasType S Γ T A → T = .var k →
      ∃ B, ctxLookup Γ k = some B ∧ FamConv B A
  | _, _, .var _ hlook, hEq => by
      injection hEq with hk; subst hk; exact ⟨_, hlook, .refl _⟩
  | _, _, .constO _ _, hEq => by cases hEq
  | _, _, .lam _ _, hEq => by cases hEq
  | _, _, .app _ _, hEq => by cases hEq
  | _, _, .conv hM _ hconv, hEq =>
      let ⟨B, hlook, hBA⟩ := inv_hasType_var_aux hM hEq
      ⟨B, hlook, .trans _ _ _ hBA hconv⟩

/-- Generation lemma for object variables `var k`. -/
theorem inv_hasType_var {S : Sig} {Γ : Ctx} {k : Nat} {A : Fam}
    (h : HasType S Γ (.var k) A) :
    ∃ B, ctxLookup Γ k = some B ∧ FamConv B A :=
  inv_hasType_var_aux h rfl

private theorem inv_hasType_constO_aux {S : Sig} {Γ : Ctx} {c : Nat} :
    ∀ {T : Obj} {A : Fam}, HasType S Γ T A → T = .constO c →
      ∃ B, S.objType c = some B ∧ FamConv B A
  | _, _, .var _ _, hEq => by cases hEq
  | _, _, .constO _ hc, hEq => by
      injection hEq with hId; subst hId; exact ⟨_, hc, .refl _⟩
  | _, _, .lam _ _, hEq => by cases hEq
  | _, _, .app _ _, hEq => by cases hEq
  | _, _, .conv hM _ hconv, hEq =>
      let ⟨B, hc, hBA⟩ := inv_hasType_constO_aux hM hEq
      ⟨B, hc, .trans _ _ _ hBA hconv⟩

/-- Generation lemma for object constants `constO c`. -/
theorem inv_hasType_constO {S : Sig} {Γ : Ctx} {c : Nat} {A : Fam}
    (h : HasType S Γ (.constO c) A) :
    ∃ B, S.objType c = some B ∧ FamConv B A :=
  inv_hasType_constO_aux h rfl

private theorem inv_hasType_lam_aux {S : Sig} {Γ : Ctx} {A : Fam} {M : Obj} :
    ∀ {T : Obj} {C : Fam}, HasType S Γ T C → T = .lam A M →
      ∃ B, HasKind S Γ A .type ∧ HasType S (A :: Γ) M B ∧ FamConv (.piF A B) C
  | _, _, .var _ _, hEq => by cases hEq
  | _, _, .constO _ _, hEq => by cases hEq
  | _, _, .lam hA hM, hEq => by
      injection hEq with hAEq hMEq; subst hAEq; subst hMEq; exact ⟨_, hA, hM, .refl _⟩
  | _, _, .app _ _, hEq => by cases hEq
  | _, _, .conv hT _ hconv, hEq =>
      let ⟨B, hA, hM, hC⟩ := inv_hasType_lam_aux hT hEq
      ⟨B, hA, hM, .trans _ _ _ hC hconv⟩

/-- Generation lemma for `λ`-abstractions `lam A M`. -/
theorem inv_hasType_lam {S : Sig} {Γ : Ctx} {A C : Fam} {M : Obj}
    (h : HasType S Γ (.lam A M) C) :
    ∃ B, HasKind S Γ A .type ∧ HasType S (A :: Γ) M B ∧ FamConv (.piF A B) C :=
  inv_hasType_lam_aux h rfl

private theorem inv_hasType_app_aux {S : Sig} {Γ : Ctx} {M N : Obj} :
    ∀ {T : Obj} {C : Fam}, HasType S Γ T C → T = .app M N →
      ∃ A B, HasType S Γ M (.piF A B) ∧ HasType S Γ N A ∧ FamConv (substFam0 B N) C
  | _, _, .var _ _, hEq => by cases hEq
  | _, _, .constO _ _, hEq => by cases hEq
  | _, _, .lam _ _, hEq => by cases hEq
  | _, _, .app hM hN, hEq => by
      injection hEq with hMEq hNEq; subst hMEq; subst hNEq; exact ⟨_, _, hM, hN, .refl _⟩
  | _, _, .conv hT _ hconv, hEq =>
      let ⟨A, B, hM, hN, hC⟩ := inv_hasType_app_aux hT hEq
      ⟨A, B, hM, hN, .trans _ _ _ hC hconv⟩

/-- Generation lemma for object applications `app M N`. -/
theorem inv_hasType_app {S : Sig} {Γ : Ctx} {M N : Obj} {C : Fam}
    (h : HasType S Γ (.app M N) C) :
    ∃ A B, HasType S Γ M (.piF A B) ∧ HasType S Γ N A ∧ FamConv (substFam0 B N) C :=
  inv_hasType_app_aux h rfl

/-! ### 4. Kind Validity, Type Validity, and Uniqueness of Kinds & Types -/

/-- Every variable bound in a valid context `Γ` has a well-kinded type in `Γ`. -/
theorem hhp93_ctxLookup_hasKind {S : Sig} (hS : ValidSig S) {Γ : Ctx} {k : Nat} {A : Fam}
    (hΓ : ValidCtx S Γ) (hlook : ctxLookup Γ k = some A) :
    HasKind S Γ A .type := by
  induction Γ generalizing k A with
  | nil => cases hlook
  | cons B Γ ih =>
      rcases inv_validCtx_cons hΓ with ⟨hΓ', hB⟩
      cases k with
      | zero =>
          simp only [ctxLookup, Option.some.injEq] at hlook
          subst hlook
          exact hhp93_weakening_hasKind hS hB hB
      | succ j =>
          simp only [ctxLookup, Option.map_eq_some_iff] at hlook
          rcases hlook with ⟨A₀, hA₀, rfl⟩
          exact hhp93_weakening_hasKind hS (ih hΓ' hA₀) hB

/-- **Kind Validity (`hhp93_kind_valid`):**
If `Γ ⊢_S A : K` in a valid signature `S`, then `Γ ⊢_S K kind`. -/
theorem hhp93_kind_valid {S : Sig} (hS : ValidSig S) {Γ : Ctx} {A : Fam} {K : Kind}
    (h : HasKind S Γ A K) : ValidKind S Γ K :=
  match h with
  | .constF hΓ ha => weaken_validKind_nil hS (hS.famKind_valid _ _ ha) hΓ
  | .piF hA _ => .type (validCtx_of_hasKind hA)
  | .appF hP hM => hhp93_subst_validKind hS (inv_validKind_piK (hhp93_kind_valid hS hP)).2 hM
  | .conv _ hK₂ _ => hK₂

/-- **Type Validity (`hhp93_type_valid`):**
If `Γ ⊢_S M : A` in a valid signature `S`, then `Γ ⊢_S A : Type`. -/
theorem hhp93_type_valid {S : Sig} (hS : ValidSig S) {Γ : Ctx} {M : Obj} {A : Fam}
    (h : HasType S Γ M A) : HasKind S Γ A .type :=
  match h with
  | .var hΓ hlook => hhp93_ctxLookup_hasKind hS hΓ hlook
  | .constO hΓ hc => weaken_hasKind_nil hS (hS.objType_valid _ _ hc) hΓ
  | .lam hA hM => .piF hA (hhp93_type_valid hS hM)
  | .app hM hN =>
      hhp93_subst_hasKind hS (inv_hasKind_piF (hhp93_type_valid hS hM)).2.1 hN
  | .conv _ hB _ => hB

mutual
  /-- **Uniqueness of Kinds up to `β`-Conversion (`hhp93_kind_unique`):**
  If `Γ ⊢_S A : K₁` and `Γ ⊢_S A : K₂`, then `K₁ ≡_β K₂`. -/
  theorem hhp93_kind_unique {S : Sig} {Γ : Ctx} :
      ∀ {A : Fam} {K₁ K₂ : Kind}, HasKind S Γ A K₁ → HasKind S Γ A K₂ → KindConv K₁ K₂
    | .constF _, _, _, h₁, h₂ => by
        rcases inv_hasKind_constF h₁ with ⟨K₀, ha₁, hK₁⟩
        rcases inv_hasKind_constF h₂ with ⟨K₀', ha₂, hK₂⟩
        rw [ha₁] at ha₂
        injection ha₂ with hEq
        subst hEq
        exact .trans _ _ _ (.symm _ _ hK₁) hK₂
    | .piF _ _, _, _, h₁, h₂ => by
        have hK₁ := (inv_hasKind_piF h₁).2.2
        have hK₂ := (inv_hasKind_piF h₂).2.2
        exact .trans _ _ _ (.symm _ _ hK₁) hK₂
    | .appF P M, _, _, h₁, h₂ => by
        rcases inv_hasKind_appF h₁ with ⟨A₁, K₁', hP₁, _, hK₁⟩
        rcases inv_hasKind_appF h₂ with ⟨A₂, K₂', hP₂, _, hK₂⟩
        have hPi : KindConv (.piK A₁ K₁') (.piK A₂ K₂') := hhp93_kind_unique hP₁ hP₂
        have hK' : KindConv K₁' K₂' := (hhp93_piK_injective hPi).2
        have hSub : KindConv (substKind0 K₁' M) (substKind0 K₂' M) :=
          kindConv_subst0 hK' (.refl M)
        exact .trans _ _ _ (.symm _ _ hK₁) (.trans _ _ _ hSub hK₂)

  /-- **Uniqueness of Types up to `β`-Conversion (`hhp93_type_unique`):**
  If `Γ ⊢_S M : A₁` and `Γ ⊢_S M : A₂`, then `A₁ ≡_β A₂`. -/
  theorem hhp93_type_unique {S : Sig} {Γ : Ctx} :
      ∀ {M : Obj} {A₁ A₂ : Fam}, HasType S Γ M A₁ → HasType S Γ M A₂ → FamConv A₁ A₂
    | .var _, _, _, h₁, h₂ => by
        rcases inv_hasType_var h₁ with ⟨B₁, hl₁, hB₁⟩
        rcases inv_hasType_var h₂ with ⟨B₂, hl₂, hB₂⟩
        rw [hl₁] at hl₂
        injection hl₂ with hEq
        subst hEq
        exact .trans _ _ _ (.symm _ _ hB₁) hB₂
    | .constO _, _, _, h₁, h₂ => by
        rcases inv_hasType_constO h₁ with ⟨B₁, hc₁, hB₁⟩
        rcases inv_hasType_constO h₂ with ⟨B₂, hc₂, hB₂⟩
        rw [hc₁] at hc₂
        injection hc₂ with hEq
        subst hEq
        exact .trans _ _ _ (.symm _ _ hB₁) hB₂
    | .lam A M, _, _, h₁, h₂ => by
        rcases inv_hasType_lam h₁ with ⟨B₁, _, hM₁, hC₁⟩
        rcases inv_hasType_lam h₂ with ⟨B₂, _, hM₂, hC₂⟩
        have hB : FamConv B₁ B₂ := hhp93_type_unique hM₁ hM₂
        exact .trans _ _ _ (.symm _ _ hC₁) (.trans _ _ _ (famConv_piF (.refl A) hB) hC₂)
    | .app M N, _, _, h₁, h₂ => by
        rcases inv_hasType_app h₁ with ⟨A₁, B₁, hM₁, _, hC₁⟩
        rcases inv_hasType_app h₂ with ⟨A₂, B₂, hM₂, _, hC₂⟩
        have hPi : FamConv (.piF A₁ B₁) (.piF A₂ B₂) := hhp93_type_unique hM₁ hM₂
        have hB : FamConv B₁ B₂ := (hhp93_pi_injective hPi).2
        have hSub : FamConv (substFam0 B₁ N) (substFam0 B₂ N) :=
          famConv_subst0 hB (.refl N)
        exact .trans _ _ _ (.symm _ _ hC₁) (.trans _ _ _ hSub hC₂)
end

/-! ### 5. Subject Reduction (Preservation) for `λΠ` -/

mutual
  /-- Subject reduction for `λΠ` objects: one-step `β`-reduction preserves object typing. -/
  theorem hhp93_subject_reduction {S : Sig} (hS : ValidSig S) {Γ : Ctx}
      {M M' : Obj} {A : Fam} (hM : HasType S Γ M A) (hstep : ObjStep M M') :
      HasType S Γ M' A :=
    match hstep with
    | .beta A₀ M₀ N => by
        rcases inv_hasType_app hM with ⟨A₁, B₁, hLam, hN, hConv⟩
        rcases inv_hasType_lam hLam with ⟨B₀, hA₀, hM₀, hPiConv⟩
        rcases hhp93_pi_injective hPiConv with ⟨hAConv, hBConv⟩
        have hN₀ : HasType S Γ N A₀ := .conv hN hA₀ (.symm _ _ hAConv)
        have hSub : HasType S Γ (substObj0 M₀ N) (substFam0 B₀ N) := hhp93_subst hS hM₀ hN₀
        have hSubConv : FamConv (substFam0 B₀ N) A :=
          .trans _ _ _ (famConv_subst0 hBConv (.refl N)) hConv
        exact .conv hSub (hhp93_type_valid hS hM) hSubConv
    | .lamTy M₀ hAstep => by
        rcases inv_hasType_lam hM with ⟨B₀, hA₀, hM₀, hConv⟩
        have hA₀' : HasKind S Γ _ .type := hhp93_subject_reduction_hasKind hS hA₀ hAstep
        have hΓ' : ValidCtx S (_ :: Γ) := .cons (validCtx_of_hasKind hA₀') hA₀'
        have hM₀' : HasType S (_ :: Γ) M₀ B₀ :=
          hhp93_ctx_conv hS hM₀ (.cons (.rel _ _ hAstep) (ctxConv_refl Γ)) hΓ'
        have hLam' : HasType S Γ (.lam _ M₀) (.piF _ B₀) := .lam hA₀' hM₀'
        have hPiConv : FamConv (.piF _ B₀) A :=
          .trans _ _ _ (famConv_piF (.symm _ _ (.rel _ _ hAstep)) (.refl B₀)) hConv
        exact .conv hLam' (hhp93_type_valid hS hM) hPiConv
    | .lamBody A₀ hMstep => by
        rcases inv_hasType_lam hM with ⟨B₀, hA₀, hM₀, hConv⟩
        have hM₀' := hhp93_subject_reduction hS hM₀ hMstep
        exact .conv (.lam hA₀ hM₀') (hhp93_type_valid hS hM) hConv
    | .appL N hMstep => by
        rcases inv_hasType_app hM with ⟨A₁, B₁, hM₁, hN, hConv⟩
        have hM₁' := hhp93_subject_reduction hS hM₁ hMstep
        exact .conv (.app hM₁' hN) (hhp93_type_valid hS hM) hConv
    | .appR M₁ hNstep => by
        rcases inv_hasType_app hM with ⟨A₁, B₁, hM₁, hN, hConv⟩
        have hN' := hhp93_subject_reduction hS hN hNstep
        have hSubConv : FamConv (substFam0 B₁ _) A :=
          .trans _ _ _ (famConv_subst0 (.refl B₁) (.symm _ _ (.rel _ _ hNstep))) hConv
        exact .conv (.app hM₁ hN') (hhp93_type_valid hS hM) hSubConv

  /-- Subject reduction for `λΠ` type families: one-step `β`-reduction preserves kinding. -/
  theorem hhp93_subject_reduction_hasKind {S : Sig} (hS : ValidSig S) {Γ : Ctx}
      {A A' : Fam} {K : Kind} (hA : HasKind S Γ A K) (hstep : FamStep A A') :
      HasKind S Γ A' K :=
    match hstep with
    | .piDom B hAstep => by
        rcases inv_hasKind_piF hA with ⟨hA₀, hB, hK⟩
        have hA₀' := hhp93_subject_reduction_hasKind hS hA₀ hAstep
        have hΓ' : ValidCtx S (_ :: Γ) := .cons (validCtx_of_hasKind hA₀') hA₀'
        have hB' := hhp93_ctx_conv_hasKind hS hB (.cons (.rel _ _ hAstep) (ctxConv_refl Γ)) hΓ'
        exact .conv (.piF hA₀' hB') (hhp93_kind_valid hS hA) hK
    | .piCod A₀ hBstep => by
        rcases inv_hasKind_piF hA with ⟨hA₀, hB, hK⟩
        have hB' := hhp93_subject_reduction_hasKind hS hB hBstep
        exact .conv (.piF hA₀ hB') (hhp93_kind_valid hS hA) hK
    | .appFL M hPstep => by
        rcases inv_hasKind_appF hA with ⟨A₁, K₁, hP, hM, hK⟩
        have hP' := hhp93_subject_reduction_hasKind hS hP hPstep
        exact .conv (.appF hP' hM) (hhp93_kind_valid hS hA) hK
    | .appFR P hMstep => by
        rcases inv_hasKind_appF hA with ⟨A₁, K₁, hP, hM, hK⟩
        have hM' := hhp93_subject_reduction hS hM hMstep
        have hKConv : KindConv (substKind0 K₁ _) K :=
          .trans _ _ _ (kindConv_subst0 (.refl K₁) (.symm _ _ (.rel _ _ hMstep))) hK
        exact .conv (.appF hP hM') (hhp93_kind_valid hS hA) hKConv
end

/-- Subject reduction for `λΠ` kinds: one-step `β`-reduction preserves kind validity. -/
theorem hhp93_subject_reduction_kind {S : Sig} (hS : ValidSig S) {Γ : Ctx}
    {K K' : Kind} (hK : ValidKind S Γ K) (hstep : KindStep K K') :
    ValidKind S Γ K' := by
  induction hstep generalizing Γ with
  | piKDom K₀ hAstep =>
      rcases inv_validKind_piK hK with ⟨hA₀, hK₀⟩
      have hA₀' := hhp93_subject_reduction_hasKind hS hA₀ hAstep
      have hΓ' : ValidCtx S (_ :: Γ) := .cons (validCtx_of_hasKind hA₀') hA₀'
      have hK₀' := hhp93_ctx_conv_validKind hS hK₀ (.cons (.rel _ _ hAstep) (ctxConv_refl Γ)) hΓ'
      exact .piK hA₀' hK₀'
  | piKCod A₀ _ ih =>
      rcases inv_validKind_piK hK with ⟨hA₀, hK₀⟩
      exact .piK hA₀ (ih hK₀)

/-- Multi-step subject reduction for `λΠ` objects. -/
theorem hhp93_subject_reduction_steps {S : Sig} (hS : ValidSig S) {Γ : Ctx}
    {M M' : Obj} {A : Fam} (hM : HasType S Γ M A) (hsteps : ObjSteps M M') :
    HasType S Γ M' A := by
  induction hsteps with
  | refl => exact hM
  | tail _ hstep ih => exact hhp93_subject_reduction hS ih hstep

/-- **Flagship Theorem 1 (Core Metatheory of Edinburgh `LF` / `λΠ`):**
Unites Weakening, Dependent Substitution, Type Validity, Uniqueness of Types up to
`β`-Conversion, and Subject Reduction for every valid signature `S`. -/
theorem hhp93_lambda_pi_metatheory {S : Sig} (hS : ValidSig S) :
    (∀ {Γ : Ctx} {M : Obj} {A B : Fam},
      HasType S Γ M B → HasKind S Γ A .type → HasType S (A :: Γ) (shiftObj M) (shiftFam B)) ∧
    (∀ {Γ : Ctx} {A B : Fam} {M N : Obj},
      HasType S (A :: Γ) M B → HasType S Γ N A →
      HasType S Γ (substObj0 M N) (substFam0 B N)) ∧
    (∀ {Γ : Ctx} {M : Obj} {A : Fam},
      HasType S Γ M A → HasKind S Γ A .type) ∧
    (∀ {Γ : Ctx} {M : Obj} {A₁ A₂ : Fam},
      HasType S Γ M A₁ → HasType S Γ M A₂ → FamConv A₁ A₂) ∧
    (∀ {Γ : Ctx} {M M' : Obj} {A : Fam},
      HasType S Γ M A → ObjSteps M M' → HasType S Γ M' A) :=
  ⟨fun hM hA => hhp93_weakening hS hM hA,
   fun hM hN => hhp93_subst hS hM hN,
   fun hM => hhp93_type_valid hS hM,
   fun h₁ h₂ => hhp93_type_unique h₁ h₂,
   fun hM hsteps => hhp93_subject_reduction_steps hS hM hsteps⟩

/-! ### 6. Canonical `LF`: `β`-Normal, `η`-Long Stratified Syntax -/

mutual
  /-- Canonical (`β`-normal, `η`-long) objects of Canonical `LF` (Watkins et al. 2002 /
  Harper & Licata 2007). Abstractions are unannotated and checked against `Π`-types;
  atomic terms are checked only at base family types. -/
  inductive CanObj : Type where
    -- Canonical `λ`-abstraction (checked against `CanFam.piF`).
    | lam (body : CanObj) : CanObj
    -- Atomic (neutral) term coerced to canonical form at a base family type.
    | atom (r : AtomObj) : CanObj
    deriving DecidableEq, Repr

  /-- Atomic (neutral) objects of Canonical `LF`: a variable or constant head applied to a
  spine of canonical arguments, structurally excluding all `β`-redexes. -/
  inductive AtomObj : Type where
    -- Bound object variable (de Bruijn index).
    | var (k : Nat) : AtomObj
    -- Object constant declared in a canonical signature.
    | constO (c : Nat) : AtomObj
    -- Spine application `fn arg` with an atomic head and canonical argument.
    | app (fn : AtomObj) (arg : CanObj) : AtomObj
    deriving DecidableEq, Repr
end

/-- Atomic type families `a N₁ ... N_m` of Canonical `LF`. -/
inductive AtomFam : Type where
  -- Base type-family constant `a`.
  | constF (a : Nat) : AtomFam
  -- Family-level spine application `P N`.
  | appF (fam : AtomFam) (arg : CanObj) : AtomFam
  deriving DecidableEq, Repr

/-- Canonical type families of Canonical `LF`: either a base atomic family or a dependent
function type `Πx : A. B`. -/
inductive CanFam : Type where
  -- Base atomic type family `P`.
  | base (p : AtomFam) : CanFam
  -- Dependent function type `Πx : dom. cod`.
  | piF (dom cod : CanFam) : CanFam
  deriving DecidableEq, Repr

/-- Canonical kinds of Canonical `LF`: `Type` or `Πx : A. K`. -/
inductive CanKind : Type where
  -- Base kind `Type`.
  | type : CanKind
  -- Dependent kind product `Πx : dom. cod`.
  | piK (dom : CanFam) (cod : CanKind) : CanKind
  deriving DecidableEq, Repr

/-- A Canonical `LF` signature assigning canonical kinds to family constants and canonical
types to object constants. -/
structure CanSig : Type where
  -- Canonical kind of each type-family constant.
  famKind : Nat → Option CanKind
  -- Canonical type of each object constant.
  objType : Nat → Option CanFam

/-- Canonical typing context: list of canonical types where index `0` is innermost. -/
abbrev CanCtx : Type := List CanFam

mutual
  /-- Structural AST size of a canonical object (used for termination of hereditary
  substitution). -/
  def canObjSize : CanObj → Nat
    | .lam body => canObjSize body + 1
    | .atom r => atomObjSize r + 1

  /-- Structural AST size of an atomic object. -/
  def atomObjSize : AtomObj → Nat
    | .var _ => 1
    | .constO _ => 1
    | .app fn arg => atomObjSize fn + canObjSize arg + 1
end

mutual
  /-- Capture-avoiding renaming on canonical objects. -/
  def renCanObj (ρ : Ren) : CanObj → CanObj
    | .lam body => .lam (renCanObj (liftRen ρ) body)
    | .atom r => .atom (renAtomObj ρ r)

  /-- Capture-avoiding renaming on atomic objects. -/
  def renAtomObj (ρ : Ren) : AtomObj → AtomObj
    | .var k => .var (ρ k)
    | .constO c => .constO c
    | .app fn arg => .app (renAtomObj ρ fn) (renCanObj ρ arg)
end

/-- Capture-avoiding renaming on atomic type families. -/
def renAtomFam (ρ : Ren) : AtomFam → AtomFam
  | .constF a => .constF a
  | .appF P M => .appF (renAtomFam ρ P) (renCanObj ρ M)

/-- Capture-avoiding renaming on canonical type families. -/
def renCanFam (ρ : Ren) : CanFam → CanFam
  | .base P => .base (renAtomFam ρ P)
  | .piF A B => .piF (renCanFam ρ A) (renCanFam (liftRen ρ) B)

/-- Capture-avoiding renaming on canonical kinds. -/
def renCanKind (ρ : Ren) : CanKind → CanKind
  | .type => .type
  | .piK A K => .piK (renCanFam ρ A) (renCanKind (liftRen ρ) K)

/-- Shift all free de Bruijn variables in a canonical object up by `1`. -/
abbrev shiftCanObj : CanObj → CanObj := renCanObj Nat.succ

/-- Shift all free de Bruijn variables in a canonical type family up by `1`. -/
abbrev shiftCanFam : CanFam → CanFam := renCanFam Nat.succ

/-- Look up variable `k` in a canonical context `Γ`, shifting its type into `Γ`'s scope. -/
def canCtxLookup : CanCtx → Nat → Option CanFam
  | [], _ => none
  | A :: _, 0 => some (shiftCanFam A)
  | _ :: Γ, k + 1 => (canCtxLookup Γ k).map shiftCanFam

mutual
  /-- Extensionality of canonical object renaming. -/
  theorem renCanObj_ext {ρ₁ ρ₂ : Ren} (h : ∀ n, ρ₁ n = ρ₂ n) :
      ∀ N : CanObj, renCanObj ρ₁ N = renCanObj ρ₂ N
    | .lam body => congrArg CanObj.lam (renCanObj_ext (liftRen_ext h) body)
    | .atom r => congrArg CanObj.atom (renAtomObj_ext h r)

  /-- Extensionality of atomic object renaming. -/
  theorem renAtomObj_ext {ρ₁ ρ₂ : Ren} (h : ∀ n, ρ₁ n = ρ₂ n) :
      ∀ R : AtomObj, renAtomObj ρ₁ R = renAtomObj ρ₂ R
    | .var k => congrArg AtomObj.var (h k)
    | .constO _ => rfl
    | .app fn arg => by
        simp only [renAtomObj, renAtomObj_ext h fn, renCanObj_ext h arg]
end

mutual
  /-- Identity renaming leaves every canonical object unchanged. -/
  theorem renCanObj_id : ∀ N : CanObj, renCanObj id N = N
    | .lam body => by simp only [renCanObj, liftRen_id, renCanObj_id body]
    | .atom r => by simp only [renCanObj, renAtomObj_id r]

  /-- Identity renaming leaves every atomic object unchanged. -/
  theorem renAtomObj_id : ∀ R : AtomObj, renAtomObj id R = R
    | .var _ => rfl
    | .constO _ => rfl
    | .app fn arg => by simp only [renAtomObj, renAtomObj_id fn, renCanObj_id arg]
end

/-- Identity renaming leaves every atomic type family unchanged. -/
theorem renAtomFam_id : ∀ P : AtomFam, renAtomFam id P = P
  | .constF _ => rfl
  | .appF P M => by simp only [renAtomFam, renAtomFam_id P, renCanObj_id M]

/-- Identity renaming leaves every canonical type family unchanged. -/
theorem renCanFam_id : ∀ A : CanFam, renCanFam id A = A
  | .base P => by simp only [renCanFam, renAtomFam_id P]
  | .piF A B => by simp only [renCanFam, liftRen_id, renCanFam_id A, renCanFam_id B]

mutual
  /-- All free de Bruijn variables in canonical object `N` are `< n`. -/
  def ScopedCanObj (n : Nat) : CanObj → Prop
    | .lam body => ScopedCanObj (n + 1) body
    | .atom r => ScopedAtomObj n r

  /-- All free de Bruijn variables in atomic object `R` are `< n`. -/
  def ScopedAtomObj (n : Nat) : AtomObj → Prop
    | .var k => k < n
    | .constO _ => True
    | .app fn arg => ScopedAtomObj n fn ∧ ScopedCanObj n arg
end

/-- All free de Bruijn variables in atomic type family `P` are `< n`. -/
def ScopedAtomFam (n : Nat) : AtomFam → Prop
  | .constF _ => True
  | .appF P M => ScopedAtomFam n P ∧ ScopedCanObj n M

/-- All free de Bruijn variables in canonical type family `A` are `< n`. -/
def ScopedCanFam (n : Nat) : CanFam → Prop
  | .base P => ScopedAtomFam n P
  | .piF A B => ScopedCanFam n A ∧ ScopedCanFam (n + 1) B

mutual
  /-- Renamings agreeing on `{0, ..., n-1}` agree on every `n`-scoped canonical object. -/
  theorem renCanObj_eq_of_scoped {n : Nat} {ρ₁ ρ₂ : Ren} (h : ∀ k < n, ρ₁ k = ρ₂ k) :
      ∀ {N : CanObj}, ScopedCanObj n N → renCanObj ρ₁ N = renCanObj ρ₂ N
    | .lam body, hbody => by
        refine congrArg CanObj.lam (renCanObj_eq_of_scoped (fun k hk => ?_) hbody)
        cases k with
        | zero => rfl
        | succ j => exact congrArg Nat.succ (h j (Nat.lt_of_succ_lt_succ hk))
    | .atom r, hr => congrArg CanObj.atom (renAtomObj_eq_of_scoped h hr)

  /-- Renamings agreeing on `{0, ..., n-1}` agree on every `n`-scoped atomic object. -/
  theorem renAtomObj_eq_of_scoped {n : Nat} {ρ₁ ρ₂ : Ren} (h : ∀ k < n, ρ₁ k = ρ₂ k) :
      ∀ {R : AtomObj}, ScopedAtomObj n R → renAtomObj ρ₁ R = renAtomObj ρ₂ R
    | .var k, hk => congrArg AtomObj.var (h k hk)
    | .constO _, _ => rfl
    | .app fn arg, ⟨hfn, harg⟩ => by
        simp only [renAtomObj, renAtomObj_eq_of_scoped h hfn, renCanObj_eq_of_scoped h harg]
end

/-- Every closed (`0`-scoped) canonical object is invariant under arbitrary renaming. -/
theorem renCanObj_of_scoped_zero {N : CanObj} (hN : ScopedCanObj 0 N) (ρ : Ren) :
    renCanObj ρ N = N := by
  calc renCanObj ρ N = renCanObj id N :=
        renCanObj_eq_of_scoped (fun _ hk => absurd hk (Nat.not_lt_zero _)) hN
    _ = N := renCanObj_id N

/-- Every closed (`0`-scoped) atomic type family is invariant under arbitrary renaming. -/
theorem renAtomFam_of_scoped_zero {P : AtomFam} (hP : ScopedAtomFam 0 P) (ρ : Ren) :
    renAtomFam ρ P = P := by
  induction P with
  | constF _ => rfl
  | appF P M ih =>
      simp only [renAtomFam, ih hP.1, renCanObj_of_scoped_zero hP.2 ρ]

/-- Every closed (`0`-scoped) canonical type family is invariant under arbitrary renaming. -/
theorem renCanFam_of_scoped_zero {A : CanFam} (hA : ScopedCanFam 0 A) (ρ : Ren) :
    renCanFam ρ A = A := by
  have aux : ∀ {n : Nat} {ρ₁ ρ₂ : Ren}, (∀ k < n, ρ₁ k = ρ₂ k) →
      ∀ {F : CanFam}, ScopedCanFam n F → renCanFam ρ₁ F = renCanFam ρ₂ F := by
    intro n ρ₁ ρ₂ h F
    induction F generalizing n ρ₁ ρ₂ with
    | base P =>
        intro hP
        have hPeq : ∀ {Q : AtomFam}, ScopedAtomFam n Q → renAtomFam ρ₁ Q = renAtomFam ρ₂ Q := by
          intro Q
          induction Q with
          | constF _ => intro _; rfl
          | appF Q M ihQ =>
              intro ⟨hQ, hM⟩
              simp only [renAtomFam, ihQ hQ, renCanObj_eq_of_scoped h hM]
        exact congrArg CanFam.base (hPeq hP)
    | piF A B ihA ihB =>
        intro ⟨hA, hB⟩
        simp only [renCanFam, ihA h hA]
        congr 1
        refine ihB (fun k hk => ?_) hB
        cases k with
        | zero => rfl
        | succ j => exact congrArg Nat.succ (h j (Nat.lt_of_succ_lt_succ hk))
  calc renCanFam ρ A = renCanFam id A :=
        aux (fun _ hk => absurd hk (Nat.not_lt_zero _)) hA
    _ = A := renCanFam_id A

/-! ### 7. Simple-Type Erasure and Structurally Terminating Hereditary Substitution -/

/-- Simple-type skeleton obtained by erasing object dependencies from canonical `LF` types,
providing the well-founded structural measure for hereditary substitution. -/
inductive SimpleTy : Type where
  -- Erased base family type.
  | base : SimpleTy
  -- Erased function type `dom → cod`.
  | arr (dom cod : SimpleTy) : SimpleTy
  deriving DecidableEq, Repr

/-- Structural size of a simple type (strictly decreasing on both domain and codomain). -/
def SimpleTy.size : SimpleTy → Nat
  | .base => 1
  | .arr α β => α.size + β.size + 1

/-- Every simple type has strictly positive size. -/
theorem SimpleTy.size_pos : ∀ α : SimpleTy, 0 < α.size
  | .base => Nat.zero_lt_one
  | .arr _ _ => Nat.zero_lt_succ _

/-- Erase object dependencies from a canonical type family to its simple-type skeleton. -/
def eraseCanFam : CanFam → SimpleTy
  | .base _ => .base
  | .piF A B => .arr (eraseCanFam A) (eraseCanFam B)

/-- Renaming a canonical type family preserves its simple-type erasure. -/
theorem eraseCanFam_ren (ρ : Ren) : ∀ A : CanFam, eraseCanFam (renCanFam ρ A) = eraseCanFam A
  | .base _ => rfl
  | .piF A B => by simp only [renCanFam, eraseCanFam, eraseCanFam_ren ρ A,
      eraseCanFam_ren (liftRen ρ) B]

mutual
  /-- Structurally terminating hereditary substitution on canonical objects: substitutes
  `N₀` (of simple type `α`) for de Bruijn variable `k`, normalizing any newly created
  `β`-redexes on the fly by recursion on strictly smaller simple types. -/
  def hsubstCan (α : SimpleTy) (N₀ : CanObj) (k : Nat) : CanObj → Option CanObj
    | .lam body =>
        match hsubstCan α (shiftCanObj N₀) (k + 1) body with
        | some body' => some (.lam body')
        | none => none
    | .atom r =>
        match hsubstAtom α N₀ k r with
        | some (.inl r') => some (.atom r')
        | some (.inr (n', _)) => some n'
        | none => none
  termination_by M => (α.size, canObjSize M)
  decreasing_by
    all_goals (simp [canObjSize]; try omega)

  /-- Structurally terminating hereditary substitution on atomic objects: returns either an
  atomic term (when the head variable is not `k`) or a canonical term paired with its
  remaining simple type (when the head variable `k` is replaced by `N₀` and hereditarily
  reduced against its spine). -/
  def hsubstAtom (α : SimpleTy) (N₀ : CanObj) (k : Nat) :
      AtomObj → Option (Sum AtomObj (CanObj × SimpleTy))
    | .var j =>
        if j < k then some (.inl (.var j))
        else if j == k then some (.inr (N₀, α))
        else some (.inl (.var (j - 1)))
    | .constO c => some (.inl (.constO c))
    | .app fn arg =>
        match hsubstAtom α N₀ k fn, hsubstCan α N₀ k arg with
        | some (.inl fn'), some arg' => some (.inl (.app fn' arg'))
        | some (.inr (.lam body, .arr β γ)), some arg' =>
            if _hβ : β.size < α.size then
              match hsubstCan β arg' 0 body with
              | some res => some (.inr (res, γ))
              | none => none
            else none
        | _, _ => none
  termination_by R => (α.size, atomObjSize R)
  decreasing_by
    all_goals (simp [atomObjSize]; try omega)
end

/-- The residual simple type returned by `hsubstAtom` never exceeds `α.size`, certifying
that the termination guard `β.size < α.size` holds on every reachable hereditary
`β`-reduction. -/
theorem hsubstAtom_ty_size_le (α : SimpleTy) (N₀ : CanObj) (k : Nat) :
    ∀ (R : AtomObj) (N' : CanObj) (τ : SimpleTy),
      hsubstAtom α N₀ k R = some (.inr (N', τ)) → τ.size ≤ α.size
  | .var j, N', τ, h => by
      simp only [hsubstAtom] at h
      split at h
      · cases h
      · split at h
        · injection h with h1
          injection h1 with h2
          injection h2 with _ hτ
          subst hτ
          exact Nat.le_refl _
        · cases h
  | .constO _, _, _, h => by simp [hsubstAtom] at h
  | .app fn arg, N', τ, h => by
      simp only [hsubstAtom] at h
      cases hfn : hsubstAtom α N₀ k fn with
      | none => simp [hfn] at h
      | some v =>
          cases v with
          | inl fn' =>
              cases harg : hsubstCan α N₀ k arg <;> simp [hfn, harg] at h
          | inr p =>
              rcases p with ⟨n₁, σ⟩
              cases n₁ with
              | atom _ =>
                  cases harg : hsubstCan α N₀ k arg <;> simp [hfn, harg] at h
              | lam body =>
                  cases σ with
                  | base =>
                      cases harg : hsubstCan α N₀ k arg <;> simp [hfn, harg] at h
                  | arr β γ =>
                      have hle := hsubstAtom_ty_size_le α N₀ k fn (.lam body) (.arr β γ) hfn
                      cases harg : hsubstCan α N₀ k arg with
                      | none => simp [hfn, harg] at h
                      | some arg' =>
                          simp only [hfn, harg] at h
                          split at h
                          · cases hres : hsubstCan β arg' 0 body with
                            | none => simp [hres] at h
                            | some res =>
                                simp only [hres, Option.some.injEq, Sum.inr.injEq,
                                  Prod.mk.injEq] at h
                                rcases h with ⟨_, rfl⟩
                                simp only [SimpleTy.size] at hle
                                omega
                          · cases h

/-- Hereditary substitution on atomic type families. -/
def hsubstAtomFam (α : SimpleTy) (N₀ : CanObj) (k : Nat) : AtomFam → Option AtomFam
  | .constF a => some (.constF a)
  | .appF P M =>
      match hsubstAtomFam α N₀ k P, hsubstCan α N₀ k M with
      | some P', some M' => some (.appF P' M')
      | _, _ => none

/-- Hereditary substitution on canonical type families. -/
def hsubstCanFam (α : SimpleTy) (N₀ : CanObj) (k : Nat) : CanFam → Option CanFam
  | .base P => (hsubstAtomFam α N₀ k P).map CanFam.base
  | .piF A B =>
      match hsubstCanFam α N₀ k A, hsubstCanFam α (shiftCanObj N₀) (k + 1) B with
      | some A', some B' => some (.piF A' B')
      | _, _ => none

/-- Hereditary substitution on canonical kinds. -/
def hsubstCanKind (α : SimpleTy) (N₀ : CanObj) (k : Nat) : CanKind → Option CanKind
  | .type => some .type
  | .piK A K =>
      match hsubstCanFam α N₀ k A, hsubstCanKind α (shiftCanObj N₀) (k + 1) K with
      | some A', some K' => some (.piK A' K')
      | _, _ => none

/-- Hereditary substitution preserves simple-type erasure of canonical type families. -/
theorem eraseCanFam_hsubst {α : SimpleTy} {N₀ : CanObj} {k : Nat} {A A' : CanFam}
    (h : hsubstCanFam α N₀ k A = some A') : eraseCanFam A' = eraseCanFam A := by
  induction A generalizing N₀ k A' with
  | base P =>
      simp only [hsubstCanFam, Option.map_eq_some_iff] at h
      rcases h with ⟨P', _, rfl⟩
      rfl
  | piF A B ihA ihB =>
      simp only [hsubstCanFam] at h
      cases hA : hsubstCanFam α N₀ k A with
      | none => simp [hA] at h
      | some A₁ =>
          cases hB : hsubstCanFam α (shiftCanObj N₀) (k + 1) B with
          | none => simp [hA, hB] at h
          | some B₁ =>
              simp only [hA, hB, Option.some.injEq] at h
              subst h
              simp only [eraseCanFam, ihA hA, ihB hB]

mutual
  /-- Hereditary substitution at index `k` fixes every `k`-scoped canonical object. -/
  theorem hsubstCan_of_scoped {α : SimpleTy} {N₀ : CanObj} {k : Nat} :
      ∀ {M : CanObj}, ScopedCanObj k M → hsubstCan α N₀ k M = some M
    | .lam body, hbody => by
        have hbody' : ScopedCanObj (k + 1) body := hbody
        rw [hsubstCan, hsubstCan_of_scoped hbody']
    | .atom r, hr => by
        rw [hsubstCan, hsubstAtom_of_scoped hr]

  /-- Hereditary substitution at index `k` fixes every `k`-scoped atomic object as `.inl R`. -/
  theorem hsubstAtom_of_scoped {α : SimpleTy} {N₀ : CanObj} {k : Nat} :
      ∀ {R : AtomObj}, ScopedAtomObj k R → hsubstAtom α N₀ k R = some (.inl R)
    | .var j, hj => by
        have hlt : j < k := hj
        simp only [hsubstAtom, hlt, ↓reduceIte]
    | .constO _, _ => by
        simp only [hsubstAtom]
    | .app fn arg, ⟨hfn, harg⟩ => by
        rw [hsubstAtom, hsubstAtom_of_scoped hfn, hsubstCan_of_scoped harg]
end

/-- Hereditary substitution at index `k` fixes every `k`-scoped atomic type family. -/
theorem hsubstAtomFam_of_scoped {α : SimpleTy} {N₀ : CanObj} {k : Nat} :
    ∀ {P : AtomFam}, ScopedAtomFam k P → hsubstAtomFam α N₀ k P = some P
  | .constF _, _ => rfl
  | .appF P M, ⟨hP, hM⟩ => by
      simp only [hsubstAtomFam, hsubstAtomFam_of_scoped hP, hsubstCan_of_scoped hM]

/-- Hereditary substitution at index `k` fixes every `k`-scoped canonical type family. -/
theorem hsubstCanFam_of_scoped {α : SimpleTy} {N₀ : CanObj} {k : Nat} :
    ∀ {A : CanFam}, ScopedCanFam k A → hsubstCanFam α N₀ k A = some A
  | .base P, hP => by
      simp only [hsubstCanFam, hsubstAtomFam_of_scoped hP, Option.map_some]
  | .piF A B, ⟨hA, hB⟩ => by
      simp only [hsubstCanFam, hsubstCanFam_of_scoped hA, hsubstCanFam_of_scoped hB]

/-! ### 8. Embedding into Raw `λΠ` Objects: `β`-Normality & Hereditary Substitution Soundness -/

mutual
  /-- Erase a canonical object to a raw `λΠ` object (using dummy annotation `constF 0` on
  `λ`-binders) to connect canonical forms directly to `ObjStep` and `ObjConv`. -/
  def eraseCanObjToObj : CanObj → Obj
    | .lam body => .lam (.constF 0) (eraseCanObjToObj body)
    | .atom r => eraseAtomObjToObj r

  /-- Erase an atomic object to a raw `λΠ` object. -/
  def eraseAtomObjToObj : AtomObj → Obj
    | .var k => .var k
    | .constO c => .constO c
    | .app fn arg => .app (eraseAtomObjToObj fn) (eraseCanObjToObj arg)
end

/-- No erased atomic object is a `λ`-abstraction. -/
theorem eraseAtomObjToObj_ne_lam (R : AtomObj) (A : Fam) (M : Obj) :
    eraseAtomObjToObj R ≠ .lam A M := by
  cases R <;> intro h <;> cases h

mutual
  /-- Every canonical object erases to a `β`-normal raw `λΠ` object. -/
  theorem isBetaNormalObj_eraseCanObj : ∀ N : CanObj, IsBetaNormalObj (eraseCanObjToObj N)
    | .lam body => by
        intro M' hstep
        cases hstep with
        | lamTy _ hA => cases hA
        | lamBody _ hM => exact isBetaNormalObj_eraseCanObj body _ hM
    | .atom r => isBetaNormalObj_eraseAtomObj r

  /-- Every atomic object erases to a `β`-normal raw `λΠ` object. -/
  theorem isBetaNormalObj_eraseAtomObj : ∀ R : AtomObj, IsBetaNormalObj (eraseAtomObjToObj R)
    | .var _ => fun _ h => by cases h
    | .constO _ => fun _ h => by cases h
    | .app fn arg => by
        intro M' hstep
        have aux : ∀ {T T' : Obj}, ObjStep T T' →
            T = .app (eraseAtomObjToObj fn) (eraseCanObjToObj arg) → False := by
          intro T T' hs hEq
          cases hs with
          | beta A M _ =>
              injection hEq with hL _
              exact eraseAtomObjToObj_ne_lam fn A M hL.symm
          | lamTy _ _ => cases hEq
          | lamBody _ _ => cases hEq
          | appL _ hfn =>
              injection hEq with hL _
              rw [hL] at hfn
              exact isBetaNormalObj_eraseAtomObj fn _ hfn
          | appR _ harg =>
              injection hEq with _ hR
              rw [hR] at harg
              exact isBetaNormalObj_eraseCanObj arg _ harg
        exact aux hstep rfl
end

/-- Single-variable raw substitution at arbitrary de Bruijn depth `k`. -/
def substAt (N₀ : Obj) (k : Nat) : Subst :=
  fun j => if j < k then .var j else if j == k then N₀ else .var (j - 1)

/-- Lifting `substAt N₀ k` under one binder equals `substAt (shiftObj N₀) (k + 1)`. -/
theorem liftSubst_substAt (N₀ : Obj) (k : Nat) :
    ∀ j, liftSubst (substAt N₀ k) j = substAt (shiftObj N₀) (k + 1) j
  | 0 => rfl
  | j + 1 => by
      simp only [liftSubst, substAt]
      by_cases hlt : j < k
      · have hlt' : j + 1 < k + 1 := Nat.succ_lt_succ hlt
        simp [hlt, hlt', shiftObj, renObj]
      · by_cases heq : j = k
        · subst heq
          simp [hlt]
        · have hne : (j == k) = false := beq_false_of_ne heq
          have hne' : (j + 1 == k + 1) = false := beq_false_of_ne (by omega)
          have hlt' : ¬ (j + 1 < k + 1) := by omega
          simp only [hlt, hne, hlt', hne', ↓reduceIte, shiftObj, Nat.add_sub_cancel]
          change Obj.var (j - 1 + 1) = Obj.var j
          congr 1
          omega

/-- `substAt N₀ 0` is definitionally identical to `subst0 N₀`. -/
theorem substAt_zero (N₀ : Obj) : ∀ j, substAt N₀ 0 j = subst0 N₀ j
  | 0 => rfl
  | _ + 1 => rfl

mutual
  /-- Renaming commutes with erasing canonical objects. -/
  theorem eraseCanObjToObj_ren (ρ : Ren) :
      ∀ N : CanObj, eraseCanObjToObj (renCanObj ρ N) = renObj ρ (eraseCanObjToObj N)
    | .lam body => by
        simp only [renCanObj, eraseCanObjToObj, renObj, renFam,
          eraseCanObjToObj_ren (liftRen ρ) body]
    | .atom r => eraseAtomObjToObj_ren ρ r

  /-- Renaming commutes with erasing atomic objects. -/
  theorem eraseAtomObjToObj_ren (ρ : Ren) :
      ∀ R : AtomObj, eraseAtomObjToObj (renAtomObj ρ R) = renObj ρ (eraseAtomObjToObj R)
    | .var _ => rfl
    | .constO _ => rfl
    | .app fn arg => by
        simp only [renAtomObj, eraseAtomObjToObj, renObj,
          eraseAtomObjToObj_ren ρ fn, eraseCanObjToObj_ren ρ arg]
end

/-- Congruence of object `β`-conversion under `lam` in the body. -/
theorem objConv_lamBody (A : Fam) {M₁ M₂ : Obj} (h : ObjConv M₁ M₂) :
    ObjConv (.lam A M₁) (.lam A M₂) := by
  rcases objConv_iff_joinable.mp h with ⟨P, h₁, h₂⟩
  exact objConv_iff_joinable.mpr ⟨.lam A P, objSteps_lamBody A h₁, objSteps_lamBody A h₂⟩

/-- Congruence of object `β`-conversion under `app` in both positions. -/
theorem objConv_app {M₁ M₂ N₁ N₂ : Obj} (hM : ObjConv M₁ M₂) (hN : ObjConv N₁ N₂) :
    ObjConv (.app M₁ N₁) (.app M₂ N₂) := by
  rcases objConv_iff_joinable.mp hM with ⟨P, hM₁, hM₂⟩
  rcases objConv_iff_joinable.mp hN with ⟨Q, hN₁, hN₂⟩
  exact objConv_iff_joinable.mpr ⟨.app P Q, objSteps_app hM₁ hN₁, objSteps_app hM₂ hN₂⟩

/-- Multi-step object reduction is stable under single-variable substitution in the argument. -/
theorem objSteps_subst0_arg (M : Obj) {N₁ N₂ : Obj} (hN : ObjSteps N₁ N₂) :
    ObjSteps (substObj0 M N₁) (substObj0 M N₂) := by
  have hp := objSteps_iff_parSteps.mp hN
  clear hN
  apply objSteps_iff_parSteps.mpr
  induction hp with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (objPar_subst0 (objPar_refl M) hstep)

/-- Object `β`-conversion is stable under single-variable substitution in the argument. -/
theorem objConv_subst0_arg (M : Obj) {N₁ N₂ : Obj} (hN : ObjConv N₁ N₂) :
    ObjConv (substObj0 M N₁) (substObj0 M N₂) := by
  rcases objConv_iff_joinable.mp hN with ⟨Q, hN₁, hN₂⟩
  exact objConv_iff_joinable.mpr
    ⟨substObj0 M Q, objSteps_subst0_arg M hN₁, objSteps_subst0_arg M hN₂⟩

mutual
  /-- **Hereditary Substitution `β`-Soundness (Canonical Objects):**
  Whenever `hsubstCan α N₀ k M = some M'`, substituting `erase N₀` at depth `k` into
  `erase M` is `β`-convertible to `erase M'`. -/
  theorem hsubstCan_sound_beta_at (α : SimpleTy) (N₀ : CanObj) (k : Nat) :
      ∀ (M M' : CanObj), hsubstCan α N₀ k M = some M' →
        ObjConv (substObj (substAt (eraseCanObjToObj N₀) k) (eraseCanObjToObj M))
          (eraseCanObjToObj M')
    | .lam body, M', h => by
        simp only [hsubstCan] at h
        cases hb : hsubstCan α (shiftCanObj N₀) (k + 1) body with
        | none => simp [hb] at h
        | some body' =>
            simp only [hb, Option.some.injEq] at h
            subst h
            have ih := hsubstCan_sound_beta_at α (shiftCanObj N₀) (k + 1) body body' hb
            rw [eraseCanObjToObj_ren] at ih
            simp only [eraseCanObjToObj, substObj, substFam]
            rw [substObj_ext (liftSubst_substAt (eraseCanObjToObj N₀) k) (eraseCanObjToObj body)]
            exact objConv_lamBody (.constF 0) ih
    | .atom r, M', h => by
        simp only [hsubstCan] at h
        cases hr : hsubstAtom α N₀ k r with
        | none => simp [hr] at h
        | some v =>
            cases v with
            | inl r' =>
                simp only [hr, Option.some.injEq] at h
                subst h
                exact hsubstAtom_sound_beta_inl α N₀ k r r' hr
            | inr p =>
                rcases p with ⟨n', τ⟩
                simp only [hr, Option.some.injEq] at h
                subst h
                exact hsubstAtom_sound_beta_inr α N₀ k r n' τ hr
  termination_by M _ _ => (α.size, canObjSize M)
  decreasing_by
    all_goals (simp [canObjSize]; try omega)

  /-- Hereditary substitution `β`-soundness on atomic objects returning an atomic result. -/
  theorem hsubstAtom_sound_beta_inl (α : SimpleTy) (N₀ : CanObj) (k : Nat) :
      ∀ (R R' : AtomObj), hsubstAtom α N₀ k R = some (.inl R') →
        ObjConv (substObj (substAt (eraseCanObjToObj N₀) k) (eraseAtomObjToObj R))
          (eraseAtomObjToObj R')
    | .var j, R', h => by
        simp only [hsubstAtom] at h
        simp only [eraseAtomObjToObj, substObj, substAt]
        split at h
        · rename_i hlt
          injection h with h1
          injection h1 with h2
          subst h2
          simp [hlt, eraseAtomObjToObj]
          exact .refl _
        · rename_i hnotlt
          split at h
          · cases h
          · rename_i hne
            injection h with h1
            injection h1 with h2
            subst h2
            simp [hnotlt, hne, eraseAtomObjToObj]
            exact .refl _
    | .constO c, R', h => by
        simp only [hsubstAtom, Option.some.injEq, Sum.inl.injEq] at h
        subst h
        exact .refl _
    | .app fn arg, R', h => by
        simp only [hsubstAtom] at h
        cases hfn : hsubstAtom α N₀ k fn with
        | none => simp [hfn] at h
        | some v =>
            cases v with
            | inl fn' =>
                cases harg : hsubstCan α N₀ k arg with
                | none => simp [hfn, harg] at h
                | some arg' =>
                    simp only [hfn, harg, Option.some.injEq, Sum.inl.injEq] at h
                    subst h
                    exact objConv_app (hsubstAtom_sound_beta_inl α N₀ k fn fn' hfn)
                      (hsubstCan_sound_beta_at α N₀ k arg arg' harg)
            | inr p =>
                rcases p with ⟨n₁, σ⟩
                cases n₁ with
                | atom _ =>
                    cases harg : hsubstCan α N₀ k arg <;> simp [hfn, harg] at h
                | lam body =>
                    cases σ with
                    | base =>
                        cases harg : hsubstCan α N₀ k arg <;> simp [hfn, harg] at h
                    | arr β γ =>
                        cases harg : hsubstCan α N₀ k arg with
                        | none => simp [hfn, harg] at h
                        | some arg' =>
                            simp only [hfn, harg] at h
                            split at h
                            · cases hres : hsubstCan β arg' 0 body <;> simp [hres] at h
                            · cases h
  termination_by R _ _ => (α.size, atomObjSize R)
  decreasing_by
    all_goals (simp [atomObjSize]; try omega)

  /-- Hereditary substitution `β`-soundness on atomic objects returning a reduced canonical
  result. -/
  theorem hsubstAtom_sound_beta_inr (α : SimpleTy) (N₀ : CanObj) (k : Nat) :
      ∀ (R : AtomObj) (N' : CanObj) (τ : SimpleTy),
        hsubstAtom α N₀ k R = some (.inr (N', τ)) →
        ObjConv (substObj (substAt (eraseCanObjToObj N₀) k) (eraseAtomObjToObj R))
          (eraseCanObjToObj N')
    | .var j, N', τ, h => by
        simp only [hsubstAtom] at h
        simp only [eraseAtomObjToObj, substObj, substAt]
        split at h
        · cases h
        · rename_i hnotlt
          split at h
          · rename_i heq
            injection h with h1
            injection h1 with h2
            injection h2 with hN _
            subst hN
            simp [hnotlt, heq]
            exact .refl _
          · cases h
    | .constO _, _, _, h => by simp [hsubstAtom] at h
    | .app fn arg, N', τ, h => by
        simp only [hsubstAtom] at h
        cases hfn : hsubstAtom α N₀ k fn with
        | none => simp [hfn] at h
        | some v =>
            cases v with
            | inl fn' =>
                cases harg : hsubstCan α N₀ k arg <;> simp [hfn, harg] at h
            | inr p =>
                rcases p with ⟨n₁, σ⟩
                cases n₁ with
                | atom _ =>
                    cases harg : hsubstCan α N₀ k arg <;> simp [hfn, harg] at h
                | lam body =>
                    cases σ with
                    | base =>
                        cases harg : hsubstCan α N₀ k arg <;> simp [hfn, harg] at h
                    | arr β γ =>
                        cases harg : hsubstCan α N₀ k arg with
                        | none => simp [hfn, harg] at h
                        | some arg' =>
                            simp only [hfn, harg] at h
                            split at h
                            · rename_i hβ
                              cases hres : hsubstCan β arg' 0 body with
                              | none => simp [hres] at h
                              | some res =>
                                  simp only [hres, Option.some.injEq, Sum.inr.injEq,
                                    Prod.mk.injEq] at h
                                  rcases h with ⟨rfl, _⟩
                                  have ihFn := hsubstAtom_sound_beta_inr α N₀ k fn
                                    (.lam body) (.arr β γ) hfn
                                  have ihArg := hsubstCan_sound_beta_at α N₀ k arg arg' harg
                                  have ihRed := hsubstCan_sound_beta_at β arg' 0 body res hres
                                  rw [substObj_ext (substAt_zero (eraseCanObjToObj arg'))] at ihRed
                                  have hApp : ObjConv
                                      (.app (substObj (substAt (eraseCanObjToObj N₀) k)
                                          (eraseAtomObjToObj fn))
                                        (substObj (substAt (eraseCanObjToObj N₀) k)
                                          (eraseCanObjToObj arg)))
                                      (.app (.lam (.constF 0) (eraseCanObjToObj body))
                                        (eraseCanObjToObj arg')) :=
                                    objConv_app ihFn ihArg
                                  have hBeta : ObjConv
                                      (.app (.lam (.constF 0) (eraseCanObjToObj body))
                                        (eraseCanObjToObj arg'))
                                      (substObj0 (eraseCanObjToObj body)
                                        (eraseCanObjToObj arg')) :=
                                    .rel _ _ (.beta (.constF 0) (eraseCanObjToObj body)
                                      (eraseCanObjToObj arg'))
                                  exact .trans _ _ _ hApp (.trans _ _ _ hBeta ihRed)
                            · cases h
  termination_by R _ _ _ => (α.size, atomObjSize R)
  decreasing_by
    all_goals (simp [atomObjSize]; try omega)
end

/-- Top-level hereditary substitution `β`-soundness: substituting `N₀` for index `0` in
canonical object `M` produces a `β`-normal canonical object `M'` that is `β`-convertible
to the raw single-variable substitution `(erase M)[erase N₀ / 0]`. -/
theorem hsubstCan_sound_beta {α : SimpleTy} {N₀ M M' : CanObj}
    (h : hsubstCan α N₀ 0 M = some M') :
    ObjConv (substObj0 (eraseCanObjToObj M) (eraseCanObjToObj N₀)) (eraseCanObjToObj M') ∧
    IsBetaNormalObj (eraseCanObjToObj M') := by
  have hc := hsubstCan_sound_beta_at α N₀ 0 M M' h
  rw [substObj_ext (substAt_zero (eraseCanObjToObj N₀))] at hc
  exact ⟨hc, isBetaNormalObj_eraseCanObj M'⟩

/-! ### 9. Declarative Canonical `LF` Bidirectional Judgments & Verified Typechecker -/

mutual
  /-- Declarative canonical object checking judgment `Γ ⊢_S N ⇐ A` in Canonical `LF`. -/
  inductive CanCheck (S : CanSig) : CanCtx → CanObj → CanFam → Prop where
    -- Canonical `λ`-abstraction checks against `Πx : A. B` by checking its body in `A :: Γ`.
    | lam {Γ : CanCtx} {N : CanObj} {A B : CanFam} :
        CanCheck S (A :: Γ) N B → CanCheck S Γ (.lam N) (.piF A B)
    -- Atomic term checks at a base family `P` iff it synthesizes exactly `base P` (`η`-long).
    | atom {Γ : CanCtx} {R : AtomObj} {P : AtomFam} :
        CanSynth S Γ R (.base P) → CanCheck S Γ (.atom R) (.base P)

  /-- Declarative atomic object synthesis judgment `Γ ⊢_S R ⇒ A` in Canonical `LF`. -/
  inductive CanSynth (S : CanSig) : CanCtx → AtomObj → CanFam → Prop where
    -- Variable lookup in canonical context `Γ`.
    | var {Γ : CanCtx} {k : Nat} {A : CanFam} :
        canCtxLookup Γ k = some A → CanSynth S Γ (.var k) A
    -- Object constant lookup in canonical signature `S`.
    | constO {Γ : CanCtx} {c : Nat} {A : CanFam} :
        S.objType c = some A → CanSynth S Γ (.constO c) A
    -- Dependent spine application with hereditary substitution into the codomain `B`.
    | app {Γ : CanCtx} {R : AtomObj} {N : CanObj} {A B B' : CanFam} :
        CanSynth S Γ R (.piF A B) → CanCheck S Γ N A →
        hsubstCanFam (eraseCanFam A) N 0 B = some B' →
        CanSynth S Γ (.app R N) B'
end

/-- Declarative atomic type-family kind synthesis `Γ ⊢_S P ⇒ K` in Canonical `LF`. -/
inductive CanAtomHasKind (S : CanSig) : CanCtx → AtomFam → CanKind → Prop where
  -- Base type-family constant lookup in canonical signature `S`.
  | constF {Γ : CanCtx} {a : Nat} {K : CanKind} :
      S.famKind a = some K → CanAtomHasKind S Γ (.constF a) K
  -- Dependent family-level application with hereditary substitution into `K`.
  | appF {Γ : CanCtx} {P : AtomFam} {N : CanObj} {A : CanFam} {K K' : CanKind} :
      CanAtomHasKind S Γ P (.piK A K) → CanCheck S Γ N A →
      hsubstCanKind (eraseCanFam A) N 0 K = some K' →
      CanAtomHasKind S Γ (.appF P N) K'

/-- Declarative canonical type-family well-kindedness `Γ ⊢_S A : Type`. -/
inductive CanHasKind (S : CanSig) : CanCtx → CanFam → Prop where
  -- Atomic type family synthesizing kind `Type`.
  | base {Γ : CanCtx} {P : AtomFam} :
      CanAtomHasKind S Γ P .type → CanHasKind S Γ (.base P)
  -- Dependent function type `Πx : A. B`.
  | piF {Γ : CanCtx} {A B : CanFam} :
      CanHasKind S Γ A → CanHasKind S (A :: Γ) B → CanHasKind S Γ (.piF A B)

/-- Declarative canonical kind validity `Γ ⊢_S K kind`. -/
inductive CanValidKind (S : CanSig) : CanCtx → CanKind → Prop where
  -- Base kind `Type`.
  | type {Γ : CanCtx} : CanValidKind S Γ .type
  -- Dependent kind product `Πx : A. K`.
  | piK {Γ : CanCtx} {A : CanFam} {K : CanKind} :
      CanHasKind S Γ A → CanValidKind S (A :: Γ) K → CanValidKind S Γ (.piK A K)

/-- Declarative canonical context validity `⊢_S Γ`. -/
inductive CanValidCtx (S : CanSig) : CanCtx → Prop where
  -- Empty canonical context.
  | nil : CanValidCtx S []
  -- Extending a valid context by a well-kinded canonical type.
  | cons {Γ : CanCtx} {A : CanFam} :
      CanValidCtx S Γ → CanHasKind S Γ A → CanValidCtx S (A :: Γ)

/-- **Exact Uniqueness of Synthesis in Canonical `LF` (`canSynth_unique`):**
Every atomic object synthesizes at most one canonical type (exact syntactic equality, no
conversion needed). -/
theorem canSynth_unique {S : CanSig} {Γ : CanCtx} :
    ∀ {R : AtomObj} {A₁ A₂ : CanFam}, CanSynth S Γ R A₁ → CanSynth S Γ R A₂ → A₁ = A₂
  | .var _, _, _, .var h₁, .var h₂ => by
      rw [h₁] at h₂
      injection h₂
  | .constO _, _, _, .constO h₁, .constO h₂ => by
      rw [h₁] at h₂
      injection h₂
  | .app _ _, _, _, .app hR₁ _ hsub₁, .app hR₂ _ hsub₂ => by
      have hPi := canSynth_unique hR₁ hR₂
      injection hPi with hAEq hBEq
      subst hAEq
      subst hBEq
      rw [hsub₁] at hsub₂
      injection hsub₂

/-- Exact uniqueness of kind synthesis for atomic type families in Canonical `LF`. -/
theorem canAtomHasKind_unique {S : CanSig} {Γ : CanCtx} :
    ∀ {P : AtomFam} {K₁ K₂ : CanKind},
      CanAtomHasKind S Γ P K₁ → CanAtomHasKind S Γ P K₂ → K₁ = K₂
  | .constF _, _, _, .constF h₁, .constF h₂ => by
      rw [h₁] at h₂
      injection h₂
  | .appF _ _, _, _, .appF hP₁ _ hsub₁, .appF hP₂ _ hsub₂ => by
      have hPi := canAtomHasKind_unique hP₁ hP₂
      injection hPi with hAEq hKEq
      subst hAEq
      subst hKEq
      rw [hsub₁] at hsub₂
      injection hsub₂

mutual
  /-- Verified executable bidirectional typechecker for Canonical `LF` objects: returns
  `true` iff `Γ ⊢_S N ⇐ A`. -/
  def checkCanObj (S : CanSig) (Γ : CanCtx) : CanObj → CanFam → Bool
    | .lam N, .piF A B => checkCanObj S (A :: Γ) N B
    | .atom R, .base P => synthAtomObj S Γ R == some (.base P)
    | _, _ => false

  /-- Verified executable type synthesizer for Canonical `LF` atomic objects: returns
  `some A` iff `Γ ⊢_S R ⇒ A`. -/
  def synthAtomObj (S : CanSig) (Γ : CanCtx) : AtomObj → Option CanFam
    | .var k => canCtxLookup Γ k
    | .constO c => S.objType c
    | .app R N =>
        match synthAtomObj S Γ R with
        | some (.piF A B) =>
            if checkCanObj S Γ N A then
              hsubstCanFam (eraseCanFam A) N 0 B
            else none
        | _ => none
end

/-- Verified executable kind synthesizer for Canonical `LF` atomic type families. -/
def synthAtomFam (S : CanSig) (Γ : CanCtx) : AtomFam → Option CanKind
  | .constF a => S.famKind a
  | .appF P N =>
      match synthAtomFam S Γ P with
      | some (.piK A K) =>
          if checkCanObj S Γ N A then
            hsubstCanKind (eraseCanFam A) N 0 K
          else none
      | _ => none

/-- Verified executable kind checker for Canonical `LF` type families (`Γ ⊢_S A : Type`). -/
def checkCanFam (S : CanSig) (Γ : CanCtx) : CanFam → Bool
  | .base P => synthAtomFam S Γ P == some .type
  | .piF A B => checkCanFam S Γ A && checkCanFam S (A :: Γ) B

/-- Verified executable validity checker for Canonical `LF` kinds. -/
def checkCanKind (S : CanSig) (Γ : CanCtx) : CanKind → Bool
  | .type => true
  | .piK A K => checkCanFam S Γ A && checkCanKind S (A :: Γ) K

/-- Verified executable validity checker for Canonical `LF` contexts. -/
def checkCanCtx (S : CanSig) : CanCtx → Bool
  | [] => true
  | A :: Γ => checkCanCtx S Γ && checkCanFam S Γ A

mutual
  /-- Soundness and completeness of `checkCanObj` with respect to `CanCheck`. -/
  theorem checkCanObj_iff_canCheck (S : CanSig) (Γ : CanCtx) :
      ∀ (N : CanObj) (A : CanFam), checkCanObj S Γ N A = true ↔ CanCheck S Γ N A
    | .lam N, .piF A B => by
        simp only [checkCanObj, checkCanObj_iff_canCheck S (A :: Γ) N B]
        exact ⟨CanCheck.lam, fun h => by cases h; assumption⟩
    | .lam _, .base _ => by
        simp only [checkCanObj, Bool.false_eq_true, false_iff]
        intro h
        cases h
    | .atom R, .base P => by
        simp only [checkCanObj, beq_iff_eq, synthAtomObj_iff_canSynth S Γ R (.base P)]
        exact ⟨CanCheck.atom, fun h => by cases h; assumption⟩
    | .atom _, .piF _ _ => by
        simp only [checkCanObj, Bool.false_eq_true, false_iff]
        intro h
        cases h

  /-- Soundness and completeness of `synthAtomObj` with respect to `CanSynth`. -/
  theorem synthAtomObj_iff_canSynth (S : CanSig) (Γ : CanCtx) :
      ∀ (R : AtomObj) (A : CanFam), synthAtomObj S Γ R = some A ↔ CanSynth S Γ R A
    | .var k, A => by
        simp only [synthAtomObj]
        exact ⟨CanSynth.var, fun h => by cases h; assumption⟩
    | .constO c, A => by
        simp only [synthAtomObj]
        exact ⟨CanSynth.constO, fun h => by cases h; assumption⟩
    | .app R N, C => by
        constructor
        · intro h
          simp only [synthAtomObj] at h
          cases hR : synthAtomObj S Γ R with
          | none => simp [hR] at h
          | some T =>
              cases T with
              | base _ => simp [hR] at h
              | piF A B =>
                  simp only [hR] at h
                  split at h
                  · rename_i hN
                    exact .app ((synthAtomObj_iff_canSynth S Γ R (.piF A B)).mp hR)
                      ((checkCanObj_iff_canCheck S Γ N A).mp hN) h
                  · cases h
        · intro h
          cases h with
          | app hR hN hsub =>
              have hR' := (synthAtomObj_iff_canSynth S Γ R _).mpr hR
              have hN' := (checkCanObj_iff_canCheck S Γ N _).mpr hN
              simp only [synthAtomObj, hR', hN', ↓reduceIte, hsub]
end

/-- Soundness and completeness of `synthAtomFam` with respect to `CanAtomHasKind`. -/
theorem synthAtomFam_iff_canAtomHasKind (S : CanSig) (Γ : CanCtx) :
    ∀ (P : AtomFam) (K : CanKind), synthAtomFam S Γ P = some K ↔ CanAtomHasKind S Γ P K
  | .constF a, K => by
      simp only [synthAtomFam]
      exact ⟨CanAtomHasKind.constF, fun h => by cases h; assumption⟩
  | .appF P N, K' => by
      constructor
      · intro h
        simp only [synthAtomFam] at h
        cases hP : synthAtomFam S Γ P with
        | none => simp [hP] at h
        | some K₀ =>
            cases K₀ with
            | type => simp [hP] at h
            | piK A K =>
                simp only [hP] at h
                split at h
                · rename_i hN
                  exact .appF ((synthAtomFam_iff_canAtomHasKind S Γ P (.piK A K)).mp hP)
                    ((checkCanObj_iff_canCheck S Γ N A).mp hN) h
                · cases h
      · intro h
        cases h with
        | appF hP hN hsub =>
            have hP' := (synthAtomFam_iff_canAtomHasKind S Γ P _).mpr hP
            have hN' := (checkCanObj_iff_canCheck S Γ N _).mpr hN
            simp only [synthAtomFam, hP', hN', ↓reduceIte, hsub]

/-- Soundness and completeness of `checkCanFam` with respect to `CanHasKind`. -/
theorem checkCanFam_iff_canHasKind (S : CanSig) (Γ : CanCtx) :
    ∀ A : CanFam, checkCanFam S Γ A = true ↔ CanHasKind S Γ A
  | .base P => by
      simp only [checkCanFam, beq_iff_eq, synthAtomFam_iff_canAtomHasKind S Γ P .type]
      exact ⟨CanHasKind.base, fun h => by cases h; assumption⟩
  | .piF A B => by
      simp only [checkCanFam, Bool.and_eq_true, checkCanFam_iff_canHasKind S Γ A,
        checkCanFam_iff_canHasKind S (A :: Γ) B]
      exact ⟨fun ⟨hA, hB⟩ => .piF hA hB, fun h => by cases h; exact ⟨by assumption, by assumption⟩⟩

/-- Soundness and completeness of `checkCanKind` with respect to `CanValidKind`. -/
theorem checkCanKind_iff_canValidKind (S : CanSig) (Γ : CanCtx) :
    ∀ K : CanKind, checkCanKind S Γ K = true ↔ CanValidKind S Γ K
  | .type => by
      simp only [checkCanKind, true_iff]
      exact .type
  | .piK A K => by
      simp only [checkCanKind, Bool.and_eq_true, checkCanFam_iff_canHasKind S Γ A,
        checkCanKind_iff_canValidKind S (A :: Γ) K]
      exact ⟨fun ⟨hA, hK⟩ => .piK hA hK, fun h => by cases h; exact ⟨by assumption, by assumption⟩⟩

/-- Soundness and completeness of `checkCanCtx` with respect to `CanValidCtx`. -/
theorem checkCanCtx_iff_canValidCtx (S : CanSig) :
    ∀ Γ : CanCtx, checkCanCtx S Γ = true ↔ CanValidCtx S Γ
  | [] => by
      simp only [checkCanCtx, true_iff]
      exact .nil
  | A :: Γ => by
      simp only [checkCanCtx, Bool.and_eq_true, checkCanCtx_iff_canValidCtx S Γ,
        checkCanFam_iff_canHasKind S Γ A]
      exact ⟨fun ⟨hΓ, hA⟩ => .cons hΓ hA, fun h => by cases h; exact ⟨by assumption, by assumption⟩⟩

/-- Decidability instance for Canonical `LF` proof checking `CanCheck S Γ N A`. -/
def decidableCanCheck (S : CanSig) (Γ : CanCtx) (N : CanObj) (A : CanFam) :
    Decidable (CanCheck S Γ N A) :=
  decidable_of_iff (checkCanObj S Γ N A = true) (checkCanObj_iff_canCheck S Γ N A)

/-- Decidability instance for Canonical `LF` type-family kinding `CanHasKind S Γ A`. -/
def decidableCanHasKind (S : CanSig) (Γ : CanCtx) (A : CanFam) :
    Decidable (CanHasKind S Γ A) :=
  decidable_of_iff (checkCanFam S Γ A = true) (checkCanFam_iff_canHasKind S Γ A)

/-- Decidability instance for Canonical `LF` kind validity `CanValidKind S Γ K`. -/
def decidableCanValidKind (S : CanSig) (Γ : CanCtx) (K : CanKind) :
    Decidable (CanValidKind S Γ K) :=
  decidable_of_iff (checkCanKind S Γ K = true) (checkCanKind_iff_canValidKind S Γ K)

/-- Decidability instance for Canonical `LF` context validity `CanValidCtx S Γ`. -/
def decidableCanValidCtx (S : CanSig) (Γ : CanCtx) :
    Decidable (CanValidCtx S Γ) :=
  decidable_of_iff (checkCanCtx S Γ = true) (checkCanCtx_iff_canValidCtx S Γ)

/-- **Flagship Theorem 2 (Decidable Proof Checking in Canonical `LF` —
`hhp93_canonical_check_decidable`):**
For every Canonical `LF` signature `S`, the bidirectional checkers `checkCanObj`,
`synthAtomObj`, `checkCanFam`, `checkCanKind`, and `checkCanCtx` are sound and complete,
atomic synthesis is strictly unique, hereditary substitution is sound with respect to
`β`-conversion and produces `β`-normal forms, and proof checking `CanCheck S Γ N A` is
decidable. -/
theorem hhp93_canonical_check_decidable (S : CanSig) :
    (∀ Γ N A, checkCanObj S Γ N A = true ↔ CanCheck S Γ N A) ∧
    (∀ Γ R A, synthAtomObj S Γ R = some A ↔ CanSynth S Γ R A) ∧
    (∀ Γ R A₁ A₂, CanSynth S Γ R A₁ → CanSynth S Γ R A₂ → A₁ = A₂) ∧
    (∀ Γ A, checkCanFam S Γ A = true ↔ CanHasKind S Γ A) ∧
    (∀ Γ K, checkCanKind S Γ K = true ↔ CanValidKind S Γ K) ∧
    (∀ Γ, checkCanCtx S Γ = true ↔ CanValidCtx S Γ) ∧
    (∀ Γ N A, Nonempty (Decidable (CanCheck S Γ N A))) ∧
    (∀ α N₀ M M', hsubstCan α N₀ 0 M = some M' →
      ObjConv (substObj0 (eraseCanObjToObj M) (eraseCanObjToObj N₀)) (eraseCanObjToObj M') ∧
      IsBetaNormalObj (eraseCanObjToObj M')) :=
  ⟨checkCanObj_iff_canCheck S,
   synthAtomObj_iff_canSynth S,
   fun _ _ _ _ h₁ h₂ => canSynth_unique h₁ h₂,
   checkCanFam_iff_canHasKind S,
   checkCanKind_iff_canValidKind S,
   checkCanCtx_iff_canValidCtx S,
   fun Γ N A => ⟨decidableCanCheck S Γ N A⟩,
   fun _ _ _ _ h => hsubstCan_sound_beta h⟩

end PNP.HHP93CanonicalFormsAndDecideCore
