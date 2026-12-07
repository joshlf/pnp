/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CH88PureTypeSystemCore

/-!
# General Pure Type System Metatheory & Subject Reduction (Coquand & Huet 1988)

This module proves **Flagship Theorem 1**: the complete structural metatheory of arbitrary
Pure Type Systems (`PTS`) — and in particular all 8 vertices of Barendregt's `λ`-Cube and
Coquand & Huet's Calculus of Constructions (`CoC`, *Information and Computation*
**76**(2–3):95–120, 1988, `doi:10.1016/0890-5401(88)90005-3`):

1. **Context Validity & Free-Variable Scoping (`pts_ctx_valid`, `pts_free_vars_scoped`):**
   - Every derivable typing judgment `Γ ⊢ t : A` lives over a well-formed context
     `ValidCtx spec Γ`.
   - Every free de Bruijn variable occurring in `t` or `A` is strictly bounded by `Γ.length`.
2. **Generation / Inversion Lemmas (`pts_inv_sort`, `pts_inv_var`, `pts_inv_pi`, `pts_inv_lam`,
   `pts_inv_app`):**
   - Exact structural inversion of `HasType spec Γ t T` for every term constructor (`sort`,
     `var`, `pi`, `lam`, `app`), up to `β`-conversion.
3. **Thinning / Weakening (`pts_renaming`, `pts_start`, `pts_weakening`):**
   - Well-typed simultaneous renamings (`RenOK Δ ρ Γ`) preserve typing derivations across
     arbitrary valid target contexts `Δ`, yielding Barendregt's Start rule (`pts_start`),
     single-step Weakening (`pts_weakening`), and general thinning.
4. **Dependent Substitution Lemma (`pts_subst`, `pts_substitution`):**
   - Well-typed simultaneous substitutions (`SubOK spec Δ σ Γ`) preserve typing derivations,
     yielding the single-variable dependent substitution lemma:
     `A :: Γ ⊢ t : B` and `Γ ⊢ u : A` imply `Γ ⊢ subst0 u t : subst0 u B`.
5. **Correctness of Types (`pts_type_correct`):**
   - For every PTS `spec`, if `Γ ⊢ t : A` then either `A = sort s` for some `s` or
     `∃ s, Γ ⊢ A : sort s`.
6. **Uniqueness of Types up to `β`-Conversion (`pts_type_unique`):**
   - For every **functional** PTS `spec` (including all 8 vertices of Barendregt's `λ`-Cube and
     `CoC`), if `Γ ⊢ t : A` and `Γ ⊢ t : B`, then `BetaConv A B`.
7. **Subject Reduction / Type Preservation (`ch88_pts_subject_reduction`,
   `ch88_pts_subject_reduction_star`):**
   - For **every** PTS `spec` (without even requiring functionality!), `Γ ⊢ t : A` and
     `t ↦_β t'` imply `Γ ⊢ t' : A`, together with context-reduction stability (`pts_ctx_step`)
     and multi-step preservation (`t ↦*_β t' → Γ ⊢ t' : A`).

## Prior Art & Credit

These metatheorems formalize the foundational PTS theory of Coquand & Huet (1988), Berardi
(1988), Terlouw (1989), Barendregt (1991/1992), and Geuvers (1994), following the simultaneous
renaming/substitution architecture popularized by de Bruijn PTS mechanizations (Barras, Siles &
Herbelin, and modern Coq/Agda/Lean type-theory libraries).

## References

- T. Coquand and G. Huet, *The calculus of constructions*, Information and Computation
  **76**(2–3):95–120, 1988, `doi:10.1016/0890-5401(88)90005-3`.
- H. P. Barendregt, *Lambda Calculi with Types*, Handbook of Logic in Computer Science, Vol. 2,
  Oxford University Press, 1992.
-/

namespace PNP.CH88LambdaCubeSubjectRedCore

open PNP.CH88PureTypeSystemCore

/-! ## 1. Context Validity and Free-Variable Scoping -/

/-- Every derivable typing judgment `Γ ⊢ t : A` rests on a valid typing context `Γ`. -/
theorem pts_ctx_valid {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {t A : PTerm S} :
    HasType spec Γ t A → ValidCtx spec Γ
  | .ax hΓ _ => hΓ
  | .var hΓ _ => hΓ
  | .pi _ hA _ => pts_ctx_valid hA
  | .app ht _ => pts_ctx_valid ht
  | .lam _ hpi => pts_ctx_valid hpi
  | .conv ht _ _ => pts_ctx_valid ht

/-- A PTS term is scoped under `n` binders when every free de Bruijn index is strictly below `n`. -/
def TermScoped {S : Type} (n : Nat) : PTerm S → Prop
  | .sort _ => True
  | .var k => k < n
  | .app t u => TermScoped n t ∧ TermScoped n u
  | .lam A t => TermScoped n A ∧ TermScoped (n + 1) t
  | .pi A B => TermScoped n A ∧ TermScoped (n + 1) B

/-- Renaming preserves scoping whenever `ρ` maps `< n` into `< m`. -/
theorem termScoped_ren {S : Type} {n m : Nat} {ρ : Nat → Nat} {t : PTerm S}
    (hρ : ∀ k, k < n → ρ k < m) (ht : TermScoped n t) :
    TermScoped m (ren ρ t) := by
  induction t generalizing n m ρ with
  | sort _ => trivial
  | var k => exact hρ k ht
  | app _ _ iht ihu => exact ⟨iht hρ ht.1, ihu hρ ht.2⟩
  | lam _ _ ihA iht =>
    refine ⟨ihA hρ ht.1, iht ?_ ht.2⟩
    intro k hk
    cases k with
    | zero => exact Nat.zero_lt_succ m
    | succ j => exact Nat.succ_lt_succ (hρ j (Nat.lt_of_succ_lt_succ hk))
  | pi _ _ ihA ihB =>
    refine ⟨ihA hρ ht.1, ihB ?_ ht.2⟩
    intro k hk
    cases k with
    | zero => exact Nat.zero_lt_succ m
    | succ j => exact Nat.succ_lt_succ (hρ j (Nat.lt_of_succ_lt_succ hk))

/-- Shifting a term by `1` raises its scope bound by `1`. -/
theorem termScoped_shift1 {S : Type} {n : Nat} {t : PTerm S}
    (ht : TermScoped n t) : TermScoped (n + 1) (shift1 t) :=
  termScoped_ren (fun _ hk => Nat.succ_lt_succ hk) ht

/-- Simultaneous substitution preserves scoping whenever every substituted variable `< n` is
scoped under `m`. -/
theorem termScoped_subst {S : Type} {n m : Nat} {σ : Nat → PTerm S} {t : PTerm S}
    (hσ : ∀ k, k < n → TermScoped m (σ k)) (ht : TermScoped n t) :
    TermScoped m (subst σ t) := by
  induction t generalizing n m σ with
  | sort _ => trivial
  | var k => exact hσ k ht
  | app _ _ iht ihu => exact ⟨iht hσ ht.1, ihu hσ ht.2⟩
  | lam _ _ ihA iht =>
    refine ⟨ihA hσ ht.1, iht ?_ ht.2⟩
    intro k hk
    cases k with
    | zero => exact Nat.zero_lt_succ m
    | succ j => exact termScoped_shift1 (hσ j (Nat.lt_of_succ_lt_succ hk))
  | pi _ _ ihA ihB =>
    refine ⟨ihA hσ ht.1, ihB ?_ ht.2⟩
    intro k hk
    cases k with
    | zero => exact Nat.zero_lt_succ m
    | succ j => exact termScoped_shift1 (hσ j (Nat.lt_of_succ_lt_succ hk))

/-- Single-variable `β`-substitution lowers the scope bound by `1`. -/
theorem termScoped_subst0 {S : Type} {n : Nat} {u t : PTerm S}
    (hu : TermScoped n u) (ht : TermScoped (n + 1) t) :
    TermScoped n (subst0 u t) := by
  refine termScoped_subst ?_ ht
  intro k hk
  cases k with
  | zero => exact hu
  | succ j => exact Nat.lt_of_succ_lt_succ hk

/-- Context lookup strictly bounds the looked-up variable index by `Γ.length`. -/
theorem ctxLookup_lt_length {S : Type} {Γ : Ctx S} {k : Nat} {A : PTerm S}
    (h : CtxLookup Γ k A) : k < Γ.length := by
  induction h with
  | zero => exact Nat.zero_lt_succ _
  | succ _ ih => exact Nat.succ_lt_succ ih

/-- A context is scoped when each entry `A` is scoped under its tail context. -/
def CtxScoped {S : Type} : Ctx S → Prop
  | [] => True
  | A :: Γ => CtxScoped Γ ∧ TermScoped Γ.length A

/-- Lookup in a scoped context returns a term scoped under `Γ.length`. -/
theorem ctxLookup_scoped {S : Type} {Γ : Ctx S} {k : Nat} {A : PTerm S}
    (hΓ : CtxScoped Γ) (hlook : CtxLookup Γ k A) : TermScoped Γ.length A := by
  induction hlook with
  | zero => exact termScoped_shift1 hΓ.2
  | succ _ ih => exact termScoped_shift1 (ih hΓ.1)

mutual
  /-- Every well-formed PTS context is properly scoped. -/
  theorem validCtx_scoped {S : Type} {spec : PTSSpec S} {Γ : Ctx S} :
      ValidCtx spec Γ → CtxScoped Γ
    | .nil => trivial
    | .cons hΓ hA => ⟨validCtx_scoped hΓ, (pts_free_vars_scoped hA).1⟩

  /-- **Free-Variable Scoping (`pts_free_vars_scoped`):**
  Whenever `Γ ⊢ t : A`, every free variable in `t` and in `A` is strictly below `Γ.length`. -/
  theorem pts_free_vars_scoped {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {t A : PTerm S} :
      HasType spec Γ t A → TermScoped Γ.length t ∧ TermScoped Γ.length A
    | .ax _ _ => ⟨trivial, trivial⟩
    | .var hΓ hlook =>
      ⟨ctxLookup_lt_length hlook, ctxLookup_scoped (validCtx_scoped hΓ) hlook⟩
    | .pi _ hA hB =>
      ⟨⟨(pts_free_vars_scoped hA).1, (pts_free_vars_scoped hB).1⟩, trivial⟩
    | .app ht hu =>
      let ⟨ht_sc, hpi_sc⟩ := pts_free_vars_scoped ht
      let ⟨hu_sc, _⟩ := pts_free_vars_scoped hu
      ⟨⟨ht_sc, hu_sc⟩, termScoped_subst0 hu_sc hpi_sc.2⟩
    | .lam ht hpi =>
      let ⟨ht_sc, _⟩ := pts_free_vars_scoped ht
      let ⟨hpi_sc, _⟩ := pts_free_vars_scoped hpi
      ⟨⟨hpi_sc.1, ht_sc⟩, hpi_sc⟩
    | .conv ht hB _ =>
      ⟨(pts_free_vars_scoped ht).1, (pts_free_vars_scoped hB).1⟩
end

/-! ## 2. Generation / Inversion Lemmas -/

private theorem pts_inv_sort_aux {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {t T : PTerm S}
    (h : HasType spec Γ t T) : ∀ {s : S}, t = .sort s →
    ∃ s₂, spec.axiomRel s s₂ ∧ BetaConv (.sort s₂) T := by
  match h with
  | .ax _ hax => intro s heq; cases heq; exact ⟨_, hax, .refl _⟩
  | .var _ _ => intro _ heq; cases heq
  | .pi _ _ _ => intro _ heq; cases heq
  | .app _ _ => intro _ heq; cases heq
  | .lam _ _ => intro _ heq; cases heq
  | .conv ht _ hconv =>
    intro s heq
    rcases pts_inv_sort_aux ht heq with ⟨s₂, hax, hc⟩
    exact ⟨s₂, hax, .trans hc hconv⟩

/-- **Sort Generation (`pts_inv_sort`):**
If `Γ ⊢ sort s : T`, then there is an axiom `(s, s₂)` with `sort s₂ ≡_β T`. -/
theorem pts_inv_sort {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {s : S} {T : PTerm S}
    (h : HasType spec Γ (.sort s) T) :
    ∃ s₂, spec.axiomRel s s₂ ∧ BetaConv (.sort s₂) T :=
  pts_inv_sort_aux h rfl

private theorem pts_inv_var_aux {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {t T : PTerm S}
    (h : HasType spec Γ t T) : ∀ {k : Nat}, t = .var k →
    ∃ A, CtxLookup Γ k A ∧ BetaConv A T := by
  match h with
  | .ax _ _ => intro _ heq; cases heq
  | .var _ hlook => intro k heq; cases heq; exact ⟨_, hlook, .refl _⟩
  | .pi _ _ _ => intro _ heq; cases heq
  | .app _ _ => intro _ heq; cases heq
  | .lam _ _ => intro _ heq; cases heq
  | .conv ht _ hconv =>
    intro k heq
    rcases pts_inv_var_aux ht heq with ⟨A, hlook, hc⟩
    exact ⟨A, hlook, .trans hc hconv⟩

/-- **Variable Generation (`pts_inv_var`):**
If `Γ ⊢ var k : T`, then `CtxLookup Γ k A` for some `A ≡_β T`. -/
theorem pts_inv_var {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {k : Nat} {T : PTerm S}
    (h : HasType spec Γ (.var k) T) :
    ∃ A, CtxLookup Γ k A ∧ BetaConv A T :=
  pts_inv_var_aux h rfl

private theorem pts_inv_pi_aux {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {t T : PTerm S}
    (h : HasType spec Γ t T) : ∀ {A B : PTerm S}, t = .pi A B →
    ∃ s₁ s₂ s₃, spec.ruleRel s₁ s₂ s₃ ∧
      HasType spec Γ A (.sort s₁) ∧
      HasType spec (A :: Γ) B (.sort s₂) ∧
      BetaConv (.sort s₃) T := by
  match h with
  | .ax _ _ => intro _ _ heq; cases heq
  | .var _ _ => intro _ _ heq; cases heq
  | .pi hr hA hB => intro A B heq; cases heq; exact ⟨_, _, _, hr, hA, hB, .refl _⟩
  | .app _ _ => intro _ _ heq; cases heq
  | .lam _ _ => intro _ _ heq; cases heq
  | .conv ht _ hconv =>
    intro A B heq
    rcases pts_inv_pi_aux ht heq with ⟨s₁, s₂, s₃, hr, hA, hB, hc⟩
    exact ⟨s₁, s₂, s₃, hr, hA, hB, .trans hc hconv⟩

/-- **Product Generation (`pts_inv_pi`):**
If `Γ ⊢ Π x:A. B : T`, then there is a rule `(s₁, s₂, s₃)` with `Γ ⊢ A : sort s₁`,
`A :: Γ ⊢ B : sort s₂`, and `sort s₃ ≡_β T`. -/
theorem pts_inv_pi {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {A B T : PTerm S}
    (h : HasType spec Γ (.pi A B) T) :
    ∃ s₁ s₂ s₃, spec.ruleRel s₁ s₂ s₃ ∧
      HasType spec Γ A (.sort s₁) ∧
      HasType spec (A :: Γ) B (.sort s₂) ∧
      BetaConv (.sort s₃) T :=
  pts_inv_pi_aux h rfl

private theorem pts_inv_lam_aux {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {u T : PTerm S}
    (h : HasType spec Γ u T) : ∀ {A t : PTerm S}, u = .lam A t →
    ∃ B s, HasType spec (A :: Γ) t B ∧
      HasType spec Γ (.pi A B) (.sort s) ∧
      BetaConv (.pi A B) T := by
  match h with
  | .ax _ _ => intro _ _ heq; cases heq
  | .var _ _ => intro _ _ heq; cases heq
  | .pi _ _ _ => intro _ _ heq; cases heq
  | .app _ _ => intro _ _ heq; cases heq
  | .lam ht hpi => intro A t heq; cases heq; exact ⟨_, _, ht, hpi, .refl _⟩
  | .conv ht _ hconv =>
    intro A t heq
    rcases pts_inv_lam_aux ht heq with ⟨B, s, ht', hpi, hc⟩
    exact ⟨B, s, ht', hpi, .trans hc hconv⟩

/-- **Abstraction Generation (`pts_inv_lam`):**
If `Γ ⊢ λ x:A. t : T`, then there exist `B, s` with `A :: Γ ⊢ t : B`, `Γ ⊢ Π x:A. B : sort s`,
and `Π x:A. B ≡_β T`. -/
theorem pts_inv_lam {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {A t T : PTerm S}
    (h : HasType spec Γ (.lam A t) T) :
    ∃ B s, HasType spec (A :: Γ) t B ∧
      HasType spec Γ (.pi A B) (.sort s) ∧
      BetaConv (.pi A B) T :=
  pts_inv_lam_aux h rfl

private theorem pts_inv_app_aux {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {w T : PTerm S}
    (h : HasType spec Γ w T) : ∀ {t u : PTerm S}, w = .app t u →
    ∃ A B, HasType spec Γ t (.pi A B) ∧
      HasType spec Γ u A ∧
      BetaConv (subst0 u B) T := by
  match h with
  | .ax _ _ => intro _ _ heq; cases heq
  | .var _ _ => intro _ _ heq; cases heq
  | .pi _ _ _ => intro _ _ heq; cases heq
  | .app ht hu => intro t u heq; cases heq; exact ⟨_, _, ht, hu, .refl _⟩
  | .lam _ _ => intro _ _ heq; cases heq
  | .conv ht _ hconv =>
    intro t u heq
    rcases pts_inv_app_aux ht heq with ⟨A, B, ht', hu, hc⟩
    exact ⟨A, B, ht', hu, .trans hc hconv⟩

/-- **Application Generation (`pts_inv_app`):**
If `Γ ⊢ t u : T`, then there exist `A, B` with `Γ ⊢ t : Π x:A. B`, `Γ ⊢ u : A`, and
`subst0 u B ≡_β T`. -/
theorem pts_inv_app {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {t u T : PTerm S}
    (h : HasType spec Γ (.app t u) T) :
    ∃ A B, HasType spec Γ t (.pi A B) ∧
      HasType spec Γ u A ∧
      BetaConv (subst0 u B) T :=
  pts_inv_app_aux h rfl

/-! ## 3. Thinning, Renaming, Start, and Weakening -/

/-- A renaming `ρ : Nat → Nat` is well-typed from context `Γ` to context `Δ` when every lookup
`CtxLookup Γ k A` maps to `CtxLookup Δ (ρ k) (ren ρ A)`. -/
def RenOK {S : Type} (Δ : Ctx S) (ρ : Nat → Nat) (Γ : Ctx S) : Prop :=
  ∀ k A, CtxLookup Γ k A → CtxLookup Δ (ρ k) (ren ρ A)

/-- Lifting a well-typed renaming under a freshly bound type `A` preserves `RenOK`. -/
theorem renOK_up {S : Type} {Δ Γ : Ctx S} {ρ : Nat → Nat} {A : PTerm S}
    (hρ : RenOK Δ ρ Γ) : RenOK (ren ρ A :: Δ) (upRen ρ) (A :: Γ) := by
  intro k T hlook
  cases hlook with
  | zero =>
    rw [ren_upRen_shift1]
    exact .zero
  | succ hlook' =>
    rw [ren_upRen_shift1]
    exact .succ (hρ _ _ hlook')

/-- The shift-by-1 renaming `Nat.succ` is well-typed from `Γ` into `A :: Γ`. -/
theorem renOK_shift1 {S : Type} (Γ : Ctx S) (A : PTerm S) :
    RenOK (A :: Γ) Nat.succ Γ := by
  intro k T hlook
  exact .succ hlook

/-- **Simultaneous Renaming / General Thinning (`pts_renaming`):**
Every well-typed renaming `RenOK Δ ρ Γ` into a valid target context `Δ` preserves PTS typing
derivations. -/
theorem pts_renaming {S : Type} {spec : PTSSpec S} {Γ Δ : Ctx S} {ρ : Nat → Nat}
    {t A : PTerm S} (hΔ : ValidCtx spec Δ) (hρ : RenOK Δ ρ Γ) :
    HasType spec Γ t A → HasType spec Δ (ren ρ t) (ren ρ A)
  | .ax _ hax => .ax hΔ hax
  | .var _ hlook => .var hΔ (hρ _ _ hlook)
  | .pi hr hA hB =>
    let hA' := pts_renaming hΔ hρ hA
    .pi hr hA' (pts_renaming (.cons hΔ hA') (renOK_up hρ) hB)
  | .app ht hu => by
    rw [ren_subst0]
    exact .app (pts_renaming hΔ hρ ht) (pts_renaming hΔ hρ hu)
  | .lam ht hpi =>
    let hpi' := pts_renaming hΔ hρ hpi
    let ⟨_, _, _, _, hA', _, _⟩ := pts_inv_pi hpi'
    .lam (pts_renaming (.cons hΔ hA') (renOK_up hρ) ht) hpi'
  | .conv ht hB hconv =>
    .conv (pts_renaming hΔ hρ ht) (pts_renaming hΔ hρ hB) (hconv.ren ρ)

/-- **Barendregt Start Rule (`pts_start`):**
If `Γ ⊢ A : sort s`, then `A :: Γ ⊢ var 0 : shift1 A`. -/
theorem pts_start {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {A : PTerm S} {s : S}
    (hA : HasType spec Γ A (.sort s)) :
    HasType spec (A :: Γ) (.var 0) (shift1 A) :=
  .var (.cons (pts_ctx_valid hA) hA) .zero

/-- **Single-Step Weakening (`pts_weakening`):**
If `Γ ⊢ t : B` and `Γ ⊢ A : sort s`, then `A :: Γ ⊢ shift1 t : shift1 B`. -/
theorem pts_weakening {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {t B A : PTerm S} {s : S}
    (ht : HasType spec Γ t B) (hA : HasType spec Γ A (.sort s)) :
    HasType spec (A :: Γ) (shift1 t) (shift1 B) :=
  pts_renaming (.cons (pts_ctx_valid hA) hA) (renOK_shift1 Γ A) ht

/-! ## 4. Dependent Simultaneous and Single-Variable Substitution -/

/-- A simultaneous substitution `σ : Nat → PTerm S` is well-typed from `Γ` to `Δ` when `Δ` is
valid and every variable `k` bound with type `A` in `Γ` maps to a term `σ k` of type
`subst σ A` in `Δ`. -/
def SubOK {S : Type} (spec : PTSSpec S) (Δ : Ctx S) (σ : Nat → PTerm S) (Γ : Ctx S) : Prop :=
  ValidCtx spec Δ ∧ ∀ k A, CtxLookup Γ k A → HasType spec Δ (σ k) (subst σ A)

/-- Lifting a well-typed substitution under a binder whose substituted type is well-sorted in `Δ`
preserves `SubOK`. -/
theorem subOK_up {S : Type} {spec : PTSSpec S} {Δ Γ : Ctx S} {σ : Nat → PTerm S}
    {A : PTerm S} {s : S}
    (hσ : SubOK spec Δ σ Γ) (hA : HasType spec Δ (subst σ A) (.sort s)) :
    SubOK spec (subst σ A :: Δ) (upSub σ) (A :: Γ) := by
  refine ⟨.cons hσ.1 hA, ?_⟩
  intro k T hlook
  cases hlook with
  | zero =>
    rw [subst_upSub_shift1]
    exact .var (.cons hσ.1 hA) .zero
  | succ hlook' =>
    rw [subst_upSub_shift1]
    exact pts_weakening (hσ.2 _ _ hlook') hA

/-- **Dependent Simultaneous Substitution Lemma (`pts_subst`):**
Every well-typed simultaneous substitution `SubOK spec Δ σ Γ` preserves PTS typing derivations. -/
theorem pts_subst {S : Type} {spec : PTSSpec S} {Γ Δ : Ctx S} {σ : Nat → PTerm S}
    {t A : PTerm S} (hσ : SubOK spec Δ σ Γ) :
    HasType spec Γ t A → HasType spec Δ (subst σ t) (subst σ A)
  | .ax _ hax => .ax hσ.1 hax
  | .var _ hlook => hσ.2 _ _ hlook
  | .pi hr hA hB =>
    let hA' := pts_subst hσ hA
    .pi hr hA' (pts_subst (subOK_up hσ hA') hB)
  | .app ht hu => by
    rw [subst_subst0]
    exact .app (pts_subst hσ ht) (pts_subst hσ hu)
  | .lam ht hpi =>
    let hpi' := pts_subst hσ hpi
    let ⟨_, _, _, _, hA', _, _⟩ := pts_inv_pi hpi'
    .lam (pts_subst (subOK_up hσ hA') ht) hpi'
  | .conv ht hB hconv =>
    .conv (pts_subst hσ ht) (pts_subst hσ hB) (hconv.subst σ)

/-- **Dependent Single-Variable Substitution Lemma (`pts_substitution`):**
If `A :: Γ ⊢ t : B` and `Γ ⊢ u : A`, then `Γ ⊢ subst0 u t : subst0 u B`. -/
theorem pts_substitution {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {A t B u : PTerm S}
    (ht : HasType spec (A :: Γ) t B) (hu : HasType spec Γ u A) :
    HasType spec Γ (subst0 u t) (subst0 u B) := by
  have hσ : SubOK spec Γ (consSub u PTerm.var) (A :: Γ) := by
    refine ⟨pts_ctx_valid hu, ?_⟩
    intro k T hlook
    cases hlook with
    | zero =>
      change HasType spec Γ u (subst0 u (shift1 A))
      rw [subst0_shift1]
      exact hu
    | succ hlook' =>
      change HasType spec Γ (.var _) (subst0 u (shift1 _))
      rw [subst0_shift1]
      exact .var (pts_ctx_valid hu) hlook'
  exact pts_subst hσ ht

/-! ## 5. Correctness of Types -/

/-- Every entry retrieved by `CtxLookup` from a valid context is well-sorted in that context. -/
theorem validCtx_lookup_typed {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {k : Nat} {A : PTerm S}
    (hΓ : ValidCtx spec Γ) (hlook : CtxLookup Γ k A) :
    ∃ s, HasType spec Γ A (.sort s) := by
  induction hlook with
  | @zero Γ₀ B =>
    cases hΓ with
    | cons _ hB => exact ⟨_, pts_weakening hB hB⟩
  | @succ Γ₀ B C k₀ _ ih =>
    cases hΓ with
    | cons hΓ₀ hB =>
      rcases ih hΓ₀ with ⟨s, hC⟩
      exact ⟨s, pts_weakening hC hB⟩

/-- **Correctness of Types (`pts_type_correct`):**
For every PTS `spec`, if `Γ ⊢ t : A`, then either `A` is itself a sort or `A` is well-sorted in
`Γ` (`∃ s, Γ ⊢ A : sort s`). -/
theorem pts_type_correct {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {t A : PTerm S} :
    HasType spec Γ t A → (∃ s, A = .sort s) ∨ (∃ s, HasType spec Γ A (.sort s))
  | .ax _ _ => Or.inl ⟨_, rfl⟩
  | .var hΓ hlook => Or.inr (validCtx_lookup_typed hΓ hlook)
  | .pi _ _ _ => Or.inl ⟨_, rfl⟩
  | .lam _ hpi => Or.inr ⟨_, hpi⟩
  | .conv _ hB _ => Or.inr ⟨_, hB⟩
  | .app ht hu => by
    rcases pts_type_correct ht with ⟨s, hEq⟩ | ⟨s, hpi⟩
    · cases hEq
    · rcases pts_inv_pi hpi with ⟨_, s₂, _, _, _, hB, _⟩
      exact Or.inr ⟨s₂, pts_substitution hB hu⟩

/-! ## 6. Uniqueness of Types up to `β`-Conversion for Functional PTS -/

/-- **Uniqueness of Types up to `β`-Conversion (`pts_type_unique`):**
For every functional PTS `spec` (including every vertex of Barendregt's `λ`-Cube and `CoC`),
any two types assigned to the same term in the same context are `β`-convertible. -/
theorem pts_type_unique {S : Type} {spec : PTSSpec S} (hfunc : spec.Functional)
    {Γ : Ctx S} {t A B : PTerm S}
    (hA : HasType spec Γ t A) (hB : HasType spec Γ t B) :
    BetaConv A B := by
  match hA with
  | .ax _ hax =>
    rcases pts_inv_sort hB with ⟨s₂', hax', hc⟩
    have heq := hfunc.1 _ _ _ hax hax'
    rw [heq]
    exact hc
  | .var _ hlook =>
    rcases pts_inv_var hB with ⟨A', hlook', hc⟩
    have heq := hlook.unique hlook'
    rw [heq]
    exact hc
  | .pi hr hA₁ hB₁ =>
    rcases pts_inv_pi hB with ⟨s₁', s₂', s₃', hr', hA₂, hB₂, hc⟩
    have hs₁ : _ = s₁' := ch88_sort_injective (pts_type_unique hfunc hA₁ hA₂)
    have hs₂ : _ = s₂' := ch88_sort_injective (pts_type_unique hfunc hB₁ hB₂)
    subst hs₁; subst hs₂
    have hs₃ := hfunc.2 _ _ _ _ hr hr'
    rw [hs₃]
    exact hc
  | .app ht hu =>
    rcases pts_inv_app hB with ⟨A', B', ht', _, hc⟩
    have hpi := pts_type_unique hfunc ht ht'
    have hBB' := (ch88_pi_injective hpi).2
    exact .trans (hBB'.subst (consSub _ PTerm.var)) hc
  | .lam ht _ =>
    rcases pts_inv_lam hB with ⟨B', _, ht', _, hc⟩
    have hBB' := pts_type_unique hfunc ht ht'
    exact .trans (.pi (.refl _) hBB') hc
  | .conv ht _ hconv =>
    exact .trans (.symm hconv) (pts_type_unique hfunc ht hB)

/-- Corollary: Every vertex of Barendregt's `λ`-Cube (including `STLC`, `SysF`, `LF`, `F_ω`,
and `CoC`) enjoys Uniqueness of Types up to `β`-conversion. -/
theorem pts_cube_type_unique (b₁ b₂ b₃ : Bool) {Γ : Ctx CubeSort} {t A B : PTerm CubeSort}
    (hA : HasType (cubeSpec b₁ b₂ b₃) Γ t A) (hB : HasType (cubeSpec b₁ b₂ b₃) Γ t B) :
    BetaConv A B :=
  pts_type_unique (cubeSpec_functional b₁ b₂ b₃) hA hB

/-! ## 7. Subject Reduction / Type Preservation for Every PTS -/

/-- Helper for context-step preservation of variable lookups: if `Γ ↦_ctx Γ'`, both `Γ` and
`Γ'` are valid, and `CtxLookup Γ k A`, then `Γ' ⊢ var k : A`. -/
theorem ctxStep_lookup_typed {S : Type} {spec : PTSSpec S} {Γ Γ' : Ctx S} {k : Nat} {A : PTerm S}
    (hΓ : ValidCtx spec Γ) (hΓ' : ValidCtx spec Γ')
    (hctx : CtxStep Γ Γ') (hlook : CtxLookup Γ k A) :
    HasType spec Γ' (.var k) A := by
  induction hctx generalizing k A with
  | @head Δ B B' hstep =>
    cases hΓ with
    | cons _ hB =>
      cases hΓ' with
      | cons hΔ hB' =>
        cases hlook with
        | zero =>
          have hvar : HasType spec (B' :: Δ) (.var 0) (shift1 B') := .var (.cons hΔ hB') .zero
          have hB_wk : HasType spec (B' :: Δ) (shift1 B) (.sort _) := pts_weakening hB hB'
          have hconv : BetaConv (shift1 B') (shift1 B) :=
            .symm ((hstep.ren Nat.succ).toConv)
          exact .conv hvar hB_wk hconv
        | succ hlook₀ =>
          exact .var (.cons hΔ hB') (.succ hlook₀)
  | @tail Δ Δ' B _ ih =>
    cases hΓ with
    | cons hΔ _ =>
      cases hΓ' with
      | cons hΔ' hB' =>
        cases hlook with
        | zero => exact .var (.cons hΔ' hB') .zero
        | succ hlook₀ =>
          exact pts_weakening (ih hΔ hΔ' hlook₀) hB'

mutual
  /-- Context validity is preserved under single-step context reduction. -/
  theorem validCtx_ctxStep {S : Type} {spec : PTSSpec S} {Γ Γ' : Ctx S}
      (hΓ : ValidCtx spec Γ) (hctx : CtxStep Γ Γ') : ValidCtx spec Γ' := by
    match hΓ with
    | .nil => cases hctx
    | .cons hΔ hA =>
      cases hctx with
      | head hstep => exact .cons hΔ ((hasType_step_mutual hA).1 _ hstep)
      | tail hctx₀ =>
        exact .cons (validCtx_ctxStep hΔ hctx₀) ((hasType_step_mutual hA).2 _ hctx₀)

  /-- Simultaneous Subject Reduction and Context-Reduction Stability for **every** PTS `spec`. -/
  theorem hasType_step_mutual {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {t A : PTerm S}
      (h : HasType spec Γ t A) :
      (∀ t', BetaStep t t' → HasType spec Γ t' A) ∧
      (∀ Γ', CtxStep Γ Γ' → HasType spec Γ' t A) := by
    match h with
    | .ax hΓ hax =>
      refine ⟨fun _ hstep => (by cases hstep), fun Γ' hctx => .ax (validCtx_ctxStep hΓ hctx) hax⟩
    | .var hΓ hlook =>
      refine ⟨fun _ hstep => (by cases hstep), fun Γ' hctx => ?_⟩
      exact ctxStep_lookup_typed hΓ (validCtx_ctxStep hΓ hctx) hctx hlook
    | .pi hr hA hB =>
      let ⟨ihA_t, ihA_c⟩ := hasType_step_mutual hA
      let ⟨ihB_t, ihB_c⟩ := hasType_step_mutual hB
      refine ⟨fun t' hstep => ?_, fun Γ' hctx => .pi hr (ihA_c Γ' hctx) (ihB_c _ (.tail hctx))⟩
      cases hstep with
      | piTy hstepA => exact .pi hr (ihA_t _ hstepA) (ihB_c _ (.head hstepA))
      | piBody hstepB => exact .pi hr hA (ihB_t _ hstepB)
    | .lam ht hpi =>
      let ⟨iht_t, iht_c⟩ := hasType_step_mutual ht
      let ⟨ihpi_t, ihpi_c⟩ := hasType_step_mutual hpi
      refine ⟨fun t' hstep => ?_, fun Γ' hctx => .lam (iht_c _ (.tail hctx)) (ihpi_c Γ' hctx)⟩
      cases hstep with
      | lamTy hstepA =>
        have ht' := iht_c _ (.head hstepA)
        have hpi' := ihpi_t _ (.piTy hstepA)
        exact .conv (.lam ht' hpi') hpi (.symm (BetaStep.piTy hstepA).toConv)
      | lamBody hstept =>
        exact .lam (iht_t _ hstept) hpi
    | @HasType.app _ _ _ f u A₀ B₀ hf hu =>
      let ⟨ihf_t, ihf_c⟩ := hasType_step_mutual hf
      let ⟨ihu_t, ihu_c⟩ := hasType_step_mutual hu
      refine ⟨fun t' hstep => ?_, fun Γ' hctx => .app (ihf_c Γ' hctx) (ihu_c Γ' hctx)⟩
      have hB_sort : ∃ s, HasType spec Γ (subst0 u B₀) (.sort s) := by
        rcases pts_type_correct hf with ⟨s, hEq⟩ | ⟨s, hpi⟩
        · cases hEq
        · rcases pts_inv_pi hpi with ⟨_, s₂, _, _, _, hB, _⟩
          exact ⟨s₂, pts_substitution hB hu⟩
      cases hstep with
      | appL hstepf => exact .app (ihf_t _ hstepf) hu
      | appR hstepu =>
        have hu' := ihu_t _ hstepu
        rcases hB_sort with ⟨s, hBs⟩
        have hconv : BetaConv (subst0 _ B₀) (subst0 u B₀) :=
          (BetaConv.symm hstepu.toConv).subst0_arg B₀
        exact .conv (.app hf hu') hBs hconv
      | @beta A₁ body _ =>
        rcases pts_inv_lam hf with ⟨B₁, _, hbody, hpi₁, hpiConv⟩
        have ⟨hAConv, hBConv⟩ := ch88_pi_injective hpiConv
        rcases pts_inv_pi hpi₁ with ⟨s₁, _, _, _, hA₁, _, _⟩
        have hu₁ : HasType spec Γ u A₁ := .conv hu hA₁ (.symm hAConv)
        have hsub : HasType spec Γ (subst0 u body) (subst0 u B₁) := pts_substitution hbody hu₁
        rcases hB_sort with ⟨s, hBs⟩
        exact .conv hsub hBs (hBConv.subst (consSub u PTerm.var))
    | .conv ht hB hconv =>
      let ⟨iht_t, iht_c⟩ := hasType_step_mutual ht
      let ⟨_, ihB_c⟩ := hasType_step_mutual hB
      refine ⟨fun t' hstep => .conv (iht_t t' hstep) hB hconv,
              fun Γ' hctx => .conv (iht_c Γ' hctx) (ihB_c Γ' hctx) hconv⟩
end

/-- **Context-Reduction Stability (`pts_ctx_step`):**
If `Γ ⊢ t : A` and `Γ ↦_ctx Γ'`, then `Γ' ⊢ t : A`. -/
theorem pts_ctx_step {S : Type} {spec : PTSSpec S} {Γ Γ' : Ctx S} {t A : PTerm S}
    (h : HasType spec Γ t A) (hctx : CtxStep Γ Γ') : HasType spec Γ' t A :=
  (hasType_step_mutual h).2 Γ' hctx

/-- **Flagship Theorem 1 — Subject Reduction (`ch88_pts_subject_reduction`):**
For EVERY Pure Type System `spec`, single-step full `β`-reduction preserves typing:
`Γ ⊢ t : A` and `t ↦_β t'` imply `Γ ⊢ t' : A`. -/
theorem ch88_pts_subject_reduction {S : Type} {spec : PTSSpec S} {Γ : Ctx S} {t t' A : PTerm S}
    (h : HasType spec Γ t A) (hstep : BetaStep t t') : HasType spec Γ t' A :=
  (hasType_step_mutual h).1 t' hstep

/-- Multi-step Subject Reduction (`ch88_pts_subject_reduction_star`):
for every PTS `spec`, `Γ ⊢ t : A` and `t ↦*_β t'` imply `Γ ⊢ t' : A`. -/
theorem ch88_pts_subject_reduction_star {S : Type} {spec : PTSSpec S} {Γ : Ctx S}
    {t t' A : PTerm S} (h : HasType spec Γ t A) (hstar : BetaStar t t') :
    HasType spec Γ t' A := by
  induction hstar with
  | refl _ => exact h
  | head hstep _ ih => exact ih (ch88_pts_subject_reduction h hstep)

/-- **Type Equivalence on Convertible Well-Typed Terms (`pts_betaConv_same_type`):**
In any functional PTS, if two `β`-convertible terms `t₁ ≡_β t₂` are well-typed in `Γ` with
types `A₁` and `A₂`, then `A₁ ≡_β A₂`. -/
theorem pts_betaConv_same_type {S : Type} {spec : PTSSpec S} (hfunc : spec.Functional)
    {Γ : Ctx S} {t₁ t₂ A₁ A₂ : PTerm S}
    (h₁ : HasType spec Γ t₁ A₁) (h₂ : HasType spec Γ t₂ A₂) (hconv : BetaConv t₁ t₂) :
    BetaConv A₁ A₂ := by
  rcases ch88_betaConv_joinable.mp hconv with ⟨w, hw₁, hw₂⟩
  exact pts_type_unique hfunc
    (ch88_pts_subject_reduction_star h₁ hw₁)
    (ch88_pts_subject_reduction_star h₂ hw₂)

/-- **Flagship Theorem 1 Capstone (`ch88_pts_metatheory_flagship`):**
Bundles the complete Barendregt / Coquand–Huet Pure Type System metatheory for arbitrary PTS
specifications `spec`:
1. Context validity & free-variable scoping (`pts_ctx_valid`, `pts_free_vars_scoped`),
2. Weakening (`pts_weakening`) and Dependent Substitution (`pts_substitution`),
3. Correctness of Types (`pts_type_correct`),
4. Uniqueness of Types up to `β`-conversion for every functional PTS (`pts_type_unique`),
5. Subject Reduction for single-step and multi-step `β`-reduction (`ch88_pts_subject_reduction`,
   `ch88_pts_subject_reduction_star`). -/
theorem ch88_pts_metatheory_flagship {S : Type} (spec : PTSSpec S) :
    (∀ {Γ t A}, HasType spec Γ t A →
      ValidCtx spec Γ ∧ TermScoped Γ.length t ∧ TermScoped Γ.length A) ∧
    (∀ {Γ t B A s}, HasType spec Γ t B → HasType spec Γ A (.sort s) →
      HasType spec (A :: Γ) (shift1 t) (shift1 B)) ∧
    (∀ {Γ A t B u}, HasType spec (A :: Γ) t B → HasType spec Γ u A →
      HasType spec Γ (subst0 u t) (subst0 u B)) ∧
    (∀ {Γ t A}, HasType spec Γ t A →
      (∃ s, A = .sort s) ∨ (∃ s, HasType spec Γ A (.sort s))) ∧
    (spec.Functional → ∀ {Γ t A B}, HasType spec Γ t A → HasType spec Γ t B → BetaConv A B) ∧
    (∀ {Γ t t' A}, HasType spec Γ t A → BetaStar t t' → HasType spec Γ t' A) :=
  ⟨fun h => ⟨pts_ctx_valid h, pts_free_vars_scoped h⟩,
   fun ht hA => pts_weakening ht hA,
   fun ht hu => pts_substitution ht hu,
   fun h => pts_type_correct h,
   fun hf {_ _ _ _} hA hB => pts_type_unique hf hA hB,
   fun h hstar => ch88_pts_subject_reduction_star h hstar⟩

end PNP.CH88LambdaCubeSubjectRedCore
