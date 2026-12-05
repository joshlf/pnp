/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Reynolds74SystemFSyntaxCore

/-!
# Girard–Reynolds Reducibility Candidates, Strong Normalization, and Consistency of System `F`

This module formalizes **Girard's Reducibility Candidates (`CR1`–`CR3`)** for System `F`
(Jean-Yves Girard, 1972; John C. Reynolds, *"Towards a theory of type structure"*, *LNCS*
**19**:408–425, 1974, `doi:10.1007/3-540-06859-7_148`), culminating in:

1. **Flagship Theorem 1a (`systemF_strong_normalization`):** Every well-typed System `F` term
   (`HasType Δ Γ t τ`) is **strongly normalizing** (`SN t`), i.e., every `β`-reduction sequence
   starting at `t` terminates.
2. **Flagship Theorem 1b (`systemF_unique_normal_form`):** Every well-typed System `F` term
   reduces to a unique `β`-normal form (`∃! v, StepStar t v ∧ Normal v`), combining strong
   normalization with Church–Rosser confluence from `PNP.Reynolds74SystemFSyntaxCore`.
3. **Flagship Theorem 1c (`systemF_logical_consistency`):** System `F` is **logically consistent**
   as a second-order propositional logic under the Curry–Howard correspondence: there is no closed
   term inhabiting the empty type `VoidF = ∀α. α` (`¬ ∃ t, HasType 0 [] t VoidF`).

## Proof Architecture

- **Strong Normalization (`SN`)**: Defined inductively as accessibility `Acc (fun t' t => Step t t')`
  (equivalently, every one-step reduct `t'` of `t` is in `SN`), together with double-induction
  combinators `sn_double_ind`, subterm extraction lemmas (`sn_of_appL`, `sn_of_appR`,
  `sn_of_lam`, `sn_of_tlam`, `sn_of_tapp`), and invariance under type/term renaming.
- **Neutral Terms (`Neutral`)**: Terms that are not abstractions (`var`, `app`, `tapp`) and
  therefore do not create a top-level redex when applied to an argument or type.
- **Reducibility Candidates (`Cand`)**: Predicates `S : Term → Prop` satisfying:
  - `CR1`: `S t → SN t`
  - `CR2`: `S t → Step t t' → S t'`
  - `CR3`: `Neutral t → (∀ t', Step t t' → S t') → S t`
  Every candidate automatically contains all variables (`Cand.var_mem`), and `SN` itself forms
  the maximal candidate `snCand`.
- **Candidate Constructors**:
  - Function space `arrowCand A B`: `{ t | ∀ u, A u → B (.app t u) }`
  - Impredicative universal intersection `allCand F`: `{ t | ∀ (C : Cand) (σ : Ty), F C (.tapp t σ) }`
    — crucially quantifying over *all* reducibility candidates `C : Cand`, capturing the exact
    impredicative proof-theoretic step of Girard (1972).
- **Type Interpretation (`interpTy ρ τ`)**: Maps each System `F` type `τ` under a candidate
  environment `ρ : Nat → Cand` to a `Cand`, with extensionality, renaming, and the **Semantic
  Substitution Lemma** (`interpTy_substTy0 : interpTy ρ (substTy0 σ τ) = interpTy (consEnv
  (interpTy ρ σ) ρ) τ`).
- **Abstraction & Type-Abstraction Soundness (`lam_mem_arrowCand`, `tlam_mem_allCand`)**:
  Proved by well-founded induction on `SN` (using `Acc.rec`), showing that `λx. t ∈ A → B` and
  `Λα. t ∈ ∀F` whenever all semantic instantiations lie in the codomain candidate.
- **Fundamental Theorem (`fundamental_theorem_reducibility`)**: For every `HasType Δ Γ t τ`,
  every candidate environment `ρ`, every type substitution `ξ`, and every term substitution `γ`
  satisfying `∀ i σ, Γ[i]? = some σ → (interpTy ρ σ).mem (γ i)`, we have
  `(interpTy ρ τ).mem (substTerm γ (substTyInTerm ξ t))`.
- **Strong Normalization & Consistency**: Specializing `ρ := fun _ => snCand`, `ξ := Ty.tvar`,
  `γ := Term.var` immediately gives `SN t`. For `HasType 0 [] t VoidF`, `SN` yields a closed
  normal form `v` of type `VoidF`, which by `progress` and `canonical_forms_all` must be
  `tlam body` with `HasType 1 [] body (.tvar 0)`, whose normal form contradicts `progress` and
  `no_value_of_tvar`.

## Prior Art Credit

Girard's reducibility candidates proof of System `F` strong normalization has been formalized
previously in Coq/Rocq, Agda, Isabelle/HOL, Abella, and Lean. This module presents a clean,
self-contained de Bruijn mechanization directly over `PNP.Reynolds74SystemFSyntaxCore`.
-/

namespace PNP.Reynolds74ReducibilitySNCore

open PNP.Reynolds74SystemFSyntaxCore

/-! ## Section 1: Strong Normalization (`SN`) and Neutral Terms -/

/-- Strong normalization `SN t`: accessibility under the inverse one-step reduction relation
`fun t' t => Step t t'`, meaning every `β`-reduction sequence from `t` is finite. -/
def SN (t : Term) : Prop := Acc (fun t' t => Step t t') t

/-- Introduction rule for `SN`: `t` is strongly normalizing if all of its one-step reducts are. -/
theorem SN.intro {t : Term} (h : ∀ t', Step t t' → SN t') : SN t :=
  Acc.intro t h

/-- Forward preservation of `SN` along one-step reduction. -/
theorem SN.step {t t' : Term} (h : SN t) (hs : Step t t') : SN t' :=
  Acc.inv h hs

/-- Forward preservation of `SN` along multi-step reduction `StepStar`. -/
theorem SN.stepStar {t t' : Term} (h : SN t) (hs : StepStar t t') : SN t' := by
  induction hs with
  | refl _ => exact h
  | step h1 _ ih => exact ih (h.step h1)

/-- Every normal form is strongly normalizing. -/
theorem SN.of_normal {t : Term} (hn : Normal t) : SN t :=
  SN.intro (fun t' hs => absurd hs (hn t'))

/-- Every term variable `.var x` is in normal form. -/
theorem normal_var (x : Nat) : Normal (.var x) := by
  intro t' hs; cases hs

/-- Every term variable `.var x` is strongly normalizing. -/
theorem sn_var (x : Nat) : SN (.var x) :=
  SN.of_normal (normal_var x)

/-- Every strongly normalizing term reduces to a `β`-normal form (`SN → WN`). -/
theorem SN.exists_normal {t : Term} (h : SN t) : ∃ v, StepStar t v ∧ Normal v := by
  induction h with
  | intro x _ ih =>
      by_cases hred : ∃ y, Step x y
      · obtain ⟨y, hxy⟩ := hred
        obtain ⟨v, hyv, hnv⟩ := ih y hxy
        exact ⟨v, .step hxy hyv, hnv⟩
      · refine ⟨x, .refl x, ?_⟩
        intro y hxy
        exact hred ⟨y, hxy⟩

/-- Extracting `SN` of the function part of an application. -/
theorem sn_of_appL {t₁ t₂ : Term} (h : SN (.app t₁ t₂)) : SN t₁ := by
  generalize heq : Term.app t₁ t₂ = a at h
  induction h generalizing t₁ t₂ with
  | intro x _ ih =>
      subst heq
      exact SN.intro (fun t₁' hs => ih (.app t₁' t₂) (.appL hs) rfl)

/-- Extracting `SN` of the argument part of an application. -/
theorem sn_of_appR {t₁ t₂ : Term} (h : SN (.app t₁ t₂)) : SN t₂ := by
  generalize heq : Term.app t₁ t₂ = a at h
  induction h generalizing t₁ t₂ with
  | intro x _ ih =>
      subst heq
      exact SN.intro (fun t₂' hs => ih (.app t₁ t₂') (.appR hs) rfl)

/-- Extracting `SN` of the body of a `λ`-abstraction. -/
theorem sn_of_lam {τ : Ty} {t : Term} (h : SN (.lam τ t)) : SN t := by
  generalize heq : Term.lam τ t = a at h
  induction h generalizing τ t with
  | intro x _ ih =>
      subst heq
      exact SN.intro (fun t' hs => ih (.lam τ t') (.lamCong hs) rfl)

/-- Extracting `SN` of the body of a `Λ`-type abstraction. -/
theorem sn_of_tlam {t : Term} (h : SN (.tlam t)) : SN t := by
  generalize heq : Term.tlam t = a at h
  induction h generalizing t with
  | intro x _ ih =>
      subst heq
      exact SN.intro (fun t' hs => ih (.tlam t') (.tlamCong hs) rfl)

/-- Extracting `SN` of the polymorphic head of a type application. -/
theorem sn_of_tapp {t : Term} {σ : Ty} (h : SN (.tapp t σ)) : SN t := by
  generalize heq : Term.tapp t σ = a at h
  induction h generalizing t σ with
  | intro x _ ih =>
      subst heq
      exact SN.intro (fun t' hs => ih (.tapp t' σ) (.tappCong hs) rfl)

/-- Reflecting `SN` backward along a single term substitution `substTerm0 u t`. -/
theorem sn_of_substTerm0 {u t : Term} (h : SN (substTerm0 u t)) : SN t := by
  generalize heq : substTerm0 u t = a at h
  induction h generalizing t with
  | intro x _ ih =>
      subst heq
      exact SN.intro (fun t' hs => ih (substTerm0 u t') (step_substTerm0 u hs) rfl)

/-- Reflecting `SN` backward along a single type substitution `substTyInTerm0 σ t`. -/
theorem sn_of_substTyInTerm0 {σ : Ty} {t : Term} (h : SN (substTyInTerm0 σ t)) : SN t := by
  generalize heq : substTyInTerm0 σ t = a at h
  induction h generalizing t with
  | intro x _ ih =>
      subst heq
      exact SN.intro (fun t' hs => ih (substTyInTerm0 σ t') (step_substTyInTerm0 σ hs) rfl)

/-- `SN` is closed under `λ`-abstraction: `SN t → SN (.lam τ t)`. -/
theorem sn_lam {τ : Ty} {t : Term} (h : SN t) : SN (.lam τ t) := by
  induction h with
  | intro x _ ih =>
      refine SN.intro ?_
      intro y hs
      cases hs with
      | lamCong hstep => exact ih _ hstep

/-- `SN` is closed under `Λ`-type abstraction: `SN t → SN (.tlam t)`. -/
theorem sn_tlam {t : Term} (h : SN t) : SN (.tlam t) := by
  induction h with
  | intro x _ ih =>
      refine SN.intro ?_
      intro y hs
      cases hs with
      | tlamCong hstep => exact ih _ hstep

/-- Neutral terms: variables, applications, and type applications (all terms other than `lam`
and `tlam`). Neutral terms cannot form a top-level `β` or type-`β` redex when placed in function
position. -/
def Neutral : Term → Prop
  | .var _   => True
  | .app _ _ => True
  | .tapp _ _ => True
  | .lam _ _ => False
  | .tlam _  => False

/-- Neutrality of a term variable. -/
theorem neutral_var (x : Nat) : Neutral (.var x) := trivial

/-- Neutrality of a term application. -/
theorem neutral_app (t₁ t₂ : Term) : Neutral (.app t₁ t₂) := trivial

/-- Neutrality of a type application. -/
theorem neutral_tapp (t : Term) (σ : Ty) : Neutral (.tapp t σ) := trivial

/-- One-step reduction from `.app t₁ t₂` when `t₁` is neutral can only be `appL` or `appR`. -/
theorem step_app_of_neutral {t₁ t₂ u : Term} (hn : Neutral t₁) (hs : Step (.app t₁ t₂) u) :
    (∃ t₁', Step t₁ t₁' ∧ u = .app t₁' t₂) ∨ (∃ t₂', Step t₂ t₂' ∧ u = .app t₁ t₂') := by
  cases hs with
  | beta => cases hn
  | appL h => exact Or.inl ⟨_, h, rfl⟩
  | appR h => exact Or.inr ⟨_, h, rfl⟩

/-- One-step reduction from `.tapp t σ` when `t` is neutral can only be `tappCong`. -/
theorem step_tapp_of_neutral {t u : Term} {σ : Ty} (hn : Neutral t) (hs : Step (.tapp t σ) u) :
    ∃ t', Step t t' ∧ u = .tapp t' σ := by
  cases hs with
  | tbeta => cases hn
  | tappCong h => exact ⟨_, h, rfl⟩

/-- Double well-founded induction over two strongly normalizing terms `SN t` and `SN u`. -/
theorem sn_double_ind {P : Term → Term → Prop}
    (hstep : ∀ t u, SN t → SN u →
      (∀ t', Step t t' → P t' u) →
      (∀ u', Step u u' → P t u') → P t u) :
    ∀ {t u : Term}, SN t → SN u → P t u := by
  intro t u ht
  induction ht generalizing u with
  | intro x hx ihx =>
      intro hu
      induction hu with
      | intro y hy ihy =>
          exact hstep x y (Acc.intro x hx) (Acc.intro y hy)
            (fun x' hxx' => ihx x' hxx' (Acc.intro y hy))
            (fun y' hyy' => ihy y' hyy')

/-! ## Section 2: Girard–Reynolds Reducibility Candidates (`CR1`–`CR3`) -/

/-- A **Girard–Reynolds Reducibility Candidate** (`Cand`) is a set of System `F` terms satisfying
the three Girard axioms:
- `cr1`: every member is strongly normalizing (`SN`);
- `cr2`: membership is preserved by one-step `β`-reduction;
- `cr3`: any neutral term whose one-step reducts all lie in the set belongs to the set. -/
structure Cand where
  mem : Term → Prop
  cr1 : ∀ {t}, mem t → SN t
  cr2 : ∀ {t t'}, mem t → Step t t' → mem t'
  cr3 : ∀ {t}, Neutral t → (∀ t', Step t t' → mem t') → mem t

/-- Extensionality for reducibility candidates: two candidates with identical membership predicates
are equal. -/
@[ext] theorem Cand.ext {A B : Cand} (h : ∀ t, A.mem t ↔ B.mem t) : A = B := by
  cases A with
  | mk mA _ _ _ =>
    cases B with
    | mk mB _ _ _ =>
      have hm : mA = mB := funext (fun t => propext (h t))
      subst hm
      rfl

/-- Every reducibility candidate is closed under multi-step reduction `StepStar`. -/
theorem Cand.stepStar (C : Cand) {t t' : Term} (ht : C.mem t) (hs : StepStar t t') : C.mem t' := by
  induction hs with
  | refl _ => exact ht
  | step h1 _ ih => exact ih (C.cr2 ht h1)

/-- Every reducibility candidate contains every term variable `.var x` (by `CR3`, since variables
are neutral and have no reducts). -/
theorem Cand.var_mem (C : Cand) (x : Nat) : C.mem (.var x) :=
  C.cr3 (neutral_var x) (fun _ hs => absurd hs (normal_var x _))

/-- The maximal reducibility candidate `snCand`, consisting of all strongly normalizing terms. -/
def snCand : Cand where
  mem := SN
  cr1 := id
  cr2 := fun h hs => h.step hs
  cr3 := fun _ h => SN.intro h

/-- **Function-space reducibility candidate (`arrowCand A B`)**: the set of terms `t` such that
`t u ∈ B` for every `u ∈ A`. -/
def arrowCand (A B : Cand) : Cand where
  mem t := ∀ u, A.mem u → B.mem (.app t u)
  cr1 := by
    intro t ht
    have happ : B.mem (.app t (.var 0)) := ht (.var 0) (A.var_mem 0)
    exact sn_of_appL (B.cr1 happ)
  cr2 := by
    intro t t' ht hs u hu
    exact B.cr2 (ht u hu) (.appL hs)
  cr3 := by
    intro t hn hred u hu
    have hsu : SN u := A.cr1 hu
    induction hsu with
    | intro y _ ihy =>
        refine B.cr3 (neutral_app t y) ?_
        intro w hw
        rcases step_app_of_neutral hn hw with ⟨t', hst, rfl⟩ | ⟨y', hsy, rfl⟩
        · exact hred t' hst y hu
        · exact ihy y' hsy (A.cr2 hu hsy)

/-- **Impredicative universal reducibility candidate (`allCand F`)**: the set of terms `t` such
that `t [σ] ∈ F C` for *every* reducibility candidate `C : Cand` and every System `F` type `σ`. -/
def allCand (F : Cand → Cand) : Cand where
  mem t := ∀ (C : Cand) (σ : Ty), (F C).mem (.tapp t σ)
  cr1 := by
    intro t ht
    have htapp : (F snCand).mem (.tapp t (.tvar 0)) := ht snCand (.tvar 0)
    exact sn_of_tapp ((F snCand).cr1 htapp)
  cr2 := by
    intro t t' ht hs C σ
    exact (F C).cr2 (ht C σ) (.tappCong hs)
  cr3 := by
    intro t hn hred C σ
    refine (F C).cr3 (neutral_tapp t σ) ?_
    intro w hw
    obtain ⟨t', hst, rfl⟩ := step_tapp_of_neutral hn hw
    exact hred t' hst C σ

/-! ## Section 3: Abstraction and Type-Abstraction Soundness Lemmas -/

/-- **Term-abstraction soundness (`lam_mem_arrowCand`)**: if `t[u/0] ∈ B` for every `u ∈ A`, then
`λ(τ). t ∈ arrowCand A B`. -/
theorem lam_mem_arrowCand {A B : Cand} {τ : Ty} {t : Term}
    (hbody : ∀ u, A.mem u → B.mem (substTerm0 u t)) :
    (arrowCand A B).mem (.lam τ t) := by
  have hst : SN t := sn_of_substTerm0 (B.cr1 (hbody (.var 0) (A.var_mem 0)))
  have hmain : ∀ x y, SN x → SN y →
      (∀ u, A.mem u → B.mem (substTerm0 u x)) → A.mem y →
      B.mem (.app (.lam τ x) y) := by
    intro x y hsx hsy
    refine sn_double_ind
      (P := fun a b => (∀ u, A.mem u → B.mem (substTerm0 u a)) → A.mem b →
        B.mem (.app (.lam τ a) b)) ?_ hsx hsy
    intro a b _ _ iha ihb ha hb
    refine B.cr3 (neutral_app (.lam τ a) b) ?_
    intro w hw
    cases hw with
    | beta => exact ha b hb
    | appL hlam =>
        cases hlam with
        | lamCong ha' =>
            exact iha _ ha' (fun u hu => B.cr2 (ha u hu) (step_substTerm0 u ha')) hb
    | appR hb' =>
        exact ihb _ hb' ha (A.cr2 hb hb')
  intro u hu
  exact hmain t u hst (A.cr1 hu) hbody hu

/-- **Type-abstraction soundness (`tlam_mem_allCand`)**: if `t[σ/0] ∈ F C` for every candidate
`C : Cand` and type `σ : Ty`, then `Λ. t ∈ allCand F`. -/
theorem tlam_mem_allCand {F : Cand → Cand} {t : Term}
    (hbody : ∀ (C : Cand) (σ : Ty), (F C).mem (substTyInTerm0 σ t)) :
    (allCand F).mem (.tlam t) := by
  have hst : SN t := sn_of_substTyInTerm0 ((F snCand).cr1 (hbody snCand (.tvar 0)))
  intro C σ
  induction hst generalizing C σ with
  | intro x _ ih =>
      refine (F C).cr3 (neutral_tapp (.tlam x) σ) ?_
      intro w hw
      cases hw with
      | tbeta => exact hbody C σ
      | tappCong htlam =>
          cases htlam with
          | tlamCong hx' =>
              exact ih _ hx'
                (fun C' σ' => (F C').cr2 (hbody C' σ') (step_substTyInTerm0 σ' hx')) C σ

/-! ## Section 4: Type Interpretation and Semantic Substitution Lemma -/

/-- Candidate-environment interpretation of System `F` types: maps a type `τ` under an environment
`ρ : Nat → Cand` to a Girard–Reynolds reducibility candidate `Cand`. -/
def interpTy (ρ : Nat → Cand) : Ty → Cand
  | .tvar n    => ρ n
  | .arr τ₁ τ₂ => arrowCand (interpTy ρ τ₁) (interpTy ρ τ₂)
  | .all τ     => allCand (fun C => interpTy (consEnv C ρ) τ)

/-- Pointwise extensionality of `interpTy` with respect to the candidate environment. -/
theorem interpTy_ext {ρ₁ ρ₂ : Nat → Cand} (h : ∀ n, ρ₁ n = ρ₂ n) :
    ∀ τ : Ty, interpTy ρ₁ τ = interpTy ρ₂ τ
  | .tvar n    => h n
  | .arr τ₁ τ₂ => by simp [interpTy, interpTy_ext h τ₁, interpTy_ext h τ₂]
  | .all τ     => by
      simp only [interpTy]
      congr 1
      funext C
      apply interpTy_ext
      intro n; cases n with
      | zero => rfl
      | succ k => exact h k

/-- Renaming lemma for `interpTy`: interpreting `renameTy r τ` under `ρ` equals interpreting `τ`
under `ρ ∘ r`. -/
theorem interpTy_renameTy (ρ : Nat → Cand) (r : Nat → Nat) :
    ∀ τ : Ty, interpTy ρ (renameTy r τ) = interpTy (fun n => ρ (r n)) τ
  | .tvar _    => rfl
  | .arr τ₁ τ₂ => by
      simp [renameTy, interpTy, interpTy_renameTy ρ r τ₁, interpTy_renameTy ρ r τ₂]
  | .all τ     => by
      simp only [renameTy, interpTy]
      congr 1
      funext C
      rw [interpTy_renameTy (consEnv C ρ) (upRen r) τ]
      apply interpTy_ext
      intro n; cases n <;> rfl

/-- Special case of `interpTy_renameTy` for shifting under a single binder (`renameTy Nat.succ`). -/
theorem interpTy_renameTy_succ (C : Cand) (ρ : Nat → Cand) (τ : Ty) :
    interpTy (consEnv C ρ) (renameTy Nat.succ τ) = interpTy ρ τ := by
  rw [interpTy_renameTy]
  apply interpTy_ext
  intro n; rfl

/-- Parallel semantic substitution lemma for `interpTy`. -/
theorem interpTy_substTy (ρ : Nat → Cand) (ξ : Nat → Ty) :
    ∀ τ : Ty, interpTy ρ (substTy ξ τ) = interpTy (fun n => interpTy ρ (ξ n)) τ
  | .tvar _    => rfl
  | .arr τ₁ τ₂ => by
      simp [substTy, interpTy, interpTy_substTy ρ ξ τ₁, interpTy_substTy ρ ξ τ₂]
  | .all τ     => by
      simp only [substTy, interpTy]
      congr 1
      funext C
      rw [interpTy_substTy (consEnv C ρ) (upTySubst ξ) τ]
      apply interpTy_ext
      intro n; cases n with
      | zero => rfl
      | succ k => exact interpTy_renameTy_succ C ρ (ξ k)

/-- **Semantic Substitution Lemma for Reducibility Interpretation**:
`interpTy ρ (substTy0 σ τ) = interpTy (consEnv (interpTy ρ σ) ρ) τ`. -/
theorem interpTy_substTy0 (ρ : Nat → Cand) (σ τ : Ty) :
    interpTy ρ (substTy0 σ τ) = interpTy (consEnv (interpTy ρ σ) ρ) τ := by
  unfold substTy0
  rw [interpTy_substTy]
  apply interpTy_ext
  intro n; cases n <;> rfl

/-! ## Section 5: Fundamental Theorem, Strong Normalization, and Consistency -/

/-- **Fundamental Theorem of Girard–Reynolds Logical Relations for System `F`**:
For every typing derivation `HasType Δ Γ t τ`, candidate environment `ρ : Nat → Cand`, parallel
type substitution `ξ : Nat → Ty`, and parallel term substitution `γ : Nat → Term` validating `Γ`
under `ρ` (`∀ i σ, Γ[i]? = some σ → (interpTy ρ σ).mem (γ i)`), the substituted term
`substTerm γ (substTyInTerm ξ t)` belongs to `interpTy ρ τ`. -/
theorem fundamental_theorem_reducibility {Δ : Nat} {Γ : List Ty} {t : Term} {τ : Ty}
    (ht : HasType Δ Γ t τ) :
    ∀ (ρ : Nat → Cand) (ξ : Nat → Ty) (γ : Nat → Term),
      (∀ i σ, Γ[i]? = some σ → (interpTy ρ σ).mem (γ i)) →
      (interpTy ρ τ).mem (substTerm γ (substTyInTerm ξ t)) := by
  induction ht with
  | var hi _ =>
      intro ρ ξ γ hγ
      exact hγ _ _ hi
  | lam _ _ ih =>
      intro ρ ξ γ hγ
      simp only [substTyInTerm, substTerm, interpTy]
      refine lam_mem_arrowCand ?_
      intro u hu
      rw [substTerm0_upTermSubst]
      refine ih ρ ξ (consEnv u γ) ?_
      intro i σ hi
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact hu
      | succ k => exact hγ k σ hi
  | app _ _ ih₁ ih₂ =>
      intro ρ ξ γ hγ
      simp only [substTyInTerm, substTerm]
      exact ih₁ ρ ξ γ hγ _ (ih₂ ρ ξ γ hγ)
  | @tlam Δ₁ Γ₁ body τ₁ _ ih =>
      intro ρ ξ γ hγ
      simp only [substTyInTerm, substTerm, interpTy]
      refine tlam_mem_allCand ?_
      intro C σ
      rw [substTyInTerm0_substTerm_shift_up]
      refine ih (consEnv C ρ) (consEnv σ ξ) γ ?_
      intro i τ' hi
      have hmap : ∀ (xs : List Ty) (j : Nat),
          (xs.map (renameTy Nat.succ))[j]? = (xs[j]?).map (renameTy Nat.succ) := by
        intro xs
        induction xs with
        | nil => intro j; simp
        | cons a tl ihtl =>
            intro j; cases j with
            | zero => rfl
            | succ k => exact ihtl k
      rw [hmap] at hi
      cases hΓ : Γ₁[i]? with
      | none => simp [hΓ] at hi
      | some τ₀ =>
          simp only [hΓ, Option.map_some, Option.some.injEq] at hi
          subst hi
          rw [interpTy_renameTy_succ]
          exact hγ i τ₀ hΓ
  | tapp _ _ ih =>
      intro ρ ξ γ hγ
      simp only [substTyInTerm, substTerm]
      rw [interpTy_substTy0]
      exact ih ρ ξ γ hγ (interpTy ρ _) (substTy ξ _)

/-- **Flagship Theorem 1a (Girard–Reynolds Strong Normalization of System `F`)**:
Every well-typed System `F` term is strongly normalizing (`HasType Δ Γ t τ → SN t`). -/
theorem systemF_strong_normalization {Δ : Nat} {Γ : List Ty} {t : Term} {τ : Ty}
    (ht : HasType Δ Γ t τ) : SN t := by
  have hmem := fundamental_theorem_reducibility ht (fun _ => snCand) Ty.tvar Term.var
    (fun i σ _ => (interpTy (fun _ => snCand) σ).var_mem i)
  rw [substTyInTerm_id, substTerm_id] at hmem
  exact (interpTy (fun _ => snCand) τ).cr1 hmem

/-- **Flagship Theorem 1b (Existence and Uniqueness of Normal Forms for Typed Terms)**:
Every well-typed System `F` term reduces to a unique `β`-normal form of the same type. -/
theorem systemF_unique_normal_form {Δ : Nat} {Γ : List Ty} {t : Term} {τ : Ty}
    (ht : HasType Δ Γ t τ) :
    ∃ v, StepStar t v ∧ Normal v ∧ HasType Δ Γ v τ ∧
      ∀ v', StepStar t v' → Normal v' → v' = v := by
  obtain ⟨v, htv, hnv⟩ := (systemF_strong_normalization ht).exists_normal
  exact ⟨v, htv, hnv, subject_reduction_star ht htv,
    fun v' htv' hnv' => normal_form_unique htv' htv hnv' hnv⟩

/-- No closed term (even with open type variables `Δ`) can inhabit a type variable `.tvar α`. -/
theorem systemF_no_closed_term_of_tvar {Δ : Nat} {α : Nat} :
    ¬ ∃ t : Term, HasType Δ [] t (.tvar α) := by
  rintro ⟨t, ht⟩
  obtain ⟨v, htv, hnv⟩ := (systemF_strong_normalization ht).exists_normal
  have hvt : HasType Δ [] v (.tvar α) := subject_reduction_star ht htv
  rcases progress hvt with hv | ⟨v', hs⟩
  · exact no_value_of_tvar hv hvt
  · exact hnv v' hs

/-- **Flagship Theorem 1c (Logical Consistency of System `F`)**:
There is no closed System `F` term of empty type `VoidF = ∀α. α` (`¬ HasType 0 [] t VoidF`).
Under the Curry–Howard isomorphism, second-order intuitionistic propositional logic is
consistent. -/
theorem systemF_logical_consistency : ¬ ∃ t : Term, HasType 0 [] t VoidF := by
  rintro ⟨t, ht⟩
  obtain ⟨v, htv, hnv⟩ := (systemF_strong_normalization ht).exists_normal
  have hvt : HasType 0 [] v VoidF := subject_reduction_star ht htv
  rcases progress hvt with hv | ⟨v', hs⟩
  · obtain ⟨body, rfl⟩ := canonical_forms_all hv hvt
    cases hvt with
    | tlam hbody => exact systemF_no_closed_term_of_tvar ⟨body, hbody⟩
  · exact hnv v' hs

/-- Pointwise formulation of logical consistency: no term `t` satisfies `HasType 0 [] t VoidF`. -/
theorem systemF_void_uninhabited (t : Term) : ¬ HasType 0 [] t VoidF :=
  fun ht => systemF_logical_consistency ⟨t, ht⟩

end PNP.Reynolds74ReducibilitySNCore
