/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Parigot92LambdaMuSyntaxCore
import PNP.Parigot92SubjectRedConfluenceCore

/-!
# Parigot's `λμ`-Calculus: Classical Natural Deduction, CPS Consistency, and `STLC` Separation

This module establishes the logical, proof-theoretic, semantic, and computational metatheory of
Michel Parigot's classical `λμ`-calculus (*"λμ-Calculus: An algorithmic interpretation of
classical natural deduction"*, LPAR '92, LNCS 624, pp. 190–201, 1992,
`doi:10.1007/bfb0013061`):

1. **Flagship Theorem 3 — Exact Correspondence with Classical Natural Deduction (`NK` / `NK_→`),
   Explicit Classical Proof Terms, and Double-Negation CPS Consistency:**
   - Defines full classical natural deduction `NK` (`→`, `∨`, `⊥`, `RAA`) and pure implicational
     classical natural deduction `NKImp` (`NK_→`), proving exact bi-implications:
     - `parigot92_nk_iff_lambdamu`: `NK Γ A ↔ ∃ t, HasType Γ t A []`,
     - `parigot92_nkImp_iff_lambdamu`: `NKImp Γ A ↔ ∃ t, IsImplicationalTerm t ∧ HasType Γ t A []`.
   - Constructs explicit closed well-typed `λμ` proof terms inhabiting:
     - **Double-Negation Elimination** (`dneTerm : ¬¬A → A`),
     - **Peirce's Law** (`peirceTerm : ((A → B) → A) → A`),
     - **Law of Excluded Middle** (`lemTerm : A ∨ ¬A`),
     - **Propositional Weak Drinker's Principle** (`drinkerPropTerm : A ∨ (A → B)`),
     - **Classical Contraposition** (`contraTerm : (¬B → ¬A) → (A → B)`),
     - **Ex Falso Quodlibet** (`efqTerm : ⊥ → A`).
   - Formalizes simply typed `λ`-calculus (`STLCTerm`, `HasTypeSTLC`) and a product-free
     **Double-Negation CPS Translation** (`cpsValTy`, `cpsCompTy`, `cpsTerm`, `cpsCmd`), proving
     exact type preservation (`parigot92_cps_sound`, `parigot92_cps_sound_cmd`) and deriving
     **Consistency of Parigot's `λμ`-Calculus** (`parigot92_consistent`: `¬ ∃ t, [] ⊢ t : ⊥ | []`,
     and `parigot92_consistent_cmd`: `¬ ∃ c, [] ⊢ c | []`) via constructive `Prop`-denotation of
     `STLC` (`stlc_consistent`).
2. **Flagship Theorem 4 — Strict Separation Over Intuitionistic `STLC` and Kernel-Checked
   `rfl`/`decide` Reduction Traces:**
   - Proves exact coincidence between intuitionistic `STLC` and the `μ`-free `Δ = []` fragment of
     `λμ` (`stlc_embed_iff`, `lambdamu_mufree_eq_stlc`).
   - Proves soundness of `STLC` in the 3-valued Gödel Heyting algebra `G3` (`stlc_g3_sound`),
     refuting intuitionistic inhabitability of Peirce's Law, Double-Negation Elimination, Excluded
     Middle, Weak Drinker's Principle, and Classical Contraposition (`parigot92_strict_separation_stlc`).
   - Implements a sound computable step and reduction-trace verifier (`checkStepFullT`,
     `checkTrace`, `checkTrace_sound`) and certifies concrete `rfl`/`decide` execution traces
     demonstrating structural `μ`-substitution passing one and two arguments through a `μ`-binder
     and Peirce's Law / DNE escaping via continuation invocation (`parigot92_concrete_reduction_traces`).

## Prior Art Credit

The Curry–Howard correspondence between classical natural deduction and `λμ` originates in
Parigot (LPAR '92, `doi:10.1007/bfb0013061`) and strong normalization in Parigot (LICS '93).
Double-negation CPS translations for `λμ` were formulated by Philippe de Groote (1994) and
call-by-value variants by Ong and Stewart (POPL '97). Standard intuitionistic separation via
finite Heyting algebras (including Gödel's 3-valued algebra `G₃`) is classical in proof theory.
Prior mechanizations of variants of `λμ`, CPS translations, and classical logic exist in Coq,
Agda, and Lean.
-/

namespace PNP.Parigot92ClassicalProofsAndCPSTheorem

open PNP.Parigot92LambdaMuSyntaxCore
open PNP.Parigot92SubjectRedConfluenceCore

/-! ## Section 1: Classical Natural Deduction (`NK` & `NK_→`) and Exact Correspondence -/

/-- Classical natural deduction `NK` over intuitionistic hypotheses `Γ` with implication (`→`),
disjunction (`∨`), falsity (`⊥`), and Reductio ad Absurdum (`raa`). -/
inductive NK : Ctx → Ty → Prop where
  -- Hypothesis lookup in `Γ`.
  | var {Γ : Ctx} {x : Nat} {A : Ty} : Γ[x]? = some A → NK Γ A
  -- Implication introduction (`→I`).
  | arrI {Γ : Ctx} {A B : Ty} : NK (A :: Γ) B → NK Γ (.arr A B)
  -- Implication elimination (`→E`).
  | arrE {Γ : Ctx} {A B : Ty} : NK Γ (.arr A B) → NK Γ A → NK Γ B
  -- Left disjunction introduction (`∨I₁`).
  | sumI1 {Γ : Ctx} {A B : Ty} : NK Γ A → NK Γ (.sum A B)
  -- Right disjunction introduction (`∨I₂`).
  | sumI2 {Γ : Ctx} {A B : Ty} : NK Γ B → NK Γ (.sum A B)
  -- Disjunction elimination (`∨E`).
  | sumE {Γ : Ctx} {A B C : Ty} :
      NK Γ (.sum A B) → NK (A :: Γ) C → NK (B :: Γ) C → NK Γ C
  -- Ex Falso Quodlibet (`⊥E`).
  | botE {Γ : Ctx} {A : Ty} : NK Γ .bot → NK Γ A
  -- Classical Reductio ad Absurdum (`RAA`): `Γ, ¬A ⊢ ⊥` implies `Γ ⊢ A`.
  | raa {Γ : Ctx} {A : Ty} : NK (Ty.neg A :: Γ) .bot → NK Γ A

/-- Pure implicational classical natural deduction `NK_→` (`→`, `⊥`, `RAA`). -/
inductive NKImp : Ctx → Ty → Prop where
  -- Hypothesis lookup in `Γ`.
  | var {Γ : Ctx} {x : Nat} {A : Ty} : Γ[x]? = some A → NKImp Γ A
  -- Implication introduction (`→I`).
  | arrI {Γ : Ctx} {A B : Ty} : NKImp (A :: Γ) B → NKImp Γ (.arr A B)
  -- Implication elimination (`→E`).
  | arrE {Γ : Ctx} {A B : Ty} : NKImp Γ (.arr A B) → NKImp Γ A → NKImp Γ B
  -- Ex Falso Quodlibet (`⊥E`).
  | botE {Γ : Ctx} {A : Ty} : NKImp Γ .bot → NKImp Γ A
  -- Classical Reductio ad Absurdum (`RAA`).
  | raa {Γ : Ctx} {A : Ty} : NKImp (Ty.neg A :: Γ) .bot → NKImp Γ A

/-- Context renaming (weakening/exchange/contraction) is admissible in `NK`. -/
theorem nk_ren {Γ Γ' : Ctx} {A : Ty} {σ : Nat → Nat}
    (h : NK Γ A) (hσ : ∀ x T, Γ[x]? = some T → Γ'[σ x]? = some T) :
    NK Γ' A := by
  induction h generalizing Γ' σ with
  | var hx => exact .var (hσ _ _ hx)
  | arrI _ ih => exact .arrI (ih (liftRen_ctx_agree _ hσ))
  | arrE _ _ ihf iha => exact .arrE (ihf hσ) (iha hσ)
  | sumI1 _ ih => exact .sumI1 (ih hσ)
  | sumI2 _ ih => exact .sumI2 (ih hσ)
  | sumE _ _ _ ihs ih₁ ih₂ =>
      exact .sumE (ihs hσ) (ih₁ (liftRen_ctx_agree _ hσ)) (ih₂ (liftRen_ctx_agree _ hσ))
  | botE _ ih => exact .botE (ih hσ)
  | raa _ ih => exact .raa (ih (liftRen_ctx_agree _ hσ))

/-- Context renaming is admissible in pure implicational `NKImp`. -/
theorem nkImp_ren {Γ Γ' : Ctx} {A : Ty} {σ : Nat → Nat}
    (h : NKImp Γ A) (hσ : ∀ x T, Γ[x]? = some T → Γ'[σ x]? = some T) :
    NKImp Γ' A := by
  induction h generalizing Γ' σ with
  | var hx => exact .var (hσ _ _ hx)
  | arrI _ ih => exact .arrI (ih (liftRen_ctx_agree _ hσ))
  | arrE _ _ ihf iha => exact .arrE (ihf hσ) (iha hσ)
  | botE _ ih => exact .botE (ih hσ)
  | raa _ ih => exact .raa (ih (liftRen_ctx_agree _ hσ))

/-- Index map moving position `k` to `0` and shifting `< k` up by `1` (used to pull a newly
introduced negated continuation `¬A` to the head of `Γ ++ (¬A :: Δ.map neg)`). -/
private def pullToHeadFn (k : Nat) (x : Nat) : Nat :=
  if x < k then x + 1 else if x = k then 0 else x

/-- Context lookup agreement for `pullToHeadFn Γ.length`. -/
private theorem pullToHead_agree (Γ Δ' : Ctx) (B : Ty) :
    ∀ x T, (Γ ++ (B :: Δ'))[x]? = some T →
      (B :: (Γ ++ Δ'))[pullToHeadFn Γ.length x]? = some T := by
  intro x T hx
  simp only [pullToHeadFn]
  by_cases h1 : x < Γ.length
  · simp only [h1, ↓reduceIte, List.getElem?_cons_succ]
    rw [List.getElem?_append_left h1] at hx ⊢
    exact hx
  · by_cases h2 : x = Γ.length
    · subst h2
      simp only [h1, ↓reduceIte, List.getElem?_cons_zero]
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hx
      exact hx
    · simp only [h1, h2, ↓reduceIte]
      have hgt : Γ.length < x := by omega
      have hpos : x ≠ 0 := by omega
      cases x with
      | zero => exact False.elim (hpos rfl)
      | succ y =>
          simp only [List.getElem?_cons_succ]
          have hge1 : Γ.length ≤ y + 1 := by omega
          have hge2 : Γ.length ≤ y := by omega
          rw [List.getElem?_append_right hge1] at hx
          rw [List.getElem?_append_right hge2]
          have hsub : y + 1 - Γ.length = (y - Γ.length) + 1 := by omega
          rw [hsub] at hx
          exact hx

mutual
  /-- Soundness of multi-conclusion `λμ` typing into classical natural deduction `NK`:
  `Γ ⊢ t : A | Δ` implies `Γ, ¬Δ ⊢_NK A`. -/
  theorem hasType_to_nk {Γ : Ctx} {t : LMTerm} {A : Ty} {Δ : CoCtx}
      (ht : HasType Γ t A Δ) : NK (Γ ++ Δ.map Ty.neg) A := by
    cases ht with
    | @var _ _ x _ hx =>
        have hlt : x < Γ.length := (List.getElem?_eq_some_iff.mp hx).1
        exact .var (by rw [List.getElem?_append_left hlt]; exact hx)
    | lam ht => exact .arrI (hasType_to_nk ht)
    | app hf hu => exact .arrE (hasType_to_nk hf) (hasType_to_nk hu)
    | mu hc =>
        have ih := hasTypeCmd_to_nk hc
        simp only [List.map_cons] at ih
        exact .raa (nk_ren ih (pullToHead_agree Γ (Δ.map Ty.neg) (Ty.neg A)))
    | inl ht => exact .sumI1 (hasType_to_nk ht)
    | inr ht => exact .sumI2 (hasType_to_nk ht)
    | case hs ht₁ ht₂ =>
        exact .sumE (hasType_to_nk hs) (hasType_to_nk ht₁) (hasType_to_nk ht₂)

  /-- Soundness of multi-conclusion `λμ` command typing into `NK`:
  `Γ ⊢ c | Δ` implies `Γ, ¬Δ ⊢_NK ⊥`. -/
  theorem hasTypeCmd_to_nk {Γ : Ctx} {c : LMCmd} {Δ : CoCtx}
      (hc : HasTypeCmd Γ c Δ) : NK (Γ ++ Δ.map Ty.neg) .bot := by
    cases hc with
    | @cmd _ _ α _ B hα ht =>
        have hlookup : (Γ ++ Δ.map Ty.neg)[Γ.length + α]? = some (Ty.neg B) := by
          rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          simp [List.getElem?_map, hα]
        exact .arrE (.var hlookup) (hasType_to_nk ht)
    | bot ht => exact hasType_to_nk ht
end

mutual
  /-- Soundness of pure implicational `λμ` terms into `NKImp` (`NK_→`). -/
  theorem hasType_imp_to_nkImp {Γ : Ctx} {t : LMTerm} {A : Ty} {Δ : CoCtx}
      (ht : HasType Γ t A Δ) (himp : IsImplicationalTerm t) :
      NKImp (Γ ++ Δ.map Ty.neg) A := by
    cases ht with
    | @var _ _ x _ hx =>
        have hlt : x < Γ.length := (List.getElem?_eq_some_iff.mp hx).1
        exact .var (by rw [List.getElem?_append_left hlt]; exact hx)
    | lam ht => exact .arrI (hasType_imp_to_nkImp ht himp)
    | app hf hu => exact .arrE (hasType_imp_to_nkImp hf himp.1) (hasType_imp_to_nkImp hu himp.2)
    | mu hc =>
        have ih := hasTypeCmd_imp_to_nkImp hc himp
        simp only [List.map_cons] at ih
        exact .raa (nkImp_ren ih (pullToHead_agree Γ (Δ.map Ty.neg) (Ty.neg A)))
    | inl _ => cases himp
    | inr _ => cases himp
    | case _ _ _ => cases himp

  /-- Soundness of pure implicational `λμ` commands into `NKImp`. -/
  theorem hasTypeCmd_imp_to_nkImp {Γ : Ctx} {c : LMCmd} {Δ : CoCtx}
      (hc : HasTypeCmd Γ c Δ) (himp : IsImplicationalCmd c) :
      NKImp (Γ ++ Δ.map Ty.neg) .bot := by
    cases hc with
    | @cmd _ _ α _ B hα ht =>
        have hlookup : (Γ ++ Δ.map Ty.neg)[Γ.length + α]? = some (Ty.neg B) := by
          rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          simp [List.getElem?_map, hα]
        exact .arrE (.var hlookup) (hasType_imp_to_nkImp ht himp)
    | bot ht => exact hasType_imp_to_nkImp ht himp
end

/-- Completeness of `λμ` for classical natural deduction `NK`: every `NK` proof translates to
a well-typed `λμ`-term with empty continuation context `Δ = []`. -/
theorem nk_to_hasType {Γ : Ctx} {A : Ty} (h : NK Γ A) : ∃ t, HasType Γ t A [] := by
  induction h with
  | var hx => exact ⟨.var _, .var hx⟩
  | arrI _ ih =>
      rcases ih with ⟨t, ht⟩
      exact ⟨.lam t, .lam ht⟩
  | arrE _ _ ihf iha =>
      rcases ihf with ⟨f, hf⟩
      rcases iha with ⟨a, ha⟩
      exact ⟨.app f a, .app hf ha⟩
  | sumI1 _ ih =>
      rcases ih with ⟨t, ht⟩
      exact ⟨.inl t, .inl ht⟩
  | sumI2 _ ih =>
      rcases ih with ⟨t, ht⟩
      exact ⟨.inr t, .inr ht⟩
  | sumE _ _ _ ihs ih₁ ih₂ =>
      rcases ihs with ⟨s, hs⟩
      rcases ih₁ with ⟨t₁, ht₁⟩
      rcases ih₂ with ⟨t₂, ht₂⟩
      exact ⟨.case s t₁ t₂, .case hs ht₁ ht₂⟩
  | botE _ ih =>
      rcases ih with ⟨t, ht⟩
      exact ⟨.mu (.bot (shiftMTerm 1 t)), .mu (.bot (hasType_shiftM1 ht))⟩
  | @raa Γ A _ ih =>
      rcases ih with ⟨t, ht⟩
      refine ⟨.mu (.bot (.app (.lam (shiftMTerm 1 t)) (.lam (.mu (.cmd 1 (.var 0)))))), ?_⟩
      refine .mu (.bot (.app (A := Ty.neg A) (.lam (hasType_shiftM1 ht)) ?_))
      exact .lam (.mu (.cmd (A := A) rfl (.var rfl)))

/-- Completeness of the pure implicational `λμ`-fragment for `NK_→` (`NKImp`). -/
theorem nkImp_to_hasType {Γ : Ctx} {A : Ty} (h : NKImp Γ A) :
    ∃ t, IsImplicationalTerm t ∧ HasType Γ t A [] := by
  have hshiftM_imp : ∀ t, IsImplicationalTerm t → IsImplicationalTerm (shiftMTerm 1 t) := by
    intro t ht
    exact renM_preserves_imp (shiftFn 1) t ht
  induction h with
  | var hx => exact ⟨.var _, trivial, .var hx⟩
  | arrI _ ih =>
      rcases ih with ⟨t, himp, ht⟩
      exact ⟨.lam t, himp, .lam ht⟩
  | arrE _ _ ihf iha =>
      rcases ihf with ⟨f, hfi, hf⟩
      rcases iha with ⟨a, hai, ha⟩
      exact ⟨.app f a, ⟨hfi, hai⟩, .app hf ha⟩
  | botE _ ih =>
      rcases ih with ⟨t, himp, ht⟩
      exact ⟨.mu (.bot (shiftMTerm 1 t)), hshiftM_imp t himp, .mu (.bot (hasType_shiftM1 ht))⟩
  | @raa Γ A _ ih =>
      rcases ih with ⟨t, himp, ht⟩
      refine ⟨.mu (.bot (.app (.lam (shiftMTerm 1 t)) (.lam (.mu (.cmd 1 (.var 0)))))),
        ⟨hshiftM_imp t himp, trivial⟩, ?_⟩
      refine .mu (.bot (.app (A := Ty.neg A) (.lam (hasType_shiftM1 ht)) ?_))
      exact .lam (.mu (.cmd (A := A) rfl (.var rfl)))
where
  renM_preserves_imp (σ : Nat → Nat) (t : LMTerm) (ht : IsImplicationalTerm t) :
      IsImplicationalTerm (renMTerm σ t) := by
    cases t with
    | var _ => trivial
    | lam t => exact renM_preserves_imp σ t ht
    | app t u => exact ⟨renM_preserves_imp σ t ht.1, renM_preserves_imp σ u ht.2⟩
    | mu c => exact renMCmd_preserves_imp (liftRen σ) c ht
    | inl _ => cases ht
    | inr _ => cases ht
    | case _ _ _ => cases ht
  renMCmd_preserves_imp (σ : Nat → Nat) (c : LMCmd) (hc : IsImplicationalCmd c) :
      IsImplicationalCmd (renMCmd σ c) := by
    cases c with
    | cmd _ t => exact renM_preserves_imp σ t hc
    | bot t => exact renM_preserves_imp σ t hc

/-- **Flagship Theorem 3a (Exact Correspondence with Classical Natural Deduction `NK`):**
A proposition `A` is provable from `Γ` in classical natural deduction `NK` if and only if
there exists a `λμ`-term `t` typed `Γ ⊢ t : A | []`. -/
theorem parigot92_nk_iff_lambdamu (Γ : Ctx) (A : Ty) :
    NK Γ A ↔ ∃ t, HasType Γ t A [] := by
  constructor
  · exact nk_to_hasType
  · rintro ⟨t, ht⟩
    simpa using hasType_to_nk ht

/-- **Flagship Theorem 3a' (Exact Correspondence with Pure Implicational `NK_→`):**
A proposition `A` is provable from `Γ` in pure implicational classical natural deduction `NK_→`
if and only if there exists a pure implicational `λμ`-term `t` typed `Γ ⊢ t : A | []`. -/
theorem parigot92_nkImp_iff_lambdamu (Γ : Ctx) (A : Ty) :
    NKImp Γ A ↔ ∃ t, IsImplicationalTerm t ∧ HasType Γ t A [] := by
  constructor
  · exact nkImp_to_hasType
  · rintro ⟨t, himp, ht⟩
    simpa using hasType_imp_to_nkImp ht himp

/-! ## Section 2: Explicit Classical Proof Terms in Parigot's `λμ`-Calculus -/

/-- Double-Negation Elimination type: `¬¬A → A`. -/
abbrev dneTy (A : Ty) : Ty := .arr (Ty.neg (Ty.neg A)) A

/-- Explicit `λμ` proof term inhabiting Double-Negation Elimination (`¬¬A → A`):
`λ f. μ α. [⊥] (f (λ x. μ β. [α] x))`. -/
def dneTerm : LMTerm :=
  .lam (.mu (.bot (.app (.var 0) (.lam (.mu (.cmd 1 (.var 0)))))))

/-- `dneTerm` is well-typed with `[] ⊢ dneTerm : ¬¬A → A | []` for every type `A`. -/
theorem hasType_dneTerm (A : Ty) : HasType [] dneTerm (dneTy A) [] := by
  refine .lam (.mu (.bot (.app (A := Ty.neg A) (.var rfl) ?_)))
  exact .lam (.mu (.cmd (A := A) rfl (.var rfl)))

/-- `dneTerm` lies in the pure implicational `λμ`-fragment. -/
theorem isImplicational_dneTerm : IsImplicationalTerm dneTerm := ⟨trivial, trivial⟩

/-- Peirce's Law type: `((A → B) → A) → A`. -/
abbrev peirceTy (A B : Ty) : Ty := .arr (.arr (.arr A B) A) A

/-- Explicit `λμ` proof term inhabiting Peirce's Law (`((A → B) → A) → A`):
`λ f. μ α. [α] (f (λ x. μ β. [α] x))`. -/
def peirceTerm : LMTerm :=
  .lam (.mu (.cmd 0 (.app (.var 0) (.lam (.mu (.cmd 1 (.var 0)))))))

/-- `peirceTerm` is well-typed with `[] ⊢ peirceTerm : ((A → B) → A) → A | []` for all `A, B`. -/
theorem hasType_peirceTerm (A B : Ty) : HasType [] peirceTerm (peirceTy A B) [] := by
  refine .lam (.mu (.cmd (A := A) rfl (.app (A := .arr A B) (.var rfl) ?_)))
  exact .lam (.mu (.cmd (A := A) rfl (.var rfl)))

/-- `peirceTerm` lies in the pure implicational `λμ`-fragment. -/
theorem isImplicational_peirceTerm : IsImplicationalTerm peirceTerm := ⟨trivial, trivial⟩

/-- Law of Excluded Middle type: `A ∨ ¬A`. -/
abbrev lemTy (A : Ty) : Ty := .sum A (Ty.neg A)

/-- Explicit `λμ` proof term inhabiting Excluded Middle (`A ∨ ¬A`):
`μ α. [α] (inr (λ x. μ β. [α] (inl x)))`. -/
def lemTerm : LMTerm :=
  .mu (.cmd 0 (.inr (.lam (.mu (.cmd 1 (.inl (.var 0)))))))

/-- `lemTerm` is well-typed with `[] ⊢ lemTerm : A ∨ ¬A | []` for every type `A`. -/
theorem hasType_lemTerm (A : Ty) : HasType [] lemTerm (lemTy A) [] :=
  .mu (.cmd (A := lemTy A) rfl (.inr (.lam (.mu (.cmd (A := lemTy A) rfl (.inl (.var rfl)))))))

/-- Propositional Weak Drinker's Principle type: `A ∨ (A → B)`. -/
abbrev drinkerPropTy (A B : Ty) : Ty := .sum A (.arr A B)

/-- Explicit `λμ` proof term inhabiting Weak Drinker's Principle (`A ∨ (A → B)`):
`μ α. [α] (inr (λ x. μ β. [α] (inl x)))`. -/
def drinkerPropTerm : LMTerm :=
  .mu (.cmd 0 (.inr (.lam (.mu (.cmd 1 (.inl (.var 0)))))))

/-- `drinkerPropTerm` is well-typed with `[] ⊢ drinkerPropTerm : A ∨ (A → B) | []`. -/
theorem hasType_drinkerPropTerm (A B : Ty) : HasType [] drinkerPropTerm (drinkerPropTy A B) [] :=
  .mu (.cmd (A := drinkerPropTy A B) rfl
    (.inr (.lam (.mu (.cmd (A := drinkerPropTy A B) rfl (.inl (.var rfl)))))))

/-- Classical Contraposition type: `(¬B → ¬A) → (A → B)`. -/
abbrev contraTy (A B : Ty) : Ty := .arr (.arr (Ty.neg B) (Ty.neg A)) (.arr A B)

/-- Explicit `λμ` proof term inhabiting Classical Contraposition (`(¬B → ¬A) → (A → B)`):
`λ f. λ a. μ β. [⊥] (f (λ b. μ γ. [β] b) a)`. -/
def contraTerm : LMTerm :=
  .lam (.lam (.mu (.bot (.app (.app (.var 1) (.lam (.mu (.cmd 1 (.var 0))))) (.var 0)))))

/-- `contraTerm` is well-typed with `[] ⊢ contraTerm : (¬B → ¬A) → (A → B) | []`. -/
theorem hasType_contraTerm (A B : Ty) : HasType [] contraTerm (contraTy A B) [] := by
  refine .lam (.lam (.mu (.bot (.app (A := A) (.app (A := Ty.neg B) (.var rfl) ?_) (.var rfl)))))
  exact .lam (.mu (.cmd (A := B) rfl (.var rfl)))

/-- `contraTerm` lies in the pure implicational `λμ`-fragment. -/
theorem isImplicational_contraTerm : IsImplicationalTerm contraTerm := ⟨⟨trivial, trivial⟩, trivial⟩

/-- Ex Falso Quodlibet type: `⊥ → A`. -/
abbrev efqTy (A : Ty) : Ty := .arr .bot A

/-- Explicit `λμ` proof term inhabiting Ex Falso Quodlibet (`⊥ → A`): `λ x. μ α. [⊥] x`. -/
def efqTerm : LMTerm := .lam (.mu (.bot (.var 0)))

/-- `efqTerm` is well-typed with `[] ⊢ efqTerm : ⊥ → A | []` for every type `A`. -/
theorem hasType_efqTerm (A : Ty) : HasType [] efqTerm (efqTy A) [] :=
  .lam (.mu (.bot (.var (by simp))))

/-! ## Section 3: Simply Typed `λ`-Calculus (`STLC`), Double-Negation CPS, and Consistency -/

/-- Simply typed intuitionistic `λ`-calculus (`STLC`) terms with sums (de Bruijn indices). -/
inductive STLCTerm where
  -- Variable `x`.
  | var : Nat → STLCTerm
  -- Abstraction `λ. e`.
  | lam : STLCTerm → STLCTerm
  -- Application `e₁ e₂`.
  | app : STLCTerm → STLCTerm → STLCTerm
  -- Left injection `inl e`.
  | inl : STLCTerm → STLCTerm
  -- Right injection `inr e`.
  | inr : STLCTerm → STLCTerm
  -- Sum elimination `case s of inl. e₁ | inr. e₂`.
  | case : STLCTerm → STLCTerm → STLCTerm → STLCTerm
  deriving DecidableEq, Repr

/-- Standard intuitionistic typing judgment `Γ ⊢_STLC e : A`. -/
inductive HasTypeSTLC : Ctx → STLCTerm → Ty → Prop where
  -- Variable lookup.
  | var {Γ : Ctx} {x : Nat} {A : Ty} : Γ[x]? = some A → HasTypeSTLC Γ (.var x) A
  -- Function introduction.
  | lam {Γ : Ctx} {e : STLCTerm} {A B : Ty} :
      HasTypeSTLC (A :: Γ) e B → HasTypeSTLC Γ (.lam e) (.arr A B)
  -- Function elimination.
  | app {Γ : Ctx} {e₁ e₂ : STLCTerm} {A B : Ty} :
      HasTypeSTLC Γ e₁ (.arr A B) → HasTypeSTLC Γ e₂ A → HasTypeSTLC Γ (.app e₁ e₂) B
  -- Left injection.
  | inl {Γ : Ctx} {e : STLCTerm} {A B : Ty} :
      HasTypeSTLC Γ e A → HasTypeSTLC Γ (.inl e) (.sum A B)
  -- Right injection.
  | inr {Γ : Ctx} {e : STLCTerm} {A B : Ty} :
      HasTypeSTLC Γ e B → HasTypeSTLC Γ (.inr e) (.sum A B)
  -- Sum elimination.
  | case {Γ : Ctx} {s e₁ e₂ : STLCTerm} {A B C : Ty} :
      HasTypeSTLC Γ s (.sum A B) →
      HasTypeSTLC (A :: Γ) e₁ C →
      HasTypeSTLC (B :: Γ) e₂ C →
      HasTypeSTLC Γ (.case s e₁ e₂) C

/-- Double-negation CPS value-type translation `A*`: product-free call-by-name translation into
pure `STLC` (`(A → B)* = ¬¬A* → ¬¬B*`, `(A ∨ B)* = A* ∨ B*`, `⊥* = ⊥`). -/
def cpsValTy : Ty → Ty
  | .atom n => .atom n
  | .bot => .bot
  | .arr A B => .arr (Ty.neg (Ty.neg (cpsValTy A))) (Ty.neg (Ty.neg (cpsValTy B)))
  | .sum A B => .sum (cpsValTy A) (cpsValTy B)

/-- Double-negation CPS computation type `¬¬A*`. -/
abbrev cpsCompTy (A : Ty) : Ty := Ty.neg (Ty.neg (cpsValTy A))

/-- Double-negation CPS continuation type `¬A*`. -/
abbrev cpsContTy (A : Ty) : Ty := Ty.neg (cpsValTy A)

/-- Shifts an index map `ρ : Nat → Nat` under one newly bound `STLC` `λ`-variable. -/
def shiftEnv (ρ : Nat → Nat) : Nat → Nat := fun n => ρ n + 1

/-- Extends an index map `ρ : Nat → Nat` with a new `STLC` binder at index `0`. -/
def pushEnv (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

mutual
  /-- Double-negation CPS translation of `λμ`-terms into `STLCTerm` under index maps `(ρL, ρM)`. -/
  def cpsTerm (ρL ρM : Nat → Nat) : LMTerm → STLCTerm
    | .var x => .var (ρL x)
    | .lam t =>
        .lam (.app (.var 0)
          (.lam (cpsTerm (pushEnv (shiftEnv ρL)) (shiftEnv (shiftEnv ρM)) t)))
    | .app t u =>
        .lam (.app (cpsTerm (shiftEnv ρL) (shiftEnv ρM) t)
          (.lam (.app (.app (.var 0)
            (cpsTerm (shiftEnv (shiftEnv ρL)) (shiftEnv (shiftEnv ρM)) u)) (.var 1))))
    | .mu c =>
        .lam (cpsCmd (shiftEnv ρL) (pushEnv ρM) c)
    | .inl t =>
        .lam (.app (cpsTerm (shiftEnv ρL) (shiftEnv ρM) t)
          (.lam (.app (.var 1) (.inl (.var 0)))))
    | .inr t =>
        .lam (.app (cpsTerm (shiftEnv ρL) (shiftEnv ρM) t)
          (.lam (.app (.var 1) (.inr (.var 0)))))
    | .case s t₁ t₂ =>
        let ρL4 := pushEnv (shiftEnv (shiftEnv (shiftEnv ρL)))
        let ρM4 := shiftEnv (shiftEnv (shiftEnv (shiftEnv ρM)))
        let valWrap : STLCTerm := .lam (.app (.var 0) (.var 1))
        .lam (.app (cpsTerm (shiftEnv ρL) (shiftEnv ρM) s)
          (.lam (.case (.var 0)
            (.app (.app (.lam (cpsTerm ρL4 ρM4 t₁)) valWrap) (.var 2))
            (.app (.app (.lam (cpsTerm ρL4 ρM4 t₂)) valWrap) (.var 2)))))

  /-- Double-negation CPS translation of `λμ`-commands into `STLCTerm` of type `⊥`. -/
  def cpsCmd (ρL ρM : Nat → Nat) : LMCmd → STLCTerm
    | .cmd α t => .app (cpsTerm ρL ρM t) (.var (ρM α))
    | .bot t => .app (cpsTerm ρL ρM t) (.lam (.var 0))
end

/-- Top-level CPS translation of a `λμ`-term in context `Γ` (of length `n`) and `Δ`. -/
def cpsTermTop (n : Nat) (t : LMTerm) : STLCTerm :=
  cpsTerm id (fun α => n + α) t

/-- Top-level CPS translation of a `λμ`-command in context `Γ` (of length `n`) and `Δ`. -/
def cpsCmdTop (n : Nat) (c : LMCmd) : STLCTerm :=
  cpsCmd id (fun α => n + α) c

/-- Helper: shifting an environment map preserves typing agreement under prepending `T :: Ξ`. -/
private theorem shiftEnv_agree {Γ Ξ : Ctx} {f : Ty → Ty} {ρ : Nat → Nat} (T : Ty)
    (h : ∀ x A, Γ[x]? = some A → Ξ[ρ x]? = some (f A)) :
    ∀ x A, Γ[x]? = some A → (T :: Ξ)[shiftEnv ρ x]? = some (f A) :=
  fun x A hx => h x A hx

/-- Helper: pushing an environment map preserves typing agreement under prepending `f T :: Ξ`. -/
private theorem pushEnv_agree {Γ Ξ : Ctx} {f : Ty → Ty} {ρ : Nat → Nat} (T : Ty)
    (h : ∀ x A, Γ[x]? = some A → Ξ[ρ x]? = some (f A)) :
    ∀ x A, (T :: Γ)[x]? = some A → (f T :: Ξ)[pushEnv ρ x]? = some (f A) := by
  intro x A hx
  cases x with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx; rfl
  | succ x => exact h x A hx

mutual
  /-- Generalized CPS type-preservation theorem on terms. -/
  theorem cpsTerm_sound_gen {Γ : Ctx} {t : LMTerm} {A : Ty} {Δ : CoCtx}
      {Ξ : Ctx} {ρL ρM : Nat → Nat}
      (ht : HasType Γ t A Δ)
      (hL : ∀ x T, Γ[x]? = some T → Ξ[ρL x]? = some (cpsCompTy T))
      (hM : ∀ α T, Δ[α]? = some T → Ξ[ρM α]? = some (cpsContTy T)) :
      HasTypeSTLC Ξ (cpsTerm ρL ρM t) (cpsCompTy A) := by
    cases ht with
    | var hx => exact .var (hL _ _ hx)
    | lam hbody =>
        rename_i body A₁ B₁
        refine .lam (.app (A := cpsValTy (.arr A₁ B₁)) (.var rfl) (.lam ?_))
        exact cpsTerm_sound_gen hbody
          (pushEnv_agree A₁ (shiftEnv_agree _ hL))
          (shiftEnv_agree _ (shiftEnv_agree _ hM))
    | app hf hu =>
        rename_i t₁ t₂ A₁
        refine .lam (.app (A := cpsContTy (.arr A₁ A))
          (cpsTerm_sound_gen hf (shiftEnv_agree _ hL) (shiftEnv_agree _ hM))
          (.lam (.app (A := cpsContTy A)
            (.app (A := cpsCompTy A₁) (.var rfl) ?_) (.var rfl))))
        exact cpsTerm_sound_gen hu
          (shiftEnv_agree _ (shiftEnv_agree _ hL))
          (shiftEnv_agree _ (shiftEnv_agree _ hM))
    | mu hc =>
        refine .lam ?_
        exact cpsCmd_sound_gen hc (shiftEnv_agree _ hL) (pushEnv_agree A hM)
    | inl hbody =>
        rename_i body A₁ B₁
        refine .lam (.app (A := cpsContTy A₁)
          (cpsTerm_sound_gen hbody (shiftEnv_agree _ hL) (shiftEnv_agree _ hM))
          (.lam (.app (A := cpsValTy (.sum A₁ B₁)) (.var rfl) (.inl (.var rfl)))))
    | inr hbody =>
        rename_i body A₁ B₁
        refine .lam (.app (A := cpsContTy B₁)
          (cpsTerm_sound_gen hbody (shiftEnv_agree _ hL) (shiftEnv_agree _ hM))
          (.lam (.app (A := cpsValTy (.sum A₁ B₁)) (.var rfl) (.inr (.var rfl)))))
    | case hs ht₁ ht₂ =>
        rename_i s t₁ t₂ A₁ B₁
        refine .lam (.app (A := cpsContTy (.sum A₁ B₁))
          (cpsTerm_sound_gen hs (shiftEnv_agree _ hL) (shiftEnv_agree _ hM))
          (.lam (.case (A := cpsValTy A₁) (B := cpsValTy B₁) (.var rfl) ?_ ?_)))
        · refine .app (A := cpsContTy A)
            (.app (A := cpsCompTy A₁) (.lam ?_)
              (.lam (.app (A := cpsValTy A₁) (.var rfl) (.var rfl))))
            (.var rfl)
          exact cpsTerm_sound_gen ht₁
            (pushEnv_agree A₁ (shiftEnv_agree _ (shiftEnv_agree _ (shiftEnv_agree _ hL))))
            (shiftEnv_agree _ (shiftEnv_agree _ (shiftEnv_agree _ (shiftEnv_agree _ hM))))
        · refine .app (A := cpsContTy A)
            (.app (A := cpsCompTy B₁) (.lam ?_)
              (.lam (.app (A := cpsValTy B₁) (.var rfl) (.var rfl))))
            (.var rfl)
          exact cpsTerm_sound_gen ht₂
            (pushEnv_agree B₁ (shiftEnv_agree _ (shiftEnv_agree _ (shiftEnv_agree _ hL))))
            (shiftEnv_agree _ (shiftEnv_agree _ (shiftEnv_agree _ (shiftEnv_agree _ hM))))

  /-- Generalized CPS type-preservation theorem on commands. -/
  theorem cpsCmd_sound_gen {Γ : Ctx} {c : LMCmd} {Δ : CoCtx}
      {Ξ : Ctx} {ρL ρM : Nat → Nat}
      (hc : HasTypeCmd Γ c Δ)
      (hL : ∀ x T, Γ[x]? = some T → Ξ[ρL x]? = some (cpsCompTy T))
      (hM : ∀ α T, Δ[α]? = some T → Ξ[ρM α]? = some (cpsContTy T)) :
      HasTypeSTLC Ξ (cpsCmd ρL ρM c) .bot := by
    cases hc with
    | @cmd _ _ α _ B hα ht =>
        exact .app (A := cpsContTy B) (cpsTerm_sound_gen ht hL hM) (.var (hM _ _ hα))
    | bot ht =>
        exact .app (A := cpsContTy .bot) (cpsTerm_sound_gen ht hL hM) (.lam (.var rfl))
end

/-- **Flagship Theorem 3b (Exact Double-Negation CPS Translation Soundness, Terms):**
Every well-typed `λμ`-term `Γ ⊢ t : A | Δ` translates into a well-typed `STLC` term
`¬¬Γ*, ¬Δ* ⊢_STLC cpsTermTop |Γ| t : ¬¬A*`. -/
theorem parigot92_cps_sound {Γ : Ctx} {t : LMTerm} {A : Ty} {Δ : CoCtx}
    (ht : HasType Γ t A Δ) :
    HasTypeSTLC (Γ.map cpsCompTy ++ Δ.map cpsContTy) (cpsTermTop Γ.length t) (cpsCompTy A) := by
  refine cpsTerm_sound_gen ht ?_ ?_
  · intro x T hx
    simp only [id_eq]
    have hlt : x < (Γ.map cpsCompTy).length := by
      simp [(List.getElem?_eq_some_iff.mp hx).1]
    rw [List.getElem?_append_left hlt]
    simp [List.getElem?_map, hx]
  · intro α T hα
    have hlen : (Γ.map cpsCompTy).length = Γ.length := List.length_map _
    rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
    simp [List.getElem?_map, hα]

/-- **Flagship Theorem 3b' (Exact Double-Negation CPS Translation Soundness, Commands):**
Every well-typed `λμ`-command `Γ ⊢ c | Δ` translates into a well-typed `STLC` proof of `⊥`
in context `¬¬Γ*, ¬Δ*`. -/
theorem parigot92_cps_sound_cmd {Γ : Ctx} {c : LMCmd} {Δ : CoCtx}
    (hc : HasTypeCmd Γ c Δ) :
    HasTypeSTLC (Γ.map cpsCompTy ++ Δ.map cpsContTy) (cpsCmdTop Γ.length c) .bot := by
  refine cpsCmd_sound_gen hc ?_ ?_
  · intro x T hx
    simp only [id_eq]
    have hlt : x < (Γ.map cpsCompTy).length := by
      simp [(List.getElem?_eq_some_iff.mp hx).1]
    rw [List.getElem?_append_left hlt]
    simp [List.getElem?_map, hx]
  · intro α T hα
    have hlen : (Γ.map cpsCompTy).length = Γ.length := List.length_map _
    rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
    simp [List.getElem?_map, hα]

/-- Constructive `Prop`-denotation of `STLC` types mapping `⊥` to `False`. -/
def evalSTLC : Ty → Prop
  | .atom _ => True
  | .bot => False
  | .arr A B => evalSTLC A → evalSTLC B
  | .sum A B => evalSTLC A ∨ evalSTLC B

/-- Constructive soundness of `HasTypeSTLC` in `Prop`. -/
theorem stlc_prop_sound {Γ : Ctx} {e : STLCTerm} {A : Ty}
    (he : HasTypeSTLC Γ e A) (hΓ : ∀ (x : Nat) (T : Ty), Γ[x]? = some T → evalSTLC T) :
    evalSTLC A := by
  induction he with
  | var hx => exact hΓ _ _ hx
  | lam _ ih =>
      intro ha
      refine ih ?_
      intro x T hx
      cases x with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx; exact ha
      | succ x => exact hΓ x T hx
  | app _ _ ihf iha => exact ihf hΓ (iha hΓ)
  | inl _ ih => exact Or.inl (ih hΓ)
  | inr _ ih => exact Or.inr (ih hΓ)
  | case _ _ _ ihs ih₁ ih₂ =>
      rcases ihs hΓ with ha | hb
      · refine ih₁ ?_
        intro x T hx
        cases x with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
            subst hx; exact ha
        | succ x => exact hΓ x T hx
      · refine ih₂ ?_
        intro x T hx
        cases x with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
            subst hx; exact hb
        | succ x => exact hΓ x T hx

/-- Consistency of `STLC`: no closed `STLC` term inhabits `⊥`. -/
theorem stlc_consistent : ¬ ∃ e, HasTypeSTLC [] e .bot := by
  rintro ⟨e, he⟩
  exact stlc_prop_sound he (fun _ _ h => by cases h)

/-- **Flagship Theorem 3c (Consistency of Parigot's `λμ`-Calculus via CPS):**
No closed `λμ`-term inhabits `⊥` under empty contexts (`¬ ∃ t, [] ⊢ t : ⊥ | []`). -/
theorem parigot92_consistent : ¬ ∃ t, HasType [] t .bot [] := by
  rintro ⟨t, ht⟩
  have hcps : HasTypeSTLC [] (cpsTermTop 0 t) (cpsCompTy .bot) := by
    simpa using parigot92_cps_sound ht
  have hbot : HasTypeSTLC [] (.app (cpsTermTop 0 t) (.lam (.var 0))) .bot :=
    .app (A := Ty.neg .bot) hcps (.lam (.var rfl))
  exact stlc_consistent ⟨_, hbot⟩

/-- **Consistency of Parigot's `λμ`-Calculus (Commands):**
No closed `λμ`-command is well-typed under empty contexts (`¬ ∃ c, [] ⊢ c | []`). -/
theorem parigot92_consistent_cmd : ¬ ∃ c, HasTypeCmd [] c [] := by
  rintro ⟨c, hc⟩
  have hcps : HasTypeSTLC [] (cpsCmdTop 0 c) .bot := by
    simpa using parigot92_cps_sound_cmd hc
  exact stlc_consistent ⟨_, hcps⟩

/-! ## Section 4: Strict Separation Over Intuitionistic `STLC` (`G₃` Heyting Algebra) -/

/-- Canonical embedding of intuitionistic `STLCTerm` into `μ`-free `LMTerm`. -/
def embedSTLC : STLCTerm → LMTerm
  | .var x => .var x
  | .lam e => .lam (embedSTLC e)
  | .app e₁ e₂ => .app (embedSTLC e₁) (embedSTLC e₂)
  | .inl e => .inl (embedSTLC e)
  | .inr e => .inr (embedSTLC e)
  | .case s e₁ e₂ => .case (embedSTLC s) (embedSTLC e₁) (embedSTLC e₂)

/-- Every embedded `STLC` term is `μ`-free. -/
theorem isMuFree_embedSTLC (e : STLCTerm) : IsMuFree (embedSTLC e) := by
  induction e with
  | var _ => trivial
  | lam _ ih => exact ih
  | app _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | inl _ ih => exact ih
  | inr _ ih => exact ih
  | case _ _ _ ihs ih₁ ih₂ => exact ⟨ihs, ih₁, ih₂⟩

/-- Forward embedding: every well-typed `STLC` term is well-typed in `λμ` with any `Δ`. -/
theorem hasTypeSTLC_to_hasType {Γ : Ctx} {e : STLCTerm} {A : Ty} {Δ : CoCtx}
    (he : HasTypeSTLC Γ e A) : HasType Γ (embedSTLC e) A Δ := by
  induction he with
  | var hx => exact .var hx
  | lam _ ih => exact .lam ih
  | app _ _ ihf iha => exact .app ihf iha
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihs ih₁ ih₂ => exact .case ihs ih₁ ih₂

/-- Reverse extraction: every `μ`-free well-typed `λμ`-term comes from a well-typed `STLC` term. -/
theorem hasType_mufree_to_stlc {Γ : Ctx} {t : LMTerm} {A : Ty} {Δ : CoCtx}
    (ht : HasType Γ t A Δ) (hmf : IsMuFree t) :
    ∃ e, embedSTLC e = t ∧ HasTypeSTLC Γ e A := by
  cases ht with
  | var hx => exact ⟨.var _, rfl, .var hx⟩
  | lam ht =>
      rcases hasType_mufree_to_stlc ht hmf with ⟨e, rfl, he⟩
      exact ⟨.lam e, rfl, .lam he⟩
  | app hf hu =>
      rcases hasType_mufree_to_stlc hf hmf.1 with ⟨e₁, rfl, he₁⟩
      rcases hasType_mufree_to_stlc hu hmf.2 with ⟨e₂, rfl, he₂⟩
      exact ⟨.app e₁ e₂, rfl, .app he₁ he₂⟩
  | mu _ => cases hmf
  | inl ht =>
      rcases hasType_mufree_to_stlc ht hmf with ⟨e, rfl, he⟩
      exact ⟨.inl e, rfl, .inl he⟩
  | inr ht =>
      rcases hasType_mufree_to_stlc ht hmf with ⟨e, rfl, he⟩
      exact ⟨.inr e, rfl, .inr he⟩
  | case hs ht₁ ht₂ =>
      rcases hasType_mufree_to_stlc hs hmf.1 with ⟨es, rfl, hes⟩
      rcases hasType_mufree_to_stlc ht₁ hmf.2.1 with ⟨e₁, rfl, he₁⟩
      rcases hasType_mufree_to_stlc ht₂ hmf.2.2 with ⟨e₂, rfl, he₂⟩
      exact ⟨.case es e₁ e₂, rfl, .case hes he₁ he₂⟩
termination_by sizeOf t

/-- Injectivity of the canonical `STLC` embedding into `LMTerm`. -/
theorem embedSTLC_inj {e₁ e₂ : STLCTerm} (h : embedSTLC e₁ = embedSTLC e₂) : e₁ = e₂ := by
  induction e₁ generalizing e₂ with
  | var x =>
      cases e₂ <;> simp [embedSTLC] at h
      rw [h]
  | lam e ih =>
      cases e₂ <;> simp [embedSTLC] at h
      exact congrArg STLCTerm.lam (ih h)
  | app f u ihf ihu =>
      cases e₂ <;> simp [embedSTLC] at h
      rw [ihf h.1, ihu h.2]
  | inl e ih =>
      cases e₂ <;> simp [embedSTLC] at h
      exact congrArg STLCTerm.inl (ih h)
  | inr e ih =>
      cases e₂ <;> simp [embedSTLC] at h
      exact congrArg STLCTerm.inr (ih h)
  | case s t₁ t₂ ihs ih₁ ih₂ =>
      cases e₂ <;> simp [embedSTLC] at h
      rw [ihs h.1, ih₁ h.2.1, ih₂ h.2.2]

/-- **Exact Coincidence of `STLC` and the `μ`-Free `Δ = []` Fragment of `λμ` (Term Level):** -/
theorem stlc_embed_iff (Γ : Ctx) (e : STLCTerm) (A : Ty) :
    HasTypeSTLC Γ e A ↔ HasType Γ (embedSTLC e) A [] := by
  constructor
  · exact hasTypeSTLC_to_hasType
  · intro ht
    rcases hasType_mufree_to_stlc ht (isMuFree_embedSTLC e) with ⟨e', heq, he'⟩
    have hinv : e' = e := embedSTLC_inj heq
    subst hinv
    exact he'

/-- **Exact Coincidence of `STLC` and the `μ`-Free `Δ = []` Fragment of `λμ` (Type Inhabitation):** -/
theorem lambdamu_mufree_eq_stlc (Γ : Ctx) (A : Ty) :
    (∃ t, IsMuFree t ∧ HasType Γ t A []) ↔ (∃ e, HasTypeSTLC Γ e A) := by
  constructor
  · rintro ⟨t, hmf, ht⟩
    rcases hasType_mufree_to_stlc ht hmf with ⟨e, _, he⟩
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    exact ⟨embedSTLC e, isMuFree_embedSTLC e, hasTypeSTLC_to_hasType he⟩

/-- Gödel's 3-valued Heyting algebra `G₃ = {0, 1, 2}` (`0 < 1 < 2`):
Heyting implication `a ⇒ b = if a ≤ b then 2 else b`, join `a ∨ b = max a b`, bottom `0`. -/
def evalG3 (env : Nat → Nat) : Ty → Nat
  | .atom n => min (env n) 2
  | .bot => 0
  | .arr A B => if evalG3 env A ≤ evalG3 env B then 2 else evalG3 env B
  | .sum A B => max (evalG3 env A) (evalG3 env B)

/-- Every `evalG3` value lies in `{0, 1, 2}`. -/
theorem evalG3_le_two (env : Nat → Nat) (A : Ty) : evalG3 env A ≤ 2 := by
  induction A with
  | atom n => exact Nat.min_le_right _ _
  | bot => exact Nat.zero_le _
  | arr A B _ ihB =>
      simp only [evalG3]
      split <;> omega
  | sum A B ihA ihB =>
      simp only [evalG3]
      omega

/-- Meet (minimum) of all hypothesis values in a context `Γ` under `evalG3`. -/
def ctxMeetG3 (env : Nat → Nat) : Ctx → Nat
  | [] => 2
  | T :: Γ => min (evalG3 env T) (ctxMeetG3 env Γ)

/-- Every `ctxMeetG3` value lies in `{0, 1, 2}`. -/
theorem ctxMeetG3_le_two (env : Nat → Nat) (Γ : Ctx) : ctxMeetG3 env Γ ≤ 2 := by
  induction Γ with
  | nil => simp [ctxMeetG3]
  | cons T Γ ih => simp only [ctxMeetG3]; omega

/-- Context lookup is bounded below by `ctxMeetG3`. -/
theorem ctxMeetG3_le_lookup (env : Nat → Nat) {Γ : Ctx} {x : Nat} {A : Ty}
    (hx : Γ[x]? = some A) : ctxMeetG3 env Γ ≤ evalG3 env A := by
  induction Γ generalizing x with
  | nil => cases hx
  | cons T Γ ih =>
      cases x with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx
          simp only [ctxMeetG3]
          omega
      | succ x =>
          have h := ih hx
          simp only [ctxMeetG3]
          omega

/-- **Soundness of Intuitionistic `STLC` in Gödel's 3-Valued Heyting Algebra `G₃`:**
If `Γ ⊢_STLC e : A`, then `ctxMeetG3 env Γ ≤ evalG3 env A` for every valuation `env`. -/
theorem stlc_g3_sound (env : Nat → Nat) {Γ : Ctx} {e : STLCTerm} {A : Ty}
    (he : HasTypeSTLC Γ e A) : ctxMeetG3 env Γ ≤ evalG3 env A := by
  induction he with
  | var hx => exact ctxMeetG3_le_lookup env hx
  | @lam Γ _ A B _ ih =>
      simp only [ctxMeetG3] at ih
      simp only [evalG3]
      have hle := ctxMeetG3_le_two env Γ
      split <;> omega
  | @app Γ _ _ A B _ _ ihf iha =>
      simp only [evalG3] at ihf
      split at ihf <;> omega
  | inl _ ih =>
      simp only [evalG3]; omega
  | inr _ ih =>
      simp only [evalG3]; omega
  | @case Γ _ _ _ A B C _ _ _ ihs ih₁ ih₂ =>
      simp only [evalG3] at ihs
      simp only [ctxMeetG3] at ih₁ ih₂
      omega

/-- Closed `STLC` theorem validity in `G₃`: every inhabited closed type evaluates to `2` (`⊤`). -/
theorem stlc_closed_evalG3_eq_two (env : Nat → Nat) {e : STLCTerm} {A : Ty}
    (he : HasTypeSTLC [] e A) : evalG3 env A = 2 := by
  have h1 := stlc_g3_sound env he
  have h2 := evalG3_le_two env A
  simp only [ctxMeetG3] at h1
  omega

/-- Valuation `env₁`: `X₀ ↦ 1`, `X_n ↦ 0` (`n ≠ 0`), refuting Peirce, DNE, LEM, and Drinker. -/
def g3Env1 : Nat → Nat | 0 => 1 | _ + 1 => 0

/-- Valuation `env₂`: `X₀ ↦ 2`, `X_n ↦ 1` (`n ≠ 0`), refuting Classical Contraposition. -/
def g3Env2 : Nat → Nat | 0 => 2 | _ + 1 => 1

/-- **Flagship Theorem 4a (Strict Separation of Parigot's `λμ` Over Intuitionistic `STLC`):**
Peirce's Law, Double-Negation Elimination, Excluded Middle, Weak Drinker's Principle, and
Classical Contraposition are all inhabited by closed `λμ`-terms (`Δ = []`), yet NONE of them are
inhabitable in intuitionistic `STLC` (nor by any `μ`-free `λμ`-term). -/
theorem parigot92_strict_separation_stlc :
    let X₀ := Ty.atom 0
    let X₁ := Ty.atom 1
    -- All five classical principles are inhabited in `λμ` with `Δ = []`:
    (HasType [] peirceTerm (peirceTy X₀ X₁) [] ∧
     HasType [] dneTerm (dneTy X₀) [] ∧
     HasType [] lemTerm (lemTy X₀) [] ∧
     HasType [] drinkerPropTerm (drinkerPropTy X₀ X₁) [] ∧
     HasType [] contraTerm (contraTy X₀ X₁) []) ∧
    -- None of the five are inhabitable in intuitionistic `STLC`:
    ((¬ ∃ e, HasTypeSTLC [] e (peirceTy X₀ X₁)) ∧
     (¬ ∃ e, HasTypeSTLC [] e (dneTy X₀)) ∧
     (¬ ∃ e, HasTypeSTLC [] e (lemTy X₀)) ∧
     (¬ ∃ e, HasTypeSTLC [] e (drinkerPropTy X₀ X₁)) ∧
     (¬ ∃ e, HasTypeSTLC [] e (contraTy X₀ X₁))) ∧
    -- Equivalently, no `μ`-free `λμ`-term inhabits Peirce's Law:
    (¬ ∃ t, IsMuFree t ∧ HasType [] t (peirceTy X₀ X₁) []) := by
  refine ⟨⟨hasType_peirceTerm _ _, hasType_dneTerm _, hasType_lemTerm _,
           hasType_drinkerPropTerm _ _, hasType_contraTerm _ _⟩,
          ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨e, he⟩
    have h := stlc_closed_evalG3_eq_two g3Env1 he
    simp [g3Env1, evalG3] at h
  · rintro ⟨e, he⟩
    have h := stlc_closed_evalG3_eq_two g3Env1 he
    simp [g3Env1, evalG3] at h
  · rintro ⟨e, he⟩
    have h := stlc_closed_evalG3_eq_two g3Env1 he
    simp [g3Env1, evalG3] at h
  · rintro ⟨e, he⟩
    have h := stlc_closed_evalG3_eq_two g3Env1 he
    simp [g3Env1, evalG3] at h
  · rintro ⟨e, he⟩
    have h := stlc_closed_evalG3_eq_two g3Env2 he
    simp [g3Env2, evalG3] at h
  · rintro ⟨t, hmf, ht⟩
    rcases hasType_mufree_to_stlc ht hmf with ⟨e, _, he⟩
    have h := stlc_closed_evalG3_eq_two g3Env1 he
    simp [g3Env1, evalG3] at h

/-! ## Section 5: Computable Step/Trace Verifier & Kernel-Checked `rfl`/`decide` Reduction Traces -/

mutual
  /-- Computable checker certifying that `t → t'` is a valid one-step full Parigot reduction
  (`β`-arrow, `β`-sum, structural `μ`, renaming `ρ`, simplification `θ`, or congruence). -/
  def checkStepFullT : LMTerm → LMTerm → Bool
    | .app (.lam body) u, t' =>
        decide (t' = substL0 body u) ||
        match t' with
        | .app (.lam body') u' =>
            (decide (u' = u) && checkStepFullT body body') ||
            (decide (body' = body) && checkStepFullT u u')
        | _ => false
    | .app (.mu c) u, t' =>
        decide (t' = .mu (substStruct1Cmd 0 (shiftMTerm 1 u) c)) ||
        match t' with
        | .app (.mu c') u' =>
            (decide (u' = u) && checkStepFullC c c') ||
            (decide (c' = c) && checkStepFullT u u')
        | _ => false
    | .app t u, .app t' u' =>
        (decide (u' = u) && checkStepFullT t t') ||
        (decide (t' = t) && checkStepFullT u u')
    | .lam body, .lam body' => checkStepFullT body body'
    | .mu (.cmd 0 body), t' =>
        (decide (hasFreeM 0 body = false) && decide (t' = unshiftMTerm body)) ||
        match t' with
        | .mu c' => checkStepFullC (.cmd 0 body) c'
        | _ => false
    | .mu c, .mu c' => checkStepFullC c c'
    | .inl v, .inl v' => checkStepFullT v v'
    | .inr v, .inr v' => checkStepFullT v v'
    | .case (.inl v) t₁ t₂, t' =>
        decide (t' = substL0 t₁ v) ||
        match t' with
        | .case (.inl v') t₁' t₂' =>
            (decide (t₁' = t₁) && decide (t₂' = t₂) && checkStepFullT v v') ||
            (decide (v' = v) && decide (t₂' = t₂) && checkStepFullT t₁ t₁') ||
            (decide (v' = v) && decide (t₁' = t₁) && checkStepFullT t₂ t₂')
        | _ => false
    | .case (.inr v) t₁ t₂, t' =>
        decide (t' = substL0 t₂ v) ||
        match t' with
        | .case (.inr v') t₁' t₂' =>
            (decide (t₁' = t₁) && decide (t₂' = t₂) && checkStepFullT v v') ||
            (decide (v' = v) && decide (t₂' = t₂) && checkStepFullT t₁ t₁') ||
            (decide (v' = v) && decide (t₁' = t₁) && checkStepFullT t₂ t₂')
        | _ => false
    | .case s t₁ t₂, .case s' t₁' t₂' =>
        (decide (t₁' = t₁) && decide (t₂' = t₂) && checkStepFullT s s') ||
        (decide (s' = s) && decide (t₂' = t₂) && checkStepFullT t₁ t₁') ||
        (decide (s' = s) && decide (t₁' = t₁) && checkStepFullT t₂ t₂')
    | _, _ => false

  /-- Computable checker certifying that `c → c'` is a valid one-step full Parigot command
  reduction (`ρ` or congruence). -/
  def checkStepFullC : LMCmd → LMCmd → Bool
    | .cmd α (.mu c), c' =>
        decide (c' = renM0Cmd α c) ||
        match c' with
        | .cmd β (.mu d') => decide (β = α) && checkStepFullC c d'
        | _ => false
    | .cmd α t, .cmd β t' => decide (β = α) && checkStepFullT t t'
    | .bot t, .bot t' => checkStepFullT t t'
    | _, _ => false
end

mutual
  /-- Soundness of `checkStepFullT` against `StepFullT`. -/
  theorem checkStepFullT_sound (t t' : LMTerm) (h : checkStepFullT t t' = true) :
      StepFullT t t' := by
    cases t with
    | var _ => cases t' <;> simp [checkStepFullT] at h
    | lam body =>
        cases t' with
        | lam body' => exact .lam (checkStepFullT_sound body body' h)
        | _ => simp [checkStepFullT] at h
    | inl v =>
        cases t' with
        | inl v' => exact .inl (checkStepFullT_sound v v' h)
        | _ => simp [checkStepFullT] at h
    | inr v =>
        cases t' with
        | inr v' => exact .inr (checkStepFullT_sound v v' h)
        | _ => simp [checkStepFullT] at h
    | mu c =>
        cases c with
        | cmd α body =>
            cases α with
            | zero =>
                unfold checkStepFullT at h
                simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
                rcases h with ⟨hfree, rfl⟩ | hcong
                · exact .simpMu body hfree
                · cases t' with
                  | mu c' => exact .mu (checkStepFullC_sound _ _ hcong)
                  | _ => simp at hcong
            | succ α =>
                cases t' with
                | mu c' => exact .mu (checkStepFullC_sound _ _ h)
                | _ => simp [checkStepFullT] at h
        | bot body =>
            cases t' with
            | mu c' => exact .mu (checkStepFullC_sound _ _ h)
            | _ => simp [checkStepFullT] at h
    | app f u =>
        cases f with
        | lam body =>
            simp only [checkStepFullT, Bool.or_eq_true, decide_eq_true_eq] at h
            rcases h with rfl | hcong
            · exact .beta body u
            · cases t' with
              | app f' u' =>
                  cases f' with
                  | lam body' =>
                      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcong
                      rcases hcong with ⟨rfl, hb⟩ | ⟨rfl, hu⟩
                      · exact .appL (.lam (checkStepFullT_sound body body' hb))
                      · exact .appR (checkStepFullT_sound u u' hu)
                  | _ => simp at hcong
              | _ => simp at hcong
        | mu c =>
            simp only [checkStepFullT, Bool.or_eq_true, decide_eq_true_eq] at h
            rcases h with rfl | hcong
            · exact .muApp c u
            · cases t' with
              | app f' u' =>
                  cases f' with
                  | mu c' =>
                      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcong
                      rcases hcong with ⟨rfl, hc⟩ | ⟨rfl, hu⟩
                      · exact .appL (.mu (checkStepFullC_sound c c' hc))
                      · exact .appR (checkStepFullT_sound u u' hu)
                  | _ => simp at hcong
              | _ => simp at hcong
        | _ =>
            cases t' with
            | app f' u' =>
                simp only [checkStepFullT, Bool.or_eq_true, Bool.and_eq_true,
                  decide_eq_true_eq] at h
                rcases h with ⟨rfl, hf⟩ | ⟨rfl, hu⟩
                · exact .appL (checkStepFullT_sound _ f' hf)
                · exact .appR (checkStepFullT_sound u u' hu)
            | _ => simp [checkStepFullT] at h
    | case s t₁ t₂ =>
        cases s with
        | inl v =>
            simp only [checkStepFullT, Bool.or_eq_true, decide_eq_true_eq] at h
            rcases h with rfl | hcong
            · exact .caseInl v t₁ t₂
            · cases t' with
              | case s' t₁' t₂' =>
                  cases s' with
                  | inl v' =>
                      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcong
                      rcases hcong with (⟨⟨rfl, rfl⟩, hv⟩ | ⟨⟨rfl, rfl⟩, h₁⟩) | ⟨⟨rfl, rfl⟩, h₂⟩
                      · exact .caseS (.inl (checkStepFullT_sound v v' hv))
                      · exact .caseL (checkStepFullT_sound t₁ t₁' h₁)
                      · exact .caseR (checkStepFullT_sound t₂ t₂' h₂)
                  | _ => simp at hcong
              | _ => simp at hcong
        | inr v =>
            simp only [checkStepFullT, Bool.or_eq_true, decide_eq_true_eq] at h
            rcases h with rfl | hcong
            · exact .caseInr v t₁ t₂
            · cases t' with
              | case s' t₁' t₂' =>
                  cases s' with
                  | inr v' =>
                      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcong
                      rcases hcong with (⟨⟨rfl, rfl⟩, hv⟩ | ⟨⟨rfl, rfl⟩, h₁⟩) | ⟨⟨rfl, rfl⟩, h₂⟩
                      · exact .caseS (.inr (checkStepFullT_sound v v' hv))
                      · exact .caseL (checkStepFullT_sound t₁ t₁' h₁)
                      · exact .caseR (checkStepFullT_sound t₂ t₂' h₂)
                  | _ => simp at hcong
              | _ => simp at hcong
        | _ =>
            cases t' with
            | case s' t₁' t₂' =>
                simp only [checkStepFullT, Bool.or_eq_true, Bool.and_eq_true,
                  decide_eq_true_eq] at h
                rcases h with (⟨⟨rfl, rfl⟩, hs⟩ | ⟨⟨rfl, rfl⟩, h₁⟩) | ⟨⟨rfl, rfl⟩, h₂⟩
                · exact .caseS (checkStepFullT_sound _ s' hs)
                · exact .caseL (checkStepFullT_sound t₁ t₁' h₁)
                · exact .caseR (checkStepFullT_sound t₂ t₂' h₂)
            | _ => simp [checkStepFullT] at h

  /-- Soundness of `checkStepFullC` against `StepFullC`. -/
  theorem checkStepFullC_sound (c c' : LMCmd) (h : checkStepFullC c c' = true) :
      StepFullC c c' := by
    cases c with
    | cmd α t =>
        cases t with
        | mu d =>
            simp only [checkStepFullC, Bool.or_eq_true, decide_eq_true_eq] at h
            rcases h with rfl | hcong
            · exact .rho α d
            · cases c' with
              | cmd β t' =>
                  cases t' with
                  | mu d' =>
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcong
                      rcases hcong with ⟨rfl, hd⟩
                      exact .cmd (.mu (checkStepFullC_sound d d' hd))
                  | _ => simp at hcong
              | _ => simp at hcong
        | _ =>
            cases c' with
            | cmd β t' =>
                simp only [checkStepFullC, Bool.and_eq_true, decide_eq_true_eq] at h
                rcases h with ⟨rfl, ht⟩
                exact .cmd (checkStepFullT_sound _ t' ht)
            | _ => simp [checkStepFullC] at h
    | bot t =>
        cases c' with
        | bot t' => exact .bot (checkStepFullT_sound t t' h)
        | _ => simp [checkStepFullC] at h
end

/-- Computable multi-step reduction trace checker certifying `t₀ → t₁ → … → t_k`. -/
def checkTrace : LMTerm → List LMTerm → LMTerm → Bool
  | cur, [], target => decide (cur = target)
  | cur, next :: rest, target => checkStepFullT cur next && checkTrace next rest target

/-- Soundness of `checkTrace`: every accepted trace certifies `StepFullStarT start target`. -/
theorem checkTrace_sound (start : LMTerm) (steps : List LMTerm) (target : LMTerm)
    (h : checkTrace start steps target = true) :
    StepFullStarT start target := by
  induction steps generalizing start with
  | nil =>
      simp only [checkTrace, decide_eq_true_eq] at h
      subst h
      exact .refl _
  | cons next rest ih =>
      simp only [checkTrace, Bool.and_eq_true] at h
      exact .head (checkStepFullT_sound start next h.1) (ih next h.2)

/-- Parametric structural `μ`-argument-passing reduction:
`(μ α. [α] (λ x. x)) u ↦_μ μ α. [α] ((λ x. x) (shiftM 1 u)) ↦_β μ α. [α] (shiftM 1 u) ↦_θ u`
for EVERY term `u`. -/
theorem parigot92_mu_pass_arg_parametric (u : LMTerm) :
    StepFullStarT (.app (.mu (.cmd 0 (.lam (.var 0)))) u) u := by
  refine .head (.muApp (.cmd 0 (.lam (.var 0))) u) ?_
  simp only [substStruct1Cmd, substStructCmd, substStructTerm, applySpine, ↓reduceIte]
  refine .head (.mu (.cmd (.beta (.var 0) (shiftMTerm 1 u)))) ?_
  simp only [substL0, substLAt, substLTerm, substLAtFn, ↓reduceIte]
  have hsimp := StepFullT.simpMu (shiftMTerm 1 u) (hasFreeM_shiftMTerm1_zero u)
  rw [unshiftMTerm_shiftMTerm1] at hsimp
  exact .head hsimp (.refl u)

/-- Concrete witness `u₀ := var 7` for `rfl`/`decide` reduction trace verification. -/
def witnessArg0 : LMTerm := .var 7

/-- Concrete witness `u₁ := var 9` for two-argument spine trace verification. -/
def witnessArg1 : LMTerm := .var 9

/-- Explicit reduction trace passing `u₀` through a `μ`-binder (`μ` → `β` → `θ`). -/
def traceMuPassArg : List LMTerm :=
  [ .mu (.cmd 0 (.app (.lam (.var 0)) witnessArg0)),
    .mu (.cmd 0 witnessArg0),
    witnessArg0 ]

/-- Kernel-checked `rfl` certification of `traceMuPassArg`. -/
theorem traceMuPassArg_valid :
    checkTrace (.app (.mu (.cmd 0 (.lam (.var 0)))) witnessArg0) traceMuPassArg witnessArg0 = true :=
  rfl

/-- Explicit reduction trace passing two arguments `u₀, u₁` through a `μ`-binder into `λx.λy.x`
(`μ` → `μ` → `β` → `β` → `θ`). -/
def traceMuPassTwoArgs : List LMTerm :=
  [ .app (.mu (.cmd 0 (.app (.lam (.lam (.var 1))) witnessArg0))) witnessArg1,
    .mu (.cmd 0 (.app (.app (.lam (.lam (.var 1))) witnessArg0) witnessArg1)),
    .mu (.cmd 0 (.app (.lam (.var 8)) witnessArg1)),
    .mu (.cmd 0 witnessArg0),
    witnessArg0 ]

/-- Kernel-checked `rfl` certification of `traceMuPassTwoArgs`. -/
theorem traceMuPassTwoArgs_valid :
    checkTrace (.app (.app (.mu (.cmd 0 (.lam (.lam (.var 1))))) witnessArg0) witnessArg1)
      traceMuPassTwoArgs witnessArg0 = true :=
  rfl

/-- Continuation-invoking argument `λ k. k (var 7)` passed to Peirce's Law. -/
def contInvokeArg : LMTerm := .lam (.app (.var 0) (.var 8))

/-- Explicit reduction trace of `peirceTerm (λ k. k (var 7)) ↦* var 7` exercising
`β` → `β` → `β` → `ρ` (renaming) → `θ` (simplification). -/
def tracePeirceEscape : List LMTerm :=
  [ .mu (.cmd 0 (.app contInvokeArg (.lam (.mu (.cmd 1 (.var 0)))))),
    .mu (.cmd 0 (.app (.lam (.mu (.cmd 1 (.var 0)))) witnessArg0)),
    .mu (.cmd 0 (.mu (.cmd 1 witnessArg0))),
    .mu (.cmd 0 witnessArg0),
    witnessArg0 ]

/-- Kernel-checked `rfl` certification of `tracePeirceEscape`. -/
theorem tracePeirceEscape_valid :
    checkTrace (.app peirceTerm contInvokeArg) tracePeirceEscape witnessArg0 = true :=
  rfl

/-- Explicit reduction trace of `peirceTerm (λ k. var 7) ↦* var 7` exercising direct return
without invoking the captured continuation (`β` → `β` → `θ`). -/
def tracePeirceDirect : List LMTerm :=
  [ .mu (.cmd 0 (.app (.lam (.var 8)) (.lam (.mu (.cmd 1 (.var 0)))))),
    .mu (.cmd 0 witnessArg0),
    witnessArg0 ]

/-- Kernel-checked `rfl` certification of `tracePeirceDirect`. -/
theorem tracePeirceDirect_valid :
    checkTrace (.app peirceTerm (.lam (.var 8))) tracePeirceDirect witnessArg0 = true :=
  rfl

/-- **Flagship Theorem 4b (Kernel-Checked `rfl`/`decide` Reduction Traces):**
Packages parametric structural `μ`-argument passing together with four `rfl`-verified execution
traces (`μ`-pass-1, `μ`-pass-2, Peirce continuation escape, and Peirce direct return) lifted to
`StepFullStarT`. -/
theorem parigot92_concrete_reduction_traces :
    (∀ u : LMTerm, StepFullStarT (.app (.mu (.cmd 0 (.lam (.var 0)))) u) u) ∧
    StepFullStarT (.app (.mu (.cmd 0 (.lam (.var 0)))) witnessArg0) witnessArg0 ∧
    StepFullStarT (.app (.app (.mu (.cmd 0 (.lam (.lam (.var 1))))) witnessArg0) witnessArg1)
      witnessArg0 ∧
    StepFullStarT (.app peirceTerm contInvokeArg) witnessArg0 ∧
    StepFullStarT (.app peirceTerm (.lam (.var 8))) witnessArg0 :=
  ⟨parigot92_mu_pass_arg_parametric,
   checkTrace_sound _ _ _ traceMuPassArg_valid,
   checkTrace_sound _ _ _ traceMuPassTwoArgs_valid,
   checkTrace_sound _ _ _ tracePeirceEscape_valid,
   checkTrace_sound _ _ _ tracePeirceDirect_valid⟩

end PNP.Parigot92ClassicalProofsAndCPSTheorem
