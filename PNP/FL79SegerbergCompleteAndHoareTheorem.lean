/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FL79FiltrationFiniteModelCore

/-!
# Segerberg Axiomatization, Kozen–Parikh Completeness, Hoare Embedding & Non-Compactness

This module formalizes:
1. **Segerberg's Axiomatic Proof System for `PDL` (`PDLProof`)** and its elementary finite
   filtration completeness proof by Dexter Kozen and Rohit Parikh (*An elementary proof of the
   completeness of PDL*, TCS 14(1):113–118, 1981, `doi:10.1016/0304-3975(81)90019-0`).
2. **Pratt–Fischer–Ladner Embedding of Hoare Logic** inside `PDLProof`, encoding structured
   imperative conditionals (`if B then α else β`) and loops (`while B do α`) directly as regular
   programs and deriving all standard Hoare logic proof rules purely syntactically in `PDLProof`.
3. **Failure of Compactness for `PDL` (`fl79_pdl_not_compact`)**: an explicit infinite family
   `Γ = { ⟨a*⟩ p } ∪ { [a^n] ¬p | n : ℕ }` whose every finite subset is satisfiable on a finite
   chain model, yet whose union is unsatisfiable, sharply separating `PDL` from first-order logic
   and basic modal logic `K`.
4. **Kernel-Verified `decide` Concrete Witnesses**: machine-checked `flClosure` sizes,
   `decidePDLValid` certificates for Segerberg axioms (`K`, `Seq`, `Choice`, `Test`, `Mix`,
   `Ind`) and the internalized `while`-loop Hoare rule, and finite countermodels refuting
   `[a*]p → [a]q` and `⟨a*⟩p → p`.

## Prior Art & Attribution

Segerberg (1977) introduced the complete Hilbert axiomatization of PDL; Fischer & Ladner (1979,
`doi:10.1016/0022-0000(79)90046-1`) established the finite model property, decidability, and
Hoare-logic embedding; Kozen & Parikh (1981, `doi:10.1016/0304-3975(81)90019-0`) gave the
elementary completeness proof via maximally consistent subsets of the Fischer–Ladner closure
presented in Harel–Kozen–Tiuryn (2000 *Dynamic Logic*). Related mechanizations exist in Coq
(Doczkal & Smolka), Lean 4 (Gattinger's `pdl`), and `FormalizedFormalLogic/Foundation`.
-/

namespace PNP.FL79SegerbergCompleteAndHoareTheorem

open PNP.FL79PDLSyntaxKripkeCore
open PNP.FL79FiltrationFiniteModelCore

/-! ## Section 1: Segerberg Axiomatic Proof System & Soundness -/

/-- **Segerberg's Axiomatization of Propositional Dynamic Logic (`PDLProof φ`):**
Classical propositional Hilbert axioms (`propK`, `propS`, `propDNE`), normal modal distribution
`modalK`, regular-program equivalences (`axSeq`, `axChoice`, `axTest`, `axMix`), **Segerberg's
Induction Axiom (`axInd`)**, Modus Ponens (`mp`), and Dynamic Necessitation (`nec`). -/
inductive PDLProof : PDLForm → Prop
  | propK (φ ψ : PDLForm) : PDLProof (.imp φ (.imp ψ φ))
  | propS (φ ψ χ : PDLForm) :
      PDLProof (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | propDNE (φ : PDLForm) : PDLProof (.imp (PDLForm.neg (PDLForm.neg φ)) φ)
  | modalK (α : PDLProg) (φ ψ : PDLForm) :
      PDLProof (.imp (.box α (.imp φ ψ)) (.imp (.box α φ) (.box α ψ)))
  | axSeq1 (α β : PDLProg) (φ : PDLForm) :
      PDLProof (.imp (.box (.seq α β) φ) (.box α (.box β φ)))
  | axSeq2 (α β : PDLProg) (φ : PDLForm) :
      PDLProof (.imp (.box α (.box β φ)) (.box (.seq α β) φ))
  | axChoice1 (α β : PDLProg) (φ : PDLForm) :
      PDLProof (.imp (.box (.choice α β) φ) (PDLForm.and (.box α φ) (.box β φ)))
  | axChoice2 (α β : PDLProg) (φ : PDLForm) :
      PDLProof (.imp (PDLForm.and (.box α φ) (.box β φ)) (.box (.choice α β) φ))
  | axTest1 (ψ φ : PDLForm) :
      PDLProof (.imp (.box (.test ψ) φ) (.imp ψ φ))
  | axTest2 (ψ φ : PDLForm) :
      PDLProof (.imp (.imp ψ φ) (.box (.test ψ) φ))
  | axMix1 (α : PDLProg) (φ : PDLForm) :
      PDLProof (.imp (.box (.star α) φ) (PDLForm.and φ (.box α (.box (.star α) φ))))
  | axMix2 (α : PDLProg) (φ : PDLForm) :
      PDLProof (.imp (PDLForm.and φ (.box α (.box (.star α) φ))) (.box (.star α) φ))
  | axInd (α : PDLProg) (φ : PDLForm) :
      PDLProof (.imp (PDLForm.and φ (.box (.star α) (.imp φ (.box α φ)))) (.box (.star α) φ))
  | mp {φ ψ : PDLForm} : PDLProof (.imp φ ψ) → PDLProof φ → PDLProof ψ
  | nec (α : PDLProg) {φ : PDLForm} : PDLProof φ → PDLProof (.box α φ)

/-- **Soundness of Segerberg's Axiomatization (`kp81_segerberg_sound`):**
Every theorem of `PDLProof` is valid across all Kripke models. -/
theorem kp81_segerberg_sound {φ : PDLForm} (h : PDLProof φ) : PDLValid φ := by
  induction h with
  | propK φ ψ => exact pdl_valid_prop_k φ ψ
  | propS φ ψ χ => exact pdl_valid_prop_s φ ψ χ
  | propDNE φ => exact pdl_valid_prop_dne φ
  | modalK α φ ψ => exact pdl_valid_K α φ ψ
  | axSeq1 α β φ =>
    intro W M w; rw [pdlSat_imp]
    exact ((pdlSat_iff M w _ _).mp (pdl_valid_seq α β φ W M w)).mp
  | axSeq2 α β φ =>
    intro W M w; rw [pdlSat_imp]
    exact ((pdlSat_iff M w _ _).mp (pdl_valid_seq α β φ W M w)).mpr
  | axChoice1 α β φ =>
    intro W M w; rw [pdlSat_imp]
    exact ((pdlSat_iff M w _ _).mp (pdl_valid_choice α β φ W M w)).mp
  | axChoice2 α β φ =>
    intro W M w; rw [pdlSat_imp]
    exact ((pdlSat_iff M w _ _).mp (pdl_valid_choice α β φ W M w)).mpr
  | axTest1 ψ φ =>
    intro W M w; rw [pdlSat_imp]
    exact ((pdlSat_iff M w _ _).mp (pdl_valid_test ψ φ W M w)).mp
  | axTest2 ψ φ =>
    intro W M w; rw [pdlSat_imp]
    exact ((pdlSat_iff M w _ _).mp (pdl_valid_test ψ φ W M w)).mpr
  | axMix1 α φ =>
    intro W M w; rw [pdlSat_imp]
    exact ((pdlSat_iff M w _ _).mp (pdl_valid_mix α φ W M w)).mp
  | axMix2 α φ =>
    intro W M w; rw [pdlSat_imp]
    exact ((pdlSat_iff M w _ _).mp (pdl_valid_mix α φ W M w)).mpr
  | axInd α φ => exact pdl_valid_ind α φ
  | mp _ _ ih1 ih2 => exact pdl_valid_mp ih1 ih2
  | nec α _ ih => exact pdl_valid_nec α ih

/-! ## Section 2: Propositional Hilbert Completeness & Modal Derived Rules -/

/-- Local propositional derivability from a finite hypothesis list `Γ`, closing `PDLProof`
theorems and hypotheses under Modus Ponens (without necessitation on local assumptions). -/
inductive PDLProv : List PDLForm → PDLForm → Prop
  | ax {Γ : List PDLForm} {φ : PDLForm} : PDLProof φ → PDLProv Γ φ
  | hyp {Γ : List PDLForm} {φ : PDLForm} : φ ∈ Γ → PDLProv Γ φ
  | mp {Γ : List PDLForm} {φ ψ : PDLForm} :
      PDLProv Γ (.imp φ ψ) → PDLProv Γ φ → PDLProv Γ ψ

/-- Context weakening for `PDLProv`. -/
private theorem pdlProv_weaken {Γ Δ : List PDLForm} {φ : PDLForm}
    (hsub : ∀ x ∈ Γ, x ∈ Δ) (h : PDLProv Γ φ) : PDLProv Δ φ := by
  induction h with
  | ax hp => exact .ax hp
  | hyp hm => exact .hyp (hsub _ hm)
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- Reflexivity of implication in `PDLProof`: `⊢ φ → φ`. -/
private theorem pdlProof_imp_refl (φ : PDLForm) : PDLProof (.imp φ φ) :=
  .mp (.mp (.propS φ (.imp φ φ) φ) (.propK φ (.imp φ φ))) (.propK φ φ)

/-- **Deduction Theorem** for `PDLProv`: `Γ, φ ⊢ ψ` iff `Γ ⊢ φ → ψ`. -/
private theorem pdlProv_deduction {Γ : List PDLForm} {φ ψ : PDLForm}
    (h : PDLProv (φ :: Γ) ψ) : PDLProv Γ (.imp φ ψ) := by
  have aux : ∀ Δ ξ, PDLProv Δ ξ → Δ = φ :: Γ → PDLProv Γ (.imp φ ξ) := by
    intro Δ ξ hD
    induction hD with
    | ax hp => intro _; exact .mp (.ax (.propK _ _)) (.ax hp)
    | hyp hm =>
      intro hEq
      rw [hEq] at hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact .ax (pdlProof_imp_refl _)
      · exact .mp (.ax (.propK _ _)) (.hyp hm')
    | mp _ _ ih1 ih2 =>
      intro hEq
      exact .mp (.mp (.ax (.propS _ _ _)) (ih1 hEq)) (ih2 hEq)
  exact aux (φ :: Γ) ψ h rfl

/-- Empty-context `PDLProv [] φ` coincides with `PDLProof φ`. -/
private theorem pdlProv_nil_iff {φ : PDLForm} : PDLProv [] φ ↔ PDLProof φ := by
  constructor
  · intro h
    have aux : ∀ Δ ξ, PDLProv Δ ξ → Δ = [] → PDLProof ξ := by
      intro Δ ξ hD
      induction hD with
      | ax hp => intro _; exact hp
      | hyp hm => intro hEq; rw [hEq] at hm; cases hm
      | mp _ _ ih1 ih2 => intro hEq; exact .mp (ih1 hEq) (ih2 hEq)
    exact aux [] φ h rfl
  · exact .ax

/-- Propositional truth-table evaluator treating atoms and boxes as propositional variables. -/
private def propEval (v : PDLForm → Bool) : PDLForm → Bool
  | .ff => false
  | .atom p => v (.atom p)
  | .imp φ ψ => (!propEval v φ) || propEval v ψ
  | .box α ψ => v (.box α ψ)

/-- `propEval` equation for derived negation without unfolding subterms inside boxes. -/
private theorem propEval_neg (v : PDLForm → Bool) (φ : PDLForm) :
    propEval v (PDLForm.neg φ) = !propEval v φ := by
  simp [PDLForm.neg, propEval]

/-- `propEval` equation for derived conjunction without unfolding subterms inside boxes. -/
private theorem propEval_and (v : PDLForm → Bool) (φ ψ : PDLForm) :
    propEval v (PDLForm.and φ ψ) = (propEval v φ && propEval v ψ) := by
  simp only [PDLForm.and, PDLForm.neg, propEval]
  cases propEval v φ <;> cases propEval v ψ <;> rfl

/-- `propEval` equation for derived disjunction without unfolding subterms inside boxes. -/
private theorem propEval_or (v : PDLForm → Bool) (φ ψ : PDLForm) :
    propEval v (PDLForm.or φ ψ) = (propEval v φ || propEval v ψ) := by
  simp only [PDLForm.or, PDLForm.neg, propEval]
  cases propEval v φ <;> cases propEval v ψ <;> rfl

/-- `propEval` equation for derived diamond without unfolding subterms inside boxes. -/
private theorem propEval_dia (v : PDLForm → Bool) (α : PDLProg) (φ : PDLForm) :
    propEval v (PDLForm.dia α φ) = !v (.box α (PDLForm.neg φ)) := by
  simp [PDLForm.dia, PDLForm.neg, propEval]

/-- Collects all propositional variables (atoms and top-level boxes) appearing in `φ`. -/
private def propVars : PDLForm → List PDLForm
  | .ff => []
  | .atom p => [.atom p]
  | .imp φ ψ => propVars φ ++ propVars ψ
  | .box α ψ => [.box α ψ]

/-- Signed literal for valuation `v` and variable `x`: `x` if `v x = true`, else `¬x`. -/
private def propLit (v : PDLForm → Bool) (x : PDLForm) : PDLForm :=
  if v x then x else PDLForm.neg x

/-- Helper: `⊢ ⊥ → φ`. -/
private theorem pdlProof_ex_falso (φ : PDLForm) : PDLProof (.imp .ff φ) := by
  apply pdlProv_nil_iff.mp
  apply pdlProv_deduction
  apply PDLProv.mp (.ax (.propDNE φ))
  apply pdlProv_deduction
  exact .hyp (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Helper: `Γ ⊢ ¬φ` implies `Γ ⊢ φ → ψ`. -/
private theorem pdlProv_imp_of_neg {Γ : List PDLForm} {φ ψ : PDLForm}
    (h : PDLProv Γ (PDLForm.neg φ)) : PDLProv Γ (.imp φ ψ) := by
  apply pdlProv_deduction
  have hbot : PDLProv (φ :: Γ) .ff :=
    .mp (pdlProv_weaken (fun _ hx => List.mem_cons_of_mem _ hx) h) (.hyp List.mem_cons_self)
  exact .mp (.ax (pdlProof_ex_falso ψ)) hbot

/-- Helper: `Γ ⊢ ψ` implies `Γ ⊢ φ → ψ`. -/
private theorem pdlProv_imp_of_conseq {Γ : List PDLForm} {φ ψ : PDLForm}
    (h : PDLProv Γ ψ) : PDLProv Γ (.imp φ ψ) :=
  .mp (.ax (.propK ψ φ)) h

/-- Helper: `Γ ⊢ φ` and `Γ ⊢ ¬ψ` imply `Γ ⊢ ¬(φ → ψ)`. -/
private theorem pdlProv_neg_imp {Γ : List PDLForm} {φ ψ : PDLForm}
    (hφ : PDLProv Γ φ) (hnψ : PDLProv Γ (PDLForm.neg ψ)) :
    PDLProv Γ (PDLForm.neg (.imp φ ψ)) := by
  apply pdlProv_deduction
  have hψ : PDLProv (.imp φ ψ :: Γ) ψ :=
    .mp (.hyp List.mem_cons_self)
        (pdlProv_weaken (fun _ hx => List.mem_cons_of_mem _ hx) hφ)
  exact .mp (pdlProv_weaken (fun _ hx => List.mem_cons_of_mem _ hx) hnψ) hψ

/-- Helper: case analysis in `PDLProv`: if `Γ, x ⊢ φ` and `Γ, ¬x ⊢ φ` then `Γ ⊢ φ`. -/
private theorem pdlProv_by_cases {Γ : List PDLForm} {x φ : PDLForm}
    (h1 : PDLProv (x :: Γ) φ) (h2 : PDLProv (PDLForm.neg x :: Γ) φ) : PDLProv Γ φ := by
  apply PDLProv.mp (.ax (.propDNE φ))
  apply pdlProv_deduction
  have h1' : PDLProv (PDLForm.neg φ :: Γ) (PDLForm.neg x) := by
    apply pdlProv_deduction
    have hφ : PDLProv (x :: PDLForm.neg φ :: Γ) φ :=
      pdlProv_weaken (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy')) h1
    exact .mp (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) hφ
  have hφ : PDLProv (PDLForm.neg φ :: Γ) φ :=
    .mp (pdlProv_weaken (fun _ hx => List.mem_cons_of_mem _ hx) (pdlProv_deduction h2)) h1'
  exact .mp (.hyp List.mem_cons_self) hφ

/-- Kalmar's truth-table lemma: if `Γ` contains `propLit v x` for every `x ∈ propVars φ`,
then `Γ ⊢ propLit (fun _ => propEval v φ) φ` (i.e., `φ` if true under `v`, else `¬φ`). -/
private theorem kalmar_eval (v : PDLForm → Bool) :
    ∀ (φ : PDLForm) (Γ : List PDLForm),
      (∀ x ∈ propVars φ, propLit v x ∈ Γ) →
      PDLProv Γ (if propEval v φ then φ else PDLForm.neg φ)
  | .ff, Γ, _ => by
    simp only [propEval, Bool.false_eq_true, ↓reduceIte]
    exact .ax (pdlProof_imp_refl .ff)
  | .atom p, Γ, h => by
    have hm : propLit v (.atom p) ∈ Γ := h (.atom p) (by simp [propVars])
    exact PDLProv.hyp hm
  | .box α ψ, Γ, h => by
    have hm : propLit v (.box α ψ) ∈ Γ := h (.box α ψ) (by simp [propVars])
    exact PDLProv.hyp hm
  | .imp φ₁ φ₂, Γ, h => by
    have ih₁ := kalmar_eval v φ₁ Γ (fun x hx => h x (by simp [propVars, hx]))
    have ih₂ := kalmar_eval v φ₂ Γ (fun x hx => h x (by simp [propVars, hx]))
    rw [propEval]
    cases h1 : propEval v φ₁ <;> cases h2 : propEval v φ₂
    · rw [h1] at ih₁
      simp only [Bool.false_eq_true, ↓reduceIte] at ih₁
      simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
      exact pdlProv_imp_of_neg ih₁
    · rw [h2] at ih₂
      simp only [↓reduceIte] at ih₂
      simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
      exact pdlProv_imp_of_conseq ih₂
    · rw [h1] at ih₁; rw [h2] at ih₂
      simp only [↓reduceIte] at ih₁
      simp only [Bool.false_eq_true, ↓reduceIte] at ih₂
      simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      exact pdlProv_neg_imp ih₁ ih₂
    · rw [h2] at ih₂
      simp only [↓reduceIte] at ih₂
      simp only [Bool.not_true, Bool.false_or, ↓reduceIte]
      exact pdlProv_imp_of_conseq ih₂

/-- Eliminating a list of propositional variables from the hypothesis context via case splits. -/
private theorem kalmar_elim (φ : PDLForm) (ws Γ : List PDLForm)
    (hall : ∀ v : PDLForm → Bool, PDLProv (ws.map (propLit v) ++ Γ) φ) :
    PDLProv Γ φ := by
  induction ws generalizing Γ with
  | nil => exact hall (fun _ => false)
  | cons x xs ih =>
    apply pdlProv_by_cases (x := x)
    · apply ih (x :: Γ)
      intro v
      let v' : PDLForm → Bool := fun y => if y = x then true else v y
      have h := hall v'
      apply pdlProv_weaken _ h
      intro z hz
      simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hz
      rcases hz with rfl | ⟨y, hy, rfl⟩ | hΓ
      · simp [propLit, v']
      · by_cases hyx : y = x
        · subst hyx; simp [propLit, v']
        · have hv : propLit v' y = propLit v y := by simp [propLit, v', hyx]
          rw [hv]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hΓ)
    · apply ih (PDLForm.neg x :: Γ)
      intro v
      let v' : PDLForm → Bool := fun y => if y = x then false else v y
      have h := hall v'
      apply pdlProv_weaken _ h
      intro z hz
      simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hz
      rcases hz with rfl | ⟨y, hy, rfl⟩ | hΓ
      · simp [propLit, v']
      · by_cases hyx : y = x
        · subst hyx; simp [propLit, v']
        · have hv : propLit v' y = propLit v y := by simp [propLit, v', hyx]
          rw [hv]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hΓ)

/-- **Propositional Tautology Completeness inside `PDLProof` (`pdl_of_propTaut`):**
Every propositional tautology (treating atoms and boxes as independent propositional variables)
is provable in `PDLProof`. -/
theorem pdl_of_propTaut {φ : PDLForm} (htaut : ∀ v : PDLForm → Bool, propEval v φ = true) :
    PDLProof φ := by
  apply pdlProv_nil_iff.mp
  apply kalmar_elim φ (propVars φ) []
  intro v
  have hk := kalmar_eval v φ ((propVars φ).map (propLit v) ++ [])
    (fun x hx => List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  rw [htaut v] at hk
  simpa using hk

/-- Derived propositional rules via `pdl_of_propTaut`. -/
private theorem pdl_imp_trans {φ ψ χ : PDLForm}
    (h1 : PDLProof (.imp φ ψ)) (h2 : PDLProof (.imp ψ χ)) : PDLProof (.imp φ χ) := by
  have ht : PDLProof (.imp (.imp φ ψ) (.imp (.imp ψ χ) (.imp φ χ))) := by
    apply pdl_of_propTaut; intro v; simp only [propEval]
    cases propEval v φ <;> cases propEval v ψ <;> cases propEval v χ <;> rfl
  exact .mp (.mp ht h1) h2

/-- Derived rule: `⊢ φ → ψ` and `⊢ φ → χ` imply `⊢ φ → ψ ∧ χ`. -/
private theorem pdl_and_intro_imp {φ ψ χ : PDLForm}
    (h1 : PDLProof (.imp φ ψ)) (h2 : PDLProof (.imp φ χ)) :
    PDLProof (.imp φ (PDLForm.and ψ χ)) := by
  have ht : PDLProof (.imp (.imp φ ψ) (.imp (.imp φ χ) (.imp φ (PDLForm.and ψ χ)))) := by
    apply pdl_of_propTaut; intro v; simp only [PDLForm.and, PDLForm.neg, propEval]
    cases propEval v φ <;> cases propEval v ψ <;> cases propEval v χ <;> rfl
  exact .mp (.mp ht h1) h2

/-- Derived rule: `⊢ φ ∧ ψ → φ`. -/
private theorem pdl_and_left (φ ψ : PDLForm) : PDLProof (.imp (PDLForm.and φ ψ) φ) := by
  apply pdl_of_propTaut; intro v; simp only [PDLForm.and, PDLForm.neg, propEval]
  cases propEval v φ <;> cases propEval v ψ <;> rfl

/-- Derived rule: `⊢ φ ∧ ψ → ψ`. -/
private theorem pdl_and_right (φ ψ : PDLForm) : PDLProof (.imp (PDLForm.and φ ψ) ψ) := by
  apply pdl_of_propTaut; intro v; simp only [PDLForm.and, PDLForm.neg, propEval]
  cases propEval v φ <;> cases propEval v ψ <;> rfl

/-- Derived rule: `⊢ φ → ψ` implies `⊢ ¬ψ → ¬φ`. -/
private theorem pdl_contrapose {φ ψ : PDLForm} (h : PDLProof (.imp φ ψ)) :
    PDLProof (.imp (PDLForm.neg ψ) (PDLForm.neg φ)) := by
  have ht : PDLProof (.imp (.imp φ ψ) (.imp (PDLForm.neg ψ) (PDLForm.neg φ))) := by
    apply pdl_of_propTaut; intro v; simp only [PDLForm.neg, propEval]
    cases propEval v φ <;> cases propEval v ψ <;> rfl
  exact .mp ht h

/-- Derived rule: `⊢ φ → ψ` implies `⊢ [α]φ → [α]ψ` (modal monotonicity). -/
theorem pdl_box_mono {α : PDLProg} {φ ψ : PDLForm} (h : PDLProof (.imp φ ψ)) :
    PDLProof (.imp (.box α φ) (.box α ψ)) :=
  .mp (.modalK α φ ψ) (.nec α h)

/-- Derived rule: `⊢ φ → ψ` implies `⊢ ⟨α⟩φ → ⟨α⟩ψ` (diamond monotonicity). -/
theorem pdl_dia_mono {α : PDLProg} {φ ψ : PDLForm} (h : PDLProof (.imp φ ψ)) :
    PDLProof (.imp (PDLForm.dia α φ) (PDLForm.dia α ψ)) :=
  pdl_contrapose (pdl_box_mono (pdl_contrapose h))

/-- Derived rule: `⊢ [α](φ ∧ ψ) ↔ [α]φ ∧ [α]ψ` (both directions, here right-to-left). -/
private theorem pdl_box_and_intro (α : PDLProg) (φ ψ : PDLForm) :
    PDLProof (.imp (PDLForm.and (.box α φ) (.box α ψ)) (.box α (PDLForm.and φ ψ))) := by
  have h1 : PDLProof (.imp φ (.imp ψ (PDLForm.and φ ψ))) := by
    apply pdl_of_propTaut; intro v; simp only [PDLForm.and, PDLForm.neg, propEval]
    cases propEval v φ <;> cases propEval v ψ <;> rfl
  have h2 : PDLProof (.imp (.box α φ) (.box α (.imp ψ (PDLForm.and φ ψ)))) := pdl_box_mono h1
  have h3 : PDLProof (.imp (.box α (.imp ψ (PDLForm.and φ ψ)))
      (.imp (.box α ψ) (.box α (PDLForm.and φ ψ)))) := .modalK α ψ (PDLForm.and φ ψ)
  have h4 : PDLProof (.imp (.box α φ) (.imp (.box α ψ) (.box α (PDLForm.and φ ψ)))) :=
    pdl_imp_trans h2 h3
  have ht : PDLProof (.imp (.imp (.box α φ) (.imp (.box α ψ) (.box α (PDLForm.and φ ψ))))
      (.imp (PDLForm.and (.box α φ) (.box α ψ)) (.box α (PDLForm.and φ ψ)))) := by
    apply pdl_of_propTaut; intro v; simp only [propEval_and, propEval]
    cases v (.box α φ) <;> cases v (.box α ψ) <;>
      cases v (.box α (PDLForm.and φ ψ)) <;> rfl
  exact .mp ht h4

/-- Derived rule: `⊢ ⟨α⟩(φ ∨ ψ) → ⟨α⟩φ ∨ ⟨α⟩ψ`. -/
private theorem pdl_dia_or_mp (α : PDLProg) (φ ψ : PDLForm) :
    PDLProof (.imp (PDLForm.dia α (PDLForm.or φ ψ))
      (PDLForm.or (PDLForm.dia α φ) (PDLForm.dia α ψ))) := by
  have h1 : PDLProof (.imp (PDLForm.and (PDLForm.neg φ) (PDLForm.neg ψ))
      (PDLForm.neg (PDLForm.or φ ψ))) := by
    apply pdl_of_propTaut; intro v; simp only [propEval_and, propEval_or, propEval_neg, propEval]
    cases propEval v φ <;> cases propEval v ψ <;> rfl
  have h2 : PDLProof (.imp (PDLForm.and (.box α (PDLForm.neg φ)) (.box α (PDLForm.neg ψ)))
      (.box α (PDLForm.neg (PDLForm.or φ ψ)))) :=
    pdl_imp_trans (pdl_box_and_intro α (PDLForm.neg φ) (PDLForm.neg ψ)) (pdl_box_mono h1)
  have ht : PDLProof
      (.imp (.imp (PDLForm.and (.box α (PDLForm.neg φ)) (.box α (PDLForm.neg ψ)))
                  (.box α (PDLForm.neg (PDLForm.or φ ψ))))
            (.imp (PDLForm.dia α (PDLForm.or φ ψ))
                  (PDLForm.or (PDLForm.dia α φ) (PDLForm.dia α ψ)))) := by
    apply pdl_of_propTaut; intro v
    simp only [propEval_dia, propEval_and, propEval_or, propEval]
    cases v (.box α (PDLForm.neg φ)) <;>
      cases v (.box α (PDLForm.neg ψ)) <;>
      cases v (.box α (PDLForm.neg (PDLForm.or φ ψ))) <;> rfl
  exact .mp ht h2

/-- Derived rule: `⊢ ⟨α⟩⊥ → ⊥`. -/
private theorem pdl_dia_ff (α : PDLProg) : PDLProof (.imp (PDLForm.dia α .ff) .ff) := by
  have h1 : PDLProof (.box α (PDLForm.neg .ff)) := .nec α (pdlProof_imp_refl .ff)
  have ht : PDLProof (.imp (.box α (PDLForm.neg .ff)) (.imp (PDLForm.dia α .ff) .ff)) := by
    apply pdl_of_propTaut; intro v; simp only [propEval_dia, propEval]
    cases v (.box α (PDLForm.neg .ff)) <;> rfl
  exact .mp ht h1

/-- Derived rule: `⊢ ⟨α⟩(⋁ L) → ⋁ (L.map (dia α))`. -/
private theorem pdl_dia_bigOr (α : PDLProg) :
    ∀ L : List PDLForm,
      PDLProof (.imp (PDLForm.dia α (PDLForm.bigOr L))
        (PDLForm.bigOr (L.map (PDLForm.dia α))))
  | [] => by simp only [PDLForm.bigOr, List.map_nil]; exact pdl_dia_ff α
  | φ :: rest => by
    simp only [PDLForm.bigOr, List.map_cons]
    have h1 := pdl_dia_or_mp α φ (PDLForm.bigOr rest)
    have ih := pdl_dia_bigOr α rest
    have h2 : PDLProof (.imp (PDLForm.or (PDLForm.dia α φ) (PDLForm.dia α (PDLForm.bigOr rest)))
        (PDLForm.or (PDLForm.dia α φ) (PDLForm.bigOr (rest.map (PDLForm.dia α))))) := by
      have ht : PDLProof
          (.imp (.imp (PDLForm.dia α (PDLForm.bigOr rest))
                      (PDLForm.bigOr (rest.map (PDLForm.dia α))))
                (.imp (PDLForm.or (PDLForm.dia α φ) (PDLForm.dia α (PDLForm.bigOr rest)))
                      (PDLForm.or (PDLForm.dia α φ)
                        (PDLForm.bigOr (rest.map (PDLForm.dia α)))))) := by
        apply pdl_of_propTaut; intro v; simp only [PDLForm.or, PDLForm.neg, propEval]
        cases propEval v (PDLForm.dia α φ) <;>
          cases propEval v (PDLForm.dia α (PDLForm.bigOr rest)) <;>
          cases propEval v (PDLForm.bigOr (rest.map (PDLForm.dia α))) <;> rfl
      exact .mp ht ih
    exact pdl_imp_trans h1 h2

/-- Derived rule: `⊢ bigAnd L → φ` whenever `φ ∈ L`. -/
private theorem pdl_bigAnd_mem :
    ∀ {L : List PDLForm} {φ : PDLForm}, φ ∈ L → PDLProof (.imp (PDLForm.bigAnd L) φ)
  | [], _, h => by cases h
  | ψ :: rest, φ, h => by
    simp only [PDLForm.bigAnd]
    rcases List.mem_cons.mp h with rfl | hm
    · exact pdl_and_left φ (PDLForm.bigAnd rest)
    · exact pdl_imp_trans (pdl_and_right ψ (PDLForm.bigAnd rest)) (pdl_bigAnd_mem hm)

/-- Derived rule: `⊢ φ → bigOr L` whenever `φ ∈ L`. -/
private theorem pdl_mem_bigOr :
    ∀ {L : List PDLForm} {φ : PDLForm}, φ ∈ L → PDLProof (.imp φ (PDLForm.bigOr L))
  | [], _, h => by cases h
  | ψ :: rest, φ, h => by
    simp only [PDLForm.bigOr]
    rcases List.mem_cons.mp h with rfl | hm
    · apply pdl_of_propTaut; intro v; simp only [PDLForm.or, PDLForm.neg, propEval]
      cases propEval v φ <;> cases propEval v (PDLForm.bigOr rest) <;> rfl
    · have ih := pdl_mem_bigOr hm
      have ht : PDLProof (.imp (.imp φ (PDLForm.bigOr rest))
          (.imp φ (PDLForm.or ψ (PDLForm.bigOr rest)))) := by
        apply pdl_of_propTaut; intro v; simp only [PDLForm.or, PDLForm.neg, propEval]
        cases propEval v φ <;> cases propEval v ψ <;>
          cases propEval v (PDLForm.bigOr rest) <;> rfl
      exact .mp ht ih

/-- Derived rule: if `⊢ χ → ψ` for every `χ ∈ L`, then `⊢ bigOr L → ψ`. -/
private theorem pdl_bigOr_elim {ψ : PDLForm} :
    ∀ {L : List PDLForm}, (∀ χ ∈ L, PDLProof (.imp χ ψ)) → PDLProof (.imp (PDLForm.bigOr L) ψ)
  | [], _ => by simp only [PDLForm.bigOr]; exact pdlProof_ex_falso ψ
  | χ :: rest, hall => by
    simp only [PDLForm.bigOr]
    have h1 := hall χ List.mem_cons_self
    have ih := pdl_bigOr_elim (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    have ht : PDLProof (.imp (.imp χ ψ) (.imp (.imp (PDLForm.bigOr rest) ψ)
        (.imp (PDLForm.or χ (PDLForm.bigOr rest)) ψ))) := by
      apply pdl_of_propTaut; intro v; simp only [PDLForm.or, PDLForm.neg, propEval]
      cases propEval v χ <;> cases propEval v (PDLForm.bigOr rest) <;>
        cases propEval v ψ <;> rfl
    exact .mp (.mp ht h1) ih

/-- Derived rule: if `⊢ φ → χ` for every `χ ∈ L`, then `⊢ φ → bigAnd L`. -/
private theorem pdl_bigAnd_intro {φ : PDLForm} :
    ∀ {L : List PDLForm}, (∀ χ ∈ L, PDLProof (.imp φ χ)) → PDLProof (.imp φ (PDLForm.bigAnd L))
  | [], _ => by
    simp only [PDLForm.bigAnd, PDLForm.tt]
    apply pdl_of_propTaut; intro v; simp [propEval]
  | χ :: rest, hall => by
    simp only [PDLForm.bigAnd]
    exact pdl_and_intro_imp (hall χ List.mem_cons_self)
      (pdl_bigAnd_intro (fun x hx => hall x (List.mem_cons_of_mem _ hx)))

/-- Derived rule: `⊢ bigAnd (L.map (.box α)) → [α](bigAnd L)`. -/
private theorem pdl_box_bigAnd (α : PDLProg) :
    ∀ L : List PDLForm,
      PDLProof (.imp (PDLForm.bigAnd (L.map (.box α))) (.box α (PDLForm.bigAnd L)))
  | [] => by
    simp only [List.map_nil, PDLForm.bigAnd]
    have htt : PDLProof (.box α PDLForm.tt) := .nec α (pdlProof_imp_refl .ff)
    exact .mp (.propK _ _) htt
  | φ :: rest => by
    simp only [List.map_cons, PDLForm.bigAnd]
    have ih := pdl_box_bigAnd α rest
    have h1 : PDLProof (.imp (PDLForm.and (.box α φ) (PDLForm.bigAnd (rest.map (.box α))))
        (PDLForm.and (.box α φ) (.box α (PDLForm.bigAnd rest)))) :=
      pdl_and_intro_imp (pdl_and_left _ _)
        (pdl_imp_trans (pdl_and_right _ _) ih)
    exact pdl_imp_trans h1 (pdl_box_and_intro α φ (PDLForm.bigAnd rest))

/-- Derived diamond equivalence for sequential composition: `⊢ ⟨α; β⟩φ → ⟨α⟩⟨β⟩φ`. -/
private theorem pdl_dia_seq_mp (α β : PDLProg) (φ : PDLForm) :
    PDLProof (.imp (PDLForm.dia (.seq α β) φ) (PDLForm.dia α (PDLForm.dia β φ))) := by
  have h1 : PDLProof (.imp (.box α (PDLForm.neg (PDLForm.dia β φ)))
      (.box α (.box β (PDLForm.neg φ)))) := by
    apply pdl_box_mono
    apply pdl_of_propTaut; intro v; simp only [propEval_neg, propEval_dia, propEval]
    cases v (.box β (PDLForm.neg φ)) <;> rfl
  have h2 := pdl_imp_trans h1 (.axSeq2 α β (PDLForm.neg φ))
  exact pdl_contrapose h2

/-- Derived diamond equivalence for choice: `⊢ ⟨α ∪ β⟩φ → ⟨α⟩φ ∨ ⟨β⟩φ`. -/
private theorem pdl_dia_choice_mp (α β : PDLProg) (φ : PDLForm) :
    PDLProof (.imp (PDLForm.dia (.choice α β) φ)
      (PDLForm.or (PDLForm.dia α φ) (PDLForm.dia β φ))) := by
  have h1 := PDLProof.axChoice2 α β (PDLForm.neg φ)
  have ht : PDLProof (.imp (.imp (PDLForm.and (.box α (PDLForm.neg φ)) (.box β (PDLForm.neg φ)))
                                 (.box (.choice α β) (PDLForm.neg φ)))
      (.imp (PDLForm.dia (.choice α β) φ)
            (PDLForm.or (PDLForm.dia α φ) (PDLForm.dia β φ)))) := by
    apply pdl_of_propTaut; intro v
    simp only [propEval_dia, propEval_and, propEval_or, propEval]
    cases v (.box α (PDLForm.neg φ)) <;>
      cases v (.box β (PDLForm.neg φ)) <;>
      cases v (.box (.choice α β) (PDLForm.neg φ)) <;> rfl
  exact .mp ht h1

/-- Derived diamond equivalence for test: `⊢ ⟨?χ⟩φ → χ ∧ φ`. -/
private theorem pdl_dia_test_mp (χ φ : PDLForm) :
    PDLProof (.imp (PDLForm.dia (.test χ) φ) (PDLForm.and χ φ)) := by
  have h1 := PDLProof.axTest2 χ (PDLForm.neg φ)
  have ht : PDLProof (.imp (.imp (.imp χ (PDLForm.neg φ)) (.box (.test χ) (PDLForm.neg φ)))
      (.imp (PDLForm.dia (.test χ) φ) (PDLForm.and χ φ))) := by
    apply pdl_of_propTaut; intro v
    simp only [propEval_dia, propEval_and, propEval_neg, propEval]
    cases propEval v χ <;> cases propEval v φ <;>
      cases v (.box (.test χ) (PDLForm.neg φ)) <;> rfl
  exact .mp ht h1

/-- Propositional truth-table helper for `PDLForm.bigOr`. -/
private theorem propEval_bigOr (v : PDLForm → Bool) :
    ∀ L : List PDLForm, propEval v (PDLForm.bigOr L) = true ↔ ∃ φ ∈ L, propEval v φ = true
  | [] => by simp [PDLForm.bigOr, propEval]
  | φ :: rest => by
    simp only [PDLForm.bigOr, PDLForm.or, PDLForm.neg, propEval, List.mem_cons]
    have ih := propEval_bigOr v rest
    cases h1 : propEval v φ <;> cases h2 : propEval v (PDLForm.bigOr rest) <;> simp_all

/-- Propositional truth-table helper for `PDLForm.bigAnd`. -/
private theorem propEval_bigAnd (v : PDLForm → Bool) :
    ∀ L : List PDLForm, propEval v (PDLForm.bigAnd L) = true ↔ ∀ φ ∈ L, propEval v φ = true
  | [] => by simp [PDLForm.bigAnd, PDLForm.tt, propEval]
  | φ :: rest => by
    simp only [PDLForm.bigAnd, PDLForm.and, PDLForm.neg, propEval, List.mem_cons]
    have ih := propEval_bigAnd v rest
    cases h1 : propEval v φ <;> cases h2 : propEval v (PDLForm.bigAnd rest) <;> simp_all

/-! ## Section 3: Flagship Theorem 2 — Kozen–Parikh (1981) Elementary Completeness -/

/-- A PDL formula `χ` is **Segerberg-consistent (`PDLConsistent χ`)** if its negation `¬χ` is
not provable in `PDLProof`. -/
def PDLConsistent (χ : PDLForm) : Prop :=
  ¬ PDLProof (PDLForm.neg χ)

/-- Characteristic formula `atomForm L A` of a subset `A ⊆ L.toFinset`: the conjunction of `ψ`
for `ψ ∈ A` and `¬ψ` for `ψ ∉ A` across `L`. -/
def atomForm (L : List PDLForm) (A : Finset PDLForm) : PDLForm :=
  PDLForm.bigAnd (L.map (fun ψ => if ψ ∈ A then ψ else PDLForm.neg ψ))

/-- A **Kozen–Parikh Canonical Atom (`KPAtom L`)** is a subset `A ⊆ L.toFinset` whose
characteristic formula `atomForm L A` is consistent in `PDLProof`. -/
def KPAtom (L : List PDLForm) : Type :=
  { A : Finset PDLForm // A ⊆ L.toFinset ∧ PDLConsistent (atomForm L A) }

-- `KPAtom L` is finite, embedding injectively into `L.toFinset.powerset`.
noncomputable instance instFintypeKPAtom (L : List PDLForm) : Fintype (KPAtom L) := by
  classical
  let f : KPAtom L → { A : Finset PDLForm // A ∈ L.toFinset.powerset } :=
    fun A => ⟨A.1, Finset.mem_powerset.mpr A.2.1⟩
  have hf : Function.Injective f := by
    intro A₁ A₂ h
    exact Subtype.ext (congrArg (fun x : { A : Finset PDLForm // A ∈ L.toFinset.powerset } => x.1) h)
  exact Fintype.ofInjective f hf

/-- Cardinality of `KPAtom L` is at most `2 ^ L.toFinset.card`. -/
theorem kpAtom_card_le (L : List PDLForm) :
    Fintype.card (KPAtom L) ≤ 2 ^ L.toFinset.card := by
  classical
  let f : KPAtom L → { A : Finset PDLForm // A ∈ L.toFinset.powerset } :=
    fun A => ⟨A.1, Finset.mem_powerset.mpr A.2.1⟩
  have hf : Function.Injective f := by
    intro A₁ A₂ h
    exact Subtype.ext (congrArg (fun x : { A : Finset PDLForm // A ∈ L.toFinset.powerset } => x.1) h)
  calc
    Fintype.card (KPAtom L)
        ≤ Fintype.card { A : Finset PDLForm // A ∈ L.toFinset.powerset } :=
          Fintype.card_le_of_injective f hf
    _ = L.toFinset.powerset.card := Fintype.card_coe L.toFinset.powerset
    _ = 2 ^ L.toFinset.card := Finset.card_powerset L.toFinset

/-- For any `ψ ∈ L`, `atomForm L A` implies `ψ` if `ψ ∈ A`, and implies `¬ψ` if `ψ ∉ A`. -/
private theorem atomForm_imp_mem {L : List PDLForm} {A : Finset PDLForm} {ψ : PDLForm}
    (hL : ψ ∈ L) (hA : ψ ∈ A) :
    PDLProof (.imp (atomForm L A) ψ) := by
  apply pdl_bigAnd_mem
  rw [List.mem_map]
  exact ⟨ψ, hL, by simp [hA]⟩

/-- Negative literal extraction from `atomForm L A`. -/
private theorem atomForm_imp_not_mem {L : List PDLForm} {A : Finset PDLForm} {ψ : PDLForm}
    (hL : ψ ∈ L) (hA : ψ ∉ A) :
    PDLProof (.imp (atomForm L A) (PDLForm.neg ψ)) := by
  apply pdl_bigAnd_mem
  rw [List.mem_map]
  exact ⟨ψ, hL, by simp [hA]⟩

/-- Two distinct subsets of `L.toFinset` have mutually incompatible characteristic formulas. -/
private theorem atomForm_disjoint {L : List PDLForm} {A B : Finset PDLForm}
    (hA : A ⊆ L.toFinset) (hB : B ⊆ L.toFinset) (hne : A ≠ B) :
    PDLProof (.imp (atomForm L A) (PDLForm.neg (atomForm L B))) := by
  have hex : ∃ ψ ∈ L, (ψ ∈ A ∧ ψ ∉ B) ∨ (ψ ∈ B ∧ ψ ∉ A) := by
    by_contra h
    push Not at h
    apply hne
    ext ψ
    constructor
    · intro hψA
      have hψL : ψ ∈ L := List.mem_toFinset.mp (hA hψA)
      exact (h ψ hψL).1 hψA
    · intro hψB
      have hψL : ψ ∈ L := List.mem_toFinset.mp (hB hψB)
      exact (h ψ hψL).2 hψB
  rcases hex with ⟨ψ, hψL, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hAψ := atomForm_imp_mem hψL h1
    have hBnψ := atomForm_imp_not_mem hψL h2
    have ht : PDLProof (.imp (.imp (atomForm L A) ψ)
        (.imp (.imp (atomForm L B) (PDLForm.neg ψ))
              (.imp (atomForm L A) (PDLForm.neg (atomForm L B))))) := by
      apply pdl_of_propTaut; intro v; simp only [PDLForm.neg, propEval]
      cases propEval v (atomForm L A) <;> cases propEval v (atomForm L B) <;>
        cases propEval v ψ <;> rfl
    exact .mp (.mp ht hAψ) hBnψ
  · have hAnψ := atomForm_imp_not_mem hψL h2
    have hBψ := atomForm_imp_mem hψL h1
    have ht : PDLProof (.imp (.imp (atomForm L A) (PDLForm.neg ψ))
        (.imp (.imp (atomForm L B) ψ)
              (.imp (atomForm L A) (PDLForm.neg (atomForm L B))))) := by
      apply pdl_of_propTaut; intro v; simp only [PDLForm.neg, propEval]
      cases propEval v (atomForm L A) <;> cases propEval v (atomForm L B) <;>
        cases propEval v ψ <;> rfl
    exact .mp (.mp ht hAnψ) hBψ

/-- **Partition of Unity over All Subsets:** The disjunction of `atomForm L A` across all
subsets `A ∈ L.toFinset.powerset` is a propositional tautology! -/
private theorem pdl_powerset_partition (L : List PDLForm) :
    PDLProof (PDLForm.bigOr (L.toFinset.powerset.toList.map (atomForm L))) := by
  apply pdl_of_propTaut
  intro v
  rw [propEval_bigOr]
  let Av : Finset PDLForm := L.toFinset.filter (fun ψ => propEval v ψ = true)
  have hAv_sub : Av ⊆ L.toFinset := Finset.filter_subset _ _
  have hAv_mem : Av ∈ L.toFinset.powerset.toList :=
    Finset.mem_toList.mpr (Finset.mem_powerset.mpr hAv_sub)
  refine ⟨atomForm L Av, List.mem_map.mpr ⟨Av, hAv_mem, rfl⟩, ?_⟩
  rw [atomForm, propEval_bigAnd]
  intro ξ hξ
  rcases List.mem_map.mp hξ with ⟨ψ, hψL, rfl⟩
  have hψF : ψ ∈ L.toFinset := List.mem_toFinset.mpr hψL
  by_cases hp : propEval v ψ = true
  · have hψAv : ψ ∈ Av := Finset.mem_filter.mpr ⟨hψF, hp⟩
    simp [hψAv, hp]
  · have hψnAv : ψ ∉ Av := fun hm => hp (Finset.mem_filter.mp hm).2
    have hpF : propEval v ψ = false := by cases h : propEval v ψ <;> simp_all
    simp [hψnAv, PDLForm.neg, propEval, hpF]

/-- **Partition of Unity over Consistent Atoms (`kp81_atoms_partition`):**
Dropping all inconsistent subsets from `L.toFinset.powerset` leaves `⋁_{A : KPAtom L} atomForm L A`
provable in `PDLProof`. -/
theorem kp81_atoms_partition (L : List PDLForm) :
    PDLProof (PDLForm.bigOr ((Finset.univ : Finset (KPAtom L)).toList.map
      (fun A => atomForm L A.1))) := by
  classical
  have hpart := pdl_powerset_partition L
  let bigA := PDLForm.bigOr ((Finset.univ : Finset (KPAtom L)).toList.map
    (fun A => atomForm L A.1))
  have himp : PDLProof (.imp (PDLForm.bigOr (L.toFinset.powerset.toList.map (atomForm L))) bigA) := by
    apply pdl_bigOr_elim
    intro χ hχ
    rcases List.mem_map.mp hχ with ⟨A, hA, rfl⟩
    have hAsub : A ⊆ L.toFinset := Finset.mem_powerset.mp (Finset.mem_toList.mp hA)
    by_cases hcon : PDLConsistent (atomForm L A)
    · apply pdl_mem_bigOr
      rw [List.mem_map]
      exact ⟨⟨A, hAsub, hcon⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    · have hneg : PDLProof (PDLForm.neg (atomForm L A)) := by
        unfold PDLConsistent at hcon
        exact Classical.not_not.mp hcon
      have ht : PDLProof (.imp (PDLForm.neg (atomForm L A)) (.imp (atomForm L A) bigA)) := by
        apply pdl_of_propTaut; intro v; simp only [PDLForm.neg, propEval]
        cases propEval v (atomForm L A) <;> cases propEval v bigA <;> rfl
      exact .mp ht hneg
  exact .mp himp hpart

/-- **Lindenbaum Extension over `L` (`kp81_consistent_extends_to_atom`):**
Every Segerberg-consistent formula `χ` is jointly consistent with some canonical atom `A : KPAtom L`. -/
theorem kp81_consistent_extends_to_atom (L : List PDLForm) {χ : PDLForm}
    (hχ : PDLConsistent χ) :
    ∃ A : KPAtom L, PDLConsistent (PDLForm.and χ (atomForm L A.1)) := by
  classical
  by_contra hall
  push Not at hall
  have hneg : ∀ A : KPAtom L, PDLProof (.imp (atomForm L A.1) (PDLForm.neg χ)) := by
    intro A
    have hA : PDLProof (PDLForm.neg (PDLForm.and χ (atomForm L A.1))) := by
      have := hall A; unfold PDLConsistent at this; exact Classical.not_not.mp this
    have ht : PDLProof (.imp (PDLForm.neg (PDLForm.and χ (atomForm L A.1)))
        (.imp (atomForm L A.1) (PDLForm.neg χ))) := by
      apply pdl_of_propTaut; intro v; simp only [PDLForm.and, PDLForm.neg, propEval]
      cases propEval v χ <;> cases propEval v (atomForm L A.1) <;> rfl
    exact .mp ht hA
  have hbig : PDLProof (.imp (PDLForm.bigOr ((Finset.univ : Finset (KPAtom L)).toList.map
      (fun A => atomForm L A.1))) (PDLForm.neg χ)) := by
    apply pdl_bigOr_elim
    intro ξ hξ
    rcases List.mem_map.mp hξ with ⟨A, _, rfl⟩
    exact hneg A
  exact hχ (.mp hbig (kp81_atoms_partition L))

/-- Membership in a canonical atom `A : KPAtom L` is equivalent to derivability from `atomForm L A`. -/
private theorem kpAtom_mem_iff_imp {L : List PDLForm} (A : KPAtom L) {ψ : PDLForm} (hL : ψ ∈ L) :
    ψ ∈ A.1 ↔ PDLProof (.imp (atomForm L A.1) ψ) := by
  constructor
  · exact atomForm_imp_mem hL
  · intro himp
    by_contra hnot
    have hn := atomForm_imp_not_mem hL hnot
    have ht : PDLProof (.imp (.imp (atomForm L A.1) ψ)
        (.imp (.imp (atomForm L A.1) (PDLForm.neg ψ)) (PDLForm.neg (atomForm L A.1)))) := by
      apply pdl_of_propTaut; intro v; simp only [PDLForm.neg, propEval]
      cases propEval v (atomForm L A.1) <;> cases propEval v ψ <;> rfl
    exact A.2.2 (.mp (.mp ht himp) hn)

/-- If `⊢ atomForm A → ψ → χ`, `ψ ∈ A`, and `χ ∈ L`, then `χ ∈ A`. -/
private theorem kpAtom_mp {L : List PDLForm} (A : KPAtom L) {ψ χ : PDLForm}
    (hψL : ψ ∈ L) (hχL : χ ∈ L) (hψ : ψ ∈ A.1) (himp : PDLProof (.imp ψ χ)) :
    χ ∈ A.1 :=
  (kpAtom_mem_iff_imp A hχL).mpr (pdl_imp_trans (atomForm_imp_mem hψL hψ) himp)

/-- Helper: if `ψ` is inconsistent with every atom outside a sub-finset `S : Finset (KPAtom L)`,
then `⊢ ψ → ⋁_{A ∈ S} atomForm L A`. -/
private theorem pdl_imp_bigOr_of_excluded {L : List PDLForm} {ψ : PDLForm}
    (S : Finset (KPAtom L))
    (hexcl : ∀ A : KPAtom L, A ∉ S → PDLProof (.imp ψ (PDLForm.neg (atomForm L A.1)))) :
    PDLProof (.imp ψ (PDLForm.bigOr (S.toList.map (fun A => atomForm L A.1)))) := by
  classical
  let bigS := PDLForm.bigOr (S.toList.map (fun A => atomForm L A.1))
  have hall : ∀ A : KPAtom L, PDLProof (.imp (atomForm L A.1) (.imp ψ bigS)) := by
    intro A
    by_cases hAS : A ∈ S
    · have hmem : PDLProof (.imp (atomForm L A.1) bigS) :=
        pdl_mem_bigOr (List.mem_map.mpr ⟨A, Finset.mem_toList.mpr hAS, rfl⟩)
      exact pdl_imp_trans hmem (.propK bigS ψ)
    · have hne := hexcl A hAS
      have ht : PDLProof (.imp (.imp ψ (PDLForm.neg (atomForm L A.1)))
          (.imp (atomForm L A.1) (.imp ψ bigS))) := by
        apply pdl_of_propTaut; intro v; simp only [PDLForm.neg, propEval]
        cases propEval v ψ <;> cases propEval v (atomForm L A.1) <;>
          cases propEval v bigS <;> rfl
      exact .mp ht hne
  have hbig : PDLProof (.imp (PDLForm.bigOr ((Finset.univ : Finset (KPAtom L)).toList.map
      (fun A => atomForm L A.1))) (.imp ψ bigS)) := by
    apply pdl_bigOr_elim
    intro ξ hξ
    rcases List.mem_map.mp hξ with ⟨A, _, rfl⟩
    exact hall A
  exact .mp hbig (kp81_atoms_partition L)

/-- **Canonical Filtration Kripke Model (`CanModel L`)** on `KPAtom L`:
atomic valuation `V p A ↔ atom p ∈ A` and canonical atomic transition
`R_can a A B ↔ PDLConsistent (atomForm L A ∧ ⟨a⟩ atomForm L B)`. -/
def CanModel (L : List PDLForm) : PDLModel (KPAtom L) where
  val p A := .atom p ∈ A.1
  rel a A B := PDLConsistent (PDLForm.and (atomForm L A.1) (PDLForm.dia (.prog a) (atomForm L B.1)))

/-- Combined induction statement for the Kozen–Parikh Canonical Model Truth & Existence Lemma. -/
private def kpTruthProp (L : List PDLForm) : PDLForm ⊕ PDLProg → Prop
  | .inl ψ =>
      ψ ∈ L → ∀ A : KPAtom L, pdlSat (CanModel L) A ψ ↔ ψ ∈ A.1
  | .inr α =>
      InFLProg L.toFinset α →
      (∀ ψ (A B : KPAtom L), .box α ψ ∈ L →
        pdlRel (CanModel L) α A B → .box α ψ ∈ A.1 → ψ ∈ B.1) ∧
      (∀ (A B : KPAtom L),
        PDLConsistent (PDLForm.and (atomForm L A.1) (PDLForm.dia α (atomForm L B.1))) →
        pdlRel (CanModel L) α A B)

/-- Internal mutual well-founded proof of the **Kozen–Parikh (1981) Truth & Existence Lemma**,
using Segerberg's Induction Axiom `axInd` in the `.star α` diamond-existence case. -/
private theorem kp81_truth_and_existence_mutual (L : List PDLForm) (hL : IsFLClosed L.toFinset) :
    ∀ s : PDLForm ⊕ PDLProg, kpTruthProp L s
  | .inl .ff => by
    intro hmem A
    rw [pdlSat_ff, false_iff]
    intro hff
    have himp := atomForm_imp_mem hmem hff
    exact A.2.2 himp
  | .inl (.atom p) => by
    intro _ A
    simp [CanModel]
  | .inl (.imp ψ₁ ψ₂) => by
    have ih₁ := kp81_truth_and_existence_mutual L hL (.inl ψ₁)
    have ih₂ := kp81_truth_and_existence_mutual L hL (.inl ψ₂)
    intro hmem A
    have h1L : ψ₁ ∈ L := List.mem_toFinset.mp (hL.imp_left (List.mem_toFinset.mpr hmem))
    have h2L : ψ₂ ∈ L := List.mem_toFinset.mp (hL.imp_right (List.mem_toFinset.mpr hmem))
    rw [pdlSat_imp, ih₁ h1L A, ih₂ h2L A]
    constructor
    · intro h
      by_cases h1 : ψ₁ ∈ A.1
      · have h2 : ψ₂ ∈ A.1 := h h1
        exact (kpAtom_mem_iff_imp A hmem).mpr
          (pdl_imp_trans (atomForm_imp_mem h2L h2) (.propK ψ₂ ψ₁))
      · have hn1 := atomForm_imp_not_mem h1L h1
        have ht : PDLProof (.imp (PDLForm.neg ψ₁) (.imp ψ₁ ψ₂)) := by
          apply pdl_of_propTaut; intro v; simp only [PDLForm.neg, propEval]
          cases propEval v ψ₁ <;> cases propEval v ψ₂ <;> rfl
        exact (kpAtom_mem_iff_imp A hmem).mpr (pdl_imp_trans hn1 ht)
    · intro h12 h1
      have ha12 := atomForm_imp_mem hmem h12
      have ha1 := atomForm_imp_mem h1L h1
      have ht : PDLProof (.imp (.imp (atomForm L A.1) (.imp ψ₁ ψ₂))
          (.imp (.imp (atomForm L A.1) ψ₁) (.imp (atomForm L A.1) ψ₂))) := by
        apply pdl_of_propTaut; intro v; simp only [propEval]
        cases propEval v (atomForm L A.1) <;> cases propEval v ψ₁ <;> cases propEval v ψ₂ <;> rfl
      exact (kpAtom_mem_iff_imp A h2L).mpr (.mp (.mp ht ha12) ha1)
  | .inl (.box α ψ) => by
    have ihα := kp81_truth_and_existence_mutual L hL (.inr α)
    have ihψ := kp81_truth_and_existence_mutual L hL (.inl ψ)
    intro hmem A
    have hψL : ψ ∈ L := List.mem_toFinset.mp (hL.box_body (List.mem_toFinset.mpr hmem))
    rcases ihα ⟨ψ, List.mem_toFinset.mpr hmem⟩ with ⟨hbwd, hexist⟩
    rw [pdlSat_box]
    constructor
    · intro hall
      by_contra hnot
      -- Since `[α]ψ ∉ A`, `⊢ atomForm A → ⟨α⟩(¬ψ)`.
      have hnbox : PDLProof (.imp (atomForm L A.1) (PDLForm.neg (.box α ψ))) :=
        atomForm_imp_not_mem hmem hnot
      have hdia_nψ : PDLProof (.imp (atomForm L A.1) (PDLForm.dia α (PDLForm.neg ψ))) := by
        have hdne : PDLProof (.imp (.box α (PDLForm.neg (PDLForm.neg ψ))) (.box α ψ)) :=
          pdl_box_mono (.propDNE ψ)
        exact pdl_imp_trans hnbox (pdl_contrapose hdne)
      -- Collect all atoms `B` with `ψ ∉ B`.
      classical
      let Negψ : Finset (KPAtom L) := Finset.univ.filter (fun B => ψ ∉ B.1)
      have hcover : PDLProof (.imp (PDLForm.neg ψ)
          (PDLForm.bigOr (Negψ.toList.map (fun B => atomForm L B.1)))) := by
        apply pdl_imp_bigOr_of_excluded Negψ
        intro B hB
        have hψB : ψ ∈ B.1 := by
          simp only [Negψ, Finset.mem_filter, Finset.mem_univ, true_and] at hB
          exact Classical.not_not.mp hB
        exact pdl_contrapose (atomForm_imp_mem hψL hψB)
      have hdia_big : PDLProof (.imp (atomForm L A.1)
          (PDLForm.bigOr (Negψ.toList.map (fun B => PDLForm.dia α (atomForm L B.1))))) := by
        have hstep1 := pdl_imp_trans hdia_nψ (pdl_dia_mono hcover)
        have hstep2 := pdl_dia_bigOr α (Negψ.toList.map (fun B => atomForm L B.1))
        rw [List.map_map] at hstep2
        exact pdl_imp_trans hstep1 hstep2
      -- Every `B ∈ Negψ` must fail `pdlRel Can α A B`, hence fail consistency!
      have hrefute : PDLProof (.imp
          (PDLForm.bigOr (Negψ.toList.map (fun B => PDLForm.dia α (atomForm L B.1))))
          (PDLForm.neg (atomForm L A.1))) := by
        apply pdl_bigOr_elim
        intro ξ hξ
        rcases List.mem_map.mp hξ with ⟨B, hB, rfl⟩
        have hψnB : ψ ∉ B.1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hB)).2
        have hnrel : ¬ pdlRel (CanModel L) α A B := fun hrel =>
          hψnB ((ihψ hψL B).mp (hall B hrel))
        have hinc : ¬ PDLConsistent
            (PDLForm.and (atomForm L A.1) (PDLForm.dia α (atomForm L B.1))) :=
          fun hc => hnrel (hexist A B hc)
        have hneg : PDLProof (PDLForm.neg
            (PDLForm.and (atomForm L A.1) (PDLForm.dia α (atomForm L B.1)))) := by
          unfold PDLConsistent at hinc; exact Classical.not_not.mp hinc
        have ht : PDLProof (.imp (PDLForm.neg
            (PDLForm.and (atomForm L A.1) (PDLForm.dia α (atomForm L B.1))))
            (.imp (PDLForm.dia α (atomForm L B.1)) (PDLForm.neg (atomForm L A.1)))) := by
          apply pdl_of_propTaut; intro v; simp only [PDLForm.and, PDLForm.neg, propEval]
          cases propEval v (atomForm L A.1) <;>
            cases propEval v (PDLForm.dia α (atomForm L B.1)) <;> rfl
        exact .mp ht hneg
      have hbot : PDLProof (.imp (atomForm L A.1) (PDLForm.neg (atomForm L A.1))) :=
        pdl_imp_trans hdia_big hrefute
      have ht : PDLProof (.imp (.imp (atomForm L A.1) (PDLForm.neg (atomForm L A.1)))
          (PDLForm.neg (atomForm L A.1))) := by
        apply pdl_of_propTaut; intro v; simp only [PDLForm.neg, propEval]
        cases propEval v (atomForm L A.1) <;> rfl
      exact A.2.2 (.mp ht hbot)
    · intro hbox B hrel
      exact (ihψ hψL B).mpr (hbwd ψ A B hmem hrel hbox)
  | .inr (.prog a) => by
    intro _
    refine ⟨?_, ?_⟩
    · intro ψ A B hmem hrel hbox
      rw [pdlRel_prog] at hrel
      have hψL : ψ ∈ L := List.mem_toFinset.mp (hL.box_body (List.mem_toFinset.mpr hmem))
      by_contra hψnB
      have hnψ : PDLProof (.imp (atomForm L B.1) (PDLForm.neg ψ)) :=
        atomForm_imp_not_mem hψL hψnB
      have hcontra : PDLProof (.imp ψ (PDLForm.neg (atomForm L B.1))) := by
        have ht : PDLProof (.imp (.imp (atomForm L B.1) (PDLForm.neg ψ))
            (.imp ψ (PDLForm.neg (atomForm L B.1)))) := by
          apply pdl_of_propTaut; intro v; simp only [PDLForm.neg, propEval]
          cases propEval v (atomForm L B.1) <;> cases propEval v ψ <;> rfl
        exact .mp ht hnψ
      have hbox_neg : PDLProof (.imp (atomForm L A.1)
          (.box (.prog a) (PDLForm.neg (atomForm L B.1)))) :=
        pdl_imp_trans (atomForm_imp_mem hmem hbox) (pdl_box_mono hcontra)
      have ht : PDLProof (.imp (.imp (atomForm L A.1)
            (.box (.prog a) (PDLForm.neg (atomForm L B.1))))
          (PDLForm.neg (PDLForm.and (atomForm L A.1) (PDLForm.dia (.prog a) (atomForm L B.1))))) := by
        apply pdl_of_propTaut; intro v
        simp only [propEval_neg, propEval_and, propEval_dia, propEval]
        cases propEval v (atomForm L A.1) <;>
          cases v (.box (.prog a) (PDLForm.neg (atomForm L B.1))) <;> rfl
      exact hrel (.mp ht hbox_neg)
    · intro A B hcon
      exact (pdlRel_prog (CanModel L) a A B).mpr hcon
  | .inr (.seq α₁ α₂) => by
    have ih₁ := kp81_truth_and_existence_mutual L hL (.inr α₁)
    have ih₂ := kp81_truth_and_existence_mutual L hL (.inr α₂)
    rintro ⟨ψ₀, hψ₀⟩
    rcases hL.box_seq hψ₀ with ⟨h1, h2⟩
    rcases ih₁ ⟨.box α₂ ψ₀, h1⟩ with ⟨hbwd₁, hexist₁⟩
    rcases ih₂ ⟨ψ₀, h2⟩ with ⟨hbwd₂, hexist₂⟩
    refine ⟨?_, ?_⟩
    · intro ψ A B hmem hrel hbox
      rw [pdlRel_seq] at hrel
      rcases hrel with ⟨X, hAX, hXB⟩
      rcases hL.box_seq (List.mem_toFinset.mpr hmem) with ⟨ha, hb⟩
      have haL : .box α₁ (.box α₂ ψ) ∈ L := List.mem_toFinset.mp ha
      have hbL : .box α₂ ψ ∈ L := List.mem_toFinset.mp hb
      have hA' : .box α₁ (.box α₂ ψ) ∈ A.1 := kpAtom_mp A hmem haL hbox (.axSeq1 α₁ α₂ ψ)
      have hX : .box α₂ ψ ∈ X.1 := hbwd₁ (.box α₂ ψ) A X haL hAX hA'
      exact hbwd₂ ψ X B hbL hXB hX
    · intro A B hcon
      rw [pdlRel_seq]
      classical
      let Good : Finset (KPAtom L) :=
        Finset.univ.filter (fun X =>
          PDLConsistent (PDLForm.and (atomForm L X.1) (PDLForm.dia α₂ (atomForm L B.1))))
      have hcover : PDLProof (.imp (PDLForm.dia α₂ (atomForm L B.1))
          (PDLForm.bigOr (Good.toList.map (fun X => atomForm L X.1)))) := by
        apply pdl_imp_bigOr_of_excluded Good
        intro X hX
        simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hX
        have hneg : PDLProof (PDLForm.neg
            (PDLForm.and (atomForm L X.1) (PDLForm.dia α₂ (atomForm L B.1)))) := by
          unfold PDLConsistent at hX; exact Classical.not_not.mp hX
        have ht : PDLProof (.imp (PDLForm.neg
            (PDLForm.and (atomForm L X.1) (PDLForm.dia α₂ (atomForm L B.1))))
            (.imp (PDLForm.dia α₂ (atomForm L B.1)) (PDLForm.neg (atomForm L X.1)))) := by
          apply pdl_of_propTaut; intro v; simp only [PDLForm.and, PDLForm.neg, propEval]
          cases propEval v (atomForm L X.1) <;>
            cases propEval v (PDLForm.dia α₂ (atomForm L B.1)) <;> rfl
        exact .mp ht hneg
      have hseq : PDLProof (.imp (PDLForm.dia (.seq α₁ α₂) (atomForm L B.1))
          (PDLForm.bigOr (Good.toList.map (fun X => PDLForm.dia α₁ (atomForm L X.1))))) := by
        have h1 := pdl_dia_seq_mp α₁ α₂ (atomForm L B.1)
        have h2 := pdl_dia_mono (α := α₁) hcover
        have h3 := pdl_dia_bigOr α₁ (Good.toList.map (fun X => atomForm L X.1))
        rw [List.map_map] at h3
        exact pdl_imp_trans (pdl_imp_trans h1 h2) h3
      by_contra hno
      push Not at hno
      have hrefute : PDLProof (.imp
          (PDLForm.bigOr (Good.toList.map (fun X => PDLForm.dia α₁ (atomForm L X.1))))
          (PDLForm.neg (atomForm L A.1))) := by
        apply pdl_bigOr_elim
        intro ξ hξ
        rcases List.mem_map.mp hξ with ⟨X, hX, rfl⟩
        have hXgood : PDLConsistent
            (PDLForm.and (atomForm L X.1) (PDLForm.dia α₂ (atomForm L B.1))) :=
          (Finset.mem_filter.mp (Finset.mem_toList.mp hX)).2
        have hXB : pdlRel (CanModel L) α₂ X B := hexist₂ X B hXgood
        have hnAX : ¬ pdlRel (CanModel L) α₁ A X := fun hAX => hno X hAX hXB
        have hinc : ¬ PDLConsistent
            (PDLForm.and (atomForm L A.1) (PDLForm.dia α₁ (atomForm L X.1))) :=
          fun hc => hnAX (hexist₁ A X hc)
        have hneg : PDLProof (PDLForm.neg
            (PDLForm.and (atomForm L A.1) (PDLForm.dia α₁ (atomForm L X.1)))) := by
          unfold PDLConsistent at hinc; exact Classical.not_not.mp hinc
        have ht : PDLProof (.imp (PDLForm.neg
            (PDLForm.and (atomForm L A.1) (PDLForm.dia α₁ (atomForm L X.1))))
            (.imp (PDLForm.dia α₁ (atomForm L X.1)) (PDLForm.neg (atomForm L A.1)))) := by
          apply pdl_of_propTaut; intro v; simp only [PDLForm.and, PDLForm.neg, propEval]
          cases propEval v (atomForm L A.1) <;>
            cases propEval v (PDLForm.dia α₁ (atomForm L X.1)) <;> rfl
        exact .mp ht hneg
      have hbad : PDLProof (.imp (PDLForm.dia (.seq α₁ α₂) (atomForm L B.1))
          (PDLForm.neg (atomForm L A.1))) := pdl_imp_trans hseq hrefute
      have ht : PDLProof (.imp (.imp (PDLForm.dia (.seq α₁ α₂) (atomForm L B.1))
            (PDLForm.neg (atomForm L A.1)))
          (PDLForm.neg (PDLForm.and (atomForm L A.1)
            (PDLForm.dia (.seq α₁ α₂) (atomForm L B.1))))) := by
        apply pdl_of_propTaut; intro v; simp only [PDLForm.and, PDLForm.neg, propEval]
        cases propEval v (atomForm L A.1) <;>
          cases propEval v (PDLForm.dia (.seq α₁ α₂) (atomForm L B.1)) <;> rfl
      exact hcon (.mp ht hbad)
  | .inr (.choice α₁ α₂) => by
    have ih₁ := kp81_truth_and_existence_mutual L hL (.inr α₁)
    have ih₂ := kp81_truth_and_existence_mutual L hL (.inr α₂)
    rintro ⟨ψ₀, hψ₀⟩
    rcases hL.box_choice hψ₀ with ⟨h1, h2⟩
    rcases ih₁ ⟨ψ₀, h1⟩ with ⟨hbwd₁, hexist₁⟩
    rcases ih₂ ⟨ψ₀, h2⟩ with ⟨hbwd₂, hexist₂⟩
    refine ⟨?_, ?_⟩
    · intro ψ A B hmem hrel hbox
      rcases hL.box_choice (List.mem_toFinset.mpr hmem) with ⟨ha, hb⟩
      have haL : .box α₁ ψ ∈ L := List.mem_toFinset.mp ha
      have hbL : .box α₂ ψ ∈ L := List.mem_toFinset.mp hb
      rw [pdlRel_choice] at hrel
      rcases hrel with hrel₁ | hrel₂
      · have hA1 : .box α₁ ψ ∈ A.1 :=
          kpAtom_mp A hmem haL hbox (pdl_imp_trans (.axChoice1 α₁ α₂ ψ) (pdl_and_left _ _))
        exact hbwd₁ ψ A B haL hrel₁ hA1
      · have hA2 : .box α₂ ψ ∈ A.1 :=
          kpAtom_mp A hmem hbL hbox (pdl_imp_trans (.axChoice1 α₁ α₂ ψ) (pdl_and_right _ _))
        exact hbwd₂ ψ A B hbL hrel₂ hA2
    · intro A B hcon
      rw [pdlRel_choice]
      by_contra hneither
      push Not at hneither
      have hinc1 : PDLProof (PDLForm.neg
          (PDLForm.and (atomForm L A.1) (PDLForm.dia α₁ (atomForm L B.1)))) := by
        have h : ¬ PDLConsistent
            (PDLForm.and (atomForm L A.1) (PDLForm.dia α₁ (atomForm L B.1))) :=
          fun hc => hneither.1 (hexist₁ A B hc)
        unfold PDLConsistent at h; exact Classical.not_not.mp h
      have hinc2 : PDLProof (PDLForm.neg
          (PDLForm.and (atomForm L A.1) (PDLForm.dia α₂ (atomForm L B.1)))) := by
        have h : ¬ PDLConsistent
            (PDLForm.and (atomForm L A.1) (PDLForm.dia α₂ (atomForm L B.1))) :=
          fun hc => hneither.2 (hexist₂ A B hc)
        unfold PDLConsistent at h; exact Classical.not_not.mp h
      have hch := pdl_dia_choice_mp α₁ α₂ (atomForm L B.1)
      have ht : PDLProof
          (.imp (.imp (PDLForm.dia (.choice α₁ α₂) (atomForm L B.1))
                      (PDLForm.or (PDLForm.dia α₁ (atomForm L B.1))
                                  (PDLForm.dia α₂ (atomForm L B.1))))
            (.imp (PDLForm.neg (PDLForm.and (atomForm L A.1) (PDLForm.dia α₁ (atomForm L B.1))))
              (.imp (PDLForm.neg (PDLForm.and (atomForm L A.1) (PDLForm.dia α₂ (atomForm L B.1))))
                (PDLForm.neg (PDLForm.and (atomForm L A.1)
                  (PDLForm.dia (.choice α₁ α₂) (atomForm L B.1))))))) := by
        apply pdl_of_propTaut; intro v
        simp only [PDLForm.and, PDLForm.or, PDLForm.neg, propEval]
        cases propEval v (atomForm L A.1) <;>
          cases propEval v (PDLForm.dia α₁ (atomForm L B.1)) <;>
          cases propEval v (PDLForm.dia α₂ (atomForm L B.1)) <;>
          cases propEval v (PDLForm.dia (.choice α₁ α₂) (atomForm L B.1)) <;> rfl
      exact hcon (.mp (.mp (.mp ht hch) hinc1) hinc2)
  | .inr (.star α₁) => by
    have ih₁ := kp81_truth_and_existence_mutual L hL (.inr α₁)
    rintro ⟨ψ₀, hψ₀⟩
    rcases ih₁ ⟨.box (.star α₁) ψ₀, hL.box_star hψ₀⟩ with ⟨hbwd₁, hexist₁⟩
    refine ⟨?_, ?_⟩
    · intro ψ A B hmem hrel hbox
      have hstepL : .box α₁ (.box (.star α₁) ψ) ∈ L :=
        List.mem_toFinset.mp (hL.box_star (List.mem_toFinset.mpr hmem))
      have hψL : ψ ∈ L := List.mem_toFinset.mp (hL.box_body (List.mem_toFinset.mpr hmem))
      rw [pdlRel_star] at hrel
      have hBstar : .box (.star α₁) ψ ∈ B.1 := by
        induction hrel with
        | refl => exact hbox
        | @tail X Y _ hXY ih =>
          have hXstep : .box α₁ (.box (.star α₁) ψ) ∈ X.1 :=
            kpAtom_mp X hmem hstepL ih (pdl_imp_trans (.axMix1 α₁ ψ) (pdl_and_right _ _))
          exact hbwd₁ (.box (.star α₁) ψ) X Y hstepL hXY hXstep
      exact kpAtom_mp B hmem hψL hBstar (pdl_imp_trans (.axMix1 α₁ ψ) (pdl_and_left _ _))
    · -- **Kozen–Parikh Star Existence via Segerberg's Induction Axiom `axInd`!**
      intro A B hcon
      rw [pdlRel_star]
      classical
      let C : Finset (KPAtom L) :=
        Finset.univ.filter (fun X => Relation.ReflTransGen (pdlRel (CanModel L) α₁) A X)
      let φC : PDLForm := PDLForm.bigOr (C.toList.map (fun X => atomForm L X.1))
      -- Step 1: `⊢ atomForm A → φC` (since `A ∈ C`).
      have hA_in_C : A ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ A, Relation.ReflTransGen.refl⟩
      have hA_imp_φC : PDLProof (.imp (atomForm L A.1) φC) :=
        pdl_mem_bigOr (List.mem_map.mpr ⟨A, Finset.mem_toList.mpr hA_in_C, rfl⟩)
      -- Step 2: `⊢ φC → [α₁] φC`.
      let NotC : Finset (KPAtom L) := Finset.univ.filter (fun Y => Y ∉ C)
      have hNotC_imp_φC : PDLProof (.imp
          (PDLForm.bigAnd (NotC.toList.map (fun Y => PDLForm.neg (atomForm L Y.1)))) φC) := by
        apply pdl_imp_bigOr_of_excluded C
        intro Y hYnC
        have hYNotC : Y ∈ NotC := Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hYnC⟩
        exact pdl_bigAnd_mem (List.mem_map.mpr ⟨Y, Finset.mem_toList.mpr hYNotC, rfl⟩)
      have hbox_NotC_φC : PDLProof (.imp
          (PDLForm.bigAnd (NotC.toList.map (fun Y => .box α₁ (PDLForm.neg (atomForm L Y.1)))))
          (.box α₁ φC)) := by
        have h1 := pdl_box_bigAnd α₁ (NotC.toList.map (fun Y => PDLForm.neg (atomForm L Y.1)))
        rw [List.map_map] at h1
        exact pdl_imp_trans h1 (pdl_box_mono hNotC_imp_φC)
      have hφC_inv : PDLProof (.imp φC (.box α₁ φC)) := by
        apply pdl_bigOr_elim
        intro ξ hξ
        rcases List.mem_map.mp hξ with ⟨X, hX, rfl⟩
        have hAX : Relation.ReflTransGen (pdlRel (CanModel L) α₁) A X :=
          (Finset.mem_filter.mp (Finset.mem_toList.mp hX)).2
        have hX_NotC : PDLProof (.imp (atomForm L X.1)
            (PDLForm.bigAnd (NotC.toList.map
              (fun Y => .box α₁ (PDLForm.neg (atomForm L Y.1)))))) := by
          apply pdl_bigAnd_intro
          intro η hη
          rcases List.mem_map.mp hη with ⟨Y, hY, rfl⟩
          have hYnC : Y ∉ C := (Finset.mem_filter.mp (Finset.mem_toList.mp hY)).2
          have hnXY : ¬ pdlRel (CanModel L) α₁ X Y := fun hXY =>
            hYnC (Finset.mem_filter.mpr ⟨Finset.mem_univ Y, Relation.ReflTransGen.tail hAX hXY⟩)
          have hinc : ¬ PDLConsistent
              (PDLForm.and (atomForm L X.1) (PDLForm.dia α₁ (atomForm L Y.1))) :=
            fun hc => hnXY (hexist₁ X Y hc)
          have hneg : PDLProof (PDLForm.neg
              (PDLForm.and (atomForm L X.1) (PDLForm.dia α₁ (atomForm L Y.1)))) := by
            unfold PDLConsistent at hinc; exact Classical.not_not.mp hinc
          have ht : PDLProof (.imp (PDLForm.neg
              (PDLForm.and (atomForm L X.1) (PDLForm.dia α₁ (atomForm L Y.1))))
              (.imp (atomForm L X.1) (.box α₁ (PDLForm.neg (atomForm L Y.1))))) := by
            apply pdl_of_propTaut; intro v
            simp only [propEval_neg, propEval_and, propEval_dia, propEval]
            cases propEval v (atomForm L X.1) <;>
              cases v (.box α₁ (PDLForm.neg (atomForm L Y.1))) <;> rfl
          exact .mp ht hneg
        exact pdl_imp_trans hX_NotC hbox_NotC_φC
      -- Step 3: Apply **Segerberg's Induction Axiom `axInd α₁ φC`**!
      have hnec_inv : PDLProof (.box (.star α₁) (.imp φC (.box α₁ φC))) :=
        .nec (.star α₁) hφC_inv
      have hφC_star : PDLProof (.imp φC (.box (.star α₁) φC)) := by
        have hind := PDLProof.axInd α₁ φC
        have ht : PDLProof (.imp (.box (.star α₁) (.imp φC (.box α₁ φC)))
            (.imp (.imp (PDLForm.and φC (.box (.star α₁) (.imp φC (.box α₁ φC))))
                        (.box (.star α₁) φC))
                  (.imp φC (.box (.star α₁) φC)))) := by
          apply pdl_of_propTaut; intro v; simp only [PDLForm.and, PDLForm.neg, propEval]
          cases propEval v φC <;>
            cases v (.box (.star α₁) (.imp φC (.box α₁ φC))) <;>
            cases v (.box (.star α₁) φC) <;> rfl
        exact .mp (.mp ht hnec_inv) hind
      have hA_star : PDLProof (.imp (atomForm L A.1) (.box (.star α₁) φC)) :=
        pdl_imp_trans hA_imp_φC hφC_star
      -- Step 4: If `B ∉ C`, then `⊢ φC → ¬ atomForm B`, contradicting consistency!
      by_contra hBnC
      have hφC_negB : PDLProof (.imp φC (PDLForm.neg (atomForm L B.1))) := by
        apply pdl_bigOr_elim
        intro ξ hξ
        rcases List.mem_map.mp hξ with ⟨X, hX, rfl⟩
        have hXC : X ∈ C := Finset.mem_toList.mp hX
        have hne : X.1 ≠ B.1 := fun heq => hBnC (by
          have hXB : X = B := Subtype.ext heq
          rw [← hXB]
          exact (Finset.mem_filter.mp hXC).2)
        exact atomForm_disjoint X.2.1 B.2.1 hne
      have hA_box_negB : PDLProof (.imp (atomForm L A.1)
          (.box (.star α₁) (PDLForm.neg (atomForm L B.1)))) :=
        pdl_imp_trans hA_star (pdl_box_mono hφC_negB)
      have ht : PDLProof (.imp (.imp (atomForm L A.1)
            (.box (.star α₁) (PDLForm.neg (atomForm L B.1))))
          (PDLForm.neg (PDLForm.and (atomForm L A.1)
            (PDLForm.dia (.star α₁) (atomForm L B.1))))) := by
        apply pdl_of_propTaut; intro v
        simp only [propEval_neg, propEval_and, propEval_dia, propEval]
        cases propEval v (atomForm L A.1) <;>
          cases v (.box (.star α₁) (PDLForm.neg (atomForm L B.1))) <;> rfl
      exact hcon (.mp ht hA_box_negB)
  | .inr (.test χ) => by
    have ihχ := kp81_truth_and_existence_mutual L hL (.inl χ)
    rintro ⟨ψ₀, hψ₀⟩
    have hχL : χ ∈ L := List.mem_toFinset.mp (hL.box_test hψ₀)
    refine ⟨?_, ?_⟩
    · intro ψ A B hmem hrel hbox
      rw [pdlRel_test, ihχ hχL A] at hrel
      rcases hrel with ⟨rfl, hχA⟩
      have hψL : ψ ∈ L := List.mem_toFinset.mp (hL.box_body (List.mem_toFinset.mpr hmem))
      have h1 := pdl_imp_trans (atomForm_imp_mem hmem hbox) (.axTest1 χ ψ)
      have h2 := atomForm_imp_mem hχL hχA
      have ht : PDLProof (.imp (.imp (atomForm L A.1) (.imp χ ψ))
          (.imp (.imp (atomForm L A.1) χ) (.imp (atomForm L A.1) ψ))) := by
        apply pdl_of_propTaut; intro v; simp only [propEval]
        cases propEval v (atomForm L A.1) <;> cases propEval v χ <;> cases propEval v ψ <;> rfl
      exact (kpAtom_mem_iff_imp A hψL).mpr (.mp (.mp ht h1) h2)
    · intro A B hcon
      rw [pdlRel_test, ihχ hχL A]
      have htst := pdl_dia_test_mp χ (atomForm L B.1)
      have hAB : A = B := by
        by_contra hne
        have hdisj := atomForm_disjoint A.2.1 B.2.1 (fun h => hne (Subtype.ext h))
        have ht : PDLProof (.imp (.imp (PDLForm.dia (.test χ) (atomForm L B.1))
              (PDLForm.and χ (atomForm L B.1)))
            (.imp (.imp (atomForm L A.1) (PDLForm.neg (atomForm L B.1)))
              (PDLForm.neg (PDLForm.and (atomForm L A.1)
                (PDLForm.dia (.test χ) (atomForm L B.1)))))) := by
          apply pdl_of_propTaut; intro v; simp only [PDLForm.and, PDLForm.neg, propEval]
          cases propEval v (atomForm L A.1) <;> cases propEval v (atomForm L B.1) <;>
            cases propEval v χ <;> cases propEval v (PDLForm.dia (.test χ) (atomForm L B.1)) <;> rfl
        exact hcon (.mp (.mp ht htst) hdisj)
      subst hAB
      refine ⟨rfl, ?_⟩
      by_contra hχnA
      have hnχ := atomForm_imp_not_mem hχL hχnA
      have ht : PDLProof (.imp (.imp (PDLForm.dia (.test χ) (atomForm L A.1))
            (PDLForm.and χ (atomForm L A.1)))
          (.imp (.imp (atomForm L A.1) (PDLForm.neg χ))
            (PDLForm.neg (PDLForm.and (atomForm L A.1)
              (PDLForm.dia (.test χ) (atomForm L A.1)))))) := by
        apply pdl_of_propTaut; intro v; simp only [PDLForm.and, PDLForm.neg, propEval]
        cases propEval v (atomForm L A.1) <;> cases propEval v χ <;>
          cases propEval v (PDLForm.dia (.test χ) (atomForm L A.1)) <;> rfl
      exact hcon (.mp (.mp ht htst) hnχ)
termination_by s => Sum.elim formSize progSize s
decreasing_by
  all_goals simp [formSize, progSize] <;> omega

/-- **Kozen–Parikh Truth Lemma (`kp81_truth_lemma`):**
For every formula `ψ ∈ flList φ` and every canonical atom `A : KPAtom (flList φ)`,
`pdlSat (CanModel (flList φ)) A ψ ↔ ψ ∈ A.1`. -/
theorem kp81_truth_lemma (φ : PDLForm) {ψ : PDLForm} (hψ : ψ ∈ flList φ)
    (A : KPAtom (flList φ)) :
    pdlSat (CanModel (flList φ)) A ψ ↔ ψ ∈ A.1 := by
  have hcl : IsFLClosed (flList φ).toFinset := by
    have heq : (flList φ).toFinset = flClosure φ := by
      ext x; simp [mem_flList]
    rw [heq]
    exact flClosure_isFLClosed φ
  exact kp81_truth_and_existence_mutual (flList φ) hcl (.inl ψ) hψ A

/-- **Kozen–Parikh Completeness (`kp81_segerberg_complete`):**
Every semantically valid PDL formula is provable in Segerberg's axiom system `PDLProof`. -/
theorem kp81_segerberg_complete {φ : PDLForm} (hvalid : PDLValid φ) : PDLProof φ := by
  by_contra hnot
  have hcon : PDLConsistent (PDLForm.neg φ) := fun hnn => hnot (.mp (.propDNE φ) hnn)
  rcases kp81_consistent_extends_to_atom (flList φ) hcon with ⟨A, hAcon⟩
  have hφL : φ ∈ flList φ := (mem_flList φ φ).mpr (self_mem_flClosure φ)
  have hφnA : φ ∉ A.1 := by
    intro hφA
    have himp := atomForm_imp_mem hφL hφA
    have ht : PDLProof (.imp (.imp (atomForm (flList φ) A.1) φ)
        (PDLForm.neg (PDLForm.and (PDLForm.neg φ) (atomForm (flList φ) A.1)))) := by
      apply pdl_of_propTaut; intro v; simp only [PDLForm.and, PDLForm.neg, propEval]
      cases propEval v (atomForm (flList φ) A.1) <;> cases propEval v φ <;> rfl
    exact hAcon (.mp ht himp)
  have hsat : pdlSat (CanModel (flList φ)) A φ := hvalid (KPAtom (flList φ)) (CanModel (flList φ)) A
  exact hφnA ((kp81_truth_lemma φ hφL A).mp hsat)

/-- **Flagship Theorem 2 (`kp81_segerberg_sound_and_complete`):**
Segerberg's axiomatization of Propositional Dynamic Logic is sound and complete with respect to
standard Kripke relational semantics: `PDLProof φ ↔ PDLValid φ` for every PDL formula `φ`. -/
theorem kp81_segerberg_sound_and_complete (φ : PDLForm) :
    PDLProof φ ↔ PDLValid φ :=
  ⟨kp81_segerberg_sound, kp81_segerberg_complete⟩

/-- **Decidability of Segerberg Provability (`pdlProof_decidable`):**
Combining Fischer–Ladner decidability with Kozen–Parikh completeness makes provability in
Segerberg's Hilbert system decidable via `decidePDLValid`. -/
theorem pdlProof_decidable (φ : PDLForm) :
    decidePDLValid φ = true ↔ PDLProof φ :=
  (decidePDLValid_iff φ).trans (kp81_segerberg_sound_and_complete φ).symm

/-! ## Section 4: Flagship Theorem 3a — Pratt–Fischer–Ladner Hoare Logic Embedding -/

/-- Imperative conditional encoded in PDL: `if B then α else β := (?B; α) ∪ (?¬B; β)`. -/
def hoareIf (B : PDLForm) (α β : PDLProg) : PDLProg :=
  .choice (.seq (.test B) α) (.seq (.test (PDLForm.neg B)) β)

/-- Imperative while-loop encoded in PDL: `while B do α := (?B; α)*; ?¬B`. -/
def hoareWhile (B : PDLForm) (α : PDLProg) : PDLProg :=
  .seq (.star (.seq (.test B) α)) (.test (PDLForm.neg B))

/-- Partial-correctness Hoare triple `{P} α {Q}` encoded in PDL as `P → [α]Q`. -/
def hoareTriple (P : PDLForm) (α : PDLProg) (Q : PDLForm) : PDLForm :=
  .imp P (.box α Q)

/-- Exact relational semantics of `hoareIf B α β`. -/
theorem pdlRel_hoareIf {W : Type} (M : PDLModel W) (B : PDLForm) (α β : PDLProg) (u v : W) :
    pdlRel M (hoareIf B α β) u v ↔
      (pdlSat M u B ∧ pdlRel M α u v) ∨ (¬ pdlSat M u B ∧ pdlRel M β u v) := by
  simp only [hoareIf, pdlRel_choice, pdlRel_seq, pdlRel_test, pdlSat_neg]
  constructor
  · rintro (⟨x, ⟨rfl, hB⟩, hα⟩ | ⟨x, ⟨rfl, hnB⟩, hβ⟩)
    · exact Or.inl ⟨hB, hα⟩
    · exact Or.inr ⟨hnB, hβ⟩
  · rintro (⟨hB, hα⟩ | ⟨hnB, hβ⟩)
    · exact Or.inl ⟨u, ⟨rfl, hB⟩, hα⟩
    · exact Or.inr ⟨u, ⟨rfl, hnB⟩, hβ⟩

/-- Exact relational semantics of `hoareWhile B α`. -/
theorem pdlRel_hoareWhile {W : Type} (M : PDLModel W) (B : PDLForm) (α : PDLProg) (u v : W) :
    pdlRel M (hoareWhile B α) u v ↔
      Relation.ReflTransGen (fun x y => pdlSat M x B ∧ pdlRel M α x y) u v ∧
      ¬ pdlSat M v B := by
  have hstep : (fun x y => pdlRel M (.seq (.test B) α) x y) =
      (fun x y => pdlSat M x B ∧ pdlRel M α x y) := by
    funext x y
    apply propext
    simp only [pdlRel_seq, pdlRel_test]
    exact ⟨by rintro ⟨z, ⟨rfl, hB⟩, hα⟩; exact ⟨hB, hα⟩,
           by rintro ⟨hB, hα⟩; exact ⟨x, ⟨rfl, hB⟩, hα⟩⟩
  simp only [hoareWhile, pdlRel_seq, pdlRel_star, pdlRel_test, pdlSat_neg, hstep]
  exact ⟨by rintro ⟨x, hrt, rfl, hnB⟩; exact ⟨hrt, hnB⟩,
         by rintro ⟨hrt, hnB⟩; exact ⟨v, hrt, rfl, hnB⟩⟩

/-- Exact Kripke semantics of the Hoare triple translation `{P} α {Q} ↔ P → [α]Q`. -/
theorem pdlSat_hoareTriple {W : Type} (M : PDLModel W) (w : W)
    (P : PDLForm) (α : PDLProg) (Q : PDLForm) :
    pdlSat M w (hoareTriple P α Q) ↔ (pdlSat M w P → ∀ v, pdlRel M α w v → pdlSat M v Q) := by
  simp [hoareTriple]

/-- **Hoare Skip Rule** derived syntactically in `PDLProof`: `⊢ {P} skip {P}`. -/
theorem hoare_skip_proof (P : PDLForm) :
    PDLProof (hoareTriple P PDLProg.skip P) := by
  have h1 : PDLProof (.imp P (.imp PDLForm.tt P)) := .propK P PDLForm.tt
  exact pdl_imp_trans h1 (.axTest2 PDLForm.tt P)

/-- **Hoare Consequence Rule** derived syntactically in `PDLProof`. -/
theorem hoare_conseq_proof {P' P Q Q' : PDLForm} {α : PDLProg}
    (hP : PDLProof (.imp P' P))
    (hBody : PDLProof (hoareTriple P α Q))
    (hQ : PDLProof (.imp Q Q')) :
    PDLProof (hoareTriple P' α Q') :=
  pdl_imp_trans hP (pdl_imp_trans hBody (pdl_box_mono hQ))

/-- **Hoare Sequence Rule** derived syntactically in `PDLProof`. -/
theorem hoare_seq_proof {P R Q : PDLForm} {α β : PDLProg}
    (h1 : PDLProof (hoareTriple P α R))
    (h2 : PDLProof (hoareTriple R β Q)) :
    PDLProof (hoareTriple P (.seq α β) Q) :=
  pdl_imp_trans h1 (pdl_imp_trans (pdl_box_mono h2) (.axSeq2 α β Q))

/-- **Hoare Conditional (`if-then-else`) Rule** derived syntactically in `PDLProof`. -/
theorem hoare_if_proof {P B Q : PDLForm} {α β : PDLProg}
    (hThen : PDLProof (hoareTriple (PDLForm.and P B) α Q))
    (hElse : PDLProof (hoareTriple (PDLForm.and P (PDLForm.neg B)) β Q)) :
    PDLProof (hoareTriple P (hoareIf B α β) Q) := by
  have hCurThen : PDLProof (.imp P (.imp B (.box α Q))) := by
    have ht : PDLProof (.imp (.imp (PDLForm.and P B) (.box α Q)) (.imp P (.imp B (.box α Q)))) := by
      apply pdl_of_propTaut; intro v; simp only [PDLForm.and, PDLForm.neg, propEval]
      cases propEval v P <;> cases propEval v B <;> cases v (.box α Q) <;> rfl
    exact .mp ht hThen
  have hCurElse : PDLProof (.imp P (.imp (PDLForm.neg B) (.box β Q))) := by
    have ht : PDLProof (.imp (.imp (PDLForm.and P (PDLForm.neg B)) (.box β Q))
        (.imp P (.imp (PDLForm.neg B) (.box β Q)))) := by
      apply pdl_of_propTaut; intro v; simp only [PDLForm.and, PDLForm.neg, propEval]
      cases propEval v P <;> cases propEval v B <;> cases v (.box β Q) <;> rfl
    exact .mp ht hElse
  have hBranch1 : PDLProof (.imp P (.box (.seq (.test B) α) Q)) :=
    pdl_imp_trans hCurThen (pdl_imp_trans (.axTest2 B (.box α Q)) (.axSeq2 (.test B) α Q))
  have hBranch2 : PDLProof (.imp P (.box (.seq (.test (PDLForm.neg B)) β) Q)) :=
    pdl_imp_trans hCurElse
      (pdl_imp_trans (.axTest2 (PDLForm.neg B) (.box β Q)) (.axSeq2 (.test (PDLForm.neg B)) β Q))
  exact pdl_imp_trans (pdl_and_intro_imp hBranch1 hBranch2)
    (.axChoice2 (.seq (.test B) α) (.seq (.test (PDLForm.neg B)) β) Q)

/-- **Internalized Hoare While-Loop Invariant Schema** derived syntactically in `PDLProof`
using Segerberg's Induction Axiom `axInd`:
`⊢ [(?B; α)*]((I ∧ B) → [α]I) → (I → [while B do α](I ∧ ¬B))`. -/
theorem hoare_while_schema_proof (I B : PDLForm) (α : PDLProg) :
    PDLProof (.imp (.box (.star (.seq (.test B) α)) (hoareTriple (PDLForm.and I B) α I))
      (hoareTriple I (hoareWhile B α) (PDLForm.and I (PDLForm.neg B)))) := by
  let stepProg : PDLProg := .seq (.test B) α
  -- 1. `((I ∧ B) → [α]I) → (I → [?B; α]I)`
  have hStep : PDLProof (.imp (hoareTriple (PDLForm.and I B) α I) (.imp I (.box stepProg I))) := by
    have hcur : PDLProof (.imp (hoareTriple (PDLForm.and I B) α I) (.imp I (.imp B (.box α I)))) := by
      apply pdl_of_propTaut; intro v; simp only [hoareTriple, PDLForm.and, PDLForm.neg, propEval]
      cases propEval v I <;> cases propEval v B <;> cases v (.box α I) <;> rfl
    have hseq : PDLProof (.imp (.imp B (.box α I)) (.box stepProg I)) :=
      pdl_imp_trans (.axTest2 B (.box α I)) (.axSeq2 (.test B) α I)
    have hlift : PDLProof (.imp (.imp I (.imp B (.box α I))) (.imp I (.box stepProg I))) := by
      have ht : PDLProof (.imp (.imp (.imp B (.box α I)) (.box stepProg I))
          (.imp (.imp I (.imp B (.box α I))) (.imp I (.box stepProg I)))) := by
        apply pdl_of_propTaut; intro v; simp only [propEval]
        cases propEval v I <;> cases propEval v B <;> cases v (.box α I) <;>
          cases v (.box stepProg I) <;> rfl
      exact .mp ht hseq
    exact pdl_imp_trans hcur hlift
  -- 2. Lift under `[stepProg*]` and combine with `axInd stepProg I`.
  have hBoxStep : PDLProof (.imp (.box (.star stepProg) (hoareTriple (PDLForm.and I B) α I))
      (.box (.star stepProg) (.imp I (.box stepProg I)))) :=
    pdl_box_mono hStep
  have hInd : PDLProof (.imp (.box (.star stepProg) (hoareTriple (PDLForm.and I B) α I))
      (.imp I (.box (.star stepProg) I))) := by
    have hind := PDLProof.axInd stepProg I
    have ht : PDLProof (.imp (.imp (PDLForm.and I (.box (.star stepProg) (.imp I (.box stepProg I))))
                                   (.box (.star stepProg) I))
        (.imp (.imp (.box (.star stepProg) (hoareTriple (PDLForm.and I B) α I))
                    (.box (.star stepProg) (.imp I (.box stepProg I))))
              (.imp (.box (.star stepProg) (hoareTriple (PDLForm.and I B) α I))
                    (.imp I (.box (.star stepProg) I))))) := by
      apply pdl_of_propTaut; intro v; simp only [propEval_and, propEval]
      cases propEval v I <;>
        cases v (.box (.star stepProg) (hoareTriple (PDLForm.and I B) α I)) <;>
        cases v (.box (.star stepProg) (.imp I (.box stepProg I))) <;>
        cases v (.box (.star stepProg) I) <;> rfl
    exact .mp (.mp ht hind) hBoxStep
  -- 3. Post-guard `[?¬B](I ∧ ¬B)` from `I`: `I → (¬B → I ∧ ¬B) → [?¬B](I ∧ ¬B)`.
  have hExit : PDLProof (.imp I (.box (.test (PDLForm.neg B)) (PDLForm.and I (PDLForm.neg B)))) := by
    have h1 : PDLProof (.imp I (.imp (PDLForm.neg B) (PDLForm.and I (PDLForm.neg B)))) := by
      apply pdl_of_propTaut; intro v; simp only [propEval_and, propEval_neg, propEval]
      cases propEval v I <;> cases propEval v B <;> rfl
    exact pdl_imp_trans h1 (.axTest2 (PDLForm.neg B) (PDLForm.and I (PDLForm.neg B)))
  have hPost : PDLProof (.imp (.box (.star stepProg) I)
      (.box (hoareWhile B α) (PDLForm.and I (PDLForm.neg B)))) :=
    pdl_imp_trans (pdl_box_mono hExit) (.axSeq2 (.star stepProg) (.test (PDLForm.neg B)) _)
  -- 4. Combine `hInd` and `hPost`.
  have hHoareEval : ∀ v : PDLForm → Bool,
      propEval v (hoareTriple I (hoareWhile B α) (PDLForm.and I (PDLForm.neg B))) =
        (!propEval v I || v (.box (hoareWhile B α) (PDLForm.and I (PDLForm.neg B)))) := by
    intro v; simp [hoareTriple, propEval]
  have ht : PDLProof
      (.imp (.imp (.box (.star stepProg) (hoareTriple (PDLForm.and I B) α I))
                  (.imp I (.box (.star stepProg) I)))
        (.imp (.imp (.box (.star stepProg) I)
                    (.box (hoareWhile B α) (PDLForm.and I (PDLForm.neg B))))
          (.imp (.box (.star stepProg) (hoareTriple (PDLForm.and I B) α I))
                (hoareTriple I (hoareWhile B α) (PDLForm.and I (PDLForm.neg B)))))) := by
    apply pdl_of_propTaut; intro v; simp only [hHoareEval, propEval]
    cases v (.box (.star stepProg) (hoareTriple (PDLForm.and I B) α I)) <;>
      cases propEval v I <;>
      cases v (.box (.star stepProg) I) <;>
      cases v (.box (hoareWhile B α) (PDLForm.and I (PDLForm.neg B))) <;> rfl
  exact .mp (.mp ht hInd) hPost

/-- **Hoare While-Invariant Rule** derived syntactically in `PDLProof`:
from `⊢ {I ∧ B} α {I}`, derive `⊢ {I} while B do α {I ∧ ¬B}`. -/
theorem hoare_while_proof {I B : PDLForm} {α : PDLProg}
    (hInv : PDLProof (hoareTriple (PDLForm.and I B) α I)) :
    PDLProof (hoareTriple I (hoareWhile B α) (PDLForm.and I (PDLForm.neg B))) :=
  .mp (hoare_while_schema_proof I B α) (.nec (.star (.seq (.test B) α)) hInv)

/-! ## Section 5: Flagship Theorem 3b — Failure of Compactness for PDL -/

/-- The infinite PDL formula family `Γ_{a,p} := { ⟨a*⟩ p } ∪ { [a^n] ¬p | n : ℕ }` witnessing
failure of semantic compactness for PDL. -/
def compactnessGamma (a p : ℕ) : Set PDLForm :=
  { PDLForm.dia (.star (.prog a)) (.atom p) } ∪
    { φ | ∃ n : ℕ, φ = .box (PDLProg.pow (.prog a) n) (PDLForm.neg (.atom p)) }

/-- Finite chain Kripke model on `Fin (k + 2)` where atomic program `a` steps `i ↦ i + 1` and
atomic proposition `p` holds exclusively at the terminal state `k + 1`. -/
def chainModel (a p k : ℕ) : PDLModel (Fin (k + 2)) where
  val p' i := p' = p ∧ i.val = k + 1
  rel a' i j := a' = a ∧ i.val + 1 = j.val

/-- Exact reachability along `a^n` in `chainModel a p k`: starting at state `i`, executing `a^n`
reaches state `j` if and only if `i.val + n = j.val`. -/
private theorem chainModel_rel_pow (a p k : ℕ) :
    ∀ (n : ℕ) (i j : Fin (k + 2)),
      pdlRel (chainModel a p k) (PDLProg.pow (.prog a) n) i j ↔ i.val + n = j.val
  | 0, i, j => by
    simp only [PDLProg.pow, pdlRel_skip, Nat.add_zero]
    exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  | n + 1, i, j => by
    rw [PDLProg.pow, pdlRel_seq]
    constructor
    · rintro ⟨x, hix, hxj⟩
      rw [pdlRel_prog] at hix
      have hx := (chainModel_rel_pow a p k n x j).mp hxj
      simp only [chainModel] at hix
      omega
    · intro h
      have hlt : i.val + 1 < k + 2 := by omega
      refine ⟨⟨i.val + 1, hlt⟩, ?_,
        (chainModel_rel_pow a p k n ⟨i.val + 1, hlt⟩ j).mpr (by dsimp; omega)⟩
      rw [pdlRel_prog]
      exact ⟨rfl, rfl⟩

/-- Every finite subset `Δ ⊆ compactnessGamma a p` is satisfiable on a finite chain model! -/
theorem compactnessGamma_finset_sat (a p : ℕ) (Δ : Finset PDLForm)
    (hΔ : ∀ ψ ∈ Δ, ψ ∈ compactnessGamma a p) :
    PDLSetSat (Δ : Set PDLForm) := by
  classical
  -- Extract an upper bound `K` on all exponents `n` of `[a^n] ¬p` occurring in `Δ`.
  have hexK : ∃ K : ℕ, ∀ ψ ∈ Δ,
      ∀ n : ℕ, ψ = .box (PDLProg.pow (.prog a) n) (PDLForm.neg (.atom p)) → n ≤ K := by
    induction Δ using Finset.induction_on with
    | empty => exact ⟨0, fun _ h => by simp at h⟩
    | @insert x s _ ih =>
      rcases ih (fun ψ hψ => hΔ ψ (Finset.mem_insert_of_mem hψ)) with ⟨K, hK⟩
      by_cases hx : ∃ n : ℕ, x = .box (PDLProg.pow (.prog a) n) (PDLForm.neg (.atom p))
      · rcases hx with ⟨nx, rfl⟩
        refine ⟨max K nx, fun ψ hψ n hn => ?_⟩
        rcases Finset.mem_insert.mp hψ with rfl | hψs
        · -- `pow (.prog a) nx = pow (.prog a) n` implies `nx = n` via `progSize`.
          have hps : progSize (PDLProg.pow (.prog a) nx) = progSize (PDLProg.pow (.prog a) n) := by
            injection hn with hprog _
            exact congrArg progSize hprog
          have hpowSize : ∀ m : ℕ, progSize (PDLProg.pow (.prog a) m) = 2 * m + 4 := by
            intro m
            induction m with
            | zero => simp [PDLProg.pow, PDLProg.skip, PDLForm.tt, progSize, formSize]
            | succ m ihm => simp [PDLProg.pow, progSize, ihm]; omega
          rw [hpowSize nx, hpowSize n] at hps
          omega
        · exact le_trans (hK ψ hψs n hn) (le_max_left K nx)
      · refine ⟨K, fun ψ hψ n hn => ?_⟩
        rcases Finset.mem_insert.mp hψ with rfl | hψs
        · exact absurd ⟨n, hn⟩ hx
        · exact hK ψ hψs n hn
  rcases hexK with ⟨K, hK⟩
  refine ⟨Fin (K + 2), chainModel a p K, ⟨0, by omega⟩, ?_⟩
  intro ψ hψ
  have hψm : ψ ∈ Δ := Finset.mem_coe.mp hψ
  rcases hΔ ψ hψm with hdia | ⟨n, rfl⟩
  · simp only [Set.mem_singleton_iff] at hdia
    subst hdia
    rw [pdlSat_dia]
    refine ⟨⟨K + 1, by omega⟩, ?_, (pdlSat_atom (chainModel a p K) ⟨K + 1, by omega⟩ p).mpr ⟨rfl, rfl⟩⟩
    rw [pdlRel_star_iff_exists_pow]
    exact ⟨K + 1, (chainModel_rel_pow a p K (K + 1) ⟨0, by omega⟩ ⟨K + 1, by omega⟩).mpr (by simp)⟩
  · have hnK : n ≤ K := hK _ hψm n rfl
    rw [pdlSat_box]
    intro v hv
    have hv_eq := (chainModel_rel_pow a p K n ⟨0, by omega⟩ v).mp hv
    dsimp at hv_eq
    simp only [pdlSat_neg, pdlSat_atom, chainModel]
    rintro ⟨_, hvk⟩
    omega

/-- **Flagship Theorem 3b — Failure of Compactness for `PDL` (`fl79_pdl_not_compact`):**
Every finite subset of `compactnessGamma a p` is satisfiable (on a finite chain model), yet
`compactnessGamma a p` itself is unsatisfiable across all Kripke models. -/
theorem fl79_pdl_not_compact (a p : ℕ) :
    (∀ Δ : Finset PDLForm, (∀ ψ ∈ Δ, ψ ∈ compactnessGamma a p) → PDLSetSat (Δ : Set PDLForm)) ∧
    ¬ PDLSetSat (compactnessGamma a p) := by
  refine ⟨compactnessGamma_finset_sat a p, ?_⟩
  rintro ⟨W, M, w, hsat⟩
  have hdia : pdlSat M w (PDLForm.dia (.star (.prog a)) (.atom p)) :=
    hsat _ (Or.inl rfl)
  rw [pdlSat_dia] at hdia
  rcases hdia with ⟨v, hrel, hv⟩
  rw [pdlRel_star_iff_exists_pow] at hrel
  rcases hrel with ⟨n, hpow⟩
  have hbox : pdlSat M w (.box (PDLProg.pow (.prog a) n) (PDLForm.neg (.atom p))) :=
    hsat _ (Or.inr ⟨n, rfl⟩)
  rw [pdlSat_box] at hbox
  exact (pdlSat_neg M v (.atom p)).mp (hbox v hpow) hv

/-! ## Section 6: Kernel-Verified Concrete Witnesses & Explicit Finite Countermodels -/

/-- Concrete propositional atom `p := atom 0`. -/
def exP : PDLForm := .atom 0

/-- Concrete propositional atom `q := atom 1`. -/
def exQ : PDLForm := .atom 1

/-- Concrete atomic program `a := prog 0`. -/
def exA : PDLProg := .prog 0

/-- Concrete atomic program `b := prog 1`. -/
def exB : PDLProg := .prog 1

/-- Concrete PDL instance of Segerberg's Induction Axiom `Ind`. -/
def exSegerbergInd : PDLForm :=
  .imp (PDLForm.and exP (.box (.star exA) (.imp exP (.box exA exP)))) (.box (.star exA) exP)

/-- Concrete PDL instance of the internalized `while`-loop Hoare Invariant schema. -/
def exHoareWhileRule : PDLForm :=
  .imp (.box (.star (.seq (.test exQ) exA)) (hoareTriple (PDLForm.and exP exQ) exA exP))
       (hoareTriple exP (hoareWhile exQ exA) (PDLForm.and exP (PDLForm.neg exQ)))

/-- Concrete non-valid formula `[a*]p → [a]q` refuted by a 2-state countermodel. -/
def exNonValidStarToOther : PDLForm :=
  .imp (.box (.star exA) exP) (.box exA exQ)

/-- Concrete non-valid formula `⟨a*⟩p → p` refuted by a 2-state countermodel. -/
def exNonValidDiaStarToNow : PDLForm :=
  .imp (PDLForm.dia (.star exA) exP) exP

/-- **Kernel-Verified `decide` Witness 1 (`fl79_witness_flClosure_sizes`):**
Exact `flList` cardinalities for concrete star, induction, and `while`-loop PDL formulas. -/
theorem fl79_witness_flClosure_sizes :
    (flList (.box (.star exA) exP)).length = 3 ∧
    (flList (PDLForm.neg exSegerbergInd)).length = 13 ∧
    (flList (PDLForm.neg exHoareWhileRule)).length = 24 := by
  decide

/-- **Kernel-Verified `decide` Witness 2 (`fl79_witness_decidePDLValid_segerberg_and_hoare`):**
The executable decision procedure `decidePDLValid` kernel-certifies all Segerberg axioms
(`K`, `Seq`, `Choice`, `Test`, `Mix`, `Ind`) and the internalized `while`-loop Hoare rule. -/
theorem fl79_witness_decidePDLValid_segerberg_and_hoare :
    decidePDLValid (.imp (.box exA (.imp exP exQ)) (.imp (.box exA exP) (.box exA exQ))) = true ∧
    decidePDLValid (PDLForm.iff (.box (.seq exA exB) exP) (.box exA (.box exB exP))) = true ∧
    decidePDLValid (PDLForm.iff (.box (.choice exA exB) exP)
      (PDLForm.and (.box exA exP) (.box exB exP))) = true ∧
    decidePDLValid (PDLForm.iff (.box (.test exP) exQ) (.imp exP exQ)) = true ∧
    decidePDLValid (PDLForm.iff (.box (.star exA) exP)
      (PDLForm.and exP (.box exA (.box (.star exA) exP)))) = true ∧
    decidePDLValid exSegerbergInd = true ∧
    decidePDLValid exHoareWhileRule = true := by
  decide

/-- **Kernel-Verified `decide` Witness 3 (`fl79_witness_decidePDLValid_refutations`):**
`decidePDLValid` returns `false` on both `[a*]p → [a]q` and `⟨a*⟩p → p`. -/
theorem fl79_witness_decidePDLValid_refutations :
    decidePDLValid exNonValidStarToOther = false ∧
    decidePDLValid exNonValidDiaStarToNow = false := by
  decide

/-- Explicit 2-state finite countermodel refuting both `[a*]p → [a]q` (from state `0` with
`p` true everywhere and `q` false at `1`) and `⟨a*⟩p → p` (separately on `Fin 2` with `p`
true only at `1`). -/
theorem fl79_explicit_finite_countermodels :
    ¬ PDLValid exNonValidStarToOther ∧ ¬ PDLValid exNonValidDiaStarToNow := by
  constructor
  · intro hvalid
    let M₁ : PDLModel (Fin 2) :=
      { val := fun atom _ => atom = 0
        rel := fun a u v => a = 0 ∧ u = 0 ∧ v = 1 }
    have h := hvalid (Fin 2) M₁ 0
    rw [exNonValidStarToOther, pdlSat_imp, pdlSat_box, pdlSat_box] at h
    have hall : ∀ v : Fin 2, pdlRel M₁ (.star exA) 0 v → pdlSat M₁ v exP := fun v _ =>
      (pdlSat_atom M₁ v 0).mpr rfl
    have hstep : pdlRel M₁ exA 0 1 := (pdlRel_prog M₁ 0 0 1).mpr ⟨rfl, rfl, rfl⟩
    have hq1 : (1 : ℕ) = 0 := (pdlSat_atom M₁ 1 1).mp (h hall 1 hstep)
    cases hq1
  · intro hvalid
    let M₂ : PDLModel (Fin 2) :=
      { val := fun atom w => atom = 0 ∧ w = 1
        rel := fun a u v => a = 0 ∧ u = 0 ∧ v = 1 }
    have h := hvalid (Fin 2) M₂ 0
    rw [exNonValidDiaStarToNow, pdlSat_imp, pdlSat_dia] at h
    have hstep : pdlRel M₂ (.star exA) 0 1 :=
      (pdlRel_star M₂ exA 0 1).mpr
        (Relation.ReflTransGen.single ((pdlRel_prog M₂ 0 0 1).mpr ⟨rfl, rfl, rfl⟩))
    have hp1 : pdlSat M₂ 1 exP := (pdlSat_atom M₂ 1 0).mpr ⟨rfl, rfl⟩
    have hp0 : (0 : ℕ) = 0 ∧ (0 : Fin 2) = 1 := (pdlSat_atom M₂ 0 0).mp (h ⟨1, hstep, hp1⟩)
    exact absurd hp0.2 (by decide)

end PNP.FL79SegerbergCompleteAndHoareTheorem
