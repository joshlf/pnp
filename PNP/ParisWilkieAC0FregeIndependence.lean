/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ParisWilkieAC0FregeCore

/-!
# Paris–Wilkie (`1985`) `V⁰` Proof Translation, `Σ^B_1` Witnessing, and Unconditional Independence

Building on `PNP.ParisWilkieAC0FregeCore` (two-sorted `V⁰`/`V⁰[2]` syntax and semantics,
Paris–Wilkie `Σ^B_0 → AC⁰` and `Σ^B_0[2] → AC⁰[2]` translations, unconditional `V⁰`
non-definability of `PARITY`, and constant-depth `AC⁰`-Frege sequent calculus `AC0FregeDerivation`),
this module proves the proof-theoretic translation, `Σ^B_1` witnessing, and unconditional
independence theorems for `V⁰`, strictly within `[propext, Quot.sound]`:

1. **Two-Sorted `V⁰` Sequent Calculus & Paris–Wilkie (`1985`) Proof Translation (`Section 5`):**
   - Formalizes `V0Proof Γ Δ` covering identity, structural rules, `Σ^B_0`-cut, propositional
     connectives, bounded number quantifiers, Cook–Nguyen `2-BASIC` axioms, and `Σ^B_0`-Induction,
     proving soundness (`v0Proof_sound`).
   - Compiles every `π : V0Proof Γ Δ` into an explicit constant-depth (`d_π`), polynomial-size
     (`(n + 2) ^ k_π`), XOR-free `AC⁰`-Frege derivation of `⟦Γ ⇒ Δ⟧_n`
     (`paris_wilkie_v0_proof_to_ac0_frege`).
2. **Proof-Complexity Lower-Bound Transfer (`Section 6`):**
   - Proves that any tautology or CNF family requiring superpolynomial constant-depth `AC⁰`-Frege
     proofs is unprovable in `V⁰` (`ac0_frege_superpoly_lb_implies_v0_unprovable`,
     `ac0_frege_cnf_superpoly_lb_implies_v0_unprovable`).
3. **`V⁰` `Σ^B_1` Witnessing in `AC⁰` & Unconditional Independence (`Section 7`):**
   - Uses `SigmaB0StrDef` and capture-free string substitution `SigmaB0Form.substStr` from
     `PNP.ParisWilkieAC0FregeCore` to formalize `V0SigmaB1Proof` (`V0Proof` + `Σ^B_0`-Comprehension
     + existential string introduction + `Σ^B_1`-cut).
   - Proves the Cook–Nguyen `V⁰` Witnessing Theorem (`v0_sigma11_witnessing_in_ac0`): every
     `V⁰`-provable `∀X ∃Y, φ(X, Y)` with `φ ∈ Σ^B_0` is witnessed by an `AC⁰`-computable string
     function `F(X)`.
   - Encodes running-parity prefix comprehension as a pure `Σ^B_0` recurrence
     (`isParityPrefixForm`) and proves unconditionally (`v0_cannot_prove_parity_comprehension`)
     that `V⁰` cannot prove `∀X ∃Y, IsParityPrefix(X, Y)`, while `V⁰[2]` witnesses it directly
     (`v0_mod2_witnesses_parity_prefix`), yielding the full `V⁰ ⊊ V⁰[2]` separation
     (`v0_strictly_weaker_than_v0_mod2`).

## Modeling Boundaries

- Existential string quantifiers in `V0SigmaB1Proof` fix the witness string length to a bounding
  `NumTerm` (`∃Y` of length `t`), matching two-sorted `V⁰` comprehension over `{0, ..., t - 1}`.
-/

namespace PNP.ParisWilkieAC0FregeIndependence

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC0ParityLowerBound hiding Word Literal Term DNF Clause CNF
open PNP.AC02FregeWRPBarrier hiding Word

/-! ## Section 5: Two-Sorted `V⁰` Sequent Calculus & Paris–Wilkie (`1985`) Proof Translation -/

/-- Decidable check for whether a `SigmaB0Form` is a pure first-sort arithmetic atom (`eq`, `le`,
or `lt`). -/
def SigmaB0Form.isArithAtom : SigmaB0Form → Bool
  | .eq _ _ | .le _ _ | .lt _ _ => true
  | _ => false

/-- Evaluate a pure arithmetic atom using only number and string-length environments `(ρ, L)`. -/
def satArithAtom (ρ L : Nat → Nat) : SigmaB0Form → Bool
  | .eq t₁ t₂ => decide (t₁.evalLen ρ L = t₂.evalLen ρ L)
  | .le t₁ t₂ => decide (t₁.evalLen ρ L ≤ t₂.evalLen ρ L)
  | .lt t₁ t₂ => decide (t₁.evalLen ρ L < t₂.evalLen ρ L)
  | _ => false

/-- Two-sorted `V⁰` Gentzen sequent calculus (`V0Proof Γ Δ`) over `Σ^B_0` formulas, covering
identity, structural rules, `Σ^B_0`-cut, propositional connectives, bounded number quantifiers,
Cook–Nguyen `2-BASIC` axioms, and `Σ^B_0`-Induction (`ind`). -/
inductive V0Proof : List SigmaB0Form → List SigmaB0Form → Type where
  | ax (φ : SigmaB0Form) : V0Proof [φ] [φ]
  | weakL {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) : V0Proof Γ Δ → V0Proof (φ :: Γ) Δ
  | weakR {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) : V0Proof Γ Δ → V0Proof Γ (φ :: Δ)
  | contrL {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) :
      V0Proof (φ :: φ :: Γ) Δ → V0Proof (φ :: Γ) Δ
  | contrR {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) :
      V0Proof Γ (φ :: φ :: Δ) → V0Proof Γ (φ :: Δ)
  | exchL {Γ₁ Γ₂ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0Proof (Γ₁ ++ φ :: ψ :: Γ₂) Δ → V0Proof (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {Γ Δ₁ Δ₂ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0Proof Γ (Δ₁ ++ φ :: ψ :: Δ₂) → V0Proof Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  | cut {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) :
      V0Proof Γ (φ :: Δ) → V0Proof (φ :: Γ) Δ → V0Proof Γ Δ
  | constFalseL : V0Proof [.const false] []
  | constTrueR : V0Proof [] [.const true]
  | negL {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) :
      V0Proof Γ (φ :: Δ) → V0Proof (.neg φ :: Γ) Δ
  | negR {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) :
      V0Proof (φ :: Γ) Δ → V0Proof Γ (.neg φ :: Δ)
  | andL₁ {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0Proof (φ :: Γ) Δ → V0Proof (.and φ ψ :: Γ) Δ
  | andL₂ {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0Proof (ψ :: Γ) Δ → V0Proof (.and φ ψ :: Γ) Δ
  | andR {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0Proof Γ (φ :: Δ) → V0Proof Γ (ψ :: Δ) → V0Proof Γ (.and φ ψ :: Δ)
  | orL {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0Proof (φ :: Γ) Δ → V0Proof (ψ :: Γ) Δ → V0Proof (.or φ ψ :: Γ) Δ
  | orR₁ {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0Proof Γ (φ :: Δ) → V0Proof Γ (.or φ ψ :: Δ)
  | orR₂ {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0Proof Γ (ψ :: Δ) → V0Proof Γ (.or φ ψ :: Δ)
  | bAllL {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form) :
      V0Proof (φ.substNum x s :: Γ) Δ → V0Proof (.lt s b :: .bAll x b φ :: Γ) Δ
  | bAllR {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
      (hfresh : b.maxVar < x ∧ (∀ γ ∈ Γ, γ.maxVar < x) ∧ (∀ δ ∈ Δ, δ.maxVar < x)) :
      V0Proof (.lt (.var x) b :: Γ) (φ :: Δ) → V0Proof Γ (.bAll x b φ :: Δ)
  | bExL {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
      (hfresh : b.maxVar < x ∧ (∀ γ ∈ Γ, γ.maxVar < x) ∧ (∀ δ ∈ Δ, δ.maxVar < x)) :
      V0Proof (.lt (.var x) b :: φ :: Γ) Δ → V0Proof (.bEx x b φ :: Γ) Δ
  | bExR {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form) :
      V0Proof Γ (φ.substNum x s :: Δ) → V0Proof (.lt s b :: Γ) (.bEx x b φ :: Δ)
  | basicAddZero (t : NumTerm) : V0Proof [] [.eq (.add t .zero) t]
  | basicAddSucc (t₁ t₂ : NumTerm) :
      V0Proof [] [.eq (.add t₁ (.add t₂ .one)) (.add (.add t₁ t₂) .one)]
  | basicMulZero (t : NumTerm) : V0Proof [] [.eq (.mul t .zero) .zero]
  | basicMulSucc (t₁ t₂ : NumTerm) :
      V0Proof [] [.eq (.mul t₁ (.add t₂ .one)) (.add (.mul t₁ t₂) t₁)]
  | basicLtZero (t : NumTerm) : V0Proof [.lt t .zero] []
  | basicLtSucc (t₁ t₂ : NumTerm) : V0Proof [] [.iff (.lt t₁ (.add t₂ .one)) (.le t₁ t₂)]
  | basicLeIff (t₁ t₂ : NumTerm) :
      V0Proof [] [.iff (.le t₁ t₂) (.or (.lt t₁ t₂) (.eq t₁ t₂))]
  | basicEqRefl (t : NumTerm) : V0Proof [] [.eq t t]
  | basicEqSymm (t₁ t₂ : NumTerm) : V0Proof [.eq t₁ t₂] [.eq t₂ t₁]
  | basicEqTrans (t₁ t₂ t₃ : NumTerm) : V0Proof [.eq t₁ t₂, .eq t₂ t₃] [.eq t₁ t₃]
  | basicMemLtLen (t : NumTerm) (X : Nat) : V0Proof [.mem t X] [.lt t (.len X)]
  | basicMemCong (t₁ t₂ : NumTerm) (X : Nat) : V0Proof [.eq t₁ t₂, .mem t₁ X] [.mem t₂ X]
  | basicArith {Γ Δ : List SigmaB0Form}
      (hatoms : ∀ φ ∈ Γ ++ Δ, φ.isArithAtom = true)
      (hvalid : ∀ ρ L : Nat → Nat,
        (∀ γ ∈ Γ, satArithAtom ρ L γ = true) → ∃ δ ∈ Δ, satArithAtom ρ L δ = true) :
      V0Proof Γ Δ
  | ind {Γ Δ : List SigmaB0Form} (x : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (hfresh : (∀ γ ∈ Γ, γ.maxVar < x) ∧ (∀ δ ∈ Δ, δ.maxVar < x)) :
      V0Proof Γ (φ.substNum x .zero :: Δ) →
      V0Proof (φ :: Γ) (φ.substNum x (.add (.var x) .one) :: Δ) →
      V0Proof Γ (φ.substNum x t :: Δ)

/-- Semantic truth of a `Σ^B_0` sequent `Γ ⇒ Δ` under two-sorted assignment `(ρ, σ)`. -/
def satV0Sequent (ρ : Nat → Nat) (σ : Nat → Word) (Γ Δ : List SigmaB0Form) : Prop :=
  (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) → ∃ δ ∈ Δ, satSigmaB0 ρ σ δ = true

private theorem satSigmaB0_eq_satArithAtom (ρ : Nat → Nat) (σ : Nat → Word) (φ : SigmaB0Form)
    (ha : φ.isArithAtom = true) :
    satSigmaB0 ρ σ φ = satArithAtom ρ (fun X => (σ X).length) φ := by
  cases φ <;> simp [SigmaB0Form.isArithAtom] at ha <;> rfl

private theorem mem_exch_form {α : Type} (A₁ A₂ : List α) (φ ψ x : α)
    (hx : x ∈ A₁ ++ φ :: ψ :: A₂) : x ∈ A₁ ++ ψ :: φ :: A₂ := by
  rcases List.mem_append.mp hx with h1 | h2
  · exact List.mem_append_left _ h1
  · apply List.mem_append_right
    rcases List.mem_cons.mp h2 with rfl | h3
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp h3 with rfl | h4
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h4)

private theorem satSigmaB0_update_above (σ : Nat → Word) (φ : SigmaB0Form) (ρ : Nat → Nat) (x i : Nat)
    (h : φ.maxVar < x) : satSigmaB0 (updateEnv ρ x i) σ φ = satSigmaB0 ρ σ φ :=
  satSigmaB0_congr_env σ φ (updateEnv ρ x i) ρ fun _ hy =>
    updateEnv_ne ρ i (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy h))

/-- **Soundness of `V0Proof` (`[propext, Quot.sound]`):**
Every `V0Proof Γ Δ` holds semantically under every two-sorted assignment `(ρ, σ)`. -/
theorem v0Proof_sound {Γ Δ : List SigmaB0Form} (π : V0Proof Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word), satV0Sequent ρ σ Γ Δ := by
  induction π with
  | ax φ => intro ρ σ h; exact ⟨φ, List.mem_cons_self, h φ List.mem_cons_self⟩
  | weakL φ _ ih =>
      intro ρ σ h; exact ih ρ σ fun γ hγ => h γ (List.mem_cons_of_mem _ hγ)
  | weakR φ _ ih =>
      intro ρ σ h
      obtain ⟨δ, hδ, hδt⟩ := ih ρ σ h
      exact ⟨δ, List.mem_cons_of_mem _ hδ, hδt⟩
  | contrL _ _ ih =>
      intro ρ σ h; exact ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ h _ List.mem_cons_self) (h γ)
  | contrR _ _ ih =>
      intro ρ σ h; obtain ⟨δ, hδ, hδt⟩ := ih ρ σ h
      exact ⟨δ, (List.mem_cons.mp hδ).elim (fun e => e ▸ List.mem_cons_self) id, hδt⟩
  | exchL φ ψ _ ih =>
      intro ρ σ h; exact ih ρ σ fun γ hγ => h γ (mem_exch_form _ _ φ ψ γ hγ)
  | exchR φ ψ _ ih =>
      intro ρ σ h; obtain ⟨δ, hδ, hδt⟩ := ih ρ σ h
      exact ⟨δ, mem_exch_form _ _ φ ψ δ hδ, hδt⟩
  | cut _ _ _ ih1 ih2 =>
      intro ρ σ h; obtain ⟨δ, hδ, hδt⟩ := ih1 ρ σ h
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact ih2 ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hδt) (h γ)
      · exact ⟨δ, hrest, hδt⟩
  | constFalseL => intro ρ σ h; cases h (.const false) List.mem_cons_self
  | constTrueR => intro ρ σ _; exact ⟨.const true, List.mem_cons_self, rfl⟩
  | negL φ _ ih =>
      intro ρ σ h
      have hneg := h (.neg φ) List.mem_cons_self
      obtain ⟨δ, hδ, hδt⟩ := ih ρ σ fun γ hγ => h γ (List.mem_cons_of_mem _ hγ)
      rcases List.mem_cons.mp hδ with rfl | hrest
      · dsimp only [satSigmaB0] at hneg; rw [hδt] at hneg; cases hneg
      · exact ⟨δ, hrest, hδt⟩
  | negR φ _ ih =>
      intro ρ σ h
      cases hφ : satSigmaB0 ρ σ φ with
      | false => exact ⟨.neg φ, List.mem_cons_self, by simp [satSigmaB0, hφ]⟩
      | true =>
          obtain ⟨δ, hδ, hδt⟩ := ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hφ) (h γ)
          exact ⟨δ, List.mem_cons_of_mem _ hδ, hδt⟩
  | andL₁ φ ψ _ ih =>
      intro ρ σ h
      have hand := (Bool.and_eq_true _ _).mp (h (.and φ ψ) List.mem_cons_self)
      exact ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hand.1) fun hγ' => h γ (List.mem_cons_of_mem _ hγ')
  | andL₂ φ ψ _ ih =>
      intro ρ σ h
      have hand := (Bool.and_eq_true _ _).mp (h (.and φ ψ) List.mem_cons_self)
      exact ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hand.2) fun hγ' => h γ (List.mem_cons_of_mem _ hγ')
  | andR φ ψ _ _ ih1 ih2 =>
      intro ρ σ h
      obtain ⟨δ₁, hδ₁, h1⟩ := ih1 ρ σ h
      rcases List.mem_cons.mp hδ₁ with rfl | hrest1
      · obtain ⟨δ₂, hδ₂, h2⟩ := ih2 ρ σ h
        rcases List.mem_cons.mp hδ₂ with rfl | hrest2
        · exact ⟨.and δ₁ δ₂, List.mem_cons_self, by simp [satSigmaB0, h1, h2]⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hrest2, h2⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hrest1, h1⟩
  | orL φ ψ _ _ ih1 ih2 =>
      intro ρ σ h
      rcases (Bool.or_eq_true _ _).mp (h (.or φ ψ) List.mem_cons_self) with h1 | h2
      · exact ih1 ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ h1) fun hγ' => h γ (List.mem_cons_of_mem _ hγ')
      · exact ih2 ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ h2) fun hγ' => h γ (List.mem_cons_of_mem _ hγ')
  | orR₁ φ ψ _ ih =>
      intro ρ σ h; obtain ⟨δ, hδ, hδt⟩ := ih ρ σ h
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact ⟨.or δ ψ, List.mem_cons_self, by simp [satSigmaB0, hδt]⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hδt⟩
  | orR₂ φ ψ _ ih =>
      intro ρ σ h; obtain ⟨δ, hδ, hδt⟩ := ih ρ σ h
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact ⟨.or φ δ, List.mem_cons_self, by simp [satSigmaB0, hδt]⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hδt⟩
  | bAllL x b s φ _ ih =>
      intro ρ σ h
      have hlt : s.eval ρ σ < b.eval ρ σ := of_decide_eq_true (h (.lt s b) List.mem_cons_self)
      have hall := List.all_eq_true.mp (h (.bAll x b φ) (List.mem_cons_of_mem _ List.mem_cons_self))
      have hinst : satSigmaB0 ρ σ (φ.substNum x s) = true := by
        rw [satSigmaB0_substNum]; exact hall (s.eval ρ σ) (List.mem_range.mpr hlt)
      exact ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hinst) fun hγ' =>
        h γ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hγ'))
  | bAllR x b φ hfresh _ ih =>
      intro ρ σ h
      cases hall : (List.range (b.eval ρ σ)).all (fun i => satSigmaB0 (updateEnv ρ x i) σ φ) with
      | true => exact ⟨.bAll x b φ, List.mem_cons_self, hall⟩
      | false =>
          obtain ⟨i, hi, hif⟩ : ∃ i ∈ List.range (b.eval ρ σ), satSigmaB0 (updateEnv ρ x i) σ φ = false := by
            by_contra hex
            have ht : (List.range (b.eval ρ σ)).all (fun i => satSigmaB0 (updateEnv ρ x i) σ φ) = true :=
              List.all_eq_true.mpr fun i hi => by
                cases hv : satSigmaB0 (updateEnv ρ x i) σ φ with
                | true => rfl
                | false => exact False.elim (hex ⟨i, hi, hv⟩)
            rw [ht] at hall; cases hall
          have hi_lt : i < b.eval ρ σ := List.mem_range.mp hi
          have hb_eq : b.eval (updateEnv ρ x i) σ = b.eval ρ σ :=
            evalLen_update_above b ρ _ x i hfresh.1
          obtain ⟨δ, hδ, hδt⟩ := ih (updateEnv ρ x i) σ fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hγ'
            · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
              exact decide_eq_true (by dsimp only [NumTerm.eval] at hb_eq hi_lt; rw [hb_eq]; exact hi_lt)
            · rw [satSigmaB0_update_above σ γ ρ x i (hfresh.2.1 γ hγ')]; exact h γ hγ'
          rcases List.mem_cons.mp hδ with rfl | hrest
          · rw [hif] at hδt; cases hδt
          · rw [satSigmaB0_update_above σ δ ρ x i (hfresh.2.2 δ hrest)] at hδt
            exact ⟨δ, List.mem_cons_of_mem _ hrest, hδt⟩
  | bExL x b φ hfresh _ ih =>
      intro ρ σ h
      have hex := List.any_eq_true.mp (h (.bEx x b φ) List.mem_cons_self)
      obtain ⟨i, hi, hit⟩ := hex
      have hi_lt : i < b.eval ρ σ := List.mem_range.mp hi
      have hb_eq : b.eval (updateEnv ρ x i) σ = b.eval ρ σ :=
        evalLen_update_above b ρ _ x i hfresh.1
      obtain ⟨δ, hδ, hδt⟩ := ih (updateEnv ρ x i) σ fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
          exact decide_eq_true (by dsimp only [NumTerm.eval] at hb_eq hi_lt; rw [hb_eq]; exact hi_lt)
        · rcases List.mem_cons.mp h1 with rfl | hγ'
          · exact hit
          · rw [satSigmaB0_update_above σ γ ρ x i (hfresh.2.1 γ hγ')]
            exact h γ (List.mem_cons_of_mem _ hγ')
      rw [satSigmaB0_update_above σ δ ρ x i (hfresh.2.2 δ hδ)] at hδt
      exact ⟨δ, hδ, hδt⟩
  | bExR x b s φ _ ih =>
      intro ρ σ h
      have hlt : s.eval ρ σ < b.eval ρ σ := of_decide_eq_true (h (.lt s b) List.mem_cons_self)
      obtain ⟨δ, hδ, hδt⟩ := ih ρ σ fun γ hγ => h γ (List.mem_cons_of_mem _ hγ)
      rcases List.mem_cons.mp hδ with rfl | hrest
      · rw [satSigmaB0_substNum] at hδt
        exact ⟨.bEx x b φ, List.mem_cons_self,
          List.any_eq_true.mpr ⟨s.eval ρ σ, List.mem_range.mpr hlt, hδt⟩⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hδt⟩
  | basicAddZero t =>
      intro ρ σ _; exact ⟨_, List.mem_cons_self, decide_eq_true (Nat.add_zero _)⟩
  | basicAddSucc t₁ t₂ =>
      intro ρ σ _; exact ⟨_, List.mem_cons_self, decide_eq_true (Nat.add_assoc _ _ _).symm⟩
  | basicMulZero t =>
      intro ρ σ _; exact ⟨_, List.mem_cons_self, decide_eq_true (Nat.mul_zero _)⟩
  | basicMulSucc t₁ t₂ =>
      intro ρ σ _; exact ⟨_, List.mem_cons_self, decide_eq_true (by
        dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [Nat.mul_add, Nat.mul_one])⟩
  | basicLtZero t =>
      intro ρ σ h
      have hlt := of_decide_eq_true (h (.lt t .zero) List.mem_cons_self)
      exact absurd hlt (Nat.not_lt_zero _)
  | basicLtSucc t₁ t₂ =>
      intro ρ σ _
      refine ⟨_, List.mem_cons_self, ?_⟩
      rw [satSigmaB0_iff]; dsimp only [satSigmaB0]
      change (decide (t₁.eval ρ σ < t₂.eval ρ σ + 1) == decide (t₁.eval ρ σ ≤ t₂.eval ρ σ)) = true
      by_cases h : t₁.eval ρ σ ≤ t₂.eval ρ σ
      · rw [decide_eq_true h, decide_eq_true (Nat.lt_succ_of_le h)]; rfl
      · rw [decide_eq_false h, decide_eq_false (fun h1 => h (Nat.le_of_lt_succ h1))]; rfl
  | basicLeIff t₁ t₂ =>
      intro ρ σ _
      refine ⟨_, List.mem_cons_self, ?_⟩
      rw [satSigmaB0_iff]; dsimp only [satSigmaB0]
      by_cases h1 : t₁.eval ρ σ < t₂.eval ρ σ
      · rw [decide_eq_true h1, decide_eq_true (Nat.le_of_lt h1)]; rfl
      · by_cases h2 : t₁.eval ρ σ = t₂.eval ρ σ
        · rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true (Nat.le_of_eq h2)]; rfl
        · have hle : ¬(t₁.eval ρ σ ≤ t₂.eval ρ σ) := fun h =>
            (Nat.lt_or_eq_of_le h).elim h1 h2
          rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false hle]; rfl
  | basicEqRefl t => intro ρ σ _; exact ⟨_, List.mem_cons_self, decide_eq_true rfl⟩
  | basicEqSymm t₁ t₂ =>
      intro ρ σ h
      exact ⟨_, List.mem_cons_self, decide_eq_true (of_decide_eq_true (h _ List.mem_cons_self)).symm⟩
  | basicEqTrans _ _ _ =>
      intro ρ σ h
      exact ⟨_, List.mem_cons_self, decide_eq_true
        ((of_decide_eq_true (h _ List.mem_cons_self)).trans
          (of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩
  | basicMemLtLen t X =>
      intro ρ σ h
      have hm := h (.mem t X) List.mem_cons_self
      dsimp only [satSigmaB0, OracleCircuit.lookup] at hm
      refine ⟨_, List.mem_cons_self, decide_eq_true ?_⟩
      by_cases hlt : t.eval ρ σ < (σ X).length
      · exact hlt
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hm; cases hm
  | basicMemCong t₁ t₂ X =>
      intro ρ σ h
      have heq : t₁.eval ρ σ = t₂.eval ρ σ := of_decide_eq_true (h _ List.mem_cons_self)
      have hm := h (.mem t₁ X) (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [satSigmaB0] at hm ⊢
      exact ⟨_, List.mem_cons_self, by dsimp only [satSigmaB0]; rw [← heq]; exact hm⟩
  | basicArith hatoms hvalid =>
      intro ρ σ h
      obtain ⟨δ, hδ, hδt⟩ := hvalid ρ (fun X => (σ X).length) fun γ hγ => by
        rw [← satSigmaB0_eq_satArithAtom ρ σ γ (hatoms γ (List.mem_append_left _ hγ))]
        exact h γ hγ
      exact ⟨δ, hδ, by rwa [satSigmaB0_eq_satArithAtom ρ σ δ (hatoms δ (List.mem_append_right _ hδ))]⟩
  | @ind Γ₀ Δ₀ x t φ hfresh _ _ ih0 ihs =>
      intro ρ σ h
      have hgo : ∀ m : Nat, ∃ δ ∈ φ :: Δ₀,
          (δ = φ ∧ satSigmaB0 (updateEnv ρ x m) σ φ = true) ∨
          (δ ∈ Δ₀ ∧ satSigmaB0 ρ σ δ = true) := by
        intro m
        induction m with
        | zero =>
            obtain ⟨δ, hδ, hδt⟩ := ih0 ρ σ h
            rcases List.mem_cons.mp hδ with rfl | hrest
            · rw [satSigmaB0_substNum] at hδt
              exact ⟨φ, List.mem_cons_self, Or.inl ⟨rfl, hδt⟩⟩
            · exact ⟨δ, List.mem_cons_of_mem _ hrest, Or.inr ⟨hrest, hδt⟩⟩
        | succ m ihm =>
            obtain ⟨δ, _, hcase⟩ := ihm
            rcases hcase with ⟨_, hm⟩ | ⟨hrest, hδt⟩
            · obtain ⟨δ', hδ', hδ't⟩ := ihs (updateEnv ρ x m) σ fun γ hγ => by
                rcases List.mem_cons.mp hγ with rfl | hγ'
                · exact hm
                · rw [satSigmaB0_update_above σ γ ρ x m (hfresh.1 γ hγ')]; exact h γ hγ'
              rcases List.mem_cons.mp hδ' with rfl | hrest'
              · rw [satSigmaB0_substNum] at hδ't
                have hupd : updateEnv (updateEnv ρ x m) x
                    ((NumTerm.add (.var x) .one).eval (updateEnv ρ x m) σ) =
                    updateEnv ρ x (m + 1) := by
                  funext y; by_cases hy : y = x
                  · subst hy; rw [updateEnv_same, updateEnv_same]; dsimp only [NumTerm.eval, NumTerm.evalLen]
                    rw [updateEnv_same]
                  · rw [updateEnv_ne _ _ hy, updateEnv_ne _ _ hy, updateEnv_ne _ _ hy]
                rw [hupd] at hδ't
                exact ⟨φ, List.mem_cons_self, Or.inl ⟨rfl, hδ't⟩⟩
              · rw [satSigmaB0_update_above σ δ' ρ x m (hfresh.2 δ' hrest')] at hδ't
                exact ⟨δ', List.mem_cons_of_mem _ hrest', Or.inr ⟨hrest', hδ't⟩⟩
            · exact ⟨δ, List.mem_cons_of_mem _ hrest, Or.inr ⟨hrest, hδt⟩⟩
      obtain ⟨δ, _, hcase⟩ := hgo (t.eval ρ σ)
      rcases hcase with ⟨_, hmt⟩ | ⟨hrest, hδt⟩
      · exact ⟨φ.substNum x t, List.mem_cons_self, by rw [satSigmaB0_substNum]; exact hmt⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hδt⟩

/-! ### Paris–Wilkie (`1985`) Proof Compiler (`V0Proof` → Constant-Depth Polynomial `AC⁰`-Frege) -/

/-- Translate a `Σ^B_0` sequent `Γ ⇒ Δ` into an `AC0Sequent n` via `pwTranslate n ρ`. -/
def pwSequent (n : Nat) (ρ : Nat → Nat) (Γ Δ : List SigmaB0Form) : AC0Sequent n :=
  ⟨Γ.map (pwTranslate n ρ), Δ.map (pwTranslate n ρ)⟩

/-- Every translated sequent `pwSequent n ρ Γ Δ` is XOR-free (`hasNoXor = true`). -/
theorem pwSequent_hasNoXor (n : Nat) (ρ : Nat → Nat) (Γ Δ : List SigmaB0Form) :
    (pwSequent n ρ Γ Δ).hasNoXor = true := by
  dsimp only [pwSequent, AC0Sequent.hasNoXor]
  rw [Bool.and_eq_true, List.all_map, List.all_map, List.all_eq_true, List.all_eq_true]
  exact ⟨fun γ _ => pwTranslate_hasNoXor n γ ρ, fun δ _ => pwTranslate_hasNoXor n δ ρ⟩

/-- Maximum `qdepth` over a list of `SigmaB0Form`s. -/
def listQDepth : List SigmaB0Form → Nat
  | [] => 0
  | φ :: fs => max φ.qdepth (listQDepth fs)

private theorem pwTranslate_list_maxDepth_le (n : Nat) (ρ : Nat → Nat) :
    ∀ fs : List SigmaB0Form,
      AC02Formula.depth.maxDepth (fs.map (pwTranslate n ρ)) ≤ listQDepth fs
  | [] => Nat.le_refl 0
  | φ :: fs => by
      dsimp only [List.map_cons, AC02Formula.depth.maxDepth, listQDepth]
      exact Nat.max_le.mpr
        ⟨Nat.le_trans (pwTranslate_depth_le n φ ρ) (Nat.le_max_left _ _),
          Nat.le_trans (pwTranslate_list_maxDepth_le n ρ fs) (Nat.le_max_right _ _)⟩

/-- Uniform depth bound for `pwSequent n ρ Γ Δ`. -/
theorem pwSequent_depth_le (n : Nat) (ρ : Nat → Nat) (Γ Δ : List SigmaB0Form) :
    (pwSequent n ρ Γ Δ).depth ≤ max (listQDepth Γ) (listQDepth Δ) :=
  Nat.max_le.mpr
    ⟨Nat.le_trans (pwTranslate_list_maxDepth_le n ρ Γ) (Nat.le_max_left _ _),
      Nat.le_trans (pwTranslate_list_maxDepth_le n ρ Δ) (Nat.le_max_right _ _)⟩

/-- Polynomial size exponent bounding `sumSize (fs.map (pwTranslate n ρ)) ≤ B ^ listSizeExp fs`. -/
def listSizeExp : List SigmaB0Form → Nat
  | [] => 1
  | φ :: fs => max φ.sizeExp (listSizeExp fs) + 1

private theorem pwTranslate_list_sumSize_le (n B : Nat) (hB : n + 2 ≤ B) (ρ : Nat → Nat)
    (hρ : ∀ x, ρ x ≤ B) :
    ∀ fs : List SigmaB0Form,
      AC02Formula.size.sumSize (fs.map (pwTranslate n ρ)) ≤ B ^ listSizeExp fs
  | [] => Nat.zero_le _
  | φ :: fs => by
      have h1 := pwTranslate_size_le_pow n φ B hB ρ hρ
      have h2 := pwTranslate_list_sumSize_le n B hB ρ hρ fs
      have hB2 : 2 ≤ B := by omega
      let m := max φ.sizeExp (listSizeExp fs)
      have hm1 : B ^ φ.sizeExp ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hm2 : B ^ listSizeExp fs ≤ B ^ m :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      dsimp only [List.map_cons, AC02Formula.size.sumSize, listSizeExp]
      calc (pwTranslate n ρ φ).size + AC02Formula.size.sumSize (fs.map (pwTranslate n ρ))
            ≤ 2 * B ^ m := by omega
        _ ≤ B * B ^ m := Nat.mul_le_mul_right _ hB2
        _ = B ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Polynomial size bound for `pwSequent n ρ Γ Δ`. -/
theorem pwSequent_size_le (n B : Nat) (hB : n + 2 ≤ B) (ρ : Nat → Nat) (hρ : ∀ x, ρ x ≤ B)
    (Γ Δ : List SigmaB0Form) :
    (pwSequent n ρ Γ Δ).size ≤ B ^ (max (listSizeExp Γ) (listSizeExp Δ) + 2) := by
  have h1 := pwTranslate_list_sumSize_le n B hB ρ hρ Γ
  have h2 := pwTranslate_list_sumSize_le n B hB ρ hρ Δ
  have hB2 : 2 ≤ B := by omega
  let m := max (listSizeExp Γ) (listSizeExp Δ)
  have hm1 : B ^ listSizeExp Γ ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have hm2 : B ^ listSizeExp Δ ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have hpos : 1 ≤ B ^ m := Nat.pow_pos (by omega)
  have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB2 hB2
  dsimp only [pwSequent, AC0Sequent.size]
  calc AC02Formula.size.sumSize (Γ.map (pwTranslate n ρ)) +
        AC02Formula.size.sumSize (Δ.map (pwTranslate n ρ)) + 1
        ≤ 4 * B ^ m := by omega
    _ ≤ B ^ 2 * B ^ m := Nat.mul_le_mul_right _ h4
    _ = B ^ (m + 2) := by rw [Nat.pow_add, Nat.mul_comm]

/-- Constant depth bound depending only on the `V0Proof` tree `π` (independent of input length
`n` and number environment `ρ`). -/
def V0Proof.depthBound {Γ Δ : List SigmaB0Form} : V0Proof Γ Δ → Nat
  | .ax _ => max (listQDepth Γ) (listQDepth Δ)
  | .weakL _ p | .weakR _ p | .contrL _ p | .contrR _ p
  | .exchL _ _ p | .exchR _ _ p | .negL _ p | .negR _ p
  | .andL₁ _ _ p | .andL₂ _ _ p | .orR₁ _ _ p | .orR₂ _ _ p
  | .bAllL _ _ _ _ p | .bAllR _ _ _ _ p | .bExL _ _ _ _ p
  | .bExR _ _ _ _ p =>
      max (max (listQDepth Γ) (listQDepth Δ)) p.depthBound
  | .cut _ p₁ p₂ | .andR _ _ p₁ p₂ | .orL _ _ p₁ p₂
  | .ind _ _ _ _ p₁ p₂ =>
      max (max (listQDepth Γ) (listQDepth Δ)) (max p₁.depthBound p₂.depthBound)
  | .constFalseL | .constTrueR | .basicAddZero _ | .basicAddSucc _ _
  | .basicMulZero _ | .basicMulSucc _ _ | .basicLtZero _
  | .basicEqRefl _ | .basicEqSymm _ _ | .basicEqTrans _ _ _
  | .basicMemLtLen _ _ | .basicMemCong _ _ _ | .basicArith _ _ => 0
  | .basicLtSucc _ _ | .basicLeIff _ _ => 3

/-- Polynomial exponent bounding the maximum sequent size emitted during compilation of `π`. -/
def V0Proof.maxSeqExp {Γ Δ : List SigmaB0Form} : V0Proof Γ Δ → Nat
  | .ax _ => max (listSizeExp Γ) (listSizeExp Δ) + 3
  | .weakL _ p | .weakR _ p | .contrL _ p | .contrR _ p
  | .exchL _ _ p | .exchR _ _ p | .negL _ p | .negR _ p
  | .andL₁ _ _ p | .andL₂ _ _ p | .orR₁ _ _ p | .orR₂ _ _ p
  | .bAllL _ _ _ _ p | .bExR _ _ _ _ p =>
      max (max (listSizeExp Γ) (listSizeExp Δ) + 3) p.maxSeqExp
  | .bAllR _ b _ _ p | .bExL _ b _ _ p =>
      max (max (listSizeExp Γ) (listSizeExp Δ) + 3) (b.polyExp * (p.maxSeqExp + 2))
  | .cut _ p₁ p₂ | .andR _ _ p₁ p₂ | .orL _ _ p₁ p₂ =>
      max (max (listSizeExp Γ) (listSizeExp Δ) + 3) (max p₁.maxSeqExp p₂.maxSeqExp)
  | .ind _ t _ _ p₁ p₂ =>
      max (max (listSizeExp Γ) (listSizeExp Δ) + 3)
        (max p₁.maxSeqExp (t.polyExp * (p₂.maxSeqExp + 2)))
  | .constFalseL | .constTrueR | .basicAddZero _ | .basicAddSucc _ _
  | .basicMulZero _ | .basicMulSucc _ _ | .basicLtZero _
  | .basicLtSucc _ _ | .basicLeIff _ _ | .basicEqRefl _
  | .basicEqSymm _ _ | .basicEqTrans _ _ _ | .basicMemLtLen _ _
  | .basicMemCong _ _ _ | .basicArith _ _ =>
      max (listSizeExp Γ) (listSizeExp Δ) + 5

/-- Polynomial exponent bounding the number of `AC0FregeStep n` steps added when compiling `π`. -/
def V0Proof.stepExp {Γ Δ : List SigmaB0Form} : V0Proof Γ Δ → Nat
  | .ax _ | .constFalseL | .constTrueR | .basicAddZero _
  | .basicAddSucc _ _ | .basicMulZero _ | .basicMulSucc _ _
  | .basicLtZero _ | .basicEqRefl _ | .basicEqSymm _ _
  | .basicEqTrans _ _ _ | .basicMemLtLen _ _ | .basicMemCong _ _ _
  | .basicArith _ _ => 2
  | .basicLtSucc _ _ | .basicLeIff _ _ => 4
  | .weakL _ p | .weakR _ p | .contrL _ p | .contrR _ p
  | .exchL _ _ p | .exchR _ _ p | .negL _ p | .negR _ p
  | .andL₁ _ _ p | .andL₂ _ _ p | .orR₁ _ _ p | .orR₂ _ _ p
  | .bAllL _ _ _ _ p | .bExR _ _ _ _ p =>
      p.stepExp + 2
  | .cut _ p₁ p₂ | .andR _ _ p₁ p₂ | .orL _ _ p₁ p₂ =>
      max p₁.stepExp p₂.stepExp + 2
  | .bAllR _ b _ _ p | .bExL _ b _ _ p =>
      b.polyExp * (p.stepExp + 3) + 2
  | .ind _ t _ _ p₁ p₂ =>
      max p₁.stepExp (t.polyExp * (p₂.stepExp + 3)) + 2

private theorem pow_add_le_pow_succ_pw {B e₁ e₂ : Nat} (hB : 2 ≤ B) :
    B ^ e₁ + B ^ e₂ ≤ B ^ (max e₁ e₂ + 1) := by
  have hpos : 0 < B := by omega
  have h1 : B ^ e₁ ≤ B ^ max e₁ e₂ := Nat.pow_le_pow_right hpos (Nat.le_max_left _ _)
  have h2 : B ^ e₂ ≤ B ^ max e₁ e₂ := Nat.pow_le_pow_right hpos (Nat.le_max_right _ _)
  calc B ^ e₁ + B ^ e₂ ≤ 2 * B ^ max e₁ e₂ := by omega
    _ ≤ B * B ^ max e₁ e₂ := Nat.mul_le_mul_right _ hB
    _ = B ^ (max e₁ e₂ + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem pow_add_const_le_pow_add2 {B e c : Nat} (hB : 2 ≤ B) (hc : c ≤ 2) :
    B ^ e + c ≤ B ^ (e + 2) := by
  have h1 : 1 ≤ B ^ e := Nat.pow_pos (by omega)
  have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
  calc B ^ e + c ≤ 4 * B ^ e := by omega
    _ ≤ B ^ 2 * B ^ e := Nat.mul_le_mul_right _ h4
    _ = B ^ (e + 2) := by rw [Nat.pow_add, Nat.mul_comm]

private theorem steps_ext_eq {α : Type} {a b c e₁ e₂ : List α}
    (h1 : a = b ++ e₁) (h2 : b = c ++ e₂) : a = c ++ (e₂ ++ e₁) := by
  rw [h1, h2, List.append_assoc]

private theorem steps_len_push {α : Type} {a b : List α} {x : α} (h : a = b ++ [x]) :
    a.length = b.length + 1 := by
  rw [h, List.length_append, List.length_singleton]

private def pushOrR20 {n d maxSz : Nat}
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (i idx : Nat) (f₀ f₁ : AC02Formula n) (hidx : idx < 2)
    (hget : ac0FregeGet (ac0FregeRun [] bld.steps) i = some ⟨[], [[f₀, f₁].getD idx (.const false)]⟩)
    (hnx0 : f₀.hasNoXor = true) (hnx1 : f₁.hasNoXor = true)
    (hd : max f₀.depth f₁.depth + 1 ≤ d) (hs : f₀.size + f₁.size + 2 ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      p.1.steps = bld.steps ++ [.orR i idx [f₀, f₁] [] []] ∧
      p.2 = bld.steps.length ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨[], [.orList [f₀, f₁]]⟩ } :=
  bld.push (.orR i idx [f₀, f₁] [] [])
    (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hget ⊢
        simp only [hget, List.length_cons, List.length_nil,
          decide_eq_true hidx, List.all_cons, List.all_nil, hnx0, hnx1, decide_true, Bool.and_true])
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; omega)
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)

private def pushAndR20 {n d maxSz : Nat}
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (i₀ i₁ : Nat) (f₀ f₁ : AC02Formula n)
    (hget0 : ac0FregeGet (ac0FregeRun [] bld.steps) i₀ = some ⟨[], [f₀]⟩)
    (hget1 : ac0FregeGet (ac0FregeRun [] bld.steps) i₁ = some ⟨[], [f₁]⟩)
    (hd : max f₀.depth f₁.depth + 1 ≤ d) (hs : f₀.size + f₁.size + 2 ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      p.1.steps = bld.steps ++ [.andR [i₀, i₁] [f₀, f₁] [] []] ∧
      p.2 = bld.steps.length ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨[], [.andList [f₀, f₁]]⟩ } :=
  bld.push (.andR [i₀, i₁] [f₀, f₁] [] [])
    (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hget0 hget1 ⊢
        simp only [hget0, hget1, List.length_cons, List.length_nil,
          List.all_nil, List.zip_cons_cons, List.zip_nil_right, List.all_cons, decide_true, Bool.and_true])
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; omega)
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)

private def pushNegR20 {n d maxSz : Nat}
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (i : Nat) (f : AC02Formula n)
    (hget : ac0FregeGet (ac0FregeRun [] bld.steps) i = some ⟨[f], []⟩)
    (hd : f.depth + 1 ≤ d) (hs : f.size + 2 ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      p.1.steps = bld.steps ++ [.negR i f [] []] ∧
      p.2 = bld.steps.length ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨[], [.neg f]⟩ } :=
  bld.push (.negR i f [] [])
    (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hget ⊢; simp only [hget, decide_true])
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
        rw [Nat.zero_max, Nat.max_zero]; exact Nat.le_of_succ_le hd)
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)

/-- Emit `[] ⇒ [.andList [.orList [.neg (.const b), .const b], .orList [.neg (.const b), .const b]]]`
in `≤ 10` steps at depth `≤ 2` and size `≤ 20`. -/
private def emitConstIff {n d maxSz : Nat} (b : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (v : Bool) (hd : 2 ≤ d) (hs : 20 ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = b.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some ⟨[], [.andList [.orList [.neg (.const v), .const v],
          .orList [.neg (.const v), .const v]]]⟩ ∧
      p.1.steps.length ≤ b.steps.length + 10 } := by
  cases v with
  | true =>
      obtain ⟨⟨b1, i1⟩, h1eq, _, h1get⟩ := b.push .constTrueR rfl (Nat.zero_le d)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      obtain ⟨⟨b2, i2⟩, h2eq, _, h2get⟩ := pushOrR20 b1 i1 1 (.neg (.const true)) (.const true)
        (by decide) h1get rfl rfl (by simp only [AC02Formula.depth]; omega) (by simp only [AC02Formula.size]; omega)
      obtain ⟨⟨b3, i3⟩, h3eq, _, h3get⟩ := pushAndR20 b2 i2 i2
        (.orList [.neg (.const true), .const true]) (.orList [.neg (.const true), .const true])
        h2get h2get (by simp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
        (by simp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
      refine ⟨(b3, i3), ⟨_, steps_ext_eq h3eq (steps_ext_eq h2eq h1eq)⟩, h3get, ?_⟩
      rw [steps_len_push h3eq, steps_len_push h2eq, steps_len_push h1eq]; omega
  | false =>
      obtain ⟨⟨b1, i1⟩, h1eq, _, h1get⟩ := b.push .constFalseL rfl (Nat.zero_le d)
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      obtain ⟨⟨b2, i2⟩, h2eq, _, h2get⟩ := pushNegR20 b1 i1 (.const false) h1get
        (by simp only [AC02Formula.depth]; omega) (by simp only [AC02Formula.size]; omega)
      obtain ⟨⟨b3, i3⟩, h3eq, _, h3get⟩ := pushOrR20 b2 i2 0 (.neg (.const false)) (.const false)
        (by decide) h2get rfl rfl (by simp only [AC02Formula.depth]; omega) (by simp only [AC02Formula.size]; omega)
      obtain ⟨⟨b4, i4⟩, h4eq, _, h4get⟩ := pushAndR20 b3 i3 i3
        (.orList [.neg (.const false), .const false]) (.orList [.neg (.const false), .const false])
        h3get h3get (by simp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
        (by simp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
      refine ⟨(b4, i4), ⟨_, steps_ext_eq h4eq (steps_ext_eq h3eq (steps_ext_eq h2eq h1eq))⟩, h4get, ?_⟩
      rw [steps_len_push h4eq, steps_len_push h3eq, steps_len_push h2eq, steps_len_push h1eq]; omega

/-- Emit `[] ⇒ [.andList [.orList [.neg (.const b), .orList [.const c, .const e]], ...]]` when
`b = (c || e)` in `≤ 12` steps at depth `≤ 3` and size `≤ 32`. -/
private def emitConstLeIff {n d maxSz : Nat}
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (b c e : Bool) (hrel : b = (c || e)) (hd : 3 ≤ d) (hs : 32 ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some ⟨[], [.andList [
          .orList [.neg (.const b), .orList [.const c, .const e]],
          .orList [.neg (.orList [.const c, .const e]), .const b]]]⟩ ∧
      p.1.steps.length ≤ bld.steps.length + 12 } := by
  subst hrel
  by_cases hce : (c || e) = true
  · let idx : Nat := if c then 0 else 1
    have hget : ([AC02Formula.const (n := n) c, .const e]).getD idx (.const false) = .const true := by
      dsimp only [idx]; cases c <;> cases e; cases hce; rfl; rfl; rfl
    have hidx_lt : idx < 2 := by dsimp only [idx]; split_ifs <;> omega
    obtain ⟨⟨b1, i1⟩, h1eq, _, h1get⟩ := bld.push .constTrueR rfl (Nat.zero_le d)
      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
    obtain ⟨⟨b2, i2⟩, h2eq, _, h2get⟩ := pushOrR20 b1 i1 idx (.const c) (.const e)
      hidx_lt (hget ▸ h1get) rfl rfl (by simp only [AC02Formula.depth]; omega) (by simp only [AC02Formula.size]; omega)
    obtain ⟨⟨b3, i3⟩, h3eq, _, h3get⟩ := pushOrR20 b2 i2 1 (.neg (.const (c || e))) (.orList [.const c, .const e])
      (by decide) h2get rfl (by simp [AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor])
      (by simp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (by simp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
    have hr1_3 : ac0FregeGet (ac0FregeRun [] b3.steps) i1 = some ⟨[], [.const (c || e)]⟩ := by
      have hm : ac0FregeGet (ac0FregeRun [] b3.steps) i1 = some ⟨[], [.const true]⟩ := by
        rw [steps_ext_eq h3eq h2eq]; exact ac0FregeRun_mono_get _ _ _ _ h1get
      rw [hm]; exact congrArg (fun x => some (AC0Sequent.mk [] [.const x])) hce.symm
    obtain ⟨⟨b4, i4⟩, h4eq, _, h4get⟩ := pushOrR20 b3 i1 1 (.neg (.orList [.const c, .const e])) (.const (c || e))
      (by decide) hr1_3 (by simp [AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor]) rfl
      (by simp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (by simp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
    have hr3_4 : ac0FregeGet (ac0FregeRun [] b4.steps) i3 =
        some ⟨[], [.orList [.neg (.const (c || e)), .orList [.const c, .const e]]]⟩ := by
      rw [h4eq]; exact ac0FregeRun_mono_get _ _ _ _ h3get
    obtain ⟨⟨b5, i5⟩, h5eq, _, h5get⟩ := pushAndR20 b4 i3 i4
      (.orList [.neg (.const (c || e)), .orList [.const c, .const e]])
      (.orList [.neg (.orList [.const c, .const e]), .const (c || e)])
      hr3_4 h4get
      (by simp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (by simp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
    refine ⟨(b5, i5), ⟨_, steps_ext_eq h5eq (steps_ext_eq h4eq
      (steps_ext_eq h3eq (steps_ext_eq h2eq h1eq)))⟩, h5get, ?_⟩
    rw [steps_len_push h5eq, steps_len_push h4eq, steps_len_push h3eq, steps_len_push h2eq, steps_len_push h1eq]; omega
  · have hcf : c = false ∧ e = false := by
      cases c <;> cases e <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl hce
    rcases hcf with ⟨rfl, rfl⟩
    obtain ⟨⟨b1, i1⟩, h1eq, _, h1get⟩ := bld.push .constFalseL rfl (Nat.zero_le d)
      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
    obtain ⟨⟨b2, i2⟩, h2eq, _, h2get⟩ := pushNegR20 b1 i1 (.const false) h1get
      (by simp only [AC02Formula.depth]; omega) (by simp only [AC02Formula.size]; omega)
    obtain ⟨⟨b3, i3⟩, h3eq, _, h3get⟩ := pushOrR20 b2 i2 0 (.neg (.const false)) (.orList [.const false, .const false])
      (by decide) h2get rfl (by simp [AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor])
      (by simp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (by simp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
    have hr1_3 : ac0FregeGet (ac0FregeRun [] b3.steps) i1 = some ⟨[.const false], []⟩ := by
      rw [h3eq, h2eq]; exact ac0FregeRun_mono_get _ _ _ _ (ac0FregeRun_mono_get _ _ _ _ h1get)
    obtain ⟨⟨b4, i4⟩, h4eq, _, h4get⟩ := b3.push (.orL [i1, i1] [.const false, .const false] [] [])
      (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hr1_3 ⊢
          simp only [hr1_3, List.length_cons, List.length_nil, List.all_nil,
            List.zip_cons_cons, List.zip_nil_right, List.all_cons, decide_true, Bool.and_true])
      (by simp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; omega)
      (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
    obtain ⟨⟨b5, i5⟩, h5eq, _, h5get⟩ := pushNegR20 b4 i4 (.orList [.const false, .const false]) h4get
      (by simp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (by simp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
    obtain ⟨⟨b6, i6⟩, h6eq, _, h6get⟩ := pushOrR20 b5 i5 0 (.neg (.orList [.const false, .const false])) (.const false)
      (by decide) h5get (by simp [AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor]) rfl
      (by simp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (by simp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
    have hr3_6 : ac0FregeGet (ac0FregeRun [] b6.steps) i3 =
        some ⟨[], [.orList [.neg (.const false), .orList [.const false, .const false]]]⟩ := by
      rw [steps_ext_eq h6eq (steps_ext_eq h5eq h4eq)]; exact ac0FregeRun_mono_get _ _ _ _ h3get
    obtain ⟨⟨b7, i7⟩, h7eq, _, h7get⟩ := pushAndR20 b6 i3 i6
      (.orList [.neg (.const false), .orList [.const false, .const false]])
      (.orList [.neg (.orList [.const false, .const false]), .const false])
      hr3_6 h6get
      (by simp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (by simp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
    refine ⟨(b7, i7), ⟨_, steps_ext_eq h7eq (steps_ext_eq h6eq (steps_ext_eq h5eq
      (steps_ext_eq h4eq (steps_ext_eq h3eq (steps_ext_eq h2eq h1eq)))))⟩, h7get, ?_⟩
    rw [steps_len_push h7eq, steps_len_push h6eq, steps_len_push h5eq, steps_len_push h4eq,
      steps_len_push h3eq, steps_len_push h2eq, steps_len_push h1eq]; omega

private theorem pwTranslate_arithAtom_eq_const (n : Nat) (ρ : Nat → Nat) (φ : SigmaB0Form)
    (ha : φ.isArithAtom = true) :
    pwTranslate n ρ φ = .const (satArithAtom ρ (singleLen n) φ) := by
  cases φ <;> simp [SigmaB0Form.isArithAtom] at ha <;> rfl

private theorem list_all_false_exists_pw {α : Type} (l : List α) (p : α → Bool)
    (hf : l.all p = false) : ∃ x ∈ l, p x = false := by
  induction l with
  | nil => cases hf
  | cons a l ih =>
      simp only [List.all_cons, Bool.and_eq_false_iff] at hf
      rcases hf with ha | hl
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨y, hy, hyf⟩ := ih hl; exact ⟨y, List.mem_cons_of_mem _ hy, hyf⟩

private def emitFromConstFalse {n d maxSz : Nat}
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (Γ Δ : List (AC02Formula n))
    (hmem : .const false ∈ Γ)
    (hΓ : Γ.all AC02Formula.hasNoXor = true) (hΔ : Δ.all AC02Formula.hasNoXor = true)
    (hd : (AC0Sequent.mk Γ Δ).depth ≤ d) (hs : (AC0Sequent.mk Γ Δ).size ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨Γ, Δ⟩ ∧
      p.1.steps.length = bld.steps.length + 2 } := by
  have hs2 : (AC0Sequent.mk [AC02Formula.const (n := n) false] []).size ≤ maxSz := by
    have h1 : (AC02Formula.const false (n := n)).size ≤ AC02Formula.size.sumSize Γ := by
      clear * - hmem
      induction Γ with
      | nil => cases hmem
      | cons g gs ih =>
          dsimp only [AC02Formula.size.sumSize]
          rcases List.mem_cons.mp hmem with rfl | hr
          · omega
          · have := ih hr; omega
    dsimp only [AC0Sequent.size, AC02Formula.size.sumSize] at hs ⊢; omega
  let r1 := bld.push .constFalseL rfl (Nat.zero_le d) hs2
  have hv2 : (AC0FregeStep.struct r1.1.2 Γ Δ).isValid [] (ac0FregeRun [] r1.1.1.steps) = true := by
    dsimp only [AC0FregeStep.isValid, ac0FregeGet] at r1 ⊢
    rw [r1.2.2.2]
    simp only [Bool.and_eq_true, listSubsetBool_ac0_eq_true_iff, hΓ, hΔ, and_true]
    exact ⟨(fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hmem), (fun _ h => by cases h)⟩
  let r2 := r1.1.1.push (.struct r1.1.2 Γ Δ) hv2 hd hs
  refine ⟨r2.1, ⟨_, by rw [r2.2.1, r1.2.1, List.append_assoc]⟩, r2.2.2.2, ?_⟩
  rw [r2.2.1, r1.2.1, List.length_append, List.length_append, List.length_singleton,
    List.length_singleton]

private def emitFromConstTrue {n d maxSz : Nat}
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (Γ Δ : List (AC02Formula n))
    (hmem : .const true ∈ Δ)
    (hΓ : Γ.all AC02Formula.hasNoXor = true) (hΔ : Δ.all AC02Formula.hasNoXor = true)
    (hd : (AC0Sequent.mk Γ Δ).depth ≤ d) (hs : (AC0Sequent.mk Γ Δ).size ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨Γ, Δ⟩ ∧
      p.1.steps.length = bld.steps.length + 2 } := by
  have hs2 : (AC0Sequent.mk [] [AC02Formula.const (n := n) true]).size ≤ maxSz := by
    have h1 : (AC02Formula.const true (n := n)).size ≤ AC02Formula.size.sumSize Δ := by
      clear * - hmem
      induction Δ with
      | nil => cases hmem
      | cons g gs ih =>
          dsimp only [AC02Formula.size.sumSize]
          rcases List.mem_cons.mp hmem with rfl | hr
          · omega
          · have := ih hr; omega
    dsimp only [AC0Sequent.size, AC02Formula.size.sumSize] at hs ⊢; omega
  let r1 := bld.push .constTrueR rfl (Nat.zero_le d) hs2
  have hv2 : (AC0FregeStep.struct r1.1.2 Γ Δ).isValid [] (ac0FregeRun [] r1.1.1.steps) = true := by
    dsimp only [AC0FregeStep.isValid, ac0FregeGet] at r1 ⊢
    rw [r1.2.2.2]
    simp only [Bool.and_eq_true, listSubsetBool_ac0_eq_true_iff, hΓ, hΔ, and_true]
    exact ⟨(fun _ h => by cases h), (fun y hy => by rcases List.mem_singleton.mp hy with rfl; exact hmem)⟩
  let r2 := r1.1.1.push (.struct r1.1.2 Γ Δ) hv2 hd hs
  refine ⟨r2.1, ⟨_, by rw [r2.2.1, r1.2.1, List.append_assoc]⟩, r2.2.2.2, ?_⟩
  rw [r2.2.1, r1.2.1, List.length_append, List.length_append, List.length_singleton,
    List.length_singleton]

private theorem pwSequent_struct_helper {n d maxSz : Nat}
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (i : Nat) (Γ₁ Δ₁ Γ₂ Δ₂ : List (AC02Formula n))
    (hi : ac0FregeGet (ac0FregeRun [] bld.steps) i = some ⟨Γ₁, Δ₁⟩)
    (hL : ∀ x ∈ Γ₁, x ∈ Γ₂) (hR : ∀ y ∈ Δ₁, y ∈ Δ₂)
    (hΓ : Γ₂.all AC02Formula.hasNoXor = true) (hΔ : Δ₂.all AC02Formula.hasNoXor = true) :
    (AC0FregeStep.struct i Γ₂ Δ₂).isValid [] (ac0FregeRun [] bld.steps) = true := by
  dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hi ⊢
  rw [hi]
  simp only [Bool.and_eq_true, listSubsetBool_ac0_eq_true_iff, hΓ, hΔ, and_true]
  exact ⟨hL, hR⟩

private theorem pwMap_hasNoXor (n : Nat) (ρ : Nat → Nat) (fs : List SigmaB0Form) :
    (fs.map (pwTranslate n ρ)).all AC02Formula.hasNoXor = true := by
  rw [List.all_map, List.all_eq_true]; intro f _; exact pwTranslate_hasNoXor n f ρ

private theorem exists_ext_push {α : Type} {a b c : List α} {x : α}
    (h1 : ∃ ex, b = a ++ ex) (h2 : c = b ++ [x]) : ∃ ex, c = a ++ ex := by
  obtain ⟨ex, rfl⟩ := h1; exact ⟨ex ++ [x], by rw [h2, List.append_assoc]⟩

private theorem exists_ext_trans {α : Type} {a b c : List α}
    (h1 : ∃ ex, b = a ++ ex) (h2 : ∃ ex, c = b ++ ex) : ∃ ex, c = a ++ ex := by
  obtain ⟨e1, rfl⟩ := h1; obtain ⟨e2, rfl⟩ := h2; exact ⟨e1 ++ e2, List.append_assoc _ _ _⟩

private theorem v0Proof_maxSeqExp_ge {Γ Δ : List SigmaB0Form} (π : V0Proof Γ Δ) :
    max (listSizeExp Γ) (listSizeExp Δ) + 3 ≤ π.maxSeqExp := by
  cases π <;> simp only [V0Proof.maxSeqExp] <;> omega

private def emitConstTrueBasic {n d maxSz B : Nat} (hB2 : 2 ≤ B)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (ρ : Nat → Nat) (Γ Δ : List SigmaB0Form)
    (heq : pwSequent n ρ Γ Δ = ⟨[], [.const true]⟩)
    (hs : 2 ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ Γ Δ) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ 2 } := by
  let r := bld.push .constTrueR rfl (Nat.zero_le d) hs
  refine ⟨r.1, ⟨[_], r.2.1⟩, (by rw [heq]; exact r.2.2.2), ?_⟩
  rw [r.2.1, List.length_append, List.length_singleton]
  have : 1 ≤ B ^ 2 := Nat.pow_pos (by omega); omega

private def emitConstFalseBasic {n d maxSz B : Nat} (hB2 : 2 ≤ B)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (ρ : Nat → Nat) (Γ Δ : List SigmaB0Form)
    (heq : pwSequent n ρ Γ Δ = ⟨[.const false], []⟩)
    (hs : 2 ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ Γ Δ) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ 2 } := by
  let r := bld.push .constFalseL rfl (Nat.zero_le d) hs
  refine ⟨r.1, ⟨[_], r.2.1⟩, (by rw [heq]; exact r.2.2.2), ?_⟩
  rw [r.2.1, List.length_append, List.length_singleton]
  have : 1 ≤ B ^ 2 := Nat.pow_pos (by omega); omega

private def pushStructStep {n d maxSz B e : Nat} (hB2 : 2 ≤ B)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (ρ : Nat → Nat) (Γ₁ Δ₁ Γ₂ Δ₂ : List SigmaB0Form)
    (r1 : { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ Γ₁ Δ₁) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ e })
    (hL : ∀ x ∈ Γ₁.map (pwTranslate n ρ), x ∈ Γ₂.map (pwTranslate n ρ))
    (hR : ∀ y ∈ Δ₁.map (pwTranslate n ρ), y ∈ Δ₂.map (pwTranslate n ρ))
    (hd_seq : (pwSequent n ρ Γ₂ Δ₂).depth ≤ d)
    (hs_seq : (pwSequent n ρ Γ₂ Δ₂).size ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ Γ₂ Δ₂) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ (e + 2) } := by
  have hv := pwSequent_struct_helper r1.1.1 r1.1.2 (Γ₁.map (pwTranslate n ρ))
    (Δ₁.map (pwTranslate n ρ)) (Γ₂.map (pwTranslate n ρ)) (Δ₂.map (pwTranslate n ρ))
    r1.2.2.1 hL hR (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _)
  let r2 := r1.1.1.push (.struct r1.1.2 _ _) hv hd_seq hs_seq
  refine ⟨r2.1, exists_ext_push r1.2.1 r2.2.1, r2.2.2.2, ?_⟩
  have hlen1 := r1.2.2.2
  rw [r2.2.1, List.length_append, List.length_singleton]
  have hpow := pow_add_const_le_pow_add2 (e := e) (c := 1) hB2 (by omega)
  omega

private theorem updateEnv_le_pow_pw {B e : Nat} (he : 0 < e)
    (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B) {x k m : Nat} (hk : k < m) (hm : m ≤ B ^ e) :
    ∀ y, updateEnv ρ x k y ≤ B ^ e := by
  have hBB' : B ≤ B ^ e := Nat.le_self_pow (Nat.ne_of_gt he) B
  intro y
  by_cases hy : y = x
  · subst hy; rw [updateEnv_same]; exact Nat.le_trans (Nat.le_of_lt hk) hm
  · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'

private theorem pwTranslate_update_lt_true (n x k : Nat) (b : NumTerm) (ρ : Nat → Nat)
    (hfresh : b.maxVar < x) (hk : k < b.evalLen ρ (singleLen n)) :
    pwTranslate n (updateEnv ρ x k) (.lt (.var x) b) = .const true := by
  simp only [pwTranslate, NumTerm.evalLen, updateEnv_same,
    evalLen_update_above b ρ (singleLen n) x k hfresh, decide_eq_true hk]

private theorem pwMap_update_congr (n x k : Nat) (ρ : Nat → Nat) (fs : List SigmaB0Form)
    (hfresh : ∀ f ∈ fs, f.maxVar < x) :
    fs.map (pwTranslate n (updateEnv ρ x k)) = fs.map (pwTranslate n ρ) :=
  List.map_congr_left fun f hf => pwTranslate_congr_env n f _ _ fun _ hy =>
    updateEnv_ne ρ k (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy (hfresh f hf)))

private theorem pow_quant_step_bound {m B e stepE : Nat} (hB2 : 2 ≤ B) (he : 0 < e)
    (hm : m ≤ B ^ e) :
    m * ((B ^ e) ^ stepE + 3) + 1 ≤ B ^ (e * (stepE + 3) + 2) := by
  have hBpos : 0 < B := by omega
  have hB'2 : 2 ≤ B ^ e := Nat.le_trans hB2 (Nat.le_self_pow (Nat.ne_of_gt he) B)
  have hp1 : 1 ≤ (B ^ e) ^ stepE := Nat.pow_pos (by omega)
  have h4 : 4 ≤ (B ^ e) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB'2 hB'2
  have hstep : (B ^ e) ^ stepE + 3 ≤ (B ^ e) ^ (stepE + 2) := by
    calc (B ^ e) ^ stepE + 3 ≤ 4 * (B ^ e) ^ stepE := by omega
      _ ≤ (B ^ e) ^ 2 * (B ^ e) ^ stepE := Nat.mul_le_mul_right _ h4
      _ = (B ^ e) ^ (stepE + 2) := by rw [Nat.pow_add, Nat.mul_comm]
  have hmul : m * ((B ^ e) ^ stepE + 3) ≤ B ^ (e * (stepE + 3)) := by
    calc m * ((B ^ e) ^ stepE + 3) ≤ B ^ e * (B ^ e) ^ (stepE + 2) := Nat.mul_le_mul hm hstep
      _ = (B ^ e) ^ (stepE + 3) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      _ = B ^ (e * (stepE + 3)) := by rw [← Nat.pow_mul]
  have hadd := pow_add_const_le_pow_add2 (e := e * (stepE + 3)) (c := 1) hB2 (by omega)
  omega

private abbrev PWSub (n d maxSz B e : Nat) (Γ Δ : List SigmaB0Form) :=
  ∀ (ρ' : Nat → Nat), (∀ y, ρ' y ≤ B) →
    ∀ cur : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz,
      { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
        (∃ ex, p.1.steps = cur.steps ++ ex) ∧
        ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ' Γ Δ) ∧
        p.1.steps.length ≤ cur.steps.length + B ^ e }

private def compileV0BAllRLoop {Γ₀ Δ₀ : List SigmaB0Form} {x : Nat} {b : NumTerm}
    {φ : SigmaB0Form} {n d maxSz B stepE : Nat}
    (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B)
    (hfresh : b.maxVar < x ∧ (∀ γ ∈ Γ₀, γ.maxVar < x) ∧ (∀ δ ∈ Δ₀, δ.maxVar < x))
    (hm_le : b.evalLen ρ (singleLen n) ≤ B ^ b.polyExp)
    (hs_ct_le : ∀ i < b.evalLen ρ (singleLen n),
      (AC0Sequent.mk (Γ₀.map (pwTranslate n ρ))
        (.const true :: pwTranslate n (updateEnv ρ x i) φ :: Δ₀.map (pwTranslate n ρ))).size ≤ maxSz)
    (sub : PWSub n d maxSz (B ^ b.polyExp) stepE (.lt (.var x) b :: Γ₀) (φ :: Δ₀)) :
    ∀ (k : Nat), k ≤ b.evalLen ρ (singleLen n) →
      (cur : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz) →
      { r : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × List Nat //
        (∃ ex, r.1.steps = cur.steps ++ ex) ∧
        r.2.length = k ∧
        (∀ p ∈ r.2.zip ((List.range k).map fun i => pwTranslate n (updateEnv ρ x i) φ),
          ac0FregeGet (ac0FregeRun [] r.1.steps) p.1 =
            some ⟨Γ₀.map (pwTranslate n ρ), p.2 :: Δ₀.map (pwTranslate n ρ)⟩) ∧
        r.1.steps.length ≤ cur.steps.length + k * ((B ^ b.polyExp) ^ stepE + 3) }
  | 0, _, cur =>
      ⟨(cur, []), ⟨[], (List.append_nil _).symm⟩, rfl, (fun _ h => by cases h),
        by rw [Nat.zero_mul, Nat.add_zero]⟩
  | k' + 1, hk, cur => by
      have hk'lt : k' < b.evalLen ρ (singleLen n) := hk
      obtain ⟨⟨bPrev, idxs⟩, hPrevEx, hPrevLen, hPrevGet, hPrevLenBd⟩ :=
        compileV0BAllRLoop ρ hρ hfresh hm_le hs_ct_le sub k' (Nat.le_of_lt hk'lt) cur
      have hρk : ∀ y, updateEnv ρ x k' y ≤ B ^ b.polyExp :=
        updateEnv_le_pow_pw b.polyExp_pos ρ hρ hk'lt hm_le
      obtain ⟨⟨bC, iC⟩, hCEx, hCGet, hCLenBd⟩ := sub (updateEnv ρ x k') hρk bPrev
      have hrc_eq : ac0FregeGet (ac0FregeRun [] bC.steps) iC =
          some ⟨.const true :: Γ₀.map (pwTranslate n ρ),
            pwTranslate n (updateEnv ρ x k') φ :: Δ₀.map (pwTranslate n ρ)⟩ :=
        hCGet.trans (congrArg some (by
          dsimp only [pwSequent]
          rw [List.map_cons, List.map_cons, pwTranslate_update_lt_true n x k' b ρ hfresh.1 hk'lt,
            pwMap_update_congr n x k' ρ Γ₀ hfresh.2.1, pwMap_update_congr n x k' ρ Δ₀ hfresh.2.2]))
      have hd_ct : (AC0Sequent.mk (Γ₀.map (pwTranslate n ρ))
          (.const true :: pwTranslate n (updateEnv ρ x k') φ :: Δ₀.map (pwTranslate n ρ))).depth ≤ d := by
        have hS := bC.depth_le _ (List.mem_of_getElem? hrc_eq)
        dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth] at hS ⊢; omega
      have hs_ct := hs_ct_le k' hk'lt
      obtain ⟨⟨bT, iT⟩, hTEx, hTGet, hTLenEq⟩ := emitFromConstTrue bC (Γ₀.map (pwTranslate n ρ))
        (.const true :: pwTranslate n (updateEnv ρ x k') φ :: Δ₀.map (pwTranslate n ρ))
        List.mem_cons_self (pwMap_hasNoXor n ρ _)
        (by simp only [List.all_cons, AC02Formula.hasNoXor, pwTranslate_hasNoXor, pwMap_hasNoXor, Bool.and_true])
        hd_ct hs_ct
      have hrc_t : ac0FregeGet (ac0FregeRun [] bT.steps) iC =
          some ⟨.const true :: Γ₀.map (pwTranslate n ρ),
            pwTranslate n (updateEnv ρ x k') φ :: Δ₀.map (pwTranslate n ρ)⟩ := by
        obtain ⟨ext, hext⟩ := hTEx; rw [hext]; exact ac0FregeRun_mono_get _ ext _ _ hrc_eq
      have hd_cut : (AC0Sequent.mk (Γ₀.map (pwTranslate n ρ))
          (pwTranslate n (updateEnv ρ x k') φ :: Δ₀.map (pwTranslate n ρ))).depth ≤ d := by
        dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth] at hd_ct ⊢; omega
      have hs_cut : (AC0Sequent.mk (Γ₀.map (pwTranslate n ρ))
          (pwTranslate n (updateEnv ρ x k') φ :: Δ₀.map (pwTranslate n ρ))).size ≤ maxSz := by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size] at hs_ct ⊢; omega
      obtain ⟨⟨bCut, iCut⟩, hCutEx, _, hCutGet⟩ := bT.push (.cut iT iC (.const true) _ _)
        (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hTGet hrc_t ⊢
            simp only [hTGet, hrc_t, decide_true, Bool.and_true])
        hd_cut hs_cut
      refine ⟨(bCut, idxs ++ [iCut]),
        exists_ext_push (exists_ext_trans (exists_ext_trans hPrevEx hCEx) hTEx) hCutEx,
        by rw [List.length_append, List.length_singleton, hPrevLen], fun p hp => ?_, ?_⟩
      · rw [List.range_succ, List.map_append, List.map_singleton,
          List.zip_append (by rw [hPrevLen, List.length_map, List.length_range])] at hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · obtain ⟨ex_c, hex_c⟩ := hCEx; obtain ⟨ext, hext⟩ := hTEx
          rw [steps_ext_eq hCutEx (steps_ext_eq hext hex_c)]
          exact ac0FregeRun_mono_get _ _ _ _ (hPrevGet p hp1)
        · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp2
          subst hp2; exact hCutGet
      · rw [hCutEx, List.length_append, List.length_singleton, Nat.succ_mul]
        dsimp only at hPrevLenBd hCLenBd hTLenEq; omega

private def compileV0BAllRHelper {Γ₀ Δ₀ : List SigmaB0Form} {x : Nat} {b : NumTerm}
    {φ : SigmaB0Form} {n d maxSz B stepE maxE : Nat}
    (hB : n + 2 ≤ B) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B)
    (hfresh : b.maxVar < x ∧ (∀ γ ∈ Γ₀, γ.maxVar < x) ∧ (∀ δ ∈ Δ₀, δ.maxVar < x))
    (hd_seq : (pwSequent n ρ Γ₀ (.bAll x b φ :: Δ₀)).depth ≤ d)
    (hs_seq : (pwSequent n ρ Γ₀ (.bAll x b φ :: Δ₀)).size ≤ maxSz)
    (hexp : max (listSizeExp (.lt (.var x) b :: Γ₀)) (listSizeExp (φ :: Δ₀)) + 2 ≤ maxE)
    (hs1 : (B ^ b.polyExp) ^ maxE ≤ maxSz)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (sub : PWSub n d maxSz (B ^ b.polyExp) stepE (.lt (.var x) b :: Γ₀) (φ :: Δ₀)) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ Γ₀ (.bAll x b φ :: Δ₀)) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ (b.polyExp * (stepE + 3) + 2) } := by
  have hB2 : 2 ≤ B := by omega
  have hBpos : 0 < B := by omega
  have hL : ∀ X, singleLen n X ≤ B := fun X => by dsimp only [singleLen]; split_ifs <;> omega
  let m := b.evalLen ρ (singleLen n)
  have hm_le : m ≤ B ^ b.polyExp := NumTerm.evalLen_le_pow B hB2 ρ (singleLen n) hρ hL b
  have hBB' : B ≤ B ^ b.polyExp := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
  have hs_ct_le : ∀ i < m,
      (AC0Sequent.mk (Γ₀.map (pwTranslate n ρ))
        (.const true :: pwTranslate n (updateEnv ρ x i) φ :: Δ₀.map (pwTranslate n ρ))).size ≤
        maxSz := fun i hi => by
    dsimp only [m] at hi
    have hρi := updateEnv_le_pow_pw (x := x) b.polyExp_pos ρ hρ hi hm_le
    have hsz := pwSequent_size_le n (B ^ b.polyExp) (Nat.le_trans hB hBB') (updateEnv ρ x i) hρi
      (.lt (.var x) b :: Γ₀) (φ :: Δ₀)
    have h_eq : (pwSequent n (updateEnv ρ x i) (.lt (.var x) b :: Γ₀) (φ :: Δ₀)).size =
        (AC0Sequent.mk (Γ₀.map (pwTranslate n ρ))
          (.const true :: pwTranslate n (updateEnv ρ x i) φ :: Δ₀.map (pwTranslate n ρ))).size := by
      simp only [pwSequent, AC0Sequent.size, List.map_cons, AC02Formula.size.sumSize,
        pwTranslate_update_lt_true n x i b ρ hfresh.1 hi,
        pwMap_update_congr n x i ρ Γ₀ hfresh.2.1, pwMap_update_congr n x i ρ Δ₀ hfresh.2.2]; omega
    rw [← h_eq]
    exact Nat.le_trans hsz (Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp) hs1)
  obtain ⟨⟨bL, idxsL⟩, hLEx, hLLen, hLGet, hLLenBd⟩ :=
    compileV0BAllRLoop ρ hρ hfresh hm_le hs_ct_le sub m (Nat.le_refl m) bld
  obtain ⟨⟨bFin, iFin⟩, hFinEx, _, hFinGet⟩ := bL.push (.andR idxsL _ _ _)
    (by dsimp only [AC0FregeStep.isValid]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨⟨by rw [hLLen, List.length_map, List.length_range],
          List.all_eq_true.mp (pwMap_hasNoXor n ρ Γ₀)⟩,
          List.all_eq_true.mp (pwMap_hasNoXor n ρ Δ₀)⟩, fun p hp => hLGet p hp⟩)
    hd_seq hs_seq
  refine ⟨(bFin, iFin), exists_ext_push hLEx hFinEx, hFinGet, ?_⟩
  rw [hFinEx, List.length_append, List.length_singleton]
  dsimp only at hLLenBd
  have hprod := pow_quant_step_bound hB2 b.polyExp_pos hm_le (stepE := stepE)
  omega

private def compileV0BExLLoop {Γ₀ Δ₀ : List SigmaB0Form} {x : Nat} {b : NumTerm}
    {φ : SigmaB0Form} {n d maxSz B stepE : Nat}
    (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B)
    (hfresh : b.maxVar < x ∧ (∀ γ ∈ Γ₀, γ.maxVar < x) ∧ (∀ δ ∈ Δ₀, δ.maxVar < x))
    (hm_le : b.evalLen ρ (singleLen n) ≤ B ^ b.polyExp)
    (hs_ct_le : ∀ i < b.evalLen ρ (singleLen n),
      (AC0Sequent.mk (pwTranslate n (updateEnv ρ x i) φ :: Γ₀.map (pwTranslate n ρ))
        (.const true :: Δ₀.map (pwTranslate n ρ))).size ≤ maxSz)
    (sub : PWSub n d maxSz (B ^ b.polyExp) stepE (.lt (.var x) b :: φ :: Γ₀) Δ₀) :
    ∀ (k : Nat), k ≤ b.evalLen ρ (singleLen n) →
      (cur : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz) →
      { r : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × List Nat //
        (∃ ex, r.1.steps = cur.steps ++ ex) ∧
        r.2.length = k ∧
        (∀ p ∈ r.2.zip ((List.range k).map fun i => pwTranslate n (updateEnv ρ x i) φ),
          ac0FregeGet (ac0FregeRun [] r.1.steps) p.1 =
            some ⟨p.2 :: Γ₀.map (pwTranslate n ρ), Δ₀.map (pwTranslate n ρ)⟩) ∧
        r.1.steps.length ≤ cur.steps.length + k * ((B ^ b.polyExp) ^ stepE + 3) }
  | 0, _, cur =>
      ⟨(cur, []), ⟨[], (List.append_nil _).symm⟩, rfl, (fun _ h => by cases h),
        by rw [Nat.zero_mul, Nat.add_zero]⟩
  | k' + 1, hk, cur => by
      have hk'lt : k' < b.evalLen ρ (singleLen n) := hk
      obtain ⟨⟨bPrev, idxs⟩, hPrevEx, hPrevLen, hPrevGet, hPrevLenBd⟩ :=
        compileV0BExLLoop ρ hρ hfresh hm_le hs_ct_le sub k' (Nat.le_of_lt hk'lt) cur
      have hρk : ∀ y, updateEnv ρ x k' y ≤ B ^ b.polyExp :=
        updateEnv_le_pow_pw b.polyExp_pos ρ hρ hk'lt hm_le
      obtain ⟨⟨bC, iC⟩, hCEx, hCGet, hCLenBd⟩ := sub (updateEnv ρ x k') hρk bPrev
      have hrc_eq : ac0FregeGet (ac0FregeRun [] bC.steps) iC =
          some ⟨.const true :: pwTranslate n (updateEnv ρ x k') φ :: Γ₀.map (pwTranslate n ρ),
            Δ₀.map (pwTranslate n ρ)⟩ :=
        hCGet.trans (congrArg some (by
          dsimp only [pwSequent]
          rw [List.map_cons, List.map_cons, pwTranslate_update_lt_true n x k' b ρ hfresh.1 hk'lt,
            pwMap_update_congr n x k' ρ Γ₀ hfresh.2.1, pwMap_update_congr n x k' ρ Δ₀ hfresh.2.2]))
      have hd_ct : (AC0Sequent.mk (pwTranslate n (updateEnv ρ x k') φ :: Γ₀.map (pwTranslate n ρ))
          (.const true :: Δ₀.map (pwTranslate n ρ))).depth ≤ d := by
        have hS := bC.depth_le _ (List.mem_of_getElem? hrc_eq)
        dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth] at hS ⊢; omega
      have hs_ct := hs_ct_le k' hk'lt
      obtain ⟨⟨bT, iT⟩, hTEx, hTGet, hTLenEq⟩ := emitFromConstTrue bC
        (pwTranslate n (updateEnv ρ x k') φ :: Γ₀.map (pwTranslate n ρ))
        (.const true :: Δ₀.map (pwTranslate n ρ))
        List.mem_cons_self
        (by simp only [List.all_cons, pwTranslate_hasNoXor, pwMap_hasNoXor, Bool.and_true])
        (by simp only [List.all_cons, AC02Formula.hasNoXor, pwMap_hasNoXor, Bool.and_true]) hd_ct hs_ct
      have hrc_t : ac0FregeGet (ac0FregeRun [] bT.steps) iC =
          some ⟨.const true :: pwTranslate n (updateEnv ρ x k') φ :: Γ₀.map (pwTranslate n ρ),
            Δ₀.map (pwTranslate n ρ)⟩ := by
        obtain ⟨ext, hext⟩ := hTEx; rw [hext]; exact ac0FregeRun_mono_get _ ext _ _ hrc_eq
      have hd_cut : (AC0Sequent.mk (pwTranslate n (updateEnv ρ x k') φ :: Γ₀.map (pwTranslate n ρ))
          (Δ₀.map (pwTranslate n ρ))).depth ≤ d := by
        dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth] at hd_ct ⊢; omega
      have hs_cut : (AC0Sequent.mk (pwTranslate n (updateEnv ρ x k') φ :: Γ₀.map (pwTranslate n ρ))
          (Δ₀.map (pwTranslate n ρ))).size ≤ maxSz := by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size] at hs_ct ⊢; omega
      obtain ⟨⟨bCut, iCut⟩, hCutEx, _, hCutGet⟩ := bT.push (.cut iT iC (.const true) _ _)
        (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hTGet hrc_t ⊢
            simp only [hTGet, hrc_t, decide_true, Bool.and_true])
        hd_cut hs_cut
      refine ⟨(bCut, idxs ++ [iCut]),
        exists_ext_push (exists_ext_trans (exists_ext_trans hPrevEx hCEx) hTEx) hCutEx,
        by rw [List.length_append, List.length_singleton, hPrevLen], fun p hp => ?_, ?_⟩
      · rw [List.range_succ, List.map_append, List.map_singleton,
          List.zip_append (by rw [hPrevLen, List.length_map, List.length_range])] at hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · obtain ⟨ex_c, hex_c⟩ := hCEx; obtain ⟨ext, hext⟩ := hTEx
          rw [steps_ext_eq hCutEx (steps_ext_eq hext hex_c)]
          exact ac0FregeRun_mono_get _ _ _ _ (hPrevGet p hp1)
        · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp2
          subst hp2; exact hCutGet
      · rw [hCutEx, List.length_append, List.length_singleton, Nat.succ_mul]
        dsimp only at hPrevLenBd hCLenBd hTLenEq; omega

private def compileV0BExLHelper {Γ₀ Δ₀ : List SigmaB0Form} {x : Nat} {b : NumTerm}
    {φ : SigmaB0Form} {n d maxSz B stepE maxE : Nat}
    (hB : n + 2 ≤ B) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B)
    (hfresh : b.maxVar < x ∧ (∀ γ ∈ Γ₀, γ.maxVar < x) ∧ (∀ δ ∈ Δ₀, δ.maxVar < x))
    (hd_seq : (pwSequent n ρ (.bEx x b φ :: Γ₀) Δ₀).depth ≤ d)
    (hs_seq : (pwSequent n ρ (.bEx x b φ :: Γ₀) Δ₀).size ≤ maxSz)
    (hexp : max (listSizeExp (.lt (.var x) b :: φ :: Γ₀)) (listSizeExp Δ₀) + 2 ≤ maxE)
    (hs1 : (B ^ b.polyExp) ^ maxE ≤ maxSz)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (sub : PWSub n d maxSz (B ^ b.polyExp) stepE (.lt (.var x) b :: φ :: Γ₀) Δ₀) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ (.bEx x b φ :: Γ₀) Δ₀) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ (b.polyExp * (stepE + 3) + 2) } := by
  have hB2 : 2 ≤ B := by omega
  have hBpos : 0 < B := by omega
  have hL : ∀ X, singleLen n X ≤ B := fun X => by dsimp only [singleLen]; split_ifs <;> omega
  let m := b.evalLen ρ (singleLen n)
  have hm_le : m ≤ B ^ b.polyExp := NumTerm.evalLen_le_pow B hB2 ρ (singleLen n) hρ hL b
  have hBB' : B ≤ B ^ b.polyExp := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
  have hs_ct_le : ∀ i < m,
      (AC0Sequent.mk (pwTranslate n (updateEnv ρ x i) φ :: Γ₀.map (pwTranslate n ρ))
        (.const true :: Δ₀.map (pwTranslate n ρ))).size ≤ maxSz := fun i hi => by
    dsimp only [m] at hi
    have hρi := updateEnv_le_pow_pw (x := x) b.polyExp_pos ρ hρ hi hm_le
    have hsz := pwSequent_size_le n (B ^ b.polyExp) (Nat.le_trans hB hBB') (updateEnv ρ x i) hρi
      (.lt (.var x) b :: φ :: Γ₀) Δ₀
    have h_eq : (pwSequent n (updateEnv ρ x i) (.lt (.var x) b :: φ :: Γ₀) Δ₀).size =
        (AC0Sequent.mk (pwTranslate n (updateEnv ρ x i) φ :: Γ₀.map (pwTranslate n ρ))
          (.const true :: Δ₀.map (pwTranslate n ρ))).size := by
      simp only [pwSequent, AC0Sequent.size, List.map_cons, AC02Formula.size.sumSize,
        pwTranslate_update_lt_true n x i b ρ hfresh.1 hi,
        pwMap_update_congr n x i ρ Γ₀ hfresh.2.1, pwMap_update_congr n x i ρ Δ₀ hfresh.2.2]; omega
    rw [← h_eq]
    exact Nat.le_trans hsz (Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp) hs1)
  obtain ⟨⟨bL, idxsL⟩, hLEx, hLLen, hLGet, hLLenBd⟩ :=
    compileV0BExLLoop ρ hρ hfresh hm_le hs_ct_le sub m (Nat.le_refl m) bld
  obtain ⟨⟨bFin, iFin⟩, hFinEx, _, hFinGet⟩ := bL.push (.orL idxsL _ _ _)
    (by dsimp only [AC0FregeStep.isValid]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨⟨by rw [hLLen, List.length_map, List.length_range],
          List.all_eq_true.mp (pwMap_hasNoXor n ρ Γ₀)⟩,
          List.all_eq_true.mp (pwMap_hasNoXor n ρ Δ₀)⟩, fun p hp => hLGet p hp⟩)
    hd_seq hs_seq
  refine ⟨(bFin, iFin), exists_ext_push hLEx hFinEx, hFinGet, ?_⟩
  rw [hFinEx, List.length_append, List.length_singleton]
  dsimp only at hLLenBd
  have hprod := pow_quant_step_bound hB2 b.polyExp_pos hm_le (stepE := stepE)
  omega

private def compileV0IndLoop {Γ₀ Δ₀ : List SigmaB0Form} {x : Nat} {t : NumTerm}
    {φ : SigmaB0Form} {n d maxSz B es : Nat}
    (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B)
    (hfresh : (∀ γ ∈ Γ₀, γ.maxVar < x) ∧ (∀ δ ∈ Δ₀, δ.maxVar < x))
    (hm_le : t.evalLen ρ (singleLen n) ≤ B ^ t.polyExp)
    (b0 : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz) (i0 : Nat)
    (hr0_eq : ac0FregeGet (ac0FregeRun [] b0.steps) i0 =
      some ⟨Γ₀.map (pwTranslate n ρ), pwTranslate n (updateEnv ρ x 0) φ :: Δ₀.map (pwTranslate n ρ)⟩)
    (subStep : PWSub n d maxSz (B ^ t.polyExp) es (φ :: Γ₀) (φ.substNum x (.add (.var x) .one) :: Δ₀)) :
    ∀ (k : Nat), k ≤ t.evalLen ρ (singleLen n) →
      { r : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
        (∃ ex, r.1.steps = b0.steps ++ ex) ∧
        ac0FregeGet (ac0FregeRun [] r.1.steps) r.2 =
          some ⟨Γ₀.map (pwTranslate n ρ), pwTranslate n (updateEnv ρ x k) φ :: Δ₀.map (pwTranslate n ρ)⟩ ∧
        r.1.steps.length ≤ b0.steps.length + k * ((B ^ t.polyExp) ^ es + 2) }
  | 0, _ => ⟨(b0, i0), ⟨[], (List.append_nil _).symm⟩, hr0_eq, by rw [Nat.zero_mul, Nat.add_zero]⟩
  | k' + 1, hk => by
      have hk'lt : k' < t.evalLen ρ (singleLen n) := hk
      obtain ⟨⟨bPrev, iPrev⟩, hPrevEx, hPrevGet, hPrevLenBd⟩ :=
        compileV0IndLoop ρ hρ hfresh hm_le b0 i0 hr0_eq subStep k' (Nat.le_of_lt hk'lt)
      have hρk : ∀ y, updateEnv ρ x k' y ≤ B ^ t.polyExp :=
        updateEnv_le_pow_pw t.polyExp_pos ρ hρ hk'lt hm_le
      obtain ⟨⟨bS, iS⟩, hSEx, hSGet, hSLenBd⟩ := subStep (updateEnv ρ x k') hρk bPrev
      have hsucc_eq : pwTranslate n (updateEnv ρ x k') (φ.substNum x (.add (.var x) .one)) =
          pwTranslate n (updateEnv ρ x (k' + 1)) φ := by
        rw [pwTranslate_substNum]
        have hupd : updateEnv (updateEnv ρ x k') x
            ((NumTerm.add (.var x) .one).evalLen (updateEnv ρ x k') (singleLen n)) =
            updateEnv ρ x (k' + 1) := by
          funext y; by_cases hy : y = x
          · subst hy; rw [updateEnv_same, updateEnv_same]; dsimp only [NumTerm.evalLen]; rw [updateEnv_same]
          · rw [updateEnv_ne _ _ hy, updateEnv_ne _ _ hy, updateEnv_ne _ _ hy]
        rw [hupd]
      have hrs_eq : ac0FregeGet (ac0FregeRun [] bS.steps) iS =
          some ⟨pwTranslate n (updateEnv ρ x k') φ :: Γ₀.map (pwTranslate n ρ),
            pwTranslate n (updateEnv ρ x (k' + 1)) φ :: Δ₀.map (pwTranslate n ρ)⟩ :=
        hSGet.trans (congrArg some (by
          dsimp only [pwSequent]
          rw [List.map_cons, List.map_cons, pwMap_update_congr n x k' ρ Γ₀ hfresh.1,
            pwMap_update_congr n x k' ρ Δ₀ hfresh.2, hsucc_eq]))
      have hprev_s : ac0FregeGet (ac0FregeRun [] bS.steps) iPrev =
          some ⟨Γ₀.map (pwTranslate n ρ),
            pwTranslate n (updateEnv ρ x k') φ :: Δ₀.map (pwTranslate n ρ)⟩ := by
        obtain ⟨ex_s, hex_s⟩ := hSEx; rw [hex_s]; exact ac0FregeRun_mono_get _ ex_s _ _ hPrevGet
      have hprev_w := pwSequent_struct_helper bS iPrev _ _
        (Γ₀.map (pwTranslate n ρ))
        (pwTranslate n (updateEnv ρ x k') φ :: pwTranslate n (updateEnv ρ x (k' + 1)) φ ::
          Δ₀.map (pwTranslate n ρ)) hprev_s
        (fun z hz => hz)
        (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
        (pwMap_hasNoXor n ρ _)
        (by simp only [List.all_cons, pwTranslate_hasNoXor, pwMap_hasNoXor, Bool.and_true])
      have hd_step : (AC0Sequent.mk (Γ₀.map (pwTranslate n ρ))
          (pwTranslate n (updateEnv ρ x k') φ :: pwTranslate n (updateEnv ρ x (k' + 1)) φ ::
            Δ₀.map (pwTranslate n ρ))).depth ≤ d := by
        have hS := bS.depth_le _ (List.mem_of_getElem? hrs_eq)
        dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth] at hS ⊢; omega
      have hs_step : (AC0Sequent.mk (Γ₀.map (pwTranslate n ρ))
          (pwTranslate n (updateEnv ρ x k') φ :: pwTranslate n (updateEnv ρ x (k' + 1)) φ ::
            Δ₀.map (pwTranslate n ρ))).size ≤ maxSz := by
        have hS := bS.size_le _ (List.mem_of_getElem? hrs_eq)
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize] at hS ⊢; omega
      obtain ⟨⟨bW1, iW1⟩, hW1Ex, _, hW1Get⟩ := bS.push (.struct iPrev _ _) hprev_w hd_step hs_step
      have hrs_w : ac0FregeGet (ac0FregeRun [] bW1.steps) iS =
          some ⟨pwTranslate n (updateEnv ρ x k') φ :: Γ₀.map (pwTranslate n ρ),
            pwTranslate n (updateEnv ρ x (k' + 1)) φ :: Δ₀.map (pwTranslate n ρ)⟩ := by
        rw [hW1Ex]; exact ac0FregeRun_mono_get _ _ _ _ hrs_eq
      have hd_cut : (AC0Sequent.mk (Γ₀.map (pwTranslate n ρ))
          (pwTranslate n (updateEnv ρ x (k' + 1)) φ :: Δ₀.map (pwTranslate n ρ))).depth ≤ d := by
        dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth] at hd_step ⊢; omega
      have hs_cut : (AC0Sequent.mk (Γ₀.map (pwTranslate n ρ))
          (pwTranslate n (updateEnv ρ x (k' + 1)) φ :: Δ₀.map (pwTranslate n ρ))).size ≤ maxSz := by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize] at hs_step ⊢; omega
      obtain ⟨⟨bCut, iCut⟩, hCutEx, _, hCutGet⟩ := bW1.push
        (.cut iW1 iS (pwTranslate n (updateEnv ρ x k') φ) _ _)
        (by dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hW1Get hrs_w ⊢
            simp only [hW1Get, hrs_w, AC0FregeStep.sequent, decide_true, Bool.and_true])
        hd_cut hs_cut
      refine ⟨(bCut, iCut), exists_ext_push (exists_ext_push
        (exists_ext_trans hPrevEx hSEx) hW1Ex) hCutEx, hCutGet, ?_⟩
      rw [hCutEx, hW1Ex, List.length_append, List.length_singleton, List.length_append,
        List.length_singleton, Nat.succ_mul]
      dsimp only at hPrevLenBd hSLenBd; omega

private def compileV0IndHelper {Γ₀ Δ₀ : List SigmaB0Form} {x : Nat} {t : NumTerm}
    {φ : SigmaB0Form} {n d maxSz B e0 es : Nat}
    (hB : n + 2 ≤ B) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B)
    (hfresh : (∀ γ ∈ Γ₀, γ.maxVar < x) ∧ (∀ δ ∈ Δ₀, δ.maxVar < x))
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (r0 : { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some (pwSequent n ρ Γ₀ (φ.substNum x .zero :: Δ₀)) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ e0 })
    (subStep : PWSub n d maxSz (B ^ t.polyExp) es (φ :: Γ₀) (φ.substNum x (.add (.var x) .one) :: Δ₀)) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some (pwSequent n ρ Γ₀ (φ.substNum x t :: Δ₀)) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ (max e0 (t.polyExp * (es + 3)) + 2) } := by
  have hB2 : 2 ≤ B := by omega
  have hBpos : 0 < B := by omega
  have hL : ∀ X, singleLen n X ≤ B := fun X => by dsimp only [singleLen]; split_ifs <;> omega
  let m := t.evalLen ρ (singleLen n)
  have hm_le : m ≤ B ^ t.polyExp := NumTerm.evalLen_le_pow B hB2 ρ (singleLen n) hρ hL t
  let B' := B ^ t.polyExp
  have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt t.polyExp_pos) B
  have hB'2 : 2 ≤ B' := Nat.le_trans hB2 hBB'
  have hr0_eq : ac0FregeGet (ac0FregeRun [] r0.1.1.steps) r0.1.2 =
      some ⟨Γ₀.map (pwTranslate n ρ),
        pwTranslate n (updateEnv ρ x 0) φ :: Δ₀.map (pwTranslate n ρ)⟩ :=
    r0.2.2.1.trans (congrArg some (by
      dsimp only [pwSequent]; rw [List.map_cons, pwTranslate_substNum]; rfl))
  obtain ⟨⟨bL, iL⟩, hLEx, hLGet, hLLenBd⟩ :=
    compileV0IndLoop ρ hρ hfresh hm_le r0.1.1 r0.1.2 hr0_eq subStep m (Nat.le_refl m)
  dsimp only at hLLenBd ⊢
  have hfinal_eq : ac0FregeGet (ac0FregeRun [] bL.steps) iL =
      some (pwSequent n ρ Γ₀ (φ.substNum x t :: Δ₀)) :=
    hLGet.trans (congrArg some (by dsimp only [pwSequent]; rw [List.map_cons, pwTranslate_substNum]))
  refine ⟨(bL, iL), exists_ext_trans r0.2.1 hLEx, hfinal_eq, ?_⟩
  have hlen0 := r0.2.2.2
  have hmul : m * (B' ^ es + 2) ≤ B ^ (t.polyExp * (es + 3)) := by
    have hp1 : 1 ≤ B' ^ es := Nat.pow_pos (by omega)
    have h4 : 4 ≤ B' ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB'2 hB'2
    have hstep : B' ^ es + 2 ≤ B' ^ (es + 2) := by
      calc B' ^ es + 2 ≤ 4 * B' ^ es := by omega
        _ ≤ B' ^ 2 * B' ^ es := Nat.mul_le_mul_right _ h4
        _ = B' ^ (es + 2) := by rw [Nat.pow_add, Nat.mul_comm]
    calc m * (B' ^ es + 2) ≤ B' * B' ^ (es + 2) := Nat.mul_le_mul hm_le hstep
      _ = B' ^ (es + 3) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      _ = B ^ (t.polyExp * (es + 3)) := by dsimp only [B']; rw [← Nat.pow_mul]
  have hsum := pow_add_le_pow_succ_pw (e₁ := e0) (e₂ := t.polyExp * (es + 3)) hB2
  have hmono : B ^ (max e0 (t.polyExp * (es + 3)) + 1) ≤
      B ^ (max e0 (t.polyExp * (es + 3)) + 2) :=
    Nat.pow_le_pow_right hBpos (by omega)
  dsimp only [B'] at hmul
  dsimp only at hlen0 ⊢; omega

private def pushUnaryRuleStep {n d maxSz B e : Nat} (hB2 : 2 ≤ B)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (ρ : Nat → Nat) (Γ₁ Δ₁ Γ₂ Δ₂ : List SigmaB0Form)
    (r1 : { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ Γ₁ Δ₁) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ e })
    (step : AC0FregeStep n)
    (hseq : step.sequent = pwSequent n ρ Γ₂ Δ₂)
    (hv : step.isValid [] (ac0FregeRun [] r1.1.1.steps) = true)
    (hd_seq : (pwSequent n ρ Γ₂ Δ₂).depth ≤ d)
    (hs_seq : (pwSequent n ρ Γ₂ Δ₂).size ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ Γ₂ Δ₂) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ (e + 2) } := by
  let r2 := r1.1.1.push step hv (by rw [hseq]; exact hd_seq) (by rw [hseq]; exact hs_seq)
  refine ⟨r2.1, exists_ext_push r1.2.1 r2.2.1, (by rw [← hseq]; exact r2.2.2.2), ?_⟩
  have hlen1 := r1.2.2.2
  rw [r2.2.1, List.length_append, List.length_singleton]
  have hpow := pow_add_const_le_pow_add2 (e := e) (c := 1) hB2 (by omega)
  omega

private def pushBinaryRuleStep {n d maxSz B e₁ e₂ : Nat} (hB2 : 2 ≤ B)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (ρ : Nat → Nat) (Γ₁ Δ₁ Γ₂ Δ₂ Γ₃ Δ₃ : List SigmaB0Form)
    (r1 : { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ Γ₁ Δ₁) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ e₁ })
    (r2 : { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = r1.1.1.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ Γ₂ Δ₂) ∧
      p.1.steps.length ≤ r1.1.1.steps.length + B ^ e₂ })
    (step : AC0FregeStep n)
    (hseq : step.sequent = pwSequent n ρ Γ₃ Δ₃)
    (hv : step.isValid [] (ac0FregeRun [] r2.1.1.steps) = true)
    (hd_seq : (pwSequent n ρ Γ₃ Δ₃).depth ≤ d)
    (hs_seq : (pwSequent n ρ Γ₃ Δ₃).size ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ Γ₃ Δ₃) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ (max e₁ e₂ + 2) } := by
  let r3 := r2.1.1.push step hv (by rw [hseq]; exact hd_seq) (by rw [hseq]; exact hs_seq)
  refine ⟨r3.1, exists_ext_push (exists_ext_trans r1.2.1 r2.2.1) r3.2.1,
    (by rw [← hseq]; exact r3.2.2.2), ?_⟩
  have hBpos : 0 < B := by omega
  have hlen1 := r1.2.2.2; have hlen2 := r2.2.2.2
  rw [r3.2.1, List.length_append, List.length_singleton]
  have hsum := pow_add_le_pow_succ_pw (e₁ := e₁) (e₂ := e₂) hB2
  have hplus : B ^ (max e₁ e₂ + 1) + 1 ≤ B ^ (max e₁ e₂ + 2) := by
    have hp1 : 1 ≤ B ^ (max e₁ e₂ + 1) := Nat.pow_pos hBpos
    calc B ^ (max e₁ e₂ + 1) + 1 ≤ 2 * B ^ (max e₁ e₂ + 1) := by omega
      _ ≤ B * B ^ (max e₁ e₂ + 1) := Nat.mul_le_mul_right _ hB2
      _ = B ^ (max e₁ e₂ + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
  omega

private theorem pw_quant_fs_props (n x k : Nat) (ρ : Nat → Nat) (s b : NumTerm)
    (φ : SigmaB0Form) (hk : k = s.evalLen ρ (singleLen n)) (hkm : k < b.evalLen ρ (singleLen n)) :
    let fs := (List.range (b.evalLen ρ (singleLen n))).map fun i => pwTranslate n (updateEnv ρ x i) φ
    fs.getD k (.const false) = pwTranslate n ρ (φ.substNum x s) ∧
    k < fs.length ∧ fs.all AC02Formula.hasNoXor = true := by
  intro fs
  have hlen : k < fs.length := by dsimp only [fs]; rw [List.length_map, List.length_range]; exact hkm
  refine ⟨?_, hlen, ?_⟩
  · rw [pwTranslate_substNum, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
      Option.getD_some]; dsimp only [fs]; rw [List.getElem_map, List.getElem_range, hk]
  · rw [List.all_map, List.all_eq_true]; intro _ _; exact pwTranslate_hasNoXor n φ _

private def compileV0BAllLHelper {Γ₀ Δ₀ : List SigmaB0Form} {x : Nat} {b s : NumTerm}
    {φ : SigmaB0Form} {n d maxSz B e : Nat}
    (hB2 : 2 ≤ B) (ρ : Nat → Nat)
    (hd_seq : (pwSequent n ρ (.lt s b :: .bAll x b φ :: Γ₀) Δ₀).depth ≤ d)
    (hs_seq : (pwSequent n ρ (.lt s b :: .bAll x b φ :: Γ₀) Δ₀).size ≤ maxSz)
    (hd_mid : (pwSequent n ρ (.bAll x b φ :: Γ₀) Δ₀).depth ≤ d)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (r1 : { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ (φ.substNum x s :: Γ₀) Δ₀) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ e }) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some (pwSequent n ρ (.lt s b :: .bAll x b φ :: Γ₀) Δ₀) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ (e + 2) } := by
  have hBpos : 0 < B := by omega
  let k := s.evalLen ρ (singleLen n)
  let m := b.evalLen ρ (singleLen n)
  by_cases hkm : k < m
  · let fs := (List.range m).map fun i => pwTranslate n (updateEnv ρ x i) φ
    obtain ⟨hget, hfs_len, hfs_nox⟩ := pw_quant_fs_props n x k ρ s b φ rfl hkm
    have hs_mid : (pwSequent n ρ (.bAll x b φ :: Γ₀) Δ₀).size ≤ maxSz := by
      have hle : (pwSequent n ρ (.bAll x b φ :: Γ₀) Δ₀).size ≤
          (pwSequent n ρ (.lt s b :: .bAll x b φ :: Γ₀) Δ₀).size := by
        simp only [pwSequent, AC0Sequent.size, List.map_cons, AC02Formula.size.sumSize]; omega
      exact Nat.le_trans hle hs_seq
    have hv2 : (AC0FregeStep.andL r1.1.2 k fs (Γ₀.map (pwTranslate n ρ))
        (Δ₀.map (pwTranslate n ρ))).isValid [] (ac0FregeRun [] r1.1.1.steps) = true := by
      have hr1 : ac0FregeGet (ac0FregeRun [] r1.1.1.steps) r1.1.2 =
          some ⟨pwTranslate n ρ (φ.substNum x s) :: Γ₀.map (pwTranslate n ρ), Δ₀.map (pwTranslate n ρ)⟩ :=
        r1.2.2.1
      dsimp only [AC0FregeStep.isValid, ac0FregeGet, fs, k, m] at hget hfs_len hfs_nox hr1 ⊢
      rw [hfs_nox, hget, hr1]
      simp only [decide_eq_true hfs_len, decide_true, Bool.and_true]
    let r2 := r1.1.1.push (.andL r1.1.2 k fs _ _) hv2 hd_mid hs_mid
    have hv3 := pwSequent_struct_helper r2.1.1 r2.1.2
      (AC02Formula.andList fs :: Γ₀.map (pwTranslate n ρ)) (Δ₀.map (pwTranslate n ρ))
      ((SigmaB0Form.lt s b :: SigmaB0Form.bAll x b φ :: Γ₀).map (pwTranslate n ρ))
      (Δ₀.map (pwTranslate n ρ)) r2.2.2.2
      (fun z hz => List.mem_cons_of_mem _ hz) (fun y hy => hy)
      (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _)
    let r3 := r2.1.1.push
      (.struct r2.1.2
        ((SigmaB0Form.lt s b :: SigmaB0Form.bAll x b φ :: Γ₀).map (pwTranslate n ρ))
        (Δ₀.map (pwTranslate n ρ))) hv3 hd_seq hs_seq
    refine ⟨r3.1, exists_ext_push (exists_ext_push r1.2.1 r2.2.1) r3.2.1, r3.2.2.2, ?_⟩
    have hlen1 := r1.2.2.2; have hlen2 := steps_len_push r2.2.1; have hlen3 := steps_len_push r3.2.1
    have hpow := pow_add_const_le_pow_add2 (e := e) (c := 2) hB2 (Nat.le_refl 2)
    omega
  · have hcf : pwTranslate n ρ (.lt s b) = .const false := by
      dsimp only [pwTranslate]; rw [decide_eq_false hkm]
    have hmem : .const false ∈ (pwSequent n ρ (.lt s b :: .bAll x b φ :: Γ₀) Δ₀).lhs := by
      dsimp only [pwSequent]; rw [List.map_cons, hcf]; exact List.mem_cons_self
    let r := emitFromConstFalse bld _ _ hmem (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _)
      hd_seq hs_seq
    refine ⟨r.1, r.2.1, r.2.2.1, ?_⟩
    have hlen := r.2.2.2
    have : 1 ≤ B ^ e := Nat.pow_pos hBpos
    have := pow_add_const_le_pow_add2 (e := e) (c := 2) hB2 (Nat.le_refl 2)
    omega

private def compileV0BExRHelper {Γ₀ Δ₀ : List SigmaB0Form} {x : Nat} {b s : NumTerm}
    {φ : SigmaB0Form} {n d maxSz B e : Nat}
    (hB2 : 2 ≤ B) (ρ : Nat → Nat)
    (hd_seq : (pwSequent n ρ (.lt s b :: Γ₀) (.bEx x b φ :: Δ₀)).depth ≤ d)
    (hs_seq : (pwSequent n ρ (.lt s b :: Γ₀) (.bEx x b φ :: Δ₀)).size ≤ maxSz)
    (hd_mid : (pwSequent n ρ Γ₀ (.bEx x b φ :: Δ₀)).depth ≤ d)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (r1 : { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ Γ₀ (φ.substNum x s :: Δ₀)) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ e }) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some (pwSequent n ρ (.lt s b :: Γ₀) (.bEx x b φ :: Δ₀)) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ (e + 2) } := by
  have hBpos : 0 < B := by omega
  let k := s.evalLen ρ (singleLen n)
  let m := b.evalLen ρ (singleLen n)
  by_cases hkm : k < m
  · let fs := (List.range m).map fun i => pwTranslate n (updateEnv ρ x i) φ
    obtain ⟨hget, hfs_len, hfs_nox⟩ := pw_quant_fs_props n x k ρ s b φ rfl hkm
    have hs_mid : (pwSequent n ρ Γ₀ (.bEx x b φ :: Δ₀)).size ≤ maxSz := by
      have hle : (pwSequent n ρ Γ₀ (.bEx x b φ :: Δ₀)).size ≤
          (pwSequent n ρ (.lt s b :: Γ₀) (.bEx x b φ :: Δ₀)).size := by
        simp only [pwSequent, AC0Sequent.size, List.map_cons, AC02Formula.size.sumSize]; omega
      exact Nat.le_trans hle hs_seq
    have hv2 : (AC0FregeStep.orR r1.1.2 k fs (Γ₀.map (pwTranslate n ρ))
        (Δ₀.map (pwTranslate n ρ))).isValid [] (ac0FregeRun [] r1.1.1.steps) = true := by
      have hr1 : ac0FregeGet (ac0FregeRun [] r1.1.1.steps) r1.1.2 =
          some ⟨Γ₀.map (pwTranslate n ρ), pwTranslate n ρ (φ.substNum x s) :: Δ₀.map (pwTranslate n ρ)⟩ :=
        r1.2.2.1
      dsimp only [AC0FregeStep.isValid, ac0FregeGet, fs, k, m] at hget hfs_len hfs_nox hr1 ⊢
      rw [hfs_nox, hget, hr1]
      simp only [decide_eq_true hfs_len, decide_true, Bool.and_true]
    let r2 := r1.1.1.push (.orR r1.1.2 k fs _ _) hv2 hd_mid hs_mid
    have hv3 := pwSequent_struct_helper r2.1.1 r2.1.2
      (Γ₀.map (pwTranslate n ρ)) (AC02Formula.orList fs :: Δ₀.map (pwTranslate n ρ))
      ((SigmaB0Form.lt s b :: Γ₀).map (pwTranslate n ρ))
      ((SigmaB0Form.bEx x b φ :: Δ₀).map (pwTranslate n ρ)) r2.2.2.2
      (fun z hz => List.mem_cons_of_mem _ hz) (fun y hy => hy)
      (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _)
    let r3 := r2.1.1.push
      (.struct r2.1.2 ((SigmaB0Form.lt s b :: Γ₀).map (pwTranslate n ρ))
        ((SigmaB0Form.bEx x b φ :: Δ₀).map (pwTranslate n ρ))) hv3 hd_seq hs_seq
    refine ⟨r3.1, exists_ext_push (exists_ext_push r1.2.1 r2.2.1) r3.2.1, r3.2.2.2, ?_⟩
    have hlen1 := r1.2.2.2; have hlen2 := steps_len_push r2.2.1; have hlen3 := steps_len_push r3.2.1
    have hpow := pow_add_const_le_pow_add2 (e := e) (c := 2) hB2 (Nat.le_refl 2)
    omega
  · have hcf : pwTranslate n ρ (.lt s b) = .const false := by
      dsimp only [pwTranslate]; rw [decide_eq_false hkm]
    have hmem : .const false ∈ (pwSequent n ρ (.lt s b :: Γ₀) (.bEx x b φ :: Δ₀)).lhs := by
      dsimp only [pwSequent]; rw [List.map_cons, hcf]; exact List.mem_cons_self
    let r := emitFromConstFalse bld _ _ hmem (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _)
      hd_seq hs_seq
    refine ⟨r.1, r.2.1, r.2.2.1, ?_⟩
    have hlen := r.2.2.2
    have : 1 ≤ B ^ e := Nat.pow_pos hBpos
    have := pow_add_const_le_pow_add2 (e := e) (c := 2) hB2 (Nat.le_refl 2)
    omega

private def compileV0BasicLtSuccHelper {n d maxSz B : Nat} (hB2 : 2 ≤ B)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (ρ : Nat → Nat) (t₁ t₂ : NumTerm) (hd3 : 3 ≤ d) (hs32 : 32 ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some (pwSequent n ρ [] [.iff (.lt t₁ (.add t₂ .one)) (.le t₁ t₂)]) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ 4 } := by
  have h16 : 16 ≤ B ^ 4 := by
    calc 16 = 2 ^ 4 := rfl
      _ ≤ B ^ 4 := Nat.pow_le_pow_left hB2 4
  let v := decide (t₁.evalLen ρ (singleLen n) ≤ t₂.evalLen ρ (singleLen n))
  have hv_eq : decide (t₁.evalLen ρ (singleLen n) < (t₂.add .one).evalLen ρ (singleLen n)) = v := by
    dsimp only [v]
    have h1 : (t₂.add .one).evalLen ρ (singleLen n) = t₂.evalLen ρ (singleLen n) + 1 := rfl
    by_cases h : t₁.evalLen ρ (singleLen n) ≤ t₂.evalLen ρ (singleLen n)
    · rw [decide_eq_true h, decide_eq_true (by omega)]
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  let r := emitConstIff bld v (by omega) (by omega)
  have hseq : pwSequent n ρ [] [.iff (.lt t₁ (.add t₂ .one)) (.le t₁ t₂)] =
      ⟨[], [.andList [.orList [.neg (.const v), .const v],
        .orList [.neg (.const v), .const v]]]⟩ := by
    dsimp only [pwSequent, SigmaB0Form.iff, SigmaB0Form.imp, pwTranslate, List.map]
    rw [hv_eq]
  refine ⟨r.1, r.2.1, by rw [hseq]; exact r.2.2.1, ?_⟩
  have hlen := r.2.2.2; omega

private def compileV0BasicLeIffHelper {n d maxSz B : Nat} (hB2 : 2 ≤ B)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (ρ : Nat → Nat) (t₁ t₂ : NumTerm) (hd3 : 3 ≤ d) (hs32 : 32 ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some (pwSequent n ρ [] [.iff (.le t₁ t₂) (.or (.lt t₁ t₂) (.eq t₁ t₂))]) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ 4 } := by
  have h16 : 16 ≤ B ^ 4 := by
    calc 16 = 2 ^ 4 := rfl
      _ ≤ B ^ 4 := Nat.pow_le_pow_left hB2 4
  let b0 := decide (t₁.evalLen ρ (singleLen n) ≤ t₂.evalLen ρ (singleLen n))
  let c0 := decide (t₁.evalLen ρ (singleLen n) < t₂.evalLen ρ (singleLen n))
  let e0 := decide (t₁.evalLen ρ (singleLen n) = t₂.evalLen ρ (singleLen n))
  have hrel : b0 = (c0 || e0) := by
    dsimp only [b0, c0, e0]
    by_cases h1 : t₁.evalLen ρ (singleLen n) < t₂.evalLen ρ (singleLen n)
    · rw [decide_eq_true h1, decide_eq_true (Nat.le_of_lt h1)]; rfl
    · by_cases h2 : t₁.evalLen ρ (singleLen n) = t₂.evalLen ρ (singleLen n)
      · rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true (Nat.le_of_eq h2)]; rfl
      · rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false (by omega)]; rfl
  let r := emitConstLeIff bld b0 c0 e0 hrel hd3 hs32
  have hseq : pwSequent n ρ [] [.iff (.le t₁ t₂) (.or (.lt t₁ t₂) (.eq t₁ t₂))] =
      ⟨[], [.andList [
        .orList [.neg (.const b0), .orList [.const c0, .const e0]],
        .orList [.neg (.orList [.const c0, .const e0]), .const b0]]]⟩ := rfl
  refine ⟨r.1, r.2.1, by rw [hseq]; exact r.2.2.1, ?_⟩
  have hlen := r.2.2.2; omega

private def compileV0BasicEqSymmHelper {n d maxSz B : Nat} (hB2 : 2 ≤ B)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (ρ : Nat → Nat) (t₁ t₂ : NumTerm)
    (hs_seq : (pwSequent n ρ [.eq t₁ t₂] [.eq t₂ t₁]).size ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some (pwSequent n ρ [.eq t₁ t₂] [.eq t₂ t₁]) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ 2 } := by
  have hd_seq : (pwSequent n ρ [.eq t₁ t₂] [.eq t₂ t₁]).depth ≤ d :=
    Nat.le_trans (pwSequent_depth_le n ρ _ _) (Nat.zero_le d)
  have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB2 hB2
  by_cases heq : t₁.evalLen ρ (singleLen n) = t₂.evalLen ρ (singleLen n)
  · have hm : .const true ∈ (pwSequent n ρ [.eq t₁ t₂] [.eq t₂ t₁]).rhs := by
      dsimp only [pwSequent, pwTranslate, List.map]; rw [decide_eq_true heq.symm]
      exact List.mem_cons_self
    let r := emitFromConstTrue bld _ _ hm (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _) hd_seq hs_seq
    exact ⟨r.1, r.2.1, r.2.2.1, by have := r.2.2.2; omega⟩
  · have hm : .const false ∈ (pwSequent n ρ [.eq t₁ t₂] [.eq t₂ t₁]).lhs := by
      dsimp only [pwSequent, pwTranslate, List.map]; rw [decide_eq_false heq]
      exact List.mem_cons_self
    let r := emitFromConstFalse bld _ _ hm (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _) hd_seq hs_seq
    exact ⟨r.1, r.2.1, r.2.2.1, by have := r.2.2.2; omega⟩

private def compileV0BasicEqTransHelper {n d maxSz B : Nat} (hB2 : 2 ≤ B)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (ρ : Nat → Nat) (t₁ t₂ t₃ : NumTerm)
    (hs_seq : (pwSequent n ρ [.eq t₁ t₂, .eq t₂ t₃] [.eq t₁ t₃]).size ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some (pwSequent n ρ [.eq t₁ t₂, .eq t₂ t₃] [.eq t₁ t₃]) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ 2 } := by
  have hd_seq : (pwSequent n ρ [.eq t₁ t₂, .eq t₂ t₃] [.eq t₁ t₃]).depth ≤ d :=
    Nat.le_trans (pwSequent_depth_le n ρ _ _) (Nat.zero_le d)
  have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB2 hB2
  by_cases h1 : t₁.evalLen ρ (singleLen n) = t₂.evalLen ρ (singleLen n)
  · by_cases h2 : t₂.evalLen ρ (singleLen n) = t₃.evalLen ρ (singleLen n)
    · have hm : .const true ∈ (pwSequent n ρ [.eq t₁ t₂, .eq t₂ t₃] [.eq t₁ t₃]).rhs := by
        dsimp only [pwSequent, pwTranslate, List.map]
        rw [decide_eq_true (h1.trans h2)]; exact List.mem_cons_self
      let r := emitFromConstTrue bld _ _ hm (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _) hd_seq hs_seq
      exact ⟨r.1, r.2.1, r.2.2.1, by have := r.2.2.2; omega⟩
    · have hm : .const false ∈ (pwSequent n ρ [.eq t₁ t₂, .eq t₂ t₃] [.eq t₁ t₃]).lhs := by
        dsimp only [pwSequent, pwTranslate, List.map]
        rw [decide_eq_false h2]; exact List.mem_cons_of_mem _ List.mem_cons_self
      let r := emitFromConstFalse bld _ _ hm (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _) hd_seq hs_seq
      exact ⟨r.1, r.2.1, r.2.2.1, by have := r.2.2.2; omega⟩
  · have hm : .const false ∈ (pwSequent n ρ [.eq t₁ t₂, .eq t₂ t₃] [.eq t₁ t₃]).lhs := by
      dsimp only [pwSequent, pwTranslate, List.map]
      rw [decide_eq_false h1]; exact List.mem_cons_self
    let r := emitFromConstFalse bld _ _ hm (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _) hd_seq hs_seq
    exact ⟨r.1, r.2.1, r.2.2.1, by have := r.2.2.2; omega⟩

private def compileV0BasicMemLtLenHelper {n d maxSz B : Nat} (hB2 : 2 ≤ B)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (ρ : Nat → Nat) (t : NumTerm) (X : Nat)
    (hs_seq : (pwSequent n ρ [.mem t X] [.lt t (.len X)]).size ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some (pwSequent n ρ [.mem t X] [.lt t (.len X)]) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ 2 } := by
  have hd_seq : (pwSequent n ρ [.mem t X] [.lt t (.len X)]).depth ≤ d :=
    Nat.le_trans (pwSequent_depth_le n ρ _ _) (Nat.zero_le d)
  have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB2 hB2
  by_cases hX : X = 0
  · subst hX
    by_cases hk : t.evalLen ρ (singleLen n) < n
    · have hm : .const true ∈ (pwSequent n ρ [.mem t 0] [.lt t (.len 0)]).rhs := by
        dsimp only [pwSequent, pwTranslate, NumTerm.evalLen, singleLen, List.map]
        simp only [↓reduceIte, decide_eq_true hk]; exact List.mem_cons_self
      let r := emitFromConstTrue bld _ _ hm (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _) hd_seq hs_seq
      exact ⟨r.1, r.2.1, r.2.2.1, by have := r.2.2.2; omega⟩
    · have hm : .const false ∈ (pwSequent n ρ [.mem t 0] [.lt t (.len 0)]).lhs := by
        dsimp only [pwSequent, pwTranslate, List.map]
        simp only [↓reduceIte, hk, ↓reduceDIte]; exact List.mem_cons_self
      let r := emitFromConstFalse bld _ _ hm (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _) hd_seq hs_seq
      exact ⟨r.1, r.2.1, r.2.2.1, by have := r.2.2.2; omega⟩
  · have hm : .const false ∈ (pwSequent n ρ [.mem t X] [.lt t (.len X)]).lhs := by
      dsimp only [pwSequent, pwTranslate, List.map]
      simp only [hX, ↓reduceIte]; exact List.mem_cons_self
    let r := emitFromConstFalse bld _ _ hm (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _) hd_seq hs_seq
    exact ⟨r.1, r.2.1, r.2.2.1, by have := r.2.2.2; omega⟩

private def compileV0BasicMemCongHelper {n d maxSz B : Nat} (hB2 : 2 ≤ B)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (ρ : Nat → Nat) (t₁ t₂ : NumTerm) (X : Nat)
    (hs_seq : (pwSequent n ρ [.eq t₁ t₂, .mem t₁ X] [.mem t₂ X]).size ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some (pwSequent n ρ [.eq t₁ t₂, .mem t₁ X] [.mem t₂ X]) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ 2 } := by
  have hd_seq : (pwSequent n ρ [.eq t₁ t₂, .mem t₁ X] [.mem t₂ X]).depth ≤ d :=
    Nat.le_trans (pwSequent_depth_le n ρ _ _) (Nat.zero_le d)
  have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB2 hB2
  by_cases heq : t₁.evalLen ρ (singleLen n) = t₂.evalLen ρ (singleLen n)
  · have hmem_eq : pwTranslate n ρ (.mem t₁ X) = pwTranslate n ρ (.mem t₂ X) := by
      dsimp only [pwTranslate]; simp only [heq]
    have hs_ax : (AC0Sequent.mk [pwTranslate n ρ (.mem t₂ X)] [pwTranslate n ρ (.mem t₂ X)]).size ≤
        maxSz := by
      have hle : (AC0Sequent.mk [pwTranslate n ρ (.mem t₂ X)] [pwTranslate n ρ (.mem t₂ X)]).size ≤
          (pwSequent n ρ [.eq t₁ t₂, .mem t₁ X] [.mem t₂ X]).size := by
        dsimp only [pwSequent, AC0Sequent.size, List.map, AC02Formula.size.sumSize]
        rw [hmem_eq]; omega
      exact Nat.le_trans hle hs_seq
    let r1 := bld.push (.ax (pwTranslate n ρ (.mem t₂ X))) (pwTranslate_hasNoXor n _ ρ)
      (Nat.le_trans (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                        have := pwTranslate_depth_le n (.mem t₂ X) ρ
                        dsimp only [SigmaB0Form.qdepth] at this; omega) (Nat.zero_le d)) hs_ax
    have hv2 := pwSequent_struct_helper r1.1.1 r1.1.2 [pwTranslate n ρ (.mem t₂ X)]
      [pwTranslate n ρ (.mem t₂ X)]
      (([SigmaB0Form.eq t₁ t₂, .mem t₁ X] : List SigmaB0Form).map (pwTranslate n ρ))
      (([SigmaB0Form.mem t₂ X] : List SigmaB0Form).map (pwTranslate n ρ)) r1.2.2.2
      (fun z hz => by
        rcases List.mem_singleton.mp hz with rfl
        dsimp only [List.map]; rw [← hmem_eq]
        exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun y hy => hy) (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _)
    let r2 := r1.1.1.push
      (.struct r1.1.2
        (([SigmaB0Form.eq t₁ t₂, .mem t₁ X] : List SigmaB0Form).map (pwTranslate n ρ))
        (([SigmaB0Form.mem t₂ X] : List SigmaB0Form).map (pwTranslate n ρ))) hv2 hd_seq hs_seq
    refine ⟨r2.1, ⟨_, steps_ext_eq r2.2.1 r1.2.1⟩, r2.2.2.2, ?_⟩
    have hlen1 := steps_len_push r1.2.1; have hlen2 := steps_len_push r2.2.1; omega
  · have hm : .const false ∈ (pwSequent n ρ [.eq t₁ t₂, .mem t₁ X] [.mem t₂ X]).lhs := by
      dsimp only [pwSequent, pwTranslate, List.map]
      rw [decide_eq_false heq]; exact List.mem_cons_self
    let r := emitFromConstFalse bld _ _ hm (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _) hd_seq hs_seq
    exact ⟨r.1, r.2.1, r.2.2.1, by have := r.2.2.2; omega⟩

private def compileV0BasicArithHelper {n d maxSz B : Nat} (hB2 : 2 ≤ B)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (ρ : Nat → Nat) (Γ₀ Δ₀ : List SigmaB0Form)
    (hatoms : ∀ φ ∈ Γ₀ ++ Δ₀, φ.isArithAtom = true)
    (hvalid : ∀ (ρ' L' : Nat → Nat), (∀ γ ∈ Γ₀, satArithAtom ρ' L' γ = true) →
      ∃ δ ∈ Δ₀, satArithAtom ρ' L' δ = true)
    (hs_seq : (pwSequent n ρ Γ₀ Δ₀).size ≤ maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ Γ₀ Δ₀) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ 2 } := by
  have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB2 hB2
  have hd_seq : (pwSequent n ρ Γ₀ Δ₀).depth ≤ d := by
    refine Nat.le_trans (pwSequent_depth_le n ρ _ _) ?_
    have h0 : ∀ fs : List SigmaB0Form, (∀ φ ∈ fs, φ.isArithAtom = true) → listQDepth fs = 0 := by
      intro fs hfs; induction fs with
      | nil => rfl
      | cons f fs ih =>
          dsimp only [listQDepth]
          have hf : f.qdepth = 0 := by
            have := hfs f List.mem_cons_self
            cases f <;> simp [SigmaB0Form.isArithAtom] at this <;> rfl
          rw [hf, ih fun g hg => hfs g (List.mem_cons_of_mem _ hg)]; rfl
    rw [h0 Γ₀ (fun φ hφ => hatoms φ (List.mem_append_left _ hφ)),
      h0 Δ₀ (fun φ hφ => hatoms φ (List.mem_append_right _ hφ))]
    exact Nat.zero_le d
  cases hall : Γ₀.all (satArithAtom ρ (singleLen n)) with
  | false =>
      have hm : .const false ∈ (pwSequent n ρ Γ₀ Δ₀).lhs := by
        obtain ⟨γ, hγ, hγf⟩ := list_all_false_exists_pw Γ₀ _ hall
        refine List.mem_map.mpr ⟨γ, hγ, ?_⟩
        rw [pwTranslate_arithAtom_eq_const n ρ γ (hatoms γ (List.mem_append_left _ hγ)), hγf]
      let r := emitFromConstFalse bld _ _ hm (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _) hd_seq hs_seq
      exact ⟨r.1, r.2.1, r.2.2.1, by have := r.2.2.2; omega⟩
  | true =>
      have hm : .const true ∈ (pwSequent n ρ Γ₀ Δ₀).rhs := by
        obtain ⟨δ, hδ, hδt⟩ := hvalid ρ (singleLen n) (List.all_eq_true.mp hall)
        refine List.mem_map.mpr ⟨δ, hδ, ?_⟩
        rw [pwTranslate_arithAtom_eq_const n ρ δ (hatoms δ (List.mem_append_right _ hδ)), hδt]
      let r := emitFromConstTrue bld _ _ hm (pwMap_hasNoXor n ρ _) (pwMap_hasNoXor n ρ _) hd_seq hs_seq
      exact ⟨r.1, r.2.1, r.2.2.1, by have := r.2.2.2; omega⟩

private def V0Proof.proofSize : {Γ Δ : List SigmaB0Form} → V0Proof Γ Δ → Nat
  | _, _, .ax _ => 1
  | _, _, .weakL _ p => p.proofSize + 1
  | _, _, .weakR _ p => p.proofSize + 1
  | _, _, .contrL _ p => p.proofSize + 1
  | _, _, .contrR _ p => p.proofSize + 1
  | _, _, .exchL _ _ p => p.proofSize + 1
  | _, _, .exchR _ _ p => p.proofSize + 1
  | _, _, .cut _ p₁ p₂ => p₁.proofSize + p₂.proofSize + 1
  | _, _, .constFalseL => 1
  | _, _, .constTrueR => 1
  | _, _, .negL _ p => p.proofSize + 1
  | _, _, .negR _ p => p.proofSize + 1
  | _, _, .andL₁ _ _ p => p.proofSize + 1
  | _, _, .andL₂ _ _ p => p.proofSize + 1
  | _, _, .andR _ _ p₁ p₂ => p₁.proofSize + p₂.proofSize + 1
  | _, _, .orL _ _ p₁ p₂ => p₁.proofSize + p₂.proofSize + 1
  | _, _, .orR₁ _ _ p => p.proofSize + 1
  | _, _, .orR₂ _ _ p => p.proofSize + 1
  | _, _, .bAllL _ _ _ _ p => p.proofSize + 1
  | _, _, .bExR _ _ _ _ p => p.proofSize + 1
  | _, _, .bAllR _ _ _ _ p => p.proofSize + 1
  | _, _, .bExL _ _ _ _ p => p.proofSize + 1
  | _, _, .basicAddZero _ => 1
  | _, _, .basicAddSucc _ _ => 1
  | _, _, .basicMulZero _ => 1
  | _, _, .basicMulSucc _ _ => 1
  | _, _, .basicLtZero _ => 1
  | _, _, .basicLtSucc _ _ => 1
  | _, _, .basicLeIff _ _ => 1
  | _, _, .basicEqRefl _ => 1
  | _, _, .basicEqSymm _ _ => 1
  | _, _, .basicEqTrans _ _ _ => 1
  | _, _, .basicMemLtLen _ _ => 1
  | _, _, .basicMemCong _ _ _ => 1
  | _, _, .basicArith _ _ => 1
  | _, _, .ind _ _ _ _ p₁ p₂ => p₁.proofSize + p₂.proofSize + 1

private theorem V0Proof.proofSize_pos {Γ Δ : List SigmaB0Form} (π : V0Proof Γ Δ) :
    0 < π.proofSize := by
  cases π <;> exact Nat.succ_pos _

private theorem maxSeqExp_seq_le {Γ Δ : List SigmaB0Form} {B maxSz : Nat} (hBpos : 0 < B)
    (π : V0Proof Γ Δ) (hs : B ^ π.maxSeqExp ≤ maxSz) :
    B ^ (max (listSizeExp Γ) (listSizeExp Δ) + 2) ≤ maxSz :=
  Nat.le_trans (Nat.pow_le_pow_right hBpos (Nat.le_trans (Nat.le_succ _) (v0Proof_maxSeqExp_ge π))) hs

private theorem pow5_le_maxSz {B maxSz e : Nat} (hB2 : 2 ≤ B)
    (h : B ^ (e + 5) ≤ maxSz) : 32 ≤ maxSz := by
  have h1 : 32 ≤ B ^ 5 := Nat.pow_le_pow_left hB2 5
  have h2 : B ^ 5 ≤ B ^ (e + 5) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left 5 e)
  exact Nat.le_trans h1 (Nat.le_trans h2 h)

private theorem two_le_pow_maxSeqExp {Γ Δ : List SigmaB0Form} {B maxSz : Nat} (hB2 : 2 ≤ B)
    (π : V0Proof Γ Δ) (h : B ^ π.maxSeqExp ≤ maxSz) : 2 ≤ maxSz :=
  Nat.le_trans hB2 (Nat.le_trans (Nat.le_self_pow
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3)
      (Nat.le_trans (Nat.le_add_left 3 _) (v0Proof_maxSeqExp_ge π)))) B) h)

private abbrev PWRes (n d maxSz B e : Nat) (ρ : Nat → Nat) (Γ Δ : List SigmaB0Form)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz) :=
  { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
    (∃ ex, p.1.steps = bld.steps ++ ex) ∧
    ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ Γ Δ) ∧
    p.1.steps.length ≤ bld.steps.length + B ^ e }

private def compileV0AxArm {n d maxSz B : Nat} (hB : n + 2 ≤ B)
    (ρ : Nat → Nat) (hρ : ∀ x, ρ x ≤ B) (φ : SigmaB0Form)
    (hd : (V0Proof.ax φ).depthBound ≤ d) (hs : B ^ (V0Proof.ax φ).maxSeqExp ≤ maxSz)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz) :
    PWRes n d maxSz B (V0Proof.ax φ).stepExp ρ [φ] [φ] bld :=
  let hBpos : 0 < B := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (Nat.le_trans (Nat.le_add_left 2 n) hB)
  let r := bld.push (.ax (pwTranslate n ρ φ)) (pwTranslate_hasNoXor n φ ρ)
    (Nat.le_trans (pwSequent_depth_le n ρ [φ] [φ]) hd)
    (Nat.le_trans (pwSequent_size_le n B hB ρ hρ [φ] [φ]) (maxSeqExp_seq_le hBpos (.ax φ) hs))
  ⟨r.1, ⟨[_], r.2.1⟩, r.2.2.2, by rw [r.2.1, List.length_append, List.length_singleton]; exact Nat.add_le_add_left (Nat.pow_pos hBpos) _⟩

private theorem mem_contr_map (n : Nat) (ρ : Nat → Nat) (φ : SigmaB0Form) (A : List SigmaB0Form) :
    ∀ x ∈ (φ :: φ :: A).map (pwTranslate n ρ), x ∈ (φ :: A).map (pwTranslate n ρ) :=
  fun _ hx => (List.mem_cons.mp hx).elim (fun e => e ▸ List.mem_cons_self) id

private theorem mem_exch_map (n : Nat) (ρ : Nat → Nat) (A₁ A₂ : List SigmaB0Form) (φ ψ : SigmaB0Form) :
    ∀ x ∈ (A₁ ++ φ :: ψ :: A₂).map (pwTranslate n ρ), x ∈ (A₁ ++ ψ :: φ :: A₂).map (pwTranslate n ρ) := by
  intro x hx; rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
  exact List.mem_map.mpr ⟨a, mem_exch_form A₁ A₂ φ ψ a ha, rfl⟩

private theorem valid_cut_pw {n : Nat} (ρ : Nat → Nat) (φ : SigmaB0Form) (Γ₀ Δ₀ : List SigmaB0Form)
    {steps : List (AC0FregeStep n)} {i₁ i₂ : Nat}
    (h1 : ac0FregeGet (ac0FregeRun [] steps) i₁ = some (pwSequent n ρ Γ₀ (φ :: Δ₀)))
    (h2 : ac0FregeGet (ac0FregeRun [] steps) i₂ = some (pwSequent n ρ (φ :: Γ₀) Δ₀)) :
    (AC0FregeStep.cut i₁ i₂ (pwTranslate n ρ φ) (Γ₀.map (pwTranslate n ρ))
      (Δ₀.map (pwTranslate n ρ))).isValid [] (ac0FregeRun [] steps) = true := by
  dsimp only [AC0FregeStep.isValid, ac0FregeGet, pwSequent] at h1 h2 ⊢
  rw [List.map_cons] at h1 h2; simp only [h1, h2, decide_true, Bool.and_true]

private theorem valid_andL_pw {n : Nat} (ρ : Nat → Nat) (b : Bool)
    (φ ψ : SigmaB0Form) (Γ₀ Δ₀ : List SigmaB0Form) {steps : List (AC0FregeStep n)} {i : Nat}
    (h1 : ac0FregeGet (ac0FregeRun [] steps) i = some (pwSequent n ρ (cond b φ ψ :: Γ₀) Δ₀)) :
    (AC0FregeStep.andL i (cond b 0 1) [pwTranslate n ρ φ, pwTranslate n ρ ψ]
      (Γ₀.map (pwTranslate n ρ)) (Δ₀.map (pwTranslate n ρ))).isValid [] (ac0FregeRun [] steps) = true := by
  cases b
  · dsimp only [AC0FregeStep.isValid, ac0FregeGet, pwSequent, cond] at h1 ⊢
    rw [List.map_cons] at h1
    simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil, List.getD_cons_succ,
      List.getD_cons_zero, pwTranslate_hasNoXor, h1, show (1 : Nat) < 2 by decide, decide_true, Bool.and_true]
  · dsimp only [AC0FregeStep.isValid, ac0FregeGet, pwSequent, cond] at h1 ⊢
    rw [List.map_cons] at h1
    simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil, List.getD_cons_zero,
      pwTranslate_hasNoXor, h1, show (0 : Nat) < 2 by decide, decide_true, Bool.and_true]

private theorem valid_orR_pw {n : Nat} (ρ : Nat → Nat) (b : Bool)
    (φ ψ : SigmaB0Form) (Γ₀ Δ₀ : List SigmaB0Form) {steps : List (AC0FregeStep n)} {i : Nat}
    (h1 : ac0FregeGet (ac0FregeRun [] steps) i = some (pwSequent n ρ Γ₀ (cond b φ ψ :: Δ₀))) :
    (AC0FregeStep.orR i (cond b 0 1) [pwTranslate n ρ φ, pwTranslate n ρ ψ]
      (Γ₀.map (pwTranslate n ρ)) (Δ₀.map (pwTranslate n ρ))).isValid [] (ac0FregeRun [] steps) = true := by
  cases b
  · dsimp only [AC0FregeStep.isValid, ac0FregeGet, pwSequent, cond] at h1 ⊢
    rw [List.map_cons] at h1
    simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil, List.getD_cons_succ,
      List.getD_cons_zero, pwTranslate_hasNoXor, h1, show (1 : Nat) < 2 by decide, decide_true, Bool.and_true]
  · dsimp only [AC0FregeStep.isValid, ac0FregeGet, pwSequent, cond] at h1 ⊢
    rw [List.map_cons] at h1
    simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil, List.getD_cons_zero,
      pwTranslate_hasNoXor, h1, show (0 : Nat) < 2 by decide, decide_true, Bool.and_true]

private theorem valid_andR_pw {n : Nat} (ρ : Nat → Nat) (φ ψ : SigmaB0Form) (Γ₀ Δ₀ : List SigmaB0Form)
    {steps : List (AC0FregeStep n)} {i₁ i₂ : Nat}
    (h1 : ac0FregeGet (ac0FregeRun [] steps) i₁ = some (pwSequent n ρ Γ₀ (φ :: Δ₀)))
    (h2 : ac0FregeGet (ac0FregeRun [] steps) i₂ = some (pwSequent n ρ Γ₀ (ψ :: Δ₀))) :
    (AC0FregeStep.andR [i₁, i₂] [pwTranslate n ρ φ, pwTranslate n ρ ψ]
      (Γ₀.map (pwTranslate n ρ)) (Δ₀.map (pwTranslate n ρ))).isValid [] (ac0FregeRun [] steps) = true := by
  dsimp only [AC0FregeStep.isValid, ac0FregeGet, pwSequent] at h1 h2 ⊢
  rw [List.map_cons] at h1 h2
  simp only [List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
    List.all_cons, List.all_nil, pwMap_hasNoXor, h1, h2, decide_true, Bool.and_true]

private theorem valid_orL_pw {n : Nat} (ρ : Nat → Nat) (φ ψ : SigmaB0Form) (Γ₀ Δ₀ : List SigmaB0Form)
    {steps : List (AC0FregeStep n)} {i₁ i₂ : Nat}
    (h1 : ac0FregeGet (ac0FregeRun [] steps) i₁ = some (pwSequent n ρ (φ :: Γ₀) Δ₀))
    (h2 : ac0FregeGet (ac0FregeRun [] steps) i₂ = some (pwSequent n ρ (ψ :: Γ₀) Δ₀)) :
    (AC0FregeStep.orL [i₁, i₂] [pwTranslate n ρ φ, pwTranslate n ρ ψ]
      (Γ₀.map (pwTranslate n ρ)) (Δ₀.map (pwTranslate n ρ))).isValid [] (ac0FregeRun [] steps) = true := by
  dsimp only [AC0FregeStep.isValid, ac0FregeGet, pwSequent] at h1 h2 ⊢
  rw [List.map_cons] at h1 h2
  simp only [List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
    List.all_cons, List.all_nil, pwMap_hasNoXor, h1, h2, decide_true, Bool.and_true]

private theorem pow_quant_step_le {B p e m maxSz : Nat} (hBpos : 0 < B)
    (hm : p * (e + 2) ≤ m) (hs : B ^ m ≤ maxSz) : (B ^ p) ^ e ≤ maxSz := by
  have hp : (B ^ p) ^ e ≤ B ^ (p * (e + 2)) := by
    rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right hBpos (Nat.mul_le_mul_left _ (by omega))
  exact Nat.le_trans hp (Nat.le_trans (Nat.pow_le_pow_right hBpos hm) hs)

private theorem bAllL_mid_depth_le {n d x b s} {φ : SigmaB0Form} {Γ₀ Δ₀ : List SigmaB0Form}
    {p₁ : V0Proof (φ.substNum x s :: Γ₀) Δ₀} (ρ : Nat → Nat)
    (hd : (V0Proof.bAllL x b s φ p₁).depthBound ≤ d) : (pwSequent n ρ (.bAll x b φ :: Γ₀) Δ₀).depth ≤ d :=
  Nat.le_trans (pwSequent_depth_le n ρ _ _) (by dsimp only [V0Proof.depthBound, listQDepth] at hd ⊢; omega)

private theorem bExR_mid_depth_le {n d x b s} {φ : SigmaB0Form} {Γ₀ Δ₀ : List SigmaB0Form}
    {p₁ : V0Proof Γ₀ (φ.substNum x s :: Δ₀)} (ρ : Nat → Nat)
    (hd : (V0Proof.bExR x b s φ p₁).depthBound ≤ d) : (pwSequent n ρ Γ₀ (.bEx x b φ :: Δ₀)).depth ≤ d :=
  Nat.le_trans (pwSequent_depth_le n ρ _ _) (by dsimp only [V0Proof.depthBound, listQDepth] at hd ⊢; omega)

private theorem pwSequent_size_le_of_exp {n B maxSz s₁ : Nat} (hB : n + 2 ≤ B) (ρ : Nat → Nat)
    (hρ : ∀ x, ρ x ≤ B) {Γ Δ : List SigmaB0Form}
    (hs : B ^ max (max (listSizeExp Γ) (listSizeExp Δ) + 3) s₁ ≤ maxSz) :
    (pwSequent n ρ Γ Δ).size ≤ maxSz :=
  let hBpos := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (Nat.le_trans (Nat.le_add_left 2 n) hB)
  Nat.le_trans (pwSequent_size_le n B hB ρ hρ Γ Δ)
    (Nat.le_trans (Nat.pow_le_pow_right hBpos (Nat.le_trans (Nat.le_succ _) (Nat.le_max_left _ _))) hs)

private def finishStructArm {n d maxSz B : Nat} (hB : n + 2 ≤ B) (ρ : Nat → Nat) (hρ : ∀ x, ρ x ≤ B)
    {Γ₁ Δ₁ Γ₂ Δ₂ : List SigmaB0Form} {e₁ d₁ s₁ : Nat}
    (hd : max (max (listQDepth Γ₂) (listQDepth Δ₂)) d₁ ≤ d)
    (hs : B ^ max (max (listSizeExp Γ₂) (listSizeExp Δ₂) + 3) s₁ ≤ maxSz)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (r1 : PWRes n d maxSz B e₁ ρ Γ₁ Δ₁ bld)
    (hL : ∀ x ∈ Γ₁.map (pwTranslate n ρ), x ∈ Γ₂.map (pwTranslate n ρ))
    (hR : ∀ y ∈ Δ₁.map (pwTranslate n ρ), y ∈ Δ₂.map (pwTranslate n ρ)) :
    PWRes n d maxSz B (e₁ + 2) ρ Γ₂ Δ₂ bld :=
  pushStructStep (Nat.le_trans (Nat.le_add_left 2 n) hB) bld ρ Γ₁ Δ₁ Γ₂ Δ₂ r1 hL hR
    (Nat.le_trans (pwSequent_depth_le n ρ _ _) (Nat.le_trans (Nat.le_max_left _ _) hd))
    (pwSequent_size_le_of_exp hB ρ hρ hs)

private def finishUnaryArm {n d maxSz B : Nat} (hB : n + 2 ≤ B) (ρ : Nat → Nat) (hρ : ∀ x, ρ x ≤ B)
    {Γ₁ Δ₁ Γ₂ Δ₂ : List SigmaB0Form} {e₁ d₁ s₁ : Nat}
    (hd : max (max (listQDepth Γ₂) (listQDepth Δ₂)) d₁ ≤ d)
    (hs : B ^ max (max (listSizeExp Γ₂) (listSizeExp Δ₂) + 3) s₁ ≤ maxSz)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (r1 : PWRes n d maxSz B e₁ ρ Γ₁ Δ₁ bld)
    (step : AC0FregeStep n) (hseq : step.sequent = pwSequent n ρ Γ₂ Δ₂)
    (hvalid : step.isValid [] (ac0FregeRun [] r1.1.1.steps) = true) :
    PWRes n d maxSz B (e₁ + 2) ρ Γ₂ Δ₂ bld :=
  pushUnaryRuleStep (Nat.le_trans (Nat.le_add_left 2 n) hB) bld ρ Γ₁ Δ₁ Γ₂ Δ₂ r1 step hseq hvalid
    (Nat.le_trans (pwSequent_depth_le n ρ _ _) (Nat.le_trans (Nat.le_max_left _ _) hd))
    (pwSequent_size_le_of_exp hB ρ hρ hs)

private def finishBinaryArm {n d maxSz B : Nat} (hB : n + 2 ≤ B) (ρ : Nat → Nat) (hρ : ∀ x, ρ x ≤ B)
    {Γ₁ Δ₁ Γ₂ Δ₂ Γ₃ Δ₃ : List SigmaB0Form} {e₁ e₂ d₁ s₁ : Nat}
    (hd : max (max (listQDepth Γ₃) (listQDepth Δ₃)) d₁ ≤ d)
    (hs : B ^ max (max (listSizeExp Γ₃) (listSizeExp Δ₃) + 3) s₁ ≤ maxSz)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz)
    (r1 : PWRes n d maxSz B e₁ ρ Γ₁ Δ₁ bld) (r2 : PWRes n d maxSz B e₂ ρ Γ₂ Δ₂ r1.1.1)
    (step : AC0FregeStep n) (hseq : step.sequent = pwSequent n ρ Γ₃ Δ₃)
    (hvalid : ac0FregeGet (ac0FregeRun [] r2.1.1.steps) r1.1.2 = some (pwSequent n ρ Γ₁ Δ₁) →
      step.isValid [] (ac0FregeRun [] r2.1.1.steps) = true) :
    PWRes n d maxSz B (max e₁ e₂ + 2) ρ Γ₃ Δ₃ bld :=
  let h1_at_2 : ac0FregeGet (ac0FregeRun [] r2.1.1.steps) r1.1.2 = some (pwSequent n ρ Γ₁ Δ₁) := by
    obtain ⟨ex2, hex2⟩ := r2.2.1; rw [hex2]; exact ac0FregeRun_mono_get _ ex2 _ _ r1.2.2.1
  pushBinaryRuleStep (Nat.le_trans (Nat.le_add_left 2 n) hB) bld ρ Γ₁ Δ₁ Γ₂ Δ₂ Γ₃ Δ₃ r1 r2 step hseq
    (hvalid h1_at_2) (Nat.le_trans (pwSequent_depth_le n ρ _ _) (Nat.le_trans (Nat.le_max_left _ _) hd))
    (pwSequent_size_le_of_exp hB ρ hρ hs)

private theorem compileV0BasicSize {n B maxSz : Nat} {Γ Δ : List SigmaB0Form}
    (hB : n + 2 ≤ B) (ρ : Nat → Nat) (hρ : ∀ x, ρ x ≤ B) (π : V0Proof Γ Δ)
    (hs : B ^ π.maxSeqExp ≤ maxSz) : (pwSequent n ρ Γ Δ).size ≤ maxSz :=
  Nat.le_trans (pwSequent_size_le n B hB ρ hρ Γ Δ)
    (maxSeqExp_seq_le (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (Nat.le_trans (Nat.le_add_left 2 n) hB)) π hs)

private def compileV0ProofAux (fuel n d maxSz : Nat) : {Γ Δ : List SigmaB0Form} → (π : V0Proof Γ Δ) →
    π.proofSize ≤ fuel →
    (B : Nat) → n + 2 ≤ B → (ρ : Nat → Nat) → (∀ x, ρ x ≤ B) →
    π.depthBound ≤ d → B ^ π.maxSeqExp ≤ maxSz →
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz) →
    PWRes n d maxSz B π.stepExp ρ Γ Δ bld :=
  match fuel with
  | 0 => fun π hfuel _ _ _ _ _ _ _ => False.elim (Nat.not_lt_of_ge hfuel π.proofSize_pos)
  | fuel + 1 => fun π hfuel B hB ρ hρ hd hs bld =>
    let hB2 : 2 ≤ B := Nat.le_trans (Nat.le_add_left 2 n) hB
    let hBpos : 0 < B := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hB2
    let go {Γ' Δ'} (p' : V0Proof Γ' Δ') (hp' : p'.proofSize ≤ fuel)
        (hd' : p'.depthBound ≤ d) (hs' : B ^ p'.maxSeqExp ≤ maxSz) cur :=
      compileV0ProofAux fuel n d maxSz p' hp' B hB ρ hρ hd' hs' cur
    let goU {Γ₁ Δ₁ Γ₂ Δ₂ : List SigmaB0Form} (p₁ : V0Proof Γ₁ Δ₁) (hp : p₁.proofSize + 1 ≤ fuel + 1)
        (hd_u : max (max (listQDepth Γ₂) (listQDepth Δ₂)) p₁.depthBound ≤ d)
        (hs_u : B ^ max (max (listSizeExp Γ₂) (listSizeExp Δ₂) + 3) p₁.maxSeqExp ≤ maxSz) :=
      go p₁ (Nat.le_of_succ_le_succ hp) (Nat.le_trans (Nat.le_max_right _ _) hd_u)
        (Nat.le_trans (Nat.pow_le_pow_right hBpos (Nat.le_max_right _ _)) hs_u) bld
    let goL {Γ₁ Δ₁ Γ₂ Δ₂ Γ₃ Δ₃ : List SigmaB0Form} (p₁ : V0Proof Γ₁ Δ₁) (p₂ : V0Proof Γ₂ Δ₂)
        (hp : p₁.proofSize + p₂.proofSize + 1 ≤ fuel + 1)
        (hd_b : max (max (listQDepth Γ₃) (listQDepth Δ₃)) (max p₁.depthBound p₂.depthBound) ≤ d)
        (hs_b : B ^ max (max (listSizeExp Γ₃) (listSizeExp Δ₃) + 3) (max p₁.maxSeqExp p₂.maxSeqExp) ≤ maxSz) :=
      go p₁ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_succ_le_succ hp))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hd_b))
        (Nat.le_trans (Nat.pow_le_pow_right hBpos (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) hs_b) bld
    let goR {Γ₁ Δ₁ Γ₂ Δ₂ Γ₃ Δ₃ : List SigmaB0Form} (p₁ : V0Proof Γ₁ Δ₁) (p₂ : V0Proof Γ₂ Δ₂)
        (hp : p₁.proofSize + p₂.proofSize + 1 ≤ fuel + 1)
        (hd_b : max (max (listQDepth Γ₃) (listQDepth Δ₃)) (max p₁.depthBound p₂.depthBound) ≤ d)
        (hs_b : B ^ max (max (listSizeExp Γ₃) (listSizeExp Δ₃) + 3) (max p₁.maxSeqExp p₂.maxSeqExp) ≤ maxSz) cur :=
      go p₂ (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_succ_le_succ hp))
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hd_b))
        (Nat.le_trans (Nat.pow_le_pow_right hBpos (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hs_b) cur
    let bsz {Γ' Δ'} (q : V0Proof Γ' Δ') (hq : B ^ q.maxSeqExp ≤ maxSz) :=
      compileV0BasicSize hB ρ hρ q hq
    let seq_hd {Γ' Δ' : List SigmaB0Form} {e₁ : Nat}
        (h : max (max (listQDepth Γ') (listQDepth Δ')) e₁ ≤ d) :=
      Nat.le_trans (pwSequent_depth_le n ρ Γ' Δ') (Nat.le_trans (Nat.le_max_left _ _) h)
    let bt {Γ' Δ' : List SigmaB0Form} (q : V0Proof Γ' Δ')
        (heq : pwSequent n ρ Γ' Δ' = ⟨[], [.const true]⟩) (hq : B ^ q.maxSeqExp ≤ maxSz) :=
      emitConstTrueBasic hB2 bld ρ Γ' Δ' heq (two_le_pow_maxSeqExp hB2 q hq)
    let mp (A : List SigmaB0Form) := A.map (pwTranslate n ρ)
    let pr (φ ψ : SigmaB0Form) := [pwTranslate n ρ φ, pwTranslate n ρ ψ]
    match π with
    | .ax φ => compileV0AxArm hB ρ hρ φ hd hs bld
    | .weakL _ p₁ =>
        finishStructArm hB ρ hρ hd hs bld (goU p₁ hfuel hd hs)
          (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ hy => hy)
    | .weakR _ p₁ =>
        finishStructArm hB ρ hρ hd hs bld (goU p₁ hfuel hd hs)
          (fun _ hx => hx) (fun _ hy => List.mem_cons_of_mem _ hy)
    | .contrL φ p₁ =>
        finishStructArm hB ρ hρ hd hs bld (goU p₁ hfuel hd hs)
          (mem_contr_map n ρ φ _) (fun _ hy => hy)
    | .contrR φ p₁ =>
        finishStructArm hB ρ hρ hd hs bld (goU p₁ hfuel hd hs)
          (fun _ hx => hx) (mem_contr_map n ρ φ _)
    | .exchL φ ψ p₁ =>
        finishStructArm hB ρ hρ hd hs bld (goU p₁ hfuel hd hs)
          (mem_exch_map n ρ _ _ φ ψ) (fun _ hy => hy)
    | .exchR φ ψ p₁ =>
        finishStructArm hB ρ hρ hd hs bld (goU p₁ hfuel hd hs)
          (fun _ hx => hx) (mem_exch_map n ρ _ _ φ ψ)
    | @V0Proof.cut Γ₀ Δ₀ φ p₁ p₂ =>
        let r1 := goL p₁ p₂ hfuel hd hs
        let r2 := goR p₁ p₂ hfuel hd hs r1.1.1
        finishBinaryArm hB ρ hρ hd hs bld r1 r2
          (.cut r1.1.2 r2.1.2 (pwTranslate n ρ φ) (mp Γ₀) (mp Δ₀))
          rfl (fun h1 => valid_cut_pw ρ φ Γ₀ Δ₀ h1 r2.2.2.1)
    | .constFalseL => emitConstFalseBasic hB2 bld ρ [.const false] [] rfl (two_le_pow_maxSeqExp hB2 .constFalseL hs)
    | .constTrueR => bt .constTrueR rfl hs
    | @V0Proof.negL Γ₀ Δ₀ φ p₁ =>
        let r1 := goU p₁ hfuel hd hs
        finishUnaryArm hB ρ hρ hd hs bld r1
          (.negL r1.1.2 (pwTranslate n ρ φ) (mp Γ₀) (mp Δ₀))
          rfl (decide_eq_true r1.2.2.1)
    | @V0Proof.negR Γ₀ Δ₀ φ p₁ =>
        let r1 := goU p₁ hfuel hd hs
        finishUnaryArm hB ρ hρ hd hs bld r1
          (.negR r1.1.2 (pwTranslate n ρ φ) (mp Γ₀) (mp Δ₀))
          rfl (decide_eq_true r1.2.2.1)
    | @V0Proof.andL₁ Γ₀ Δ₀ φ ψ p₁ =>
        let r1 := goU p₁ hfuel hd hs
        finishUnaryArm hB ρ hρ hd hs bld r1
          (.andL r1.1.2 0 (pr φ ψ) (mp Γ₀) (mp Δ₀))
          rfl (valid_andL_pw ρ true φ ψ Γ₀ Δ₀ r1.2.2.1)
    | @V0Proof.andL₂ Γ₀ Δ₀ φ ψ p₁ =>
        let r1 := goU p₁ hfuel hd hs
        finishUnaryArm hB ρ hρ hd hs bld r1
          (.andL r1.1.2 1 (pr φ ψ) (mp Γ₀) (mp Δ₀))
          rfl (valid_andL_pw ρ false φ ψ Γ₀ Δ₀ r1.2.2.1)
    | @V0Proof.andR Γ₀ Δ₀ φ ψ p₁ p₂ =>
        let r1 := goL p₁ p₂ hfuel hd hs
        let r2 := goR p₁ p₂ hfuel hd hs r1.1.1
        finishBinaryArm hB ρ hρ hd hs bld r1 r2
          (.andR [r1.1.2, r2.1.2] (pr φ ψ) (mp Γ₀) (mp Δ₀))
          rfl (fun h1 => valid_andR_pw ρ φ ψ Γ₀ Δ₀ h1 r2.2.2.1)
    | @V0Proof.orL Γ₀ Δ₀ φ ψ p₁ p₂ =>
        let r1 := goL p₁ p₂ hfuel hd hs
        let r2 := goR p₁ p₂ hfuel hd hs r1.1.1
        finishBinaryArm hB ρ hρ hd hs bld r1 r2
          (.orL [r1.1.2, r2.1.2] (pr φ ψ) (mp Γ₀) (mp Δ₀))
          rfl (fun h1 => valid_orL_pw ρ φ ψ Γ₀ Δ₀ h1 r2.2.2.1)
    | @V0Proof.orR₁ Γ₀ Δ₀ φ ψ p₁ =>
        let r1 := goU p₁ hfuel hd hs
        finishUnaryArm hB ρ hρ hd hs bld r1
          (.orR r1.1.2 0 (pr φ ψ) (mp Γ₀) (mp Δ₀))
          rfl (valid_orR_pw ρ true φ ψ Γ₀ Δ₀ r1.2.2.1)
    | @V0Proof.orR₂ Γ₀ Δ₀ φ ψ p₁ =>
        let r1 := goU p₁ hfuel hd hs
        finishUnaryArm hB ρ hρ hd hs bld r1
          (.orR r1.1.2 1 (pr φ ψ) (mp Γ₀) (mp Δ₀))
          rfl (valid_orR_pw ρ false φ ψ Γ₀ Δ₀ r1.2.2.1)
    | .bAllL x b s φ p₁ =>
        compileV0BAllLHelper hB2 ρ (seq_hd hd) (bsz (.bAllL x b s φ p₁) hs)
          (bAllL_mid_depth_le ρ hd) bld (goU p₁ hfuel hd hs)
    | .bAllR x b φ hfresh p₁ =>
        let hBB' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
        let hd1 := Nat.le_trans (Nat.le_max_right _ _) hd
        let hs1 := pow_quant_step_le hBpos (Nat.le_max_right _ _) hs
        compileV0BAllRHelper hB ρ hρ hfresh (seq_hd hd) (bsz (.bAllR x b φ hfresh p₁) hs)
          (Nat.le_trans (Nat.le_succ _) (v0Proof_maxSeqExp_ge p₁)) hs1 bld
          (fun ρ' hρ' cur => compileV0ProofAux fuel n d maxSz p₁ (Nat.le_of_succ_le_succ hfuel)
            (B ^ b.polyExp) (Nat.le_trans hB hBB') ρ' hρ' hd1 hs1 cur)
    | .bExL x b φ hfresh p₁ =>
        let hBB' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
        let hd1 := Nat.le_trans (Nat.le_max_right _ _) hd
        let hs1 := pow_quant_step_le hBpos (Nat.le_max_right _ _) hs
        compileV0BExLHelper hB ρ hρ hfresh (seq_hd hd) (bsz (.bExL x b φ hfresh p₁) hs)
          (Nat.le_trans (Nat.le_succ _) (v0Proof_maxSeqExp_ge p₁)) hs1 bld
          (fun ρ' hρ' cur => compileV0ProofAux fuel n d maxSz p₁ (Nat.le_of_succ_le_succ hfuel)
            (B ^ b.polyExp) (Nat.le_trans hB hBB') ρ' hρ' hd1 hs1 cur)
    | .bExR x b s φ p₁ =>
        compileV0BExRHelper hB2 ρ (seq_hd hd) (bsz (.bExR x b s φ p₁) hs)
          (bExR_mid_depth_le ρ hd) bld (goU p₁ hfuel hd hs)
    | .basicAddZero t =>
        bt (.basicAddZero t) (by simp only [pwSequent, pwTranslate, NumTerm.evalLen, List.map, Nat.add_zero, decide_true]) hs
    | .basicAddSucc t₁ t₂ =>
        bt (.basicAddSucc t₁ t₂) (by simp only [pwSequent, pwTranslate, NumTerm.evalLen, List.map, Nat.add_assoc, decide_true]) hs
    | .basicMulZero t =>
        bt (.basicMulZero t) (by simp only [pwSequent, pwTranslate, NumTerm.evalLen, List.map, Nat.mul_zero, decide_true]) hs
    | .basicMulSucc t₁ t₂ =>
        bt (.basicMulSucc t₁ t₂) (by simp only [pwSequent, pwTranslate, NumTerm.evalLen, List.map, Nat.mul_add, Nat.mul_one, decide_true]) hs
    | .basicLtZero t =>
        emitConstFalseBasic hB2 bld ρ [.lt t .zero] []
          (by simp only [pwSequent, pwTranslate, NumTerm.evalLen, List.map, Nat.not_lt_zero, decide_false])
          (two_le_pow_maxSeqExp hB2 (.basicLtZero t) hs)
    | .basicLtSucc t₁ t₂ => compileV0BasicLtSuccHelper hB2 bld ρ t₁ t₂ hd (pow5_le_maxSz hB2 hs)
    | .basicLeIff t₁ t₂ => compileV0BasicLeIffHelper hB2 bld ρ t₁ t₂ hd (pow5_le_maxSz hB2 hs)
    | .basicEqRefl t =>
        bt (.basicEqRefl t) (by simp only [pwSequent, pwTranslate, List.map, decide_true]) hs
    | .basicEqSymm t₁ t₂ => compileV0BasicEqSymmHelper hB2 bld ρ t₁ t₂ (bsz (.basicEqSymm t₁ t₂) hs)
    | .basicEqTrans t₁ t₂ t₃ => compileV0BasicEqTransHelper hB2 bld ρ t₁ t₂ t₃ (bsz (.basicEqTrans t₁ t₂ t₃) hs)
    | .basicMemLtLen t X => compileV0BasicMemLtLenHelper hB2 bld ρ t X (bsz (.basicMemLtLen t X) hs)
    | .basicMemCong t₁ t₂ X => compileV0BasicMemCongHelper hB2 bld ρ t₁ t₂ X (bsz (.basicMemCong t₁ t₂ X) hs)
    | @V0Proof.basicArith Γ₀ Δ₀ hatoms hvalid =>
        compileV0BasicArithHelper hB2 bld ρ Γ₀ Δ₀ hatoms hvalid (bsz (.basicArith hatoms hvalid) hs)
    | .ind x t φ hfresh π₀ πs =>
        let hBB' := Nat.le_self_pow (Nat.ne_of_gt t.polyExp_pos) B
        let r0 := go π₀ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_succ_le_succ hfuel))
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hd))
          (Nat.le_trans (Nat.pow_le_pow_right hBpos (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) hs) bld
        let hds := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hd)
        let hss := pow_quant_step_le hBpos (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hs
        compileV0IndHelper hB ρ hρ hfresh bld r0
          (fun ρ' hρ' cur => compileV0ProofAux fuel n d maxSz πs
            (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_succ_le_succ hfuel))
            (B ^ t.polyExp) (Nat.le_trans hB hBB') ρ' hρ' hds hss cur)

/-- Recursive Paris–Wilkie (`1985`) proof compiler translating any `π : V0Proof Γ Δ` into an
explicit constant-depth, polynomial-size, XOR-free `AC0FregeBuilder` derivation of
`pwSequent n ρ Γ Δ`. -/
def compileV0Proof {Γ Δ : List SigmaB0Form} (π : V0Proof Γ Δ)
    (n d maxSz B : Nat) (hB : n + 2 ≤ B) (ρ : Nat → Nat) (hρ : ∀ x, ρ x ≤ B)
    (hd : π.depthBound ≤ d) (hs : B ^ π.maxSeqExp ≤ maxSz)
    (bld : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz) :
    { p : AC0FregeBuilder ([] : PigeonholeTreeResolution.CNF n) d maxSz × Nat //
      (∃ ex, p.1.steps = bld.steps ++ ex) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (pwSequent n ρ Γ Δ) ∧
      p.1.steps.length ≤ bld.steps.length + B ^ π.stepExp } :=
  compileV0ProofAux π.proofSize n d maxSz π (Nat.le_refl _) B hB ρ hρ hd hs bld

/-- **Paris–Wilkie (`1985`) Proof Translation Theorem (`V⁰` → Constant-Depth Polynomial `AC⁰`-Frege):**
Every `π : V0Proof Γ Δ` compiles into constants `d` and `k` (depending solely on `π`) such that for
every input length `n`, there exists a concrete XOR-free `AC0FregeDerivation [] d (pwSequent n (fun _ => 0) Γ Δ)`
of symbol size at most `(n + 2) ^ k`. -/
theorem paris_wilkie_v0_proof_to_ac0_frege {Γ Δ : List SigmaB0Form} (π : V0Proof Γ Δ) :
    ∃ d k : Nat, ∀ n : Nat,
      ∃ D : AC0FregeDerivation ([] : PigeonholeTreeResolution.CNF n) d
          (pwSequent n (fun _ => 0) Γ Δ),
        D.symbolSize ≤ (n + 2) ^ k := by
  let d := max π.depthBound (max (listQDepth Γ) (listQDepth Δ))
  let k := π.stepExp + π.maxSeqExp + 3
  refine ⟨d, k, fun n => ?_⟩
  let B := n + 2
  have hB2 : 2 ≤ B := by dsimp only [B]; omega
  have hBpos : 0 < B := by omega
  let maxSz := B ^ (max π.maxSeqExp (max (listSizeExp Γ) (listSizeExp Δ) + 2))
  have hs_le : B ^ π.maxSeqExp ≤ maxSz :=
    Nat.pow_le_pow_right hBpos (Nat.le_max_left _ _)
  let b0 := AC0FregeBuilder.empty ([] : PigeonholeTreeResolution.CNF n) d maxSz
  let r := compileV0Proof π n d maxSz B (Nat.le_refl B) (fun _ => 0) (fun _ => Nat.zero_le B)
    (Nat.le_max_left _ _) hs_le b0
  have hd_fin : (pwSequent n (fun _ => 0) Γ Δ).depth ≤ d :=
    Nat.le_trans (pwSequent_depth_le n (fun _ => 0) Γ Δ) (Nat.le_max_right _ _)
  have hs_fin : (pwSequent n (fun _ => 0) Γ Δ).size ≤ maxSz :=
    Nat.le_trans (pwSequent_size_le n B (Nat.le_refl B) (fun _ => 0) (fun _ => Nat.zero_le B) Γ Δ)
      (Nat.pow_le_pow_right hBpos (Nat.le_max_right _ _))
  have hv_fin := pwSequent_struct_helper r.1.1 r.1.2 _ _ _ _ r.2.2.1
    (fun x hx => hx) (fun y hy => hy) (pwMap_hasNoXor n _ _) (pwMap_hasNoXor n _ _)
  let rfin := r.1.1.push (.struct r.1.2 _ _) hv_fin hd_fin hs_fin
  have hne : rfin.1.1.steps ≠ [] := by
    rw [rfin.2.1]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : ac0FregeGet (ac0FregeRun [] rfin.1.1.steps) (rfin.1.1.steps.length - 1) =
      some (pwSequent n (fun _ => 0) Γ Δ) := by
    have hidx : rfin.1.1.steps.length - 1 = rfin.1.2 := by
      rw [rfin.2.1, rfin.2.2.1, List.length_append, List.length_singleton]; omega
    rw [hidx]; exact rfin.2.2.2
  let D := rfin.1.1.toDerivation hne hlast
  refine ⟨D, ?_⟩
  have hsz := rfin.1.1.toDerivation_symbolSize_le hne hlast
  have hlen : rfin.1.1.steps.length ≤ B ^ π.stepExp + 1 := by
    have h1 := r.2.2.2
    rw [rfin.2.1, List.length_append, List.length_singleton]
    dsimp only [b0, AC0FregeBuilder.empty, List.length_nil] at h1
    omega
  have hmeq : max π.maxSeqExp (max (listSizeExp Γ) (listSizeExp Δ) + 2) = π.maxSeqExp := by
    have : max (listSizeExp Γ) (listSizeExp Δ) + 3 ≤ π.maxSeqExp := by
      cases π <;> simp only [V0Proof.maxSeqExp] <;> omega
    omega
  have hmaxSz : maxSz = B ^ π.maxSeqExp := by dsimp only [maxSz]; rw [hmeq]
  have hpos1 : 1 ≤ B ^ π.stepExp := Nat.pow_pos hBpos
  have hpos2 : 1 ≤ B ^ π.maxSeqExp := Nat.pow_pos hBpos
  have h8 : 8 ≤ B ^ 3 := by
    calc 8 = 2 ^ 3 := rfl
      _ ≤ B ^ 3 := Nat.pow_le_pow_left hB2 3
  have hbound : (B ^ π.stepExp + 1) * B ^ π.maxSeqExp + 1 ≤ B ^ k := by
    have h1 : (B ^ π.stepExp + 1) * B ^ π.maxSeqExp + 1 ≤
        3 * (B ^ π.stepExp * B ^ π.maxSeqExp) := by
      rw [Nat.add_mul, Nat.one_mul]
      have : B ^ π.maxSeqExp ≤ B ^ π.stepExp * B ^ π.maxSeqExp :=
        Nat.le_mul_of_pos_left _ hpos1
      have : 1 ≤ B ^ π.stepExp * B ^ π.maxSeqExp := Nat.mul_pos hpos1 hpos2
      omega
    calc (B ^ π.stepExp + 1) * B ^ π.maxSeqExp + 1
          ≤ 3 * (B ^ π.stepExp * B ^ π.maxSeqExp) := h1
      _ ≤ B ^ 3 * (B ^ π.stepExp * B ^ π.maxSeqExp) := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ (π.stepExp + π.maxSeqExp + 3) := by
            rw [← Nat.pow_add, Nat.mul_comm, ← Nat.pow_add]
  have hsz' : D.symbolSize ≤ rfin.1.1.steps.length * B ^ π.maxSeqExp + 1 := by
    simpa only [maxSz, hmeq] using hsz
  exact Nat.le_trans hsz' (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1) hbound)

/-! ## Section 6: `AC⁰`-Frege Lower Bounds Imply `V⁰` Unprovability -/

/-- Lift a validity-preserving `AC0FregeStep n` trace from empty CNF `[]` to any `cnf : CNF n`. -/
private theorem ac0FregeStepsValid_nil_to_cnf {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) :
    ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
      ac0FregeStepsValid [] prev steps = true →
      ac0FregeStepsValid cnf prev steps = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, ac0FregeStepsValid_nil_to_cnf cnf ss (prev ++ [s.sequent]) hv.2⟩
      cases s with
      | hyp c => simp [AC0FregeStep.isValid] at hv
      | ax _ | constFalseL | constTrueR | struct _ _ _ | cut _ _ _ _ _ | negL _ _ _ _
      | negR _ _ _ _ | andL _ _ _ _ _ | andR _ _ _ _ | orL _ _ _ _ | orR _ _ _ _ _ =>
          exact hv.1

/-- **Consequence 1 (Tautology Unprovability Transfer):**
If a `Σ^B_0` formula `φ` has no constant-depth, polynomial-size `AC⁰`-Frege derivations of
`[] ⇒ [⟦φ⟧_n]`, then `V⁰` cannot prove `[] ⇒ [φ]`. -/
theorem ac0_frege_superpoly_lb_implies_v0_unprovable (φ : SigmaB0Form)
    (hlb : ∀ d k : Nat, ∃ n : Nat,
      ∀ D : AC0FregeDerivation ([] : PigeonholeTreeResolution.CNF n) d
          ⟨[], [pwTranslate n (fun _ => 0) φ]⟩,
        (n + 2) ^ k < D.symbolSize) :
    IsEmpty (V0Proof [] [φ]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨d, k, hD⟩ := paris_wilkie_v0_proof_to_ac0_frege π
  obtain ⟨n, hgt⟩ := hlb d k
  obtain ⟨D, hle⟩ := hD n
  exact Nat.not_lt_of_ge hle (hgt D)

/-- **Consequence 2 (CNF Refutation Unprovability Transfer):**
Suppose a `Σ^B_0` formula `Φ` is implied by `cnf n` in constant-depth polynomial-size `AC⁰`-Frege
(`AC0FregeDerivation (cnf n) d₀ ⟨[], [⟦Φ⟧_n]⟩`), and `ac0PKFregeSystem` has no polynomial-size
constant-depth refutations of `cnf`. Then `V⁰` cannot refute `Φ` (`IsEmpty (V0Proof [Φ] [])`). -/
theorem ac0_frege_cnf_superpoly_lb_implies_v0_unprovable
    (cnf : (n : Nat) → PigeonholeTreeResolution.CNF n) (Φ : SigmaB0Form)
    (d₀ k₀ : Nat)
    (hBridge : ∀ n : Nat,
      ∃ D₀ : AC0FregeDerivation (cnf n) d₀ ⟨[], [pwTranslate n (fun _ => 0) Φ]⟩,
        D₀.symbolSize ≤ (n + 2) ^ k₀)
    (hlb : ∀ d k : Nat, ∃ n : Nat,
      ∀ R : (ac0PKFregeSystem d).Proof (cnf n), (n + 2) ^ k < (ac0PKFregeSystem d).size R) :
    IsEmpty (V0Proof [Φ] []) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨d₁, k₁, hD₁⟩ := paris_wilkie_v0_proof_to_ac0_frege π
  let d := max d₀ d₁
  let k := max k₀ k₁ + 2
  obtain ⟨n, hgt⟩ := hlb d k
  obtain ⟨D₀, hle₀⟩ := hBridge n
  obtain ⟨D₁, hle₁⟩ := hD₁ n
  let shiftStep : Nat → AC0FregeStep n → AC0FregeStep n := fun off s =>
    match s with
    | .ax ψ => .ax ψ
    | .hyp c => .hyp c
    | .constFalseL => .constFalseL
    | .constTrueR => .constTrueR
    | .struct i Γ' Δ' => .struct (i + off) Γ' Δ'
    | .cut i j ψ Γ Δ => .cut (i + off) (j + off) ψ Γ Δ
    | .negL i ψ Γ Δ => .negL (i + off) ψ Γ Δ
    | .negR i ψ Γ Δ => .negR (i + off) ψ Γ Δ
    | .andL i idx fs Γ Δ => .andL (i + off) idx fs Γ Δ
    | .andR idxs fs Γ Δ => .andR (idxs.map (· + off)) fs Γ Δ
    | .orL idxs fs Γ Δ => .orL (idxs.map (· + off)) fs Γ Δ
    | .orR i idx fs Γ Δ => .orR (i + off) idx fs Γ Δ
  have hshift_valid : ∀ (steps : List (AC0FregeStep n)) (off : Nat)
      (base prev : List (AC0Sequent n)), base.length = off →
        ac0FregeRun (base ++ prev) (steps.map (shiftStep off)) = base ++ ac0FregeRun prev steps ∧
        (ac0FregeStepsValid (cnf n) prev steps = true →
          ac0FregeStepsValid (cnf n) (base ++ prev) (steps.map (shiftStep off)) = true) := by
    intro steps off
    induction steps with
    | nil => intro base prev _; exact ⟨rfl, fun _ => rfl⟩
    | cons s ss ih =>
        intro base prev hblen
        have hseq : (shiftStep off s).sequent = s.sequent := by cases s <;> rfl
        have hget : ∀ idx : Nat, ac0FregeGet (base ++ prev) (idx + off) = prev[idx]? := fun idx => by
          dsimp only [ac0FregeGet]
          rw [List.getElem?_append_right (by omega), hblen, Nat.add_sub_cancel]
        have hrec := ih base (prev ++ [s.sequent]) hblen
        rw [List.map_cons, ac0FregeRun, ac0FregeRun, hseq, List.append_assoc]
        refine ⟨hrec.1, fun hv => ?_⟩
        simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv ⊢
        refine ⟨?_, by rw [hseq, List.append_assoc]; exact hrec.2 hv.2⟩
        cases s with
        | ax _ | hyp _ | constFalseL | constTrueR => exact hv.1
        | struct i _ _ | negL i _ _ _ | negR i _ _ _ | andL i _ _ _ _ | orR i _ _ _ _ =>
            dsimp only [shiftStep, AC0FregeStep.isValid] at hv ⊢
            dsimp only [ac0FregeGet] at hget
            rw [hget i]; exact hv.1
        | cut i j _ _ _ =>
            dsimp only [shiftStep, AC0FregeStep.isValid] at hv ⊢
            dsimp only [ac0FregeGet] at hget
            rw [hget i, hget j]; exact hv.1
        | andR idxs fs Γ Δ | orL idxs fs Γ Δ =>
            dsimp only [shiftStep, AC0FregeStep.isValid] at hv ⊢
            dsimp only [ac0FregeGet] at hget
            simp only [Bool.and_eq_true, List.length_map, List.all_eq_true] at hv ⊢
            refine ⟨hv.1.1, fun p hp => ?_⟩
            obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hp
            simp only [List.length_zip, List.length_map] at hm
            have hmem : (idxs[m]'(by omega), fs[m]'(by omega)) ∈ idxs.zip fs := by
              rw [List.mem_iff_getElem]; exact ⟨m, by simp [hm], by simp⟩
            have horig := hv.1.2 _ hmem
            simp only [List.getElem_zip, List.getElem_map] at horig ⊢
            rw [hget]; exact horig
  let off := D₀.steps.length
  have hsh := hshift_valid D₁.steps off (ac0FregeRun [] D₀.steps) []
    (by rw [ac0FregeRun_length, List.length_nil, Nat.zero_add])
  rw [List.append_nil] at hsh
  let i0 := D₀.steps.length - 1
  let i1 := off + (D₁.steps.length - 1)
  let cutStep : AC0FregeStep n := .cut i0 i1 (pwTranslate n (fun _ => 0) Φ) [] []
  let combSteps := D₀.steps ++ D₁.steps.map (shiftStep off) ++ [cutStep]
  have hrun_comb : ac0FregeRun [] combSteps =
      ac0FregeRun [] D₀.steps ++ ac0FregeRun [] D₁.steps ++ [⟨[], []⟩] := by
    dsimp only [combSteps]
    rw [ac0FregeRun_append, ac0FregeRun_append, hsh.1, ac0FregeRun, ac0FregeRun]; rfl
  have hval_D1_cnf : ac0FregeStepsValid (cnf n) [] D₁.steps = true :=
    ac0FregeStepsValid_nil_to_cnf (cnf n) D₁.steps [] D₁.valid
  have hpos0 : 0 < D₀.steps.length := List.length_pos_of_ne_nil D₀.nonempty
  have hpos1 : 0 < D₁.steps.length := List.length_pos_of_ne_nil D₁.nonempty
  have hget0 : ac0FregeGet (ac0FregeRun [] D₀.steps ++ ac0FregeRun [] D₁.steps) i0 =
      some ⟨[], [pwTranslate n (fun _ => 0) Φ]⟩ := by
    dsimp only [ac0FregeGet]
    have hlt : i0 < (ac0FregeRun [] D₀.steps).length := by
      rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]; omega
    rw [List.getElem?_append_left hlt]
    have hl := D₀.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hl
    rw [List.getElem?_eq_getElem hlt, hl]
  have hget1 : ac0FregeGet (ac0FregeRun [] D₀.steps ++ ac0FregeRun [] D₁.steps) i1 =
      some ⟨[pwTranslate n (fun _ => 0) Φ], []⟩ := by
    dsimp only [ac0FregeGet]
    have hlen0 : (ac0FregeRun [] D₀.steps).length = off := by
      rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
    have hlt1 : D₁.steps.length - 1 < (ac0FregeRun [] D₁.steps).length := by
      rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]; omega
    have hle_off : (ac0FregeRun [] D₀.steps).length ≤ i1 := by dsimp only [i1]; omega
    rw [List.getElem?_append_right hle_off, hlen0]
    have hsub : i1 - off = D₁.steps.length - 1 := by dsimp only [i1]; omega
    rw [hsub]
    have hl := D₁.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some] at hl
    rw [List.getElem?_eq_getElem hlt1, hl]; rfl
  have hcomb_val : ac0FregeStepsValid (cnf n) [] combSteps = true := by
    dsimp only [combSteps]
    rw [ac0FregeStepsValid_append, ac0FregeStepsValid_append, D₀.valid, hsh.2 hval_D1_cnf,
      Bool.true_and, Bool.true_and, ac0FregeRun_append, hsh.1]
    dsimp only [ac0FregeStepsValid, cutStep, AC0FregeStep.isValid]
    dsimp only [ac0FregeGet] at hget0 hget1
    simp only [hget0, hget1, decide_true, Bool.and_true]
  have hdepth_fold : ∀ (l : List (AC0Sequent n)) (a₁ a₂ : Nat),
      l.foldl (fun a S => max a S.depth) (max a₁ a₂) =
        max a₁ (l.foldl (fun a S => max a S.depth) a₂) := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons _ _ ih => intro _ _; simp only [List.foldl_cons, Nat.max_assoc, ih]
  have hcomb_depth : (ac0FregeRun [] combSteps).foldl (fun acc S => max acc S.depth) 0 ≤ d := by
    rw [hrun_comb, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h0 : (ac0FregeRun [] D₀.steps).foldl (fun acc S => max acc S.depth) 0 ≤ d₀ := D₀.depth_le
    have h1 : (ac0FregeRun [] D₁.steps).foldl (fun acc S => max acc S.depth) 0 ≤ d₁ := D₁.depth_le
    have hf := hdepth_fold (ac0FregeRun [] D₁.steps)
      ((ac0FregeRun [] D₀.steps).foldl (fun acc S => max acc S.depth) 0) 0
    rw [Nat.max_zero] at hf; rw [hf]
    dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, d] at *
    omega
  have hcomb_nox : (ac0FregeRun [] combSteps).all AC0Sequent.hasNoXor = true := by
    rw [hrun_comb, List.all_append, List.all_append, D₀.no_xor, D₁.no_xor]; rfl
  let R : AC0FregeRefutation (cnf n) d :=
    { steps := combSteps
      valid := hcomb_val
      nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      last_eq := by
        rw [hrun_comb, List.getD_eq_getElem?_getD]
        have hlen : (ac0FregeRun [] D₀.steps ++ ac0FregeRun [] D₁.steps).length =
            combSteps.length - 1 := by
          dsimp only [combSteps]
          rw [List.length_append, List.length_append, List.length_append, List.length_map,
            List.length_singleton, ac0FregeRun_length, ac0FregeRun_length, List.length_nil]
          omega
        rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero]; rfl
      depth_le := hcomb_depth
      no_xor := hcomb_nox }
  have hR_sz : R.symbolSize ≤ (n + 2) ^ k := by
    have hsum_add : ∀ (l : List (AC0Sequent n)) (acc : Nat),
        l.foldl (fun a S => a + S.size) acc = acc + l.foldl (fun a S => a + S.size) 0 := by
      intro l; induction l with
      | nil => intro acc; rw [List.foldl_nil, List.foldl_nil, Nat.add_zero]
      | cons S ss ih =>
          intro acc
          simp only [List.foldl_cons, Nat.zero_add]
          rw [ih (acc + S.size), ih S.size, Nat.add_assoc]
    dsimp only [AC0FregeDerivation.symbolSize, R]
    rw [hrun_comb, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      hsum_add (ac0FregeRun [] D₁.steps)]
    dsimp only [AC0FregeDerivation.symbolSize] at hle₀ hle₁
    have hB2 : 2 ≤ n + 2 := by omega
    have hsum := pow_add_le_pow_succ_pw (B := n + 2) (e₁ := k₀) (e₂ := k₁) hB2
    have hplus : (n + 2) ^ (max k₀ k₁ + 1) + 1 ≤ (n + 2) ^ k := by
      have hp : 1 ≤ (n + 2) ^ (max k₀ k₁ + 1) := Nat.pow_pos (by omega)
      calc (n + 2) ^ (max k₀ k₁ + 1) + 1
            ≤ 2 * (n + 2) ^ (max k₀ k₁ + 1) := by omega
        _ ≤ (n + 2) * (n + 2) ^ (max k₀ k₁ + 1) := Nat.mul_le_mul_right _ hB2
        _ = (n + 2) ^ k := by dsimp only [k]; rw [Nat.mul_comm, ← Nat.pow_succ]
    have h0sz : (AC0Sequent.mk ([] : List (AC02Formula n)) []).size = 1 := rfl
    rw [h0sz]
    omega
  exact Nat.not_lt_of_ge hR_sz (hgt R)

/-! ## Section 7: `V⁰` `Σ^B_1` Witnessing in `AC⁰` & Unconditional Independence of Parity Comprehension -/

/-- `Σ^B_1` formulas of `V⁰`: either a `Σ^B_0` formula (`s0`) or an existential string formula
`∃Y` of length `lenTerm` over a `Σ^B_0` matrix (`bExStr`). -/
inductive SigmaB1Form where
  | s0 (φ : SigmaB0Form)
  | bExStr (Y : Nat) (lenTerm : NumTerm) (φ : SigmaB0Form)
  deriving DecidableEq, Repr

/-- Decidable check for whether string variable `Z` occurs anywhere in a `SigmaB1Form`. -/
def SigmaB1Form.hasStrVar (Z : Nat) : SigmaB1Form → Bool
  | .s0 φ => φ.hasStrVar Z
  | .bExStr Y t φ => decide (Y = Z) || t.hasStrVar Z || φ.hasStrVar Z

/-- Two-sorted `V⁰` `Σ^B_1` sequent calculus (`V0SigmaB1Proof L Γ Δ`), extending `V0Proof`
(`2-BASIC` + `Σ^B_0`-`IND`) with `Σ^B_0`-Comprehension (`comp`), existential string introduction
(`exStrR`), and `Σ^B_1`-cut / elimination (`cutSigmaB1`) tracking declared string lengths `L`. -/
inductive V0SigmaB1Proof :
    List (Nat × NumTerm) → List SigmaB0Form → List SigmaB1Form → Type where
  | ofV0 {L : List (Nat × NumTerm)} {Γ Δ : List SigmaB0Form} :
      V0Proof Γ Δ → V0SigmaB1Proof L Γ (Δ.map .s0)
  | weakL {L Γ Δ} (φ : SigmaB0Form) :
      V0SigmaB1Proof L Γ Δ → V0SigmaB1Proof L (φ :: Γ) Δ
  | weakR {L Γ Δ} (δ : SigmaB1Form) :
      V0SigmaB1Proof L Γ Δ → V0SigmaB1Proof L Γ (δ :: Δ)
  | contrL {L Γ Δ} (φ : SigmaB0Form) :
      V0SigmaB1Proof L (φ :: φ :: Γ) Δ → V0SigmaB1Proof L (φ :: Γ) Δ
  | contrR {L Γ Δ} (δ : SigmaB1Form) :
      V0SigmaB1Proof L Γ (δ :: δ :: Δ) → V0SigmaB1Proof L Γ (δ :: Δ)
  | exchL {L Γ₁ Γ₂ Δ} (φ ψ : SigmaB0Form) :
      V0SigmaB1Proof L (Γ₁ ++ φ :: ψ :: Γ₂) Δ → V0SigmaB1Proof L (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {L Γ Δ₁ Δ₂} (δ₁ δ₂ : SigmaB1Form) :
      V0SigmaB1Proof L Γ (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) → V0SigmaB1Proof L Γ (Δ₁ ++ δ₂ :: δ₁ :: Δ₂)
  | comp (L : List (Nat × NumTerm)) (Y i : Nat) (t : NumTerm) (θ : SigmaB0Form)
      (htY : t.hasStrVar Y = false) (hθY : θ.hasStrVar Y = false) (hi : t.maxVar < i) :
      V0SigmaB1Proof L [] [.bExStr Y t (.bAll i t (.iff (.mem (.var i) Y) θ))]
  | exStrR {L Γ Δ} (Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form) :
      V0SigmaB1Proof L Γ (.s0 (φ.substStr Y F) :: Δ) →
      V0SigmaB1Proof L Γ (.bExStr Y F.lenTerm φ :: Δ)
  | cutSigmaB0 {L Γ Δ} (φ : SigmaB0Form) :
      V0SigmaB1Proof L Γ (.s0 φ :: Δ) →
      V0SigmaB1Proof L (φ :: Γ) Δ →
      V0SigmaB1Proof L Γ Δ
  | cutSigmaB1 {L Γ Δ} (Y : Nat) (t : NumTerm) (ψ : SigmaB0Form)
      (htY : t.hasStrVar Y = false)
      (hLY : ∀ p ∈ L, p.1 ≠ Y ∧ p.2.hasStrVar Y = false)
      (hΓY : ∀ γ ∈ Γ, γ.hasStrVar Y = false)
      (hΔY : ∀ δ ∈ Δ, δ.hasStrVar Y = false) :
      V0SigmaB1Proof L Γ (.bExStr Y t ψ :: Δ) →
      V0SigmaB1Proof ((Y, t) :: L) (ψ :: Γ) Δ →
      V0SigmaB1Proof L Γ Δ

/-- Tuple of `Σ^B_0`-definable string witnesses matching each existential formula in `Δ`. -/
def WitnessList : List SigmaB1Form → Type
  | [] => PUnit
  | .s0 _ :: Δ => WitnessList Δ
  | .bExStr _ t _ :: Δ => { F : SigmaB0StrDef // F.lenTerm = t } × WitnessList Δ

/-- Semantic satisfaction of a witnessed `Σ^B_1` succedent `Δ` under `(ρ, σ)` and `W`. -/
def satWitnessed (ρ : Nat → Nat) (σ : Nat → Word) : (Δ : List SigmaB1Form) → WitnessList Δ → Prop
  | [], _ => False
  | .s0 φ :: Δ, W => satSigmaB0 ρ σ φ = true ∨ satWitnessed ρ σ Δ W
  | .bExStr Y _ φ :: Δ, (F, W) =>
      satSigmaB0 ρ (updateEnv σ Y (F.1.eval ρ σ)) φ = true ∨ satWitnessed ρ σ Δ W

/-- Default trivial witness tuple for weakening a `Σ^B_1` succedent. -/
def defaultWitness (t : NumTerm) : { F : SigmaB0StrDef // F.lenTerm = t } :=
  ⟨{ lenTerm := t, bitVar := 0, bitForm := .const false }, rfl⟩

/-- Pointwise conditional combination of two witness tuples over `Δ` guided by `cond : SigmaB0Form`. -/
def WitnessList.ite (cond : SigmaB0Form) : (Δ : List SigmaB1Form) →
    WitnessList Δ → WitnessList Δ → WitnessList Δ
  | [], _, _ => PUnit.unit
  | .s0 _ :: Δ, W₁, W₂ => WitnessList.ite cond Δ W₁ W₂
  | .bExStr _ _ _ :: Δ, (F₁, W₁), (F₂, W₂) =>
      (⟨SigmaB0StrDef.ite cond F₁.1 F₂.1, F₁.2⟩, WitnessList.ite cond Δ W₁ W₂)

private theorem satWitnessed_ite (cond : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB1Form) (W₁ W₂ : WitnessList Δ),
      (satSigmaB0 ρ σ cond = true → satWitnessed ρ σ Δ W₁) →
      (satSigmaB0 ρ σ cond = false → satWitnessed ρ σ Δ W₂) →
      satWitnessed ρ σ Δ (WitnessList.ite cond Δ W₁ W₂)
  | [], _, _, h1, h2 => by cases hc : satSigmaB0 ρ σ cond with | true => exact h1 hc | false => exact h2 hc
  | .s0 φ :: Δ, W₁, W₂, h1, h2 => by
      cases hc : satSigmaB0 ρ σ cond with
      | true =>
          rcases h1 hc with hφ | hr
          · exact Or.inl hφ
          · exact Or.inr (satWitnessed_ite cond ρ σ Δ W₁ W₂ (fun _ => hr) (fun hf => by rw [hc] at hf; cases hf))
      | false =>
          rcases h2 hc with hφ | hr
          · exact Or.inl hφ
          · exact Or.inr (satWitnessed_ite cond ρ σ Δ W₁ W₂ (fun ht => by rw [hc] at ht; cases ht) (fun _ => hr))
  | .bExStr Y t φ :: Δ, (F₁, W₁), (F₂, W₂), h1, h2 => by
      cases hc : satSigmaB0 ρ σ cond with
      | true =>
          rcases h1 hc with hφ | hr
          · left
            dsimp only [WitnessList.ite]
            rw [SigmaB0StrDef.eval_ite cond F₁.1 F₂.1 (F₁.2.trans F₂.2.symm), hc]
            simp only [↓reduceIte]; exact hφ
          · exact Or.inr (satWitnessed_ite cond ρ σ Δ W₁ W₂ (fun _ => hr) (fun hf => by rw [hc] at hf; cases hf))
      | false =>
          rcases h2 hc with hφ | hr
          · left
            dsimp only [WitnessList.ite]
            rw [SigmaB0StrDef.eval_ite cond F₁.1 F₂.1 (F₁.2.trans F₂.2.symm), hc]
            simp only [Bool.false_eq_true, ↓reduceIte]; exact hφ
          · exact Or.inr (satWitnessed_ite cond ρ σ Δ W₁ W₂ (fun ht => by rw [hc] at ht; cases ht) (fun _ => hr))

/-- Substitute `G` for unused string variable `Y` throughout a `WitnessList Δ`. -/
def WitnessList.substStr (Y : Nat) (G : SigmaB0StrDef) :
    (Δ : List SigmaB1Form) → (∀ δ ∈ Δ, δ.hasStrVar Y = false) → WitnessList Δ → WitnessList Δ
  | [], _, _ => PUnit.unit
  | .s0 _ :: Δ, hΔ, W =>
      WitnessList.substStr Y G Δ (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)) W
  | .bExStr Z t φ :: Δ, hΔ, (F, W) =>
      let h0 := hΔ (.bExStr Z t φ) List.mem_cons_self
      let htY : t.hasStrVar Y = false := by
        simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff] at h0; exact h0.1.2
      (⟨F.1.substStr Y G, by
        dsimp only [SigmaB0StrDef.substStr]
        rw [F.2, NumTerm.substStrLen_unused Y G.lenTerm t htY]⟩,
        WitnessList.substStr Y G Δ (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)) W)

private theorem satWitnessed_substStr (Y : Nat) (G : SigmaB0StrDef) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB1Form) (hΔ : ∀ δ ∈ Δ, δ.hasStrVar Y = false) (W : WitnessList Δ),
      satWitnessed ρ (updateEnv σ Y (G.eval ρ σ)) Δ W →
      satWitnessed ρ σ Δ (WitnessList.substStr Y G Δ hΔ W)
  | [], _, _, h => h
  | .s0 φ :: Δ, hΔ, W, h => by
      rcases h with hφ | hr
      · left
        have h0 : φ.hasStrVar Y = false := hΔ (.s0 φ) List.mem_cons_self
        rwa [satSigmaB0_updateStr_unused Y (G.eval ρ σ) σ φ ρ h0] at hφ
      · exact Or.inr (satWitnessed_substStr Y G ρ σ Δ (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)) W hr)
  | .bExStr Z t φ :: Δ, hΔ, (F, W), h => by
      rcases h with hφ | hr
      · left
        have h0 := hΔ (.bExStr Z t φ) List.mem_cons_self
        simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff] at h0
        have hZY : Z ≠ Y := of_decide_eq_false h0.1.1
        have hφY : φ.hasStrVar Y = false := h0.2
        dsimp only [WitnessList.substStr]
        rw [SigmaB0StrDef.eval_substStr]
        have hcomm : updateEnv (updateEnv σ Y (G.eval ρ σ)) Z (F.1.eval ρ (updateEnv σ Y (G.eval ρ σ))) =
            updateEnv (updateEnv σ Z (F.1.eval ρ (updateEnv σ Y (G.eval ρ σ)))) Y (G.eval ρ σ) := by
          funext U
          by_cases hUZ : U = Z
          · subst hUZ; rw [updateEnv_same, updateEnv_ne _ _ hZY, updateEnv_same]
          · by_cases hUY : U = Y
            · subst hUY; rw [updateEnv_ne _ _ hUZ, updateEnv_same, updateEnv_same]
            · rw [updateEnv_ne _ _ hUZ, updateEnv_ne _ _ hUY, updateEnv_ne _ _ hUY,
                updateEnv_ne _ _ hUZ]
        rw [hcomm, satSigmaB0_updateStr_unused Y (G.eval ρ σ) _ φ ρ hφY] at hφ
        exact hφ
      · exact Or.inr (satWitnessed_substStr Y G ρ σ Δ (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)) W hr)

private def WitnessList.append {Δ₂ : List SigmaB1Form} :
    (Δ₁ : List SigmaB1Form) → WitnessList Δ₁ → WitnessList Δ₂ → WitnessList (Δ₁ ++ Δ₂)
  | [], _, W₂ => W₂
  | .s0 _ :: Δ₁, W₁, W₂ => WitnessList.append Δ₁ W₁ W₂
  | .bExStr _ _ _ :: Δ₁, (F, W₁), W₂ => (F, WitnessList.append Δ₁ W₁ W₂)

private def WitnessList.split {Δ₂ : List SigmaB1Form} :
    (Δ₁ : List SigmaB1Form) → WitnessList (Δ₁ ++ Δ₂) → WitnessList Δ₁ × WitnessList Δ₂
  | [], W => (PUnit.unit, W)
  | .s0 _ :: Δ₁, W => WitnessList.split Δ₁ W
  | .bExStr _ _ _ :: Δ₁, (F, W) =>
      let p := WitnessList.split Δ₁ W
      ((F, p.1), p.2)

private theorem satWitnessed_split (Δ₁ Δ₂ : List SigmaB1Form) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (W : WitnessList (Δ₁ ++ Δ₂)),
      satWitnessed ρ σ (Δ₁ ++ Δ₂) W →
      satWitnessed ρ σ Δ₁ (WitnessList.split Δ₁ W).1 ∨ satWitnessed ρ σ Δ₂ (WitnessList.split Δ₁ W).2 := by
  induction Δ₁ with
  | nil => intro W h; exact Or.inr h
  | cons δ Δ₁ ih =>
      cases δ with
      | s0 φ =>
          intro W h
          rcases h with hφ | hr
          · exact Or.inl (Or.inl hφ)
          · rcases ih W hr with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2
      | bExStr Y t φ =>
          intro ⟨F, W⟩ h
          rcases h with hφ | hr
          · exact Or.inl (Or.inl hφ)
          · rcases ih W hr with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2

private theorem satWitnessed_append (Δ₁ Δ₂ : List SigmaB1Form) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (W₁ : WitnessList Δ₁) (W₂ : WitnessList Δ₂),
      (satWitnessed ρ σ Δ₁ W₁ ∨ satWitnessed ρ σ Δ₂ W₂) →
      satWitnessed ρ σ (Δ₁ ++ Δ₂) (WitnessList.append Δ₁ W₁ W₂) := by
  induction Δ₁ with
  | nil => intro _ W₂ h; rcases h with h1 | h2; exact False.elim h1; exact h2
  | cons δ Δ₁ ih =>
      cases δ with
      | s0 φ =>
          intro W₁ W₂ h
          rcases h with (hφ | h1) | h2
          · exact Or.inl hφ
          · exact Or.inr (ih W₁ W₂ (Or.inl h1))
          · exact Or.inr (ih W₁ W₂ (Or.inr h2))
      | bExStr Y t φ =>
          intro ⟨F, W₁⟩ W₂ h
          rcases h with (hφ | h1) | h2
          · exact Or.inl hφ
          · exact Or.inr (ih W₁ W₂ (Or.inl h1))
          · exact Or.inr (ih W₁ W₂ (Or.inr h2))

private def WitnessList.ofS0 : (Δ : List SigmaB0Form) → WitnessList (Δ.map .s0)
  | [] => PUnit.unit
  | _ :: Δ => WitnessList.ofS0 Δ

private theorem satWitnessed_ofS0 (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB0Form),
      (∃ δ ∈ Δ, satSigmaB0 ρ σ δ = true) →
      satWitnessed ρ σ (Δ.map .s0) (WitnessList.ofS0 Δ)
  | [], ⟨_, h, _⟩ => by cases h
  | δ :: Δ, ⟨ψ, hψ, hψt⟩ => by
      rcases List.mem_cons.mp hψ with rfl | hr
      · exact Or.inl hψt
      · exact Or.inr (satWitnessed_ofS0 ρ σ Δ ⟨ψ, hr, hψt⟩)

private def V0SigmaB1Proof.proofSize : {L : List (Nat × NumTerm)} → {Γ : List SigmaB0Form} →
    {Δ : List SigmaB1Form} → V0SigmaB1Proof L Γ Δ → Nat
  | _, _, _, .ofV0 _ => 1
  | _, _, _, .comp _ _ _ _ _ _ _ _ => 1
  | _, _, _, .weakL _ p => p.proofSize + 1
  | _, _, _, .weakR _ p => p.proofSize + 1
  | _, _, _, .contrL _ p => p.proofSize + 1
  | _, _, _, .contrR _ p => p.proofSize + 1
  | _, _, _, .exchL _ _ p => p.proofSize + 1
  | _, _, _, .exchR _ _ p => p.proofSize + 1
  | _, _, _, .exStrR _ _ _ p => p.proofSize + 1
  | _, _, _, .cutSigmaB0 _ p₁ p₂ => p₁.proofSize + p₂.proofSize + 1
  | _, _, _, .cutSigmaB1 _ _ _ _ _ _ _ p₁ p₂ => p₁.proofSize + p₂.proofSize + 1

private theorem V0SigmaB1Proof.proofSize_pos {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form}
    {Δ : List SigmaB1Form} (π : V0SigmaB1Proof L Γ Δ) : 0 < π.proofSize := by
  cases π <;> exact Nat.succ_pos _

private theorem updateEnv_len_eval (Y : Nat) (F : SigmaB0StrDef) (ρ : Nat → Nat) (σ : Nat → Word) :
    (fun U => (updateEnv σ Y (F.eval ρ σ) U).length) =
      updateEnv (fun U => (σ U).length) Y (F.lenTerm.eval ρ σ) := by
  funext U; by_cases hU : U = Y
  · subst hU; rw [updateEnv_same, updateEnv_same, SigmaB0StrDef.eval_length]
  · rw [updateEnv_ne _ _ hU, updateEnv_ne _ _ hU]

private def extractV0WitnessAux : (fuel : Nat) → {L : List (Nat × NumTerm)} →
    {Γ : List SigmaB0Form} → {Δ : List SigmaB1Form} → (π : V0SigmaB1Proof L Γ Δ) →
    π.proofSize ≤ fuel →
    { W : WitnessList Δ //
      ∀ (ρ : Nat → Nat) (σ : Nat → Word),
        (∀ p ∈ L, (σ p.1).length = p.2.eval ρ σ) →
        (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
        satWitnessed ρ σ Δ W }
  | 0, _, _, _, π, h => False.elim (Nat.not_lt_of_ge h π.proofSize_pos)
  | fuel + 1, _, _, _, .ofV0 π₀, _ =>
      ⟨WitnessList.ofS0 _, fun ρ σ _ hΓ => satWitnessed_ofS0 ρ σ _ (v0Proof_sound π₀ ρ σ hΓ)⟩
  | fuel + 1, _, _, _, .weakL _ p₁, h =>
      let r := extractV0WitnessAux fuel p₁ (by dsimp only [V0SigmaB1Proof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hL hΓ => r.2 ρ σ hL fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)⟩
  | fuel + 1, _, _, _, .weakR (.s0 _) p₁, h =>
      let r := extractV0WitnessAux fuel p₁ (by dsimp only [V0SigmaB1Proof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hL hΓ => Or.inr (r.2 ρ σ hL hΓ)⟩
  | fuel + 1, _, _, _, .weakR (.bExStr _ t _) p₁, h =>
      let r := extractV0WitnessAux fuel p₁ (by dsimp only [V0SigmaB1Proof.proofSize] at h; omega)
      ⟨(defaultWitness t, r.1), fun ρ σ hL hΓ => Or.inr (r.2 ρ σ hL hΓ)⟩
  | fuel + 1, _, _, _, .contrL _ p₁, h =>
      let r := extractV0WitnessAux fuel p₁ (by dsimp only [V0SigmaB1Proof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hL hΓ => r.2 ρ σ hL fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · exact hΓ γ List.mem_cons_self
        · exact hΓ γ h1⟩
  | fuel + 1, _, _, _, .contrR (.s0 _) p₁, h =>
      let r := extractV0WitnessAux fuel p₁ (by dsimp only [V0SigmaB1Proof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hL hΓ => by
        rcases r.2 ρ σ hL hΓ with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inl h2
        · exact Or.inr h3⟩
  | fuel + 1, _, _, _, .contrR (.bExStr Y t φ) p₁, h =>
      let r := extractV0WitnessAux fuel p₁ (by dsimp only [V0SigmaB1Proof.proofSize] at h; omega)
      let F₁ := r.1.1
      let F₂ := r.1.2.1
      let W := r.1.2.2
      let cond := φ.substStr Y F₁.1
      ⟨(⟨SigmaB0StrDef.ite cond F₁.1 F₂.1, F₁.2⟩, W), fun ρ σ hL hΓ => by
        rcases r.2 ρ σ hL hΓ with h1 | h2 | h3
        · left
          have hc : satSigmaB0 ρ σ cond = true := by
            dsimp only [cond]; rw [satSigmaB0_substStr]; exact h1
          rw [SigmaB0StrDef.eval_ite cond F₁.1 F₂.1 (F₁.2.trans F₂.2.symm), hc]
          simp only [↓reduceIte]; exact h1
        · left
          cases hc : satSigmaB0 ρ σ cond with
          | true =>
              rw [SigmaB0StrDef.eval_ite cond F₁.1 F₂.1 (F₁.2.trans F₂.2.symm), hc]
              dsimp only [cond] at hc; rw [satSigmaB0_substStr] at hc
              simp only [↓reduceIte]; exact hc
          | false =>
              rw [SigmaB0StrDef.eval_ite cond F₁.1 F₂.1 (F₁.2.trans F₂.2.symm), hc]
              simp only [Bool.false_eq_true, ↓reduceIte]; exact h2
        · exact Or.inr h3⟩
  | fuel + 1, _, _, _, .exchL _ _ p₁, h =>
      let r := extractV0WitnessAux fuel p₁ (by dsimp only [V0SigmaB1Proof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hL hΓ => r.2 ρ σ hL fun γ hγ => hΓ γ (mem_exch_form _ _ _ _ γ hγ)⟩
  | fuel + 1, _, _, _, @V0SigmaB1Proof.exchR _ _ Δ₁ Δ₂ (.s0 _) (.s0 _) p₁, h =>
      let r := extractV0WitnessAux fuel p₁ (by dsimp only [V0SigmaB1Proof.proofSize] at h; omega)
      let sp := WitnessList.split Δ₁ r.1
      ⟨WitnessList.append Δ₁ sp.1 sp.2, fun ρ σ hL hΓ => by
        apply satWitnessed_append Δ₁ _ ρ σ
        rcases satWitnessed_split Δ₁ _ ρ σ r.1 (r.2 ρ σ hL hΓ) with h1 | (hA | hB | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl hA))
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inr h2))⟩
  | fuel + 1, _, _, _, @V0SigmaB1Proof.exchR _ _ Δ₁ Δ₂ (.s0 _) (.bExStr _ _ _) p₁, h =>
      let r := extractV0WitnessAux fuel p₁ (by dsimp only [V0SigmaB1Proof.proofSize] at h; omega)
      let sp := WitnessList.split Δ₁ r.1
      ⟨WitnessList.append Δ₁ sp.1 sp.2, fun ρ σ hL hΓ => by
        apply satWitnessed_append Δ₁ _ ρ σ
        rcases satWitnessed_split Δ₁ _ ρ σ r.1 (r.2 ρ σ hL hΓ) with h1 | (hA | hB | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl hA))
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inr h2))⟩
  | fuel + 1, _, _, _, @V0SigmaB1Proof.exchR _ _ Δ₁ Δ₂ (.bExStr _ _ _) (.s0 _) p₁, h =>
      let r := extractV0WitnessAux fuel p₁ (by dsimp only [V0SigmaB1Proof.proofSize] at h; omega)
      let sp := WitnessList.split Δ₁ r.1
      ⟨WitnessList.append Δ₁ sp.1 sp.2, fun ρ σ hL hΓ => by
        apply satWitnessed_append Δ₁ _ ρ σ
        rcases satWitnessed_split Δ₁ _ ρ σ r.1 (r.2 ρ σ hL hΓ) with h1 | (hA | hB | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl hA))
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inr h2))⟩
  | fuel + 1, _, _, _, @V0SigmaB1Proof.exchR _ _ Δ₁ Δ₂ (.bExStr _ _ _) (.bExStr _ _ _) p₁, h =>
      let r := extractV0WitnessAux fuel p₁ (by dsimp only [V0SigmaB1Proof.proofSize] at h; omega)
      let sp := WitnessList.split Δ₁ r.1
      ⟨WitnessList.append Δ₁ sp.1 (sp.2.2.1, sp.2.1, sp.2.2.2), fun ρ σ hL hΓ => by
        apply satWitnessed_append Δ₁ _ ρ σ
        rcases satWitnessed_split Δ₁ _ ρ σ r.1 (r.2 ρ σ hL hΓ) with h1 | (hA | hB | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl hA))
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inr h2))⟩
  | fuel + 1, _, _, _, .comp _ Y i t θ htY hθY hi, _ =>
      let F : SigmaB0StrDef := { lenTerm := t, bitVar := i, bitForm := θ }
      ⟨(⟨F, rfl⟩, PUnit.unit), fun ρ σ _ _ => by
        left
        dsimp only [satSigmaB0]
        have hL := updateEnv_len_eval Y F ρ σ
        have ht_eq : t.eval ρ (updateEnv σ Y (F.eval ρ σ)) = t.eval ρ σ := by
          dsimp only [NumTerm.eval]; rw [hL, evalLen_updateStr_unused Y _ ρ _ t htY]
        rw [ht_eq, List.all_eq_true]
        intro k hk
        have hk_lt : k < t.eval ρ σ := List.mem_range.mp hk
        rw [satSigmaB0_iff]
        have hmem : satSigmaB0 (updateEnv ρ i k) (updateEnv σ Y (F.eval ρ σ)) (.mem (.var i) Y) =
            satSigmaB0 (updateEnv ρ i k) σ θ := by
          dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
          rw [updateEnv_same, updateEnv_same, SigmaB0StrDef.eval_lookup]
          dsimp only [F]
          rw [decide_eq_true hk_lt, Bool.true_and]
        have hθ_eq : satSigmaB0 (updateEnv ρ i k) (updateEnv σ Y (F.eval ρ σ)) θ =
            satSigmaB0 (updateEnv ρ i k) σ θ :=
          satSigmaB0_updateStr_unused Y (F.eval ρ σ) σ θ (updateEnv ρ i k) hθY
        rw [hmem, hθ_eq]; cases satSigmaB0 (updateEnv ρ i k) σ θ <;> rfl⟩
  | fuel + 1, _, _, _, .exStrR Y F φ p₁, h =>
      let r := extractV0WitnessAux fuel p₁ (by dsimp only [V0SigmaB1Proof.proofSize] at h; omega)
      ⟨(⟨F, rfl⟩, r.1), fun ρ σ hL hΓ => by
        rcases r.2 ρ σ hL hΓ with h1 | h2
        · left; rwa [satSigmaB0_substStr] at h1
        · exact Or.inr h2⟩
  | fuel + 1, _, _, Δ, .cutSigmaB0 φ p₁ p₂, h =>
      let r1 := extractV0WitnessAux fuel p₁ (by dsimp only [V0SigmaB1Proof.proofSize] at h; omega)
      let r2 := extractV0WitnessAux fuel p₂ (by dsimp only [V0SigmaB1Proof.proofSize] at h; omega)
      ⟨WitnessList.ite φ Δ r2.1 r1.1, fun ρ σ hL hΓ => by
        refine satWitnessed_ite φ ρ σ Δ r2.1 r1.1 (fun hφ => ?_) (fun hφ => ?_)
        · exact r2.2 ρ σ hL fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hr; exact hφ; exact hΓ γ hr
        · rcases r1.2 ρ σ hL hΓ with h1 | h2
          · rw [hφ] at h1; cases h1
          · exact h2⟩
  | fuel + 1, L, Γ, Δ, .cutSigmaB1 Y t ψ htY hLY hΓY hΔY p₁ p₂, h =>
      let r1 := extractV0WitnessAux fuel p₁ (by dsimp only [V0SigmaB1Proof.proofSize] at h; omega)
      let r2 := extractV0WitnessAux fuel p₂ (by dsimp only [V0SigmaB1Proof.proofSize] at h; omega)
      let G := r1.1.1
      let W₁ := r1.1.2
      let W₂' := WitnessList.substStr Y G.1 Δ hΔY r2.1
      let cond := ψ.substStr Y G.1
      ⟨WitnessList.ite cond Δ W₂' W₁, fun ρ σ hL hΓ => by
        refine satWitnessed_ite cond ρ σ Δ W₂' W₁ (fun hc => ?_) (fun hc => ?_)
        · have hψ : satSigmaB0 ρ (updateEnv σ Y (G.1.eval ρ σ)) ψ = true := by
            dsimp only [cond] at hc; rwa [satSigmaB0_substStr] at hc
          have hL' : ∀ p ∈ (Y, t) :: L,
              (updateEnv σ Y (G.1.eval ρ σ) p.1).length = p.2.eval ρ (updateEnv σ Y (G.1.eval ρ σ)) := by
            intro p hp
            have hLen := updateEnv_len_eval Y G.1 ρ σ
            rcases List.mem_cons.mp hp with rfl | hrest
            · simp only [updateEnv_same, SigmaB0StrDef.eval_length, G.2]
              dsimp only [NumTerm.eval]
              rw [hLen, evalLen_updateStr_unused Y _ ρ _ t htY]
            · obtain ⟨hne, hno⟩ := hLY p hrest
              rw [updateEnv_ne _ _ hne]
              dsimp only [NumTerm.eval]
              rw [hLen, evalLen_updateStr_unused Y _ ρ _ p.2 hno]
              exact hL p hrest
          have hΓ' : ∀ γ ∈ ψ :: Γ, satSigmaB0 ρ (updateEnv σ Y (G.1.eval ρ σ)) γ = true := by
            intro γ hγ
            rcases List.mem_cons.mp hγ with rfl | hrest
            · exact hψ
            · rw [satSigmaB0_updateStr_unused Y (G.1.eval ρ σ) σ γ ρ (hΓY γ hrest)]
              exact hΓ γ hrest
          exact satWitnessed_substStr Y G.1 ρ σ Δ hΔY r2.1 (r2.2 ρ (updateEnv σ Y (G.1.eval ρ σ)) hL' hΓ')
        · rcases r1.2 ρ σ hL hΓ with h1 | h2
          · dsimp only [cond] at hc; rw [satSigmaB0_substStr] at hc
            dsimp only [G] at hc; rw [h1] at hc; cases hc
          · exact h2⟩

/-- **Cook–Nguyen (`2010`) `V⁰` `Σ^B_1` Witnessing Theorem (`[propext, Quot.sound]`):**
Every `V0SigmaB1Proof L Γ Δ` constructively yields a tuple `W : WitnessList Δ` of `Σ^B_0`-definable
string functions witnessing `Δ` whenever `(ρ, σ)` satisfies the length declarations `L` and
hypotheses `Γ`. -/
def extractV0Witness {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : V0SigmaB1Proof L Γ Δ) :
    { W : WitnessList Δ //
      ∀ (ρ : Nat → Nat) (σ : Nat → Word),
        (∀ p ∈ L, (σ p.1).length = p.2.eval ρ σ) →
        (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
        satWitnessed ρ σ Δ W } :=
  extractV0WitnessAux π.proofSize π (Nat.le_refl _)

/-- **`V⁰` `Σ^B_1` Witnessing in `AC⁰` (`[propext, Quot.sound]`):**
Every `V⁰`-provable `∀X₀, ∃Y` (of length `|X₀|`), `φ(X₀, Y)` with `φ ∈ Σ^B_0` is witnessed by an
explicit `SigmaB0StrDef` `F` whose bits are computable by a constant-depth, polynomial-size family
of XOR-free `AC02Formula n` formulas (and well-formed `AC0Circuit`s). -/
theorem v0_sigma11_witnessing_in_ac0 (φ : SigmaB0Form)
    (π : V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) φ]) :
    ∃ F : SigmaB0StrDef,
      F.lenTerm = .len 0 ∧
      (∀ w : Word,
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 (F.eval (fun _ => 0) (singleStr w))) φ = true) ∧
      ∃ d k : Nat, ∀ (n i : Nat), i < n →
        let ψ := pwTranslate n (updateEnv (fun _ => 0) F.bitVar i) F.bitForm
        ψ.hasNoXor = true ∧
        ψ.depth ≤ d ∧
        ψ.size ≤ (n + 2) ^ k ∧
        ∀ w : Word, w.length = n →
          ψ.eval (ConstructiveKarpLipton.wordAssignment w) =
            OracleCircuit.lookup (F.eval (fun _ => 0) (singleStr w)) i := by
  let r := extractV0Witness π
  let F := r.1.1.1
  have hFlen : F.lenTerm = .len 0 := r.1.1.2
  refine ⟨F, hFlen, fun w => ?_, F.bitForm.qdepth, F.bitForm.sizeExp, fun n i hi => ?_⟩
  · rcases r.2 (fun _ => 0) (singleStr w) (fun _ h => by cases h) (fun _ h => by cases h) with h1 | h2
    · exact h1
    · exact False.elim h2
  · refine ⟨pwTranslate_hasNoXor n F.bitForm _, pwTranslate_depth_le n F.bitForm _, ?_, fun w hw => ?_⟩
    · refine pwTranslate_size_le_pow n F.bitForm (n + 2) (Nat.le_refl _) _ fun y => ?_
      by_cases hy : y = F.bitVar
      · subst hy; simp only [updateEnv_same]; omega
      · rw [updateEnv_ne _ _ hy]; exact Nat.zero_le _
    · rw [eval_pwTranslate_word hw, SigmaB0StrDef.eval_lookup]
      have hlen : F.lenTerm.eval (fun _ => 0) (singleStr w) = n := by
        rw [hFlen]; simp [NumTerm.eval, NumTerm.evalLen, singleStr, hw]
      rw [hlen, decide_eq_true hi, Bool.true_and]

/-! ### Unconditional Independence of Parity-Prefix Comprehension in `V⁰` & `V⁰ ⊊ V⁰[2]` -/

/-- Pure `Σ^B_0` specification `IsParityPrefix(X₀, X₁)` asserting that string `X₁` encodes the
running parity prefix `X₁[i] = Parity(X₀[0..i])` for all `i < |X₀|`. -/
def isParityPrefixForm : SigmaB0Form :=
  .and
    (.imp (.lt .zero (.len 0)) (.iff (.mem .zero 1) (.mem .zero 0)))
    (.bAll 2 (.len 0)
      (.imp (.lt (.add (.var 2) .one) (.len 0))
        (.iff (.mem (.add (.var 2) .one) 1)
          (.xorForm (.mem (.var 2) 1) (.mem (.add (.var 2) .one) 0)))))

private theorem take_succ_eq_append (w : Word) (i : Nat) (hi : i < w.length) :
    w.take (i + 1) = w.take i ++ [w[i]'hi] := by
  induction w generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons b ws ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [List.length_cons] at hi
          simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ,
            ih i (Nat.lt_of_succ_lt_succ hi)]

/-- Any string `y` satisfying `isParityPrefixForm` on input `w` matches `parityWord (w.take (i + 1))`
at every index `i < w.length`. -/
theorem isParityPrefixForm_bit_eq (w y : Word)
    (hsat : satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) isParityPrefixForm = true) :
    ∀ i < w.length, OracleCircuit.lookup y i = AC0ParityLowerBound.parityWord (w.take (i + 1)) := by
  dsimp only [isParityPrefixForm, satSigmaB0] at hsat
  simp only [Bool.and_eq_true, satSigmaB0_imp, satSigmaB0_iff, satSigmaB0,
    NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 1),
    updateEnv_same, singleStr, ↓reduceIte, List.all_eq_true] at hsat
  intro i
  induction i with
  | zero =>
      intro h0
      have hb := hsat.1
      rw [decide_eq_true h0] at hb
      simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hb
      rw [hb, take_succ_eq_append w 0 h0, List.take_zero, List.nil_append,
        AC0ParityLowerBound.parityWord_cons, AC0ParityLowerBound.parityWord_nil, Bool.xor_false]
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_eq_getElem h0, Option.getD_some]
  | succ i ih =>
      intro hi
      have hstep := hsat.2 i (List.mem_range.mpr (Nat.lt_of_succ_lt hi))
      simp only [satSigmaB0_xorForm, satSigmaB0,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same,
        updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 1), singleStr, ↓reduceIte,
        decide_eq_true hi, Bool.not_true, Bool.false_or, beq_iff_eq] at hstep
      rw [hstep, ih (Nat.lt_of_succ_lt hi), take_succ_eq_append w (i + 1) hi,
        AC0ParityLowerBound.parityWord_append, AC0ParityLowerBound.parityWord_cons,
        AC0ParityLowerBound.parityWord_nil, Bool.xor_false]
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_eq_getElem hi, Option.getD_some]

/-- **Unconditional Independence in `V⁰` (`[propext, Quot.sound]`, zero hypotheses):**
`V⁰` cannot prove parity-prefix comprehension `∀X₀, ∃Y` (of length `|X₀|`), `IsParityPrefix(X₀, Y)`. -/
theorem v0_cannot_prove_parity_comprehension :
    IsEmpty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨F, hFlen, hFsat, d, k, hAC0⟩ := v0_sigma11_witnessing_in_ac0 isParityPrefixForm π
  let G : (n : Nat) → AC02Formula n := fun n =>
    if n = 0 then .const false
    else pwTranslate n (updateEnv (fun _ => 0) F.bitVar (n - 1)) F.bitForm
  have hGnox : ∀ n, (G n).hasNoXor = true := fun n => by
    dsimp only [G]; split_ifs with h0; rfl; exact (hAC0 n (n - 1) (by omega)).1
  let C : Nat → AC0ParityLowerBound.AC0Circuit := fun n =>
    (pwNoXorToAC0Circuit (G n) (hGnox n)).1
  have hnot := AC0ParityLowerBound.parity_not_in_AC0 d 1 k C
    (fun n => (pwNoXorToAC0Circuit (G n) (hGnox n)).2.1)
    (fun n => (pwNoXorToAC0Circuit (G n) (hGnox n)).2.2.1)
    (fun n => Nat.le_trans (pwNoXorToAC0Circuit (G n) (hGnox n)).2.2.2.1 (by
      dsimp only [G]; split_ifs with h0; exact Nat.zero_le d; exact (hAC0 n (n - 1) (by omega)).2.1))
    (fun n => by
      rw [(pwNoXorToAC0Circuit (G n) (hGnox n)).2.2.2.2.1, Nat.one_mul]
      dsimp only [G]
      split_ifs with h0
      · exact Nat.pow_pos (by omega)
      · exact (hAC0 n (n - 1) (by omega)).2.2.1)
  apply hnot
  intro n w hw
  have hwl : w.length = n := (ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw
  rw [(pwNoXorToAC0Circuit (G n) (hGnox n)).2.2.2.2.2 w hwl]
  dsimp only [G]
  by_cases h0 : n = 0
  · subst h0
    simp only [↓reduceIte, AC02Formula.eval]
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero hwl
    rfl
  · simp only [h0, ↓reduceIte]
    have hlt : n - 1 < n := by omega
    rw [(hAC0 n (n - 1) hlt).2.2.2 w hwl]
    have hbit := isParityPrefixForm_bit_eq w (F.eval (fun _ => 0) (singleStr w)) (hFsat w)
      (n - 1) (by omega)
    rw [hbit, show n - 1 + 1 = w.length by omega, List.take_length]

/-- Explicit `Σ^B_0[2]` formula defining the `i`-th running-parity prefix bit `Parity(X₀[0..i])`. -/
def parityPrefixBitMod2Form : SigmaB0Mod2Form :=
  .bParity 3 (.add (.var 2) .one) (.mem (.var 3) 0)

/-- `V⁰[2]` directly witnesses `isParityPrefixForm` via `parityPrefixBitMod2Form`: on every input
word `w`, the `Σ^B_0[2]`-comprehended string `Y[i] = ⊕_{j < i + 1} (j ∈ X₀)` has length `|w|` and
satisfies `isParityPrefixForm`. -/
theorem v0_mod2_witnesses_parity_prefix (w : Word) :
    let y : Word := (List.range w.length).map fun i =>
      satSigmaB0Mod2 (updateEnv (fun _ => 0) 2 i) (singleStr w) parityPrefixBitMod2Form
    y.length = w.length ∧
    satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) isParityPrefixForm = true := by
  intro y
  have hy_len : y.length = w.length := by simp [y]
  have hy_bit : ∀ i < w.length,
      OracleCircuit.lookup y i = AC0ParityLowerBound.parityWord (w.take (i + 1)) := fun i hi => by
    dsimp only [y, OracleCircuit.lookup, parityPrefixBitMod2Form, satSigmaB0Mod2, NumTerm.eval,
      NumTerm.evalLen]
    rw [List.getElem?_eq_getElem (by simp [hi]), Option.getD_some, List.getElem_map,
      List.getElem_range, updateEnv_same]
    congr 1
    apply List.ext_getElem (by simp [Nat.min_eq_left hi])
    intro j hj1 hj2
    simp only [List.length_map, List.length_range] at hj1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, updateEnv_same, singleStr,
      ↓reduceIte, List.getElem?_eq_getElem (by omega : j < w.length),
      Option.getD_some]
  refine ⟨hy_len, ?_⟩
  dsimp only [isParityPrefixForm, satSigmaB0]
  simp only [Bool.and_eq_true, satSigmaB0_imp, satSigmaB0_iff, satSigmaB0,
    NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 1),
    updateEnv_same, singleStr, ↓reduceIte, List.all_eq_true]
  constructor
  · cases h0 : decide (0 < w.length) with
    | false => rfl
    | true =>
        have hpos : 0 < w.length := of_decide_eq_true h0
        simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
        rw [hy_bit 0 hpos, take_succ_eq_append w 0 hpos, List.take_zero, List.nil_append,
          AC0ParityLowerBound.parityWord_cons, AC0ParityLowerBound.parityWord_nil, Bool.xor_false]
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_eq_getElem hpos, Option.getD_some]
  · intro i hi
    have hi_lt : i < w.length := List.mem_range.mp hi
    simp only [satSigmaB0_xorForm, satSigmaB0,
      NumTerm.eval, NumTerm.evalLen, updateEnv_same,
      updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 1), singleStr, ↓reduceIte]
    cases h1 : decide (i + 1 < w.length) with
    | false => rfl
    | true =>
        have hlt1 : i + 1 < w.length := of_decide_eq_true h1
        simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
        rw [hy_bit (i + 1) hlt1, hy_bit i hi_lt, take_succ_eq_append w (i + 1) hlt1,
          AC0ParityLowerBound.parityWord_append, AC0ParityLowerBound.parityWord_cons,
          AC0ParityLowerBound.parityWord_nil, Bool.xor_false]
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_eq_getElem hlt1, Option.getD_some]

/-- **Strict Separation `V⁰ ⊊ V⁰[2]` Synthesis (`[propext, Quot.sound]`):**
Combines all four pillars of the Paris–Wilkie (`1985`) / Cook–Nguyen (`2010`) separation:
1. Faithful semantic embedding `V⁰ ⊆ V⁰[2]` (`SigmaB0Form.toMod2`).
2. Strict `Σ^B_0`-definability separation: `V⁰[2]` defines `PARITY` via `parityMod2Form` (depth-`1`
   `AC⁰[2]` formula `parityAC02Formula`), while no `Σ^B_0` formula of `V⁰` defines `PARITY`.
3. Every `V⁰` `Σ^B_0` proof translates into polynomial-size constant-depth XOR-free `AC⁰`-Frege.
4. Strict `Σ^B_1` provability separation: `V⁰` cannot prove parity-prefix comprehension
   (`IsEmpty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])`), whereas `V⁰[2]`
   witnesses `isParityPrefixForm` on every input word. -/
theorem v0_strictly_weaker_than_v0_mod2 :
    (∀ φ : SigmaB0Form, ∀ ρ σ, satSigmaB0Mod2 ρ σ φ.toMod2 = satSigmaB0 ρ σ φ) ∧
    (DefinesParitySigmaB0Mod2 parityMod2Form ∧ ∀ φ : SigmaB0Form, ¬ DefinesParitySigmaB0 φ) ∧
    (∀ {Γ Δ : List SigmaB0Form}, V0Proof Γ Δ →
      ∃ d k : Nat, ∀ n : Nat,
        ∃ D : AC0FregeDerivation ([] : PigeonholeTreeResolution.CNF n) d
            (pwSequent n (fun _ => 0) Γ Δ),
          D.symbolSize ≤ (n + 2) ^ k) ∧
    (IsEmpty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      ∀ w : Word,
        let y : Word := (List.range w.length).map fun i =>
          satSigmaB0Mod2 (updateEnv (fun _ => 0) 2 i) (singleStr w) parityPrefixBitMod2Form
        y.length = w.length ∧
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) isParityPrefixForm = true) :=
  ⟨fun φ ρ σ => satSigmaB0Mod2_toMod2 ρ σ φ,
    ⟨v0_mod2_defines_parity.1, v0_sigmaB0_cannot_define_parity⟩,
    fun π => paris_wilkie_v0_proof_to_ac0_frege π,
    ⟨v0_cannot_prove_parity_comprehension, v0_mod2_witnesses_parity_prefix⟩⟩

end PNP.ParisWilkieAC0FregeIndependence


