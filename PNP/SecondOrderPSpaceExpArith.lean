/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SecondOrderPSpaceExpArithDefinability

/-!
# Buss Second-Order Bounded Arithmetic: `U¹₂ → G`, Reverse-Mathematics Collapses, and Synthesis

This module completes the formalization of Buss's (1986, Chapters 9–10) and Krajíček–Pudlák's
(1990) second-order bounded arithmetic correspondence built on
`PNP.SecondOrderPSpaceExpArithCore` and `PNP.SecondOrderPSpaceExpArithDefinability`:

1. **Quantified propositional sequent calculus `G` (`QBF`, `FullGProof`, `fullG_sound`,
   `fullG_chain`, `fullG_chain_size`):** two-sided Gentzen `LK` for quantified Boolean formulas
   with unrestricted cut and capture-free formula witnesses, together with linear-size cut-chain
   simulation of induction.
2. **Propositional translation `U¹₂ → G` (`S0SynProof`, `U12SynProof`,
   `u12_translates_to_poly_fullG`, `fullG_superpoly_lb_implies_u12_unprovable`):** uniform
   polynomial-size compilation of syntactic `U¹₂` derivations of `Σ^B_0` sentences into `FullGProof`
   derivations, and superpolynomial lower-bound transfer to `U¹₂` unprovability.
3. **Bounded reverse-mathematics collapses and hierarchy synthesis:**
   * `v1_eq_u12_implies_p_eq_pspace`: `Σ¹_1`-equivalence of `V¹` and `U¹₂` yields `PTimeWitness`
     deciders for both `TQBF` (`evalQBF`) and Savitch configuration-graph reachability.
   * `u12_eq_v12_implies_pspace_eq_exp`: `Σ¹_1`-equivalence of `U¹₂` and `V¹₂` yields a
     `PSpaceWitness` for every `Σ^B_0`-transition exponential-time computation trace.
   * `buss_u12_v12_hierarchy_synthesis`: grand synthesis uniting `V¹ ⊆ U¹₂ ⊆ V¹₂`, soundness,
     exact `P`/`PSPACE`/`EXP` witnessing, converse definability, `U¹₂ → G`, and both collapses.
-/

namespace PNP.SecondOrderPSpaceExpArith

open PNP.ParisWilkieAC0FregeIndependence

/-! ## Section 1: Quantified Propositional Sequent Calculus `G` and `U¹₂ → G` Translation -/

/-! ### Quantified Boolean Formulas -/

/-- Quantified Boolean formulas (QBFs) in the language of the quantified propositional sequent
calculus `G`, with variables indexed by `Nat`, Boolean constants, negation, conjunction,
disjunction, and existential and universal Boolean quantifiers. -/
inductive QBF : Type where
  -- Propositional variable `i`.
  | var (i : Nat)
  -- Boolean constant `b`.
  | const (b : Bool)
  -- Logical negation `¬φ`.
  | neg (φ : QBF)
  -- Conjunction `φ ∧ ψ`.
  | and (φ ψ : QBF)
  -- Disjunction `φ ∨ ψ`.
  | or (φ ψ : QBF)
  -- Existential Boolean quantifier `∃x φ`.
  | ex (x : Nat) (φ : QBF)
  -- Universal Boolean quantifier `∀x φ`.
  | all (x : Nat) (φ : QBF)
  deriving DecidableEq, Repr

/-- Semantics of a QBF under a truth assignment `a : Nat → Bool`. Existential and universal
quantifiers range over `updateEnv a x false` and `updateEnv a x true`. -/
def QBF.eval (a : Nat → Bool) : QBF → Bool
  | .var i => a i
  | .const b => b
  | .neg φ => !(φ.eval a)
  | .and φ ψ => φ.eval a && ψ.eval a
  | .or φ ψ => φ.eval a || ψ.eval a
  | .ex x φ => φ.eval (updateEnv a x false) || φ.eval (updateEnv a x true)
  | .all x φ => φ.eval (updateEnv a x false) && φ.eval (updateEnv a x true)

/-- Syntactic size (number of syntax-tree nodes) of a QBF. -/
def QBF.size : QBF → Nat
  | .var _ => 1
  | .const _ => 1
  | .neg φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1
  | .ex _ φ => φ.size + 1
  | .all _ φ => φ.size + 1

/-- Replace every free occurrence of variable `x` in a QBF by the Boolean constant `b`, leaving
subformulas under a quantifier binding `x` unchanged. -/
def QBF.substC (x : Nat) (b : Bool) : QBF → QBF
  | .var i => if i = x then .const b else .var i
  | .const c => .const c
  | .neg φ => .neg (φ.substC x b)
  | .and φ ψ => .and (φ.substC x b) (ψ.substC x b)
  | .or φ ψ => .or (φ.substC x b) (ψ.substC x b)
  | .ex y φ => if y = x then .ex y φ else .ex y (φ.substC x b)
  | .all y φ => if y = x then .all y φ else .all y (φ.substC x b)

/-- Evaluating `φ.substC x b` under `a` equals evaluating `φ` under `updateEnv a x b`. -/
theorem QBF.eval_substC (φ : QBF) (x : Nat) (b : Bool) (a : Nat → Bool) :
    (φ.substC x b).eval a = φ.eval (updateEnv a x b) := by
  induction φ generalizing a with
  | var i =>
    simp only [QBF.substC]
    by_cases h : i = x
    · subst h
      simp only [ite_true, QBF.eval, updateEnv_same]
    · simp only [h, ite_false, QBF.eval, updateEnv_ne _ _ h]
  | const c => rfl
  | neg φ ih =>
    simp only [QBF.substC, QBF.eval, ih]
  | and φ ψ ihφ ihψ =>
    simp only [QBF.substC, QBF.eval, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    simp only [QBF.substC, QBF.eval, ihφ, ihψ]
  | ex y φ ih | all y φ ih =>
    simp only [QBF.substC]
    by_cases h : y = x
    · subst h
      simp only [ite_true, QBF.eval, updateEnv_idem]
    · simp only [h, ite_false, QBF.eval, ih, updateEnv_comm _ _ _ h]

/-- Variable `x` is semantically fresh for `φ` if overriding `x` in any truth assignment leaves
the truth value of `φ` unchanged. -/
def QBF.VarFresh (x : Nat) (φ : QBF) : Prop :=
  ∀ a b, φ.eval (updateEnv a x b) = φ.eval a

/-- Replace every free occurrence of variable `x` in a QBF by the formula `ψ`, leaving subformulas
under a quantifier binding `x` unchanged. -/
def QBF.substF : QBF → Nat → QBF → QBF
  | .var i, x, ψ => if i = x then ψ else .var i
  | .const c, _, _ => .const c
  | .neg φ, x, ψ => .neg (φ.substF x ψ)
  | .and φ₁ φ₂, x, ψ => .and (φ₁.substF x ψ) (φ₂.substF x ψ)
  | .or φ₁ φ₂, x, ψ => .or (φ₁.substF x ψ) (φ₂.substF x ψ)
  | .ex y φ, x, ψ => if y = x then .ex y φ else .ex y (φ.substF x ψ)
  | .all y φ, x, ψ => if y = x then .all y φ else .all y (φ.substF x ψ)

/-- Constant substitution `substC` is the special case of formula substitution `substF` with a
Boolean constant. -/
theorem QBF.substF_const (x : Nat) (b : Bool) : ∀ φ : QBF, φ.substF x (.const b) = φ.substC x b
  | .var _ => rfl
  | .const _ => rfl
  | .neg φ => congrArg QBF.neg (QBF.substF_const x b φ)
  | .and φ ψ => congrArg₂ QBF.and (QBF.substF_const x b φ) (QBF.substF_const x b ψ)
  | .or φ ψ => congrArg₂ QBF.or (QBF.substF_const x b φ) (QBF.substF_const x b ψ)
  | .ex y φ => by
      dsimp only [QBF.substF, QBF.substC]
      rcases Decidable.em (y = x) with rfl | h
      · simp only [ite_true]
      · simp only [h, ite_false, QBF.substF_const x b φ]
  | .all y φ => by
      dsimp only [QBF.substF, QBF.substC]
      rcases Decidable.em (y = x) with rfl | h
      · simp only [ite_true]
      · simp only [h, ite_false, QBF.substF_const x b φ]

/-- Semantic capture-freedom condition for substituting `ψ` for `x` in `φ`: evaluating
`φ.substF x ψ` under `a` agrees with evaluating `φ` under `updateEnv a x (ψ.eval a)`. -/
def QBF.FreeFor (x : Nat) (ψ φ : QBF) : Prop :=
  ∀ a : Nat → Bool, (φ.substF x ψ).eval a = φ.eval (updateEnv a x (ψ.eval a))

/-- Any Boolean constant is free for every variable in every QBF. -/
theorem QBF.freeFor_const (x : Nat) (b : Bool) (φ : QBF) : QBF.FreeFor x (.const b) φ := by
  intro a
  rw [QBF.substF_const, QBF.eval_substC]
  rfl

/-- Quantifier-free predicate on QBFs. -/
def QBF.IsQF : QBF → Prop
  | .var _ | .const _ => True
  | .neg φ => φ.IsQF
  | .and φ ψ | .or φ ψ => φ.IsQF ∧ ψ.IsQF
  | .ex _ _ | .all _ _ => False

/-- Any formula `ψ` is free for `x` in any quantifier-free QBF `φ`. -/
theorem QBF.freeFor_of_qf (x : Nat) (ψ : QBF) : ∀ φ : QBF, φ.IsQF → QBF.FreeFor x ψ φ
  | .var i, _, a => by
      dsimp only [QBF.substF]
      by_cases h : i = x
      · subst h; simp only [ite_true, QBF.eval, updateEnv_same]
      · simp only [h, ite_false, QBF.eval, updateEnv_ne _ _ h]
  | .const _, _, _ => rfl
  | .neg φ, h, a => by simp only [QBF.substF, QBF.eval, QBF.freeFor_of_qf x ψ φ h a]
  | .and φ₁ φ₂, ⟨h₁, h₂⟩, a => by
      simp only [QBF.substF, QBF.eval, QBF.freeFor_of_qf x ψ φ₁ h₁ a, QBF.freeFor_of_qf x ψ φ₂ h₂ a]
  | .or φ₁ φ₂, ⟨h₁, h₂⟩, a => by
      simp only [QBF.substF, QBF.eval, QBF.freeFor_of_qf x ψ φ₁ h₁ a, QBF.freeFor_of_qf x ψ φ₂ h₂ a]

/-- `QBF.FreeFor` lifts across an existential quantifier whose binder is distinct from `x` and
fresh for `ψ`. -/
theorem QBF.freeFor_ex {x y : Nat} {ψ φ : QBF} (hyx : y ≠ x) (hψ : ψ.VarFresh y)
    (hφ : QBF.FreeFor x ψ φ) : QBF.FreeFor x ψ (.ex y φ) := by
  intro a
  dsimp only [QBF.substF]
  simp only [hyx, ite_false, QBF.eval]
  rw [hφ, hφ, hψ, hψ, updateEnv_comm _ _ _ hyx, updateEnv_comm _ _ _ hyx]

/-! ### Sequent Calculus `G` (`FullGProof`) -/

/-- Derivations in the quantified propositional sequent calculus `G` (Gentzen `LK` for QBFs with
unrestricted cut and capture-free formula witnesses). The sequent `Γ ⊢ Δ` is represented by
`FullGProof Γ Δ`. -/
inductive FullGProof : List QBF → List QBF → Type where
  -- Initial axiom `φ ⊢ φ`.
  | ax (φ : QBF) : FullGProof [φ] [φ]
  -- Structural weakening, exchange, and contraction on both sides of the sequent.
  | weak {Γ Γ' Δ Δ' : List QBF}
      (hΓ : ∀ γ ∈ Γ, γ ∈ Γ') (hΔ : ∀ δ ∈ Δ, δ ∈ Δ') :
      FullGProof Γ Δ → FullGProof Γ' Δ'
  -- Unrestricted cut on an arbitrary QBF `φ`.
  | cut {Γ Δ : List QBF} (φ : QBF) :
      FullGProof Γ (φ :: Δ) → FullGProof (φ :: Γ) Δ → FullGProof Γ Δ
  -- Left falsity axiom `⊥ ⊢`.
  | constL : FullGProof [.const false] []
  -- Right truth axiom `⊢ ⊤`.
  | constR : FullGProof [] [.const true]
  -- Left negation introduction.
  | negL {Γ Δ : List QBF} (φ : QBF) :
      FullGProof Γ (φ :: Δ) → FullGProof (.neg φ :: Γ) Δ
  -- Right negation introduction.
  | negR {Γ Δ : List QBF} (φ : QBF) :
      FullGProof (φ :: Γ) Δ → FullGProof Γ (.neg φ :: Δ)
  -- Left conjunction introduction.
  | andL {Γ Δ : List QBF} (φ ψ : QBF) :
      FullGProof (φ :: ψ :: Γ) Δ → FullGProof (.and φ ψ :: Γ) Δ
  -- Right conjunction introduction.
  | andR {Γ Δ : List QBF} (φ ψ : QBF) :
      FullGProof Γ (φ :: Δ) → FullGProof Γ (ψ :: Δ) → FullGProof Γ (.and φ ψ :: Δ)
  -- Left disjunction introduction.
  | orL {Γ Δ : List QBF} (φ ψ : QBF) :
      FullGProof (φ :: Γ) Δ → FullGProof (ψ :: Γ) Δ → FullGProof (.or φ ψ :: Γ) Δ
  -- Right disjunction introduction.
  | orR {Γ Δ : List QBF} (φ ψ : QBF) :
      FullGProof Γ (φ :: ψ :: Δ) → FullGProof Γ (.or φ ψ :: Δ)
  -- Right existential introduction with capture-free witness formula `ψ`.
  | exR {Γ Δ : List QBF} (x : Nat) (ψ φ : QBF) (hcap : QBF.FreeFor x ψ φ) :
      FullGProof Γ (φ.substF x ψ :: Δ) → FullGProof Γ (.ex x φ :: Δ)
  -- Left universal introduction with capture-free witness formula `ψ`.
  | allL {Γ Δ : List QBF} (x : Nat) (ψ φ : QBF) (hcap : QBF.FreeFor x ψ φ) :
      FullGProof (φ.substF x ψ :: Γ) Δ → FullGProof (.all x φ :: Γ) Δ
  -- Left existential introduction with semantically fresh eigenvariable `x`.
  | exL {Γ Δ : List QBF} (x : Nat) (φ : QBF)
      (hΓ : ∀ γ ∈ Γ, γ.VarFresh x) (hΔ : ∀ δ ∈ Δ, δ.VarFresh x) :
      FullGProof (φ :: Γ) Δ → FullGProof (.ex x φ :: Γ) Δ
  -- Right universal introduction with semantically fresh eigenvariable `x`.
  | allR {Γ Δ : List QBF} (x : Nat) (φ : QBF)
      (hΓ : ∀ γ ∈ Γ, γ.VarFresh x) (hΔ : ∀ δ ∈ Δ, δ.VarFresh x) :
      FullGProof Γ (φ :: Δ) → FullGProof Γ (.all x φ :: Δ)

/-- Size (number of inferences) of a `FullGProof` derivation: each node counts `1` plus the
sizes of its premises. -/
def FullGProof.size {Γ Δ : List QBF} : FullGProof Γ Δ → Nat
  | .ax _ => 1
  | .weak _ _ p => p.size + 1
  | .cut _ p1 p2 => p1.size + p2.size + 1
  | .constL => 1
  | .constR => 1
  | .negL _ p => p.size + 1
  | .negR _ p => p.size + 1
  | .andL _ _ p => p.size + 1
  | .andR _ _ p1 p2 => p1.size + p2.size + 1
  | .orL _ _ p1 p2 => p1.size + p2.size + 1
  | .orR _ _ p => p.size + 1
  | .exR _ _ _ _ p => p.size + 1
  | .allL _ _ _ _ p => p.size + 1
  | .exL _ _ _ _ p => p.size + 1
  | .allR _ _ _ _ p => p.size + 1

/-! ### Soundness of `G` -/

/-- Soundness of `FullGProof`: if `Γ ⊢ Δ` is derivable in `G` and every antecedent in `Γ` holds
under a truth assignment `a`, then some succedent in `Δ` holds under `a`. -/
theorem fullG_sound {Γ Δ : List QBF} (p : FullGProof Γ Δ) :
    ∀ a : Nat → Bool, (∀ γ ∈ Γ, γ.eval a = true) → ∃ δ ∈ Δ, δ.eval a = true := by
  induction p with
  | ax φ =>
    intro a hΓ
    exact ⟨φ, .head _, hΓ φ (.head _)⟩
  | weak hΓsub hΔsub _ ih =>
    intro a hΓ'
    rcases ih a (fun γ hγ => hΓ' γ (hΓsub γ hγ)) with ⟨δ, hδ, hev⟩
    exact ⟨δ, hΔsub δ hδ, hev⟩
  | cut φ _ _ ih1 ih2 =>
    intro a hΓ
    rcases ih1 a hΓ with ⟨δ, hδ, hev⟩
    rcases List.mem_cons.mp hδ with rfl | hδ'
    · exact ih2 a fun γ hγ => (List.mem_cons.mp hγ).elim (fun h => h ▸ hev) (hΓ γ)
    · exact ⟨δ, hδ', hev⟩
  | constL => intro a hΓ; exact Bool.noConfusion (hΓ (.const false) (.head _))
  | constR => intro _ _; exact ⟨.const true, .head _, rfl⟩
  | negL φ _ ih =>
    intro a hΓ
    have hneg := hΓ (.neg φ) (.head _); simp only [QBF.eval, Bool.not_eq_true'] at hneg
    rcases ih a (fun γ hγ => hΓ γ (.tail _ hγ)) with ⟨δ, hδ, hev⟩
    rcases List.mem_cons.mp hδ with rfl | hδ'
    · rw [hneg] at hev; exact Bool.noConfusion hev
    · exact ⟨δ, hδ', hev⟩
  | @negR Γ₀ _ φ _ ih =>
    intro a hΓ
    cases hφ : φ.eval a with
    | false => exact ⟨.neg φ, .head _, by simp only [QBF.eval, hφ]; rfl⟩
    | true =>
      rcases ih a (fun γ hγ => (List.mem_cons.mp hγ).elim (fun h => h ▸ hφ) (hΓ γ)) with ⟨δ, hδ, hev⟩
      exact ⟨δ, .tail _ hδ, hev⟩
  | andL φ ψ _ ih =>
    intro a hΓ
    have hand := hΓ (.and φ ψ) (.head _); simp only [QBF.eval, Bool.and_eq_true] at hand
    exact ih a fun γ hγ => (List.mem_cons.mp hγ).elim (fun h => h ▸ hand.1) fun hγ' =>
      (List.mem_cons.mp hγ').elim (fun h => h ▸ hand.2) fun hγ'' => hΓ γ (.tail _ hγ'')
  | andR φ ψ _ _ ih1 ih2 =>
    intro a hΓ
    rcases ih1 a hΓ with ⟨δ₁, hδ₁, hev₁⟩
    rcases List.mem_cons.mp hδ₁ with heq₁ | hδ₁'
    · subst heq₁
      rcases ih2 a hΓ with ⟨δ₂, hδ₂, hev₂⟩
      rcases List.mem_cons.mp hδ₂ with heq₂ | hδ₂'
      · subst heq₂; exact ⟨.and δ₁ δ₂, .head _, by simp only [QBF.eval, hev₁, hev₂]; rfl⟩
      · exact ⟨δ₂, .tail _ hδ₂', hev₂⟩
    · exact ⟨δ₁, .tail _ hδ₁', hev₁⟩
  | orL φ ψ _ _ ih1 ih2 =>
    intro a hΓ
    have hor := hΓ (.or φ ψ) (.head _); simp only [QBF.eval, Bool.or_eq_true] at hor
    rcases hor with hφ | hψ
    · exact ih1 a fun γ hγ => (List.mem_cons.mp hγ).elim (fun h => h ▸ hφ) (fun hγ' => hΓ γ (.tail _ hγ'))
    · exact ih2 a fun γ hγ => (List.mem_cons.mp hγ).elim (fun h => h ▸ hψ) (fun hγ' => hΓ γ (.tail _ hγ'))
  | orR φ ψ _ ih =>
    intro a hΓ
    rcases ih a hΓ with ⟨δ, hδ, hev⟩
    rcases List.mem_cons.mp hδ with heq₁ | hδ'
    · subst heq₁; exact ⟨.or δ ψ, .head _, by simp only [QBF.eval, hev, Bool.true_or]⟩
    · rcases List.mem_cons.mp hδ' with heq₂ | hδ''
      · subst heq₂; exact ⟨.or φ δ, .head _, by simp only [QBF.eval, hev, Bool.or_true]⟩
      · exact ⟨δ, .tail _ hδ'', hev⟩
  | exR x ψ φ hcap _ ih =>
    intro a hΓ
    rcases ih a hΓ with ⟨δ, hδ, hev⟩
    cases hδ with
    | tail _ hδ' =>
      exact ⟨δ, .tail _ hδ', hev⟩
    | head =>
      rw [hcap a] at hev
      refine ⟨.ex x φ, .head _, ?_⟩
      cases hb : ψ.eval a with
      | false => rw [hb] at hev; simp only [QBF.eval, hev, Bool.true_or]
      | true => rw [hb] at hev; simp only [QBF.eval, hev, Bool.or_true]
  | allL x ψ φ hcap _ ih =>
    intro a hΓ
    have hall : (QBF.all x φ).eval a = true := hΓ (.all x φ) (.head _)
    simp only [QBF.eval, Bool.and_eq_true] at hall
    have hsub : (φ.substF x ψ).eval a = true := by
      rw [hcap a]
      cases ψ.eval a
      · exact hall.1
      · exact hall.2
    apply ih a
    intro γ hγ
    cases hγ with
    | head => exact hsub
    | tail _ hγ' => exact hΓ γ (.tail _ hγ')
  | @exL Γ₀ Δ₀ x φ hΓf hΔf _ ih =>
    intro a hΓ
    have hex : (QBF.ex x φ).eval a = true := hΓ (.ex x φ) (.head _)
    simp only [QBF.eval, Bool.or_eq_true] at hex
    have hstep : ∀ b : Bool, φ.eval (updateEnv a x b) = true → ∃ δ ∈ Δ₀, δ.eval a = true := by
      intro b hb
      have hprem : ∀ γ ∈ φ :: Γ₀, γ.eval (updateEnv a x b) = true := by
        intro γ hγ
        cases hγ with
        | head => exact hb
        | tail _ hγ' =>
          rw [hΓf γ hγ' a b]
          exact hΓ γ (.tail _ hγ')
      rcases ih (updateEnv a x b) hprem with ⟨δ, hδ, hev⟩
      rw [hΔf δ hδ a b] at hev
      exact ⟨δ, hδ, hev⟩
    rcases hex with hf | ht
    · exact hstep false hf
    · exact hstep true ht
  | @allR Γ₀ Δ₀ x φ hΓf hΔf _ ih =>
    intro a hΓ
    have hbranch : ∀ b : Bool, φ.eval (updateEnv a x b) = false →
        ∃ δ ∈ QBF.all x φ :: Δ₀, δ.eval a = true := by
      intro b hb
      have hprem : ∀ γ ∈ Γ₀, γ.eval (updateEnv a x b) = true := by
        intro γ hγ
        rw [hΓf γ hγ a b]
        exact hΓ γ hγ
      rcases ih (updateEnv a x b) hprem with ⟨δ, hδ, hev⟩
      cases hδ with
      | head =>
        rw [hb] at hev
        cases hev
      | tail _ hδ' =>
        rw [hΔf δ hδ' a b] at hev
        exact ⟨δ, .tail _ hδ', hev⟩
    cases h0 : φ.eval (updateEnv a x false) with
    | false => exact hbranch false h0
    | true =>
      cases h1 : φ.eval (updateEnv a x true) with
      | false => exact hbranch true h1
      | true =>
        exact ⟨.all x φ, .head _, by simp only [QBF.eval, h0, h1]; rfl⟩

/-! ### Cut-Chain Simulation of Induction -/

/-- Cut-chain simulation of length-`n` induction in `G`: given a base derivation `Γ ⊢ A 0` and
step derivations `A k, Γ ⊢ A (k + 1)` for `k < n`, derive `Γ ⊢ A n` via `n` cuts. -/
def fullG_chain (Γ : List QBF) (A : Nat → QBF) :
    (n : Nat) → FullGProof Γ [A 0] →
    (∀ k, k < n → FullGProof (A k :: Γ) [A (k + 1)]) → FullGProof Γ [A n]
  | 0, base, _ => base
  | n + 1, base, step =>
    let prev : FullGProof Γ [A n] :=
      fullG_chain Γ A n base (fun k hk => step k (Nat.lt_succ_of_lt hk))
    let prevW : FullGProof Γ [A n, A (n + 1)] :=
      FullGProof.weak (Γ := Γ) (Δ := [A n]) (Γ' := Γ) (Δ' := [A n, A (n + 1)])
        (fun _ h => h)
        (fun _ h => by cases h with | head => exact .head _ | tail _ h' => nomatch h')
        prev
    FullGProof.cut (A n) prevW (step n (Nat.lt_succ_self n))

/-- Linear proof-size bound for `fullG_chain`: if each inductive step has size at most `S`, then
the chained derivation of `Γ ⊢ A n` has size at most `base.size + n * (S + 2)`. -/
theorem fullG_chain_size (Γ : List QBF) (A : Nat → QBF) (n : Nat)
    (base : FullGProof Γ [A 0])
    (step : ∀ k, k < n → FullGProof (A k :: Γ) [A (k + 1)])
    (S : Nat) (hS : ∀ k (hk : k < n), (step k hk).size ≤ S) :
    (fullG_chain Γ A n base step).size ≤ base.size + n * (S + 2) := by
  induction n with
  | zero =>
    simp only [fullG_chain, Nat.zero_mul, Nat.add_zero]
    exact Nat.le_refl _
  | succ n ih =>
    have hprev := ih (fun k hk => step k (Nat.lt_succ_of_lt hk))
      (fun k hk => hS k (Nat.lt_succ_of_lt hk))
    have hlast := hS n (Nat.lt_succ_self n)
    change (fullG_chain Γ A n base (fun k hk => step k (Nat.lt_succ_of_lt hk))).size + 1 +
        (step n (Nat.lt_succ_self n)).size + 1 ≤
      base.size + (n + 1) * (S + 2)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Soundness corollary for `fullG_chain`: under any assignment satisfying `Γ`, the formula `A n`
evaluates to `true`. -/
theorem fullG_chain_sound (Γ : List QBF) (A : Nat → QBF) (n : Nat)
    (base : FullGProof Γ [A 0])
    (step : ∀ k, k < n → FullGProof (A k :: Γ) [A (k + 1)])
    (a : Nat → Bool) (hΓ : ∀ γ ∈ Γ, γ.eval a = true) :
    (A n).eval a = true := by
  rcases fullG_sound (fullG_chain Γ A n base step) a hΓ with ⟨δ, hδ, hev⟩
  cases hδ with
  | head => exact hev
  | tail _ hnil => nomatch hnil

/-! ### Concrete Sanity Example (`∀p ∃q, p ↔ q`) -/

/-- Concrete `G`-derivation of `∀p ∃q, (p ∧ q) ∨ (¬p ∧ ¬q)` (`∀p ∃q, p ↔ q`), exercising
universal and existential quantifier rules, constant witnesses, cut, and propositional rules. -/
def fullG_iff_self_proof :
    FullGProof []
      [QBF.all 0 (.ex 1 (.or (.and (.var 0) (.var 1)) (.and (.neg (.var 0)) (.neg (.var 1)))))] :=
  let body : QBF := .or (.and (.var 0) (.var 1)) (.and (.neg (.var 0)) (.neg (.var 1)))
  let pTrue : FullGProof [.var 0] [.ex 1 body] :=
    .exR 1 (.const true) body (QBF.freeFor_const 1 true body)
      (.orR (.and (.var 0) (.const true)) (.and (.neg (.var 0)) (.neg (.const true)))
        (.weak (fun _ h => h) (fun _ h => by cases h with | head => exact .head _ | tail _ h' => nomatch h')
          (.andR (.var 0) (.const true) (.ax (.var 0))
            (.weak (Γ := []) (fun _ h => nomatch h) (fun _ h => h) .constR))))
  let pFalse : FullGProof [] [.var 0, .ex 1 body] :=
    .weak (fun _ h => h) (fun _ h => by
        cases h with
        | head => exact .tail _ (.head _)
        | tail _ h' => cases h' with | head => exact .head _ | tail _ h'' => nomatch h'')
      (.exR 1 (.const false) body (QBF.freeFor_const 1 false body)
        (.orR (.and (.var 0) (.const false)) (.and (.neg (.var 0)) (.neg (.const false)))
          (.weak (fun _ h => h) (fun _ h => .tail _ h)
            (.andR (.neg (.var 0)) (.neg (.const false)) (.negR (.var 0) (.ax (.var 0)))
              (.weak (fun _ h => h) (fun _ h => by
                  cases h with | head => exact .head _ | tail _ h' => nomatch h')
                (.negR (.const false) .constL))))))
  .allR 0 (.ex 1 body) (fun _ h => nomatch h) (fun _ h => nomatch h) (.cut (.var 0) pFalse pTrue)

/-- Exact inference count of `fullG_iff_self_proof`, verified definitionally. -/
theorem fullG_iff_self_proof_size : fullG_iff_self_proof.size = 19 := rfl

/-! ### Propositional Translation `U¹₂ → G` (Krajíček–Pudlák) -/

/-- Evenness of `s * (s + 1)`: `2 * (s * (s + 1) / 2) = s * (s + 1)`. -/
theorem two_mul_tri_div (s : Nat) : 2 * (s * (s + 1) / 2) = s * (s + 1) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.mul_add, ih]

/-- Injective Cantor-pairing encoding of string bit variable `(X, i)` as a propositional variable
index in `QBF`. -/
def strBitVar (X i : Nat) : Nat := (X + i) * (X + i + 1) / 2 + X

/-- Injectivity of `strBitVar`. -/
theorem strBitVar_inj {X₁ i₁ X₂ i₂ : Nat} (h : strBitVar X₁ i₁ = strBitVar X₂ i₂) :
    X₁ = X₂ ∧ i₁ = i₂ := by
  dsimp only [strBitVar] at h
  have hlt : ∀ a b c d, a + b < c + d →
      (a + b) * (a + b + 1) / 2 + a < (c + d) * (c + d + 1) / 2 + c := by
    intro a b c d hlt
    have h1 : (a + b + 1) * (a + b + 2) ≤ (c + d) * (c + d + 1) :=
      Nat.mul_le_mul hlt (Nat.succ_le_succ hlt)
    have h2 : 2 * ((a + b) * (a + b + 1) / 2 + a) < 2 * ((c + d) * (c + d + 1) / 2 + c) := by
      have ht1 := two_mul_tri_div (a + b)
      have ht2 := two_mul_tri_div (c + d)
      have h3 : (a + b) * (a + b + 1) + 2 * a < (a + b + 1) * (a + b + 2) := by
        have : (a + b + 1) * (a + b + 2) = (a + b) * (a + b + 1) + 2 * (a + b) + 2 := by ring
        omega
      omega
    omega
  rcases Nat.lt_trichotomy (X₁ + i₁) (X₂ + i₂) with h1 | hs | h2
  · exact absurd h (Nat.ne_of_lt (hlt X₁ i₁ X₂ i₂ h1))
  · rw [hs] at h
    have hX : X₁ = X₂ := by omega
    exact ⟨hX, by omega⟩
  · exact absurd h.symm (Nat.ne_of_lt (hlt X₂ i₂ X₁ i₁ h2))

/-- Right-nested conjunction of a list of QBFs. -/
def qbfBigAnd : List QBF → QBF
  | [] => .const true
  | φ :: fs => .and φ (qbfBigAnd fs)

/-- Right-nested disjunction of a list of QBFs. -/
def qbfBigOr : List QBF → QBF
  | [] => .const false
  | φ :: fs => .or φ (qbfBigOr fs)

/-- Block of `m` existential Boolean quantifiers binding `strBitVar X 0, …, strBitVar X (m - 1)`. -/
def qbfExBlock (X : Nat) : Nat → QBF → QBF
  | 0, φ => φ
  | k + 1, φ => .ex (strBitVar X k) (qbfExBlock X k φ)

/-- Top-down block substitution replacing `strBitVar X k` by `F k` for `0 ≤ k < m`. -/
def qbfSubstBlock (X : Nat) : Nat → (Nat → QBF) → QBF → QBF
  | 0, _, φ => φ
  | k + 1, F, φ => qbfSubstBlock X k F (φ.substF (strBitVar X k) (F k))

/-- Propositional translation `‖φ‖_{ρ, L}` of a `Σ^B_0` formula `φ` at fixed number assignment `ρ`
and string-length profile `L`. -/
def transS0 (ρ L : Nat → Nat) : SigmaB0Form → QBF
  | .eq t₁ t₂ => .const (decide (t₁.evalLen ρ L = t₂.evalLen ρ L))
  | .le t₁ t₂ => .const (decide (t₁.evalLen ρ L ≤ t₂.evalLen ρ L))
  | .lt t₁ t₂ => .const (decide (t₁.evalLen ρ L < t₂.evalLen ρ L))
  | .mem t X =>
      let k := t.evalLen ρ L
      if k < L X then .var (strBitVar X k) else .const false
  | .const b => .const b
  | .neg φ => .neg (transS0 ρ L φ)
  | .and φ ψ => .and (transS0 ρ L φ) (transS0 ρ L ψ)
  | .or φ ψ => .or (transS0 ρ L φ) (transS0 ρ L ψ)
  | .bAll x b φ => qbfBigAnd ((List.range (b.evalLen ρ L)).map fun v => transS0 (updateEnv ρ x v) L φ)
  | .bEx x b φ => qbfBigOr ((List.range (b.evalLen ρ L)).map fun v => transS0 (updateEnv ρ x v) L φ)

/-- Propositional translation `‖δ‖_{ρ, L}` of a `Σ¹_1` formula `δ` into a quantified Boolean
formula: a `Σ^B_0` formula translates via `transS0`, and `∃X ≤ t, φ` translates to an existential
block over the `t.evalLen ρ L` bit variables of `X`. -/
def transSig11 (ρ L : Nat → Nat) : Sig11 → QBF
  | .s0 φ => transS0 ρ L φ
  | .ex X t φ =>
      let m := t.evalLen ρ L
      qbfExBlock X m (transS0 ρ (updateEnv L X m) φ)

/-- `qbfBigAnd` preserves quantifier-freeness. -/
theorem qbfBigAnd_isQF : ∀ fs : List QBF, (∀ f ∈ fs, f.IsQF) → (qbfBigAnd fs).IsQF
  | [], _ => trivial
  | f :: fs, h => ⟨h f List.mem_cons_self, qbfBigAnd_isQF fs fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

/-- `qbfBigOr` preserves quantifier-freeness. -/
theorem qbfBigOr_isQF : ∀ fs : List QBF, (∀ f ∈ fs, f.IsQF) → (qbfBigOr fs).IsQF
  | [], _ => trivial
  | f :: fs, h => ⟨h f List.mem_cons_self, qbfBigOr_isQF fs fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

/-- Every translated `Σ^B_0` formula is quantifier-free. -/
theorem transS0_isQF (ρ L : Nat → Nat) : ∀ φ : SigmaB0Form, (transS0 ρ L φ).IsQF
  | .eq _ _ | .le _ _ | .lt _ _ | .const _ => trivial
  | .mem t X => by
      dsimp only [transS0]
      rcases Decidable.em (t.evalLen ρ L < L X) with h | h
      · simp only [h, ite_true]; trivial
      · simp only [h, ite_false]; trivial
  | .neg φ => transS0_isQF ρ L φ
  | .and φ ψ | .or φ ψ => ⟨transS0_isQF ρ L φ, transS0_isQF ρ L ψ⟩
  | .bAll x b φ => qbfBigAnd_isQF _ fun g hg => by
      rcases List.mem_map.mp hg with ⟨v, _, rfl⟩
      exact transS0_isQF (updateEnv ρ x v) L φ
  | .bEx x b φ => qbfBigOr_isQF _ fun g hg => by
      rcases List.mem_map.mp hg with ⟨v, _, rfl⟩
      exact transS0_isQF (updateEnv ρ x v) L φ

/-- Formula substitution preserves quantifier-freeness when both formulas are quantifier-free. -/
theorem QBF.substF_isQF {x : Nat} {ψ : QBF} (hψ : ψ.IsQF) :
    ∀ (φ : QBF), φ.IsQF → (φ.substF x ψ).IsQF
  | .var i, _ => by
      dsimp only [QBF.substF]
      rcases Decidable.em (i = x) with rfl | h
      · simp only [ite_true]; exact hψ
      · simp only [h, ite_false]; trivial
  | .const _, _ => trivial
  | .neg φ, h => QBF.substF_isQF hψ φ h
  | .and φ₁ φ₂, ⟨h₁, h₂⟩ => ⟨QBF.substF_isQF hψ φ₁ h₁, QBF.substF_isQF hψ φ₂ h₂⟩
  | .or φ₁ φ₂, ⟨h₁, h₂⟩ => ⟨QBF.substF_isQF hψ φ₁ h₁, QBF.substF_isQF hψ φ₂ h₂⟩

/-- Evaluation of `qbfBigAnd`. -/
theorem eval_qbfBigAnd (a : Nat → Bool) : ∀ fs : List QBF,
    (qbfBigAnd fs).eval a = fs.all fun f => f.eval a
  | [] => rfl
  | f :: fs => by
      show (f.eval a && (qbfBigAnd fs).eval a) = (f.eval a && fs.all fun g => g.eval a)
      rw [eval_qbfBigAnd a fs]

/-- Evaluation of `qbfBigOr`. -/
theorem eval_qbfBigOr (a : Nat → Bool) : ∀ fs : List QBF,
    (qbfBigOr fs).eval a = fs.any fun f => f.eval a
  | [] => rfl
  | f :: fs => by
      show (f.eval a || (qbfBigOr fs).eval a) = (f.eval a || fs.any fun g => g.eval a)
      rw [eval_qbfBigOr a fs]

/-- `NumTerm.evalLen` agrees with `NumTerm.eval` whenever `σ` has length profile `L`. -/
theorem evalLen_eq_eval {ρ L : Nat → Nat} {σ : Nat → Word} (hL : ∀ X, (σ X).length = L X)
    (t : NumTerm) : t.evalLen ρ L = t.eval ρ σ := by
  dsimp only [NumTerm.eval]; congr 1; funext X; exact (hL X).symm

/-- **Semantic faithfulness of `transS0`:** under any assignment `a` encoding the bits of `σ`,
the QBF translation `transS0 ρ L φ` evaluates to `satSigmaB0 ρ σ φ`. -/
theorem eval_transS0 (ρ L : Nat → Nat) (σ : Nat → Word) (a : Nat → Bool)
    (hL : ∀ X, (σ X).length = L X)
    (ha : ∀ X i, i < L X → a (strBitVar X i) = OracleCircuit.lookup (σ X) i) :
    ∀ φ : SigmaB0Form, (transS0 ρ L φ).eval a = satSigmaB0 ρ σ φ
  | .eq t₁ t₂ => by
      show decide (t₁.evalLen ρ L = t₂.evalLen ρ L) = decide (t₁.eval ρ σ = t₂.eval ρ σ)
      rw [evalLen_eq_eval hL t₁, evalLen_eq_eval hL t₂]
  | .le t₁ t₂ => by
      show decide (t₁.evalLen ρ L ≤ t₂.evalLen ρ L) = decide (t₁.eval ρ σ ≤ t₂.eval ρ σ)
      rw [evalLen_eq_eval hL t₁, evalLen_eq_eval hL t₂]
  | .lt t₁ t₂ => by
      show decide (t₁.evalLen ρ L < t₂.evalLen ρ L) = decide (t₁.eval ρ σ < t₂.eval ρ σ)
      rw [evalLen_eq_eval hL t₁, evalLen_eq_eval hL t₂]
  | .mem t X => by
      have ht := evalLen_eq_eval (ρ := ρ) hL t
      dsimp only [transS0, satSigmaB0]
      rcases Decidable.em (t.evalLen ρ L < L X) with hk | hk
      · simp only [hk, ite_true, QBF.eval]; rw [ha X _ hk, ht]
      · simp only [hk, ite_false, QBF.eval]
        have hge : (σ X).length ≤ t.eval ρ σ := by rw [hL X, ← ht]; exact Nat.le_of_not_lt hk
        dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_none hge]; rfl
  | .const _ => rfl
  | .neg φ => congrArg (!·) (eval_transS0 ρ L σ a hL ha φ)
  | .and φ ψ => congrArg₂ (· && ·) (eval_transS0 ρ L σ a hL ha φ) (eval_transS0 ρ L σ a hL ha ψ)
  | .or φ ψ => congrArg₂ (· || ·) (eval_transS0 ρ L σ a hL ha φ) (eval_transS0 ρ L σ a hL ha ψ)
  | .bAll x b φ => by
      dsimp only [transS0, satSigmaB0]
      rw [eval_qbfBigAnd, List.all_map, evalLen_eq_eval hL b]
      apply congrArg (List.all _); funext v
      exact eval_transS0 (updateEnv ρ x v) L σ a hL ha φ
  | .bEx x b φ => by
      dsimp only [transS0, satSigmaB0]
      rw [eval_qbfBigOr, List.any_map, evalLen_eq_eval hL b]
      apply congrArg (List.any _); funext v
      exact eval_transS0 (updateEnv ρ x v) L σ a hL ha φ

/-- `NumTerm.mapVar` commutes with `NumTerm.evalLen`. -/
theorem evalLen_mapVar (ren : Nat → Nat) (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ y, y ≤ t.maxVar → ρ₁ (ren y) = ρ₂ y) →
      (t.mapVar ren).evalLen ρ₁ L = t.evalLen ρ₂ L
  | .var y, h => h y (Nat.le_refl y)
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add t₁ t₂, h =>
      congrArg₂ (· + ·)
        (evalLen_mapVar ren ρ₁ ρ₂ L t₁ fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (evalLen_mapVar ren ρ₁ ρ₂ L t₂ fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
  | .mul t₁ t₂, h =>
      congrArg₂ (· * ·)
        (evalLen_mapVar ren ρ₁ ρ₂ L t₁ fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (evalLen_mapVar ren ρ₁ ρ₂ L t₂ fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))

/-- `transS0` is invariant under capture-avoiding bound-variable freshening. -/
theorem transS0_freshen (L : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat) (ρ₁ ρ₂ : Nat → Nat),
      (∀ y, y ≤ φ.maxVar → ren y < next ∧ ρ₁ (ren y) = ρ₂ y) →
      transS0 ρ₁ L (φ.freshen ren next).1 = transS0 ρ₂ L φ
  | .eq t₁ t₂, ren, _, ρ₁, ρ₂, h | .le t₁ t₂, ren, _, ρ₁, ρ₂, h | .lt t₁ t₂, ren, _, ρ₁, ρ₂, h => by
      dsimp only [SigmaB0Form.freshen, transS0]
      rw [evalLen_mapVar ren ρ₁ ρ₂ L t₁ fun y hy => (h y (Nat.le_trans hy (Nat.le_max_left _ _))).2,
        evalLen_mapVar ren ρ₁ ρ₂ L t₂ fun y hy => (h y (Nat.le_trans hy (Nat.le_max_right _ _))).2]
  | .mem t X, ren, _, ρ₁, ρ₂, h => by
      dsimp only [SigmaB0Form.freshen, transS0]
      rw [evalLen_mapVar ren ρ₁ ρ₂ L t fun y hy => (h y hy).2]
  | .const _, _, _, _, _, _ => rfl
  | .neg φ, ren, next, ρ₁, ρ₂, h =>
      congrArg QBF.neg (transS0_freshen L φ ren next ρ₁ ρ₂ h)
  | .and φ ψ, ren, next, ρ₁, ρ₂, h | .or φ ψ, ren, next, ρ₁, ρ₂, h => by
      dsimp only [SigmaB0Form.freshen, transS0]
      have h1 := transS0_freshen L φ ren next ρ₁ ρ₂ fun y hy =>
        h y (Nat.le_trans hy (Nat.le_max_left _ _))
      have hle := φ.freshen_le_snd ren next
      have h2 := transS0_freshen L ψ ren (φ.freshen ren next).2 ρ₁ ρ₂ fun y hy =>
        let p := h y (Nat.le_trans hy (Nat.le_max_right _ _))
        ⟨Nat.lt_of_lt_of_le p.1 hle, p.2⟩
      rw [h1, h2]
  | .bAll x b φ, ren, next, ρ₁, ρ₂, h | .bEx x b φ, ren, next, ρ₁, ρ₂, h => by
      dsimp only [SigmaB0Form.freshen, transS0]
      have hb : (b.mapVar ren).evalLen ρ₁ L = b.evalLen ρ₂ L :=
        evalLen_mapVar ren ρ₁ ρ₂ L b fun y hy =>
          (h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))).2
      rw [hb]
      congr 1; apply List.map_congr_left; intro v _
      refine transS0_freshen L φ (updateEnv ren x next) (next + 1)
        (updateEnv ρ₁ next v) (updateEnv ρ₂ x v) fun y hy => ?_
      rcases Decidable.em (y = x) with rfl | hyx
      · rw [updateEnv_same, updateEnv_same, updateEnv_same]; exact ⟨Nat.lt_succ_self _, rfl⟩
      · have p := h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
        rw [updateEnv_ne _ _ hyx, updateEnv_ne _ _ hyx, updateEnv_ne _ _ (Nat.ne_of_lt p.1)]
        exact ⟨Nat.lt_succ_of_lt p.1, p.2⟩

/-- `NumTerm.substNum` commutes with `NumTerm.evalLen`. -/
theorem evalLen_substNum (x : Nat) (s : NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, (t.substNum x s).evalLen ρ L = t.evalLen (updateEnv ρ x (s.evalLen ρ L)) L
  | .var y => by
      dsimp only [NumTerm.substNum]
      rcases Decidable.em (y = x) with rfl | hyx
      · simp only [ite_true, NumTerm.evalLen, updateEnv_same]
      · simp only [hyx, ite_false, NumTerm.evalLen, updateEnv_ne _ _ hyx]
  | .zero | .one | .len _ => rfl
  | .add t₁ t₂ => congrArg₂ (· + ·) (evalLen_substNum x s ρ L t₁) (evalLen_substNum x s ρ L t₂)
  | .mul t₁ t₂ => congrArg₂ (· * ·) (evalLen_substNum x s ρ L t₁) (evalLen_substNum x s ρ L t₂)

/-- Raw number substitution commutes with `transS0` on formulas whose bound variables avoid `s`. -/
theorem transS0_substNumRaw (x : Nat) (s : NumTerm) (L : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat), φ.boundVarsGe (s.maxVar + 1) →
      transS0 ρ L (φ.substNumRaw x s) = transS0 (updateEnv ρ x (s.evalLen ρ L)) L φ
  | .eq t₁ t₂, ρ, _ | .le t₁ t₂, ρ, _ | .lt t₁ t₂, ρ, _ => by
      dsimp only [SigmaB0Form.substNumRaw, transS0]
      rw [evalLen_substNum, evalLen_substNum]
  | .mem t X, ρ, _ => by
      dsimp only [SigmaB0Form.substNumRaw, transS0]
      rw [evalLen_substNum]
  | .const _, _, _ => rfl
  | .neg φ, ρ, h => congrArg QBF.neg (transS0_substNumRaw x s L φ ρ h)
  | .and φ ψ, ρ, ⟨h₁, h₂⟩ =>
      congrArg₂ QBF.and (transS0_substNumRaw x s L φ ρ h₁) (transS0_substNumRaw x s L ψ ρ h₂)
  | .or φ ψ, ρ, ⟨h₁, h₂⟩ =>
      congrArg₂ QBF.or (transS0_substNumRaw x s L φ ρ h₁) (transS0_substNumRaw x s L ψ ρ h₂)
  | .bAll z b φ, ρ, ⟨hz, hφ⟩ | .bEx z b φ, ρ, ⟨hz, hφ⟩ => by
      dsimp only [SigmaB0Form.substNumRaw, transS0]
      rcases Decidable.em (z = x) with rfl | hzx
      · simp only [ite_true, evalLen_substNum]
        congr 1; apply List.map_congr_left; intro v _; rw [updateEnv_idem]
      · simp only [hzx, ite_false, evalLen_substNum]
        congr 1; apply List.map_congr_left; intro v _
        rw [transS0_substNumRaw x s L φ (updateEnv ρ z v) hφ,
          evalLen_update_fresh z v ρ L s (Nat.lt_of_succ_le hz),
          updateEnv_comm ρ _ _ (Ne.symm hzx)]

/-- Monotonicity of `SigmaB0Form.boundVarsGe` in the lower bound. -/
theorem boundVarsGe_mono' {m₁ m₂ : Nat} (hm : m₁ ≤ m₂) :
    ∀ φ : SigmaB0Form, φ.boundVarsGe m₂ → φ.boundVarsGe m₁
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => trivial
  | .neg φ, h => boundVarsGe_mono' hm φ h
  | .and φ ψ, ⟨h₁, h₂⟩ | .or φ ψ, ⟨h₁, h₂⟩ =>
      ⟨boundVarsGe_mono' hm φ h₁, boundVarsGe_mono' hm ψ h₂⟩
  | .bAll _ _ φ, ⟨hx, hφ⟩ | .bEx _ _ φ, ⟨hx, hφ⟩ =>
      ⟨Nat.le_trans hm hx, boundVarsGe_mono' hm φ hφ⟩

/-- Capture-avoiding number substitution commutes exactly with `transS0`. -/
theorem transS0_substNum (x : Nat) (s : NumTerm) (φ : SigmaB0Form) (ρ L : Nat → Nat) :
    transS0 ρ L (φ.substNum x s) = transS0 (updateEnv ρ x (s.evalLen ρ L)) L φ := by
  dsimp only [SigmaB0Form.substNum]
  let next := max φ.maxVar s.maxVar + 1
  have hbv : (φ.freshen id next).1.boundVarsGe (s.maxVar + 1) :=
    boundVarsGe_mono' (by dsimp only [next]; omega) _ (φ.freshen_boundVarsGe id next)
  rw [transS0_substNumRaw x s L _ ρ hbv]
  exact transS0_freshen L φ id next _ _ fun y hy => ⟨by dsimp only [id, next]; omega, rfl⟩

/-- `transS0` is unchanged by updating a number variable above `φ.maxVar`. -/
theorem transS0_update_fresh (y v : Nat) (ρ L : Nat → Nat) :
    ∀ φ : SigmaB0Form, φ.maxVar < y → transS0 (updateEnv ρ y v) L φ = transS0 ρ L φ
  | .eq t₁ t₂, hy | .le t₁ t₂, hy | .lt t₁ t₂, hy => by
      dsimp only [transS0]
      rw [evalLen_update_fresh y v ρ L t₁ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hy),
        evalLen_update_fresh y v ρ L t₂ (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hy)]
  | .mem t X, hy => by
      dsimp only [transS0]; rw [evalLen_update_fresh y v ρ L t hy]
  | .const _, _ => rfl
  | .neg φ, hy => congrArg QBF.neg (transS0_update_fresh y v ρ L φ hy)
  | .and φ ψ, hy =>
      congrArg₂ QBF.and
        (transS0_update_fresh y v ρ L φ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hy))
        (transS0_update_fresh y v ρ L ψ (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hy))
  | .or φ ψ, hy =>
      congrArg₂ QBF.or
        (transS0_update_fresh y v ρ L φ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hy))
        (transS0_update_fresh y v ρ L ψ (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hy))
  | .bAll x b φ, hy | .bEx x b φ, hy => by
      dsimp only [transS0]
      have hxy : x ≠ y := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hy)
      have hb := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hy
      have hφ := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hy
      rw [evalLen_update_fresh y v ρ L b hb]
      congr 1; apply List.map_congr_left; intro u _
      rw [updateEnv_comm ρ _ _ (Ne.symm hxy), transS0_update_fresh y v (updateEnv ρ x u) L φ hφ]

/-- `transS0` does not depend on `L Z` when `Z` does not occur in `φ`. -/
theorem transS0_updateLen_unused (Z m : Nat) (ρ L : Nat → Nat) :
    ∀ φ : SigmaB0Form, φ.hasStrVar Z = false → transS0 ρ (updateEnv L Z m) φ = transS0 ρ L φ
  | .eq t₁ t₂, h | .le t₁ t₂, h | .lt t₁ t₂, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [transS0]
      rw [evalLen_updateStr_unused Z m ρ L t₁ h.1, evalLen_updateStr_unused Z m ρ L t₂ h.2]
  | .mem t X, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      dsimp only [transS0]
      rw [evalLen_updateStr_unused Z m ρ L t h.1, updateEnv_ne L m h.2]
  | .const _, _ => rfl
  | .neg φ, h => congrArg QBF.neg (transS0_updateLen_unused Z m ρ L φ h)
  | .and φ ψ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ QBF.and (transS0_updateLen_unused Z m ρ L φ h.1)
        (transS0_updateLen_unused Z m ρ L ψ h.2)
  | .or φ ψ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ QBF.or (transS0_updateLen_unused Z m ρ L φ h.1)
        (transS0_updateLen_unused Z m ρ L ψ h.2)
  | .bAll x b φ, h | .bEx x b φ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [transS0]; rw [evalLen_updateStr_unused Z m ρ L b h.1]
      congr 1; apply List.map_congr_left; intro v _
      exact transS0_updateLen_unused Z m (updateEnv ρ x v) L φ h.2

/-- Every bit variable of an unused string `Z` is semantically fresh in `transS0 ρ L φ`. -/
theorem transS0_varFresh_of_unused (Z k : Nat) (ρ L : Nat → Nat) :
    ∀ φ : SigmaB0Form, φ.hasStrVar Z = false → (transS0 ρ L φ).VarFresh (strBitVar Z k)
  | .eq _ _, _, _, _ | .le _ _, _, _, _ | .lt _ _, _, _, _ | .const _, _, _, _ => rfl
  | .mem t X, h, a, b => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      dsimp only [transS0]
      rcases Decidable.em (t.evalLen ρ L < L X) with hk | hk
      · simp only [hk, ite_true, QBF.eval]
        have hne : strBitVar X (t.evalLen ρ L) ≠ strBitVar Z k := fun heq =>
          h.2 (strBitVar_inj heq).1
        exact updateEnv_ne a b hne
      · simp only [hk, ite_false, QBF.eval]
  | .neg φ, h, a, b => congrArg (!·) (transS0_varFresh_of_unused Z k ρ L φ h a b)
  | .and φ ψ, h, a, b => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ (· && ·) (transS0_varFresh_of_unused Z k ρ L φ h.1 a b)
        (transS0_varFresh_of_unused Z k ρ L ψ h.2 a b)
  | .or φ ψ, h, a, b => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      exact congrArg₂ (· || ·) (transS0_varFresh_of_unused Z k ρ L φ h.1 a b)
        (transS0_varFresh_of_unused Z k ρ L ψ h.2 a b)
  | .bAll x b φ, h, a, bv => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [transS0]; rw [eval_qbfBigAnd, eval_qbfBigAnd, List.all_map, List.all_map]
      apply congrArg (List.all _); funext v
      exact transS0_varFresh_of_unused Z k (updateEnv ρ x v) L φ h.2 a bv
  | .bEx x b φ, h, a, bv => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [transS0]; rw [eval_qbfBigOr, eval_qbfBigOr, List.any_map, List.any_map]
      apply congrArg (List.any _); funext v
      exact transS0_varFresh_of_unused Z k (updateEnv ρ x v) L φ h.2 a bv

/-- Freshness of a variable in `qbfExBlock`. -/
theorem qbfExBlock_varFresh (X m v : Nat) (φ : QBF) (h : φ.VarFresh v) :
    (qbfExBlock X m φ).VarFresh v := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro a b
    dsimp only [qbfExBlock, QBF.eval]
    rcases Decidable.em (strBitVar X m = v) with heq | hne
    · rw [heq, updateEnv_idem, updateEnv_idem]
    · rw [updateEnv_comm a _ _ (Ne.symm hne), updateEnv_comm a _ _ (Ne.symm hne), ih, ih]

/-- Freshness of any bound variable `strBitVar X k` (`k < m`) in `qbfExBlock X m φ`. -/
theorem qbfExBlock_varFresh_bound (X : Nat) :
    ∀ (m k : Nat) (φ : QBF), k < m → (qbfExBlock X m φ).VarFresh (strBitVar X k)
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, k, φ, hk => by
      intro a b
      dsimp only [qbfExBlock, QBF.eval]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · have hne : strBitVar X m ≠ strBitVar X k := fun heq =>
          Nat.ne_of_gt hlt (strBitVar_inj heq).2
        rw [updateEnv_comm a _ _ (Ne.symm hne), updateEnv_comm a _ _ (Ne.symm hne),
          qbfExBlock_varFresh_bound X m k φ hlt, qbfExBlock_varFresh_bound X m k φ hlt]
      · rw [updateEnv_idem, updateEnv_idem]

/-- `transSig11` freshness from syntactic string-variable absence (`Sig11.hasStrVar`). -/
theorem transSig11_varFresh (Z k : Nat) (ρ L : Nat → Nat) :
    ∀ δ : Sig11, δ.hasStrVar Z = false → (transSig11 ρ L δ).VarFresh (strBitVar Z k)
  | .s0 φ, h => transS0_varFresh_of_unused Z k ρ L φ h
  | .ex X t φ, h => by
      have h' : (decide (X = Z) || (t.hasStrVar Z || φ.hasStrVar Z)) = false := h
      simp only [Bool.or_eq_false_iff] at h'
      exact qbfExBlock_varFresh X _ _ _ (transS0_varFresh_of_unused Z k ρ _ φ h'.2.2)

/-- Substituting a variable outside `strBitVar X 0, …, strBitVar X (m - 1)` passes under
`qbfExBlock X m`. -/
theorem qbfExBlock_substF (X : Nat) (x : Nat) (ψ : QBF) :
    ∀ (m : Nat) (φ : QBF), (∀ j < m, strBitVar X j ≠ x) →
      (qbfExBlock X m φ).substF x ψ = qbfExBlock X m (φ.substF x ψ)
  | 0, _, _ => rfl
  | m + 1, φ, hne => by
      dsimp only [qbfExBlock, QBF.substF]
      have hm : strBitVar X m ≠ x := hne m (Nat.lt_succ_self m)
      simp only [hm, ite_false]
      exact congrArg (QBF.ex (strBitVar X m))
        (qbfExBlock_substF X x ψ m φ fun j hj => hne j (Nat.lt_succ_of_lt hj))

/-- Capture-freedom of `ψ` for `x` in `qbfExBlock X m φ` when `φ` is quantifier-free and `ψ` is
fresh for `strBitVar X 0, …, strBitVar X (m - 1)`. -/
theorem qbfExBlock_freeFor (X x : Nat) (ψ : QBF) :
    ∀ (m : Nat) (φ : QBF), φ.IsQF → (∀ j < m, strBitVar X j ≠ x ∧ ψ.VarFresh (strBitVar X j)) →
      QBF.FreeFor x ψ (qbfExBlock X m φ)
  | 0, φ, hqf, _ => QBF.freeFor_of_qf x ψ φ hqf
  | m + 1, φ, hqf, h =>
      QBF.freeFor_ex (h m (Nat.lt_succ_self m)).1 (h m (Nat.lt_succ_self m)).2
        (qbfExBlock_freeFor X x ψ m φ hqf fun j hj => h j (Nat.lt_succ_of_lt hj))

/-- Introduce a block of `m` existential quantifiers with witness formulas `F 0, …, F (m - 1)` in
`m` `FullGProof.exR` steps. -/
def fullG_exBlock_intro (X : Nat) (F : Nat → QBF) (hFqf : ∀ k, (F k).IsQF)
    (hFfresh : ∀ k j, (F k).VarFresh (strBitVar X j)) :
    ∀ (m : Nat) {Γ Δ : List QBF} (φ : QBF) (_ : φ.IsQF),
      FullGProof Γ (qbfSubstBlock X m F φ :: Δ) → FullGProof Γ (qbfExBlock X m φ :: Δ)
  | 0, _, _, _, _, p => p
  | m + 1, _, _, φ, hqf, p =>
      let ih := fullG_exBlock_intro X F hFqf hFfresh m (φ.substF (strBitVar X m) (F m))
        (QBF.substF_isQF (hFqf m) φ hqf) p
      have heq : qbfExBlock X m (φ.substF (strBitVar X m) (F m)) =
          (qbfExBlock X m φ).substF (strBitVar X m) (F m) :=
        (qbfExBlock_substF X (strBitVar X m) (F m) m φ fun _ hj he =>
          Nat.ne_of_lt hj (strBitVar_inj he).2).symm
      have hcap : QBF.FreeFor (strBitVar X m) (F m) (qbfExBlock X m φ) :=
        qbfExBlock_freeFor X (strBitVar X m) (F m) m φ hqf fun j hj =>
          ⟨fun he => Nat.ne_of_lt hj (strBitVar_inj he).2, hFfresh m j⟩
      FullGProof.exR (strBitVar X m) (F m) (qbfExBlock X m φ) hcap (heq ▸ ih)

/-- Size of `fullG_exBlock_intro`: adds exactly `m` inferences. -/
theorem fullG_exBlock_intro_size (X : Nat) (F : Nat → QBF) (hFqf : ∀ k, (F k).IsQF)
    (hFfresh : ∀ k j, (F k).VarFresh (strBitVar X j)) :
    ∀ (m : Nat) {Γ Δ : List QBF} (φ : QBF) (hqf : φ.IsQF)
      (p : FullGProof Γ (qbfSubstBlock X m F φ :: Δ)),
      (fullG_exBlock_intro X F hFqf hFfresh m φ hqf p).size = p.size + m
  | 0, _, _, _, _, _ => rfl
  | m + 1, Γ, Δ, φ, hqf, p => by
      have ih := fullG_exBlock_intro_size X F hFqf hFfresh m
        (φ.substF (strBitVar X m) (F m)) (QBF.substF_isQF (hFqf m) φ hqf) p
      dsimp only [fullG_exBlock_intro]
      have hcast : ∀ {a b : QBF} (he : a = b) (q : FullGProof Γ (a :: Δ)),
          (he ▸ q : FullGProof Γ (b :: Δ)).size = q.size := by
        rintro _ _ rfl _; rfl
      show (FullGProof.exR _ _ _ _ _).size = p.size + (m + 1)
      dsimp only [FullGProof.size]
      rw [hcast, ih, Nat.add_assoc]
      rfl

/-- Eliminate a block of `m` existential quantifiers on the left in `m` `FullGProof.exL` steps. -/
def fullG_exBlock_elim (X : Nat) :
    ∀ (m : Nat) {Γ Δ : List QBF} (φ : QBF),
      (∀ k < m, (∀ γ ∈ Γ, γ.VarFresh (strBitVar X k)) ∧ (∀ δ ∈ Δ, δ.VarFresh (strBitVar X k))) →
      FullGProof (φ :: Γ) Δ → FullGProof (qbfExBlock X m φ :: Γ) Δ
  | 0, _, _, _, _, p => p
  | m + 1, _, _, φ, hf, p =>
      FullGProof.exL (strBitVar X m) (qbfExBlock X m φ)
        (hf m (Nat.lt_succ_self m)).1 (hf m (Nat.lt_succ_self m)).2
        (fullG_exBlock_elim X m φ (fun k hk => hf k (Nat.lt_succ_of_lt hk)) p)

/-- Size of `fullG_exBlock_elim`: adds exactly `m` inferences. -/
theorem fullG_exBlock_elim_size (X : Nat) :
    ∀ (m : Nat) {Γ Δ : List QBF} (φ : QBF)
      (hf : ∀ k < m, (∀ γ ∈ Γ, γ.VarFresh (strBitVar X k)) ∧
        (∀ δ ∈ Δ, δ.VarFresh (strBitVar X k)))
      (p : FullGProof (φ :: Γ) Δ),
      (fullG_exBlock_elim X m φ hf p).size = p.size + m
  | 0, _, _, _, _, _ => rfl
  | m + 1, _, _, φ, hf, p => by
      show (fullG_exBlock_elim X m φ (fun k hk => hf k (Nat.lt_succ_of_lt hk)) p).size + 1 =
        p.size + (m + 1)
      rw [fullG_exBlock_elim_size X m φ _ p, Nat.add_assoc]

/-- Alpha-renaming between two `qbfExBlock`s on distinct string variables `Y ≠ X` in `2 * m + 1`
inferences. -/
def fullG_exBlock_alpha {X Y : Nat} (hXY : Y ≠ X) (m : Nat) (φ : QBF) (hqf : φ.IsQF)
    (hYφ : ∀ k < m, φ.VarFresh (strBitVar Y k)) :
    FullGProof [qbfExBlock Y m (qbfSubstBlock X m (fun k => .var (strBitVar Y k)) φ)]
      [qbfExBlock X m φ] :=
  let φY := qbfSubstBlock X m (fun k => .var (strBitVar Y k)) φ
  let p1 : FullGProof [φY] [qbfExBlock X m φ] :=
    fullG_exBlock_intro X (fun k => .var (strBitVar Y k)) (fun _ => trivial)
      (fun _ _ a b => updateEnv_ne a b fun he => hXY (strBitVar_inj he).1)
      m φ hqf (.ax φY)
  fullG_exBlock_elim Y m φY
    (fun k hk => ⟨fun _ h => absurd h List.not_mem_nil, fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact qbfExBlock_varFresh X m (strBitVar Y k) φ (hYφ k hk)⟩)
    p1

/-- Size of `fullG_exBlock_alpha` is exactly `1 + m + m`. -/
theorem fullG_exBlock_alpha_size {X Y : Nat} (hXY : Y ≠ X) (m : Nat) (φ : QBF) (hqf : φ.IsQF)
    (hYφ : ∀ k < m, φ.VarFresh (strBitVar Y k)) :
    (fullG_exBlock_alpha hXY m φ hqf hYφ).size = 1 + m + m := by
  dsimp only [fullG_exBlock_alpha]
  rw [fullG_exBlock_elim_size]
  have h := fullG_exBlock_intro_size X (fun k => .var (strBitVar Y k)) (fun _ => trivial)
    (fun _ _ a b => updateEnv_ne a b fun he => hXY (strBitVar_inj he).1) m φ hqf
    (.ax (qbfSubstBlock X m (fun k => .var (strBitVar Y k)) φ))
  exact congrArg (· + m) h

/-- Extract the `k`-th conjunct of `qbfBigAnd fs` on the left in at most `2 * fs.length` steps. -/
def fullG_bigAndL : ∀ (fs : List QBF) (k : Nat) (hk : k < fs.length) {Γ Δ : List QBF},
    FullGProof (fs[k] :: Γ) Δ → FullGProof (qbfBigAnd fs :: Γ) Δ
  | [], _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | f :: fs, 0, _, Γ, Δ, p =>
      .andL f (qbfBigAnd fs) (.weak (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) (fun _ h => h) p)
  | f :: fs, k + 1, hk, Γ, Δ, p =>
      let ih := fullG_bigAndL fs k (Nat.lt_of_succ_lt_succ hk) p
      .andL f (qbfBigAnd fs) (.weak (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) (fun _ h => h) ih)

/-- Size bound for `fullG_bigAndL`. -/
theorem fullG_bigAndL_size : ∀ (fs : List QBF) (k : Nat) (hk : k < fs.length) {Γ Δ : List QBF}
    (p : FullGProof (fs[k] :: Γ) Δ), (fullG_bigAndL fs k hk p).size ≤ p.size + 2 * fs.length
  | [], _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | _ :: fs, 0, _, _, _, p => by
      show p.size + 1 + 1 ≤ p.size + 2 * (fs.length + 1); omega
  | _ :: fs, k + 1, hk, _, _, p => by
      have ih := fullG_bigAndL_size fs k (Nat.lt_of_succ_lt_succ hk) p
      show (fullG_bigAndL fs k (Nat.lt_of_succ_lt_succ hk) p).size + 1 + 1 ≤
        p.size + 2 * (fs.length + 1)
      omega

/-- Introduce `qbfBigAnd fs` on the right from indexed derivations of each conjunct. -/
def fullG_bigAndR {Γ Δ : List QBF} : ∀ (fs : List QBF),
    (∀ (i : Nat) (hi : i < fs.length), FullGProof Γ (fs[i] :: Δ)) →
    FullGProof Γ (qbfBigAnd fs :: Δ)
  | [], _ => .weak (fun _ h => absurd h List.not_mem_nil) (fun _ h => by
      rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self) .constR
  | f :: fs, hs =>
      .andR f (qbfBigAnd fs) (hs 0 (Nat.succ_pos _))
        (fullG_bigAndR fs fun i hi => hs (i + 1) (Nat.succ_lt_succ hi))

/-- Size bound for `fullG_bigAndR`. -/
theorem fullG_bigAndR_size {Γ Δ : List QBF} : ∀ (fs : List QBF)
    (hs : ∀ (i : Nat) (hi : i < fs.length), FullGProof Γ (fs[i] :: Δ)) (S : Nat),
    (∀ (i : Nat) (hi : i < fs.length), (hs i hi).size ≤ S) →
    (fullG_bigAndR fs hs).size ≤ fs.length * (S + 1) + 2
  | [], _, _, _ => by
      dsimp only [fullG_bigAndR, FullGProof.size, List.length_nil]; omega
  | f :: fs, hs, S, hS => by
      have h1 := hS 0 (Nat.succ_pos _)
      have ih := fullG_bigAndR_size fs (fun i hi => hs (i + 1) (Nat.succ_lt_succ hi)) S
        (fun i hi => hS (i + 1) (Nat.succ_lt_succ hi))
      show (hs 0 (Nat.succ_pos _)).size + (fullG_bigAndR fs _).size + 1 ≤
        (fs.length + 1) * (S + 1) + 2
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Introduce `qbfBigOr fs` on the right from the `k`-th disjunct in at most `2 * fs.length` steps. -/
def fullG_bigOrR : ∀ (fs : List QBF) (k : Nat) (hk : k < fs.length) {Γ Δ : List QBF},
    FullGProof Γ (fs[k] :: Δ) → FullGProof Γ (qbfBigOr fs :: Δ)
  | [], _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | f :: fs, 0, _, _, _, p =>
      .orR f (qbfBigOr fs) (.weak (fun _ h => h) (fun _ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) p)
  | f :: fs, k + 1, hk, _, _, p =>
      let ih := fullG_bigOrR fs k (Nat.lt_of_succ_lt_succ hk) p
      .orR f (qbfBigOr fs) (.weak (fun _ h => h) (fun _ hδ => by
        rcases List.mem_cons.mp hδ with rfl | h
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) ih)

/-- Size bound for `fullG_bigOrR`. -/
theorem fullG_bigOrR_size : ∀ (fs : List QBF) (k : Nat) (hk : k < fs.length) {Γ Δ : List QBF}
    (p : FullGProof Γ (fs[k] :: Δ)), (fullG_bigOrR fs k hk p).size ≤ p.size + 2 * fs.length
  | [], _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | _ :: fs, 0, _, _, _, p => by show p.size + 1 + 1 ≤ p.size + 2 * (fs.length + 1); omega
  | _ :: fs, k + 1, hk, _, _, p => by
      have ih := fullG_bigOrR_size fs k (Nat.lt_of_succ_lt_succ hk) p
      show (fullG_bigOrR fs k (Nat.lt_of_succ_lt_succ hk) p).size + 1 + 1 ≤
        p.size + 2 * (fs.length + 1)
      omega

/-- Eliminate `qbfBigOr fs` on the left from indexed derivations for each disjunct. -/
def fullG_bigOrL {Γ Δ : List QBF} : ∀ (fs : List QBF),
    (∀ (i : Nat) (hi : i < fs.length), FullGProof (fs[i] :: Γ) Δ) →
    FullGProof (qbfBigOr fs :: Γ) Δ
  | [], _ => .weak (fun _ h => by
      rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (fun _ h => absurd h List.not_mem_nil) .constL
  | f :: fs, hs =>
      .orL f (qbfBigOr fs) (hs 0 (Nat.succ_pos _))
        (fullG_bigOrL fs fun i hi => hs (i + 1) (Nat.succ_lt_succ hi))

/-- Size bound for `fullG_bigOrL`. -/
theorem fullG_bigOrL_size {Γ Δ : List QBF} : ∀ (fs : List QBF)
    (hs : ∀ (i : Nat) (hi : i < fs.length), FullGProof (fs[i] :: Γ) Δ) (S : Nat),
    (∀ (i : Nat) (hi : i < fs.length), (hs i hi).size ≤ S) →
    (fullG_bigOrL fs hs).size ≤ fs.length * (S + 1) + 2
  | [], _, _, _ => by
      dsimp only [fullG_bigOrL, FullGProof.size, List.length_nil]; omega
  | f :: fs, hs, S, hS => by
      have h1 := hS 0 (Nat.succ_pos _)
      have ih := fullG_bigOrL_size fs (fun i hi => hs (i + 1) (Nat.succ_lt_succ hi)) S
        (fun i hi => hS (i + 1) (Nat.succ_lt_succ hi))
      show (hs 0 (Nat.succ_pos _)).size + (fullG_bigOrL fs _).size + 1 ≤
        (fs.length + 1) * (S + 1) + 2
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Cut-rewrite a leading succedent `α` to `β` using a single-formula derivation `[α] ⊢ [β]`. -/
def fullG_cut_right {Γ Δ : List QBF} {α β : QBF}
    (p₁ : FullGProof Γ (α :: Δ)) (p₂ : FullGProof [α] [β]) : FullGProof Γ (β :: Δ) :=
  .cut α
    (.weak (fun _ h => h) (fun _ h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')) p₁)
    (.weak (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self) p₂)

/-- Size of `fullG_cut_right` is `p₁.size + p₂.size + 3`. -/
theorem fullG_cut_right_size {Γ Δ : List QBF} {α β : QBF}
    (p₁ : FullGProof Γ (α :: Δ)) (p₂ : FullGProof [α] [β]) :
    (fullG_cut_right p₁ p₂).size = p₁.size + p₂.size + 3 := by
  dsimp only [fullG_cut_right, FullGProof.size]; omega

/-- Two-sided `FullGProof` equivalence between two QBFs `α` and `β`. -/
structure FullGEquiv (α β : QBF) where
  fwd : FullGProof [α] [β]
  bwd : FullGProof [β] [α]

/-- Reflexivity of `FullGEquiv`. -/
def FullGEquiv.refl (α : QBF) : FullGEquiv α α := ⟨.ax α, .ax α⟩

/-- Cast a `FullGEquiv` along endpoint equalities without changing proof sizes. -/
def FullGEquiv.cast {α₁ α₂ β₁ β₂ : QBF} (h₁ : α₁ = α₂) (h₂ : β₁ = β₂) (e : FullGEquiv α₁ β₁) :
    FullGEquiv α₂ β₂ := h₁ ▸ h₂ ▸ e

/-- `FullGEquiv.cast` preserves forward proof size. -/
theorem FullGEquiv.cast_fwd_size {α₁ α₂ β₁ β₂ : QBF} (h₁ : α₁ = α₂) (h₂ : β₁ = β₂)
    (e : FullGEquiv α₁ β₁) : (e.cast h₁ h₂).fwd.size = e.fwd.size := by
  subst h₁; subst h₂; rfl

/-- `FullGEquiv.cast` preserves backward proof size. -/
theorem FullGEquiv.cast_bwd_size {α₁ α₂ β₁ β₂ : QBF} (h₁ : α₁ = α₂) (h₂ : β₁ = β₂)
    (e : FullGEquiv α₁ β₁) : (e.cast h₁ h₂).bwd.size = e.bwd.size := by
  subst h₁; subst h₂; rfl

/-- `FullGEquiv.cast` preserves simultaneous upper bounds on forward and backward proof sizes. -/
theorem FullGEquiv.cast_le {α₁ α₂ β₁ β₂ : QBF} {h₁ : α₁ = α₂} {h₂ : β₁ = β₂}
    {e : FullGEquiv α₁ β₁} {s : Nat} (h : e.fwd.size ≤ s ∧ e.bwd.size ≤ s) :
    (e.cast h₁ h₂).fwd.size ≤ s ∧ (e.cast h₁ h₂).bwd.size ≤ s := by
  subst h₁; subst h₂; exact h

/-- `FullGEquiv.cast` preserves forward and backward proof sizes. -/
theorem FullGEquiv.cast_size {α₁ α₂ β₁ β₂ : QBF} (h₁ : α₁ = α₂) (h₂ : β₁ = β₂)
    (e : FullGEquiv α₁ β₁) :
    (e.cast h₁ h₂).fwd.size = e.fwd.size ∧ (e.cast h₁ h₂).bwd.size = e.bwd.size :=
  ⟨e.cast_fwd_size h₁ h₂, e.cast_bwd_size h₁ h₂⟩

/-- Negation congruence for `FullGEquiv`. -/
def FullGEquiv.neg {α β : QBF} (e : FullGEquiv α β) : FullGEquiv (.neg α) (.neg β) where
  fwd := .negR β (.weak (fun _ h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self)
      (fun _ h => h) (.negL α e.bwd))
  bwd := .negR α (.weak (fun _ h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self)
      (fun _ h => h) (.negL β e.fwd))

/-- Conjunction congruence for `FullGEquiv`. -/
def FullGEquiv.and {α₁ α₂ β₁ β₂ : QBF} (e₁ : FullGEquiv α₁ β₁) (e₂ : FullGEquiv α₂ β₂) :
    FullGEquiv (.and α₁ α₂) (.and β₁ β₂) where
  fwd := .andL α₁ α₂ (.andR β₁ β₂
    (.weak (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (fun _ h => h) e₁.fwd)
    (.weak (fun _ h => by
      rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ h => h) e₂.fwd))
  bwd := .andL β₁ β₂ (.andR α₁ α₂
    (.weak (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (fun _ h => h) e₁.bwd)
    (.weak (fun _ h => by
      rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ h => h) e₂.bwd))

/-- Disjunction congruence for `FullGEquiv`. -/
def FullGEquiv.or {α₁ α₂ β₁ β₂ : QBF} (e₁ : FullGEquiv α₁ β₁) (e₂ : FullGEquiv α₂ β₂) :
    FullGEquiv (.or α₁ α₂) (.or β₁ β₂) where
  fwd := .orR β₁ β₂ (.orL α₁ α₂
    (.weak (fun _ h => h)
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self) e₁.fwd)
    (.weak (fun _ h => h)
      (fun _ h => by
        rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
      e₂.fwd))
  bwd := .orR α₁ α₂ (.orL β₁ β₂
    (.weak (fun _ h => h)
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self) e₁.bwd)
    (.weak (fun _ h => h)
      (fun _ h => by
        rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
      e₂.bwd))

/-- Equivalence `⊤ ∧ φ ↔ φ` in `FullGProof`. -/
def fullGEquiv_true_and (φ : QBF) : FullGEquiv (.and (.const true) φ) φ where
  fwd := .andL (.const true) φ (.weak (fun _ h => by
      rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ h => h) (.ax φ))
  bwd := .andR (.const true) φ
    (.weak (fun _ h => absurd h List.not_mem_nil) (fun _ h => h) .constR) (.ax φ)

/-- Equivalence `⊥ ∧ φ ↔ ⊥` in `FullGProof`. -/
def fullGEquiv_false_and (φ : QBF) : FullGEquiv (.and (.const false) φ) (.const false) where
  fwd := .andL (.const false) φ (.weak (fun _ h => by
      rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (fun _ h => absurd h List.not_mem_nil) .constL)
  bwd := .weak (fun _ h => h) (fun _ h => absurd h List.not_mem_nil) .constL

/-- Pointwise congruence for `qbfBigAnd`. -/
def fullGEquiv_bigAnd : ∀ {fs gs : List QBF} (_ : fs.length = gs.length),
    (∀ (i : Nat) (h1 : i < fs.length) (h2 : i < gs.length), FullGEquiv fs[i] gs[i]) →
    FullGEquiv (qbfBigAnd fs) (qbfBigAnd gs)
  | [], [], _, _ => .refl (.const true)
  | _ :: _, _ :: _, hlen, he =>
      FullGEquiv.and (he 0 (Nat.succ_pos _) (Nat.succ_pos _))
        (fullGEquiv_bigAnd (Nat.succ.inj hlen) fun i h1 h2 =>
          he (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))

/-- Pointwise congruence for `qbfBigOr`. -/
def fullGEquiv_bigOr : ∀ {fs gs : List QBF} (_ : fs.length = gs.length),
    (∀ (i : Nat) (h1 : i < fs.length) (h2 : i < gs.length), FullGEquiv fs[i] gs[i]) →
    FullGEquiv (qbfBigOr fs) (qbfBigOr gs)
  | [], [], _, _ => .refl (.const false)
  | _ :: _, _ :: _, hlen, he =>
      FullGEquiv.or (he 0 (Nat.succ_pos _) (Nat.succ_pos _))
        (fullGEquiv_bigOr (Nat.succ.inj hlen) fun i h1 h2 =>
          he (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))

/-- Size bound for `fullGEquiv_bigAnd`. -/
theorem fullGEquiv_bigAnd_size : ∀ {fs gs : List QBF} (hlen : fs.length = gs.length)
    (he : ∀ (i : Nat) (h1 : i < fs.length) (h2 : i < gs.length), FullGEquiv fs[i] gs[i])
    (S : Nat),
    (∀ (i : Nat) (h1 : i < fs.length) (h2 : i < gs.length),
      (he i h1 h2).fwd.size ≤ S ∧ (he i h1 h2).bwd.size ≤ S) →
    (fullGEquiv_bigAnd hlen he).fwd.size ≤ fs.length * (S + 4) + 1 ∧
      (fullGEquiv_bigAnd hlen he).bwd.size ≤ fs.length * (S + 4) + 1
  | [], [], _, _, _, _ => by
      dsimp only [fullGEquiv_bigAnd, FullGEquiv.refl, FullGProof.size, List.length_nil]
      exact ⟨by omega, by omega⟩
  | _ :: fs, _ :: gs, hlen, he, S, hS => by
      have h0 := hS 0 (Nat.succ_pos _) (Nat.succ_pos _)
      have ih := fullGEquiv_bigAnd_size (Nat.succ.inj hlen)
        (fun i h1 h2 => he (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)) S
        (fun i h1 h2 => hS (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      dsimp only [fullGEquiv_bigAnd, FullGEquiv.and, FullGProof.size]
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      exact ⟨by omega, by omega⟩

/-- Size bound for `fullGEquiv_bigOr`. -/
theorem fullGEquiv_bigOr_size : ∀ {fs gs : List QBF} (hlen : fs.length = gs.length)
    (he : ∀ (i : Nat) (h1 : i < fs.length) (h2 : i < gs.length), FullGEquiv fs[i] gs[i])
    (S : Nat),
    (∀ (i : Nat) (h1 : i < fs.length) (h2 : i < gs.length),
      (he i h1 h2).fwd.size ≤ S ∧ (he i h1 h2).bwd.size ≤ S) →
    (fullGEquiv_bigOr hlen he).fwd.size ≤ fs.length * (S + 4) + 1 ∧
      (fullGEquiv_bigOr hlen he).bwd.size ≤ fs.length * (S + 4) + 1
  | [], [], _, _, _, _ => by
      dsimp only [fullGEquiv_bigOr, FullGEquiv.refl, FullGProof.size, List.length_nil]
      exact ⟨by omega, by omega⟩
  | _ :: fs, _ :: gs, hlen, he, S, hS => by
      have h0 := hS 0 (Nat.succ_pos _) (Nat.succ_pos _)
      have ih := fullGEquiv_bigOr_size (Nat.succ.inj hlen)
        (fun i h1 h2 => he (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)) S
        (fun i h1 h2 => hS (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      dsimp only [fullGEquiv_bigOr, FullGEquiv.or, FullGProof.size]
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      exact ⟨by omega, by omega⟩

/-- Transitive size bound wrapper for `fullGEquiv_bigAnd`. -/
theorem fullGEquiv_bigAnd_le {fs gs : List QBF} {hlen : fs.length = gs.length}
    {he : ∀ (i : Nat) (h1 : i < fs.length) (h2 : i < gs.length), FullGEquiv fs[i] gs[i]}
    {S B : Nat}
    (hS : ∀ (i : Nat) (h1 : i < fs.length) (h2 : i < gs.length),
      (he i h1 h2).fwd.size ≤ S ∧ (he i h1 h2).bwd.size ≤ S)
    (hB : fs.length * (S + 4) + 1 ≤ B) :
    (fullGEquiv_bigAnd hlen he).fwd.size ≤ B ∧ (fullGEquiv_bigAnd hlen he).bwd.size ≤ B :=
  let h := fullGEquiv_bigAnd_size hlen he S hS
  ⟨Nat.le_trans h.1 hB, Nat.le_trans h.2 hB⟩

/-- Transitive size bound wrapper for `fullGEquiv_bigOr`. -/
theorem fullGEquiv_bigOr_le {fs gs : List QBF} {hlen : fs.length = gs.length}
    {he : ∀ (i : Nat) (h1 : i < fs.length) (h2 : i < gs.length), FullGEquiv fs[i] gs[i]}
    {S B : Nat}
    (hS : ∀ (i : Nat) (h1 : i < fs.length) (h2 : i < gs.length),
      (he i h1 h2).fwd.size ≤ S ∧ (he i h1 h2).bwd.size ≤ S)
    (hB : fs.length * (S + 4) + 1 ≤ B) :
    (fullGEquiv_bigOr hlen he).fwd.size ≤ B ∧ (fullGEquiv_bigOr hlen he).bwd.size ≤ B :=
  let h := fullGEquiv_bigOr_size hlen he S hS
  ⟨Nat.le_trans h.1 hB, Nat.le_trans h.2 hB⟩

/-- `qbfSubstBlock` distributes over `.const`, `.neg`, `.and`, `.or`, `qbfBigAnd`, `qbfBigOr`. -/
theorem qbfSubstBlock_const (X : Nat) (F : Nat → QBF) (c : Bool) :
    ∀ m, qbfSubstBlock X m F (.const c) = .const c
  | 0 => rfl
  | m + 1 => qbfSubstBlock_const X F c m

/-- `qbfSubstBlock` distributes over `.neg`. -/
theorem qbfSubstBlock_neg (X : Nat) (F : Nat → QBF) :
    ∀ (m : Nat) (φ : QBF), qbfSubstBlock X m F (.neg φ) = .neg (qbfSubstBlock X m F φ)
  | 0, _ => rfl
  | m + 1, φ => qbfSubstBlock_neg X F m (φ.substF (strBitVar X m) (F m))

/-- `qbfSubstBlock` distributes over `.and`. -/
theorem qbfSubstBlock_and (X : Nat) (F : Nat → QBF) :
    ∀ (m : Nat) (φ ψ : QBF),
      qbfSubstBlock X m F (.and φ ψ) = .and (qbfSubstBlock X m F φ) (qbfSubstBlock X m F ψ)
  | 0, _, _ => rfl
  | m + 1, φ, ψ =>
      qbfSubstBlock_and X F m (φ.substF (strBitVar X m) (F m)) (ψ.substF (strBitVar X m) (F m))

/-- `qbfSubstBlock` distributes over `.or`. -/
theorem qbfSubstBlock_or (X : Nat) (F : Nat → QBF) :
    ∀ (m : Nat) (φ ψ : QBF),
      qbfSubstBlock X m F (.or φ ψ) = .or (qbfSubstBlock X m F φ) (qbfSubstBlock X m F ψ)
  | 0, _, _ => rfl
  | m + 1, φ, ψ =>
      qbfSubstBlock_or X F m (φ.substF (strBitVar X m) (F m)) (ψ.substF (strBitVar X m) (F m))

/-- `qbfSubstBlock` distributes over `qbfBigAnd`. -/
theorem qbfSubstBlock_bigAnd (X : Nat) (F : Nat → QBF) (m : Nat) :
    ∀ fs : List QBF, qbfSubstBlock X m F (qbfBigAnd fs) =
      qbfBigAnd (fs.map (qbfSubstBlock X m F))
  | [] => qbfSubstBlock_const X F true m
  | f :: fs => by
      simp only [qbfBigAnd, List.map_cons, qbfSubstBlock_and, qbfSubstBlock_bigAnd X F m fs]

/-- `qbfSubstBlock` distributes over `qbfBigOr`. -/
theorem qbfSubstBlock_bigOr (X : Nat) (F : Nat → QBF) (m : Nat) :
    ∀ fs : List QBF, qbfSubstBlock X m F (qbfBigOr fs) =
      qbfBigOr (fs.map (qbfSubstBlock X m F))
  | [] => qbfSubstBlock_const X F false m
  | f :: fs => by
      simp only [qbfBigOr, List.map_cons, qbfSubstBlock_or, qbfSubstBlock_bigOr X F m fs]

/-- `qbfSubstBlock X m F` leaves a variable `v` unchanged if `v ≠ strBitVar X j` for all `j < m`. -/
theorem qbfSubstBlock_var_ne (X : Nat) (F : Nat → QBF) (v : Nat) :
    ∀ m, (∀ j < m, v ≠ strBitVar X j) → qbfSubstBlock X m F (.var v) = .var v
  | 0, _ => rfl
  | m + 1, h => by
      dsimp only [qbfSubstBlock, QBF.substF]
      simp only [h m (Nat.lt_succ_self m), ite_false]
      exact qbfSubstBlock_var_ne X F v m fun j hj => h j (Nat.lt_succ_of_lt hj)

/-- Syntactic absence of any bit variable of string `X` in a quantifier-free QBF. -/
def QBF.NoStrVar (X : Nat) : QBF → Prop
  | .var v => ∀ k, v ≠ strBitVar X k
  | .const _ => True
  | .neg φ => φ.NoStrVar X
  | .and φ ψ | .or φ ψ => φ.NoStrVar X ∧ ψ.NoStrVar X
  | .ex _ _ | .all _ _ => False

/-- `qbfSubstBlock X m F` leaves any formula with `NoStrVar X` syntactically unchanged. -/
theorem qbfSubstBlock_of_noStrVar (X : Nat) (F : Nat → QBF) :
    ∀ (m : Nat) (ψ : QBF), ψ.NoStrVar X → qbfSubstBlock X m F ψ = ψ
  | 0, _, _ => rfl
  | m + 1, ψ, h => by
      have h1 : ∀ (φ : QBF), φ.NoStrVar X → φ.substF (strBitVar X m) (F m) = φ := by
        intro φ
        induction φ with
        | var v =>
          intro hv; dsimp only [QBF.substF]
          simp only [hv m, ite_false]
        | const _ => intro _; rfl
        | neg φ ih => intro hφ; exact congrArg QBF.neg (ih hφ)
        | and _ _ ih₁ ih₂ => intro ⟨h₁, h₂⟩; exact congrArg₂ QBF.and (ih₁ h₁) (ih₂ h₂)
        | or _ _ ih₁ ih₂ => intro ⟨h₁, h₂⟩; exact congrArg₂ QBF.or (ih₁ h₁) (ih₂ h₂)
        | ex _ _ _ | all _ _ _ => intro h; exact h.elim
      dsimp only [qbfSubstBlock]
      rw [h1 ψ h]
      exact qbfSubstBlock_of_noStrVar X F m ψ h

/-- `transS0` produces a QBF with `NoStrVar Y` whenever `φ.hasStrVar Y = false`. -/
theorem transS0_noStrVar (Y : Nat) (ρ L : Nat → Nat) :
    ∀ φ : SigmaB0Form, φ.hasStrVar Y = false → (transS0 ρ L φ).NoStrVar Y
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .const _, _ => trivial
  | .mem t X, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      dsimp only [transS0]
      rcases Decidable.em (t.evalLen ρ L < L X) with hk | hk
      · simp only [hk, ite_true, QBF.NoStrVar]
        intro k heq; exact h.2 (strBitVar_inj heq).1
      · simp only [hk, ite_false, QBF.NoStrVar]
  | .neg φ, h => transS0_noStrVar Y ρ L φ h
  | .and φ ψ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      exact ⟨transS0_noStrVar Y ρ L φ h.1, transS0_noStrVar Y ρ L ψ h.2⟩
  | .or φ ψ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      exact ⟨transS0_noStrVar Y ρ L φ h.1, transS0_noStrVar Y ρ L ψ h.2⟩
  | .bAll x b φ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [transS0]
      suffices ∀ fs : List QBF, (∀ f ∈ fs, f.NoStrVar Y) → (qbfBigAnd fs).NoStrVar Y by
        apply this; intro f hf
        rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
        exact transS0_noStrVar Y (updateEnv ρ x v) L φ h.2
      intro fs
      induction fs with
      | nil => intro _; trivial
      | cons g gs ih =>
        intro hg
        exact ⟨hg g List.mem_cons_self, ih fun u hu => hg u (List.mem_cons_of_mem _ hu)⟩
  | .bEx x b φ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [transS0]
      suffices ∀ fs : List QBF, (∀ f ∈ fs, f.NoStrVar Y) → (qbfBigOr fs).NoStrVar Y by
        apply this; intro f hf
        rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
        exact transS0_noStrVar Y (updateEnv ρ x v) L φ h.2
      intro fs
      induction fs with
      | nil => intro _; trivial
      | cons g gs ih =>
        intro hg
        exact ⟨hg g List.mem_cons_self, ih fun u hu => hg u (List.mem_cons_of_mem _ hu)⟩

/-- `qbfSubstBlock Y m F` on `.var (strBitVar Y k)` (`k < m`) yields `F k` whenever every `F j`
has `NoStrVar Y`. -/
theorem qbfSubstBlock_var_hit (Y : Nat) (F : Nat → QBF) (hF : ∀ j, (F j).NoStrVar Y) :
    ∀ (m k : Nat), k < m → qbfSubstBlock Y m F (.var (strBitVar Y k)) = F k
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, k, hk => by
      dsimp only [qbfSubstBlock, QBF.substF]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · have hne : strBitVar Y k ≠ strBitVar Y m := fun he => Nat.ne_of_lt hlt (strBitVar_inj he).2
        simp only [hne, ite_false]
        exact qbfSubstBlock_var_hit Y F hF m k hlt
      · simp only [ite_true]
        exact qbfSubstBlock_of_noStrVar Y F k (F k) (hF k)

/-- `NumTerm.substStrLen` commutes with `NumTerm.evalLen`. -/
theorem evalLen_substStrLen (X : Nat) (lt : NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, (t.substStrLen X lt).evalLen ρ L = t.evalLen ρ (updateEnv L X (lt.evalLen ρ L))
  | .var _ | .zero | .one => rfl
  | .len Z => by
      dsimp only [NumTerm.substStrLen]
      rcases Decidable.em (Z = X) with rfl | hZX
      · simp only [ite_true, NumTerm.evalLen, updateEnv_same]
      · simp only [hZX, ite_false, NumTerm.evalLen, updateEnv_ne _ _ hZX]
  | .add t₁ t₂ =>
      congrArg₂ (· + ·) (evalLen_substStrLen X lt ρ L t₁) (evalLen_substStrLen X lt ρ L t₂)
  | .mul t₁ t₂ =>
      congrArg₂ (· * ·) (evalLen_substStrLen X lt ρ L t₁) (evalLen_substStrLen X lt ρ L t₂)

/-- Freshness of a `SigmaB0StrDef` under updating a number variable `z ≥ F.maxVar + 1`. -/
theorem strDef_trans_fresh (F : SigmaB0StrDef) {z : Nat} (hz : F.maxVar + 1 ≤ z) (i : Nat)
    (ρ L : Nat → Nat) :
    F.lenTerm.evalLen (updateEnv ρ z i) L = F.lenTerm.evalLen ρ L ∧
    (fun k => transS0 (updateEnv (updateEnv ρ z i) F.bitVar k) L F.bitForm) =
      (fun k => transS0 (updateEnv ρ F.bitVar k) L F.bitForm) := by
  refine ⟨evalLen_update_fresh z i ρ L F.lenTerm
      (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_succ_le hz)), ?_⟩
  funext k
  have hzb : z ≠ F.bitVar := Nat.ne_of_gt
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.lt_of_succ_le hz))
  rw [updateEnv_comm ρ _ _ hzb]
  exact transS0_update_fresh z i _ L F.bitForm
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (Nat.lt_of_succ_le hz))

/-- `FullGProof` equivalence between `transS0 ρ L (φ.substStrRaw X F)` and simultaneous block
substitution into `transS0 ρ (updateEnv L X m) φ` via a fresh string variable `Y`. -/
def fullG_trans_substStrRaw (X Y : Nat) (hYX : Y ≠ X) (F : SigmaB0StrDef)
    (hYF : F.bitForm.hasStrVar Y = false) (L : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat),
      φ.boundVarsGe (F.maxVar + 1) → φ.hasStrVar Y = false →
      let m := F.lenTerm.evalLen ρ L
      let ψs := fun k => transS0 (updateEnv ρ F.bitVar k) L F.bitForm
      FullGEquiv (transS0 ρ L (φ.substStrRaw X F))
        (qbfSubstBlock Y m ψs (qbfSubstBlock X m (fun k => .var (strBitVar Y k))
          (transS0 ρ (updateEnv L X m) φ)))
  | .eq t₁ t₂, ρ, _, _ =>
      (FullGEquiv.refl _).cast rfl (by
        dsimp only [SigmaB0Form.substStrRaw, transS0]
        rw [evalLen_substStrLen, evalLen_substStrLen, qbfSubstBlock_const, qbfSubstBlock_const])
  | .le t₁ t₂, ρ, _, _ =>
      (FullGEquiv.refl _).cast rfl (by
        dsimp only [SigmaB0Form.substStrRaw, transS0]
        rw [evalLen_substStrLen, evalLen_substStrLen, qbfSubstBlock_const, qbfSubstBlock_const])
  | .lt t₁ t₂, ρ, _, _ =>
      (FullGEquiv.refl _).cast rfl (by
        dsimp only [SigmaB0Form.substStrRaw, transS0]
        rw [evalLen_substStrLen, evalLen_substStrLen, qbfSubstBlock_const, qbfSubstBlock_const])
  | .const b, ρ, _, _ =>
      (FullGEquiv.refl _).cast rfl (by
        dsimp only [SigmaB0Form.substStrRaw, transS0]
        rw [qbfSubstBlock_const, qbfSubstBlock_const])
  | .mem t Z, ρ, _, hY =>
      if hZX : Z = X then
        let m := F.lenTerm.evalLen ρ L
        let k := t.evalLen ρ (updateEnv L X m)
        if hkm : k < m then
          (fullGEquiv_true_and (transS0 (updateEnv ρ F.bitVar k) L F.bitForm)).cast
            (by
              subst hZX
              dsimp only [SigmaB0Form.substStrRaw]
              simp only [ite_true, transS0, evalLen_substStrLen, transS0_substNum]
              dsimp only [k, m]
              rw [decide_eq_true hkm])
            (by
              subst hZX
              dsimp only [transS0, k, m]
              simp only [show t.evalLen ρ (updateEnv L Z (F.lenTerm.evalLen ρ L)) <
                updateEnv L Z (F.lenTerm.evalLen ρ L) Z by rw [updateEnv_same]; exact hkm, ite_true]
              have h1 : qbfSubstBlock Z m (fun j => .var (strBitVar Y j)) (.var (strBitVar Z k)) =
                  .var (strBitVar Y k) :=
                qbfSubstBlock_var_hit Z (fun j => .var (strBitVar Y j))
                  (fun _ _ he => hYX (strBitVar_inj he).1) m k hkm
              have h2 : qbfSubstBlock Y m (fun j => transS0 (updateEnv ρ F.bitVar j) L F.bitForm)
                  (.var (strBitVar Y k)) = transS0 (updateEnv ρ F.bitVar k) L F.bitForm :=
                qbfSubstBlock_var_hit Y _ (fun _ => transS0_noStrVar Y _ L F.bitForm hYF) m k hkm
              rw [h1, h2])
        else
          (fullGEquiv_false_and (transS0 (updateEnv ρ F.bitVar k) L F.bitForm)).cast
            (by
              subst hZX
              dsimp only [SigmaB0Form.substStrRaw]
              simp only [ite_true, transS0, evalLen_substStrLen, transS0_substNum]
              dsimp only [k, m]
              rw [decide_eq_false hkm])
            (by
              subst hZX
              dsimp only [transS0, k, m]
              simp only [show ¬(t.evalLen ρ (updateEnv L Z (F.lenTerm.evalLen ρ L)) <
                updateEnv L Z (F.lenTerm.evalLen ρ L) Z) by rw [updateEnv_same]; exact hkm,
                ite_false, qbfSubstBlock_const])
      else
        (FullGEquiv.refl _).cast rfl (by
          simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hY
          dsimp only [SigmaB0Form.substStrRaw]
          simp only [hZX, ite_false, transS0, evalLen_substStrLen, updateEnv_ne _ _ hZX]
          rcases Decidable.em (t.evalLen ρ (updateEnv L X (F.lenTerm.evalLen ρ L)) < L Z) with hk | hk
          · simp only [hk, ite_true]
            rw [qbfSubstBlock_var_ne X _ _ _ fun _ _ he => hZX (strBitVar_inj he).1,
              qbfSubstBlock_var_ne Y _ _ _ fun _ _ he => hY.2 (strBitVar_inj he).1]
          · simp only [hk, ite_false, qbfSubstBlock_const])
  | .neg φ, ρ, hbv, hY =>
      (fullG_trans_substStrRaw X Y hYX F hYF L φ ρ hbv hY).neg.cast rfl (by
        dsimp only [transS0]; rw [qbfSubstBlock_neg, qbfSubstBlock_neg])
  | .and φ ψ, ρ, ⟨hbv₁, hbv₂⟩, hY =>
      have hY' := Bool.or_eq_false_iff.mp hY
      ((fullG_trans_substStrRaw X Y hYX F hYF L φ ρ hbv₁ hY'.1).and
        (fullG_trans_substStrRaw X Y hYX F hYF L ψ ρ hbv₂ hY'.2)).cast rfl (by
          dsimp only [transS0]; rw [qbfSubstBlock_and, qbfSubstBlock_and])
  | .or φ ψ, ρ, ⟨hbv₁, hbv₂⟩, hY =>
      have hY' := Bool.or_eq_false_iff.mp hY
      ((fullG_trans_substStrRaw X Y hYX F hYF L φ ρ hbv₁ hY'.1).or
        (fullG_trans_substStrRaw X Y hYX F hYF L ψ ρ hbv₂ hY'.2)).cast rfl (by
          dsimp only [transS0]; rw [qbfSubstBlock_or, qbfSubstBlock_or])
  | .bAll z b φ, ρ, ⟨hz, hbv⟩, hY =>
      have hY' := Bool.or_eq_false_iff.mp hY
      let m := F.lenTerm.evalLen ρ L
      let ψs := fun k => transS0 (updateEnv ρ F.bitVar k) L F.bitForm
      let fs := (List.range (b.evalLen ρ (updateEnv L X m))).map fun i =>
        transS0 (updateEnv ρ z i) L (φ.substStrRaw X F)
      let gs := (List.range (b.evalLen ρ (updateEnv L X m))).map fun i =>
        qbfSubstBlock Y m ψs (qbfSubstBlock X m (fun k => .var (strBitVar Y k))
          (transS0 (updateEnv ρ z i) (updateEnv L X m) φ))
      (fullGEquiv_bigAnd (fs := fs) (gs := gs) (by simp only [fs, gs, List.length_map])
        fun i _ _ =>
          have hstr := strDef_trans_fresh F hz i ρ L
          (fullG_trans_substStrRaw X Y hYX F hYF L φ (updateEnv ρ z i) hbv hY'.2).cast
            (by simp only [fs, List.getElem_map, List.getElem_range])
            (by simp only [gs, List.getElem_map, List.getElem_range, hstr.1, hstr.2]; rfl)).cast
        (by dsimp only [SigmaB0Form.substStrRaw, transS0, fs, m]; rw [evalLen_substStrLen])
        (by
          dsimp only [transS0, gs, m, ψs]
          rw [qbfSubstBlock_bigAnd, qbfSubstBlock_bigAnd, List.map_map, List.map_map]; rfl)
  | .bEx z b φ, ρ, ⟨hz, hbv⟩, hY =>
      have hY' := Bool.or_eq_false_iff.mp hY
      let m := F.lenTerm.evalLen ρ L
      let ψs := fun k => transS0 (updateEnv ρ F.bitVar k) L F.bitForm
      let fs := (List.range (b.evalLen ρ (updateEnv L X m))).map fun i =>
        transS0 (updateEnv ρ z i) L (φ.substStrRaw X F)
      let gs := (List.range (b.evalLen ρ (updateEnv L X m))).map fun i =>
        qbfSubstBlock Y m ψs (qbfSubstBlock X m (fun k => .var (strBitVar Y k))
          (transS0 (updateEnv ρ z i) (updateEnv L X m) φ))
      (fullGEquiv_bigOr (fs := fs) (gs := gs) (by simp only [fs, gs, List.length_map])
        fun i _ _ =>
          have hstr := strDef_trans_fresh F hz i ρ L
          (fullG_trans_substStrRaw X Y hYX F hYF L φ (updateEnv ρ z i) hbv hY'.2).cast
            (by simp only [fs, List.getElem_map, List.getElem_range])
            (by simp only [gs, List.getElem_map, List.getElem_range, hstr.1, hstr.2]; rfl)).cast
        (by dsimp only [SigmaB0Form.substStrRaw, transS0, fs, m]; rw [evalLen_substStrLen])
        (by
          dsimp only [transS0, gs, m, ψs]
          rw [qbfSubstBlock_bigOr, qbfSubstBlock_bigOr, List.map_map, List.map_map]; rfl)

/-- Single-parameter small-environment invariant (`2 ≤ M`): small number variables and all string
lengths are bounded by `M`, while all number variables (including `PIND` indices) are bounded by
`2 ^ M`. -/
def GSmallEnv (S : Nat → Bool) (M : Nat) (ρ L : Nat → Nat) : Prop :=
  2 ≤ M ∧ (∀ x, S x = true → ρ x ≤ M) ∧ (∀ X, L X ≤ M) ∧ (∀ x, ρ x ≤ 2 ^ M)

/-- Extending a `GSmallEnv` with one small bound variable `z ↦ i < M ^ d` (`1 ≤ d`). -/
theorem gSmallEnv_ext {S : Nat → Bool} {M d z i : Nat} {ρ L : Nat → Nat}
    (hE : GSmallEnv S M ρ L) (hd : 1 ≤ d) (hi : i < M ^ d) :
    GSmallEnv (updateEnv S z true) (M ^ d) (updateEnv ρ z i) L := by
  have hM := hE.1
  have hM₁ : 2 ≤ M ^ d := Nat.le_trans hM (le_self_pow' hM hd)
  refine ⟨hM₁, ?_, fun Z => Nat.le_trans (hE.2.2.1 Z) (le_self_pow' hM hd), ?_⟩
  · intro x hx
    rcases Decidable.em (x = z) with rfl | hxz
    · rw [updateEnv_same]; exact Nat.le_of_lt hi
    · rw [updateEnv_ne _ _ hxz] at hx ⊢
      exact Nat.le_trans (hE.2.1 x hx) (le_self_pow' hM hd)
  · intro x
    rcases Decidable.em (x = z) with rfl | hxz
    · rw [updateEnv_same]
      exact Nat.le_trans (Nat.le_of_lt hi) (Nat.le_of_lt (lt_two_pow_self' (M ^ d)))
    · rw [updateEnv_ne _ _ hxz]
      exact Nat.le_trans (hE.2.2.2 x) (two_pow_le (le_self_pow' hM hd))

/-- Exponentiation degree bounding the size of `fullG_trans_substStrRaw` for a `Σ^B_0` formula
when the comprehension length term has polynomial exponent `p`. -/
def substEqExp (p : Nat) : SigmaB0Form → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .const _ => 1
  | .mem _ _ => 3
  | .neg φ => substEqExp p φ + 3
  | .and φ ψ | .or φ ψ => max (substEqExp p φ) (substEqExp p ψ) + 4
  | .bAll _ b φ | .bEx _ b φ => p * b.polyExp * (substEqExp p φ + 4) + 4

/-- Arithmetic helper: `a * (b + 4) + 1 ≤ M ^ (d * (e + 4) + 4)` for `2 ≤ M`. -/
theorem pow_poly_step {M a b d e : Nat} (hM : 2 ≤ M) (ha : a ≤ M ^ d) (hb : b ≤ (M ^ d) ^ e) :
    a * (b + 4) + 1 ≤ M ^ (d * (e + 4) + 4) := by
  have h1 : b + 4 ≤ M ^ (d * e + 3) := by
    rw [← Nat.pow_mul] at hb
    have h4 : 4 ≤ M ^ 2 := by
      have : 4 = 2 ^ 2 := rfl; rw [this]; exact Nat.pow_le_pow_left hM 2
    have h2 : M ^ (d * e) + M ^ 2 ≤ M ^ (d * e + 3) := by
      have hm1 : M ^ (d * e) ≤ M ^ (d * e + 2) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ 2)
      have hm2 : M ^ 2 ≤ M ^ (d * e + 2) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)
      have hsum : M ^ (d * e + 2) + M ^ (d * e + 2) ≤ M ^ (d * e + 3) :=
        calc M ^ (d * e + 2) + M ^ (d * e + 2) = M ^ (d * e + 2) * 2 := by ring
          _ ≤ M ^ (d * e + 2) * M := Nat.mul_le_mul_left _ hM
          _ = M ^ (d * e + 3) := (Nat.pow_succ _ _).symm
      omega
    omega
  have hprod : a * (b + 4) ≤ M ^ (d + (d * e + 3)) := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul ha h1
  have hlt : M ^ (d + (d * e + 3)) + 1 ≤ M ^ (d * (e + 4) + 4) := by
    have hexp : d + (d * e + 3) + 1 ≤ d * (e + 4) + 4 := by
      have : d * (e + 4) = d * e + d * 4 := Nat.mul_add d e 4
      omega
    have h1le : 1 ≤ M ^ (d + (d * e + 3)) := Nat.pow_pos (by omega)
    have hdbl : M ^ (d + (d * e + 3)) + 1 ≤ M ^ (d + (d * e + 3) + 1) := by
      have hmul : M ^ (d + (d * e + 3)) * 2 ≤ M ^ (d + (d * e + 3) + 1) :=
        calc M ^ (d + (d * e + 3)) * 2 ≤ M ^ (d + (d * e + 3)) * M := Nat.mul_le_mul_left _ hM
          _ = M ^ (d + (d * e + 3) + 1) := (Nat.pow_succ _ _).symm
      omega
    exact Nat.le_trans hdbl (Nat.pow_le_pow_right (by omega) hexp)
  omega

/-- Arithmetic helper: `M ^ e * 4 ≤ M ^ (e + 2)` for `2 ≤ M`. -/
theorem pow_mul_four_le {M e : Nat} (hM : 2 ≤ M) : M ^ e * 4 ≤ M ^ (e + 2) :=
  calc M ^ e * 4 = M ^ e * 2 * 2 := by ring
    _ ≤ M ^ e * M * M := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) hM
    _ = M ^ (e + 1) * M := congrArg (· * M) (Nat.pow_succ _ _).symm
    _ = M ^ (e + 2) := (Nat.pow_succ _ _).symm

/-- Arithmetic helper: `16 * M ^ e ≤ M ^ (e + 4)` for `2 ≤ M`. -/
theorem pow_mul_sixteen_le {M e : Nat} (hM : 2 ≤ M) : 16 * M ^ e ≤ M ^ (e + 4) :=
  calc 16 * M ^ e = M ^ e * 4 * 4 := by ring
    _ ≤ M ^ (e + 2) * 4 := Nat.mul_le_mul_right 4 (pow_mul_four_le hM)
    _ ≤ M ^ (e + 4) := pow_mul_four_le hM

/-- Arithmetic helper: `x + y + c ≤ M ^ (max a b + c + 2)` for `2 ≤ M` and `x ≤ M ^ a`, `y ≤ M ^ b`. -/
theorem pow_sum_le {M x y a b c : Nat} (hM : 2 ≤ M) (hx : x ≤ M ^ a) (hy : y ≤ M ^ b) :
    x + y + c ≤ M ^ (max a b + c + 2) := by
  have hx' : x ≤ M ^ max a b :=
    Nat.le_trans hx (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
  have hy' : y ≤ M ^ max a b :=
    Nat.le_trans hy (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
  have hc : c ≤ M ^ c := Nat.le_trans (Nat.le_of_lt (lt_two_pow_self' c)) (Nat.pow_le_pow_left hM c)
  have h1 : M ^ max a b ≤ M ^ (max a b + c) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
  have h2 : M ^ c ≤ M ^ (max a b + c) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
  have h4 := pow_mul_four_le (e := max a b + c) hM
  omega

/-- Polynomial size bound for `fullG_trans_substStrRaw` under `GSmallEnv`. -/
theorem fullG_trans_substStrRaw_size (X Y : Nat) (hYX : Y ≠ X) (F : SigmaB0StrDef)
    (hYF : F.bitForm.hasStrVar Y = false) :
    ∀ (φ : SigmaB0Form) (S : Nat → Bool) (M : Nat) (ρ L : Nat → Nat)
      (hbv : φ.boundVarsGe (F.maxVar + 1)) (hY : φ.hasStrVar Y = false),
      sharp true φ S = true → smallTerm S true F.lenTerm = true → GSmallEnv S M ρ L →
      (fullG_trans_substStrRaw X Y hYX F hYF L φ ρ hbv hY).fwd.size ≤
        M ^ (substEqExp F.lenTerm.polyExp φ) ∧
      (fullG_trans_substStrRaw X Y hYX F hYF L φ ρ hbv hY).bwd.size ≤
        M ^ (substEqExp F.lenTerm.polyExp φ) := by
  intro φ
  induction φ with
  | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ | const b =>
    intro S M ρ L _ _ _ _ hE
    dsimp only [fullG_trans_substStrRaw, substEqExp]
    rw [(FullGEquiv.cast_size _ _ _).1, (FullGEquiv.cast_size _ _ _).2]
    have h1 : 1 ≤ M ^ 1 := Nat.pow_pos (by have := hE.1; omega)
    exact ⟨h1, h1⟩
  | mem t Z =>
    intro S M ρ L _ hY _ _ hE
    have h8 : 8 ≤ M ^ 3 := by
      have : 8 = 2 ^ 3 := rfl; rw [this]; exact Nat.pow_le_pow_left hE.1 3
    dsimp only [fullG_trans_substStrRaw, substEqExp]
    split
    · split
      · simp only [FullGEquiv.cast_fwd_size, FullGEquiv.cast_bwd_size, fullGEquiv_true_and,
          FullGProof.size]
        exact ⟨by omega, by omega⟩
      · simp only [FullGEquiv.cast_fwd_size, FullGEquiv.cast_bwd_size, fullGEquiv_false_and,
          FullGProof.size]
        exact ⟨by omega, by omega⟩
    · simp only [FullGEquiv.cast_fwd_size, FullGEquiv.cast_bwd_size, FullGEquiv.refl,
        FullGProof.size]
      exact ⟨by omega, by omega⟩
  | neg φ ih =>
    intro S M ρ L hbv hY hsh hFlen hE
    have hM := hE.1
    obtain ⟨h1, h2⟩ := ih S M ρ L hbv hY hsh hFlen hE
    have hstep : ∀ s, s ≤ M ^ substEqExp F.lenTerm.polyExp φ →
        s + 1 + 1 + 1 ≤ M ^ (substEqExp F.lenTerm.polyExp φ + 3) := fun s hs => by
      have h3 : 3 ≤ M ^ 2 := Nat.le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_left hM 2)
      have ha : M ^ substEqExp F.lenTerm.polyExp φ ≤ M ^ (substEqExp F.lenTerm.polyExp φ + 2) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ 2)
      have hb : M ^ 2 ≤ M ^ (substEqExp F.lenTerm.polyExp φ + 2) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)
      have hc : M ^ (substEqExp F.lenTerm.polyExp φ + 2) * 2 ≤
          M ^ (substEqExp F.lenTerm.polyExp φ + 3) :=
        calc M ^ (substEqExp F.lenTerm.polyExp φ + 2) * 2
          _ ≤ M ^ (substEqExp F.lenTerm.polyExp φ + 2) * M := Nat.mul_le_mul_left _ hM
          _ = M ^ (substEqExp F.lenTerm.polyExp φ + 3) := (Nat.pow_succ _ _).symm
      omega
    exact FullGEquiv.cast_le ⟨hstep _ h2, hstep _ h1⟩
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ =>
    intro S M ρ L ⟨hbv₁, hbv₂⟩ hY hsh hFlen hE
    have hY' := Bool.or_eq_false_iff.mp hY
    simp only [sharp, Bool.and_eq_true] at hsh
    obtain ⟨a1, a2⟩ := ih₁ S M ρ L hbv₁ hY'.1 hsh.1 hFlen hE
    obtain ⟨b1, b2⟩ := ih₂ S M ρ L hbv₂ hY'.2 hsh.2 hFlen hE
    have hcomb : ∀ x y, x ≤ M ^ substEqExp F.lenTerm.polyExp φ →
        y ≤ M ^ substEqExp F.lenTerm.polyExp ψ →
        x + 1 + (y + 1) + 1 + 1 ≤
          M ^ (max (substEqExp F.lenTerm.polyExp φ) (substEqExp F.lenTerm.polyExp ψ) + 4) := by
      intro x y hx hy
      have hx' : x ≤ M ^ max (substEqExp F.lenTerm.polyExp φ) (substEqExp F.lenTerm.polyExp ψ) :=
        Nat.le_trans hx (Nat.pow_le_pow_right (by have := hE.1; omega) (Nat.le_max_left _ _))
      have hy' : y ≤ M ^ max (substEqExp F.lenTerm.polyExp φ) (substEqExp F.lenTerm.polyExp ψ) :=
        Nat.le_trans hy (Nat.pow_le_pow_right (by have := hE.1; omega) (Nat.le_max_right _ _))
      have hc4 : 4 ≤ M ^ 2 := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hE.1 2)
      have hm1 : M ^ max (substEqExp F.lenTerm.polyExp φ) (substEqExp F.lenTerm.polyExp ψ) ≤
          M ^ (max (substEqExp F.lenTerm.polyExp φ) (substEqExp F.lenTerm.polyExp ψ) + 2) :=
        Nat.pow_le_pow_right (by have := hE.1; omega) (Nat.le_add_right _ 2)
      have hm2 : M ^ 2 ≤
          M ^ (max (substEqExp F.lenTerm.polyExp φ) (substEqExp F.lenTerm.polyExp ψ) + 2) :=
        Nat.pow_le_pow_right (by have := hE.1; omega) (Nat.le_add_left 2 _)
      have hmul : M ^ (max (substEqExp F.lenTerm.polyExp φ) (substEqExp F.lenTerm.polyExp ψ) + 2) * 4 ≤
          M ^ (max (substEqExp F.lenTerm.polyExp φ) (substEqExp F.lenTerm.polyExp ψ) + 4) :=
        pow_mul_four_le hE.1
      omega
    exact FullGEquiv.cast_le ⟨hcomb _ _ a1 b1, hcomb _ _ a2 b2⟩
  | bAll z b φ ih | bEx z b φ ih =>
    intro S M ρ L ⟨hz, hbv⟩ hY hsh hFlen hE
    have hY' := Bool.or_eq_false_iff.mp hY
    simp only [sharp, Bool.and_eq_true] at hsh
    have hM := hE.1
    have hpe : 1 ≤ F.lenTerm.polyExp := NumTerm.polyExp_pos F.lenTerm
    have hbpe : 1 ≤ b.polyExp := NumTerm.polyExp_pos b
    have hFbound : F.lenTerm.evalLen ρ L ≤ M ^ F.lenTerm.polyExp :=
      smallTerm_le S true M hM ρ L hE.2.1 (fun _ => hE.2.2.1) F.lenTerm hFlen
    have hMb : b.evalLen ρ (updateEnv L X (F.lenTerm.evalLen ρ L)) ≤ (M ^ F.lenTerm.polyExp) ^ b.polyExp :=
      smallTerm_le S true (M ^ F.lenTerm.polyExp) (Nat.le_trans hM (le_self_pow' hM hpe)) ρ _
        (fun x hx => Nat.le_trans (hE.2.1 x hx) (le_self_pow' hM hpe))
        (fun _ Z => by
          rcases Decidable.em (Z = X) with rfl | hZX
          · rw [updateEnv_same]; exact hFbound
          · rw [updateEnv_ne _ _ hZX]; exact Nat.le_trans (hE.2.2.1 Z) (le_self_pow' hM hpe))
        b hsh.1
    rw [← Nat.pow_mul] at hMb
    let M₁ := M ^ (F.lenTerm.polyExp * b.polyExp)
    have hFlen' : smallTerm (updateEnv S z true) true F.lenTerm = true := by
      rw [smallTerm_congr true (updateEnv S z true) S F.lenTerm fun x hx =>
        updateEnv_ne S true (Nat.ne_of_lt (Nat.lt_of_le_of_lt
          (Nat.le_trans hx (Nat.le_max_left _ _)) (Nat.lt_of_succ_le hz)))]
      exact hFlen
    have hfin := pow_poly_step hM hMb (Nat.le_refl (M₁ ^ substEqExp F.lenTerm.polyExp φ))
    dsimp only [fullG_trans_substStrRaw, substEqExp]
    apply FullGEquiv.cast_le
    first
    | exact fullGEquiv_bigAnd_le
        (fun i h1 _ => by
          rw [List.length_map, List.length_range] at h1
          exact FullGEquiv.cast_le (ih (updateEnv S z true) M₁ (updateEnv ρ z i) L hbv hY'.2 hsh.2
            hFlen' (gSmallEnv_ext hE (Nat.mul_pos hpe hbpe) (Nat.lt_of_lt_of_le h1 hMb))))
        (by rw [List.length_map, List.length_range]; exact hfin)
    | exact fullGEquiv_bigOr_le
        (fun i h1 _ => by
          rw [List.length_map, List.length_range] at h1
          exact FullGEquiv.cast_le (ih (updateEnv S z true) M₁ (updateEnv ρ z i) L hbv hY'.2 hsh.2
            hFlen' (gSmallEnv_ext hE (Nat.mul_pos hpe hbpe) (Nat.lt_of_lt_of_le h1 hMb))))
        (by rw [List.length_map, List.length_range]; exact hfin)

/-- `NumTerm.mapVar` preserves string-variable occurrence. -/
theorem hasStrVar_mapVar (Y : Nat) (ren : Nat → Nat) :
    ∀ t : NumTerm, (t.mapVar ren).hasStrVar Y = t.hasStrVar Y
  | .var _ | .zero | .one | .len _ => rfl
  | .add t₁ t₂ | .mul t₁ t₂ => by
      show ((_ || _) = (_ || _))
      rw [hasStrVar_mapVar Y ren t₁, hasStrVar_mapVar Y ren t₂]

/-- `freshen` preserves absence of a string variable `Y`. -/
theorem hasStrVar_freshen (Y : Nat) : ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat),
    (φ.freshen ren next).1.hasStrVar Y = φ.hasStrVar Y
  | .eq t₁ t₂, ren, _ | .le t₁ t₂, ren, _ | .lt t₁ t₂, ren, _ => by
      show ((_ || _) = (_ || _)); rw [hasStrVar_mapVar Y ren t₁, hasStrVar_mapVar Y ren t₂]
  | .mem t _, ren, _ => by
      show ((_ || _) = (_ || _)); rw [hasStrVar_mapVar Y ren t]
  | .const _, _, _ => rfl
  | .neg φ, ren, next => hasStrVar_freshen Y φ ren next
  | .and φ ψ, ren, next | .or φ ψ, ren, next => by
      show ((_ || _) = (_ || _))
      rw [hasStrVar_freshen Y φ ren next, hasStrVar_freshen Y ψ ren (φ.freshen ren next).2]
  | .bAll x b φ, ren, next | .bEx x b φ, ren, next => by
      show ((_ || _) = (_ || _))
      rw [hasStrVar_mapVar Y ren b, hasStrVar_freshen Y φ (updateEnv ren x next) (next + 1)]

/-- `freshen` preserves `sharp true`. -/
theorem sharp_freshen : ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat) (S₁ S₂ : Nat → Bool),
    (∀ y, y ≤ φ.maxVar → ren y < next ∧ S₁ (ren y) = S₂ y) →
    sharp true (φ.freshen ren next).1 S₁ = sharp true φ S₂
  | .eq _ _, _, _, _, _, _ | .le _ _, _, _, _, _, _ | .lt _ _, _, _, _, _, _
  | .mem _ _, _, _, _, _, _ | .const _, _, _, _, _, _ => rfl
  | .neg φ, ren, next, S₁, S₂, h => sharp_freshen φ ren next S₁ S₂ h
  | .and φ ψ, ren, next, S₁, S₂, h | .or φ ψ, ren, next, S₁, S₂, h => by
      have h1 := sharp_freshen φ ren next S₁ S₂ fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))
      have hle := φ.freshen_le_snd ren next
      have h2 := sharp_freshen ψ ren (φ.freshen ren next).2 S₁ S₂ fun y hy =>
        let p := h y (Nat.le_trans hy (Nat.le_max_right _ _)); ⟨Nat.lt_of_lt_of_le p.1 hle, p.2⟩
      show ((_ && _) = (_ && _)); rw [h1, h2]
  | .bAll x b φ, ren, next, S₁, S₂, h | .bEx x b φ, ren, next, S₁, S₂, h => by
      have hm : ∀ t : NumTerm, (∀ y ≤ t.maxVar, S₁ (ren y) = S₂ y) →
          smallTerm S₁ true (t.mapVar ren) = smallTerm S₂ true t := by
        intro t; induction t with
        | var y => intro ht; exact ht y (Nat.le_refl y)
        | zero | one | len _ => intro _; rfl
        | add t₁ t₂ ih₁ ih₂ | mul t₁ t₂ ih₁ ih₂ =>
          intro ht; show ((_ && _) = (_ && _))
          rw [ih₁ fun y hy => ht y (Nat.le_trans hy (Nat.le_max_left _ _)),
            ih₂ fun y hy => ht y (Nat.le_trans hy (Nat.le_max_right _ _))]
      have hb := hm b fun y hy =>
        (h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))).2
      have hφ := sharp_freshen φ (updateEnv ren x next) (next + 1)
        (updateEnv S₁ next true) (updateEnv S₂ x true) fun y hy => by
          rcases Decidable.em (y = x) with rfl | hyx
          · rw [updateEnv_same, updateEnv_same, updateEnv_same]; exact ⟨Nat.lt_succ_self _, rfl⟩
          · have p := h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
            rw [updateEnv_ne _ _ hyx, updateEnv_ne _ _ hyx, updateEnv_ne _ _ (Nat.ne_of_lt p.1)]
            exact ⟨Nat.lt_succ_of_lt p.1, p.2⟩
      show ((_ && _) = (_ && _)); rw [hb, hφ]

/-- `FullGProof` equivalence for capture-avoiding `φ.substStr X F` via a fresh string `Y`. -/
def fullG_trans_substStr (X : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form) (ρ L : Nat → Nat) :
    let Y := max (X + 1) (max (pfiStrBound φ) (pfiStrBound F.bitForm))
    let m := F.lenTerm.evalLen ρ L
    let ψs := fun k => transS0 (updateEnv ρ F.bitVar k) L F.bitForm
    FullGEquiv (transS0 ρ L (φ.substStr X F))
      (qbfSubstBlock Y m ψs (qbfSubstBlock X m (fun k => .var (strBitVar Y k))
        (transS0 ρ (updateEnv L X m) φ))) :=
  let Y := max (X + 1) (max (pfiStrBound φ) (pfiStrBound F.bitForm))
  let next := max φ.maxVar F.maxVar + 1
  have hYX : Y ≠ X := by dsimp only [Y]; omega
  have hYF : F.bitForm.hasStrVar Y = false :=
    pfi_hasStrVar_false_of_bound F.bitForm (by dsimp only [Y]; omega)
  have hYφ : (φ.freshen id next).1.hasStrVar Y = false := by
    rw [hasStrVar_freshen]
    exact pfi_hasStrVar_false_of_bound φ (by dsimp only [Y]; omega)
  have hbv : (φ.freshen id next).1.boundVarsGe (F.maxVar + 1) :=
    boundVarsGe_mono' (by dsimp only [next]; omega) _ (φ.freshen_boundVarsGe id next)
  have hfr : transS0 ρ (updateEnv L X (F.lenTerm.evalLen ρ L)) (φ.freshen id next).1 =
      transS0 ρ (updateEnv L X (F.lenTerm.evalLen ρ L)) φ :=
    transS0_freshen _ φ id next ρ ρ fun y hy => ⟨by dsimp only [id, next]; omega, rfl⟩
  (fullG_trans_substStrRaw X Y hYX F hYF L (φ.freshen id next).1 ρ hbv hYφ).cast rfl
    (by rw [hfr])

/-- `substEqExp` is unchanged by bound-variable freshening. -/
theorem substEqExp_freshen (p : Nat) : ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat),
    substEqExp p (φ.freshen ren next).1 = substEqExp p φ
  | .eq _ _, _, _ | .le _ _, _, _ | .lt _ _, _, _ | .mem _ _, _, _ | .const _, _, _ => rfl
  | .neg φ, ren, next => congrArg (· + 3) (substEqExp_freshen p φ ren next)
  | .and φ ψ, ren, next | .or φ ψ, ren, next => by
      dsimp only [SigmaB0Form.freshen, substEqExp]
      rw [substEqExp_freshen p φ ren next, substEqExp_freshen p ψ ren (φ.freshen ren next).2]
  | .bAll x b φ, ren, next | .bEx x b φ, ren, next => by
      have hm : ∀ t : NumTerm, (t.mapVar ren).polyExp = t.polyExp := by
        intro t; induction t with
        | var _ | zero | one | len _ => rfl
        | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
          dsimp only [NumTerm.mapVar, NumTerm.polyExp]; rw [ih₁, ih₂]
      dsimp only [SigmaB0Form.freshen, substEqExp]
      rw [hm b, substEqExp_freshen p φ (updateEnv ren x next) (next + 1)]

/-- Polynomial size bound for `fullG_trans_substStr`. -/
theorem fullG_trans_substStr_size (X : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form)
    (S : Nat → Bool) (M : Nat) (ρ L : Nat → Nat)
    (hsh : sharp true φ S = true) (hFlen : smallTerm S true F.lenTerm = true)
    (hE : GSmallEnv S M ρ L) :
    (fullG_trans_substStr X F φ ρ L).fwd.size ≤ M ^ substEqExp F.lenTerm.polyExp φ ∧
    (fullG_trans_substStr X F φ ρ L).bwd.size ≤ M ^ substEqExp F.lenTerm.polyExp φ := by
  let Y := max (X + 1) (max (pfiStrBound φ) (pfiStrBound F.bitForm))
  let next := max φ.maxVar F.maxVar + 1
  have hYX : Y ≠ X := by dsimp only [Y]; omega
  have hYF : F.bitForm.hasStrVar Y = false :=
    pfi_hasStrVar_false_of_bound F.bitForm (by dsimp only [Y]; omega)
  have hYφ : (φ.freshen id next).1.hasStrVar Y = false := by
    rw [hasStrVar_freshen]; exact pfi_hasStrVar_false_of_bound φ (by dsimp only [Y]; omega)
  have hbv : (φ.freshen id next).1.boundVarsGe (F.maxVar + 1) :=
    boundVarsGe_mono' (by dsimp only [next]; omega) _ (φ.freshen_boundVarsGe id next)
  have hsh' : sharp true (φ.freshen id next).1 S = true := by
    rw [sharp_freshen φ id next S S fun y hy => ⟨by dsimp only [id, next]; omega, rfl⟩]
    exact hsh
  have hraw := fullG_trans_substStrRaw_size X Y hYX F hYF (φ.freshen id next).1 S M ρ L
    hbv hYφ hsh' hFlen hE
  rw [substEqExp_freshen] at hraw
  exact FullGEquiv.cast_le hraw

/-- Atomic arithmetic formulas (equalities and inequalities of `NumTerm`s). -/
def isArithAtom : SigmaB0Form → Prop
  | .eq _ _ | .le _ _ | .lt _ _ => True
  | _ => False

/-- Syntactic Gentzen `LK` + `2-BASIC` sequent calculus for `Σ^B_0` formulas (`S0SynProof`),
serving as the explicit proof-theoretic leaf calculus for the Krajíček–Pudlák translation
`U¹₂ → G`. -/
inductive S0SynProof : List SigmaB0Form → List SigmaB0Form → Type where
  -- Initial axiom `φ ⊢ φ`.
  | id (φ : SigmaB0Form) : S0SynProof [φ] [φ]
  -- Structural weakening, exchange, and contraction.
  | weak {Γ Γ' Δ Δ' : List SigmaB0Form} (hΓ : ∀ γ ∈ Γ, γ ∈ Γ') (hΔ : ∀ δ ∈ Δ, δ ∈ Δ') :
      S0SynProof Γ Δ → S0SynProof Γ' Δ'
  -- `Σ^B_0` cut.
  | cut {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) :
      S0SynProof Γ (φ :: Δ) → S0SynProof (φ :: Γ) Δ → S0SynProof Γ Δ
  -- Left falsity axiom `⊥ ⊢`.
  | constL : S0SynProof [.const false] []
  -- Right truth axiom `⊢ ⊤`.
  | constR : S0SynProof [] [.const true]
  -- Valid atomic `2-BASIC` arithmetic truth `⊢ φ`.
  | arithPos (φ : SigmaB0Form) (ha : isArithAtom φ)
      (h : ∀ ρ σ, satSigmaB0 ρ σ φ = true) : S0SynProof [] [φ]
  -- Refutable atomic `2-BASIC` arithmetic falsity `φ ⊢`.
  | arithNeg (φ : SigmaB0Form) (ha : isArithAtom φ)
      (h : ∀ ρ σ, satSigmaB0 ρ σ φ = false) : S0SynProof [φ] []
  -- String membership out-of-bounds axiom `|X| ≤ t, t ∈ X ⊢`.
  | memOob (t : NumTerm) (X : Nat) : S0SynProof [.le (.len X) t, .mem t X] []
  -- String membership congruence axiom `t₁ = t₂, t₁ ∈ X ⊢ t₂ ∈ X`.
  | memCong (t₁ t₂ : NumTerm) (X : Nat) : S0SynProof [.eq t₁ t₂, .mem t₁ X] [.mem t₂ X]
  -- Left negation.
  | negL {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) :
      S0SynProof Γ (φ :: Δ) → S0SynProof (.neg φ :: Γ) Δ
  -- Right negation.
  | negR {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) :
      S0SynProof (φ :: Γ) Δ → S0SynProof Γ (.neg φ :: Δ)
  -- Left conjunction.
  | andL {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      S0SynProof (φ :: ψ :: Γ) Δ → S0SynProof (.and φ ψ :: Γ) Δ
  -- Right conjunction.
  | andR {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      S0SynProof Γ (φ :: Δ) → S0SynProof Γ (ψ :: Δ) → S0SynProof Γ (.and φ ψ :: Δ)
  -- Left disjunction.
  | orL {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      S0SynProof (φ :: Γ) Δ → S0SynProof (ψ :: Γ) Δ → S0SynProof (.or φ ψ :: Γ) Δ
  -- Right disjunction.
  | orR {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      S0SynProof Γ (φ :: ψ :: Δ) → S0SynProof Γ (.or φ ψ :: Δ)
  -- Left bounded universal instantiation.
  | bAllL {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form) :
      S0SynProof (.lt s b :: φ.substNum x s :: Γ) Δ →
      S0SynProof (.lt s b :: .bAll x b φ :: Γ) Δ
  -- Right bounded universal introduction with fresh eigenvariable `y`.
  | bAllR {Γ Δ : List SigmaB0Form} (x y : Nat) (b : NumTerm) (φ : SigmaB0Form)
      (hyb : b.maxVar < y) (hyφ : φ.maxVar < y)
      (hΓ : ∀ γ ∈ Γ, γ.maxVar < y) (hΔ : ∀ δ ∈ Δ, δ.maxVar < y) :
      S0SynProof (.lt (.var y) b :: Γ) (φ.substNum x (.var y) :: Δ) →
      S0SynProof Γ (.bAll x b φ :: Δ)
  -- Right bounded existential introduction.
  | bExR {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form) :
      S0SynProof (.lt s b :: Γ) (φ.substNum x s :: Δ) →
      S0SynProof (.lt s b :: Γ) (.bEx x b φ :: Δ)
  -- Left bounded existential elimination with fresh eigenvariable `y`.
  | bExL {Γ Δ : List SigmaB0Form} (x y : Nat) (b : NumTerm) (φ : SigmaB0Form)
      (hyb : b.maxVar < y) (hyφ : φ.maxVar < y)
      (hΓ : ∀ γ ∈ Γ, γ.maxVar < y) (hΔ : ∀ δ ∈ Δ, δ.maxVar < y) :
      S0SynProof (.lt (.var y) b :: φ.substNum x (.var y) :: Γ) Δ →
      S0SynProof (.bEx x b φ :: Γ) Δ

/-- Soundness of `S0SynProof`. -/
theorem s0SynProof_sound {Γ Δ : List SigmaB0Form} (p : S0SynProof Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word),
      (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) → ∃ δ ∈ Δ, satSigmaB0 ρ σ δ = true := by
  induction p with
  | id φ => intro ρ σ hΓ; exact ⟨φ, List.mem_cons_self, hΓ φ List.mem_cons_self⟩
  | weak hG hD _ ih =>
    intro ρ σ hΓ
    obtain ⟨δ, hδ, hsat⟩ := ih ρ σ fun γ hγ => hΓ γ (hG γ hγ)
    exact ⟨δ, hD δ hδ, hsat⟩
  | cut φ _ _ ih₁ ih₂ =>
    intro ρ σ hΓ
    rcases ih₁ ρ σ hΓ with ⟨δ, hδ, hsat⟩
    rcases List.mem_cons.mp hδ with rfl | hδ'
    · exact ih₂ ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun h => h ▸ hsat) (hΓ γ)
    · exact ⟨δ, hδ', hsat⟩
  | constL => intro ρ σ hΓ; exact Bool.noConfusion (hΓ _ List.mem_cons_self)
  | constR => intro _ _ _; exact ⟨.const true, List.mem_cons_self, rfl⟩
  | arithPos φ _ h => intro ρ σ _; exact ⟨φ, List.mem_cons_self, h ρ σ⟩
  | arithNeg φ _ h =>
    intro ρ σ hΓ
    have h1 := hΓ φ List.mem_cons_self
    rw [h ρ σ] at h1; exact Bool.noConfusion h1
  | memOob t X =>
    intro ρ σ hΓ
    have hle : (σ X).length ≤ t.eval ρ σ := of_decide_eq_true (hΓ _ List.mem_cons_self)
    have hmem : OracleCircuit.lookup (σ X) (t.eval ρ σ) = true :=
      hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    dsimp only [OracleCircuit.lookup] at hmem
    rw [List.getElem?_eq_none hle] at hmem
    exact Bool.noConfusion hmem
  | memCong t₁ t₂ X =>
    intro ρ σ hΓ
    have heq : t₁.eval ρ σ = t₂.eval ρ σ := of_decide_eq_true (hΓ _ List.mem_cons_self)
    have hmem := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨.mem t₂ X, List.mem_cons_self, ?_⟩
    show OracleCircuit.lookup (σ X) (t₂.eval ρ σ) = true
    rw [← heq]; exact hmem
  | negL φ _ ih =>
    intro ρ σ hΓ
    have hneg : satSigmaB0 ρ σ φ = false := by
      have h := hΓ _ List.mem_cons_self; simp only [satSigmaB0, Bool.not_eq_true'] at h; exact h
    obtain ⟨δ, hδ, hsat⟩ := ih ρ σ fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
    rcases List.mem_cons.mp hδ with rfl | hδ'
    · rw [hneg] at hsat; exact Bool.noConfusion hsat
    · exact ⟨δ, hδ', hsat⟩
  | negR φ _ ih =>
    intro ρ σ hΓ
    cases hφ : satSigmaB0 ρ σ φ with
    | false => exact ⟨.neg φ, List.mem_cons_self, by simp only [satSigmaB0, hφ]; rfl⟩
    | true =>
      obtain ⟨δ, hδ, hsat⟩ := ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun h => h ▸ hφ) (hΓ γ)
      exact ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩
  | andL φ ψ _ ih =>
    intro ρ σ hΓ
    have hand := hΓ _ List.mem_cons_self
    simp only [satSigmaB0, Bool.and_eq_true] at hand
    exact ih ρ σ fun γ hγ =>
      (List.mem_cons.mp hγ).elim (fun h => h ▸ hand.1) fun hγ' =>
        (List.mem_cons.mp hγ').elim (fun h => h ▸ hand.2) fun hγ'' =>
          hΓ γ (List.mem_cons_of_mem _ hγ'')
  | andR φ ψ _ _ ih₁ ih₂ =>
    intro ρ σ hΓ
    obtain ⟨δ₁, hδ₁, hs₁⟩ := ih₁ ρ σ hΓ
    rcases List.mem_cons.mp hδ₁ with heq₁ | hδ₁'
    · subst heq₁
      obtain ⟨δ₂, hδ₂, hs₂⟩ := ih₂ ρ σ hΓ
      rcases List.mem_cons.mp hδ₂ with heq₂ | hδ₂'
      · subst heq₂
        exact ⟨.and δ₁ δ₂, List.mem_cons_self, by simp only [satSigmaB0, hs₁, hs₂]; rfl⟩
      · exact ⟨δ₂, List.mem_cons_of_mem _ hδ₂', hs₂⟩
    · exact ⟨δ₁, List.mem_cons_of_mem _ hδ₁', hs₁⟩
  | orL φ ψ _ _ ih₁ ih₂ =>
    intro ρ σ hΓ
    have hor := hΓ _ List.mem_cons_self
    simp only [satSigmaB0, Bool.or_eq_true] at hor
    rcases hor with hφ | hψ
    · exact ih₁ ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun h => h ▸ hφ)
        fun hγ' => hΓ γ (List.mem_cons_of_mem _ hγ')
    · exact ih₂ ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun h => h ▸ hψ)
        fun hγ' => hΓ γ (List.mem_cons_of_mem _ hγ')
  | orR φ ψ _ ih =>
    intro ρ σ hΓ
    obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hΓ
    rcases List.mem_cons.mp hδ with heq₁ | hδ'
    · subst heq₁
      exact ⟨.or δ ψ, List.mem_cons_self, by simp only [satSigmaB0, hsat, Bool.true_or]⟩
    · rcases List.mem_cons.mp hδ' with heq₂ | hδ''
      · subst heq₂
        exact ⟨.or φ δ, List.mem_cons_self, by simp only [satSigmaB0, hsat, Bool.or_true]⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hδ'', hsat⟩
  | bAllL x b s φ _ ih =>
    intro ρ σ hΓ
    have hlt : s.eval ρ σ < b.eval ρ σ := of_decide_eq_true (hΓ _ List.mem_cons_self)
    have hall := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [satSigmaB0, List.all_eq_true, List.mem_range] at hall
    have hsub : satSigmaB0 ρ σ (φ.substNum x s) = true := by
      rw [satSigmaB0_substNum]; exact hall (s.eval ρ σ) hlt
    exact ih ρ σ fun γ hγ =>
      (List.mem_cons.mp hγ).elim (fun h => h ▸ hΓ _ List.mem_cons_self) fun hγ' =>
        (List.mem_cons.mp hγ').elim (fun h => h ▸ hsub) fun hγ'' =>
          hΓ γ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hγ''))
  | @bAllR Γ' Δ' x y b φ hyb hyφ hGf hDf _ ih =>
    intro ρ σ hΓ
    cases hall : satSigmaB0 ρ σ (.bAll x b φ) with
    | true => exact ⟨.bAll x b φ, List.mem_cons_self, hall⟩
    | false =>
      simp only [satSigmaB0, List.all_eq_false, List.mem_range] at hall
      obtain ⟨v, hv, hvfalse⟩ := hall
      have hprem : ∀ γ ∈ SigmaB0Form.lt (.var y) b :: Γ', satSigmaB0 (updateEnv ρ y v) σ γ = true := by
        intro γ hγ
        rcases List.mem_cons.mp hγ with rfl | hγ'
        · show decide (updateEnv ρ y v y < b.eval (updateEnv ρ y v) σ) = true
          rw [updateEnv_same, eval_update_fresh y v ρ σ b hyb]; exact decide_eq_true hv
        · rw [sat_update_fresh y v ρ σ γ (hGf γ hγ')]; exact hΓ γ hγ'
      obtain ⟨δ, hδ, hsat⟩ := ih (updateEnv ρ y v) σ hprem
      rcases List.mem_cons.mp hδ with rfl | hδ'
      · rw [satSigmaB0_substNum] at hsat
        have hv' : (NumTerm.var y).eval (updateEnv ρ y v) σ = v := updateEnv_same ρ y v
        rw [hv', pfi_sat_update_fresh_comm (NumFresh.of_maxVar hyφ)] at hsat
        exact absurd hsat hvfalse
      · rw [sat_update_fresh y v ρ σ δ (hDf δ hδ')] at hsat
        exact ⟨δ, List.mem_cons_of_mem _ hδ', hsat⟩
  | bExR x b s φ _ ih =>
    intro ρ σ hΓ
    have hlt : s.eval ρ σ < b.eval ρ σ := of_decide_eq_true (hΓ _ List.mem_cons_self)
    obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hΓ
    rcases List.mem_cons.mp hδ with rfl | hδ'
    · rw [satSigmaB0_substNum] at hsat
      refine ⟨.bEx x b φ, List.mem_cons_self, ?_⟩
      simp only [satSigmaB0, List.any_eq_true, List.mem_range]
      exact ⟨s.eval ρ σ, hlt, hsat⟩
    · exact ⟨δ, List.mem_cons_of_mem _ hδ', hsat⟩
  | @bExL Γ' Δ' x y b φ hyb hyφ hGf hDf _ ih =>
    intro ρ σ hΓ
    have hex := hΓ _ List.mem_cons_self
    simp only [satSigmaB0, List.any_eq_true, List.mem_range] at hex
    obtain ⟨v, hv, hvsat⟩ := hex
    have hprem : ∀ γ ∈ SigmaB0Form.lt (.var y) b :: φ.substNum x (.var y) :: Γ',
        satSigmaB0 (updateEnv ρ y v) σ γ = true := by
      intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | hγ'
      · show decide (updateEnv ρ y v y < b.eval (updateEnv ρ y v) σ) = true
        rw [updateEnv_same, eval_update_fresh y v ρ σ b hyb]; exact decide_eq_true hv
      · rcases List.mem_cons.mp hγ' with rfl | hγ''
        · rw [satSigmaB0_substNum]
          have hv' : (NumTerm.var y).eval (updateEnv ρ y v) σ = v := updateEnv_same ρ y v
          rw [hv', pfi_sat_update_fresh_comm (NumFresh.of_maxVar hyφ)]; exact hvsat
        · rw [sat_update_fresh y v ρ σ γ (hGf γ hγ'')]; exact hΓ γ (List.mem_cons_of_mem _ hγ'')
    obtain ⟨δ, hδ, hsat⟩ := ih (updateEnv ρ y v) σ hprem
    rw [sat_update_fresh y v ρ σ δ (hDf δ hδ)] at hsat
    exact ⟨δ, hδ, hsat⟩

/-- Polynomial-size admissibility predicate for `S0SynProof` relative to small variables `S`:
every bounded quantifier bound `b` introduced or instantiated is a small term. -/
def S0SynProof.Small (S : Nat → Bool) {Γ Δ : List SigmaB0Form} : S0SynProof Γ Δ → Prop
  | .id _ | .constL | .constR | .arithPos _ _ _ | .arithNeg _ _ _ | .memOob _ _ | .memCong _ _ _ =>
      True
  | .weak _ _ p | .negL _ p | .negR _ p | .andL _ _ p | .orR _ _ p => p.Small S
  | .cut _ p₁ p₂ | .andR _ _ p₁ p₂ | .orL _ _ p₁ p₂ => p₁.Small S ∧ p₂.Small S
  | .bAllL _ b _ _ p | .bExR _ b _ _ p => smallTerm S true b = true ∧ p.Small S
  | .bAllR _ y b _ _ _ _ _ p | .bExL _ y b _ _ _ _ _ p =>
      smallTerm S true b = true ∧ p.Small (updateEnv S y true)

/-- Polynomial-size exponent for compiling an `S0SynProof` into `FullGProof`. -/
def S0SynProof.gExp {Γ Δ : List SigmaB0Form} : S0SynProof Γ Δ → Nat
  | .id _ | .constL | .constR | .arithPos _ _ _ | .arithNeg _ _ _ => 1
  | .memOob _ _ | .memCong _ _ _ => 2
  | .weak _ _ p | .negL _ p | .negR _ p | .andL _ _ p | .orR _ _ p => p.gExp + 1
  | .cut _ p₁ p₂ | .andR _ _ p₁ p₂ | .orL _ _ p₁ p₂ => max p₁.gExp p₂.gExp + 3
  | .bAllL _ b _ _ p | .bExR _ b _ _ p => max p.gExp (b.polyExp + 2) + 3
  | .bAllR _ _ b _ _ _ _ _ p | .bExL _ _ b _ _ _ _ _ p => b.polyExp * (p.gExp + 4) + 5

/-- Cast a `FullGProof` along antecedent and succedent list equalities without changing proof size. -/
def FullGProof.cast {Γ₁ Γ₂ Δ₁ Δ₂ : List QBF} (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂)
    (p : FullGProof Γ₁ Δ₁) : FullGProof Γ₂ Δ₂ := hΓ ▸ hΔ ▸ p

/-- `FullGProof.cast` preserves proof size. -/
theorem FullGProof.cast_size {Γ₁ Γ₂ Δ₁ Δ₂ : List QBF} (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂)
    (p : FullGProof Γ₁ Δ₁) : (p.cast hΓ hΔ).size = p.size := by
  subst hΓ; subst hΔ; rfl

/-- Translation of an arithmetic atom reduces to `.const b` when `satSigmaB0` returns `b`. -/
theorem transS0_arithAtom {φ : SigmaB0Form} (ha : isArithAtom φ) {b : Bool} (ρ L : Nat → Nat)
    (h : ∀ σ, satSigmaB0 ρ σ φ = b) : transS0 ρ L φ = .const b := by
  let σ : Nat → Word := fun X => tab (L X) fun _ => false
  have hL : ∀ X, (σ X).length = L X := fun X => tab_length _ _
  cases φ with
  | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ =>
    dsimp only [transS0]; rw [evalLen_eq_eval hL t₁, evalLen_eq_eval hL t₂]
    exact congrArg QBF.const (h σ)
  | _ => exact ha.elim

/-- Substitution of a fresh eigenvariable `y` in `transS0`. -/
theorem transS0_substNum_fresh (x y v : Nat) (φ : SigmaB0Form) (ρ L : Nat → Nat)
    (hy : φ.maxVar < y) :
    transS0 (updateEnv ρ y v) L (φ.substNum x (.var y)) = transS0 (updateEnv ρ x v) L φ := by
  rw [transS0_substNum]
  have h1 : (NumTerm.var y).evalLen (updateEnv ρ y v) L = v := updateEnv_same ρ y v
  rw [h1]
  rcases Decidable.em (x = y) with rfl | hxy
  · rw [updateEnv_idem]
  · rw [updateEnv_comm ρ _ _ (Ne.symm hxy)]; exact transS0_update_fresh y v _ L φ hy

/-- Compile an `S0SynProof` at `(ρ, L)` into a `FullGProof` of the translated sequent. -/
def translateS0Syn {Γ Δ : List SigmaB0Form} :
    S0SynProof Γ Δ → ∀ (ρ L : Nat → Nat), FullGProof (Γ.map (transS0 ρ L)) (Δ.map (transS0 ρ L))
  | .id φ, ρ, L => .ax (transS0 ρ L φ)
  | .weak hG hD p, ρ, L =>
      .weak
        (fun _ hg => by
          rcases List.mem_map.mp hg with ⟨γ, hγ, rfl⟩; exact List.mem_map_of_mem (hG γ hγ))
        (fun _ hd => by
          rcases List.mem_map.mp hd with ⟨δ, hδ, rfl⟩; exact List.mem_map_of_mem (hD δ hδ))
        (translateS0Syn p ρ L)
  | .cut φ p₁ p₂, ρ, L => .cut (transS0 ρ L φ) (translateS0Syn p₁ ρ L) (translateS0Syn p₂ ρ L)
  | .constL, _, _ => .constL
  | .constR, _, _ => .constR
  | .arithPos φ ha h, ρ, L =>
      FullGProof.constR.cast rfl (by
        simp only [List.map_cons, List.map_nil, transS0_arithAtom ha ρ L (h ρ)])
  | .arithNeg φ ha h, ρ, L =>
      FullGProof.constL.cast (by
        simp only [List.map_cons, List.map_nil, transS0_arithAtom ha ρ L (h ρ)]) rfl
  | .memOob t X, ρ, L =>
      if hk : t.evalLen ρ L < L X then
        have h1 : transS0 ρ L (.le (.len X) t) = .const false :=
          congrArg QBF.const (decide_eq_false (Nat.not_le_of_lt hk))
        .weak (fun _ hγ => by
            rcases List.mem_singleton.mp hγ with rfl; rw [← h1]; exact List.mem_cons_self)
          (fun _ h => absurd h List.not_mem_nil) .constL
      else
        have h2 : transS0 ρ L (.mem t X) = .const false := by
          dsimp only [transS0]; simp only [hk, ite_false]
        .weak (fun _ hγ => by
            rcases List.mem_singleton.mp hγ with rfl
            rw [← h2]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          (fun _ h => absurd h List.not_mem_nil) .constL
  | .memCong t₁ t₂ X, ρ, L =>
      if heq : t₁.evalLen ρ L = t₂.evalLen ρ L then
        have hm : transS0 ρ L (.mem t₁ X) = transS0 ρ L (.mem t₂ X) := by
          dsimp only [transS0]; rw [heq]
        .weak (fun _ hγ => by
            rcases List.mem_singleton.mp hγ with rfl
            exact List.mem_cons_of_mem _ List.mem_cons_self)
          (fun _ hδ => by
            rcases List.mem_singleton.mp hδ with rfl; rw [hm]; exact List.mem_cons_self)
          (.ax (transS0 ρ L (.mem t₁ X)))
      else
        have hf : transS0 ρ L (.eq t₁ t₂) = .const false :=
          congrArg QBF.const (decide_eq_false heq)
        .weak (fun _ hγ => by
            rcases List.mem_singleton.mp hγ with rfl; rw [← hf]; exact List.mem_cons_self)
          (fun _ h => absurd h List.not_mem_nil) .constL
  | .negL φ p, ρ, L => .negL (transS0 ρ L φ) (translateS0Syn p ρ L)
  | .negR φ p, ρ, L => .negR (transS0 ρ L φ) (translateS0Syn p ρ L)
  | .andL φ ψ p, ρ, L => .andL (transS0 ρ L φ) (transS0 ρ L ψ) (translateS0Syn p ρ L)
  | .andR φ ψ p₁ p₂, ρ, L =>
      .andR (transS0 ρ L φ) (transS0 ρ L ψ) (translateS0Syn p₁ ρ L) (translateS0Syn p₂ ρ L)
  | .orL φ ψ p₁ p₂, ρ, L =>
      .orL (transS0 ρ L φ) (transS0 ρ L ψ) (translateS0Syn p₁ ρ L) (translateS0Syn p₂ ρ L)
  | .orR φ ψ p, ρ, L => .orR (transS0 ρ L φ) (transS0 ρ L ψ) (translateS0Syn p ρ L)
  | .bAllL x b s φ p, ρ, L =>
      if hk : s.evalLen ρ L < b.evalLen ρ L then
        let fs := (List.range (b.evalLen ρ L)).map fun v => transS0 (updateEnv ρ x v) L φ
        have hlen : s.evalLen ρ L < fs.length := by
          simp only [fs, List.length_map, List.length_range]; exact hk
        have hget : fs[s.evalLen ρ L] = transS0 ρ L (φ.substNum x s) := by
          simp only [fs, List.getElem_map, List.getElem_range, transS0_substNum]
        let p1 : FullGProof (fs[s.evalLen ρ L] :: transS0 ρ L (.lt s b) :: _) _ :=
          .weak (fun _ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hγ'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hγ' with rfl | hγ''
              · rw [← hget]; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hγ''))
            (fun _ h => h) (translateS0Syn p ρ L)
        .weak (fun _ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hγ'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hγ' with rfl | hγ''
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hγ''))
          (fun _ h => h) (fullG_bigAndL fs (s.evalLen ρ L) hlen p1)
      else
        have hf : transS0 ρ L (.lt s b) = .const false := congrArg QBF.const (decide_eq_false hk)
        .weak (fun _ hγ => by
            rcases List.mem_singleton.mp hγ with rfl; rw [← hf]; exact List.mem_cons_self)
          (fun _ h => absurd h List.not_mem_nil) .constL
  | @S0SynProof.bAllR Γ' Δ' x y b φ hyb hyφ hGf hDf p, ρ, L =>
      let fs := (List.range (b.evalLen ρ L)).map fun v => transS0 (updateEnv ρ x v) L φ
      fullG_bigAndR fs fun v hv =>
        have hvlt : v < b.evalLen ρ L := by
          simp only [fs, List.length_map, List.length_range] at hv; exact hv
        have hlt : transS0 (updateEnv ρ y v) L (.lt (.var y) b) = .const true :=
          congrArg QBF.const (decide_eq_true (by
            show updateEnv ρ y v y < b.evalLen (updateEnv ρ y v) L
            rw [updateEnv_same, evalLen_update_fresh y v ρ L b hyb]; exact hvlt))
        have hΓeq : Γ'.map (transS0 (updateEnv ρ y v) L) = Γ'.map (transS0 ρ L) :=
          List.map_congr_left fun γ hγ => transS0_update_fresh y v ρ L γ (hGf γ hγ)
        have hΔeq : Δ'.map (transS0 (updateEnv ρ y v) L) = Δ'.map (transS0 ρ L) :=
          List.map_congr_left fun δ hδ => transS0_update_fresh y v ρ L δ (hDf δ hδ)
        have hφeq : transS0 (updateEnv ρ y v) L (φ.substNum x (.var y)) = fs[v] := by
          simp only [fs, List.getElem_map, List.getElem_range]
          exact transS0_substNum_fresh x y v φ ρ L hyφ
        .cut (.const true)
          (.weak (fun _ h => absurd h List.not_mem_nil) (fun _ hδ => by
            rcases List.mem_singleton.mp hδ with rfl; exact List.mem_cons_self) .constR)
          ((translateS0Syn p (updateEnv ρ y v) L).cast
            (by simp only [List.map_cons, hlt, hΓeq]) (by simp only [List.map_cons, hφeq, hΔeq]))
  | .bExR x b s φ p, ρ, L =>
      if hk : s.evalLen ρ L < b.evalLen ρ L then
        let fs := (List.range (b.evalLen ρ L)).map fun v => transS0 (updateEnv ρ x v) L φ
        have hlen : s.evalLen ρ L < fs.length := by
          simp only [fs, List.length_map, List.length_range]; exact hk
        have hget : transS0 ρ L (φ.substNum x s) = fs[s.evalLen ρ L] := by
          simp only [fs, List.getElem_map, List.getElem_range, transS0_substNum]
        fullG_bigOrR fs (s.evalLen ρ L) hlen
          ((translateS0Syn p ρ L).cast rfl (by simp only [List.map_cons, hget]))
      else
        have hf : transS0 ρ L (.lt s b) = .const false := congrArg QBF.const (decide_eq_false hk)
        .weak (fun _ hγ => by
            rcases List.mem_singleton.mp hγ with rfl; rw [← hf]; exact List.mem_cons_self)
          (fun _ h => absurd h List.not_mem_nil) .constL
  | @S0SynProof.bExL Γ' Δ' x y b φ hyb hyφ hGf hDf p, ρ, L =>
      let fs := (List.range (b.evalLen ρ L)).map fun v => transS0 (updateEnv ρ x v) L φ
      fullG_bigOrL fs fun v hv =>
        have hvlt : v < b.evalLen ρ L := by
          simp only [fs, List.length_map, List.length_range] at hv; exact hv
        have hlt : transS0 (updateEnv ρ y v) L (.lt (.var y) b) = .const true :=
          congrArg QBF.const (decide_eq_true (by
            show updateEnv ρ y v y < b.evalLen (updateEnv ρ y v) L
            rw [updateEnv_same, evalLen_update_fresh y v ρ L b hyb]; exact hvlt))
        have hΓeq : Γ'.map (transS0 (updateEnv ρ y v) L) = Γ'.map (transS0 ρ L) :=
          List.map_congr_left fun γ hγ => transS0_update_fresh y v ρ L γ (hGf γ hγ)
        have hΔeq : Δ'.map (transS0 (updateEnv ρ y v) L) = Δ'.map (transS0 ρ L) :=
          List.map_congr_left fun δ hδ => transS0_update_fresh y v ρ L δ (hDf δ hδ)
        have hφeq : transS0 (updateEnv ρ y v) L (φ.substNum x (.var y)) = fs[v] := by
          simp only [fs, List.getElem_map, List.getElem_range]
          exact transS0_substNum_fresh x y v φ ρ L hyφ
        .cut (.const true)
          (.weak (fun _ h => absurd h List.not_mem_nil) (fun _ hδ => by
            rcases List.mem_singleton.mp hδ with rfl; exact List.mem_cons_self) .constR)
          ((translateS0Syn p (updateEnv ρ y v) L).cast
            (by simp only [List.map_cons, hlt, hφeq, hΓeq]) hΔeq)

/-- Arithmetic helper: `M ^ e + 1 ≤ M ^ (e + 1)` for `2 ≤ M`. -/
theorem pow_add_one_le {M e : Nat} (hM : 2 ≤ M) : M ^ e + 1 ≤ M ^ (e + 1) := by
  have hpos : 1 ≤ M ^ e := Nat.pow_pos (by omega)
  have hmul : M ^ e * 2 ≤ M ^ (e + 1) :=
    calc M ^ e * 2 ≤ M ^ e * M := Nat.mul_le_mul_left _ hM
      _ = M ^ (e + 1) := (Nat.pow_succ _ _).symm
  omega

/-- Polynomial size bound for `translateS0Syn` under `S0SynProof.Small` and `GSmallEnv`. -/
theorem translateS0Syn_size {Γ Δ : List SigmaB0Form} (p : S0SynProof Γ Δ) :
    ∀ (S : Nat → Bool) (M : Nat) (ρ L : Nat → Nat),
      p.Small S → GSmallEnv S M ρ L → (translateS0Syn p ρ L).size ≤ M ^ p.gExp := by
  induction p with
  | id _ | constL | constR =>
    intro _ M _ _ _ hE
    exact Nat.pow_pos (by have := hE.1; omega)
  | arithPos _ _ _ | arithNeg _ _ _ =>
    intro _ M _ _ _ hE
    simp only [translateS0Syn, FullGProof.cast_size, FullGProof.size, S0SynProof.gExp]
    exact Nat.pow_pos (by have := hE.1; omega)
  | memOob _ _ | memCong _ _ _ =>
    intro _ M _ _ _ hE
    have h4 : 4 ≤ M ^ 2 := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hE.1 2)
    dsimp only [translateS0Syn, S0SynProof.gExp]
    split <;> simp only [FullGProof.size] <;> omega
  | weak _ _ p ih | negL _ p ih | negR _ p ih | andL _ _ p ih | orR _ _ p ih =>
    intro S M ρ L hS hE
    have h1 := ih S M ρ L hS hE
    have h2 := pow_add_one_le (e := p.gExp) hE.1
    show (translateS0Syn p ρ L).size + 1 ≤ M ^ (p.gExp + 1)
    omega
  | cut _ _ _ ih₁ ih₂ | andR _ _ _ _ ih₁ ih₂ | orL _ _ _ _ ih₁ ih₂ =>
    intro S M ρ L ⟨hS₁, hS₂⟩ hE
    have h1 := ih₁ S M ρ L hS₁ hE
    have h2 := ih₂ S M ρ L hS₂ hE
    exact pow_sum_le hE.1 h1 h2 (c := 1)
  | bAllL x b s φ p ih =>
    intro S M ρ L ⟨hb, hS⟩ hE
    have hM := hE.1
    have h1 := ih S M ρ L hS hE
    have hB : b.evalLen ρ L ≤ M ^ b.polyExp :=
      smallTerm_le S true M hM ρ L hE.2.1 (fun _ => hE.2.2.1) b hb
    have h2B : 2 * b.evalLen ρ L ≤ M ^ (b.polyExp + 2) := by
      have hmul : 2 * M ^ b.polyExp ≤ M ^ (b.polyExp + 1) :=
        calc 2 * M ^ b.polyExp = M ^ b.polyExp * 2 := Nat.mul_comm _ _
          _ ≤ M ^ b.polyExp * M := Nat.mul_le_mul_left _ hM
          _ = M ^ (b.polyExp + 1) := (Nat.pow_succ _ _).symm
      exact Nat.le_trans (Nat.mul_le_mul_left 2 hB)
        (Nat.le_trans hmul (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
    dsimp only [translateS0Syn, S0SynProof.gExp]
    rcases Decidable.em (s.evalLen ρ L < b.evalLen ρ L) with hk | hk
    · simp only [hk, ↓reduceDIte, FullGProof.size]
      refine Nat.le_trans (Nat.add_le_add_right (fullG_bigAndL_size _ _ _ _) 1) ?_
      simp only [List.length_map, List.length_range, FullGProof.size]
      have hx := Nat.le_trans h1 (Nat.pow_le_pow_right (by omega)
        (Nat.le_max_left p.gExp (b.polyExp + 2)))
      have hy := Nat.le_trans h2B (Nat.pow_le_pow_right (by omega)
        (Nat.le_max_right p.gExp (b.polyExp + 2)))
      have h4 : 2 ≤ M ^ max p.gExp (b.polyExp + 2) :=
        Nat.le_trans hM (le_self_pow' hM (by have := NumTerm.polyExp_pos b; omega))
      have hmul : M ^ max p.gExp (b.polyExp + 2) * 4 ≤ M ^ (max p.gExp (b.polyExp + 2) + 3) :=
        calc M ^ max p.gExp (b.polyExp + 2) * 4
          _ = M ^ max p.gExp (b.polyExp + 2) * 2 * 2 := by ring
          _ ≤ M ^ max p.gExp (b.polyExp + 2) * M * M :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) hM
          _ = M ^ (max p.gExp (b.polyExp + 2) + 1) * M := congrArg (· * M) (Nat.pow_succ _ _).symm
          _ = M ^ (max p.gExp (b.polyExp + 2) + 2) := (Nat.pow_succ _ _).symm
          _ ≤ M ^ (max p.gExp (b.polyExp + 2) + 3) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      omega
    · simp only [hk, ↓reduceDIte, FullGProof.size]
      exact Nat.le_trans hM (le_self_pow' hM (by omega))
  | bExR x b s φ p ih =>
    intro S M ρ L ⟨hb, hS⟩ hE
    have hM := hE.1
    have h1 := ih S M ρ L hS hE
    have hB : b.evalLen ρ L ≤ M ^ b.polyExp :=
      smallTerm_le S true M hM ρ L hE.2.1 (fun _ => hE.2.2.1) b hb
    have h2B : 2 * b.evalLen ρ L ≤ M ^ (b.polyExp + 2) := by
      have hmul : 2 * M ^ b.polyExp ≤ M ^ (b.polyExp + 1) :=
        calc 2 * M ^ b.polyExp = M ^ b.polyExp * 2 := Nat.mul_comm _ _
          _ ≤ M ^ b.polyExp * M := Nat.mul_le_mul_left _ hM
          _ = M ^ (b.polyExp + 1) := (Nat.pow_succ _ _).symm
      exact Nat.le_trans (Nat.mul_le_mul_left 2 hB)
        (Nat.le_trans hmul (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
    dsimp only [translateS0Syn, S0SynProof.gExp]
    rcases Decidable.em (s.evalLen ρ L < b.evalLen ρ L) with hk | hk
    · simp only [hk, ↓reduceDIte]
      refine Nat.le_trans (fullG_bigOrR_size _ _ _ _) ?_
      simp only [List.length_map, List.length_range, FullGProof.cast_size]
      have hsum : (translateS0Syn p ρ L).size + 2 * b.evalLen ρ L + 1 ≤
          M ^ (max p.gExp (b.polyExp + 2) + 3) := pow_sum_le hM h1 h2B (c := 1)
      omega
    · simp only [hk, ↓reduceDIte, FullGProof.size]
      exact Nat.le_trans hM (le_self_pow' hM (by omega))
  | bAllR x y b φ _ _ _ _ p ih =>
    intro S M ρ L ⟨hb, hS⟩ hE
    have hM := hE.1
    have hbpe : 1 ≤ b.polyExp := NumTerm.polyExp_pos b
    have hB : b.evalLen ρ L ≤ M ^ b.polyExp :=
      smallTerm_le S true M hM ρ L hE.2.1 (fun _ => hE.2.2.1) b hb
    dsimp only [translateS0Syn, S0SynProof.gExp]
    refine Nat.le_trans (fullG_bigAndR_size _ _ ((M ^ b.polyExp) ^ p.gExp + 3) fun v hv => ?_) ?_
    · rw [List.length_map, List.length_range] at hv
      simp only [FullGProof.size, FullGProof.cast_size]
      have := ih (updateEnv S y true) (M ^ b.polyExp) (updateEnv ρ y v) L hS
        (gSmallEnv_ext hE hbpe (Nat.lt_of_lt_of_le hv hB))
      omega
    · rw [List.length_map, List.length_range]
      have hstep := pow_poly_step hM hB (Nat.le_refl ((M ^ b.polyExp) ^ p.gExp))
      have h1 := pow_add_one_le (e := b.polyExp * (p.gExp + 4) + 4) hM
      have h31 : (M ^ b.polyExp) ^ p.gExp + 3 + 1 = (M ^ b.polyExp) ^ p.gExp + 4 := by omega
      have h41 : b.polyExp * (p.gExp + 4) + 4 + 1 = b.polyExp * (p.gExp + 4) + 5 := by omega
      rw [h31]; rw [h41] at h1; omega
  | bExL x y b φ _ _ _ _ p ih =>
    intro S M ρ L ⟨hb, hS⟩ hE
    have hM := hE.1
    have hbpe : 1 ≤ b.polyExp := NumTerm.polyExp_pos b
    have hB : b.evalLen ρ L ≤ M ^ b.polyExp :=
      smallTerm_le S true M hM ρ L hE.2.1 (fun _ => hE.2.2.1) b hb
    dsimp only [translateS0Syn, S0SynProof.gExp]
    refine Nat.le_trans (fullG_bigOrL_size _ _ ((M ^ b.polyExp) ^ p.gExp + 3) fun v hv => ?_) ?_
    · rw [List.length_map, List.length_range] at hv
      simp only [FullGProof.size, FullGProof.cast_size]
      have := ih (updateEnv S y true) (M ^ b.polyExp) (updateEnv ρ y v) L hS
        (gSmallEnv_ext hE hbpe (Nat.lt_of_lt_of_le hv hB))
      omega
    · rw [List.length_map, List.length_range]
      have hstep := pow_poly_step hM hB (Nat.le_refl ((M ^ b.polyExp) ^ p.gExp))
      have h1 := pow_add_one_le (e := b.polyExp * (p.gExp + 4) + 4) hM
      have h31 : (M ^ b.polyExp) ^ p.gExp + 3 + 1 = (M ^ b.polyExp) ^ p.gExp + 4 := by omega
      have h41 : b.polyExp * (p.gExp + 4) + 4 + 1 = b.polyExp * (p.gExp + 4) + 5 := by omega
      rw [h31]; rw [h41] at h1; omega

/-! ### Block Substitution Algebra and Binary Halving Paths for `Σ¹_1`-`PIND` -/

/-- `qbfSubstBlock` depends only on `F k` for `k < m`. -/
theorem qbfSubstBlock_congr (X : Nat) (F G : Nat → QBF) :
    ∀ (m : Nat) (φ : QBF), (∀ k < m, F k = G k) →
      qbfSubstBlock X m F φ = qbfSubstBlock X m G φ
  | 0, _, _ => rfl
  | m + 1, φ, h => by
      dsimp only [qbfSubstBlock]
      rw [h m (Nat.lt_succ_self m)]
      exact qbfSubstBlock_congr X F G m _ fun k hk => h k (Nat.lt_succ_of_lt hk)

/-- Substituting each `strBitVar X k` by itself is the identity on quantifier-free QBFs. -/
theorem qbfSubstBlock_id (X : Nat) :
    ∀ (m : Nat) (φ : QBF), φ.IsQF → qbfSubstBlock X m (fun k => .var (strBitVar X k)) φ = φ := by
  have h1 : ∀ (v : Nat) (φ : QBF), φ.IsQF → φ.substF v (.var v) = φ := by
    intro v φ
    induction φ with
    | var i =>
      intro _; dsimp only [QBF.substF]
      rcases Decidable.em (i = v) with rfl | h
      · simp only [ite_true]
      · simp only [h, ite_false]
    | const _ => intro _; rfl
    | neg φ ih => intro h; exact congrArg QBF.neg (ih h)
    | and _ _ ih₁ ih₂ => intro ⟨h₁, h₂⟩; exact congrArg₂ QBF.and (ih₁ h₁) (ih₂ h₂)
    | or _ _ ih₁ ih₂ => intro ⟨h₁, h₂⟩; exact congrArg₂ QBF.or (ih₁ h₁) (ih₂ h₂)
    | ex _ _ _ | all _ _ _ => intro h; exact h.elim
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro φ hqf
    dsimp only [qbfSubstBlock]
    rw [h1 (strBitVar X m) φ hqf]
    exact ih φ hqf

/-- Decidable dichotomy: either `v = strBitVar X k` for some `k < m`, or `v ≠ strBitVar X k` for
all `k < m`. -/
theorem exists_strBitVar_lt_or_ne (X v : Nat) :
    ∀ m : Nat, (∃ k < m, v = strBitVar X k) ∨ (∀ k < m, v ≠ strBitVar X k)
  | 0 => Or.inr fun _ hk => absurd hk (Nat.not_lt_zero _)
  | m + 1 =>
      (Decidable.em (v = strBitVar X m)).elim
        (fun h => Or.inl ⟨m, Nat.lt_succ_self m, h⟩)
        (fun hne => (exists_strBitVar_lt_or_ne X v m).elim
          (fun ⟨k, hk, he⟩ => Or.inl ⟨k, Nat.lt_succ_of_lt hk, he⟩)
          (fun hall => Or.inr fun k hk =>
            (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (hall k) fun he => he ▸ hne))

/-- Composing variable-block renaming `X ↦ Y` followed by `Y ↦ Z` (for `Y ≠ X` and `Y ≠ Z`)
equals direct renaming `X ↦ Z` on any quantifier-free QBF with `NoStrVar Y`. -/
theorem qbfSubstBlock_ren_comp (X Y Z : Nat) (hYX : Y ≠ X) (hYZ : Y ≠ Z) (m : Nat) :
    ∀ φ : QBF, φ.NoStrVar Y →
      qbfSubstBlock Y m (fun k => .var (strBitVar Z k))
        (qbfSubstBlock X m (fun k => .var (strBitVar Y k)) φ) =
      qbfSubstBlock X m (fun k => .var (strBitVar Z k)) φ
  | .var v, hY => by
      rcases exists_strBitVar_lt_or_ne X v m with ⟨k, hk, rfl⟩ | hall
      · rw [qbfSubstBlock_var_hit X (fun j => .var (strBitVar Y j))
              (fun _ _ he => hYX (strBitVar_inj he).1) m k hk,
            qbfSubstBlock_var_hit Y (fun j => .var (strBitVar Z j))
              (fun _ _ he => hYZ.symm (strBitVar_inj he).1) m k hk]
        rcases Decidable.em (Z = X) with rfl | hZX
        · exact (qbfSubstBlock_id Z m (.var (strBitVar Z k)) trivial).symm
        · exact (qbfSubstBlock_var_hit X (fun j => .var (strBitVar Z j))
              (fun _ _ he => hZX (strBitVar_inj he).1) m k hk).symm
      · rw [qbfSubstBlock_var_ne X _ v m hall,
            qbfSubstBlock_var_ne Y _ v m (fun j _ => hY j),
            qbfSubstBlock_var_ne X _ v m hall]
  | .const _, _ => by rw [qbfSubstBlock_const, qbfSubstBlock_const, qbfSubstBlock_const]
  | .neg φ, hY => by
      rw [qbfSubstBlock_neg, qbfSubstBlock_neg, qbfSubstBlock_neg,
        qbfSubstBlock_ren_comp X Y Z hYX hYZ m φ hY]
  | .and φ ψ, ⟨h₁, h₂⟩ => by
      rw [qbfSubstBlock_and, qbfSubstBlock_and, qbfSubstBlock_and,
        qbfSubstBlock_ren_comp X Y Z hYX hYZ m φ h₁,
        qbfSubstBlock_ren_comp X Y Z hYX hYZ m ψ h₂]
  | .or φ ψ, ⟨h₁, h₂⟩ => by
      rw [qbfSubstBlock_or, qbfSubstBlock_or, qbfSubstBlock_or,
        qbfSubstBlock_ren_comp X Y Z hYX hYZ m φ h₁,
        qbfSubstBlock_ren_comp X Y Z hYX hYZ m ψ h₂]

/-- Renaming `X ↦ Z` (`Z ≠ X`) makes every bit variable `strBitVar X k` (`k < m`) fresh. -/
theorem qbfSubstBlock_varFresh_elim (X Z : Nat) (hZX : Z ≠ X) (m : Nat) :
    ∀ φ : QBF, φ.IsQF → ∀ k < m,
      (qbfSubstBlock X m (fun j => .var (strBitVar Z j)) φ).VarFresh (strBitVar X k)
  | .var v, _, k, hk, a, b => by
      rcases exists_strBitVar_lt_or_ne X v m with ⟨j, hj, rfl⟩ | hall
      · rw [qbfSubstBlock_var_hit X (fun i => .var (strBitVar Z i))
              (fun _ _ he => hZX (strBitVar_inj he).1) m j hj]
        exact updateEnv_ne a b fun he => hZX (strBitVar_inj he).1
      · rw [qbfSubstBlock_var_ne X _ v m hall]
        exact updateEnv_ne a b (hall k hk)
  | .const _, _, _, _, _, _ => by rw [qbfSubstBlock_const]; rfl
  | .neg φ, hqf, k, hk, a, b => by
      rw [qbfSubstBlock_neg]
      exact congrArg (!·) (qbfSubstBlock_varFresh_elim X Z hZX m φ hqf k hk a b)
  | .and φ ψ, ⟨h₁, h₂⟩, k, hk, a, b => by
      rw [qbfSubstBlock_and]
      exact congrArg₂ (· && ·) (qbfSubstBlock_varFresh_elim X Z hZX m φ h₁ k hk a b)
        (qbfSubstBlock_varFresh_elim X Z hZX m ψ h₂ k hk a b)
  | .or φ ψ, ⟨h₁, h₂⟩, k, hk, a, b => by
      rw [qbfSubstBlock_or]
      exact congrArg₂ (· || ·) (qbfSubstBlock_varFresh_elim X Z hZX m φ h₁ k hk a b)
        (qbfSubstBlock_varFresh_elim X Z hZX m ψ h₂ k hk a b)

/-- Variable-block substitution preserves quantifier-freeness. -/
theorem qbfSubstBlock_var_isQF (X Z : Nat) :
    ∀ (m : Nat) (φ : QBF), φ.IsQF → (qbfSubstBlock X m (fun j => .var (strBitVar Z j)) φ).IsQF
  | 0, _, h => h
  | m + 1, φ, h =>
      qbfSubstBlock_var_isQF X Z m _ (QBF.substF_isQF (ψ := .var (strBitVar Z m)) trivial φ h)

/-- Reverse alpha-renaming `qbfExBlock X m φ ⊢ qbfExBlock Z m (ren X→Z φ)` in `1 + m + m` steps
for `Z ≠ X` and `φ.NoStrVar Z`. -/
def fullG_exBlock_alpha_to {X Z : Nat} (hZX : Z ≠ X) (m : Nat) (φ : QBF) (hqf : φ.IsQF)
    (hZφ : φ.NoStrVar Z) :
    FullGProof [qbfExBlock X m φ]
      [qbfExBlock Z m (qbfSubstBlock X m (fun k => .var (strBitVar Z k)) φ)] :=
  let φZ := qbfSubstBlock X m (fun k => .var (strBitVar Z k)) φ
  have hinv : qbfSubstBlock Z m (fun k => .var (strBitVar X k)) φZ = φ := by
    rw [qbfSubstBlock_ren_comp X Z X hZX hZX m φ hZφ, qbfSubstBlock_id X m φ hqf]
  let p1 : FullGProof [φ] [qbfExBlock Z m φZ] :=
    fullG_exBlock_intro Z (fun k => .var (strBitVar X k)) (fun _ => trivial)
      (fun _ _ a b => updateEnv_ne a b fun he => hZX.symm (strBitVar_inj he).1)
      m φZ (qbfSubstBlock_var_isQF X Z m φ hqf) ((FullGProof.ax φ).cast rfl (by rw [hinv]))
  fullG_exBlock_elim X m φ
    (fun k hk => ⟨fun _ h => absurd h List.not_mem_nil, fun _ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact qbfExBlock_varFresh Z m (strBitVar X k) φZ
        (qbfSubstBlock_varFresh_elim X Z hZX m φ hqf k hk)⟩)
    p1

/-- Size of `fullG_exBlock_alpha_to` is `1 + m + m`. -/
theorem fullG_exBlock_alpha_to_size {X Z : Nat} (hZX : Z ≠ X) (m : Nat) (φ : QBF) (hqf : φ.IsQF)
    (hZφ : φ.NoStrVar Z) : (fullG_exBlock_alpha_to hZX m φ hqf hZφ).size = 1 + m + m := by
  dsimp only [fullG_exBlock_alpha_to]
  rw [fullG_exBlock_elim_size]
  let φZ := qbfSubstBlock X m (fun k => .var (strBitVar Z k)) φ
  have hinv : qbfSubstBlock Z m (fun k => .var (strBitVar X k)) φZ = φ := by
    rw [qbfSubstBlock_ren_comp X Z X hZX hZX m φ hZφ, qbfSubstBlock_id X m φ hqf]
  have h := fullG_exBlock_intro_size Z (fun k => .var (strBitVar X k)) (fun _ => trivial)
    (fun _ _ a b => updateEnv_ne a b fun he => hZX.symm (strBitVar_inj he).1)
    m φZ (qbfSubstBlock_var_isQF X Z m φ hqf) ((FullGProof.ax φ).cast rfl (by rw [hinv]))
  rw [FullGProof.cast_size] at h
  exact congrArg (· + m) h

/-- Every natural number `n` satisfies `n < 2 ^ blen n`. -/
theorem blen_lt_pow : ∀ n : Nat, n < 2 ^ blen n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [blen_zero]; decide
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide : 1 < 2)
      have hrec := ih ((m + 1) / 2) hdiv
      rw [blen_pos (m + 1) (Nat.succ_pos m), Nat.pow_succ]; omega

/-- If `n < 2 ^ k` then `blen n ≤ k`. -/
theorem blen_le_of_lt_pow : ∀ (k n : Nat), n < 2 ^ k → blen n ≤ k
  | 0, n, h => by
      have hn : n = 0 := by omega
      rw [hn, blen_zero]
  | k + 1, n, h => by
      cases n with
      | zero => rw [blen_zero]; exact Nat.zero_le _
      | succ m =>
        rw [blen_pos (m + 1) (Nat.succ_pos m)]
        have hdiv : (m + 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
        exact Nat.succ_le_succ (blen_le_of_lt_pow k ((m + 1) / 2) hdiv)

/-- Binary prefix path `pindPath N k = ⌊N / 2^(blen N - k)⌋` walking from `0` to `N` by
doubling/doubling-plus-one steps in `blen N` steps. -/
def pindPath (N k : Nat) : Nat := N / 2 ^ (blen N - k)

/-- `pindPath N 0 = 0`. -/
theorem pindPath_zero (N : Nat) : pindPath N 0 = 0 :=
  Nat.div_eq_of_lt (by simpa only [Nat.sub_zero] using blen_lt_pow N)

/-- `pindPath N (blen N) = N`. -/
theorem pindPath_end (N : Nat) : pindPath N (blen N) = N := by
  dsimp only [pindPath]; rw [Nat.sub_self, Nat.pow_zero, Nat.div_one]

/-- Every prefix along `pindPath` is at most `N`. -/
theorem pindPath_le (N k : Nat) : pindPath N k ≤ N := Nat.div_le_self _ _

/-- Each step of `pindPath` either doubles or doubles-plus-one. -/
theorem pindPath_step {N k : Nat} (hk : k < blen N) :
    pindPath N (k + 1) = pindPath N k + pindPath N k ∨
      pindPath N (k + 1) = pindPath N k + pindPath N k + 1 := by
  have hsub : blen N - k = (blen N - (k + 1)) + 1 := by omega
  have hhalf : pindPath N k = pindPath N (k + 1) / 2 := by
    dsimp only [pindPath]
    rw [hsub, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  rw [hhalf]; omega

/-- Every `NumTerm` is small when all number variables are marked small. -/
theorem smallTerm_all_true : ∀ t : NumTerm, smallTerm (fun _ => true) true t = true
  | .var _ | .zero | .one | .len _ => rfl
  | .add t₁ t₂ | .mul t₁ t₂ => by
      show (smallTerm (fun _ => true) true t₁ && smallTerm (fun _ => true) true t₂) = true
      rw [smallTerm_all_true t₁, smallTerm_all_true t₂]; rfl

/-- Any `NumTerm` evaluated at an environment with all values `≤ B` (`2 ≤ B`) is bounded by
`B ^ t.polyExp`. -/
theorem evalLen_le_pow (B : Nat) (hB : 2 ≤ B) (ρ L : Nat → Nat)
    (hρ : ∀ x, ρ x ≤ B) (hL : ∀ X, L X ≤ B) (t : NumTerm) :
    t.evalLen ρ L ≤ B ^ t.polyExp :=
  smallTerm_le (fun _ => true) true B hB ρ L (fun x _ => hρ x) (fun _ X => hL X) t
    (smallTerm_all_true t)

/-! ### Syntactic `U¹₂` Sequent Calculus (`U12SynProof`) and Translation `U¹₂ → G` -/

/-- Explicit syntactic `U¹₂` sequent calculus (`S0SynProof` leaves + structural rules + `Σ¹_1`
comprehension `exR` + `Σ¹_1` cut + `Σ¹_1`-`PIND`), admitting both faithful embedding into `U12Proof`
and uniform polynomial-size translation into `FullGProof`. -/
inductive U12SynProof : List SigmaB0Form → List Sig11 → Type where
  -- Lift a syntactic `Σ^B_0` proof `Γ ⊢ φ` into `U¹₂`.
  | s0 {Γ : List SigmaB0Form} (φ : SigmaB0Form) (Δ : List Sig11) :
      S0SynProof Γ [φ] → U12SynProof Γ (.s0 φ :: Δ)
  -- Left structural weakening/exchange/contraction.
  | weakL {Γ Γ' : List SigmaB0Form} {Δ : List Sig11} (h : ∀ γ ∈ Γ, γ ∈ Γ') :
      U12SynProof Γ Δ → U12SynProof Γ' Δ
  -- Right weakening.
  | weakR {Γ : List SigmaB0Form} {Δ : List Sig11} (δ : Sig11) :
      U12SynProof Γ Δ → U12SynProof Γ (δ :: Δ)
  -- Right exchange.
  | exchR {Γ : List SigmaB0Form} (Δ₁ : List Sig11) (δ₁ δ₂ : Sig11) {Δ₂ : List Sig11} :
      U12SynProof Γ (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) → U12SynProof Γ (Δ₁ ++ δ₂ :: δ₁ :: Δ₂)
  -- Right contraction.
  | contrR {Γ : List SigmaB0Form} {Δ : List Sig11} (δ : Sig11) :
      U12SynProof Γ (δ :: δ :: Δ) → U12SynProof Γ (δ :: Δ)
  -- Right negation for `Σ^B_0` formulas.
  | negR {Γ : List SigmaB0Form} {Δ : List Sig11} (φ : SigmaB0Form) :
      U12SynProof (φ :: Γ) Δ → U12SynProof Γ (.s0 (.neg φ) :: Δ)
  -- `Σ^B_0` cut.
  | cutS0 {Γ : List SigmaB0Form} {Δ : List Sig11} (φ : SigmaB0Form) :
      U12SynProof Γ (.s0 φ :: Δ) → U12SynProof (φ :: Γ) Δ → U12SynProof Γ Δ
  -- Second-order existential introduction via `Σ^B_0`-comprehension `F`.
  | exR {Γ : List SigmaB0Form} {Δ : List Sig11} (X : Nat) (F : SigmaB0StrDef)
      (φ : SigmaB0Form) :
      U12SynProof Γ (.s0 (φ.substStr X F) :: Δ) →
      U12SynProof Γ (.ex X F.lenTerm φ :: Δ)
  -- `Σ¹_1` cut with syntactically fresh eigen-string `Z`.
  | cutS1 {Γ : List SigmaB0Form} {Δ : List Sig11} (X Z : Nat) (t : NumTerm) (ψ : SigmaB0Form)
      (htZ : t.hasStrVar Z = false) (hψZ : Z = X ∨ ψ.hasStrVar Z = false)
      (hΓZ : ∀ γ ∈ Γ, γ.hasStrVar Z = false) (hΔZ : ∀ δ ∈ Δ, δ.hasStrVar Z = false) :
      U12SynProof Γ (.ex X t ψ :: Δ) →
      U12SynProof (.eq (.len Z) t :: ψ.substStr X (strVarDef Z) :: Γ) Δ →
      U12SynProof Γ Δ
  -- `Σ¹_1`-`PIND` with syntactically fresh eigenvariable `y` and witness string `X`.
  | pind {Γ : List SigmaB0Form} (x y X : Nat) (t s : NumTerm) (φ : SigmaB0Form)
      (hφy : φ.maxVar < y) (hty : t.maxVar < y) (hsy : s.maxVar < y)
      (hΓy : ∀ γ ∈ Γ, γ.maxVar < y) (htX : t.hasStrVar X = false)
      (hsX : s.hasStrVar X = false) (hΓX : ∀ γ ∈ Γ, γ.hasStrVar X = false) :
      U12SynProof Γ [.ex X t (φ.substNum x .zero)] →
      U12SynProof (.eq (.len X) t :: φ.substNum x (.var y) :: Γ)
        [.ex X t (φ.substNum x (numDbl y))] →
      U12SynProof (.eq (.len X) t :: φ.substNum x (.var y) :: Γ)
        [.ex X t (φ.substNum x (numDbl1 y))] →
      U12SynProof Γ [.ex X t (φ.substNum x s)]

/-- Every `U12SynProof` embeds faithfully into `U12Proof`. -/
def U12SynProof.toU12Proof {Γ : List SigmaB0Form} {Δ : List Sig11} :
    U12SynProof Γ Δ → U12Proof Γ Δ
  | .s0 φ Δ p =>
      .ax φ Δ fun ρ σ hΓ => by
        obtain ⟨δ, hδ, hsat⟩ := s0SynProof_sound p ρ σ hΓ
        rcases List.mem_singleton.mp hδ with rfl; exact hsat
  | .weakL h q => .weakL h q.toU12Proof
  | .weakR δ q => .weakR δ q.toU12Proof
  | .exchR Δ₁ δ₁ δ₂ q => .exchR Δ₁ δ₁ δ₂ q.toU12Proof
  | .contrR δ q => .contrR δ q.toU12Proof
  | .negR φ q => .negR φ q.toU12Proof
  | .cutS0 φ q₁ q₂ => .cutS0 φ q₁.toU12Proof q₂.toU12Proof
  | .exR X F φ q => .exR X F φ q.toU12Proof
  | .cutS1 X Z t ψ htZ hψZ hΓZ hΔZ q₁ q₂ =>
      .cutS1 X Z t ψ
        ⟨StrFreshT.of_hasStrVar htZ,
          hψZ.elim Or.inl (fun h => Or.inr (StrFresh.of_hasStrVar h)),
          fun γ hγ => StrFresh.of_hasStrVar (hΓZ γ hγ),
          fun δ hδ => Sig11.Fresh.of_hasStrVar (hΔZ δ hδ)⟩
        q₁.toU12Proof q₂.toU12Proof
  | .pind x y X t s φ hφy hty hsy hΓy htX hsX hΓX q₀ q₁ q₂ =>
      .pind rfl x y X t s φ
        ⟨NumFresh.of_maxVar hφy, NumFreshT.of_maxVar hty, NumFreshT.of_maxVar hsy,
          fun γ hγ => NumFresh.of_maxVar (hΓy γ hγ),
          StrFreshT.of_hasStrVar htX, StrFreshT.of_hasStrVar hsX,
          fun γ hγ => StrFresh.of_hasStrVar (hΓX γ hγ)⟩
        q₀.toU12Proof q₁.toU12Proof q₂.toU12Proof

/-- Small-bound admissibility predicate for `U12SynProof` guaranteeing polynomial-size translation
into `FullGProof`: every bounded quantifier bound and every witness string length term is small,
and `PIND` eigenvariables are non-small. -/
def U12SynProof.Small (S : Nat → Bool) {Γ : List SigmaB0Form} {Δ : List Sig11} :
    U12SynProof Γ Δ → Prop
  | .s0 _ _ p => p.Small S
  | .weakL _ q | .weakR _ q | .exchR _ _ _ q | .contrR _ q | .negR _ q => q.Small S
  | .cutS0 _ q₁ q₂ => q₁.Small S ∧ q₂.Small S
  | .exR _ F φ q => smallTerm S true F.lenTerm = true ∧ sharp true φ S = true ∧ q.Small S
  | .cutS1 _ _ t ψ _ _ _ _ q₁ q₂ =>
      smallTerm S true t = true ∧ sharp true ψ S = true ∧ q₁.Small S ∧ q₂.Small S
  | .pind _ y _ t _ _ _ _ _ _ _ _ _ q₀ q₁ q₂ =>
      smallTerm S true t = true ∧ S y = false ∧ q₀.Small S ∧ q₁.Small S ∧ q₂.Small S

/-- Polynomial-size exponent for compiling a `U12SynProof` into `FullGProof`. -/
def U12SynProof.gExp {Γ : List SigmaB0Form} {Δ : List Sig11} : U12SynProof Γ Δ → Nat
  | .s0 _ _ p => p.gExp + 1
  | .weakL _ q | .weakR _ q | .exchR _ _ _ q | .contrR _ q | .negR _ q => q.gExp + 1
  | .cutS0 _ q₁ q₂ => max q₁.gExp q₂.gExp + 3
  | .exR _ F φ q => max (max q.gExp (substEqExp F.lenTerm.polyExp φ)) (F.lenTerm.polyExp + 4) + 6
  | .cutS1 _ _ t ψ _ _ _ _ q₁ q₂ =>
      let e₂ := t.polyExp * (max q₂.gExp (substEqExp 1 ψ) + 4) + 4
      max q₁.gExp (max e₂ (t.polyExp + 4)) + 6
  | .pind _ _ _ t s _ _ _ _ _ _ _ _ q₀ q₁ q₂ =>
      let d := t.polyExp + s.polyExp + 1
      let eStep := d * (max q₁.gExp q₂.gExp + 4) + 5
      max q₀.gExp (s.polyExp + eStep + 5) + 4

/-- `transSig11` does not depend on `L Z` when `δ.hasStrVar Z = false`. -/
theorem transSig11_updateLen_unused (Z m : Nat) (ρ L : Nat → Nat) :
    ∀ δ : Sig11, δ.hasStrVar Z = false → transSig11 ρ (updateEnv L Z m) δ = transSig11 ρ L δ
  | .s0 φ, h => transS0_updateLen_unused Z m ρ L φ h
  | .ex X t φ, h => by
      have h' : (decide (X = Z) || (t.hasStrVar Z || φ.hasStrVar Z)) = false := h
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h'
      dsimp only [transSig11]
      rw [evalLen_updateStr_unused Z m ρ L t h'.2.1,
        updateEnv_comm L m (t.evalLen ρ L) (Ne.symm h'.1),
        transS0_updateLen_unused Z m ρ (updateEnv L X (t.evalLen ρ L)) φ h'.2.2]

/-- Non-recursive assembly of the `FullGProof` for `U12SynProof.cutS1` from translated subproofs. -/
def u12CutS1Step {Γ : List SigmaB0Form} {Δ : List Sig11} (X Z : Nat) (t : NumTerm) (ψ : SigmaB0Form)
    (htZ : t.hasStrVar Z = false) (hψZ : Z = X ∨ ψ.hasStrVar Z = false)
    (hΓZ : ∀ γ ∈ Γ, γ.hasStrVar Z = false) (hΔZ : ∀ δ ∈ Δ, δ.hasStrVar Z = false)
    (ρ L : Nat → Nat)
    (p₁ : FullGProof (Γ.map (transS0 ρ L))
      (qbfExBlock X (t.evalLen ρ L) (transS0 ρ (updateEnv L X (t.evalLen ρ L)) ψ) ::
        Δ.map (transSig11 ρ L)))
    (p₂ : FullGProof
      ((.eq (.len Z) t :: ψ.substStr X (strVarDef Z) :: Γ).map
        (transS0 ρ (updateEnv L Z (t.evalLen ρ L))))
      (Δ.map (transSig11 ρ (updateEnv L Z (t.evalLen ρ L))))) :
    FullGProof (Γ.map (transS0 ρ L)) (Δ.map (transSig11 ρ L)) :=
  let m := t.evalLen ρ L
  let L' := updateEnv L Z m
  let Y := max (X + 1) (max (pfiStrBound ψ) (pfiStrBound (strVarDef Z).bitForm))
  have hYX : Y ≠ X := by dsimp only [Y]; omega
  have hYZ : Y ≠ Z := by
    have hb : Z < pfiStrBound (strVarDef Z).bitForm := by
      dsimp only [strVarDef, pfiStrBound]; omega
    dsimp only [Y]; omega
  have hYψ : ψ.hasStrVar Y = false :=
    pfi_hasStrVar_false_of_bound ψ (by dsimp only [Y]; omega)
  have hEqTrue : transS0 ρ L' (.eq (.len Z) t) = .const true :=
    congrArg QBF.const (decide_eq_true (by
      show updateEnv L Z m Z = t.evalLen ρ (updateEnv L Z m)
      rw [updateEnv_same, evalLen_updateStr_unused Z m ρ L t htZ]))
  have hΓeq : Γ.map (transS0 ρ L') = Γ.map (transS0 ρ L) :=
    List.map_congr_left fun γ hγ => transS0_updateLen_unused Z m ρ L γ (hΓZ γ hγ)
  have hΔeq : Δ.map (transSig11 ρ L') = Δ.map (transSig11 ρ L) :=
    List.map_congr_left fun δ hδ => transSig11_updateLen_unused Z m ρ L δ (hΔZ δ hδ)
  let q₂' : FullGProof (transS0 ρ L' (ψ.substStr X (strVarDef Z)) :: Γ.map (transS0 ρ L))
      (Δ.map (transSig11 ρ L)) :=
    .cut (.const true)
      (.weak (fun _ h => absurd h List.not_mem_nil)
        (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        .constR)
      (p₂.cast (by dsimp only [L', m] at hEqTrue hΓeq; simp only [List.map_cons, hEqTrue, hΓeq]; rfl)
        (by dsimp only [L', m] at hΔeq; exact hΔeq))
  let eqv := fullG_trans_substStr X (strVarDef Z) ψ ρ L'
  have hm' : (strVarDef Z).lenTerm.evalLen ρ L' = m := updateEnv_same L Z m
  let α := transS0 ρ (updateEnv L X m) ψ
  have hαeq : transS0 ρ (updateEnv L' X m) ψ = α := by
    dsimp only [L', α]
    rcases hψZ with rfl | hψ'
    · rw [updateEnv_idem]
    · rcases Decidable.em (Z = X) with rfl | hZX
      · rw [updateEnv_idem]
      · rw [updateEnv_comm L m m hZX]
        exact transS0_updateLen_unused Z m ρ (updateEnv L X m) ψ hψ'
  have hSubEq :
      qbfSubstBlock Y ((strVarDef Z).lenTerm.evalLen ρ L')
        (fun k => transS0 (updateEnv ρ (strVarDef Z).bitVar k) L' (strVarDef Z).bitForm)
        (qbfSubstBlock X ((strVarDef Z).lenTerm.evalLen ρ L')
          (fun k => .var (strBitVar Y k))
          (transS0 ρ (updateEnv L' X ((strVarDef Z).lenTerm.evalLen ρ L')) ψ)) =
      qbfSubstBlock X m (fun k => .var (strBitVar Z k)) α := by
    rw [hm', hαeq]
    have hcongr := qbfSubstBlock_congr Y
      (fun k => transS0 (updateEnv ρ (strVarDef Z).bitVar k) L' (strVarDef Z).bitForm)
      (fun k => .var (strBitVar Z k)) m
      (qbfSubstBlock X m (fun k => .var (strBitVar Y k)) α) fun k hk => by
        simp only [strVarDef, transS0, NumTerm.evalLen, L', updateEnv_same, hk, ite_true]
    rw [hcongr]
    exact qbfSubstBlock_ren_comp X Y Z hYX hYZ m α (transS0_noStrVar Y _ _ ψ hYψ)
  let pSub : FullGProof (qbfSubstBlock X m (fun k => .var (strBitVar Z k)) α ::
      Γ.map (transS0 ρ L)) (Δ.map (transSig11 ρ L)) :=
    .cut (transS0 ρ L' (ψ.substStr X (strVarDef Z)))
      (.weak (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        (eqv.bwd.cast (by rw [hSubEq]) rfl))
      (.weak (fun _ h => by
        rcases List.mem_cons.mp h with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')) (fun _ h => h) q₂')
  if hZX : Z = X then
    let pBody : FullGProof (α :: Γ.map (transS0 ρ L)) (Δ.map (transSig11 ρ L)) :=
      pSub.cast (by rw [hZX, qbfSubstBlock_id X m α (transS0_isQF _ _ _)]) rfl
    let pElim := fullG_exBlock_elim X m α (fun k _ =>
      ⟨fun _ hg => by
        rcases List.mem_map.mp hg with ⟨γ, hγ, rfl⟩
        exact transS0_varFresh_of_unused X k ρ L γ (hZX ▸ hΓZ γ hγ),
      fun _ hd => by
        rcases List.mem_map.mp hd with ⟨δ, hδ, rfl⟩
        exact transSig11_varFresh X k ρ L δ (hZX ▸ hΔZ δ hδ)⟩) pBody
    .cut (qbfExBlock X m α) p₁ pElim
  else
    have hψZ' : ψ.hasStrVar Z = false := hψZ.elim (fun h => absurd h hZX) id
    let pElim := fullG_exBlock_elim Z m _ (fun k _ =>
      ⟨fun _ hg => by
        rcases List.mem_map.mp hg with ⟨γ, hγ, rfl⟩
        exact transS0_varFresh_of_unused Z k ρ L γ (hΓZ γ hγ),
      fun _ hd => by
        rcases List.mem_map.mp hd with ⟨δ, hδ, rfl⟩
        exact transSig11_varFresh Z k ρ L δ (hΔZ δ hδ)⟩) pSub
    let pRen := fullG_exBlock_alpha_to hZX m α (transS0_isQF _ _ _)
      (transS0_noStrVar Z _ _ ψ hψZ')
    .cut (qbfExBlock Z m (qbfSubstBlock X m (fun k => .var (strBitVar Z k)) α))
      (fullG_cut_right p₁ pRen) pElim

/-- Size bound for `u12CutS1Step`. -/
theorem u12CutS1Step_size {Γ : List SigmaB0Form} {Δ : List Sig11} (X Z : Nat) (t : NumTerm)
    (ψ : SigmaB0Form) (htZ : t.hasStrVar Z = false) (hψZ : Z = X ∨ ψ.hasStrVar Z = false)
    (hΓZ : ∀ γ ∈ Γ, γ.hasStrVar Z = false) (hΔZ : ∀ δ ∈ Δ, δ.hasStrVar Z = false)
    (ρ L : Nat → Nat)
    (p₁ : FullGProof (Γ.map (transS0 ρ L))
      (qbfExBlock X (t.evalLen ρ L) (transS0 ρ (updateEnv L X (t.evalLen ρ L)) ψ) ::
        Δ.map (transSig11 ρ L)))
    (p₂ : FullGProof
      ((.eq (.len Z) t :: ψ.substStr X (strVarDef Z) :: Γ).map
        (transS0 ρ (updateEnv L Z (t.evalLen ρ L))))
      (Δ.map (transSig11 ρ (updateEnv L Z (t.evalLen ρ L))))) :
    (u12CutS1Step X Z t ψ htZ hψZ hΓZ hΔZ ρ L p₁ p₂).size ≤
      p₁.size + (p₂.size +
        (fullG_trans_substStr X (strVarDef Z) ψ ρ (updateEnv L Z (t.evalLen ρ L))).bwd.size + 6) +
      (3 * t.evalLen ρ L + 8) := by
  dsimp only [u12CutS1Step]
  rcases Decidable.em (Z = X) with hZX | hZX
  · simp only [hZX, ↓reduceDIte, FullGProof.size, fullG_exBlock_elim_size, FullGProof.cast_size]
    omega
  · simp only [hZX, ↓reduceDIte, FullGProof.size, fullG_exBlock_elim_size, fullG_cut_right_size,
      fullG_exBlock_alpha_to_size, FullGProof.cast_size]
    omega

/-- Non-recursive assembly of the `FullGProof` for `U12SynProof.pind` from translated subproofs. -/
def u12PindStep {Γ : List SigmaB0Form} (x y X : Nat) (t s : NumTerm) (φ : SigmaB0Form)
    (hφy : φ.maxVar < y) (hty : t.maxVar < y) (hΓy : ∀ γ ∈ Γ, γ.maxVar < y)
    (htX : t.hasStrVar X = false) (hsX : s.hasStrVar X = false)
    (hΓX : ∀ γ ∈ Γ, γ.hasStrVar X = false) (ρ L : Nat → Nat)
    (p₀ : FullGProof (Γ.map (transS0 ρ L)) [transSig11 ρ L (.ex X t (φ.substNum x .zero))])
    (p₁ : ∀ j < blen (s.evalLen ρ L),
      FullGProof ((.eq (.len X) t :: φ.substNum x (.var y) :: Γ).map
        (transS0 (updateEnv ρ y (pindPath (s.evalLen ρ L) j)) (updateEnv L X (t.evalLen ρ L))))
        [transSig11 (updateEnv ρ y (pindPath (s.evalLen ρ L) j)) (updateEnv L X (t.evalLen ρ L))
          (.ex X t (φ.substNum x (numDbl y)))])
    (p₂ : ∀ j < blen (s.evalLen ρ L),
      FullGProof ((.eq (.len X) t :: φ.substNum x (.var y) :: Γ).map
        (transS0 (updateEnv ρ y (pindPath (s.evalLen ρ L) j)) (updateEnv L X (t.evalLen ρ L))))
        [transSig11 (updateEnv ρ y (pindPath (s.evalLen ρ L) j)) (updateEnv L X (t.evalLen ρ L))
          (.ex X t (φ.substNum x (numDbl1 y)))]) :
    FullGProof (Γ.map (transS0 ρ L)) [transSig11 ρ L (.ex X t (φ.substNum x s))] :=
  let N := s.evalLen ρ L
  let m := t.evalLen ρ L
  let L' := updateEnv L X m
  let F : Nat → QBF := fun j => qbfExBlock X m (transS0 (updateEnv ρ x (pindPath N j)) L' φ)
  have hBaseEq : transSig11 ρ L (.ex X t (φ.substNum x .zero)) = F 0 := by
    dsimp only [transSig11, F]; rw [transS0_substNum, pindPath_zero]; rfl
  have hEndEq : F (blen N) = transSig11 ρ L (.ex X t (φ.substNum x s)) := by
    dsimp only [transSig11, F]
    rw [transS0_substNum, pindPath_end, evalLen_updateStr_unused X m ρ L s hsX]
  let pBase : FullGProof (Γ.map (transS0 ρ L)) [F 0] :=
    p₀.cast rfl (by simp only [hBaseEq])
  let hStep : ∀ j < blen N, FullGProof (F j :: Γ.map (transS0 ρ L)) [F (j + 1)] := fun j hj =>
    let ρj := updateEnv ρ y (pindPath N j)
    have htL' : t.evalLen ρj L' = m := by
      rw [evalLen_updateStr_unused X m ρj L t htX, evalLen_update_fresh y _ ρ L t hty]
    have hEqTrue : transS0 ρj L' (.eq (.len X) t) = .const true :=
      congrArg QBF.const (decide_eq_true (by
        show updateEnv L X m X = t.evalLen ρj L'; rw [updateEnv_same, htL']))
    have hΓeq : Γ.map (transS0 ρj L') = Γ.map (transS0 ρ L) :=
      List.map_congr_left fun γ hγ => by
        rw [transS0_updateLen_unused X m ρj L γ (hΓX γ hγ),
          transS0_update_fresh y _ ρ L γ (hΓy γ hγ)]
    have hPrem : transS0 ρj L' (φ.substNum x (.var y)) =
        transS0 (updateEnv ρ x (pindPath N j)) L' φ :=
      transS0_substNum_fresh x y (pindPath N j) φ ρ L' hφy
    have hConcOf : ∀ (u : NumTerm), u.evalLen ρj L' = pindPath N (j + 1) →
        transSig11 ρj L' (.ex X t (φ.substNum x u)) = F (j + 1) := fun u hu => by
      dsimp only [transSig11, F]
      rw [htL', updateEnv_idem, transS0_substNum, hu]
      rcases Decidable.em (x = y) with rfl | hxy
      · rw [updateEnv_idem]
      · rw [updateEnv_comm ρ _ _ (Ne.symm hxy), transS0_update_fresh y _ _ L' φ hφy]
    let wrap : ∀ (u : NumTerm), u.evalLen ρj L' = pindPath N (j + 1) →
        FullGProof ((.eq (.len X) t :: φ.substNum x (.var y) :: Γ).map (transS0 ρj L'))
          [transSig11 ρj L' (.ex X t (φ.substNum x u))] →
        FullGProof (transS0 (updateEnv ρ x (pindPath N j)) L' φ :: Γ.map (transS0 ρ L))
          [F (j + 1)] := fun u hu p =>
      .cut (.const true)
        (.weak (fun _ h => absurd h List.not_mem_nil)
          (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
          .constR)
        (p.cast (by simp only [List.map_cons, hEqTrue, hPrem, hΓeq]) (by rw [hConcOf u hu]))
    let hStepBody :=
      if h2 : pindPath N (j + 1) = pindPath N j + pindPath N j then
        wrap (numDbl y) (by show updateEnv ρ y _ y + updateEnv ρ y _ y = _; rw [updateEnv_same, h2])
          (p₁ j hj)
      else
        have h21 : pindPath N (j + 1) = pindPath N j + pindPath N j + 1 :=
          (pindPath_step hj).elim (fun h => absurd h h2) id
        wrap (numDbl1 y) (by
          show updateEnv ρ y _ y + updateEnv ρ y _ y + 1 = _; rw [updateEnv_same, h21]) (p₂ j hj)
    fullG_exBlock_elim X m (transS0 (updateEnv ρ x (pindPath N j)) L' φ)
      (fun k hk =>
        ⟨fun _ hg => by
          rcases List.mem_map.mp hg with ⟨γ, hγ, rfl⟩
          exact transS0_varFresh_of_unused X k ρ L γ (hΓX γ hγ),
        fun _ hd => by
          rcases List.mem_singleton.mp hd with rfl
          exact qbfExBlock_varFresh_bound X m k _ hk⟩) hStepBody
  (fullG_chain (Γ.map (transS0 ρ L)) F (blen N) pBase hStep).cast rfl (by rw [hEndEq])

/-- Size bound for `u12PindStep`. -/
theorem u12PindStep_size {Γ : List SigmaB0Form} (x y X : Nat) (t s : NumTerm) (φ : SigmaB0Form)
    (hφy : φ.maxVar < y) (hty : t.maxVar < y) (hΓy : ∀ γ ∈ Γ, γ.maxVar < y)
    (htX : t.hasStrVar X = false) (hsX : s.hasStrVar X = false)
    (hΓX : ∀ γ ∈ Γ, γ.hasStrVar X = false) (ρ L : Nat → Nat) (p₀ p₁ p₂) (B : Nat)
    (hB : ∀ j (hj : j < blen (s.evalLen ρ L)),
      (p₁ j hj).size + 3 + t.evalLen ρ L ≤ B ∧ (p₂ j hj).size + 3 + t.evalLen ρ L ≤ B) :
    (u12PindStep x y X t s φ hφy hty hΓy htX hsX hΓX ρ L p₀ p₁ p₂).size ≤
      p₀.size + blen (s.evalLen ρ L) * (B + 2) := by
  dsimp only [u12PindStep]
  rw [FullGProof.cast_size]
  refine Nat.le_trans (fullG_chain_size _ _ _ _ _ B fun j hj => ?_) ?_
  · rw [fullG_exBlock_elim_size]
    split_ifs <;> simp only [FullGProof.size, FullGProof.cast_size]
    · have := (hB j hj).1; omega
    · have := (hB j hj).2; omega
  · rw [FullGProof.cast_size]

/-- Non-recursive assembly of the `FullGProof` for `U12SynProof.exR` from the translated premise. -/
def u12ExRStep {Γ : List SigmaB0Form} {Δ : List Sig11} (X : Nat) (F : SigmaB0StrDef)
    (φ : SigmaB0Form) (ρ L : Nat → Nat)
    (p : FullGProof (Γ.map (transS0 ρ L))
      (transS0 ρ L (φ.substStr X F) :: Δ.map (transSig11 ρ L))) :
    FullGProof (Γ.map (transS0 ρ L))
      (qbfExBlock X (F.lenTerm.evalLen ρ L)
        (transS0 ρ (updateEnv L X (F.lenTerm.evalLen ρ L)) φ) :: Δ.map (transSig11 ρ L)) :=
  let Y := max (X + 1) (max (pfiStrBound φ) (pfiStrBound F.bitForm))
  let m := F.lenTerm.evalLen ρ L
  let ψs := fun k => transS0 (updateEnv ρ F.bitVar k) L F.bitForm
  let α := transS0 ρ (updateEnv L X m) φ
  let φY := qbfSubstBlock X m (fun k => .var (strBitVar Y k)) α
  have hYX : Y ≠ X := by dsimp only [Y]; omega
  have hYF : F.bitForm.hasStrVar Y = false :=
    pfi_hasStrVar_false_of_bound F.bitForm (by dsimp only [Y]; omega)
  have hYφ : φ.hasStrVar Y = false :=
    pfi_hasStrVar_false_of_bound φ (by dsimp only [Y]; omega)
  let p1 := fullG_cut_right p (fullG_trans_substStr X F φ ρ L).fwd
  let p2 := fullG_exBlock_intro Y ψs (fun _ => transS0_isQF _ _ _)
    (fun _ j => transS0_varFresh_of_unused Y j _ L F.bitForm hYF)
    m φY (qbfSubstBlock_var_isQF X Y m α (transS0_isQF _ _ _)) p1
  let pAlpha := fullG_exBlock_alpha hYX m α (transS0_isQF _ _ _)
    (fun k _ => transS0_varFresh_of_unused Y k ρ (updateEnv L X m) φ hYφ)
  fullG_cut_right p2 pAlpha

/-- Size bound for `u12ExRStep`. -/
theorem u12ExRStep_size {Γ : List SigmaB0Form} {Δ : List Sig11} (X : Nat) (F : SigmaB0StrDef)
    (φ : SigmaB0Form) (ρ L : Nat → Nat)
    (p : FullGProof (Γ.map (transS0 ρ L))
      (transS0 ρ L (φ.substStr X F) :: Δ.map (transSig11 ρ L))) :
    (u12ExRStep X F φ ρ L p).size ≤
      p.size + (fullG_trans_substStr X F φ ρ L).fwd.size + (3 * F.lenTerm.evalLen ρ L + 7) := by
  dsimp only [u12ExRStep]
  rw [fullG_cut_right_size, fullG_exBlock_intro_size, fullG_cut_right_size,
    fullG_exBlock_alpha_size]
  omega

/-- Compile a `U12SynProof` at `(ρ, L)` into a `FullGProof` of the translated sequent. -/
def translateU12Syn {Γ : List SigmaB0Form} {Δ : List Sig11} :
    U12SynProof Γ Δ → ∀ (ρ L : Nat → Nat),
      FullGProof (Γ.map (transS0 ρ L)) (Δ.map (transSig11 ρ L))
  | .s0 φ Δ p => fun ρ L =>
      .weak (fun _ h => h) (fun _ hd => by
        rcases List.mem_singleton.mp hd with rfl; exact List.mem_cons_self)
        (translateS0Syn p ρ L)
  | .weakL h q => fun ρ L =>
      .weak (fun _ hg => by
        rcases List.mem_map.mp hg with ⟨γ, hγ, rfl⟩; exact List.mem_map_of_mem (h γ hγ))
        (fun _ hd => hd) (translateU12Syn q ρ L)
  | .weakR _ q => fun ρ L =>
      .weak (fun _ h => h) (fun _ hd => List.mem_cons_of_mem _ hd) (translateU12Syn q ρ L)
  | .exchR Δ₁ δ₁ δ₂ q => fun ρ L =>
      .weak (fun _ h => h) (fun d hd => by
        simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hd ⊢
        rcases hd with h1 | rfl | rfl | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr h2))) (translateU12Syn q ρ L)
  | .contrR _ q => fun ρ L =>
      .weak (fun _ h => h) (fun _ hd => by
        rcases List.mem_cons.mp hd with rfl | h'
        · exact List.mem_cons_self
        · exact h') (translateU12Syn q ρ L)
  | .negR φ q => fun ρ L => .negR (transS0 ρ L φ) (translateU12Syn q ρ L)
  | .cutS0 φ q₁ q₂ => fun ρ L =>
      .cut (transS0 ρ L φ) (translateU12Syn q₁ ρ L) (translateU12Syn q₂ ρ L)
  | .exR X F φ q => fun ρ L => u12ExRStep X F φ ρ L (translateU12Syn q ρ L)
  | .cutS1 X Z t ψ htZ hψZ hΓZ hΔZ q₁ q₂ => fun ρ L =>
      u12CutS1Step X Z t ψ htZ hψZ hΓZ hΔZ ρ L
        (translateU12Syn q₁ ρ L)
        (translateU12Syn q₂ ρ (updateEnv L Z (t.evalLen ρ L)))
  | .pind x y X t s φ hφy hty _ hΓy htX hsX hΓX q₀ q₁ q₂ => fun ρ L =>
      u12PindStep x y X t s φ hφy hty hΓy htX hsX hΓX ρ L
        (translateU12Syn q₀ ρ L)
        (fun j _ => translateU12Syn q₁ (updateEnv ρ y (pindPath (s.evalLen ρ L) j))
          (updateEnv L X (t.evalLen ρ L)))
        (fun j _ => translateU12Syn q₂ (updateEnv ρ y (pindPath (s.evalLen ρ L) j))
          (updateEnv L X (t.evalLen ρ L)))

/-- Polynomial size bound for `translateU12Syn`: every small `U12SynProof` compiles into a
`FullGProof` of size at most `M ^ q.gExp` under `GSmallEnv S M ρ L`. -/
theorem translateU12Syn_size {Γ : List SigmaB0Form} {Δ : List Sig11} (q : U12SynProof Γ Δ) :
    ∀ (S : Nat → Bool) (M : Nat) (ρ L : Nat → Nat),
      q.Small S → GSmallEnv S M ρ L → (translateU12Syn q ρ L).size ≤ M ^ q.gExp := by
  induction q with
  | s0 φ Δ p =>
    intro S M ρ L hS hE
    have h1 := translateS0Syn_size p S M ρ L hS hE
    have h2 := pow_add_one_le (e := p.gExp) hE.1
    show (translateS0Syn p ρ L).size + 1 ≤ M ^ (p.gExp + 1)
    omega
  | weakL _ q ih | weakR _ q ih | exchR _ _ _ q ih | contrR _ q ih | negR _ q ih =>
    intro S M ρ L hS hE
    have h1 := ih S M ρ L hS hE
    have h2 := pow_add_one_le (e := q.gExp) hE.1
    show (translateU12Syn q ρ L).size + 1 ≤ M ^ (q.gExp + 1)
    omega
  | cutS0 _ _ _ ih₁ ih₂ =>
    intro S M ρ L ⟨hS₁, hS₂⟩ hE
    exact pow_sum_le hE.1 (ih₁ S M ρ L hS₁ hE) (ih₂ S M ρ L hS₂ hE) (c := 1)
  | exR X F φ q ih =>
    intro S M ρ L ⟨hFlen, hsh, hS⟩ hE
    have hM := hE.1
    have hq := ih S M ρ L hS hE
    have heqv := (fullG_trans_substStr_size X F φ S M ρ L hsh hFlen hE).1
    have hm : F.lenTerm.evalLen ρ L ≤ M ^ F.lenTerm.polyExp :=
      smallTerm_le S true M hM ρ L hE.2.1 (fun _ => hE.2.2.1) F.lenTerm hFlen
    dsimp only [translateU12Syn, U12SynProof.gExp]
    have h3m : 3 * F.lenTerm.evalLen ρ L + 7 ≤ M ^ (F.lenTerm.polyExp + 4) := by
      have h16 := pow_mul_sixteen_le (e := F.lenTerm.polyExp) hM
      have hpos : 1 ≤ M ^ F.lenTerm.polyExp := Nat.pow_pos (by omega)
      omega
    have hsum1 := pow_sum_le hM hq heqv (c := 0)
    have hsum2 := pow_sum_le hM hsum1 h3m (c := 0)
    have hmono : M ^ (max (max q.gExp (substEqExp F.lenTerm.polyExp φ) + 0 + 2)
        (F.lenTerm.polyExp + 4) + 0 + 2) ≤
        M ^ (max (max q.gExp (substEqExp F.lenTerm.polyExp φ)) (F.lenTerm.polyExp + 4) + 6) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.le_trans (u12ExRStep_size X F φ ρ L (translateU12Syn q ρ L))
      (Nat.le_trans hsum2 hmono)
  | cutS1 X Z t ψ htZ hψZ hΓZ hΔZ q₁ q₂ ih₁ ih₂ =>
    intro S M ρ L ⟨ht, hsh, hS₁, hS₂⟩ hE
    have hM := hE.1
    have hpe : 1 ≤ t.polyExp := NumTerm.polyExp_pos t
    have hq₁ := ih₁ S M ρ L hS₁ hE
    have hm : t.evalLen ρ L ≤ M ^ t.polyExp :=
      smallTerm_le S true M hM ρ L hE.2.1 (fun _ => hE.2.2.1) t ht
    let M₁ := M ^ t.polyExp
    have hM₁ : 2 ≤ M₁ := Nat.le_trans hM (le_self_pow' hM hpe)
    have hE₁ : GSmallEnv S M₁ ρ (updateEnv L Z (t.evalLen ρ L)) :=
      ⟨hM₁, fun x hx => Nat.le_trans (hE.2.1 x hx) (le_self_pow' hM hpe),
        fun U => by
          rcases Decidable.em (U = Z) with rfl | hUZ
          · rw [updateEnv_same]; exact hm
          · rw [updateEnv_ne _ _ hUZ]; exact Nat.le_trans (hE.2.2.1 U) (le_self_pow' hM hpe),
        fun x => Nat.le_trans (hE.2.2.2 x) (two_pow_le (le_self_pow' hM hpe))⟩
    have hq₂ := ih₂ S M₁ ρ (updateEnv L Z (t.evalLen ρ L)) hS₂ hE₁
    have heqv : (fullG_trans_substStr X (strVarDef Z) ψ ρ
        (updateEnv L Z (t.evalLen ρ L))).bwd.size ≤ M₁ ^ substEqExp 1 ψ :=
      (fullG_trans_substStr_size X (strVarDef Z) ψ S M₁ ρ
        (updateEnv L Z (t.evalLen ρ L)) hsh rfl hE₁).2
    have hcomb₂ : (translateU12Syn q₂ ρ (updateEnv L Z (t.evalLen ρ L))).size +
        (fullG_trans_substStr X (strVarDef Z) ψ ρ (updateEnv L Z (t.evalLen ρ L))).bwd.size + 6 ≤
        M ^ (t.polyExp * (max q₂.gExp (substEqExp 1 ψ) + 4) + 4) := by
      have hs := pow_sum_le hM₁ hq₂ heqv (c := 2)
      have h6 : 6 ≤ 2 + M₁ ^ (max q₂.gExp (substEqExp 1 ψ) + 2 + 2) := by
        have hpos : 4 ≤ M₁ ^ 2 := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hM₁ 2)
        have hle : M₁ ^ 2 ≤ M₁ ^ (max q₂.gExp (substEqExp 1 ψ) + 2 + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hdbl : M₁ ^ (max q₂.gExp (substEqExp 1 ψ) + 2 + 2) * 2 ≤
          M ^ (t.polyExp * (max q₂.gExp (substEqExp 1 ψ) + 4) + 4) := by
        dsimp only [M₁]; rw [← Nat.pow_mul]
        calc M ^ (t.polyExp * (max q₂.gExp (substEqExp 1 ψ) + 2 + 2)) * 2
          _ ≤ M ^ (t.polyExp * (max q₂.gExp (substEqExp 1 ψ) + 4)) * M :=
              Nat.mul_le_mul_left _ hM
          _ = M ^ (t.polyExp * (max q₂.gExp (substEqExp 1 ψ) + 4) + 1) := (Nat.pow_succ _ _).symm
          _ ≤ M ^ (t.polyExp * (max q₂.gExp (substEqExp 1 ψ) + 4) + 4) :=
              Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h3m : 3 * t.evalLen ρ L + 8 ≤ M ^ (t.polyExp + 4) := by
      have h16 := pow_mul_sixteen_le (e := t.polyExp) hM
      have hpos : 1 ≤ M ^ t.polyExp := Nat.pow_pos (by omega)
      omega
    have htot : (translateU12Syn q₁ ρ L).size +
        ((translateU12Syn q₂ ρ (updateEnv L Z (t.evalLen ρ L))).size +
          (fullG_trans_substStr X (strVarDef Z) ψ ρ (updateEnv L Z (t.evalLen ρ L))).bwd.size + 6) +
        (3 * t.evalLen ρ L + 8) ≤
        M ^ (max q₁.gExp (max (t.polyExp * (max q₂.gExp (substEqExp 1 ψ) + 4) + 4)
          (t.polyExp + 4)) + 6) := by
      have h1 := pow_sum_le hM hcomb₂ h3m (c := 0)
      have h2 := pow_sum_le hM hq₁ h1 (c := 0)
      have hmono : M ^ (max q₁.gExp
            (max (t.polyExp * (max q₂.gExp (substEqExp 1 ψ) + 4) + 4) (t.polyExp + 4) + 0 + 2) +
            0 + 2) ≤
          M ^ (max q₁.gExp (max (t.polyExp * (max q₂.gExp (substEqExp 1 ψ) + 4) + 4)
            (t.polyExp + 4)) + 6) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    dsimp only [translateU12Syn, U12SynProof.gExp]
    exact Nat.le_trans (u12CutS1Step_size X Z t ψ htZ hψZ hΓZ hΔZ ρ L _ _) htot
  | pind x y X t s φ hφy hty _ hΓy htX hsX hΓX q₀ q₁ q₂ ih₀ ih₁ ih₂ =>
    intro S M ρ L ⟨ht, hSy, hS₀, hS₁, hS₂⟩ hE
    have hM := hE.1
    have hq₀ := ih₀ S M ρ L hS₀ hE
    have hm : t.evalLen ρ L ≤ M ^ t.polyExp :=
      smallTerm_le S true M hM ρ L hE.2.1 (fun _ => hE.2.2.1) t ht
    have h2M : 2 ≤ 2 ^ M := Nat.le_trans (by decide : 2 ≤ 2 ^ 2) (two_pow_le hM)
    have hNle : s.evalLen ρ L ≤ (2 ^ M) ^ s.polyExp :=
      evalLen_le_pow (2 ^ M) h2M ρ L hE.2.2.2
        (fun Z => Nat.le_trans (hE.2.2.1 Z) (Nat.le_of_lt (lt_two_pow_self' M))) s
    rw [← Nat.pow_mul] at hNle
    have hblen : blen (s.evalLen ρ L) ≤ M * s.polyExp + 1 :=
      blen_le_of_lt_pow (M * s.polyExp + 1) (s.evalLen ρ L)
        (Nat.lt_of_le_of_lt hNle (by
          rw [Nat.pow_succ]
          have := Nat.pow_pos (a := 2) (n := M * s.polyExp) (by decide)
          omega))
    let d := t.polyExp + s.polyExp + 1
    let M₁ := M ^ d
    have hdpos : 1 ≤ d := by dsimp only [d]; omega
    have hM₁ : 2 ≤ M₁ := Nat.le_trans hM (le_self_pow' hM hdpos)
    have hMtM₁ : M ^ t.polyExp ≤ M₁ := Nat.pow_le_pow_right (by omega) (by dsimp only [d]; omega)
    have hMsM₁ : M * s.polyExp ≤ M₁ := by
      have hsp : s.polyExp ≤ M ^ s.polyExp :=
        Nat.le_trans (Nat.le_of_lt (lt_two_pow_self' s.polyExp)) (Nat.pow_le_pow_left hM s.polyExp)
      calc M * s.polyExp ≤ M * M ^ s.polyExp := Nat.mul_le_mul_left M hsp
        _ = M ^ (s.polyExp + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ M ^ d := Nat.pow_le_pow_right (by omega) (by dsimp only [d]; omega)
    let eStep := d * (max q₁.gExp q₂.gExp + 4) + 5
    have hStepBound : ∀ j (hj : j < blen (s.evalLen ρ L)),
        (translateU12Syn q₁ (updateEnv ρ y (pindPath (s.evalLen ρ L) j))
            (updateEnv L X (t.evalLen ρ L))).size + 3 + t.evalLen ρ L ≤ M ^ eStep ∧
        (translateU12Syn q₂ (updateEnv ρ y (pindPath (s.evalLen ρ L) j))
            (updateEnv L X (t.evalLen ρ L))).size + 3 + t.evalLen ρ L ≤ M ^ eStep := by
      intro j _
      have hE₁ : GSmallEnv S M₁ (updateEnv ρ y (pindPath (s.evalLen ρ L) j))
          (updateEnv L X (t.evalLen ρ L)) := by
        refine ⟨hM₁, ?_, ?_, ?_⟩
        · intro z hz
          have hzy : z ≠ y := fun h => by rw [h, hSy] at hz; exact Bool.noConfusion hz
          rw [updateEnv_ne _ _ hzy]
          exact Nat.le_trans (hE.2.1 z hz) (le_self_pow' hM hdpos)
        · intro U
          rcases Decidable.em (U = X) with rfl | hUX
          · rw [updateEnv_same]; exact Nat.le_trans hm hMtM₁
          · rw [updateEnv_ne _ _ hUX]
            exact Nat.le_trans (hE.2.2.1 U) (le_self_pow' hM hdpos)
        · intro z
          rcases Decidable.em (z = y) with rfl | hzy
          · rw [updateEnv_same]
            exact Nat.le_trans (pindPath_le _ _) (Nat.le_trans hNle (two_pow_le hMsM₁))
          · rw [updateEnv_ne _ _ hzy]
            exact Nat.le_trans (hE.2.2.2 z) (two_pow_le (le_self_pow' hM hdpos))
      have h1 := ih₁ S M₁ (updateEnv ρ y (pindPath (s.evalLen ρ L) j))
        (updateEnv L X (t.evalLen ρ L)) hS₁ hE₁
      have h2 := ih₂ S M₁ (updateEnv ρ y (pindPath (s.evalLen ρ L) j))
        (updateEnv L X (t.evalLen ρ L)) hS₂ hE₁
      have hbody : ∀ b : Nat, b ≤ M₁ ^ max q₁.gExp q₂.gExp →
          b + 3 + t.evalLen ρ L ≤ M ^ eStep := fun b hb => by
        have hm' : t.evalLen ρ L ≤ M₁ := Nat.le_trans hm hMtM₁
        have hlift : b + 3 + t.evalLen ρ L ≤ M₁ ^ (max q₁.gExp q₂.gExp + 4) := by
          have hb1 : b ≤ M₁ ^ (max q₁.gExp q₂.gExp + 1) :=
            Nat.le_trans hb (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
          have hm1 : t.evalLen ρ L ≤ M₁ ^ (max q₁.gExp q₂.gExp + 1) :=
            Nat.le_trans hm' (le_self_pow' hM₁ (Nat.succ_pos _))
          have h3 : 3 ≤ M₁ ^ 2 := Nat.le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_left hM₁ 2)
          have ha : M₁ ^ (max q₁.gExp q₂.gExp + 1) ≤ M₁ ^ (max q₁.gExp q₂.gExp + 2) :=
            Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
          have hc : M₁ ^ 2 ≤ M₁ ^ (max q₁.gExp q₂.gExp + 2) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h4 := pow_mul_four_le (e := max q₁.gExp q₂.gExp + 2) hM₁
          have heq4 : max q₁.gExp q₂.gExp + 2 + 2 = max q₁.gExp q₂.gExp + 4 := by omega
          rw [heq4] at h4; omega
        dsimp only [M₁] at hlift; rw [← Nat.pow_mul] at hlift
        exact Nat.le_trans hlift (Nat.pow_le_pow_right (by omega) (by dsimp only [eStep]; omega))
      exact ⟨hbody _ (Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))),
        hbody _ (Nat.le_trans h2 (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)))⟩
    dsimp only [translateU12Syn, U12SynProof.gExp]
    have hch := u12PindStep_size x y X t s φ hφy hty hΓy htX hsX hΓX ρ L
      (translateU12Syn q₀ ρ L) _ _ (M ^ eStep) hStepBound
    have hblM : blen (s.evalLen ρ L) ≤ M ^ (s.polyExp + 2) := by
      have hsp : s.polyExp ≤ M ^ s.polyExp :=
        Nat.le_trans (Nat.le_of_lt (lt_two_pow_self' s.polyExp)) (Nat.pow_le_pow_left hM s.polyExp)
      have h1 : M * s.polyExp ≤ M ^ (s.polyExp + 1) :=
        calc M * s.polyExp ≤ M * M ^ s.polyExp := Nat.mul_le_mul_left M hsp
          _ = M ^ (s.polyExp + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.le_trans hblen (Nat.le_trans (Nat.add_le_add_right h1 1) (pow_add_one_le hM))
    have hStep2 : M ^ eStep + 2 ≤ M ^ (eStep + 2) := by
      have h2 : 2 ≤ M ^ eStep := Nat.le_trans hM (le_self_pow' hM (by dsimp only [eStep]; omega))
      have h4 : M ^ eStep * 2 ≤ M ^ (eStep + 2) :=
        calc M ^ eStep * 2 ≤ M ^ eStep * M := Nat.mul_le_mul_left _ hM
          _ = M ^ (eStep + 1) := (Nat.pow_succ _ _).symm
          _ ≤ M ^ (eStep + 2) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      omega
    have hprod : blen (s.evalLen ρ L) * (M ^ eStep + 2) ≤ M ^ (s.polyExp + eStep + 5) := by
      have hp := Nat.mul_le_mul hblM hStep2
      rw [← Nat.pow_add] at hp
      exact Nat.le_trans hp (Nat.pow_le_pow_right (by omega) (by omega))
    have hfin := pow_sum_le hM hq₀ hprod (c := 0)
    have hmono : M ^ (max q₀.gExp (s.polyExp + eStep + 5) + 0 + 2) ≤
        M ^ (max q₀.gExp (s.polyExp + eStep + 5) + 4) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.le_trans hch (Nat.le_trans hfin hmono)

/-- **Krajíček–Pudlák (1990) Propositional Translation `U¹₂ → G`.** Every small syntactic `U¹₂`
derivation `q` of a `Σ^B_0` formula `φ` compiles uniformly into a family of `FullGProof`
derivations of `‖φ‖_{ρ, L}` whose sizes are bounded by a fixed polynomial `C * (n + 2) ^ K`
across all small-variable inputs of size `n`. -/
theorem u12_translates_to_poly_fullG {S : Nat → Bool} {φ : SigmaB0Form}
    (q : U12SynProof [] [.s0 φ]) (hSmall : q.Small S) :
    ∃ (C K : Nat), ∀ (n : Nat) (ρ L : Nat → Nat),
      (∀ x, S x = true → ρ x ≤ n) → (∀ X, L X ≤ n) → (∀ x, ρ x ≤ 2 ^ n) →
      ∃ P : FullGProof [] [transS0 ρ L φ], P.size ≤ C * (n + 2) ^ K := by
  refine ⟨1, q.gExp, fun n ρ L hS hL hρ => ?_⟩
  have hE : GSmallEnv S (n + 2) ρ L :=
    ⟨Nat.le_add_left 2 n,
      fun x hx => Nat.le_trans (hS x hx) (Nat.le_add_right n 2),
      fun X => Nat.le_trans (hL X) (Nat.le_add_right n 2),
      fun x => Nat.le_trans (hρ x) (two_pow_le (Nat.le_add_right n 2))⟩
  refine ⟨translateU12Syn q ρ L, ?_⟩
  rw [Nat.one_mul]
  exact translateU12Syn_size q S (n + 2) ρ L hSmall hE

/-- **Lower-Bound Transfer (`G` superpolynomial lower bounds ⇒ `U¹₂` unprovability).** If the
propositional translations `‖φ‖_{ρ_n, L_n}` of a `Σ^B_0` formula `φ` require superpolynomial
`FullGProof` size across size-`n` profiles `(ρ_n, L_n)`, then `φ` admits no small syntactic `U¹₂`
derivation. -/
theorem fullG_superpoly_lb_implies_u12_unprovable {S : Nat → Bool} {φ : SigmaB0Form}
    (hLB : ∀ C K : Nat, ∃ (n : Nat) (ρ L : Nat → Nat),
      (∀ x, S x = true → ρ x ≤ n) ∧ (∀ X, L X ≤ n) ∧ (∀ x, ρ x ≤ 2 ^ n) ∧
      ∀ P : FullGProof [] [transS0 ρ L φ], C * (n + 2) ^ K < P.size) :
    ∀ q : U12SynProof [] [.s0 φ], ¬q.Small S := by
  intro q hSmall
  obtain ⟨C, K, hPoly⟩ := u12_translates_to_poly_fullG q hSmall
  obtain ⟨n, ρ, L, hS, hL, hρ, hBig⟩ := hLB C K
  obtain ⟨P, hP⟩ := hPoly n ρ L hS hL hρ
  exact Nat.not_lt_of_ge hP (hBig P)

/-! ## Section 2: Bounded Reverse-Mathematics Collapses and Grand Hierarchy Synthesis -/

/-- **Bounded Reverse-Mathematics Collapse I (`V¹ = Σ¹_1(U¹₂)` ⇒ `TQBF` and Savitch Reachability
in `P`).** If every `Σ¹_1` theorem of `U¹₂` is provable in `V¹` (for small-variable profile `S`),
then both `TQBF` evaluation (`evalQBF`) and directed graph reachability (`GraphReachable`) admit
polynomial-time witness programs (`PTimeWitness S`). -/
theorem v1_eq_u12_implies_p_eq_pspace (S : Nat → Bool)
    (hEq : ∀ (X : Nat) (t : NumTerm) (φ : SigmaB0Form),
      Nonempty (U12Proof [] [.ex X t φ]) → Nonempty (V1Proof S [] [.ex X t φ])) :
    (∃ W : PTimeWitness S,
      ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        let ρ : Nat → Nat := fun i => if i = 0 then 2 ^ qs.length else 0
        let σ : Nat → Word := fun i =>
          if i = 0 then qbfMatrixWord qs f else if i = 1 then qbfQuantWord qs else []
        W.prog.sem ρ σ 1 = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∃ W : PTimeWitness S,
      ∀ (M : Nat) (E : Word) (c₁ c₂ : Nat), 1 ≤ M → c₁ < M → c₂ < M →
        let ρ : Nat → Nat := fun i => if i = 0 then M else 0
        let σ : Nat → Word := fun i => if i = 0 then E else []
        (W.prog.sem ρ σ ((1 * M + c₁) * M + c₂) = true ↔
          GraphReachable M (OracleCircuit.lookup E) c₁ c₂)) := by
  constructor
  · obtain ⟨q⟩ := hEq 2 (numDbl 0) tqbfTable ⟨tqbfProof⟩
    obtain ⟨W, hspec⟩ := v1_sigma11b_witnessing_ptime q
    refine ⟨W, fun qs f => ?_⟩
    dsimp only
    let ρ : Nat → Nat := fun i => if i = 0 then 2 ^ qs.length else 0
    let σ : Nat → Word := fun i =>
      if i = 0 then qbfMatrixWord qs f else if i = 1 then qbfQuantWord qs else []
    have hsat := hspec ρ σ (fun _ h => absurd h List.not_mem_nil)
    have hroot := tqbfTable_root_eq_evalQBF qs f ρ
      (updateEnv σ 2 (tab ((numDbl 0).eval ρ σ) (W.prog.sem ρ σ)))
      rfl (by simp only [updateEnv, σ]; rfl) (by simp only [updateEnv, σ]; rfl) hsat
    have h1lt : 1 < (numDbl 0).eval ρ σ := by
      show 1 < 2 ^ qs.length + 2 ^ qs.length
      have hp : 1 ≤ 2 ^ qs.length := Nat.pow_pos (by decide : 0 < 2)
      omega
    have hlu : OracleCircuit.lookup (updateEnv σ 2 (tab ((numDbl 0).eval ρ σ) (W.prog.sem ρ σ)) 2) 1 =
        W.prog.sem ρ σ 1 := by
      rw [updateEnv_same, lookup_tab, decide_eq_true h1lt, Bool.true_and]
    rw [← hlu]; exact hroot
  · obtain ⟨q⟩ := hEq 1 savitchLen savitchTable ⟨savitchProof⟩
    obtain ⟨W, hspec⟩ := v1_sigma11b_witnessing_ptime q
    refine ⟨W, fun M E c₁ c₂ hM hc₁ hc₂ => ?_⟩
    dsimp only
    let ρ : Nat → Nat := fun i => if i = 0 then M else 0
    let σ : Nat → Word := fun i => if i = 0 then E else []
    have hsat := hspec ρ σ (fun _ h => absurd h List.not_mem_nil)
    have hroot := savitchTable_root_iff_reachable ρ
      (updateEnv σ 1 (tab (savitchLen.eval ρ σ) (W.prog.sem ρ σ))) hM hsat hc₁ hc₂
    have hlt : (1 * M + c₁) * M + c₂ < savitchLen.eval ρ σ := by
      show (1 * M + c₁) * M + c₂ < (M + M) * M * M
      exact savitchIdx_lt (by omega) hc₁ hc₂
    have hlu : OracleCircuit.lookup (updateEnv σ 1 (tab (savitchLen.eval ρ σ) (W.prog.sem ρ σ)) 1)
        ((1 * M + c₁) * M + c₂) = W.prog.sem ρ σ ((1 * M + c₁) * M + c₂) := by
      rw [updateEnv_same, lookup_tab, decide_eq_true hlt, Bool.true_and]
    rw [← hlu]; exact hroot

/-- **Bounded Reverse-Mathematics Collapse II (`U¹₂ = Σ¹_1(V¹₂)` ⇒ `EXP` Traces in `PSPACE`).** If
every `Σ¹_1` theorem of `V¹₂` is provable in `U¹₂`, then for every `Σ^B_0` transition operator `ν`
satisfying `TransFresh ν`, the `ρ 1`-step exponential computation trace `traceRow ν` admits a
polynomial-space witness (`PSpaceWitness`). -/
theorem u12_eq_v12_implies_pspace_eq_exp
    (hEq : ∀ (X : Nat) (t : NumTerm) (φ : SigmaB0Form),
      Nonempty (V12Proof [] [.ex X t φ]) → Nonempty (U12Proof [] [.ex X t φ]))
    (ν : SigmaB0Form) (hν : TransFresh ν) :
    ∃ W : PSpaceWitness, W.len = expLen ∧
      ∀ (ρ : Nat → Nat) (σ : Nat → Word) (e : Nat), e ≤ ρ 1 →
        rowOf (tab (expLen.eval ρ σ) (W.prog.sem ρ σ)) (ρ 0) e = traceRow ν ρ σ e := by
  obtain ⟨q⟩ := hEq 1 expLen (expTraceForm ν) ⟨expTraceProof ν hν⟩
  obtain ⟨W, hlen, hspec⟩ := u12_sigma11b_witnessing_pspace q
  refine ⟨W, hlen, fun ρ σ e he => ?_⟩
  have hsat := hspec ρ σ (fun _ h => absurd h List.not_mem_nil)
  exact expTrace_unique ν hν ρ σ (tab (expLen.eval ρ σ) (W.prog.sem ρ σ)) (tab_length _ _) hsat e he

/-- **Grand Synthesis — Buss's Second-Order Bounded Arithmetic Hierarchy (`V¹ ⊆ U¹₂ ⊆ V¹₂`,
`U¹₂ ↔ PSPACE`, `V¹₂ ↔ EXP`, `U¹₂ → G`, and Bounded Reverse-Mathematics Collapses).** -/
theorem buss_u12_v12_hierarchy_synthesis :
    -- (1) Syntactic inclusions `V¹ ⊆ U¹₂ ⊆ V¹₂` and soundness of all three theories.
    (∀ (S : Nat → Bool) Γ Δ, Nonempty (V1Proof S Γ Δ) → Nonempty (U12Proof Γ Δ)) ∧
    (∀ Γ Δ, Nonempty (U12Proof Γ Δ) → Nonempty (V12Proof Γ Δ)) ∧
    (∀ Γ Δ, V12Proof Γ Δ → ∀ ρ σ, (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
      ∃ δ ∈ Δ, SOSat ρ σ δ.toSO) ∧
    -- (2) Exact constructive witnessing: `V¹ → P`, `U¹₂ → PSPACE`, `V¹₂ → EXP`.
    (∀ (S : Nat → Bool) Γ X t φ, V1Proof S Γ [.ex X t φ] →
      ∃ W : PTimeWitness S, ∀ ρ σ, (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
        satSigmaB0 ρ (updateEnv σ X (tab (t.eval ρ σ) (W.prog.sem ρ σ))) φ = true) ∧
    (∀ Γ X t φ, U12Proof Γ [.ex X t φ] →
      ∃ W : PSpaceWitness, W.len = t ∧ ∀ ρ σ, (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
        satSigmaB0 ρ (updateEnv σ X (tab (t.eval ρ σ) (W.prog.sem ρ σ))) φ = true) ∧
    (∀ Γ X t φ, V12Proof Γ [.ex X t φ] →
      ∃ W : ExpTimeWitness, W.len = t ∧ ∀ ρ σ, (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
        satSigmaB0 ρ (updateEnv σ X (tab (t.eval ρ σ) (W.prog.sem ρ σ))) φ = true) ∧
    -- (3) Converse definability: `TQBF` & Savitch reachability in `U¹₂`, `EXP` traces in `V¹₂`.
    (Nonempty (U12Proof [] [.ex 2 (numDbl 0) tqbfTable]) ∧
      Nonempty (U12Proof [] [.ex 1 savitchLen savitchTable]) ∧
      (∀ ν, TransFresh ν → Nonempty (V12Proof [] [.ex 1 expLen (expTraceForm ν)]))) ∧
    -- (4) Propositional translation `U¹₂ → G` (with soundness of `FullGProof`).
    (∀ Γ Δ, FullGProof Γ Δ → ∀ a, (∀ γ ∈ Γ, γ.eval a = true) → ∃ δ ∈ Δ, δ.eval a = true) ∧
    (∀ (S : Nat → Bool) (φ : SigmaB0Form) (q : U12SynProof [] [.s0 φ]), q.Small S →
      ∃ C K, ∀ n ρ L, (∀ x, S x = true → ρ x ≤ n) → (∀ X, L X ≤ n) → (∀ x, ρ x ≤ 2 ^ n) →
        ∃ P : FullGProof [] [transS0 ρ L φ], P.size ≤ C * (n + 2) ^ K) ∧
    -- (5) Bounded reverse-mathematics collapses (`V¹ = U¹₂ ⇒ P = PSPACE`, `U¹₂ = V¹₂ ⇒ PSPACE = EXP`).
    (∀ S, (∀ X t φ, Nonempty (U12Proof [] [.ex X t φ]) → Nonempty (V1Proof S [] [.ex X t φ])) →
      ∃ W : PTimeWitness S, ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        let ρ : Nat → Nat := fun i => if i = 0 then 2 ^ qs.length else 0
        let σ : Nat → Word := fun i =>
          if i = 0 then qbfMatrixWord qs f else if i = 1 then qbfQuantWord qs else []
        W.prog.sem ρ σ 1 = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    ((∀ X t φ, Nonempty (V12Proof [] [.ex X t φ]) → Nonempty (U12Proof [] [.ex X t φ])) →
      ∀ ν, TransFresh ν → ∃ W : PSpaceWitness, W.len = expLen ∧
        ∀ ρ σ e, e ≤ ρ 1 →
          rowOf (tab (expLen.eval ρ σ) (W.prog.sem ρ σ)) (ρ 0) e = traceRow ν ρ σ e) :=
  ⟨fun _ _ _ ⟨q⟩ => ⟨v1_to_u12 q⟩,
   fun _ _ ⟨q⟩ => ⟨u12_to_v12 q⟩,
   fun _ _ q => v12_sound q,
   fun _ _ _ _ _ q => v1_sigma11b_witnessing_ptime q,
   fun _ _ _ _ q => u12_sigma11b_witnessing_pspace q,
   fun _ _ _ _ q => v12_sigma11b_witnessing_exp q,
   ⟨⟨tqbfProof⟩, ⟨savitchProof⟩, fun ν hν => exp_simulation_provably_total_in_v12 ν hν⟩,
   fun _ _ p => fullG_sound p,
   fun _ _ q hS => u12_translates_to_poly_fullG q hS,
   fun S hEq => (v1_eq_u12_implies_p_eq_pspace S hEq).1,
   fun hEq ν hν => u12_eq_v12_implies_pspace_eq_exp hEq ν hν⟩

end PNP.SecondOrderPSpaceExpArith
