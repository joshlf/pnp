/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Plotkin77PCFSemanticsCore

/-!
# Tait–Plotkin Logical Relations and Computational Adequacy for PCF (Plotkin 1977)

This module proves **Flagship Theorem 1 (Plotkin's Computational Adequacy Theorem)** from
G. D. Plotkin, *"LCF considered as a programming language"*, *Theoretical Computer Science*
**5**(3):223–255 (1977), `doi:10.1016/0304-3975(77)90044-5`, via the Tait–Plotkin logical
relation connecting Scott `ω`-CPO denotations `Sem τ` to closed PCF terms `PCFTerm [] τ`.

## Main Results

1. **Tait–Plotkin Logical Relation (`LogRel`):**
   - Ground types: `LogRel .nat d e := ∀ n, d = some n → PCFRedStar e (numeral n)` and
     `LogRel .bool d e := ∀ b, d = some b → PCFRedStar e (boolTerm b)`.
   - Function types: `LogRel (σ ⇒ τ) f e := ∀ d a, LogRel σ d a → LogRel τ (f.toFun d) (.app e a)`.
   - Proves bottom closure (`logRel_bot`), downward closure (`logRel_downward_closed`),
     **Scott admissibility / `ω`-chain inclusiveness (`logRel_lub`)**, and backward operational
     closure (`logRel_step_back`, `logRel_redStar_back`).
2. **Fundamental Lemma (`plotkin77_fundamental_lemma`):**
   - For every well-typed PCF term `e : PCFTerm Γ τ` and logically related semantic/syntactic
     environments `EnvLogRel Γ ρ s`, `LogRel τ ((denote e).toFun ρ) (subst s e)`.
3. **Computational Adequacy (`plotkin77_computational_adequacy_nat`,
   `plotkin77_computational_adequacy_bool`, `plotkin77_computational_adequacy`):**
   - For every closed ground-type PCF term `e`, `denoteClosed e = some n ↔ PCFRedStar e (numeral n)`
     and `denoteClosed e = some b ↔ PCFRedStar e (boolTerm b)`, together with exact divergence
     characterizations (`denoteClosed e = none ↔ ∀ v, IsValue v → ¬ PCFRedStar e v`).
4. **Denotational Soundness for Contextual Equivalence (`denotational_eq_implies_contextEquiv`):**
   - Semantically equal PCF terms are contextually equivalent under all multi-hole ground contexts
     `PCFContext`, and semantically ordered terms satisfy operational contextual preorder
     (`denotational_le_implies_contextPreorder`).
-/

namespace PNP.Plotkin77AdequacyLogicalRelCore

open PNP.Plotkin77PCFSemanticsCore

/-! ## Section 1: The Tait–Plotkin Logical Relation and Admissibility -/

/-- The Tait–Plotkin logical relation `LogRel τ d e` between a Scott-domain element `d : Sem τ`
and a closed PCF term `e : PCFTerm [] τ`. -/
def LogRel : (τ : PCFType) → Sem τ → PCFTerm [] τ → Prop
  | .nat, d, e => ∀ n : Nat, d = some n → PCFRedStar e (numeral n)
  | .bool, d, e => ∀ b : Bool, d = some b → PCFRedStar e (boolTerm b)
  | .arr σ τ, f, e =>
      ∀ (d : Sem σ) (a : PCFTerm [] σ), LogRel σ d a → LogRel τ (f.toFun d) (.app e a)

/-- Bottom closure: the least element `⊥` of `Sem τ` is logically related to every closed term. -/
theorem logRel_bot : ∀ (τ : PCFType) (e : PCFTerm [] τ), LogRel τ OmegaCPO.bot e
  | .nat, _ => fun _ h => nomatch h
  | .bool, _ => fun _ h => nomatch h
  | .arr _ τ, e => fun _ a _ => logRel_bot τ (.app e a)

/-- Downward closure of `LogRel` in the Scott information order `⊑`. -/
theorem logRel_downward_closed :
    ∀ (τ : PCFType) {d₁ d₂ : Sem τ} {e : PCFTerm [] τ},
      d₁ ⊑ d₂ → LogRel τ d₂ e → LogRel τ d₁ e
  | .nat, _, _, _, hle, hrel => fun n hn => by
      subst hn
      exact hrel n (flatLe_some_eq hle)
  | .bool, _, _, _, hle, hrel => fun b hb => by
      subst hb
      exact hrel b (flatLe_some_eq hle)
  | .arr _ τ, _, _, _, hle, hrel => fun d a ha =>
      logRel_downward_closed τ (hle d) (hrel d a ha)

/-- Scott admissibility (inclusiveness / `ω`-chain closure) of `LogRel`: if every stage `c n` of a
monotone `ω`-chain is logically related to `e`, then so is its least upper bound `lub c hc`. -/
theorem logRel_lub :
    ∀ (τ : PCFType) (c : Nat → Sem τ) (hc : ∀ ⦃i j : Nat⦄, i ≤ j → c i ⊑ c j)
      (e : PCFTerm [] τ),
      (∀ n : Nat, LogRel τ (c n) e) → LogRel τ (OmegaCPO.lub c hc) e
  | .nat, c, hc, e, hall => fun k hk => by
      rcases (flatLub_eq_some_iff hc k).1 hk with ⟨n, hn⟩
      exact hall n k hn
  | .bool, c, hc, e, hall => fun b hb => by
      rcases (flatLub_eq_some_iff hc b).1 hb with ⟨n, hn⟩
      exact hall n b hn
  | .arr _ τ, c, hc, e, hall => fun d a ha =>
      logRel_lub τ (fun n => (c n).toFun d) (fun _ _ h => hc h d) (.app e a)
        (fun n => hall n d a ha)

/-- Backward single-step operational closure of `LogRel`. -/
theorem logRel_step_back :
    ∀ (τ : PCFType) {d : Sem τ} {e e' : PCFTerm [] τ},
      PCFStep e e' → LogRel τ d e' → LogRel τ d e
  | .nat, _, _, _, hstep, hrel => fun n hn => .step hstep (hrel n hn)
  | .bool, _, _, _, hstep, hrel => fun b hb => .step hstep (hrel b hb)
  | .arr _ τ, _, _, _, hstep, hrel => fun d a ha =>
      logRel_step_back τ (.appL hstep) (hrel d a ha)

/-- Backward multi-step operational closure of `LogRel`. -/
theorem logRel_redStar_back {τ : PCFType} {d : Sem τ} {e e' : PCFTerm [] τ}
    (hred : PCFRedStar e e') (hrel : LogRel τ d e') : LogRel τ d e := by
  induction hred with
  | refl => exact hrel
  | step hs _ ih => exact logRel_step_back τ hs (ih hrel)

/-! ## Section 2: Environment Relation and the Fundamental Lemma -/

/-- Pointwise lifting of `LogRel` to a semantic environment `ρ : SemEnv Γ` and a closing
substitution `s : Subst Γ []`. -/
def EnvLogRel (Γ : List PCFType) (ρ : SemEnv Γ) (s : Subst Γ []) : Prop :=
  ∀ ⦃τ : PCFType⦄ (v : PCFVar Γ τ), LogRel τ (lookupEnv v ρ) (s v)

/-- The empty semantic environment and empty substitution are vacuously logically related. -/
theorem envLogRel_empty : EnvLogRel [] PUnit.unit emptySubst :=
  fun _ v => nomatch v

/-- Extending logically related environments by a related value/term pair preserves `EnvLogRel`. -/
theorem envLogRel_cons {Γ : List PCFType} {σ : PCFType}
    {d : Sem σ} {a : PCFTerm [] σ} {ρ : SemEnv Γ} {s : Subst Γ []}
    (hd : LogRel σ d a) (hEnv : EnvLogRel Γ ρ s) :
    EnvLogRel (σ :: Γ) (d, ρ) (consSubst a s) := by
  intro τ v
  cases v with
  | here => exact hd
  | there v => exact hEnv v

/-- **Fundamental Lemma of the Tait–Plotkin Logical Relation:** every well-typed PCF term
`e : PCFTerm Γ τ` maps logically related environments `(ρ, s)` to logically related denotation
`(denote e).toFun ρ` and closed instance `subst s e`. -/
theorem plotkin77_fundamental_lemma :
    ∀ {Γ : List PCFType} {τ : PCFType} (e : PCFTerm Γ τ) (ρ : SemEnv Γ) (s : Subst Γ []),
      EnvLogRel Γ ρ s → LogRel τ ((denote e).toFun ρ) (subst s e)
  | _, _, .var v, _, _, hEnv => hEnv v
  | _, _, .lam body, ρ, s, hEnv => by
      intro d a ha
      have hstep : PCFStep (.app (.lam (subst (liftSubst s) body)) a)
          (subst1 a (subst (liftSubst s) body)) :=
        .appBeta _ _
      rw [subst1_subst_lift] at hstep
      exact logRel_step_back _ hstep
        (plotkin77_fundamental_lemma body (d, ρ) (consSubst a s) (envLogRel_cons ha hEnv))
  | _, _, .app f a, ρ, s, hEnv =>
      plotkin77_fundamental_lemma f ρ s hEnv
        ((denote a).toFun ρ) (subst s a)
        (plotkin77_fundamental_lemma a ρ s hEnv)
  | _, _, .zero, _, _, _ => fun n hn => by
      have h0 : (0 : Nat) = n := Option.some.inj hn
      subst h0
      exact .refl _
  | _, _, .succ e, ρ, s, hEnv => fun m hm => by
      change ((denote e).toFun ρ).bind (fun n => some (n + 1)) = some m at hm
      cases he : (denote e).toFun ρ with
      | none => rw [he] at hm; cases hm
      | some k =>
          rw [he] at hm
          have hkm : k + 1 = m := Option.some.inj hm
          subst hkm
          have hred := plotkin77_fundamental_lemma e ρ s hEnv k he
          exact pcfRedStar_succ hred
  | _, _, .pred e, ρ, s, hEnv => fun m hm => by
      change ((denote e).toFun ρ).bind (fun n => some n.pred) = some m at hm
      cases he : (denote e).toFun ρ with
      | none => rw [he] at hm; cases hm
      | some k =>
          rw [he] at hm
          have hkm : k.pred = m := Option.some.inj hm
          subst hkm
          have hred := pcfRedStar_pred (plotkin77_fundamental_lemma e ρ s hEnv k he)
          cases k with
          | zero => exact pcfRedStar_trans hred (pcfRedStar_single .predZero)
          | succ j =>
              exact pcfRedStar_trans hred
                (pcfRedStar_single (.predSucc (isValue_numeral j)))
  | _, _, .isZero e, ρ, s, hEnv => fun b hb => by
      change ((denote e).toFun ρ).bind (fun n => some (n == 0)) = some b at hb
      cases he : (denote e).toFun ρ with
      | none => rw [he] at hb; cases hb
      | some k =>
          rw [he] at hb
          have hkb : (k == 0) = b := Option.some.inj hb
          subst hkb
          have hred := pcfRedStar_isZero (plotkin77_fundamental_lemma e ρ s hEnv k he)
          cases k with
          | zero => exact pcfRedStar_trans hred (pcfRedStar_single .isZeroZero)
          | succ j =>
              exact pcfRedStar_trans hred
                (pcfRedStar_single (.isZeroSucc (isValue_numeral j)))
  | _, _, .tt, _, _, _ => fun b hb => by
      have ht : true = b := Option.some.inj hb
      subst ht
      exact .refl _
  | _, _, .ff, _, _, _ => fun b hb => by
      have hf : false = b := Option.some.inj hb
      subst hf
      exact .refl _
  | _, _, .ifThenElse c t e, ρ, s, hEnv => by
      change LogRel _ (semCond ((denote c).toFun ρ) ((denote t).toFun ρ) ((denote e).toFun ρ))
        (.ifThenElse (subst s c) (subst s t) (subst s e))
      cases hc : (denote c).toFun ρ with
      | none => exact logRel_bot _ _
      | some b =>
          have hredC := pcfRedStar_ifCong (t := subst s t) (e := subst s e)
            (plotkin77_fundamental_lemma c ρ s hEnv b hc)
          cases b with
          | true =>
              have hred := pcfRedStar_trans hredC (pcfRedStar_single (.ifTrue _ _))
              exact logRel_redStar_back hred (plotkin77_fundamental_lemma t ρ s hEnv)
          | false =>
              have hred := pcfRedStar_trans hredC (pcfRedStar_single (.ifFalse _ _))
              exact logRel_redStar_back hred (plotkin77_fundamental_lemma e ρ s hEnv)
  | _, _, .fix f, ρ, s, hEnv => by
      change LogRel _ (kleeneFix ((denote f).toFun ρ)) (.fix (subst s f))
      unfold kleeneFix
      apply logRel_lub
      intro n
      induction n with
      | zero => exact logRel_bot _ _
      | succ n ih =>
          have hstep : PCFStep (.fix (subst s f)) (.app (subst s f) (.fix (subst s f))) :=
            .fixUnfold _
          exact logRel_step_back _ hstep
            (plotkin77_fundamental_lemma f ρ s hEnv (iterBot ((denote f).toFun ρ) n)
              (.fix (subst s f)) ih)

/-- Specialization of the Fundamental Lemma to closed PCF terms. -/
theorem plotkin77_fundamental_closed {τ : PCFType} (e : PCFTerm [] τ) :
    LogRel τ (denoteClosed e) e := by
  have h := plotkin77_fundamental_lemma e PUnit.unit emptySubst envLogRel_empty
  rwa [subst_empty_eq_self] at h

/-! ## Section 3: Flagship Theorem 1 — Plotkin's Computational Adequacy Theorem (1977) -/

/-- **Computational Adequacy at `.nat` (Plotkin 1977):** a closed PCF term of type `.nat` denotes
`some n` in the Scott `ω`-CPO semantics if and only if it reduces operationally to `numeral n`. -/
theorem plotkin77_computational_adequacy_nat (e : PCFTerm [] .nat) (n : Nat) :
    denoteClosed e = some n ↔ PCFRedStar e (numeral n) :=
  ⟨fun h => plotkin77_fundamental_closed e n h, plotkin77_soundness_nat⟩

/-- **Computational Adequacy at `.bool` (Plotkin 1977):** a closed PCF term of type `.bool` denotes
`some b` in the Scott `ω`-CPO semantics if and only if it reduces operationally to `boolTerm b`. -/
theorem plotkin77_computational_adequacy_bool (e : PCFTerm [] .bool) (b : Bool) :
    denoteClosed e = some b ↔ PCFRedStar e (boolTerm b) :=
  ⟨fun h => plotkin77_fundamental_closed e b h, plotkin77_soundness_bool⟩

/-- Divergence adequacy at `.nat`: `denoteClosed e = none` iff `e` never reduces to any value. -/
theorem plotkin77_divergence_nat (e : PCFTerm [] .nat) :
    denoteClosed e = none ↔ ∀ v : PCFTerm [] .nat, IsValue v → ¬ PCFRedStar e v := by
  constructor
  · intro hnone v hv hred
    rcases nat_value_eq_numeral hv with ⟨n, rfl⟩
    have hsome := (plotkin77_computational_adequacy_nat e n).2 hred
    rw [hnone] at hsome
    cases hsome
  · intro hdiv
    cases hd : denoteClosed e with
    | none => rfl
    | some n =>
        exact (hdiv (numeral n) (isValue_numeral n)
          ((plotkin77_computational_adequacy_nat e n).1 hd)).elim

/-- Divergence adequacy at `.bool`: `denoteClosed e = none` iff `e` never reduces to any value. -/
theorem plotkin77_divergence_bool (e : PCFTerm [] .bool) :
    denoteClosed e = none ↔ ∀ v : PCFTerm [] .bool, IsValue v → ¬ PCFRedStar e v := by
  constructor
  · intro hnone v hv hred
    rcases bool_value_cases hv with rfl | rfl
    · have hsome := (plotkin77_computational_adequacy_bool e true).2 hred
      rw [hnone] at hsome
      cases hsome
    · have hsome := (plotkin77_computational_adequacy_bool e false).2 hred
      rw [hnone] at hsome
      cases hsome
  · intro hdiv
    cases hd : denoteClosed e with
    | none => rfl
    | some b =>
        exact (hdiv (boolTerm b) (isValue_boolTerm b)
          ((plotkin77_computational_adequacy_bool e b).1 hd)).elim

/-- **Flagship Theorem 1 (Plotkin's Computational Adequacy Theorem, 1977):** bundled convergence
and divergence adequacy across both PCF ground types `.nat` and `.bool`. -/
theorem plotkin77_computational_adequacy :
    (∀ (e : PCFTerm [] .nat) (n : Nat),
      denoteClosed e = some n ↔ PCFRedStar e (numeral n)) ∧
    (∀ (e : PCFTerm [] .bool) (b : Bool),
      denoteClosed e = some b ↔ PCFRedStar e (boolTerm b)) ∧
    (∀ (e : PCFTerm [] .nat),
      denoteClosed e = none ↔ ∀ v, IsValue v → ¬ PCFRedStar e v) ∧
    (∀ (e : PCFTerm [] .bool),
      denoteClosed e = none ↔ ∀ v, IsValue v → ¬ PCFRedStar e v) :=
  ⟨plotkin77_computational_adequacy_nat,
   plotkin77_computational_adequacy_bool,
   plotkin77_divergence_nat,
   plotkin77_divergence_bool⟩

/-- Corollary: `omegaTerm [] .nat` diverges operationally (never reduces to any value). -/
theorem omegaTerm_diverges_nat :
    ∀ v : PCFTerm [] .nat, IsValue v → ¬ PCFRedStar (omegaTerm [] .nat) v :=
  (plotkin77_divergence_nat (omegaTerm [] .nat)).1 (denoteClosed_omegaTerm .nat)

/-- Corollary: `omegaTerm [] .bool` diverges operationally (never reduces to any value). -/
theorem omegaTerm_diverges_bool :
    ∀ v : PCFTerm [] .bool, IsValue v → ¬ PCFRedStar (omegaTerm [] .bool) v :=
  (plotkin77_divergence_bool (omegaTerm [] .bool)).1 (denoteClosed_omegaTerm .bool)

/-! ## Section 4: Denotational Equality Implies Contextual Equivalence -/

/-- Operational contextual preorder `ContextPreorder e₁ e₂`: whenever `plug C e₁` terminates at
a ground value, `plug C e₂` terminates at the exact same ground value. -/
def ContextPreorder {Γ : List PCFType} {τ : PCFType} (e₁ e₂ : PCFTerm Γ τ) : Prop :=
  (∀ (C : PCFContext Γ τ [] .nat) (n : Nat),
    PCFRedStar (plug C e₁) (numeral n) → PCFRedStar (plug C e₂) (numeral n)) ∧
  (∀ (C : PCFContext Γ τ [] .bool) (b : Bool),
    PCFRedStar (plug C e₁) (boolTerm b) → PCFRedStar (plug C e₂) (boolTerm b))

/-- **Adequacy Corollary (Contextual Preorder Soundness):** semantic information order
`denote e₁ ⊑ denote e₂` implies operational contextual preorder `ContextPreorder e₁ e₂`. -/
theorem denotational_le_implies_contextPreorder {Γ : List PCFType} {τ : PCFType}
    {e₁ e₂ : PCFTerm Γ τ} (hle : ∀ ρ, (denote e₁).toFun ρ ⊑ (denote e₂).toFun ρ) :
    ContextPreorder e₁ e₂ := by
  constructor
  · intro C n hred
    have hd1 : denoteClosed (plug C e₁) = some n :=
      (plotkin77_computational_adequacy_nat _ n).2 hred
    have hleC : denoteClosed (plug C e₁) ⊑ denoteClosed (plug C e₂) :=
      denote_plug_mono hle C PUnit.unit
    rw [hd1] at hleC
    exact (plotkin77_computational_adequacy_nat _ n).1 (flatLe_some_eq hleC)
  · intro C b hred
    have hd1 : denoteClosed (plug C e₁) = some b :=
      (plotkin77_computational_adequacy_bool _ b).2 hred
    have hleC : denoteClosed (plug C e₁) ⊑ denoteClosed (plug C e₂) :=
      denote_plug_mono hle C PUnit.unit
    rw [hd1] at hleC
    exact (plotkin77_computational_adequacy_bool _ b).1 (flatLe_some_eq hleC)

/-- **Adequacy Corollary (Soundness of Denotational Equivalence):** if `e₁` and `e₂` have the
same denotation in every environment, then `ContextEquiv e₁ e₂`. -/
theorem denotational_eq_implies_contextEquiv {Γ : List PCFType} {τ : PCFType}
    {e₁ e₂ : PCFTerm Γ τ} (heq : ∀ ρ, (denote e₁).toFun ρ = (denote e₂).toFun ρ) :
    ContextEquiv e₁ e₂ := by
  constructor
  · intro C n
    rw [← plotkin77_computational_adequacy_nat, ← plotkin77_computational_adequacy_nat]
    have hC : denoteClosed (plug C e₁) = denoteClosed (plug C e₂) :=
      denote_plug_congr heq C PUnit.unit
    rw [hC]
  · intro C b
    rw [← plotkin77_computational_adequacy_bool, ← plotkin77_computational_adequacy_bool]
    have hC : denoteClosed (plug C e₁) = denoteClosed (plug C e₂) :=
      denote_plug_congr heq C PUnit.unit
    rw [hC]

/-- Closed-term specialization: equal closed denotations imply contextual equivalence. -/
theorem denoteClosed_eq_implies_contextEquiv {τ : PCFType} {e₁ e₂ : PCFTerm [] τ}
    (heq : denoteClosed e₁ = denoteClosed e₂) : ContextEquiv e₁ e₂ :=
  denotational_eq_implies_contextEquiv fun ρ => by
    cases ρ
    exact heq

end PNP.Plotkin77AdequacyLogicalRelCore
