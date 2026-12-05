/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Plotkin77AdequacyLogicalRelCore

/-!
# Parallel-OR Non-Definability, Failure of Full Abstraction, and `PCF + por` Sharpness (Plotkin 1977)

This module proves **Flagship Theorems 2 and 3** from G. D. Plotkin, *"LCF considered as a
programming language"*, *Theoretical Computer Science* **5**(3):223–255 (1977),
`doi:10.1016/0304-3975(77)90044-5`, together with the sharpness separation when `por` is added
and kernel-verified concrete operational reduction traces for `fix` recursion and sequential
boolean combinators.

## Main Results

1. **Scott-Continuous Parallel-OR (`parallelOr`):**
   - Explicit construction of `parallelOr : Sem (.bool ⇒ .bool ⇒ .bool)` with
     `parallelOr tt ⊥ = tt`, `parallelOr ⊥ tt = tt`, `parallelOr ff ff = ff`, and
     `parallelOr ⊥ ⊥ = ⊥`, proved monotone and Scott-continuous (`parallelOr_continuous`).
2. **Sequentiality Logical Relation & Flagship Theorem 2 (`plotkin77_parallel_or_not_definable`):**
   - Sieber–Plotkin ternary sequentiality logical relation `SeqRel τ x y z` (defined at ground
     types as `x = none ∨ y = none ∨ (x = y ∧ y = z)`), proved left-bottom closed
     (`seqRel_bot_left`), middle-bottom closed (`seqRel_bot_mid`), Scott-admissible
     (`seqRel_lub`), preserved by every PCF term (`plotkin77_seqRel_fundamental`), and preserved
     by arbitrary multi-hole syntactic contexts (`seqRel_plug`).
   - **Flagship Theorem 2:** `parallelOr` violates `SeqRel`, hence no closed PCF term denotes
     `parallelOr` (`plotkin77_parallel_or_not_definable`), no closed PCF term exhibits parallel-OR
     input/output behavior (`plotkin77_no_pcf_por_behavior`), and no closed PCF term operationally
     implements parallel-OR (`plotkin77_parallel_or_not_definable_op`).
3. **Flagship Theorem 3 (Failure of Full Abstraction — Plotkin 1977 Theorem 3.1):**
   - Plotkin's third-order tester terms `testerTrue, testerFalse : PCFTerm [] ((.bool ⇒ .bool ⇒
     .bool) ⇒ .bool)`.
   - `denoteClosed testerTrue ≠ denoteClosed testerFalse` (distinguished semantically on
     `parallelOr`), while `ContextEquiv testerTrue testerFalse` holds for all multi-hole ground
     contexts via `SeqRel`, monotonicity, and Computational Adequacy
     (`plotkin77_failure_of_full_abstraction`).
4. **Sharpness in `PCF + por` (`plotkin77_por_separates_testers`):**
   - Extending PCF with a primitive parallel-OR construct `por` yields an operational context
     distinguishing `embedPCF testerTrue` (reducing to `.tt`) from `embedPCF testerFalse`
     (reducing to `.ff` and never to `.tt`).
5. **Executable Small-Step Evaluator & Kernel-Verified Reduction Traces:**
   - Computable deterministic stepper `pcfStepFun` and bounded runner `pcfEvalN` proved sound
     against `PCFRedStar` (`pcfEvalN_sound`), certifying concrete `rfl`-checked operational
     reductions for recursive addition (`2 + 3 ⟶* 5`), recursive factorial (`3! ⟶* 6`),
     left-sequential OR (`seqOrL tt Ω ⟶* tt`), and `testerTrue`/`testerFalse` evaluation behavior.
-/

namespace PNP.Plotkin77ParallelOrFullAbstractionTheorem

open PNP.Plotkin77PCFSemanticsCore
open PNP.Plotkin77AdequacyLogicalRelCore

/-! ## Section 1: Scott-Continuous Parallel-OR in the `ω`-CPO Model -/

/-- Underlying parallel-OR operation on the flat boolean domain `Option Bool`. -/
def porRaw (x y : Option Bool) : Option Bool :=
  match x, y with
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- Monotonicity of `porRaw` in its second argument. -/
theorem porRaw_mono_right (x : Option Bool) :
    ∀ ⦃y₁ y₂ : Option Bool⦄, y₁ ⊑ y₂ → porRaw x y₁ ⊑ porRaw x y₂ := by
  intro y₁ y₂ hy
  rcases hy with rfl | rfl
  · cases x with
    | none => exact Or.inl rfl
    | some b =>
        cases b with
        | true => cases y₂ <;> exact Or.inr rfl
        | false => exact Or.inl rfl
  · exact Or.inr rfl

/-- Monotonicity of `porRaw` in its first argument. -/
theorem porRaw_mono_left :
    ∀ ⦃x₁ x₂ : Option Bool⦄, x₁ ⊑ x₂ → ∀ y : Option Bool, porRaw x₁ y ⊑ porRaw x₂ y := by
  intro x₁ x₂ hx y
  rcases hx with rfl | rfl
  · cases y with
    | none => exact Or.inl rfl
    | some b =>
        cases b with
        | true =>
            cases x₂ with
            | none => exact Or.inr rfl
            | some c => cases c <;> exact Or.inr rfl
        | false => exact Or.inl rfl
  · exact Or.inr rfl

/-- Scott continuity of `porRaw x` in its second argument. -/
theorem porRaw_cont_right (x : Option Bool) (c : Nat → Option Bool)
    (hc : ∀ ⦃i j : Nat⦄, i ≤ j → c i ⊑ c j) :
    porRaw x (OmegaCPO.lub c hc) =
      OmegaCPO.lub (fun n => porRaw x (c n)) (fun _ _ h => porRaw_mono_right x (hc h)) := by
  let hch : ∀ ⦃i j : Nat⦄, i ≤ j → porRaw x (c i) ⊑ porRaw x (c j) :=
    fun _ _ h => porRaw_mono_right x (hc h)
  cases hEq : OmegaCPO.lub c hc with
  | none =>
      have hall := (flatLub_eq_none_iff hc).1 hEq
      cases x with
      | none =>
          symm
          exact (flatLub_eq_none_iff hch).2 fun n => by simp [porRaw, hall n]
      | some b =>
          cases b with
          | true =>
              symm
              exact (flatLub_eq_some_iff hch true).2 ⟨0, by simp [porRaw]⟩
          | false =>
              symm
              exact (flatLub_eq_none_iff hch).2 fun n => by simp [porRaw, hall n]
  | some b =>
      rcases (flatLub_eq_some_iff hc b).1 hEq with ⟨k, hk⟩
      apply OmegaCPO.le_antisymm
      · have hk' : porRaw x (c k) ⊑ OmegaCPO.lub (fun n => porRaw x (c n)) hch :=
          OmegaCPO.le_lub (fun n => porRaw x (c n)) hch k
        simpa [hk] using hk'
      · apply OmegaCPO.lub_le
        intro n
        exact porRaw_mono_right x (by rw [← hEq]; exact OmegaCPO.le_lub c hc n)

/-- Partial application `parallelOrApply x : Sem (.bool ⇒ .bool)` of parallel-OR. -/
def parallelOrApply (x : Option Bool) : ContFun (Option Bool) (Option Bool) where
  toFun := porRaw x
  mono := porRaw_mono_right x
  cont := porRaw_cont_right x

/-- Plotkin's Scott-continuous semantic `parallelOr : Sem (.bool ⇒ .bool ⇒ .bool)` function. -/
def parallelOr : Sem (.bool ⇒ .bool ⇒ .bool) where
  toFun := parallelOrApply
  mono _ _ hx y := porRaw_mono_left hx y
  cont c hc := by
    apply ContFun.ext
    intro y
    change porRaw (OmegaCPO.lub c hc) y =
      OmegaCPO.lub (fun n => porRaw (c n) y) (fun _ _ h => porRaw_mono_left (hc h) y)
    let hch : ∀ ⦃i j : Nat⦄, i ≤ j → porRaw (c i) y ⊑ porRaw (c j) y :=
      fun _ _ h => porRaw_mono_left (hc h) y
    cases hEq : OmegaCPO.lub c hc with
    | none =>
        have hall := (flatLub_eq_none_iff hc).1 hEq
        cases y with
        | none =>
            symm
            exact (flatLub_eq_none_iff hch).2 fun n => by simp [porRaw, hall n]
        | some b =>
            cases b with
            | true =>
                symm
                exact (flatLub_eq_some_iff hch true).2 ⟨0, by simp [porRaw, hall 0]⟩
            | false =>
                symm
                exact (flatLub_eq_none_iff hch).2 fun n => by simp [porRaw, hall n]
    | some b =>
        rcases (flatLub_eq_some_iff hc b).1 hEq with ⟨k, hk⟩
        apply OmegaCPO.le_antisymm
        · have hk' : porRaw (c k) y ⊑ OmegaCPO.lub (fun n => porRaw (c n) y) hch :=
            OmegaCPO.le_lub (fun n => porRaw (c n) y) hch k
          simpa [hk] using hk'
        · apply OmegaCPO.lub_le
          intro n
          exact porRaw_mono_left (by rw [← hEq]; exact OmegaCPO.le_lub c hc n) y

/-- Explicit Scott continuity certificate for `parallelOr` in both curried arguments. -/
theorem parallelOr_continuous :
    (∀ (c : Nat → Option Bool) (hc : ∀ ⦃i j : Nat⦄, i ≤ j → c i ⊑ c j),
      parallelOr.toFun (OmegaCPO.lub c hc) =
        OmegaCPO.lub (fun n => parallelOr.toFun (c n)) (fun _ _ h => parallelOr.mono (hc h))) ∧
    (∀ (x : Option Bool) (c : Nat → Option Bool) (hc : ∀ ⦃i j : Nat⦄, i ≤ j → c i ⊑ c j),
      (parallelOr.toFun x).toFun (OmegaCPO.lub c hc) =
        OmegaCPO.lub (fun n => (parallelOr.toFun x).toFun (c n))
          (fun _ _ h => (parallelOr.toFun x).mono (hc h))) :=
  ⟨parallelOr.cont, fun x => (parallelOr.toFun x).cont⟩

/-- Truth-table entry: `parallelOr tt ⊥ = tt`. -/
theorem parallelOr_tt_bot : (parallelOr.toFun (some true)).toFun none = some true := rfl

/-- Truth-table entry: `parallelOr ⊥ tt = tt`. -/
theorem parallelOr_bot_tt : (parallelOr.toFun none).toFun (some true) = some true := rfl

/-- Truth-table entry: `parallelOr ff ff = ff`. -/
theorem parallelOr_ff_ff : (parallelOr.toFun (some false)).toFun (some false) = some false := rfl

/-- Truth-table entry: `parallelOr ⊥ ⊥ = ⊥`. -/
theorem parallelOr_bot_bot : (parallelOr.toFun none).toFun none = none := rfl

/-! ## Section 2: Ternary Sequentiality Logical Relation (`SeqRel`) & Non-Definability of `por` -/

/-- Ground-type Sieber–Plotkin ternary sequentiality predicate on a flat domain `Option α`:
holds whenever either of the first two components is `⊥`, or all three components coincide. -/
def FlatSeqRel {α : Type} (x y z : Option α) : Prop :=
  x = none ∨ y = none ∨ (x = y ∧ y = z)

/-- Scott admissibility of `FlatSeqRel`: if every triple `(cx n, cy n, cz n)` in three monotone
`ω`-chains satisfies `FlatSeqRel`, then so does the triple of least upper bounds. -/
theorem flatSeqRel_lub {α : Type}
    {cx cy cz : Nat → Option α}
    (hcx : ∀ ⦃i j : Nat⦄, i ≤ j → cx i ⊑ cx j)
    (hcy : ∀ ⦃i j : Nat⦄, i ≤ j → cy i ⊑ cy j)
    (hcz : ∀ ⦃i j : Nat⦄, i ≤ j → cz i ⊑ cz j)
    (hall : ∀ n : Nat, FlatSeqRel (cx n) (cy n) (cz n)) :
    FlatSeqRel (OmegaCPO.lub cx hcx) (OmegaCPO.lub cy hcy) (OmegaCPO.lub cz hcz) := by
  cases hx : OmegaCPO.lub cx hcx with
  | none => exact Or.inl rfl
  | some a =>
      cases hy : OmegaCPO.lub cy hcy with
      | none => exact Or.inr (Or.inl rfl)
      | some b =>
          rcases (flatLub_eq_some_iff hcx a).1 hx with ⟨n₁, hn₁⟩
          rcases (flatLub_eq_some_iff hcy b).1 hy with ⟨n₂, hn₂⟩
          let N := max n₁ n₂
          have hxN : cx N = some a :=
            flatLe_some_eq (by rw [← hn₁]; exact hcx (Nat.le_max_left n₁ n₂))
          have hyN : cy N = some b :=
            flatLe_some_eq (by rw [← hn₂]; exact hcy (Nat.le_max_right n₁ n₂))
          rcases hall N with hxnone | hynone | ⟨hxy, hyz⟩
          · rw [hxN] at hxnone; cases hxnone
          · rw [hyN] at hynone; cases hynone
          · rw [hxN, hyN] at hxy
            have hab : a = b := Option.some.inj hxy
            subst hab
            rw [hyN] at hyz
            have hzN : cz N = some a := hyz.symm
            have hz : OmegaCPO.lub cz hcz = some a :=
              (flatLub_eq_some_iff hcz a).2 ⟨N, hzN⟩
            exact Or.inr (Or.inr ⟨rfl, hz.symm⟩)

/-- Logical lifting of `FlatSeqRel` to all PCF types `τ`. -/
def SeqRel : (τ : PCFType) → Sem τ → Sem τ → Sem τ → Prop
  | .nat, x, y, z => FlatSeqRel x y z
  | .bool, x, y, z => FlatSeqRel x y z
  | .arr σ τ, f₁, f₂, f₃ =>
      ∀ x₁ x₂ x₃ : Sem σ,
        SeqRel σ x₁ x₂ x₃ → SeqRel τ (f₁.toFun x₁) (f₂.toFun x₂) (f₃.toFun x₃)

/-- Left-bottom property: `SeqRel τ ⊥ y z` holds at every PCF type `τ` for all `y, z`. -/
theorem seqRel_bot_left : ∀ (τ : PCFType) (y z : Sem τ), SeqRel τ OmegaCPO.bot y z
  | .nat, _, _ => Or.inl rfl
  | .bool, _, _ => Or.inl rfl
  | .arr _ τ, y, z => fun _ x₂ x₃ _ => seqRel_bot_left τ (y.toFun x₂) (z.toFun x₃)

/-- Middle-bottom property: `SeqRel τ x ⊥ z` holds at every PCF type `τ` for all `x, z`. -/
theorem seqRel_bot_mid : ∀ (τ : PCFType) (x z : Sem τ), SeqRel τ x OmegaCPO.bot z
  | .nat, _, _ => Or.inr (Or.inl rfl)
  | .bool, _, _ => Or.inr (Or.inl rfl)
  | .arr _ τ, x, z => fun x₁ _ x₃ _ => seqRel_bot_mid τ (x.toFun x₁) (z.toFun x₃)

/-- Scott admissibility (`ω`-chain closure) of `SeqRel τ` at every PCF type `τ`. -/
theorem seqRel_lub :
    ∀ (τ : PCFType)
      {c₁ c₂ c₃ : Nat → Sem τ}
      (hc₁ : ∀ ⦃i j : Nat⦄, i ≤ j → c₁ i ⊑ c₁ j)
      (hc₂ : ∀ ⦃i j : Nat⦄, i ≤ j → c₂ i ⊑ c₂ j)
      (hc₃ : ∀ ⦃i j : Nat⦄, i ≤ j → c₃ i ⊑ c₃ j),
      (∀ n : Nat, SeqRel τ (c₁ n) (c₂ n) (c₃ n)) →
        SeqRel τ (OmegaCPO.lub c₁ hc₁) (OmegaCPO.lub c₂ hc₂) (OmegaCPO.lub c₃ hc₃)
  | .nat, _, _, _, hc₁, hc₂, hc₃, hall => flatSeqRel_lub hc₁ hc₂ hc₃ hall
  | .bool, _, _, _, hc₁, hc₂, hc₃, hall => flatSeqRel_lub hc₁ hc₂ hc₃ hall
  | .arr _ τ, _, _, _, hc₁, hc₂, hc₃, hall => fun x₁ x₂ x₃ hx =>
      seqRel_lub τ (fun _ _ h => hc₁ h x₁) (fun _ _ h => hc₂ h x₂) (fun _ _ h => hc₃ h x₃)
        (fun n => hall n x₁ x₂ x₃ hx)

/-- Strict flat unary operations preserve `FlatSeqRel`. -/
theorem flatSeqRel_bind {α β : Type} (g : α → Option β) {x y z : Option α}
    (h : FlatSeqRel x y z) : FlatSeqRel (x.bind g) (y.bind g) (z.bind g) := by
  rcases h with rfl | rfl | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- Semantic conditional `semCond` at every PCF type `τ` preserves `SeqRel`. -/
theorem seqRel_semCond (τ : PCFType) {c₁ c₂ c₃ : Option Bool}
    {t₁ t₂ t₃ e₁ e₂ e₃ : Sem τ}
    (hc : FlatSeqRel c₁ c₂ c₃) (ht : SeqRel τ t₁ t₂ t₃) (he : SeqRel τ e₁ e₂ e₃) :
    SeqRel τ (semCond c₁ t₁ e₁) (semCond c₂ t₂ e₂) (semCond c₃ t₃ e₃) := by
  rcases hc with rfl | rfl | ⟨rfl, rfl⟩
  · exact seqRel_bot_left τ _ _
  · exact seqRel_bot_mid τ _ _
  · cases c₁ with
    | none => exact seqRel_bot_left τ _ _
    | some b =>
        cases b with
        | true => exact ht
        | false => exact he

/-- Kleene least fixed points preserve `SeqRel` at every PCF type `τ`. -/
theorem seqRel_kleeneFix (τ : PCFType) {f₁ f₂ f₃ : Sem (τ ⇒ τ)}
    (hf : SeqRel (τ ⇒ τ) f₁ f₂ f₃) :
    SeqRel τ (kleeneFix f₁) (kleeneFix f₂) (kleeneFix f₃) := by
  unfold kleeneFix
  apply seqRel_lub τ
  intro n
  induction n with
  | zero => exact seqRel_bot_left τ _ _
  | succ n ih => exact hf _ _ _ ih

/-- Pointwise lifting of `SeqRel` to triples of semantic environments `SemEnv Γ`. -/
def EnvSeqRel : (Γ : List PCFType) → SemEnv Γ → SemEnv Γ → SemEnv Γ → Prop
  | [], _, _, _ => True
  | τ :: Γ, (x₁, ρ₁), (x₂, ρ₂), (x₃, ρ₃) =>
      SeqRel τ x₁ x₂ x₃ ∧ EnvSeqRel Γ ρ₁ ρ₂ ρ₃

/-- Environment lookup preserves `EnvSeqRel`. -/
theorem seqRel_lookupEnv :
    ∀ {Γ : List PCFType} {τ : PCFType} (v : PCFVar Γ τ) {ρ₁ ρ₂ ρ₃ : SemEnv Γ},
      EnvSeqRel Γ ρ₁ ρ₂ ρ₃ →
        SeqRel τ (lookupEnv v ρ₁) (lookupEnv v ρ₂) (lookupEnv v ρ₃)
  | _ :: _, _, .here, (_, _), (_, _), (_, _), h => h.1
  | _ :: _, _, .there v, (_, _), (_, _), (_, _), h => seqRel_lookupEnv v h.2

/-- **Fundamental Lemma of Sequentiality (Plotkin–Sieber):** every well-typed PCF term preserves
the ternary sequentiality logical relation `SeqRel`. -/
theorem plotkin77_seqRel_fundamental :
    ∀ {Γ : List PCFType} {τ : PCFType} (e : PCFTerm Γ τ) {ρ₁ ρ₂ ρ₃ : SemEnv Γ},
      EnvSeqRel Γ ρ₁ ρ₂ ρ₃ →
        SeqRel τ ((denote e).toFun ρ₁) ((denote e).toFun ρ₂) ((denote e).toFun ρ₃)
  | _, _, .var v, _, _, _, hEnv => seqRel_lookupEnv v hEnv
  | _, _, .lam body, _, _, _, hEnv => fun _ _ _ hx =>
      plotkin77_seqRel_fundamental body ⟨hx, hEnv⟩
  | _, _, .app f a, _, _, _, hEnv =>
      plotkin77_seqRel_fundamental f hEnv _ _ _ (plotkin77_seqRel_fundamental a hEnv)
  | _, _, .zero, _, _, _, _ => Or.inr (Or.inr ⟨rfl, rfl⟩)
  | _, _, .succ e, _, _, _, hEnv =>
      flatSeqRel_bind (fun n => some (n + 1)) (plotkin77_seqRel_fundamental e hEnv)
  | _, _, .pred e, _, _, _, hEnv =>
      flatSeqRel_bind (fun (n : Nat) => some n.pred) (plotkin77_seqRel_fundamental e hEnv)
  | _, _, .isZero e, _, _, _, hEnv =>
      flatSeqRel_bind (fun n => some (n == 0)) (plotkin77_seqRel_fundamental e hEnv)
  | _, _, .tt, _, _, _, _ => Or.inr (Or.inr ⟨rfl, rfl⟩)
  | _, _, .ff, _, _, _, _ => Or.inr (Or.inr ⟨rfl, rfl⟩)
  | _, _, .ifThenElse c t e, _, _, _, hEnv =>
      seqRel_semCond _ (plotkin77_seqRel_fundamental c hEnv)
        (plotkin77_seqRel_fundamental t hEnv)
        (plotkin77_seqRel_fundamental e hEnv)
  | _, _, .fix f, _, _, _, hEnv =>
      seqRel_kleeneFix _ (plotkin77_seqRel_fundamental f hEnv)

/-- Closed-term specialization of the Fundamental Lemma of Sequentiality: every closed PCF term
`e : PCFTerm [] τ` is self-related under `SeqRel τ`. -/
theorem plotkin77_seqRel_closed {τ : PCFType} (e : PCFTerm [] τ) :
    SeqRel τ (denoteClosed e) (denoteClosed e) (denoteClosed e) :=
  plotkin77_seqRel_fundamental e trivial

/-- Context preservation of `SeqRel`: plugging a `SeqRel`-related triple of terms `(e₁, e₂, e₃)`
into any multi-hole syntactic context `C` yields a `SeqRel`-related triple of denotations. -/
theorem seqRel_plug {Γ₀ : List PCFType} {τ₀ : PCFType} {e₁ e₂ e₃ : PCFTerm Γ₀ τ₀}
    (hHole : ∀ {ρ₁ ρ₂ ρ₃ : SemEnv Γ₀}, EnvSeqRel Γ₀ ρ₁ ρ₂ ρ₃ →
      SeqRel τ₀ ((denote e₁).toFun ρ₁) ((denote e₂).toFun ρ₂) ((denote e₃).toFun ρ₃)) :
    ∀ {Γ : List PCFType} {τ : PCFType} (C : PCFContext Γ₀ τ₀ Γ τ) {ρ₁ ρ₂ ρ₃ : SemEnv Γ},
      EnvSeqRel Γ ρ₁ ρ₂ ρ₃ →
        SeqRel τ ((denote (plug C e₁)).toFun ρ₁)
          ((denote (plug C e₂)).toFun ρ₂)
          ((denote (plug C e₃)).toFun ρ₃)
  | _, _, .hole, _, _, _, hEnv => hHole hEnv
  | _, _, .var v, _, _, _, hEnv => seqRel_lookupEnv v hEnv
  | _, _, .lam C, _, _, _, hEnv => fun _ _ _ hx =>
      seqRel_plug hHole C ⟨hx, hEnv⟩
  | _, _, .app C₁ C₂, _, _, _, hEnv =>
      seqRel_plug hHole C₁ hEnv _ _ _ (seqRel_plug hHole C₂ hEnv)
  | _, _, .zero, _, _, _, _ => Or.inr (Or.inr ⟨rfl, rfl⟩)
  | _, _, .succ C, _, _, _, hEnv =>
      flatSeqRel_bind (fun n => some (n + 1)) (seqRel_plug hHole C hEnv)
  | _, _, .pred C, _, _, _, hEnv =>
      flatSeqRel_bind (fun (n : Nat) => some n.pred) (seqRel_plug hHole C hEnv)
  | _, _, .isZero C, _, _, _, hEnv =>
      flatSeqRel_bind (fun n => some (n == 0)) (seqRel_plug hHole C hEnv)
  | _, _, .tt, _, _, _, _ => Or.inr (Or.inr ⟨rfl, rfl⟩)
  | _, _, .ff, _, _, _, _ => Or.inr (Or.inr ⟨rfl, rfl⟩)
  | _, _, .ifThenElse Cc Ct Ce, _, _, _, hEnv =>
      seqRel_semCond _ (seqRel_plug hHole Cc hEnv)
        (seqRel_plug hHole Ct hEnv)
        (seqRel_plug hHole Ce hEnv)
  | _, _, .fix C, _, _, _, hEnv =>
      seqRel_kleeneFix _ (seqRel_plug hHole C hEnv)

/-- Any triple `(f₁, f₂, f₃)` satisfying `SeqRel (.bool ⇒ .bool ⇒ .bool)` cannot simultaneously
have `f₁ tt ⊥ = tt`, `f₂ ⊥ tt = tt`, and `f₃ ff ff = ff`. -/
theorem seqRel_not_por_triple {f₁ f₂ f₃ : Sem (.bool ⇒ .bool ⇒ .bool)}
    (hseq : SeqRel (.bool ⇒ .bool ⇒ .bool) f₁ f₂ f₃)
    (h1 : (f₁.toFun (some true)).toFun none = some true)
    (h2 : (f₂.toFun none).toFun (some true) = some true)
    (h3 : (f₃.toFun (some false)).toFun (some false) = some false) : False := by
  have harg1 : SeqRel .bool (some true) none (some false) := Or.inr (Or.inl rfl)
  have harg2 : SeqRel .bool none (some true) (some false) := Or.inl rfl
  have hout := hseq (some true) none (some false) harg1 none (some true) (some false) harg2
  rw [h1, h2, h3] at hout
  rcases hout with h | h | ⟨_, h⟩
  · cases h
  · cases h
  · cases h

/-- `parallelOr` violates the sequentiality logical relation `SeqRel`. -/
theorem parallelOr_not_seqRel :
    ¬ SeqRel (.bool ⇒ .bool ⇒ .bool) parallelOr parallelOr parallelOr :=
  fun h => seqRel_not_por_triple h parallelOr_tt_bot parallelOr_bot_tt parallelOr_ff_ff

/-- **Flagship Theorem 2a (Sequentiality of PCF — Plotkin 1977):** no closed PCF term of type
`.bool ⇒ .bool ⇒ .bool` can satisfy the three defining parallel-OR equations
`f tt ⊥ = tt`, `f ⊥ tt = tt`, and `f ff ff = ff`. -/
theorem plotkin77_no_pcf_por_behavior (e : PCFTerm [] (.bool ⇒ .bool ⇒ .bool)) :
    ¬ (((denoteClosed e).toFun (some true)).toFun none = some true ∧
       ((denoteClosed e).toFun none).toFun (some true) = some true ∧
       ((denoteClosed e).toFun (some false)).toFun (some false) = some false) := by
  rintro ⟨h1, h2, h3⟩
  exact seqRel_not_por_triple (plotkin77_seqRel_closed e) h1 h2 h3

/-- **Flagship Theorem 2b (Non-Definability of Parallel-OR — Plotkin 1977):** no closed PCF term
denotes `parallelOr`. -/
theorem plotkin77_parallel_or_not_definable (e : PCFTerm [] (.bool ⇒ .bool ⇒ .bool)) :
    denoteClosed e ≠ parallelOr := by
  intro heq
  have h := plotkin77_seqRel_closed e
  rw [heq] at h
  exact parallelOr_not_seqRel h

/-- **Flagship Theorem 2c (Operational Non-Definability of Parallel-OR):** no closed PCF term `e`
operationally reduces `e tt Ω ⟶* tt`, `e Ω tt ⟶* tt`, and `e ff ff ⟶* ff`. -/
theorem plotkin77_parallel_or_not_definable_op (e : PCFTerm [] (.bool ⇒ .bool ⇒ .bool)) :
    ¬ (PCFRedStar (.app (.app e .tt) (omegaTerm [] .bool)) .tt ∧
       PCFRedStar (.app (.app e (omegaTerm [] .bool)) .tt) .tt ∧
       PCFRedStar (.app (.app e .ff) .ff) .ff) := by
  rintro ⟨h1, h2, h3⟩
  have d1 := plotkin77_soundness_bool (b := true) h1
  have d2 := plotkin77_soundness_bool (b := true) h2
  have d3 := plotkin77_soundness_bool (b := false) h3
  have hd1 : ((denoteClosed e).toFun (some true)).toFun none = some true := by
    change ((denoteClosed e).toFun (some true)).toFun (denoteClosed (omegaTerm [] .bool)) =
      some true at d1
    rwa [denoteClosed_omegaTerm] at d1
  have hd2 : ((denoteClosed e).toFun none).toFun (some true) = some true := by
    change ((denoteClosed e).toFun (denoteClosed (omegaTerm [] .bool))).toFun (some true) =
      some true at d2
    rwa [denoteClosed_omegaTerm] at d2
  have hd3 : ((denoteClosed e).toFun (some false)).toFun (some false) = some false := d3
  exact plotkin77_no_pcf_por_behavior e ⟨hd1, hd2, hd3⟩

/-! ## Section 3: Flagship Theorem 3 — Failure of Full Abstraction (Plotkin 1977 Theorem 3.1) -/

/-- Shorthand for the third-order tester type `(.bool ⇒ .bool ⇒ .bool) ⇒ .bool`. -/
abbrev TesterType : PCFType := (.bool ⇒ .bool ⇒ .bool) ⇒ .bool

/-- Plotkin's parametric third-order parallel-OR tester functional:
`λ f. if (f tt Ω) then (if (f Ω tt) then (if (f ff ff) then Ω else ret) else Ω) else Ω`. -/
def porTester (ret : PCFTerm [.bool ⇒ .bool ⇒ .bool] .bool) : PCFTerm [] TesterType :=
  .lam <|
    .ifThenElse (.app (.app (.var .here) .tt) (omegaTerm _ .bool))
      (.ifThenElse (.app (.app (.var .here) (omegaTerm _ .bool)) .tt)
        (.ifThenElse (.app (.app (.var .here) .ff) .ff)
          (omegaTerm _ .bool)
          ret)
        (omegaTerm _ .bool))
      (omegaTerm _ .bool)

/-- Plotkin's first tester term `M₁ := porTester .tt`. -/
def testerTrue : PCFTerm [] TesterType := porTester .tt

/-- Plotkin's second tester term `M₂ := porTester .ff`. -/
def testerFalse : PCFTerm [] TesterType := porTester .ff

/-- Constant divergent third-order term `M_⊥ := λ f. Ω`. -/
def testerBot : PCFTerm [] TesterType := .lam (omegaTerm _ .bool)

/-- Exact semantic evaluation formula for `porTester ret` applied to any `f`. -/
theorem denoteClosed_porTester (ret : PCFTerm [.bool ⇒ .bool ⇒ .bool] .bool)
    (f : Sem (.bool ⇒ .bool ⇒ .bool)) :
    (denoteClosed (porTester ret)).toFun f =
      semCond ((f.toFun (some true)).toFun none)
        (semCond ((f.toFun none).toFun (some true))
          (semCond ((f.toFun (some false)).toFun (some false))
            none
            ((denote ret).toFun (f, PUnit.unit)))
          none)
        none := by
  change semCond ((f.toFun (some true)).toFun
        ((denote (omegaTerm [.bool ⇒ .bool ⇒ .bool] .bool)).toFun (f, PUnit.unit)))
      (semCond ((f.toFun
            ((denote (omegaTerm [.bool ⇒ .bool ⇒ .bool] .bool)).toFun (f, PUnit.unit))).toFun
            (some true))
        (semCond ((f.toFun (some false)).toFun (some false))
          ((denote (omegaTerm [.bool ⇒ .bool ⇒ .bool] .bool)).toFun (f, PUnit.unit))
          ((denote ret).toFun (f, PUnit.unit)))
        ((denote (omegaTerm [.bool ⇒ .bool ⇒ .bool] .bool)).toFun (f, PUnit.unit)))
      ((denote (omegaTerm [.bool ⇒ .bool ⇒ .bool] .bool)).toFun (f, PUnit.unit)) = _
  rw [denote_omegaTerm]
  rfl

/-- Applying `denoteClosed testerTrue` to `parallelOr` returns `some true`. -/
theorem denoteClosed_testerTrue_parallelOr :
    (denoteClosed testerTrue).toFun parallelOr = some true := by
  unfold testerTrue
  rw [denoteClosed_porTester, parallelOr_tt_bot, parallelOr_bot_tt, parallelOr_ff_ff]
  rfl

/-- Applying `denoteClosed testerFalse` to `parallelOr` returns `some false`. -/
theorem denoteClosed_testerFalse_parallelOr :
    (denoteClosed testerFalse).toFun parallelOr = some false := by
  unfold testerFalse
  rw [denoteClosed_porTester, parallelOr_tt_bot, parallelOr_bot_tt, parallelOr_ff_ff]
  rfl

/-- Semantic distinguishability: `denoteClosed testerTrue ≠ denoteClosed testerFalse`. -/
theorem testerTrue_ne_testerFalse_denote :
    denoteClosed testerTrue ≠ denoteClosed testerFalse := by
  intro h
  have h1 := congrArg (fun F => F.toFun parallelOr) h
  rw [denoteClosed_testerTrue_parallelOr, denoteClosed_testerFalse_parallelOr] at h1
  cases h1

/-- If `denoteClosed (porTester ret) f ≠ none`, then `f` exhibits all three parallel-OR probes. -/
theorem porTester_ne_none_probes {ret : PCFTerm [.bool ⇒ .bool ⇒ .bool] .bool}
    {f : Sem (.bool ⇒ .bool ⇒ .bool)}
    (hne : (denoteClosed (porTester ret)).toFun f ≠ none) :
    (f.toFun (some true)).toFun none = some true ∧
    (f.toFun none).toFun (some true) = some true ∧
    (f.toFun (some false)).toFun (some false) = some false := by
  rw [denoteClosed_porTester] at hne
  cases h1 : (f.toFun (some true)).toFun none with
  | none => rw [h1] at hne; exact (hne rfl).elim
  | some b1 =>
      cases b1 with
      | false => rw [h1] at hne; exact (hne rfl).elim
      | true =>
          rw [h1] at hne
          simp only [semCond] at hne
          cases h2 : (f.toFun none).toFun (some true) with
          | none => rw [h2] at hne; exact (hne rfl).elim
          | some b2 =>
              cases b2 with
              | false => rw [h2] at hne; exact (hne rfl).elim
              | true =>
                  rw [h2] at hne
                  cases h3 : (f.toFun (some false)).toFun (some false) with
                  | none => rw [h3] at hne; exact (hne rfl).elim
                  | some b3 =>
                      cases b3 with
                      | true => rw [h3] at hne; exact (hne rfl).elim
                      | false => exact ⟨rfl, rfl, rfl⟩

/-- Key sequentiality lemma for `porTester`: for ANY return body `ret` and ANY third-order element
`g`, the triple `(denoteClosed (porTester ret), denoteClosed (porTester ret), g)` satisfies
`SeqRel TesterType`! -/
theorem seqRel_porTester_any (ret : PCFTerm [.bool ⇒ .bool ⇒ .bool] .bool)
    (g : Sem TesterType) :
    SeqRel TesterType (denoteClosed (porTester ret)) (denoteClosed (porTester ret)) g := by
  intro f₁ f₂ f₃ hseq
  cases h1 : (denoteClosed (porTester ret)).toFun f₁ with
  | none => exact Or.inl rfl
  | some b₁ =>
      cases h2 : (denoteClosed (porTester ret)).toFun f₂ with
      | none => exact Or.inr (Or.inl rfl)
      | some b₂ =>
          have hp1 := porTester_ne_none_probes (by rw [h1]; intro h; cases h)
          have hp2 := porTester_ne_none_probes (by rw [h2]; intro h; cases h)
          -- `SeqRel f₁ f₂ f₃` on `(tt, ⊥, ff)` and `(⊥, tt, ff)` forces `f₃ ff ff = tt`.
          have hff_true : (f₃.toFun (some false)).toFun (some false) = some true := by
            have hout := hseq (some true) none (some false) (Or.inr (Or.inl rfl))
              none (some true) (some false) (Or.inl rfl)
            rw [hp1.1, hp2.2.1] at hout
            rcases hout with h | h | ⟨_, h⟩
            · cases h
            · cases h
            · exact h.symm
          -- `SeqRel f₁ f₂ f₃` on `(ff, ff, ff)` and `(ff, ff, ff)` forces `f₃ ff ff = ff`.
          have hff_false : (f₃.toFun (some false)).toFun (some false) = some false := by
            have hff : SeqRel .bool (some false) (some false) (some false) :=
              Or.inr (Or.inr ⟨rfl, rfl⟩)
            have hout := hseq (some false) (some false) (some false) hff
              (some false) (some false) (some false) hff
            rw [hp1.2.2, hp2.2.2] at hout
            rcases hout with h | h | ⟨_, h⟩
            · cases h
            · cases h
            · exact h.symm
          rw [hff_true] at hff_false
          cases hff_false

/-- `testerBot` lies below `porTester ret` in the Scott order `⊑`. -/
theorem denote_testerBot_le_porTester (ret : PCFTerm [.bool ⇒ .bool ⇒ .bool] .bool)
    (ρ : SemEnv []) :
    (denote testerBot).toFun ρ ⊑ (denote (porTester ret)).toFun ρ := by
  intro f
  change (denote (omegaTerm [.bool ⇒ .bool ⇒ .bool] .bool)).toFun (f, ρ) ⊑ _
  rw [denote_omegaTerm]
  exact OmegaCPO.bot_le _

/-- Inside any closed ground-type context `C`, `porTester ret` has the exact same denotation as
the constant divergent functional `testerBot`. -/
theorem denoteClosed_plug_porTester_eq_bot_nat
    (ret : PCFTerm [.bool ⇒ .bool ⇒ .bool] .bool)
    (C : PCFContext [] TesterType [] .nat) :
    denoteClosed (plug C (porTester ret)) = denoteClosed (plug C testerBot) := by
  have hle : denoteClosed (plug C testerBot) ⊑ denoteClosed (plug C (porTester ret)) :=
    denote_plug_mono (denote_testerBot_le_porTester ret) C PUnit.unit
  have hseq : FlatSeqRel (denoteClosed (plug C (porTester ret)))
      (denoteClosed (plug C (porTester ret))) (denoteClosed (plug C testerBot)) :=
    seqRel_plug (fun {_ _ _} _ => seqRel_porTester_any ret (denoteClosed testerBot)) C trivial
  rcases hseq with hnone | hnone | ⟨_, heq⟩
  · rw [hnone] at hle
    rcases hle with h | h
    · rw [h, hnone]
    · rw [h, hnone]
  · rw [hnone] at hle
    rcases hle with h | h
    · rw [h, hnone]
    · rw [h, hnone]
  · exact heq

/-- Inside any closed `.bool` context `C`, `porTester ret` has the exact same denotation as
the constant divergent functional `testerBot`. -/
theorem denoteClosed_plug_porTester_eq_bot_bool
    (ret : PCFTerm [.bool ⇒ .bool ⇒ .bool] .bool)
    (C : PCFContext [] TesterType [] .bool) :
    denoteClosed (plug C (porTester ret)) = denoteClosed (plug C testerBot) := by
  have hle : denoteClosed (plug C testerBot) ⊑ denoteClosed (plug C (porTester ret)) :=
    denote_plug_mono (denote_testerBot_le_porTester ret) C PUnit.unit
  have hseq : FlatSeqRel (denoteClosed (plug C (porTester ret)))
      (denoteClosed (plug C (porTester ret))) (denoteClosed (plug C testerBot)) :=
    seqRel_plug (fun {_ _ _} _ => seqRel_porTester_any ret (denoteClosed testerBot)) C trivial
  rcases hseq with hnone | hnone | ⟨_, heq⟩
  · rw [hnone] at hle
    rcases hle with h | h
    · rw [h, hnone]
    · rw [h, hnone]
  · rw [hnone] at hle
    rcases hle with h | h
    · rw [h, hnone]
    · rw [h, hnone]
  · exact heq

/-- Every `porTester ret` is contextually equivalent to `testerBot` in sequential PCF. -/
theorem porTester_contextEquiv_testerBot (ret : PCFTerm [.bool ⇒ .bool ⇒ .bool] .bool) :
    ContextEquiv (porTester ret) testerBot := by
  constructor
  · intro C n
    rw [← plotkin77_computational_adequacy_nat, ← plotkin77_computational_adequacy_nat,
      denoteClosed_plug_porTester_eq_bot_nat]
  · intro C b
    rw [← plotkin77_computational_adequacy_bool, ← plotkin77_computational_adequacy_bool,
      denoteClosed_plug_porTester_eq_bot_bool]

/-- Plotkin's two tester terms `testerTrue` and `testerFalse` are contextually equivalent in
sequential PCF. -/
theorem testerTrue_contextEquiv_testerFalse : ContextEquiv testerTrue testerFalse :=
  contextEquiv_trans (porTester_contextEquiv_testerBot .tt)
    (contextEquiv_symm (porTester_contextEquiv_testerBot .ff))

/-- **Flagship Theorem 3 (Failure of Full Abstraction for Sequential PCF — Plotkin 1977
Theorem 3.1):** the Scott `ω`-CPO semantics of PCF is NOT fully abstract: there exist closed
PCF terms `M₁, M₂` of type `(.bool ⇒ .bool ⇒ .bool) ⇒ .bool` that are contextually equivalent
under all sequential PCF contexts yet have distinct Scott denotations. -/
theorem plotkin77_failure_of_full_abstraction :
    ∃ (M₁ M₂ : PCFTerm [] TesterType),
      ContextEquiv M₁ M₂ ∧ denoteClosed M₁ ≠ denoteClosed M₂ :=
  ⟨testerTrue, testerFalse, testerTrue_contextEquiv_testerFalse, testerTrue_ne_testerFalse_denote⟩

/-- Complementary witness: `testerTrue` is contextually equivalent to the constant divergent
functional `testerBot`, yet semantically distinct on `parallelOr`. -/
theorem plotkin77_testerTrue_equiv_bot_not_denote :
    ContextEquiv testerTrue testerBot ∧ denoteClosed testerTrue ≠ denoteClosed testerBot := by
  refine ⟨porTester_contextEquiv_testerBot .tt, ?_⟩
  intro h
  have h1 := congrArg (fun F => F.toFun parallelOr) h
  rw [denoteClosed_testerTrue_parallelOr] at h1
  change some true = (denote (omegaTerm [.bool ⇒ .bool ⇒ .bool] .bool)).toFun (parallelOr, PUnit.unit) at h1
  rw [denote_omegaTerm] at h1
  cases h1

/-! ## Section 4: Sharpness — Adding Primitive `por` Separates `testerTrue` and `testerFalse` -/

/-- Intrinsically-typed terms of `PCF + por`: standard PCF extended with a primitive parallel-OR
operator `por : PCFPorTerm Γ .bool → PCFPorTerm Γ .bool → PCFPorTerm Γ .bool`. -/
inductive PCFPorTerm : List PCFType → PCFType → Type
  -- Variable reference.
  | var {Γ : List PCFType} {τ : PCFType} : PCFVar Γ τ → PCFPorTerm Γ τ
  -- Lambda abstraction.
  | lam {Γ : List PCFType} {σ τ : PCFType} : PCFPorTerm (σ :: Γ) τ → PCFPorTerm Γ (σ ⇒ τ)
  -- Application.
  | app {Γ : List PCFType} {σ τ : PCFType} :
      PCFPorTerm Γ (σ ⇒ τ) → PCFPorTerm Γ σ → PCFPorTerm Γ τ
  -- Constant `0`.
  | zero {Γ : List PCFType} : PCFPorTerm Γ .nat
  -- Successor.
  | succ {Γ : List PCFType} : PCFPorTerm Γ .nat → PCFPorTerm Γ .nat
  -- Predecessor.
  | pred {Γ : List PCFType} : PCFPorTerm Γ .nat → PCFPorTerm Γ .nat
  -- Zero-test.
  | isZero {Γ : List PCFType} : PCFPorTerm Γ .nat → PCFPorTerm Γ .bool
  -- Boolean `true`.
  | tt {Γ : List PCFType} : PCFPorTerm Γ .bool
  -- Boolean `false`.
  | ff {Γ : List PCFType} : PCFPorTerm Γ .bool
  -- Conditional.
  | ifThenElse {Γ : List PCFType} {τ : PCFType} :
      PCFPorTerm Γ .bool → PCFPorTerm Γ τ → PCFPorTerm Γ τ → PCFPorTerm Γ τ
  -- Fixed-point combinator.
  | fix {Γ : List PCFType} {τ : PCFType} : PCFPorTerm Γ (τ ⇒ τ) → PCFPorTerm Γ τ
  -- Primitive parallel-OR operator.
  | por {Γ : List PCFType} : PCFPorTerm Γ .bool → PCFPorTerm Γ .bool → PCFPorTerm Γ .bool
  deriving DecidableEq, Repr

/-- Faithful embedding of sequential PCF terms into `PCF + por`. -/
def embedPCF {Γ : List PCFType} {τ : PCFType} : PCFTerm Γ τ → PCFPorTerm Γ τ
  | .var v => .var v
  | .lam body => .lam (embedPCF body)
  | .app f a => .app (embedPCF f) (embedPCF a)
  | .zero => .zero
  | .succ e => .succ (embedPCF e)
  | .pred e => .pred (embedPCF e)
  | .isZero e => .isZero (embedPCF e)
  | .tt => .tt
  | .ff => .ff
  | .ifThenElse c t e => .ifThenElse (embedPCF c) (embedPCF t) (embedPCF e)
  | .fix f => .fix (embedPCF f)

/-- Variable renaming on `PCF + por` terms. -/
def renamePor {Γ Δ : List PCFType} {τ : PCFType} (r : Rename Γ Δ) :
    PCFPorTerm Γ τ → PCFPorTerm Δ τ
  | .var v => .var (r v)
  | .lam body => .lam (renamePor (liftRen r) body)
  | .app f a => .app (renamePor r f) (renamePor r a)
  | .zero => .zero
  | .succ e => .succ (renamePor r e)
  | .pred e => .pred (renamePor r e)
  | .isZero e => .isZero (renamePor r e)
  | .tt => .tt
  | .ff => .ff
  | .ifThenElse c t e => .ifThenElse (renamePor r c) (renamePor r t) (renamePor r e)
  | .fix f => .fix (renamePor r f)
  | .por a b => .por (renamePor r a) (renamePor r b)

/-- Type-preserving parallel substitution for `PCF + por`. -/
abbrev PorSubst (Γ Δ : List PCFType) : Type :=
  ∀ ⦃τ : PCFType⦄, PCFVar Γ τ → PCFPorTerm Δ τ

/-- Lifting a `PCF + por` substitution underneath a binder. -/
def liftPorSubst {Γ Δ : List PCFType} {σ : PCFType} (s : PorSubst Γ Δ) :
    PorSubst (σ :: Γ) (σ :: Δ)
  | _, .here => .var .here
  | _, .there v => renamePor (fun _ w => .there w) (s v)

/-- Parallel substitution on `PCF + por` terms. -/
def substPor {Γ Δ : List PCFType} {τ : PCFType} (s : PorSubst Γ Δ) :
    PCFPorTerm Γ τ → PCFPorTerm Δ τ
  | .var v => s v
  | .lam body => .lam (substPor (liftPorSubst s) body)
  | .app f a => .app (substPor s f) (substPor s a)
  | .zero => .zero
  | .succ e => .succ (substPor s e)
  | .pred e => .pred (substPor s e)
  | .isZero e => .isZero (substPor s e)
  | .tt => .tt
  | .ff => .ff
  | .ifThenElse c t e => .ifThenElse (substPor s c) (substPor s t) (substPor s e)
  | .fix f => .fix (substPor s f)
  | .por a b => .por (substPor s a) (substPor s b)

/-- Extending a `PCF + por` substitution with an index-`0` term. -/
def consPorSubst {Γ Δ : List PCFType} {σ : PCFType}
    (arg : PCFPorTerm Δ σ) (s : PorSubst Γ Δ) : PorSubst (σ :: Γ) Δ
  | _, .here => arg
  | _, .there v => s v

/-- Identity substitution in `PCF + por`. -/
def idPorSubst {Γ : List PCFType} : PorSubst Γ Γ := fun _ v => .var v

/-- Single-variable substitution in `PCF + por`. -/
def substPor1 {Γ : List PCFType} {σ τ : PCFType}
    (arg : PCFPorTerm Γ σ) (body : PCFPorTerm (σ :: Γ) τ) : PCFPorTerm Γ τ :=
  substPor (consPorSubst arg idPorSubst) body

/-- Canonical values of closed `PCF + por` terms. -/
inductive IsPorValue : {τ : PCFType} → PCFPorTerm [] τ → Prop
  -- Lambda abstraction value.
  | lam {σ τ : PCFType} (body : PCFPorTerm [σ] τ) : IsPorValue (.lam body)
  -- Numeral `0` value.
  | zero : IsPorValue .zero
  -- Successor of a numeral value.
  | succ {v : PCFPorTerm [] .nat} : IsPorValue v → IsPorValue (.succ v)
  -- Boolean `true` value.
  | tt : IsPorValue .tt
  -- Boolean `false` value.
  | ff : IsPorValue .ff

/-- Small-step operational semantics `PCFPorStep` for `PCF + por` (non-deterministic parallel
evaluation of `por` arguments with immediate short-circuiting on `tt`). -/
inductive PCFPorStep : {τ : PCFType} → PCFPorTerm [] τ → PCFPorTerm [] τ → Prop
  -- Application function congruence.
  | appL {σ τ : PCFType} {f f' : PCFPorTerm [] (σ ⇒ τ)} {a : PCFPorTerm [] σ} :
      PCFPorStep f f' → PCFPorStep (.app f a) (.app f' a)
  -- Call-by-name `β`-reduction.
  | appBeta {σ τ : PCFType} (body : PCFPorTerm [σ] τ) (a : PCFPorTerm [] σ) :
      PCFPorStep (.app (.lam body) a) (substPor1 a body)
  -- Successor congruence.
  | succCong {e e' : PCFPorTerm [] .nat} :
      PCFPorStep e e' → PCFPorStep (.succ e) (.succ e')
  -- Predecessor congruence.
  | predCong {e e' : PCFPorTerm [] .nat} :
      PCFPorStep e e' → PCFPorStep (.pred e) (.pred e')
  -- `pred 0 ⟶ 0`.
  | predZero : PCFPorStep (.pred .zero) .zero
  -- `pred (succ v) ⟶ v`.
  | predSucc {v : PCFPorTerm [] .nat} :
      IsPorValue v → PCFPorStep (.pred (.succ v)) v
  -- Zero-test congruence.
  | isZeroCong {e e' : PCFPorTerm [] .nat} :
      PCFPorStep e e' → PCFPorStep (.isZero e) (.isZero e')
  -- `isZero 0 ⟶ tt`.
  | isZeroZero : PCFPorStep (.isZero .zero) .tt
  -- `isZero (succ v) ⟶ ff`.
  | isZeroSucc {v : PCFPorTerm [] .nat} :
      IsPorValue v → PCFPorStep (.isZero (.succ v)) .ff
  -- Conditional guard congruence.
  | ifCong {τ : PCFType} {c c' : PCFPorTerm [] .bool} {t e : PCFPorTerm [] τ} :
      PCFPorStep c c' → PCFPorStep (.ifThenElse c t e) (.ifThenElse c' t e)
  -- Conditional `tt` branch.
  | ifTrue {τ : PCFType} (t e : PCFPorTerm [] τ) :
      PCFPorStep (.ifThenElse .tt t e) t
  -- Conditional `ff` branch.
  | ifFalse {τ : PCFType} (t e : PCFPorTerm [] τ) :
      PCFPorStep (.ifThenElse .ff t e) e
  -- Fixed-point unfolding.
  | fixUnfold {τ : PCFType} (f : PCFPorTerm [] (τ ⇒ τ)) :
      PCFPorStep (.fix f) (.app f (.fix f))
  -- Parallel-OR left congruence.
  | porCongL {a a' b : PCFPorTerm [] .bool} :
      PCFPorStep a a' → PCFPorStep (.por a b) (.por a' b)
  -- Parallel-OR right congruence.
  | porCongR {a b b' : PCFPorTerm [] .bool} :
      PCFPorStep b b' → PCFPorStep (.por a b) (.por a b')
  -- Parallel-OR left short-circuit: `por tt b ⟶ tt` without evaluating `b`.
  | porTrueL (b : PCFPorTerm [] .bool) : PCFPorStep (.por .tt b) .tt
  -- Parallel-OR right short-circuit: `por a tt ⟶ tt` without evaluating `a`.
  | porTrueR (a : PCFPorTerm [] .bool) : PCFPorStep (.por a .tt) .tt
  -- Parallel-OR false case: `por ff ff ⟶ ff`.
  | porFalseFalse : PCFPorStep (.por .ff .ff) .ff

/-- Multi-step operational reduction `PCFPorRedStar` for `PCF + por`. -/
inductive PCFPorRedStar : {τ : PCFType} → PCFPorTerm [] τ → PCFPorTerm [] τ → Prop
  -- Reflexivity.
  | refl {τ : PCFType} (e : PCFPorTerm [] τ) : PCFPorRedStar e e
  -- Step prepending.
  | step {τ : PCFType} {e₁ e₂ e₃ : PCFPorTerm [] τ} :
      PCFPorStep e₁ e₂ → PCFPorRedStar e₂ e₃ → PCFPorRedStar e₁ e₃

/-- Transitivity of `PCFPorRedStar`. -/
theorem pcfPorRedStar_trans {τ : PCFType} {e₁ e₂ e₃ : PCFPorTerm [] τ}
    (h₁ : PCFPorRedStar e₁ e₂) (h₂ : PCFPorRedStar e₂ e₃) : PCFPorRedStar e₁ e₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Denotational semantics `denotePor` of `PCF + por` in the same Scott `ω`-CPO model,
interpreting `por` via `parallelOr`. -/
noncomputable def denotePor {Γ : List PCFType} {τ : PCFType} :
    PCFPorTerm Γ τ → ContFun (SemEnv Γ) (Sem τ)
  | .var v => lookupCont v
  | .lam body => ContFun.curry (denotePor body)
  | .app f a => ContFun.apply (denotePor f) (denotePor a)
  | .zero => ContFun.const (some 0)
  | .succ e => ContFun.comp (ContFun.flatStrict fun n => some (n + 1)) (denotePor e)
  | .pred e => ContFun.comp (ContFun.flatStrict fun n => some n.pred) (denotePor e)
  | .isZero e => ContFun.comp (ContFun.flatStrict fun n => some (n == 0)) (denotePor e)
  | .tt => ContFun.const (some true)
  | .ff => ContFun.const (some false)
  | .ifThenElse c t e => ContFun.cond (denotePor c) (denotePor t) (denotePor e)
  | .fix f => ContFun.comp kleeneFixFun (denotePor f)
  | .por a b =>
      ContFun.apply (ContFun.apply (ContFun.const parallelOr) (denotePor a)) (denotePor b)

/-- Closed denotation in `PCF + por`. -/
noncomputable def denotePorClosed {τ : PCFType} (e : PCFPorTerm [] τ) : Sem τ :=
  (denotePor e).toFun PUnit.unit

/-- `denotePor` agrees with `denote` on every embedded sequential PCF term. -/
theorem denotePor_embed {Γ : List PCFType} {τ : PCFType} (e : PCFTerm Γ τ) (ρ : SemEnv Γ) :
    (denotePor (embedPCF e)).toFun ρ = (denote e).toFun ρ := by
  induction e with
  | var _ => rfl
  | lam body ih => exact ContFun.ext fun d => ih (d, ρ)
  | app f a ihf iha =>
      change ((denotePor (embedPCF f)).toFun ρ).toFun ((denotePor (embedPCF a)).toFun ρ) =
        ((denote f).toFun ρ).toFun ((denote a).toFun ρ)
      rw [ihf ρ, iha ρ]
  | zero => rfl
  | succ e ih =>
      change ((denotePor (embedPCF e)).toFun ρ).bind _ = ((denote e).toFun ρ).bind _
      rw [ih ρ]
  | pred e ih =>
      change ((denotePor (embedPCF e)).toFun ρ).bind _ = ((denote e).toFun ρ).bind _
      rw [ih ρ]
  | isZero e ih =>
      change ((denotePor (embedPCF e)).toFun ρ).bind _ = ((denote e).toFun ρ).bind _
      rw [ih ρ]
  | tt => rfl
  | ff => rfl
  | ifThenElse c t e ihc iht ihe =>
      change semCond ((denotePor (embedPCF c)).toFun ρ)
          ((denotePor (embedPCF t)).toFun ρ) ((denotePor (embedPCF e)).toFun ρ) =
        semCond ((denote c).toFun ρ) ((denote t).toFun ρ) ((denote e).toFun ρ)
      rw [ihc ρ, iht ρ, ihe ρ]
  | fix f ih =>
      change kleeneFix ((denotePor (embedPCF f)).toFun ρ) = kleeneFix ((denote f).toFun ρ)
      rw [ih ρ]

/-- Semantic renaming lemma for `PCF + por`. -/
theorem denotePor_rename :
    ∀ {Γ Δ : List PCFType} {τ : PCFType} (r : Rename Γ Δ) (e : PCFPorTerm Γ τ) (ρ : SemEnv Δ),
      (denotePor (renamePor r e)).toFun ρ = (denotePor e).toFun (renameEnv r ρ)
  | _, _, _, r, .var v, ρ => (lookupEnv_renameEnv r ρ v).symm
  | _, _, _, r, .lam body, ρ => by
      apply ContFun.ext
      intro d
      change (denotePor (renamePor (liftRen r) body)).toFun (d, ρ) =
        (denotePor body).toFun (d, renameEnv r ρ)
      rw [denotePor_rename (liftRen r) body (d, ρ), renameEnv_liftRen]
  | _, _, _, r, .app f a, ρ => by
      change ((denotePor (renamePor r f)).toFun ρ).toFun ((denotePor (renamePor r a)).toFun ρ) =
        ((denotePor f).toFun (renameEnv r ρ)).toFun ((denotePor a).toFun (renameEnv r ρ))
      rw [denotePor_rename r f ρ, denotePor_rename r a ρ]
  | _, _, _, _, .zero, _ => rfl
  | _, _, _, r, .succ e, ρ => by
      change ((denotePor (renamePor r e)).toFun ρ).bind _ =
        ((denotePor e).toFun (renameEnv r ρ)).bind _
      rw [denotePor_rename r e ρ]
  | _, _, _, r, .pred e, ρ => by
      change ((denotePor (renamePor r e)).toFun ρ).bind _ =
        ((denotePor e).toFun (renameEnv r ρ)).bind _
      rw [denotePor_rename r e ρ]
  | _, _, _, r, .isZero e, ρ => by
      change ((denotePor (renamePor r e)).toFun ρ).bind _ =
        ((denotePor e).toFun (renameEnv r ρ)).bind _
      rw [denotePor_rename r e ρ]
  | _, _, _, _, .tt, _ => rfl
  | _, _, _, _, .ff, _ => rfl
  | _, _, _, r, .ifThenElse c t e, ρ => by
      change semCond ((denotePor (renamePor r c)).toFun ρ)
          ((denotePor (renamePor r t)).toFun ρ) ((denotePor (renamePor r e)).toFun ρ) =
        semCond ((denotePor c).toFun (renameEnv r ρ))
          ((denotePor t).toFun (renameEnv r ρ)) ((denotePor e).toFun (renameEnv r ρ))
      rw [denotePor_rename r c ρ, denotePor_rename r t ρ, denotePor_rename r e ρ]
  | _, _, _, r, .fix f, ρ => by
      change kleeneFix ((denotePor (renamePor r f)).toFun ρ) =
        kleeneFix ((denotePor f).toFun (renameEnv r ρ))
      rw [denotePor_rename r f ρ]
  | _, _, _, r, .por a b, ρ => by
      change porRaw ((denotePor (renamePor r a)).toFun ρ) ((denotePor (renamePor r b)).toFun ρ) =
        porRaw ((denotePor a).toFun (renameEnv r ρ)) ((denotePor b).toFun (renameEnv r ρ))
      rw [denotePor_rename r a ρ, denotePor_rename r b ρ]

/-- Evaluate a `PCF + por` substitution in a semantic environment. -/
noncomputable def substPorEnv {Δ : List PCFType} :
    ∀ {Γ : List PCFType}, PorSubst Γ Δ → SemEnv Δ → SemEnv Γ
  | [], _, _ => PUnit.unit
  | _ :: _, s, ρ => ((denotePor (s .here)).toFun ρ, substPorEnv (fun _ v => s (.there v)) ρ)

/-- Variable lookup in `substPorEnv`. -/
theorem lookupEnv_substPorEnv {Δ : List PCFType} {τ : PCFType} :
    ∀ {Γ : List PCFType} (s : PorSubst Γ Δ) (ρ : SemEnv Δ) (v : PCFVar Γ τ),
      lookupEnv v (substPorEnv s ρ) = (denotePor (s v)).toFun ρ
  | _ :: _, _, _, .here => rfl
  | _ :: _, s, ρ, .there v => lookupEnv_substPorEnv (fun _ w => s (.there w)) ρ v

/-- Lifting a `PCF + por` substitution corresponds semantically to extending the environment. -/
theorem substPorEnv_lift {Γ Δ : List PCFType} {σ : PCFType} (s : PorSubst Γ Δ)
    (d : Sem σ) (ρ : SemEnv Δ) :
    substPorEnv (liftPorSubst s) (d, ρ) = (d, substPorEnv s ρ) := by
  refine Prod.ext rfl ?_
  induction Γ with
  | nil => rfl
  | cons _ _ ih =>
      refine Prod.ext ?_ ?_
      · change (denotePor (renamePor (fun _ w => .there w) (s .here))).toFun (d, ρ) =
          (denotePor (s .here)).toFun ρ
        rw [denotePor_rename, renameEnv_there_self]
      · exact ih (fun _ v => s (.there v))

/-- Semantic substitution lemma for `PCF + por`. -/
theorem denotePor_subst :
    ∀ {Γ Δ : List PCFType} {τ : PCFType} (s : PorSubst Γ Δ) (e : PCFPorTerm Γ τ) (ρ : SemEnv Δ),
      (denotePor (substPor s e)).toFun ρ = (denotePor e).toFun (substPorEnv s ρ)
  | _, _, _, s, .var v, ρ => (lookupEnv_substPorEnv s ρ v).symm
  | _, _, _, s, .lam body, ρ => by
      apply ContFun.ext
      intro d
      change (denotePor (substPor (liftPorSubst s) body)).toFun (d, ρ) =
        (denotePor body).toFun (d, substPorEnv s ρ)
      rw [denotePor_subst (liftPorSubst s) body (d, ρ), substPorEnv_lift]
  | _, _, _, s, .app f a, ρ => by
      change ((denotePor (substPor s f)).toFun ρ).toFun ((denotePor (substPor s a)).toFun ρ) =
        ((denotePor f).toFun (substPorEnv s ρ)).toFun ((denotePor a).toFun (substPorEnv s ρ))
      rw [denotePor_subst s f ρ, denotePor_subst s a ρ]
  | _, _, _, _, .zero, _ => rfl
  | _, _, _, s, .succ e, ρ => by
      change ((denotePor (substPor s e)).toFun ρ).bind _ =
        ((denotePor e).toFun (substPorEnv s ρ)).bind _
      rw [denotePor_subst s e ρ]
  | _, _, _, s, .pred e, ρ => by
      change ((denotePor (substPor s e)).toFun ρ).bind _ =
        ((denotePor e).toFun (substPorEnv s ρ)).bind _
      rw [denotePor_subst s e ρ]
  | _, _, _, s, .isZero e, ρ => by
      change ((denotePor (substPor s e)).toFun ρ).bind _ =
        ((denotePor e).toFun (substPorEnv s ρ)).bind _
      rw [denotePor_subst s e ρ]
  | _, _, _, _, .tt, _ => rfl
  | _, _, _, _, .ff, _ => rfl
  | _, _, _, s, .ifThenElse c t e, ρ => by
      change semCond ((denotePor (substPor s c)).toFun ρ)
          ((denotePor (substPor s t)).toFun ρ) ((denotePor (substPor s e)).toFun ρ) =
        semCond ((denotePor c).toFun (substPorEnv s ρ))
          ((denotePor t).toFun (substPorEnv s ρ)) ((denotePor e).toFun (substPorEnv s ρ))
      rw [denotePor_subst s c ρ, denotePor_subst s t ρ, denotePor_subst s e ρ]
  | _, _, _, s, .fix f, ρ => by
      change kleeneFix ((denotePor (substPor s f)).toFun ρ) =
        kleeneFix ((denotePor f).toFun (substPorEnv s ρ))
      rw [denotePor_subst s f ρ]
  | _, _, _, s, .por a b, ρ => by
      change porRaw ((denotePor (substPor s a)).toFun ρ) ((denotePor (substPor s b)).toFun ρ) =
        porRaw ((denotePor a).toFun (substPorEnv s ρ)) ((denotePor b).toFun (substPorEnv s ρ))
      rw [denotePor_subst s a ρ, denotePor_subst s b ρ]

/-- Canonical forms for `.nat` values in `PCF + por`. -/
theorem por_nat_value_denote :
    ∀ {v : PCFPorTerm [] .nat}, IsPorValue v → ∃ n : Nat, denotePorClosed v = some n
  | .zero, .zero => ⟨0, rfl⟩
  | .succ v, .succ hv =>
      let ⟨n, hn⟩ := por_nat_value_denote hv
      ⟨n + 1, by
        change (denotePorClosed v).bind (fun k => some (k + 1)) = some (n + 1)
        rw [hn]; rfl⟩

/-- Single-step denotational soundness of `PCFPorStep`. -/
theorem denotePor_soundness_step {τ : PCFType} :
    ∀ {e e' : PCFPorTerm [] τ}, PCFPorStep e e' → denotePorClosed e = denotePorClosed e'
  | _, _, .appL (f := f) (f' := f') (a := a) h => by
      change (denotePorClosed f).toFun (denotePorClosed a) =
        (denotePorClosed f').toFun (denotePorClosed a)
      rw [denotePor_soundness_step h]
  | _, _, .appBeta body a => by
      change (denotePor body).toFun (denotePorClosed a, PUnit.unit) =
        (denotePor (substPor1 a body)).toFun PUnit.unit
      unfold substPor1
      rw [denotePor_subst]
      rfl
  | _, _, .succCong (e := e) (e' := e') h => by
      change (denotePorClosed e).bind (fun k => some (k + 1)) =
        (denotePorClosed e').bind (fun k => some (k + 1))
      rw [denotePor_soundness_step h]
  | _, _, .predCong (e := e) (e' := e') h => by
      change (denotePorClosed e).bind (fun k => some k.pred) =
        (denotePorClosed e').bind (fun k => some k.pred)
      rw [denotePor_soundness_step h]
  | _, _, .predZero => rfl
  | _, _, .predSucc (v := v) hv => by
      rcases por_nat_value_denote hv with ⟨n, hn⟩
      change ((denotePorClosed v).bind fun k => some (k + 1)).bind
          (fun k => some k.pred) = denotePorClosed v
      rw [hn]; rfl
  | _, _, .isZeroCong (e := e) (e' := e') h => by
      change (denotePorClosed e).bind (fun k => some (k == 0)) =
        (denotePorClosed e').bind (fun k => some (k == 0))
      rw [denotePor_soundness_step h]
  | _, _, .isZeroZero => rfl
  | _, _, .isZeroSucc (v := v) hv => by
      rcases por_nat_value_denote hv with ⟨n, hn⟩
      change ((denotePorClosed v).bind fun k => some (k + 1)).bind
          (fun k => some (k == 0)) = some false
      rw [hn]; rfl
  | _, _, .ifCong (c := c) (c' := c') (t := t) (e := e) h => by
      change semCond (denotePorClosed c) (denotePorClosed t) (denotePorClosed e) =
        semCond (denotePorClosed c') (denotePorClosed t) (denotePorClosed e)
      rw [denotePor_soundness_step h]
  | _, _, .ifTrue _ _ => rfl
  | _, _, .ifFalse _ _ => rfl
  | _, _, .fixUnfold f => (kleeneFix_unfold (denotePorClosed f)).symm
  | _, _, .porCongL (a := a) (a' := a') (b := b) h => by
      change porRaw (denotePorClosed a) (denotePorClosed b) =
        porRaw (denotePorClosed a') (denotePorClosed b)
      rw [denotePor_soundness_step h]
  | _, _, .porCongR (a := a) (b := b) (b' := b') h => by
      change porRaw (denotePorClosed a) (denotePorClosed b) =
        porRaw (denotePorClosed a) (denotePorClosed b')
      rw [denotePor_soundness_step h]
  | _, _, .porTrueL _ => rfl
  | _, _, .porTrueR a => by
      change porRaw (denotePorClosed a) (some true) = some true
      cases denotePorClosed a with
      | none => rfl
      | some b => cases b <;> rfl
  | _, _, .porFalseFalse => rfl

/-- Multi-step denotational soundness of `PCF + por`. -/
theorem denotePor_soundness {τ : PCFType} {e e' : PCFPorTerm [] τ}
    (h : PCFPorRedStar e e') : denotePorClosed e = denotePorClosed e' := by
  induction h with
  | refl => rfl
  | step hs _ ih => exact (denotePor_soundness_step hs).trans ih

/-- Closed `PCF + por` term implementing `parallelOr`: `λ x. λ y. por x y`. -/
def porComb : PCFPorTerm [] (.bool ⇒ .bool ⇒ .bool) :=
  .lam (.lam (.por (.var (.there .here)) (.var .here)))

/-- Substituting after renaming cancels whenever `s (r v) = var v` pointwise. -/
theorem substPor_renamePor_id :
    ∀ {Γ Δ : List PCFType} {τ : PCFType} (t : PCFPorTerm Γ τ)
      (r : Rename Γ Δ) (s : PorSubst Δ Γ),
      (∀ ⦃σ⦄ (v : PCFVar Γ σ), s (r v) = .var v) →
      substPor s (renamePor r t) = t
  | _, _, _, .var v, _, _, h => h v
  | _, _, _, .lam body, r, s, h => by
      change PCFPorTerm.lam (substPor (liftPorSubst s) (renamePor (liftRen r) body)) =
        PCFPorTerm.lam body
      refine congrArg PCFPorTerm.lam (substPor_renamePor_id body (liftRen r) (liftPorSubst s) ?_)
      intro _ v
      cases v with
      | here => rfl
      | there v =>
          change renamePor (fun _ w => .there w) (s (r v)) = .var (.there v)
          rw [h v]
          rfl
  | _, _, _, .app f a, r, s, h => by
      simp only [renamePor, substPor]
      rw [substPor_renamePor_id f r s h, substPor_renamePor_id a r s h]
  | _, _, _, .zero, _, _, _ => rfl
  | _, _, _, .succ e, r, s, h => congrArg PCFPorTerm.succ (substPor_renamePor_id e r s h)
  | _, _, _, .pred e, r, s, h => congrArg PCFPorTerm.pred (substPor_renamePor_id e r s h)
  | _, _, _, .isZero e, r, s, h => congrArg PCFPorTerm.isZero (substPor_renamePor_id e r s h)
  | _, _, _, .tt, _, _, _ => rfl
  | _, _, _, .ff, _, _, _ => rfl
  | _, _, _, .ifThenElse c t e, r, s, h => by
      simp only [renamePor, substPor]
      rw [substPor_renamePor_id c r s h, substPor_renamePor_id t r s h,
        substPor_renamePor_id e r s h]
  | _, _, _, .fix f, r, s, h => congrArg PCFPorTerm.fix (substPor_renamePor_id f r s h)
  | _, _, _, .por a b, r, s, h => by
      simp only [renamePor, substPor]
      rw [substPor_renamePor_id a r s h, substPor_renamePor_id b r s h]

/-- Substituting into a weakened closed `PCF + por` term recovers the original term. -/
theorem substPor1_weaken_closed {σ τ : PCFType}
    (b : PCFPorTerm [] σ) (a : PCFPorTerm [] τ) :
    substPor1 b (renamePor (fun _ w => .there w) a) = a :=
  substPor_renamePor_id a (fun _ w => .there w) (consPorSubst b idPorSubst)
    (fun _ v => nomatch v)

/-- Multi-step reduction of `porComb` applied to two closed boolean expressions `a` and `b`. -/
theorem porComb_beta (a b : PCFPorTerm [] .bool) :
    PCFPorRedStar (.app (.app porComb a) b) (.por a b) := by
  refine .step (.appL (.appBeta _ a)) ?_
  refine .step (.appBeta _ b) ?_
  change PCFPorRedStar (.por (substPor1 b (renamePor (fun _ w => .there w) a)) b) (.por a b)
  rw [substPor1_weaken_closed]
  exact .refl _

/-- Multi-step congruence of `PCFPorRedStar` in the condition of `ifThenElse`. -/
theorem pcfPorRedStar_ifCong {τ : PCFType} {c c' : PCFPorTerm [] .bool}
    {t e : PCFPorTerm [] τ} (h : PCFPorRedStar c c') :
    PCFPorRedStar (.ifThenElse c t e) (.ifThenElse c' t e) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.ifCong hs) ih

/-- In `PCF + por`, applying `embedPCF (porTester .tt)` to `porComb` reduces operationally to `.tt`. -/
theorem por_testerTrue_reduces_to_tt :
    PCFPorRedStar (.app (embedPCF testerTrue) porComb) .tt := by
  refine .step (.appBeta _ porComb) ?_
  have h1 : PCFPorRedStar
      (.app (.app porComb .tt) (embedPCF (omegaTerm [] .bool))) .tt :=
    pcfPorRedStar_trans (porComb_beta .tt _) (.step (.porTrueL _) (.refl _))
  have h2 : PCFPorRedStar
      (.app (.app porComb (embedPCF (omegaTerm [] .bool))) .tt) .tt :=
    pcfPorRedStar_trans (porComb_beta _ .tt) (.step (.porTrueR _) (.refl _))
  have h3 : PCFPorRedStar (.app (.app porComb .ff) .ff) .ff :=
    pcfPorRedStar_trans (porComb_beta .ff .ff) (.step .porFalseFalse (.refl _))
  refine pcfPorRedStar_trans (pcfPorRedStar_ifCong h1) (.step (.ifTrue _ _) ?_)
  refine pcfPorRedStar_trans (pcfPorRedStar_ifCong h2) (.step (.ifTrue _ _) ?_)
  exact pcfPorRedStar_trans (pcfPorRedStar_ifCong h3) (.step (.ifFalse _ _) (.refl _))

/-- In `PCF + por`, applying `embedPCF (porTester .ff)` to `porComb` reduces operationally to `.ff`. -/
theorem por_testerFalse_reduces_to_ff :
    PCFPorRedStar (.app (embedPCF testerFalse) porComb) .ff := by
  refine .step (.appBeta _ porComb) ?_
  have h1 : PCFPorRedStar
      (.app (.app porComb .tt) (embedPCF (omegaTerm [] .bool))) .tt :=
    pcfPorRedStar_trans (porComb_beta .tt _) (.step (.porTrueL _) (.refl _))
  have h2 : PCFPorRedStar
      (.app (.app porComb (embedPCF (omegaTerm [] .bool))) .tt) .tt :=
    pcfPorRedStar_trans (porComb_beta _ .tt) (.step (.porTrueR _) (.refl _))
  have h3 : PCFPorRedStar (.app (.app porComb .ff) .ff) .ff :=
    pcfPorRedStar_trans (porComb_beta .ff .ff) (.step .porFalseFalse (.refl _))
  refine pcfPorRedStar_trans (pcfPorRedStar_ifCong h1) (.step (.ifTrue _ _) ?_)
  refine pcfPorRedStar_trans (pcfPorRedStar_ifCong h2) (.step (.ifTrue _ _) ?_)
  exact pcfPorRedStar_trans (pcfPorRedStar_ifCong h3) (.step (.ifFalse _ _) (.refl _))

/-- Operational contextual equivalence in `PCF + por` over boolean contexts (specialized to
closed testing contexts `PCFPorTerm [] τ → PCFPorTerm [] .bool` built from `PCFPorContext`). -/
inductive PCFPorContext (Γ₀ : List PCFType) (τ₀ : PCFType) : List PCFType → PCFType → Type
  -- Context hole.
  | hole : PCFPorContext Γ₀ τ₀ Γ₀ τ₀
  -- Closed term application context `C [ ] arg`.
  | app {Γ : List PCFType} {σ τ : PCFType} :
      PCFPorContext Γ₀ τ₀ Γ (σ ⇒ τ) → PCFPorTerm Γ σ → PCFPorContext Γ₀ τ₀ Γ τ

/-- Plug a `PCF + por` term into a `PCFPorContext`. -/
def plugPor {Γ₀ : List PCFType} {τ₀ : PCFType} {Γ : List PCFType} {τ : PCFType} :
    PCFPorContext Γ₀ τ₀ Γ τ → PCFPorTerm Γ₀ τ₀ → PCFPorTerm Γ τ
  | .hole, e => e
  | .app C a, e => .app (plugPor C e) a

/-- Contextual equivalence in `PCF + por` on closed `.bool` observations. -/
def PorContextEquiv {τ : PCFType} (e₁ e₂ : PCFPorTerm [] τ) : Prop :=
  ∀ (C : PCFPorContext [] τ [] .bool) (b : Bool),
    PCFPorRedStar (plugPor C e₁) (embedPCF (boolTerm b)) ↔
    PCFPorRedStar (plugPor C e₂) (embedPCF (boolTerm b))

/-- **Sharpness Theorem (Plotkin 1977):** extending PCF with primitive `por` immediately
separates `testerTrue` and `testerFalse` operationally via the 1-step application context
`□ porComb`. -/
theorem plotkin77_por_separates_testers :
    ¬ PorContextEquiv (embedPCF testerTrue) (embedPCF testerFalse) := by
  intro heq
  let C : PCFPorContext [] TesterType [] .bool := .app .hole porComb
  have hFalseToTrue : PCFPorRedStar (.app (embedPCF testerFalse) porComb) .tt :=
    (heq C true).1 por_testerTrue_reduces_to_tt
  have hd1 := denotePor_soundness por_testerFalse_reduces_to_ff
  have hd2 := denotePor_soundness hFalseToTrue
  rw [hd1] at hd2
  cases hd2

/-! ## Section 5: Computable Stepper & Kernel-Verified Operational Reduction Traces -/

/-- Structurally recursive helper for `pcfStepFun` over arbitrary contexts `Γ` with proof `Γ = []`,
enabling definitional kernel reduction (`rfl`) on concrete closed PCF terms. -/
def pcfStepFunAux {Γ : List PCFType} {τ : PCFType} :
    PCFTerm Γ τ → (h : Γ = []) → Option (PCFTerm [] τ)
  | .var v, h => nomatch (h ▸ v)
  | .lam _, _ => none
  | .zero, _ => none
  | .tt, _ => none
  | .ff, _ => none
  | .succ e, h => (pcfStepFunAux e h).map PCFTerm.succ
  | .pred e, h =>
      match pcfStepFunAux e h with
      | some e' => some (.pred e')
      | none =>
          match h ▸ e with
          | .zero => some .zero
          | .succ v => some v
          | _ => none
  | .isZero e, h =>
      match pcfStepFunAux e h with
      | some e' => some (.isZero e')
      | none =>
          match h ▸ e with
          | .zero => some .tt
          | .succ _ => some .ff
          | _ => none
  | .ifThenElse c t e, h =>
      match pcfStepFunAux c h with
      | some c' => some (.ifThenElse c' (h ▸ t) (h ▸ e))
      | none =>
          match h ▸ c with
          | .tt => some (h ▸ t)
          | .ff => some (h ▸ e)
          | _ => none
  | .app f a, h =>
      match pcfStepFunAux f h with
      | some f' => some (.app f' (h ▸ a))
      | none =>
          match h ▸ f with
          | .lam body => some (subst1 (h ▸ a) body)
          | _ => none
  | .fix f, h => some (.app (h ▸ f) (.fix (h ▸ f)))

/-- Computable single-step call-by-name PCF evaluator `pcfStepFun`. -/
def pcfStepFun {τ : PCFType} (e : PCFTerm [] τ) : Option (PCFTerm [] τ) :=
  pcfStepFunAux e rfl

/-- Any closed term on which `pcfStepFunAux e h` returns `none` is a canonical value `IsValue`. -/
theorem pcfStepFunAux_none_isValue :
    ∀ {Γ : List PCFType} {τ : PCFType} (e : PCFTerm Γ τ) (h : Γ = []),
      pcfStepFunAux e h = none → IsValue (h ▸ e)
  | _, _, .var v, rfl, _ => nomatch v
  | _, _, .lam body, rfl, _ => .lam body
  | _, _, .zero, rfl, _ => .zero
  | _, _, .tt, rfl, _ => .tt
  | _, _, .ff, rfl, _ => .ff
  | _, _, .succ e, rfl, hn => by
      simp only [pcfStepFunAux] at hn
      cases hs : pcfStepFunAux e rfl with
      | none => exact .succ (pcfStepFunAux_none_isValue e rfl hs)
      | some _ => rw [hs] at hn; cases hn
  | _, _, .pred e, rfl, hn => by
      simp only [pcfStepFunAux] at hn
      cases hs : pcfStepFunAux e rfl with
      | some _ => rw [hs] at hn; cases hn
      | none =>
          have hv := pcfStepFunAux_none_isValue e rfl hs
          rw [hs] at hn
          cases hv with
          | zero => cases hn
          | succ _ => cases hn
  | _, _, .isZero e, rfl, hn => by
      simp only [pcfStepFunAux] at hn
      cases hs : pcfStepFunAux e rfl with
      | some _ => rw [hs] at hn; cases hn
      | none =>
          have hv := pcfStepFunAux_none_isValue e rfl hs
          rw [hs] at hn
          cases hv with
          | zero => cases hn
          | succ _ => cases hn
  | _, _, .ifThenElse c _ _, rfl, hn => by
      simp only [pcfStepFunAux] at hn
      cases hs : pcfStepFunAux c rfl with
      | some _ => rw [hs] at hn; cases hn
      | none =>
          have hv := pcfStepFunAux_none_isValue c rfl hs
          rw [hs] at hn
          cases hv with
          | tt => cases hn
          | ff => cases hn
  | _, _, .app f _, rfl, hn => by
      simp only [pcfStepFunAux] at hn
      cases hs : pcfStepFunAux f rfl with
      | some _ => rw [hs] at hn; cases hn
      | none =>
          have hv := pcfStepFunAux_none_isValue f rfl hs
          rw [hs] at hn
          cases hv with
          | lam _ => cases hn
  | _, _, .fix _, rfl, hn => by
      simp only [pcfStepFunAux] at hn
      cases hn

/-- Soundness of `pcfStepFunAux` with respect to `PCFStep`. -/
theorem pcfStepFunAux_sound :
    ∀ {Γ : List PCFType} {τ : PCFType} (e : PCFTerm Γ τ) (h : Γ = []) (e' : PCFTerm [] τ),
      pcfStepFunAux e h = some e' → PCFStep (h ▸ e) e'
  | _, _, .var v, rfl, _, _ => nomatch v
  | _, _, .lam _, rfl, _, hs => by simp only [pcfStepFunAux] at hs; cases hs
  | _, _, .zero, rfl, _, hs => by simp only [pcfStepFunAux] at hs; cases hs
  | _, _, .tt, rfl, _, hs => by simp only [pcfStepFunAux] at hs; cases hs
  | _, _, .ff, rfl, _, hs => by simp only [pcfStepFunAux] at hs; cases hs
  | _, _, .succ e, rfl, _, hs => by
      simp only [pcfStepFunAux] at hs
      cases hsub : pcfStepFunAux e rfl with
      | none => rw [hsub] at hs; cases hs
      | some e'' =>
          rw [hsub] at hs
          cases Option.some.inj hs
          exact .succCong (pcfStepFunAux_sound e rfl e'' hsub)
  | _, _, .pred e, rfl, _, hs => by
      simp only [pcfStepFunAux] at hs
      cases hsub : pcfStepFunAux e rfl with
      | some e'' =>
          rw [hsub] at hs
          cases Option.some.inj hs
          exact .predCong (pcfStepFunAux_sound e rfl e'' hsub)
      | none =>
          have hv := pcfStepFunAux_none_isValue e rfl hsub
          rw [hsub] at hs
          cases hv with
          | zero => cases Option.some.inj hs; exact .predZero
          | succ hv' => cases Option.some.inj hs; exact .predSucc hv'
  | _, _, .isZero e, rfl, _, hs => by
      simp only [pcfStepFunAux] at hs
      cases hsub : pcfStepFunAux e rfl with
      | some e'' =>
          rw [hsub] at hs
          cases Option.some.inj hs
          exact .isZeroCong (pcfStepFunAux_sound e rfl e'' hsub)
      | none =>
          have hv := pcfStepFunAux_none_isValue e rfl hsub
          rw [hsub] at hs
          cases hv with
          | zero => cases Option.some.inj hs; exact .isZeroZero
          | succ hv' => cases Option.some.inj hs; exact .isZeroSucc hv'
  | _, _, .ifThenElse c t e, rfl, _, hs => by
      simp only [pcfStepFunAux] at hs
      cases hsub : pcfStepFunAux c rfl with
      | some c'' =>
          rw [hsub] at hs
          cases Option.some.inj hs
          exact .ifCong (pcfStepFunAux_sound c rfl c'' hsub)
      | none =>
          have hv := pcfStepFunAux_none_isValue c rfl hsub
          rw [hsub] at hs
          cases hv with
          | tt => cases Option.some.inj hs; exact .ifTrue t e
          | ff => cases Option.some.inj hs; exact .ifFalse t e
  | _, _, .app f a, rfl, _, hs => by
      simp only [pcfStepFunAux] at hs
      cases hsub : pcfStepFunAux f rfl with
      | some f'' =>
          rw [hsub] at hs
          cases Option.some.inj hs
          exact .appL (pcfStepFunAux_sound f rfl f'' hsub)
      | none =>
          have hv := pcfStepFunAux_none_isValue f rfl hsub
          rw [hsub] at hs
          cases hv with
          | lam body => cases Option.some.inj hs; exact .appBeta body a
  | _, _, .fix f, rfl, _, hs => by
      simp only [pcfStepFunAux] at hs
      cases Option.some.inj hs
      exact .fixUnfold f

/-- Soundness of the computable stepper `pcfStepFun` with respect to `PCFStep`. -/
theorem pcfStepFun_sound {τ : PCFType} {e e' : PCFTerm [] τ}
    (h : pcfStepFun e = some e') : PCFStep e e' :=
  pcfStepFunAux_sound e rfl e' h

/-- Bounded computable multi-step PCF evaluator taking at most `fuel` small steps. -/
def pcfEvalN {τ : PCFType} : Nat → PCFTerm [] τ → PCFTerm [] τ
  | 0, e => e
  | k + 1, e =>
      match pcfStepFun e with
      | none => e
      | some e' => pcfEvalN k e'

/-- Soundness of `pcfEvalN`: every concrete trace computed by `pcfEvalN k e` certifies a valid
`PCFRedStar` derivation. -/
theorem pcfEvalN_sound {τ : PCFType} :
    ∀ (k : Nat) (e : PCFTerm [] τ), PCFRedStar e (pcfEvalN k e)
  | 0, e => .refl e
  | k + 1, e => by
      unfold pcfEvalN
      cases hs : pcfStepFun e with
      | none => exact .refl e
      | some e' => exact .step (pcfStepFun_sound hs) (pcfEvalN_sound k e')

/-- Certify `PCFRedStar e target` from a concrete `rfl`-verifiable `pcfEvalN k e = target`. -/
theorem pcfRedStar_of_evalN {τ : PCFType} {e target : PCFTerm [] τ} (k : Nat)
    (h : pcfEvalN k e = target) : PCFRedStar e target :=
  h ▸ pcfEvalN_sound k e

/-- Recursive PCF addition: `fix (λ add. λ x. λ y. if isZero x then y else succ (add (pred x) y))`. -/
def pcfAdd : PCFTerm [] (.nat ⇒ .nat ⇒ .nat) :=
  .fix <| .lam <| .lam <| .lam <|
    .ifThenElse (.isZero (.var (.there .here)))
      (.var .here)
      (.succ (.app (.app (.var (.there (.there .here))) (.pred (.var (.there .here)))) (.var .here)))

/-- Recursive PCF multiplication using `pcfAdd`:
`fix (λ mul. λ x. λ y. if isZero x then 0 else add y (mul (pred x) y))`. -/
def pcfMul : PCFTerm [] (.nat ⇒ .nat ⇒ .nat) :=
  .fix <| .lam <| .lam <| .lam <|
    .ifThenElse (.isZero (.var (.there .here)))
      .zero
      (.app (.app (weaken (weaken (weaken pcfAdd))) (.var .here))
        (.app (.app (.var (.there (.there .here))) (.pred (.var (.there .here)))) (.var .here)))

/-- Recursive PCF factorial using `pcfMul`:
`fix (λ fact. λ n. if isZero n then 1 else mul n (fact (pred n)))`. -/
def pcfFact : PCFTerm [] (.nat ⇒ .nat) :=
  .fix <| .lam <| .lam <|
    .ifThenElse (.isZero (.var .here))
      (numeral 1)
      (.app (.app (weaken (weaken pcfMul)) (.var .here))
        (.app (.var (.there .here)) (.pred (.var .here))))

/-- Left-sequential boolean OR in PCF: `λ x. λ y. if x then tt else y`. -/
def seqOrL : PCFTerm [] (.bool ⇒ .bool ⇒ .bool) :=
  .lam (.lam (.ifThenElse (.var (.there .here)) .tt (.var .here)))

/-- Right-sequential boolean OR in PCF: `λ x. λ y. if y then tt else x`. -/
def seqOrR : PCFTerm [] (.bool ⇒ .bool ⇒ .bool) :=
  .lam (.lam (.ifThenElse (.var .here) .tt (.var (.there .here))))

/-- Constant-true binary boolean function in PCF: `λ x. λ y. tt`. -/
def constTrue2 : PCFTerm [] (.bool ⇒ .bool ⇒ .bool) :=
  .lam (.lam .tt)

/-- Kernel-verified operational trace: `pcfAdd 2 3 ⟶* 5`. -/
theorem pcfAdd_2_3_reduces_to_5 :
    PCFRedStar (.app (.app pcfAdd (numeral 2)) (numeral 3)) (numeral 5) :=
  pcfRedStar_of_evalN 40 rfl

/-- Kernel-verified denotational value of `pcfAdd 2 3`: equals `some 5`. -/
theorem pcfAdd_2_3_denote :
    denoteClosed (.app (.app pcfAdd (numeral 2)) (numeral 3)) = some 5 :=
  plotkin77_soundness_nat pcfAdd_2_3_reduces_to_5

/-- Kernel-verified operational trace: `pcfMul 2 3 ⟶* 6`. -/
theorem pcfMul_2_3_reduces_to_6 :
    PCFRedStar (.app (.app pcfMul (numeral 2)) (numeral 3)) (numeral 6) :=
  pcfRedStar_of_evalN 120 rfl

/-- Kernel-verified operational trace: `pcfMul 1 1 ⟶* 1`. -/
theorem pcfMul_1_1_reduces_to_1 :
    PCFRedStar (.app (.app pcfMul (numeral 1)) (numeral 1)) (numeral 1) :=
  pcfRedStar_of_evalN 40 rfl

/-- Kernel-verified operational trace: `pcfMul 2 1 ⟶* 2`. -/
theorem pcfMul_2_1_reduces_to_2 :
    PCFRedStar (.app (.app pcfMul (numeral 2)) (numeral 1)) (numeral 2) :=
  pcfRedStar_of_evalN 80 rfl

/-- Kernel-verified operational trace: `pcfMul 3 2 ⟶* 6`. -/
theorem pcfMul_3_2_reduces_to_6 :
    PCFRedStar (.app (.app pcfMul (numeral 3)) (numeral 2)) (numeral 6) :=
  pcfRedStar_of_evalN 120 rfl

/-- Kernel-verified operational trace: `pcfFact 0 ⟶* 1`. -/
theorem pcfFact_0_reduces_to_1 :
    PCFRedStar (.app pcfFact (numeral 0)) (numeral 1) :=
  pcfRedStar_of_evalN 5 rfl

/-- Kernel-verified 5-step unfolding: `pcfFact 1 ⟶* pcfMul 1 (pcfFact (pred 1))`. -/
theorem pcfFact_1_unfolds :
    PCFRedStar (.app pcfFact (numeral 1))
      (.app (.app pcfMul (numeral 1)) (.app pcfFact (.pred (numeral 1)))) :=
  pcfRedStar_of_evalN 5 rfl

/-- Kernel-verified 5-step unfolding: `pcfFact 2 ⟶* pcfMul 2 (pcfFact (pred 2))`. -/
theorem pcfFact_2_unfolds :
    PCFRedStar (.app pcfFact (numeral 2))
      (.app (.app pcfMul (numeral 2)) (.app pcfFact (.pred (numeral 2)))) :=
  pcfRedStar_of_evalN 5 rfl

/-- Kernel-verified 5-step unfolding: `pcfFact 3 ⟶* pcfMul 3 (pcfFact (pred 3))`. -/
theorem pcfFact_3_unfolds :
    PCFRedStar (.app pcfFact (numeral 3))
      (.app (.app pcfMul (numeral 3)) (.app pcfFact (.pred (numeral 3)))) :=
  pcfRedStar_of_evalN 5 rfl

/-- Denotational step for `pcfFact (n + 1)` given unfolding, predecessor value, and product. -/
theorem pcfFact_denote_step {n a b : Nat}
    (hunf : PCFRedStar (.app pcfFact (numeral (n + 1)))
      (.app (.app pcfMul (numeral (n + 1))) (.app pcfFact (.pred (numeral (n + 1))))))
    (hprev : denoteClosed (.app pcfFact (numeral n)) = some a)
    (hmul : PCFRedStar (.app (.app pcfMul (numeral (n + 1))) (numeral a)) (numeral b)) :
    denoteClosed (.app pcfFact (numeral (n + 1))) = some b := by
  have h1 := plotkin77_soundness hunf
  have hpred : denoteClosed (.pred (numeral (n + 1))) = denoteClosed (numeral n) :=
    plotkin77_soundness (pcfRedStar_single (.predSucc (isValue_numeral n)))
  have hprev' : denoteClosed (.app pcfFact (numeral n)) = denoteClosed (numeral a) :=
    hprev.trans (denoteClosed_numeral a).symm
  rw [h1]
  change ((denoteClosed pcfMul).toFun (denoteClosed (numeral (n + 1)))).toFun
      ((denoteClosed pcfFact).toFun (denoteClosed (.pred (numeral (n + 1))))) = some b
  rw [hpred]
  change ((denoteClosed pcfMul).toFun (denoteClosed (numeral (n + 1)))).toFun
      (denoteClosed (.app pcfFact (numeral n))) = some b
  rw [hprev']
  exact plotkin77_soundness_nat hmul

/-- Denotational value of `pcfFact 1`: equals `some 1`. -/
theorem pcfFact_1_denote : denoteClosed (.app pcfFact (numeral 1)) = some 1 :=
  pcfFact_denote_step pcfFact_1_unfolds (plotkin77_soundness_nat pcfFact_0_reduces_to_1)
    pcfMul_1_1_reduces_to_1

/-- Denotational value of `pcfFact 2`: equals `some 2`. -/
theorem pcfFact_2_denote : denoteClosed (.app pcfFact (numeral 2)) = some 2 :=
  pcfFact_denote_step pcfFact_2_unfolds pcfFact_1_denote pcfMul_2_1_reduces_to_2

/-- Operational trace `pcfFact 2 ⟶* 2`, certified via Computational Adequacy. -/
theorem pcfFact_2_reduces_to_2 :
    PCFRedStar (.app pcfFact (numeral 2)) (numeral 2) :=
  (plotkin77_computational_adequacy_nat _ 2).1 pcfFact_2_denote

/-- Denotational value of `pcfFact 3`: equals `some 6`. -/
theorem pcfFact_3_denote : denoteClosed (.app pcfFact (numeral 3)) = some 6 :=
  pcfFact_denote_step pcfFact_3_unfolds pcfFact_2_denote pcfMul_3_2_reduces_to_6

/-- Operational trace `pcfFact 3 ⟶* 6`, deduced from `pcfFact_3_denote` via Computational
Adequacy (`plotkin77_computational_adequacy_nat`). -/
theorem pcfFact_3_reduces_to_6 :
    PCFRedStar (.app pcfFact (numeral 3)) (numeral 6) :=
  (plotkin77_computational_adequacy_nat _ 6).1 pcfFact_3_denote

/-- Kernel-verified trace: left-sequential OR short-circuits `seqOrL tt Ω ⟶* tt`. -/
theorem seqOrL_tt_omega_reduces_to_tt :
    PCFRedStar (.app (.app seqOrL .tt) (omegaTerm [] .bool)) .tt :=
  pcfRedStar_of_evalN 5 rfl

/-- Kernel-verified trace: right-sequential OR short-circuits `seqOrR Ω tt ⟶* tt`. -/
theorem seqOrR_omega_tt_reduces_to_tt :
    PCFRedStar (.app (.app seqOrR (omegaTerm [] .bool)) .tt) .tt :=
  pcfRedStar_of_evalN 5 rfl

/-- Kernel-verified trace: `seqOrL ff ff ⟶* ff`. -/
theorem seqOrL_ff_ff_reduces_to_ff :
    PCFRedStar (.app (.app seqOrL .ff) .ff) .ff :=
  pcfRedStar_of_evalN 5 rfl

/-- Kernel-verified trace: `testerTrue constTrue2` passes the first two probes and reaches `Ω`. -/
theorem testerTrue_constTrue2_reduces_to_omega :
    PCFRedStar (.app testerTrue constTrue2) (omegaTerm [] .bool) :=
  pcfRedStar_of_evalN 20 rfl

/-- Kernel-verified trace: `testerFalse constTrue2` also reaches `Ω`, agreeing operationally with
`testerTrue constTrue2`. -/
theorem testerFalse_constTrue2_reduces_to_omega :
    PCFRedStar (.app testerFalse constTrue2) (omegaTerm [] .bool) :=
  pcfRedStar_of_evalN 20 rfl

end PNP.Plotkin77ParallelOrFullAbstractionTheorem
