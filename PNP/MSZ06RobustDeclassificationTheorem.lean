/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VolpanoSmith97TSNINoninterferenceCore
import Mathlib.Data.List.Destutter
import Mathlib.Order.Lattice

/-!
# Robust Declassification, Product-Lattice Soundness, & Information-Flow Deductions

This module formalizes and proves the full robust-declassification and quantitative
information-flow suite:

1. **`IMP` Syntax, Coincidence, Big-Step Semantics, & Escape Hatches (`Section 1`):**
   Natural-number IMP stores (`State := Nat → Nat`), arithmetic/Boolean expressions (`AExp`,
   `BExp`) with syntactic occurrence predicates and coincidence theorems, deterministic `BigStep`
   evaluation, and annotated commands (`DeclassCmd`) with syntactic escape hatches.
2. **Discharge of `RobustDeclassificationWanted.lean` (`L183–L190`, `Section 2`):**
   Implements `Command L`, `ofAttack`, `AttackAtLevel`, `readLevel`, `writeLevel`, `FairAttack`,
   `Context L n`, `fill`, labelled small-step semantics `Step` and `Execution`, `HighStutterEquiv`,
   `WeakIndistinguishable`, `StrongIndistinguishable`, and discharges `robustDeclassification`.
3. **Myers–Sabelfeld–Zdancewic '06 (`doi:10.3233/JCS-2006-14203`) Product-Lattice Soundness &
   Zdancewic–Myers '01 (`doi:10.1109/CSFW.2001.930133`) Laundering Separations (`Section 3`):**
   Formalizes the product-lattice `C × I` type system (`CmdTyped`, `ContextTyped`) forbidding
   untrusted `hole` influence and secret control flow over declassification (`pc join D(l) <= I`),
   proving `robust_of_typed` together with explicit `FairAttack` laundering counterexamples
   showing that expression laundering, control-flow laundering, and secret-branch holes break
   robustness even when single-attack runs are strongly indistinguishable.
4. **Information-Flow Deductions (`Section 4`):**
   Establishes Sabelfeld–Myers '03/`DelimitedRelease` (`doi:10.1109/JSAC.2002.806121`),
   Askarov–Sabelfeld '07 gradual release `AttackerKnowledge` (`doi:10.1109/SP.2007.22`),
   `LocationTraceCompatibility`, `ObservationalDeterminism`, and `OutputNoninterference`.
-/

set_option autoImplicit false

namespace PNP.MSZ06RobustDeclassificationTheorem

open PNP.VolpanoSmith97TSNINoninterferenceCore

/-! ## Section 1: IMP Syntax, Coincidence, Big-Step Semantics, & Declassification Marks -/

namespace IMP

/-- Program memory store mapping natural-number variable identifiers to values. -/
abbrev State := Nat → Nat

/-- Arithmetic expressions over natural numbers. -/
inductive AExp where
  | const (n : Nat)
  | var (x : Nat)
  | add (e₁ e₂ : AExp)
  | sub (e₁ e₂ : AExp)
  | mul (e₁ e₂ : AExp)
  deriving DecidableEq

/-- Evaluate an arithmetic expression in a store. -/
def AExp.eval : AExp → State → Nat
  | .const n, _ => n
  | .var x, σ => σ x
  | .add e₁ e₂, σ => e₁.eval σ + e₂.eval σ
  | .sub e₁ e₂, σ => e₁.eval σ - e₂.eval σ
  | .mul e₁ e₂, σ => e₁.eval σ * e₂.eval σ

/-- Syntactic variable occurrence in an arithmetic expression. -/
def AExp.Occurs (x : Nat) : AExp → Prop
  | .const _ => False
  | .var y => x = y
  | .add e₁ e₂ => e₁.Occurs x ∨ e₂.Occurs x
  | .sub e₁ e₂ => e₁.Occurs x ∨ e₂.Occurs x
  | .mul e₁ e₂ => e₁.Occurs x ∨ e₂.Occurs x

/-- Coincidence for arithmetic expressions: evaluation depends only on occurring variables. -/
theorem aexp_coincidence {e : AExp} {σ₁ σ₂ : State}
    (h : ∀ y, e.Occurs y → σ₁ y = σ₂ y) : e.eval σ₁ = e.eval σ₂ := by
  induction e with
  | const _ => rfl
  | var y => exact h y rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [AExp.eval]
    rw [ih₁ (fun y hy => h y (Or.inl hy)), ih₂ (fun y hy => h y (Or.inr hy))]
  | sub e₁ e₂ ih₁ ih₂ =>
    simp only [AExp.eval]
    rw [ih₁ (fun y hy => h y (Or.inl hy)), ih₂ (fun y hy => h y (Or.inr hy))]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [AExp.eval]
    rw [ih₁ (fun y hy => h y (Or.inl hy)), ih₂ (fun y hy => h y (Or.inr hy))]

/-- Boolean expressions over arithmetic comparisons. -/
inductive BExp where
  | truth
  | eq (e₁ e₂ : AExp)
  | le (e₁ e₂ : AExp)
  | not (b : BExp)
  | and (b₁ b₂ : BExp)
  deriving DecidableEq

/-- Evaluate a Boolean expression in a store. -/
def BExp.eval : BExp → State → Bool
  | .truth, _ => true
  | .eq e₁ e₂, σ => decide (e₁.eval σ = e₂.eval σ)
  | .le e₁ e₂, σ => decide (e₁.eval σ ≤ e₂.eval σ)
  | .not b, σ => !b.eval σ
  | .and b₁ b₂, σ => b₁.eval σ && b₂.eval σ

/-- Syntactic variable occurrence in a Boolean expression. -/
def BExp.Occurs (x : Nat) : BExp → Prop
  | .truth => False
  | .eq e₁ e₂ => e₁.Occurs x ∨ e₂.Occurs x
  | .le e₁ e₂ => e₁.Occurs x ∨ e₂.Occurs x
  | .not b => b.Occurs x
  | .and b₁ b₂ => b₁.Occurs x ∨ b₂.Occurs x

/-- Coincidence for Boolean expressions: evaluation depends only on occurring variables. -/
theorem bexp_coincidence {b : BExp} {σ₁ σ₂ : State}
    (h : ∀ y, b.Occurs y → σ₁ y = σ₂ y) : b.eval σ₁ = b.eval σ₂ := by
  induction b with
  | truth => rfl
  | eq e₁ e₂ =>
    simp only [BExp.eval]
    rw [aexp_coincidence (fun y hy => h y (Or.inl hy)),
      aexp_coincidence (fun y hy => h y (Or.inr hy))]
  | le e₁ e₂ =>
    simp only [BExp.eval]
    rw [aexp_coincidence (fun y hy => h y (Or.inl hy)),
      aexp_coincidence (fun y hy => h y (Or.inr hy))]
  | not b ih =>
    simp only [BExp.eval, ih h]
  | and b₁ b₂ ih₁ ih₂ =>
    simp only [BExp.eval]
    rw [ih₁ (fun y hy => h y (Or.inl hy)), ih₂ (fun y hy => h y (Or.inr hy))]

/-- Core declassification-free IMP commands. -/
inductive Cmd where
  | skip
  | assign (x : Nat) (e : AExp)
  | seq (c₁ c₂ : Cmd)
  | ite (b : BExp) (c₁ c₂ : Cmd)
  | while (b : BExp) (c : Cmd)
  deriving DecidableEq

/-- Big-step evaluation relation for core IMP commands. -/
inductive BigStep : Cmd → State → State → Prop where
  | skip (σ : State) : BigStep .skip σ σ
  | assign (x : Nat) (e : AExp) (σ : State) :
      BigStep (.assign x e) σ (Function.update σ x (e.eval σ))
  | seq {c₁ c₂ : Cmd} {σ σ' σ'' : State}
      (h₁ : BigStep c₁ σ σ') (h₂ : BigStep c₂ σ' σ'') :
      BigStep (.seq c₁ c₂) σ σ''
  | iteTrue {b : BExp} {c₁ c₂ : Cmd} {σ σ' : State}
      (hb : b.eval σ = true) (h : BigStep c₁ σ σ') :
      BigStep (.ite b c₁ c₂) σ σ'
  | iteFalse {b : BExp} {c₁ c₂ : Cmd} {σ σ' : State}
      (hb : b.eval σ = false) (h : BigStep c₂ σ σ') :
      BigStep (.ite b c₁ c₂) σ σ'
  | whileFalse {b : BExp} {c : Cmd} {σ : State}
      (hb : b.eval σ = false) :
      BigStep (.while b c) σ σ
  | whileTrue {b : BExp} {c : Cmd} {σ σ' σ'' : State}
      (hb : b.eval σ = true) (hc : BigStep c σ σ') (hw : BigStep (.while b c) σ' σ'') :
      BigStep (.while b c) σ σ''

/-- Determinism of IMP big-step evaluation. -/
theorem bigStep_deterministic {c : Cmd} {σ σ₁ σ₂ : State}
    (h₁ : BigStep c σ σ₁) (h₂ : BigStep c σ σ₂) : σ₁ = σ₂ := by
  induction h₁ generalizing σ₂ with
  | skip => cases h₂; rfl
  | assign => cases h₂; rfl
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h₁' h₂' => exact ih₂ (ih₁ h₁' ▸ h₂')
  | iteTrue hb _ ih =>
    cases h₂ with
    | iteTrue _ h' => exact ih h'
    | iteFalse hb' _ => exact absurd (hb.symm.trans hb') (by decide)
  | iteFalse hb _ ih =>
    cases h₂ with
    | iteTrue hb' _ => exact absurd (hb.symm.trans hb') (by decide)
    | iteFalse _ h' => exact ih h'
  | whileFalse hb =>
    cases h₂ with
    | whileFalse _ => rfl
    | whileTrue hb' _ _ => exact absurd (hb.symm.trans hb') (by decide)
  | whileTrue hb _ _ ihc ihw =>
    cases h₂ with
    | whileFalse hb' => exact absurd (hb.symm.trans hb') (by decide)
    | whileTrue _ hc' hw' => exact ihw (ihc hc' ▸ hw')

/-- IMP commands annotated with unlabelled syntactic declassification escape hatches. -/
inductive DeclassCmd where
  | skip
  | assign (x : Nat) (e : AExp)
  | declassify (x : Nat) (e : AExp)
  | seq (c₁ c₂ : DeclassCmd)
  | ite (b : BExp) (c₁ c₂ : DeclassCmd)
  | while (b : BExp) (c : DeclassCmd)
  deriving DecidableEq

/-- All syntactically marked escape-hatch expressions appearing anywhere in `DeclassCmd`. -/
def DeclassCmd.escapeHatches : DeclassCmd → List (AExp ⊕ BExp)
  | .skip | .assign _ _ => []
  | .declassify _ e => [.inl e]
  | .seq c₁ c₂ | .ite _ c₁ c₂ => c₁.escapeHatches ++ c₂.escapeHatches
  | .while _ c => c.escapeHatches

/-- Erase declassification marks to obtain a plain executable IMP command. -/
def DeclassCmd.erase : DeclassCmd → Cmd
  | .skip => .skip
  | .assign x e => .assign x e
  | .declassify x e => .assign x e
  | .seq c₁ c₂ => .seq c₁.erase c₂.erase
  | .ite b c₁ c₂ => .ite b c₁.erase c₂.erase
  | .while b c => .while b c.erase

end IMP

/-! ## Section 2: Robust Declassification Model & Discharge of `RobustDeclassificationWanted` -/

open IMP

/-- IMP commands extended with level-labelled declassification assignments `x := declassify(e, ℓ)`. -/
inductive Command (L : Type*) where
  | skip
  | assign (x : Nat) (e : AExp)
  | declassify (x : Nat) (e : AExp) (level : L)
  | seq (first second : Command L)
  | ite (guard : BExp) (thenBranch elseBranch : Command L)
  | while (guard : BExp) (body : Command L)

/-- Embed a declassification-free IMP command. -/
def ofAttack {L : Type*} : Cmd → Command L
  | .skip => .skip
  | .assign x e => .assign x e
  | .seq c d => .seq (ofAttack c) (ofAttack d)
  | .ite b c d => .ite b (ofAttack c) (ofAttack d)
  | .while b c => .while b (ofAttack c)

/-- All syntactically occurring variables (targets, expressions, guards) carry exact level `ℓ`. -/
def AttackAtLevel {L : Type*} (Γ : Nat → L) (ℓ : L) : Cmd → Prop
  | .skip => True
  | .assign x e => Γ x = ℓ ∧ ∀ y, AExp.Occurs y e → Γ y = ℓ
  | .seq c d => AttackAtLevel Γ ℓ c ∧ AttackAtLevel Γ ℓ d
  | .ite b c d => (∀ y, BExp.Occurs y b → Γ y = ℓ) ∧
      AttackAtLevel Γ ℓ c ∧ AttackAtLevel Γ ℓ d
  | .while b c => (∀ y, BExp.Occurs y b → Γ y = ℓ) ∧ AttackAtLevel Γ ℓ c

/-- Attacker observation ceiling `(C(A), ⊤)`. -/
def readLevel {C I : Type*} [LE I] [OrderTop I] (A : C × I) : C × I := (A.1, ⊤)

/-- Attacker modification floor `(⊥, I(A))`. -/
def writeLevel {C I : Type*} [LE C] [OrderBot C] (A : C × I) : C × I := (⊥, A.2)

/-- A fair attack has no declassification and uses one uniform level `ℓ` with `ℓ.1 ≤ A.1`
and `A.2 ≤ ℓ.2`. -/
def FairAttack {C I : Type*} [Lattice C] [OrderBot C] [Lattice I] [OrderTop I]
    (Γ : Nat → C × I) (A : C × I) (a : Cmd) : Prop :=
  ∃ ℓ : C × I, ℓ.1 ≤ A.1 ∧ A.2 ≤ ℓ.2 ∧ AttackAtLevel Γ ℓ a

/-- High-integrity context with exactly `n` left-to-right holes. -/
inductive Context (L : Type*) : Nat → Type _ where
  | closed (c : Command L) : Context L 0
  | hole : Context L 1
  | seq {m n : Nat} (first : Context L m) (second : Context L n) : Context L (m + n)
  | ite {m n : Nat} (guard : BExp) (thenBranch : Context L m) (elseBranch : Context L n) :
      Context L (m + n)
  | while {n : Nat} (guard : BExp) (body : Context L n) : Context L n

/-- Fill each syntactic hole with its corresponding attack vector component. -/
def fill {L : Type*} {n : Nat} (c : Context L n) (a : Fin n → Cmd) : Command L :=
  match c with
  | .closed d => d
  | .hole => ofAttack (a 0)
  | .seq c d => .seq (fill c (fun i => a (Fin.castAdd _ i)))
      (fill d (fun i => a (Fin.natAdd _ i)))
  | .ite b c d => .ite b (fill c (fun i => a (Fin.castAdd _ i)))
      (fill d (fun i => a (Fin.natAdd _ i)))
  | .while b c => .while b (fill c a)

/-- Operational configuration: residual command paired with current store. -/
abbrev Configuration (L : Type*) := Command L × State

/-- Transition labels distinguishing internal steps, ordinary writes, and releases. -/
inductive Label (L : Type*) where
  | internal
  | assign (x : Nat)
  | declassify (x : Nat) (level : L)

/-- Labelled small-step semantics of `Command L`. -/
inductive Step {L : Type*} : Configuration L → Label L → Configuration L → Prop where
  | assign (M : State) (x : Nat) (e : AExp) :
      Step (.assign x e, M) (.assign x) (.skip, Function.update M x (e.eval M))
  | declassify (M : State) (x : Nat) (e : AExp) (ℓ : L) :
      Step (.declassify x e ℓ, M) (.declassify x ℓ)
        (.skip, Function.update M x (e.eval M))
  | seqSkip (d : Command L) (M : State) : Step (.seq .skip d, M) .internal (d, M)
  | seqStep {c c' d : Command L} {M M' : State} {label : Label L}
      (h : Step (c, M) label (c', M')) :
      Step (.seq c d, M) label (.seq c' d, M')
  | iteTrue {b : BExp} {c d : Command L} {M : State} (h : b.eval M = true) :
      Step (.ite b c d, M) .internal (c, M)
  | iteFalse {b : BExp} {c d : Command L} {M : State} (h : b.eval M = false) :
      Step (.ite b c d, M) .internal (d, M)
  | whileStep (b : BExp) (c : Command L) (M : State) :
      Step (.while b c, M) .internal (.ite b (.seq c (.while b c)) .skip, M)

/-- Finite execution trace recording every transition label and resulting configuration. -/
inductive Execution {L : Type*} :
    Configuration L → List (Label L × Configuration L) → Configuration L → Prop where
  | nil (q : Configuration L) : Execution q [] q
  | cons {q q' q'' : Configuration L} {label : Label L}
      {t : List (Label L × Configuration L)} (h : Step q label q') (ht : Execution q' t q'') :
      Execution q ((label, q') :: t) q''

/-- Predicate that trace `t` terminates at `skip` starting from configuration `q`. -/
def TerminatingTrace {L : Type*} (q : Configuration L)
    (t : List (Label L × Configuration L)) : Prop :=
  ∃ M : State, Execution q t (.skip, M)

/-- Termination predicate: some finite terminating trace exists from `q`. -/
def Terminates {L : Type*} (q : Configuration L) : Prop :=
  ∃ t, TerminatingTrace q t

/-- Transition visibility at level `ℓ` under policy `Γ`. -/
def Visible {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L) : Label L → Prop
  | .internal => False
  | .assign x => Γ x ≤ ℓ
  | .declassify x _ => Γ x ≤ ℓ

/-- Retain destination stores of every visible step without removing duplicates. -/
noncomputable def observations {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (t : List (Label L × Configuration L)) : List State := by
  classical
  exact t.filterMap fun event => if Visible Γ ℓ event.1 then some event.2.2 else none

/-- High-stutter equivalence comparing initial and post-visible-step stores pointwise. -/
def HighStutterEquiv {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (q₁ q₂ : Configuration L) (t₁ t₂ : List (Label L × Configuration L)) : Prop :=
  List.Forall₂ (LowEquiv Γ ℓ) (q₁.2 :: observations Γ ℓ t₁) (q₂.2 :: observations Γ ℓ t₂)

/-- Weak indistinguishability at level `ℓ`: terminating runs produce high-stutter equivalent
observation sequences. -/
def WeakIndistinguishable {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (q₁ q₂ : Configuration L) : Prop :=
  ∀ t₁ t₂, TerminatingTrace q₁ t₁ → TerminatingTrace q₂ t₂ →
    HighStutterEquiv Γ ℓ q₁ q₂ t₁ t₂

/-- Strong indistinguishability at level `ℓ`: both configurations terminate and are weakly
indistinguishable. -/
def StrongIndistinguishable {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (q₁ q₂ : Configuration L) : Prop :=
  Terminates q₁ ∧ Terminates q₂ ∧ WeakIndistinguishable Γ ℓ q₁ q₂

/-- **Robust Declassification (Discharge of `RobustDeclassificationWanted.lean` L183–L190):**
Constructs the certified robust-declassification predicate characterizing when fair-attack
strong indistinguishability persists across arbitrary fair-attack substitutions as weak
indistinguishability. -/
def robustDeclassification {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] (Γ : Nat → C × I) (A : C × I) :
    { robust : (n : Nat) → Context (C × I) n → Prop //
      ∀ (n : Nat) (c : Context (C × I) n), robust n c ↔
        ∀ (M₁ M₂ : State) (a a' : Fin n → Cmd),
          (∀ i, FairAttack Γ A (a i)) → (∀ i, FairAttack Γ A (a' i)) →
            StrongIndistinguishable Γ (readLevel A) (fill c a, M₁) (fill c a, M₂) →
              WeakIndistinguishable Γ (readLevel A) (fill c a', M₁) (fill c a', M₂) } :=
  ⟨fun n c => ∀ (M₁ M₂ : State) (a a' : Fin n → Cmd),
      (∀ i, FairAttack Γ A (a i)) → (∀ i, FairAttack Γ A (a' i)) →
        StrongIndistinguishable Γ (readLevel A) (fill c a, M₁) (fill c a, M₂) →
          WeakIndistinguishable Γ (readLevel A) (fill c a', M₁) (fill c a', M₂),
    fun _ _ => Iff.rfl⟩

/-! ## Section 3: Product-Lattice Type System (`C × I`) & Laundering Separations -/

/-- Upper confidentiality bound for variables occurring in an arithmetic expression. -/
def aexpJoinC {C I : Type*} [Lattice C] [OrderBot C] (Γ : Nat → C × I) : AExp → C
  | .const _ => ⊥
  | .var x => (Γ x).1
  | .add e₁ e₂ | .sub e₁ e₂ | .mul e₁ e₂ => aexpJoinC Γ e₁ ⊔ aexpJoinC Γ e₂

/-- Upper confidentiality bound for variables occurring in a Boolean expression. -/
def bexpJoinC {C I : Type*} [Lattice C] [OrderBot C] (Γ : Nat → C × I) : BExp → C
  | .truth => ⊥
  | .eq e₁ e₂ | .le e₁ e₂ => aexpJoinC Γ e₁ ⊔ aexpJoinC Γ e₂
  | .not b => bexpJoinC Γ b
  | .and b₁ b₂ => bexpJoinC Γ b₁ ⊔ bexpJoinC Γ b₂

private theorem aexpJoinC_le_iff {C I : Type*} [Lattice C] [OrderBot C]
    {Γ : Nat → C × I} {e : AExp} {ℓ : C} :
    aexpJoinC Γ e ≤ ℓ ↔ ∀ y, e.Occurs y → (Γ y).1 ≤ ℓ := by
  induction e with
  | const _ => simp [aexpJoinC, AExp.Occurs]
  | var y => simp [aexpJoinC, AExp.Occurs]
  | add e₁ e₂ ih₁ ih₂ | sub e₁ e₂ ih₁ ih₂ | mul e₁ e₂ ih₁ ih₂ =>
    simp only [aexpJoinC, sup_le_iff, AExp.Occurs]
    exact ⟨fun ⟨h₁, h₂⟩ y hy => hy.elim (ih₁.mp h₁ y) (ih₂.mp h₂ y),
      fun h => ⟨ih₁.mpr fun y hy => h y (Or.inl hy), ih₂.mpr fun y hy => h y (Or.inr hy)⟩⟩

private theorem bexpJoinC_le_iff {C I : Type*} [Lattice C] [OrderBot C]
    {Γ : Nat → C × I} {b : BExp} {ℓ : C} :
    bexpJoinC Γ b ≤ ℓ ↔ ∀ y, b.Occurs y → (Γ y).1 ≤ ℓ := by
  induction b with
  | truth => simp [bexpJoinC, BExp.Occurs]
  | eq e₁ e₂ | le e₁ e₂ =>
    simp only [bexpJoinC, sup_le_iff, BExp.Occurs, aexpJoinC_le_iff]
    exact ⟨fun ⟨h₁, h₂⟩ y hy => hy.elim (h₁ y) (h₂ y),
      fun h => ⟨fun y hy => h y (Or.inl hy), fun y hy => h y (Or.inr hy)⟩⟩
  | not b ih => exact ih
  | and b₁ b₂ ih₁ ih₂ =>
    simp only [bexpJoinC, sup_le_iff, BExp.Occurs]
    exact ⟨fun ⟨h₁, h₂⟩ y hy => hy.elim (ih₁.mp h₁ y) (ih₂.mp h₂ y),
      fun h => ⟨ih₁.mpr fun y hy => h y (Or.inl hy), ih₂.mpr fun y hy => h y (Or.inr hy)⟩⟩

/-- Join in `WithBot I` (`Option I`), representing integrity bounds without requiring `⊥_I`. -/
def optJoin {I : Type*} [Lattice I] : Option I → Option I → Option I
  | none, y => y
  | x, none => x
  | some a, some b => some (a ⊔ b)

/-- Ordering test in `WithBot I`: `optLe x b` means `x ≤ some b`. -/
def optLe {I : Type*} [LE I] : Option I → I → Prop
  | none, _ => True
  | some a, b => a ≤ b

/-- Upper integrity bound (`WithBot I`) for variables occurring in an arithmetic expression. -/
def aexpJoinI {C I : Type*} [Lattice I] (Γ : Nat → C × I) : AExp → Option I
  | .const _ => none
  | .var x => some (Γ x).2
  | .add e₁ e₂ | .sub e₁ e₂ | .mul e₁ e₂ => optJoin (aexpJoinI Γ e₁) (aexpJoinI Γ e₂)

/-- Upper integrity bound (`WithBot I`) for variables occurring in a Boolean expression. -/
def bexpJoinI {C I : Type*} [Lattice I] (Γ : Nat → C × I) : BExp → Option I
  | .truth => none
  | .eq e₁ e₂ | .le e₁ e₂ => optJoin (aexpJoinI Γ e₁) (aexpJoinI Γ e₂)
  | .not b => bexpJoinI Γ b
  | .and b₁ b₂ => optJoin (bexpJoinI Γ b₁) (bexpJoinI Γ b₂)

private theorem optLe_optJoin_iff {I : Type*} [Lattice I] {a b : Option I} {z : I} :
    optLe (optJoin a b) z ↔ optLe a z ∧ optLe b z := by
  cases a <;> cases b <;> simp [optJoin, optLe, sup_le_iff]

private theorem optLe_trans {I : Type*} [Preorder I] {a : Option I} {b c : I}
    (hab : optLe a b) (hbc : b ≤ c) : optLe a c := by
  cases a with
  | none => trivial
  | some x => exact le_trans hab hbc

private theorem aexpJoinI_optLe_iff {C I : Type*} [Lattice I]
    {Γ : Nat → C × I} {e : AExp} {i : I} :
    optLe (aexpJoinI Γ e) i ↔ ∀ y, e.Occurs y → (Γ y).2 ≤ i := by
  induction e with
  | const _ => simp [aexpJoinI, optLe, AExp.Occurs]
  | var y => simp [aexpJoinI, optLe, AExp.Occurs]
  | add e₁ e₂ ih₁ ih₂ | sub e₁ e₂ ih₁ ih₂ | mul e₁ e₂ ih₁ ih₂ =>
    simp only [aexpJoinI, optLe_optJoin_iff, AExp.Occurs]
    exact ⟨fun ⟨h₁, h₂⟩ y hy => hy.elim (ih₁.mp h₁ y) (ih₂.mp h₂ y),
      fun h => ⟨ih₁.mpr fun y hy => h y (Or.inl hy), ih₂.mpr fun y hy => h y (Or.inr hy)⟩⟩

private theorem bexpJoinI_optLe_iff {C I : Type*} [Lattice I]
    {Γ : Nat → C × I} {b : BExp} {i : I} :
    optLe (bexpJoinI Γ b) i ↔ ∀ y, b.Occurs y → (Γ y).2 ≤ i := by
  induction b with
  | truth => simp [bexpJoinI, optLe, BExp.Occurs]
  | eq e₁ e₂ | le e₁ e₂ =>
    simp only [bexpJoinI, optLe_optJoin_iff, BExp.Occurs, aexpJoinI_optLe_iff]
    exact ⟨fun ⟨h₁, h₂⟩ y hy => hy.elim (h₁ y) (h₂ y),
      fun h => ⟨fun y hy => h y (Or.inl hy), fun y hy => h y (Or.inr hy)⟩⟩
  | not b ih => exact ih
  | and b₁ b₂ ih₁ ih₂ =>
    simp only [bexpJoinI, optLe_optJoin_iff, BExp.Occurs]
    exact ⟨fun ⟨h₁, h₂⟩ y hy => hy.elim (ih₁.mp h₁ y) (ih₂.mp h₂ y),
      fun h => ⟨ih₁.mpr fun y hy => h y (Or.inl hy), ih₂.mpr fun y hy => h y (Or.inr hy)⟩⟩

/-- Integrity trust predicate against attacker `A`: `pcI` is not writable by `A` (`¬ A.2 ≤ pcI`). -/
def optTrusted {C I : Type*} [LE I] (A : C × I) : Option I → Prop
  | none => True
  | some τ => ¬ A.2 ≤ τ

private theorem optTrusted_of_optLe {C I : Type*} [Preorder I] {A : C × I} {a : Option I} {z : I}
    (haz : optLe a z) (hz : ¬ A.2 ≤ z) : optTrusted A a := by
  cases a with
  | none => trivial
  | some x => exact fun hAx => hz (le_trans hAx haz)

private theorem optTrusted_optJoin {C I : Type*} [Lattice I] {A : C × I} {a b : Option I}
    (h : optTrusted A (optJoin a b)) : optTrusted A a ∧ optTrusted A b := by
  cases a <;> cases b <;> simp only [optJoin, optTrusted] at h ⊢
  · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, h⟩
  · exact ⟨h, trivial⟩
  · exact ⟨fun ha => h (le_trans ha le_sup_left), fun hb => h (le_trans hb le_sup_right)⟩

/-- Attacker-trusted store agreement: two stores agree on every variable `z` that cannot be
overwritten by a fair attacker (`¬ A.2 ≤ (Γ z).2`). -/
def TrustEquiv {C I : Type*} [LE I] (Γ : Nat → C × I) (A : C × I) (σ₁ σ₂ : State) : Prop :=
  ∀ z, ¬ A.2 ≤ (Γ z).2 → σ₁ z = σ₂ z

/-- MSZ '06 security typing for closed commands (`Command (C × I)`) under product context
`(pcC, pcI)`. Both confidentiality (`pcC ⊔ C(e) ≤ C(x)`) and integrity (`pcI ⊔ I(e) ≤ I(x)`)
must flow upward, while `declassify` requires trusted control flow (`optTrusted A pcI`),
trusted source expressions (`¬ A.2 ≤ (Γ y).2`), and confidentiality confinement of the release
target (`pcC ≤ (Γ x).1`, preserving `pcC ≤ ℓ.1 ≤ (Γ x).1` when annotated at `ℓ`). -/
def CmdTyped {C I : Type*} [Lattice C] [OrderBot C] [Lattice I] [OrderTop I]
    (Γ : Nat → C × I) (A : C × I) : C → Option I → Command (C × I) → Prop
  | _, _, .skip => True
  | pcC, pcI, .assign x e =>
      (pcC ≤ (Γ x).1 ∧ aexpJoinC Γ e ≤ (Γ x).1) ∧
      (optLe pcI (Γ x).2 ∧ optLe (aexpJoinI Γ e) (Γ x).2)
  | pcC, pcI, .declassify x e ℓ =>
      pcC ≤ (Γ x).1 ∧ pcC ≤ ℓ.1 ∧ ℓ.1 ≤ (Γ x).1 ∧
      optTrusted A pcI ∧ ∀ y, e.Occurs y → ¬ A.2 ≤ (Γ y).2
  | pcC, pcI, .seq c₁ c₂ =>
      CmdTyped Γ A pcC pcI c₁ ∧ CmdTyped Γ A pcC pcI c₂
  | pcC, pcI, .ite b c₁ c₂ =>
      CmdTyped Γ A (pcC ⊔ bexpJoinC Γ b) (optJoin pcI (bexpJoinI Γ b)) c₁ ∧
      CmdTyped Γ A (pcC ⊔ bexpJoinC Γ b) (optJoin pcI (bexpJoinI Γ b)) c₂
  | pcC, pcI, .while b c =>
      CmdTyped Γ A (pcC ⊔ bexpJoinC Γ b) (optJoin pcI (bexpJoinI Γ b)) c

/-- MSZ '06 security typing for contexts `Context (C × I) n` with holes. Every hole must sit
at attacker-observable confidentiality (`pcC ≤ A.1`) so untrusted attacker code cannot act
conditionally on unobservable secrets. -/
def ContextTyped {C I : Type*} [Lattice C] [OrderBot C] [Lattice I] [OrderTop I]
    (Γ : Nat → C × I) (A : C × I) : C → Option I → ∀ {n : Nat}, Context (C × I) n → Prop
  | pcC, pcI, _, .closed d => CmdTyped Γ A pcC pcI d
  | pcC, _, _, .hole => pcC ≤ A.1
  | pcC, pcI, _, .seq c₁ c₂ =>
      ContextTyped Γ A pcC pcI c₁ ∧ ContextTyped Γ A pcC pcI c₂
  | pcC, pcI, _, .ite b c₁ c₂ =>
      ContextTyped Γ A (pcC ⊔ bexpJoinC Γ b) (optJoin pcI (bexpJoinI Γ b)) c₁ ∧
      ContextTyped Γ A (pcC ⊔ bexpJoinC Γ b) (optJoin pcI (bexpJoinI Γ b)) c₂
  | pcC, pcI, _, .while b c =>
      ContextTyped Γ A (pcC ⊔ bexpJoinC Γ b) (optJoin pcI (bexpJoinI Γ b)) c

private theorem lowEquiv_readLevel_iff {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} {M₁ M₂ : State} :
    LowEquiv Γ (readLevel A) M₁ M₂ ↔ ∀ x, (Γ x).1 ≤ A.1 → M₁ x = M₂ x := by
  simp only [lowEquiv_iff, readLevel, Prod.le_def, le_top, and_true]

private theorem visible_readLevel_iff {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} {μ : Label (C × I)} :
    Visible Γ (readLevel A) μ ↔
      ∃ x, (μ = .assign x ∨ ∃ ℓ, μ = .declassify x ℓ) ∧ (Γ x).1 ≤ A.1 := by
  cases μ with
  | internal => simp [Visible]
  | assign x => simp [Visible, readLevel, Prod.le_def, le_top]
  | declassify x ℓ => simp [Visible, readLevel, Prod.le_def, le_top]

private theorem observations_nil {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L) :
    observations Γ ℓ [] = [] := rfl

private theorem observations_cons_internal {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {q : Configuration L} {t : List (Label L × Configuration L)} :
    observations Γ ℓ ((.internal, q) :: t) = observations Γ ℓ t := by
  simp [observations, Visible]

private theorem observations_cons_vis {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {μ : Label L} {q : Configuration L} {t : List (Label L × Configuration L)}
    (h : Visible Γ ℓ μ) :
    observations Γ ℓ ((μ, q) :: t) = q.2 :: observations Γ ℓ t := by
  classical
  simp only [observations, List.filterMap_cons]
  rw [ite_eq_left h]

private theorem observations_cons_nvis {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {μ : Label L} {q : Configuration L} {t : List (Label L × Configuration L)}
    (h : ¬ Visible Γ ℓ μ) :
    observations Γ ℓ ((μ, q) :: t) = observations Γ ℓ t := by
  classical
  simp only [observations, List.filterMap_cons]
  rw [ite_eq_right h]

private theorem observations_singleton_vis {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {μ : Label L} {q : Configuration L} (h : Visible Γ ℓ μ) :
    observations Γ ℓ [(μ, q)] = [q.2] := by
  rw [observations_cons_vis h, observations_nil]

private theorem observations_singleton_nvis {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {μ : Label L} {q : Configuration L} (h : ¬ Visible Γ ℓ μ) :
    observations Γ ℓ [(μ, q)] = [] := by
  rw [observations_cons_nvis h, observations_nil]

private theorem observations_append {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {t₁ t₂ : List (Label L × Configuration L)} :
    observations Γ ℓ (t₁ ++ t₂) = observations Γ ℓ t₁ ++ observations Γ ℓ t₂ := by
  classical
  simp [observations, List.filterMap_append]

private def mapSeq {L : Type*} (d : Command L) (e : Label L × Configuration L) :
    Label L × Configuration L :=
  (e.1, (.seq e.2.1 d, e.2.2))

private theorem observations_mapSeq {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {d : Command L} {t : List (Label L × Configuration L)} :
    observations Γ ℓ (t.map (mapSeq d)) = observations Γ ℓ t := by
  classical
  induction t with
  | nil => simp [observations]
  | cons e t ih =>
    simp only [List.map_cons, mapSeq, observations, List.filterMap_cons] at ih ⊢
    by_cases hv : Visible Γ ℓ e.1 <;> simp [hv, ih]

private theorem execution_skip_inv {L : Type*} {M : State}
    {t : List (Label L × Configuration L)} {q' : Configuration L}
    (h : Execution (.skip, M) t q') : t = [] ∧ q' = (.skip, M) := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hs _ => cases hs

private theorem execution_assign_inv {L : Type*} {x : Nat} {e : AExp} {M M' : State}
    {t : List (Label L × Configuration L)}
    (h : Execution (.assign x e, M) t (.skip, M')) :
    t = [(.assign x, (.skip, Function.update M x (e.eval M)))] ∧
    M' = Function.update M x (e.eval M) := by
  cases h with
  | cons hs hrest =>
    cases hs
    obtain ⟨rfl, hq⟩ := execution_skip_inv hrest
    exact ⟨rfl, (Prod.mk.inj hq).2⟩

private theorem execution_declassify_inv {L : Type*} {x : Nat} {e : AExp} {ℓ : L}
    {M M' : State} {t : List (Label L × Configuration L)}
    (h : Execution (.declassify x e ℓ, M) t (.skip, M')) :
    t = [(.declassify x ℓ, (.skip, Function.update M x (e.eval M)))] ∧
    M' = Function.update M x (e.eval M) := by
  cases h with
  | cons hs hrest =>
    cases hs
    obtain ⟨rfl, hq⟩ := execution_skip_inv hrest
    exact ⟨rfl, (Prod.mk.inj hq).2⟩

private theorem execution_seq_split {L : Type*} {c₁ c₂ : Command L} {M M'' : State}
    {t : List (Label L × Configuration L)}
    (h : Execution (.seq c₁ c₂, M) t (.skip, M'')) :
    ∃ t₁ t₂ M',
      t = t₁.map (mapSeq c₂) ++ (.internal, (c₂, M')) :: t₂ ∧
      Execution (c₁, M) t₁ (.skip, M') ∧
      Execution (c₂, M') t₂ (.skip, M'') := by
  generalize hq : (Command.seq c₁ c₂, M) = q at h
  generalize hqe : (Command.skip, M'') = qe at h
  induction h generalizing c₁ c₂ M with
  | nil =>
    rw [← hq] at hqe; cases hqe
  | cons hstep hrest ih =>
    subst hq
    cases hstep with
    | seqSkip =>
      exact ⟨[], _, M, rfl, Execution.nil _, hqe ▸ hrest⟩
    | seqStep hs₁ =>
      obtain ⟨t₁', t₂, M', ht, h₁', h₂⟩ := ih rfl hqe
      exact ⟨(_, _) :: t₁', t₂, M', by simp [ht, mapSeq], Execution.cons hs₁ h₁', h₂⟩

private theorem execution_seq_obs {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {c₁ c₂ : Command L} {M M'' : State} {t : List (Label L × Configuration L)}
    (h : Execution (.seq c₁ c₂, M) t (.skip, M'')) :
    ∃ t₁ t₂ M',
      Execution (c₁, M) t₁ (.skip, M') ∧ Execution (c₂, M') t₂ (.skip, M'') ∧
      observations Γ ℓ t = observations Γ ℓ t₁ ++ observations Γ ℓ t₂ := by
  obtain ⟨t₁, t₂, M', rfl, h₁, h₂⟩ := execution_seq_split h
  refine ⟨t₁, t₂, M', h₁, h₂, ?_⟩
  rw [observations_append, observations_mapSeq, observations_cons_internal]

private theorem execution_ite_split {L : Type*} {b : BExp} {c₁ c₂ : Command L}
    {M M' : State} {t : List (Label L × Configuration L)}
    (h : Execution (.ite b c₁ c₂, M) t (.skip, M')) :
    ∃ t', (b.eval M = true ∧ t = (.internal, (c₁, M)) :: t' ∧ Execution (c₁, M) t' (.skip, M')) ∨
      (b.eval M = false ∧ t = (.internal, (c₂, M)) :: t' ∧ Execution (c₂, M) t' (.skip, M')) := by
  cases h with
  | cons hs hrest =>
    cases hs with
    | iteTrue hb => exact ⟨_, Or.inl ⟨hb, rfl, hrest⟩⟩
    | iteFalse hb => exact ⟨_, Or.inr ⟨hb, rfl, hrest⟩⟩

private theorem execution_while_split {L : Type*} {b : BExp} {c : Command L}
    {M M' : State} {t : List (Label L × Configuration L)}
    (h : Execution (.while b c, M) t (.skip, M')) :
    (b.eval M = false ∧ M' = M ∧
      t = [(.internal, (.ite b (.seq c (.while b c)) .skip, M)), (.internal, (.skip, M))]) ∨
    (∃ t₁ t₂ M₁,
      b.eval M = true ∧ t₁.length + 1 ≤ t.length ∧ t₂.length + 1 ≤ t.length ∧
      Execution (c, M) t₁ (.skip, M₁) ∧ Execution (.while b c, M₁) t₂ (.skip, M') ∧
      t = (.internal, (.ite b (.seq c (.while b c)) .skip, M)) ::
          (.internal, (.seq c (.while b c), M)) ::
          (t₁.map (mapSeq (.while b c)) ++ (.internal, (.while b c, M₁)) :: t₂)) := by
  cases h with
  | cons hws hrest₁ =>
    cases hws
    obtain ⟨t', ⟨hb, rfl, hseq⟩ | ⟨hb, rfl, hsk⟩⟩ := execution_ite_split hrest₁
    · obtain ⟨t₁, t₂, M₁, rfl, hc, hw⟩ := execution_seq_split hseq
      exact Or.inr ⟨t₁, t₂, M₁, hb, by simp; omega, by simp; omega, hc, hw, rfl⟩
    · obtain ⟨rfl, hq⟩ := execution_skip_inv hsk
      exact Or.inl ⟨hb, (Prod.mk.inj hq).2, rfl⟩

private theorem observations_while_step {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    {b : BExp} {c : Command L} {M M₁ : State}
    {t₁ t₂ : List (Label L × Configuration L)} :
    observations Γ ℓ
      ((.internal, (.ite b (.seq c (.while b c)) .skip, M)) ::
       (.internal, (.seq c (.while b c), M)) ::
       (t₁.map (mapSeq (.while b c)) ++ (.internal, (.while b c, M₁)) :: t₂)) =
      observations Γ ℓ t₁ ++ observations Γ ℓ t₂ := by
  simp only [observations_cons_internal, observations_append, observations_mapSeq]

-- Determinism of labelled small-step transitions.
private theorem step_deterministic {L : Type*} {q q₁ q₂ : Configuration L} {μ₁ μ₂ : Label L}
    (h₁ : Step q μ₁ q₁) (h₂ : Step q μ₂ q₂) : μ₁ = μ₂ ∧ q₁ = q₂ := by
  induction h₁ generalizing μ₂ q₂ with
  | assign => cases h₂; exact ⟨rfl, rfl⟩
  | declassify => cases h₂; exact ⟨rfl, rfl⟩
  | seqSkip =>
    cases h₂ with
    | seqSkip => exact ⟨rfl, rfl⟩
    | seqStep hs => cases hs
  | seqStep hs ih =>
    cases h₂ with
    | seqSkip => cases hs
    | seqStep hs₂ =>
      obtain ⟨rfl, heq⟩ := ih hs₂
      have heq' := Prod.mk.inj heq
      exact ⟨rfl, Prod.ext (congrArg (fun c => Command.seq c _) heq'.1) heq'.2⟩
  | iteTrue hb =>
    cases h₂ with
    | iteTrue => exact ⟨rfl, rfl⟩
    | iteFalse hb' => exact absurd (hb.symm.trans hb') (by decide)
  | iteFalse hb =>
    cases h₂ with
    | iteTrue hb' => exact absurd (hb.symm.trans hb') (by decide)
    | iteFalse => exact ⟨rfl, rfl⟩
  | whileStep => cases h₂; exact ⟨rfl, rfl⟩

-- Determinism of terminating executions from the same initial configuration.
private theorem execution_deterministic {L : Type*} {q : Configuration L} {M₁ M₂ : State}
    {t₁ t₂ : List (Label L × Configuration L)}
    (h₁ : Execution q t₁ (.skip, M₁)) (h₂ : Execution q t₂ (.skip, M₂)) :
    t₁ = t₂ ∧ M₁ = M₂ := by
  generalize hEnd : (Command.skip, M₁) = qEnd at h₁
  induction h₁ generalizing t₂ with
  | nil =>
    subst hEnd
    obtain ⟨rfl, heq⟩ := execution_skip_inv h₂
    exact ⟨rfl, (Prod.mk.inj heq).2.symm⟩
  | cons hs₁ _ ih =>
    subst hEnd
    cases h₂ with
    | nil => cases hs₁
    | cons hs₂ hr₂ =>
      obtain ⟨rfl, rfl⟩ := step_deterministic hs₁ hs₂
      obtain ⟨rfl, rfl⟩ := ih hr₂ rfl
      exact ⟨rfl, rfl⟩

private theorem forall₂_head {α : Type*} {R : α → α → Prop}
    {a b : α} {xs ys : List α} (h : List.Forall₂ R (a :: xs) (b :: ys)) : R a b := by
  cases h with | cons h' _ => exact h'

private theorem forall₂_tail {α : Type*} {R : α → α → Prop}
    {a b : α} {xs ys : List α} (h : List.Forall₂ R (a :: xs) (b :: ys)) :
    List.Forall₂ R xs ys := by
  cases h with | cons _ h' => exact h'

private theorem forall₂_append {α : Type*} {R : α → α → Prop}
    {x₁ x₂ y₁ y₂ : List α} (hx : List.Forall₂ R x₁ x₂) (hy : List.Forall₂ R y₁ y₂) :
    List.Forall₂ R (x₁ ++ y₁) (x₂ ++ y₂) := by
  induction hx with
  | nil => exact hy
  | cons hab _ ih => exact List.Forall₂.cons hab ih

private theorem forall₂_split_of_same_len {α : Type*} {R : α → α → Prop}
    {x₁ x₂ y₁ y₂ : List α} (h : List.Forall₂ R (x₁ ++ y₁) (x₂ ++ y₂))
    (hlen : x₁.length = x₂.length) :
    List.Forall₂ R x₁ x₂ ∧ List.Forall₂ R y₁ y₂ := by
  induction x₁ generalizing x₂ with
  | nil =>
    cases x₂ with
    | nil => exact ⟨List.Forall₂.nil, h⟩
    | cons _ _ => simp at hlen
  | cons a x₁ ih =>
    cases x₂ with
    | nil => simp at hlen
    | cons b x₂ =>
      cases h with
      | cons hab hrest =>
        obtain ⟨hx, hy⟩ := ih hrest (Nat.succ.inj hlen)
        exact ⟨List.Forall₂.cons hab hx, hy⟩

-- Step preservation for `ofAttack` of a `FairAttack`.
private theorem fairAttack_execution {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} {a : Cmd} {ℓ : C × I}
    (hℓ₁ : ℓ.1 ≤ A.1) (hℓ₂ : A.2 ≤ ℓ.2) (ha : AttackAtLevel Γ ℓ a)
    {M₁ M₂ M₁' M₂' : State} {t₁ t₂ : List (Label (C × I) × Configuration (C × I))}
    (hLow : LowEquiv Γ (readLevel A) M₁ M₂)
    (h₁ : Execution (ofAttack a, M₁) t₁ (.skip, M₁'))
    (h₂ : Execution (ofAttack a, M₂) t₂ (.skip, M₂')) :
    TrustEquiv Γ A M₁ M₁' ∧ TrustEquiv Γ A M₂ M₂' ∧
    HighStutterEquiv Γ (readLevel A) (ofAttack a, M₁) (ofAttack a, M₂) t₁ t₂ ∧
    LowEquiv Γ (readLevel A) M₁' M₂' ∧
    (observations Γ (readLevel A) t₁).length = (observations Γ (readLevel A) t₂).length := by
  induction a generalizing M₁ M₂ M₁' M₂' t₁ t₂ with
  | skip =>
    obtain ⟨rfl, hq₁⟩ := execution_skip_inv h₁
    obtain ⟨rfl, hq₂⟩ := execution_skip_inv h₂
    obtain rfl := (Prod.mk.inj hq₁).2
    obtain rfl := (Prod.mk.inj hq₂).2
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, hLow, rfl⟩
    simp [HighStutterEquiv, observations, hLow]
  | assign x e =>
    obtain ⟨hx, he⟩ := ha
    obtain ⟨rfl, rfl⟩ := execution_assign_inv h₁
    obtain ⟨rfl, rfl⟩ := execution_assign_inv h₂
    have heEq : e.eval M₁ = e.eval M₂ := aexp_coincidence fun y hy =>
      lowEquiv_readLevel_iff.mp hLow y (by rw [he y hy]; exact hℓ₁)
    have hxVis : Visible Γ (readLevel A) (.assign x : Label (C × I)) := by
      simp [Visible, readLevel, Prod.le_def, le_top, hx, hℓ₁]
    have hLow' : LowEquiv Γ (readLevel A) (Function.update M₁ x (e.eval M₁))
        (Function.update M₂ x (e.eval M₂)) :=
      hLow.update fun _ => heEq
    have hTrust₁ : TrustEquiv Γ A M₁ (Function.update M₁ x (e.eval M₁)) := fun z hz => by
      have hzx : z ≠ x := fun h => hz (by rw [h, hx]; exact hℓ₂)
      exact (Function.update_of_ne hzx _ _).symm
    have hTrust₂ : TrustEquiv Γ A M₂ (Function.update M₂ x (e.eval M₂)) := fun z hz => by
      have hzx : z ≠ x := fun h => hz (by rw [h, hx]; exact hℓ₂)
      exact (Function.update_of_ne hzx _ _).symm
    refine ⟨hTrust₁, hTrust₂, ?_, hLow', by simp [observations_singleton_vis hxVis]⟩
    rw [HighStutterEquiv, observations_singleton_vis hxVis, observations_singleton_vis hxVis]
    exact List.Forall₂.cons hLow (List.Forall₂.cons hLow' List.Forall₂.nil)
  | seq c₁ c₂ ih₁ ih₂ =>
    obtain ⟨t₁₁, t₁₂, N₁, h₁a, h₁b, hObs₁⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₁
    obtain ⟨t₂₁, t₂₂, N₂, h₂a, h₂b, hObs₂⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₂
    obtain ⟨hT₁a, hT₂a, hHSEa, hLowN, hLenA⟩ := ih₁ ha.1 hLow h₁a h₂a
    obtain ⟨hT₁b, hT₂b, hHSEb, hLow', hLenB⟩ := ih₂ ha.2 hLowN h₁b h₂b
    refine ⟨fun z hz => (hT₁a z hz).trans (hT₁b z hz),
      fun z hz => (hT₂a z hz).trans (hT₂b z hz), ?_, hLow', ?_⟩
    · rw [HighStutterEquiv, hObs₁, hObs₂]
      exact List.Forall₂.cons hLow (forall₂_append (forall₂_tail hHSEa) (forall₂_tail hHSEb))
    · simp [hObs₁, hObs₂, hLenA, hLenB]
  | ite b c₁ c₂ ih₁ ih₂ =>
    obtain ⟨hb, hc₁, hc₂⟩ := ha
    have hbEq : b.eval M₁ = b.eval M₂ := bexp_coincidence fun y hy =>
      lowEquiv_readLevel_iff.mp hLow y (by rw [hb y hy]; exact hℓ₁)
    obtain ⟨t₁', ⟨hb₁, rfl, h₁'⟩ | ⟨hb₁, rfl, h₁'⟩⟩ := execution_ite_split h₁ <;>
    obtain ⟨t₂', ⟨hb₂, rfl, h₂'⟩ | ⟨hb₂, rfl, h₂'⟩⟩ := execution_ite_split h₂
    · obtain ⟨hT₁, hT₂, hHSE, hLow', hLen⟩ := ih₁ hc₁ hLow h₁' h₂'
      refine ⟨hT₁, hT₂, ?_, hLow', by simpa [observations_cons_internal] using hLen⟩
      simpa [HighStutterEquiv, observations_cons_internal] using hHSE
    · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
    · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
    · obtain ⟨hT₁, hT₂, hHSE, hLow', hLen⟩ := ih₂ hc₂ hLow h₁' h₂'
      refine ⟨hT₁, hT₂, ?_, hLow', by simpa [observations_cons_internal] using hLen⟩
      simpa [HighStutterEquiv, observations_cons_internal] using hHSE
  | «while» b c ih =>
    obtain ⟨hb, hc⟩ := ha
    suffices hGen : ∀ (n : Nat) (M₁ M₂ M₁' M₂' : State)
        (t₁ t₂ : List (Label (C × I) × Configuration (C × I))),
        t₁.length ≤ n → LowEquiv Γ (readLevel A) M₁ M₂ →
        Execution (ofAttack (.while b c), M₁) t₁ (.skip, M₁') →
        Execution (ofAttack (.while b c), M₂) t₂ (.skip, M₂') →
        TrustEquiv Γ A M₁ M₁' ∧ TrustEquiv Γ A M₂ M₂' ∧
        HighStutterEquiv Γ (readLevel A) (ofAttack (.while b c), M₁)
          (ofAttack (.while b c), M₂) t₁ t₂ ∧
        LowEquiv Γ (readLevel A) M₁' M₂' ∧
        (observations Γ (readLevel A) t₁).length = (observations Γ (readLevel A) t₂).length from
      hGen t₁.length M₁ M₂ M₁' M₂' t₁ t₂ (le_refl _) hLow h₁ h₂
    intro n
    induction n with
    | zero =>
      intro M₁ M₂ M₁' M₂' t₁ t₂ hlen _ h₁' _
      cases h₁' with | cons _ _ => simp at hlen
    | succ n ihN =>
      intro M₁ M₂ M₁' M₂' t₁ t₂ hlen hLow' h₁' h₂'
      have hbEq : b.eval M₁ = b.eval M₂ := bexp_coincidence fun y hy =>
        lowEquiv_readLevel_iff.mp hLow' y (by rw [hb y hy]; exact hℓ₁)
      rcases execution_while_split h₁' with ⟨hb₁, rfl, rfl⟩ | ⟨t₁₁, t₁₂, N₁, hb₁, hLen₁, hLen₂, h₁a, h₁b, hEq₁⟩
      · rcases execution_while_split h₂' with ⟨hb₂, rfl, rfl⟩ | ⟨_, _, _, hb₂, _⟩
        · exact ⟨fun _ _ => rfl, fun _ _ => rfl, by
            simp [HighStutterEquiv, observations, Visible, hLow'], hLow',
            by simp [observations, Visible]⟩
        · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
      · rcases execution_while_split h₂' with ⟨hb₂, _⟩ | ⟨t₂₁, t₂₂, N₂, hb₂, _, _, h₂a, h₂b, hEq₂⟩
        · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
        · obtain ⟨hT₁a, hT₂a, hHSEa, hLowN, hLenA⟩ := ih hc hLow' h₁a h₂a
          have ht₂le : t₁₂.length ≤ n := by omega
          obtain ⟨hT₁b, hT₂b, hHSEb, hLowOut, hLenB⟩ := ihN N₁ N₂ M₁' M₂' t₁₂ t₂₂ ht₂le hLowN h₁b h₂b
          refine ⟨fun z hz => (hT₁a z hz).trans (hT₁b z hz),
            fun z hz => (hT₂a z hz).trans (hT₂b z hz), ?_, hLowOut, ?_⟩
          · simp only [HighStutterEquiv, hEq₁, hEq₂, observations_while_step]
            exact List.Forall₂.cons hLow' (forall₂_append (forall₂_tail hHSEa) (forall₂_tail hHSEb))
          · simp [hEq₁, hEq₂, observations_while_step, hLenA, hLenB]

private theorem not_le_sup_left {C : Type*} [Lattice C] {a b z : C}
    (h : ¬ a ≤ z) : ¬ a ⊔ b ≤ z :=
  fun hsup => h (le_trans le_sup_left hsup)

private theorem not_optTrusted_optJoin {C I : Type*} [Lattice I] {A : C × I}
    {a b : Option I} (h : ¬ optTrusted A a) : ¬ optTrusted A (optJoin a b) := by
  cases a with
  | none => exact absurd trivial h
  | some τ₁ =>
    cases b with
    | none => exact h
    | some τ₂ =>
      simp only [optJoin, optTrusted, not_not] at h ⊢
      exact le_trans h le_sup_left

private theorem not_optTrusted_optJoin_right {C I : Type*} [Lattice I] {A : C × I}
    (a b : Option I) (h : ¬ optTrusted A b) : ¬ optTrusted A (optJoin a b) := by
  cases b with
  | none => exact absurd trivial h
  | some τ₂ =>
    cases a with
    | none => exact h
    | some τ₁ =>
      simp only [optJoin, optTrusted, not_not] at h ⊢
      exact le_trans h le_sup_right

private theorem context_no_hole_eq_of_highC {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} :
    ∀ {n : Nat} {pcC : C} {pcI : Option I} (c : Context (C × I) n),
      ¬ pcC ≤ A.1 → ContextTyped Γ A pcC pcI c →
      ∀ (a a' : Fin n → Cmd), fill c a = fill c a' := by
  intro n pcC pcI c hpc hty a a'
  induction c generalizing pcC pcI with
  | closed _ => rfl
  | hole => exact absurd hty hpc
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [fill]
    rw [ih₁ hpc hty.1, ih₂ hpc hty.2]
  | ite b c₁ c₂ ih₁ ih₂ =>
    simp only [fill]
    rw [ih₁ (not_le_sup_left hpc) hty.1, ih₂ (not_le_sup_left hpc) hty.2]
  | «while» b c ih =>
    simp only [fill]
    rw [ih (not_le_sup_left hpc) hty]

private theorem highC_silent_cmd {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} :
    ∀ (pcC : C) (pcI : Option I) (d : Command (C × I)),
      ¬ pcC ≤ A.1 → CmdTyped Γ A pcC pcI d →
      ∀ M M' t, Execution (d, M) t (.skip, M') →
        LowEquiv Γ (readLevel A) M M' ∧ observations Γ (readLevel A) t = [] := by
  intro pcC pcI d
  induction d generalizing pcC pcI with
  | skip =>
    intro _ _ M M' t hex
    obtain ⟨rfl, hq⟩ := execution_skip_inv hex
    obtain rfl := (Prod.mk.inj hq).2
    exact ⟨LowEquiv.refl _ _ _, rfl⟩
  | assign x e =>
    intro hpc hty M M' t hex
    obtain ⟨rfl, rfl⟩ := execution_assign_inv hex
    have hnx : ¬ (Γ x).1 ≤ A.1 := fun hx => hpc (le_trans hty.1.1 hx)
    have hnvis : ¬ Visible Γ (readLevel A) (.assign x : Label (C × I)) := by
      simpa [Visible, readLevel, Prod.le_def, le_top] using hnx
    refine ⟨lowEquiv_readLevel_iff.mpr fun z hz => ?_, observations_singleton_nvis hnvis⟩
    exact (Function.update_of_ne (fun h : z = x => hnx (h ▸ hz)) _ _).symm
  | declassify x e ℓ =>
    intro hpc hty M M' t hex
    obtain ⟨rfl, rfl⟩ := execution_declassify_inv hex
    have hnx : ¬ (Γ x).1 ≤ A.1 := fun hx => hpc (le_trans hty.1 hx)
    have hnvis : ¬ Visible Γ (readLevel A) (.declassify x ℓ : Label (C × I)) := by
      simpa [Visible, readLevel, Prod.le_def, le_top] using hnx
    refine ⟨lowEquiv_readLevel_iff.mpr fun z hz => ?_, observations_singleton_nvis hnvis⟩
    exact (Function.update_of_ne (fun h : z = x => hnx (h ▸ hz)) _ _).symm
  | seq d₁ d₂ ih₁ ih₂ =>
    intro hpc hty M M' t hex
    obtain ⟨t₁, t₂, N, h₁, h₂, hObs⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) hex
    obtain ⟨hL₁, hO₁⟩ := ih₁ pcC pcI hpc hty.1 M N t₁ h₁
    obtain ⟨hL₂, hO₂⟩ := ih₂ pcC pcI hpc hty.2 N M' t₂ h₂
    exact ⟨hL₁.trans hL₂, by simp [hObs, hO₁, hO₂]⟩
  | ite b d₁ d₂ ih₁ ih₂ =>
    intro hpc hty M M' t hex
    have hpc' := not_le_sup_left (b := bexpJoinC Γ b) hpc
    obtain ⟨t', ⟨_, rfl, h₁⟩ | ⟨_, rfl, h₂⟩⟩ := execution_ite_split hex
    · obtain ⟨hL, hO⟩ := ih₁ _ _ hpc' hty.1 M M' t' h₁
      exact ⟨hL, by simp [observations_cons_internal, hO]⟩
    · obtain ⟨hL, hO⟩ := ih₂ _ _ hpc' hty.2 M M' t' h₂
      exact ⟨hL, by simp [observations_cons_internal, hO]⟩
  | «while» b d ih =>
    intro hpc hty M M' t hex
    have hpc' := not_le_sup_left (b := bexpJoinC Γ b) hpc
    suffices hGen : ∀ n M M' t, t.length ≤ n → Execution (.while b d, M) t (.skip, M') →
        LowEquiv Γ (readLevel A) M M' ∧ observations Γ (readLevel A) t = [] from
      hGen t.length M M' t (le_refl _) hex
    intro n
    induction n with
    | zero =>
      intro M M' t hlen hex'; cases hex' with
      | cons hs _ => simp at hlen
    | succ n ihN =>
      intro M M' t hlen hex'
      rcases execution_while_split hex' with ⟨_, rfl, rfl⟩ | ⟨t₁, t₂, N, _, _, _, hd, hw, hEq⟩
      · exact ⟨LowEquiv.refl _ _ _, by simp [observations, Visible]⟩
      · obtain ⟨hL₁, hO₁⟩ := ih _ _ hpc' hty M N t₁ hd
        obtain ⟨hL₂, hO₂⟩ := ihN N M' t₂ (by omega) hw
        exact ⟨hL₁.trans hL₂, by simp [hEq, observations_while_step, hO₁, hO₂]⟩

private theorem highC_silent_context {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} :
    ∀ {n : Nat} (pcC : C) (pcI : Option I) (c : Context (C × I) n) (a : Fin n → Cmd),
      ¬ pcC ≤ A.1 → ContextTyped Γ A pcC pcI c →
      ∀ M M' t, Execution (fill c a, M) t (.skip, M') →
        LowEquiv Γ (readLevel A) M M' ∧ observations Γ (readLevel A) t = [] := by
  intro n pcC pcI c
  induction c generalizing pcC pcI with
  | closed d =>
    intro _ hpc hty M M' t hex
    exact highC_silent_cmd pcC pcI d hpc hty M M' t hex
  | hole =>
    intro _ hpc hty; exact absurd hty hpc
  | seq c₁ c₂ ih₁ ih₂ =>
    intro a hpc hty M M' t hex
    obtain ⟨t₁, t₂, N, h₁, h₂, hObs⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) hex
    obtain ⟨hL₁, hO₁⟩ := ih₁ pcC pcI _ hpc hty.1 M N t₁ h₁
    obtain ⟨hL₂, hO₂⟩ := ih₂ pcC pcI _ hpc hty.2 N M' t₂ h₂
    exact ⟨hL₁.trans hL₂, by simp [hObs, hO₁, hO₂]⟩
  | ite b c₁ c₂ ih₁ ih₂ =>
    intro a hpc hty M M' t hex
    have hpc' := not_le_sup_left (b := bexpJoinC Γ b) hpc
    obtain ⟨t', ⟨_, rfl, h₁⟩ | ⟨_, rfl, h₂⟩⟩ := execution_ite_split hex
    · obtain ⟨hL, hO⟩ := ih₁ _ _ _ hpc' hty.1 M M' t' h₁
      exact ⟨hL, by simp [observations_cons_internal, hO]⟩
    · obtain ⟨hL, hO⟩ := ih₂ _ _ _ hpc' hty.2 M M' t' h₂
      exact ⟨hL, by simp [observations_cons_internal, hO]⟩
  | «while» b c ih =>
    intro a hpc hty M M' t hex
    have hpc' := not_le_sup_left (b := bexpJoinC Γ b) hpc
    suffices hGen : ∀ n M M' t, t.length ≤ n → Execution (.while b (fill c a), M) t (.skip, M') →
        LowEquiv Γ (readLevel A) M M' ∧ observations Γ (readLevel A) t = [] from
      hGen t.length M M' t (le_refl _) hex
    intro n
    induction n with
    | zero =>
      intro M M' t hlen hex'; cases hex' with
      | cons hs _ => simp at hlen
    | succ n ihN =>
      intro M M' t hlen hex'
      rcases execution_while_split hex' with ⟨_, rfl, rfl⟩ | ⟨t₁, t₂, N, _, _, _, hd, hw, hEq⟩
      · exact ⟨LowEquiv.refl _ _ _, by simp [observations, Visible]⟩
      · obtain ⟨hL₁, hO₁⟩ := ih _ _ a hpc' hty M N t₁ hd
        obtain ⟨hL₂, hO₂⟩ := ihN N M' t₂ (by omega) hw
        exact ⟨hL₁.trans hL₂, by simp [hEq, observations_while_step, hO₁, hO₂]⟩

private theorem highI_trust_cmd {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} :
    ∀ (pcC : C) (pcI : Option I) (d : Command (C × I)),
      ¬ optTrusted A pcI → CmdTyped Γ A pcC pcI d →
      ∀ M M' t, Execution (d, M) t (.skip, M') → TrustEquiv Γ A M M' := by
  intro pcC pcI d
  induction d generalizing pcC pcI with
  | skip =>
    intro _ _ M M' t hex
    obtain ⟨_, hq⟩ := execution_skip_inv hex
    obtain rfl := (Prod.mk.inj hq).2
    exact fun _ _ => rfl
  | assign x e =>
    intro hpi hty M M' t hex
    obtain ⟨_, rfl⟩ := execution_assign_inv hex
    have hAx : A.2 ≤ (Γ x).2 := by
      cases pcI with
      | none => exact absurd trivial hpi
      | some τ =>
        simp only [optTrusted, not_not] at hpi
        exact le_trans hpi hty.2.1
    intro z hz
    exact (Function.update_of_ne (fun h : z = x => hz (h ▸ hAx)) _ _).symm
  | declassify =>
    intro hpi hty; exact absurd hty.2.2.2.1 hpi
  | seq d₁ d₂ ih₁ ih₂ =>
    intro hpi hty M M' t hex
    obtain ⟨t₁, t₂, N, h₁, h₂, _⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) hex
    have hT₁ := ih₁ pcC pcI hpi hty.1 M N t₁ h₁
    have hT₂ := ih₂ pcC pcI hpi hty.2 N M' t₂ h₂
    exact fun z hz => (hT₁ z hz).trans (hT₂ z hz)
  | ite b d₁ d₂ ih₁ ih₂ =>
    intro hpi hty M M' t hex
    have hpi' := not_optTrusted_optJoin (b := bexpJoinI Γ b) hpi
    obtain ⟨t', ⟨_, rfl, h₁⟩ | ⟨_, rfl, h₂⟩⟩ := execution_ite_split hex
    · exact ih₁ _ _ hpi' hty.1 M M' t' h₁
    · exact ih₂ _ _ hpi' hty.2 M M' t' h₂
  | «while» b d ih =>
    intro hpi hty M M' t hex
    have hpi' := not_optTrusted_optJoin (b := bexpJoinI Γ b) hpi
    suffices hGen : ∀ n M M' t, t.length ≤ n → Execution (.while b d, M) t (.skip, M') →
        TrustEquiv Γ A M M' from hGen t.length M M' t (le_refl _) hex
    intro n
    induction n with
    | zero =>
      intro M M' t hlen hex'; cases hex' with
      | cons hs _ => simp at hlen
    | succ n ihN =>
      intro M M' t hlen hex'
      rcases execution_while_split hex' with ⟨_, rfl, _⟩ | ⟨t₁, t₂, N, _, _, _, hd, hw, _⟩
      · exact fun _ _ => rfl
      · have hT₁ := ih _ _ hpi' hty M N t₁ hd
        have hT₂ := ihN N M' t₂ (by omega) hw
        exact fun z hz => (hT₁ z hz).trans (hT₂ z hz)

private theorem highI_trust_context {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} :
    ∀ {n : Nat} (pcC : C) (pcI : Option I) (c : Context (C × I) n) (a : Fin n → Cmd),
      (∀ i, FairAttack Γ A (a i)) → ¬ optTrusted A pcI → ContextTyped Γ A pcC pcI c →
      ∀ M M' t, Execution (fill c a, M) t (.skip, M') → TrustEquiv Γ A M M' := by
  intro n pcC pcI c
  induction c generalizing pcC pcI with
  | closed d =>
    intro _ _ hpi hty M M' t hex
    exact highI_trust_cmd pcC pcI d hpi hty M M' t hex
  | hole =>
    intro a ha _ _ M M' t hex
    obtain ⟨ℓ, hℓ₁, hℓ₂, hat⟩ := ha 0
    exact (fairAttack_execution hℓ₁ hℓ₂ hat (LowEquiv.refl Γ (readLevel A) M) hex hex).1
  | seq c₁ c₂ ih₁ ih₂ =>
    intro a ha hpi hty M M' t hex
    obtain ⟨t₁, t₂, N, h₁, h₂, _⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) hex
    have hT₁ := ih₁ pcC pcI _ (fun i => ha _) hpi hty.1 M N t₁ h₁
    have hT₂ := ih₂ pcC pcI _ (fun i => ha _) hpi hty.2 N M' t₂ h₂
    exact fun z hz => (hT₁ z hz).trans (hT₂ z hz)
  | ite b c₁ c₂ ih₁ ih₂ =>
    intro a ha hpi hty M M' t hex
    have hpi' := not_optTrusted_optJoin (b := bexpJoinI Γ b) hpi
    obtain ⟨t', ⟨_, rfl, h₁⟩ | ⟨_, rfl, h₂⟩⟩ := execution_ite_split hex
    · exact ih₁ _ _ _ (fun i => ha _) hpi' hty.1 M M' t' h₁
    · exact ih₂ _ _ _ (fun i => ha _) hpi' hty.2 M M' t' h₂
  | «while» b c ih =>
    intro a ha hpi hty M M' t hex
    have hpi' := not_optTrusted_optJoin (b := bexpJoinI Γ b) hpi
    suffices hGen : ∀ n M M' t, t.length ≤ n → Execution (.while b (fill c a), M) t (.skip, M') →
        TrustEquiv Γ A M M' from hGen t.length M M' t (le_refl _) hex
    intro n
    induction n with
    | zero =>
      intro M M' t hlen hex'; cases hex' with
      | cons hs _ => simp at hlen
    | succ n ihN =>
      intro M M' t hlen hex'
      rcases execution_while_split hex' with ⟨_, rfl, _⟩ | ⟨t₁, t₂, N, _, _, _, hd, hw, _⟩
      · exact fun _ _ => rfl
      · have hT₁ := ih _ _ a ha hpi' hty M N t₁ hd
        have hT₂ := ihN N M' t₂ (by omega) hw
        exact fun z hz => (hT₁ z hz).trans (hT₂ z hz)

private theorem aexpJoinI_occurs_trust {C I : Type*} [Lattice I] {Γ : Nat → C × I}
    {A : C × I} {e : AExp} (h : optTrusted A (aexpJoinI Γ e)) {y : Nat} (hy : e.Occurs y) :
    ¬ A.2 ≤ (Γ y).2 := by
  induction e with
  | const _ => cases hy
  | var z => cases hy; exact h
  | add e₁ e₂ ih₁ ih₂ | sub e₁ e₂ ih₁ ih₂ | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := optTrusted_optJoin h
    exact hy.elim (ih₁ h₁) (ih₂ h₂)

private theorem bexpJoinI_occurs_trust {C I : Type*} [Lattice I] {Γ : Nat → C × I}
    {A : C × I} {b : BExp} (h : optTrusted A (bexpJoinI Γ b)) {y : Nat} (hy : b.Occurs y) :
    ¬ A.2 ≤ (Γ y).2 := by
  induction b with
  | truth => cases hy
  | eq e₁ e₂ | le e₁ e₂ =>
    obtain ⟨h₁, h₂⟩ := optTrusted_optJoin h
    exact hy.elim (aexpJoinI_occurs_trust h₁) (aexpJoinI_occurs_trust h₂)
  | not b ih => exact ih h hy
  | and b₁ b₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := optTrusted_optJoin h
    exact hy.elim (ih₁ h₁) (ih₂ h₂)

private theorem trustEquiv_cmd {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} :
    ∀ (pcC : C) (pcI : Option I) (d : Command (C × I)),
      CmdTyped Γ A pcC pcI d →
      ∀ M₁ M₂ M₁' M₂' t₁ t₂,
        TrustEquiv Γ A M₁ M₂ →
        Execution (d, M₁) t₁ (.skip, M₁') →
        Execution (d, M₂) t₂ (.skip, M₂') →
        TrustEquiv Γ A M₁' M₂' := by
  intro pcC pcI d
  induction d generalizing pcC pcI with
  | skip =>
    intro _ M₁ M₂ M₁' M₂' t₁ t₂ hT h₁ h₂
    obtain ⟨_, hq₁⟩ := execution_skip_inv h₁; obtain ⟨_, hq₂⟩ := execution_skip_inv h₂
    obtain rfl := (Prod.mk.inj hq₁).2; obtain rfl := (Prod.mk.inj hq₂).2; exact hT
  | assign x e =>
    intro hty M₁ M₂ M₁' M₂' t₁ t₂ hT h₁ h₂
    obtain ⟨_, rfl⟩ := execution_assign_inv h₁; obtain ⟨_, rfl⟩ := execution_assign_inv h₂
    intro z hz
    by_cases hzx : z = x
    · subst hzx
      have he : e.eval M₁ = e.eval M₂ := aexp_coincidence fun y hy =>
        hT y (aexpJoinI_occurs_trust (optTrusted_of_optLe hty.2.2 hz) hy)
      simp [he]
    · simp [Function.update_of_ne hzx, hT z hz]
  | declassify x e ℓ =>
    intro hty M₁ M₂ M₁' M₂' t₁ t₂ hT h₁ h₂
    obtain ⟨_, rfl⟩ := execution_declassify_inv h₁; obtain ⟨_, rfl⟩ := execution_declassify_inv h₂
    have he : e.eval M₁ = e.eval M₂ := aexp_coincidence fun y hy => hT y (hty.2.2.2.2 y hy)
    intro z hz
    by_cases hzx : z = x
    · subst hzx; simp [he]
    · simp [Function.update_of_ne hzx, hT z hz]
  | seq d₁ d₂ ih₁ ih₂ =>
    intro hty M₁ M₂ M₁' M₂' t₁ t₂ hT h₁ h₂
    obtain ⟨t₁₁, t₁₂, N₁, h₁a, h₁b, _⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₁
    obtain ⟨t₂₁, t₂₂, N₂, h₂a, h₂b, _⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₂
    exact ih₂ pcC pcI hty.2 N₁ N₂ M₁' M₂' t₁₂ t₂₂
      (ih₁ pcC pcI hty.1 M₁ M₂ N₁ N₂ t₁₁ t₂₁ hT h₁a h₂a) h₁b h₂b
  | ite b d₁ d₂ ih₁ ih₂ =>
    intro hty M₁ M₂ M₁' M₂' t₁ t₂ hT h₁ h₂
    by_cases hb : optTrusted A (bexpJoinI Γ b)
    · have hbEq : b.eval M₁ = b.eval M₂ :=
        bexp_coincidence fun y hy => hT y (bexpJoinI_occurs_trust hb hy)
      obtain ⟨t₁', ⟨hb₁, rfl, h₁'⟩ | ⟨hb₁, rfl, h₁'⟩⟩ := execution_ite_split h₁ <;>
      obtain ⟨t₂', ⟨hb₂, rfl, h₂'⟩ | ⟨hb₂, rfl, h₂'⟩⟩ := execution_ite_split h₂
      · exact ih₁ _ _ hty.1 _ _ _ _ _ _ hT h₁' h₂'
      · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
      · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
      · exact ih₂ _ _ hty.2 _ _ _ _ _ _ hT h₁' h₂'
    · have hpi' := not_optTrusted_optJoin_right pcI (bexpJoinI Γ b) hb
      obtain ⟨t₁', ⟨_, rfl, h₁'⟩ | ⟨_, rfl, h₁'⟩⟩ := execution_ite_split h₁
      · have hT₁ := highI_trust_cmd _ _ _ hpi' hty.1 _ _ _ h₁'
        obtain ⟨t₂', ⟨_, rfl, h₂'⟩ | ⟨_, rfl, h₂'⟩⟩ := execution_ite_split h₂
        · have hT₂ := highI_trust_cmd _ _ _ hpi' hty.1 _ _ _ h₂'
          exact fun z hz => (hT₁ z hz).symm.trans ((hT z hz).trans (hT₂ z hz))
        · have hT₂ := highI_trust_cmd _ _ _ hpi' hty.2 _ _ _ h₂'
          exact fun z hz => (hT₁ z hz).symm.trans ((hT z hz).trans (hT₂ z hz))
      · have hT₁ := highI_trust_cmd _ _ _ hpi' hty.2 _ _ _ h₁'
        obtain ⟨t₂', ⟨_, rfl, h₂'⟩ | ⟨_, rfl, h₂'⟩⟩ := execution_ite_split h₂
        · have hT₂ := highI_trust_cmd _ _ _ hpi' hty.1 _ _ _ h₂'
          exact fun z hz => (hT₁ z hz).symm.trans ((hT z hz).trans (hT₂ z hz))
        · have hT₂ := highI_trust_cmd _ _ _ hpi' hty.2 _ _ _ h₂'
          exact fun z hz => (hT₁ z hz).symm.trans ((hT z hz).trans (hT₂ z hz))
  | «while» b d ih =>
    intro hty M₁ M₂ M₁' M₂' t₁ t₂ hT h₁ h₂
    by_cases hb : optTrusted A (bexpJoinI Γ b)
    · suffices hGen : ∀ n M₁ M₂ M₁' M₂' t₁ t₂, t₁.length ≤ n →
          TrustEquiv Γ A M₁ M₂ →
          Execution (.while b d, M₁) t₁ (.skip, M₁') →
          Execution (.while b d, M₂) t₂ (.skip, M₂') →
          TrustEquiv Γ A M₁' M₂' from hGen t₁.length M₁ M₂ M₁' M₂' t₁ t₂ (le_refl _) hT h₁ h₂
      intro n
      induction n with
      | zero =>
        intro M₁ _ M₁' _ t₁ _ hlen _ h₁' _
        cases h₁' with | cons _ _ => simp at hlen
      | succ n ihN =>
        intro M₁ M₂ M₁' M₂' t₁ t₂ hlen hT' h₁' h₂'
        have hbEq : b.eval M₁ = b.eval M₂ :=
          bexp_coincidence fun y hy => hT' y (bexpJoinI_occurs_trust hb hy)
        rcases execution_while_split h₁' with ⟨hb₁, rfl, _⟩ | ⟨t₁₁, t₁₂, N₁, hb₁, _, _, h₁a, h₁b, _⟩
        · rcases execution_while_split h₂' with ⟨_, rfl, _⟩ | ⟨_, _, _, hb₂, _⟩
          · exact hT'
          · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
        · rcases execution_while_split h₂' with ⟨hb₂, _⟩ | ⟨t₂₁, t₂₂, N₂, hb₂, _, _, h₂a, h₂b, _⟩
          · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
          · exact ihN N₁ N₂ M₁' M₂' t₁₂ t₂₂ (by omega)
              (ih _ _ hty M₁ M₂ N₁ N₂ t₁₁ t₂₁ hT' h₁a h₂a) h₁b h₂b
    · have hpi' := not_optTrusted_optJoin_right pcI (bexpJoinI Γ b) hb
      have hW : ∀ M M' t, Execution (.while b d, M) t (.skip, M') → TrustEquiv Γ A M M' := by
        intro M M' t hex
        suffices hGen : ∀ n M M' t, t.length ≤ n → Execution (.while b d, M) t (.skip, M') →
            TrustEquiv Γ A M M' from hGen t.length M M' t (le_refl _) hex
        intro n
        induction n with
        | zero => intro _ _ t hlen hex'; cases hex' with | cons _ _ => simp at hlen
        | succ n ihN =>
          intro M M' t hlen hex'
          rcases execution_while_split hex' with ⟨_, rfl, _⟩ | ⟨t₁, t₂, N, _, _, _, hd, hw, _⟩
          · exact fun _ _ => rfl
          · have hT₁ := highI_trust_cmd _ _ _ hpi' hty M N t₁ hd
            have hT₂ := ihN N M' t₂ (by omega) hw
            exact fun z hz => (hT₁ z hz).trans (hT₂ z hz)
      have hT₁ := hW M₁ M₁' t₁ h₁
      have hT₂ := hW M₂ M₂' t₂ h₂
      exact fun z hz => (hT₁ z hz).symm.trans ((hT z hz).trans (hT₂ z hz))

private theorem trustEquiv_context {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} :
    ∀ {n : Nat} (pcC : C) (pcI : Option I) (c : Context (C × I) n) (a a' : Fin n → Cmd),
      (∀ i, FairAttack Γ A (a i)) → (∀ i, FairAttack Γ A (a' i)) →
      ContextTyped Γ A pcC pcI c →
      ∀ M₁ M₂ M₁' M₂' t₁ t₂,
        TrustEquiv Γ A M₁ M₂ →
        Execution (fill c a, M₁) t₁ (.skip, M₁') →
        Execution (fill c a', M₂) t₂ (.skip, M₂') →
        TrustEquiv Γ A M₁' M₂' := by
  intro n pcC pcI c
  induction c generalizing pcC pcI with
  | closed d =>
    intro _ _ _ _ hty M₁ M₂ M₁' M₂' t₁ t₂ hT h₁ h₂
    exact trustEquiv_cmd pcC pcI d hty M₁ M₂ M₁' M₂' t₁ t₂ hT h₁ h₂
  | hole =>
    intro a a' ha ha' _ M₁ M₂ M₁' M₂' t₁ t₂ hT h₁ h₂
    obtain ⟨ℓ₁, hℓ₁₁, hℓ₁₂, hat₁⟩ := ha 0
    obtain ⟨ℓ₂, hℓ₂₁, hℓ₂₂, hat₂⟩ := ha' 0
    have hT₁ := (fairAttack_execution hℓ₁₁ hℓ₁₂ hat₁ (LowEquiv.refl _ _ M₁) h₁ h₁).1
    have hT₂ := (fairAttack_execution hℓ₂₁ hℓ₂₂ hat₂ (LowEquiv.refl _ _ M₂) h₂ h₂).1
    exact fun z hz => (hT₁ z hz).symm.trans ((hT z hz).trans (hT₂ z hz))
  | seq c₁ c₂ ih₁ ih₂ =>
    intro a a' ha ha' hty M₁ M₂ M₁' M₂' t₁ t₂ hT h₁ h₂
    obtain ⟨t₁₁, t₁₂, N₁, h₁a, h₁b, _⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₁
    obtain ⟨t₂₁, t₂₂, N₂, h₂a, h₂b, _⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₂
    have hTN := ih₁ pcC pcI _ _ (fun i => ha _) (fun i => ha' _) hty.1 M₁ M₂ N₁ N₂ t₁₁ t₂₁ hT h₁a h₂a
    exact ih₂ pcC pcI _ _ (fun i => ha _) (fun i => ha' _) hty.2 N₁ N₂ M₁' M₂' t₁₂ t₂₂ hTN h₁b h₂b
  | ite b c₁ c₂ ih₁ ih₂ =>
    intro a a' ha ha' hty M₁ M₂ M₁' M₂' t₁ t₂ hT h₁ h₂
    by_cases hb : optTrusted A (bexpJoinI Γ b)
    · have hbEq : b.eval M₁ = b.eval M₂ :=
        bexp_coincidence fun y hy => hT y (bexpJoinI_occurs_trust hb hy)
      obtain ⟨t₁', ⟨hb₁, rfl, h₁'⟩ | ⟨hb₁, rfl, h₁'⟩⟩ := execution_ite_split h₁ <;>
      obtain ⟨t₂', ⟨hb₂, rfl, h₂'⟩ | ⟨hb₂, rfl, h₂'⟩⟩ := execution_ite_split h₂
      · exact ih₁ _ _ _ _ (fun i => ha _) (fun i => ha' _) hty.1 _ _ _ _ _ _ hT h₁' h₂'
      · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
      · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
      · exact ih₂ _ _ _ _ (fun i => ha _) (fun i => ha' _) hty.2 _ _ _ _ _ _ hT h₁' h₂'
    · have hpi' := not_optTrusted_optJoin_right pcI (bexpJoinI Γ b) hb
      obtain ⟨t₁', ⟨_, rfl, h₁'⟩ | ⟨_, rfl, h₁'⟩⟩ := execution_ite_split h₁
      · have hT₁ := highI_trust_context _ _ _ _ (fun i => ha _) hpi' hty.1 _ _ _ h₁'
        obtain ⟨t₂', ⟨_, rfl, h₂'⟩ | ⟨_, rfl, h₂'⟩⟩ := execution_ite_split h₂
        · have hT₂ := highI_trust_context _ _ _ _ (fun i => ha' _) hpi' hty.1 _ _ _ h₂'
          exact fun z hz => (hT₁ z hz).symm.trans ((hT z hz).trans (hT₂ z hz))
        · have hT₂ := highI_trust_context _ _ _ _ (fun i => ha' _) hpi' hty.2 _ _ _ h₂'
          exact fun z hz => (hT₁ z hz).symm.trans ((hT z hz).trans (hT₂ z hz))
      · have hT₁ := highI_trust_context _ _ _ _ (fun i => ha _) hpi' hty.2 _ _ _ h₁'
        obtain ⟨t₂', ⟨_, rfl, h₂'⟩ | ⟨_, rfl, h₂'⟩⟩ := execution_ite_split h₂
        · have hT₂ := highI_trust_context _ _ _ _ (fun i => ha' _) hpi' hty.1 _ _ _ h₂'
          exact fun z hz => (hT₁ z hz).symm.trans ((hT z hz).trans (hT₂ z hz))
        · have hT₂ := highI_trust_context _ _ _ _ (fun i => ha' _) hpi' hty.2 _ _ _ h₂'
          exact fun z hz => (hT₁ z hz).symm.trans ((hT z hz).trans (hT₂ z hz))
  | «while» b c ih =>
    intro a a' ha ha' hty M₁ M₂ M₁' M₂' t₁ t₂ hT h₁ h₂
    by_cases hb : optTrusted A (bexpJoinI Γ b)
    · suffices hGen : ∀ n M₁ M₂ M₁' M₂' t₁ t₂, t₁.length ≤ n →
          TrustEquiv Γ A M₁ M₂ →
          Execution (.while b (fill c a), M₁) t₁ (.skip, M₁') →
          Execution (.while b (fill c a'), M₂) t₂ (.skip, M₂') →
          TrustEquiv Γ A M₁' M₂' from hGen t₁.length M₁ M₂ M₁' M₂' t₁ t₂ (le_refl _) hT h₁ h₂
      intro n
      induction n with
      | zero =>
        intro M₁ _ M₁' _ t₁ _ hlen _ h₁' _
        cases h₁' with | cons _ _ => simp at hlen
      | succ n ihN =>
        intro M₁ M₂ M₁' M₂' t₁ t₂ hlen hT' h₁' h₂'
        have hbEq : b.eval M₁ = b.eval M₂ :=
          bexp_coincidence fun y hy => hT' y (bexpJoinI_occurs_trust hb hy)
        rcases execution_while_split h₁' with ⟨hb₁, rfl, _⟩ | ⟨t₁₁, t₁₂, N₁, hb₁, _, _, h₁a, h₁b, _⟩
        · rcases execution_while_split h₂' with ⟨_, rfl, _⟩ | ⟨_, _, _, hb₂, _⟩
          · exact hT'
          · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
        · rcases execution_while_split h₂' with ⟨hb₂, _⟩ | ⟨t₂₁, t₂₂, N₂, hb₂, _, _, h₂a, h₂b, _⟩
          · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
          · exact ihN N₁ N₂ M₁' M₂' t₁₂ t₂₂ (by omega)
              (ih _ _ a a' ha ha' hty M₁ M₂ N₁ N₂ t₁₁ t₂₁ hT' h₁a h₂a) h₁b h₂b
    · have hpi' := not_optTrusted_optJoin_right pcI (bexpJoinI Γ b) hb
      have hW : ∀ (atk : Fin _ → Cmd), (∀ i, FairAttack Γ A (atk i)) →
          ∀ M M' t, Execution (.while b (fill c atk), M) t (.skip, M') → TrustEquiv Γ A M M' := by
        intro atk hatk M M' t hex
        suffices hGen : ∀ n M M' t, t.length ≤ n →
            Execution (.while b (fill c atk), M) t (.skip, M') →
            TrustEquiv Γ A M M' from hGen t.length M M' t (le_refl _) hex
        intro n
        induction n with
        | zero => intro _ _ t hlen hex'; cases hex' with | cons _ _ => simp at hlen
        | succ n ihN =>
          intro M M' t hlen hex'
          rcases execution_while_split hex' with ⟨_, rfl, _⟩ | ⟨t₁, t₂, N, _, _, _, hd, hw, _⟩
          · exact fun _ _ => rfl
          · have hT₁ := highI_trust_context _ _ _ atk hatk hpi' hty M N t₁ hd
            have hT₂ := ihN N M' t₂ (by omega) hw
            exact fun z hz => (hT₁ z hz).trans (hT₂ z hz)
      have hT₁ := hW a ha M₁ M₁' t₁ h₁
      have hT₂ := hW a' ha' M₂ M₂' t₂ h₂
      exact fun z hz => (hT₁ z hz).symm.trans ((hT z hz).trans (hT₂ z hz))

private theorem noDeclass_cmd {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} :
    ∀ (pcC : C) (pcI : Option I) (d : Command (C × I)),
      ¬ optTrusted A pcI → CmdTyped Γ A pcC pcI d →
      ∀ M₁ M₂ M₁' M₂' t₁ t₂,
        LowEquiv Γ (readLevel A) M₁ M₂ →
        Execution (d, M₁) t₁ (.skip, M₁') →
        Execution (d, M₂) t₂ (.skip, M₂') →
        HighStutterEquiv Γ (readLevel A) (d, M₁) (d, M₂) t₁ t₂ ∧
        LowEquiv Γ (readLevel A) M₁' M₂' ∧
        (observations Γ (readLevel A) t₁).length = (observations Γ (readLevel A) t₂).length := by
  intro pcC pcI d
  induction d generalizing pcC pcI with
  | skip =>
    intro _ _ M₁ M₂ M₁' M₂' t₁ t₂ hLow h₁ h₂
    obtain ⟨rfl, hq₁⟩ := execution_skip_inv h₁; obtain ⟨rfl, hq₂⟩ := execution_skip_inv h₂
    obtain rfl := (Prod.mk.inj hq₁).2; obtain rfl := (Prod.mk.inj hq₂).2
    exact ⟨by simp [HighStutterEquiv, observations, hLow], hLow, rfl⟩
  | assign x e =>
    intro _ hty M₁ M₂ M₁' M₂' t₁ t₂ hLow h₁ h₂
    obtain ⟨rfl, rfl⟩ := execution_assign_inv h₁; obtain ⟨rfl, rfl⟩ := execution_assign_inv h₂
    by_cases hx : (Γ x).1 ≤ A.1
    · have heEq : e.eval M₁ = e.eval M₂ := aexp_coincidence fun y hy =>
        lowEquiv_readLevel_iff.mp hLow y (le_trans (aexpJoinC_le_iff.mp hty.1.2 y hy) hx)
      have hxVis : Visible Γ (readLevel A) (.assign x : Label (C × I)) := by
        simp [Visible, readLevel, Prod.le_def, le_top, hx]
      have hLow' : LowEquiv Γ (readLevel A) (Function.update M₁ x (e.eval M₁))
          (Function.update M₂ x (e.eval M₂)) := hLow.update fun _ => heEq
      refine ⟨?_, hLow', by simp [observations_singleton_vis hxVis]⟩
      rw [HighStutterEquiv, observations_singleton_vis hxVis, observations_singleton_vis hxVis]
      exact List.Forall₂.cons hLow (List.Forall₂.cons hLow' List.Forall₂.nil)
    · have hnvis : ¬ Visible Γ (readLevel A) (.assign x : Label (C × I)) := by
        simpa [Visible, readLevel, Prod.le_def, le_top] using hx
      have hLow' : LowEquiv Γ (readLevel A) (Function.update M₁ x (e.eval M₁))
          (Function.update M₂ x (e.eval M₂)) := lowEquiv_readLevel_iff.mpr fun z hz => by
        have hzx : z ≠ x := fun h : z = x => hx (h ▸ hz)
        simp [Function.update_of_ne hzx, lowEquiv_readLevel_iff.mp hLow z hz]
      refine ⟨?_, hLow', by simp [observations_singleton_nvis hnvis]⟩
      rw [HighStutterEquiv, observations_singleton_nvis hnvis, observations_singleton_nvis hnvis]
      exact List.Forall₂.cons hLow List.Forall₂.nil
  | declassify =>
    intro hpi hty; exact absurd hty.2.2.2.1 hpi
  | seq d₁ d₂ ih₁ ih₂ =>
    intro hpi hty M₁ M₂ M₁' M₂' t₁ t₂ hLow h₁ h₂
    obtain ⟨t₁₁, t₁₂, N₁, h₁a, h₁b, hObs₁⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₁
    obtain ⟨t₂₁, t₂₂, N₂, h₂a, h₂b, hObs₂⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₂
    obtain ⟨hHSEa, hLowN, hLenA⟩ := ih₁ pcC pcI hpi hty.1 M₁ M₂ N₁ N₂ t₁₁ t₂₁ hLow h₁a h₂a
    obtain ⟨hHSEb, hLow', hLenB⟩ := ih₂ pcC pcI hpi hty.2 N₁ N₂ M₁' M₂' t₁₂ t₂₂ hLowN h₁b h₂b
    refine ⟨?_, hLow', by simp [hObs₁, hObs₂, hLenA, hLenB]⟩
    simp only [HighStutterEquiv, hObs₁, hObs₂]
    exact List.Forall₂.cons hLow (forall₂_append (forall₂_tail hHSEa) (forall₂_tail hHSEb))
  | ite b d₁ d₂ ih₁ ih₂ =>
    intro hpi hty M₁ M₂ M₁' M₂' t₁ t₂ hLow h₁ h₂
    have hpi' := not_optTrusted_optJoin (b := bexpJoinI Γ b) hpi
    by_cases hb : bexpJoinC Γ b ≤ A.1
    · have hbEq : b.eval M₁ = b.eval M₂ := bexp_coincidence fun y hy =>
        lowEquiv_readLevel_iff.mp hLow y (le_trans (bexpJoinC_le_iff.mp hb y hy) (le_refl _))
      obtain ⟨t₁', ⟨hb₁, rfl, h₁'⟩ | ⟨hb₁, rfl, h₁'⟩⟩ := execution_ite_split h₁ <;>
      obtain ⟨t₂', ⟨hb₂, rfl, h₂'⟩ | ⟨hb₂, rfl, h₂'⟩⟩ := execution_ite_split h₂
      · obtain ⟨hHSE, hLow', hLen⟩ := ih₁ _ _ hpi' hty.1 M₁ M₂ M₁' M₂' t₁' t₂' hLow h₁' h₂'
        exact ⟨by simpa [HighStutterEquiv, observations_cons_internal] using hHSE, hLow',
          by simpa [observations_cons_internal] using hLen⟩
      · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
      · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
      · obtain ⟨hHSE, hLow', hLen⟩ := ih₂ _ _ hpi' hty.2 M₁ M₂ M₁' M₂' t₁' t₂' hLow h₁' h₂'
        exact ⟨by simpa [HighStutterEquiv, observations_cons_internal] using hHSE, hLow',
          by simpa [observations_cons_internal] using hLen⟩
    · have hpc' : ¬ (pcC ⊔ bexpJoinC Γ b) ≤ A.1 := fun h => hb (le_trans le_sup_right h)
      obtain ⟨t₁', ⟨_, rfl, h₁'⟩ | ⟨_, rfl, h₁'⟩⟩ := execution_ite_split h₁ <;>
      obtain ⟨t₂', ⟨_, rfl, h₂'⟩ | ⟨_, rfl, h₂'⟩⟩ := execution_ite_split h₂
      all_goals
        obtain ⟨hL₁, hO₁⟩ := highC_silent_cmd _ _ _ hpc' (by first | exact hty.1 | exact hty.2) _ _ _ h₁'
        obtain ⟨hL₂, hO₂⟩ := highC_silent_cmd _ _ _ hpc' (by first | exact hty.1 | exact hty.2) _ _ _ h₂'
        refine ⟨?_, hL₁.symm.trans (hLow.trans hL₂), by simp [observations_cons_internal, hO₁, hO₂]⟩
        simp only [HighStutterEquiv, observations_cons_internal, hO₁, hO₂]
        exact List.Forall₂.cons hLow List.Forall₂.nil
  | «while» b d ih =>
    intro hpi hty M₁ M₂ M₁' M₂' t₁ t₂ hLow h₁ h₂
    have hpi' := not_optTrusted_optJoin (b := bexpJoinI Γ b) hpi
    by_cases hb : bexpJoinC Γ b ≤ A.1
    · suffices hGen : ∀ n M₁ M₂ M₁' M₂' t₁ t₂, t₁.length ≤ n →
          LowEquiv Γ (readLevel A) M₁ M₂ →
          Execution (.while b d, M₁) t₁ (.skip, M₁') →
          Execution (.while b d, M₂) t₂ (.skip, M₂') →
          HighStutterEquiv Γ (readLevel A) (.while b d, M₁) (.while b d, M₂) t₁ t₂ ∧
          LowEquiv Γ (readLevel A) M₁' M₂' ∧
          (observations Γ (readLevel A) t₁).length = (observations Γ (readLevel A) t₂).length from
        hGen t₁.length M₁ M₂ M₁' M₂' t₁ t₂ (le_refl _) hLow h₁ h₂
      intro n
      induction n with
      | zero =>
        intro M₁ _ M₁' _ t₁ _ hlen _ h₁' _
        cases h₁' with | cons _ _ => simp at hlen
      | succ n ihN =>
        intro M₁ M₂ M₁' M₂' t₁ t₂ hlen hLow' h₁' h₂'
        have hbEq : b.eval M₁ = b.eval M₂ := bexp_coincidence fun y hy =>
          lowEquiv_readLevel_iff.mp hLow' y (le_trans (bexpJoinC_le_iff.mp hb y hy) (le_refl _))
        rcases execution_while_split h₁' with ⟨hb₁, rfl, rfl⟩ | ⟨t₁₁, t₁₂, N₁, hb₁, _, _, h₁a, h₁b, hEq₁⟩
        · rcases execution_while_split h₂' with ⟨_, rfl, rfl⟩ | ⟨_, _, _, hb₂, _⟩
          · exact ⟨by simp [HighStutterEquiv, observations, Visible, hLow'], hLow',
              by simp [observations, Visible]⟩
          · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
        · rcases execution_while_split h₂' with ⟨hb₂, _⟩ | ⟨t₂₁, t₂₂, N₂, hb₂, _, _, h₂a, h₂b, hEq₂⟩
          · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
          · obtain ⟨hHSEa, hLowN, hLenA⟩ := ih _ _ hpi' hty M₁ M₂ N₁ N₂ t₁₁ t₂₁ hLow' h₁a h₂a
            obtain ⟨hHSEb, hLowOut, hLenB⟩ := ihN N₁ N₂ M₁' M₂' t₁₂ t₂₂ (by omega) hLowN h₁b h₂b
            refine ⟨?_, hLowOut, by simp [hEq₁, hEq₂, observations_while_step, hLenA, hLenB]⟩
            simp only [HighStutterEquiv, hEq₁, hEq₂, observations_while_step]
            exact List.Forall₂.cons hLow' (forall₂_append (forall₂_tail hHSEa) (forall₂_tail hHSEb))
    · have hpc' : ¬ (pcC ⊔ bexpJoinC Γ b) ≤ A.1 := fun h => hb (le_trans le_sup_right h)
      have hSilent : ∀ M M' t, Execution (.while b d, M) t (.skip, M') →
          LowEquiv Γ (readLevel A) M M' ∧ observations Γ (readLevel A) t = [] := by
        intro M M' t hex
        suffices hGen : ∀ n M M' t, t.length ≤ n → Execution (.while b d, M) t (.skip, M') →
            LowEquiv Γ (readLevel A) M M' ∧ observations Γ (readLevel A) t = [] from
          hGen t.length M M' t (le_refl _) hex
        intro n
        induction n with
        | zero => intro _ _ t hlen hex'; cases hex' with | cons _ _ => simp at hlen
        | succ n ihN =>
          intro M M' t hlen hex'
          rcases execution_while_split hex' with ⟨_, rfl, rfl⟩ | ⟨t₁, t₂, N, _, _, _, hd, hw, hEq⟩
          · exact ⟨LowEquiv.refl _ _ _, by simp [observations, Visible]⟩
          · obtain ⟨hL₁, hO₁⟩ := highC_silent_cmd _ _ _ hpc' hty M N t₁ hd
            obtain ⟨hL₂, hO₂⟩ := ihN N M' t₂ (by omega) hw
            exact ⟨hL₁.trans hL₂, by simp [hEq, observations_while_step, hO₁, hO₂]⟩
      obtain ⟨hL₁, hO₁⟩ := hSilent M₁ M₁' t₁ h₁
      obtain ⟨hL₂, hO₂⟩ := hSilent M₂ M₂' t₂ h₂
      refine ⟨?_, hL₁.symm.trans (hLow.trans hL₂), by simp [hO₁, hO₂]⟩
      simp only [HighStutterEquiv, hO₁, hO₂]
      exact List.Forall₂.cons hLow List.Forall₂.nil

private theorem noDeclass_context {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} :
    ∀ {n : Nat} (pcC : C) (pcI : Option I) (c : Context (C × I) n) (a : Fin n → Cmd),
      (∀ i, FairAttack Γ A (a i)) → ¬ optTrusted A pcI → ContextTyped Γ A pcC pcI c →
      ∀ M₁ M₂ M₁' M₂' t₁ t₂,
        LowEquiv Γ (readLevel A) M₁ M₂ →
        Execution (fill c a, M₁) t₁ (.skip, M₁') →
        Execution (fill c a, M₂) t₂ (.skip, M₂') →
        HighStutterEquiv Γ (readLevel A) (fill c a, M₁) (fill c a, M₂) t₁ t₂ ∧
        LowEquiv Γ (readLevel A) M₁' M₂' ∧
        (observations Γ (readLevel A) t₁).length = (observations Γ (readLevel A) t₂).length := by
  intro n pcC pcI c
  induction c generalizing pcC pcI with
  | closed d =>
    intro _ _ hpi hty M₁ M₂ M₁' M₂' t₁ t₂ hLow h₁ h₂
    exact noDeclass_cmd pcC pcI d hpi hty M₁ M₂ M₁' M₂' t₁ t₂ hLow h₁ h₂
  | hole =>
    intro a ha _ _ M₁ M₂ M₁' M₂' t₁ t₂ hLow h₁ h₂
    obtain ⟨ℓ, hℓ₁, hℓ₂, hat⟩ := ha 0
    obtain ⟨_, _, hHSE, hLow', hLen⟩ := fairAttack_execution hℓ₁ hℓ₂ hat hLow h₁ h₂
    exact ⟨hHSE, hLow', hLen⟩
  | seq c₁ c₂ ih₁ ih₂ =>
    intro a ha hpi hty M₁ M₂ M₁' M₂' t₁ t₂ hLow h₁ h₂
    obtain ⟨t₁₁, t₁₂, N₁, h₁a, h₁b, hObs₁⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₁
    obtain ⟨t₂₁, t₂₂, N₂, h₂a, h₂b, hObs₂⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₂
    obtain ⟨hHSEa, hLowN, hLenA⟩ :=
      ih₁ pcC pcI _ (fun i => ha _) hpi hty.1 M₁ M₂ N₁ N₂ t₁₁ t₂₁ hLow h₁a h₂a
    obtain ⟨hHSEb, hLow', hLenB⟩ :=
      ih₂ pcC pcI _ (fun i => ha _) hpi hty.2 N₁ N₂ M₁' M₂' t₁₂ t₂₂ hLowN h₁b h₂b
    refine ⟨?_, hLow', by simp [hObs₁, hObs₂, hLenA, hLenB]⟩
    simp only [HighStutterEquiv, hObs₁, hObs₂]
    exact List.Forall₂.cons hLow (forall₂_append (forall₂_tail hHSEa) (forall₂_tail hHSEb))
  | ite b c₁ c₂ ih₁ ih₂ =>
    intro a ha hpi hty M₁ M₂ M₁' M₂' t₁ t₂ hLow h₁ h₂
    have hpi' := not_optTrusted_optJoin (b := bexpJoinI Γ b) hpi
    by_cases hb : bexpJoinC Γ b ≤ A.1
    · have hbEq : b.eval M₁ = b.eval M₂ := bexp_coincidence fun y hy =>
        lowEquiv_readLevel_iff.mp hLow y (le_trans (bexpJoinC_le_iff.mp hb y hy) (le_refl _))
      obtain ⟨t₁', ⟨hb₁, rfl, h₁'⟩ | ⟨hb₁, rfl, h₁'⟩⟩ := execution_ite_split h₁ <;>
      obtain ⟨t₂', ⟨hb₂, rfl, h₂'⟩ | ⟨hb₂, rfl, h₂'⟩⟩ := execution_ite_split h₂
      · obtain ⟨hHSE, hLow', hLen⟩ :=
          ih₁ _ _ _ (fun i => ha _) hpi' hty.1 M₁ M₂ M₁' M₂' t₁' t₂' hLow h₁' h₂'
        exact ⟨by simpa [HighStutterEquiv, observations_cons_internal] using hHSE, hLow',
          by simpa [observations_cons_internal] using hLen⟩
      · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
      · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
      · obtain ⟨hHSE, hLow', hLen⟩ :=
          ih₂ _ _ _ (fun i => ha _) hpi' hty.2 M₁ M₂ M₁' M₂' t₁' t₂' hLow h₁' h₂'
        exact ⟨by simpa [HighStutterEquiv, observations_cons_internal] using hHSE, hLow',
          by simpa [observations_cons_internal] using hLen⟩
    · have hpc' : ¬ (pcC ⊔ bexpJoinC Γ b) ≤ A.1 := fun h => hb (le_trans le_sup_right h)
      obtain ⟨t₁', ⟨_, rfl, h₁'⟩ | ⟨_, rfl, h₁'⟩⟩ := execution_ite_split h₁ <;>
      obtain ⟨t₂', ⟨_, rfl, h₂'⟩ | ⟨_, rfl, h₂'⟩⟩ := execution_ite_split h₂
      all_goals
        obtain ⟨hL₁, hO₁⟩ :=
          highC_silent_context _ _ _ _ hpc' (by first | exact hty.1 | exact hty.2) _ _ _ h₁'
        obtain ⟨hL₂, hO₂⟩ :=
          highC_silent_context _ _ _ _ hpc' (by first | exact hty.1 | exact hty.2) _ _ _ h₂'
        refine ⟨?_, hL₁.symm.trans (hLow.trans hL₂), by simp [observations_cons_internal, hO₁, hO₂]⟩
        simp only [HighStutterEquiv, observations_cons_internal, hO₁, hO₂]
        exact List.Forall₂.cons hLow List.Forall₂.nil
  | «while» b c ih =>
    intro a ha hpi hty M₁ M₂ M₁' M₂' t₁ t₂ hLow h₁ h₂
    have hpi' := not_optTrusted_optJoin (b := bexpJoinI Γ b) hpi
    by_cases hb : bexpJoinC Γ b ≤ A.1
    · suffices hGen : ∀ n M₁ M₂ M₁' M₂' t₁ t₂, t₁.length ≤ n →
          LowEquiv Γ (readLevel A) M₁ M₂ →
          Execution (.while b (fill c a), M₁) t₁ (.skip, M₁') →
          Execution (.while b (fill c a), M₂) t₂ (.skip, M₂') →
          HighStutterEquiv Γ (readLevel A) (.while b (fill c a), M₁) (.while b (fill c a), M₂) t₁ t₂ ∧
          LowEquiv Γ (readLevel A) M₁' M₂' ∧
          (observations Γ (readLevel A) t₁).length = (observations Γ (readLevel A) t₂).length from
        hGen t₁.length M₁ M₂ M₁' M₂' t₁ t₂ (le_refl _) hLow h₁ h₂
      intro n
      induction n with
      | zero => intro M₁ _ M₁' _ t₁ _ hlen _ h₁' _; cases h₁' with | cons _ _ => simp at hlen
      | succ n ihN =>
        intro M₁ M₂ M₁' M₂' t₁ t₂ hlen hLow' h₁' h₂'
        have hbEq : b.eval M₁ = b.eval M₂ := bexp_coincidence fun y hy =>
          lowEquiv_readLevel_iff.mp hLow' y (le_trans (bexpJoinC_le_iff.mp hb y hy) (le_refl _))
        rcases execution_while_split h₁' with ⟨hb₁, rfl, rfl⟩ | ⟨t₁₁, t₁₂, N₁, hb₁, _, _, h₁a, h₁b, hEq₁⟩
        · rcases execution_while_split h₂' with ⟨_, rfl, rfl⟩ | ⟨_, _, _, hb₂, _⟩
          · exact ⟨by simp [HighStutterEquiv, observations, Visible, hLow'], hLow',
              by simp [observations, Visible]⟩
          · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
        · rcases execution_while_split h₂' with ⟨hb₂, _⟩ | ⟨t₂₁, t₂₂, N₂, hb₂, _, _, h₂a, h₂b, hEq₂⟩
          · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
          · obtain ⟨hHSEa, hLowN, hLenA⟩ := ih _ _ a ha hpi' hty M₁ M₂ N₁ N₂ t₁₁ t₂₁ hLow' h₁a h₂a
            obtain ⟨hHSEb, hLowOut, hLenB⟩ := ihN N₁ N₂ M₁' M₂' t₁₂ t₂₂ (by omega) hLowN h₁b h₂b
            refine ⟨?_, hLowOut, by simp [hEq₁, hEq₂, observations_while_step, hLenA, hLenB]⟩
            simp only [HighStutterEquiv, hEq₁, hEq₂, observations_while_step]
            exact List.Forall₂.cons hLow' (forall₂_append (forall₂_tail hHSEa) (forall₂_tail hHSEb))
    · have hpc' : ¬ (pcC ⊔ bexpJoinC Γ b) ≤ A.1 := fun h => hb (le_trans le_sup_right h)
      have hSilent : ∀ M M' t, Execution (.while b (fill c a), M) t (.skip, M') →
          LowEquiv Γ (readLevel A) M M' ∧ observations Γ (readLevel A) t = [] := by
        intro M M' t hex
        suffices hGen : ∀ n M M' t, t.length ≤ n →
            Execution (.while b (fill c a), M) t (.skip, M') →
            LowEquiv Γ (readLevel A) M M' ∧ observations Γ (readLevel A) t = [] from
          hGen t.length M M' t (le_refl _) hex
        intro n
        induction n with
        | zero => intro _ _ t hlen hex'; cases hex' with | cons _ _ => simp at hlen
        | succ n ihN =>
          intro M M' t hlen hex'
          rcases execution_while_split hex' with ⟨_, rfl, rfl⟩ | ⟨t₁, t₂, N, _, _, _, hd, hw, hEq⟩
          · exact ⟨LowEquiv.refl _ _ _, by simp [observations, Visible]⟩
          · obtain ⟨hL₁, hO₁⟩ := highC_silent_context _ _ _ a hpc' hty M N t₁ hd
            obtain ⟨hL₂, hO₂⟩ := ihN N M' t₂ (by omega) hw
            exact ⟨hL₁.trans hL₂, by simp [hEq, observations_while_step, hO₁, hO₂]⟩
      obtain ⟨hL₁, hO₁⟩ := hSilent M₁ M₁' t₁ h₁
      obtain ⟨hL₂, hO₂⟩ := hSilent M₂ M₂' t₂ h₂
      refine ⟨?_, hL₁.symm.trans (hLow.trans hL₂), by simp [hO₁, hO₂]⟩
      simp only [HighStutterEquiv, hO₁, hO₂]
      exact List.Forall₂.cons hLow List.Forall₂.nil

private theorem prefix_split_cmd {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} :
    ∀ (pcC : C) (pcI : Option I) (d : Command (C × I)),
      CmdTyped Γ A pcC pcI d →
      ∀ M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂,
        LowEquiv Γ (readLevel A) M₁ M₂ →
        Execution (d, M₁) t₁ (.skip, M₁') →
        Execution (d, M₂) t₂ (.skip, M₂') →
        List.Forall₂ (LowEquiv Γ (readLevel A))
          (observations Γ (readLevel A) t₁ ++ suf₁)
          (observations Γ (readLevel A) t₂ ++ suf₂) →
        List.Forall₂ (LowEquiv Γ (readLevel A))
          (observations Γ (readLevel A) t₁) (observations Γ (readLevel A) t₂) ∧
        LowEquiv Γ (readLevel A) M₁' M₂' ∧
        List.Forall₂ (LowEquiv Γ (readLevel A)) suf₁ suf₂ := by
  intro pcC pcI d
  induction d generalizing pcC pcI with
  | skip =>
    intro _ M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂ hLow h₁ h₂ hfa
    obtain ⟨rfl, hq₁⟩ := execution_skip_inv h₁; obtain ⟨rfl, hq₂⟩ := execution_skip_inv h₂
    obtain rfl := (Prod.mk.inj hq₁).2; obtain rfl := (Prod.mk.inj hq₂).2
    simp only [observations_nil, List.nil_append] at hfa ⊢
    exact ⟨List.Forall₂.nil, hLow, hfa⟩
  | assign x e =>
    intro hty M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂ hLow h₁ h₂ hfa
    obtain ⟨rfl, rfl⟩ := execution_assign_inv h₁; obtain ⟨rfl, rfl⟩ := execution_assign_inv h₂
    by_cases hx : (Γ x).1 ≤ A.1
    · have hxVis : Visible Γ (readLevel A) (.assign x : Label (C × I)) := by
        simp [Visible, readLevel, Prod.le_def, le_top, hx]
      rw [observations_singleton_vis hxVis, observations_singleton_vis hxVis,
        List.cons_append, List.cons_append] at hfa
      rw [observations_singleton_vis hxVis, observations_singleton_vis hxVis]
      exact ⟨List.Forall₂.cons (forall₂_head hfa) List.Forall₂.nil, forall₂_head hfa, forall₂_tail hfa⟩
    · have hnvis : ¬ Visible Γ (readLevel A) (.assign x : Label (C × I)) := by
        simpa [Visible, readLevel, Prod.le_def, le_top] using hx
      rw [observations_singleton_nvis hnvis, observations_singleton_nvis hnvis,
        List.nil_append, List.nil_append] at hfa
      rw [observations_singleton_nvis hnvis, observations_singleton_nvis hnvis]
      have hLow' : LowEquiv Γ (readLevel A) (Function.update M₁ x (e.eval M₁))
          (Function.update M₂ x (e.eval M₂)) := lowEquiv_readLevel_iff.mpr fun z hz => by
        have hzx : z ≠ x := fun h : z = x => hx (h ▸ hz)
        simp [Function.update_of_ne hzx, lowEquiv_readLevel_iff.mp hLow z hz]
      exact ⟨List.Forall₂.nil, hLow', hfa⟩
  | declassify x e ℓ =>
    intro _ M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂ hLow h₁ h₂ hfa
    obtain ⟨rfl, rfl⟩ := execution_declassify_inv h₁; obtain ⟨rfl, rfl⟩ := execution_declassify_inv h₂
    by_cases hx : (Γ x).1 ≤ A.1
    · have hxVis : Visible Γ (readLevel A) (.declassify x ℓ : Label (C × I)) := by
        simp [Visible, readLevel, Prod.le_def, le_top, hx]
      rw [observations_singleton_vis hxVis, observations_singleton_vis hxVis,
        List.cons_append, List.cons_append] at hfa
      rw [observations_singleton_vis hxVis, observations_singleton_vis hxVis]
      exact ⟨List.Forall₂.cons (forall₂_head hfa) List.Forall₂.nil, forall₂_head hfa, forall₂_tail hfa⟩
    · have hnvis : ¬ Visible Γ (readLevel A) (.declassify x ℓ : Label (C × I)) := by
        simpa [Visible, readLevel, Prod.le_def, le_top] using hx
      rw [observations_singleton_nvis hnvis, observations_singleton_nvis hnvis,
        List.nil_append, List.nil_append] at hfa
      rw [observations_singleton_nvis hnvis, observations_singleton_nvis hnvis]
      have hLow' : LowEquiv Γ (readLevel A) (Function.update M₁ x (e.eval M₁))
          (Function.update M₂ x (e.eval M₂)) := lowEquiv_readLevel_iff.mpr fun z hz => by
        have hzx : z ≠ x := fun h : z = x => hx (h ▸ hz)
        simp [Function.update_of_ne hzx, lowEquiv_readLevel_iff.mp hLow z hz]
      exact ⟨List.Forall₂.nil, hLow', hfa⟩
  | seq d₁ d₂ ih₁ ih₂ =>
    intro hty M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂ hLow h₁ h₂ hfa
    obtain ⟨t₁₁, t₁₂, N₁, h₁a, h₁b, hObs₁⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₁
    obtain ⟨t₂₁, t₂₂, N₂, h₂a, h₂b, hObs₂⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₂
    rw [hObs₁, hObs₂, List.append_assoc, List.append_assoc] at hfa
    obtain ⟨hF₁, hLowN, hRest⟩ := ih₁ pcC pcI hty.1 M₁ M₂ N₁ N₂ t₁₁ t₂₁
      (observations Γ (readLevel A) t₁₂ ++ suf₁) (observations Γ (readLevel A) t₂₂ ++ suf₂)
      hLow h₁a h₂a hfa
    obtain ⟨hF₂, hLowOut, hSuf⟩ := ih₂ pcC pcI hty.2 N₁ N₂ M₁' M₂' t₁₂ t₂₂ suf₁ suf₂
      hLowN h₁b h₂b hRest
    exact ⟨by simp [hObs₁, hObs₂, forall₂_append hF₁ hF₂], hLowOut, hSuf⟩
  | ite b d₁ d₂ ih₁ ih₂ =>
    intro hty M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂ hLow h₁ h₂ hfa
    by_cases hb : bexpJoinC Γ b ≤ A.1
    · have hbEq : b.eval M₁ = b.eval M₂ := bexp_coincidence fun y hy =>
        lowEquiv_readLevel_iff.mp hLow y (le_trans (bexpJoinC_le_iff.mp hb y hy) (le_refl _))
      obtain ⟨t₁', ⟨hb₁, rfl, h₁'⟩ | ⟨hb₁, rfl, h₁'⟩⟩ := execution_ite_split h₁ <;>
      obtain ⟨t₂', ⟨hb₂, rfl, h₂'⟩ | ⟨hb₂, rfl, h₂'⟩⟩ := execution_ite_split h₂
      · simpa [observations_cons_internal] using ih₁ _ _ hty.1 M₁ M₂ M₁' M₂' t₁' t₂' suf₁ suf₂
          hLow h₁' h₂' (by simpa [observations_cons_internal] using hfa)
      · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
      · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
      · simpa [observations_cons_internal] using ih₂ _ _ hty.2 M₁ M₂ M₁' M₂' t₁' t₂' suf₁ suf₂
          hLow h₁' h₂' (by simpa [observations_cons_internal] using hfa)
    · have hpc' : ¬ (pcC ⊔ bexpJoinC Γ b) ≤ A.1 := fun h => hb (le_trans le_sup_right h)
      obtain ⟨t₁', ⟨_, rfl, h₁'⟩ | ⟨_, rfl, h₁'⟩⟩ := execution_ite_split h₁ <;>
      obtain ⟨t₂', ⟨_, rfl, h₂'⟩ | ⟨_, rfl, h₂'⟩⟩ := execution_ite_split h₂
      all_goals
        obtain ⟨hL₁, hO₁⟩ := highC_silent_cmd _ _ _ hpc' (by first | exact hty.1 | exact hty.2) _ _ _ h₁'
        obtain ⟨hL₂, hO₂⟩ := highC_silent_cmd _ _ _ hpc' (by first | exact hty.1 | exact hty.2) _ _ _ h₂'
        simp only [observations_cons_internal, hO₁, hO₂, List.nil_append] at hfa ⊢
        exact ⟨List.Forall₂.nil, hL₁.symm.trans (hLow.trans hL₂), hfa⟩
  | «while» b d ih =>
    intro hty M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂ hLow h₁ h₂ hfa
    by_cases hb : bexpJoinC Γ b ≤ A.1
    · suffices hGen : ∀ n M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂, t₁.length ≤ n →
          LowEquiv Γ (readLevel A) M₁ M₂ →
          Execution (.while b d, M₁) t₁ (.skip, M₁') →
          Execution (.while b d, M₂) t₂ (.skip, M₂') →
          List.Forall₂ (LowEquiv Γ (readLevel A))
            (observations Γ (readLevel A) t₁ ++ suf₁)
            (observations Γ (readLevel A) t₂ ++ suf₂) →
          List.Forall₂ (LowEquiv Γ (readLevel A))
            (observations Γ (readLevel A) t₁) (observations Γ (readLevel A) t₂) ∧
          LowEquiv Γ (readLevel A) M₁' M₂' ∧
          List.Forall₂ (LowEquiv Γ (readLevel A)) suf₁ suf₂ from
        hGen t₁.length M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂ (le_refl _) hLow h₁ h₂ hfa
      intro n
      induction n with
      | zero => intro M₁ _ M₁' _ t₁ _ _ _ hlen _ h₁' _; cases h₁' with | cons _ _ => simp at hlen
      | succ n ihN =>
        intro M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂ hlen hLow' h₁' h₂' hfa'
        have hbEq : b.eval M₁ = b.eval M₂ := bexp_coincidence fun y hy =>
          lowEquiv_readLevel_iff.mp hLow' y (le_trans (bexpJoinC_le_iff.mp hb y hy) (le_refl _))
        rcases execution_while_split h₁' with ⟨hb₁, rfl, rfl⟩ | ⟨t₁₁, t₁₂, N₁, hb₁, _, _, h₁a, h₁b, hEq₁⟩
        · rcases execution_while_split h₂' with ⟨_, rfl, rfl⟩ | ⟨_, _, _, hb₂, _⟩
          · simp only [observations_cons_internal, observations_nil, List.nil_append] at hfa' ⊢
            exact ⟨List.Forall₂.nil, hLow', hfa'⟩
          · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
        · rcases execution_while_split h₂' with ⟨hb₂, _⟩ | ⟨t₂₁, t₂₂, N₂, hb₂, _, _, h₂a, h₂b, hEq₂⟩
          · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
          · simp only [hEq₁, hEq₂, observations_while_step, List.append_assoc] at hfa' ⊢
            obtain ⟨hF₁, hLowN, hRest⟩ := ih _ _ hty M₁ M₂ N₁ N₂ t₁₁ t₂₁
              (observations Γ (readLevel A) t₁₂ ++ suf₁) (observations Γ (readLevel A) t₂₂ ++ suf₂)
              hLow' h₁a h₂a hfa'
            obtain ⟨hF₂, hLowOut, hSuf⟩ := ihN N₁ N₂ M₁' M₂' t₁₂ t₂₂ suf₁ suf₂ (by omega)
              hLowN h₁b h₂b hRest
            exact ⟨forall₂_append hF₁ hF₂, hLowOut, hSuf⟩
    · have hpc' : ¬ (pcC ⊔ bexpJoinC Γ b) ≤ A.1 := fun h => hb (le_trans le_sup_right h)
      have hSilent : ∀ M M' t, Execution (.while b d, M) t (.skip, M') →
          LowEquiv Γ (readLevel A) M M' ∧ observations Γ (readLevel A) t = [] := by
        intro M M' t hex
        suffices hGen : ∀ n M M' t, t.length ≤ n → Execution (.while b d, M) t (.skip, M') →
            LowEquiv Γ (readLevel A) M M' ∧ observations Γ (readLevel A) t = [] from
          hGen t.length M M' t (le_refl _) hex
        intro n
        induction n with
        | zero => intro _ _ t hlen hex'; cases hex' with | cons _ _ => simp at hlen
        | succ n ihN =>
          intro M M' t hlen hex'
          rcases execution_while_split hex' with ⟨_, rfl, rfl⟩ | ⟨t₁, t₂, N, _, _, _, hd, hw, hEq⟩
          · exact ⟨LowEquiv.refl _ _ _, by simp [observations, Visible]⟩
          · obtain ⟨hL₁, hO₁⟩ := highC_silent_cmd _ _ _ hpc' hty M N t₁ hd
            obtain ⟨hL₂, hO₂⟩ := ihN N M' t₂ (by omega) hw
            exact ⟨hL₁.trans hL₂, by simp [hEq, observations_while_step, hO₁, hO₂]⟩
      obtain ⟨hL₁, hO₁⟩ := hSilent M₁ M₁' t₁ h₁
      obtain ⟨hL₂, hO₂⟩ := hSilent M₂ M₂' t₂ h₂
      simp only [hO₁, hO₂, List.nil_append] at hfa ⊢
      exact ⟨List.Forall₂.nil, hL₁.symm.trans (hLow.trans hL₂), hfa⟩

private theorem prefix_split_context {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} :
    ∀ {n : Nat} (pcC : C) (pcI : Option I) (c : Context (C × I) n) (a : Fin n → Cmd),
      (∀ i, FairAttack Γ A (a i)) → ContextTyped Γ A pcC pcI c →
      ∀ M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂,
        LowEquiv Γ (readLevel A) M₁ M₂ →
        Execution (fill c a, M₁) t₁ (.skip, M₁') →
        Execution (fill c a, M₂) t₂ (.skip, M₂') →
        List.Forall₂ (LowEquiv Γ (readLevel A))
          (observations Γ (readLevel A) t₁ ++ suf₁)
          (observations Γ (readLevel A) t₂ ++ suf₂) →
        List.Forall₂ (LowEquiv Γ (readLevel A))
          (observations Γ (readLevel A) t₁) (observations Γ (readLevel A) t₂) ∧
        LowEquiv Γ (readLevel A) M₁' M₂' ∧
        List.Forall₂ (LowEquiv Γ (readLevel A)) suf₁ suf₂ := by
  intro n pcC pcI c
  induction c generalizing pcC pcI with
  | closed d =>
    intro _ _ hty M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂ hLow h₁ h₂ hfa
    exact prefix_split_cmd pcC pcI d hty M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂ hLow h₁ h₂ hfa
  | hole =>
    intro a ha _ M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂ hLow h₁ h₂ hfa
    obtain ⟨ℓ, hℓ₁, hℓ₂, hat⟩ := ha 0
    obtain ⟨_, _, hHSE, hLow', hLen⟩ := fairAttack_execution hℓ₁ hℓ₂ hat hLow h₁ h₂
    obtain ⟨hPre, hSuf⟩ := forall₂_split_of_same_len hfa hLen
    exact ⟨hPre, hLow', hSuf⟩
  | seq c₁ c₂ ih₁ ih₂ =>
    intro a ha hty M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂ hLow h₁ h₂ hfa
    obtain ⟨t₁₁, t₁₂, N₁, h₁a, h₁b, hObs₁⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₁
    obtain ⟨t₂₁, t₂₂, N₂, h₂a, h₂b, hObs₂⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₂
    rw [hObs₁, hObs₂, List.append_assoc, List.append_assoc] at hfa
    obtain ⟨hF₁, hLowN, hRest⟩ := ih₁ pcC pcI _ (fun i => ha _) hty.1 M₁ M₂ N₁ N₂ t₁₁ t₂₁
      (observations Γ (readLevel A) t₁₂ ++ suf₁) (observations Γ (readLevel A) t₂₂ ++ suf₂)
      hLow h₁a h₂a hfa
    obtain ⟨hF₂, hLowOut, hSuf⟩ := ih₂ pcC pcI _ (fun i => ha _) hty.2 N₁ N₂ M₁' M₂' t₁₂ t₂₂ suf₁ suf₂
      hLowN h₁b h₂b hRest
    exact ⟨by simp [hObs₁, hObs₂, forall₂_append hF₁ hF₂], hLowOut, hSuf⟩
  | ite b c₁ c₂ ih₁ ih₂ =>
    intro a ha hty M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂ hLow h₁ h₂ hfa
    by_cases hb : bexpJoinC Γ b ≤ A.1
    · have hbEq : b.eval M₁ = b.eval M₂ := bexp_coincidence fun y hy =>
        lowEquiv_readLevel_iff.mp hLow y (le_trans (bexpJoinC_le_iff.mp hb y hy) (le_refl _))
      obtain ⟨t₁', ⟨hb₁, rfl, h₁'⟩ | ⟨hb₁, rfl, h₁'⟩⟩ := execution_ite_split h₁ <;>
      obtain ⟨t₂', ⟨hb₂, rfl, h₂'⟩ | ⟨hb₂, rfl, h₂'⟩⟩ := execution_ite_split h₂
      · simpa [observations_cons_internal] using ih₁ _ _ _ (fun i => ha _) hty.1 M₁ M₂ M₁' M₂'
          t₁' t₂' suf₁ suf₂ hLow h₁' h₂' (by simpa [observations_cons_internal] using hfa)
      · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
      · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
      · simpa [observations_cons_internal] using ih₂ _ _ _ (fun i => ha _) hty.2 M₁ M₂ M₁' M₂'
          t₁' t₂' suf₁ suf₂ hLow h₁' h₂' (by simpa [observations_cons_internal] using hfa)
    · have hpc' : ¬ (pcC ⊔ bexpJoinC Γ b) ≤ A.1 := fun h => hb (le_trans le_sup_right h)
      obtain ⟨t₁', ⟨_, rfl, h₁'⟩ | ⟨_, rfl, h₁'⟩⟩ := execution_ite_split h₁ <;>
      obtain ⟨t₂', ⟨_, rfl, h₂'⟩ | ⟨_, rfl, h₂'⟩⟩ := execution_ite_split h₂
      all_goals
        obtain ⟨hL₁, hO₁⟩ :=
          highC_silent_context _ _ _ _ hpc' (by first | exact hty.1 | exact hty.2) _ _ _ h₁'
        obtain ⟨hL₂, hO₂⟩ :=
          highC_silent_context _ _ _ _ hpc' (by first | exact hty.1 | exact hty.2) _ _ _ h₂'
        simp only [observations_cons_internal, hO₁, hO₂, List.nil_append] at hfa ⊢
        exact ⟨List.Forall₂.nil, hL₁.symm.trans (hLow.trans hL₂), hfa⟩
  | «while» b c ih =>
    intro a ha hty M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂ hLow h₁ h₂ hfa
    by_cases hb : bexpJoinC Γ b ≤ A.1
    · suffices hGen : ∀ n M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂, t₁.length ≤ n →
          LowEquiv Γ (readLevel A) M₁ M₂ →
          Execution (.while b (fill c a), M₁) t₁ (.skip, M₁') →
          Execution (.while b (fill c a), M₂) t₂ (.skip, M₂') →
          List.Forall₂ (LowEquiv Γ (readLevel A))
            (observations Γ (readLevel A) t₁ ++ suf₁)
            (observations Γ (readLevel A) t₂ ++ suf₂) →
          List.Forall₂ (LowEquiv Γ (readLevel A))
            (observations Γ (readLevel A) t₁) (observations Γ (readLevel A) t₂) ∧
          LowEquiv Γ (readLevel A) M₁' M₂' ∧
          List.Forall₂ (LowEquiv Γ (readLevel A)) suf₁ suf₂ from
        hGen t₁.length M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂ (le_refl _) hLow h₁ h₂ hfa
      intro n
      induction n with
      | zero => intro M₁ _ M₁' _ t₁ _ _ _ hlen _ h₁' _; cases h₁' with | cons _ _ => simp at hlen
      | succ n ihN =>
        intro M₁ M₂ M₁' M₂' t₁ t₂ suf₁ suf₂ hlen hLow' h₁' h₂' hfa'
        have hbEq : b.eval M₁ = b.eval M₂ := bexp_coincidence fun y hy =>
          lowEquiv_readLevel_iff.mp hLow' y (le_trans (bexpJoinC_le_iff.mp hb y hy) (le_refl _))
        rcases execution_while_split h₁' with ⟨hb₁, rfl, rfl⟩ | ⟨t₁₁, t₁₂, N₁, hb₁, _, _, h₁a, h₁b, hEq₁⟩
        · rcases execution_while_split h₂' with ⟨_, rfl, rfl⟩ | ⟨_, _, _, hb₂, _⟩
          · simp only [observations_cons_internal, observations_nil, List.nil_append] at hfa' ⊢
            exact ⟨List.Forall₂.nil, hLow', hfa'⟩
          · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
        · rcases execution_while_split h₂' with ⟨hb₂, _⟩ | ⟨t₂₁, t₂₂, N₂, hb₂, _, _, h₂a, h₂b, hEq₂⟩
          · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
          · simp only [hEq₁, hEq₂, observations_while_step, List.append_assoc] at hfa' ⊢
            obtain ⟨hF₁, hLowN, hRest⟩ := ih _ _ a ha hty M₁ M₂ N₁ N₂ t₁₁ t₂₁
              (observations Γ (readLevel A) t₁₂ ++ suf₁) (observations Γ (readLevel A) t₂₂ ++ suf₂)
              hLow' h₁a h₂a hfa'
            obtain ⟨hF₂, hLowOut, hSuf⟩ := ihN N₁ N₂ M₁' M₂' t₁₂ t₂₂ suf₁ suf₂ (by omega)
              hLowN h₁b h₂b hRest
            exact ⟨forall₂_append hF₁ hF₂, hLowOut, hSuf⟩
    · have hpc' : ¬ (pcC ⊔ bexpJoinC Γ b) ≤ A.1 := fun h => hb (le_trans le_sup_right h)
      have hSilent : ∀ M M' t, Execution (.while b (fill c a), M) t (.skip, M') →
          LowEquiv Γ (readLevel A) M M' ∧ observations Γ (readLevel A) t = [] := by
        intro M M' t hex
        suffices hGen : ∀ n M M' t, t.length ≤ n →
            Execution (.while b (fill c a), M) t (.skip, M') →
            LowEquiv Γ (readLevel A) M M' ∧ observations Γ (readLevel A) t = [] from
          hGen t.length M M' t (le_refl _) hex
        intro n
        induction n with
        | zero => intro _ _ t hlen hex'; cases hex' with | cons _ _ => simp at hlen
        | succ n ihN =>
          intro M M' t hlen hex'
          rcases execution_while_split hex' with ⟨_, rfl, rfl⟩ | ⟨t₁, t₂, N, _, _, _, hd, hw, hEq⟩
          · exact ⟨LowEquiv.refl _ _ _, by simp [observations, Visible]⟩
          · obtain ⟨hL₁, hO₁⟩ := highC_silent_context _ _ _ a hpc' hty M N t₁ hd
            obtain ⟨hL₂, hO₂⟩ := ihN N M' t₂ (by omega) hw
            exact ⟨hL₁.trans hL₂, by simp [hEq, observations_while_step, hO₁, hO₂]⟩
      obtain ⟨hL₁, hO₁⟩ := hSilent M₁ M₁' t₁ h₁
      obtain ⟨hL₂, hO₂⟩ := hSilent M₂ M₂' t₂ h₂
      simp only [hO₁, hO₂, List.nil_append] at hfa ⊢
      exact ⟨List.Forall₂.nil, hL₁.symm.trans (hLow.trans hL₂), hfa⟩

private theorem strongIndist_seq_split {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I}
    {m k : Nat} {pcC : C} {pcI : Option I}
    {c₁ : Context (C × I) m} {c₂ : Context (C × I) k}
    {a₁ : Fin m → Cmd} {a₂ : Fin k → Cmd}
    (ha₁ : ∀ i, FairAttack Γ A (a₁ i)) (_ha₂ : ∀ i, FairAttack Γ A (a₂ i))
    (h₁ : ContextTyped Γ A pcC pcI c₁) (_h₂ : ContextTyped Γ A pcC pcI c₂)
    {M₁ M₂ : State} (hLow : LowEquiv Γ (readLevel A) M₁ M₂)
    (hS : StrongIndistinguishable Γ (readLevel A)
      (.seq (fill c₁ a₁) (fill c₂ a₂), M₁) (.seq (fill c₁ a₁) (fill c₂ a₂), M₂)) :
    ∃ t₁a t₁b t₂a t₂b N₁ N₂ M₁' M₂',
      Execution (fill c₁ a₁, M₁) t₁a (.skip, N₁) ∧
      Execution (fill c₂ a₂, N₁) t₁b (.skip, M₁') ∧
      Execution (fill c₁ a₁, M₂) t₂a (.skip, N₂) ∧
      Execution (fill c₂ a₂, N₂) t₂b (.skip, M₂') ∧
      LowEquiv Γ (readLevel A) N₁ N₂ ∧
      StrongIndistinguishable Γ (readLevel A) (fill c₁ a₁, M₁) (fill c₁ a₁, M₂) ∧
      StrongIndistinguishable Γ (readLevel A) (fill c₂ a₂, N₁) (fill c₂ a₂, N₂) := by
  obtain ⟨⟨t₁, M₁', hEx₁⟩, ⟨t₂, M₂', hEx₂⟩, hW⟩ := hS
  obtain ⟨t₁a, t₁b, N₁, h₁a, h₁b, hObs₁⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) hEx₁
  obtain ⟨t₂a, t₂b, N₂, h₂a, h₂b, hObs₂⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) hEx₂
  have hHSE := hW t₁ t₂ ⟨M₁', hEx₁⟩ ⟨M₂', hEx₂⟩
  simp only [HighStutterEquiv, hObs₁, hObs₂] at hHSE
  have hfa := forall₂_tail hHSE
  obtain ⟨hF₁, hLowN, hF₂⟩ := prefix_split_context pcC pcI c₁ a₁ ha₁ h₁
    M₁ M₂ N₁ N₂ t₁a t₂a (observations Γ (readLevel A) t₁b) (observations Γ (readLevel A) t₂b)
    hLow h₁a h₂a hfa
  refine ⟨t₁a, t₁b, t₂a, t₂b, N₁, N₂, M₁', M₂', h₁a, h₁b, h₂a, h₂b, hLowN, ?_, ?_⟩
  · refine ⟨⟨t₁a, N₁, h₁a⟩, ⟨t₂a, N₂, h₂a⟩, fun s₁ s₂ ⟨_, hs₁⟩ ⟨_, hs₂⟩ => ?_⟩
    obtain ⟨rfl, _⟩ := execution_deterministic hs₁ h₁a
    obtain ⟨rfl, _⟩ := execution_deterministic hs₂ h₂a
    exact List.Forall₂.cons hLow hF₁
  · refine ⟨⟨t₁b, M₁', h₁b⟩, ⟨t₂b, M₂', h₂b⟩, fun s₁ s₂ ⟨_, hs₁⟩ ⟨_, hs₂⟩ => ?_⟩
    obtain ⟨rfl, _⟩ := execution_deterministic hs₁ h₁b
    obtain ⟨rfl, _⟩ := execution_deterministic hs₂ h₂b
    exact List.Forall₂.cons hLowN hF₂

private theorem execution_seq_combine {L : Type*} {c₁ c₂ : Command L} {M N M' : State}
    {t₁ t₂ : List (Label L × Configuration L)}
    (h₁ : Execution (c₁, M) t₁ (.skip, N)) (h₂ : Execution (c₂, N) t₂ (.skip, M')) :
    Execution (.seq c₁ c₂, M)
      (t₁.map (mapSeq c₂) ++ (.internal, (c₂, N)) :: t₂) (.skip, M') := by
  generalize hS : (c₁, M) = q₁ at h₁
  generalize hE : (Command.skip, N) = q₂ at h₁
  induction h₁ generalizing c₁ M with
  | nil =>
    cases hS; cases hE
    exact Execution.cons (Step.seqSkip c₂ _) h₂
  | cons hs _ ih =>
    cases hS
    exact Execution.cons (Step.seqStep hs) (ih rfl hE)

private theorem execution_while_combine {L : Type*} {b : BExp} {c : Command L} {M N M' : State}
    (hb : b.eval M = true) {t₁ t₂ : List (Label L × Configuration L)}
    (h₁ : Execution (c, M) t₁ (.skip, N))
    (h₂ : Execution (.while b c, N) t₂ (.skip, M')) :
    Execution (.while b c, M)
      ((.internal, (.ite b (.seq c (.while b c)) .skip, M)) ::
       (.internal, (.seq c (.while b c), M)) ::
       (t₁.map (mapSeq (.while b c)) ++ (.internal, (.while b c, N)) :: t₂))
      (.skip, M') :=
  Execution.cons (Step.whileStep b c M)
    (Execution.cons (Step.iteTrue hb) (execution_seq_combine h₁ h₂))

private theorem execution_while_stop {L : Type*} {b : BExp} {c : Command L} {M : State}
    (hb : b.eval M = false) :
    Execution (.while b c, M)
      [(.internal, (.ite b (.seq c (.while b c)) .skip, M)), (.internal, (.skip, M))]
      (.skip, M) :=
  Execution.cons (Step.whileStep b c M)
    (Execution.cons (Step.iteFalse hb) (Execution.nil _))

private theorem strongIndist_while_split {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I}
    {m : Nat} {pcC : C} {pcI : Option I} {b : BExp} {c : Context (C × I) m}
    {a : Fin m → Cmd} (ha : ∀ i, FairAttack Γ A (a i))
    (hc : ContextTyped Γ A (pcC ⊔ bexpJoinC Γ b) (optJoin pcI (bexpJoinI Γ b)) c)
    {M₁ M₂ : State} (hLow : LowEquiv Γ (readLevel A) M₁ M₂)
    (hb₁ : b.eval M₁ = true) (hb₂ : b.eval M₂ = true)
    (hS : StrongIndistinguishable Γ (readLevel A)
      (.while b (fill c a), M₁) (.while b (fill c a), M₂)) :
    ∃ t₁a t₁b t₂a t₂b N₁ N₂ M₁' M₂',
      Execution (fill c a, M₁) t₁a (.skip, N₁) ∧
      Execution (.while b (fill c a), N₁) t₁b (.skip, M₁') ∧
      Execution (fill c a, M₂) t₂a (.skip, N₂) ∧
      Execution (.while b (fill c a), N₂) t₂b (.skip, M₂') ∧
      LowEquiv Γ (readLevel A) N₁ N₂ ∧
      StrongIndistinguishable Γ (readLevel A) (fill c a, M₁) (fill c a, M₂) ∧
      StrongIndistinguishable Γ (readLevel A)
        (.while b (fill c a), N₁) (.while b (fill c a), N₂) := by
  obtain ⟨⟨t₁, M₁', hEx₁⟩, ⟨t₂, M₂', hEx₂⟩, hW⟩ := hS
  rcases execution_while_split hEx₁ with ⟨hb₁', _⟩ | ⟨t₁a, t₁b, N₁, _, _, _, h₁a, h₁b, hEq₁⟩
  · exact absurd (hb₁.symm.trans hb₁') (by decide)
  rcases execution_while_split hEx₂ with ⟨hb₂', _⟩ | ⟨t₂a, t₂b, N₂, _, _, _, h₂a, h₂b, hEq₂⟩
  · exact absurd (hb₂.symm.trans hb₂') (by decide)
  have hHSE := hW t₁ t₂ ⟨M₁', hEx₁⟩ ⟨M₂', hEx₂⟩
  simp only [HighStutterEquiv, hEq₁, hEq₂, observations_while_step] at hHSE
  have hfa := forall₂_tail hHSE
  obtain ⟨hF₁, hLowN, hF₂⟩ := prefix_split_context (pcC ⊔ bexpJoinC Γ b) (optJoin pcI (bexpJoinI Γ b))
    c a ha hc M₁ M₂ N₁ N₂ t₁a t₂a
    (observations Γ (readLevel A) t₁b) (observations Γ (readLevel A) t₂b)
    hLow h₁a h₂a hfa
  refine ⟨t₁a, t₁b, t₂a, t₂b, N₁, N₂, M₁', M₂', h₁a, h₁b, h₂a, h₂b, hLowN, ?_, ?_⟩
  · refine ⟨⟨t₁a, N₁, h₁a⟩, ⟨t₂a, N₂, h₂a⟩, fun s₁ s₂ ⟨_, hs₁⟩ ⟨_, hs₂⟩ => ?_⟩
    obtain ⟨rfl, _⟩ := execution_deterministic hs₁ h₁a
    obtain ⟨rfl, _⟩ := execution_deterministic hs₂ h₂a
    exact List.Forall₂.cons hLow hF₁
  · refine ⟨⟨t₁b, M₁', h₁b⟩, ⟨t₂b, M₂', h₂b⟩, fun s₁ s₂ ⟨_, hs₁⟩ ⟨_, hs₂⟩ => ?_⟩
    obtain ⟨rfl, _⟩ := execution_deterministic hs₁ h₁b
    obtain ⟨rfl, _⟩ := execution_deterministic hs₂ h₂b
    exact List.Forall₂.cons hLowN hF₂

private theorem robust_cmd_aux {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} :
    ∀ (pcC : C) (pcI : Option I) (d : Command (C × I)),
      CmdTyped Γ A pcC pcI d →
      ∀ M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b,
        LowEquiv Γ (readLevel A) M₁a M₂a →
        LowEquiv Γ (readLevel A) M₁b M₂b →
        TrustEquiv Γ A M₁a M₁b →
        TrustEquiv Γ A M₂a M₂b →
        StrongIndistinguishable Γ (readLevel A) (d, M₁a) (d, M₂a) →
        Execution (d, M₁b) t₁b (.skip, M₁b') →
        Execution (d, M₂b) t₂b (.skip, M₂b') →
        HighStutterEquiv Γ (readLevel A) (d, M₁b) (d, M₂b) t₁b t₂b ∧
        LowEquiv Γ (readLevel A) M₁b' M₂b' ∧
        ∃ t₁a t₂a M₁a' M₂a',
          Execution (d, M₁a) t₁a (.skip, M₁a') ∧ Execution (d, M₂a) t₂a (.skip, M₂a') ∧
          LowEquiv Γ (readLevel A) M₁a' M₂a' ∧
          TrustEquiv Γ A M₁a' M₁b' ∧ TrustEquiv Γ A M₂a' M₂b' := by
  intro pcC pcI d
  induction d generalizing pcC pcI with
  | skip =>
    intro _ M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b hLa hLb hT₁ hT₂ _ h₁b h₂b
    obtain ⟨rfl, hqb₁⟩ := execution_skip_inv h₁b; obtain ⟨rfl, hqb₂⟩ := execution_skip_inv h₂b
    obtain rfl := (Prod.mk.inj hqb₁).2; obtain rfl := (Prod.mk.inj hqb₂).2
    exact ⟨by simp [HighStutterEquiv, observations, hLb], hLb,
      [], [], M₁a, M₂a, Execution.nil _, Execution.nil _, hLa, hT₁, hT₂⟩
  | assign x e =>
    intro hty M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b hLa hLb hT₁ hT₂ _ h₁b h₂b
    obtain ⟨rfl, rfl⟩ := execution_assign_inv h₁b; obtain ⟨rfl, rfl⟩ := execution_assign_inv h₂b
    have h₁a : Execution (L := C × I) (.assign x e, M₁a) _ (.skip, Function.update M₁a x (e.eval M₁a)) :=
      Execution.cons (Step.assign M₁a x e) (Execution.nil _)
    have h₂a : Execution (L := C × I) (.assign x e, M₂a) _ (.skip, Function.update M₂a x (e.eval M₂a)) :=
      Execution.cons (Step.assign M₂a x e) (Execution.nil _)
    have hT₁' := trustEquiv_cmd pcC pcI (.assign x e) hty M₁a M₁b _ _ _ _ hT₁ h₁a
      (Execution.cons (Step.assign M₁b x e) (Execution.nil _))
    have hT₂' := trustEquiv_cmd pcC pcI (.assign x e) hty M₂a M₂b _ _ _ _ hT₂ h₂a
      (Execution.cons (Step.assign M₂b x e) (Execution.nil _))
    by_cases hx : (Γ x).1 ≤ A.1
    · have heEq : e.eval M₁b = e.eval M₂b := aexp_coincidence fun y hy =>
        lowEquiv_readLevel_iff.mp hLb y (le_trans (aexpJoinC_le_iff.mp hty.1.2 y hy) hx)
      have heEqA : e.eval M₁a = e.eval M₂a := aexp_coincidence fun y hy =>
        lowEquiv_readLevel_iff.mp hLa y (le_trans (aexpJoinC_le_iff.mp hty.1.2 y hy) hx)
      have hxVis : Visible Γ (readLevel A) (.assign x : Label (C × I)) := by
        simp [Visible, readLevel, Prod.le_def, le_top, hx]
      have hLb' := LowEquiv.update (y := x) hLb fun _ => heEq
      have hLa' := LowEquiv.update (y := x) hLa fun _ => heEqA
      refine ⟨?_, hLb', _, _, _, _, h₁a, h₂a, hLa', hT₁', hT₂'⟩
      rw [HighStutterEquiv, observations_singleton_vis hxVis, observations_singleton_vis hxVis]
      exact List.Forall₂.cons hLb (List.Forall₂.cons hLb' List.Forall₂.nil)
    · have hnvis : ¬ Visible Γ (readLevel A) (.assign x : Label (C × I)) := by
        simpa [Visible, readLevel, Prod.le_def, le_top] using hx
      have hLb' : LowEquiv Γ (readLevel A) (Function.update M₁b x (e.eval M₁b))
          (Function.update M₂b x (e.eval M₂b)) := lowEquiv_readLevel_iff.mpr fun z hz => by
        simp [Function.update_of_ne (fun h : z = x => hx (h ▸ hz)), lowEquiv_readLevel_iff.mp hLb z hz]
      have hLa' : LowEquiv Γ (readLevel A) (Function.update M₁a x (e.eval M₁a))
          (Function.update M₂a x (e.eval M₂a)) := lowEquiv_readLevel_iff.mpr fun z hz => by
        simp [Function.update_of_ne (fun h : z = x => hx (h ▸ hz)), lowEquiv_readLevel_iff.mp hLa z hz]
      refine ⟨?_, hLb', _, _, _, _, h₁a, h₂a, hLa', hT₁', hT₂'⟩
      rw [HighStutterEquiv, observations_singleton_nvis hnvis, observations_singleton_nvis hnvis]
      exact List.Forall₂.cons hLb List.Forall₂.nil
  | declassify x e ℓ =>
    intro hty M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b hLa hLb hT₁ hT₂ hS h₁b h₂b
    obtain ⟨rfl, rfl⟩ := execution_declassify_inv h₁b; obtain ⟨rfl, rfl⟩ := execution_declassify_inv h₂b
    have h₁a : Execution (.declassify x e ℓ, M₁a) _ (.skip, Function.update M₁a x (e.eval M₁a)) :=
      Execution.cons (Step.declassify M₁a x e ℓ) (Execution.nil _)
    have h₂a : Execution (.declassify x e ℓ, M₂a) _ (.skip, Function.update M₂a x (e.eval M₂a)) :=
      Execution.cons (Step.declassify M₂a x e ℓ) (Execution.nil _)
    have he₁ : e.eval M₁a = e.eval M₁b := aexp_coincidence fun y hy => hT₁ y (hty.2.2.2.2 y hy)
    have he₂ : e.eval M₂a = e.eval M₂b := aexp_coincidence fun y hy => hT₂ y (hty.2.2.2.2 y hy)
    have hT₁' := trustEquiv_cmd pcC pcI (.declassify x e ℓ) hty M₁a M₁b _ _ _ _ hT₁ h₁a
      (Execution.cons (Step.declassify M₁b x e ℓ) (Execution.nil _))
    have hT₂' := trustEquiv_cmd pcC pcI (.declassify x e ℓ) hty M₂a M₂b _ _ _ _ hT₂ h₂a
      (Execution.cons (Step.declassify M₂b x e ℓ) (Execution.nil _))
    by_cases hx : (Γ x).1 ≤ A.1
    · have hHSEa := hS.2.2 _ _ ⟨_, h₁a⟩ ⟨_, h₂a⟩
      have hxVis : Visible Γ (readLevel A) (.declassify x ℓ : Label (C × I)) := by
        simp [Visible, readLevel, Prod.le_def, le_top, hx]
      rw [HighStutterEquiv, observations_singleton_vis hxVis, observations_singleton_vis hxVis] at hHSEa
      have hLa' := forall₂_head (forall₂_tail hHSEa)
      have heEqA : e.eval M₁a = e.eval M₂a := by simpa using lowEquiv_readLevel_iff.mp hLa' x hx
      have heEqB : e.eval M₁b = e.eval M₂b := he₁.symm.trans (heEqA.trans he₂)
      have hLb' := LowEquiv.update (y := x) hLb fun _ => heEqB
      refine ⟨?_, hLb', _, _, _, _, h₁a, h₂a, hLa', hT₁', hT₂'⟩
      rw [HighStutterEquiv, observations_singleton_vis hxVis, observations_singleton_vis hxVis]
      exact List.Forall₂.cons hLb (List.Forall₂.cons hLb' List.Forall₂.nil)
    · have hnvis : ¬ Visible Γ (readLevel A) (.declassify x ℓ : Label (C × I)) := by
        simpa [Visible, readLevel, Prod.le_def, le_top] using hx
      have hLb' : LowEquiv Γ (readLevel A) (Function.update M₁b x (e.eval M₁b))
          (Function.update M₂b x (e.eval M₂b)) := lowEquiv_readLevel_iff.mpr fun z hz => by
        simp [Function.update_of_ne (fun h : z = x => hx (h ▸ hz)), lowEquiv_readLevel_iff.mp hLb z hz]
      have hLa' : LowEquiv Γ (readLevel A) (Function.update M₁a x (e.eval M₁a))
          (Function.update M₂a x (e.eval M₂a)) := lowEquiv_readLevel_iff.mpr fun z hz => by
        simp [Function.update_of_ne (fun h : z = x => hx (h ▸ hz)), lowEquiv_readLevel_iff.mp hLa z hz]
      refine ⟨?_, hLb', _, _, _, _, h₁a, h₂a, hLa', hT₁', hT₂'⟩
      rw [HighStutterEquiv, observations_singleton_nvis hnvis, observations_singleton_nvis hnvis]
      exact List.Forall₂.cons hLb List.Forall₂.nil
  | seq d₁ d₂ ih₁ ih₂ =>
    intro hty M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b hLa hLb hT₁ hT₂ hS h₁b h₂b
    have h₁S : ContextTyped Γ A pcC pcI (.closed d₁) := hty.1
    have h₂S : ContextTyped Γ A pcC pcI (.closed d₂) := hty.2
    obtain ⟨t₁a₁, t₁a₂, t₂a₁, t₂a₂, N₁a, N₂a, M₁a', M₂a', h₁a₁, h₁a₂, h₂a₁, h₂a₂, hLowNa, hS₁, hS₂⟩ :=
      strongIndist_seq_split (Γ := Γ) (A := A) (a₁ := Fin.elim0) (a₂ := Fin.elim0)
        (fun i => i.elim0) (fun i => i.elim0) h₁S h₂S hLa (by simpa [fill] using hS)
    obtain ⟨t₁b₁, t₁b₂, N₁b, h₁b₁, h₁b₂, hObs₁⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₁b
    obtain ⟨t₂b₁, t₂b₂, N₂b, h₂b₁, h₂b₂, hObs₂⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₂b
    obtain ⟨hHSE₁, hLowNb, s₁a, s₂a, P₁a, P₂a, hs₁a, hs₂a, _, hTN₁, hTN₂⟩ :=
      ih₁ pcC pcI hty.1 M₁a M₂a M₁b M₂b N₁b N₂b t₁b₁ t₂b₁ hLa hLb hT₁ hT₂
        (by simpa [fill] using hS₁) h₁b₁ h₂b₁
    obtain ⟨rfl, rfl⟩ := execution_deterministic h₁a₁ hs₁a
    obtain ⟨rfl, rfl⟩ := execution_deterministic h₂a₁ hs₂a
    obtain ⟨hHSE₂, hLowOut, s₁b, s₂b, P₁b, P₂b, hs₁b, hs₂b, hLowOutA, hT₁', hT₂'⟩ :=
      ih₂ pcC pcI hty.2 N₁a N₂a N₁b N₂b M₁b' M₂b' t₁b₂ t₂b₂ hLowNa hLowNb hTN₁ hTN₂
        (by simpa [fill] using hS₂) h₁b₂ h₂b₂
    refine ⟨?_, hLowOut, _, _, P₁b, P₂b, execution_seq_combine h₁a₁ hs₁b,
      execution_seq_combine h₂a₁ hs₂b, hLowOutA, hT₁', hT₂'⟩
    simp only [HighStutterEquiv, hObs₁, hObs₂]
    exact List.Forall₂.cons hLb (forall₂_append (forall₂_tail hHSE₁) (forall₂_tail hHSE₂))
  | ite b d₁ d₂ ih₁ ih₂ =>
    intro hty M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b hLa hLb hT₁ hT₂ hS h₁b h₂b
    obtain ⟨⟨t₁a₀, M₁a', hEx₁a₀⟩, ⟨t₂a₀, M₂a', hEx₂a₀⟩, hWa⟩ := hS
    by_cases hpc : bexpJoinC Γ b ≤ A.1
    · have hbEq_a : b.eval M₁a = b.eval M₂a := bexp_coincidence fun y hy =>
        lowEquiv_readLevel_iff.mp hLa y (le_trans (bexpJoinC_le_iff.mp hpc y hy) (le_refl _))
      have hbEq_b : b.eval M₁b = b.eval M₂b := bexp_coincidence fun y hy =>
        lowEquiv_readLevel_iff.mp hLb y (le_trans (bexpJoinC_le_iff.mp hpc y hy) (le_refl _))
      by_cases htrust : optTrusted A (bexpJoinI Γ b)
      · have hbEq₁ : b.eval M₁a = b.eval M₁b :=
          bexp_coincidence fun y hy => hT₁ y (bexpJoinI_occurs_trust htrust hy)
        obtain ⟨t₁b', ⟨hb₁b, rfl, h₁b'⟩ | ⟨hb₁b, rfl, h₁b'⟩⟩ := execution_ite_split h₁b <;>
        obtain ⟨t₂b', ⟨hb₂b, rfl, h₂b'⟩ | ⟨hb₂b, rfl, h₂b'⟩⟩ := execution_ite_split h₂b
        · obtain ⟨t₁a', ⟨hb₁a, rfl, h₁a'⟩ | ⟨hb₁a, rfl, _⟩⟩ := execution_ite_split hEx₁a₀
          · obtain ⟨t₂a', ⟨hb₂a, rfl, h₂a'⟩ | ⟨hb₂a, rfl, _⟩⟩ := execution_ite_split hEx₂a₀
            · have hS' : StrongIndistinguishable Γ (readLevel A) (d₁, M₁a) (d₁, M₂a) := by
                refine ⟨⟨t₁a', M₁a', h₁a'⟩, ⟨t₂a', M₂a', h₂a'⟩, fun s₁ s₂ ⟨_, hs₁⟩ ⟨_, hs₂⟩ => ?_⟩
                obtain ⟨rfl, _⟩ := execution_deterministic hs₁ h₁a'
                obtain ⟨rfl, _⟩ := execution_deterministic hs₂ h₂a'
                simpa [HighStutterEquiv, observations_cons_internal] using
                  hWa _ _ ⟨_, hEx₁a₀⟩ ⟨_, hEx₂a₀⟩
              obtain ⟨hHSE, hLbOut, s₁a, s₂a, P₁a, P₂a, hs₁a, hs₂a, hLaOut, hT₁', hT₂'⟩ :=
                ih₁ _ _ hty.1 M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b' t₂b' hLa hLb hT₁ hT₂ hS' h₁b' h₂b'
              refine ⟨by simpa [HighStutterEquiv, observations_cons_internal] using hHSE, hLbOut,
                _, _, P₁a, P₂a, Execution.cons (Step.iteTrue hb₁a) hs₁a,
                Execution.cons (Step.iteTrue hb₂a) hs₂a, hLaOut, hT₁', hT₂'⟩
            · exact absurd (hb₁a.symm.trans (hbEq_a.trans hb₂a)) (by decide)
          · exact absurd (hb₁b.symm.trans (hbEq₁.symm.trans hb₁a)) (by decide)
        · exact absurd (hb₁b.symm.trans (hbEq_b.trans hb₂b)) (by decide)
        · exact absurd (hb₁b.symm.trans (hbEq_b.trans hb₂b)) (by decide)
        · obtain ⟨t₁a', ⟨hb₁a, rfl, _⟩ | ⟨hb₁a, rfl, h₁a'⟩⟩ := execution_ite_split hEx₁a₀
          · exact absurd (hb₁b.symm.trans (hbEq₁.symm.trans hb₁a)) (by decide)
          · obtain ⟨t₂a', ⟨hb₂a, rfl, _⟩ | ⟨hb₂a, rfl, h₂a'⟩⟩ := execution_ite_split hEx₂a₀
            · exact absurd (hb₁a.symm.trans (hbEq_a.trans hb₂a)) (by decide)
            · have hS' : StrongIndistinguishable Γ (readLevel A) (d₂, M₁a) (d₂, M₂a) := by
                refine ⟨⟨t₁a', M₁a', h₁a'⟩, ⟨t₂a', M₂a', h₂a'⟩, fun s₁ s₂ ⟨_, hs₁⟩ ⟨_, hs₂⟩ => ?_⟩
                obtain ⟨rfl, _⟩ := execution_deterministic hs₁ h₁a'
                obtain ⟨rfl, _⟩ := execution_deterministic hs₂ h₂a'
                simpa [HighStutterEquiv, observations_cons_internal] using
                  hWa _ _ ⟨_, hEx₁a₀⟩ ⟨_, hEx₂a₀⟩
              obtain ⟨hHSE, hLbOut, s₁a, s₂a, P₁a, P₂a, hs₁a, hs₂a, hLaOut, hT₁', hT₂'⟩ :=
                ih₂ _ _ hty.2 M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b' t₂b' hLa hLb hT₁ hT₂ hS' h₁b' h₂b'
              refine ⟨by simpa [HighStutterEquiv, observations_cons_internal] using hHSE, hLbOut,
                _, _, P₁a, P₂a, Execution.cons (Step.iteFalse hb₁a) hs₁a,
                Execution.cons (Step.iteFalse hb₂a) hs₂a, hLaOut, hT₁', hT₂'⟩
      · have hpi' := not_optTrusted_optJoin_right pcI (bexpJoinI Γ b) htrust
        have hT₁' := trustEquiv_cmd pcC pcI (.ite b d₁ d₂) hty M₁a M₁b M₁a' M₁b' t₁a₀ t₁b hT₁ hEx₁a₀ h₁b
        have hT₂' := trustEquiv_cmd pcC pcI (.ite b d₁ d₂) hty M₂a M₂b M₂a' M₂b' t₂a₀ t₂b hT₂ hEx₂a₀ h₂b
        have hLaOut : LowEquiv Γ (readLevel A) M₁a' M₂a' := by
          obtain ⟨t₁a', ⟨hb₁a, _, h₁a'⟩ | ⟨hb₁a, _, h₁a'⟩⟩ := execution_ite_split hEx₁a₀ <;>
          obtain ⟨t₂a', ⟨hb₂a, _, h₂a'⟩ | ⟨hb₂a, _, h₂a'⟩⟩ := execution_ite_split hEx₂a₀
          · exact (noDeclass_cmd _ _ d₁ hpi' hty.1 M₁a M₂a M₁a' M₂a' t₁a' t₂a' hLa h₁a' h₂a').2.1
          · exact absurd (hb₁a.symm.trans (hbEq_a.trans hb₂a)) (by decide)
          · exact absurd (hb₁a.symm.trans (hbEq_a.trans hb₂a)) (by decide)
          · exact (noDeclass_cmd _ _ d₂ hpi' hty.2 M₁a M₂a M₁a' M₂a' t₁a' t₂a' hLa h₁a' h₂a').2.1
        obtain ⟨t₁b', ⟨hb₁b, rfl, h₁b'⟩ | ⟨hb₁b, rfl, h₁b'⟩⟩ := execution_ite_split h₁b <;>
        obtain ⟨t₂b', ⟨hb₂b, rfl, h₂b'⟩ | ⟨hb₂b, rfl, h₂b'⟩⟩ := execution_ite_split h₂b
        · obtain ⟨hHSEb, hLbOut, _⟩ := noDeclass_cmd _ _ d₁ hpi' hty.1 M₁b M₂b M₁b' M₂b' t₁b' t₂b' hLb h₁b' h₂b'
          exact ⟨by simpa [HighStutterEquiv, observations_cons_internal] using hHSEb, hLbOut,
            t₁a₀, t₂a₀, M₁a', M₂a', hEx₁a₀, hEx₂a₀, hLaOut, hT₁', hT₂'⟩
        · exact absurd (hb₁b.symm.trans (hbEq_b.trans hb₂b)) (by decide)
        · exact absurd (hb₁b.symm.trans (hbEq_b.trans hb₂b)) (by decide)
        · obtain ⟨hHSEb, hLbOut, _⟩ := noDeclass_cmd _ _ d₂ hpi' hty.2 M₁b M₂b M₁b' M₂b' t₁b' t₂b' hLb h₁b' h₂b'
          exact ⟨by simpa [HighStutterEquiv, observations_cons_internal] using hHSEb, hLbOut,
            t₁a₀, t₂a₀, M₁a', M₂a', hEx₁a₀, hEx₂a₀, hLaOut, hT₁', hT₂'⟩
    · have hpc' : ¬ (pcC ⊔ bexpJoinC Γ b) ≤ A.1 := fun h => hpc (le_trans le_sup_right h)
      have hT₁' := trustEquiv_cmd pcC pcI (.ite b d₁ d₂) hty M₁a M₁b M₁a' M₁b' t₁a₀ t₁b hT₁ hEx₁a₀ h₁b
      have hT₂' := trustEquiv_cmd pcC pcI (.ite b d₁ d₂) hty M₂a M₂b M₂a' M₂b' t₂a₀ t₂b hT₂ hEx₂a₀ h₂b
      have hLaOut : LowEquiv Γ (readLevel A) M₁a' M₂a' := by
        obtain ⟨t₁a', ⟨_, _, h₁a'⟩ | ⟨_, _, h₁a'⟩⟩ := execution_ite_split hEx₁a₀ <;>
        obtain ⟨t₂a', ⟨_, _, h₂a'⟩ | ⟨_, _, h₂a'⟩⟩ := execution_ite_split hEx₂a₀
        all_goals
          exact (highC_silent_cmd _ _ _ hpc' (by first | exact hty.1 | exact hty.2) _ _ _ h₁a').1.symm.trans
            (hLa.trans (highC_silent_cmd _ _ _ hpc' (by first | exact hty.1 | exact hty.2) _ _ _ h₂a').1)
      obtain ⟨t₁b', ⟨_, rfl, h₁b'⟩ | ⟨_, rfl, h₁b'⟩⟩ := execution_ite_split h₁b <;>
      obtain ⟨t₂b', ⟨_, rfl, h₂b'⟩ | ⟨_, rfl, h₂b'⟩⟩ := execution_ite_split h₂b
      all_goals
        obtain ⟨hL₁, hO₁⟩ := highC_silent_cmd _ _ _ hpc' (by first | exact hty.1 | exact hty.2) _ _ _ h₁b'
        obtain ⟨hL₂, hO₂⟩ := highC_silent_cmd _ _ _ hpc' (by first | exact hty.1 | exact hty.2) _ _ _ h₂b'
        refine ⟨?_, hL₁.symm.trans (hLb.trans hL₂), t₁a₀, t₂a₀, M₁a', M₂a', hEx₁a₀, hEx₂a₀, hLaOut, hT₁', hT₂'⟩
        simp only [HighStutterEquiv, observations_cons_internal, hO₁, hO₂]
        exact List.Forall₂.cons hLb List.Forall₂.nil
  | «while» b d ih =>
    intro hty M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b hLa hLb hT₁ hT₂ hS h₁b h₂b
    have ⟨⟨t₁a₀, M₁a', hEx₁a₀⟩, ⟨t₂a₀, M₂a', hEx₂a₀⟩, hWa⟩ := hS
    by_cases hpc : bexpJoinC Γ b ≤ A.1
    · by_cases htrust : optTrusted A (bexpJoinI Γ b)
      · suffices hGen : ∀ n M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b, t₁b.length ≤ n →
            LowEquiv Γ (readLevel A) M₁a M₂a → LowEquiv Γ (readLevel A) M₁b M₂b →
            TrustEquiv Γ A M₁a M₁b → TrustEquiv Γ A M₂a M₂b →
            StrongIndistinguishable Γ (readLevel A) (.while b d, M₁a) (.while b d, M₂a) →
            Execution (.while b d, M₁b) t₁b (.skip, M₁b') →
            Execution (.while b d, M₂b) t₂b (.skip, M₂b') →
            HighStutterEquiv Γ (readLevel A) (.while b d, M₁b) (.while b d, M₂b) t₁b t₂b ∧
            LowEquiv Γ (readLevel A) M₁b' M₂b' ∧
            ∃ t₁a t₂a M₁a' M₂a',
              Execution (.while b d, M₁a) t₁a (.skip, M₁a') ∧
              Execution (.while b d, M₂a) t₂a (.skip, M₂a') ∧
              LowEquiv Γ (readLevel A) M₁a' M₂a' ∧
              TrustEquiv Γ A M₁a' M₁b' ∧ TrustEquiv Γ A M₂a' M₂b' from
          hGen t₁b.length M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b (le_refl _) hLa hLb hT₁ hT₂ hS h₁b h₂b
        intro n
        induction n with
        | zero =>
          intro _ _ _ _ _ _ t₁ _ hlen _ _ _ _ _ h₁' _
          cases h₁' with | cons _ _ => simp at hlen
        | succ n ihN =>
          intro M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b hlen hLa' hLb' hT₁' hT₂' hS' h₁b' h₂b'
          have hbEq_a : b.eval M₁a = b.eval M₂a := bexp_coincidence fun y hy =>
            lowEquiv_readLevel_iff.mp hLa' y (le_trans (bexpJoinC_le_iff.mp hpc y hy) (le_refl _))
          have hbEq_b : b.eval M₁b = b.eval M₂b := bexp_coincidence fun y hy =>
            lowEquiv_readLevel_iff.mp hLb' y (le_trans (bexpJoinC_le_iff.mp hpc y hy) (le_refl _))
          have hbEq₁ : b.eval M₁a = b.eval M₁b :=
            bexp_coincidence fun y hy => hT₁' y (bexpJoinI_occurs_trust htrust hy)
          rcases execution_while_split h₁b' with
            ⟨hb₁b, rfl, rfl⟩ | ⟨t₁b₁, t₁b₂, N₁b, hb₁b, _, _, h₁b₁, h₁b₂, hEq₁⟩
          · rcases execution_while_split h₂b' with ⟨_, rfl, rfl⟩ | ⟨_, _, _, hb₂b, _⟩
            · exact ⟨by simp [HighStutterEquiv, observations, Visible, hLb'], hLb',
                _, _, M₁a, M₂a, execution_while_stop (hbEq₁.trans hb₁b),
                execution_while_stop ((hbEq_a.symm.trans hbEq₁).trans hb₁b), hLa', hT₁', hT₂'⟩
            · exact absurd (hb₁b.symm.trans (hbEq_b.trans hb₂b)) (by decide)
          · rcases execution_while_split h₂b' with ⟨hb₂b, _⟩ |
                ⟨t₂b₁, t₂b₂, N₂b, hb₂b, _, _, h₂b₁, h₂b₂, hEq₂⟩
            · exact absurd (hb₁b.symm.trans (hbEq_b.trans hb₂b)) (by decide)
            · have hb₁a : b.eval M₁a = true := hbEq₁.trans hb₁b
              have hb₂a : b.eval M₂a = true := (hbEq_a.symm.trans hb₁a)
              obtain ⟨t₁a₁, t₁a₂, t₂a₁, t₂a₂, N₁a, N₂a, P₁a, P₂a,
                h₁a₁, h₁a₂, h₂a₁, h₂a₂, hLowNa, hSd, hSw⟩ :=
                strongIndist_while_split (Γ := Γ) (A := A) (c := .closed d) (a := Fin.elim0)
                  (fun i => i.elim0) hty hLa' hb₁a hb₂a hS'
              obtain ⟨hHSE₁, hLowNb, s₁a, s₂a, R₁a, R₂a, hs₁a, hs₂a, _, hTN₁, hTN₂⟩ :=
                ih _ _ hty M₁a M₂a M₁b M₂b N₁b N₂b t₁b₁ t₂b₁ hLa' hLb' hT₁' hT₂' hSd h₁b₁ h₂b₁
              obtain ⟨rfl, rfl⟩ := execution_deterministic h₁a₁ hs₁a
              obtain ⟨rfl, rfl⟩ := execution_deterministic h₂a₁ hs₂a
              obtain ⟨hHSE₂, hLbOut, s₁b, s₂b, Q₁a, Q₂a, hs₁b, hs₂b, hLaOut, hT₁'', hT₂''⟩ :=
                ihN N₁a N₂a N₁b N₂b M₁b' M₂b' t₁b₂ t₂b₂ (by omega) hLowNa hLowNb hTN₁ hTN₂ hSw h₁b₂ h₂b₂
              refine ⟨?_, hLbOut, _, _, Q₁a, Q₂a,
                execution_while_combine hb₁a h₁a₁ hs₁b,
                execution_while_combine hb₂a h₂a₁ hs₂b, hLaOut, hT₁'', hT₂''⟩
              simp only [HighStutterEquiv, hEq₁, hEq₂, observations_while_step]
              exact List.Forall₂.cons hLb' (forall₂_append (forall₂_tail hHSE₁) (forall₂_tail hHSE₂))
      · have hpi' := not_optTrusted_optJoin_right pcI (bexpJoinI Γ b) htrust
        have hT₁' := trustEquiv_cmd pcC pcI (.while b d) hty M₁a M₁b M₁a' M₁b' t₁a₀ t₁b hT₁ hEx₁a₀ h₁b
        have hT₂' := trustEquiv_cmd pcC pcI (.while b d) hty M₂a M₂b M₂a' M₂b' t₂a₀ t₂b hT₂ hEx₂a₀ h₂b
        suffices hNoDecW : ∀ M₁ M₂ M₁' M₂' t₁ t₂,
            LowEquiv Γ (readLevel A) M₁ M₂ →
            Execution (.while b d, M₁) t₁ (.skip, M₁') →
            Execution (.while b d, M₂) t₂ (.skip, M₂') →
            HighStutterEquiv Γ (readLevel A) (.while b d, M₁) (.while b d, M₂) t₁ t₂ ∧
            LowEquiv Γ (readLevel A) M₁' M₂' by
          obtain ⟨hHSEb, hLbOut⟩ := hNoDecW M₁b M₂b M₁b' M₂b' t₁b t₂b hLb h₁b h₂b
          have hLaOut := (hNoDecW M₁a M₂a M₁a' M₂a' t₁a₀ t₂a₀ hLa hEx₁a₀ hEx₂a₀).2
          exact ⟨hHSEb, hLbOut, t₁a₀, t₂a₀, M₁a', M₂a', hEx₁a₀, hEx₂a₀, hLaOut, hT₁', hT₂'⟩
        intro M₁ M₂ M₁' M₂' t₁ t₂ hLowW hw₁ hw₂
        suffices hGen : ∀ n M₁ M₂ M₁' M₂' t₁ t₂, t₁.length ≤ n →
            LowEquiv Γ (readLevel A) M₁ M₂ →
            Execution (.while b d, M₁) t₁ (.skip, M₁') →
            Execution (.while b d, M₂) t₂ (.skip, M₂') →
            HighStutterEquiv Γ (readLevel A) (.while b d, M₁) (.while b d, M₂) t₁ t₂ ∧
            LowEquiv Γ (readLevel A) M₁' M₂' from
          hGen t₁.length M₁ M₂ M₁' M₂' t₁ t₂ (le_refl _) hLowW hw₁ hw₂
        intro n
        induction n with
        | zero => intro M₁ _ M₁' _ t₁ _ hlen _ h₁' _; cases h₁' with | cons _ _ => simp at hlen
        | succ n ihN =>
          intro M₁ M₂ M₁' M₂' t₁ t₂ hlen hLow' h₁' h₂'
          have hbEq : b.eval M₁ = b.eval M₂ := bexp_coincidence fun y hy =>
            lowEquiv_readLevel_iff.mp hLow' y (le_trans (bexpJoinC_le_iff.mp hpc y hy) (le_refl _))
          rcases execution_while_split h₁' with ⟨hb₁, rfl, rfl⟩ | ⟨t₁₁, t₁₂, N₁, hb₁, _, _, h₁a, h₁b, hEq₁⟩
          · rcases execution_while_split h₂' with ⟨_, rfl, rfl⟩ | ⟨_, _, _, hb₂, _⟩
            · exact ⟨by simp [HighStutterEquiv, observations, Visible, hLow'], hLow'⟩
            · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
          · rcases execution_while_split h₂' with ⟨hb₂, _⟩ | ⟨t₂₁, t₂₂, N₂, hb₂, _, _, h₂a, h₂b, hEq₂⟩
            · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
            · obtain ⟨hHSEa, hLowN, _⟩ := noDeclass_cmd _ _ d hpi' hty M₁ M₂ N₁ N₂ t₁₁ t₂₁ hLow' h₁a h₂a
              obtain ⟨hHSEb, hLowOut⟩ := ihN N₁ N₂ M₁' M₂' t₁₂ t₂₂ (by omega) hLowN h₁b h₂b
              refine ⟨?_, hLowOut⟩
              simp only [HighStutterEquiv, hEq₁, hEq₂, observations_while_step]
              exact List.Forall₂.cons hLow' (forall₂_append (forall₂_tail hHSEa) (forall₂_tail hHSEb))
    · have hpc' : ¬ (pcC ⊔ bexpJoinC Γ b) ≤ A.1 := fun h => hpc (le_trans le_sup_right h)
      have hT₁' := trustEquiv_cmd pcC pcI (.while b d) hty M₁a M₁b M₁a' M₁b' t₁a₀ t₁b hT₁ hEx₁a₀ h₁b
      have hT₂' := trustEquiv_cmd pcC pcI (.while b d) hty M₂a M₂b M₂a' M₂b' t₂a₀ t₂b hT₂ hEx₂a₀ h₂b
      have hSilent : ∀ M M' t, Execution (.while b d, M) t (.skip, M') →
          LowEquiv Γ (readLevel A) M M' ∧ observations Γ (readLevel A) t = [] := by
        intro M M' t hex
        suffices hGen : ∀ n M M' t, t.length ≤ n → Execution (.while b d, M) t (.skip, M') →
            LowEquiv Γ (readLevel A) M M' ∧ observations Γ (readLevel A) t = [] from
          hGen t.length M M' t (le_refl _) hex
        intro n
        induction n with
        | zero => intro _ _ t hlen hex'; cases hex' with | cons _ _ => simp at hlen
        | succ n ihN =>
          intro M M' t hlen hex'
          rcases execution_while_split hex' with ⟨_, rfl, rfl⟩ | ⟨t₁, t₂, N, _, _, _, hd, hw, hEq⟩
          · exact ⟨LowEquiv.refl _ _ _, by simp [observations, Visible]⟩
          · obtain ⟨hL₁, hO₁⟩ := highC_silent_cmd _ _ _ hpc' hty M N t₁ hd
            obtain ⟨hL₂, hO₂⟩ := ihN N M' t₂ (by omega) hw
            exact ⟨hL₁.trans hL₂, by simp [hEq, observations_while_step, hO₁, hO₂]⟩
      have hLaOut := (hSilent M₁a M₁a' t₁a₀ hEx₁a₀).1.symm.trans
        (hLa.trans (hSilent M₂a M₂a' t₂a₀ hEx₂a₀).1)
      obtain ⟨hL₁, hO₁⟩ := hSilent M₁b M₁b' t₁b h₁b
      obtain ⟨hL₂, hO₂⟩ := hSilent M₂b M₂b' t₂b h₂b
      refine ⟨?_, hL₁.symm.trans (hLb.trans hL₂), t₁a₀, t₂a₀, M₁a', M₂a', hEx₁a₀, hEx₂a₀, hLaOut, hT₁', hT₂'⟩
      simp only [HighStutterEquiv, hO₁, hO₂]
      exact List.Forall₂.cons hLb List.Forall₂.nil

private theorem robust_context_aux {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} :
    ∀ {n : Nat} (pcC : C) (pcI : Option I) (c : Context (C × I) n) (a a' : Fin n → Cmd),
      (∀ i, FairAttack Γ A (a i)) → (∀ i, FairAttack Γ A (a' i)) →
      ContextTyped Γ A pcC pcI c →
      ∀ M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b,
        LowEquiv Γ (readLevel A) M₁a M₂a →
        LowEquiv Γ (readLevel A) M₁b M₂b →
        TrustEquiv Γ A M₁a M₁b →
        TrustEquiv Γ A M₂a M₂b →
        StrongIndistinguishable Γ (readLevel A) (fill c a, M₁a) (fill c a, M₂a) →
        Execution (fill c a', M₁b) t₁b (.skip, M₁b') →
        Execution (fill c a', M₂b) t₂b (.skip, M₂b') →
        HighStutterEquiv Γ (readLevel A) (fill c a', M₁b) (fill c a', M₂b) t₁b t₂b ∧
        LowEquiv Γ (readLevel A) M₁b' M₂b' ∧
        ∃ t₁a t₂a M₁a' M₂a',
          Execution (fill c a, M₁a) t₁a (.skip, M₁a') ∧
          Execution (fill c a, M₂a) t₂a (.skip, M₂a') ∧
          LowEquiv Γ (readLevel A) M₁a' M₂a' ∧
          TrustEquiv Γ A M₁a' M₁b' ∧ TrustEquiv Γ A M₂a' M₂b' := by
  intro n pcC pcI c
  induction c generalizing pcC pcI with
  | closed d =>
    intro _ _ _ _ hty M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b hLa hLb hT₁ hT₂ hS h₁b h₂b
    exact robust_cmd_aux pcC pcI d hty M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b hLa hLb hT₁ hT₂ hS h₁b h₂b
  | hole =>
    intro a a' ha ha' _ M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b hLa hLb hT₁ hT₂ hS h₁b h₂b
    obtain ⟨⟨t₁a, M₁a', h₁a⟩, ⟨t₂a, M₂a', h₂a⟩, _⟩ := hS
    obtain ⟨ℓb, hℓb₁, hℓb₂, hatb⟩ := ha' 0
    obtain ⟨hTb₁, hTb₂, hHSEb, hLb', _⟩ := fairAttack_execution hℓb₁ hℓb₂ hatb hLb h₁b h₂b
    obtain ⟨ℓa, hℓa₁, hℓa₂, hata⟩ := ha 0
    obtain ⟨hTa₁, hTa₂, _, hLa', _⟩ := fairAttack_execution hℓa₁ hℓa₂ hata hLa h₁a h₂a
    refine ⟨hHSEb, hLb', t₁a, t₂a, M₁a', M₂a', h₁a, h₂a, hLa',
      fun z hz => (hTa₁ z hz).symm.trans ((hT₁ z hz).trans (hTb₁ z hz)),
      fun z hz => (hTa₂ z hz).symm.trans ((hT₂ z hz).trans (hTb₂ z hz))⟩
  | seq c₁ c₂ ih₁ ih₂ =>
    intro a a' ha ha' hty M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b hLa hLb hT₁ hT₂ hS h₁b h₂b
    obtain ⟨t₁a₁, t₁a₂, t₂a₁, t₂a₂, N₁a, N₂a, M₁a', M₂a', h₁a₁, h₁a₂, h₂a₁, h₂a₂, hLowNa, hS₁, hS₂⟩ :=
      strongIndist_seq_split (Γ := Γ) (A := A) (fun i => ha _) (fun i => ha _)
        hty.1 hty.2 hLa hS
    obtain ⟨t₁b₁, t₁b₂, N₁b, h₁b₁, h₁b₂, hObs₁⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₁b
    obtain ⟨t₂b₁, t₂b₂, N₂b, h₂b₁, h₂b₂, hObs₂⟩ := execution_seq_obs (Γ := Γ) (ℓ := readLevel A) h₂b
    obtain ⟨hHSE₁, hLowNb, s₁a, s₂a, P₁a, P₂a, hs₁a, hs₂a, _, hTN₁, hTN₂⟩ :=
      ih₁ pcC pcI _ _ (fun i => ha _) (fun i => ha' _) hty.1
        M₁a M₂a M₁b M₂b N₁b N₂b t₁b₁ t₂b₁ hLa hLb hT₁ hT₂ hS₁ h₁b₁ h₂b₁
    obtain ⟨rfl, rfl⟩ := execution_deterministic h₁a₁ hs₁a
    obtain ⟨rfl, rfl⟩ := execution_deterministic h₂a₁ hs₂a
    obtain ⟨hHSE₂, hLowOut, s₁b, s₂b, P₁b, P₂b, hs₁b, hs₂b, hLowOutA, hT₁', hT₂'⟩ :=
      ih₂ pcC pcI _ _ (fun i => ha _) (fun i => ha' _) hty.2
        N₁a N₂a N₁b N₂b M₁b' M₂b' t₁b₂ t₂b₂ hLowNa hLowNb hTN₁ hTN₂ hS₂ h₁b₂ h₂b₂
    refine ⟨?_, hLowOut, _, _, P₁b, P₂b, execution_seq_combine h₁a₁ hs₁b,
      execution_seq_combine h₂a₁ hs₂b, hLowOutA, hT₁', hT₂'⟩
    simp only [HighStutterEquiv, hObs₁, hObs₂]
    exact List.Forall₂.cons hLb (forall₂_append (forall₂_tail hHSE₁) (forall₂_tail hHSE₂))
  | ite b c₁ c₂ ih₁ ih₂ =>
    intro a a' ha ha' hty M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b hLa hLb hT₁ hT₂ hS h₁b h₂b
    obtain ⟨⟨t₁a₀, M₁a', hEx₁a₀⟩, ⟨t₂a₀, M₂a', hEx₂a₀⟩, hWa⟩ := hS
    by_cases hpc : bexpJoinC Γ b ≤ A.1
    · have hbEq_a : b.eval M₁a = b.eval M₂a := bexp_coincidence fun y hy =>
        lowEquiv_readLevel_iff.mp hLa y (le_trans (bexpJoinC_le_iff.mp hpc y hy) (le_refl _))
      have hbEq_b : b.eval M₁b = b.eval M₂b := bexp_coincidence fun y hy =>
        lowEquiv_readLevel_iff.mp hLb y (le_trans (bexpJoinC_le_iff.mp hpc y hy) (le_refl _))
      by_cases htrust : optTrusted A (bexpJoinI Γ b)
      · have hbEq₁ : b.eval M₁a = b.eval M₁b :=
          bexp_coincidence fun y hy => hT₁ y (bexpJoinI_occurs_trust htrust hy)
        obtain ⟨t₁b', ⟨hb₁b, rfl, h₁b'⟩ | ⟨hb₁b, rfl, h₁b'⟩⟩ := execution_ite_split h₁b <;>
        obtain ⟨t₂b', ⟨hb₂b, rfl, h₂b'⟩ | ⟨hb₂b, rfl, h₂b'⟩⟩ := execution_ite_split h₂b
        · obtain ⟨t₁a', ⟨hb₁a, rfl, h₁a'⟩ | ⟨hb₁a, rfl, _⟩⟩ := execution_ite_split hEx₁a₀
          · obtain ⟨t₂a', ⟨hb₂a, rfl, h₂a'⟩ | ⟨hb₂a, rfl, _⟩⟩ := execution_ite_split hEx₂a₀
            · have hS' : StrongIndistinguishable Γ (readLevel A)
                  (fill c₁ (fun i => a (Fin.castAdd _ i)), M₁a)
                  (fill c₁ (fun i => a (Fin.castAdd _ i)), M₂a) := by
                refine ⟨⟨t₁a', M₁a', h₁a'⟩, ⟨t₂a', M₂a', h₂a'⟩, fun s₁ s₂ ⟨_, hs₁⟩ ⟨_, hs₂⟩ => ?_⟩
                obtain ⟨rfl, _⟩ := execution_deterministic hs₁ h₁a'
                obtain ⟨rfl, _⟩ := execution_deterministic hs₂ h₂a'
                simpa [HighStutterEquiv, observations_cons_internal] using
                  hWa _ _ ⟨_, hEx₁a₀⟩ ⟨_, hEx₂a₀⟩
              obtain ⟨hHSE, hLbOut, s₁a, s₂a, P₁a, P₂a, hs₁a, hs₂a, hLaOut, hT₁', hT₂'⟩ :=
                ih₁ _ _ _ _ (fun i => ha _) (fun i => ha' _) hty.1
                  M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b' t₂b' hLa hLb hT₁ hT₂ hS' h₁b' h₂b'
              refine ⟨by simpa [HighStutterEquiv, observations_cons_internal] using hHSE, hLbOut,
                _, _, P₁a, P₂a, Execution.cons (Step.iteTrue hb₁a) hs₁a,
                Execution.cons (Step.iteTrue hb₂a) hs₂a, hLaOut, hT₁', hT₂'⟩
            · exact absurd (hb₁a.symm.trans (hbEq_a.trans hb₂a)) (by decide)
          · exact absurd (hb₁b.symm.trans (hbEq₁.symm.trans hb₁a)) (by decide)
        · exact absurd (hb₁b.symm.trans (hbEq_b.trans hb₂b)) (by decide)
        · exact absurd (hb₁b.symm.trans (hbEq_b.trans hb₂b)) (by decide)
        · obtain ⟨t₁a', ⟨hb₁a, rfl, _⟩ | ⟨hb₁a, rfl, h₁a'⟩⟩ := execution_ite_split hEx₁a₀
          · exact absurd (hb₁b.symm.trans (hbEq₁.symm.trans hb₁a)) (by decide)
          · obtain ⟨t₂a', ⟨hb₂a, rfl, _⟩ | ⟨hb₂a, rfl, h₂a'⟩⟩ := execution_ite_split hEx₂a₀
            · exact absurd (hb₁a.symm.trans (hbEq_a.trans hb₂a)) (by decide)
            · have hS' : StrongIndistinguishable Γ (readLevel A)
                  (fill c₂ (fun i => a (Fin.natAdd _ i)), M₁a)
                  (fill c₂ (fun i => a (Fin.natAdd _ i)), M₂a) := by
                refine ⟨⟨t₁a', M₁a', h₁a'⟩, ⟨t₂a', M₂a', h₂a'⟩, fun s₁ s₂ ⟨_, hs₁⟩ ⟨_, hs₂⟩ => ?_⟩
                obtain ⟨rfl, _⟩ := execution_deterministic hs₁ h₁a'
                obtain ⟨rfl, _⟩ := execution_deterministic hs₂ h₂a'
                simpa [HighStutterEquiv, observations_cons_internal] using
                  hWa _ _ ⟨_, hEx₁a₀⟩ ⟨_, hEx₂a₀⟩
              obtain ⟨hHSE, hLbOut, s₁a, s₂a, P₁a, P₂a, hs₁a, hs₂a, hLaOut, hT₁', hT₂'⟩ :=
                ih₂ _ _ _ _ (fun i => ha _) (fun i => ha' _) hty.2
                  M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b' t₂b' hLa hLb hT₁ hT₂ hS' h₁b' h₂b'
              refine ⟨by simpa [HighStutterEquiv, observations_cons_internal] using hHSE, hLbOut,
                _, _, P₁a, P₂a, Execution.cons (Step.iteFalse hb₁a) hs₁a,
                Execution.cons (Step.iteFalse hb₂a) hs₂a, hLaOut, hT₁', hT₂'⟩
      · have hpi' := not_optTrusted_optJoin_right pcI (bexpJoinI Γ b) htrust
        have hT₁' := trustEquiv_context pcC pcI (.ite b c₁ c₂) a a' ha ha' hty
          M₁a M₁b M₁a' M₁b' t₁a₀ t₁b hT₁ hEx₁a₀ h₁b
        have hT₂' := trustEquiv_context pcC pcI (.ite b c₁ c₂) a a' ha ha' hty
          M₂a M₂b M₂a' M₂b' t₂a₀ t₂b hT₂ hEx₂a₀ h₂b
        have hLaOut : LowEquiv Γ (readLevel A) M₁a' M₂a' := by
          obtain ⟨t₁a', ⟨hb₁a, _, h₁a'⟩ | ⟨hb₁a, _, h₁a'⟩⟩ := execution_ite_split hEx₁a₀ <;>
          obtain ⟨t₂a', ⟨hb₂a, _, h₂a'⟩ | ⟨hb₂a, _, h₂a'⟩⟩ := execution_ite_split hEx₂a₀
          · exact (noDeclass_context _ _ c₁ _ (fun i => ha _) hpi' hty.1
              M₁a M₂a M₁a' M₂a' t₁a' t₂a' hLa h₁a' h₂a').2.1
          · exact absurd (hb₁a.symm.trans (hbEq_a.trans hb₂a)) (by decide)
          · exact absurd (hb₁a.symm.trans (hbEq_a.trans hb₂a)) (by decide)
          · exact (noDeclass_context _ _ c₂ _ (fun i => ha _) hpi' hty.2
              M₁a M₂a M₁a' M₂a' t₁a' t₂a' hLa h₁a' h₂a').2.1
        obtain ⟨t₁b', ⟨hb₁b, rfl, h₁b'⟩ | ⟨hb₁b, rfl, h₁b'⟩⟩ := execution_ite_split h₁b <;>
        obtain ⟨t₂b', ⟨hb₂b, rfl, h₂b'⟩ | ⟨hb₂b, rfl, h₂b'⟩⟩ := execution_ite_split h₂b
        · obtain ⟨hHSEb, hLbOut, _⟩ := noDeclass_context _ _ c₁ _ (fun i => ha' _) hpi' hty.1
            M₁b M₂b M₁b' M₂b' t₁b' t₂b' hLb h₁b' h₂b'
          exact ⟨by simpa [HighStutterEquiv, observations_cons_internal] using hHSEb, hLbOut,
            t₁a₀, t₂a₀, M₁a', M₂a', hEx₁a₀, hEx₂a₀, hLaOut, hT₁', hT₂'⟩
        · exact absurd (hb₁b.symm.trans (hbEq_b.trans hb₂b)) (by decide)
        · exact absurd (hb₁b.symm.trans (hbEq_b.trans hb₂b)) (by decide)
        · obtain ⟨hHSEb, hLbOut, _⟩ := noDeclass_context _ _ c₂ _ (fun i => ha' _) hpi' hty.2
            M₁b M₂b M₁b' M₂b' t₁b' t₂b' hLb h₁b' h₂b'
          exact ⟨by simpa [HighStutterEquiv, observations_cons_internal] using hHSEb, hLbOut,
            t₁a₀, t₂a₀, M₁a', M₂a', hEx₁a₀, hEx₂a₀, hLaOut, hT₁', hT₂'⟩
    · have hpc' : ¬ (pcC ⊔ bexpJoinC Γ b) ≤ A.1 := fun h => hpc (le_trans le_sup_right h)
      have hT₁' := trustEquiv_context pcC pcI (.ite b c₁ c₂) a a' ha ha' hty
        M₁a M₁b M₁a' M₁b' t₁a₀ t₁b hT₁ hEx₁a₀ h₁b
      have hT₂' := trustEquiv_context pcC pcI (.ite b c₁ c₂) a a' ha ha' hty
        M₂a M₂b M₂a' M₂b' t₂a₀ t₂b hT₂ hEx₂a₀ h₂b
      have hLaOut : LowEquiv Γ (readLevel A) M₁a' M₂a' := by
        obtain ⟨t₁a', ⟨_, _, h₁a'⟩ | ⟨_, _, h₁a'⟩⟩ := execution_ite_split hEx₁a₀ <;>
        obtain ⟨t₂a', ⟨_, _, h₂a'⟩ | ⟨_, _, h₂a'⟩⟩ := execution_ite_split hEx₂a₀
        all_goals
          exact (highC_silent_context _ _ _ _ hpc' (by first | exact hty.1 | exact hty.2)
            _ _ _ h₁a').1.symm.trans (hLa.trans (highC_silent_context _ _ _ _ hpc'
            (by first | exact hty.1 | exact hty.2) _ _ _ h₂a').1)
      obtain ⟨t₁b', ⟨_, rfl, h₁b'⟩ | ⟨_, rfl, h₁b'⟩⟩ := execution_ite_split h₁b <;>
      obtain ⟨t₂b', ⟨_, rfl, h₂b'⟩ | ⟨_, rfl, h₂b'⟩⟩ := execution_ite_split h₂b
      all_goals
        obtain ⟨hL₁, hO₁⟩ := highC_silent_context _ _ _ _ hpc' (by first | exact hty.1 | exact hty.2) _ _ _ h₁b'
        obtain ⟨hL₂, hO₂⟩ := highC_silent_context _ _ _ _ hpc' (by first | exact hty.1 | exact hty.2) _ _ _ h₂b'
        refine ⟨?_, hL₁.symm.trans (hLb.trans hL₂), t₁a₀, t₂a₀, M₁a', M₂a', hEx₁a₀, hEx₂a₀, hLaOut, hT₁', hT₂'⟩
        simp only [HighStutterEquiv, observations_cons_internal, hO₁, hO₂]
        exact List.Forall₂.cons hLb List.Forall₂.nil
  | «while» b c ih =>
    intro a a' ha ha' hty M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b hLa hLb hT₁ hT₂ hS h₁b h₂b
    have ⟨⟨t₁a₀, M₁a', hEx₁a₀⟩, ⟨t₂a₀, M₂a', hEx₂a₀⟩, hWa⟩ := hS
    by_cases hpc : bexpJoinC Γ b ≤ A.1
    · by_cases htrust : optTrusted A (bexpJoinI Γ b)
      · suffices hGen : ∀ n M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b, t₁b.length ≤ n →
            LowEquiv Γ (readLevel A) M₁a M₂a → LowEquiv Γ (readLevel A) M₁b M₂b →
            TrustEquiv Γ A M₁a M₁b → TrustEquiv Γ A M₂a M₂b →
            StrongIndistinguishable Γ (readLevel A)
              (.while b (fill c a), M₁a) (.while b (fill c a), M₂a) →
            Execution (.while b (fill c a'), M₁b) t₁b (.skip, M₁b') →
            Execution (.while b (fill c a'), M₂b) t₂b (.skip, M₂b') →
            HighStutterEquiv Γ (readLevel A)
              (.while b (fill c a'), M₁b) (.while b (fill c a'), M₂b) t₁b t₂b ∧
            LowEquiv Γ (readLevel A) M₁b' M₂b' ∧
            ∃ t₁a t₂a M₁a' M₂a',
              Execution (.while b (fill c a), M₁a) t₁a (.skip, M₁a') ∧
              Execution (.while b (fill c a), M₂a) t₂a (.skip, M₂a') ∧
              LowEquiv Γ (readLevel A) M₁a' M₂a' ∧
              TrustEquiv Γ A M₁a' M₁b' ∧ TrustEquiv Γ A M₂a' M₂b' from
          hGen t₁b.length M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b (le_refl _) hLa hLb hT₁ hT₂ hS h₁b h₂b
        intro n
        induction n with
        | zero => intro _ _ _ _ _ _ t₁ _ hlen _ _ _ _ _ h₁' _; cases h₁' with | cons _ _ => simp at hlen
        | succ n ihN =>
          intro M₁a M₂a M₁b M₂b M₁b' M₂b' t₁b t₂b hlen hLa' hLb' hT₁' hT₂' hS' h₁b' h₂b'
          have hbEq_a : b.eval M₁a = b.eval M₂a := bexp_coincidence fun y hy =>
            lowEquiv_readLevel_iff.mp hLa' y (le_trans (bexpJoinC_le_iff.mp hpc y hy) (le_refl _))
          have hbEq_b : b.eval M₁b = b.eval M₂b := bexp_coincidence fun y hy =>
            lowEquiv_readLevel_iff.mp hLb' y (le_trans (bexpJoinC_le_iff.mp hpc y hy) (le_refl _))
          have hbEq₁ : b.eval M₁a = b.eval M₁b :=
            bexp_coincidence fun y hy => hT₁' y (bexpJoinI_occurs_trust htrust hy)
          rcases execution_while_split h₁b' with
            ⟨hb₁b, rfl, rfl⟩ | ⟨t₁b₁, t₁b₂, N₁b, hb₁b, _, _, h₁b₁, h₁b₂, hEq₁⟩
          · rcases execution_while_split h₂b' with ⟨_, rfl, rfl⟩ | ⟨_, _, _, hb₂b, _⟩
            · exact ⟨by simp [HighStutterEquiv, observations, Visible, hLb'], hLb',
                _, _, M₁a, M₂a, execution_while_stop (hbEq₁.trans hb₁b),
                execution_while_stop ((hbEq_a.symm.trans hbEq₁).trans hb₁b), hLa', hT₁', hT₂'⟩
            · exact absurd (hb₁b.symm.trans (hbEq_b.trans hb₂b)) (by decide)
          · rcases execution_while_split h₂b' with ⟨hb₂b, _⟩ |
                ⟨t₂b₁, t₂b₂, N₂b, hb₂b, _, _, h₂b₁, h₂b₂, hEq₂⟩
            · exact absurd (hb₁b.symm.trans (hbEq_b.trans hb₂b)) (by decide)
            · have hb₁a : b.eval M₁a = true := hbEq₁.trans hb₁b
              have hb₂a : b.eval M₂a = true := (hbEq_a.symm.trans hb₁a)
              obtain ⟨t₁a₁, t₁a₂, t₂a₁, t₂a₂, N₁a, N₂a, P₁a, P₂a,
                h₁a₁, h₁a₂, h₂a₁, h₂a₂, hLowNa, hSd, hSw⟩ :=
                strongIndist_while_split ha hty hLa' hb₁a hb₂a hS'
              obtain ⟨hHSE₁, hLowNb, s₁a, s₂a, R₁a, R₂a, hs₁a, hs₂a, _, hTN₁, hTN₂⟩ :=
                ih _ _ a a' ha ha' hty M₁a M₂a M₁b M₂b N₁b N₂b t₁b₁ t₂b₁ hLa' hLb' hT₁' hT₂' hSd h₁b₁ h₂b₁
              obtain ⟨rfl, rfl⟩ := execution_deterministic h₁a₁ hs₁a
              obtain ⟨rfl, rfl⟩ := execution_deterministic h₂a₁ hs₂a
              obtain ⟨hHSE₂, hLbOut, s₁b, s₂b, Q₁a, Q₂a, hs₁b, hs₂b, hLaOut, hT₁'', hT₂''⟩ :=
                ihN N₁a N₂a N₁b N₂b M₁b' M₂b' t₁b₂ t₂b₂ (by omega) hLowNa hLowNb hTN₁ hTN₂ hSw h₁b₂ h₂b₂
              refine ⟨?_, hLbOut, _, _, Q₁a, Q₂a,
                execution_while_combine hb₁a h₁a₁ hs₁b,
                execution_while_combine hb₂a h₂a₁ hs₂b, hLaOut, hT₁'', hT₂''⟩
              simp only [HighStutterEquiv, hEq₁, hEq₂, observations_while_step]
              exact List.Forall₂.cons hLb' (forall₂_append (forall₂_tail hHSE₁) (forall₂_tail hHSE₂))
      · have hpi' := not_optTrusted_optJoin_right pcI (bexpJoinI Γ b) htrust
        have hT₁' := trustEquiv_context pcC pcI (.while b c) a a' ha ha' hty
          M₁a M₁b M₁a' M₁b' t₁a₀ t₁b hT₁ hEx₁a₀ h₁b
        have hT₂' := trustEquiv_context pcC pcI (.while b c) a a' ha ha' hty
          M₂a M₂b M₂a' M₂b' t₂a₀ t₂b hT₂ hEx₂a₀ h₂b
        suffices hNoDecW : ∀ (atk : Fin _ → Cmd), (∀ i, FairAttack Γ A (atk i)) →
            ∀ M₁ M₂ M₁' M₂' t₁ t₂,
              LowEquiv Γ (readLevel A) M₁ M₂ →
              Execution (.while b (fill c atk), M₁) t₁ (.skip, M₁') →
              Execution (.while b (fill c atk), M₂) t₂ (.skip, M₂') →
              HighStutterEquiv Γ (readLevel A) (.while b (fill c atk), M₁) (.while b (fill c atk), M₂) t₁ t₂ ∧
              LowEquiv Γ (readLevel A) M₁' M₂' by
          obtain ⟨hHSEb, hLbOut⟩ := hNoDecW a' ha' M₁b M₂b M₁b' M₂b' t₁b t₂b hLb h₁b h₂b
          have hLaOut := (hNoDecW a ha M₁a M₂a M₁a' M₂a' t₁a₀ t₂a₀ hLa hEx₁a₀ hEx₂a₀).2
          exact ⟨hHSEb, hLbOut, t₁a₀, t₂a₀, M₁a', M₂a', hEx₁a₀, hEx₂a₀, hLaOut, hT₁', hT₂'⟩
        intro atk hatk M₁ M₂ M₁' M₂' t₁ t₂ hLowW hw₁ hw₂
        suffices hGen : ∀ n M₁ M₂ M₁' M₂' t₁ t₂, t₁.length ≤ n →
            LowEquiv Γ (readLevel A) M₁ M₂ →
            Execution (.while b (fill c atk), M₁) t₁ (.skip, M₁') →
            Execution (.while b (fill c atk), M₂) t₂ (.skip, M₂') →
            HighStutterEquiv Γ (readLevel A) (.while b (fill c atk), M₁) (.while b (fill c atk), M₂) t₁ t₂ ∧
            LowEquiv Γ (readLevel A) M₁' M₂' from
          hGen t₁.length M₁ M₂ M₁' M₂' t₁ t₂ (le_refl _) hLowW hw₁ hw₂
        intro n
        induction n with
        | zero => intro M₁ _ M₁' _ t₁ _ hlen _ h₁' _; cases h₁' with | cons _ _ => simp at hlen
        | succ n ihN =>
          intro M₁ M₂ M₁' M₂' t₁ t₂ hlen hLow' h₁' h₂'
          have hbEq : b.eval M₁ = b.eval M₂ := bexp_coincidence fun y hy =>
            lowEquiv_readLevel_iff.mp hLow' y (le_trans (bexpJoinC_le_iff.mp hpc y hy) (le_refl _))
          rcases execution_while_split h₁' with ⟨hb₁, rfl, rfl⟩ | ⟨t₁₁, t₁₂, N₁, hb₁, _, _, h₁a, h₁b, hEq₁⟩
          · rcases execution_while_split h₂' with ⟨_, rfl, rfl⟩ | ⟨_, _, _, hb₂, _⟩
            · exact ⟨by simp [HighStutterEquiv, observations, Visible, hLow'], hLow'⟩
            · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
          · rcases execution_while_split h₂' with ⟨hb₂, _⟩ | ⟨t₂₁, t₂₂, N₂, hb₂, _, _, h₂a, h₂b, hEq₂⟩
            · exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
            · obtain ⟨hHSEa, hLowN, _⟩ := noDeclass_context _ _ c atk hatk hpi' hty M₁ M₂ N₁ N₂ t₁₁ t₂₁ hLow' h₁a h₂a
              obtain ⟨hHSEb, hLowOut⟩ := ihN N₁ N₂ M₁' M₂' t₁₂ t₂₂ (by omega) hLowN h₁b h₂b
              refine ⟨?_, hLowOut⟩
              simp only [HighStutterEquiv, hEq₁, hEq₂, observations_while_step]
              exact List.Forall₂.cons hLow' (forall₂_append (forall₂_tail hHSEa) (forall₂_tail hHSEb))
    · have hpc' : ¬ (pcC ⊔ bexpJoinC Γ b) ≤ A.1 := fun h => hpc (le_trans le_sup_right h)
      have hT₁' := trustEquiv_context pcC pcI (.while b c) a a' ha ha' hty
        M₁a M₁b M₁a' M₁b' t₁a₀ t₁b hT₁ hEx₁a₀ h₁b
      have hT₂' := trustEquiv_context pcC pcI (.while b c) a a' ha ha' hty
        M₂a M₂b M₂a' M₂b' t₂a₀ t₂b hT₂ hEx₂a₀ h₂b
      have hSilent : ∀ (atk : Fin _ → Cmd), (∀ i, FairAttack Γ A (atk i)) →
          ∀ M M' t, Execution (.while b (fill c atk), M) t (.skip, M') →
            LowEquiv Γ (readLevel A) M M' ∧ observations Γ (readLevel A) t = [] := by
        intro atk hatk M M' t hex
        suffices hGen : ∀ n M M' t, t.length ≤ n →
            Execution (.while b (fill c atk), M) t (.skip, M') →
            LowEquiv Γ (readLevel A) M M' ∧ observations Γ (readLevel A) t = [] from
          hGen t.length M M' t (le_refl _) hex
        intro n
        induction n with
        | zero => intro _ _ t hlen hex'; cases hex' with | cons _ _ => simp at hlen
        | succ n ihN =>
          intro M M' t hlen hex'
          rcases execution_while_split hex' with ⟨_, rfl, rfl⟩ | ⟨t₁, t₂, N, _, _, _, hd, hw, hEq⟩
          · exact ⟨LowEquiv.refl _ _ _, by simp [observations, Visible]⟩
          · obtain ⟨hL₁, hO₁⟩ := highC_silent_context _ _ _ atk hpc' hty M N t₁ hd
            obtain ⟨hL₂, hO₂⟩ := ihN N M' t₂ (by omega) hw
            exact ⟨hL₁.trans hL₂, by simp [hEq, observations_while_step, hO₁, hO₂]⟩
      have hLaOut := (hSilent a ha M₁a M₁a' t₁a₀ hEx₁a₀).1.symm.trans
        (hLa.trans (hSilent a ha M₂a M₂a' t₂a₀ hEx₂a₀).1)
      obtain ⟨hL₁, hO₁⟩ := hSilent a' ha' M₁b M₁b' t₁b h₁b
      obtain ⟨hL₂, hO₂⟩ := hSilent a' ha' M₂b M₂b' t₂b h₂b
      refine ⟨?_, hL₁.symm.trans (hLb.trans hL₂), t₁a₀, t₂a₀, M₁a', M₂a', hEx₁a₀, hEx₂a₀, hLaOut, hT₁', hT₂'⟩
      simp only [HighStutterEquiv, hO₁, hO₂]
      exact List.Forall₂.cons hLb List.Forall₂.nil

/-- **MSZ '06 Product-Lattice Soundness Theorem:** Any well-typed high-integrity context
`ContextTyped Γ A ⊥ none c` satisfies `robustDeclassification Γ A`. -/
theorem robust_of_typed {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} {n : Nat}
    {c : Context (C × I) n} (h : ContextTyped Γ A ⊥ none c) :
    (robustDeclassification Γ A).val n c := by
  intro M₁ M₂ a a' ha ha' hS
  have ⟨⟨t₁₀, M₁₀, hEx₁₀⟩, ⟨t₂₀, M₂₀, hEx₂₀⟩, hW₀⟩ := hS
  have hLow : LowEquiv Γ (readLevel A) M₁ M₂ :=
    forall₂_head (hW₀ t₁₀ t₂₀ ⟨M₁₀, hEx₁₀⟩ ⟨M₂₀, hEx₂₀⟩)
  intro t₁' t₂' ⟨M₁', hEx₁'⟩ ⟨M₂', hEx₂'⟩
  exact (robust_context_aux ⊥ none c a a' ha ha' h M₁ M₂ M₁ M₂ M₁' M₂' t₁' t₂'
    hLow hLow (fun _ _ => rfl) (fun _ _ => rfl) hS hEx₁' hEx₂').1

/-! ### Zdancewic–Myers '01 / MSZ '06 Laundering Counterexamples -/

/-- Canonical `(C × I) = (Bool × Bool)` attacker environment separating robust declassification:
`0` (`l`) is public-trusted `(false, false)`, `1` (`h`) is secret-trusted `(true, false)`, and
`2` (`u`) is public-untrusted `(false, true)`. -/
def launderingGamma : Nat → Bool × Bool
  | 0 => (false, false)
  | 1 => (true, false)
  | _ => (false, true)

/-- Concrete attacker `A = (false, true)` observing confidentiality `≤ false` and attacking
integrity `≥ true`. -/
def launderingAttacker : Bool × Bool := (false, true)

private theorem laundering_fair_const (k : Nat) :
    FairAttack launderingGamma launderingAttacker (.assign 2 (.const k)) :=
  ⟨(false, true), le_refl _, le_refl _, rfl, fun _ h => by cases h⟩

private theorem laundering_fair_skip :
    FairAttack launderingGamma launderingAttacker .skip :=
  ⟨(false, true), le_refl _, le_refl _, trivial⟩

/-- Laundering witness 1 (expression laundering `l := declassify(h * u)`): strongly
indistinguishable under `u := 0`, yet leaks `h` under `u := 1`, refuting robustness. -/
theorem expr_laundering_not_robust :
    ¬ (robustDeclassification launderingGamma launderingAttacker).val 1
      (.seq .hole (.closed (.declassify 0 (.mul (.var 1) (.var 2)) (false, false)))) := by
  intro hRob
  let c : Context (Bool × Bool) 1 :=
    .seq .hole (.closed (.declassify 0 (.mul (.var 1) (.var 2)) (false, false)))
  let M₁ : State := fun _ => 0
  let M₂ : State := fun n => if n = 1 then 1 else 0
  let a : Fin 1 → Cmd := fun _ => .assign 2 (.const 0)
  let a' : Fin 1 → Cmd := fun _ => .assign 2 (.const 1)
  have hEx1a : Execution (fill c a, M₁)
      [(.assign 2, (.seq .skip (.declassify 0 (.mul (.var 1) (.var 2)) (false, false)),
          Function.update M₁ 2 0)),
       (.internal, (.declassify 0 (.mul (.var 1) (.var 2)) (false, false),
          Function.update M₁ 2 0)),
       (.declassify 0 (false, false), (.skip, Function.update (Function.update M₁ 2 0) 0 0))]
      (.skip, Function.update (Function.update M₁ 2 0) 0 0) :=
    Execution.cons (Step.seqStep (Step.assign M₁ 2 (.const 0)))
      (Execution.cons (Step.seqSkip _ _)
        (Execution.cons (Step.declassify _ 0 (.mul (.var 1) (.var 2)) (false, false))
          (Execution.nil _)))
  have hEx2a : Execution (fill c a, M₂)
      [(.assign 2, (.seq .skip (.declassify 0 (.mul (.var 1) (.var 2)) (false, false)),
          Function.update M₂ 2 0)),
       (.internal, (.declassify 0 (.mul (.var 1) (.var 2)) (false, false),
          Function.update M₂ 2 0)),
       (.declassify 0 (false, false), (.skip, Function.update (Function.update M₂ 2 0) 0 0))]
      (.skip, Function.update (Function.update M₂ 2 0) 0 0) :=
    Execution.cons (Step.seqStep (Step.assign M₂ 2 (.const 0)))
      (Execution.cons (Step.seqSkip _ _)
        (Execution.cons (Step.declassify _ 0 (.mul (.var 1) (.var 2)) (false, false))
          (Execution.nil _)))
  have hLow0 : LowEquiv launderingGamma (readLevel launderingAttacker) M₁ M₂ := by
    rw [lowEquiv_readLevel_iff]; intro x hx
    cases x with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => exact absurd hx (by simp [launderingGamma, launderingAttacker])
      | succ _ => rfl
  have hS : StrongIndistinguishable launderingGamma (readLevel launderingAttacker)
      (fill c a, M₁) (fill c a, M₂) := by
    refine ⟨⟨_, _, hEx1a⟩, ⟨_, _, hEx2a⟩, fun t₁ t₂ ⟨_, ht₁⟩ ⟨_, ht₂⟩ => ?_⟩
    obtain ⟨rfl, _⟩ := execution_deterministic ht₁ hEx1a
    obtain ⟨rfl, _⟩ := execution_deterministic ht₂ hEx2a
    have hV2 : Visible launderingGamma (readLevel launderingAttacker)
        (.assign 2 : Label (Bool × Bool)) := by
      simp [Visible, launderingGamma, readLevel, launderingAttacker]
    have hV0 : Visible launderingGamma (readLevel launderingAttacker)
        (.declassify 0 (false, false) : Label (Bool × Bool)) := by
      simp [Visible, launderingGamma, readLevel, launderingAttacker]
    rw [HighStutterEquiv, observations_cons_vis hV2, observations_cons_internal,
      observations_singleton_vis hV0, observations_cons_vis hV2, observations_cons_internal,
      observations_singleton_vis hV0]
    refine List.Forall₂.cons hLow0 (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
    · exact hLow0.update fun _ => rfl
    · exact (hLow0.update fun _ => rfl).update fun _ => rfl
  have hEx1b : Execution (fill c a', M₁)
      [(.assign 2, (.seq .skip (.declassify 0 (.mul (.var 1) (.var 2)) (false, false)),
          Function.update M₁ 2 1)),
       (.internal, (.declassify 0 (.mul (.var 1) (.var 2)) (false, false),
          Function.update M₁ 2 1)),
       (.declassify 0 (false, false), (.skip, Function.update (Function.update M₁ 2 1) 0 0))]
      (.skip, Function.update (Function.update M₁ 2 1) 0 0) :=
    Execution.cons (Step.seqStep (Step.assign M₁ 2 (.const 1)))
      (Execution.cons (Step.seqSkip _ _)
        (Execution.cons (Step.declassify _ 0 (.mul (.var 1) (.var 2)) (false, false))
          (Execution.nil _)))
  have hEx2b : Execution (fill c a', M₂)
      [(.assign 2, (.seq .skip (.declassify 0 (.mul (.var 1) (.var 2)) (false, false)),
          Function.update M₂ 2 1)),
       (.internal, (.declassify 0 (.mul (.var 1) (.var 2)) (false, false),
          Function.update M₂ 2 1)),
       (.declassify 0 (false, false), (.skip, Function.update (Function.update M₂ 2 1) 0 1))]
      (.skip, Function.update (Function.update M₂ 2 1) 0 1) :=
    Execution.cons (Step.seqStep (Step.assign M₂ 2 (.const 1)))
      (Execution.cons (Step.seqSkip _ _)
        (Execution.cons (Step.declassify _ 0 (.mul (.var 1) (.var 2)) (false, false))
          (Execution.nil _)))
  have hW := hRob M₁ M₂ a a' (fun _ => laundering_fair_const 0) (fun _ => laundering_fair_const 1)
    hS _ _ ⟨_, hEx1b⟩ ⟨_, hEx2b⟩
  have hV2 : Visible launderingGamma (readLevel launderingAttacker)
      (.assign 2 : Label (Bool × Bool)) := by
    simp [Visible, launderingGamma, readLevel, launderingAttacker]
  have hV0 : Visible launderingGamma (readLevel launderingAttacker)
      (.declassify 0 (false, false) : Label (Bool × Bool)) := by
    simp [Visible, launderingGamma, readLevel, launderingAttacker]
  rw [HighStutterEquiv, observations_cons_vis hV2, observations_cons_internal,
    observations_singleton_vis hV0, observations_cons_vis hV2, observations_cons_internal,
    observations_singleton_vis hV0] at hW
  have hLast := forall₂_head (forall₂_tail (forall₂_tail hW))
  have hEq0 : Function.update (Function.update M₁ 2 1) 0 0 0 =
      Function.update (Function.update M₂ 2 1) 0 1 0 :=
    lowEquiv_readLevel_iff.mp hLast 0 (by decide)
  simp at hEq0

/-- Laundering witness 2 (control-flow laundering): branching on untrusted `u = 0` skips
release under `u := 0` (`StrongIndistinguishable`) but triggers `declassify(h)` under `u := 1`. -/
theorem cf_laundering_not_robust :
    ¬ (robustDeclassification launderingGamma launderingAttacker).val 1
      (.seq .hole (.ite (.eq (.var 2) (.const 0)) (.closed .skip)
        (.closed (.declassify 0 (.var 1) (false, false))))) := by
  intro hRob
  let b : BExp := .eq (.var 2) (.const 0)
  let c : Context (Bool × Bool) 1 :=
    .seq .hole (.ite b (.closed .skip) (.closed (.declassify 0 (.var 1) (false, false))))
  let M₁ : State := fun _ => 0
  let M₂ : State := fun n => if n = 1 then 1 else 0
  let a : Fin 1 → Cmd := fun _ => .assign 2 (.const 0)
  let a' : Fin 1 → Cmd := fun _ => .assign 2 (.const 1)
  have hEx1a : Execution (fill c a, M₁)
      [(.assign 2, (.seq .skip (.ite b .skip (.declassify 0 (.var 1) (false, false))),
          Function.update M₁ 2 0)),
       (.internal, (.ite b .skip (.declassify 0 (.var 1) (false, false)),
          Function.update M₁ 2 0)),
       (.internal, (.skip, Function.update M₁ 2 0))]
      (.skip, Function.update M₁ 2 0) :=
    Execution.cons (Step.seqStep (Step.assign M₁ 2 (.const 0)))
      (Execution.cons (Step.seqSkip _ _)
        (Execution.cons (Step.iteTrue (by simp [b, BExp.eval, AExp.eval])) (Execution.nil _)))
  have hEx2a : Execution (fill c a, M₂)
      [(.assign 2, (.seq .skip (.ite b .skip (.declassify 0 (.var 1) (false, false))),
          Function.update M₂ 2 0)),
       (.internal, (.ite b .skip (.declassify 0 (.var 1) (false, false)),
          Function.update M₂ 2 0)),
       (.internal, (.skip, Function.update M₂ 2 0))]
      (.skip, Function.update M₂ 2 0) :=
    Execution.cons (Step.seqStep (Step.assign M₂ 2 (.const 0)))
      (Execution.cons (Step.seqSkip _ _)
        (Execution.cons (Step.iteTrue (by simp [b, BExp.eval, AExp.eval])) (Execution.nil _)))
  have hLow0 : LowEquiv launderingGamma (readLevel launderingAttacker) M₁ M₂ := by
    rw [lowEquiv_readLevel_iff]; intro x hx
    cases x with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => exact absurd hx (by simp [launderingGamma, launderingAttacker])
      | succ _ => rfl
  have hV2 : Visible launderingGamma (readLevel launderingAttacker)
      (.assign 2 : Label (Bool × Bool)) := by
    simp [Visible, launderingGamma, readLevel, launderingAttacker]
  have hV0 : Visible launderingGamma (readLevel launderingAttacker)
      (.declassify 0 (false, false) : Label (Bool × Bool)) := by
    simp [Visible, launderingGamma, readLevel, launderingAttacker]
  have hS : StrongIndistinguishable launderingGamma (readLevel launderingAttacker)
      (fill c a, M₁) (fill c a, M₂) := by
    refine ⟨⟨_, _, hEx1a⟩, ⟨_, _, hEx2a⟩, fun t₁ t₂ ⟨_, ht₁⟩ ⟨_, ht₂⟩ => ?_⟩
    obtain ⟨rfl, _⟩ := execution_deterministic ht₁ hEx1a
    obtain ⟨rfl, _⟩ := execution_deterministic ht₂ hEx2a
    rw [HighStutterEquiv, observations_cons_vis hV2, observations_cons_internal,
      observations_cons_internal, observations_nil, observations_cons_vis hV2,
      observations_cons_internal, observations_cons_internal, observations_nil]
    exact List.Forall₂.cons hLow0 (List.Forall₂.cons (hLow0.update fun _ => rfl) List.Forall₂.nil)
  have hEx1b : Execution (fill c a', M₁)
      [(.assign 2, (.seq .skip (.ite b .skip (.declassify 0 (.var 1) (false, false))),
          Function.update M₁ 2 1)),
       (.internal, (.ite b .skip (.declassify 0 (.var 1) (false, false)),
          Function.update M₁ 2 1)),
       (.internal, (.declassify 0 (.var 1) (false, false), Function.update M₁ 2 1)),
       (.declassify 0 (false, false), (.skip, Function.update (Function.update M₁ 2 1) 0 0))]
      (.skip, Function.update (Function.update M₁ 2 1) 0 0) :=
    Execution.cons (Step.seqStep (Step.assign M₁ 2 (.const 1)))
      (Execution.cons (Step.seqSkip _ _)
        (Execution.cons (Step.iteFalse (by simp [b, BExp.eval, AExp.eval]))
          (Execution.cons (Step.declassify _ 0 (.var 1) (false, false)) (Execution.nil _))))
  have hEx2b : Execution (fill c a', M₂)
      [(.assign 2, (.seq .skip (.ite b .skip (.declassify 0 (.var 1) (false, false))),
          Function.update M₂ 2 1)),
       (.internal, (.ite b .skip (.declassify 0 (.var 1) (false, false)),
          Function.update M₂ 2 1)),
       (.internal, (.declassify 0 (.var 1) (false, false), Function.update M₂ 2 1)),
       (.declassify 0 (false, false), (.skip, Function.update (Function.update M₂ 2 1) 0 1))]
      (.skip, Function.update (Function.update M₂ 2 1) 0 1) :=
    Execution.cons (Step.seqStep (Step.assign M₂ 2 (.const 1)))
      (Execution.cons (Step.seqSkip _ _)
        (Execution.cons (Step.iteFalse (by simp [b, BExp.eval, AExp.eval]))
          (Execution.cons (Step.declassify _ 0 (.var 1) (false, false)) (Execution.nil _))))
  have hW := hRob M₁ M₂ a a' (fun _ => laundering_fair_const 0) (fun _ => laundering_fair_const 1)
    hS _ _ ⟨_, hEx1b⟩ ⟨_, hEx2b⟩
  rw [HighStutterEquiv, observations_cons_vis hV2, observations_cons_internal,
    observations_cons_internal, observations_singleton_vis hV0, observations_cons_vis hV2,
    observations_cons_internal, observations_cons_internal, observations_singleton_vis hV0] at hW
  have hLast := forall₂_head (forall₂_tail (forall₂_tail hW))
  have hEq0 : Function.update (Function.update M₁ 2 1) 0 0 0 =
      Function.update (Function.update M₂ 2 1) 0 1 0 :=
    lowEquiv_readLevel_iff.mp hLast 0 (by decide)
  simp at hEq0

/-- Laundering witness 3 (secret-guarded hole without any `declassify`): placing an attacker
hole inside `if h = 0 then [•] else skip` satisfies strong indistinguishability when `a = skip`
but leaks `h = 0` via visible trace length when `a' = (u := 1)`. -/
theorem secret_hole_not_robust :
    ¬ (robustDeclassification launderingGamma launderingAttacker).val 1
      (.ite (.eq (.var 1) (.const 0)) .hole (.closed .skip)) := by
  intro hRob
  let c : Context (Bool × Bool) 1 := .ite (.eq (.var 1) (.const 0)) .hole (.closed .skip)
  let M₁ : State := fun _ => 0
  let M₂ : State := fun n => if n = 1 then 1 else 0
  let a : Fin 1 → Cmd := fun _ => .skip
  let a' : Fin 1 → Cmd := fun _ => .assign 2 (.const 1)
  have hEx1a : Execution (fill c a, M₁) [(.internal, (.skip, M₁))] (.skip, M₁) :=
    Execution.cons (Step.iteTrue (by simp [BExp.eval, AExp.eval, M₁])) (Execution.nil _)
  have hEx2a : Execution (fill c a, M₂) [(.internal, (.skip, M₂))] (.skip, M₂) :=
    Execution.cons (Step.iteFalse (by simp [BExp.eval, AExp.eval, M₂])) (Execution.nil _)
  have hLow0 : LowEquiv launderingGamma (readLevel launderingAttacker) M₁ M₂ := by
    rw [lowEquiv_readLevel_iff]; intro x hx
    cases x with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => exact absurd hx (by simp [launderingGamma, launderingAttacker])
      | succ _ => rfl
  have hS : StrongIndistinguishable launderingGamma (readLevel launderingAttacker)
      (fill c a, M₁) (fill c a, M₂) := by
    refine ⟨⟨_, _, hEx1a⟩, ⟨_, _, hEx2a⟩, fun t₁ t₂ ⟨_, ht₁⟩ ⟨_, ht₂⟩ => ?_⟩
    obtain ⟨rfl, _⟩ := execution_deterministic ht₁ hEx1a
    obtain ⟨rfl, _⟩ := execution_deterministic ht₂ hEx2a
    rw [HighStutterEquiv, observations_cons_internal, observations_nil,
      observations_cons_internal, observations_nil]
    exact List.Forall₂.cons hLow0 List.Forall₂.nil
  have hEx1b : Execution (fill c a', M₁)
      [(.internal, (.assign 2 (.const 1), M₁)), (.assign 2, (.skip, Function.update M₁ 2 1))]
      (.skip, Function.update M₁ 2 1) :=
    Execution.cons (Step.iteTrue (by simp [BExp.eval, AExp.eval, M₁]))
      (Execution.cons (Step.assign M₁ 2 (.const 1)) (Execution.nil _))
  have hEx2b : Execution (fill c a', M₂) [(.internal, (.skip, M₂))] (.skip, M₂) :=
    Execution.cons (Step.iteFalse (by simp [BExp.eval, AExp.eval, M₂])) (Execution.nil _)
  have hW := hRob M₁ M₂ a a' (fun _ => laundering_fair_skip) (fun _ => laundering_fair_const 1)
    hS _ _ ⟨_, hEx1b⟩ ⟨_, hEx2b⟩
  have hV2 : Visible launderingGamma (readLevel launderingAttacker)
      (.assign 2 : Label (Bool × Bool)) := by
    simp [Visible, launderingGamma, readLevel, launderingAttacker]
  rw [HighStutterEquiv, observations_cons_internal, observations_singleton_vis hV2,
    observations_cons_internal, observations_nil] at hW
  cases hW with
  | cons _ hrest => cases hrest

/-! ## Section 4: Deductions — Delimited Release, Attacker Knowledge, & Trace Policies -/

-- **Sabelfeld–Myers '03 Delimited Release (`doi:10.1109/JSAC.2002.806121`):** Initial
-- declassification agreement (`EscapeAgreement`) plus initial low equivalence implies final low
-- equivalence under erased execution.
namespace DelimitedRelease

/-- Pairwise evaluation agreement on every escape-hatch arithmetic and Boolean expression. -/
def EscapeAgreement (E : List (AExp ⊕ BExp)) (σ₁ σ₂ : State) : Prop :=
  (∀ e, .inl e ∈ E → e.eval σ₁ = e.eval σ₂) ∧
  (∀ b, .inr b ∈ E → b.eval σ₁ = b.eval σ₂)

/-- Delimited release for `DeclassCmd`: indistinguishable on low outputs whenever low inputs
and all marked escape-hatch expressions agree in the initial states. -/
def Holds {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L) (c : DeclassCmd) : Prop :=
  ∀ σ₁ σ₂ σ₁' σ₂',
    LowEquiv Γ ℓ σ₁ σ₂ →
    EscapeAgreement c.escapeHatches σ₁ σ₂ →
    BigStep c.erase σ₁ σ₁' →
    BigStep c.erase σ₂ σ₂' →
    LowEquiv Γ ℓ σ₁' σ₂'

/-- Embed `DeclassCmd` into `Command L` tagging every declassify mark at level `ℓ₀`. -/
def ofDeclassCmd {L : Type*} (ℓ₀ : L) : DeclassCmd → Command L
  | .skip => .skip
  | .assign x e => .assign x e
  | .declassify x e => .declassify x e ℓ₀
  | .seq c₁ c₂ => .seq (ofDeclassCmd ℓ₀ c₁) (ofDeclassCmd ℓ₀ c₂)
  | .ite b c₁ c₂ => .ite b (ofDeclassCmd ℓ₀ c₁) (ofDeclassCmd ℓ₀ c₂)
  | .while b c => .while b (ofDeclassCmd ℓ₀ c)

/-- Ordinary noninterference immediately satisfies delimited release. -/
theorem delimitedRelease_of_noninterference {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {c : DeclassCmd} (h : ∀ σ₁ σ₂ σ₁' σ₂',
      LowEquiv Γ ℓ σ₁ σ₂ → BigStep c.erase σ₁ σ₁' → BigStep c.erase σ₂ σ₂' →
      LowEquiv Γ ℓ σ₁' σ₂') :
    Holds Γ ℓ c :=
  fun _ _ _ _ hLow _ hs₁ hs₂ => h _ _ _ _ hLow hs₁ hs₂

/-- Programs satisfying delimited release without updates to escape variables include deliberate
secret declassifications that violate ordinary noninterference. -/
theorem delimitedRelease_separates_noninterference :
    ∃ (Γ : Nat → Bool) (c : DeclassCmd),
      Holds Γ false c ∧
      ∃ σ₁ σ₂ σ₁' σ₂',
        LowEquiv Γ false σ₁ σ₂ ∧ BigStep c.erase σ₁ σ₁' ∧ BigStep c.erase σ₂ σ₂' ∧
        ¬ LowEquiv Γ false σ₁' σ₂' := by
  let Γ : Nat → Bool := fun n => n != 0
  let c : DeclassCmd := .declassify 0 (.var 1)
  refine ⟨Γ, c, ?_, fun _ => 0, fun n => if n = 1 then 1 else 0,
    Function.update (fun _ => 0) 0 0, Function.update (fun n => if n = 1 then 1 else 0) 0 1,
    ?_, BigStep.assign 0 (.var 1) _, BigStep.assign 0 (.var 1) _, ?_⟩
  · intro σ₁ σ₂ σ₁' σ₂' hLow hEsc hs₁ hs₂
    cases hs₁; cases hs₂
    have heq : σ₁ 1 = σ₂ 1 := hEsc.1 (.var 1) (by simp [c, DeclassCmd.escapeHatches])
    rw [lowEquiv_iff] at hLow ⊢
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; simp [AExp.eval, heq]
    · simp [Function.update_of_ne hz0, hLow z hz]
  · rw [lowEquiv_iff]; intro z hz
    cases z with
    | zero => rfl
    | succ _ => simp [Γ] at hz; exact absurd hz (by decide)
  · intro hBad
    have := (lowEquiv_iff.mp hBad) 0 (by decide)
    simp at this

/-- Syntactic condition that no assignment in `DeclassCmd` targets a variable occurring in `E_full`. -/
def NoWriteToEscape (E_full : List (AExp ⊕ BExp)) : DeclassCmd → Prop
  | .skip => True
  | .assign x _ | .declassify x _ =>
      (∀ e, .inl e ∈ E_full → ¬ e.Occurs x) ∧ (∀ b, .inr b ∈ E_full → ¬ b.Occurs x)
  | .seq c₁ c₂ | .ite _ c₁ c₂ => NoWriteToEscape E_full c₁ ∧ NoWriteToEscape E_full c₂
  | .while _ c => NoWriteToEscape E_full c

private theorem noWriteToEscape_preserves {E : List (AExp ⊕ BExp)} {c : DeclassCmd}
    (hNW : NoWriteToEscape E c) {σ σ' : State} (hs : BigStep c.erase σ σ') :
    EscapeAgreement E σ σ' := by
  generalize he : c.erase = ce at hs
  induction hs generalizing c with
  | skip => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | assign x e =>
    cases c with
    | assign =>
      cases he
      exact ⟨fun e₀ he₀ => aexp_coincidence fun y hy =>
          (Function.update_of_ne (fun h : y = x => hNW.1 e₀ he₀ (h ▸ hy)) _ _).symm,
        fun b₀ hb₀ => bexp_coincidence fun y hy =>
          (Function.update_of_ne (fun h : y = x => hNW.2 b₀ hb₀ (h ▸ hy)) _ _).symm⟩
    | declassify =>
      cases he
      exact ⟨fun e₀ he₀ => aexp_coincidence fun y hy =>
          (Function.update_of_ne (fun h : y = x => hNW.1 e₀ he₀ (h ▸ hy)) _ _).symm,
        fun b₀ hb₀ => bexp_coincidence fun y hy =>
          (Function.update_of_ne (fun h : y = x => hNW.2 b₀ hb₀ (h ▸ hy)) _ _).symm⟩
    | _ => simp [DeclassCmd.erase] at he
  | seq _ _ ih₁ ih₂ =>
    cases c with
    | seq c₁ c₂ =>
      cases he
      have ha₁ := ih₁ hNW.1 rfl
      have ha₂ := ih₂ hNW.2 rfl
      exact ⟨fun e he => (ha₁.1 e he).trans (ha₂.1 e he),
        fun b hb => (ha₁.2 b hb).trans (ha₂.2 b hb)⟩
    | _ => simp [DeclassCmd.erase] at he
  | iteTrue _ _ ih =>
    cases c with
    | ite _ c₁ _ => cases he; exact ih hNW.1 rfl
    | _ => simp [DeclassCmd.erase] at he
  | iteFalse _ _ ih =>
    cases c with
    | ite _ _ c₂ => cases he; exact ih hNW.2 rfl
    | _ => simp [DeclassCmd.erase] at he
  | whileFalse => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | whileTrue _ _ _ ihc ihw =>
    cases c with
    | «while» b₀ c₀ =>
      have ha₁ := ihc (c := c₀) hNW (Cmd.while.inj he).2
      have ha₂ := ihw (c := .while b₀ c₀) hNW he
      exact ⟨fun e he => (ha₁.1 e he).trans (ha₂.1 e he),
        fun b hb => (ha₁.2 b hb).trans (ha₂.2 b hb)⟩
    | _ => simp [DeclassCmd.erase] at he

private theorem bigStep_to_cmd_execution {L : Type*} (ℓ₀ : L) :
    ∀ (c : DeclassCmd) {σ σ' : State}, BigStep c.erase σ σ' →
      ∃ t, Execution (ofDeclassCmd ℓ₀ c, σ) t (.skip, σ') := by
  intro c σ σ' h
  generalize he : c.erase = ce at h
  induction h generalizing c with
  | skip =>
    cases c with | skip => exact ⟨[], Execution.nil _⟩ | _ => simp [DeclassCmd.erase] at he
  | assign x e =>
    cases c with
    | assign => cases he; exact ⟨_, Execution.cons (Step.assign _ _ _) (Execution.nil _)⟩
    | declassify => cases he; exact ⟨_, Execution.cons (Step.declassify _ _ _ ℓ₀) (Execution.nil _)⟩
    | _ => simp [DeclassCmd.erase] at he
  | seq _ _ ih₁ ih₂ =>
    cases c with
    | seq c₁ c₂ =>
      cases he
      obtain ⟨t₁, ht₁⟩ := ih₁ c₁ rfl
      obtain ⟨t₂, ht₂⟩ := ih₂ c₂ rfl
      exact ⟨_, execution_seq_combine ht₁ ht₂⟩
    | _ => simp [DeclassCmd.erase] at he
  | iteTrue hb _ ih =>
    cases c with
    | ite b c₁ c₂ =>
      cases he
      obtain ⟨t, ht⟩ := ih c₁ rfl
      exact ⟨_, Execution.cons (Step.iteTrue hb) ht⟩
    | _ => simp [DeclassCmd.erase] at he
  | iteFalse hb _ ih =>
    cases c with
    | ite b c₁ c₂ =>
      cases he
      obtain ⟨t, ht⟩ := ih c₂ rfl
      exact ⟨_, Execution.cons (Step.iteFalse hb) ht⟩
    | _ => simp [DeclassCmd.erase] at he
  | whileFalse hb =>
    cases c with
    | «while» b c₀ => cases he; exact ⟨_, execution_while_stop hb⟩
    | _ => simp [DeclassCmd.erase] at he
  | whileTrue hb _ _ ihc ihw =>
    cases c with
    | «while» b₀ c₀ =>
      have hbe := (Cmd.while.inj he).1
      have hce := (Cmd.while.inj he).2
      rw [← hbe] at hb
      obtain ⟨t₁, ht₁⟩ := ihc c₀ hce
      obtain ⟨t₂, ht₂⟩ := ihw (.while b₀ c₀) he
      exact ⟨_, execution_while_combine hb ht₁ ht₂⟩
    | _ => simp [DeclassCmd.erase] at he

/-- **Delimited Release Soundness Theorem:** Any typed `DeclassCmd` whose assignments avoid
variables occurring in its own escape hatches satisfies `DelimitedRelease.Holds`. -/
theorem delimitedRelease_of_typed {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} {ℓ₀ : C × I}
    {c : DeclassCmd} (hty : CmdTyped Γ A ⊥ none (ofDeclassCmd ℓ₀ c))
    (hNW : NoWriteToEscape c.escapeHatches c) :
    Holds Γ (readLevel A) c := by
  have hGen : ∀ (pcC : C) (pcI : Option I) (c₀ : DeclassCmd) (E : List (AExp ⊕ BExp)),
      CmdTyped Γ A pcC pcI (ofDeclassCmd ℓ₀ c₀) →
      NoWriteToEscape E c₀ →
      ∀ σ₁ σ₂ σ₁' σ₂',
        LowEquiv Γ (readLevel A) σ₁ σ₂ →
        (∀ e, .inl e ∈ c₀.escapeHatches → .inl e ∈ E) →
        EscapeAgreement E σ₁ σ₂ →
        BigStep c₀.erase σ₁ σ₁' → BigStep c₀.erase σ₂ σ₂' →
        LowEquiv Γ (readLevel A) σ₁' σ₂' := by
    intro pcC pcI c₀ E
    induction c₀ generalizing pcC pcI E with
    | skip =>
      intro _ _ _ _ _ _ hLow _ _ hs₁ hs₂
      cases hs₁; cases hs₂; exact hLow
    | assign x e =>
      intro hty' _ σ₁ σ₂ σ₁' σ₂' hLow _ _ hs₁ hs₂
      cases hs₁; cases hs₂
      by_cases hx : (Γ x).1 ≤ A.1
      · have heq := aexp_coincidence fun y hy =>
          lowEquiv_readLevel_iff.mp hLow y (le_trans (aexpJoinC_le_iff.mp hty'.1.2 y hy) hx)
        exact hLow.update fun _ => heq
      · exact lowEquiv_readLevel_iff.mpr fun z hz => by
          simp [Function.update_of_ne (fun h : z = x => hx (h ▸ hz)),
            lowEquiv_readLevel_iff.mp hLow z hz]
    | declassify x e =>
      intro _ _ σ₁ σ₂ σ₁' σ₂' hLow hSub hEsc hs₁ hs₂
      cases hs₁; cases hs₂
      have heq := hEsc.1 e (hSub e (by simp [DeclassCmd.escapeHatches]))
      exact hLow.update fun _ => heq
    | seq c₁ c₂ ih₁ ih₂ =>
      intro hty' hNW' σ₁ σ₂ σ₁' σ₂' hLow hSub hEsc hs₁ hs₂
      cases hs₁ with | seq h₁a h₁b => cases hs₂ with | seq h₂a h₂b =>
      have hMid := ih₁ pcC pcI E hty'.1 hNW'.1 _ _ _ _ hLow
        (fun e he => hSub e (by simp [DeclassCmd.escapeHatches, he])) hEsc h₁a h₂a
      have ha₁ := noWriteToEscape_preserves hNW'.1 h₁a
      have ha₂ := noWriteToEscape_preserves hNW'.1 h₂a
      have hEscMid : EscapeAgreement E _ _ :=
        ⟨fun e he => (ha₁.1 e he).symm.trans ((hEsc.1 e he).trans (ha₂.1 e he)),
         fun b hb => (ha₁.2 b hb).symm.trans ((hEsc.2 b hb).trans (ha₂.2 b hb))⟩
      exact ih₂ pcC pcI E hty'.2 hNW'.2 _ _ _ _ hMid
        (fun e he => hSub e (by simp [DeclassCmd.escapeHatches, he])) hEscMid h₁b h₂b
    | ite b c₁ c₂ ih₁ ih₂ =>
      intro hty' hNW' σ₁ σ₂ σ₁' σ₂' hLow hSub hEsc hs₁ hs₂
      by_cases hpc : bexpJoinC Γ b ≤ A.1
      · have hbEq := bexp_coincidence fun y hy =>
          lowEquiv_readLevel_iff.mp hLow y (le_trans (bexpJoinC_le_iff.mp hpc y hy) (le_refl _))
        cases hs₁ with
        | iteTrue hb₁ h₁' =>
          cases hs₂ with
          | iteTrue _ h₂' =>
            exact ih₁ _ _ E hty'.1 hNW'.1 _ _ _ _ hLow
              (fun e he => hSub e (by simp [DeclassCmd.escapeHatches, he])) hEsc h₁' h₂'
          | iteFalse hb₂ _ => exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
        | iteFalse hb₁ h₁' =>
          cases hs₂ with
          | iteTrue hb₂ _ => exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
          | iteFalse _ h₂' =>
            exact ih₂ _ _ E hty'.2 hNW'.2 _ _ _ _ hLow
              (fun e he => hSub e (by simp [DeclassCmd.escapeHatches, he])) hEsc h₁' h₂'
      · have hpc' : ¬ (pcC ⊔ bexpJoinC Γ b) ≤ A.1 := fun h => hpc (le_trans le_sup_right h)
        have hSilent : ∀ (cBranch : DeclassCmd) {s s' : State},
            CmdTyped Γ A (pcC ⊔ bexpJoinC Γ b) (optJoin pcI (bexpJoinI Γ b)) (ofDeclassCmd ℓ₀ cBranch) →
            BigStep cBranch.erase s s' → LowEquiv Γ (readLevel A) s s' := by
          intro cb s s' htb hbstep
          obtain ⟨t, ht⟩ := bigStep_to_cmd_execution ℓ₀ cb hbstep
          exact (highC_silent_cmd _ _ _ hpc' htb s s' t ht).1
        cases hs₁ with
        | iteTrue _ h₁' =>
          cases hs₂ with
          | iteTrue _ h₂' => exact (hSilent c₁ hty'.1 h₁').symm.trans (hLow.trans (hSilent c₁ hty'.1 h₂'))
          | iteFalse _ h₂' => exact (hSilent c₁ hty'.1 h₁').symm.trans (hLow.trans (hSilent c₂ hty'.2 h₂'))
        | iteFalse _ h₁' =>
          cases hs₂ with
          | iteTrue _ h₂' => exact (hSilent c₂ hty'.2 h₁').symm.trans (hLow.trans (hSilent c₁ hty'.1 h₂'))
          | iteFalse _ h₂' => exact (hSilent c₂ hty'.2 h₁').symm.trans (hLow.trans (hSilent c₂ hty'.2 h₂'))
    | «while» b c₀ ih =>
      intro hty' hNW' σ₁ σ₂ σ₁' σ₂' hLow hSub hEsc hs₁ hs₂
      by_cases hpc : bexpJoinC Γ b ≤ A.1
      · suffices hGenW : ∀ {s₁ s₂ s₁' s₂' : State},
            BigStep (.while b c₀.erase) s₁ s₁' → BigStep (.while b c₀.erase) s₂ s₂' →
            LowEquiv Γ (readLevel A) s₁ s₂ → EscapeAgreement E s₁ s₂ →
            LowEquiv Γ (readLevel A) s₁' s₂' from
          hGenW hs₁ hs₂ hLow hEsc
        intro s₁ s₂ s₁' s₂' hw₁
        generalize hcmd : Cmd.while b c₀.erase = cmd at hw₁
        intro hw₂ hLowW hEscW
        induction hw₁ generalizing s₂ with
        | whileFalse hb₁ =>
          obtain ⟨rfl, rfl⟩ := Cmd.while.inj hcmd
          cases hw₂ with
          | whileFalse => exact hLowW
          | whileTrue hb₂ _ _ =>
            have hbEq := bexp_coincidence fun y hy =>
              lowEquiv_readLevel_iff.mp hLowW y (le_trans (bexpJoinC_le_iff.mp hpc y hy) (le_refl _))
            exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
        | whileTrue hb₁ hc₁ _ _ ihw₁ =>
          obtain ⟨rfl, rfl⟩ := Cmd.while.inj hcmd
          cases hw₂ with
          | whileFalse hb₂ =>
            have hbEq := bexp_coincidence fun y hy =>
              lowEquiv_readLevel_iff.mp hLowW y (le_trans (bexpJoinC_le_iff.mp hpc y hy) (le_refl _))
            exact absurd (hb₁.symm.trans (hbEq.trans hb₂)) (by decide)
          | whileTrue _ hc₂ hw₂' =>
            have hMid := ih _ _ E hty' hNW' _ _ _ _ hLowW
              (fun e he => hSub e (by simp [DeclassCmd.escapeHatches, he])) hEscW hc₁ hc₂
            have ha₁ := noWriteToEscape_preserves (c := c₀) hNW' hc₁
            have ha₂ := noWriteToEscape_preserves (c := c₀) hNW' hc₂
            have hEscMid : EscapeAgreement E _ _ :=
              ⟨fun e he => (ha₁.1 e he).symm.trans ((hEscW.1 e he).trans (ha₂.1 e he)),
               fun b₀ hb₀ => (ha₁.2 b₀ hb₀).symm.trans ((hEscW.2 b₀ hb₀).trans (ha₂.2 b₀ hb₀))⟩
            exact ihw₁ rfl hw₂' hMid hEscMid
        | _ => simp at hcmd
      · have hpc' : ¬ (pcC ⊔ bexpJoinC Γ b) ≤ A.1 := fun h => hpc (le_trans le_sup_right h)
        have hSilentStep : ∀ {s s' : State}, BigStep (.while b c₀.erase) s s' →
            LowEquiv Γ (readLevel A) s s' := by
          intro s s' hw
          generalize hc : Cmd.while b c₀.erase = cmd at hw
          induction hw with
          | whileFalse => exact LowEquiv.refl _ _ _
          | whileTrue _ hc₁ _ _ ihw₁ =>
            obtain ⟨rfl, rfl⟩ := Cmd.while.inj hc
            obtain ⟨t, ht⟩ := bigStep_to_cmd_execution ℓ₀ c₀ hc₁
            exact (highC_silent_cmd _ _ _ hpc' hty' _ _ _ ht).1.trans (ihw₁ rfl)
          | _ => simp at hc
        exact (hSilentStep hs₁).symm.trans (hLow.trans (hSilentStep hs₂))
  exact fun σ₁ σ₂ σ₁' σ₂' hLow hEsc hs₁ hs₂ =>
    hGen ⊥ none c c.escapeHatches hty hNW σ₁ σ₂ σ₁' σ₂' hLow (fun _ h => h) hEsc hs₁ hs₂

end DelimitedRelease

-- **Askarov–Sabelfeld '07 Attacker Knowledge (`doi:10.1109/SP.2007.22`):** Set of initial
-- configurations indistinguishable to the attacker that produce identical low observations.
namespace AttackerKnowledge

/-- Attacker epistemic uncertainty set `K(s₀, equiv, obs)`. -/
def Knowledge {O S : Type*} (equiv : S → S → Prop) (obs : S → O) (s₀ : S) : Set S :=
  {s | equiv s₀ s ∧ obs s = obs s₀}

/-- **Gradual Release Monotonicity:** Adding further observable steps never increases attacker
knowledge (shrinking the uncertainty set). -/
theorem knowledge_antitone {O₁ O₂ S : Type*} {equiv : S → S → Prop}
    {obs₁ : S → O₁} {obs₂ : S → O₂} {proj : O₂ → O₁}
    (hproj : ∀ s, obs₁ s = proj (obs₂ s)) (s₀ : S) :
    Knowledge equiv obs₂ s₀ ⊆ Knowledge equiv obs₁ s₀ := by
  intro s ⟨heq, ho⟩
  exact ⟨heq, by rw [hproj s, hproj s₀, ho]⟩

/-- When an additional step preserves observations across equivalence classes, attacker knowledge
remains unchanged (**gradual release invariance at non-release steps**). -/
theorem knowledge_preserved_of_obs_eq {O S : Type*} {equiv : S → S → Prop}
    {obs₁ obs₂ : S → O} (heq : ∀ s, obs₂ s = obs₁ s) (s₀ : S) :
    Knowledge equiv obs₂ s₀ = Knowledge equiv obs₁ s₀ := by
  ext s; simp [Knowledge, heq]

/-- Observation-prefix instantiation (**Askarov–Sabelfeld '07 Gradual Release**): observing
more visible events (`k ≤ m` attacker observations) monotonically refines `Knowledge`. -/
theorem gradual_release_prefix_knowledge {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    {k m : Nat} (hkm : k ≤ m)
    (s₀ : State × List (Label L × Configuration L)) :
    Knowledge (fun a b => LowEquiv Γ ℓ a.1 b.1)
      (fun a => (observations Γ ℓ a.2).take m) s₀ ⊆
    Knowledge (fun a b => LowEquiv Γ ℓ a.1 b.1)
      (fun a => (observations Γ ℓ a.2).take k) s₀ :=
  knowledge_antitone
    (proj := List.take k)
    (fun a => by rw [List.take_take, Nat.min_eq_left hkm]) s₀

/-- Appending strictly invisible steps (`¬ Visible Γ ℓ ev.1`) leaves attacker knowledge over
`observations Γ ℓ` completely invariant (**gradual release non-release step invariance**). -/
theorem gradual_release_nonrelease_invariant {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (tail : State × List (Label L × Configuration L) → List (Label L × Configuration L))
    (hHidden : ∀ a p, p ∈ tail a → ¬ Visible Γ ℓ p.1)
    (s₀ : State × List (Label L × Configuration L)) :
    Knowledge (fun a b => LowEquiv Γ ℓ a.1 b.1)
      (fun a => observations Γ ℓ (a.2 ++ tail a)) s₀ =
    Knowledge (fun a b => LowEquiv Γ ℓ a.1 b.1)
      (fun a => observations Γ ℓ a.2) s₀ := by
  refine knowledge_preserved_of_obs_eq (fun a => ?_) s₀
  rw [observations_append]
  have hNil : ∀ xs, (∀ p ∈ xs, ¬ Visible Γ ℓ p.1) → observations Γ ℓ xs = [] := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      rw [observations_cons_nvis (hxs hd List.mem_cons_self)]
      exact ih fun p hp => hxs p (List.mem_cons_of_mem _ hp)
  rw [hNil (tail a) (hHidden a), List.append_nil]

end AttackerKnowledge

-- **Location Trace Compatibility:** Equating per-variable projection histories of visible
-- memory updates across low variables.
namespace LocationTraceCompatibility

/-- Per-location write history extracted from an execution trace at visible locations `Γ x ≤ ℓ`. -/
noncomputable def locationObs {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (t : List (Label L × Configuration L)) (x : Nat) : List Nat :=
  (observations Γ ℓ t).map fun σ => σ x

/-- Two traces are location-trace compatible if they agree at every public variable `Γ x ≤ ℓ`. -/
def LocationTraceCompatible {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (t₁ t₂ : List (Label L × Configuration L)) : Prop :=
  ∀ x, Γ x ≤ ℓ → locationObs Γ ℓ t₁ x = locationObs Γ ℓ t₂ x

/-- High-stutter equivalence implies location-trace compatibility. -/
theorem locationTraceCompatible_of_highStutter {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {q₁ q₂ : Configuration L} {t₁ t₂ : List (Label L × Configuration L)}
    (h : HighStutterEquiv Γ ℓ q₁ q₂ t₁ t₂) :
    LocationTraceCompatible Γ ℓ t₁ t₂ := by
  intro x hx
  have hObs := forall₂_tail h
  dsimp only [locationObs]
  generalize observations Γ ℓ t₁ = o₁ at hObs ⊢
  generalize observations Γ ℓ t₂ = o₂ at hObs ⊢
  induction hObs with
  | nil => rfl
  | cons hlow _ ih =>
    simp only [List.map_cons]
    exact congrArg₂ List.cons (lowEquiv_iff.mp hlow x hx) ih

end LocationTraceCompatibility

-- **Observational Determinism (`Zdancewic–Myers '03`):** Low-equivalent configurations yield
-- location-trace compatible terminating runs.
namespace ObservationalDeterminism

open LocationTraceCompatibility

/-- Observational determinism over `Configuration L`: terminating runs from `q₁, q₂` are
location-trace compatible. -/
def ObsDeterministic {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (q₁ q₂ : Configuration L) : Prop :=
  ∀ t₁ t₂, TerminatingTrace q₁ t₁ → TerminatingTrace q₂ t₂ →
    LocationTraceCompatible Γ ℓ t₁ t₂

/-- Weak indistinguishability immediately implies observational determinism. -/
theorem obsDeterministic_of_weakIndist {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {q₁ q₂ : Configuration L} (h : WeakIndistinguishable Γ ℓ q₁ q₂) :
    ObsDeterministic Γ ℓ q₁ q₂ :=
  fun t₁ t₂ ht₁ ht₂ => locationTraceCompatible_of_highStutter (h t₁ t₂ ht₁ ht₂)

end ObservationalDeterminism

-- **Output Noninterference:** Equality of attacker-observable output projections along traces.
namespace OutputNoninterference

/-- Projected low-store trace along an execution trace. -/
noncomputable def traceOutputs {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (t : List (Label L × Configuration L)) : List (List (Nat × Nat)) :=
  (observations Γ ℓ t).map fun _ => []

/-- Concrete output stream of a single public channel `ch` along an execution trace. -/
noncomputable def channelOutputs {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L) (ch : Nat)
    (t : List (Label L × Configuration L)) : List Nat :=
  (observations Γ ℓ t).map fun σ => σ ch

/-- Output noninterference on channel `ch`: terminating runs produce identical output lists. -/
def OutputNoninterfering {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L) (ch : Nat)
    (q₁ q₂ : Configuration L) : Prop :=
  ∀ t₁ t₂, TerminatingTrace q₁ t₁ → TerminatingTrace q₂ t₂ →
    channelOutputs Γ ℓ ch t₁ = channelOutputs Γ ℓ ch t₂

/-- Any typed closed command satisfying `ContextTyped Γ A ⊥ none (.closed d)` induces output
noninterference on every public channel `ch` once attacker runs terminate indistinguishably. -/
theorem outputNoninterfering_of_robust_closed {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] {Γ : Nat → C × I} {A : C × I} {ch : Nat}
    (hch : (Γ ch).1 ≤ A.1) {d : Command (C × I)} (hty : CmdTyped Γ A ⊥ none d)
    {M₁ M₂ : State}
    (hS : StrongIndistinguishable Γ (readLevel A) (d, M₁) (d, M₂)) :
    OutputNoninterfering Γ (readLevel A) ch (d, M₁) (d, M₂) := by
  intro t₁ t₂ ht₁ ht₂
  have hRob := robust_of_typed (c := .closed d) hty M₁ M₂ Fin.elim0 Fin.elim0
    (fun i => i.elim0) (fun i => i.elim0) hS
  have hCompat := LocationTraceCompatibility.locationTraceCompatible_of_highStutter
    (hRob t₁ t₂ ht₁ ht₂)
  exact hCompat ch (by simp [readLevel, Prod.le_def, le_top, hch])

end OutputNoninterference

end PNP.MSZ06RobustDeclassificationTheorem
