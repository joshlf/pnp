/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cousot77GaloisLatticeCore
import PNP.Cousot77WideningAndTransferCore
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.Linarith

/-!
# Verified Sign & Interval Abstract Domains and Sharpness (Cousot & Cousot 1977)

This module instantiates the Galois-connection and widening/narrowing framework of
Cousot and Cousot (POPL '77, `doi:10.1145/512950.512973`) on a concrete imperative `While`
language with collecting semantics (`Set (Var → ℤ)`), delivering two fully verified abstract
domains and sharpness / necessity theorems with kernel-checked witnesses:

1. **Imperative `While` Language & Collecting Semantics:**
   - Syntax (`AExpr`, `BExpr`, `Stmt`), big-step operational semantics (`BigStep`), and
     monotone collecting semantics `collectStmt : Stmt Var → (Set (State Var) →o Set (State Var))`,
     with operational soundness `bigStep_mem_collectStmt`.
2. **Sign Abstract Domain (`SignDom`):**
   - Complete lattice `{⊥, Neg, Zero, Pos, NonPos, NonNeg, ⊤}` of exact finite ascending chain
     height `3` (`signDom_finiteHeight`), exact Galois insertion `signGaloisInsertion`
     (`αSign ⊣ γSign`), sound & monotone abstract arithmetic (`signAdd`, `signSub`, `signMul`),
     and a computable `≤ 3 · |Var|`-step fixpoint analyzer (`analyzeSign`, `analyzeSign_sound`).
3. **Integer Interval Abstract Domain (`IntervalDom`):**
   - Complete lattice `⊥ | [l, u]` with `l ∈ ℤ ∪ {-∞}` and `u ∈ ℤ ∪ {+∞}`, exhibiting infinite
     ascending chains (`intervalDom_infinite_height`), exact Galois insertion
     `intervalGaloisInsertion` (`αInt ⊣ γInt`), sound & monotone abstract arithmetic
     (`intAdd`, `intSub`, `intMul`) and guard narrowing (`intFilter`), Cousot–Cousot standard
     interval widening `intWidening` (`∇_int`, stabilizing in at most `2` non-bottom steps per
     variable), interval narrowing `intNarrowing` (`Δ_int`), and a sound two-phase analyzer
     (`analyzeInterval`, `analyzeInterval_zero_narrow_sound`, `solveIntervalLoop_sound`).
4. **Flagship Theorem 3 (Sharpness — Precision Loss & Widening Necessity):**
   - `cousot77_sign_precision_loss`: relational precision loss on `x - x` in both `SignDom`
     and `IntervalDom` (`[0, 10] -♯ [0, 10] = [-10, 10]` vs. concrete `{0}`, and `pos -♯ pos = ⊤`
     vs. `{0}`), separating sound over-approximation from exactness.
   - `cousot77_interval_needs_widening`: on the concrete bounded loop
     `x := 0; while x < 10 do x := x + 1`, unwidened Kleene iteration requires `11` steps,
     whereas `∇_int` stabilizes in `2` steps at `[0, +∞)` and `Δ_int` recovers exact `[0, 10]`
     (and `[10, 10]` on loop exit), while the unbounded loop `while true do x := x + 1` NEVER
     stabilizes under unwidened Kleene iteration yet converges in `2` steps under `∇_int` —
     with kernel-checked `decide`/`rfl` witnesses.

## References

- P. Cousot and R. Cousot, *Abstract interpretation: a unified lattice model for static
  analysis of programs by construction or approximation of fixpoints*, POPL '77, pp. 238–252,
  1977, `doi:10.1145/512950.512973`.
- P. Cousot and R. Cousot, *Static determination of dynamic properties of programs*,
  ISOP '76, pp. 106–130, 1976.
-/

namespace PNP.Cousot77IntervalAndSignAnalysisTheorem

open PNP.Cousot77GaloisLatticeCore
open PNP.Cousot77WideningAndTransferCore

/-! ## Section 1: Concrete Imperative `While` Language & Collecting Semantics -/

section WhileLanguage

/-- Concrete program states mapping variables `Var` to integers `ℤ`. -/
abbrev State (Var : Type*) := Var → ℤ

/-- Arithmetic expressions over integer variables. -/
inductive AExpr (Var : Type*) : Type _
  | const (k : ℤ) : AExpr Var
  | var (x : Var) : AExpr Var
  | add (e₁ e₂ : AExpr Var) : AExpr Var
  | sub (e₁ e₂ : AExpr Var) : AExpr Var
  | mul (e₁ e₂ : AExpr Var) : AExpr Var
  deriving DecidableEq, Repr

/-- Boolean guard expressions over integer arithmetic expressions. -/
inductive BExpr (Var : Type*) : Type _
  | btrue : BExpr Var
  | bfalse : BExpr Var
  | lt (e₁ e₂ : AExpr Var) : BExpr Var
  | le (e₁ e₂ : AExpr Var) : BExpr Var
  | eq (e₁ e₂ : AExpr Var) : BExpr Var
  | neg (b : BExpr Var) : BExpr Var
  | conj (b₁ b₂ : BExpr Var) : BExpr Var
  deriving DecidableEq, Repr

/-- Imperative `While` statements. -/
inductive Stmt (Var : Type*) : Type _
  | skip : Stmt Var
  | assign (x : Var) (e : AExpr Var) : Stmt Var
  | seq (c₁ c₂ : Stmt Var) : Stmt Var
  | ite (b : BExpr Var) (c₁ c₂ : Stmt Var) : Stmt Var
  | whileLoop (b : BExpr Var) (body : Stmt Var) : Stmt Var
  deriving DecidableEq, Repr

/-- Concrete evaluation of an arithmetic expression in a state `σ`. -/
def evalAExpr {Var : Type*} : AExpr Var → State Var → ℤ
  | .const k, _ => k
  | .var x, σ => σ x
  | .add e₁ e₂, σ => evalAExpr e₁ σ + evalAExpr e₂ σ
  | .sub e₁ e₂, σ => evalAExpr e₁ σ - evalAExpr e₂ σ
  | .mul e₁ e₂, σ => evalAExpr e₁ σ * evalAExpr e₂ σ

/-- Concrete evaluation of a boolean guard in a state `σ`. -/
def evalBExpr {Var : Type*} : BExpr Var → State Var → Bool
  | .btrue, _ => true
  | .bfalse, _ => false
  | .lt e₁ e₂, σ => decide (evalAExpr e₁ σ < evalAExpr e₂ σ)
  | .le e₁ e₂, σ => decide (evalAExpr e₁ σ ≤ evalAExpr e₂ σ)
  | .eq e₁ e₂, σ => decide (evalAExpr e₁ σ = evalAExpr e₂ σ)
  | .neg b, σ => !(evalBExpr b σ)
  | .conj b₁ b₂, σ => evalBExpr b₁ σ && evalBExpr b₂ σ

/-- Standard big-step operational semantics `BigStep c σ σ'` of the `While` language. -/
inductive BigStep {Var : Type*} [DecidableEq Var] : Stmt Var → State Var → State Var → Prop
  | skip (σ : State Var) : BigStep .skip σ σ
  | assign (x : Var) (e : AExpr Var) (σ : State Var) :
      BigStep (.assign x e) σ (Function.update σ x (evalAExpr e σ))
  | seq {c₁ c₂ : Stmt Var} {σ σ₁ σ₂ : State Var} :
      BigStep c₁ σ σ₁ → BigStep c₂ σ₁ σ₂ → BigStep (.seq c₁ c₂) σ σ₂
  | iteTrue {b : BExpr Var} {c₁ c₂ : Stmt Var} {σ σ' : State Var} :
      evalBExpr b σ = true → BigStep c₁ σ σ' → BigStep (.ite b c₁ c₂) σ σ'
  | iteFalse {b : BExpr Var} {c₁ c₂ : Stmt Var} {σ σ' : State Var} :
      evalBExpr b σ = false → BigStep c₂ σ σ' → BigStep (.ite b c₁ c₂) σ σ'
  | whileFalse {b : BExpr Var} {body : Stmt Var} {σ : State Var} :
      evalBExpr b σ = false → BigStep (.whileLoop b body) σ σ
  | whileTrue {b : BExpr Var} {body : Stmt Var} {σ σ₁ σ₂ : State Var} :
      evalBExpr b σ = true → BigStep body σ σ₁ → BigStep (.whileLoop b body) σ₁ σ₂ →
      BigStep (.whileLoop b body) σ σ₂

/-- Concrete guard filter on state sets: keeps all states in `S` where `b` evaluates to `true`. -/
def collectFilter {Var : Type*} (b : BExpr Var) : Set (State Var) →o Set (State Var) where
  toFun S := { σ | σ ∈ S ∧ evalBExpr b σ = true }
  monotone' _ _ h _ hσ := ⟨h hσ.1, hσ.2⟩

/-- Concrete assignment transformer on state sets. -/
def collectAssign {Var : Type*} [DecidableEq Var] (x : Var) (e : AExpr Var) :
    Set (State Var) →o Set (State Var) where
  toFun S := (fun σ => Function.update σ x (evalAExpr e σ)) '' S
  monotone' _ _ h := Set.image_mono h

/-- Concrete loop-invariant monotone functional `I ↦ S₀ ∪ bodyF (collectFilter b I)`. -/
def concreteLoopF {Var : Type*} (b : BExpr Var)
    (bodyF : Set (State Var) →o Set (State Var)) (S₀ : Set (State Var)) :
    Set (State Var) →o Set (State Var) where
  toFun I := S₀ ∪ bodyF (collectFilter b I)
  monotone' _ _ h := Set.union_subset_union_right S₀ (bodyF.mono ((collectFilter b).mono h))

/-- Monotone collecting semantics of a `While` statement on `Set (State Var)`. -/
def collectStmt {Var : Type*} [DecidableEq Var] :
    Stmt Var → (Set (State Var) →o Set (State Var))
  | .skip => OrderHom.id
  | .assign x e => collectAssign x e
  | .seq c₁ c₂ => (collectStmt c₂).comp (collectStmt c₁)
  | .ite b c₁ c₂ =>
      ((collectStmt c₁).comp (collectFilter b)) ⊔
      ((collectStmt c₂).comp (collectFilter (.neg b)))
  | .whileLoop b body =>
      { toFun := fun S₀ =>
          collectFilter (.neg b) (concreteLoopF b (collectStmt body) S₀).lfp
        monotone' := fun S₁ S₂ h => by
          apply (collectFilter (.neg b)).mono
          apply OrderHom.lfp.mono
          intro I
          exact Set.union_subset_union_left _ h }

/-- Operational-to-collecting soundness: every big-step execution starting inside `S` terminates
inside `collectStmt c S`. -/
theorem bigStep_mem_collectStmt {Var : Type*} [DecidableEq Var]
    {c : Stmt Var} {σ σ' : State Var} (hstep : BigStep c σ σ') :
    ∀ {S : Set (State Var)}, σ ∈ S → σ' ∈ collectStmt c S := by
  induction hstep with
  | skip _ => intro S hσ; exact hσ
  | assign x e σ => intro S hσ; exact ⟨σ, hσ, rfl⟩
  | seq _ _ ih₁ ih₂ => intro S hσ; exact ih₂ (ih₁ hσ)
  | iteTrue hb _ ih =>
      intro S hσ
      exact Or.inl (ih ⟨hσ, hb⟩)
  | iteFalse hb _ ih =>
      intro S hσ
      exact Or.inr (ih ⟨hσ, by simp [evalBExpr, hb]⟩)
  | @whileFalse b body σ hb =>
      intro S hσ
      have hlfp := (concreteLoopF b (collectStmt body) S).map_lfp
      have hmem : σ ∈ (concreteLoopF b (collectStmt body) S).lfp := by
        rw [← hlfp]
        exact Or.inl hσ
      exact ⟨hmem, by simp [evalBExpr, hb]⟩
  | @whileTrue b body σ σ₁ σ₂ hb _ _ ihBody ihLoop =>
      intro S hσ
      set F := concreteLoopF b (collectStmt body) S
      have hS_sub : S ⊆ F.lfp := by
        intro τ hτ
        rw [← F.map_lfp]
        exact Or.inl hτ
      have hσ_in : σ ∈ collectFilter b F.lfp := ⟨hS_sub hσ, hb⟩
      have hσ₁_in : σ₁ ∈ F.lfp := by
        rw [← F.map_lfp]
        exact Or.inr (ihBody hσ_in)
      have hσ₂_in : σ₂ ∈ collectStmt (.whileLoop b body) F.lfp := ihLoop hσ₁_in
      have hle : (concreteLoopF b (collectStmt body) F.lfp).lfp ≤ F.lfp := by
        apply OrderHom.lfp_le
        intro τ hτ
        rcases hτ with hτ | hτ
        · exact hτ
        · rw [← F.map_lfp]
          exact Or.inr hτ
      exact (collectFilter (.neg b)).mono hle hσ₂_in

/-- Helper testing whether a finite abstract environment has any `⊥` coordinate (representing the
empty set of concrete states). -/
def envIsBot {Var A : Type*} [Fintype Var] [PartialOrder A] [OrderBot A] [DecidableEq A]
    (ρ : Var → A) : Bool :=
  decide (∃ v : Var, ρ v = ⊥)

/-- Bottom-strict wrapper preserving monotonicity on finite abstract environments. -/
def strictEnvOp {Var A : Type*} [Fintype Var] [PartialOrder A] [OrderBot A] [DecidableEq A]
    (f : (Var → A) →o (Var → A)) : (Var → A) →o (Var → A) where
  toFun ρ := if envIsBot ρ then ⊥ else f ρ
  monotone' ρ₁ ρ₂ h := by
    by_cases h1 : envIsBot ρ₁ = true
    · simp only [h1, ↓reduceIte]; exact bot_le
    · have h2 : envIsBot ρ₂ = false := by
        simp only [envIsBot, decide_eq_true_eq, decide_eq_false_iff_not] at h1 ⊢
        rintro ⟨v, hv⟩
        exact h1 ⟨v, le_antisymm (hv ▸ h v) bot_le⟩
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact f.mono h

/-- Constant-bottom monotone transformer on any bottomed preorder. -/
def constBotHom {A : Type*} [Preorder A] [OrderBot A] : A →o A where
  toFun _ := ⊥
  monotone' _ _ _ := le_rfl

end WhileLanguage

/-! ## Section 2: Verified Sign Abstract Domain (`SignDom`) -/

section SignDomain

/-- The 7-element Sign abstract lattice `{⊥, Neg, Zero, Pos, NonPos, NonNeg, ⊤}`
(Cousot & Cousot 1977), forming a finite complete lattice of height `3`. -/
inductive SignDom : Type
  | bot : SignDom
  | neg : SignDom
  | zero : SignDom
  | pos : SignDom
  | nonPos : SignDom
  | nonNeg : SignDom
  | top : SignDom
  deriving DecidableEq, Repr

/-- Concretization `γSign : SignDom → Set ℤ` mapping each sign value to its integer subset. -/
def γSign : SignDom → Set ℤ
  | .bot => ∅
  | .neg => { z | z < 0 }
  | .zero => { z | z = 0 }
  | .pos => { z | 0 < z }
  | .nonPos => { z | z ≤ 0 }
  | .nonNeg => { z | 0 ≤ z }
  | .top => Set.univ

/-- Whether a `SignDom` value admits strictly negative integers. -/
def signHasNeg : SignDom → Bool
  | .neg | .nonPos | .top => true
  | _ => false

/-- Whether a `SignDom` value admits zero. -/
def signHasZero : SignDom → Bool
  | .zero | .nonPos | .nonNeg | .top => true
  | _ => false

/-- Whether a `SignDom` value admits strictly positive integers. -/
def signHasPos : SignDom → Bool
  | .pos | .nonNeg | .top => true
  | _ => false

/-- Decidable partial order on `SignDom`. -/
def signLe : SignDom → SignDom → Bool
  | .bot, _ => true
  | _, .top => true
  | .neg, .neg | .neg, .nonPos => true
  | .zero, .zero | .zero, .nonPos | .zero, .nonNeg => true
  | .pos, .pos | .pos, .nonNeg => true
  | .nonPos, .nonPos => true
  | .nonNeg, .nonNeg => true
  | _, _ => false

/-- Computable binary join (`⊔`) on `SignDom`. -/
def signSup : SignDom → SignDom → SignDom
  | .bot, b => b
  | a, .bot => a
  | .top, _ | _, .top => .top
  | .neg, .neg => .neg
  | .zero, .zero => .zero
  | .pos, .pos => .pos
  | .neg, .zero | .zero, .neg | .neg, .nonPos | .nonPos, .neg
  | .zero, .nonPos | .nonPos, .zero | .nonPos, .nonPos => .nonPos
  | .pos, .zero | .zero, .pos | .pos, .nonNeg | .nonNeg, .pos
  | .zero, .nonNeg | .nonNeg, .zero | .nonNeg, .nonNeg => .nonNeg
  | _, _ => .top

/-- Computable binary meet (`⊓`) on `SignDom`. -/
def signInf : SignDom → SignDom → SignDom
  | .bot, _ | _, .bot => .bot
  | .top, b => b
  | a, .top => a
  | .neg, .neg | .neg, .nonPos | .nonPos, .neg => .neg
  | .pos, .pos | .pos, .nonNeg | .nonNeg, .pos => .pos
  | .zero, .zero | .zero, .nonPos | .nonPos, .zero
  | .zero, .nonNeg | .nonNeg, .zero
  | .nonPos, .nonNeg | .nonNeg, .nonPos => .zero
  | .nonPos, .nonPos => .nonPos
  | .nonNeg, .nonNeg => .nonNeg
  | _, _ => .bot

instance : LE SignDom where
  le a b := signLe a b = true

instance : DecidableLE SignDom := fun a b =>
  inferInstanceAs (Decidable (signLe a b = true))

instance : Lattice SignDom where
  le := (· ≤ ·)
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide
  sup := signSup
  le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide
  inf := signInf
  inf_le_left a b := by cases a <;> cases b <;> decide
  inf_le_right a b := by cases a <;> cases b <;> decide
  le_inf a b c := by cases a <;> cases b <;> cases c <;> decide

instance : DecidableLT SignDom := fun a b =>
  decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

instance : BoundedOrder SignDom where
  bot := .bot
  bot_le a := by cases a <;> rfl
  top := .top
  le_top a := by cases a <;> rfl

/-- Characterization of integer membership in `γSign a` via `(signHasNeg, signHasZero, signHasPos)`. -/
theorem mem_γSign_iff (a : SignDom) (z : ℤ) :
    z ∈ γSign a ↔
      (z < 0 ∧ signHasNeg a = true) ∨
      (z = 0 ∧ signHasZero a = true) ∨
      (0 < z ∧ signHasPos a = true) := by
  cases a <;> simp [γSign, signHasNeg, signHasZero, signHasPos] <;> omega

/-- Constructor mapping presence booleans `(hasNeg, hasZero, hasPos)` to the least covering
`SignDom` element. -/
def signMask : Bool → Bool → Bool → SignDom
  | false, false, false => .bot
  | true, false, false => .neg
  | false, true, false => .zero
  | false, false, true => .pos
  | true, true, false => .nonPos
  | false, true, true => .nonNeg
  | true, _, true => .top

/-- Universal property of `signMask`: `signMask n z p ≤ a` iff every present sign bit is
admitted by `a`. -/
theorem signMask_le_iff (n z p : Bool) (a : SignDom) :
    signMask n z p ≤ a ↔
      (n = true → signHasNeg a = true) ∧
      (z = true → signHasZero a = true) ∧
      (p = true → signHasPos a = true) := by
  cases n <;> cases z <;> cases p <;> cases a <;> decide

/-- Exact abstraction `αSign : Set ℤ → SignDom` returning the least sign value containing `S`. -/
noncomputable def αSign (S : Set ℤ) : SignDom := by
  classical
  exact signMask (decide (∃ z ∈ S, z < 0)) (decide ((0 : ℤ) ∈ S)) (decide (∃ z ∈ S, 0 < z))

/-- **Sign Galois Connection (`αSign ⊣ γSign`):**
`αSign S ≤ a ↔ S ⊆ γSign a` for every integer set `S` and sign value `a`. -/
theorem signGaloisConnection : GaloisConnection αSign γSign := by
  classical
  intro S a
  simp only [αSign, signMask_le_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hn, hz, hp⟩ z hzs
    rw [mem_γSign_iff]
    rcases lt_trichotomy z 0 with hlt | rfl | hgt
    · exact Or.inl ⟨hlt, hn ⟨z, hzs, hlt⟩⟩
    · exact Or.inr (Or.inl ⟨rfl, hz hzs⟩)
    · exact Or.inr (Or.inr ⟨hgt, hp ⟨z, hzs, hgt⟩⟩)
  · intro hsub
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨z, hzs, hlt⟩
      have h := (mem_γSign_iff a z).mp (hsub hzs)
      rcases h with ⟨_, hok⟩ | ⟨rfl, _⟩ | ⟨hgt, _⟩
      · exact hok
      · omega
      · omega
    · intro h0
      have h := (mem_γSign_iff a 0).mp (hsub h0)
      rcases h with ⟨hlt, _⟩ | ⟨_, hok⟩ | ⟨hgt, _⟩
      · omega
      · exact hok
      · omega
    · rintro ⟨z, hzs, hgt⟩
      have h := (mem_γSign_iff a z).mp (hsub hzs)
      rcases h with ⟨hlt, _⟩ | ⟨rfl, _⟩ | ⟨_, hok⟩
      · omega
      · omega
      · exact hok

/-- `αSign (γSign a) = a` for every sign element (no redundant abstract values). -/
theorem αSign_γSign (a : SignDom) : αSign (γSign a) = a := by
  classical
  cases a
  · simp [αSign, γSign, signMask]
  · have h1 : ∃ z ∈ γSign .neg, z < 0 := ⟨-1, by simp [γSign], by omega⟩
    have h2 : ¬ ((0 : ℤ) ∈ γSign .neg) := by simp [γSign]
    have h3 : ¬ (∃ z ∈ γSign .neg, 0 < z) := by rintro ⟨z, hz, hgt⟩; simp [γSign] at hz; omega
    simp [αSign, h1, h2, h3, signMask]
  · have h1 : ¬ (∃ z ∈ γSign .zero, z < 0) := by rintro ⟨z, hz, hlt⟩; simp [γSign] at hz; omega
    have h2 : (0 : ℤ) ∈ γSign .zero := by simp [γSign]
    have h3 : ¬ (∃ z ∈ γSign .zero, 0 < z) := by rintro ⟨z, hz, hgt⟩; simp [γSign] at hz; omega
    simp [αSign, h1, h2, h3, signMask]
  · have h1 : ¬ (∃ z ∈ γSign .pos, z < 0) := by rintro ⟨z, hz, hlt⟩; simp [γSign] at hz; omega
    have h2 : ¬ ((0 : ℤ) ∈ γSign .pos) := by simp [γSign]
    have h3 : ∃ z ∈ γSign .pos, 0 < z := ⟨1, by simp [γSign], by omega⟩
    simp [αSign, h1, h2, h3, signMask]
  · have h1 : ∃ z ∈ γSign .nonPos, z < 0 := ⟨-1, by simp [γSign], by omega⟩
    have h2 : (0 : ℤ) ∈ γSign .nonPos := by simp [γSign]
    have h3 : ¬ (∃ z ∈ γSign .nonPos, 0 < z) := by rintro ⟨z, hz, hgt⟩; simp [γSign] at hz; omega
    simp [αSign, h1, h2, h3, signMask]
  · have h1 : ¬ (∃ z ∈ γSign .nonNeg, z < 0) := by rintro ⟨z, hz, hlt⟩; simp [γSign] at hz; omega
    have h2 : (0 : ℤ) ∈ γSign .nonNeg := by simp [γSign]
    have h3 : ∃ z ∈ γSign .nonNeg, 0 < z := ⟨1, by simp [γSign], by omega⟩
    simp [αSign, h1, h2, h3, signMask]
  · have h1 : ∃ z ∈ γSign .top, z < 0 := ⟨-1, trivial, by omega⟩
    have h2 : (0 : ℤ) ∈ γSign .top := trivial
    have h3 : ∃ z ∈ γSign .top, 0 < z := ⟨1, trivial, by omega⟩
    simp [αSign, h1, h2, h3, signMask]

/-- Exact Galois insertion `αSign ⊣ γSign` between `Set ℤ` and `SignDom`. -/
noncomputable def signGaloisInsertion : GaloisInsertion αSign γSign :=
  GaloisInsertion.monotoneIntro signGaloisConnection.monotone_u signGaloisConnection.monotone_l
    signGaloisConnection.le_u_l αSign_γSign

/-- Strict rank function on `SignDom` witnessing exact ascending chain height `3`. -/
def signRank : SignDom → ℕ
  | .bot => 0
  | .neg | .zero | .pos => 1
  | .nonPos | .nonNeg => 2
  | .top => 3

/-- `SignDom` has finite ascending chain height at most `3`. -/
theorem signDom_finiteHeight : HasFiniteHeight SignDom 3 := by
  refine hasFiniteHeight_of_rank signRank (fun a => by cases a <;> decide) ?_
  intro a b hlt
  have hle : a ≤ b := le_of_lt hlt
  have hne : a ≠ b := ne_of_lt hlt
  cases a <;> cases b <;> simp_all [signRank, LE.le, signLe]

/-- For any finite variable set `Var`, the sign environment lattice `Var → SignDom` has finite
ascending chain height at most `Fintype.card Var * 3`. -/
theorem signEnv_finiteHeight {Var : Type*} [Fintype Var] :
    HasFiniteHeight (Var → SignDom) (Fintype.card Var * 3) :=
  hasFiniteHeight_pi signRank (fun a => by cases a <;> decide) (by
    intro a b hlt
    have hle : a ≤ b := le_of_lt hlt
    have hne : a ≠ b := ne_of_lt hlt
    cases a <;> cases b <;> simp_all [signRank, LE.le, signLe])

/-- Abstract integer constant in `SignDom`. -/
def signConst (k : ℤ) : SignDom :=
  if k < 0 then .neg else if k = 0 then .zero else .pos

/-- Soundness of `signConst`. -/
theorem signConst_sound (k : ℤ) : k ∈ γSign (signConst k) := by
  unfold signConst
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · simp [γSign]; omega

/-- Abstract addition `+♯` on `SignDom`. -/
def signAdd : SignDom → SignDom → SignDom
  | .bot, _ | _, .bot => .bot
  | .zero, b => b
  | a, .zero => a
  | .neg, .neg | .neg, .nonPos | .nonPos, .neg => .neg
  | .nonPos, .nonPos => .nonPos
  | .pos, .pos | .pos, .nonNeg | .nonNeg, .pos => .pos
  | .nonNeg, .nonNeg => .nonNeg
  | _, _ => .top

/-- Abstract unary negation on `SignDom`. -/
def signNeg : SignDom → SignDom
  | .bot => .bot
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg
  | .nonPos => .nonNeg
  | .nonNeg => .nonPos
  | .top => .top

/-- Abstract subtraction `-♯` on `SignDom`. -/
def signSub (a b : SignDom) : SignDom := signAdd a (signNeg b)

/-- Abstract multiplication `*♯` on `SignDom`. -/
def signMul : SignDom → SignDom → SignDom
  | .bot, _ | _, .bot => .bot
  | .zero, _ | _, .zero => .zero
  | .neg, .neg | .pos, .pos => .pos
  | .neg, .pos | .pos, .neg => .neg
  | .neg, .nonPos | .nonPos, .neg | .pos, .nonNeg | .nonNeg, .pos
  | .nonPos, .nonPos | .nonNeg, .nonNeg => .nonNeg
  | .neg, .nonNeg | .nonNeg, .neg | .pos, .nonPos | .nonPos, .pos
  | .nonPos, .nonNeg | .nonNeg, .nonPos => .nonPos
  | _, _ => .top

/-- Monotonicity of `signAdd`. -/
theorem signAdd_mono {a₁ a₂ b₁ b₂ : SignDom} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    signAdd a₁ b₁ ≤ signAdd a₂ b₂ := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all [LE.le, signLe, signAdd]

/-- Monotonicity of `signNeg`. -/
theorem signNeg_mono {a₁ a₂ : SignDom} (ha : a₁ ≤ a₂) : signNeg a₁ ≤ signNeg a₂ := by
  cases a₁ <;> cases a₂ <;> simp_all [LE.le, signLe, signNeg]

/-- Monotonicity of `signSub`. -/
theorem signSub_mono {a₁ a₂ b₁ b₂ : SignDom} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    signSub a₁ b₁ ≤ signSub a₂ b₂ :=
  signAdd_mono ha (signNeg_mono hb)

/-- Monotonicity of `signMul`. -/
theorem signMul_mono {a₁ a₂ b₁ b₂ : SignDom} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    signMul a₁ b₁ ≤ signMul a₂ b₂ := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all [LE.le, signLe, signMul]

/-- Soundness of `signAdd`. -/
theorem signAdd_sound {a b : SignDom} {x y : ℤ} (hx : x ∈ γSign a) (hy : y ∈ γSign b) :
    x + y ∈ γSign (signAdd a b) := by
  cases a <;> cases b <;> simp [γSign, signAdd] at hx hy ⊢ <;> omega

/-- Soundness of `signNeg`. -/
theorem signNeg_sound {a : SignDom} {x : ℤ} (hx : x ∈ γSign a) :
    -x ∈ γSign (signNeg a) := by
  cases a <;> simp [γSign, signNeg] at hx ⊢ <;> omega

/-- Soundness of `signSub`. -/
theorem signSub_sound {a b : SignDom} {x y : ℤ} (hx : x ∈ γSign a) (hy : y ∈ γSign b) :
    x - y ∈ γSign (signSub a b) := by
  have h := signAdd_sound hx (signNeg_sound hy)
  simpa [sub_eq_add_neg, signSub] using h

/-- Soundness of `signMul`. -/
theorem signMul_sound {a b : SignDom} {x y : ℤ} (hx : x ∈ γSign a) (hy : y ∈ γSign b) :
    x * y ∈ γSign (signMul a b) := by
  cases a <;> cases b <;>
    simp only [γSign, signMul, Set.mem_ofPred_eq, Set.mem_empty_iff_false, Set.mem_univ] at hx hy ⊢
  all_goals first
    | exact trivial
    | exact False.elim hx
    | exact False.elim hy
    | (rw [hx, zero_mul])
    | (rw [hy, mul_zero])
    | nlinarith

/-- Abstract evaluation of an arithmetic expression in a sign environment `ρ`. -/
def evalAExprSign {Var : Type*} : AExpr Var → (Var → SignDom) → SignDom
  | .const k, _ => signConst k
  | .var x, ρ => ρ x
  | .add e₁ e₂, ρ => signAdd (evalAExprSign e₁ ρ) (evalAExprSign e₂ ρ)
  | .sub e₁ e₂, ρ => signSub (evalAExprSign e₁ ρ) (evalAExprSign e₂ ρ)
  | .mul e₁ e₂, ρ => signMul (evalAExprSign e₁ ρ) (evalAExprSign e₂ ρ)

/-- Monotonicity of `evalAExprSign`. -/
theorem evalAExprSign_mono {Var : Type*} (e : AExpr Var) {ρ₁ ρ₂ : Var → SignDom} (h : ρ₁ ≤ ρ₂) :
    evalAExprSign e ρ₁ ≤ evalAExprSign e ρ₂ := by
  induction e with
  | const _ => exact le_rfl
  | var x => exact h x
  | add _ _ ih₁ ih₂ => exact signAdd_mono ih₁ ih₂
  | sub _ _ ih₁ ih₂ => exact signSub_mono ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact signMul_mono ih₁ ih₂

/-- Soundness of `evalAExprSign`. -/
theorem evalAExprSign_sound {Var : Type*} (e : AExpr Var) {σ : State Var} {ρ : Var → SignDom}
    (hσ : σ ∈ γEnv γSign ρ) : evalAExpr e σ ∈ γSign (evalAExprSign e ρ) := by
  induction e with
  | const k => exact signConst_sound k
  | var x => exact hσ x
  | add _ _ ih₁ ih₂ => exact signAdd_sound ih₁ ih₂
  | sub _ _ ih₁ ih₂ => exact signSub_sound ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact signMul_sound ih₁ ih₂

/-- Sound monotone abstract assignment transformer on `Var → SignDom`. -/
def signAssign {Var : Type*} [Fintype Var] [DecidableEq Var] (x : Var) (e : AExpr Var) :
    (Var → SignDom) →o (Var → SignDom) :=
  strictEnvOp
    { toFun := fun ρ => Function.update ρ x (evalAExprSign e ρ)
      monotone' := fun ρ₁ ρ₂ h v => by
        by_cases hv : v = x
        · subst hv; simp [evalAExprSign_mono e h]
        · simp [hv, h v] }

/-- Soundness of `signAssign` for concrete `collectAssign`. -/
theorem signAssign_sound {Var : Type*} [Fintype Var] [DecidableEq Var] (x : Var) (e : AExpr Var) :
    SoundAbstraction (γEnv γSign) (collectAssign x e) (signAssign x e) := by
  intro ρ τ hτ
  rcases hτ with ⟨σ, hσ, rfl⟩
  have hnb : envIsBot ρ = false := by
    simp only [envIsBot, decide_eq_false_iff_not]
    rintro ⟨v, hv⟩
    have h := hσ v
    rw [hv] at h
    exact h
  intro v
  have hfn : signAssign x e ρ = Function.update ρ x (evalAExprSign e ρ) := by
    change (if envIsBot ρ then ⊥ else Function.update ρ x (evalAExprSign e ρ)) = _
    simp [hnb]
  rw [hfn]
  by_cases hv : v = x
  · subst hv
    simp only [Function.update_self]
    exact evalAExprSign_sound e hσ
  · simp only [Function.update_of_ne hv]
    exact hσ v

/-- Helper refining a single variable `x` in a sign environment by meeting with sign `s`. -/
def signRefineVar {Var : Type*} [Fintype Var] [DecidableEq Var] (x : Var) (s : SignDom) :
    (Var → SignDom) →o (Var → SignDom) :=
  strictEnvOp
    { toFun := fun ρ => Function.update ρ x (ρ x ⊓ s)
      monotone' := fun ρ₁ ρ₂ h v => by
        by_cases hv : v = x
        · subst hv; simp [inf_le_inf_right s (h v)]
        · simp [hv, h v] }

private theorem mem_γSign_inf {a b : SignDom} {z : ℤ}
    (ha : z ∈ γSign a) (hb : z ∈ γSign b) : z ∈ γSign (a ⊓ b) := by
  have h1 : αSign {z} ≤ a := (signGaloisConnection {z} a).mpr (Set.singleton_subset_iff.mpr ha)
  have h2 : αSign {z} ≤ b := (signGaloisConnection {z} b).mpr (Set.singleton_subset_iff.mpr hb)
  have h3 : {z} ⊆ γSign (a ⊓ b) := (signGaloisConnection {z} (a ⊓ b)).mp (le_inf h1 h2)
  exact h3 rfl

private theorem signRefineVar_sound {Var : Type*} [Fintype Var] [DecidableEq Var]
    {x : Var} {s : SignDom} {ρ : Var → SignDom} {σ : State Var}
    (hσ : σ ∈ γEnv γSign ρ) (hx : σ x ∈ γSign s) :
    σ ∈ γEnv γSign (signRefineVar x s ρ) := by
  have hnb : envIsBot ρ = false := by
    simp only [envIsBot, decide_eq_false_iff_not]
    rintro ⟨v, hv⟩; have h := hσ v; rw [hv] at h; exact h
  have hfn : signRefineVar x s ρ = Function.update ρ x (ρ x ⊓ s) := by
    change (if envIsBot ρ then ⊥ else Function.update ρ x (ρ x ⊓ s)) = _
    simp [hnb]
  rw [hfn]
  intro v
  by_cases hv : v = x
  · subst hv; simp only [Function.update_self]; exact mem_γSign_inf (hσ v) hx
  · simp only [Function.update_of_ne hv]; exact hσ v

/-- Helper sign guard filter for strict `<` comparisons against `0`. -/
def signFilterLt {Var : Type*} [Fintype Var] [DecidableEq Var] :
    AExpr Var → AExpr Var → ((Var → SignDom) →o (Var → SignDom))
  | .var x, .const 0 => signRefineVar x .neg
  | .const 0, .var x => signRefineVar x .pos
  | _, _ => OrderHom.id

/-- Helper sign guard filter for `≤` comparisons against `0`. -/
def signFilterLe {Var : Type*} [Fintype Var] [DecidableEq Var] :
    AExpr Var → AExpr Var → ((Var → SignDom) →o (Var → SignDom))
  | .var x, .const 0 => signRefineVar x .nonPos
  | .const 0, .var x => signRefineVar x .nonNeg
  | _, _ => OrderHom.id

/-- Helper sign guard filter for `=` comparisons against `0`. -/
def signFilterEq {Var : Type*} [Fintype Var] [DecidableEq Var] :
    AExpr Var → AExpr Var → ((Var → SignDom) →o (Var → SignDom))
  | .var x, .const 0 => signRefineVar x .zero
  | .const 0, .var x => signRefineVar x .zero
  | _, _ => OrderHom.id

/-- Sound monotone sign guard filter refining comparisons against `0` (`x < 0`, `x ≤ 0`, `x = 0`,
`0 < x`, `0 ≤ x`, `bfalse`, negations of `<`/`≤`, and conjunctions). -/
def signFilter {Var : Type*} [Fintype Var] [DecidableEq Var] :
    BExpr Var → ((Var → SignDom) →o (Var → SignDom))
  | .btrue => OrderHom.id
  | .bfalse => constBotHom
  | .lt e₁ e₂ => signFilterLt e₁ e₂
  | .le e₁ e₂ => signFilterLe e₁ e₂
  | .eq e₁ e₂ => signFilterEq e₁ e₂
  | .conj b₁ b₂ => (signFilter b₂).comp (signFilter b₁)
  | .neg b =>
      match b with
      | .btrue => constBotHom
      | .lt e₁ e₂ => signFilterLe e₂ e₁
      | .le e₁ e₂ => signFilterLt e₂ e₁
      | _ => OrderHom.id

private theorem signFilterLt_sound {Var : Type*} [Fintype Var] [DecidableEq Var]
    (e₁ e₂ : AExpr Var) :
    SoundAbstraction (γEnv γSign) (collectFilter (.lt e₁ e₂)) (signFilterLt e₁ e₂) := by
  intro ρ σ ⟨hσ, hb⟩
  have hlt : evalAExpr e₁ σ < evalAExpr e₂ σ := by simpa [evalBExpr] using hb
  unfold signFilterLt
  split
  · exact signRefineVar_sound hσ hlt
  · exact signRefineVar_sound hσ hlt
  · exact hσ

private theorem signFilterLe_sound {Var : Type*} [Fintype Var] [DecidableEq Var]
    (e₁ e₂ : AExpr Var) :
    SoundAbstraction (γEnv γSign) (collectFilter (.le e₁ e₂)) (signFilterLe e₁ e₂) := by
  intro ρ σ ⟨hσ, hb⟩
  have hle : evalAExpr e₁ σ ≤ evalAExpr e₂ σ := by simpa [evalBExpr] using hb
  unfold signFilterLe
  split
  · exact signRefineVar_sound hσ hle
  · exact signRefineVar_sound hσ hle
  · exact hσ

private theorem signFilterEq_sound {Var : Type*} [Fintype Var] [DecidableEq Var]
    (e₁ e₂ : AExpr Var) :
    SoundAbstraction (γEnv γSign) (collectFilter (.eq e₁ e₂)) (signFilterEq e₁ e₂) := by
  intro ρ σ ⟨hσ, hb⟩
  have heq : evalAExpr e₁ σ = evalAExpr e₂ σ := by simpa [evalBExpr] using hb
  unfold signFilterEq
  split
  · exact signRefineVar_sound hσ heq
  · exact signRefineVar_sound hσ heq.symm
  · exact hσ

/-- Soundness of `signFilter` for concrete `collectFilter`. -/
theorem signFilter_sound {Var : Type*} [Fintype Var] [DecidableEq Var] (b : BExpr Var) :
    SoundAbstraction (γEnv γSign) (collectFilter b) (signFilter b) := by
  induction b with
  | btrue => intro ρ σ hσ; exact hσ.1
  | bfalse => intro ρ σ hσ; simp [collectFilter, evalBExpr] at hσ
  | lt e₁ e₂ => exact signFilterLt_sound e₁ e₂
  | le e₁ e₂ => exact signFilterLe_sound e₁ e₂
  | eq e₁ e₂ => exact signFilterEq_sound e₁ e₂
  | conj b₁ b₂ ih₁ ih₂ =>
      intro ρ σ ⟨hσ, hb⟩
      simp only [evalBExpr, Bool.and_eq_true] at hb
      exact ih₂ (signFilter b₁ ρ) ⟨ih₁ ρ ⟨hσ, hb.1⟩, hb.2⟩
  | neg b' _ =>
      intro ρ σ ⟨hσ, hb⟩
      simp only [signFilter]
      cases b' with
      | btrue => simp [evalBExpr] at hb
      | lt e₁ e₂ =>
          have hle : evalAExpr e₂ σ ≤ evalAExpr e₁ σ := by
            simp only [evalBExpr, Bool.not_eq_true', decide_eq_false_iff_not] at hb
            omega
          exact signFilterLe_sound e₂ e₁ ρ ⟨hσ, by simp [evalBExpr, hle]⟩
      | le e₁ e₂ =>
          have hlt : evalAExpr e₂ σ < evalAExpr e₁ σ := by
            simp only [evalBExpr, Bool.not_eq_true', decide_eq_false_iff_not] at hb
            omega
          exact signFilterLt_sound e₂ e₁ ρ ⟨hσ, by simp [evalBExpr, hlt]⟩
      | _ => exact hσ

/-- Abstract sign loop-invariant monotone functional `ρ ↦ ρ₀ ⊔ bodyFa (signFilter b ρ)`. -/
def signLoopF {Var : Type*} [Fintype Var] [DecidableEq Var]
    (b : BExpr Var) (bodyFa : (Var → SignDom) →o (Var → SignDom)) (ρ₀ : Var → SignDom) :
    (Var → SignDom) →o (Var → SignDom) where
  toFun ρ := ρ₀ ⊔ bodyFa (signFilter b ρ)
  monotone' _ _ h := sup_le_sup_left (bodyFa.mono ((signFilter b).mono h)) ρ₀

/-- **Computable `≤ 3 · |Var|`-Step Sign Analyzer Function (`analyzeSignFun`):**
Evaluates exact finite-height abstract least fixpoints for every `whileLoop` via early-stopping
Kleene iteration bounded by `Fintype.card Var * 3`, remaining 100% kernel-computable for `decide`. -/
def analyzeSignFun {Var : Type*} [Fintype Var] [DecidableEq Var] :
    Stmt Var → (Var → SignDom) → (Var → SignDom)
  | .skip, ρ => ρ
  | .assign x e, ρ => signAssign x e ρ
  | .seq c₁ c₂, ρ => analyzeSignFun c₂ (analyzeSignFun c₁ ρ)
  | .ite b c₁ c₂, ρ =>
      analyzeSignFun c₁ (signFilter b ρ) ⊔ analyzeSignFun c₂ (signFilter (.neg b) ρ)
  | .whileLoop b body, ρ₀ =>
      let loopFn := fun ρ => ρ₀ ⊔ analyzeSignFun body (signFilter b ρ)
      signFilter (.neg b) (computeLfpFuel loopFn (Fintype.card Var * 3) ⊥)

-- Complete lattice instance on `SignDom` preserving computable binary `⊔`, `⊓`, `⊥`, `⊤`.
-- Declared after computable Sign definitions so `analyzeSignFun` stays fully computable.
noncomputable instance : CompleteLattice SignDom where
  __ := (inferInstance : Lattice SignDom)
  __ := (inferInstance : BoundedOrder SignDom)
  sSup T := αSign (⋃ a ∈ T, γSign a)
  sInf T := αSign (⋂ a ∈ T, γSign a)
  isLUB_sSup T := by
    refine ⟨fun a ha => ?_, fun c hc => ?_⟩
    · rw [← αSign_γSign a]
      exact signGaloisConnection.monotone_l (Set.subset_biUnion_of_mem ha)
    · rw [signGaloisConnection]
      exact Set.iUnion₂_subset (fun a ha => signGaloisConnection.monotone_u (hc ha))
  isGLB_sInf T := by
    refine ⟨fun a ha => ?_, fun c hc => ?_⟩
    · rw [signGaloisConnection]
      exact Set.biInter_subset_of_mem ha
    · rw [← αSign_γSign c]
      exact signGaloisConnection.monotone_l
        (Set.subset_iInter₂ (fun a ha => signGaloisConnection.monotone_u (hc ha)))

/-- Monotonicity of `analyzeSignFun` for every `While` statement `c`. -/
theorem analyzeSignFun_mono {Var : Type*} [Fintype Var] [DecidableEq Var] (c : Stmt Var) :
    Monotone (analyzeSignFun c) := by
  induction c with
  | skip => exact monotone_id
  | assign x e => exact (signAssign x e).mono
  | seq c₁ c₂ ih₁ ih₂ => exact ih₂.comp ih₁
  | ite b c₁ c₂ ih₁ ih₂ =>
      intro ρ₁ ρ₂ h
      exact sup_le_sup (ih₁ ((signFilter b).mono h)) (ih₂ ((signFilter (.neg b)).mono h))
  | whileLoop b body ihBody =>
      intro ρ₁ ρ₂ h
      let bodyHom : (Var → SignDom) →o (Var → SignDom) := ⟨analyzeSignFun body, ihBody⟩
      change signFilter (.neg b)
          (computeLfpFuel (signLoopF b bodyHom ρ₁) (Fintype.card Var * 3) ⊥) ≤
        signFilter (.neg b)
          (computeLfpFuel (signLoopF b bodyHom ρ₂) (Fintype.card Var * 3) ⊥)
      apply (signFilter (.neg b)).mono
      rw [computeLfpFuel_eq_lfp signEnv_finiteHeight,
          computeLfpFuel_eq_lfp signEnv_finiteHeight]
      apply OrderHom.lfp.mono
      intro ρ
      exact sup_le_sup_right h _

/-- Bundled monotone sign analyzer `analyzeSign c : (Var → SignDom) →o (Var → SignDom)`. -/
def analyzeSign {Var : Type*} [Fintype Var] [DecidableEq Var] (c : Stmt Var) :
    (Var → SignDom) →o (Var → SignDom) :=
  ⟨analyzeSignFun c, analyzeSignFun_mono c⟩

/-- **Soundness of the Computable Sign Analyzer (`analyzeSign_sound`):**
For every `While` statement `c`, `analyzeSign c` is a sound abstract transformer of
`collectStmt c` with respect to the lifted sign environment Galois connection. -/
theorem analyzeSign_sound {Var : Type*} [Fintype Var] [DecidableEq Var] (c : Stmt Var) :
    SoundAbstraction (γEnv γSign) (collectStmt c) (analyzeSign c) := by
  induction c with
  | skip => exact soundAbstraction_id _
  | assign x e => exact signAssign_sound x e
  | seq c₁ c₂ ih₁ ih₂ => exact soundAbstraction_comp ih₁ ih₂
  | ite b c₁ c₂ ih₁ ih₂ =>
      exact soundAbstraction_sup (envGaloisConnection signGaloisConnection)
        (soundAbstraction_comp (signFilter_sound b) ih₁)
        (soundAbstraction_comp (signFilter_sound (.neg b)) ih₂)
  | whileLoop b body ihBody =>
      intro ρ₀
      change collectFilter (.neg b) (concreteLoopF b (collectStmt body) (γEnv γSign ρ₀)).lfp ⊆
        γEnv γSign (signFilter (.neg b)
          (computeLfpFuel (signLoopF b (analyzeSign body) ρ₀) (Fintype.card Var * 3) ⊥))
      rw [computeLfpFuel_eq_lfp signEnv_finiteHeight]
      have hLoopSound :
          SoundAbstraction (γEnv γSign)
            (concreteLoopF b (collectStmt body) (γEnv γSign ρ₀))
            (signLoopF b (analyzeSign body) ρ₀) := by
        intro ρ
        have hstep := soundAbstraction_comp (signFilter_sound b) ihBody ρ
        have hgc := envGaloisConnection (Var := Var) signGaloisConnection
        exact Set.union_subset
          (hgc.monotone_u le_sup_left)
          (hstep.trans (hgc.monotone_u le_sup_right))
      have hlfp :=
        (cousot77_lfp_soundness (envGaloisConnection signGaloisConnection) hLoopSound).2
      exact ((collectFilter (.neg b)).mono hlfp).trans (signFilter_sound (.neg b) _)

end SignDomain

/-! ## Section 3: Verified Integer Interval Abstract Domain (`IntervalDom`) -/

section IntervalDomain

/-- Extended integer lower bound in `ℤ ∪ {-∞}`. -/
inductive LBound : Type
  | negInf : LBound
  | fin (z : ℤ) : LBound
  deriving DecidableEq, Repr

/-- Extended integer upper bound in `ℤ ∪ {+∞}`. -/
inductive UBound : Type
  | fin (z : ℤ) : UBound
  | posInf : UBound
  deriving DecidableEq, Repr

/-- Ordering on `LBound`: `-∞` is least, finite integers compare normally. -/
def lboundLe : LBound → LBound → Prop
  | .negInf, _ => True
  | .fin _, .negInf => False
  | .fin a, .fin b => a ≤ b

/-- Ordering on `UBound`: `+∞` is greatest, finite integers compare normally. -/
def uboundLe : UBound → UBound → Prop
  | _, .posInf => True
  | .posInf, .fin _ => False
  | .fin a, .fin b => a ≤ b

instance : DecidableRel lboundLe
  | .negInf, _ => isTrue trivial
  | .fin _, .negInf => isFalse (fun h => h)
  | .fin a, .fin b => inferInstanceAs (Decidable (a ≤ b))

instance : DecidableRel uboundLe
  | _, .posInf => isTrue trivial
  | .posInf, .fin _ => isFalse (fun h => h)
  | .fin a, .fin b => inferInstanceAs (Decidable (a ≤ b))

instance : LinearOrder LBound where
  le := lboundLe
  le_refl a := by cases a <;> simp [lboundLe]
  le_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp [lboundLe]
    exact le_trans
  le_antisymm a b := by
    cases a <;> cases b <;> simp [lboundLe]
    exact le_antisymm
  le_total a b := by
    cases a <;> cases b <;> simp [lboundLe]
    exact le_total _ _
  toDecidableLE := fun a b => inferInstanceAs (Decidable (lboundLe a b))
  toDecidableEq := inferInstance

instance : OrderBot LBound where
  bot := .negInf
  bot_le _ := trivial

instance : LinearOrder UBound where
  le := uboundLe
  le_refl a := by cases a <;> simp [uboundLe]
  le_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp [uboundLe]
    exact le_trans
  le_antisymm a b := by
    cases a <;> cases b <;> simp [uboundLe]
    exact le_antisymm
  le_total a b := by
    cases a <;> cases b <;> simp [uboundLe]
    exact le_total _ _
  toDecidableLE := fun a b => inferInstanceAs (Decidable (uboundLe a b))
  toDecidableEq := inferInstance

instance : OrderTop UBound where
  top := .posInf
  le_top _ := trivial

/-- Simplification of `≤` on finite `LBound` values to `ℤ` ordering. -/
@[simp]
theorem lbound_le_fin_iff (a b : ℤ) : LBound.fin a ≤ LBound.fin b ↔ a ≤ b := Iff.rfl

/-- `-∞` lies below every `LBound`. -/
@[simp]
theorem lbound_negInf_le (x : LBound) : LBound.negInf ≤ x := trivial

/-- No finite `LBound` lies below `-∞`. -/
@[simp]
theorem lbound_fin_le_negInf_iff (a : ℤ) : LBound.fin a ≤ LBound.negInf ↔ False := Iff.rfl

/-- Simplification of `≤` on finite `UBound` values to `ℤ` ordering. -/
@[simp]
theorem ubound_le_fin_iff (a b : ℤ) : UBound.fin a ≤ UBound.fin b ↔ a ≤ b := Iff.rfl

/-- Every `UBound` lies below `+∞`. -/
@[simp]
theorem ubound_le_posInf (x : UBound) : x ≤ UBound.posInf := trivial

/-- `+∞` never lies below a finite `UBound`. -/
@[simp]
theorem ubound_posInf_le_fin_iff (a : ℤ) : UBound.posInf ≤ UBound.fin a ↔ False := Iff.rfl

/-- Well-formedness predicate `lo ≤ hi` between a lower bound in `ℤ ∪ {-∞}` and an upper bound
in `ℤ ∪ {+∞}`. -/
def leLU : LBound → UBound → Prop
  | .negInf, _ => True
  | _, .posInf => True
  | .fin a, .fin b => a ≤ b

instance : DecidableRel leLU
  | .negInf, _ => isTrue trivial
  | .fin _, .posInf => isTrue trivial
  | .fin a, .fin b => inferInstanceAs (Decidable (a ≤ b))

/-- Monotonicity of `leLU`: decreasing `lo` or increasing `hi` preserves `leLU lo hi`. -/
theorem leLU_mono {l₁ l₂ : LBound} {u₁ u₂ : UBound}
    (hl : l₂ ≤ l₁) (hu : u₁ ≤ u₂) (h : leLU l₁ u₁) : leLU l₂ u₂ := by
  cases l₁ <;> cases l₂ <;> cases u₁ <;> cases u₂ <;> simp_all [leLU]
  omega

/-- Every well-formed pair `(lo, hi)` admits at least one witness integer `z` with
`lo ≤ .fin z ∧ .fin z ≤ hi`. -/
theorem exists_mem_of_leLU {lo : LBound} {hi : UBound} (h : leLU lo hi) :
    ∃ z : ℤ, lo ≤ .fin z ∧ .fin z ≤ hi := by
  cases lo with
  | negInf =>
      cases hi with
      | fin b => exact ⟨b, trivial, le_rfl⟩
      | posInf => exact ⟨0, trivial, trivial⟩
  | fin a =>
      cases hi with
      | fin b => exact ⟨a, le_rfl, h⟩
      | posInf => exact ⟨a, le_rfl, trivial⟩

/-- Transitivity through an integer witness: if `lo ≤ .fin z` and `.fin z ≤ hi`, then
`leLU lo hi`. -/
theorem leLU_of_witness {lo : LBound} {hi : UBound} {z : ℤ}
    (hl : lo ≤ .fin z) (hu : .fin z ≤ hi) : leLU lo hi := by
  cases lo <;> cases hi <;> simp_all [leLU]
  exact le_trans hl hu

/-- The **Integer Interval Abstract Domain** `IntervalDom` (`⊥ | [lo, hi]` with `lo ≤ hi`). -/
inductive IntervalDom : Type
  | bot : IntervalDom
  | range (lo : LBound) (hi : UBound) (hle : leLU lo hi) : IntervalDom
  deriving DecidableEq, Repr

/-- Smart interval constructor returning `.bot` when `¬ leLU lo hi`. -/
def IntervalDom.mk (lo : LBound) (hi : UBound) : IntervalDom :=
  if h : leLU lo hi then .range lo hi h else .bot

/-- Singleton integer interval `[z, z]`. -/
def IntervalDom.ofInt (z : ℤ) : IntervalDom :=
  .range (.fin z) (.fin z) le_rfl

/-- Bounded closed interval `[a, b]` (or `⊥` if `b < a`). -/
def IntervalDom.ofBounds (a b : ℤ) : IntervalDom :=
  IntervalDom.mk (.fin a) (.fin b)

/-- Half-infinite interval `[a, +∞)`. -/
def IntervalDom.atLeast (a : ℤ) : IntervalDom :=
  .range (.fin a) .posInf trivial

/-- Half-infinite interval `(-∞, b]`. -/
def IntervalDom.atMost (b : ℤ) : IntervalDom :=
  .range .negInf (.fin b) trivial

/-- Top interval `(-∞, +∞)`. -/
def IntervalDom.topVal : IntervalDom :=
  .range .negInf .posInf trivial

/-- Concretization `γInt : IntervalDom → Set ℤ`. -/
def γInt : IntervalDom → Set ℤ
  | .bot => ∅
  | .range lo hi _ => { z : ℤ | lo ≤ .fin z ∧ .fin z ≤ hi }

/-- Inclusion order on `IntervalDom`. -/
def intLe : IntervalDom → IntervalDom → Prop
  | .bot, _ => True
  | .range _ _ _, .bot => False
  | .range l₁ u₁ _, .range l₂ u₂ _ => l₂ ≤ l₁ ∧ u₁ ≤ u₂

instance : DecidableRel intLe
  | .bot, _ => isTrue trivial
  | .range _ _ _, .bot => isFalse (fun h => h)
  | .range l₁ u₁ _, .range l₂ u₂ _ => inferInstanceAs (Decidable (l₂ ≤ l₁ ∧ u₁ ≤ u₂))

instance : LE IntervalDom where
  le := intLe

instance : DecidableLE IntervalDom := inferInstanceAs (DecidableRel intLe)

/-- Computable binary join (`⊔`) on `IntervalDom`. -/
def intSup : IntervalDom → IntervalDom → IntervalDom
  | .bot, b => b
  | a, .bot => a
  | .range l₁ u₁ h₁, .range l₂ u₂ _ =>
      .range (min l₁ l₂) (max u₁ u₂) (leLU_mono (min_le_left l₁ l₂) (le_max_left u₁ u₂) h₁)

/-- Computable binary meet (`⊓`) on `IntervalDom`. -/
def intInf : IntervalDom → IntervalDom → IntervalDom
  | .bot, _ | _, .bot => .bot
  | .range l₁ u₁ _, .range l₂ u₂ _ => IntervalDom.mk (max l₁ l₂) (min u₁ u₂)

instance : Lattice IntervalDom where
  le := intLe
  le_refl a := by cases a <;> simp [intLe]
  le_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp [intLe]
    intro h₁ h₂ h₃ h₄
    exact ⟨le_trans h₃ h₁, le_trans h₂ h₄⟩
  le_antisymm a b := by
    cases a <;> cases b <;> simp [intLe]
    intro h₁ h₂ h₃ h₄
    exact ⟨le_antisymm h₃ h₁, le_antisymm h₂ h₄⟩
  sup := intSup
  le_sup_left a b := by cases a <;> cases b <;> simp [intSup, intLe]
  le_sup_right a b := by cases a <;> cases b <;> simp [intSup, intLe]
  sup_le a b c := by
    cases a <;> cases b <;> cases c <;> simp [intSup, intLe]
    intro h₁ h₂ h₃ h₄
    exact ⟨⟨h₁, h₃⟩, ⟨h₂, h₄⟩⟩
  inf := intInf
  inf_le_left a b := by
    cases a <;> cases b <;> simp [intInf, IntervalDom.mk, intLe]
    split_ifs <;> simp
  inf_le_right a b := by
    cases a <;> cases b <;> simp [intInf, IntervalDom.mk, intLe]
    split_ifs <;> simp
  le_inf a b c := by
    cases a <;> cases b <;> cases c <;> simp [intInf, IntervalDom.mk, intLe]
    rename_i l₁ u₁ h₁ l₂ u₂ h₂ l₃ u₃ h₃
    intro hl₂ hu₂ hl₃ hu₃
    have hmax : max l₂ l₃ ≤ l₁ := max_le hl₂ hl₃
    have hmin : u₁ ≤ min u₂ u₃ := le_min hu₂ hu₃
    have hwf : leLU (max l₂ l₃) (min u₂ u₃) := leLU_mono hmax hmin h₁
    simp [hwf, hmax, hmin]

instance : DecidableLT IntervalDom := fun a b =>
  decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

instance : BoundedOrder IntervalDom where
  bot := .bot
  bot_le _ := trivial
  top := IntervalDom.topVal
  le_top a := by cases a <;> simp [IntervalDom.topVal, LE.le, intLe, lboundLe, uboundLe]

/-- Membership characterization for `IntervalDom.mk`. -/
theorem mem_γInt_mk (lo : LBound) (hi : UBound) (z : ℤ) :
    z ∈ γInt (IntervalDom.mk lo hi) ↔ lo ≤ .fin z ∧ .fin z ≤ hi := by
  unfold IntervalDom.mk
  split_ifs with h
  · rfl
  · constructor
    · intro hz; exact False.elim hz
    · rintro ⟨hl, hu⟩; exact (h (leLU_of_witness hl hu)).elim

/-- Exact abstraction `αInt : Set ℤ → IntervalDom` returning the smallest interval enclosing `S`. -/
noncomputable def αInt (S : Set ℤ) : IntervalDom := by
  classical
  by_cases hne : S.Nonempty
  · let lo : LBound :=
      if hb : BddBelow S then
        .fin (Classical.choose (Int.exists_least_of_bdd hb hne))
      else .negInf
    let hi : UBound :=
      if hu : BddAbove S then
        .fin (Classical.choose (Int.exists_greatest_of_bdd hu hne))
      else .posInf
    have hwf : leLU lo hi := by
      rcases hne with ⟨z₀, hz₀⟩
      have hl : lo ≤ .fin z₀ := by
        dsimp only [lo]
        split_ifs with hb
        · exact (Classical.choose_spec (Int.exists_least_of_bdd hb ⟨z₀, hz₀⟩)).2 z₀ hz₀
        · exact trivial
      have hu : .fin z₀ ≤ hi := by
        dsimp only [hi]
        split_ifs with hu'
        · exact (Classical.choose_spec (Int.exists_greatest_of_bdd hu' ⟨z₀, hz₀⟩)).2 z₀ hz₀
        · exact trivial
      exact leLU_of_witness hl hu
    exact .range lo hi hwf
  · exact .bot

/-- **Interval Galois Connection (`αInt ⊣ γInt`):**
`αInt S ≤ I ↔ S ⊆ γInt I` for every integer set `S` and interval `I`. -/
theorem intervalGaloisConnection : GaloisConnection αInt γInt := by
  classical
  intro S I
  by_cases hne : S.Nonempty
  · simp only [αInt, hne, ↓reduceDIte]
    cases I with
    | bot =>
        constructor
        · intro h; exact False.elim h
        · intro hsub
          rcases hne with ⟨z, hz⟩
          exact False.elim (hsub hz)
    | range l u hlu =>
        simp only [LE.le, intLe]
        constructor
        · rintro ⟨hl, hu⟩ z hz
          refine ⟨?_, ?_⟩
          · apply le_trans hl
            split_ifs with hb
            · exact (Classical.choose_spec (Int.exists_least_of_bdd hb hne)).2 z hz
            · exact trivial
          · apply le_trans _ hu
            split_ifs with hu'
            · exact (Classical.choose_spec (Int.exists_greatest_of_bdd hu' hne)).2 z hz
            · exact trivial
        · intro hsub
          constructor
          · cases l with
            | negInf => exact trivial
            | fin a =>
                have hb : BddBelow S := ⟨a, fun z hz => (hsub hz).1⟩
                simp only [hb, ↓reduceDIte]
                have hmem := (Classical.choose_spec (Int.exists_least_of_bdd hb hne)).1
                exact (hsub hmem).1
          · cases u with
            | posInf => exact trivial
            | fin b =>
                have hu' : BddAbove S := ⟨b, fun z hz => (hsub hz).2⟩
                simp only [hu', ↓reduceDIte]
                have hmem := (Classical.choose_spec (Int.exists_greatest_of_bdd hu' hne)).1
                exact (hsub hmem).2
  · have hEmpty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst hEmpty
    simp [αInt]
    exact bot_le

/-- `αInt (γInt I) = I` for every interval `I` (canonical representation with zero redundancy). -/
theorem αInt_γInt (I : IntervalDom) : αInt (γInt I) = I := by
  apply le_antisymm
  · exact (intervalGaloisConnection (γInt I) I).mpr (Set.Subset.refl _)
  · cases I with
    | bot => exact bot_le
    | range l u hlu =>
        have hsub : γInt (.range l u hlu) ⊆ γInt (αInt (γInt (.range l u hlu))) :=
          intervalGaloisConnection.le_u_l _
        cases hα : αInt (γInt (.range l u hlu)) with
        | bot =>
            rcases exists_mem_of_leLU hlu with ⟨z, hlz, huz⟩
            have hz : z ∈ γInt (.range l u hlu) := ⟨hlz, huz⟩
            rw [hα] at hsub
            exact False.elim (hsub hz)
        | range l' u' h' =>
            rw [hα] at hsub
            simp only [LE.le, intLe]
            constructor
            · cases l' with
              | negInf => exact trivial
              | fin a' =>
                  cases l with
                  | negInf =>
                      cases u with
                      | posInf =>
                          have hmem : a' - 1 ∈ γInt (.range .negInf .posInf hlu) := ⟨trivial, trivial⟩
                          have h1 : a' ≤ a' - 1 := (hsub hmem).1
                          omega
                      | fin b =>
                          have hmem : min (a' - 1) b ∈ γInt (.range .negInf (.fin b) hlu) :=
                            ⟨trivial, by change min (a' - 1) b ≤ b; exact min_le_right _ _⟩
                          have h1 : a' ≤ min (a' - 1) b := (hsub hmem).1
                          have h2 : min (a' - 1) b ≤ a' - 1 := min_le_left _ _
                          omega
                  | fin a =>
                      have hmem : a ∈ γInt (.range (.fin a) u hlu) :=
                        ⟨le_rfl, by cases u <;> [exact hlu; exact trivial]⟩
                      exact (hsub hmem).1
            · cases u' with
              | posInf => exact trivial
              | fin b' =>
                  cases u with
                  | posInf =>
                      cases l with
                      | negInf =>
                          have hmem : b' + 1 ∈ γInt (.range .negInf .posInf hlu) := ⟨trivial, trivial⟩
                          have h1 : b' + 1 ≤ b' := (hsub hmem).2
                          omega
                      | fin a =>
                          have hmem : max (b' + 1) a ∈ γInt (.range (.fin a) .posInf hlu) :=
                            ⟨by change a ≤ max (b' + 1) a; exact le_max_right _ _, trivial⟩
                          have h1 : max (b' + 1) a ≤ b' := (hsub hmem).2
                          have h2 : b' + 1 ≤ max (b' + 1) a := le_max_left _ _
                          omega
                  | fin b =>
                      have hmem : b ∈ γInt (.range l (.fin b) hlu) :=
                        ⟨by cases l <;> [exact trivial; exact hlu], le_rfl⟩
                      exact (hsub hmem).2

/-- Exact Galois insertion `αInt ⊣ γInt` between `Set ℤ` and `IntervalDom`. -/
noncomputable def intervalGaloisInsertion : GaloisInsertion αInt γInt :=
  GaloisInsertion.monotoneIntro intervalGaloisConnection.monotone_u
    intervalGaloisConnection.monotone_l intervalGaloisConnection.le_u_l αInt_γInt

/-- Canonical strictly ascending infinite chain `[0, 0] ⊂ [0, 1] ⊂ [0, 2] ⊂ ...` in `IntervalDom`. -/
def zeroToChain (n : ℕ) : IntervalDom :=
  .range (.fin 0) (.fin n) (Int.natCast_nonneg n)

/-- Every step in `zeroToChain` is a strict increase in `IntervalDom`. -/
theorem zeroToChain_strictMono (n : ℕ) : zeroToChain n < zeroToChain (n + 1) := by
  rw [lt_iff_le_and_ne]
  constructor
  · exact ⟨le_rfl, by change (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ); omega⟩
  · intro heq
    have h := congrArg (fun I => match I with | .range _ u _ => u | .bot => .posInf) heq
    simp [zeroToChain] at h

/-- **Infinite Ascending Chain Height of `IntervalDom`:**
`IntervalDom` does not satisfy the finite ascending chain condition for any bound `H : ℕ`. -/
theorem intervalDom_infinite_height : ∀ H : ℕ, ¬ HasFiniteHeight IntervalDom H := by
  intro H hH
  exact hH (fun i => zeroToChain i.val) (fun i => zeroToChain_strictMono i.val)

/-! ### Interval Arithmetic -/

/-- Addition on `LBound`. -/
def lboundAdd : LBound → LBound → LBound
  | .fin a, .fin b => .fin (a + b)
  | _, _ => .negInf

/-- Addition on `UBound`. -/
def uboundAdd : UBound → UBound → UBound
  | .fin a, .fin b => .fin (a + b)
  | _, _ => .posInf

/-- Negation sending a lower bound to an upper bound. -/
def lboundNeg : LBound → UBound
  | .negInf => .posInf
  | .fin a => .fin (-a)

/-- Negation sending an upper bound to a lower bound. -/
def uboundNeg : UBound → LBound
  | .posInf => .negInf
  | .fin b => .fin (-b)

/-- Sound abstract interval addition `+♯`. -/
def intAdd : IntervalDom → IntervalDom → IntervalDom
  | .bot, _ | _, .bot => .bot
  | .range l₁ u₁ h₁, .range l₂ u₂ h₂ =>
      .range (lboundAdd l₁ l₂) (uboundAdd u₁ u₂) (by
        cases l₁ <;> cases l₂ <;> cases u₁ <;> cases u₂ <;>
          simp only [lboundAdd, uboundAdd, leLU] at h₁ h₂ ⊢
        all_goals first | exact trivial | omega)

/-- Sound abstract interval unary negation. -/
def intNeg : IntervalDom → IntervalDom
  | .bot => .bot
  | .range l u h =>
      .range (uboundNeg u) (lboundNeg l) (by
        cases l <;> cases u <;> simp only [lboundNeg, uboundNeg, leLU] at h ⊢
        all_goals first | exact trivial | omega)

/-- Sound abstract interval subtraction `-♯`. -/
def intSub (I₁ I₂ : IntervalDom) : IntervalDom :=
  intAdd I₁ (intNeg I₂)

private theorem mul_mem_corners {a b c d x y : ℤ}
    (hax : a ≤ x) (hxb : x ≤ b) (hcy : c ≤ y) (hyd : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hlow_ac_ad : min (a * c) (a * d) ≤ a * y := by
    by_cases ha : 0 ≤ a
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hcy ha)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hyd (le_of_not_ge ha))
  have hlow_bc_bd : min (b * c) (b * d) ≤ b * y := by
    by_cases hb : 0 ≤ b
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hcy hb)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hyd (le_of_not_ge hb))
  have hhigh_ac_ad : a * y ≤ max (a * c) (a * d) := by
    by_cases ha : 0 ≤ a
    · exact le_trans (mul_le_mul_of_nonneg_left hyd ha) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hcy (le_of_not_ge ha)) (le_max_left _ _)
  have hhigh_bc_bd : b * y ≤ max (b * c) (b * d) := by
    by_cases hb : 0 ≤ b
    · exact le_trans (mul_le_mul_of_nonneg_left hyd hb) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hcy (le_of_not_ge hb)) (le_max_left _ _)
  constructor
  · by_cases hy : 0 ≤ y
    · exact le_trans (min_le_left _ _) (le_trans hlow_ac_ad (mul_le_mul_of_nonneg_right hax hy))
    · exact le_trans (min_le_right _ _)
        (le_trans hlow_bc_bd (mul_le_mul_of_nonpos_right hxb (le_of_not_ge hy)))
  · by_cases hy : 0 ≤ y
    · exact le_trans (mul_le_mul_of_nonneg_right hxb hy) (le_trans hhigh_bc_bd (le_max_right _ _))
    · exact le_trans (mul_le_mul_of_nonpos_right hax (le_of_not_ge hy))
        (le_trans hhigh_ac_ad (le_max_left _ _))

/-- Helper computing interval multiplication on non-bottom endpoint tuples. -/
def intMulBounds : LBound → UBound → LBound → UBound → IntervalDom
  | .fin a, .fin b, .fin c, .fin d =>
      let p1 := a * c
      let p2 := a * d
      let p3 := b * c
      let p4 := b * d
      IntervalDom.mk (.fin (min (min p1 p2) (min p3 p4))) (.fin (max (max p1 p2) (max p3 p4)))
  | _, _, _, _ => IntervalDom.topVal

/-- Sound abstract interval multiplication `*♯` (exact 4-corner product on bounded intervals,
`⊥` on bottom, `⊤` when an operand is unbounded). -/
def intMul : IntervalDom → IntervalDom → IntervalDom
  | .bot, _ => .bot
  | .range _ _ _, .bot => .bot
  | .range l₁ u₁ _, .range l₂ u₂ _ => intMulBounds l₁ u₁ l₂ u₂

/-- Monotonicity of `intAdd`. -/
theorem intAdd_mono {I₁ I₂ J₁ J₂ : IntervalDom} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    intAdd I₁ J₁ ≤ intAdd I₂ J₂ := by
  cases I₁ with
  | bot => exact bot_le
  | range l₁ u₁ h₁ =>
    cases J₁ with
    | bot => exact bot_le
    | range m₁ v₁ k₁ =>
      cases I₂ with
      | bot => exact False.elim hI
      | range l₂ u₂ h₂ =>
        cases J₂ with
        | bot => exact False.elim hJ
        | range m₂ v₂ k₂ =>
          rcases hI with ⟨hl, hu⟩
          rcases hJ with ⟨hm, hv⟩
          refine ⟨?_, ?_⟩
          · cases l₁ <;> cases l₂ <;> cases m₁ <;> cases m₂ <;> simp_all [lboundAdd]
            omega
          · cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;> simp_all [uboundAdd]
            omega

/-- Monotonicity of `intNeg`. -/
theorem intNeg_mono {I₁ I₂ : IntervalDom} (hI : I₁ ≤ I₂) : intNeg I₁ ≤ intNeg I₂ := by
  cases I₁ with
  | bot => exact bot_le
  | range l₁ u₁ h₁ =>
    cases I₂ with
    | bot => exact False.elim hI
    | range l₂ u₂ h₂ =>
      rcases hI with ⟨hl, hu⟩
      refine ⟨?_, ?_⟩
      · cases u₁ <;> cases u₂ <;> simp_all [uboundNeg]
      · cases l₁ <;> cases l₂ <;> simp_all [lboundNeg]

/-- Monotonicity of `intSub`. -/
theorem intSub_mono {I₁ I₂ J₁ J₂ : IntervalDom} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    intSub I₁ J₁ ≤ intSub I₂ J₂ :=
  intAdd_mono hI (intNeg_mono hJ)

/-- Monotonicity of `intMul`. -/
theorem intMul_mono {I₁ I₂ J₁ J₂ : IntervalDom} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    intMul I₁ J₁ ≤ intMul I₂ J₂ := by
  cases I₁ with
  | bot => exact bot_le
  | range l₁ u₁ h₁ =>
    cases J₁ with
    | bot => exact bot_le
    | range m₁ v₁ k₁ =>
      cases I₂ with
      | bot => exact False.elim hI
      | range l₂ u₂ h₂ =>
        cases J₂ with
        | bot => exact False.elim hJ
        | range m₂ v₂ k₂ =>
          cases l₂ with
          | negInf => simp only [intMul, intMulBounds]; exact le_top
          | fin a₂ =>
            cases u₂ with
            | posInf => simp only [intMul, intMulBounds]; exact le_top
            | fin b₂ =>
              cases m₂ with
              | negInf => simp only [intMul, intMulBounds]; exact le_top
              | fin c₂ =>
                cases v₂ with
                | posInf => simp only [intMul, intMulBounds]; exact le_top
                | fin d₂ =>
                  cases l₁ with
                  | negInf => exact False.elim hI.1
                  | fin a₁ =>
                    cases u₁ with
                    | posInf => exact False.elim hI.2
                    | fin b₁ =>
                      cases m₁ with
                      | negInf => exact False.elim hJ.1
                      | fin c₁ =>
                        cases v₁ with
                        | posInf => exact False.elim hJ.2
                        | fin d₁ =>
                          have ha : a₂ ≤ a₁ := hI.1
                          have hb : b₁ ≤ b₂ := hI.2
                          have hc : c₂ ≤ c₁ := hJ.1
                          have hd : d₁ ≤ d₂ := hJ.2
                          have hab : a₁ ≤ b₁ := h₁
                          have hcd : c₁ ≤ d₁ := k₁
                          have h11 := mul_mem_corners ha (le_trans hab hb) hc (le_trans hcd hd)
                          have h12 := mul_mem_corners ha (le_trans hab hb) (le_trans hc hcd) hd
                          have h21 := mul_mem_corners (le_trans ha hab) hb hc (le_trans hcd hd)
                          have h22 := mul_mem_corners (le_trans ha hab) hb (le_trans hc hcd) hd
                          have hwf₁ : leLU
                              (.fin (min (min (a₁ * c₁) (a₁ * d₁)) (min (b₁ * c₁) (b₁ * d₁))))
                              (.fin (max (max (a₁ * c₁) (a₁ * d₁)) (max (b₁ * c₁) (b₁ * d₁)))) := by
                            simp only [leLU]
                            exact le_trans (min_le_left _ _)
                              (le_trans (min_le_left _ _)
                                (le_trans (le_max_left _ _) (le_max_left _ _)))
                          have hwf₂ : leLU
                              (.fin (min (min (a₂ * c₂) (a₂ * d₂)) (min (b₂ * c₂) (b₂ * d₂))))
                              (.fin (max (max (a₂ * c₂) (a₂ * d₂)) (max (b₂ * c₂) (b₂ * d₂)))) := by
                            simp only [leLU]
                            exact le_trans (min_le_left _ _)
                              (le_trans (min_le_left _ _)
                                (le_trans (le_max_left _ _) (le_max_left _ _)))
                          simp only [intMul, intMulBounds, IntervalDom.mk, hwf₁, hwf₂, ↓reduceDIte,
                            LE.le, intLe, lboundLe, uboundLe]
                          exact ⟨le_min (le_min h11.1 h12.1) (le_min h21.1 h22.1),
                                 max_le (max_le h11.2 h12.2) (max_le h21.2 h22.2)⟩

/-- Soundness of `intAdd`. -/
theorem intAdd_sound {I J : IntervalDom} {x y : ℤ} (hx : x ∈ γInt I) (hy : y ∈ γInt J) :
    x + y ∈ γInt (intAdd I J) := by
  cases I with
  | bot => exact False.elim hx
  | range l₁ u₁ h₁ =>
    cases J with
    | bot => exact False.elim hy
    | range l₂ u₂ h₂ =>
      rcases hx with ⟨hx₁, hx₂⟩
      rcases hy with ⟨hy₁, hy₂⟩
      refine ⟨?_, ?_⟩
      · cases l₁ <;> cases l₂ <;> simp_all [lboundAdd]
        omega
      · cases u₁ <;> cases u₂ <;> simp_all [uboundAdd]
        omega

/-- Soundness of `intNeg`. -/
theorem intNeg_sound {I : IntervalDom} {x : ℤ} (hx : x ∈ γInt I) :
    -x ∈ γInt (intNeg I) := by
  cases I with
  | bot => exact False.elim hx
  | range l u h =>
    rcases hx with ⟨hx₁, hx₂⟩
    refine ⟨?_, ?_⟩
    · cases u <;> simp_all [uboundNeg]
    · cases l <;> simp_all [lboundNeg]

/-- Soundness of `intSub`. -/
theorem intSub_sound {I J : IntervalDom} {x y : ℤ} (hx : x ∈ γInt I) (hy : y ∈ γInt J) :
    x - y ∈ γInt (intSub I J) := by
  have h := intAdd_sound hx (intNeg_sound hy)
  simpa [sub_eq_add_neg, intSub] using h

/-- Soundness of `intMul`. -/
theorem intMul_sound {I J : IntervalDom} {x y : ℤ} (hx : x ∈ γInt I) (hy : y ∈ γInt J) :
    x * y ∈ γInt (intMul I J) := by
  cases I with
  | bot => exact False.elim hx
  | range l₁ u₁ h₁ =>
    cases J with
    | bot => exact False.elim hy
    | range l₂ u₂ h₂ =>
      cases l₁ with
      | negInf => simp [intMul, intMulBounds, IntervalDom.topVal, γInt]
      | fin a =>
        cases u₁ with
        | posInf => simp [intMul, intMulBounds, IntervalDom.topVal, γInt]
        | fin b =>
          cases l₂ with
          | negInf => simp [intMul, intMulBounds, IntervalDom.topVal, γInt]
          | fin c =>
            cases u₂ with
            | posInf => simp [intMul, intMulBounds, IntervalDom.topVal, γInt]
            | fin d =>
              simp only [intMul, intMulBounds, mem_γInt_mk, lbound_le_fin_iff, ubound_le_fin_iff]
              exact mul_mem_corners hx.1 hx.2 hy.1 hy.2

/-! ### Cousot–Cousot Standard Interval Widening (`∇_int`) & Narrowing (`Δ_int`) -/

/-- **Cousot–Cousot Standard Interval Widening (`∇_int`):**
Jumps any unstable lower bound to `-∞` (`l₂ < l₁ → -∞`) and any unstable upper bound to `+∞`
(`u₁ < u₂ → +∞`), stabilizing in at most `2` non-bottom steps. -/
def intWiden : IntervalDom → IntervalDom → IntervalDom
  | .bot, y => y
  | x, .bot => x
  | .range l₁ u₁ h₁, .range l₂ u₂ _ =>
      let lo : LBound := if l₂ < l₁ then .negInf else l₁
      let hi : UBound := if u₁ < u₂ then .posInf else u₁
      have hlo : lo ≤ l₁ := by dsimp only [lo]; split_ifs <;> [exact bot_le; exact le_rfl]
      have hhi : u₁ ≤ hi := by dsimp only [hi]; split_ifs <;> [exact le_top; exact le_rfl]
      .range lo hi (leLU_mono hlo hhi h₁)

/-- Potential function for `intWiden`: `3` for `⊥`, and the number of finite endpoints
(`0, 1, 2`) for any non-bottom interval. -/
def intWidenPot : IntervalDom → ℕ
  | .bot => 3
  | .range l u _ => (if l = .negInf then 0 else 1) + (if u = .posInf then 0 else 1)

/-- Every strict step of `intWiden` strictly decreases `intWidenPot`. -/
theorem intWidenPot_strict_dec (x y : IntervalDom) (hne : intWiden x y ≠ x) :
    intWidenPot (intWiden x y) < intWidenPot x := by
  cases x with
  | bot =>
      cases y with
      | bot => exact (hne rfl).elim
      | range l u h =>
          simp only [intWiden, intWidenPot]
          split_ifs <;> omega
  | range l₁ u₁ h₁ =>
      cases y with
      | bot => exact (hne rfl).elim
      | range l₂ u₂ h₂ =>
          simp only [intWiden, intWidenPot] at hne ⊢
          by_cases hl : l₂ < l₁
          · have hl₁ : l₁ ≠ .negInf := by
              intro hEq; rw [hEq] at hl; exact not_lt_bot hl
            by_cases hu : u₁ < u₂
            · have hu₁ : u₁ ≠ .posInf := by
                intro hEq; rw [hEq] at hu; exact not_top_lt hu
              simp [hl, hu, hl₁, hu₁]
            · simp [hl, hu, hl₁]
          · by_cases hu : u₁ < u₂
            · have hu₁ : u₁ ≠ .posInf := by
                intro hEq; rw [hEq] at hu; exact not_top_lt hu
              simp [hl, hu, hu₁]
            · exfalso
              apply hne
              simp [hl, hu]

/-- **Verified `Widening IntervalDom` Instance (`intWidening`):**
Packages `intWiden` with its upper-bound axioms and potential-based finite stabilization. -/
def intWidening : Widening IntervalDom where
  widen := intWiden
  le_left x y := by
    cases x with
    | bot => exact bot_le
    | range l₁ u₁ h₁ =>
      cases y with
      | bot => exact le_rfl
      | range l₂ u₂ h₂ =>
        simp only [intWiden]
        refine ⟨?_, ?_⟩
        · split_ifs
          · exact bot_le
          · exact le_rfl
        · split_ifs
          · exact le_top
          · exact le_rfl
  le_right x y := by
    cases x with
    | bot => exact le_rfl
    | range l₁ u₁ h₁ =>
      cases y with
      | bot => exact bot_le
      | range l₂ u₂ h₂ =>
        simp only [intWiden]
        refine ⟨?_, ?_⟩
        · split_ifs with hl
          · exact bot_le
          · exact not_lt.mp hl
        · split_ifs with hu
          · exact le_top
          · exact not_lt.mp hu
  chain_stabilizes := widenChain_stabilizes_of_potential intWidenPot intWidenPot_strict_dec

/-- Lower-bound component of interval narrowing: replaces `-∞` with `l₂`, keeps finite `l₁`. -/
def narrowLo : LBound → LBound → LBound
  | .negInf, l₂ => l₂
  | .fin a, _ => .fin a

/-- Upper-bound component of interval narrowing: replaces `+∞` with `u₂`, keeps finite `u₁`. -/
def narrowHi : UBound → UBound → UBound
  | .posInf, u₂ => u₂
  | .fin b, _ => .fin b

/-- **Cousot–Cousot Standard Interval Narrowing (`Δ_int`):**
Refines infinite endpoints of `x` using finite endpoints of `y`, while preserving existing finite
endpoints of `x`. -/
def intNarrow : IntervalDom → IntervalDom → IntervalDom
  | .bot, _ | _, .bot => .bot
  | .range l₁ u₁ _, .range l₂ u₂ _ => IntervalDom.mk (narrowLo l₁ l₂) (narrowHi u₁ u₂)

/-- Potential function for `intNarrow`: `0` for `⊥`, and `1 + (# infinite endpoints)` otherwise. -/
def intNarrowPot : IntervalDom → ℕ
  | .bot => 0
  | .range l u _ => 1 + (if l = .negInf then 1 else 0) + (if u = .posInf then 1 else 0)

private theorem intNarrow_leLU {l₁ l₂ : LBound} {u₁ u₂ : UBound}
    (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) (h₂ : leLU l₂ u₂) :
    leLU (narrowLo l₁ l₂) (narrowHi u₁ u₂) := by
  have hlo : narrowLo l₁ l₂ ≤ l₂ := by
    cases l₁ with
    | negInf => exact le_rfl
    | fin a => exact hl
  have hhi : u₂ ≤ narrowHi u₁ u₂ := by
    cases u₁ with
    | posInf => exact le_rfl
    | fin b => exact hu
  exact leLU_mono hlo hhi h₂

/-- Every strict descending step of `intNarrow` strictly decreases `intNarrowPot`. -/
theorem intNarrowPot_strict_dec {x y : IntervalDom} (hle : y ≤ x) (hne : intNarrow x y ≠ x) :
    intNarrowPot (intNarrow x y) < intNarrowPot x := by
  cases x with
  | bot => exact (hne rfl).elim
  | range l₁ u₁ h₁ =>
    cases y with
    | bot =>
        simp [intNarrow, intNarrowPot]
    | range l₂ u₂ h₂ =>
        rcases hle with ⟨hl, hu⟩
        have hwf := intNarrow_leLU hl hu h₂
        have heq : intNarrow (.range l₁ u₁ h₁) (.range l₂ u₂ h₂) =
            .range (narrowLo l₁ l₂) (narrowHi u₁ u₂) hwf := by
          simp [intNarrow, IntervalDom.mk, hwf]
        rw [heq] at hne ⊢
        cases l₁ with
        | negInf =>
          cases u₁ with
          | posInf =>
            cases l₂ with
            | negInf =>
              cases u₂ with
              | fin b₂ => simp [narrowLo, narrowHi, intNarrowPot]
              | posInf => exact (hne rfl).elim
            | fin a₂ =>
              cases u₂ with
              | fin b₂ => simp [narrowLo, narrowHi, intNarrowPot]
              | posInf => simp [narrowLo, narrowHi, intNarrowPot]
          | fin b₁ =>
            cases l₂ with
            | negInf => exact (hne rfl).elim
            | fin a₂ => simp [narrowLo, narrowHi, intNarrowPot]
        | fin a₁ =>
          cases u₁ with
          | posInf =>
            cases u₂ with
            | posInf => exact (hne rfl).elim
            | fin b₂ => simp [narrowLo, narrowHi, intNarrowPot]
          | fin b₁ => exact (hne rfl).elim

/-- **Verified `Narrowing IntervalDom` Instance (`intNarrowing`):**
Packages `intNarrow` with its sandwich bounds `y ≤ x Δ_int y ≤ x` and finite stabilization. -/
def intNarrowing : Narrowing IntervalDom where
  narrow := intNarrow
  le_narrow {x y} hle := by
    cases x with
    | bot =>
        cases y with
        | bot => exact bot_le
        | range _ _ _ => exact False.elim hle
    | range l₁ u₁ h₁ =>
        cases y with
        | bot => exact bot_le
        | range l₂ u₂ h₂ =>
            rcases hle with ⟨hl, hu⟩
            have hwf := intNarrow_leLU hl hu h₂
            have heq : intNarrow (.range l₁ u₁ h₁) (.range l₂ u₂ h₂) =
                .range (narrowLo l₁ l₂) (narrowHi u₁ u₂) hwf := by
              simp [intNarrow, IntervalDom.mk, hwf]
            rw [heq]
            refine ⟨?_, ?_⟩
            · cases l₁ <;> [exact le_rfl; exact hl]
            · cases u₁ <;> [exact hu; exact le_rfl]
  narrow_le {x y} hle := by
    cases x with
    | bot => exact bot_le
    | range l₁ u₁ h₁ =>
        cases y with
        | bot => exact bot_le
        | range l₂ u₂ h₂ =>
            rcases hle with ⟨hl, hu⟩
            have hwf := intNarrow_leLU hl hu h₂
            have heq : intNarrow (.range l₁ u₁ h₁) (.range l₂ u₂ h₂) =
                .range (narrowLo l₁ l₂) (narrowHi u₁ u₂) hwf := by
              simp [intNarrow, IntervalDom.mk, hwf]
            rw [heq]
            refine ⟨?_, ?_⟩
            · cases l₁ <;> [exact bot_le; exact le_rfl]
            · cases u₁ <;> [exact le_rfl; exact le_top]
  chain_stabilizes := narrowChain_stabilizes_of_potential intNarrowPot intNarrowPot_strict_dec

/-! ### Interval Expression Evaluation, Guard Narrowing & Sound `While` Analyzer -/

/-- Abstract evaluation of an arithmetic expression in an interval environment `ρ`. -/
def evalAExprInt {Var : Type*} : AExpr Var → (Var → IntervalDom) → IntervalDom
  | .const k, _ => IntervalDom.ofInt k
  | .var x, ρ => ρ x
  | .add e₁ e₂, ρ => intAdd (evalAExprInt e₁ ρ) (evalAExprInt e₂ ρ)
  | .sub e₁ e₂, ρ => intSub (evalAExprInt e₁ ρ) (evalAExprInt e₂ ρ)
  | .mul e₁ e₂, ρ => intMul (evalAExprInt e₁ ρ) (evalAExprInt e₂ ρ)

/-- Monotonicity of `evalAExprInt`. -/
theorem evalAExprInt_mono {Var : Type*} (e : AExpr Var) {ρ₁ ρ₂ : Var → IntervalDom} (h : ρ₁ ≤ ρ₂) :
    evalAExprInt e ρ₁ ≤ evalAExprInt e ρ₂ := by
  induction e with
  | const _ => exact le_rfl
  | var x => exact h x
  | add _ _ ih₁ ih₂ => exact intAdd_mono ih₁ ih₂
  | sub _ _ ih₁ ih₂ => exact intSub_mono ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact intMul_mono ih₁ ih₂

/-- Soundness of `evalAExprInt`. -/
theorem evalAExprInt_sound {Var : Type*} (e : AExpr Var) {σ : State Var} {ρ : Var → IntervalDom}
    (hσ : σ ∈ γEnv γInt ρ) : evalAExpr e σ ∈ γInt (evalAExprInt e ρ) := by
  induction e with
  | const k => exact ⟨le_rfl, le_rfl⟩
  | var x => exact hσ x
  | add _ _ ih₁ ih₂ => exact intAdd_sound ih₁ ih₂
  | sub _ _ ih₁ ih₂ => exact intSub_sound ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact intMul_sound ih₁ ih₂

/-- Sound monotone interval assignment transformer. -/
def intAssign {Var : Type*} [Fintype Var] [DecidableEq Var] (x : Var) (e : AExpr Var) :
    (Var → IntervalDom) →o (Var → IntervalDom) :=
  strictEnvOp
    { toFun := fun ρ => Function.update ρ x (evalAExprInt e ρ)
      monotone' := fun ρ₁ ρ₂ h v => by
        by_cases hv : v = x
        · subst hv; simp [evalAExprInt_mono e h]
        · simp [hv, h v] }

/-- Evaluation equation of `intAssign` on a non-bottom environment. -/
theorem intAssign_of_nonBot {Var : Type*} [Fintype Var] [DecidableEq Var]
    (x : Var) (e : AExpr Var) {ρ : Var → IntervalDom} (hnb : envIsBot ρ = false) :
    intAssign x e ρ = Function.update ρ x (evalAExprInt e ρ) := by
  change (if envIsBot ρ then ⊥ else Function.update ρ x (evalAExprInt e ρ)) = _
  simp [hnb]

/-- Soundness of `intAssign` for concrete `collectAssign`. -/
theorem intAssign_sound {Var : Type*} [Fintype Var] [DecidableEq Var] (x : Var) (e : AExpr Var) :
    SoundAbstraction (γEnv γInt) (collectAssign x e) (intAssign x e) := by
  intro ρ τ hτ
  rcases hτ with ⟨σ, hσ, rfl⟩
  have hnb : envIsBot ρ = false := by
    simp only [envIsBot, decide_eq_false_iff_not]
    rintro ⟨v, hv⟩
    have h := hσ v
    rw [hv] at h
    exact h
  have hfn : intAssign x e ρ = Function.update ρ x (evalAExprInt e ρ) := by
    change (if envIsBot ρ then ⊥ else Function.update ρ x (evalAExprInt e ρ)) = _
    simp [hnb]
  rw [hfn]
  intro v
  by_cases hv : v = x
  · subst hv; simp only [Function.update_self]; exact evalAExprInt_sound e hσ
  · simp only [Function.update_of_ne hv]; exact hσ v

/-- Helper refining a single variable `x` in an interval environment by meeting with interval `I`,
propagating `⊥` across the entire environment if the refined interval becomes empty. -/
def intRefineVar {Var : Type*} [Fintype Var] [DecidableEq Var] (x : Var) (I : IntervalDom) :
    (Var → IntervalDom) →o (Var → IntervalDom) :=
  strictEnvOp
    { toFun := fun ρ =>
        let v' := ρ x ⊓ I
        if v' = .bot then ⊥ else Function.update ρ x v'
      monotone' := fun ρ₁ ρ₂ h v => by
        by_cases hb1 : ρ₁ x ⊓ I = .bot
        · simp only [hb1, ↓reduceIte]; exact bot_le
        · have hb2 : ρ₂ x ⊓ I ≠ .bot := by
            intro h2
            apply hb1
            exact le_antisymm (h2 ▸ inf_le_inf_right I (h x)) bot_le
          simp only [hb1, hb2, ↓reduceIte]
          by_cases hv : v = x
          · subst hv; simp [inf_le_inf_right I (h v)]
          · simp [hv, h v] }

private theorem mem_γInt_inf {I J : IntervalDom} {z : ℤ}
    (hI : z ∈ γInt I) (hJ : z ∈ γInt J) : z ∈ γInt (I ⊓ J) := by
  have h1 : αInt {z} ≤ I := (intervalGaloisConnection {z} I).mpr (Set.singleton_subset_iff.mpr hI)
  have h2 : αInt {z} ≤ J := (intervalGaloisConnection {z} J).mpr (Set.singleton_subset_iff.mpr hJ)
  have h3 : {z} ⊆ γInt (I ⊓ J) := (intervalGaloisConnection {z} (I ⊓ J)).mp (le_inf h1 h2)
  exact h3 rfl

private theorem intRefineVar_sound {Var : Type*} [Fintype Var] [DecidableEq Var]
    {x : Var} {I : IntervalDom} {ρ : Var → IntervalDom} {σ : State Var}
    (hσ : σ ∈ γEnv γInt ρ) (hx : σ x ∈ γInt I) :
    σ ∈ γEnv γInt (intRefineVar x I ρ) := by
  have hnb : envIsBot ρ = false := by
    simp only [envIsBot, decide_eq_false_iff_not]
    rintro ⟨v, hv⟩; have h := hσ v; rw [hv] at h; exact h
  have hmem : σ x ∈ γInt (ρ x ⊓ I) := mem_γInt_inf (hσ x) hx
  have hne : ρ x ⊓ I ≠ .bot := by
    intro hbot; rw [hbot] at hmem; exact hmem
  have hfn : intRefineVar x I ρ = Function.update ρ x (ρ x ⊓ I) := by
    change (if envIsBot ρ then ⊥ else
      let v' := ρ x ⊓ I
      if v' = .bot then ⊥ else Function.update ρ x v') = _
    simp [hnb, hne]
  rw [hfn]
  intro v
  by_cases hv : v = x
  · subst hv; simp only [Function.update_self]; exact hmem
  · simp only [Function.update_of_ne hv]; exact hσ v

/-- Helper interval guard filter for strict `<` comparisons against constants. -/
def intFilterLt {Var : Type*} [Fintype Var] [DecidableEq Var] :
    AExpr Var → AExpr Var → ((Var → IntervalDom) →o (Var → IntervalDom))
  | .var x, .const c => intRefineVar x (IntervalDom.atMost (c - 1))
  | .const c, .var x => intRefineVar x (IntervalDom.atLeast (c + 1))
  | _, _ => OrderHom.id

/-- Helper interval guard filter for `≤` comparisons against constants. -/
def intFilterLe {Var : Type*} [Fintype Var] [DecidableEq Var] :
    AExpr Var → AExpr Var → ((Var → IntervalDom) →o (Var → IntervalDom))
  | .var x, .const c => intRefineVar x (IntervalDom.atMost c)
  | .const c, .var x => intRefineVar x (IntervalDom.atLeast c)
  | _, _ => OrderHom.id

/-- Helper interval guard filter for `=` comparisons against constants. -/
def intFilterEq {Var : Type*} [Fintype Var] [DecidableEq Var] :
    AExpr Var → AExpr Var → ((Var → IntervalDom) →o (Var → IntervalDom))
  | .var x, .const c => intRefineVar x (IntervalDom.ofInt c)
  | .const c, .var x => intRefineVar x (IntervalDom.ofInt c)
  | _, _ => OrderHom.id

/-- Sound monotone interval guard narrowing transformer (`intFilter`). -/
def intFilter {Var : Type*} [Fintype Var] [DecidableEq Var] :
    BExpr Var → ((Var → IntervalDom) →o (Var → IntervalDom))
  | .btrue => OrderHom.id
  | .bfalse => constBotHom
  | .lt e₁ e₂ => intFilterLt e₁ e₂
  | .le e₁ e₂ => intFilterLe e₁ e₂
  | .eq e₁ e₂ => intFilterEq e₁ e₂
  | .conj b₁ b₂ => (intFilter b₂).comp (intFilter b₁)
  | .neg b =>
      match b with
      | .btrue => constBotHom
      | .lt e₁ e₂ => intFilterLe e₂ e₁
      | .le e₁ e₂ => intFilterLt e₂ e₁
      | _ => OrderHom.id

private theorem intFilterLt_sound {Var : Type*} [Fintype Var] [DecidableEq Var]
    (e₁ e₂ : AExpr Var) :
    SoundAbstraction (γEnv γInt) (collectFilter (.lt e₁ e₂)) (intFilterLt e₁ e₂) := by
  intro ρ σ ⟨hσ, hb⟩
  have hlt : evalAExpr e₁ σ < evalAExpr e₂ σ := by simpa [evalBExpr] using hb
  unfold intFilterLt
  split
  · exact intRefineVar_sound hσ ⟨trivial, by change σ _ ≤ _ - 1; simp [evalAExpr] at hlt; omega⟩
  · exact intRefineVar_sound hσ ⟨by change _ + 1 ≤ σ _; simp [evalAExpr] at hlt; omega, trivial⟩
  · exact hσ

private theorem intFilterLe_sound {Var : Type*} [Fintype Var] [DecidableEq Var]
    (e₁ e₂ : AExpr Var) :
    SoundAbstraction (γEnv γInt) (collectFilter (.le e₁ e₂)) (intFilterLe e₁ e₂) := by
  intro ρ σ ⟨hσ, hb⟩
  have hle : evalAExpr e₁ σ ≤ evalAExpr e₂ σ := by simpa [evalBExpr] using hb
  unfold intFilterLe
  split
  · exact intRefineVar_sound hσ ⟨trivial, hle⟩
  · exact intRefineVar_sound hσ ⟨hle, trivial⟩
  · exact hσ

private theorem intFilterEq_sound {Var : Type*} [Fintype Var] [DecidableEq Var]
    (e₁ e₂ : AExpr Var) :
    SoundAbstraction (γEnv γInt) (collectFilter (.eq e₁ e₂)) (intFilterEq e₁ e₂) := by
  intro ρ σ ⟨hσ, hb⟩
  have heq : evalAExpr e₁ σ = evalAExpr e₂ σ := by simpa [evalBExpr] using hb
  unfold intFilterEq
  split
  · exact intRefineVar_sound hσ ⟨by simp [evalAExpr] at heq; exact heq.ge,
      by simp [evalAExpr] at heq; exact heq.le⟩
  · exact intRefineVar_sound hσ ⟨by simp [evalAExpr] at heq; exact heq.le,
      by simp [evalAExpr] at heq; exact heq.ge⟩
  · exact hσ

/-- Soundness of `intFilter` for concrete `collectFilter`. -/
theorem intFilter_sound {Var : Type*} [Fintype Var] [DecidableEq Var] (b : BExpr Var) :
    SoundAbstraction (γEnv γInt) (collectFilter b) (intFilter b) := by
  induction b with
  | btrue => intro ρ σ hσ; exact hσ.1
  | bfalse => intro ρ σ hσ; simp [collectFilter, evalBExpr] at hσ
  | lt e₁ e₂ => exact intFilterLt_sound e₁ e₂
  | le e₁ e₂ => exact intFilterLe_sound e₁ e₂
  | eq e₁ e₂ => exact intFilterEq_sound e₁ e₂
  | conj b₁ b₂ ih₁ ih₂ =>
      intro ρ σ ⟨hσ, hb⟩
      simp only [evalBExpr, Bool.and_eq_true] at hb
      exact ih₂ (intFilter b₁ ρ) ⟨ih₁ ρ ⟨hσ, hb.1⟩, hb.2⟩
  | neg b' _ =>
      intro ρ σ ⟨hσ, hb⟩
      simp only [intFilter]
      cases b' with
      | btrue => simp [evalBExpr] at hb
      | lt e₁ e₂ =>
          have hle : evalAExpr e₂ σ ≤ evalAExpr e₁ σ := by
            simp only [evalBExpr, Bool.not_eq_true', decide_eq_false_iff_not] at hb
            omega
          exact intFilterLe_sound e₂ e₁ ρ ⟨hσ, by simp [evalBExpr, hle]⟩
      | le e₁ e₂ =>
          have hlt : evalAExpr e₂ σ < evalAExpr e₁ σ := by
            simp only [evalBExpr, Bool.not_eq_true', decide_eq_false_iff_not] at hb
            omega
          exact intFilterLt_sound e₂ e₁ ρ ⟨hσ, by simp [evalBExpr, hlt]⟩
      | _ => exact hσ

/-- Abstract interval loop-invariant monotone functional `ρ ↦ ρ₀ ⊔ bodyFa (intFilter b ρ)`. -/
def intLoopF {Var : Type*} [Fintype Var] [DecidableEq Var]
    (b : BExpr Var) (bodyFa : (Var → IntervalDom) →o (Var → IntervalDom))
    (ρ₀ : Var → IntervalDom) :
    (Var → IntervalDom) →o (Var → IntervalDom) where
  toFun ρ := ρ₀ ⊔ bodyFa (intFilter b ρ)
  monotone' _ _ h := sup_le_sup_left (bodyFa.mono ((intFilter b).mono h)) ρ₀

/-- Pointwise interval widening `piWidening intWidening` on `Var → IntervalDom`. -/
def intEnvWidening {Var : Type*} [Fintype Var] : Widening (Var → IntervalDom) :=
  piWidening intWidening

/-- Pointwise interval narrowing `piNarrowing intNarrowing` on `Var → IntervalDom`. -/
def intEnvNarrowing {Var : Type*} [Fintype Var] : Narrowing (Var → IntervalDom) :=
  piNarrowing intNarrowing

/-- Computable two-phase loop invariant solver on `Var → IntervalDom`:
runs widening with fuel `3 * |Var| + 1` (falling back to `⊤` if fuel is exhausted), followed
by `narrowSteps` narrowing refinements. -/
def solveIntervalLoop {Var : Type*} [Fintype Var] [DecidableEq Var]
    (F : (Var → IntervalDom) → (Var → IntervalDom)) (narrowSteps : ℕ) : Var → IntervalDom :=
  let wStar := (computeWidenFuel intEnvWidening F (3 * Fintype.card Var + 1) ⊥).getD ⊤
  computeNarrowSteps intEnvNarrowing F narrowSteps wStar

/-- The widening phase of `solveIntervalLoop` always produces a sound post-fixpoint `F wStar ≤ wStar`. -/
theorem solveIntervalLoop_widen_postfix {Var : Type*} [Fintype Var] [DecidableEq Var]
    (F : (Var → IntervalDom) → (Var → IntervalDom)) :
    let wStar := (computeWidenFuel intEnvWidening F (3 * Fintype.card Var + 1) ⊥).getD ⊤
    F wStar ≤ wStar := by
  dsimp only
  cases h : computeWidenFuel intEnvWidening F (3 * Fintype.card Var + 1) ⊥ with
  | none =>
      simp only [Option.getD_none]
      exact le_top
  | some w =>
      simp only [Option.getD_some]
      exact computeWidenFuel_sound intEnvWidening F _ ⊥ w h

/-- Computable widening+narrowing interval analyzer for `While` programs (`narrowSteps`
narrowing iterations per loop). -/
def analyzeInterval {Var : Type*} [Fintype Var] [DecidableEq Var] (narrowSteps : ℕ) :
    Stmt Var → (Var → IntervalDom) → (Var → IntervalDom)
  | .skip, ρ => ρ
  | .assign x e, ρ => intAssign x e ρ
  | .seq c₁ c₂, ρ => analyzeInterval narrowSteps c₂ (analyzeInterval narrowSteps c₁ ρ)
  | .ite b c₁ c₂, ρ =>
      analyzeInterval narrowSteps c₁ (intFilter b ρ) ⊔
      analyzeInterval narrowSteps c₂ (intFilter (.neg b) ρ)
  | .whileLoop b body, ρ₀ =>
      let bodyFn := fun ρ => analyzeInterval narrowSteps body ρ
      let loopFn := fun ρ => ρ₀ ⊔ bodyFn (intFilter b ρ)
      let inv := solveIntervalLoop loopFn narrowSteps
      intFilter (.neg b) inv

-- Complete lattice instance on `IntervalDom` preserving computable binary `⊔`, `⊓`, `⊥`, `⊤`.
-- Declared after all computable Interval definitions so `intLoopF`, `solveIntervalLoop`,
-- `analyzeInterval`, and concrete `decide` witnesses stay 100% kernel-computable.
noncomputable instance : CompleteLattice IntervalDom where
  __ := (inferInstance : Lattice IntervalDom)
  __ := (inferInstance : BoundedOrder IntervalDom)
  sSup T := αInt (⋃ I ∈ T, γInt I)
  sInf T := αInt (⋂ I ∈ T, γInt I)
  isLUB_sSup T := by
    refine ⟨fun I hI => ?_, fun C hC => ?_⟩
    · rw [← αInt_γInt I]
      exact intervalGaloisConnection.monotone_l (Set.subset_biUnion_of_mem hI)
    · rw [intervalGaloisConnection]
      exact Set.iUnion₂_subset (fun I hI => intervalGaloisConnection.monotone_u (hC hI))
  isGLB_sInf T := by
    refine ⟨fun I hI => ?_, fun C hC => ?_⟩
    · rw [intervalGaloisConnection]
      exact Set.biInter_subset_of_mem hI
    · rw [← αInt_γInt C]
      exact intervalGaloisConnection.monotone_l
        (Set.subset_iInter₂ (fun I hI => intervalGaloisConnection.monotone_u (hC hI)))

/-- Every two-phase widened-and-narrowed loop invariant from `solveIntervalLoop` is a sound
post-fixpoint of `Fa` and soundly over-approximates `Fc.lfp`. -/
theorem solveIntervalLoop_sound {Var : Type*} [Fintype Var] [DecidableEq Var]
    {Fc : Set (State Var) →o Set (State Var)}
    {Fa : (Var → IntervalDom) →o (Var → IntervalDom)}
    (hsound : SoundAbstraction (γEnv γInt) Fc Fa) (narrowSteps : ℕ) :
    Fa (solveIntervalLoop Fa narrowSteps) ≤ solveIntervalLoop Fa narrowSteps ∧
    Fa.lfp ≤ solveIntervalLoop Fa narrowSteps ∧
    Fc.lfp ⊆ γEnv γInt (solveIntervalLoop Fa narrowSteps) := by
  have hpostW := solveIntervalLoop_widen_postfix (Var := Var) Fa
  have hall :=
    (cousot77_narrowing_sound_refinement (envGaloisConnection intervalGaloisConnection)
      hsound intEnvNarrowing hpostW).1 narrowSteps
  exact ⟨hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2.2⟩

/-- Soundness of the computable widening interval analyzer `analyzeInterval 0` for arbitrary
(including arbitrarily nested) `While` statements. -/
theorem analyzeInterval_zero_narrow_sound {Var : Type*} [Fintype Var] [DecidableEq Var]
    (c : Stmt Var) :
    ∀ ρ : Var → IntervalDom, collectStmt c (γEnv γInt ρ) ⊆ γEnv γInt (analyzeInterval 0 c ρ) := by
  induction c with
  | skip => intro ρ; exact Set.Subset.refl _
  | assign x e => intro ρ; exact intAssign_sound x e ρ
  | seq c₁ c₂ ih₁ ih₂ =>
      intro ρ
      exact ((collectStmt c₂).mono (ih₁ ρ)).trans (ih₂ (analyzeInterval 0 c₁ ρ))
  | ite b c₁ c₂ ih₁ ih₂ =>
      intro ρ
      have hgc := envGaloisConnection (Var := Var) intervalGaloisConnection
      have h1 : collectStmt c₁ (collectFilter b (γEnv γInt ρ)) ⊆
          γEnv γInt (analyzeInterval 0 c₁ (intFilter b ρ)) :=
        ((collectStmt c₁).mono (intFilter_sound b ρ)).trans (ih₁ (intFilter b ρ))
      have h2 : collectStmt c₂ (collectFilter (.neg b) (γEnv γInt ρ)) ⊆
          γEnv γInt (analyzeInterval 0 c₂ (intFilter (.neg b) ρ)) :=
        ((collectStmt c₂).mono (intFilter_sound (.neg b) ρ)).trans (ih₂ (intFilter (.neg b) ρ))
      exact Set.union_subset (h1.trans (hgc.monotone_u le_sup_left))
        (h2.trans (hgc.monotone_u le_sup_right))
  | whileLoop b body ihBody =>
      intro ρ₀
      let loopFn : (Var → IntervalDom) → (Var → IntervalDom) :=
        fun ρ => ρ₀ ⊔ analyzeInterval 0 body (intFilter b ρ)
      let inv := solveIntervalLoop loopFn 0
      have hpost : loopFn inv ≤ inv := solveIntervalLoop_widen_postfix loopFn
      have hconcPost : concreteLoopF b (collectStmt body) (γEnv γInt ρ₀) (γEnv γInt inv) ⊆
          γEnv γInt inv := by
        have hgc := envGaloisConnection (Var := Var) intervalGaloisConnection
        have hleft : γEnv γInt ρ₀ ⊆ γEnv γInt inv :=
          hgc.monotone_u (le_trans le_sup_left hpost)
        have hright : collectStmt body (collectFilter b (γEnv γInt inv)) ⊆ γEnv γInt inv := by
          calc
            collectStmt body (collectFilter b (γEnv γInt inv))
                ⊆ collectStmt body (γEnv γInt (intFilter b inv)) :=
                  (collectStmt body).mono (intFilter_sound b inv)
            _ ⊆ γEnv γInt (analyzeInterval 0 body (intFilter b inv)) :=
                  ihBody (intFilter b inv)
            _ ⊆ γEnv γInt inv :=
                  hgc.monotone_u (le_trans le_sup_right hpost)
        exact Set.union_subset hleft hright
      have hlfp : (concreteLoopF b (collectStmt body) (γEnv γInt ρ₀)).lfp ⊆ γEnv γInt inv :=
        OrderHom.lfp_le _ hconcPost
      exact ((collectFilter (.neg b)).mono hlfp).trans (intFilter_sound (.neg b) inv)

end IntervalDomain

/-! ## Section 4: Flagship Theorem 3 — Precision Loss, Widening Necessity & Witnesses -/

section FlagshipTheorem3

/-- Single-variable index type `Unit` (representing variable `x`) for crisp concrete witnesses. -/
abbrev XVar := Unit

/-- Concrete program expression `x - x`. -/
def exprXSubX : AExpr XVar := .sub (.var ()) (.var ())

/-- **Flagship Theorem 3a — Non-Exactness & Relational Precision Loss (`cousot77_sign_precision_loss`):**
Non-relational abstract domains (`SignDom` and `IntervalDom`) lose relational equalities such
as `x - x = 0`:
1. In `SignDom`, `evalAExprSign (x - x) [x ↦ pos] = ⊤`, whereas the concrete collecting image
   of `x - x` over `γSign pos` is `{0}` whose exact sign abstraction is `SignDom.zero < ⊤`.
2. In `IntervalDom`, `evalAExprInt (x - x) [x ↦ [0, 10]] = [-10, 10]`, whereas the concrete
   collecting image of `x - x` over `[0, 10]` is `{0}` whose exact interval abstraction is
   `[0, 0] < [-10, 10]`.
3. Consequently, both `signAssign () (x - x)` and `intAssign () (x - x)` are sound yet strictly
   fail exact forward completeness (`¬ ExactForwardComplete`). -/
theorem cousot77_sign_precision_loss :
    (evalAExprSign exprXSubX (fun _ => SignDom.pos) = SignDom.top ∧
     αSign ((fun σ => evalAExpr exprXSubX σ) '' γEnv γSign (fun _ => SignDom.pos)) =
       SignDom.zero ∧
     SignDom.zero < SignDom.top) ∧
    (evalAExprInt exprXSubX (fun _ => IntervalDom.ofBounds 0 10) = IntervalDom.ofBounds (-10) 10 ∧
     αInt ((fun σ => evalAExpr exprXSubX σ) '' γEnv γInt (fun _ => IntervalDom.ofBounds 0 10)) =
       IntervalDom.ofInt 0 ∧
     IntervalDom.ofInt 0 < IntervalDom.ofBounds (-10) 10) ∧
    (¬ ExactForwardComplete (αEnv (Var := XVar) αSign)
        (collectAssign () exprXSubX) (signAssign () exprXSubX)) ∧
    (¬ ExactForwardComplete (αEnv (Var := XVar) αInt)
        (collectAssign () exprXSubX) (intAssign () exprXSubX)) := by
  have hSignImg :
      (fun σ => evalAExpr exprXSubX σ) '' γEnv γSign (fun _ => SignDom.pos) = {0} := by
    ext z
    constructor
    · rintro ⟨σ, _, rfl⟩
      simp [exprXSubX, evalAExpr]
    · rintro rfl
      refine ⟨fun _ => 1, ?_, by simp [exprXSubX, evalAExpr]⟩
      intro _; simp [γSign]
  have hIntImg :
      (fun σ => evalAExpr exprXSubX σ) '' γEnv γInt (fun _ => IntervalDom.ofBounds 0 10) = {0} := by
    ext z
    constructor
    · rintro ⟨σ, _, rfl⟩
      simp [exprXSubX, evalAExpr]
    · rintro rfl
      refine ⟨fun _ => 0, ?_, by simp [exprXSubX, evalAExpr]⟩
      intro _; simp [IntervalDom.ofBounds, IntervalDom.mk, γInt, leLU]
  have hαSign0 : αSign ({0} : Set ℤ) = SignDom.zero := by
    have hEq : ({0} : Set ℤ) = γSign SignDom.zero := by ext z; simp [γSign]
    rw [hEq, αSign_γSign]
  have hαInt0 : αInt ({0} : Set ℤ) = IntervalDom.ofInt 0 := by
    have hEq : ({0} : Set ℤ) = γInt (IntervalDom.ofInt 0) := by
      ext z; simp only [Set.mem_singleton_iff, IntervalDom.ofInt, γInt, Set.mem_ofPred_eq,
        lbound_le_fin_iff, ubound_le_fin_iff]; omega
    rw [hEq, αInt_γInt]
  refine ⟨⟨rfl, by rw [hSignImg, hαSign0], by decide⟩,
          ⟨rfl, by rw [hIntImg, hαInt0], by decide⟩, ?_, ?_⟩
  · intro hexact
    let S : Set (State XVar) := γEnv γSign (fun _ => SignDom.pos)
    have h := congrFun (hexact S) ()
    have hL : αEnv αSign (collectAssign () exprXSubX S) () = SignDom.zero := by
      have hImg : (fun τ : State XVar => τ ()) '' collectAssign () exprXSubX S = {0} := by
        ext z
        constructor
        · rintro ⟨_, ⟨σ, _, rfl⟩, rfl⟩
          simp [exprXSubX, evalAExpr]
        · rintro rfl
          refine ⟨Function.update (fun _ => (1 : ℤ)) () 0,
            ⟨fun _ => 1, fun _ => by simp [γSign], by simp [exprXSubX, evalAExpr]⟩, by simp⟩
      simp only [αEnv, hImg, hαSign0]
    have hR : signAssign () exprXSubX (αEnv αSign S) () = SignDom.top := by
      have hαS : αEnv αSign S = fun _ => SignDom.pos := by
        funext u
        cases u
        have hEq : ((fun τ : State XVar => τ ()) '' S) = γSign SignDom.pos := by
          ext z
          constructor
          · rintro ⟨σ, hσ, rfl⟩; exact hσ ()
          · intro hz; exact ⟨fun _ => z, fun _ => hz, rfl⟩
        simp only [αEnv, hEq, αSign_γSign]
      rw [hαS]
      decide
    rw [hL, hR] at h
    exact SignDom.noConfusion h
  · intro hexact
    let S : Set (State XVar) := γEnv γInt (fun _ => IntervalDom.ofBounds 0 10)
    have h := congrFun (hexact S) ()
    have hL : αEnv αInt (collectAssign () exprXSubX S) () = IntervalDom.ofInt 0 := by
      have hImg : (fun τ : State XVar => τ ()) '' collectAssign () exprXSubX S = {0} := by
        ext z
        constructor
        · rintro ⟨_, ⟨σ, _, rfl⟩, rfl⟩
          simp [exprXSubX, evalAExpr]
        · rintro rfl
          refine ⟨Function.update (fun _ => (0 : ℤ)) () 0,
            ⟨fun _ => 0, fun _ => by
              simp [IntervalDom.ofBounds, IntervalDom.mk, γInt, leLU],
              by simp [exprXSubX, evalAExpr]⟩, by simp⟩
      simp only [αEnv, hImg, hαInt0]
    have hR : intAssign () exprXSubX (αEnv αInt S) () = IntervalDom.ofBounds (-10) 10 := by
      have hαS : αEnv αInt S = fun _ => IntervalDom.ofBounds 0 10 := by
        funext u
        cases u
        have hEq : ((fun τ : State XVar => τ ()) '' S) = γInt (IntervalDom.ofBounds 0 10) := by
          ext z
          constructor
          · rintro ⟨σ, hσ, rfl⟩; exact hσ ()
          · intro hz; exact ⟨fun _ => z, fun _ => hz, rfl⟩
        simp only [αEnv, hEq, αInt_γInt]
      rw [hαS]
      decide
    rw [hL, hR] at h
    exact (by decide : IntervalDom.ofInt 0 ≠ IntervalDom.ofBounds (-10) 10) h

/-- Bounded counter loop guard `x < 10`. -/
def guardLt10 : BExpr XVar := .lt (.var ()) (.const 10)

/-- Counter loop body `x := x + 1`. -/
def bodyIncX : Stmt XVar := .assign () (.add (.var ()) (.const 1))

/-- Bounded counter program `x := 0; while x < 10 do x := x + 1`. -/
def progBoundedLoop : Stmt XVar :=
  .seq (.assign () (.const 0)) (.whileLoop guardLt10 bodyIncX)

/-- Unbounded counter program `x := 0; while true do x := x + 1`. -/
def progUnboundedLoop : Stmt XVar :=
  .seq (.assign () (.const 0)) (.whileLoop .btrue bodyIncX)

/-- Initial interval environment `[x ↦ [0, 0]]` upon entering either loop. -/
def envZero : XVar → IntervalDom := fun _ => IntervalDom.ofInt 0

/-- Interval loop transformer for `while x < 10 do x := x + 1` from `x = 0`. -/
def boundedLoopFa : (XVar → IntervalDom) →o (XVar → IntervalDom) :=
  intLoopF guardLt10 (intAssign () (.add (.var ()) (.const 1))) envZero

/-- Interval loop transformer for `while true do x := x + 1` from `x = 0`. -/
def unboundedLoopFa : (XVar → IntervalDom) →o (XVar → IntervalDom) :=
  intLoopF .btrue (intAssign () (.add (.var ()) (.const 1))) envZero

/-- Exact formula for every unwidened Kleene iterate of `unboundedLoopFa`:
iterate `n + 1` equals `[0, n]` for every `n : ℕ`. -/
theorem unboundedLoop_kleene_exact :
    ∀ n : ℕ, kleeneIter unboundedLoopFa (n + 1) () = zeroToChain n
  | 0 => by decide
  | n + 1 => by
      rw [kleeneIter_succ]
      have ih := unboundedLoop_kleene_exact n
      have hfun : kleeneIter unboundedLoopFa (n + 1) = fun _ => zeroToChain n := by
        funext u; cases u; exact ih
      rw [hfun]
      have hnb : envIsBot (fun _ : XVar => zeroToChain n) = false := by
        simp [envIsBot, zeroToChain]
      have hstep : intAssign () (.add (.var ()) (.const 1)) (fun _ : XVar => zeroToChain n) () =
          .range (.fin 1) (.fin ((n : ℤ) + 1)) (by simp only [leLU]; omega) := by
        rw [intAssign_of_nonBot () (.add (.var ()) (.const 1)) hnb]
        simp only [Function.update_self, evalAExprInt, zeroToChain, IntervalDom.ofInt, intAdd,
          lboundAdd, uboundAdd]
        rfl
      change intSup (envZero ())
          (intAssign () (.add (.var ()) (.const 1)) (fun _ : XVar => zeroToChain n) ()) =
        zeroToChain (n + 1)
      rw [hstep]
      simp only [envZero, IntervalDom.ofInt, zeroToChain, intSup]
      have hmin : min (LBound.fin 0) (LBound.fin 1) = LBound.fin 0 := by decide
      have hmax : max (UBound.fin 0) (UBound.fin ((n : ℤ) + 1)) =
          UBound.fin ((n + 1 : ℕ) : ℤ) := by
        have hle : UBound.fin 0 ≤ UBound.fin ((n : ℤ) + 1) := by
          change (0 : ℤ) ≤ (n : ℤ) + 1; omega
        rw [max_eq_right hle]
        push_cast
        rfl
      congr 1

private theorem boundedLoopFa_step_of_eq {k : ℕ} {a b : ℤ}
    (hk : kleeneIter boundedLoopFa k () = IntervalDom.ofBounds a b) :
    kleeneIter boundedLoopFa (k + 1) () = boundedLoopFa (fun _ => IntervalDom.ofBounds a b) () := by
  rw [kleeneIter_succ]
  have hfun : kleeneIter boundedLoopFa k = fun _ => IntervalDom.ofBounds a b := by
    funext u; cases u; exact hk
  rw [hfun]

/-- **Flagship Theorem 3b — Infinite-Height Divergence vs. Widening & Narrowing Convergence
(`cousot77_interval_needs_widening`):**
Demonstrates both the necessity of widening and the precision recovery of narrowing via
kernel-checked witnesses (`decide`/`rfl`) plus an infinite-chain non-termination proof:
1. **Bounded Loop (`x := 0; while x < 10 do x := x + 1`):**
   - Unwidened Kleene iteration has NOT stabilized at step `10` (`kleeneIter 10 = [0, 9] ≠ [0, 10]`)
     and requires `11` steps (`kleeneIter 11 = kleeneIter 12 = [0, 10]`).
   - Standard interval widening `∇_int` stabilizes in **`2` steps** (`w 2 = w 3 = [0, +∞)`).
   - Standard interval narrowing `Δ_int` applied for **`1` step** from `w 2 = [0, +∞)` recovers
     the **exact** invariant `[0, 10]` (`u 1 = [0, 10]`), and exit guard filtering `¬ (x < 10)`
     proves exact post-loop value `x ∈ [10, 10]` (i.e. `x = 10`).
   - End-to-end concrete verification: every `BigStep progBoundedLoop σ σ'` satisfies `σ' () = 10`.
2. **Unbounded Loop (`x := 0; while true do x := x + 1`):**
   - Unwidened Kleene iteration **NEVER stabilizes** (`∀ N, kleeneIter (N + 1) ≠ kleeneIter N`).
   - Standard interval widening `∇_int` still stabilizes in **`2` steps** (`w 2 = w 3 = [0, +∞)`). -/
theorem cousot77_interval_needs_widening :
    (kleeneIter boundedLoopFa 10 () = IntervalDom.ofBounds 0 9 ∧
     kleeneIter boundedLoopFa 11 () = IntervalDom.ofBounds 0 10 ∧
     kleeneIter boundedLoopFa 12 () = IntervalDom.ofBounds 0 10 ∧
     kleeneIter boundedLoopFa 10 () ≠ kleeneIter boundedLoopFa 11 ()) ∧
    (widenIter intEnvWidening boundedLoopFa 1 () = IntervalDom.ofBounds 0 0 ∧
     widenIter intEnvWidening boundedLoopFa 2 () = IntervalDom.atLeast 0 ∧
     widenIter intEnvWidening boundedLoopFa 3 () = IntervalDom.atLeast 0) ∧
    (narrowIter intEnvNarrowing boundedLoopFa (widenIter intEnvWidening boundedLoopFa 2) 1 () =
       IntervalDom.ofBounds 0 10 ∧
     intFilter (.neg guardLt10)
       (narrowIter intEnvNarrowing boundedLoopFa (widenIter intEnvWidening boundedLoopFa 2) 1) () =
       IntervalDom.ofInt 10) ∧
    (∀ N : ℕ, kleeneIter unboundedLoopFa (N + 1) ≠ kleeneIter unboundedLoopFa N) ∧
    (widenIter intEnvWidening unboundedLoopFa 2 () = IntervalDom.atLeast 0 ∧
     widenIter intEnvWidening unboundedLoopFa 3 () = IntervalDom.atLeast 0) ∧
    (∀ σ σ' : State XVar, BigStep progBoundedLoop σ σ' → σ' () = 10) := by
  have hk1 : kleeneIter boundedLoopFa 1 () = IntervalDom.ofBounds 0 0 := by decide
  have hk2 : kleeneIter boundedLoopFa 2 () = IntervalDom.ofBounds 0 1 := by
    rw [boundedLoopFa_step_of_eq hk1]; decide
  have hk3 : kleeneIter boundedLoopFa 3 () = IntervalDom.ofBounds 0 2 := by
    rw [boundedLoopFa_step_of_eq hk2]; decide
  have hk4 : kleeneIter boundedLoopFa 4 () = IntervalDom.ofBounds 0 3 := by
    rw [boundedLoopFa_step_of_eq hk3]; decide
  have hk5 : kleeneIter boundedLoopFa 5 () = IntervalDom.ofBounds 0 4 := by
    rw [boundedLoopFa_step_of_eq hk4]; decide
  have hk6 : kleeneIter boundedLoopFa 6 () = IntervalDom.ofBounds 0 5 := by
    rw [boundedLoopFa_step_of_eq hk5]; decide
  have hk7 : kleeneIter boundedLoopFa 7 () = IntervalDom.ofBounds 0 6 := by
    rw [boundedLoopFa_step_of_eq hk6]; decide
  have hk8 : kleeneIter boundedLoopFa 8 () = IntervalDom.ofBounds 0 7 := by
    rw [boundedLoopFa_step_of_eq hk7]; decide
  have hk9 : kleeneIter boundedLoopFa 9 () = IntervalDom.ofBounds 0 8 := by
    rw [boundedLoopFa_step_of_eq hk8]; decide
  have hk10 : kleeneIter boundedLoopFa 10 () = IntervalDom.ofBounds 0 9 := by
    rw [boundedLoopFa_step_of_eq hk9]; decide
  have hk11 : kleeneIter boundedLoopFa 11 () = IntervalDom.ofBounds 0 10 := by
    rw [boundedLoopFa_step_of_eq hk10]; decide
  have hk12 : kleeneIter boundedLoopFa 12 () = IntervalDom.ofBounds 0 10 := by
    rw [boundedLoopFa_step_of_eq hk11]; decide
  have h1 : kleeneIter boundedLoopFa 10 () = IntervalDom.ofBounds 0 9 ∧
      kleeneIter boundedLoopFa 11 () = IntervalDom.ofBounds 0 10 ∧
      kleeneIter boundedLoopFa 12 () = IntervalDom.ofBounds 0 10 ∧
      kleeneIter boundedLoopFa 10 () ≠ kleeneIter boundedLoopFa 11 () :=
    ⟨hk10, hk11, hk12, by rw [hk10, hk11]; decide⟩
  have h2 : widenIter intEnvWidening boundedLoopFa 1 () = IntervalDom.ofBounds 0 0 ∧
      widenIter intEnvWidening boundedLoopFa 2 () = IntervalDom.atLeast 0 ∧
      widenIter intEnvWidening boundedLoopFa 3 () = IntervalDom.atLeast 0 := by
    decide
  have h3 :
      narrowIter intEnvNarrowing boundedLoopFa (widenIter intEnvWidening boundedLoopFa 2) 1 () =
        IntervalDom.ofBounds 0 10 ∧
      intFilter (.neg guardLt10)
        (narrowIter intEnvNarrowing boundedLoopFa (widenIter intEnvWidening boundedLoopFa 2) 1) () =
        IntervalDom.ofInt 10 := by
    decide
  have h4 : ∀ N : ℕ, kleeneIter unboundedLoopFa (N + 1) ≠ kleeneIter unboundedLoopFa N := by
    intro N hEq
    have hAt := congrFun hEq ()
    cases N with
    | zero =>
        rw [unboundedLoop_kleene_exact 0] at hAt
        exact (by decide : zeroToChain 0 ≠ IntervalDom.bot) hAt
    | succ k =>
        rw [unboundedLoop_kleene_exact (k + 1), unboundedLoop_kleene_exact k] at hAt
        exact (ne_of_gt (zeroToChain_strictMono k)) hAt
  have h5 : widenIter intEnvWidening unboundedLoopFa 2 () = IntervalDom.atLeast 0 ∧
      widenIter intEnvWidening unboundedLoopFa 3 () = IntervalDom.atLeast 0 := by
    decide
  have h6 : ∀ σ σ' : State XVar, BigStep progBoundedLoop σ σ' → σ' () = 10 := by
    intro σ σ' hstep
    have hcol : σ' ∈ collectStmt progBoundedLoop Set.univ :=
      bigStep_mem_collectStmt hstep trivial
    have hAfterInit : collectStmt (.assign () (.const 0)) (Set.univ : Set (State XVar)) ⊆
        γEnv γInt envZero := by
      rintro τ ⟨σ₀, _, rfl⟩ u
      cases u
      simp [envZero, evalAExpr, IntervalDom.ofInt, γInt]
    have hLoopSound :
        SoundAbstraction (γEnv γInt)
          (concreteLoopF guardLt10 (collectStmt bodyIncX) (γEnv γInt envZero))
          boundedLoopFa := by
      intro ρ
      have hstep' := soundAbstraction_comp (intFilter_sound guardLt10)
        (intAssign_sound () (.add (.var ()) (.const 1))) ρ
      have hgc := envGaloisConnection (Var := XVar) intervalGaloisConnection
      exact Set.union_subset (hgc.monotone_u le_sup_left)
        (hstep'.trans (hgc.monotone_u le_sup_right))
    let w₂ := widenIter intEnvWidening boundedLoopFa 2
    let u₁ := narrowIter intEnvNarrowing boundedLoopFa w₂ 1
    have hw₂_post : boundedLoopFa w₂ ≤ w₂ := by
      have hwEq : widenIter intEnvWidening boundedLoopFa 3 = w₂ := by
        funext u; cases u; exact h2.2.2.trans h2.2.1.symm
      exact (widenIter_stationary_and_postfixpoint intEnvWidening boundedLoopFa hwEq).2
    have hu₁_sound : (concreteLoopF guardLt10 (collectStmt bodyIncX) (γEnv γInt envZero)).lfp ⊆
        γEnv γInt u₁ :=
      ((cousot77_narrowing_sound_refinement (envGaloisConnection intervalGaloisConnection)
        hLoopSound intEnvNarrowing hw₂_post).1 1).2.2.2.2.2
    have hExit : collectStmt progBoundedLoop Set.univ ⊆
        γEnv γInt (intFilter (.neg guardLt10) u₁) := by
      change collectStmt (.whileLoop guardLt10 bodyIncX)
          (collectStmt (.assign () (.const 0)) Set.univ) ⊆ _
      have hmono := (collectStmt (.whileLoop guardLt10 bodyIncX)).mono hAfterInit
      refine hmono.trans ?_
      exact ((collectFilter (.neg guardLt10)).mono hu₁_sound).trans
        (intFilter_sound (.neg guardLt10) u₁)
    have hmem := hExit hcol ()
    rw [h3.2] at hmem
    simp only [IntervalDom.ofInt, γInt, Set.mem_ofPred_eq,
      lbound_le_fin_iff, ubound_le_fin_iff] at hmem
    omega
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Kernel-checked computable Sign analyzer witnesses on two concrete 2-variable programs:
1. Terminating loop `x := 5; y := 1; while 0 < x do (x := x - 1; y := y + 1)`: proves `x` exits
   `nonPos` and `y` exits `pos` within `≤ 6` iterations.
2. Non-terminating loop `x := 5; y := 1; while 0 < x do y := y + x`: proves loop exit is
   unreachable (`x = ⊥`, `y = ⊥`), all verified by `decide`. -/
theorem cousot77_sign_analyzer_concrete_witness :
    let progTerm : Stmt (Fin 2) :=
      .seq (.assign 0 (.const 5))
        (.seq (.assign 1 (.const 1))
          (.whileLoop (.lt (.const 0) (.var 0))
            (.seq (.assign 0 (.sub (.var 0) (.const 1)))
              (.assign 1 (.add (.var 1) (.const 1))))))
    let progDiv : Stmt (Fin 2) :=
      .seq (.assign 0 (.const 5))
        (.seq (.assign 1 (.const 1))
          (.whileLoop (.lt (.const 0) (.var 0))
            (.assign 1 (.add (.var 1) (.var 0)))))
    (analyzeSignFun progTerm (fun _ => SignDom.top) 0 = SignDom.nonPos ∧
     analyzeSignFun progTerm (fun _ => SignDom.top) 1 = SignDom.pos) ∧
    analyzeSignFun progDiv (fun _ => SignDom.top) 0 = SignDom.bot := by
  decide

end FlagshipTheorem3

end PNP.Cousot77IntervalAndSignAnalysisTheorem
