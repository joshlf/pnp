/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.APC2HigherApproxCounting
import PNP.BoundedArithHierarchyConservativity

/-!
# Relativized `APC₂(α)` Calculus, Soundness, and `S¹₂(α)` Embedding (`PNP.RelativizedAPC2Core`)

This module mechanizes Emil Jeřábek's relativized higher approximate counting bounded arithmetic
`APC₂(α) = S¹₂(α) + OPEN(PV(Σ₁ᵇ(α)))-PIND + dWPHP(PV(Σ₁ᵇ(α)))` (*APAL* 2004/2007/2009; *J. Symbolic
Logic* 2007):

1. Relativized oracle algebra `OracleRelPV1Func lvl k` (`PV(Σ₁ᵇ(α))` at level `1`), terms
   `RelAPC2Term`, bounded formulas `RelAPC2Form`, quantifier-free predicate `isRelOpen2`, and
   decidable satisfaction `RelSat2 α ρ φ`.
2. Non-logical axiom schema `RelAPC2Ax` (lifted `RelBasicAx`, `ArithBasicAx`, `dWPHP(PV(Σ₁ᵇ(α)))`,
   `Σ₁ᵇ(α)`-oracle specification `relSigmaSpecForm`, `LRN`/composition/conditional equations) and
   sequent calculus `RelAPC2Proof`, with standard-model soundness `relAPC2_sound`.
3. Embedding `s12Alpha_to_relAPC2` from `S12AlphaProof` into `RelAPC2Proof`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RelativizedAPC2Core

open PNP.PV1BoundedArithmetic
open PNP.KPTStudentTeacherAndT12PLS
open PNP.BussS12Witnessing
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithmeticCollapseWitnessing
open PNP.BoundedArithHierarchyCore
open PNP.BoundedArithHierarchyWitnessing
open PNP.BoundedArithHierarchyPLSWitnessing
open PNP.BoundedArithHierarchyConservativity
open PNP.RelativizedBoundedArithmetic
open PNP.TFNPBoundedArithLattice
open PNP.WeakPigeonholeTFNPSubclasses
open PNP.APC1ApproxCounting
open PNP.APC1RandomizedComplexity
open PNP.APC1WitnessingCore
open PNP.APC1WitnessingAndPPLS
open PNP.APC2HigherApproxCounting

/-! ### Section 3A: Relativized `PV(Σ₁ᵇ(α))` Algebra & `RelAPC2Proof` Calculus -/

/-- Relativized level-`lvl` polynomial-time oracle function algebra `OracleRelPV1Func lvl k`
(`PV(Σᵖ_{lvl}(α))`): embeds every `RelPV1Func` (`PV₁(α)`), closed under composition, `LRN`,
and bounded existential `Σ₁ᵇ` oracle gates `sigmaOracle`. -/
inductive OracleRelPV1Func : Nat → Nat → Type
  | ofRelPV1 {lvl k : Nat} (f : RelPV1Func k) : OracleRelPV1Func lvl k
  | comp {lvl m k : Nat} (g : OracleRelPV1Func lvl m)
      (hs : Fin m → OracleRelPV1Func lvl k) : OracleRelPV1Func lvl k
  | lrn {lvl k : Nat} (base : OracleRelPV1Func lvl k)
      (step0 step1 : OracleRelPV1Func lvl (k + 2))
      (bound : OracleRelPV1Func lvl (k + 1)) : OracleRelPV1Func lvl (k + 1)
  | sigmaOracle {lvl k : Nat} (bound : OracleRelPV1Func (lvl + 1) k)
      (pred : OracleRelPV1Func lvl (k + 1)) : OracleRelPV1Func (lvl + 1) k

/-- Relativized standard-model evaluation `evalORPV1 α f xs` of `OracleRelPV1Func lvl k`. -/
def evalORPV1 (α : Oracle) : ∀ {lvl k : Nat}, OracleRelPV1Func lvl k → (Fin k → Nat) → Nat
  | _, _, .ofRelPV1 f, xs => evalRelPV1 α f xs
  | _, _, .comp g hs, xs => evalORPV1 α g (fun j => evalORPV1 α (hs j) xs)
  | _, _, .lrn base step0 step1 bound, xs =>
      let rest := tailEnv xs
      evalLRN
        (evalORPV1 α base rest)
        (fun cur prev => evalORPV1 α step0 (consEnv cur (consEnv prev rest)))
        (fun cur prev => evalORPV1 α step1 (consEnv cur (consEnv prev rest)))
        (fun cur => evalORPV1 α bound (consEnv cur rest))
        (xs 0)
  | _, _, .sigmaOracle bound pred, xs =>
      if (List.range (evalORPV1 α bound xs + 1)).any
          (fun w => decide (evalORPV1 α pred (consEnv w xs) ≠ 0))
      then 1 else 0

/-- Exact `sigmaOracle` equivalence for `OracleRelPV1Func` relative to oracle `α`. -/
theorem evalORPV1_sigmaOracle_iff (α : Oracle) {lvl k : Nat}
    (bound : OracleRelPV1Func (lvl + 1) k) (pred : OracleRelPV1Func lvl (k + 1))
    (xs : Fin k → Nat) :
    evalORPV1 α (.sigmaOracle bound pred) xs ≠ 0 ↔
      ∃ w : Nat, w ≤ evalORPV1 α bound xs ∧ evalORPV1 α pred (consEnv w xs) ≠ 0 := by
  simp only [evalORPV1]
  split
  · rename_i h
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
    rcases h with ⟨w, hw, hne⟩
    exact ⟨fun _ => ⟨w, by omega, hne⟩, fun _ => Nat.one_ne_zero⟩
  · rename_i h
    constructor
    · intro h0; exact False.elim (h0 rfl)
    · rintro ⟨w, hw, hne⟩
      exact False.elim (h (List.any_eq_true.mpr
        ⟨w, List.mem_range.mpr (by omega), decide_eq_true hne⟩))

/-- `RelAPC2Term ctx`: bounded arithmetic terms over `OracleRelPV1Func 1` (`PV(Σ₁ᵇ(α))`). -/
inductive RelAPC2Term (ctx : Nat) : Type
  | var (i : Fin ctx) : RelAPC2Term ctx
  | app {k : Nat} (f : OracleRelPV1Func 1 k) (args : Fin k → RelAPC2Term ctx) : RelAPC2Term ctx

/-- Relativized evaluation of `RelAPC2Term`. -/
def evalRelAPC2Term (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) : RelAPC2Term ctx → Nat
  | .var i => ρ i
  | .app f args => evalORPV1 α f (fun j => evalRelAPC2Term α ρ (args j))

/-- Variable renaming on `RelAPC2Term`. -/
def RelAPC2Term.rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) : RelAPC2Term c₁ → RelAPC2Term c₂
  | .var i => .var (r i)
  | .app f args => .app f (fun j => (args j).rename r)

/-- Evaluation of renamed `RelAPC2Term`. -/
theorem evalRelAPC2Term_rename (α : Oracle) {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (ρ : Fin c₂ → Nat) :
    ∀ t : RelAPC2Term c₁, evalRelAPC2Term α ρ (t.rename r) =
      evalRelAPC2Term α (fun i => ρ (r i)) t
  | .var _ => rfl
  | .app _ _ => by
      simp only [RelAPC2Term.rename, evalRelAPC2Term]
      congr 1; funext j; exact evalRelAPC2Term_rename α r ρ _

/-- Simultaneous substitution on `RelAPC2Term`. -/
def RelAPC2Term.subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂) :
    RelAPC2Term c₁ → RelAPC2Term c₂
  | .var i => σ i
  | .app f args => .app f (fun j => (args j).subst σ)

/-- Evaluation of substituted `RelAPC2Term`. -/
theorem evalRelAPC2Term_subst (α : Oracle) {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂)
    (ρ : Fin c₂ → Nat) :
    ∀ t : RelAPC2Term c₁, evalRelAPC2Term α ρ (t.subst σ) =
      evalRelAPC2Term α (fun i => evalRelAPC2Term α ρ (σ i)) t
  | .var _ => rfl
  | .app _ _ => by
      simp only [RelAPC2Term.subst, evalRelAPC2Term]
      congr 1; funext j; exact evalRelAPC2Term_subst α σ ρ _

/-- Embed any `RelPV1Term ctx` (`PV₁(α)`) into `RelAPC2Term ctx` (`PV(Σ₁ᵇ(α))`). -/
def RelAPC2Term.ofRelPV1 {ctx : Nat} : RelPV1Term ctx → RelAPC2Term ctx
  | .var i => .var i
  | .app f args => .app (.ofRelPV1 f) (fun j => RelAPC2Term.ofRelPV1 (args j))

/-- `RelAPC2Term.ofRelPV1` preserves standard-model evaluation across all oracles `α`. -/
theorem evalRelAPC2Term_ofRelPV1 (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ t : RelPV1Term ctx, evalRelAPC2Term α ρ (.ofRelPV1 t) = evalRelTerm α ρ t
  | .var _ => rfl
  | .app f args => by
      simp only [RelAPC2Term.ofRelPV1, evalRelAPC2Term, evalRelTerm, evalORPV1]
      congr 1; funext j; exact evalRelAPC2Term_ofRelPV1 α ρ (args j)

/-- `RelAPC2Term.ofRelPV1` commutes with renaming. -/
theorem ofRelPV1_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ t : RelPV1Term c₁, RelAPC2Term.ofRelPV1 (t.rename r) =
      (RelAPC2Term.ofRelPV1 t).rename r
  | .var _ => rfl
  | .app _ _ => by
      simp only [RelPV1Term.rename, RelAPC2Term.ofRelPV1, RelAPC2Term.rename]
      congr 1; funext j; exact ofRelPV1_rename r _

/-- `RelAPC2Term.ofRelPV1` commutes with substitution. -/
theorem ofRelPV1_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) :
    ∀ t : RelPV1Term c₁, RelAPC2Term.ofRelPV1 (t.subst σ) =
      (RelAPC2Term.ofRelPV1 t).subst (fun i => .ofRelPV1 (σ i))
  | .var _ => rfl
  | .app _ _ => by
      simp only [RelPV1Term.subst, RelAPC2Term.ofRelPV1, RelAPC2Term.subst]
      congr 1; funext j; exact ofRelPV1_subst σ _

private theorem ofRelPV1_var {ctx : Nat} :
    (fun i : Fin ctx => RelAPC2Term.ofRelPV1 (.var i)) = RelAPC2Term.var := rfl

/-- Constant `0` term in `RelAPC2Term`. -/
def relZeroTerm2 {ctx : Nat} : RelAPC2Term ctx := .ofRelPV1 relZeroTerm

/-- Constant `1` term in `RelAPC2Term`. -/
def relOneTerm2 {ctx : Nat} : RelAPC2Term ctx := .ofRelPV1 relOneTerm

/-- Doubling term `2t` in `RelAPC2Term`. -/
def relS0Term2 {ctx : Nat} (t : RelAPC2Term ctx) : RelAPC2Term ctx :=
  .app (.ofRelPV1 .s0) (fun _ => t)

/-- `bitLen` term in `RelAPC2Term`. -/
def relBitLenTerm2 {ctx : Nat} (t : RelAPC2Term ctx) : RelAPC2Term ctx :=
  .app (.ofRelPV1 (liftPureToRel bitLenFunc)) (fun _ => t)

/-- Addition term in `RelAPC2Term`. -/
def relAddTerm2 {ctx : Nat} (a b : RelAPC2Term ctx) : RelAPC2Term ctx :=
  .app (.ofRelPV1 (liftPureToRel BoundedArithmeticCollapseCore.addFunc)) (vec2 a b)

/-- Halving-power term `halvePow(t, d) = 2^(|t| - |d|)` in `RelAPC2Term`. -/
def relHalvePowTerm2 {ctx : Nat} (t d : RelAPC2Term ctx) : RelAPC2Term ctx :=
  .app (.ofRelPV1 (liftPureToRel BoundedArithmeticCollapseCore.halvePowFunc)) (vec2 t d)

/-- Relativized `APC₂` bounded formulas over `RelAPC2Term` (`PV(Σ₁ᵇ(α))`). -/
inductive RelAPC2Form : Nat → Type
  | bot {ctx : Nat} : RelAPC2Form ctx
  | top {ctx : Nat} : RelAPC2Form ctx
  | eq {ctx : Nat} (t₁ t₂ : RelAPC2Term ctx) : RelAPC2Form ctx
  | le {ctx : Nat} (t₁ t₂ : RelAPC2Term ctx) : RelAPC2Form ctx
  | neg {ctx : Nat} (φ : RelAPC2Form ctx) : RelAPC2Form ctx
  | conj {ctx : Nat} (φ ψ : RelAPC2Form ctx) : RelAPC2Form ctx
  | disj {ctx : Nat} (φ ψ : RelAPC2Form ctx) : RelAPC2Form ctx
  | impl {ctx : Nat} (φ ψ : RelAPC2Form ctx) : RelAPC2Form ctx
  | exB {ctx : Nat} (t : RelAPC2Term ctx) (φ : RelAPC2Form (ctx + 1)) : RelAPC2Form ctx
  | allB {ctx : Nat} (t : RelAPC2Term ctx) (φ : RelAPC2Form (ctx + 1)) : RelAPC2Form ctx
  | exSharp {ctx : Nat} (t : RelAPC2Term ctx) (φ : RelAPC2Form (ctx + 1)) : RelAPC2Form ctx
  | allSharp {ctx : Nat} (t : RelAPC2Term ctx) (φ : RelAPC2Form (ctx + 1)) : RelAPC2Form ctx

/-- Quantifier-free (`OPEN(PV(Σ₁ᵇ(α)))`) test on `RelAPC2Form`. -/
def isRelOpen2 : ∀ {ctx : Nat}, RelAPC2Form ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => isRelOpen2 φ
  | _, .conj φ ψ | _, .disj φ ψ | _, .impl φ ψ => isRelOpen2 φ && isRelOpen2 ψ
  | _, .exB _ _ | _, .allB _ _ | _, .exSharp _ _ | _, .allSharp _ _ => false

/-- Variable renaming on `RelAPC2Form`. -/
def RelAPC2Form.rename : ∀ {c₁ c₂ : Nat}, (Fin c₁ → Fin c₂) → RelAPC2Form c₁ → RelAPC2Form c₂
  | _, _, _, .bot => .bot
  | _, _, _, .top => .top
  | _, _, r, .eq t₁ t₂ => .eq (t₁.rename r) (t₂.rename r)
  | _, _, r, .le t₁ t₂ => .le (t₁.rename r) (t₂.rename r)
  | _, _, r, .neg φ => .neg (φ.rename r)
  | _, _, r, .conj φ ψ => .conj (φ.rename r) (ψ.rename r)
  | _, _, r, .disj φ ψ => .disj (φ.rename r) (ψ.rename r)
  | _, _, r, .impl φ ψ => .impl (φ.rename r) (ψ.rename r)
  | _, _, r, .exB t φ => .exB (t.rename r) (φ.rename (liftRen r))
  | _, _, r, .allB t φ => .allB (t.rename r) (φ.rename (liftRen r))
  | _, _, r, .exSharp t φ => .exSharp (t.rename r) (φ.rename (liftRen r))
  | _, _, r, .allSharp t φ => .allSharp (t.rename r) (φ.rename (liftRen r))

/-- Lift substitution `Fin c₁ → RelAPC2Term c₂` under a binder. -/
def liftRelSubst2 {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂) : Fin (c₁ + 1) → RelAPC2Term (c₂ + 1) :=
  Fin.cases (.var 0) (fun i => (σ i).rename Fin.succ)

/-- Substitution on `RelAPC2Form`. -/
def RelAPC2Form.subst : ∀ {c₁ c₂ : Nat},
    (Fin c₁ → RelAPC2Term c₂) → RelAPC2Form c₁ → RelAPC2Form c₂
  | _, _, _, .bot => .bot
  | _, _, _, .top => .top
  | _, _, σ, .eq t₁ t₂ => .eq (t₁.subst σ) (t₂.subst σ)
  | _, _, σ, .le t₁ t₂ => .le (t₁.subst σ) (t₂.subst σ)
  | _, _, σ, .neg φ => .neg (φ.subst σ)
  | _, _, σ, .conj φ ψ => .conj (φ.subst σ) (ψ.subst σ)
  | _, _, σ, .disj φ ψ => .disj (φ.subst σ) (ψ.subst σ)
  | _, _, σ, .impl φ ψ => .impl (φ.subst σ) (ψ.subst σ)
  | _, _, σ, .exB t φ => .exB (t.subst σ) (φ.subst (liftRelSubst2 σ))
  | _, _, σ, .allB t φ => .allB (t.subst σ) (φ.subst (liftRelSubst2 σ))
  | _, _, σ, .exSharp t φ => .exSharp (t.subst σ) (φ.subst (liftRelSubst2 σ))
  | _, _, σ, .allSharp t φ => .allSharp (t.subst σ) (φ.subst (liftRelSubst2 σ))

/-- Single-variable substitution for variable `0` in `RelAPC2Form`. -/
def relSubstOne2 {ctx : Nat} (u : RelAPC2Term ctx) : Fin (ctx + 1) → RelAPC2Term ctx :=
  Fin.cases u RelAPC2Term.var

/-- In-place replacement of variable `0` for `PIND` in `RelAPC2Form`. -/
def relSubstZeroInPlace2 {ctx : Nat} (u : RelAPC2Term (ctx + 1)) :
    Fin (ctx + 1) → RelAPC2Term (ctx + 1) :=
  Fin.cases u (fun i => .var i.succ)

/-- Relativized standard-model satisfaction `RelSat2 α ρ φ`. -/
def RelSat2 (α : Oracle) : ∀ {ctx : Nat}, (Fin ctx → Nat) → RelAPC2Form ctx → Prop
  | _, _, .bot => False
  | _, _, .top => True
  | _, ρ, .eq t₁ t₂ => evalRelAPC2Term α ρ t₁ = evalRelAPC2Term α ρ t₂
  | _, ρ, .le t₁ t₂ => evalRelAPC2Term α ρ t₁ ≤ evalRelAPC2Term α ρ t₂
  | _, ρ, .neg φ => ¬ RelSat2 α ρ φ
  | _, ρ, .conj φ ψ => RelSat2 α ρ φ ∧ RelSat2 α ρ ψ
  | _, ρ, .disj φ ψ => RelSat2 α ρ φ ∨ RelSat2 α ρ ψ
  | _, ρ, .impl φ ψ => RelSat2 α ρ φ → RelSat2 α ρ ψ
  | _, ρ, .exB t φ => ∃ y, y ≤ evalRelAPC2Term α ρ t ∧ RelSat2 α (consEnv y ρ) φ
  | _, ρ, .allB t φ => ∀ y, y ≤ evalRelAPC2Term α ρ t → RelSat2 α (consEnv y ρ) φ
  | _, ρ, .exSharp t φ => ∃ y, y ≤ bitLen (evalRelAPC2Term α ρ t) ∧ RelSat2 α (consEnv y ρ) φ
  | _, ρ, .allSharp t φ => ∀ y, y ≤ bitLen (evalRelAPC2Term α ρ t) → RelSat2 α (consEnv y ρ) φ

/-- Choice-free decidability of `RelSat2 α ρ φ`. -/
def decRelSat2 (α : Oracle) : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : RelAPC2Form ctx),
    Decidable (RelSat2 α ρ φ)
  | _, _, .bot => isFalse id
  | _, _, .top => isTrue trivial
  | _, ρ, .eq t₁ t₂ => inferInstanceAs (Decidable (evalRelAPC2Term α ρ t₁ = evalRelAPC2Term α ρ t₂))
  | _, ρ, .le t₁ t₂ => inferInstanceAs (Decidable (evalRelAPC2Term α ρ t₁ ≤ evalRelAPC2Term α ρ t₂))
  | _, ρ, .neg φ => @instDecidableNot _ (decRelSat2 α ρ φ)
  | _, ρ, .conj φ ψ => @instDecidableAnd _ _ (decRelSat2 α ρ φ) (decRelSat2 α ρ ψ)
  | _, ρ, .disj φ ψ => @instDecidableOr _ _ (decRelSat2 α ρ φ) (decRelSat2 α ρ ψ)
  | _, ρ, .impl φ ψ =>
      haveI := decRelSat2 α ρ φ
      haveI := decRelSat2 α ρ ψ
      inferInstanceAs (Decidable (RelSat2 α ρ φ → RelSat2 α ρ ψ))
  | _, ρ, .exB t φ =>
      haveI : DecidablePred (fun y => RelSat2 α (consEnv y ρ) φ) :=
        fun y => decRelSat2 α (consEnv y ρ) φ
      inferInstanceAs (Decidable (∃ y, y ≤ evalRelAPC2Term α ρ t ∧ RelSat2 α (consEnv y ρ) φ))
  | _, ρ, .allB t φ =>
      @Nat.decidableBallLE (evalRelAPC2Term α ρ t) (fun y _ => RelSat2 α (consEnv y ρ) φ)
        (fun y _ => decRelSat2 α (consEnv y ρ) φ)
  | _, ρ, .exSharp t φ =>
      haveI : DecidablePred (fun y => RelSat2 α (consEnv y ρ) φ) :=
        fun y => decRelSat2 α (consEnv y ρ) φ
      inferInstanceAs
        (Decidable (∃ y, y ≤ bitLen (evalRelAPC2Term α ρ t) ∧ RelSat2 α (consEnv y ρ) φ))
  | _, ρ, .allSharp t φ =>
      @Nat.decidableBallLE (bitLen (evalRelAPC2Term α ρ t))
        (fun y _ => RelSat2 α (consEnv y ρ) φ) (fun y _ => decRelSat2 α (consEnv y ρ) φ)

/-- `RelSat2` commutes with renaming. -/
theorem relSat2_rename (α : Oracle) :
    ∀ {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (ρ : Fin c₂ → Nat) (φ : RelAPC2Form c₁),
      RelSat2 α ρ (φ.rename r) ↔ RelSat2 α (fun i => ρ (r i)) φ
  | _, _, _, _, .bot | _, _, _, _, .top => Iff.rfl
  | _, _, r, ρ, .eq t₁ t₂ => by simp only [RelAPC2Form.rename, RelSat2, evalRelAPC2Term_rename]
  | _, _, r, ρ, .le t₁ t₂ => by simp only [RelAPC2Form.rename, RelSat2, evalRelAPC2Term_rename]
  | _, _, r, ρ, .neg φ => not_congr (relSat2_rename α r ρ φ)
  | _, _, r, ρ, .conj φ ψ => and_congr (relSat2_rename α r ρ φ) (relSat2_rename α r ρ ψ)
  | _, _, r, ρ, .disj φ ψ => or_congr (relSat2_rename α r ρ φ) (relSat2_rename α r ρ ψ)
  | _, _, r, ρ, .impl φ ψ => imp_congr (relSat2_rename α r ρ φ) (relSat2_rename α r ρ ψ)
  | _, _, r, ρ, .exB t φ => by
      simp only [RelAPC2Form.rename, RelSat2, evalRelAPC2Term_rename]
      exact exists_congr fun y => and_congr Iff.rfl (by
        have hr := relSat2_rename α (liftRen r) (consEnv y ρ) φ
        have henv : (fun i => consEnv y ρ (liftRen r i)) = consEnv y (fun i => ρ (r i)) := by
          funext i; cases i using Fin.cases <;> rfl
        rwa [henv] at hr)
  | _, _, r, ρ, .allB t φ => by
      simp only [RelAPC2Form.rename, RelSat2, evalRelAPC2Term_rename]
      exact forall_congr' fun y => imp_congr Iff.rfl (by
        have hr := relSat2_rename α (liftRen r) (consEnv y ρ) φ
        have henv : (fun i => consEnv y ρ (liftRen r i)) = consEnv y (fun i => ρ (r i)) := by
          funext i; cases i using Fin.cases <;> rfl
        rwa [henv] at hr)
  | _, _, r, ρ, .exSharp t φ => by
      simp only [RelAPC2Form.rename, RelSat2, evalRelAPC2Term_rename]
      exact exists_congr fun y => and_congr Iff.rfl (by
        have hr := relSat2_rename α (liftRen r) (consEnv y ρ) φ
        have henv : (fun i => consEnv y ρ (liftRen r i)) = consEnv y (fun i => ρ (r i)) := by
          funext i; cases i using Fin.cases <;> rfl
        rwa [henv] at hr)
  | _, _, r, ρ, .allSharp t φ => by
      simp only [RelAPC2Form.rename, RelSat2, evalRelAPC2Term_rename]
      exact forall_congr' fun y => imp_congr Iff.rfl (by
        have hr := relSat2_rename α (liftRen r) (consEnv y ρ) φ
        have henv : (fun i => consEnv y ρ (liftRen r i)) = consEnv y (fun i => ρ (r i)) := by
          funext i; cases i using Fin.cases <;> rfl
        rwa [henv] at hr)

/-- `RelSat2` commutes with substitution. -/
theorem relSat2_subst (α : Oracle) :
    ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → RelAPC2Term c₂) (ρ : Fin c₂ → Nat) (φ : RelAPC2Form c₁),
      RelSat2 α ρ (φ.subst σ) ↔ RelSat2 α (fun i => evalRelAPC2Term α ρ (σ i)) φ
  | _, _, _, _, .bot | _, _, _, _, .top => Iff.rfl
  | _, _, σ, ρ, .eq t₁ t₂ => by simp only [RelAPC2Form.subst, RelSat2, evalRelAPC2Term_subst]
  | _, _, σ, ρ, .le t₁ t₂ => by simp only [RelAPC2Form.subst, RelSat2, evalRelAPC2Term_subst]
  | _, _, σ, ρ, .neg φ => not_congr (relSat2_subst α σ ρ φ)
  | _, _, σ, ρ, .conj φ ψ => and_congr (relSat2_subst α σ ρ φ) (relSat2_subst α σ ρ ψ)
  | _, _, σ, ρ, .disj φ ψ => or_congr (relSat2_subst α σ ρ φ) (relSat2_subst α σ ρ ψ)
  | _, _, σ, ρ, .impl φ ψ => imp_congr (relSat2_subst α σ ρ φ) (relSat2_subst α σ ρ ψ)
  | _, _, σ, ρ, .exB t φ => by
      simp only [RelAPC2Form.subst, RelSat2, evalRelAPC2Term_subst]
      exact exists_congr fun y => and_congr Iff.rfl (by
        have hs := relSat2_subst α (liftRelSubst2 σ) (consEnv y ρ) φ
        have henv : (fun i => evalRelAPC2Term α (consEnv y ρ) (liftRelSubst2 σ i)) =
            consEnv y (fun i => evalRelAPC2Term α ρ (σ i)) := by
          funext i; cases i using Fin.cases with
          | zero => rfl
          | succ j => simp only [liftRelSubst2, Fin.cases_succ, evalRelAPC2Term_rename]; rfl
        rwa [henv] at hs)
  | _, _, σ, ρ, .allB t φ => by
      simp only [RelAPC2Form.subst, RelSat2, evalRelAPC2Term_subst]
      exact forall_congr' fun y => imp_congr Iff.rfl (by
        have hs := relSat2_subst α (liftRelSubst2 σ) (consEnv y ρ) φ
        have henv : (fun i => evalRelAPC2Term α (consEnv y ρ) (liftRelSubst2 σ i)) =
            consEnv y (fun i => evalRelAPC2Term α ρ (σ i)) := by
          funext i; cases i using Fin.cases with
          | zero => rfl
          | succ j => simp only [liftRelSubst2, Fin.cases_succ, evalRelAPC2Term_rename]; rfl
        rwa [henv] at hs)
  | _, _, σ, ρ, .exSharp t φ => by
      simp only [RelAPC2Form.subst, RelSat2, evalRelAPC2Term_subst]
      exact exists_congr fun y => and_congr Iff.rfl (by
        have hs := relSat2_subst α (liftRelSubst2 σ) (consEnv y ρ) φ
        have henv : (fun i => evalRelAPC2Term α (consEnv y ρ) (liftRelSubst2 σ i)) =
            consEnv y (fun i => evalRelAPC2Term α ρ (σ i)) := by
          funext i; cases i using Fin.cases with
          | zero => rfl
          | succ j => simp only [liftRelSubst2, Fin.cases_succ, evalRelAPC2Term_rename]; rfl
        rwa [henv] at hs)
  | _, _, σ, ρ, .allSharp t φ => by
      simp only [RelAPC2Form.subst, RelSat2, evalRelAPC2Term_subst]
      exact forall_congr' fun y => imp_congr Iff.rfl (by
        have hs := relSat2_subst α (liftRelSubst2 σ) (consEnv y ρ) φ
        have henv : (fun i => evalRelAPC2Term α (consEnv y ρ) (liftRelSubst2 σ i)) =
            consEnv y (fun i => evalRelAPC2Term α ρ (σ i)) := by
          funext i; cases i using Fin.cases with
          | zero => rfl
          | succ j => simp only [liftRelSubst2, Fin.cases_succ, evalRelAPC2Term_rename]; rfl
        rwa [henv] at hs)

/-- Embed `RelBussForm` into `RelAPC2Form`. -/
def RelAPC2Form.ofRelBuss : ∀ {ctx : Nat}, RelBussForm ctx → RelAPC2Form ctx
  | _, .bot => .bot
  | _, .top => .top
  | _, .eq t₁ t₂ => .eq (.ofRelPV1 t₁) (.ofRelPV1 t₂)
  | _, .le t₁ t₂ => .le (.ofRelPV1 t₁) (.ofRelPV1 t₂)
  | _, .neg φ => .neg (.ofRelBuss φ)
  | _, .conj φ ψ => .conj (.ofRelBuss φ) (.ofRelBuss ψ)
  | _, .disj φ ψ => .disj (.ofRelBuss φ) (.ofRelBuss ψ)
  | _, .impl φ ψ => .impl (.ofRelBuss φ) (.ofRelBuss ψ)
  | _, .exB t φ => .exB (.ofRelPV1 t) (.ofRelBuss φ)
  | _, .allB t φ => .allB (.ofRelPV1 t) (.ofRelBuss φ)
  | _, .exSharp t φ => .exSharp (.ofRelPV1 t) (.ofRelBuss φ)
  | _, .allSharp t φ => .allSharp (.ofRelPV1 t) (.ofRelBuss φ)

/-- `RelAPC2Form.ofRelBuss` preserves standard-model satisfaction across all oracles `α`. -/
theorem relSat2_ofRelBuss_iff (α : Oracle) :
    ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : RelBussForm ctx),
      RelSat2 α ρ (.ofRelBuss φ) ↔ RelSat α ρ φ
  | _, _, .bot | _, _, .top => Iff.rfl
  | _, ρ, .eq t₁ t₂ => by simp only [RelAPC2Form.ofRelBuss, RelSat2, RelSat, evalRelAPC2Term_ofRelPV1]
  | _, ρ, .le t₁ t₂ => by simp only [RelAPC2Form.ofRelBuss, RelSat2, RelSat, evalRelAPC2Term_ofRelPV1]
  | _, ρ, .neg φ => not_congr (relSat2_ofRelBuss_iff α ρ φ)
  | _, ρ, .conj φ ψ => and_congr (relSat2_ofRelBuss_iff α ρ φ) (relSat2_ofRelBuss_iff α ρ ψ)
  | _, ρ, .disj φ ψ => or_congr (relSat2_ofRelBuss_iff α ρ φ) (relSat2_ofRelBuss_iff α ρ ψ)
  | _, ρ, .impl φ ψ => imp_congr (relSat2_ofRelBuss_iff α ρ φ) (relSat2_ofRelBuss_iff α ρ ψ)
  | _, ρ, .exB t φ => by
      simp only [RelAPC2Form.ofRelBuss, RelSat2, RelSat, evalRelAPC2Term_ofRelPV1]
      exact exists_congr fun y => and_congr Iff.rfl (relSat2_ofRelBuss_iff α (consEnv y ρ) φ)
  | _, ρ, .allB t φ => by
      simp only [RelAPC2Form.ofRelBuss, RelSat2, RelSat, evalRelAPC2Term_ofRelPV1]
      exact forall_congr' fun y => imp_congr Iff.rfl (relSat2_ofRelBuss_iff α (consEnv y ρ) φ)
  | _, ρ, .exSharp t φ => by
      simp only [RelAPC2Form.ofRelBuss, RelSat2, RelSat, evalRelAPC2Term_ofRelPV1]
      exact exists_congr fun y => and_congr Iff.rfl (relSat2_ofRelBuss_iff α (consEnv y ρ) φ)
  | _, ρ, .allSharp t φ => by
      simp only [RelAPC2Form.ofRelBuss, RelSat2, RelSat, evalRelAPC2Term_ofRelPV1]
      exact forall_congr' fun y => imp_congr Iff.rfl (relSat2_ofRelBuss_iff α (consEnv y ρ) φ)

/-- `RelAPC2Form.ofRelBuss` commutes with renaming. -/
theorem ofRelBuss_rename : ∀ {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : RelBussForm c₁),
    RelAPC2Form.ofRelBuss (φ.rename r) = (RelAPC2Form.ofRelBuss φ).rename r
  | _, _, _, .bot | _, _, _, .top => rfl
  | _, _, r, .eq _ _ | _, _, r, .le _ _ => by
      simp only [RelBussForm.rename, RelAPC2Form.ofRelBuss, RelAPC2Form.rename, ofRelPV1_rename]
  | _, _, r, .neg φ => congrArg RelAPC2Form.neg (ofRelBuss_rename r φ)
  | _, _, r, .conj φ ψ => congrArg₂ RelAPC2Form.conj (ofRelBuss_rename r φ) (ofRelBuss_rename r ψ)
  | _, _, r, .disj φ ψ => congrArg₂ RelAPC2Form.disj (ofRelBuss_rename r φ) (ofRelBuss_rename r ψ)
  | _, _, r, .impl φ ψ => congrArg₂ RelAPC2Form.impl (ofRelBuss_rename r φ) (ofRelBuss_rename r ψ)
  | _, _, r, .exB _ φ => by
      simp only [RelBussForm.rename, RelAPC2Form.ofRelBuss, RelAPC2Form.rename, ofRelPV1_rename,
        ofRelBuss_rename (liftRen r) φ]
  | _, _, r, .allB _ φ => by
      simp only [RelBussForm.rename, RelAPC2Form.ofRelBuss, RelAPC2Form.rename, ofRelPV1_rename,
        ofRelBuss_rename (liftRen r) φ]
  | _, _, r, .exSharp _ φ => by
      simp only [RelBussForm.rename, RelAPC2Form.ofRelBuss, RelAPC2Form.rename, ofRelPV1_rename,
        ofRelBuss_rename (liftRen r) φ]
  | _, _, r, .allSharp _ φ => by
      simp only [RelBussForm.rename, RelAPC2Form.ofRelBuss, RelAPC2Form.rename, ofRelPV1_rename,
        ofRelBuss_rename (liftRen r) φ]

/-- `RelAPC2Form.ofRelBuss` commutes with substitution. -/
theorem ofRelBuss_subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) (φ : RelBussForm c₁),
    RelAPC2Form.ofRelBuss (φ.subst σ) =
      (RelAPC2Form.ofRelBuss φ).subst (fun i => .ofRelPV1 (σ i))
  | _, _, _, .bot | _, _, _, .top => rfl
  | _, _, σ, .eq _ _ | _, _, σ, .le _ _ => by
      simp only [RelBussForm.subst, RelAPC2Form.ofRelBuss, RelAPC2Form.subst, ofRelPV1_subst]
  | _, _, σ, .neg φ => congrArg RelAPC2Form.neg (ofRelBuss_subst σ φ)
  | _, _, σ, .conj φ ψ => congrArg₂ RelAPC2Form.conj (ofRelBuss_subst σ φ) (ofRelBuss_subst σ ψ)
  | _, _, σ, .disj φ ψ => congrArg₂ RelAPC2Form.disj (ofRelBuss_subst σ φ) (ofRelBuss_subst σ ψ)
  | _, _, σ, .impl φ ψ => congrArg₂ RelAPC2Form.impl (ofRelBuss_subst σ φ) (ofRelBuss_subst σ ψ)
  | _, _, σ, .exB _ φ | _, _, σ, .allB _ φ
  | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ => by
      have hl : (fun i => RelAPC2Term.ofRelPV1 (liftRelSubst σ i)) =
          liftRelSubst2 (fun i => .ofRelPV1 (σ i)) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => simp only [liftRelSubst, liftRelSubst2, Fin.cases_succ, ofRelPV1_rename]
      simp only [RelBussForm.subst, RelAPC2Form.ofRelBuss, RelAPC2Form.subst, ofRelPV1_subst,
        ofRelBuss_subst (liftRelSubst σ) φ, hl]

/-- Strict inequality on `RelAPC2Term`. -/
abbrev relLtForm2 {ctx : Nat} (t₁ t₂ : RelAPC2Term ctx) : RelAPC2Form ctx :=
  .neg (.le t₂ t₁)

/-- Matrix of relativized `dWPHP(PV(Σ₁ᵇ(α)))`. -/
def relDwphp2Matrix {ctx : Nat} (a b : RelAPC2Term ctx) (f : RelAPC2Term (ctx + 1)) :
    RelAPC2Form (ctx + 1) :=
  .conj (relLtForm2 (.var 0) (b.rename Fin.succ))
    (.allB (a.rename Fin.succ)
      (.impl (relLtForm2 (.var 0) ((a.rename Fin.succ).rename Fin.succ))
        (.neg (.eq (f.rename (liftRen Fin.succ)) (.var (Fin.succ 0))))))

/-- Existential body of relativized `dWPHP(PV(Σ₁ᵇ(α)))`. -/
def relDwphp2Body {ctx : Nat} (a b : RelAPC2Term ctx) (f : RelAPC2Term (ctx + 1)) :
    RelAPC2Form ctx :=
  .exB b (relDwphp2Matrix a b f)

/-- Syntactic relativized `dWPHP(PV(Σ₁ᵇ(α)))` axiom: `a ≠ 0 → ∃ y < 2a, ∀ x < a, f(x) ≠ y`. -/
def relDwphp2Form {ctx : Nat} (a : RelAPC2Term ctx) (f : RelAPC2Term (ctx + 1)) : RelAPC2Form ctx :=
  .impl (.neg (.eq a relZeroTerm2)) (relDwphp2Body a (relS0Term2 a) f)

/-- Lift level of an `OracleRelPV1Func` by `+1`. -/
def OracleRelPV1Func.liftLvl : ∀ {lvl k : Nat}, OracleRelPV1Func lvl k → OracleRelPV1Func (lvl + 1) k
  | _, _, .ofRelPV1 f => .ofRelPV1 f
  | _, _, .comp g hs => .comp g.liftLvl (fun j => (hs j).liftLvl)
  | _, _, .lrn b s0 s1 bd => .lrn b.liftLvl s0.liftLvl s1.liftLvl bd.liftLvl
  | _, _, .sigmaOracle bd p => .sigmaOracle bd.liftLvl p.liftLvl

/-- Lifting `OracleRelPV1Func` level preserves standard-model evaluation. -/
theorem evalORPV1_liftLvl (α : Oracle) :
    ∀ {lvl k : Nat} (f : OracleRelPV1Func lvl k) (xs : Fin k → Nat),
      evalORPV1 α f.liftLvl xs = evalORPV1 α f xs
  | _, _, .ofRelPV1 _, _ => rfl
  | _, _, .comp g hs, xs => by
      simp only [OracleRelPV1Func.liftLvl, evalORPV1]
      have harg : (fun j => evalORPV1 α (hs j).liftLvl xs) = fun j => evalORPV1 α (hs j) xs := by
        funext j; exact evalORPV1_liftLvl α (hs j) xs
      rw [harg, evalORPV1_liftLvl]
  | _, _, .lrn b s0 s1 bd, xs => by
      simp only [OracleRelPV1Func.liftLvl, evalORPV1]
      have hb := evalORPV1_liftLvl α b (tailEnv xs)
      have hs0 : (fun cur prev => evalORPV1 α s0.liftLvl (consEnv cur (consEnv prev (tailEnv xs)))) =
          fun cur prev => evalORPV1 α s0 (consEnv cur (consEnv prev (tailEnv xs))) := by
        funext cur prev; exact evalORPV1_liftLvl α s0 _
      have hs1 : (fun cur prev => evalORPV1 α s1.liftLvl (consEnv cur (consEnv prev (tailEnv xs)))) =
          fun cur prev => evalORPV1 α s1 (consEnv cur (consEnv prev (tailEnv xs))) := by
        funext cur prev; exact evalORPV1_liftLvl α s1 _
      have hbd : (fun cur => evalORPV1 α bd.liftLvl (consEnv cur (tailEnv xs))) =
          fun cur => evalORPV1 α bd (consEnv cur (tailEnv xs)) := by
        funext cur; exact evalORPV1_liftLvl α bd _
      rw [hb, hs0, hs1, hbd]
  | _, _, .sigmaOracle bd p, xs => by
      simp only [OracleRelPV1Func.liftLvl, evalORPV1, evalORPV1_liftLvl]

/-- Constant `0` `OracleRelPV1Func 0 k`. -/
def relZeroFunc0 (k : Nat) : OracleRelPV1Func 0 k := .ofRelPV1 (.zero k)

/-- Constant `1` `OracleRelPV1Func 0 k`. -/
def relOneFunc0 (k : Nat) : OracleRelPV1Func 0 k :=
  .ofRelPV1 (.comp .s1 (fun _ => .zero k))

/-- Conditional term `if c ≠ 0 then t else e` in `RelAPC2Term`. -/
def relCondTerm2 {ctx : Nat} (c t e : RelAPC2Term ctx) : RelAPC2Term ctx :=
  .app (.ofRelPV1 .cond) (relVec3 c t e)

/-- Boolean equality term `eqB a b` (`1` iff `a = b`, else `0`) in `RelAPC2Term`. -/
def relEqB2 {ctx : Nat} (a b : RelAPC2Term ctx) : RelAPC2Term ctx :=
  .app (.ofRelPV1 .eqB) (vec2 a b)

/-- Boolean inequality term `leB a b` (`1` iff `a ≤ b`, else `0`) in `RelAPC2Term`. -/
def relLeB2 {ctx : Nat} (a b : RelAPC2Term ctx) : RelAPC2Term ctx :=
  .app (.ofRelPV1 .leB) (vec2 a b)

/-- Minimum term `if leB a b ≠ 0 then a else b` in `RelAPC2Term`. -/
def relMinTerm2 {ctx : Nat} (a b : RelAPC2Term ctx) : RelAPC2Term ctx :=
  relCondTerm2 (relLeB2 a b) a b

/-- Successor term `t + 1` in `RelAPC2Term`. -/
def relSuccTerm2 {ctx : Nat} (t : RelAPC2Term ctx) : RelAPC2Term ctx :=
  (RelAPC2Term.ofRelPV1 (relSuccTerm (.var (0 : Fin 1)))).subst (fun _ => t)

/-- Half term `t / 2` in `RelAPC2Term`. -/
def relHalfTerm2 {ctx : Nat} (t : RelAPC2Term ctx) : RelAPC2Term ctx :=
  .app (.ofRelPV1 .half) (fun _ => t)

/-- Relativized `Σ₁ᵇ(α)`-oracle specification formula for `.sigmaOracle bd pred` in `OracleRelPV1Func 1`. -/
def relSigmaSpecForm {ctx k : Nat} (bd : OracleRelPV1Func 1 k) (pred : OracleRelPV1Func 0 (k + 1))
    (args : Fin k → RelAPC2Term ctx) : RelAPC2Form ctx :=
  let appTerm : RelAPC2Term ctx := .app (.sigmaOracle bd pred) args
  let bdTerm : RelAPC2Term ctx := .app bd args
  let witPred : RelAPC2Form (ctx + 1) :=
    .neg (.eq (.app pred.liftLvl (Fin.cases (.var 0) (fun i => (args i).rename Fin.succ))) relZeroTerm2)
  .conj (.disj (.eq appTerm relZeroTerm2) (.eq appTerm relOneTerm2))
    (.conj
      (.impl (.eq appTerm relOneTerm2) (.exB bdTerm witPred))
      (.impl (.exB bdTerm witPred) (.eq appTerm relOneTerm2)))

/-- Lift pure `PV1Term false` to `RelPV1Term`. -/
def liftPureTermToRel {ctx : Nat} : PV1Term false ctx → RelPV1Term ctx
  | .var i => .var i
  | .app f args => .app (liftPureToRel f) (fun j => liftPureTermToRel (args j))

/-- `liftPureTermToRel` preserves standard-model evaluation across all oracles `α`. -/
@[simp] theorem evalRelTerm_liftPure (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ t : PV1Term false ctx,
      evalRelTerm α ρ (liftPureTermToRel t) = BussS12Witnessing.evalTermPure ρ t
  | .var _ => rfl
  | .app f args => by
      simp only [liftPureTermToRel, evalRelTerm, evalRelPV1_liftPure,
        BussS12Witnessing.evalTermPure]
      congr 1; funext j; exact evalRelTerm_liftPure α ρ (args j)

/-- Lift pure `BussForm` to `RelBussForm`. -/
def liftPureFormToRel : ∀ {ctx : Nat}, BussForm ctx → RelBussForm ctx
  | _, .bot => .bot
  | _, .top => .top
  | _, .eq t₁ t₂ => .eq (liftPureTermToRel t₁) (liftPureTermToRel t₂)
  | _, .le t₁ t₂ => .le (liftPureTermToRel t₁) (liftPureTermToRel t₂)
  | _, .neg φ => .neg (liftPureFormToRel φ)
  | _, .conj φ ψ => .conj (liftPureFormToRel φ) (liftPureFormToRel ψ)
  | _, .disj φ ψ => .disj (liftPureFormToRel φ) (liftPureFormToRel ψ)
  | _, .impl φ ψ => .impl (liftPureFormToRel φ) (liftPureFormToRel ψ)
  | _, .exB t φ => .exB (liftPureTermToRel t) (liftPureFormToRel φ)
  | _, .allB t φ => .allB (liftPureTermToRel t) (liftPureFormToRel φ)
  | _, .exSharp t φ => .exSharp (liftPureTermToRel t) (liftPureFormToRel φ)
  | _, .allSharp t φ => .allSharp (liftPureTermToRel t) (liftPureFormToRel φ)

/-- `liftPureFormToRel` preserves standard-model satisfaction across all oracles `α`. -/
theorem relSat_liftPure_iff (α : Oracle) :
    ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx),
      RelSat α ρ (liftPureFormToRel φ) ↔ Sat ρ φ
  | _, _, .bot | _, _, .top => Iff.rfl
  | _, ρ, .eq _ _ => by simp only [liftPureFormToRel, RelSat, Sat, evalRelTerm_liftPure]
  | _, ρ, .le _ _ => by simp only [liftPureFormToRel, RelSat, Sat, evalRelTerm_liftPure]
  | _, ρ, .neg φ => not_congr (relSat_liftPure_iff α ρ φ)
  | _, ρ, .conj φ ψ => and_congr (relSat_liftPure_iff α ρ φ) (relSat_liftPure_iff α ρ ψ)
  | _, ρ, .disj φ ψ => or_congr (relSat_liftPure_iff α ρ φ) (relSat_liftPure_iff α ρ ψ)
  | _, ρ, .impl φ ψ => imp_congr (relSat_liftPure_iff α ρ φ) (relSat_liftPure_iff α ρ ψ)
  | _, ρ, .exB _ φ => by
      simp only [liftPureFormToRel, RelSat, Sat, evalRelTerm_liftPure]
      exact exists_congr fun y => and_congr Iff.rfl (relSat_liftPure_iff α (consEnv y ρ) φ)
  | _, ρ, .allB _ φ => by
      simp only [liftPureFormToRel, RelSat, Sat, evalRelTerm_liftPure]
      exact forall_congr' fun y => imp_congr Iff.rfl (relSat_liftPure_iff α (consEnv y ρ) φ)
  | _, ρ, .exSharp _ φ => by
      simp only [liftPureFormToRel, RelSat, Sat, evalRelTerm_liftPure]
      exact exists_congr fun y => and_congr Iff.rfl (relSat_liftPure_iff α (consEnv y ρ) φ)
  | _, ρ, .allSharp _ φ => by
      simp only [liftPureFormToRel, RelSat, Sat, evalRelTerm_liftPure]
      exact forall_congr' fun y => imp_congr Iff.rfl (relSat_liftPure_iff α (consEnv y ρ) φ)

/-- Non-logical axioms of relativized `APC₂(α)`:
`RelBasicAx` (substituted with `PV(Σ₁ᵇ(α))` terms), `ArithBasicAx`, `dWPHP(PV(Σ₁ᵇ(α)))`,
`Σ₁ᵇ(α)`-oracle specifications, `PV(Σ₁ᵇ(α))` defining equations, and bounded interval laws. -/
inductive RelAPC2Ax : (ctx : Nat) → RelAPC2Form ctx → Prop
  | ofRelBasic {ctx₀ ctx : Nat} (σ : Fin ctx₀ → RelAPC2Term ctx) {φ : RelBussForm ctx₀} :
      RelBasicAx ctx₀ φ → RelAPC2Ax ctx ((RelAPC2Form.ofRelBuss φ).subst σ)
  | ofArithBasic {ctx₀ ctx : Nat} (σ : Fin ctx₀ → RelAPC2Term ctx) {φ : BussForm ctx₀} :
      ArithBasicAx ctx₀ φ → RelAPC2Ax ctx ((RelAPC2Form.ofRelBuss (liftPureFormToRel φ)).subst σ)
  | dwphp2 {ctx : Nat} (a : RelAPC2Term ctx) (f : RelAPC2Term (ctx + 1)) :
      RelAPC2Ax ctx (relDwphp2Form a f)
  | sigmaSpec {ctx k : Nat} (bd : OracleRelPV1Func 1 k) (pred : OracleRelPV1Func 0 (k + 1))
      (args : Fin k → RelAPC2Term ctx) :
      RelAPC2Ax ctx (relSigmaSpecForm bd pred args)
  | compAx {ctx m k : Nat} (g : OracleRelPV1Func 1 m) (hs : Fin m → OracleRelPV1Func 1 k)
      (args : Fin k → RelAPC2Term ctx) :
      RelAPC2Ax ctx (.eq (.app (.comp g hs) args) (.app g (fun j => .app (hs j) args)))
  | ofRelPV1CompAx {ctx m k : Nat} (g : RelPV1Func m) (hs : Fin m → RelPV1Func k)
      (args : Fin k → RelAPC2Term ctx) :
      RelAPC2Ax ctx (.eq (.app (.ofRelPV1 (.comp g hs)) args)
        (.app (.ofRelPV1 g) (fun j => .app (.ofRelPV1 (hs j)) args)))
  | projAx {ctx k : Nat} (i : Fin k) (args : Fin k → RelAPC2Term ctx) :
      RelAPC2Ax ctx (.eq (.app (.ofRelPV1 (.proj i)) args) (args i))
  | zeroKAx {ctx k : Nat} (args : Fin k → RelAPC2Term ctx) :
      RelAPC2Ax ctx (.eq (.app (.ofRelPV1 (.zero k)) args) relZeroTerm2)
  | lrnZeroAx {ctx k : Nat} (base : OracleRelPV1Func 1 k)
      (s0 s1 : OracleRelPV1Func 1 (k + 2)) (bd : OracleRelPV1Func 1 (k + 1))
      (rest : Fin k → RelAPC2Term ctx) :
      RelAPC2Ax ctx (.eq (.app (.lrn base s0 s1 bd) (Fin.cases relZeroTerm2 rest)) (.app base rest))
  | lrnSymStepAx {ctx k : Nat} (base : OracleRelPV1Func 1 k)
      (step : OracleRelPV1Func 1 (k + 2)) (bd : OracleRelPV1Func 1 (k + 1))
      (c : RelAPC2Term ctx) (rest : Fin k → RelAPC2Term ctx) :
      RelAPC2Ax ctx (.impl (.le relOneTerm2 c)
        (.eq (.app (.lrn base step step bd) (Fin.cases c rest))
          (relMinTerm2
            (.app step (Fin.cases c (Fin.cases
              (.app (.lrn base step step bd) (Fin.cases (relHalfTerm2 c) rest)) rest)))
            (.app bd (Fin.cases c rest)))))
  | condTrueAx {ctx : Nat} (c t e : RelAPC2Term ctx) :
      RelAPC2Ax ctx (.impl (.neg (.eq c relZeroTerm2)) (.eq (relCondTerm2 c t e) t))
  | condFalseAx {ctx : Nat} (c t e : RelAPC2Term ctx) :
      RelAPC2Ax ctx (.impl (.eq c relZeroTerm2) (.eq (relCondTerm2 c t e) e))
  | eqBTrueAx {ctx : Nat} (a b : RelAPC2Term ctx) :
      RelAPC2Ax ctx (.impl (.eq a b) (.eq (relEqB2 a b) relOneTerm2))
  | eqBFalseAx {ctx : Nat} (a b : RelAPC2Term ctx) :
      RelAPC2Ax ctx (.impl (.neg (.eq a b)) (.eq (relEqB2 a b) relZeroTerm2))
  | leBTrueAx {ctx : Nat} (a b : RelAPC2Term ctx) :
      RelAPC2Ax ctx (.impl (.le a b) (.eq (relLeB2 a b) relOneTerm2))
  | leBFalseAx {ctx : Nat} (a b : RelAPC2Term ctx) :
      RelAPC2Ax ctx (.impl (.neg (.le a b)) (.eq (relLeB2 a b) relZeroTerm2))
  | halvePowStepDoubleAx {ctx : Nat} (t c : RelAPC2Term ctx) :
      RelAPC2Ax ctx (.impl (.conj (.le relOneTerm2 c) (.le c t))
        (.eq (relHalvePowTerm2 t (relHalfTerm2 c)) (relS0Term2 (relHalvePowTerm2 t c))))
  | addIntervalSplitAx {ctx : Nat} (lo hw x : RelAPC2Term ctx) :
      RelAPC2Ax ctx (.impl
        (.conj (.le lo x) (.le (relSuccTerm2 x) (relAddTerm2 lo (relS0Term2 hw))))
        (.disj
          (.conj (.le lo x) (.le (relSuccTerm2 x) (relAddTerm2 lo hw)))
          (.conj (.le (relAddTerm2 lo hw) x)
            (.le (relSuccTerm2 x) (relAddTerm2 (relAddTerm2 lo hw) hw)))))
  | eqOfUnitIntervalAx {ctx : Nat} (lo x : RelAPC2Term ctx) :
      RelAPC2Ax ctx (.impl
        (.conj (.le lo x) (.le (relSuccTerm2 x) (relSuccTerm2 lo)))
        (.eq x lo))

private theorem evalRelAPC2Term_zero {ctx : Nat} (α : Oracle) (ρ : Fin ctx → Nat) :
    evalRelAPC2Term α ρ relZeroTerm2 = 0 := rfl

private theorem evalRelAPC2Term_one {ctx : Nat} (α : Oracle) (ρ : Fin ctx → Nat) :
    evalRelAPC2Term α ρ relOneTerm2 = 1 := rfl

private theorem evalRelAPC2Term_s0 {ctx : Nat} (α : Oracle) (ρ : Fin ctx → Nat)
    (t : RelAPC2Term ctx) :
    evalRelAPC2Term α ρ (relS0Term2 t) = 2 * evalRelAPC2Term α ρ t := by
  simp only [relS0Term2, evalRelAPC2Term, evalORPV1, evalRelPV1]; rfl

private theorem evalRelAPC2Term_half {ctx : Nat} (α : Oracle) (ρ : Fin ctx → Nat)
    (t : RelAPC2Term ctx) :
    evalRelAPC2Term α ρ (relHalfTerm2 t) = evalRelAPC2Term α ρ t / 2 := by
  simp only [relHalfTerm2, evalRelAPC2Term, evalORPV1, evalRelPV1]; rfl

private theorem evalRelAPC2Term_succ {ctx : Nat} (α : Oracle) (ρ : Fin ctx → Nat)
    (t : RelAPC2Term ctx) :
    evalRelAPC2Term α ρ (relSuccTerm2 t) = evalRelAPC2Term α ρ t + 1 := by
  simp only [relSuccTerm2, evalRelAPC2Term_subst, evalRelAPC2Term_ofRelPV1,
    relSuccTerm, evalRelTerm, evalRelPV1_liftPure, BussS12Witnessing.evalPV1Pure_succFunc]

private theorem evalRelAPC2Term_bitLen {ctx : Nat} (α : Oracle) (ρ : Fin ctx → Nat)
    (t : RelAPC2Term ctx) :
    evalRelAPC2Term α ρ (relBitLenTerm2 t) = bitLen (evalRelAPC2Term α ρ t) := by
  simp only [relBitLenTerm2, evalRelAPC2Term, evalORPV1, evalRelPV1_liftPure,
    BussS12Witnessing.evalPV1Pure_bitLenFunc]

private theorem evalRelAPC2Term_add {ctx : Nat} (α : Oracle) (ρ : Fin ctx → Nat)
    (a b : RelAPC2Term ctx) :
    evalRelAPC2Term α ρ (relAddTerm2 a b) =
      evalRelAPC2Term α ρ a + evalRelAPC2Term α ρ b := by
  simp only [relAddTerm2, evalRelAPC2Term, evalORPV1, evalRelPV1_liftPure,
    BoundedArithmeticCollapseCore.evalPV1Pure_addFunc]; rfl

private theorem evalRelAPC2Term_halvePow {ctx : Nat} (α : Oracle) (ρ : Fin ctx → Nat)
    (t d : RelAPC2Term ctx) :
    evalRelAPC2Term α ρ (relHalvePowTerm2 t d) =
      2 ^ (bitLen (evalRelAPC2Term α ρ t) - bitLen (evalRelAPC2Term α ρ d)) := by
  simp only [relHalvePowTerm2, evalRelAPC2Term, evalORPV1, evalRelPV1_liftPure,
    BoundedArithmeticCollapseCore.evalPV1Pure_halvePowFunc]; rfl

private theorem evalRelAPC2Term_cond {ctx : Nat} (α : Oracle) (ρ : Fin ctx → Nat)
    (c t e : RelAPC2Term ctx) :
    evalRelAPC2Term α ρ (relCondTerm2 c t e) =
      if evalRelAPC2Term α ρ c = 0 then evalRelAPC2Term α ρ e else evalRelAPC2Term α ρ t := by
  simp only [relCondTerm2, evalRelAPC2Term, evalORPV1, evalRelPV1]; rfl

private theorem evalRelAPC2Term_eqB {ctx : Nat} (α : Oracle) (ρ : Fin ctx → Nat)
    (a b : RelAPC2Term ctx) :
    evalRelAPC2Term α ρ (relEqB2 a b) =
      if evalRelAPC2Term α ρ a = evalRelAPC2Term α ρ b then 1 else 0 := by
  simp only [relEqB2, evalRelAPC2Term, evalORPV1, evalRelPV1]; rfl

private theorem evalRelAPC2Term_leB {ctx : Nat} (α : Oracle) (ρ : Fin ctx → Nat)
    (a b : RelAPC2Term ctx) :
    evalRelAPC2Term α ρ (relLeB2 a b) =
      if evalRelAPC2Term α ρ a ≤ evalRelAPC2Term α ρ b then 1 else 0 := by
  simp only [relLeB2, evalRelAPC2Term, evalORPV1, evalRelPV1]; rfl

/-- Standard-model soundness of every `RelAPC2Ax` axiom across all oracles `α`. -/
theorem relAPC2Ax_sound (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) {φ : RelAPC2Form ctx}
    (h : RelAPC2Ax ctx φ) : RelSat2 α ρ φ := by
  cases h with
  | ofRelBasic σ hb =>
      rw [relSat2_subst, relSat2_ofRelBuss_iff]
      exact (relEvalSigma0b_iff_relSat α _ (relBasicAx_isRelSigma0b hb)).mp
        (relBasicAx_sound α (fun i => evalRelAPC2Term α ρ (σ i)) hb)
  | ofArithBasic σ ha =>
      rw [relSat2_subst, relSat2_ofRelBuss_iff, relSat_liftPure_iff]
      exact (evalSigma0b_iff_sat _ (arithBasicAx_isSigma0b ha)).mp (arithBasicAx_sound _ ha)
  | dwphp2 a f =>
      simp only [relDwphp2Form, RelSat2, evalRelAPC2Term_zero]
      intro hne
      let va := evalRelAPC2Term α ρ a
      have hpos : 0 < va := Nat.pos_of_ne_zero hne
      let g : Fin va → Fin (2 * va) := fun x =>
        let v := evalRelAPC2Term α (consEnv x.1 ρ) f
        if hv : v < 2 * va then ⟨v, hv⟩ else ⟨0, by omega⟩
      have hcard : Fintype.card (Fin va) < Fintype.card (Fin (2 * va)) := by
        simp only [Fintype.card_fin]; omega
      let S : Finset (Fin (2 * va)) := Finset.univ.image g
      have hS_lt : S.card < (Finset.univ : Finset (Fin (2 * va))).card :=
        Nat.lt_of_le_of_lt Finset.card_image_le (by simpa only [Finset.card_univ] using hcard)
      have hex : (Finset.univ \ S).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fin]
        have hS2 : S.card < 2 * va := by
          simpa only [Finset.card_univ, Fintype.card_fin] using hS_lt
        omega
      rcases hex with ⟨y, hy⟩
      have hyNot : y ∉ S := (Finset.mem_sdiff.mp hy).2
      refine ⟨y.1, ?_, ?_, ?_⟩
      · have hyLt : y.1 < 2 * va := y.2
        change y.1 ≤ evalRelAPC2Term α ρ (relS0Term2 a)
        rw [evalRelAPC2Term_s0]; omega
      · change ¬ evalRelAPC2Term α (consEnv y.1 ρ) ((relS0Term2 a).rename Fin.succ) ≤ y.1
        rw [evalRelAPC2Term_rename]
        change ¬ evalRelAPC2Term α ρ (relS0Term2 a) ≤ y.1
        rw [evalRelAPC2Term_s0]; exact Nat.not_le_of_gt y.2
      · intro x _ hlt
        change ¬ evalRelAPC2Term α (consEnv x (consEnv y.1 ρ))
            ((a.rename Fin.succ).rename Fin.succ) ≤ x at hlt
        rw [evalRelAPC2Term_rename, evalRelAPC2Term_rename] at hlt
        have hxLt : x < va := Nat.lt_of_not_ge hlt
        change ¬ evalRelAPC2Term α (consEnv x (consEnv y.1 ρ)) (f.rename (liftRen Fin.succ)) = y.1
        have hfEq : evalRelAPC2Term α (consEnv x (consEnv y.1 ρ)) (f.rename (liftRen Fin.succ)) =
            evalRelAPC2Term α (consEnv x ρ) f := by
          rw [evalRelAPC2Term_rename]
          congr 1; funext i; cases i using Fin.cases <;> rfl
        rw [hfEq]
        intro hfx
        apply hyNot
        refine Finset.mem_image.mpr ⟨⟨x, hxLt⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        dsimp only [g]
        have hlt2 : evalRelAPC2Term α (consEnv x ρ) f < 2 * va := by rw [hfx]; exact y.2
        simp only [hfx, y.2, ↓reduceDIte]
  | sigmaSpec bd pred args =>
      simp only [relSigmaSpecForm, RelSat2, evalRelAPC2Term_zero, evalRelAPC2Term_one]
      have h01 : evalORPV1 α (.sigmaOracle bd pred) (fun j => evalRelAPC2Term α ρ (args j)) = 0 ∨
          evalORPV1 α (.sigmaOracle bd pred) (fun j => evalRelAPC2Term α ρ (args j)) = 1 := by
        dsimp only [evalORPV1]; split <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hiff : evalORPV1 α (.sigmaOracle bd pred) (fun j => evalRelAPC2Term α ρ (args j)) = 1 ↔
          ∃ w, w ≤ evalRelAPC2Term α ρ (.app bd args) ∧
            evalRelAPC2Term α (consEnv w ρ)
              (.app pred.liftLvl (Fin.cases (.var 0) (fun i => (args i).rename Fin.succ))) ≠ 0 := by
        have h1 : (evalORPV1 α (.sigmaOracle bd pred) (fun j => evalRelAPC2Term α ρ (args j)) = 1) ↔
            (evalORPV1 α (.sigmaOracle bd pred) (fun j => evalRelAPC2Term α ρ (args j)) ≠ 0) :=
          ⟨fun h => by rw [h]; exact Nat.one_ne_zero, fun h => h01.elim (False.elim ∘ h) id⟩
        rw [h1, evalORPV1_sigmaOracle_iff]
        refine exists_congr fun w => and_congr Iff.rfl ?_
        have harg : (fun j => evalRelAPC2Term α (consEnv w ρ)
              (Fin.cases (.var 0) (fun i => (args i).rename Fin.succ) j)) =
            consEnv w (fun i => evalRelAPC2Term α ρ (args i)) := by
          funext j; cases j using Fin.cases with
          | zero => rfl
          | succ i => simp only [Fin.cases_succ, evalRelAPC2Term_rename]; rfl
        change evalORPV1 α pred (consEnv w (fun j => evalRelAPC2Term α ρ (args j))) ≠ 0 ↔
          evalORPV1 α pred.liftLvl (fun j => evalRelAPC2Term α (consEnv w ρ)
            (Fin.cases (.var 0) (fun i => (args i).rename Fin.succ) j)) ≠ 0
        rw [harg, evalORPV1_liftLvl]
      exact ⟨h01, hiff.mp, hiff.mpr⟩
  | compAx g hs args =>
      simp only [RelSat2, evalRelAPC2Term, evalORPV1]
  | ofRelPV1CompAx g hs args =>
      simp only [RelSat2, evalRelAPC2Term, evalORPV1, evalRelPV1_comp]
  | projAx i args =>
      simp only [RelSat2, evalRelAPC2Term, evalORPV1, evalRelPV1, evalRelPV1WithQueries]
  | zeroKAx args =>
      simp only [RelSat2, evalRelAPC2Term, evalORPV1, evalRelPV1, evalRelPV1WithQueries,
        evalRelAPC2Term_zero]
  | lrnZeroAx base s0 s1 bd rest =>
      simp only [RelSat2, evalRelAPC2Term, evalORPV1]
      have h0 : Fin.cases relZeroTerm2 rest 0 = relZeroTerm2 := rfl
      have h0v : evalRelAPC2Term α ρ relZeroTerm2 = 0 := rfl
      have htail : tailEnv (fun j => evalRelAPC2Term α ρ (Fin.cases relZeroTerm2 rest j)) =
          fun j => evalRelAPC2Term α ρ (rest j) := by
        funext j; rfl
      rw [h0, h0v, htail, evalLRN]
  | lrnSymStepAx base step bd c rest =>
      simp only [RelSat2, evalRelAPC2Term_one]
      intro hc
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : evalRelAPC2Term α ρ c ≠ 0)
      have htail : tailEnv (fun j => evalRelAPC2Term α ρ (Fin.cases c rest j)) =
          fun j => evalRelAPC2Term α ρ (rest j) := funext fun _ => rfl
      have htailH : tailEnv (fun j => evalRelAPC2Term α ρ (Fin.cases (relHalfTerm2 c) rest j)) =
          fun j => evalRelAPC2Term α ρ (rest j) := funext fun _ => rfl
      have h0c : evalRelAPC2Term α ρ (Fin.cases c rest 0) = m + 1 := hm
      have h0h : evalRelAPC2Term α ρ (Fin.cases (relHalfTerm2 c) rest 0) = (m + 1) / 2 := by
        show evalRelAPC2Term α ρ (relHalfTerm2 c) = (m + 1) / 2
        rw [evalRelAPC2Term_half, hm]
      let prevTerm : RelAPC2Term ctx :=
        .app (.lrn base step step bd) (Fin.cases (relHalfTerm2 c) rest)
      have hprev : evalRelAPC2Term α ρ prevTerm =
          evalLRN (evalORPV1 α base (fun j => evalRelAPC2Term α ρ (rest j)))
            (fun cur prev => evalORPV1 α step
              (consEnv cur (consEnv prev (fun j => evalRelAPC2Term α ρ (rest j)))))
            (fun cur prev => evalORPV1 α step
              (consEnv cur (consEnv prev (fun j => evalRelAPC2Term α ρ (rest j)))))
            (fun cur => evalORPV1 α bd (consEnv cur (fun j => evalRelAPC2Term α ρ (rest j))))
            ((m + 1) / 2) := by
        simp only [prevTerm, evalRelAPC2Term, evalORPV1, htailH, h0h]
      have hcArgs : (fun j => evalRelAPC2Term α ρ (Fin.cases c (Fin.cases prevTerm rest) j)) =
          consEnv (m + 1)
            (consEnv (evalRelAPC2Term α ρ prevTerm) (fun j => evalRelAPC2Term α ρ (rest j))) := by
        funext j; cases j using Fin.cases with
        | zero => simp only [consEnv, Fin.cases_zero]; exact hm
        | succ j' => cases j' using Fin.cases with
          | zero => simp only [consEnv, Fin.cases_zero, Fin.cases_succ]
          | succ i => simp only [consEnv, Fin.cases_succ]
      have hbdArgs : (fun j => evalRelAPC2Term α ρ (Fin.cases c rest j)) =
          consEnv (m + 1) (fun j => evalRelAPC2Term α ρ (rest j)) := by
        funext j; cases j using Fin.cases with
        | zero => simp only [consEnv, Fin.cases_zero]; exact hm
        | succ _ => simp only [consEnv, Fin.cases_succ]
      change evalORPV1 α (.lrn base step step bd)
          (fun j => evalRelAPC2Term α ρ (Fin.cases c rest j)) =
        evalRelAPC2Term α ρ (relMinTerm2
          (.app step (Fin.cases c (Fin.cases prevTerm rest))) (.app bd (Fin.cases c rest)))
      have hmin : evalLRN (evalORPV1 α base (fun j => evalRelAPC2Term α ρ (rest j)))
          (fun cur prev => evalORPV1 α step
            (consEnv cur (consEnv prev (fun j => evalRelAPC2Term α ρ (rest j)))))
          (fun cur prev => evalORPV1 α step
            (consEnv cur (consEnv prev (fun j => evalRelAPC2Term α ρ (rest j)))))
          (fun cur => evalORPV1 α bd (consEnv cur (fun j => evalRelAPC2Term α ρ (rest j))))
          (m + 1) =
        Nat.min
          (evalORPV1 α step (consEnv (m + 1)
            (consEnv (evalRelAPC2Term α ρ prevTerm) (fun j => evalRelAPC2Term α ρ (rest j)))))
          (evalORPV1 α bd (consEnv (m + 1) (fun j => evalRelAPC2Term α ρ (rest j)))) := by
        rw [evalLRN, ite_self, ← hprev]
      rw [evalORPV1, h0c, htail, hmin]
      simp only [relMinTerm2, evalRelAPC2Term_cond, evalRelAPC2Term_leB, evalRelAPC2Term,
        hcArgs, hbdArgs, Nat.min_def]
      split_ifs <;> simp_all
  | condTrueAx c t e =>
      simp only [RelSat2, evalRelAPC2Term_cond, evalRelAPC2Term_zero]
      intro hne; split_ifs; rfl
  | condFalseAx c t e =>
      simp only [RelSat2, evalRelAPC2Term_cond, evalRelAPC2Term_zero]
      intro heq; split_ifs; rfl
  | eqBTrueAx a b =>
      simp only [RelSat2, evalRelAPC2Term_eqB, evalRelAPC2Term_one]
      intro heq; split_ifs; rfl
  | eqBFalseAx a b =>
      simp only [RelSat2, evalRelAPC2Term_eqB, evalRelAPC2Term_zero]
      intro hne; split_ifs; rfl
  | leBTrueAx a b =>
      simp only [RelSat2, evalRelAPC2Term_leB, evalRelAPC2Term_one]
      intro hle; split_ifs; rfl
  | leBFalseAx a b =>
      simp only [RelSat2, evalRelAPC2Term_leB, evalRelAPC2Term_zero]
      intro hlt; split_ifs; rfl
  | halvePowStepDoubleAx t c =>
      simp only [RelSat2, evalRelAPC2Term_one, evalRelAPC2Term_halvePow,
        evalRelAPC2Term_half, evalRelAPC2Term_s0]
      rintro ⟨hcPos, hct⟩
      have hbl1 : bitLen (evalRelAPC2Term α ρ c) = bitLen (evalRelAPC2Term α ρ c / 2) + 1 :=
        bitLen_pos (by omega)
      have hbl2 : bitLen (evalRelAPC2Term α ρ c) ≤ bitLen (evalRelAPC2Term α ρ t) :=
        bitLen_mono hct
      have hblPos : 0 < bitLen (evalRelAPC2Term α ρ c) := by rw [hbl1]; omega
      have hexp : bitLen (evalRelAPC2Term α ρ t) - bitLen (evalRelAPC2Term α ρ c / 2) =
          (bitLen (evalRelAPC2Term α ρ t) - bitLen (evalRelAPC2Term α ρ c)) + 1 := by omega
      rw [hexp, Nat.pow_succ, Nat.mul_comm]
  | addIntervalSplitAx lo hw x =>
      simp only [RelSat2, evalRelAPC2Term_succ, evalRelAPC2Term_add, evalRelAPC2Term_s0]
      omega
  | eqOfUnitIntervalAx lo x =>
      simp only [RelSat2, evalRelAPC2Term_succ]
      omega

/-- Relativized `APC₂(α) = S¹₂(α) + OPEN(PV(Σ₁ᵇ(α)))-PIND + dWPHP(PV(Σ₁ᵇ(α)))` sequent calculus. -/
inductive RelAPC2Proof : {ctx : Nat} → List (RelAPC2Form ctx) → List (RelAPC2Form ctx) → Type
  | ax {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)} (φ : RelAPC2Form ctx) :
      φ ∈ Γ → φ ∈ Δ → RelAPC2Proof Γ Δ
  | botL {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) : RelAPC2Proof (.bot :: Γ) Δ
  | topR {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) : RelAPC2Proof Γ (.top :: Δ)
  | basicAx {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) {φ : RelAPC2Form ctx} :
      RelAPC2Ax ctx φ → RelAPC2Proof Γ (φ :: Δ)
  | weaken {ctx : Nat} {Γ Γ' Δ Δ' : List (RelAPC2Form ctx)} :
      (∀ γ ∈ Γ, γ ∈ Γ') → (∀ δ ∈ Δ, δ ∈ Δ') → RelAPC2Proof Γ Δ → RelAPC2Proof Γ' Δ'
  | negL {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (φ : RelAPC2Form ctx) :
      RelAPC2Proof Γ (φ :: Δ) → RelAPC2Proof (.neg φ :: Γ) Δ
  | negR {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (φ : RelAPC2Form ctx) :
      RelAPC2Proof (φ :: Γ) Δ → RelAPC2Proof Γ (.neg φ :: Δ)
  | conjL {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (φ ψ : RelAPC2Form ctx) :
      RelAPC2Proof (φ :: ψ :: Γ) Δ → RelAPC2Proof (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (φ ψ : RelAPC2Form ctx) :
      RelAPC2Proof Γ (φ :: Δ) → RelAPC2Proof Γ (ψ :: Δ) → RelAPC2Proof Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (φ ψ : RelAPC2Form ctx) :
      RelAPC2Proof (φ :: Γ) Δ → RelAPC2Proof (ψ :: Γ) Δ → RelAPC2Proof (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (φ ψ : RelAPC2Form ctx) :
      RelAPC2Proof Γ (φ :: ψ :: Δ) → RelAPC2Proof Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (φ ψ : RelAPC2Form ctx) :
      RelAPC2Proof Γ (φ :: Δ) → RelAPC2Proof (ψ :: Γ) Δ → RelAPC2Proof (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (φ ψ : RelAPC2Form ctx) :
      RelAPC2Proof (φ :: Γ) (ψ :: Δ) → RelAPC2Proof Γ (.impl φ ψ :: Δ)
  | eqSubst {ctx : Nat} (t₁ t₂ : RelAPC2Term ctx) (φ : RelAPC2Form (ctx + 1)) :
      RelAPC2Proof [.eq t₁ t₂, φ.subst (relSubstOne2 t₁)] [φ.subst (relSubstOne2 t₂)]
  | cut {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (χ : RelAPC2Form ctx) :
      RelAPC2Proof Γ (χ :: Δ) → RelAPC2Proof (χ :: Γ) Δ → RelAPC2Proof Γ Δ
  | pind {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (φ : RelAPC2Form (ctx + 1))
      (hok : isRelOpen2 φ = true ∨ ∃ ψ : RelBussForm (ctx + 1), φ = .ofRelBuss ψ ∧ IsRelSigma1b ψ = true)
      (t : RelAPC2Term ctx) :
      RelAPC2Proof Γ (φ.subst (relSubstOne2 relZeroTerm2) :: Δ) →
      RelAPC2Proof
        ((.le relOneTerm2 (.var 0)) ::
          (φ.subst (relSubstZeroInPlace2 (relHalfTerm2 (.var 0)))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      RelAPC2Proof Γ (φ.subst (relSubstOne2 t) :: Δ)
  | exBL {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (t : RelAPC2Term ctx)
      (φ : RelAPC2Form (ctx + 1)) :
      RelAPC2Proof ((.le (.var 0) (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      RelAPC2Proof (.exB t φ :: Γ) Δ
  | exBR {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (t u : RelAPC2Term ctx)
      (φ : RelAPC2Form (ctx + 1)) :
      RelAPC2Proof Γ (.le u t :: Δ) → RelAPC2Proof Γ (φ.subst (relSubstOne2 u) :: Δ) →
      RelAPC2Proof Γ (.exB t φ :: Δ)
  | allBL {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (t u : RelAPC2Term ctx)
      (φ : RelAPC2Form (ctx + 1)) :
      RelAPC2Proof Γ (.le u t :: Δ) → RelAPC2Proof (φ.subst (relSubstOne2 u) :: Γ) Δ →
      RelAPC2Proof (.allB t φ :: Γ) Δ
  | allBR {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (t : RelAPC2Term ctx)
      (φ : RelAPC2Form (ctx + 1)) :
      RelAPC2Proof ((.le (.var 0) (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      RelAPC2Proof Γ (.allB t φ :: Δ)
  | exSharpL {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (t : RelAPC2Term ctx)
      (φ : RelAPC2Form (ctx + 1)) :
      RelAPC2Proof ((.le (.var 0) (relBitLenTerm2 (t.rename Fin.succ))) :: φ ::
        Γ.map (·.rename Fin.succ)) (Δ.map (·.rename Fin.succ)) →
      RelAPC2Proof (.exSharp t φ :: Γ) Δ
  | exSharpR {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (t u : RelAPC2Term ctx)
      (φ : RelAPC2Form (ctx + 1)) :
      RelAPC2Proof Γ (.le u (relBitLenTerm2 t) :: Δ) →
      RelAPC2Proof Γ (φ.subst (relSubstOne2 u) :: Δ) →
      RelAPC2Proof Γ (.exSharp t φ :: Δ)
  | allSharpL {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (t u : RelAPC2Term ctx)
      (φ : RelAPC2Form (ctx + 1)) :
      RelAPC2Proof Γ (.le u (relBitLenTerm2 t) :: Δ) →
      RelAPC2Proof (φ.subst (relSubstOne2 u) :: Γ) Δ →
      RelAPC2Proof (.allSharp t φ :: Γ) Δ
  | allSharpR {ctx : Nat} (Γ Δ : List (RelAPC2Form ctx)) (t : RelAPC2Term ctx)
      (φ : RelAPC2Form (ctx + 1)) :
      RelAPC2Proof ((.le (.var 0) (relBitLenTerm2 (t.rename Fin.succ))) ::
        Γ.map (·.rename Fin.succ)) (φ :: Δ.map (·.rename Fin.succ)) →
      RelAPC2Proof Γ (.allSharp t φ :: Δ)

/-- **Standard-model soundness of relativized `APC₂(α)` (`relAPC2_sound`, `[propext, Quot.sound]`):**
every derivable sequent in `RelAPC2Proof Γ Δ` holds in `ℕ` for every oracle `α`. -/
theorem relAPC2_sound (α : Oracle) {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)}
    (π : RelAPC2Proof Γ Δ) :
    ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, RelSat2 α ρ γ) → ∃ δ ∈ Δ, RelSat2 α ρ δ := by
  induction π with
  | ax φ h1 h2 => exact fun ρ hΓ => ⟨φ, h2, hΓ φ h1⟩
  | botL _ _ => exact fun ρ hΓ => False.elim (hΓ _ List.mem_cons_self)
  | topR _ _ => exact fun _ _ => ⟨_, List.mem_cons_self, trivial⟩
  | basicAx _ _ hax => exact fun ρ _ => ⟨_, List.mem_cons_self, relAPC2Ax_sound α ρ hax⟩
  | weaken hΓ hΔ _ ih =>
      intro ρ hG
      obtain ⟨δ, hδ, hsat⟩ := ih ρ fun γ hm => hG γ (hΓ γ hm)
      exact ⟨δ, hΔ δ hδ, hsat⟩
  | negL _ _ _ _ ih =>
      intro ρ hΓ
      obtain ⟨δ, hm, hsat⟩ := ih ρ fun γ h => hΓ γ (List.mem_cons_of_mem _ h)
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact False.elim (hΓ _ List.mem_cons_self hsat)
      · exact ⟨δ, hrest, hsat⟩
  | negR _ _ φ _ ih =>
      intro ρ hΓ
      rcases @Decidable.em _ (decRelSat2 α ρ φ) with hp | hnp
      · obtain ⟨δ, hm, hsat⟩ := ih ρ fun γ h => (List.mem_cons.mp h).elim (fun e => e ▸ hp) (hΓ _)
        exact ⟨δ, List.mem_cons_of_mem _ hm, hsat⟩
      · exact ⟨_, List.mem_cons_self, hnp⟩
  | conjL _ _ _ _ _ ih =>
      intro ρ hΓ
      have hc := hΓ _ List.mem_cons_self
      exact ih ρ fun γ hm => match List.mem_cons.mp hm with
        | Or.inl h => h ▸ hc.1
        | Or.inr hm' => match List.mem_cons.mp hm' with
          | Or.inl h => h ▸ hc.2
          | Or.inr hm'' => hΓ γ (List.mem_cons_of_mem _ hm'')
  | conjR _ _ _ _ _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hm₁, hs₁⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hm₁ with rfl | hrest1
      · obtain ⟨δ₂, hm₂, hs₂⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hm₂ with rfl | hrest2
        · exact ⟨_, List.mem_cons_self, ⟨hs₁, hs₂⟩⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hrest2, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hrest1, hs₁⟩
  | disjL _ _ _ _ _ _ ih1 ih2 =>
      intro ρ hΓ
      rcases hΓ _ List.mem_cons_self with h1 | h2
      · exact ih1 ρ fun γ hm => (List.mem_cons.mp hm).elim (fun e => e ▸ h1)
          (fun m => hΓ γ (List.mem_cons_of_mem _ m))
      · exact ih2 ρ fun γ hm => (List.mem_cons.mp hm).elim (fun e => e ▸ h2)
          (fun m => hΓ γ (List.mem_cons_of_mem _ m))
  | disjR _ _ _ _ _ ih =>
      intro ρ hΓ
      obtain ⟨δ, hm, hs⟩ := ih ρ hΓ
      rcases List.mem_cons.mp hm with rfl | hm1
      · exact ⟨_, List.mem_cons_self, Or.inl hs⟩
      · rcases List.mem_cons.mp hm1 with rfl | hm2
        · exact ⟨_, List.mem_cons_self, Or.inr hs⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hm2, hs⟩
  | implL _ _ _ _ _ _ ih1 ih2 =>
      intro ρ hΓ
      have himp := hΓ _ List.mem_cons_self
      obtain ⟨δ, hm, hs⟩ := ih1 ρ fun γ h => hΓ γ (List.mem_cons_of_mem _ h)
      rcases List.mem_cons.mp hm with rfl | hm1
      · exact ih2 ρ fun γ h => (List.mem_cons.mp h).elim (fun e => e ▸ himp hs)
          (fun m => hΓ γ (List.mem_cons_of_mem _ m))
      · exact ⟨δ, hm1, hs⟩
  | implR _ _ φ ψ _ ih =>
      intro ρ hΓ
      rcases @Decidable.em _ (decRelSat2 α ρ φ) with hp | hnp
      · obtain ⟨δ, hm, hs⟩ := ih ρ fun γ h => (List.mem_cons.mp h).elim (fun e => e ▸ hp) (hΓ _)
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact ⟨_, List.mem_cons_self, fun _ => hs⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hrest, hs⟩
      · exact ⟨_, List.mem_cons_self, fun h => False.elim (hnp h)⟩
  | eqSubst t₁ t₂ φ =>
      intro ρ hΓ
      have heq := hΓ _ List.mem_cons_self
      have h1 := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [relSat2_subst] at h1
      have henv : (fun i => evalRelAPC2Term α ρ (relSubstOne2 t₁ i)) =
          fun i => evalRelAPC2Term α ρ (relSubstOne2 t₂ i) := by
        funext i; cases i using Fin.cases with
        | zero => exact heq
        | succ _ => rfl
      refine ⟨_, List.mem_cons_self, ?_⟩
      rw [relSat2_subst]; exact henv ▸ h1
  | cut _ _ χ _ _ ih1 ih2 =>
      intro ρ hΓ
      rcases @Decidable.em _ (decRelSat2 α ρ χ) with hc | hnc
      · exact ih2 ρ fun γ h => (List.mem_cons.mp h).elim (fun e => e ▸ hc) (hΓ _)
      · obtain ⟨δ, hm, hs⟩ := ih1 ρ hΓ
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact False.elim (hnc hs)
        · exact ⟨δ, hrest, hs⟩
  | pind Γ Δ φ _ t _ _ ihBase ihStep =>
      intro ρ hΓ
      have hInd : ∀ n : Nat, RelSat2 α (consEnv n ρ) φ ∨ ∃ δ ∈ Δ, RelSat2 α ρ δ := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
            cases n with
            | zero =>
                obtain ⟨δ, hm, hs⟩ := ihBase ρ hΓ
                rcases List.mem_cons.mp hm with rfl | hrest
                · rw [relSat2_subst] at hs
                  have henv : (fun i => evalRelAPC2Term α ρ (relSubstOne2 relZeroTerm2 i)) =
                      consEnv 0 ρ := by
                    funext i; cases i using Fin.cases with
                    | zero => rfl
                    | succ _ => rfl
                  rw [henv] at hs; exact Or.inl hs
                · exact Or.inr ⟨δ, hrest, hs⟩
            | succ m =>
                have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (Nat.le_refl 2)
                rcases ih ((m + 1) / 2) hlt with hhalf | hside
                · obtain ⟨δ, hm, hs⟩ := ihStep (consEnv (m + 1) ρ) fun γ h => by
                    rcases List.mem_cons.mp h with rfl | h1
                    · change 1 ≤ m + 1; omega
                    · rcases List.mem_cons.mp h1 with rfl | h2
                      · rw [relSat2_subst]
                        have henv : (fun i => evalRelAPC2Term α (consEnv (m + 1) ρ)
                            (relSubstZeroInPlace2 (relHalfTerm2 (.var 0)) i)) =
                            consEnv ((m + 1) / 2) ρ := by
                          funext i; cases i using Fin.cases with
                          | zero => exact evalRelAPC2Term_half α (consEnv (m + 1) ρ) (.var 0)
                          | succ _ => rfl
                        rw [henv]; exact hhalf
                      · obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp h2
                        rw [relSat2_rename]; exact hΓ γ₀ hm₀
                  rcases List.mem_cons.mp hm with rfl | hrest
                  · exact Or.inl hs
                  · obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hrest
                    rw [relSat2_rename] at hs; exact Or.inr ⟨δ₀, hm₀, hs⟩
                · exact Or.inr hside
      rcases hInd (evalRelAPC2Term α ρ t) with hs | ⟨δ, hm, hs⟩
      · refine ⟨φ.subst (relSubstOne2 t), List.mem_cons_self, ?_⟩
        rw [relSat2_subst]
        have henv : (fun i => evalRelAPC2Term α ρ (relSubstOne2 t i)) =
            consEnv (evalRelAPC2Term α ρ t) ρ := by
          funext i; cases i using Fin.cases <;> rfl
        rwa [henv]
      · exact ⟨δ, List.mem_cons_of_mem _ hm, hs⟩
  | exBL _ _ t φ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hy, hs⟩ := hΓ _ List.mem_cons_self
      obtain ⟨δ, hm, hsd⟩ := ih (consEnv y ρ) fun γ h => by
        rcases List.mem_cons.mp h with rfl | h1
        · change y ≤ evalRelAPC2Term α (consEnv y ρ) (t.rename Fin.succ)
          rw [evalRelAPC2Term_rename]; exact hy
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hs
          · obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp h2
            rw [relSat2_rename]; exact hΓ γ₀ (List.mem_cons_of_mem _ hm₀)
      obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hm
      rw [relSat2_rename] at hsd; exact ⟨δ₀, hm₀, hsd⟩
  | exBR _ _ t u φ _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hm₁, hs₁⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hm₁ with rfl | hrest1
      · obtain ⟨δ₂, hm₂, hs₂⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hm₂ with rfl | hrest2
        · rw [relSat2_subst] at hs₂
          have henv : (fun i => evalRelAPC2Term α ρ (relSubstOne2 u i)) =
              consEnv (evalRelAPC2Term α ρ u) ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [henv] at hs₂
          exact ⟨_, List.mem_cons_self, evalRelAPC2Term α ρ u, hs₁, hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hrest2, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hrest1, hs₁⟩
  | allBL _ _ t u φ _ _ ih1 ih2 =>
      intro ρ hΓ
      have hall := hΓ _ List.mem_cons_self
      obtain ⟨δ₁, hm₁, hs₁⟩ := ih1 ρ fun γ h => hΓ γ (List.mem_cons_of_mem _ h)
      rcases List.mem_cons.mp hm₁ with rfl | hrest1
      · exact ih2 ρ fun γ h => (List.mem_cons.mp h).elim
          (fun e => e ▸ by
            rw [relSat2_subst]
            have henv : (fun i => evalRelAPC2Term α ρ (relSubstOne2 u i)) =
                consEnv (evalRelAPC2Term α ρ u) ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rw [henv]
            exact hall (evalRelAPC2Term α ρ u) hs₁)
          (fun m => hΓ γ (List.mem_cons_of_mem _ m))
      · exact ⟨δ₁, hrest1, hs₁⟩
  | allBR _ _ t φ _ ih =>
      intro ρ hΓ
      rcases @Decidable.em _ (decRelSat2 α ρ (.allB t φ)) with hall | hnot
      · exact ⟨_, List.mem_cons_self, hall⟩
      · obtain ⟨y, hyLe, hyNot⟩ :=
          exists_le_not_of_not_forall_le (fun y => decRelSat2 α (consEnv y ρ) φ) _ hnot
        obtain ⟨δ, hm, hs⟩ := ih (consEnv y ρ) fun γ h => by
          rcases List.mem_cons.mp h with rfl | h1
          · change y ≤ evalRelAPC2Term α (consEnv y ρ) (t.rename Fin.succ)
            rw [evalRelAPC2Term_rename]; exact hyLe
          · obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp h1
            rw [relSat2_rename]; exact hΓ γ₀ hm₀
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact False.elim (hyNot hs)
        · obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hrest
          rw [relSat2_rename] at hs; exact ⟨δ₀, List.mem_cons_of_mem _ hm₀, hs⟩
  | exSharpL _ _ t φ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hy, hs⟩ := hΓ _ List.mem_cons_self
      obtain ⟨δ, hm, hsd⟩ := ih (consEnv y ρ) fun γ h => by
        rcases List.mem_cons.mp h with rfl | h1
        · change y ≤ evalRelAPC2Term α (consEnv y ρ) (relBitLenTerm2 (t.rename Fin.succ))
          rw [evalRelAPC2Term_bitLen, evalRelAPC2Term_rename]; exact hy
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hs
          · obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp h2
            rw [relSat2_rename]; exact hΓ γ₀ (List.mem_cons_of_mem _ hm₀)
      obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hm
      rw [relSat2_rename] at hsd; exact ⟨δ₀, hm₀, hsd⟩
  | exSharpR _ _ t u φ _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hm₁, hs₁⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hm₁ with rfl | hrest1
      · obtain ⟨δ₂, hm₂, hs₂⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hm₂ with rfl | hrest2
        · rw [relSat2_subst] at hs₂
          have henv : (fun i => evalRelAPC2Term α ρ (relSubstOne2 u i)) =
              consEnv (evalRelAPC2Term α ρ u) ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [henv] at hs₂
          have hs₁' : evalRelAPC2Term α ρ u ≤ bitLen (evalRelAPC2Term α ρ t) := by
            simpa only [RelSat2, evalRelAPC2Term_bitLen] using hs₁
          exact ⟨_, List.mem_cons_self, evalRelAPC2Term α ρ u, hs₁', hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hrest2, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hrest1, hs₁⟩
  | allSharpL _ _ t u φ _ _ ih1 ih2 =>
      intro ρ hΓ
      have hall := hΓ _ List.mem_cons_self
      obtain ⟨δ₁, hm₁, hs₁⟩ := ih1 ρ fun γ h => hΓ γ (List.mem_cons_of_mem _ h)
      rcases List.mem_cons.mp hm₁ with rfl | hrest1
      · exact ih2 ρ fun γ h => (List.mem_cons.mp h).elim
          (fun e => e ▸ by
            rw [relSat2_subst]
            have henv : (fun i => evalRelAPC2Term α ρ (relSubstOne2 u i)) =
                consEnv (evalRelAPC2Term α ρ u) ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rw [henv]
            have hs₁' : evalRelAPC2Term α ρ u ≤ bitLen (evalRelAPC2Term α ρ t) := by
              simpa only [RelSat2, evalRelAPC2Term_bitLen] using hs₁
            exact hall (evalRelAPC2Term α ρ u) hs₁')
          (fun m => hΓ γ (List.mem_cons_of_mem _ m))
      · exact ⟨δ₁, hrest1, hs₁⟩
  | allSharpR _ _ t φ _ ih =>
      intro ρ hΓ
      rcases @Decidable.em _ (decRelSat2 α ρ (.allSharp t φ)) with hall | hnot
      · exact ⟨_, List.mem_cons_self, hall⟩
      · obtain ⟨y, hyLe, hyNot⟩ :=
          exists_le_not_of_not_forall_le (fun y => decRelSat2 α (consEnv y ρ) φ) _ hnot
        obtain ⟨δ, hm, hs⟩ := ih (consEnv y ρ) fun γ h => by
          rcases List.mem_cons.mp h with rfl | h1
          · change y ≤ evalRelAPC2Term α (consEnv y ρ) (relBitLenTerm2 (t.rename Fin.succ))
            rw [evalRelAPC2Term_bitLen, evalRelAPC2Term_rename]; exact hyLe
          · obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp h1
            rw [relSat2_rename]; exact hΓ γ₀ hm₀
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact False.elim (hyNot hs)
        · obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hrest
          rw [relSat2_rename] at hs; exact ⟨δ₀, List.mem_cons_of_mem _ hm₀, hs⟩

private theorem ofRelBuss_substOne {ctx : Nat} (u : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
    RelAPC2Form.ofRelBuss (φ.subst (relSubstOne u)) =
      (RelAPC2Form.ofRelBuss φ).subst (relSubstOne2 (.ofRelPV1 u)) := by
  rw [ofRelBuss_subst]; congr 1
  funext i; cases i using Fin.cases <;> rfl

private theorem ofRelBuss_substZeroHalf {ctx : Nat} (φ : RelBussForm (ctx + 1)) :
    RelAPC2Form.ofRelBuss (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0)))) =
      (RelAPC2Form.ofRelBuss φ).subst (relSubstZeroInPlace2 (relHalfTerm2 (.var 0))) := by
  rw [ofRelBuss_subst]; congr 1
  funext i; cases i using Fin.cases with
  | zero =>
      simp only [relSubstZeroInPlace, relSubstZeroInPlace2, relHalfTerm, relHalfTerm2,
        Fin.cases_zero, RelAPC2Term.ofRelPV1]
  | succ _ => rfl

private theorem map_ofRelBuss_rename {ctx : Nat} (L : List (RelBussForm ctx)) :
    (L.map weakenRelForm).map RelAPC2Form.ofRelBuss =
      (L.map RelAPC2Form.ofRelBuss).map (·.rename Fin.succ) := by
  induction L with
  | nil => rfl
  | cons φ tl ih =>
      simp only [List.map_cons, weakenRelForm, ofRelBuss_rename, ih]

private theorem relAPC2Term_rename_id {ctx : Nat} :
    ∀ t : RelAPC2Term ctx, t.rename id = t
  | .var _ => rfl
  | .app _ _ => by
      simp only [RelAPC2Term.rename]; congr 1; funext j; exact relAPC2Term_rename_id _

private theorem relAPC2Term_subst_var {ctx : Nat} :
    ∀ t : RelAPC2Term ctx, t.subst RelAPC2Term.var = t
  | .var _ => rfl
  | .app _ _ => by
      simp only [RelAPC2Term.subst]; congr 1; funext j; exact relAPC2Term_subst_var _

private theorem liftRelSubst2_var {ctx : Nat} :
    liftRelSubst2 (RelAPC2Term.var : Fin ctx → RelAPC2Term ctx) = RelAPC2Term.var := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ _ => rfl

private theorem relAPC2Form_subst_var :
    ∀ {ctx : Nat} (φ : RelAPC2Form ctx), φ.subst RelAPC2Term.var = φ
  | _, .bot | _, .top => rfl
  | _, .eq _ _ => by simp only [RelAPC2Form.subst, relAPC2Term_subst_var]
  | _, .le _ _ => by simp only [RelAPC2Form.subst, relAPC2Term_subst_var]
  | _, .neg φ => congrArg RelAPC2Form.neg (relAPC2Form_subst_var φ)
  | _, .conj φ ψ => congrArg₂ RelAPC2Form.conj (relAPC2Form_subst_var φ) (relAPC2Form_subst_var ψ)
  | _, .disj φ ψ => congrArg₂ RelAPC2Form.disj (relAPC2Form_subst_var φ) (relAPC2Form_subst_var ψ)
  | _, .impl φ ψ => congrArg₂ RelAPC2Form.impl (relAPC2Form_subst_var φ) (relAPC2Form_subst_var ψ)
  | _, .exB t φ => by
      simp only [RelAPC2Form.subst, relAPC2Term_subst_var, liftRelSubst2_var, relAPC2Form_subst_var]
  | _, .allB t φ => by
      simp only [RelAPC2Form.subst, relAPC2Term_subst_var, liftRelSubst2_var, relAPC2Form_subst_var]
  | _, .exSharp t φ => by
      simp only [RelAPC2Form.subst, relAPC2Term_subst_var, liftRelSubst2_var, relAPC2Form_subst_var]
  | _, .allSharp t φ => by
      simp only [RelAPC2Form.subst, relAPC2Term_subst_var, liftRelSubst2_var, relAPC2Form_subst_var]

/-- Embed every `S12AlphaProof` derivation into `RelAPC2Proof`. -/
def s12Alpha_to_relAPC2 : ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
    S12AlphaProof ctx Γ Δ → RelAPC2Proof (Γ.map RelAPC2Form.ofRelBuss) (Δ.map RelAPC2Form.ofRelBuss)
  | _, _, _, .ax _ _ φ _ _ hΓ hΔ =>
      .ax (.ofRelBuss φ) (List.mem_map.mpr ⟨φ, hΓ, rfl⟩) (List.mem_map.mpr ⟨φ, hΔ, rfl⟩)
  | _, _, _, .botL _ _ _ => .botL _ _
  | _, _, _, .topR _ _ _ => .topR _ _
  | _, _, _, @RelProof.basicAx _ _ Γ Δ φ hb _ => by
      simpa only [List.map_cons, relAPC2Form_subst_var] using
        RelAPC2Proof.basicAx (Γ.map RelAPC2Form.ofRelBuss) (Δ.map RelAPC2Form.ofRelBuss)
          (.ofRelBasic RelAPC2Term.var hb)
  | _, _, _, .weakenL Γ Δ φ _ h =>
      .weaken (fun _ hm => List.mem_cons_of_mem _ hm) (fun _ hm => hm) (s12Alpha_to_relAPC2 h)
  | _, _, _, .weakenR Γ Δ φ _ h =>
      .weaken (fun _ hm => hm) (fun _ hm => List.mem_cons_of_mem _ hm) (s12Alpha_to_relAPC2 h)
  | _, _, _, .exchangeL Δ hp h =>
      .weaken (fun _ hm => by
        obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨ψ, hp.mem_iff.mp hψ, rfl⟩) (fun _ hm => hm) (s12Alpha_to_relAPC2 h)
  | _, _, _, .exchangeR Γ hp h =>
      .weaken (fun _ hm => hm) (fun _ hm => by
        obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨ψ, hp.mem_iff.mp hψ, rfl⟩) (s12Alpha_to_relAPC2 h)
  | _, _, _, .contractL _ _ _ h =>
      .weaken (fun _ hm => by
        rcases List.mem_cons.mp hm with rfl | h1
        · exact List.mem_cons_self
        · exact h1) (fun _ hm => hm) (s12Alpha_to_relAPC2 h)
  | _, _, _, .contractR _ _ _ h =>
      .weaken (fun _ hm => hm) (fun _ hm => by
        rcases List.mem_cons.mp hm with rfl | h1
        · exact List.mem_cons_self
        · exact h1) (s12Alpha_to_relAPC2 h)
  | _, _, _, .negL Γ Δ φ _ h => .negL _ _ _ (s12Alpha_to_relAPC2 h)
  | _, _, _, .negR Γ Δ φ _ h => .negR _ _ _ (s12Alpha_to_relAPC2 h)
  | _, _, _, .conjL Γ Δ φ ψ h => .conjL _ _ _ _ (s12Alpha_to_relAPC2 h)
  | _, _, _, .conjR Γ Δ φ ψ _ h₁ h₂ =>
      .conjR _ _ _ _ (s12Alpha_to_relAPC2 h₁) (s12Alpha_to_relAPC2 h₂)
  | _, _, _, .disjL Γ Δ φ ψ _ h₁ h₂ =>
      .disjL _ _ _ _ (s12Alpha_to_relAPC2 h₁) (s12Alpha_to_relAPC2 h₂)
  | _, _, _, .disjR Γ Δ φ ψ _ h => .disjR _ _ _ _ (s12Alpha_to_relAPC2 h)
  | _, _, _, .implL Γ Δ φ ψ _ h₁ h₂ =>
      .implL _ _ _ _ (s12Alpha_to_relAPC2 h₁) (s12Alpha_to_relAPC2 h₂)
  | _, _, _, .implR Γ Δ φ ψ _ h => .implR _ _ _ _ (s12Alpha_to_relAPC2 h)
  | _, _, _, .eqSubst t₁ t₂ φ _ => by
      simpa only [List.map_cons, List.map_nil, RelAPC2Form.ofRelBuss, ofRelBuss_substOne] using
        RelAPC2Proof.eqSubst (.ofRelPV1 t₁) (.ofRelPV1 t₂) (.ofRelBuss φ)
  | _, _, _, .cut Γ Δ χ _ h₁ h₂ =>
      .cut _ _ (.ofRelBuss χ) (s12Alpha_to_relAPC2 h₁) (s12Alpha_to_relAPC2 h₂)
  | _, _, _, .pind Γ Δ φ hok t h0 hs => by
      have h0' := s12Alpha_to_relAPC2 h0
      have hs' := s12Alpha_to_relAPC2 hs
      simp only [List.map_cons, ofRelBuss_substOne] at h0'
      simp only [List.map_cons, RelAPC2Form.ofRelBuss, RelAPC2Term.ofRelPV1,
        ofRelBuss_substZeroHalf, map_ofRelBuss_rename] at hs'
      have hp := RelAPC2Proof.pind _ _ (.ofRelBuss φ) (Or.inr ⟨φ, rfl, hok⟩) (.ofRelPV1 t) h0' hs'
      simpa only [List.map_cons, ofRelBuss_substOne] using hp
  | _, _, _, .ind _ _ _ hok _ _ _ => False.elim (by cases hok.1)
  | _, _, _, .exBL Γ Δ t φ _ h => by
      have h' := s12Alpha_to_relAPC2 h
      simp only [List.map_cons, RelAPC2Form.ofRelBuss, RelAPC2Term.ofRelPV1,
        weakenRelTerm, ofRelPV1_rename, map_ofRelBuss_rename] at h'
      exact .exBL _ _ (.ofRelPV1 t) (.ofRelBuss φ) h'
  | _, _, _, .exBR Γ Δ t u φ _ h₁ h₂ => by
      have h₁' := s12Alpha_to_relAPC2 h₁
      have h₂' := s12Alpha_to_relAPC2 h₂
      simp only [List.map_cons, RelAPC2Form.ofRelBuss, ofRelBuss_substOne] at h₁' h₂'
      exact .exBR _ _ (.ofRelPV1 t) (.ofRelPV1 u) (.ofRelBuss φ) h₁' h₂'
  | _, _, _, .allBR Γ Δ t φ _ h => by
      have h' := s12Alpha_to_relAPC2 h
      simp only [List.map_cons, RelAPC2Form.ofRelBuss, RelAPC2Term.ofRelPV1,
        weakenRelTerm, ofRelPV1_rename, map_ofRelBuss_rename] at h'
      exact .allBR _ _ (.ofRelPV1 t) (.ofRelBuss φ) h'
  | _, _, _, .exSharpL Γ Δ t φ _ h => by
      have h' := s12Alpha_to_relAPC2 h
      simp only [List.map_cons, RelAPC2Form.ofRelBuss, RelAPC2Term.ofRelPV1,
        relBitLenTerm, weakenRelTerm, ofRelPV1_rename, map_ofRelBuss_rename] at h'
      exact .exSharpL _ _ (.ofRelPV1 t) (.ofRelBuss φ) h'
  | _, _, _, .exSharpR Γ Δ t u φ _ h₁ h₂ => by
      have h₁' := s12Alpha_to_relAPC2 h₁
      have h₂' := s12Alpha_to_relAPC2 h₂
      simp only [List.map_cons, RelAPC2Form.ofRelBuss, RelAPC2Term.ofRelPV1,
        relBitLenTerm, ofRelBuss_substOne] at h₁' h₂'
      exact .exSharpR _ _ (.ofRelPV1 t) (.ofRelPV1 u) (.ofRelBuss φ) h₁' h₂'
  | _, _, _, .allSharpL Γ Δ t u φ _ h₁ h₂ => by
      have h₁' := s12Alpha_to_relAPC2 h₁
      have h₂' := s12Alpha_to_relAPC2 h₂
      simp only [List.map_cons, RelAPC2Form.ofRelBuss, RelAPC2Term.ofRelPV1,
        relBitLenTerm, ofRelBuss_substOne] at h₁' h₂'
      exact .allSharpL _ _ (.ofRelPV1 t) (.ofRelPV1 u) (.ofRelBuss φ) h₁' h₂'
  | _, _, _, .allSharpR Γ Δ t φ _ h => by
      have h' := s12Alpha_to_relAPC2 h
      simp only [List.map_cons, RelAPC2Form.ofRelBuss, RelAPC2Term.ofRelPV1,
        relBitLenTerm, weakenRelTerm, ofRelPV1_rename, map_ofRelBuss_rename] at h'
      exact .allSharpR _ _ (.ofRelPV1 t) (.ofRelBuss φ) h'

end PNP.RelativizedAPC2Core
