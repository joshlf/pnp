import PNP.KPTStudentTeacherCore

/-!
# Sharply Bounded Formulas, `Σᵇ₁`, `PV₁`-Computable `PLS`, & `T¹₂` Totality (`T12PLSCore`)

This module is Part 2 of the `PV₁` `KPT` Student–Teacher witnessing and `T¹₂` ↔ `PLS` suite
(`PNP.KPTStudentTeacherCore` → `PNP.T12PLSCore` → `PNP.KPTStudentTeacherAndT12PLS`).

## Contents

- **Sharply Bounded Formulas (`PV1SharpFormula`, `Σᵇ₀`):** Quantifier-free pure `PV₁` formulas
  closed under sharply bounded quantifiers `∀ y ≤ |b|` and `∃ y ≤ |b|`, compiled constructively
  to `PV₁` indicator functions (`PV1SharpFormula.toFunc`) and witness/counterexample finders
  (`sExWitnessTerm`, `sAllCounterexTerm`).
- **Bounded Existential Formulas (`Sigma1bFormula`, `Σᵇ₁`):** Sharply bounded formulas closed
  under conjunction, disjunction, and bounded existential quantification `∃ y ≤ b`, with canonical
  polynomial witness bounds (`witBound`) and `PV₁`-decidable witness checkers (`checkWitForm`).
- **`PV₁`-Computable Polynomial Local Search (`PV1PLSInstance`):** Syntactically feasibility-capped
  local search instances (`init`, `next`, `cost`, `proj`), semantic totality (`pls_has_local_opt`),
  and clocked `BinaryMachine` compilation (`pls_compiles_to_bm`).
- **Syntactic `T¹₂` Sequent Calculus & Buss–Krajíček Direction 1 (`T12Proof`):** Defines the
  finitary sequent calculus `T12Proof` with `Σᵇ₁`-cut and full linear `Σᵇ₁-IND`, and proves
  `pls_totality_provable_in_t12`: every `PV1PLSInstance` has a concrete `T12Proof` of totality.

## Scope Note

`T12Proof` formalizes `T¹₂` over `PV1EqAx` plus explicit finitary order, minimum, and bitwise
complement axioms (`T12BasicAx`). No unrelativized separation (`FP ≠ PLS` or `P ≠ NP`) is claimed.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KPTStudentTeacherAndT12PLS

open PNP.PV1BoundedArithmetic
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
open PNP.ClockedSearch

/-! ## Section 3: Sharply Bounded Formulas, `Σᵇ₁`, `PV₁`-Computable `PLS`, & `T¹₂` Soundness

This section builds the bounded arithmetic fragment `T¹₂` and `PV₁`-computable Polynomial Local
Search (`PLS`) instances over pure `PV₁` terms (`b = false`):
- `PV1SharpFormula` (`Σᵇ₀`): quantifier-free `PV₁` formulas closed under sharply bounded
  quantifiers `∀ y ≤ |b|` and `∃ y ≤ |b|`, compiled constructively to `PV₁` characteristic
  functions and witness/counterexample finders.
- `Sigma1bFormula` (`Σᵇ₁`): sharply bounded formulas closed under conjunction, disjunction, and
  bounded existential quantification `∃ y ≤ b`, with canonical `PV₁` witness checkers and
  polynomial witness bounds.
- `PV1PLSInstance`: polynomial-time `PV₁` local-search problems with syntactic feasibility capping
  via `minTerm`, totality (`pls_has_local_opt`), and `BinaryMachine` compilation
  (`pls_compiles_to_bm`).
- `T12Proof`: finitary Gentzen sequent calculus for `T¹₂` with `Σᵇ₁`-cut and full linear
  `Σᵇ₁-IND`, together with Buss–Krajíček (1994) Direction 1 (`pls_totality_provable_in_t12`). -/

/-- Successor term `t + 1` built from `succPV1`. -/
def succTerm {b : Bool} {ctx : Nat} (t : PV1Term b ctx) : PV1Term b ctx :=
  .app succPV1 (vec1 t)

/-- Predecessor term `t - 1` built from `predPV1`. -/
def predTerm {b : Bool} {ctx : Nat} (t : PV1Term b ctx) : PV1Term b ctx :=
  .app predPV1 (vec1 t)

/-- Binary bit-length term `|t|` built from `bitLenPV1`. -/
def bitLenTerm {b : Bool} {ctx : Nat} (t : PV1Term b ctx) : PV1Term b ctx :=
  .app bitLenPV1 (vec1 t)

/-- Self-delimiting binary pairing term `⟨t₁, t₂⟩` built from `pairPV1`. -/
def pairTerm {b : Bool} {ctx : Nat} (t₁ t₂ : PV1Term b ctx) : PV1Term b ctx :=
  .app pairPV1 (vec2 t₁ t₂)

/-- First projection term `fst(t)` built from `fstPV1`. -/
def fstTerm {b : Bool} {ctx : Nat} (t : PV1Term b ctx) : PV1Term b ctx :=
  .app fstPV1 (vec1 t)

/-- Second projection term `snd(t)` built from `sndPV1`. -/
def sndTerm {b : Bool} {ctx : Nat} (t : PV1Term b ctx) : PV1Term b ctx :=
  .app sndPV1 (vec1 t)

/-- Fixed-width bitwise complement term `(2^|c| - 1) - a` built from `bitNotLenPV1`. -/
def bitNotLenTerm {b : Bool} {ctx : Nat} (c a : PV1Term b ctx) : PV1Term b ctx :=
  .app bitNotLenPV1 (vec2 c a)

/-- Lexicographic cost-packing term `hi * 2^|wRef| + lo` built from `packCostPV1`. -/
def packCostTerm {b : Bool} {ctx : Nat} (wRef hi lo : PV1Term b ctx) : PV1Term b ctx :=
  .app packCostPV1 (vec3 wRef hi lo)

/-- Maximum term `max(t₁, t₂)` built from `max2Func`. -/
def maxTerm {b : Bool} {ctx : Nat} (t₁ t₂ : PV1Term b ctx) : PV1Term b ctx :=
  .app max2Func (vec2 t₁ t₂)

/-- Evaluation of `succTerm`. -/
@[simp] theorem evalTerm_succTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term b ctx) : evalTerm α ρ (succTerm t) = evalTerm α ρ t + 1 :=
  evalPV1_succPV1 α (fun _ => evalTerm α ρ t)

/-- Evaluation of `predTerm`. -/
@[simp] theorem evalTerm_predTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term b ctx) : evalTerm α ρ (predTerm t) = evalTerm α ρ t - 1 :=
  evalPV1_predPV1 α (fun _ => evalTerm α ρ t)

/-- Evaluation of `bitLenTerm`. -/
@[simp] theorem evalTerm_bitLenTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term b ctx) : evalTerm α ρ (bitLenTerm t) = bitLen (evalTerm α ρ t) :=
  evalPV1_bitLenPV1 α (fun _ => evalTerm α ρ t)

/-- Evaluation of `pairTerm`. -/
@[simp] theorem evalTerm_pairTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (t₁ t₂ : PV1Term b ctx) :
    evalTerm α ρ (pairTerm t₁ t₂) = pairNat (evalTerm α ρ t₁) (evalTerm α ρ t₂) := by
  simp only [pairTerm, evalTerm, evalPV1_pairPV1, vec2, Fin.val_zero, Fin.val_one, ↓reduceIte,
    Nat.one_ne_zero]

/-- Evaluation of `fstTerm`. -/
@[simp] theorem evalTerm_fstTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term b ctx) : evalTerm α ρ (fstTerm t) = fstNat (evalTerm α ρ t) :=
  evalPV1_fstPV1 α (fun _ => evalTerm α ρ t)

/-- Evaluation of `sndTerm`. -/
@[simp] theorem evalTerm_sndTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term b ctx) : evalTerm α ρ (sndTerm t) = sndNat (evalTerm α ρ t) :=
  evalPV1_sndPV1 α (fun _ => evalTerm α ρ t)

/-- Evaluation of `maxTerm`. -/
@[simp] theorem evalTerm_maxTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (t₁ t₂ : PV1Term b ctx) :
    evalTerm α ρ (maxTerm t₁ t₂) = Nat.max (evalTerm α ρ t₁) (evalTerm α ρ t₂) := by
  simp only [maxTerm, evalTerm, evalPV1_max2Func, vec2, Fin.val_zero, Fin.val_one, ↓reduceIte,
    Nat.one_ne_zero]

/-- Evaluation of `minTerm`. -/
@[simp] theorem evalTerm_minTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (t₁ t₂ : PV1Term b ctx) :
    evalTerm α ρ (minTerm t₁ t₂) = Nat.min (evalTerm α ρ t₁) (evalTerm α ρ t₂) := by
  simp only [minTerm, condTerm, evalTerm, evalPV1, vec3, vec2, Fin.val_zero, Fin.val_one,
    Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]
  by_cases h : evalTerm α ρ t₁ ≤ evalTerm α ρ t₂
  · simp only [h, ↓reduceIte, Nat.one_ne_zero]; exact (nat_min_eq_left h).symm
  · simp only [h, ↓reduceIte]; exact (nat_min_eq_right (Nat.le_of_not_ge h)).symm

/-- Evaluation of `bitNotLenTerm`. -/
theorem evalTerm_bitNotLenTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (c a : PV1Term b ctx) (hle : evalTerm α ρ a ≤ evalTerm α ρ c) :
    evalTerm α ρ (bitNotLenTerm c a) =
      onesWord (bitLen (evalTerm α ρ c)) - evalTerm α ρ a := by
  have hv : (fun j : Fin 2 => evalTerm α ρ (vec2 c a j)) =
      vec2 (evalTerm α ρ c) (evalTerm α ρ a) := by
    funext j; fin_cases j <;> rfl
  simp only [bitNotLenTerm, evalTerm, hv]
  have hones : evalTerm α ρ a ≤ onesWord (bitLen (evalTerm α ρ c)) := by
    have hlt := lt_two_pow_bitLen (evalTerm α ρ c)
    simp only [onesWord]; omega
  exact evalPV1_bitNotLenPV1 α (evalTerm α ρ c) (evalTerm α ρ a) hones

/-- Evaluation of `packCostTerm`. -/
theorem evalTerm_packCostTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (wRef hi lo : PV1Term b ctx) (hlo : evalTerm α ρ lo < 2 ^ bitLen (evalTerm α ρ wRef)) :
    evalTerm α ρ (packCostTerm wRef hi lo) =
      evalTerm α ρ hi * 2 ^ bitLen (evalTerm α ρ wRef) + evalTerm α ρ lo := by
  have hv : (fun j : Fin 3 => evalTerm α ρ (vec3 wRef hi lo j)) =
      vec3 (evalTerm α ρ wRef) (evalTerm α ρ hi) (evalTerm α ρ lo) := by
    funext j; fin_cases j <;> rfl
  simp only [packCostTerm, evalTerm, hv]
  exact evalPV1_packCostPV1 α (evalTerm α ρ wRef) (evalTerm α ρ hi) (evalTerm α ρ lo)
    (bitLen_le_iff_lt_two_pow.mpr hlo)

/-- Pure-evaluation form of `evalTerm_subst`. -/
theorem evalTermPure_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (ρ : Fin ctx₂ → Nat) (t : PV1Term false ctx₁) :
    evalTermPure ρ (t.subst σ) = evalTermPure (fun i => evalTermPure ρ (σ i)) t :=
  evalTerm_subst defaultOracleFamily σ ρ t

/-- Pure-evaluation form of `evalTerm_rename`. -/
theorem evalTermPure_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (ρ : Fin ctx₂ → Nat) (t : PV1Term false ctx₁) :
    evalTermPure ρ (t.rename r) = evalTermPure (fun i => ρ (r i)) t :=
  evalTerm_rename defaultOracleFamily r ρ t

/-- Pure-evaluation form of `evalTerm_substOne`. -/
theorem evalTermPure_substOne {ctx : Nat} (ρ : Fin ctx → Nat)
    (s : PV1Term false ctx) (t : PV1Term false (ctx + 1)) :
    evalTermPure ρ (t.subst (substOne s)) = evalTermPure (consEnv (evalTermPure ρ s) ρ) t :=
  evalTerm_substOne defaultOracleFamily ρ s t

/-- Pure-evaluation form of `evalTerm_weaken`. -/
theorem evalTermPure_weaken {ctx : Nat} (v : Nat) (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure (consEnv v ρ) (t.rename Fin.succ) = evalTermPure ρ t :=
  evalTerm_weaken defaultOracleFamily v ρ t

/-- Syntactic fusion of `PV1Term.subst` after `PV1Term.rename`. -/
theorem PV1Term.subst_rename {b : Bool} {ctx₁ ctx₂ ctx₃ : Nat}
    (r : Fin ctx₁ → Fin ctx₂) (σ : Fin ctx₂ → PV1Term b ctx₃) :
    ∀ t : PV1Term b ctx₁, (t.rename r).subst σ = t.subst (fun i => σ (r i))
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename, PV1Term.subst]
      congr 1; funext j; exact PV1Term.subst_rename r σ (args j)

/-- Syntactic identity substitution `PV1Term.subst PV1Term.var = id`. -/
theorem PV1Term.subst_var {b : Bool} {ctx : Nat} :
    ∀ t : PV1Term b ctx, t.subst PV1Term.var = t
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.subst]
      congr 1; funext j; exact PV1Term.subst_var (args j)

/-- Syntactic fusion of two renamings on a `PV1Term`. -/
theorem PV1Term.rename_rename {b : Bool} {ctx₁ ctx₂ ctx₃ : Nat}
    (r₁ : Fin ctx₁ → Fin ctx₂) (r₂ : Fin ctx₂ → Fin ctx₃) :
    ∀ t : PV1Term b ctx₁, (t.rename r₁).rename r₂ = t.rename (fun i => r₂ (r₁ i))
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename]
      congr 1; funext j; exact PV1Term.rename_rename r₁ r₂ (args j)

/-- Syntactic cancellation `(t.rename Fin.succ).subst (substOne u) = t`. -/
theorem PV1Term.subst_rename_succ_substOne {b : Bool} {ctx : Nat}
    (u : PV1Term b ctx) (t : PV1Term b ctx) :
    (t.rename Fin.succ).subst (substOne u) = t := by
  rw [PV1Term.subst_rename]; exact PV1Term.subst_var t

/-- Polynomial `PV₁` upper bound `termUpperBound B t` dominating `t(y, ρ)` for all `y ≤ B(ρ)`. -/
def termUpperBound {ctx : Nat} (B : PV1Term false ctx) (t : PV1Term false (ctx + 1)) :
    PV1Term false ctx :=
  .app (polyBoundFunc (b := false) (ctx + 1) (lenPoly t.toFunc)) (Fin.cases B PV1Term.var)

/-- Uniform upper-bound soundness: `y ≤ B(ρ) → t(y, ρ) ≤ termUpperBound B t ρ`. -/
theorem evalTermPure_le_termUpperBound {ctx : Nat} (ρ : Fin ctx → Nat)
    (B : PV1Term false ctx) (t : PV1Term false (ctx + 1)) {y : Nat}
    (hy : y ≤ evalTermPure ρ B) :
    evalTermPure (consEnv y ρ) t ≤ evalTermPure ρ (termUpperBound B t) := by
  have h1 : evalTermPure (consEnv y ρ) t = evalPV1Pure t.toFunc (consEnv y ρ) :=
    (evalPV1_termToFunc defaultOracleFamily (consEnv y ρ) t).symm
  rw [h1]
  have hle1 : evalPV1Pure t.toFunc (consEnv y ρ) ≤
      evalPV1Pure (polyBoundFunc (b := false) (ctx + 1) (lenPoly t.toFunc)) (consEnv y ρ) :=
    le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily (lenPoly t.toFunc)
      (pv1_poly_bitLen t.toFunc (consEnv y ρ))
  have hle2 : evalPV1Pure (polyBoundFunc (b := false) (ctx + 1) (lenPoly t.toFunc)) (consEnv y ρ) ≤
      evalPV1Pure (polyBoundFunc (b := false) (ctx + 1) (lenPoly t.toFunc))
        (consEnv (evalTermPure ρ B) ρ) :=
    evalPV1_polyBoundFunc_mono defaultOracleFamily (lenPoly t.toFunc) fun i => by
      cases i using Fin.cases with
      | zero => exact hy
      | succ j => exact Nat.le_refl _
  have harg : (fun i => evalTermPure ρ (Fin.cases B PV1Term.var i)) =
      consEnv (evalTermPure ρ B) ρ := by
    funext i; cases i using Fin.cases <;> rfl
  change _ ≤ evalPV1Pure (polyBoundFunc (b := false) (ctx + 1) (lenPoly t.toFunc))
    (fun i => evalTermPure ρ (Fin.cases B PV1Term.var i))
  rw [harg]
  exact Nat.le_trans hle1 hle2

/-- Sharply bounded (`Σᵇ₀`) formulas over pure `PV₁` terms: closed under Boolean connectives and
sharply bounded quantifiers `∀ y ≤ |b|` and `∃ y ≤ |b|`. -/
inductive PV1SharpFormula : Nat → Type
  | bot {ctx : Nat} : PV1SharpFormula ctx
  | top {ctx : Nat} : PV1SharpFormula ctx
  | eq {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PV1SharpFormula ctx
  | le {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PV1SharpFormula ctx
  | neg {ctx : Nat} (φ : PV1SharpFormula ctx) : PV1SharpFormula ctx
  | conj {ctx : Nat} (φ ψ : PV1SharpFormula ctx) : PV1SharpFormula ctx
  | disj {ctx : Nat} (φ ψ : PV1SharpFormula ctx) : PV1SharpFormula ctx
  | impl {ctx : Nat} (φ ψ : PV1SharpFormula ctx) : PV1SharpFormula ctx
  | sAll {ctx : Nat} (b : PV1Term false ctx) (φ : PV1SharpFormula (ctx + 1)) : PV1SharpFormula ctx
  | sEx {ctx : Nat} (b : PV1Term false ctx) (φ : PV1SharpFormula (ctx + 1)) : PV1SharpFormula ctx

/-- Embed a quantifier-free pure `PV₁` formula into `PV1SharpFormula`. -/
def PV1SharpFormula.ofQF {ctx : Nat} : PV1QFFormula false ctx → PV1SharpFormula ctx
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq t₁ t₂
  | .le t₁ t₂ => .le t₁ t₂
  | .neg φ => .neg (ofQF φ)
  | .conj φ ψ => .conj (ofQF φ) (ofQF ψ)
  | .disj φ ψ => .disj (ofQF φ) (ofQF ψ)
  | .impl φ ψ => .impl (ofQF φ) (ofQF ψ)

/-- Standard Boolean semantics of a sharply bounded `PV1SharpFormula`. -/
def evalSharp {ctx : Nat} (ρ : Fin ctx → Nat) : PV1SharpFormula ctx → Bool
  | .bot => false
  | .top => true
  | .eq t₁ t₂ => decide (evalTermPure ρ t₁ = evalTermPure ρ t₂)
  | .le t₁ t₂ => decide (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂)
  | .neg φ => !evalSharp ρ φ
  | .conj φ ψ => evalSharp ρ φ && evalSharp ρ ψ
  | .disj φ ψ => evalSharp ρ φ || evalSharp ρ ψ
  | .impl φ ψ => !evalSharp ρ φ || evalSharp ρ ψ
  | .sAll b φ =>
      (List.range (bitLen (evalTermPure ρ b) + 1)).all (fun y => evalSharp (consEnv y ρ) φ)
  | .sEx b φ =>
      (List.range (bitLen (evalTermPure ρ b) + 1)).any (fun y => evalSharp (consEnv y ρ) φ)

/-- Embedding `PV1SharpFormula.ofQF` preserves quantifier-free evaluation identically. -/
theorem evalSharp_ofQF {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ φ : PV1QFFormula false ctx, evalSharp ρ (.ofQF φ) = evalQFPure ρ φ
  | .bot => rfl
  | .top => rfl
  | .eq _ _ => rfl
  | .le _ _ => rfl
  | .neg φ => by simp only [PV1SharpFormula.ofQF, evalSharp, evalQFPure, evalQF, evalSharp_ofQF]
  | .conj φ ψ => by
      simp only [PV1SharpFormula.ofQF, evalSharp, evalQFPure, evalQF, evalSharp_ofQF]
  | .disj φ ψ => by
      simp only [PV1SharpFormula.ofQF, evalSharp, evalQFPure, evalQF, evalSharp_ofQF]
  | .impl φ ψ => by
      simp only [PV1SharpFormula.ofQF, evalSharp, evalQFPure, evalQF, evalSharp_ofQF]

/-- Universal sharply bounded quantifier characterization (`evalSharp_sAll_iff`). -/
theorem evalSharp_sAll_iff {ctx : Nat} (ρ : Fin ctx → Nat)
    (b : PV1Term false ctx) (φ : PV1SharpFormula (ctx + 1)) :
    evalSharp ρ (.sAll b φ) = true ↔
      ∀ y ≤ bitLen (evalTermPure ρ b), evalSharp (consEnv y ρ) φ = true := by
  simp only [evalSharp, List.all_eq_true, List.mem_range]
  constructor
  · intro h y hy; exact h y (Nat.lt_succ_of_le hy)
  · intro h y hy; exact h y (Nat.le_of_lt_succ hy)

/-- Existential sharply bounded quantifier characterization (`evalSharp_sEx_iff`). -/
theorem evalSharp_sEx_iff {ctx : Nat} (ρ : Fin ctx → Nat)
    (b : PV1Term false ctx) (φ : PV1SharpFormula (ctx + 1)) :
    evalSharp ρ (.sEx b φ) = true ↔
      ∃ y ≤ bitLen (evalTermPure ρ b), evalSharp (consEnv y ρ) φ = true := by
  simp only [evalSharp, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨y, hy, hφ⟩; exact ⟨y, Nat.le_of_lt_succ hy, hφ⟩
  · rintro ⟨y, hy, hφ⟩; exact ⟨y, Nat.lt_succ_of_le hy, hφ⟩

/-- Rename variables in a `PV1SharpFormula`. -/
def PV1SharpFormula.rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) :
    PV1SharpFormula ctx₁ → PV1SharpFormula ctx₂
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq (t₁.rename r) (t₂.rename r)
  | .le t₁ t₂ => .le (t₁.rename r) (t₂.rename r)
  | .neg φ => .neg (φ.rename r)
  | .conj φ ψ => .conj (φ.rename r) (ψ.rename r)
  | .disj φ ψ => .disj (φ.rename r) (ψ.rename r)
  | .impl φ ψ => .impl (φ.rename r) (ψ.rename r)
  | .sAll b φ => .sAll (b.rename r) (φ.rename (liftRen r))
  | .sEx b φ => .sEx (b.rename r) (φ.rename (liftRen r))

/-- Substitute pure `PV₁` terms into a `PV1SharpFormula`. -/
def PV1SharpFormula.subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) :
    PV1SharpFormula ctx₁ → PV1SharpFormula ctx₂
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq (t₁.subst σ) (t₂.subst σ)
  | .le t₁ t₂ => .le (t₁.subst σ) (t₂.subst σ)
  | .neg φ => .neg (φ.subst σ)
  | .conj φ ψ => .conj (φ.subst σ) (ψ.subst σ)
  | .disj φ ψ => .disj (φ.subst σ) (ψ.subst σ)
  | .impl φ ψ => .impl (φ.subst σ) (ψ.subst σ)
  | .sAll b φ => .sAll (b.subst σ) (φ.subst (liftSubst σ))
  | .sEx b φ => .sEx (b.subst σ) (φ.subst (liftSubst σ))

/-- Evaluating a renamed `PV1SharpFormula` equals evaluating in the pulled-back environment. -/
theorem evalSharp_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat) :
    ∀ φ : PV1SharpFormula ctx₁, evalSharp ρ (φ.rename r) = evalSharp (fun i => ρ (r i)) φ
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => by simp only [PV1SharpFormula.rename, evalSharp, evalTermPure_rename]
  | .le t₁ t₂ => by simp only [PV1SharpFormula.rename, evalSharp, evalTermPure_rename]
  | .neg φ => by simp only [PV1SharpFormula.rename, evalSharp, evalSharp_rename]
  | .conj φ ψ => by simp only [PV1SharpFormula.rename, evalSharp, evalSharp_rename]
  | .disj φ ψ => by simp only [PV1SharpFormula.rename, evalSharp, evalSharp_rename]
  | .impl φ ψ => by simp only [PV1SharpFormula.rename, evalSharp, evalSharp_rename]
  | .sAll b φ => by
      simp only [PV1SharpFormula.rename, evalSharp, evalTermPure_rename]
      congr 1; funext y
      rw [evalSharp_rename]
      congr 1; funext i; cases i using Fin.cases <;> rfl
  | .sEx b φ => by
      simp only [PV1SharpFormula.rename, evalSharp, evalTermPure_rename]
      congr 1; funext y
      rw [evalSharp_rename]
      congr 1; funext i; cases i using Fin.cases <;> rfl

/-- Weakening a `PV1SharpFormula` by `Fin.succ` ignores the prepended variable. -/
theorem evalSharp_weaken {ctx : Nat} (v : Nat) (ρ : Fin ctx → Nat) (φ : PV1SharpFormula ctx) :
    evalSharp (consEnv v ρ) (φ.rename Fin.succ) = evalSharp ρ φ :=
  evalSharp_rename Fin.succ (consEnv v ρ) φ

/-- Evaluating a substituted `PV1SharpFormula` equals evaluating in the substituted environment. -/
theorem evalSharp_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) (ρ : Fin ctx₂ → Nat) :
    ∀ φ : PV1SharpFormula ctx₁,
      evalSharp ρ (φ.subst σ) = evalSharp (fun i => evalTermPure ρ (σ i)) φ
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => by simp only [PV1SharpFormula.subst, evalSharp, evalTermPure_subst]
  | .le t₁ t₂ => by simp only [PV1SharpFormula.subst, evalSharp, evalTermPure_subst]
  | .neg φ => by simp only [PV1SharpFormula.subst, evalSharp, evalSharp_subst]
  | .conj φ ψ => by simp only [PV1SharpFormula.subst, evalSharp, evalSharp_subst]
  | .disj φ ψ => by simp only [PV1SharpFormula.subst, evalSharp, evalSharp_subst]
  | .impl φ ψ => by simp only [PV1SharpFormula.subst, evalSharp, evalSharp_subst]
  | .sAll b φ => by
      simp only [PV1SharpFormula.subst, evalSharp, evalTermPure_subst]
      congr 1; funext y
      rw [evalSharp_subst]
      congr 1; funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => exact evalTermPure_weaken y ρ (σ j)
  | .sEx b φ => by
      simp only [PV1SharpFormula.subst, evalSharp, evalTermPure_subst]
      congr 1; funext y
      rw [evalSharp_subst]
      congr 1; funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => exact evalTermPure_weaken y ρ (σ j)

/-- Single-variable substitution on `PV1SharpFormula`. -/
theorem evalSharp_substOne {ctx : Nat} (ρ : Fin ctx → Nat)
    (s : PV1Term false ctx) (φ : PV1SharpFormula (ctx + 1)) :
    evalSharp ρ (φ.subst (substOne s)) = evalSharp (consEnv (evalTermPure ρ s) ρ) φ := by
  rw [evalSharp_subst]
  congr 1; funext i; cases i using Fin.cases <;> rfl

/-- Syntactic fusion of `subst` after `rename` on `PV1SharpFormula`. -/
theorem PV1SharpFormula.subst_rename {ctx₁ ctx₂ ctx₃ : Nat}
    (r : Fin ctx₁ → Fin ctx₂) (σ : Fin ctx₂ → PV1Term false ctx₃) :
    ∀ φ : PV1SharpFormula ctx₁, (φ.rename r).subst σ = φ.subst (fun i => σ (r i))
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => by simp only [PV1SharpFormula.rename, PV1SharpFormula.subst, PV1Term.subst_rename]
  | .le t₁ t₂ => by simp only [PV1SharpFormula.rename, PV1SharpFormula.subst, PV1Term.subst_rename]
  | .neg φ => by simp only [PV1SharpFormula.rename, PV1SharpFormula.subst, PV1SharpFormula.subst_rename]
  | .conj φ ψ => by simp only [PV1SharpFormula.rename, PV1SharpFormula.subst, PV1SharpFormula.subst_rename]
  | .disj φ ψ => by simp only [PV1SharpFormula.rename, PV1SharpFormula.subst, PV1SharpFormula.subst_rename]
  | .impl φ ψ => by simp only [PV1SharpFormula.rename, PV1SharpFormula.subst, PV1SharpFormula.subst_rename]
  | .sAll b φ => by
      simp only [PV1SharpFormula.rename, PV1SharpFormula.subst, PV1Term.subst_rename,
        PV1SharpFormula.subst_rename]
      congr 1; congr 1; funext i; cases i using Fin.cases <;> rfl
  | .sEx b φ => by
      simp only [PV1SharpFormula.rename, PV1SharpFormula.subst, PV1Term.subst_rename,
        PV1SharpFormula.subst_rename]
      congr 1; congr 1; funext i; cases i using Fin.cases <;> rfl

/-- Syntactic identity substitution `PV1SharpFormula.subst PV1Term.var = id`. -/
theorem PV1SharpFormula.subst_var {ctx : Nat} :
    ∀ φ : PV1SharpFormula ctx, φ.subst PV1Term.var = φ
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => by simp only [PV1SharpFormula.subst, PV1Term.subst_var]
  | .le t₁ t₂ => by simp only [PV1SharpFormula.subst, PV1Term.subst_var]
  | .neg φ => by simp only [PV1SharpFormula.subst, PV1SharpFormula.subst_var]
  | .conj φ ψ => by simp only [PV1SharpFormula.subst, PV1SharpFormula.subst_var]
  | .disj φ ψ => by simp only [PV1SharpFormula.subst, PV1SharpFormula.subst_var]
  | .impl φ ψ => by simp only [PV1SharpFormula.subst, PV1SharpFormula.subst_var]
  | .sAll b φ => by
      simp only [PV1SharpFormula.subst, PV1Term.subst_var]
      have h : liftSubst (b := false) (PV1Term.var (ctx := ctx)) = PV1Term.var := by
        funext i; cases i using Fin.cases <;> rfl
      rw [h, PV1SharpFormula.subst_var]
  | .sEx b φ => by
      simp only [PV1SharpFormula.subst, PV1Term.subst_var]
      have h : liftSubst (b := false) (PV1Term.var (ctx := ctx)) = PV1Term.var := by
        funext i; cases i using Fin.cases <;> rfl
      rw [h, PV1SharpFormula.subst_var]

/-- Constructive `PV₁` sharply bounded search function `sharpFindFunc f`: on input `(x, ρ)`,
returns `0` if `f(y, ρ) = 0` for every `y ≤ bitLen x`, and otherwise returns `y + 1` for some
`y ≤ bitLen x` satisfying `f(y, ρ) ≠ 0`. -/
def sharpFindFunc {ctx : Nat} (f : PV1Func false (ctx + 1)) : PV1Func false (ctx + 1) :=
  let base : PV1Func false ctx :=
    .comp .cond (vec3 (.comp f (Fin.cases (.zero ctx) PV1Func.proj)) (oneFunc ctx) (.zero ctx))
  let lenCur : PV1Func false (ctx + 2) := .comp bitLenPV1 (vec1 (.proj 0))
  let curHit : PV1Func false (ctx + 2) :=
    .comp f (Fin.cases lenCur (fun i => .proj i.succ.succ))
  let step : PV1Func false (ctx + 2) :=
    .comp .cond (vec3 (.proj 1) (.proj 1)
      (.comp .cond (vec3 curHit (.comp succPV1 (vec1 lenCur)) (.zero (ctx + 2)))))
  let bnd : PV1Func false (ctx + 1) :=
    .comp succPV1 (vec1 (.comp bitLenPV1 (vec1 (.proj 0))))
  .lrn base step step bnd

/-- Specification of `sharpFindFunc`: returns `0` iff no `y ≤ bitLen x` hits `f(y, ρ) ≠ 0`, and
whenever nonzero returns `y + 1` for a hitting `y ≤ bitLen x`. -/
theorem evalPV1_sharpFindFunc {ctx : Nat} (f : PV1Func false (ctx + 1)) (ρ : Fin ctx → Nat) :
    ∀ x : Nat,
      let r := evalPV1Pure (sharpFindFunc f) (consEnv x ρ)
      r ≤ bitLen x + 1 ∧
      (r = 0 → ∀ y ≤ bitLen x, evalPV1Pure f (consEnv y ρ) = 0) ∧
      (r ≠ 0 → r - 1 ≤ bitLen x ∧ evalPV1Pure f (consEnv (r - 1) ρ) ≠ 0) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero =>
          have harg : (fun j : Fin (ctx + 1) => evalPV1 defaultOracleFamily
              (Fin.cases (PV1Func.zero (b := false) ctx) (PV1Func.proj (b := false)) j) ρ) =
              consEnv 0 ρ := by
            funext j; cases j using Fin.cases <;> rfl
          have hr : evalPV1Pure (sharpFindFunc f) (consEnv 0 ρ) =
              if evalPV1Pure f (consEnv 0 ρ) = 0 then 0 else 1 := by
            simp only [sharpFindFunc, evalPV1Pure, evalPV1, consEnv_zero, tailEnv_consEnv]
            rw [evalLRN]
            simp only [evalPV1, vec3, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
              Nat.one_ne_zero, Nat.reduceEqDiff, harg, evalPV1_oneFunc]
            rfl
          rw [hr, bitLen_zero]
          by_cases h0 : evalPV1Pure f (consEnv 0 ρ) = 0
          · simp only [h0, ↓reduceIte]
            refine ⟨by omega, fun _ y hy => ?_, fun h => (h rfl).elim⟩
            have hy0 : y = 0 := by omega
            subst hy0; exact h0
          · simp only [h0, ↓reduceIte]
            exact ⟨Nat.le_refl 1, fun h => (by cases h), fun _ => ⟨Nat.le_refl 0, h0⟩⟩
      | succ m =>
          let cur := m + 1
          have hdiv_lt : cur / 2 < cur := by omega
          obtain ⟨hprev_le, hprev_zero, hprev_nz⟩ := ih (cur / 2) hdiv_lt
          let prev := evalPV1Pure (sharpFindFunc f) (consEnv (cur / 2) ρ)
          have hlen_cur : bitLen cur = bitLen (cur / 2) + 1 := bitLen_pos (by omega)
          have hr_step : evalPV1Pure (sharpFindFunc f) (consEnv cur ρ) =
              if prev ≠ 0 then prev
              else if evalPV1Pure f (consEnv (bitLen cur) ρ) ≠ 0 then bitLen cur + 1 else 0 := by
            let base : PV1Func false ctx :=
              .comp .cond (vec3 (.comp f (Fin.cases (.zero ctx) PV1Func.proj))
                (oneFunc ctx) (.zero ctx))
            let lenCur : PV1Func false (ctx + 2) := .comp bitLenPV1 (vec1 (.proj 0))
            let curHit : PV1Func false (ctx + 2) :=
              .comp f (Fin.cases lenCur (fun i => .proj i.succ.succ))
            let step : PV1Func false (ctx + 2) :=
              .comp .cond (vec3 (.proj 1) (.proj 1)
                (.comp .cond (vec3 curHit (.comp succPV1 (vec1 lenCur)) (.zero (ctx + 2)))))
            let bnd : PV1Func false (ctx + 1) :=
              .comp succPV1 (vec1 (.comp bitLenPV1 (vec1 (.proj 0))))
            change evalLRN (evalPV1Pure base ρ)
              (fun c r => evalPV1Pure step (consEnv c (consEnv r ρ)))
              (fun c r => evalPV1Pure step (consEnv c (consEnv r ρ)))
              (fun c => evalPV1Pure bnd (consEnv c ρ)) (m + 1) = _
            rw [evalLRN_succ]
            have hacc : evalLRN (evalPV1Pure base ρ)
                (fun c r => evalPV1Pure step (consEnv c (consEnv r ρ)))
                (fun c r => evalPV1Pure step (consEnv c (consEnv r ρ)))
                (fun c => evalPV1Pure bnd (consEnv c ρ)) ((m + 1) / 2) = prev := rfl
            rw [hacc]
            have hbnd : evalPV1Pure bnd (consEnv cur ρ) = bitLen cur + 1 := by
              simp only [bnd, evalPV1Pure, evalPV1, evalPV1_succPV1, evalPV1_bitLenPV1, vec1,
                consEnv_zero]
            have harg : (fun j : Fin (ctx + 1) =>
                evalPV1 defaultOracleFamily
                  (Fin.cases lenCur (fun i => PV1Func.proj (b := false) i.succ.succ) j)
                  (consEnv cur (consEnv prev ρ))) = consEnv (bitLen cur) ρ := by
              funext j; cases j using Fin.cases with
              | zero =>
                  simp only [Fin.cases_zero, lenCur, evalPV1, evalPV1_bitLenPV1, vec1, consEnv_zero]
              | succ i => rfl
            have hstep : evalPV1Pure step (consEnv cur (consEnv prev ρ)) =
                if prev ≠ 0 then prev
                else if evalPV1Pure f (consEnv (bitLen cur) ρ) ≠ 0 then bitLen cur + 1 else 0 := by
              have h1 : consEnv cur (consEnv prev ρ) (1 : Fin (ctx + 2)) = prev := rfl
              simp only [step, curHit, evalPV1Pure, evalPV1, vec3, Fin.val_zero, Fin.val_one,
                Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, consEnv_zero,
                consEnv_succ, h1, harg, evalPV1_succPV1, lenCur, evalPV1_bitLenPV1, vec1]
              by_cases hp : prev = 0
              · simp only [hp, ne_eq, not_true_eq_false, ↓reduceIte]
                by_cases hf : evalPV1 defaultOracleFamily f (consEnv (bitLen cur) ρ) = 0
                · simp only [hf, ne_eq, not_true_eq_false, ↓reduceIte]
                · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte]
              · simp only [hp, ne_eq, not_false_eq_true, ↓reduceIte]
            change Nat.min (if cur % 2 = 0 then evalPV1Pure step (consEnv cur (consEnv prev ρ))
              else evalPV1Pure step (consEnv cur (consEnv prev ρ)))
              (evalPV1Pure bnd (consEnv cur ρ)) = _
            rw [hbnd, hstep]
            have hbranch : (if cur % 2 = 0 then
                (if prev ≠ 0 then prev
                 else if evalPV1Pure f (consEnv (bitLen cur) ρ) ≠ 0 then bitLen cur + 1 else 0)
                else (if prev ≠ 0 then prev
                 else if evalPV1Pure f (consEnv (bitLen cur) ρ) ≠ 0 then bitLen cur + 1 else 0)) =
                if prev ≠ 0 then prev
                else if evalPV1Pure f (consEnv (bitLen cur) ρ) ≠ 0 then bitLen cur + 1 else 0 := by
              by_cases hm : cur % 2 = 0 <;> simp only [hm, ↓reduceIte]
            rw [hbranch]
            apply nat_min_eq_left
            by_cases hp : prev = 0
            · simp only [hp, ne_eq, not_true_eq_false, ↓reduceIte]
              by_cases hf : evalPV1Pure f (consEnv (bitLen cur) ρ) = 0
              · simp only [hf, ne_eq, not_true_eq_false, ↓reduceIte]; exact Nat.zero_le _
              · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte]; exact Nat.le_refl _
            · simp only [hp, ne_eq, not_false_eq_true, ↓reduceIte]; omega
          dsimp only
          change evalPV1Pure (sharpFindFunc f) (consEnv cur ρ) ≤ bitLen cur + 1 ∧
            (evalPV1Pure (sharpFindFunc f) (consEnv cur ρ) = 0 →
              ∀ y ≤ bitLen cur, evalPV1Pure f (consEnv y ρ) = 0) ∧
            (evalPV1Pure (sharpFindFunc f) (consEnv cur ρ) ≠ 0 →
              evalPV1Pure (sharpFindFunc f) (consEnv cur ρ) - 1 ≤ bitLen cur ∧
              evalPV1Pure f (consEnv (evalPV1Pure (sharpFindFunc f) (consEnv cur ρ) - 1) ρ) ≠ 0)
          rw [hr_step]
          by_cases hp : prev = 0
          · simp only [hp, ne_eq, not_true_eq_false, ↓reduceIte]
            by_cases hf : evalPV1Pure f (consEnv (bitLen cur) ρ) = 0
            · simp only [hf, ne_eq, not_true_eq_false, ↓reduceIte]
              refine ⟨Nat.zero_le _, fun _ y hy => ?_, fun h => h.elim⟩
              by_cases hyl : y = bitLen cur
              · subst hyl; exact hf
              · exact hprev_zero hp y (by omega)
            · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte]
              refine ⟨Nat.le_refl _, fun hz => by omega, fun _ => ?_⟩
              simp only [Nat.add_sub_cancel]
              exact ⟨Nat.le_refl _, hf⟩
          · simp only [hp, ne_eq, not_false_eq_true, ↓reduceIte]
            obtain ⟨hy_le, hy_hit⟩ := hprev_nz hp
            exact ⟨by omega, fun hz => hz.elim, fun _ => ⟨by omega, hy_hit⟩⟩

/-- Choice-free corollary of `evalPV1_sharpFindFunc` avoiding `Classical.byContradiction`. -/
theorem evalPV1_sharpFindFunc_spec {ctx : Nat} (f : PV1Func false (ctx + 1)) (ρ : Fin ctx → Nat)
    (x : Nat) :
    let r := evalPV1Pure (sharpFindFunc f) (consEnv x ρ)
    (r = 0 → ∀ y ≤ bitLen x, evalPV1Pure f (consEnv y ρ) = 0) ∧
    (r ≠ 0 → r - 1 ≤ bitLen x ∧ evalPV1Pure f (consEnv (r - 1) ρ) ≠ 0) :=
  ⟨(evalPV1_sharpFindFunc f ρ x).2.1, (evalPV1_sharpFindFunc f ρ x).2.2⟩

/-- Compile any sharply bounded `PV1SharpFormula ctx` into a pure `PV₁` indicator function
(`1` for `true`, `0` for `false`). -/
def PV1SharpFormula.toFunc {ctx : Nat} : PV1SharpFormula ctx → PV1Func false ctx
  | .bot => .zero ctx
  | .top => oneFunc ctx
  | .eq t₁ t₂ =>
      .comp .cond (vec3 (.comp .leB (vec2 t₁.toFunc t₂.toFunc))
        (.comp .leB (vec2 t₂.toFunc t₁.toFunc)) (.zero ctx))
  | .le t₁ t₂ => .comp .leB (vec2 t₁.toFunc t₂.toFunc)
  | .neg φ => .comp .cond (vec3 φ.toFunc (.zero ctx) (oneFunc ctx))
  | .conj φ ψ => .comp .cond (vec3 φ.toFunc ψ.toFunc (.zero ctx))
  | .disj φ ψ => .comp .cond (vec3 φ.toFunc (oneFunc ctx) ψ.toFunc)
  | .impl φ ψ => .comp .cond (vec3 φ.toFunc ψ.toFunc (oneFunc ctx))
  | .sAll b φ =>
      let negBody : PV1Func false (ctx + 1) :=
        .comp .cond (vec3 φ.toFunc (.zero (ctx + 1)) (oneFunc (ctx + 1)))
      let finder : PV1Func false ctx :=
        .comp (sharpFindFunc negBody) (Fin.cases b.toFunc PV1Func.proj)
      .comp .cond (vec3 finder (.zero ctx) (oneFunc ctx))
  | .sEx b φ =>
      let finder : PV1Func false ctx :=
        .comp (sharpFindFunc φ.toFunc) (Fin.cases b.toFunc PV1Func.proj)
      .comp .cond (vec3 finder (oneFunc ctx) (.zero ctx))

/-- Soundness of `PV1SharpFormula.toFunc`: evaluates to `1` if `evalSharp = true` and `0`
otherwise. -/
theorem evalPV1_sharpToFunc {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ φ : PV1SharpFormula ctx,
      evalPV1Pure φ.toFunc ρ = if evalSharp ρ φ = true then 1 else 0
  | .bot => rfl
  | .top => evalPV1_oneFunc defaultOracleFamily ctx ρ
  | .eq t₁ t₂ => by
      simp only [PV1SharpFormula.toFunc, evalSharp, evalPV1Pure, evalPV1, vec3, vec2,
        Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff,
        evalPV1_termToFunc]
      change (if (if evalTermPure ρ t₁ ≤ evalTermPure ρ t₂ then 1 else 0) = 0 then 0
        else if evalTermPure ρ t₂ ≤ evalTermPure ρ t₁ then 1 else 0) =
        if decide (evalTermPure ρ t₁ = evalTermPure ρ t₂) = true then 1 else 0
      by_cases h1 : evalTermPure ρ t₁ ≤ evalTermPure ρ t₂
      · by_cases h2 : evalTermPure ρ t₂ ≤ evalTermPure ρ t₁
        · have heq : evalTermPure ρ t₁ = evalTermPure ρ t₂ := Nat.le_antisymm h1 h2
          simp only [heq, Nat.le_refl, decide_true, ↓reduceIte, Nat.one_ne_zero]
        · have hne : evalTermPure ρ t₁ ≠ evalTermPure ρ t₂ := fun h => h2 (Nat.le_of_eq h.symm)
          simp only [h1, h2, hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero]
      · have hne : evalTermPure ρ t₁ ≠ evalTermPure ρ t₂ := fun h => h1 (Nat.le_of_eq h)
        simp only [h1, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
  | .le t₁ t₂ => by
      simp only [PV1SharpFormula.toFunc, evalSharp, evalPV1Pure, evalPV1, vec2,
        Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero, evalPV1_termToFunc]
      change (if evalTermPure ρ t₁ ≤ evalTermPure ρ t₂ then 1 else 0) =
        if decide (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂) = true then 1 else 0
      by_cases h : evalTermPure ρ t₁ ≤ evalTermPure ρ t₂
      · simp only [h, decide_true, ↓reduceIte]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
  | .neg φ => by
      simp only [PV1SharpFormula.toFunc, evalSharp, evalPV1Pure, evalPV1, vec3,
        Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff,
        evalPV1_oneFunc]
      rw [show evalPV1 defaultOracleFamily φ.toFunc ρ = evalPV1Pure φ.toFunc ρ from rfl,
        evalPV1_sharpToFunc]
      exact (by decide : ∀ a : Bool,
        (if (if a = true then 1 else 0) = 0 then 1 else 0) =
          if (!a) = true then 1 else 0) (evalSharp ρ φ)
  | .conj φ ψ => by
      simp only [PV1SharpFormula.toFunc, evalSharp, evalPV1Pure, evalPV1, vec3,
        Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]
      rw [show evalPV1 defaultOracleFamily φ.toFunc ρ = evalPV1Pure φ.toFunc ρ from rfl,
        show evalPV1 defaultOracleFamily ψ.toFunc ρ = evalPV1Pure ψ.toFunc ρ from rfl,
        evalPV1_sharpToFunc, evalPV1_sharpToFunc]
      exact (by decide : ∀ a b : Bool,
        (if (if a = true then 1 else 0) = 0 then 0 else if b = true then 1 else 0) =
          if (a && b) = true then 1 else 0) (evalSharp ρ φ) (evalSharp ρ ψ)
  | .disj φ ψ => by
      simp only [PV1SharpFormula.toFunc, evalSharp, evalPV1Pure, evalPV1, vec3,
        Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff,
        evalPV1_oneFunc]
      rw [show evalPV1 defaultOracleFamily φ.toFunc ρ = evalPV1Pure φ.toFunc ρ from rfl,
        show evalPV1 defaultOracleFamily ψ.toFunc ρ = evalPV1Pure ψ.toFunc ρ from rfl,
        evalPV1_sharpToFunc, evalPV1_sharpToFunc]
      exact (by decide : ∀ a b : Bool,
        (if (if a = true then 1 else 0) = 0 then if b = true then 1 else 0 else 1) =
          if (a || b) = true then 1 else 0) (evalSharp ρ φ) (evalSharp ρ ψ)
  | .impl φ ψ => by
      simp only [PV1SharpFormula.toFunc, evalSharp, evalPV1Pure, evalPV1, vec3,
        Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff,
        evalPV1_oneFunc]
      rw [show evalPV1 defaultOracleFamily φ.toFunc ρ = evalPV1Pure φ.toFunc ρ from rfl,
        show evalPV1 defaultOracleFamily ψ.toFunc ρ = evalPV1Pure ψ.toFunc ρ from rfl,
        evalPV1_sharpToFunc, evalPV1_sharpToFunc]
      exact (by decide : ∀ a b : Bool,
        (if (if a = true then 1 else 0) = 0 then 1 else if b = true then 1 else 0) =
          if (!a || b) = true then 1 else 0) (evalSharp ρ φ) (evalSharp ρ ψ)
  | .sAll b φ => by
      let negBody : PV1Func false (ctx + 1) :=
        .comp .cond (vec3 φ.toFunc (.zero (ctx + 1)) (oneFunc (ctx + 1)))
      have hneg : ∀ y : Nat, evalPV1Pure negBody (consEnv y ρ) =
          if evalSharp (consEnv y ρ) φ = true then 0 else 1 := by
        intro y
        simp only [negBody, evalPV1Pure, evalPV1, vec3, Fin.val_zero, Fin.val_one, Fin.val_two,
          ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, evalPV1_oneFunc]
        rw [show evalPV1 defaultOracleFamily φ.toFunc (consEnv y ρ) =
          evalPV1Pure φ.toFunc (consEnv y ρ) from rfl, evalPV1_sharpToFunc]
        cases hφ : evalSharp (consEnv y ρ) φ <;> decide
      have harg : (fun j : Fin (ctx + 1) =>
          evalPV1Pure (Fin.cases b.toFunc (PV1Func.proj (b := false)) j) ρ) =
          consEnv (evalTermPure ρ b) ρ := by
        funext j; cases j using Fin.cases with
        | zero => exact evalPV1_termToFunc defaultOracleFamily ρ b
        | succ i => rfl
      have hfinder : evalPV1Pure (.comp (sharpFindFunc negBody) (Fin.cases b.toFunc PV1Func.proj)) ρ =
          evalPV1Pure (sharpFindFunc negBody) (consEnv (evalTermPure ρ b) ρ) := by
        change evalPV1Pure (sharpFindFunc negBody) _ = _; congr 1
      simp only [PV1SharpFormula.toFunc, evalPV1Pure, evalPV1, vec3, Fin.val_zero, Fin.val_one,
        Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, evalPV1_oneFunc]
      change (if evalPV1Pure (.comp (sharpFindFunc negBody) (Fin.cases b.toFunc PV1Func.proj)) ρ = 0
        then 1 else 0) = _
      rw [hfinder]
      obtain ⟨hz, hnz⟩ := evalPV1_sharpFindFunc_spec negBody ρ (evalTermPure ρ b)
      cases hval : evalPV1Pure (sharpFindFunc negBody) (consEnv (evalTermPure ρ b) ρ) with
      | zero =>
          simp only [↓reduceIte]
          have hall : evalSharp ρ (.sAll b φ) = true := by
            rw [evalSharp_sAll_iff]
            intro y hy
            have h0 := hz hval y hy
            rw [hneg] at h0
            cases he : evalSharp (consEnv y ρ) φ with
            | true => rfl
            | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h0; cases h0
          simp only [hall, ↓reduceIte]
      | succ k =>
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
          obtain ⟨hy_le, hy_nz⟩ := hnz (by rw [hval]; exact Nat.succ_ne_zero k)
          have hfalse : evalSharp ρ (.sAll b φ) = false := by
            cases he : evalSharp ρ (.sAll b φ) with
            | false => rfl
            | true =>
                have hall := (evalSharp_sAll_iff ρ b φ).mp he (evalPV1Pure (sharpFindFunc negBody)
                  (consEnv (evalTermPure ρ b) ρ) - 1) hy_le
                rw [hneg, hall] at hy_nz
                simp only [↓reduceIte] at hy_nz
                exact (hy_nz rfl).elim
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  | .sEx b φ => by
      have harg : (fun j : Fin (ctx + 1) =>
          evalPV1Pure (Fin.cases b.toFunc (PV1Func.proj (b := false)) j) ρ) =
          consEnv (evalTermPure ρ b) ρ := by
        funext j; cases j using Fin.cases with
        | zero => exact evalPV1_termToFunc defaultOracleFamily ρ b
        | succ i => rfl
      have hfinder : evalPV1Pure (.comp (sharpFindFunc φ.toFunc) (Fin.cases b.toFunc PV1Func.proj)) ρ =
          evalPV1Pure (sharpFindFunc φ.toFunc) (consEnv (evalTermPure ρ b) ρ) := by
        change evalPV1Pure (sharpFindFunc φ.toFunc) _ = _; congr 1
      simp only [PV1SharpFormula.toFunc, evalPV1Pure, evalPV1, vec3, Fin.val_zero, Fin.val_one,
        Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, evalPV1_oneFunc]
      change (if evalPV1Pure (.comp (sharpFindFunc φ.toFunc) (Fin.cases b.toFunc PV1Func.proj)) ρ = 0
        then 0 else 1) = _
      rw [hfinder]
      obtain ⟨hz, hnz⟩ := evalPV1_sharpFindFunc_spec φ.toFunc ρ (evalTermPure ρ b)
      cases hval : evalPV1Pure (sharpFindFunc φ.toFunc) (consEnv (evalTermPure ρ b) ρ) with
      | zero =>
          simp only [↓reduceIte]
          have hfalse : evalSharp ρ (.sEx b φ) = false := by
            cases he : evalSharp ρ (.sEx b φ) with
            | false => rfl
            | true =>
                obtain ⟨y, hy, hφ⟩ := (evalSharp_sEx_iff ρ b φ).mp he
                have h0 := hz hval y hy
                rw [evalPV1_sharpToFunc, hφ] at h0
                simp only [↓reduceIte] at h0; cases h0
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      | succ k =>
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
          obtain ⟨hy_le, hy_nz⟩ := hnz (by rw [hval]; exact Nat.succ_ne_zero k)
          have htrue : evalSharp ρ (.sEx b φ) = true := by
            rw [evalSharp_sEx_iff]
            refine ⟨_, hy_le, ?_⟩
            rw [evalPV1_sharpToFunc] at hy_nz
            cases he : evalSharp (consEnv _ ρ) φ with
            | true => rfl
            | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at hy_nz; exact (hy_nz rfl).elim
          simp only [htrue, ↓reduceIte]

/-- Pure `PV₁` term computing `1` if `φ` holds and `0` otherwise. -/
def PV1SharpFormula.toTerm {ctx : Nat} (φ : PV1SharpFormula ctx) : PV1Term false ctx :=
  .app φ.toFunc PV1Term.var

/-- Evaluation of `PV1SharpFormula.toTerm`. -/
theorem evalTermPure_sharpToTerm {ctx : Nat} (ρ : Fin ctx → Nat) (φ : PV1SharpFormula ctx) :
    evalTermPure ρ φ.toTerm = if evalSharp ρ φ = true then 1 else 0 :=
  evalPV1_sharpToFunc ρ φ

/-- Constructive `PV₁` witness term for a sharply bounded existential `∃ y ≤ |b|, φ(y, ρ)`. -/
def sExWitnessTerm {ctx : Nat} (b : PV1Term false ctx) (φ : PV1SharpFormula (ctx + 1)) :
    PV1Term false ctx :=
  predTerm (.app (sharpFindFunc φ.toFunc) (Fin.cases b PV1Term.var))

/-- Soundness of `sExWitnessTerm`: whenever `∃ y ≤ |b|, φ(y, ρ)` holds, `sExWitnessTerm b φ`
evaluates to a valid witness `y ≤ |b(ρ)|` satisfying `φ(y, ρ)`. -/
theorem evalSharp_sExWitnessTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (b : PV1Term false ctx) (φ : PV1SharpFormula (ctx + 1))
    (h : evalSharp ρ (.sEx b φ) = true) :
    evalTermPure ρ (sExWitnessTerm b φ) ≤ bitLen (evalTermPure ρ b) ∧
    evalSharp (consEnv (evalTermPure ρ (sExWitnessTerm b φ)) ρ) φ = true := by
  have harg : (fun j : Fin (ctx + 1) => evalTermPure ρ (Fin.cases b PV1Term.var j)) =
      consEnv (evalTermPure ρ b) ρ := by
    funext j; cases j using Fin.cases <;> rfl
  have hval : evalTermPure ρ (sExWitnessTerm b φ) =
      evalPV1Pure (sharpFindFunc φ.toFunc) (consEnv (evalTermPure ρ b) ρ) - 1 := by
    simp only [sExWitnessTerm, evalTermPure, evalTerm_predTerm, evalTerm, harg]; rfl
  rw [hval]
  obtain ⟨hz, hnz⟩ := evalPV1_sharpFindFunc_spec φ.toFunc ρ (evalTermPure ρ b)
  obtain ⟨y, hy, hφ⟩ := (evalSharp_sEx_iff ρ b φ).mp h
  have hne : evalPV1Pure (sharpFindFunc φ.toFunc) (consEnv (evalTermPure ρ b) ρ) ≠ 0 := by
    intro h0
    have := hz h0 y hy
    rw [evalPV1_sharpToFunc, hφ] at this
    simp only [↓reduceIte] at this; cases this
  obtain ⟨hw_le, hw_nz⟩ := hnz hne
  refine ⟨hw_le, ?_⟩
  rw [evalPV1_sharpToFunc] at hw_nz
  cases he : evalSharp (consEnv _ ρ) φ with
  | true => rfl
  | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at hw_nz; exact (hw_nz rfl).elim

/-- Constructive `PV₁` counterexample term for a falsified sharply bounded universal
`∀ y ≤ |b|, φ(y, ρ)`. -/
def sAllCounterexTerm {ctx : Nat} (b : PV1Term false ctx) (φ : PV1SharpFormula (ctx + 1)) :
    PV1Term false ctx :=
  sExWitnessTerm b (.neg φ)

/-- Soundness of `sAllCounterexTerm`: whenever `∀ y ≤ |b|, φ(y, ρ)` is false,
`sAllCounterexTerm b φ` evaluates to a counterexample `y ≤ |b(ρ)|` with `φ(y, ρ) = false`. -/
theorem evalSharp_sAllCounterexTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (b : PV1Term false ctx) (φ : PV1SharpFormula (ctx + 1))
    (h : evalSharp ρ (.sAll b φ) = false) :
    evalTermPure ρ (sAllCounterexTerm b φ) ≤ bitLen (evalTermPure ρ b) ∧
    evalSharp (consEnv (evalTermPure ρ (sAllCounterexTerm b φ)) ρ) φ = false := by
  have hex : evalSharp ρ (.sEx b (.neg φ)) = true := by
    simp only [evalSharp, List.all_eq_false] at h
    obtain ⟨y, hy, hfy⟩ := h
    rw [evalSharp_sEx_iff]
    refine ⟨y, Nat.le_of_lt_succ (List.mem_range.mp hy), ?_⟩
    simp only [evalSharp]
    cases he : evalSharp (consEnv y ρ) φ with
    | false => rfl
    | true => exact (hfy he).elim
  obtain ⟨hle, hneg⟩ := evalSharp_sExWitnessTerm ρ b (.neg φ) hex
  refine ⟨hle, ?_⟩
  simp only [evalSharp, Bool.not_eq_true'] at hneg
  exact hneg

/-- Strict `Σᵇ₁` formulas over `PV₁` terms: sharply bounded formulas (`Σᵇ₀`) closed under
conjunction, disjunction, and bounded existential quantification `∃ y ≤ b`. -/
inductive Sigma1bFormula : Nat → Type
  | sharp {ctx : Nat} (q : PV1SharpFormula ctx) : Sigma1bFormula ctx
  | conj {ctx : Nat} (φ ψ : Sigma1bFormula ctx) : Sigma1bFormula ctx
  | disj {ctx : Nat} (φ ψ : Sigma1bFormula ctx) : Sigma1bFormula ctx
  | bEx {ctx : Nat} (bound : PV1Term false ctx) (body : Sigma1bFormula (ctx + 1)) :
      Sigma1bFormula ctx

/-- Standard semantics of a `Σᵇ₁` formula in `ℕ`. -/
def evalSigma1b {ctx : Nat} (ρ : Fin ctx → Nat) : Sigma1bFormula ctx → Prop
  | .sharp q => evalSharp ρ q = true
  | .conj φ ψ => evalSigma1b ρ φ ∧ evalSigma1b ρ ψ
  | .disj φ ψ => evalSigma1b ρ φ ∨ evalSigma1b ρ ψ
  | .bEx b body => ∃ y ≤ evalTermPure ρ b, evalSigma1b (consEnv y ρ) body

/-- Rename variables in a `Sigma1bFormula`. -/
def Sigma1bFormula.rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) :
    Sigma1bFormula ctx₁ → Sigma1bFormula ctx₂
  | .sharp q => .sharp (q.rename r)
  | .conj φ ψ => .conj (φ.rename r) (ψ.rename r)
  | .disj φ ψ => .disj (φ.rename r) (ψ.rename r)
  | .bEx b body => .bEx (b.rename r) (body.rename (liftRen r))

/-- Substitute pure `PV₁` terms into a `Sigma1bFormula`. -/
def Sigma1bFormula.subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) :
    Sigma1bFormula ctx₁ → Sigma1bFormula ctx₂
  | .sharp q => .sharp (q.subst σ)
  | .conj φ ψ => .conj (φ.subst σ) (ψ.subst σ)
  | .disj φ ψ => .disj (φ.subst σ) (ψ.subst σ)
  | .bEx b body => .bEx (b.subst σ) (body.subst (liftSubst σ))

/-- Evaluating a renamed `Sigma1bFormula` agrees with pulling back the environment. -/
theorem evalSigma1b_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat) :
    ∀ φ : Sigma1bFormula ctx₁, evalSigma1b ρ (φ.rename r) ↔ evalSigma1b (fun i => ρ (r i)) φ
  | .sharp q => by simp only [Sigma1bFormula.rename, evalSigma1b, evalSharp_rename]
  | .conj φ ψ => by
      simp only [Sigma1bFormula.rename, evalSigma1b, evalSigma1b_rename]
  | .disj φ ψ => by
      simp only [Sigma1bFormula.rename, evalSigma1b, evalSigma1b_rename]
  | .bEx b body => by
      simp only [Sigma1bFormula.rename, evalSigma1b, evalTermPure_rename]
      constructor <;> (rintro ⟨y, hy, h⟩; refine ⟨y, hy, ?_⟩)
      · have h1 := (evalSigma1b_rename (liftRen r) (consEnv y ρ) body).mp h
        convert h1 using 1; funext i; cases i using Fin.cases <;> rfl
      · apply (evalSigma1b_rename (liftRen r) (consEnv y ρ) body).mpr
        convert h using 1; funext i; cases i using Fin.cases <;> rfl

/-- Weakening a `Sigma1bFormula` by `Fin.succ` ignores the prepended variable. -/
theorem evalSigma1b_weaken {ctx : Nat} (v : Nat) (ρ : Fin ctx → Nat) (φ : Sigma1bFormula ctx) :
    evalSigma1b (consEnv v ρ) (φ.rename Fin.succ) ↔ evalSigma1b ρ φ :=
  evalSigma1b_rename Fin.succ (consEnv v ρ) φ

/-- Evaluating a substituted `Sigma1bFormula` agrees with the substituted environment. -/
theorem evalSigma1b_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (ρ : Fin ctx₂ → Nat) :
    ∀ φ : Sigma1bFormula ctx₁,
      evalSigma1b ρ (φ.subst σ) ↔ evalSigma1b (fun i => evalTermPure ρ (σ i)) φ
  | .sharp q => by simp only [Sigma1bFormula.subst, evalSigma1b, evalSharp_subst]
  | .conj φ ψ => by simp only [Sigma1bFormula.subst, evalSigma1b, evalSigma1b_subst]
  | .disj φ ψ => by simp only [Sigma1bFormula.subst, evalSigma1b, evalSigma1b_subst]
  | .bEx b body => by
      simp only [Sigma1bFormula.subst, evalSigma1b, evalTermPure_subst]
      constructor <;> (rintro ⟨y, hy, h⟩; refine ⟨y, hy, ?_⟩)
      · have h1 := (evalSigma1b_subst (liftSubst σ) (consEnv y ρ) body).mp h
        convert h1 using 1; funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => exact (evalTermPure_weaken y ρ (σ j)).symm
      · apply (evalSigma1b_subst (liftSubst σ) (consEnv y ρ) body).mpr
        convert h using 1; funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => exact evalTermPure_weaken y ρ (σ j)

/-- Single-variable substitution on `Sigma1bFormula`. -/
theorem evalSigma1b_substOne {ctx : Nat} (ρ : Fin ctx → Nat)
    (s : PV1Term false ctx) (φ : Sigma1bFormula (ctx + 1)) :
    evalSigma1b ρ (φ.subst (substOne s)) ↔ evalSigma1b (consEnv (evalTermPure ρ s) ρ) φ := by
  rw [evalSigma1b_subst]
  have henv : (fun i => evalTermPure ρ (substOne s i)) = consEnv (evalTermPure ρ s) ρ := by
    funext i; cases i using Fin.cases <;> rfl
  rw [henv]

/-- Canonical polynomial witness upper-bound term `witBound φ` for any `Σᵇ₁` formula `φ`. -/
def Sigma1bFormula.witBound {ctx : Nat} : Sigma1bFormula ctx → PV1Term false ctx
  | .sharp _ => zeroTerm
  | .conj φ ψ => pairBoundTerm φ.witBound ψ.witBound
  | .disj φ ψ => pairBoundTerm oneTerm (maxTerm φ.witBound ψ.witBound)
  | .bEx b body => pairBoundTerm b (termUpperBound b body.witBound)

/-- Canonical `PV₁`-decidable (`PV1SharpFormula`) witness-verification predicate `checkWitForm φ`:
variable `0` holds the candidate witness `w`, and variables `1..ctx` hold the parameters `ρ`. -/
def Sigma1bFormula.checkWitForm {ctx : Nat} : Sigma1bFormula ctx → PV1SharpFormula (ctx + 1)
  | .sharp q => q.rename Fin.succ
  | .conj φ ψ =>
      .conj
        (φ.checkWitForm.subst (substZeroInPlace (fstTerm (.var 0))))
        (ψ.checkWitForm.subst (substZeroInPlace (sndTerm (.var 0))))
  | .disj φ ψ =>
      .disj
        (.conj (.eq (fstTerm (.var 0)) zeroTerm)
          (φ.checkWitForm.subst (substZeroInPlace (sndTerm (.var 0)))))
        (.conj (.neg (.eq (fstTerm (.var 0)) zeroTerm))
          (ψ.checkWitForm.subst (substZeroInPlace (sndTerm (.var 0)))))
  | .bEx b body =>
      .conj
        (.le (fstTerm (.var 0)) (b.rename Fin.succ))
        (body.checkWitForm.subst
          (Fin.cases (sndTerm (.var 0)) (Fin.cases (fstTerm (.var 0)) (fun i => .var i.succ))))

/-- Environment helper for substituting `fst(.var 0)` into slot `0`. -/
theorem env_substZero_fst {ctx : Nat} (w : Nat) (ρ : Fin ctx → Nat) :
    (fun i => evalTermPure (consEnv w ρ) (substZeroInPlace (fstTerm (.var 0)) i)) =
      consEnv (fstNat w) ρ := by
  funext i; cases i using Fin.cases with
  | zero => exact evalTerm_fstTerm defaultOracleFamily (consEnv w ρ) (.var 0)
  | succ j => rfl

/-- Environment helper for substituting `snd(.var 0)` into slot `0`. -/
theorem env_substZero_snd {ctx : Nat} (w : Nat) (ρ : Fin ctx → Nat) :
    (fun i => evalTermPure (consEnv w ρ) (substZeroInPlace (sndTerm (.var 0)) i)) =
      consEnv (sndNat w) ρ := by
  funext i; cases i using Fin.cases with
  | zero => exact evalTerm_sndTerm defaultOracleFamily (consEnv w ρ) (.var 0)
  | succ j => rfl

/-- Environment helper for unpacking a `bEx` witness pair `(y, w_body)` in `checkWitForm`. -/
theorem env_substBEx {ctx : Nat} (w : Nat) (ρ : Fin ctx → Nat) :
    (fun i => evalTermPure (consEnv w ρ)
      (Fin.cases (sndTerm (.var 0)) (Fin.cases (fstTerm (.var 0)) (fun j => .var j.succ)) i)) =
      consEnv (sndNat w) (consEnv (fstNat w) ρ) := by
  funext i; cases i using Fin.cases with
  | zero => exact evalTerm_sndTerm defaultOracleFamily (consEnv w ρ) (.var 0)
  | succ j =>
      cases j using Fin.cases with
      | zero => exact evalTerm_fstTerm defaultOracleFamily (consEnv w ρ) (.var 0)
      | succ k => rfl

/-- Witness-checker soundness: any witness accepted by `checkWitForm φ` validates `evalSigma1b`. -/
theorem evalSigma1b_of_checkWit {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (φ : Sigma1bFormula ctx) (w : Nat),
      evalSharp (consEnv w ρ) φ.checkWitForm = true → evalSigma1b ρ φ
  | .sharp q, w, h => by
      simp only [Sigma1bFormula.checkWitForm, evalSharp_weaken] at h; exact h
  | .conj φ ψ, w, h => by
      simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true, evalSharp_subst,
        env_substZero_fst, env_substZero_snd] at h
      exact ⟨evalSigma1b_of_checkWit ρ φ (fstNat w) h.1, evalSigma1b_of_checkWit ρ ψ (sndNat w) h.2⟩
  | .disj φ ψ, w, h => by
      simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
        evalSharp_subst, env_substZero_snd] at h
      rcases h with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact Or.inl (evalSigma1b_of_checkWit ρ φ (sndNat w) h1)
      · exact Or.inr (evalSigma1b_of_checkWit ρ ψ (sndNat w) h2)
  | .bEx b body, w, h => by
      simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true, decide_eq_true_eq,
        evalSharp_subst, env_substBEx] at h
      have hfst : evalTermPure (consEnv w ρ) (fstTerm (.var 0)) = fstNat w :=
        evalTerm_fstTerm defaultOracleFamily (consEnv w ρ) (.var 0)
      have hb : evalTermPure (consEnv w ρ) (b.rename Fin.succ) = evalTermPure ρ b :=
        evalTermPure_weaken w ρ b
      rw [hfst, hb] at h
      exact ⟨fstNat w, h.1, evalSigma1b_of_checkWit (consEnv (fstNat w) ρ) body (sndNat w) h.2⟩

/-- Witness-checker completeness: every true `Σᵇ₁` formula admits a witness `w ≤ witBound φ`
accepted by `checkWitForm φ`. -/
theorem exists_wit_of_evalSigma1b {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ φ : Sigma1bFormula ctx, evalSigma1b ρ φ →
      ∃ w ≤ evalTermPure ρ φ.witBound, evalSharp (consEnv w ρ) φ.checkWitForm = true
  | .sharp q, h => ⟨0, Nat.le_refl 0, by simp only [Sigma1bFormula.checkWitForm, evalSharp_weaken]; exact h⟩
  | .conj φ ψ, ⟨h1, h2⟩ => by
      obtain ⟨w₁, hw₁, hc₁⟩ := exists_wit_of_evalSigma1b ρ φ h1
      obtain ⟨w₂, hw₂, hc₂⟩ := exists_wit_of_evalSigma1b ρ ψ h2
      refine ⟨pairNat w₁ w₂,
        pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ φ.witBound ψ.witBound hw₁ hw₂, ?_⟩
      simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true, evalSharp_subst,
        env_substZero_fst, env_substZero_snd, fstNat_pairNat, sndNat_pairNat]
      exact ⟨hc₁, hc₂⟩
  | .disj φ ψ, h => by
      rcases h with h1 | h2
      · obtain ⟨w₁, hw₁, hc₁⟩ := exists_wit_of_evalSigma1b ρ φ h1
        have hle : w₁ ≤ evalTermPure ρ (maxTerm φ.witBound ψ.witBound) := by
          simp only [evalTermPure, evalTerm_maxTerm]; exact Nat.le_trans hw₁ (Nat.le_max_left _ _)
        refine ⟨pairNat 0 w₁,
          pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ oneTerm
            (maxTerm φ.witBound ψ.witBound) (Nat.zero_le 1) hle, ?_⟩
        simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
          evalSharp_subst, env_substZero_snd, sndNat_pairNat]
        have hfst : evalTermPure (consEnv (pairNat 0 w₁) ρ) (fstTerm (.var 0)) = 0 := by
          rw [evalTermPure, evalTerm_fstTerm]; exact fstNat_pairNat 0 w₁
        left; exact ⟨by rw [hfst]; rfl, hc₁⟩
      · obtain ⟨w₂, hw₂, hc₂⟩ := exists_wit_of_evalSigma1b ρ ψ h2
        have hle : w₂ ≤ evalTermPure ρ (maxTerm φ.witBound ψ.witBound) := by
          simp only [evalTermPure, evalTerm_maxTerm]; exact Nat.le_trans hw₂ (Nat.le_max_right _ _)
        refine ⟨pairNat 1 w₂,
          pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ oneTerm
            (maxTerm φ.witBound ψ.witBound) (Nat.le_refl 1) hle, ?_⟩
        simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
          evalSharp_subst, env_substZero_snd, sndNat_pairNat]
        have hfst : evalTermPure (consEnv (pairNat 1 w₂) ρ) (fstTerm (.var 0)) = 1 := by
          rw [evalTermPure, evalTerm_fstTerm]; exact fstNat_pairNat 1 w₂
        right; exact ⟨by rw [hfst]; rfl, hc₂⟩
  | .bEx b body, ⟨y, hy, hbody⟩ => by
      obtain ⟨w, hw, hc⟩ := exists_wit_of_evalSigma1b (consEnv y ρ) body hbody
      have hwb : w ≤ evalTermPure ρ (termUpperBound b body.witBound) :=
        Nat.le_trans hw (evalTermPure_le_termUpperBound ρ b body.witBound hy)
      refine ⟨pairNat y w,
        pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ b (termUpperBound b body.witBound) hy hwb, ?_⟩
      simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true, decide_eq_true_eq,
        evalSharp_subst, env_substBEx, fstNat_pairNat, sndNat_pairNat]
      have hfst : evalTermPure (consEnv (pairNat y w) ρ) (fstTerm (.var 0)) = y := by
        rw [evalTermPure, evalTerm_fstTerm]; exact fstNat_pairNat y w
      have hb : evalTermPure (consEnv (pairNat y w) ρ) (b.rename Fin.succ) = evalTermPure ρ b :=
        evalTermPure_weaken (pairNat y w) ρ b
      rw [hfst, hb]
      exact ⟨hy, hc⟩

/-- Witness checking commutes with variable renaming on `Sigma1bFormula`. -/
theorem evalSharp_checkWit_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (ρ : Fin ctx₂ → Nat) (w : Nat) :
    ∀ φ : Sigma1bFormula ctx₁,
      evalSharp (consEnv w ρ) (φ.rename r).checkWitForm =
        evalSharp (consEnv w (fun i => ρ (r i))) φ.checkWitForm
  | .sharp q => by
      simp only [Sigma1bFormula.rename, Sigma1bFormula.checkWitForm, evalSharp_weaken,
        evalSharp_rename]; rfl
  | .conj φ ψ => by
      simp only [Sigma1bFormula.rename, Sigma1bFormula.checkWitForm, evalSharp, evalSharp_subst,
        env_substZero_fst, env_substZero_snd]
      rw [evalSharp_checkWit_rename r ρ (fstNat w) φ,
        evalSharp_checkWit_rename r ρ (sndNat w) ψ]
  | .disj φ ψ => by
      simp only [Sigma1bFormula.rename, Sigma1bFormula.checkWitForm, evalSharp, evalSharp_subst,
        env_substZero_snd]
      have h1 : evalTermPure (consEnv w ρ) (fstTerm (.var 0)) = fstNat w :=
        evalTerm_fstTerm defaultOracleFamily (consEnv w ρ) (.var 0)
      have h2 : evalTermPure (consEnv w (fun i => ρ (r i))) (fstTerm (.var 0)) = fstNat w :=
        evalTerm_fstTerm defaultOracleFamily (consEnv w (fun i => ρ (r i))) (.var 0)
      have hz1 : evalTermPure (consEnv w ρ) zeroTerm = 0 := rfl
      have hz2 : evalTermPure (consEnv w (fun i => ρ (r i))) zeroTerm = 0 := rfl
      rw [h1, h2, hz1, hz2, evalSharp_checkWit_rename r ρ (sndNat w) φ,
        evalSharp_checkWit_rename r ρ (sndNat w) ψ]
  | .bEx b body => by
      simp only [Sigma1bFormula.rename, Sigma1bFormula.checkWitForm, evalSharp, evalSharp_subst,
        env_substBEx]
      have h1 : evalTermPure (consEnv w ρ) (fstTerm (.var 0)) = fstNat w :=
        evalTerm_fstTerm defaultOracleFamily (consEnv w ρ) (.var 0)
      have h2 : evalTermPure (consEnv w (fun i => ρ (r i))) (fstTerm (.var 0)) = fstNat w :=
        evalTerm_fstTerm defaultOracleFamily (consEnv w (fun i => ρ (r i))) (.var 0)
      have hb : evalTermPure (consEnv w ρ) ((b.rename r).rename Fin.succ) =
          evalTermPure (consEnv w (fun i => ρ (r i))) (b.rename Fin.succ) := by
        rw [evalTermPure_weaken, evalTermPure_weaken, evalTermPure_rename]
      rw [h1, h2, hb, evalSharp_checkWit_rename (liftRen r) (consEnv (fstNat w) ρ) (sndNat w) body]
      have henv : (fun i => consEnv (fstNat w) ρ (liftRen r i)) =
          consEnv (fstNat w) (fun i => ρ (r i)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [henv]

/-- Witness checking commutes with term substitution on `Sigma1bFormula`. -/
theorem evalSharp_checkWit_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (ρ : Fin ctx₂ → Nat) (w : Nat) :
    ∀ φ : Sigma1bFormula ctx₁,
      evalSharp (consEnv w ρ) (φ.subst σ).checkWitForm =
        evalSharp (consEnv w (fun i => evalTermPure ρ (σ i))) φ.checkWitForm
  | .sharp q => by
      simp only [Sigma1bFormula.subst, Sigma1bFormula.checkWitForm, evalSharp_weaken,
        evalSharp_subst]
  | .conj φ ψ => by
      simp only [Sigma1bFormula.subst, Sigma1bFormula.checkWitForm, evalSharp, evalSharp_subst,
        env_substZero_fst, env_substZero_snd]
      rw [evalSharp_checkWit_subst σ ρ (fstNat w) φ,
        evalSharp_checkWit_subst σ ρ (sndNat w) ψ]
  | .disj φ ψ => by
      simp only [Sigma1bFormula.subst, Sigma1bFormula.checkWitForm, evalSharp, evalSharp_subst,
        env_substZero_snd]
      have h1 : evalTermPure (consEnv w ρ) (fstTerm (.var 0)) = fstNat w :=
        evalTerm_fstTerm defaultOracleFamily (consEnv w ρ) (.var 0)
      have h2 : evalTermPure (consEnv w (fun i => evalTermPure ρ (σ i))) (fstTerm (.var 0)) =
          fstNat w :=
        evalTerm_fstTerm defaultOracleFamily (consEnv w (fun i => evalTermPure ρ (σ i))) (.var 0)
      have hz1 : evalTermPure (consEnv w ρ) zeroTerm = 0 := rfl
      have hz2 : evalTermPure (consEnv w (fun i => evalTermPure ρ (σ i))) zeroTerm = 0 := rfl
      rw [h1, h2, hz1, hz2, evalSharp_checkWit_subst σ ρ (sndNat w) φ,
        evalSharp_checkWit_subst σ ρ (sndNat w) ψ]
  | .bEx b body => by
      simp only [Sigma1bFormula.subst, Sigma1bFormula.checkWitForm, evalSharp, evalSharp_subst,
        env_substBEx]
      have h1 : evalTermPure (consEnv w ρ) (fstTerm (.var 0)) = fstNat w :=
        evalTerm_fstTerm defaultOracleFamily (consEnv w ρ) (.var 0)
      have h2 : evalTermPure (consEnv w (fun i => evalTermPure ρ (σ i))) (fstTerm (.var 0)) =
          fstNat w :=
        evalTerm_fstTerm defaultOracleFamily (consEnv w (fun i => evalTermPure ρ (σ i))) (.var 0)
      have hb : evalTermPure (consEnv w ρ) ((b.subst σ).rename Fin.succ) =
          evalTermPure (consEnv w (fun i => evalTermPure ρ (σ i))) (b.rename Fin.succ) := by
        rw [evalTermPure_weaken, evalTermPure_weaken, evalTermPure_subst]
      rw [h1, h2, hb,
        evalSharp_checkWit_subst (liftSubst σ) (consEnv (fstNat w) ρ) (sndNat w) body]
      have henv : (fun i => evalTermPure (consEnv (fstNat w) ρ) (liftSubst σ i)) =
          consEnv (fstNat w) (fun i => evalTermPure ρ (σ i)) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => exact evalTermPure_weaken (fstNat w) ρ (σ j)
      rw [henv]

/-- Right-nested conjunction of a list of `Σᵇ₁` formulas (`[] ↦ ⊤`). -/
def listConj {ctx : Nat} : List (Sigma1bFormula ctx) → Sigma1bFormula ctx
  | [] => .sharp .top
  | φ :: Γ => .conj φ (listConj Γ)

/-- Right-nested disjunction of a list of `Σᵇ₁` formulas (`[] ↦ ⊥`). -/
def listDisj {ctx : Nat} : List (Sigma1bFormula ctx) → Sigma1bFormula ctx
  | [] => .sharp .bot
  | φ :: Δ => .disj φ (listDisj Δ)

/-- `listConj` evaluates to the universal conjunction of all list members. -/
theorem evalSigma1b_listConj_iff {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ Γ : List (Sigma1bFormula ctx),
      evalSigma1b ρ (listConj Γ) ↔ ∀ γ ∈ Γ, evalSigma1b ρ γ
  | [] => Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
  | φ :: Γ => by
      simp only [listConj, evalSigma1b, evalSigma1b_listConj_iff, List.mem_cons, forall_eq_or_imp]

/-- `listDisj` evaluates to the existential disjunction of all list members. -/
theorem evalSigma1b_listDisj_iff {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ Δ : List (Sigma1bFormula ctx),
      evalSigma1b ρ (listDisj Δ) ↔ ∃ δ ∈ Δ, evalSigma1b ρ δ
  | [] => Iff.intro (fun h => by cases h) (fun ⟨_, h, _⟩ => nomatch h)
  | φ :: Δ => by
      simp only [listDisj, evalSigma1b, evalSigma1b_listDisj_iff, List.mem_cons, exists_eq_or_imp]

/-- Renaming distributes over `listConj`. -/
theorem listConj_map_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) :
    ∀ Γ : List (Sigma1bFormula ctx₁),
      listConj (Γ.map (Sigma1bFormula.rename r)) = (listConj Γ).rename r
  | [] => rfl
  | φ :: Γ => by simp only [List.map, listConj, Sigma1bFormula.rename, listConj_map_rename]

/-- Renaming distributes over `listDisj`. -/
theorem listDisj_map_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) :
    ∀ Δ : List (Sigma1bFormula ctx₁),
      listDisj (Δ.map (Sigma1bFormula.rename r)) = (listDisj Δ).rename r
  | [] => rfl
  | φ :: Δ => by simp only [List.map, listDisj, Sigma1bFormula.rename, listDisj_map_rename]

/-- Syntactic fusion of `rename` after `subst` on a `PV1Term`. -/
theorem PV1Term.rename_subst {b : Bool} {ctx₁ ctx₂ ctx₃ : Nat}
    (σ : Fin ctx₁ → PV1Term b ctx₂) (r : Fin ctx₂ → Fin ctx₃) :
    ∀ t : PV1Term b ctx₁, (t.subst σ).rename r = t.subst (fun i => (σ i).rename r)
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.subst, PV1Term.rename]
      congr 1; funext j; exact PV1Term.rename_subst σ r (args j)

/-- Syntactic fusion of two renamings on `PV1SharpFormula`. -/
theorem PV1SharpFormula.rename_rename {ctx₁ ctx₂ ctx₃ : Nat}
    (r₁ : Fin ctx₁ → Fin ctx₂) (r₂ : Fin ctx₂ → Fin ctx₃) :
    ∀ φ : PV1SharpFormula ctx₁, (φ.rename r₁).rename r₂ = φ.rename (fun i => r₂ (r₁ i))
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => by simp only [PV1SharpFormula.rename, PV1Term.rename_rename]
  | .le t₁ t₂ => by simp only [PV1SharpFormula.rename, PV1Term.rename_rename]
  | .neg φ => by simp only [PV1SharpFormula.rename, PV1SharpFormula.rename_rename]
  | .conj φ ψ => by simp only [PV1SharpFormula.rename, PV1SharpFormula.rename_rename]
  | .disj φ ψ => by simp only [PV1SharpFormula.rename, PV1SharpFormula.rename_rename]
  | .impl φ ψ => by simp only [PV1SharpFormula.rename, PV1SharpFormula.rename_rename]
  | .sAll b φ => by
      simp only [PV1SharpFormula.rename, PV1Term.rename_rename, PV1SharpFormula.rename_rename]
      congr 1; congr 1; funext i; cases i using Fin.cases <;> rfl
  | .sEx b φ => by
      simp only [PV1SharpFormula.rename, PV1Term.rename_rename, PV1SharpFormula.rename_rename]
      congr 1; congr 1; funext i; cases i using Fin.cases <;> rfl

/-- Syntactic `PV₁`-computable Polynomial Local Search (`PLS`) instance in parameter context `ctx`.
The derived terms `init` and `next` cap `initRaw` and `nextRaw` via `minTerm` against `bound`, so
feasibility (`init ≤ bound` and `next(s) ≤ bound`) holds syntactically inside `T¹₂`. -/
structure PV1PLSInstance (ctx : Nat) where
  -- Polynomial upper bound `B(ρ)` on feasible local-search states.
  bound : PV1Term false ctx
  -- Raw initial state term (capped to `≤ bound` by `PV1PLSInstance.init`).
  initRaw : PV1Term false ctx
  -- Cost function `cost(s, ρ)` to be locally minimized (variable `0` is state `s`).
  cost : PV1Term false (ctx + 1)
  -- Raw neighbor function `nextRaw(s, ρ)` (capped to `≤ bound` by `PV1PLSInstance.next`).
  nextRaw : PV1Term false (ctx + 1)
  -- Output projection `proj(s, ρ)` mapping a local optimum to the target witness.
  proj : PV1Term false (ctx + 1)

/-- Feasibility-capped initial state `min(initRaw, bound)`. -/
def PV1PLSInstance.init {ctx : Nat} (P : PV1PLSInstance ctx) : PV1Term false ctx :=
  minTerm P.initRaw P.bound

/-- Feasibility-capped neighbor function `min(nextRaw(s, ρ), bound(ρ))`. -/
def PV1PLSInstance.next {ctx : Nat} (P : PV1PLSInstance ctx) : PV1Term false (ctx + 1) :=
  minTerm P.nextRaw (P.bound.rename Fin.succ)

/-- Polynomial upper bound on `P.cost(s, ρ)` over all feasible states `s ≤ P.bound(ρ)`. -/
def PV1PLSInstance.costBound {ctx : Nat} (P : PV1PLSInstance ctx) : PV1Term false ctx :=
  termUpperBound P.bound P.cost

/-- Neighbor cost term `cost(next(s, ρ), ρ)`. -/
def PV1PLSInstance.nextCost {ctx : Nat} (P : PV1PLSInstance ctx) : PV1Term false (ctx + 1) :=
  P.cost.subst (substZeroInPlace P.next)

/-- Sharply bounded predicate expressing local optimality `cost(s, ρ) ≤ cost(next(s, ρ), ρ)`. -/
def PV1PLSInstance.isLocalOptForm {ctx : Nat} (P : PV1PLSInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  .le P.cost P.nextCost

/-- Semantic local-optimum predicate for a `PV1PLSInstance`: feasible state `s ≤ bound(ρ)` with
no strictly cheaper neighbor (`cost(s, ρ) ≤ cost(next(s, ρ), ρ)`). -/
def PV1PLSInstance.IsLocalOpt {ctx : Nat} (P : PV1PLSInstance ctx) (ρ : Fin ctx → Nat)
    (s : Nat) : Prop :=
  s ≤ evalTermPure ρ P.bound ∧
  evalTermPure (consEnv s ρ) P.cost ≤
    evalTermPure (consEnv (evalTermPure (consEnv s ρ) P.next) ρ) P.cost

/-- `Σᵇ₁` totality sentence `∃ s ≤ P.bound, IsLocalOpt(s)` for a `PV1PLSInstance`. -/
def PV1PLSInstance.totalityFormula {ctx : Nat} (P : PV1PLSInstance ctx) : Sigma1bFormula ctx :=
  .bEx P.bound (.sharp P.isLocalOptForm)

/-- Feasibility of `P.init`: `evalTermPure ρ P.init ≤ evalTermPure ρ P.bound`. -/
theorem PV1PLSInstance.eval_init_le {ctx : Nat} (P : PV1PLSInstance ctx) (ρ : Fin ctx → Nat) :
    evalTermPure ρ P.init ≤ evalTermPure ρ P.bound := by
  simp only [PV1PLSInstance.init, evalTermPure, evalTerm_minTerm]
  exact Nat.min_le_right _ _

/-- Feasibility of `P.next`: `evalTermPure (consEnv s ρ) P.next ≤ evalTermPure ρ P.bound`. -/
theorem PV1PLSInstance.eval_next_le {ctx : Nat} (P : PV1PLSInstance ctx)
    (ρ : Fin ctx → Nat) (s : Nat) :
    evalTermPure (consEnv s ρ) P.next ≤ evalTermPure ρ P.bound := by
  simp only [PV1PLSInstance.next, evalTermPure, evalTerm_minTerm, evalTerm_weaken]
  exact Nat.min_le_right _ _

/-- Bounded-cost invariant: every feasible state `s ≤ bound(ρ)` satisfies `cost(s, ρ) ≤ costBound`. -/
theorem PV1PLSInstance.eval_cost_le_costBound {ctx : Nat} (P : PV1PLSInstance ctx)
    (ρ : Fin ctx → Nat) {s : Nat} (hs : s ≤ evalTermPure ρ P.bound) :
    evalTermPure (consEnv s ρ) P.cost ≤ evalTermPure ρ P.costBound :=
  evalTermPure_le_termUpperBound ρ P.bound P.cost hs

/-- Evaluation of `P.nextCost` equals `cost(next(s, ρ), ρ)`. -/
theorem PV1PLSInstance.eval_nextCost {ctx : Nat} (P : PV1PLSInstance ctx)
    (ρ : Fin ctx → Nat) (s : Nat) :
    evalTermPure (consEnv s ρ) P.nextCost =
      evalTermPure (consEnv (evalTermPure (consEnv s ρ) P.next) ρ) P.cost := by
  simp only [PV1PLSInstance.nextCost, evalTermPure_subst]
  congr 1; funext i; cases i using Fin.cases <;> rfl

/-- `P.totalityFormula` holds semantically iff `∃ s, P.IsLocalOpt ρ s`. -/
theorem PV1PLSInstance.eval_totalityFormula_iff {ctx : Nat} (P : PV1PLSInstance ctx)
    (ρ : Fin ctx → Nat) :
    evalSigma1b ρ P.totalityFormula ↔ ∃ s : Nat, P.IsLocalOpt ρ s := by
  simp only [PV1PLSInstance.totalityFormula, evalSigma1b, PV1PLSInstance.isLocalOptForm,
    evalSharp, decide_eq_true_eq, PV1PLSInstance.eval_nextCost, PV1PLSInstance.IsLocalOpt]

/-- **Semantic `PLS` Totality (`pls_has_local_opt`, `[propext, Quot.sound]`):**
Every `PV1PLSInstance P` admits a local optimum `s ≤ bound(ρ)` on every input `ρ`, proved
constructively by strong descent on `cost(s, ρ)` starting from `P.init`. -/
theorem pls_has_local_opt {ctx : Nat} (P : PV1PLSInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ s : Nat, P.IsLocalOpt ρ s := by
  have hdesc : ∀ c : Nat, ∀ s ≤ evalTermPure ρ P.bound,
      evalTermPure (consEnv s ρ) P.cost = c → ∃ sOpt : Nat, P.IsLocalOpt ρ sOpt := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
        intro s hs hcs
        let s' := evalTermPure (consEnv s ρ) P.next
        by_cases hopt : evalTermPure (consEnv s ρ) P.cost ≤ evalTermPure (consEnv s' ρ) P.cost
        · exact ⟨s, hs, hopt⟩
        · exact ih (evalTermPure (consEnv s' ρ) P.cost) (by omega) s' (P.eval_next_le ρ s) rfl
  exact hdesc (evalTermPure (consEnv (evalTermPure ρ P.init) ρ) P.cost)
    (evalTermPure ρ P.init) (P.eval_init_le ρ) rfl

/-- **Physical `BinaryMachine` Compilation of `PV1PLSInstance` (`pls_compiles_to_bm`):**
Every component (`bound`, `init`, `cost`, `next`, `proj`) of a `PV1PLSInstance` compiles to a
physical polynomial-time clocked `BinaryMachine` transducer (`BMPolyTimeFn`). -/
theorem pls_compiles_to_bm {ctx : Nat} (P : PV1PLSInstance ctx) :
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.bound)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.init)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.cost)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.next)) ∧
    BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) P.proj)) := by
  have hterm : ∀ {k : Nat} (t : PV1Term false k),
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) t)) := by
    intro k t
    have hfun : (fun w => natToBits (evalTermPure (decodeNatVec w) t)) =
        (fun w => natToBits (evalPV1Pure t.toFunc (decodeNatVec w))) := by
      funext w; rw [evalTermPure, ← evalPV1_termToFunc defaultOracleFamily]; rfl
    rw [hfun]; exact pv1_to_bmPolyTimeFn t.toFunc
  exact ⟨hterm P.bound, hterm P.init, hterm P.cost, hterm P.next, hterm P.proj⟩

/-- Finitary open arithmetic axioms of `T¹₂` extending `PV1EqAx` with standard order, minimum, and
fixed-width bitwise-complement laws used for linear `Σᵇ₁-IND`. -/
inductive T12BasicAx {ctx : Nat} : PV1SharpFormula ctx → Prop
  | pv1Eq {q : PV1QFFormula false ctx} (h : PV1EqAx false ctx q) :
      T12BasicAx (PV1SharpFormula.ofQF q)
  | leRefl (t : PV1Term false ctx) : T12BasicAx (.le t t)
  | zeroLe (t : PV1Term false ctx) : T12BasicAx (.le zeroTerm t)
  | leTrans (t₁ t₂ t₃ : PV1Term false ctx) :
      T12BasicAx (.impl (.conj (.le t₁ t₂) (.le t₂ t₃)) (.le t₁ t₃))
  | leOrGt (t₁ t₂ : PV1Term false ctx) :
      T12BasicAx (.disj (.le t₁ t₂) (.le (succTerm t₂) t₁))
  | eqSymm (t₁ t₂ : PV1Term false ctx) :
      T12BasicAx (.impl (.eq t₁ t₂) (.eq t₂ t₁))
  | minLeLeft (t₁ t₂ : PV1Term false ctx) : T12BasicAx (.le (minTerm t₁ t₂) t₁)
  | minLeRight (t₁ t₂ : PV1Term false ctx) : T12BasicAx (.le (minTerm t₁ t₂) t₂)
  | bitNotStep (c x y a : PV1Term false ctx) :
      T12BasicAx (.impl
        (.conj (.le x c) (.conj (.le (succTerm y) x) (.le a (bitNotLenTerm c x))))
        (.conj (.le y c) (.le (succTerm a) (bitNotLenTerm c y))))
  | bitNotTop (c x : PV1Term false ctx) :
      T12BasicAx (.impl
        (.conj (.le x c) (.le (onesLenTerm c) (bitNotLenTerm c x)))
        (.eq x zeroTerm))

/-- Soundness of every `T12BasicAx` axiom in the standard model `ℕ`. -/
theorem t12BasicAx_sound {ctx : Nat} (ρ : Fin ctx → Nat) {q : PV1SharpFormula ctx}
    (h : T12BasicAx q) : evalSharp ρ q = true := by
  cases h with
  | pv1Eq heq =>
      rw [evalSharp_ofQF]; exact pv1EqAx_sound defaultOracleFamily ρ heq
  | leRefl t => simp only [evalSharp, Nat.le_refl, decide_true]
  | zeroLe t => simp only [evalSharp, evalTermPure, evalTerm_zeroTerm, Nat.zero_le, decide_true]
  | leTrans t₁ t₂ t₃ =>
      simp only [evalSharp, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq]
      by_cases h1 : evalTermPure ρ t₁ ≤ evalTermPure ρ t₂
      · by_cases h2 : evalTermPure ρ t₂ ≤ evalTermPure ρ t₃
        · exact Or.inr (Nat.le_trans h1 h2)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
  | leOrGt t₁ t₂ =>
      simp only [evalSharp, Bool.or_eq_true, decide_eq_true_eq]
      simp only [evalTermPure, evalTerm_succTerm]
      omega
  | eqSymm t₁ t₂ =>
      simp only [evalSharp, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      by_cases h1 : evalTermPure ρ t₁ = evalTermPure ρ t₂
      · exact Or.inr h1.symm
      · exact Or.inl h1
  | minLeLeft t₁ t₂ =>
      simp only [evalSharp, decide_eq_true_eq, evalTermPure, evalTerm_minTerm]
      exact Nat.min_le_left _ _
  | minLeRight t₁ t₂ =>
      simp only [evalSharp, decide_eq_true_eq, evalTermPure, evalTerm_minTerm]
      exact Nat.min_le_right _ _
  | bitNotStep c x y a =>
      simp only [evalSharp, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        Bool.and_eq_true, decide_eq_false_iff_not, decide_eq_true_eq]
      by_cases hxc : evalTermPure ρ x ≤ evalTermPure ρ c
      · by_cases hyx : evalTermPure ρ (succTerm y) ≤ evalTermPure ρ x
        · by_cases ha : evalTermPure ρ a ≤ evalTermPure ρ (bitNotLenTerm c x)
          · right
            have hyx' : evalTermPure ρ y + 1 ≤ evalTermPure ρ x := by
              simpa only [evalTermPure, evalTerm_succTerm] using hyx
            have hyc : evalTermPure ρ y ≤ evalTermPure ρ c := by omega
            have hbx := evalTerm_bitNotLenTerm defaultOracleFamily ρ c x hxc
            have hby := evalTerm_bitNotLenTerm defaultOracleFamily ρ c y hyc
            have hones : evalTermPure ρ c ≤ onesWord (bitLen (evalTermPure ρ c)) := by
              have hlt := lt_two_pow_bitLen (evalTermPure ρ c); simp only [onesWord]; omega
            refine ⟨hyc, ?_⟩
            change evalTerm defaultOracleFamily ρ (succTerm a) ≤
              evalTerm defaultOracleFamily ρ (bitNotLenTerm c y)
            rw [evalTerm_succTerm, hby]
            change evalTerm defaultOracleFamily ρ a ≤
              evalTerm defaultOracleFamily ρ (bitNotLenTerm c x) at ha
            rw [hbx] at ha
            simp only [evalTermPure] at hxc hyx' hyc hones
            omega
          · exact Or.inl (Or.inr (Or.inr ha))
        · exact Or.inl (Or.inr (Or.inl hyx))
      · exact Or.inl (Or.inl hxc)
  | bitNotTop c x =>
      simp only [evalSharp, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq]
      by_cases hxc : evalTermPure ρ x ≤ evalTermPure ρ c
      · by_cases htop : evalTermPure ρ (onesLenTerm c) ≤ evalTermPure ρ (bitNotLenTerm c x)
        · right
          have hbx := evalTerm_bitNotLenTerm defaultOracleFamily ρ c x hxc
          change evalTerm defaultOracleFamily ρ (onesLenTerm c) ≤
            evalTerm defaultOracleFamily ρ (bitNotLenTerm c x) at htop
          rw [evalTerm_onesLenTerm, hbx] at htop
          have hones : evalTerm defaultOracleFamily ρ c ≤
              onesWord (bitLen (evalTerm defaultOracleFamily ρ c)) := by
            have hlt := lt_two_pow_bitLen (evalTerm defaultOracleFamily ρ c)
            simp only [onesWord]; omega
          simp only [evalTermPure, evalTerm_zeroTerm] at hxc ⊢
          omega
        · exact Or.inl (Or.inr htop)
      · exact Or.inl (Or.inl hxc)

/-- **Syntactic Gentzen Sequent Calculus for Buss's Bounded Arithmetic `T¹₂` (`T12Proof`):**
Sequents `Γ ⊢ Δ` over `Σᵇ₁` formulas (`Sigma1bFormula ctx`) with structural rules, finitary
arithmetic axioms (`T12BasicAx`), propositional & sharply bounded quantifier rules, bounded
existential rules, `Σᵇ₁`-cut, and full linear `Σᵇ₁-IND`
(`φ(0) ∧ (∀ a < t, φ(a) → φ(a + 1)) → φ(t)`). -/
inductive T12Proof : {ctx : Nat} → List (Sigma1bFormula ctx) → List (Sigma1bFormula ctx) → Type
  | ax {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx} :
      T12Proof (φ :: Γ) (φ :: Δ)
  | basicAx {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q : PV1SharpFormula ctx}
      (h : T12BasicAx q) : T12Proof Γ (.sharp q :: Δ)
  | botL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} : T12Proof (.sharp .bot :: Γ) Δ
  | topR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} : T12Proof Γ (.sharp .top :: Δ)
  | eqRefl {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} (t : PV1Term false ctx) :
      T12Proof Γ (.sharp (.eq t t) :: Δ)
  | eqSubst {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      (t₁ t₂ : PV1Term false ctx) (φ : Sigma1bFormula (ctx + 1)) :
      T12Proof (.sharp (.eq t₁ t₂) :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂) :: Δ)
  | weakenL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx}
      (π : T12Proof Γ Δ) : T12Proof (φ :: Γ) Δ
  | weakenR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx}
      (π : T12Proof Γ Δ) : T12Proof Γ (φ :: Δ)
  | contractL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx}
      (π : T12Proof (φ :: φ :: Γ) Δ) : T12Proof (φ :: Γ) Δ
  | contractR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx}
      (π : T12Proof Γ (φ :: φ :: Δ)) : T12Proof Γ (φ :: Δ)
  | exchangeL {ctx : Nat} {Γ₁ Γ₂ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (π : T12Proof (Γ₁ ++ φ :: ψ :: Γ₂) Δ) : T12Proof (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchangeR {ctx : Nat} {Γ Δ₁ Δ₂ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (π : T12Proof Γ (Δ₁ ++ φ :: ψ :: Δ₂)) : T12Proof Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  | sharpNegL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q : PV1SharpFormula ctx}
      (π : T12Proof Γ (.sharp q :: Δ)) : T12Proof (.sharp (.neg q) :: Γ) Δ
  | sharpNegR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q : PV1SharpFormula ctx}
      (π : T12Proof (.sharp q :: Γ) Δ) : T12Proof Γ (.sharp (.neg q) :: Δ)
  | sharpConjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (π : T12Proof (.sharp q₁ :: .sharp q₂ :: Γ) Δ) :
      T12Proof (.sharp (.conj q₁ q₂) :: Γ) Δ
  | sharpConjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (d₁ : T12Proof Γ (.sharp q₁ :: Δ)) (d₂ : T12Proof Γ (.sharp q₂ :: Δ)) :
      T12Proof Γ (.sharp (.conj q₁ q₂) :: Δ)
  | sharpDisjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (d₁ : T12Proof (.sharp q₁ :: Γ) Δ) (d₂ : T12Proof (.sharp q₂ :: Γ) Δ) :
      T12Proof (.sharp (.disj q₁ q₂) :: Γ) Δ
  | sharpDisjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (π : T12Proof Γ (.sharp q₁ :: .sharp q₂ :: Δ)) :
      T12Proof Γ (.sharp (.disj q₁ q₂) :: Δ)
  | sharpImplL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (d₁ : T12Proof Γ (.sharp q₁ :: Δ)) (d₂ : T12Proof (.sharp q₂ :: Γ) Δ) :
      T12Proof (.sharp (.impl q₁ q₂) :: Γ) Δ
  | sharpImplR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (π : T12Proof (.sharp q₁ :: Γ) (.sharp q₂ :: Δ)) :
      T12Proof Γ (.sharp (.impl q₁ q₂) :: Δ)
  | sAllL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)} (t : PV1Term false ctx)
      (π : T12Proof (.sharp (q.subst (substOne t)) :: Γ) Δ) :
      T12Proof (.sharp (.le t (bitLenTerm b)) :: .sharp (.sAll b q) :: Γ) Δ
  | sAllR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)}
      (π : T12Proof
        (.sharp (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) ::
          Γ.map (Sigma1bFormula.rename Fin.succ))
        (.sharp q :: Δ.map (Sigma1bFormula.rename Fin.succ))) :
      T12Proof Γ (.sharp (.sAll b q) :: Δ)
  | sExL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)}
      (π : T12Proof
        (.sharp (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) :: .sharp q ::
          Γ.map (Sigma1bFormula.rename Fin.succ))
        (Δ.map (Sigma1bFormula.rename Fin.succ))) :
      T12Proof (.sharp (.sEx b q) :: Γ) Δ
  | sExR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)} (t : PV1Term false ctx)
      (π : T12Proof Γ (.sharp (q.subst (substOne t)) :: Δ)) :
      T12Proof (.sharp (.le t (bitLenTerm b)) :: Γ) (.sharp (.sEx b q) :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (π : T12Proof (φ :: ψ :: Γ) Δ) : T12Proof (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (d₁ : T12Proof Γ (φ :: Δ)) (d₂ : T12Proof Γ (ψ :: Δ)) :
      T12Proof Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (d₁ : T12Proof (φ :: Γ) Δ) (d₂ : T12Proof (ψ :: Γ) Δ) :
      T12Proof (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (π : T12Proof Γ (φ :: ψ :: Δ)) : T12Proof Γ (.disj φ ψ :: Δ)
  | bExL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {φ : Sigma1bFormula (ctx + 1)}
      (π : T12Proof
        (.sharp (.le (.var 0) (b.rename Fin.succ)) :: φ :: Γ.map (Sigma1bFormula.rename Fin.succ))
        (Δ.map (Sigma1bFormula.rename Fin.succ))) :
      T12Proof (.bEx b φ :: Γ) Δ
  | bExR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {φ : Sigma1bFormula (ctx + 1)} (t : PV1Term false ctx)
      (d₁ : T12Proof Γ (.sharp (.le t b) :: Δ))
      (d₂ : T12Proof Γ (φ.subst (substOne t) :: Δ)) :
      T12Proof Γ (.bEx b φ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} (A : Sigma1bFormula ctx)
      (d₁ : T12Proof Γ (A :: Δ)) (d₂ : T12Proof (A :: Γ) Δ) : T12Proof Γ Δ
  | ind {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      (φ : Sigma1bFormula (ctx + 1)) (t : PV1Term false ctx)
      (πBase : T12Proof Γ (φ.subst (substOne zeroTerm) :: Δ))
      (πStep : T12Proof
        (.sharp (.le (succTerm (.var 0)) (t.rename Fin.succ)) :: φ ::
          Γ.map (Sigma1bFormula.rename Fin.succ))
        (φ.subst (substZeroInPlace (succTerm (.var 0))) ::
          Δ.map (Sigma1bFormula.rename Fin.succ))) :
      T12Proof Γ (φ.subst (substOne t) :: Δ)

/-- Swap the first two antecedent formulas in a `T12Proof`. -/
def T12Proof.swapL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
    (π : T12Proof (φ :: ψ :: Γ) Δ) : T12Proof (ψ :: φ :: Γ) Δ :=
  .exchangeL (Γ₁ := []) π

/-- Swap the first two succedent formulas in a `T12Proof`. -/
def T12Proof.swapR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
    (π : T12Proof Γ (φ :: ψ :: Δ)) : T12Proof Γ (ψ :: φ :: Δ) :=
  .exchangeR (Δ₁ := []) π

/-- Renaming skipping slot `1` (`0 ↦ 0`, `i + 1 ↦ i + 2`), used to lift state terms over an
induction counter variable. -/
private def skip1 {ctx : Nat} : Fin (ctx + 1) → Fin (ctx + 2) :=
  Fin.cases 0 (fun i => i.succ.succ)

/-- Renaming skipping slots `0` and `1` (`i ↦ i + 2`). -/
private def skip2 {ctx : Nat} : Fin ctx → Fin (ctx + 2) :=
  fun i => i.succ.succ

/-- Syntactic cancellation `(t.rename skip1).subst (liftSubst (substOne u)) = t`. -/
private theorem subst_skip1_liftSubstOne {ctx : Nat} (u : PV1Term false ctx)
    (t : PV1Term false (ctx + 1)) :
    (t.rename skip1).subst (liftSubst (substOne u)) = t := by
  rw [PV1Term.subst_rename]
  have h : (fun i : Fin (ctx + 1) => liftSubst (substOne u) (skip1 i)) = PV1Term.var := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h, PV1Term.subst_var]

/-- Syntactic simplification `(t.rename skip2).subst (liftSubst (substOne u)) = t.rename Fin.succ`. -/
private theorem subst_skip2_liftSubstOne {ctx : Nat} (u : PV1Term false ctx)
    (t : PV1Term false ctx) :
    (t.rename skip2).subst (liftSubst (substOne u)) = t.rename Fin.succ := by
  rw [PV1Term.subst_rename]
  have h : (fun i : Fin ctx => liftSubst (substOne u) (skip2 i)) =
      (fun i => PV1Term.var i.succ) := by
    funext i; rfl
  rw [h]
  clear h
  induction t with
  | var i => rfl
  | app f args ih =>
      simp only [PV1Term.subst, PV1Term.rename]; congr 1; funext j; exact ih j

/-- Syntactic cancellation for `PV1SharpFormula` under `skip1` + `liftSubst (substOne u)`. -/
private theorem sharp_subst_skip1_liftSubstOne {ctx : Nat} (u : PV1Term false ctx)
    (q : PV1SharpFormula (ctx + 1)) :
    (q.rename skip1).subst (liftSubst (substOne u)) = q := by
  rw [PV1SharpFormula.subst_rename]
  have h : (fun i : Fin (ctx + 1) => liftSubst (substOne u) (skip1 i)) = PV1Term.var := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h, PV1SharpFormula.subst_var]

/-- Syntactic invariance of `t.rename skip1` under stepping slot `1` (`a ↦ a + 1`). -/
private theorem subst_skip1_liftStep {ctx : Nat} (t : PV1Term false (ctx + 1)) :
    (t.rename skip1).subst (liftSubst (substZeroInPlace (succTerm (.var 0)))) =
      t.rename skip1 := by
  rw [PV1Term.subst_rename]
  have h : (fun i : Fin (ctx + 1) =>
      liftSubst (b := false) (substZeroInPlace (succTerm (.var 0))) (skip1 i)) =
      (fun i => PV1Term.var (b := false) (skip1 i)) := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h]
  clear h
  induction t with
  | var i => rfl
  | app f args ih =>
      simp only [PV1Term.subst, PV1Term.rename]; congr 1; funext j; exact ih j

/-- Syntactic invariance of `t.rename skip2` under stepping slot `1` (`a ↦ a + 1`). -/
private theorem subst_skip2_liftStep {ctx : Nat} (t : PV1Term false ctx) :
    (t.rename skip2).subst (liftSubst (substZeroInPlace (succTerm (.var 0)))) =
      t.rename skip2 := by
  rw [PV1Term.subst_rename]
  have h : (fun i : Fin ctx =>
      liftSubst (b := false) (substZeroInPlace (succTerm (.var 0))) (skip2 i)) =
      (fun i => PV1Term.var (b := false) (skip2 i)) := by
    funext i; rfl
  rw [h]
  clear h
  induction t with
  | var i => rfl
  | app f args ih =>
      simp only [PV1Term.subst, PV1Term.rename]; congr 1; funext j; exact ih j

/-- Syntactic invariance of `q.rename skip1` under stepping slot `1` (`a ↦ a + 1`). -/
private theorem sharp_subst_skip1_liftStep {ctx : Nat} (q : PV1SharpFormula (ctx + 1)) :
    (q.rename skip1).subst (liftSubst (substZeroInPlace (succTerm (.var 0)))) =
      q.rename skip1 := by
  rw [PV1SharpFormula.subst_rename]
  have h : (fun i : Fin (ctx + 1) =>
      liftSubst (b := false) (substZeroInPlace (succTerm (.var 0))) (skip1 i)) =
      (fun i => PV1Term.var (b := false) (skip1 i)) := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h]
  clear h
  have hren : ∀ {n m : Nat} (r : Fin n → Fin m) (f : PV1SharpFormula n),
      f.subst (fun i => PV1Term.var (r i)) = f.rename r := by
    intro n m r f
    induction f generalizing m with
    | bot => rfl
    | top => rfl
    | eq t₁ t₂ =>
        have ht : ∀ t : PV1Term false _, t.subst (fun i => PV1Term.var (r i)) = t.rename r := by
          intro t; induction t with
          | var _ => rfl
          | app f args ih => simp only [PV1Term.subst, PV1Term.rename]; congr 1; funext j; exact ih j
        simp only [PV1SharpFormula.subst, PV1SharpFormula.rename, ht]
    | le t₁ t₂ =>
        have ht : ∀ t : PV1Term false _, t.subst (fun i => PV1Term.var (r i)) = t.rename r := by
          intro t; induction t with
          | var _ => rfl
          | app f args ih => simp only [PV1Term.subst, PV1Term.rename]; congr 1; funext j; exact ih j
        simp only [PV1SharpFormula.subst, PV1SharpFormula.rename, ht]
    | neg φ ih => simp only [PV1SharpFormula.subst, PV1SharpFormula.rename, ih]
    | conj φ ψ ih1 ih2 => simp only [PV1SharpFormula.subst, PV1SharpFormula.rename, ih1, ih2]
    | disj φ ψ ih1 ih2 => simp only [PV1SharpFormula.subst, PV1SharpFormula.rename, ih1, ih2]
    | impl φ ψ ih1 ih2 => simp only [PV1SharpFormula.subst, PV1SharpFormula.rename, ih1, ih2]
    | sAll b φ ih =>
        have ht : b.subst (fun i => PV1Term.var (r i)) = b.rename r := by
          induction b with
          | var _ => rfl
          | app f args ihb => simp only [PV1Term.subst, PV1Term.rename]; congr 1; funext j; exact ihb j
        have hl : liftSubst (fun i => PV1Term.var (b := false) (r i)) =
            (fun i => PV1Term.var (liftRen r i)) := by
          funext i; cases i using Fin.cases <;> rfl
        simp only [PV1SharpFormula.subst, PV1SharpFormula.rename, ht, hl, ih]
    | sEx b φ ih =>
        have ht : b.subst (fun i => PV1Term.var (r i)) = b.rename r := by
          induction b with
          | var _ => rfl
          | app f args ihb => simp only [PV1Term.subst, PV1Term.rename]; congr 1; funext j; exact ihb j
        have hl : liftSubst (fun i => PV1Term.var (b := false) (r i)) =
            (fun i => PV1Term.var (liftRen r i)) := by
          funext i; cases i using Fin.cases <;> rfl
        simp only [PV1SharpFormula.subst, PV1SharpFormula.rename, ht, hl, ih]
  exact hren skip1 q

/-- **Buss–Krajíček (1994) Direction 1 (`pls_totality_provable_in_t12`):**
For every `PV₁`-computable Polynomial Local Search instance `P : PV1PLSInstance ctx`, `T¹₂`
syntactically proves totality `[] ⊢ [∃ s ≤ P.bound, IsLocalOpt(s)]` via a concrete `T12Proof`
applying linear `Σᵇ₁-IND` to the bounded cost value `cost(s, ρ)`. -/
def pls_totality_provable_in_t12 {ctx : Nat} (P : PV1PLSInstance ctx) :
    T12Proof [] [P.totalityFormula] := by
  let C : PV1Term false ctx := P.cost.subst (substOne P.init)
  let t : PV1Term false ctx := onesLenTerm C
  -- Induction formula ψ(a, ρ) ≡ ∃ s ≤ bound(ρ), IsLocalOpt(s) ∨ (cost(s) ≤ C ∧ a ≤ bitNotLen(C, cost(s)))
  let ψ : Sigma1bFormula (ctx + 1) :=
    .bEx (P.bound.rename Fin.succ)
      (.sharp (.disj (P.isLocalOptForm.rename skip1)
        (.conj (.le (P.cost.rename skip1) (C.rename skip2))
          (.le (.var 1) (bitNotLenTerm (C.rename skip2) (P.cost.rename skip1))))))
  -- Syntactic identity for ψ[u/a]
  have hψ_subst : ∀ u : PV1Term false ctx,
      ψ.subst (substOne u) =
        .bEx P.bound
          (.sharp (.disj P.isLocalOptForm
            (.conj (.le P.cost (C.rename Fin.succ))
              (.le (u.rename Fin.succ) (bitNotLenTerm (C.rename Fin.succ) P.cost))))) := by
    intro u
    simp only [ψ, Sigma1bFormula.subst, PV1SharpFormula.subst, PV1Term.subst_rename_succ_substOne,
      sharp_subst_skip1_liftSubstOne, subst_skip1_liftSubstOne, subst_skip2_liftSubstOne,
      bitNotLenTerm, PV1Term.subst]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    funext j; fin_cases j <;> simp [vec2, subst_skip1_liftSubstOne, subst_skip2_liftSubstOne]
  -- Syntactic identity for ψ[(a+1)/a]
  have hψ_step :
      ψ.subst (substZeroInPlace (succTerm (.var 0))) =
        .bEx (P.bound.rename Fin.succ)
          (.sharp (.disj (P.isLocalOptForm.rename skip1)
            (.conj (.le (P.cost.rename skip1) (C.rename skip2))
              (.le (succTerm (.var 1)) (bitNotLenTerm (C.rename skip2) (P.cost.rename skip1)))))) := by
    have hbd : (P.bound.rename Fin.succ).subst (substZeroInPlace (succTerm (.var 0))) =
        P.bound.rename Fin.succ := by
      rw [PV1Term.subst_rename]
      have h : (fun i : Fin ctx =>
          substZeroInPlace (b := false) (succTerm (.var 0)) i.succ) =
          (fun i => PV1Term.var (b := false) i.succ) := funext fun _ => rfl
      rw [h]; clear h
      induction P.bound with
      | var _ => rfl
      | app f args ih => simp only [PV1Term.subst, PV1Term.rename]; congr 1; funext j; exact ih j
    have hvar1 : (PV1Term.var (b := false) (ctx := ctx + 2) 1).subst
        (liftSubst (substZeroInPlace (succTerm (.var 0)))) = succTerm (.var 1) := by
      simp only [PV1Term.subst, liftSubst, substZeroInPlace, Fin.cases_succ, Fin.cases_zero,
        succTerm, PV1Term.rename, vec1]
      rfl
    simp only [ψ, Sigma1bFormula.subst, PV1SharpFormula.subst, hbd,
      sharp_subst_skip1_liftStep, subst_skip1_liftStep, subst_skip2_liftStep, hvar1,
      bitNotLenTerm, PV1Term.subst]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    funext j; fin_cases j <;> simp [vec2, subst_skip1_liftStep, subst_skip2_liftStep]
  -- 1. Base case: [] ⊢ [ψ[0/a]]
  have πBase : T12Proof [] [ψ.subst (substOne zeroTerm)] := by
    rw [hψ_subst zeroTerm]
    refine .bExR P.init (.basicAx (.minLeRight P.initRaw P.bound)) ?_
    have hsub : (Sigma1bFormula.sharp (.disj P.isLocalOptForm
        (.conj (.le P.cost (C.rename Fin.succ))
          (.le (zeroTerm.rename Fin.succ) (bitNotLenTerm (C.rename Fin.succ) P.cost))))).subst
        (substOne P.init) =
        .sharp (.disj (P.isLocalOptForm.subst (substOne P.init))
          (.conj (.le C C) (.le zeroTerm (bitNotLenTerm C C)))) := by
      simp only [Sigma1bFormula.subst, PV1SharpFormula.subst, PV1Term.subst_rename_succ_substOne,
        bitNotLenTerm, PV1Term.subst]
      congr 1; congr 1; congr 1; congr 1; congr 1
      funext j; fin_cases j <;> simp [vec2, PV1Term.subst_rename_succ_substOne, C]
    rw [hsub]
    exact .sharpDisjR (.weakenR (.sharpConjR (.basicAx (.leRefl C)) (.basicAx (.zeroLe _))))
  -- 2. Induction step: [a + 1 ≤ t, ψ(a)] ⊢ [ψ(a + 1)]
  have πStep : T12Proof
      [.sharp (.le (succTerm (.var 0)) (t.rename Fin.succ)), ψ]
      [ψ.subst (substZeroInPlace (succTerm (.var 0)))] := by
    rw [hψ_step]
    refine .weakenL ?_
    -- Unpack ψ(a) via bExL into context (s, a, ρ)
    refine .bExL ?_
    simp only [List.map]
    -- Target after weakening by Fin.succ is ψ(a+1).rename Fin.succ
    let sNew : PV1Term false (ctx + 2) := P.next.rename skip1
    let costS : PV1Term false (ctx + 2) := P.cost.rename skip1
    let costNext : PV1Term false (ctx + 2) := P.nextCost.rename skip1
    let C2 : PV1Term false (ctx + 2) := C.rename skip2
    let B2 : PV1Term false (ctx + 2) := P.bound.rename skip2
    -- Note: (P.bound.rename Fin.succ).rename Fin.succ = B2
    have hB2 : (P.bound.rename Fin.succ).rename Fin.succ = B2 := by
      rw [PV1Term.rename_rename]; rfl
    -- Note: substituting u into the weakened step-conclusion body
    have hbody_sub : ∀ u : PV1Term false (ctx + 2),
        (Sigma1bFormula.sharp ((PV1SharpFormula.disj (P.isLocalOptForm.rename skip1)
          (.conj (.le (P.cost.rename skip1) (C.rename skip2))
            (.le (succTerm (.var 1))
              (bitNotLenTerm (C.rename skip2) (P.cost.rename skip1))))).rename
          (liftRen Fin.succ))).subst (substOne u) =
        .sharp (.disj
          (P.isLocalOptForm.subst (Fin.cases u (fun i => .var i.succ.succ)))
          (.conj
            (.le (P.cost.subst (Fin.cases u (fun i => .var i.succ.succ))) C2)
            (.le (succTerm (.var 1))
              (bitNotLenTerm C2 (P.cost.subst (Fin.cases u (fun i => .var i.succ.succ))))))) := by
      intro u
      have h1 : ∀ (x : PV1Term false (ctx + 1)),
          ((x.rename skip1).rename (liftRen Fin.succ)).subst (substOne u) =
            x.subst (Fin.cases u (fun i => .var i.succ.succ)) := by
        intro x
        rw [PV1Term.rename_rename, PV1Term.subst_rename]
        congr 1; funext i; cases i using Fin.cases <;> rfl
      have h2 : ∀ (x : PV1Term false ctx),
          ((x.rename skip2).rename (liftRen Fin.succ)).subst (substOne u) = x.rename skip2 := by
        intro x
        rw [PV1Term.rename_rename, PV1Term.subst_rename]
        have hf : (fun i : Fin ctx => substOne u (liftRen Fin.succ (skip2 i))) =
            (fun i => PV1Term.var (b := false) (skip2 i)) := funext fun _ => rfl
        rw [hf]; clear hf
        induction x with
        | var _ => rfl
        | app f args ih => simp only [PV1Term.subst, PV1Term.rename]; congr 1; funext j; exact ih j
      have hq : ((P.isLocalOptForm.rename skip1).rename (liftRen Fin.succ)).subst (substOne u) =
          P.isLocalOptForm.subst (Fin.cases u (fun i => .var i.succ.succ)) := by
        rw [PV1SharpFormula.rename_rename, PV1SharpFormula.subst_rename]
        congr 1; funext i; cases i using Fin.cases <;> rfl
      have hv1 : (((succTerm (.var 1 : PV1Term false (ctx + 2)))).rename
          (liftRen Fin.succ)).subst (substOne u) = succTerm (.var 1) := by
        simp only [succTerm, PV1Term.rename, PV1Term.subst, vec1, liftRen, substOne,
          Fin.cases_succ, Fin.cases_zero]
        rfl
      simp only [Sigma1bFormula.subst, PV1SharpFormula.rename,
        PV1SharpFormula.subst, hq, h1, h2, hv1, bitNotLenTerm, PV1Term.rename, PV1Term.subst]
      congr 1; congr 1; congr 1; congr 1; congr 1
      funext j; fin_cases j <;> simp [vec2, h1, h2, C2]
    have hcost_var0 : P.cost.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ)) = costS := by
      have hsub : (Fin.cases (.var 0) (fun i => PV1Term.var (b := false) i.succ.succ)) =
          (fun i : Fin (ctx + 1) => PV1Term.var (skip1 i)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hsub]
      change P.cost.subst (fun i => PV1Term.var (skip1 i)) = P.cost.rename skip1
      induction P.cost with
      | var _ => rfl
      | app f args ih => simp only [PV1Term.subst, PV1Term.rename]; congr 1; funext j; exact ih j
    have hopt_var0 : P.isLocalOptForm.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ)) =
        P.isLocalOptForm.rename skip1 := by
      have hsub : (Fin.cases (.var 0) (fun i => PV1Term.var (b := false) i.succ.succ)) =
          (fun i : Fin (ctx + 1) => PV1Term.var (skip1 i)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hsub]
      simp only [PV1PLSInstance.isLocalOptForm, PV1SharpFormula.subst, PV1SharpFormula.rename]
      have ht : ∀ t : PV1Term false (ctx + 1),
          t.subst (fun i => PV1Term.var (skip1 i)) = t.rename skip1 := by
        intro t; induction t with
        | var _ => rfl
        | app f args ih => simp only [PV1Term.subst, PV1Term.rename]; congr 1; funext j; exact ih j
      rw [ht, ht]
    have hcost_next : P.cost.subst (Fin.cases sNew (fun i => .var i.succ.succ)) = costNext := by
      simp only [costNext, PV1PLSInstance.nextCost, PV1Term.rename_subst]
      congr 1; funext i; cases i using Fin.cases <;> rfl
    -- Move disjunction to front and split
    refine .swapL (.sharpDisjL ?_ ?_)
    -- Case 1: IsLocalOpt(s) already holds -> keep s = .var 0
    · simp only [Sigma1bFormula.rename, hB2]
      refine .bExR (.var 0) (.swapL .ax) ?_
      rw [hbody_sub (.var 0), hopt_var0]
      exact .sharpDisjR .ax
    -- Case 2: cost(s) ≤ C ∧ a ≤ bitNotLen(C, cost(s))
    · simp only [Sigma1bFormula.rename, hB2]
      refine .cut (.sharp (.disj (.le costS costNext) (.le (succTerm costNext) costS)))
        (.basicAx (.leOrGt costS costNext)) (.sharpDisjL ?_ ?_)
      -- Subcase 2a: cost(s) ≤ cost(next(s)) -> IsLocalOpt(s) holds, keep s = .var 0
      · refine .bExR (.var 0) (.weakenL (.swapL .ax)) ?_
        rw [hbody_sub (.var 0), hopt_var0]
        exact .sharpDisjR .ax
      -- Subcase 2b: cost(next(s)) + 1 ≤ cost(s) -> advance to sNew = next(s)
      · refine .bExR sNew ?_ ?_
        · -- sNew ≤ B2 via minLeRight
          have hsNew : sNew = minTerm (P.nextRaw.rename skip1) B2 := by
            simp only [sNew, PV1PLSInstance.next, minTerm, condTerm, PV1Term.rename, B2]
            congr 1; funext j; fin_cases j <;> simp [vec3, vec2, PV1Term.rename, PV1Term.rename_rename]
            · funext k; fin_cases k <;> simp [vec2, PV1Term.rename_rename]; rfl
            · rfl
          rw [hsNew]
          exact .basicAx (.minLeRight (P.nextRaw.rename skip1) B2)
        · -- Body at sNew: cost(sNew) ≤ C2 ∧ succ(a) ≤ bitNotLen(C2, cost(sNew))
          rw [hbody_sub sNew, hcost_next]
          refine .sharpDisjR (.weakenR ?_)
          refine .cut (.sharp (.impl
              (.conj (.le costS C2) (.conj (.le (succTerm costNext) costS)
                (.le (.var 1) (bitNotLenTerm C2 costS))))
              (.conj (.le costNext C2) (.le (succTerm (.var 1)) (bitNotLenTerm C2 costNext)))))
            (.basicAx (.bitNotStep C2 costS costNext (.var 1))) ?_
          refine .sharpImplL ?_ .ax
          -- Prove antecedent: costS ≤ C2 ∧ (succ costNext ≤ costS ∧ a ≤ bitNotLen C2 costS)
          refine .swapL (.sharpConjL ?_)
          refine .sharpConjR .ax (.sharpConjR (.weakenL (.weakenL .ax)) (.swapL .ax))
  -- 3. Combine base & step via Σᵇ₁-IND to get [] ⊢ [ψ[t/a]], then eliminate to totalityFormula
  have πInd : T12Proof [] [ψ.subst (substOne t)] := .ind ψ t πBase πStep
  refine .cut (ψ.subst (substOne t)) (.swapR (.weakenR πInd)) ?_
  rw [hψ_subst t]
  refine .bExL ?_
  simp only [List.map]
  refine .swapL (.sharpDisjL ?_ ?_)
  -- Case 1: already IsLocalOpt(s)
  · simp only [PV1PLSInstance.totalityFormula, Sigma1bFormula.rename]
    refine .bExR (.var 0) (.swapL .ax) ?_
    have hopt : (Sigma1bFormula.sharp (P.isLocalOptForm.rename (liftRen Fin.succ))).subst
        (substOne (.var 0)) = .sharp P.isLocalOptForm := by
      simp only [Sigma1bFormula.subst, PV1SharpFormula.subst_rename]
      have hf : (fun i : Fin (ctx + 1) => substOne (b := false) (.var 0) (liftRen Fin.succ i)) =
          PV1Term.var := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hf, PV1SharpFormula.subst_var]
    rw [hopt]; exact .ax
  -- Case 2: cost(s) ≤ C' ∧ onesLen(C') ≤ bitNotLen(C', cost(s)) -> cost(s) = 0 -> cost(s) ≤ nextCost
  · simp only [PV1PLSInstance.totalityFormula, Sigma1bFormula.rename]
    let C1 : PV1Term false (ctx + 1) := C.rename Fin.succ
    have ht1 : t.rename Fin.succ = onesLenTerm C1 := by
      simp only [t, onesLenTerm, PV1Term.rename, C1]
    rw [ht1]
    refine .bExR (.var 0) (.swapL .ax) ?_
    have hopt : (Sigma1bFormula.sharp (P.isLocalOptForm.rename (liftRen Fin.succ))).subst
        (substOne (.var 0)) = .sharp P.isLocalOptForm := by
      simp only [Sigma1bFormula.subst, PV1SharpFormula.subst_rename]
      have hf : (fun i : Fin (ctx + 1) => substOne (b := false) (.var 0) (liftRen Fin.succ i)) =
          PV1Term.var := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hf, PV1SharpFormula.subst_var]
    rw [hopt]
    -- Derive cost(s) = 0 from bitNotTop
    refine .cut (.sharp (.eq P.cost zeroTerm))
      (.cut (.sharp (.impl (.conj (.le P.cost C1) (.le (onesLenTerm C1) (bitNotLenTerm C1 P.cost)))
          (.eq P.cost zeroTerm)))
        (.basicAx (.bitNotTop C1 P.cost))
        (.sharpImplL .ax .ax)) ?_
    -- Derive 0 = cost(s) via eqSymm
    refine .cut (.sharp (.eq zeroTerm P.cost))
      (.cut (.sharp (.impl (.eq P.cost zeroTerm) (.eq zeroTerm P.cost)))
        (.basicAx (.eqSymm P.cost zeroTerm))
        (.sharpImplL .ax .ax)) ?_
    -- Derive 0 ≤ nextCost via zeroLe, then eqSubst to get cost(s) ≤ nextCost
    refine .cut (.sharp (.le zeroTerm P.nextCost)) (.basicAx (.zeroLe P.nextCost)) ?_
    let leNext : Sigma1bFormula (ctx + 2) := .sharp (.le (.var 0) (P.nextCost.rename Fin.succ))
    have hsub0 : leNext.subst (substOne zeroTerm) = .sharp (.le zeroTerm P.nextCost) := by
      simp only [leNext, Sigma1bFormula.subst, PV1SharpFormula.subst,
        PV1Term.subst_rename_succ_substOne]; rfl
    have hsubC : leNext.subst (substOne P.cost) = .sharp P.isLocalOptForm := by
      simp only [leNext, Sigma1bFormula.subst, PV1SharpFormula.subst,
        PV1Term.subst_rename_succ_substOne, PV1PLSInstance.isLocalOptForm]; rfl
    refine .swapL ?_
    rw [← hsub0, ← hsubC]
    exact .eqSubst zeroTerm P.cost leNext

end PNP.KPTStudentTeacherAndT12PLS
