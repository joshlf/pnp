/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SecondOrderBoundedArithHierarchy
import PNP.SecondOrderPSpaceExpArith

/-!
# Arbitrary-Level Second-Order Bounded Arithmetic Hierarchy (`V^i` ↔ `Σ^p_i` / `PH`)

This module formalizes the arbitrary-level second-order bounded arithmetic hierarchy
`V⁰ ⊆ V¹ ⊆ V² ⊆ ⋯ ⊆ V^i ⊆ V^{i+1} ⊆ V ⊆ U¹₂ ⊆ V¹₂` of Krajíček–Pudlák–Takeuti (1991),
Buss (1986, 1995), Zambella (1996), and Cook–Nguyen (2010, Chapter IX §4), constructively and
without `Classical.choice` (`[propext, Quot.sound]`):

## Main Components

1. **Arbitrary-Level Two-Sorted Bounded Formulas (`SOFormula`) & Alternation Rank (`IsSigmaB`, `IsPiB`):**
   - Extends `SigmaB0Form` and `SigmaB1Form` (via `SOFormula.ofSigmaB0` and `SOFormula.ofSigmaB1`)
     with arbitrary Boolean connectives, bounded number quantifiers `∀x < t` / `∃x < t`, and bounded
     second-order string quantifiers `∃X ≤ t` / `∀X ≤ t` (exact length `|X| = t`).
   - Defines standard two-sorted satisfaction `satSO`, a choice-free computable Boolean evaluator
     `evalSOBool` (`evalSOBool_iff_satSO`), decidable string-quantifier alternation predicates
     `IsSigmaB i` and `IsPiB i`, rank monotonicity, negation duality, and subformula closure.
2. **Capture-Free Number Substitution, String Renaming, and `Σ^B_0`-Comprehension Substitution:**
   - Defines capture-free `SOFormula.substNum`, `SOFormula.renameStr`, and `SOFormula.substStr`
     together with exact semantic evaluation, alternation-rank preservation, and freshness lemmas.
3. **Unified Gentzen Sequent Calculus `ViProof i` (`V^i`), `VFullProof` (`V = ⋃_i V^i`), Soundness &
   Hierarchy Monotonicity:**
   - Formalizes the two-sorted anchored Gentzen sequent calculus `ViProof i L Γ Δ` (`2-BASIC` +
     `Σ^B_0-COMP` + `Σ^B_i-IND` with `Σ^B_i ∪ Π^B_i`-cut) and its union `VFullProof`.
   - Proves unconditional standard-model soundness (`viProof_sound`, `vFullProof_sound`) and the
     complete inclusion chain `V⁰ ⊆ VTC⁰ ⊆ VNC¹ ⊆ V¹ ⊆ V² ⊆ ⋯ ⊆ V^i ⊆ V^{i+1} ⊆ V ⊆ U¹₂ ⊆ V¹₂`
     (`vi_embeds_in_v_succ`, `v0_embeds_in_vi`, `v1_embeds_in_v1_calc`, `vi_embeds_in_u12`).
4. **Exact Polynomial-Hierarchy Definability (`Σ^B_i ↔ Σ^p_i`, `Π^B_i ↔ Π^p_i`, `SOFormula ↔ PH`):**
   - Defines the arbitrary-level clocked `BinaryMachine` polynomial hierarchy `InBM_SigmaP i`,
     `InBM_PiP i`, and `InBM_PH = ⋃_i Σ^p_i` and proves exact definability equivalence
     `sigmaBi_iff_inBM_SigmaP`, `piBi_iff_inBM_PiP` (for every `i ≥ 1`), and
     `soDefinable_iff_inBM_PH` (for all `PH`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice hiding Word

/-! ## Section 1: Arbitrary-Level Second-Order Bounded Formulas (`SOFormula`) & `Σ^B_i` / `Π^B_i` -/

/-- Arbitrary-level two-sorted bounded formulas extending `SigmaB0Form` with Boolean connectives,
bounded number quantifiers `∀x < t` / `∃x < t`, and bounded string quantifiers `∃X ≤ t` / `∀X ≤ t`
(quantifying over binary words of length `t`). -/
inductive SOFormula : Type where
  | s0 (φ : SigmaB0Form)
  | neg (φ : SOFormula)
  | and (φ ψ : SOFormula)
  | or (φ ψ : SOFormula)
  | imp (φ ψ : SOFormula)
  | bAll (x : Nat) (bound : NumTerm) (φ : SOFormula)
  | bEx (x : Nat) (bound : NumTerm) (φ : SOFormula)
  | exStr (X : Nat) (lenTerm : NumTerm) (φ : SOFormula)
  | allStr (X : Nat) (lenTerm : NumTerm) (φ : SOFormula)
  deriving DecidableEq, Repr

/-- Embed a `SigmaB0Form` into `SOFormula`. -/
def SOFormula.ofSigmaB0 (φ : SigmaB0Form) : SOFormula :=
  .s0 φ

/-- Embed a strict `SigmaB1Form` into `SOFormula`. -/
def SOFormula.ofSigmaB1 : SigmaB1Form → SOFormula
  | .s0 φ => .s0 φ
  | .bExStr Y t φ => .exStr Y t (.s0 φ)

/-- Derived biconditional `(φ → ψ) ∧ (ψ → φ)` on `SOFormula`. -/
def SOFormula.iff (φ ψ : SOFormula) : SOFormula :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Syntactic AST size of an `SOFormula`. -/
def SOFormula.size : SOFormula → Nat
  | .s0 _ => 1
  | .neg φ => φ.size + 1
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.size + ψ.size + 1
  | .bAll _ _ φ | .bEx _ _ φ | .exStr _ _ φ | .allStr _ _ φ => φ.size + 1

/-- Standard two-sorted satisfaction of an `SOFormula` in `(ℕ, Word)` under number assignment `ρ`
and string assignment `σ`. -/
def satSO : (Nat → Nat) → (Nat → Word) → SOFormula → Prop
  | ρ, σ, .s0 φ => satSigmaB0 ρ σ φ = true
  | ρ, σ, .neg φ => ¬ satSO ρ σ φ
  | ρ, σ, .and φ ψ => satSO ρ σ φ ∧ satSO ρ σ ψ
  | ρ, σ, .or φ ψ => satSO ρ σ φ ∨ satSO ρ σ ψ
  | ρ, σ, .imp φ ψ => satSO ρ σ φ → satSO ρ σ ψ
  | ρ, σ, .bAll x b φ => ∀ k, k < b.eval ρ σ → satSO (updateEnv ρ x k) σ φ
  | ρ, σ, .bEx x b φ => ∃ k, k < b.eval ρ σ ∧ satSO (updateEnv ρ x k) σ φ
  | ρ, σ, .exStr X t φ => ∃ w : Word, w.length = t.eval ρ σ ∧ satSO ρ (updateEnv σ X w) φ
  | ρ, σ, .allStr X t φ => ∀ w : Word, w.length = t.eval ρ σ → satSO ρ (updateEnv σ X w) φ

/-- Exact semantic agreement between `satSO` on `SOFormula.ofSigmaB1` and `satSigmaB1`. -/
theorem satSO_ofSigmaB1 (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ δ : SigmaB1Form, satSO ρ σ (SOFormula.ofSigmaB1 δ) ↔ satSigmaB1 ρ σ δ
  | .s0 _ => Iff.rfl
  | .bExStr _ _ _ => Iff.rfl

/-- Exhaustive finite list of all binary words of exact length `m`. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | m + 1 =>
      let prev := allWordsOfLen m
      prev.map (false :: ·) ++ prev.map (true :: ·)

/-- Membership in `allWordsOfLen m` holds if and only if the word has length `m`. -/
theorem mem_allWordsOfLen_iff : ∀ (m : Nat) (w : Word), w ∈ allWordsOfLen m ↔ w.length = m
  | 0, w => by
      simp only [allWordsOfLen, List.mem_singleton, List.length_eq_zero_iff]
  | m + 1, w => by
      simp only [allWordsOfLen, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · rw [List.length_cons, (mem_allWordsOfLen_iff m u).mp hu]
        · rw [List.length_cons, (mem_allWordsOfLen_iff m u).mp hu]
      · intro hlen
        cases w with
        | nil => simp at hlen
        | cons b rest =>
            have hrest : rest ∈ allWordsOfLen m :=
              (mem_allWordsOfLen_iff m rest).mpr (Nat.succ.inj hlen)
            cases b
            · exact Or.inl ⟨rest, hrest, rfl⟩
            · exact Or.inr ⟨rest, hrest, rfl⟩

/-- Choice-free computable Boolean evaluator for arbitrary `SOFormula` over finite bounded domains. -/
def evalSOBool (ρ : Nat → Nat) (σ : Nat → Word) : SOFormula → Bool
  | .s0 φ => satSigmaB0 ρ σ φ
  | .neg φ => !(evalSOBool ρ σ φ)
  | .and φ ψ => evalSOBool ρ σ φ && evalSOBool ρ σ ψ
  | .or φ ψ => evalSOBool ρ σ φ || evalSOBool ρ σ ψ
  | .imp φ ψ => !(evalSOBool ρ σ φ) || evalSOBool ρ σ ψ
  | .bAll x b φ => (List.range (b.eval ρ σ)).all fun k => evalSOBool (updateEnv ρ x k) σ φ
  | .bEx x b φ => (List.range (b.eval ρ σ)).any fun k => evalSOBool (updateEnv ρ x k) σ φ
  | .exStr X t φ => (allWordsOfLen (t.eval ρ σ)).any fun w => evalSOBool ρ (updateEnv σ X w) φ
  | .allStr X t φ => (allWordsOfLen (t.eval ρ σ)).all fun w => evalSOBool ρ (updateEnv σ X w) φ

/-- Exact constructive correspondence `evalSOBool ρ σ φ = true ↔ satSO ρ σ φ`. -/
theorem evalSOBool_iff_satSO : ∀ (φ : SOFormula) (ρ : Nat → Nat) (σ : Nat → Word),
    evalSOBool ρ σ φ = true ↔ satSO ρ σ φ
  | .s0 _, _, _ => Iff.rfl
  | .neg φ, ρ, σ => by
      dsimp only [evalSOBool, satSO]
      rw [← evalSOBool_iff_satSO φ ρ σ]
      cases evalSOBool ρ σ φ <;> simp
  | .and φ ψ, ρ, σ => by
      simp only [evalSOBool, satSO, Bool.and_eq_true,
        evalSOBool_iff_satSO φ ρ σ, evalSOBool_iff_satSO ψ ρ σ]
  | .or φ ψ, ρ, σ => by
      simp only [evalSOBool, satSO, Bool.or_eq_true,
        evalSOBool_iff_satSO φ ρ σ, evalSOBool_iff_satSO ψ ρ σ]
  | .imp φ ψ, ρ, σ => by
      dsimp only [evalSOBool, satSO]
      rw [← evalSOBool_iff_satSO φ ρ σ, ← evalSOBool_iff_satSO ψ ρ σ]
      cases evalSOBool ρ σ φ <;> cases evalSOBool ρ σ ψ <;> simp
  | .bAll x b φ, ρ, σ => by
      simp only [evalSOBool, satSO, List.all_eq_true, List.mem_range]
      exact forall_congr' fun k => imp_congr_right fun _ =>
        evalSOBool_iff_satSO φ (updateEnv ρ x k) σ
  | .bEx x b φ, ρ, σ => by
      simp only [evalSOBool, satSO, List.any_eq_true, List.mem_range]
      exact exists_congr fun k => and_congr_right fun _ =>
        evalSOBool_iff_satSO φ (updateEnv ρ x k) σ
  | .exStr X t φ, ρ, σ => by
      simp only [evalSOBool, satSO, List.any_eq_true, mem_allWordsOfLen_iff]
      exact exists_congr fun w => and_congr_right fun _ =>
        evalSOBool_iff_satSO φ ρ (updateEnv σ X w)
  | .allStr X t φ, ρ, σ => by
      simp only [evalSOBool, satSO, List.all_eq_true, mem_allWordsOfLen_iff]
      exact forall_congr' fun w => imp_congr_right fun _ =>
        evalSOBool_iff_satSO φ ρ (updateEnv σ X w)

/-- Choice-free excluded middle for standard-model satisfaction of any `SOFormula`. -/
theorem satSO_em (ρ : Nat → Nat) (σ : Nat → Word) (φ : SOFormula) :
    satSO ρ σ φ ∨ ¬ satSO ρ σ φ := by
  cases h : evalSOBool ρ σ φ with
  | true => exact Or.inl ((evalSOBool_iff_satSO φ ρ σ).mp h)
  | false =>
      refine Or.inr fun hsat => ?_
      have ht := (evalSOBool_iff_satSO φ ρ σ).mpr hsat
      rw [h] at ht
      cases ht

/-- Semantic equivalence of `SOFormula.iff`. -/
theorem satSO_iff (ρ : Nat → Nat) (σ : Nat → Word) (φ ψ : SOFormula) :
    satSO ρ σ (SOFormula.iff φ ψ) ↔ (satSO ρ σ φ ↔ satSO ρ σ ψ) :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Decidable check for whether an `SOFormula` contains no bounded string quantifiers (`Σ^B_0`). -/
def hasNoStrQuant : SOFormula → Bool
  | .s0 _ => true
  | .neg φ => hasNoStrQuant φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => hasNoStrQuant φ && hasNoStrQuant ψ
  | .bAll _ _ φ | .bEx _ _ φ => hasNoStrQuant φ
  | .exStr _ _ _ | .allStr _ _ _ => false

mutual
  private def isSigmaBStep (prevS prevP : SOFormula → Bool) : SOFormula → Bool
    | .s0 _ => true
    | .neg φ => isPiBStep prevS prevP φ
    | .and φ ψ | .or φ ψ => isSigmaBStep prevS prevP φ && isSigmaBStep prevS prevP ψ
    | .imp φ ψ => isPiBStep prevS prevP φ && isSigmaBStep prevS prevP ψ
    | .bAll _ _ φ | .bEx _ _ φ => isSigmaBStep prevS prevP φ
    | .exStr _ _ φ => isSigmaBStep prevS prevP φ
    | .allStr X t φ => prevP (.allStr X t φ)

  private def isPiBStep (prevS prevP : SOFormula → Bool) : SOFormula → Bool
    | .s0 _ => true
    | .neg φ => isSigmaBStep prevS prevP φ
    | .and φ ψ | .or φ ψ => isPiBStep prevS prevP φ && isPiBStep prevS prevP ψ
    | .imp φ ψ => isSigmaBStep prevS prevP φ && isPiBStep prevS prevP ψ
    | .bAll _ _ φ | .bEx _ _ φ => isPiBStep prevS prevP φ
    | .exStr X t φ => prevS (.exStr X t φ)
    | .allStr _ _ φ => isPiBStep prevS prevP φ
end

private def rankPairSO : Nat → (SOFormula → Bool) × (SOFormula → Bool)
  | 0 => (hasNoStrQuant, hasNoStrQuant)
  | i + 1 =>
      let rp := rankPairSO i
      (isSigmaBStep rp.1 rp.2, isPiBStep rp.1 rp.2)

/-- Decidable Cook–Nguyen syntactic string-quantifier alternation class `Σ^B_i`. -/
def IsSigmaB (i : Nat) (φ : SOFormula) : Bool :=
  (rankPairSO i).1 φ

/-- Decidable Cook–Nguyen syntactic string-quantifier alternation class `Π^B_i`. -/
def IsPiB (i : Nat) (φ : SOFormula) : Bool :=
  (rankPairSO i).2 φ

/-- Decidable membership in `Σ^B_i ∪ Π^B_i`. -/
def IsSigmaOrPiB (i : Nat) (φ : SOFormula) : Bool :=
  IsSigmaB i φ || IsPiB i φ

/-- Decidable check that every formula in a list belongs to `Σ^B_i ∪ Π^B_i`. -/
def AllSigmaOrPiB (i : Nat) (Γ : List SOFormula) : Bool :=
  Γ.all (IsSigmaOrPiB i)

/-- At level `0`, `IsSigmaB 0` coincides with string-quantifier-free formulas `hasNoStrQuant`. -/
@[simp] theorem isSigmaB_zero (φ : SOFormula) : IsSigmaB 0 φ = hasNoStrQuant φ := rfl

/-- At level `0`, `IsPiB 0` coincides with string-quantifier-free formulas `hasNoStrQuant`. -/
@[simp] theorem isPiB_zero (φ : SOFormula) : IsPiB 0 φ = hasNoStrQuant φ := rfl

/-- Negation dualizes `IsSigmaB i` into `IsPiB i`. -/
@[simp] theorem isSigmaB_neg (i : Nat) (φ : SOFormula) : IsSigmaB i (.neg φ) = IsPiB i φ := by
  cases i <;> rfl

/-- Negation dualizes `IsPiB i` into `IsSigmaB i`. -/
@[simp] theorem isPiB_neg (i : Nat) (φ : SOFormula) : IsPiB i (.neg φ) = IsSigmaB i φ := by
  cases i <;> rfl

/-- Unfolding `IsSigmaB (i + 1)` on `.and`. -/
@[simp] theorem isSigmaB_succ_and (i : Nat) (φ ψ : SOFormula) :
    IsSigmaB (i + 1) (.and φ ψ) = (IsSigmaB (i + 1) φ && IsSigmaB (i + 1) ψ) := rfl

/-- Unfolding `IsPiB (i + 1)` on `.and`. -/
@[simp] theorem isPiB_succ_and (i : Nat) (φ ψ : SOFormula) :
    IsPiB (i + 1) (.and φ ψ) = (IsPiB (i + 1) φ && IsPiB (i + 1) ψ) := rfl

/-- Unfolding `IsSigmaB (i + 1)` on `.or`. -/
@[simp] theorem isSigmaB_succ_or (i : Nat) (φ ψ : SOFormula) :
    IsSigmaB (i + 1) (.or φ ψ) = (IsSigmaB (i + 1) φ && IsSigmaB (i + 1) ψ) := rfl

/-- Unfolding `IsPiB (i + 1)` on `.or`. -/
@[simp] theorem isPiB_succ_or (i : Nat) (φ ψ : SOFormula) :
    IsPiB (i + 1) (.or φ ψ) = (IsPiB (i + 1) φ && IsPiB (i + 1) ψ) := rfl

/-- Unfolding `IsSigmaB (i + 1)` on `.imp`. -/
@[simp] theorem isSigmaB_succ_imp (i : Nat) (φ ψ : SOFormula) :
    IsSigmaB (i + 1) (.imp φ ψ) = (IsPiB (i + 1) φ && IsSigmaB (i + 1) ψ) := rfl

/-- Unfolding `IsPiB (i + 1)` on `.imp`. -/
@[simp] theorem isPiB_succ_imp (i : Nat) (φ ψ : SOFormula) :
    IsPiB (i + 1) (.imp φ ψ) = (IsSigmaB (i + 1) φ && IsPiB (i + 1) ψ) := rfl

/-- Unfolding `IsSigmaB (i + 1)` on `.bAll`. -/
@[simp] theorem isSigmaB_succ_bAll (i x : Nat) (b : NumTerm) (φ : SOFormula) :
    IsSigmaB (i + 1) (.bAll x b φ) = IsSigmaB (i + 1) φ := rfl

/-- Unfolding `IsPiB (i + 1)` on `.bAll`. -/
@[simp] theorem isPiB_succ_bAll (i x : Nat) (b : NumTerm) (φ : SOFormula) :
    IsPiB (i + 1) (.bAll x b φ) = IsPiB (i + 1) φ := rfl

/-- Unfolding `IsSigmaB (i + 1)` on `.bEx`. -/
@[simp] theorem isSigmaB_succ_bEx (i x : Nat) (b : NumTerm) (φ : SOFormula) :
    IsSigmaB (i + 1) (.bEx x b φ) = IsSigmaB (i + 1) φ := rfl

/-- Unfolding `IsPiB (i + 1)` on `.bEx`. -/
@[simp] theorem isPiB_succ_bEx (i x : Nat) (b : NumTerm) (φ : SOFormula) :
    IsPiB (i + 1) (.bEx x b φ) = IsPiB (i + 1) φ := rfl

/-- Unfolding `IsSigmaB (i + 1)` on `.exStr`. -/
@[simp] theorem isSigmaB_succ_exStr (i X : Nat) (t : NumTerm) (φ : SOFormula) :
    IsSigmaB (i + 1) (.exStr X t φ) = IsSigmaB (i + 1) φ := rfl

/-- Unfolding `IsPiB (i + 1)` on `.exStr`. -/
@[simp] theorem isPiB_succ_exStr (i X : Nat) (t : NumTerm) (φ : SOFormula) :
    IsPiB (i + 1) (.exStr X t φ) = IsSigmaB i (.exStr X t φ) := rfl

/-- Unfolding `IsSigmaB (i + 1)` on `.allStr`. -/
@[simp] theorem isSigmaB_succ_allStr (i X : Nat) (t : NumTerm) (φ : SOFormula) :
    IsSigmaB (i + 1) (.allStr X t φ) = IsPiB i (.allStr X t φ) := rfl

/-- Unfolding `IsPiB (i + 1)` on `.allStr`. -/
@[simp] theorem isPiB_succ_allStr (i X : Nat) (t : NumTerm) (φ : SOFormula) :
    IsPiB (i + 1) (.allStr X t φ) = IsPiB (i + 1) φ := rfl

/-- Every embedded `SigmaB0Form` lies in `Σ^B_i` and `Π^B_i` for every `i`. -/
@[simp] theorem isSigmaB_s0 (i : Nat) (φ : SigmaB0Form) : IsSigmaB i (.s0 φ) = true := by
  cases i <;> rfl

/-- Every embedded `SigmaB0Form` lies in `Π^B_i` for every `i`. -/
@[simp] theorem isPiB_s0 (i : Nat) (φ : SigmaB0Form) : IsPiB i (.s0 φ) = true := by
  cases i <;> rfl

private theorem isStepSO_mono (s₁ p₁ s₂ p₂ : SOFormula → Bool)
    (hs : ∀ φ, s₁ φ = true → s₂ φ = true)
    (hp : ∀ φ, p₁ φ = true → p₂ φ = true) :
    ∀ φ : SOFormula,
      (isSigmaBStep s₁ p₁ φ = true → isSigmaBStep s₂ p₂ φ = true) ∧
      (isPiBStep s₁ p₁ φ = true → isPiBStep s₂ p₂ φ = true)
  | .s0 _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .neg φ =>
      let ih := isStepSO_mono s₁ p₁ s₂ p₂ hs hp φ
      ⟨fun h => ih.2 h, fun h => ih.1 h⟩
  | .and φ ψ | .or φ ψ =>
      let ih1 := isStepSO_mono s₁ p₁ s₂ p₂ hs hp φ
      let ih2 := isStepSO_mono s₁ p₁ s₂ p₂ hs hp ψ
      ⟨fun h => by
        simp only [isSigmaBStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.1 h.1, ih2.1 h.2⟩,
       fun h => by
        simp only [isPiBStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.2 h.1, ih2.2 h.2⟩⟩
  | .imp φ ψ =>
      let ih1 := isStepSO_mono s₁ p₁ s₂ p₂ hs hp φ
      let ih2 := isStepSO_mono s₁ p₁ s₂ p₂ hs hp ψ
      ⟨fun h => by
        simp only [isSigmaBStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.2 h.1, ih2.1 h.2⟩,
       fun h => by
        simp only [isPiBStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.1 h.1, ih2.2 h.2⟩⟩
  | .bAll _ _ φ | .bEx _ _ φ => isStepSO_mono s₁ p₁ s₂ p₂ hs hp φ
  | .exStr X t φ =>
      let ih := isStepSO_mono s₁ p₁ s₂ p₂ hs hp φ
      ⟨fun h => ih.1 h, fun h => hs (.exStr X t φ) h⟩
  | .allStr X t φ =>
      let ih := isStepSO_mono s₁ p₁ s₂ p₂ hs hp φ
      ⟨fun h => hp (.allStr X t φ) h, fun h => ih.2 h⟩

private theorem hasNoStrQuant_to_step :
    ∀ φ : SOFormula,
      (hasNoStrQuant φ = true → isSigmaBStep hasNoStrQuant hasNoStrQuant φ = true) ∧
      (hasNoStrQuant φ = true → isPiBStep hasNoStrQuant hasNoStrQuant φ = true)
  | .s0 _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .neg φ =>
      let ih := hasNoStrQuant_to_step φ
      ⟨fun h => ih.2 h, fun h => ih.1 h⟩
  | .and φ ψ | .or φ ψ =>
      let ih1 := hasNoStrQuant_to_step φ
      let ih2 := hasNoStrQuant_to_step ψ
      ⟨fun h => by
        simp only [hasNoStrQuant, isSigmaBStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.1 h.1, ih2.1 h.2⟩,
       fun h => by
        simp only [hasNoStrQuant, isPiBStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.2 h.1, ih2.2 h.2⟩⟩
  | .imp φ ψ =>
      let ih1 := hasNoStrQuant_to_step φ
      let ih2 := hasNoStrQuant_to_step ψ
      ⟨fun h => by
        simp only [hasNoStrQuant, isSigmaBStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.2 h.1, ih2.1 h.2⟩,
       fun h => by
        simp only [hasNoStrQuant, isPiBStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.1 h.1, ih2.2 h.2⟩⟩
  | .bAll _ _ φ | .bEx _ _ φ => hasNoStrQuant_to_step φ
  | .exStr _ _ _ | .allStr _ _ _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

/-- Simultaneous single-step monotonicity for `IsSigmaB` and `IsPiB`. -/
theorem isSigmaPiB_succ_step : ∀ (i : Nat) (φ : SOFormula),
    (IsSigmaB i φ = true → IsSigmaB (i + 1) φ = true) ∧
    (IsPiB i φ = true → IsPiB (i + 1) φ = true)
  | 0, φ => hasNoStrQuant_to_step φ
  | i + 1, φ =>
      isStepSO_mono (IsSigmaB i) (IsPiB i) (IsSigmaB (i + 1)) (IsPiB (i + 1))
        (fun ψ => (isSigmaPiB_succ_step i ψ).1)
        (fun ψ => (isSigmaPiB_succ_step i ψ).2) φ

/-- Monotonicity of `IsSigmaB` in the alternation rank `i ≤ j`. -/
theorem isSigmaB_mono {i j : Nat} (hij : i ≤ j) (φ : SOFormula)
    (h : IsSigmaB i φ = true) : IsSigmaB j φ = true := by
  induction hij with
  | refl => exact h
  | step _ ih => exact (isSigmaPiB_succ_step _ φ).1 ih

/-- Monotonicity of `IsPiB` in the alternation rank `i ≤ j`. -/
theorem isPiB_mono {i j : Nat} (hij : i ≤ j) (φ : SOFormula)
    (h : IsPiB i φ = true) : IsPiB j φ = true := by
  induction hij with
  | refl => exact h
  | step _ ih => exact (isSigmaPiB_succ_step _ φ).2 ih

/-- Simultaneous cross-monotonicity `Π^B_i ⊆ Σ^B_{i+1}` and `Σ^B_i ⊆ Π^B_{i+1}`. -/
theorem isSigmaPiB_cross_succ : ∀ (i : Nat) (φ : SOFormula),
    (IsPiB i φ = true → IsSigmaB (i + 1) φ = true) ∧
    (IsSigmaB i φ = true → IsPiB (i + 1) φ = true)
  | 0, φ => hasNoStrQuant_to_step φ
  | i + 1, φ => by
      induction φ with
      | s0 _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | neg ψ ih => exact ⟨fun h => ih.2 h, fun h => ih.1 h⟩
      | and ψ₁ ψ₂ ih1 ih2 | or ψ₁ ψ₂ ih1 ih2 =>
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [isPiB_succ_and, isPiB_succ_or, isSigmaB_succ_and, isSigmaB_succ_or,
              Bool.and_eq_true] at h ⊢
            exact ⟨ih1.1 h.1, ih2.1 h.2⟩
          · simp only [isPiB_succ_and, isPiB_succ_or, isSigmaB_succ_and, isSigmaB_succ_or,
              Bool.and_eq_true] at h ⊢
            exact ⟨ih1.2 h.1, ih2.2 h.2⟩
      | imp ψ₁ ψ₂ ih1 ih2 =>
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [isPiB_succ_imp, isSigmaB_succ_imp, Bool.and_eq_true] at h ⊢
            exact ⟨ih1.2 h.1, ih2.1 h.2⟩
          · simp only [isPiB_succ_imp, isSigmaB_succ_imp, Bool.and_eq_true] at h ⊢
            exact ⟨ih1.1 h.1, ih2.2 h.2⟩
      | bAll _ _ _ ih | bEx _ _ _ ih => exact ih
      | exStr X t ψ _ =>
          refine ⟨fun h => ?_, fun h => h⟩
          exact (isSigmaPiB_succ_step (i + 1) (.exStr X t ψ)).1
            ((isSigmaPiB_succ_step i (.exStr X t ψ)).1 h)
      | allStr X t ψ _ =>
          refine ⟨fun h => h, fun h => ?_⟩
          exact (isSigmaPiB_succ_step (i + 1) (.allStr X t ψ)).2
            ((isSigmaPiB_succ_step i (.allStr X t ψ)).2 h)

/-- Every `Π^B_i` formula belongs to `Σ^B_{i+1}`. -/
theorem isPiB_to_isSigmaB_succ {i : Nat} {φ : SOFormula} (h : IsPiB i φ = true) :
    IsSigmaB (i + 1) φ = true :=
  (isSigmaPiB_cross_succ i φ).1 h

/-- Every `Σ^B_i` formula belongs to `Π^B_{i+1}`. -/
theorem isSigmaB_to_isPiB_succ {i : Nat} {φ : SOFormula} (h : IsSigmaB i φ = true) :
    IsPiB (i + 1) φ = true :=
  (isSigmaPiB_cross_succ i φ).2 h

/-- Every `Σ^B_1` formula embedded via `SOFormula.ofSigmaB1` satisfies `IsSigmaB 1 = true`. -/
theorem isSigmaB_ofSigmaB1 (δ : SigmaB1Form) : IsSigmaB 1 (SOFormula.ofSigmaB1 δ) = true := by
  cases δ <;> rfl

/-- Monotonicity of `IsSigmaOrPiB` in the rank `i ≤ j`. -/
theorem isSigmaOrPiB_mono {i j : Nat} (hij : i ≤ j) {φ : SOFormula}
    (h : IsSigmaOrPiB i φ = true) : IsSigmaOrPiB j φ = true := by
  simp only [IsSigmaOrPiB, Bool.or_eq_true] at h ⊢
  exact h.imp (isSigmaB_mono hij φ) (isPiB_mono hij φ)

/-- Monotonicity of `AllSigmaOrPiB` in the rank `i ≤ j`. -/
theorem allSigmaOrPiB_mono {i j : Nat} (hij : i ≤ j) {Γ : List SOFormula}
    (h : AllSigmaOrPiB i Γ = true) : AllSigmaOrPiB j Γ = true := by
  simp only [AllSigmaOrPiB, List.all_eq_true] at h ⊢
  exact fun φ hφ => isSigmaOrPiB_mono hij (h φ hφ)

/-- Negation preserves `IsSigmaOrPiB i`. -/
@[simp] theorem isSigmaOrPiB_neg (i : Nat) (φ : SOFormula) :
    IsSigmaOrPiB i (.neg φ) = IsSigmaOrPiB i φ := by
  simp only [IsSigmaOrPiB, isSigmaB_neg, isPiB_neg, Bool.or_comm]

/-- Subformula decomposition of `IsSigmaOrPiB i` on conjunctions. -/
theorem isSigmaOrPiB_and_elim {i : Nat} {φ ψ : SOFormula}
    (h : IsSigmaOrPiB i (.and φ ψ) = true) :
    IsSigmaOrPiB i φ = true ∧ IsSigmaOrPiB i ψ = true := by
  cases i with
  | zero =>
      simp only [IsSigmaOrPiB, isSigmaB_zero, isPiB_zero, hasNoStrQuant, Bool.or_self,
        Bool.and_eq_true] at h ⊢
      exact h
  | succ k =>
      simp only [IsSigmaOrPiB, isSigmaB_succ_and, isPiB_succ_and, Bool.or_eq_true,
        Bool.and_eq_true] at h ⊢
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Or.inl h1, Or.inl h2⟩
      · exact ⟨Or.inr h1, Or.inr h2⟩

/-- Subformula decomposition of `IsSigmaOrPiB i` on disjunctions. -/
theorem isSigmaOrPiB_or_elim {i : Nat} {φ ψ : SOFormula}
    (h : IsSigmaOrPiB i (.or φ ψ) = true) :
    IsSigmaOrPiB i φ = true ∧ IsSigmaOrPiB i ψ = true := by
  cases i with
  | zero =>
      simp only [IsSigmaOrPiB, isSigmaB_zero, isPiB_zero, hasNoStrQuant, Bool.or_self,
        Bool.and_eq_true] at h ⊢
      exact h
  | succ k =>
      simp only [IsSigmaOrPiB, isSigmaB_succ_or, isPiB_succ_or, Bool.or_eq_true,
        Bool.and_eq_true] at h ⊢
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Or.inl h1, Or.inl h2⟩
      · exact ⟨Or.inr h1, Or.inr h2⟩

/-- Subformula decomposition of `IsSigmaOrPiB i` on implications. -/
theorem isSigmaOrPiB_imp_elim {i : Nat} {φ ψ : SOFormula}
    (h : IsSigmaOrPiB i (.imp φ ψ) = true) :
    IsSigmaOrPiB i φ = true ∧ IsSigmaOrPiB i ψ = true := by
  cases i with
  | zero =>
      simp only [IsSigmaOrPiB, isSigmaB_zero, isPiB_zero, hasNoStrQuant, Bool.or_self,
        Bool.and_eq_true] at h ⊢
      exact h
  | succ k =>
      simp only [IsSigmaOrPiB, isSigmaB_succ_imp, isPiB_succ_imp, Bool.or_eq_true,
        Bool.and_eq_true] at h ⊢
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Or.inr h1, Or.inl h2⟩
      · exact ⟨Or.inl h1, Or.inr h2⟩

/-- Subformula decomposition of `IsSigmaOrPiB i` on bounded universal number quantifiers. -/
theorem isSigmaOrPiB_bAll_elim {i x : Nat} {b : NumTerm} {φ : SOFormula}
    (h : IsSigmaOrPiB i (.bAll x b φ) = true) : IsSigmaOrPiB i φ = true := by
  cases i <;> exact h

/-- Subformula decomposition of `IsSigmaOrPiB i` on bounded existential number quantifiers. -/
theorem isSigmaOrPiB_bEx_elim {i x : Nat} {b : NumTerm} {φ : SOFormula}
    (h : IsSigmaOrPiB i (.bEx x b φ) = true) : IsSigmaOrPiB i φ = true := by
  cases i <;> exact h

/-- Subformula decomposition of `IsSigmaOrPiB i` on bounded existential string quantifiers. -/
theorem isSigmaOrPiB_exStr_elim {i X : Nat} {t : NumTerm} {φ : SOFormula}
    (h : IsSigmaOrPiB i (.exStr X t φ) = true) : IsSigmaOrPiB i φ = true := by
  cases i with
  | zero => simp [IsSigmaOrPiB, hasNoStrQuant] at h
  | succ k =>
      simp only [IsSigmaOrPiB, isSigmaB_succ_exStr, isPiB_succ_exStr, Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · exact Or.inl h1
      · cases k with
        | zero => simp [hasNoStrQuant] at h2
        | succ k' => exact Or.inl (isSigmaB_mono (Nat.le_succ _) φ h2)

/-- Subformula decomposition of `IsSigmaOrPiB i` on bounded universal string quantifiers. -/
theorem isSigmaOrPiB_allStr_elim {i X : Nat} {t : NumTerm} {φ : SOFormula}
    (h : IsSigmaOrPiB i (.allStr X t φ) = true) : IsSigmaOrPiB i φ = true := by
  cases i with
  | zero => simp [IsSigmaOrPiB, hasNoStrQuant] at h
  | succ k =>
      simp only [IsSigmaOrPiB, isSigmaB_succ_allStr, isPiB_succ_allStr, Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · cases k with
        | zero => simp [hasNoStrQuant] at h1
        | succ k' => exact Or.inr (isPiB_mono (Nat.le_succ _) φ h1)
      · exact Or.inr h2

/-- Upper bound on the string-quantifier alternation rank of an `SOFormula`. -/
def SOFormula.maxRank : SOFormula → Nat
  | .s0 _ => 0
  | .neg φ => φ.maxRank + 1
  | .and φ ψ | .or φ ψ => max φ.maxRank ψ.maxRank
  | .imp φ ψ => max (φ.maxRank + 1) ψ.maxRank
  | .bAll _ _ φ | .bEx _ _ φ => φ.maxRank
  | .exStr _ _ φ => max 1 φ.maxRank
  | .allStr _ _ φ => φ.maxRank + 2

/-- Every `SOFormula` lies in `Σ^B_{φ.maxRank}`. -/
theorem isSigmaB_maxRank : ∀ φ : SOFormula, IsSigmaB φ.maxRank φ = true
  | .s0 _ => rfl
  | .neg φ => by
      dsimp only [SOFormula.maxRank]
      rw [isSigmaB_neg]
      exact isSigmaB_to_isPiB_succ (isSigmaB_maxRank φ)
  | .and φ ψ => by
      dsimp only [SOFormula.maxRank]
      have h1 := isSigmaB_mono (Nat.le_max_left φ.maxRank ψ.maxRank) φ (isSigmaB_maxRank φ)
      have h2 := isSigmaB_mono (Nat.le_max_right φ.maxRank ψ.maxRank) ψ (isSigmaB_maxRank ψ)
      cases hm : max φ.maxRank ψ.maxRank with
      | zero =>
          rw [hm] at h1 h2
          simp only [isSigmaB_zero, hasNoStrQuant, Bool.and_eq_true] at h1 h2 ⊢
          exact ⟨h1, h2⟩
      | succ k =>
          rw [hm] at h1 h2
          simp only [isSigmaB_succ_and, Bool.and_eq_true]
          exact ⟨h1, h2⟩
  | .or φ ψ => by
      dsimp only [SOFormula.maxRank]
      have h1 := isSigmaB_mono (Nat.le_max_left φ.maxRank ψ.maxRank) φ (isSigmaB_maxRank φ)
      have h2 := isSigmaB_mono (Nat.le_max_right φ.maxRank ψ.maxRank) ψ (isSigmaB_maxRank ψ)
      cases hm : max φ.maxRank ψ.maxRank with
      | zero =>
          rw [hm] at h1 h2
          simp only [isSigmaB_zero, hasNoStrQuant, Bool.and_eq_true] at h1 h2 ⊢
          exact ⟨h1, h2⟩
      | succ k =>
          rw [hm] at h1 h2
          simp only [isSigmaB_succ_or, Bool.and_eq_true]
          exact ⟨h1, h2⟩
  | .imp φ ψ => by
      dsimp only [SOFormula.maxRank]
      have hpos : 0 < max (φ.maxRank + 1) ψ.maxRank := Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_max_left _ _)
      have h1 : IsPiB (max (φ.maxRank + 1) ψ.maxRank) φ = true :=
        isPiB_mono (Nat.le_max_left _ _) φ (isSigmaB_to_isPiB_succ (isSigmaB_maxRank φ))
      have h2 : IsSigmaB (max (φ.maxRank + 1) ψ.maxRank) ψ = true :=
        isSigmaB_mono (Nat.le_max_right _ _) ψ (isSigmaB_maxRank ψ)
      cases hm : max (φ.maxRank + 1) ψ.maxRank with
      | zero => omega
      | succ k =>
          rw [hm] at h1 h2
          simp only [isSigmaB_succ_imp, Bool.and_eq_true]
          exact ⟨h1, h2⟩
  | .bAll x b φ => by
      dsimp only [SOFormula.maxRank]
      have h := isSigmaB_maxRank φ
      cases hm : φ.maxRank with
      | zero => rw [hm] at h; exact h
      | succ k => rw [hm] at h; exact h
  | .bEx x b φ => by
      dsimp only [SOFormula.maxRank]
      have h := isSigmaB_maxRank φ
      cases hm : φ.maxRank with
      | zero => rw [hm] at h; exact h
      | succ k => rw [hm] at h; exact h
  | .exStr X t φ => by
      dsimp only [SOFormula.maxRank]
      have hpos : 0 < max 1 φ.maxRank := Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_max_left _ _)
      have h := isSigmaB_mono (Nat.le_max_right 1 φ.maxRank) φ (isSigmaB_maxRank φ)
      cases hm : max 1 φ.maxRank with
      | zero => omega
      | succ k => rw [hm] at h; exact h
  | .allStr X t φ => by
      dsimp only [SOFormula.maxRank]
      rw [isSigmaB_succ_allStr, isPiB_succ_allStr]
      exact isSigmaB_to_isPiB_succ (isSigmaB_maxRank φ)

/-- Flatten a string-quantifier-free `SOFormula` into a `SigmaB0Form`. -/
def SOFormula.toSigmaB0 : SOFormula → SigmaB0Form
  | .s0 φ => φ
  | .neg φ => .neg φ.toSigmaB0
  | .and φ ψ => .and φ.toSigmaB0 ψ.toSigmaB0
  | .or φ ψ => .or φ.toSigmaB0 ψ.toSigmaB0
  | .imp φ ψ => φ.toSigmaB0.imp ψ.toSigmaB0
  | .bAll x b φ => .bAll x b φ.toSigmaB0
  | .bEx x b φ => .bEx x b φ.toSigmaB0
  | .exStr _ _ _ | .allStr _ _ _ => .const false

/-- Exact semantic agreement between `SOFormula.toSigmaB0` and `evalSOBool` on `Σ^B_0` formulas. -/
theorem satSigmaB0_toSigmaB0 : ∀ (φ : SOFormula) (ρ : Nat → Nat) (σ : Nat → Word),
    hasNoStrQuant φ = true → satSigmaB0 ρ σ φ.toSigmaB0 = evalSOBool ρ σ φ
  | .s0 _, _, _, _ => rfl
  | .neg φ, ρ, σ, h => congrArg (!·) (satSigmaB0_toSigmaB0 φ ρ σ h)
  | .and φ ψ, ρ, σ, h => by
      simp only [hasNoStrQuant, Bool.and_eq_true] at h
      simp only [SOFormula.toSigmaB0, satSigmaB0, evalSOBool,
        satSigmaB0_toSigmaB0 φ ρ σ h.1, satSigmaB0_toSigmaB0 ψ ρ σ h.2]
  | .or φ ψ, ρ, σ, h => by
      simp only [hasNoStrQuant, Bool.and_eq_true] at h
      simp only [SOFormula.toSigmaB0, satSigmaB0, evalSOBool,
        satSigmaB0_toSigmaB0 φ ρ σ h.1, satSigmaB0_toSigmaB0 ψ ρ σ h.2]
  | .imp φ ψ, ρ, σ, h => by
      simp only [hasNoStrQuant, Bool.and_eq_true] at h
      simp only [SOFormula.toSigmaB0, satSigmaB0_imp, evalSOBool,
        satSigmaB0_toSigmaB0 φ ρ σ h.1, satSigmaB0_toSigmaB0 ψ ρ σ h.2]
  | .bAll x b φ, ρ, σ, h => by
      simp only [SOFormula.toSigmaB0, satSigmaB0, evalSOBool]
      congr 1; funext k
      exact satSigmaB0_toSigmaB0 φ (updateEnv ρ x k) σ h
  | .bEx x b φ, ρ, σ, h => by
      simp only [SOFormula.toSigmaB0, satSigmaB0, evalSOBool]
      congr 1; funext k
      exact satSigmaB0_toSigmaB0 φ (updateEnv ρ x k) σ h
  | .exStr _ _ _, _, _, h | .allStr _ _ _, _, _, h => Bool.noConfusion h

/-! ## Section 2: Variables, Freshness, and Capture-Free Substitutions (`substNum`, `renameStr`, `substStr`) -/

/-- Upper bound on all number variable indices occurring (free or bound) in an `SOFormula`. -/
def SOFormula.maxNumVar : SOFormula → Nat
  | .s0 φ => φ.maxVar
  | .neg φ => φ.maxNumVar
  | .and φ ψ | .or φ ψ | .imp φ ψ => max φ.maxNumVar ψ.maxNumVar
  | .bAll x b φ | .bEx x b φ => max x (max b.maxVar φ.maxNumVar)
  | .exStr _ t φ | .allStr _ t φ => max t.maxVar φ.maxNumVar

/-- Upper bound on all string variable indices occurring (free or bound) in an `SOFormula`. -/
def SOFormula.maxStrVar : SOFormula → Nat
  | .s0 φ => sigmaB0MaxStrVar φ
  | .neg φ => φ.maxStrVar
  | .and φ ψ | .or φ ψ | .imp φ ψ => max φ.maxStrVar ψ.maxStrVar
  | .bAll _ b φ | .bEx _ b φ => max (numTermMaxStrVar b) φ.maxStrVar
  | .exStr X t φ | .allStr X t φ => max X (max (numTermMaxStrVar t) φ.maxStrVar)

/-- Decidable check for whether string variable `Y` occurs anywhere (free or bound) in an `SOFormula`. -/
def SOFormula.hasStrVar (Y : Nat) : SOFormula → Bool
  | .s0 φ => φ.hasStrVar Y
  | .neg φ => φ.hasStrVar Y
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.hasStrVar Y || ψ.hasStrVar Y
  | .bAll _ b φ | .bEx _ b φ => b.hasStrVar Y || φ.hasStrVar Y
  | .exStr X t φ | .allStr X t φ => decide (X = Y) || (t.hasStrVar Y || φ.hasStrVar Y)

/-- Any string variable strictly above `φ.maxStrVar` does not occur in `φ`. -/
theorem SOFormula.hasStrVar_of_gt {Y : Nat} : ∀ φ : SOFormula, φ.maxStrVar < Y →
    φ.hasStrVar Y = false
  | .s0 φ, h => sigmaB0_hasStrVar_of_gt φ h
  | .neg φ, h => SOFormula.hasStrVar_of_gt φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [SOFormula.maxStrVar] at h
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨SOFormula.hasStrVar_of_gt φ (by omega), SOFormula.hasStrVar_of_gt ψ (by omega)⟩
  | .bAll _ b φ, h | .bEx _ b φ, h => by
      simp only [SOFormula.maxStrVar] at h
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨numTerm_hasStrVar_of_gt b (by omega), SOFormula.hasStrVar_of_gt φ (by omega)⟩
  | .exStr X t φ, h | .allStr X t φ, h => by
      simp only [SOFormula.maxStrVar] at h
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨by omega, numTerm_hasStrVar_of_gt t (by omega), SOFormula.hasStrVar_of_gt φ (by omega)⟩

/-- `evalSOBool` depends only on number variables `≤ φ.maxNumVar`. -/
theorem evalSOBool_congr_num : ∀ (φ : SOFormula) (ρ₁ ρ₂ : Nat → Nat) (σ : Nat → Word),
    (∀ y, y ≤ φ.maxNumVar → ρ₁ y = ρ₂ y) → evalSOBool ρ₁ σ φ = evalSOBool ρ₂ σ φ
  | .s0 φ, ρ₁, ρ₂, σ, h => satSigmaB0_congr_env σ φ ρ₁ ρ₂ h
  | .neg φ, ρ₁, ρ₂, σ, h => congrArg (!·) (evalSOBool_congr_num φ ρ₁ ρ₂ σ h)
  | .and φ ψ, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSOBool]
      rw [evalSOBool_congr_num φ ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          evalSOBool_congr_num ψ ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .or φ ψ, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSOBool]
      rw [evalSOBool_congr_num φ ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          evalSOBool_congr_num ψ ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .imp φ ψ, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSOBool]
      rw [evalSOBool_congr_num φ ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          evalSOBool_congr_num ψ ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .bAll x b φ, ρ₁, ρ₂, σ, h => by
      have hb : b.eval ρ₁ σ = b.eval ρ₂ σ :=
        SecondOrderPSpaceExpArith.evalLen_congr ρ₁ ρ₂ _ b fun y hy =>
          h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      dsimp only [evalSOBool]
      rw [hb]
      congr 1; funext k
      refine evalSOBool_congr_num φ (updateEnv ρ₁ x k) (updateEnv ρ₂ x k) σ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp
      · simp only [updateEnv, hyx, ↓reduceIte]
        exact h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .bEx x b φ, ρ₁, ρ₂, σ, h => by
      have hb : b.eval ρ₁ σ = b.eval ρ₂ σ :=
        SecondOrderPSpaceExpArith.evalLen_congr ρ₁ ρ₂ _ b fun y hy =>
          h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      dsimp only [evalSOBool]
      rw [hb]
      congr 1; funext k
      refine evalSOBool_congr_num φ (updateEnv ρ₁ x k) (updateEnv ρ₂ x k) σ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp
      · simp only [updateEnv, hyx, ↓reduceIte]
        exact h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .exStr X t φ, ρ₁, ρ₂, σ, h => by
      have ht : t.eval ρ₁ σ = t.eval ρ₂ σ :=
        SecondOrderPSpaceExpArith.evalLen_congr ρ₁ ρ₂ _ t fun y hy =>
          h y (Nat.le_trans hy (Nat.le_max_left _ _))
      dsimp only [evalSOBool]
      rw [ht]
      congr 1; funext w
      exact evalSOBool_congr_num φ ρ₁ ρ₂ (updateEnv σ X w) fun y hy =>
        h y (Nat.le_trans hy (Nat.le_max_right _ _))
  | .allStr X t φ, ρ₁, ρ₂, σ, h => by
      have ht : t.eval ρ₁ σ = t.eval ρ₂ σ :=
        SecondOrderPSpaceExpArith.evalLen_congr ρ₁ ρ₂ _ t fun y hy =>
          h y (Nat.le_trans hy (Nat.le_max_left _ _))
      dsimp only [evalSOBool]
      rw [ht]
      congr 1; funext w
      exact evalSOBool_congr_num φ ρ₁ ρ₂ (updateEnv σ X w) fun y hy =>
        h y (Nat.le_trans hy (Nat.le_max_right _ _))

/-- Updating a fresh number variable `z > φ.maxNumVar` leaves `evalSOBool` unchanged. -/
theorem evalSOBool_updateNum_fresh (z v : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (φ : SOFormula) (hz : φ.maxNumVar < z) :
    evalSOBool (updateEnv ρ z v) σ φ = evalSOBool ρ σ φ :=
  evalSOBool_congr_num φ _ ρ σ fun _ hy =>
    updateEnv_ne ρ v (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hz))

/-- Updating a fresh number variable `z > φ.maxNumVar` leaves `satSO` unchanged. -/
theorem satSO_updateNum_fresh (z v : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (φ : SOFormula) (hz : φ.maxNumVar < z) :
    satSO (updateEnv ρ z v) σ φ ↔ satSO ρ σ φ := by
  rw [← evalSOBool_iff_satSO, ← evalSOBool_iff_satSO, evalSOBool_updateNum_fresh z v ρ σ φ hz]

/-- Decidable check for whether string variable `Y` occurs *free* in an `SOFormula`. -/
def SOFormula.hasFreeStrVar (Y : Nat) : SOFormula → Bool
  | .s0 φ => φ.hasStrVar Y
  | .neg φ => φ.hasFreeStrVar Y
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.hasFreeStrVar Y || ψ.hasFreeStrVar Y
  | .bAll _ b φ | .bEx _ b φ => b.hasStrVar Y || φ.hasFreeStrVar Y
  | .exStr W t φ | .allStr W t φ => t.hasStrVar Y || (if W = Y then false else φ.hasFreeStrVar Y)

/-- Non-occurrence (`hasStrVar Y = false`) implies non-free occurrence (`hasFreeStrVar Y = false`). -/
theorem SOFormula.hasFreeStrVar_false_of_hasStrVar_false {Y : Nat} :
    ∀ φ : SOFormula, φ.hasStrVar Y = false → φ.hasFreeStrVar Y = false
  | .s0 _, h => h
  | .neg φ, h => SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff]
      exact ⟨SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ h.1,
        SOFormula.hasFreeStrVar_false_of_hasStrVar_false ψ h.2⟩
  | .bAll _ b φ, h | .bEx _ b φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff]
      exact ⟨h.1, SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ h.2⟩
  | .exStr W t φ, h | .allStr W t φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      simp only [SOFormula.hasFreeStrVar, h.1, ↓reduceIte, Bool.or_eq_false_iff]
      exact ⟨h.2.1, SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ h.2.2⟩

/-- Updating a non-free string variable `Y` (`φ.hasFreeStrVar Y = false`) leaves `evalSOBool`
unchanged. -/
theorem evalSOBool_updateStr_unused (Y : Nat) (w : Word) :
    ∀ (φ : SOFormula) (ρ : Nat → Nat) (σ : Nat → Word),
      φ.hasFreeStrVar Y = false → evalSOBool ρ (updateEnv σ Y w) φ = evalSOBool ρ σ φ
  | .s0 φ, ρ, σ, h => satSigmaB0_updateStr_unused Y w σ φ ρ h
  | .neg φ, ρ, σ, h => congrArg (!·) (evalSOBool_updateStr_unused Y w φ ρ σ h)
  | .and φ ψ, ρ, σ, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [evalSOBool]
      rw [evalSOBool_updateStr_unused Y w φ ρ σ h.1, evalSOBool_updateStr_unused Y w ψ ρ σ h.2]
  | .or φ ψ, ρ, σ, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [evalSOBool]
      rw [evalSOBool_updateStr_unused Y w φ ρ σ h.1, evalSOBool_updateStr_unused Y w ψ ρ σ h.2]
  | .imp φ ψ, ρ, σ, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [evalSOBool]
      rw [evalSOBool_updateStr_unused Y w φ ρ σ h.1, evalSOBool_updateStr_unused Y w ψ ρ σ h.2]
  | .bAll x b φ, ρ, σ, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [evalSOBool]
      rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Y w ρ σ b h.1]
      congr 1; funext k
      exact evalSOBool_updateStr_unused Y w φ (updateEnv ρ x k) σ h.2
  | .bEx x b φ, ρ, σ, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [evalSOBool]
      rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Y w ρ σ b h.1]
      congr 1; funext k
      exact evalSOBool_updateStr_unused Y w φ (updateEnv ρ x k) σ h.2
  | .exStr X t φ, ρ, σ, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [evalSOBool]
      rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Y w ρ σ t h.1]
      congr 1; funext u
      by_cases hXY : X = Y
      · subst hXY; rw [SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hXY, ↓reduceIte] at h
        rw [SecondOrderPSpaceExpArith.updateEnv_comm σ w u (Ne.symm hXY)]
        exact evalSOBool_updateStr_unused Y w φ ρ (updateEnv σ X u) h.2
  | .allStr X t φ, ρ, σ, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [evalSOBool]
      rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Y w ρ σ t h.1]
      congr 1; funext u
      by_cases hXY : X = Y
      · subst hXY; rw [SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hXY, ↓reduceIte] at h
        rw [SecondOrderPSpaceExpArith.updateEnv_comm σ w u (Ne.symm hXY)]
        exact evalSOBool_updateStr_unused Y w φ ρ (updateEnv σ X u) h.2

/-- Updating a non-free string variable `Y` leaves `satSO` unchanged. -/
theorem satSO_updateStr_unused (Y : Nat) (w : Word) (φ : SOFormula) (ρ : Nat → Nat)
    (σ : Nat → Word) (h : φ.hasFreeStrVar Y = false) :
    satSO ρ (updateEnv σ Y w) φ ↔ satSO ρ σ φ := by
  rw [← evalSOBool_iff_satSO, ← evalSOBool_iff_satSO, evalSOBool_updateStr_unused Y w φ ρ σ h]

/-- Simultaneous renaming of string variables in a `NumTerm`. -/
def numTermMapStr (renS : Nat → Nat) : NumTerm → NumTerm
  | .zero => .zero
  | .one => .one
  | .var x => .var x
  | .len X => .len (renS X)
  | .add t₁ t₂ => .add (numTermMapStr renS t₁) (numTermMapStr renS t₂)
  | .mul t₁ t₂ => .mul (numTermMapStr renS t₁) (numTermMapStr renS t₂)

/-- `numTermMapStr` preserves `maxVar`. -/
@[simp] theorem numTermMapStr_maxVar (renS : Nat → Nat) :
    ∀ t : NumTerm, (numTermMapStr renS t).maxVar = t.maxVar
  | .zero | .one | .var _ | .len _ => rfl
  | .add t₁ t₂ | .mul t₁ t₂ => by
      dsimp only [numTermMapStr, NumTerm.maxVar]
      rw [numTermMapStr_maxVar renS t₁, numTermMapStr_maxVar renS t₂]

/-- Semantic evaluation of `numTermMapStr` under `ρ` and length profile `L`. -/
theorem evalLen_numTermMapStr (renS : Nat → Nat) (ρ L L' : Nat → Nat) :
    ∀ t : NumTerm, (∀ X ≤ numTermMaxStrVar t, L' (renS X) = L X) →
      (numTermMapStr renS t).evalLen ρ L' = t.evalLen ρ L
  | .zero, _ | .one, _ | .var _, _ => rfl
  | .len X, h => h X (Nat.le_refl X)
  | .add t₁ t₂, h => by
      dsimp only [numTermMapStr, NumTerm.evalLen]
      rw [evalLen_numTermMapStr renS ρ L L' t₁ (fun X hX => h X (Nat.le_trans hX (Nat.le_max_left _ _))),
          evalLen_numTermMapStr renS ρ L L' t₂ (fun X hX => h X (Nat.le_trans hX (Nat.le_max_right _ _)))]
  | .mul t₁ t₂, h => by
      dsimp only [numTermMapStr, NumTerm.evalLen]
      rw [evalLen_numTermMapStr renS ρ L L' t₁ (fun X hX => h X (Nat.le_trans hX (Nat.le_max_left _ _))),
          evalLen_numTermMapStr renS ρ L L' t₂ (fun X hX => h X (Nat.le_trans hX (Nat.le_max_right _ _)))]

/-- Simultaneous renaming of string variables in a `SigmaB0Form`. -/
def sigmaB0MapStr (renS : Nat → Nat) : SigmaB0Form → SigmaB0Form
  | .eq t₁ t₂ => .eq (numTermMapStr renS t₁) (numTermMapStr renS t₂)
  | .le t₁ t₂ => .le (numTermMapStr renS t₁) (numTermMapStr renS t₂)
  | .lt t₁ t₂ => .lt (numTermMapStr renS t₁) (numTermMapStr renS t₂)
  | .mem t X => .mem (numTermMapStr renS t) (renS X)
  | .const b => .const b
  | .neg φ => .neg (sigmaB0MapStr renS φ)
  | .and φ ψ => .and (sigmaB0MapStr renS φ) (sigmaB0MapStr renS ψ)
  | .or φ ψ => .or (sigmaB0MapStr renS φ) (sigmaB0MapStr renS ψ)
  | .bAll x b φ => .bAll x (numTermMapStr renS b) (sigmaB0MapStr renS φ)
  | .bEx x b φ => .bEx x (numTermMapStr renS b) (sigmaB0MapStr renS φ)

/-- `sigmaB0MapStr` preserves `maxVar`. -/
@[simp] theorem sigmaB0MapStr_maxVar (renS : Nat → Nat) :
    ∀ φ : SigmaB0Form, (sigmaB0MapStr renS φ).maxVar = φ.maxVar
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => by
      dsimp only [sigmaB0MapStr, SigmaB0Form.maxVar]
      rw [numTermMapStr_maxVar, numTermMapStr_maxVar]
  | .mem t _ => numTermMapStr_maxVar renS t
  | .const _ => rfl
  | .neg φ => sigmaB0MapStr_maxVar renS φ
  | .and φ ψ | .or φ ψ => by
      dsimp only [sigmaB0MapStr, SigmaB0Form.maxVar]
      rw [sigmaB0MapStr_maxVar renS φ, sigmaB0MapStr_maxVar renS ψ]
  | .bAll _ b φ | .bEx _ b φ => by
      dsimp only [sigmaB0MapStr, SigmaB0Form.maxVar]
      rw [numTermMapStr_maxVar, sigmaB0MapStr_maxVar renS φ]

/-- Semantic evaluation of `sigmaB0MapStr`. -/
theorem satSigmaB0_mapStr (renS : Nat → Nat) (σ σ' : Nat → Word) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat),
      (∀ X ≤ sigmaB0MaxStrVar φ, σ' (renS X) = σ X) →
      satSigmaB0 ρ σ' (sigmaB0MapStr renS φ) = satSigmaB0 ρ σ φ
  | .eq t₁ t₂, ρ, h => by
      have h1 := evalLen_numTermMapStr renS ρ (fun X => (σ X).length) (fun X => (σ' X).length) t₁
        (fun X hX => congrArg List.length (h X (Nat.le_trans hX (Nat.le_max_left _ _))))
      have h2 := evalLen_numTermMapStr renS ρ (fun X => (σ X).length) (fun X => (σ' X).length) t₂
        (fun X hX => congrArg List.length (h X (Nat.le_trans hX (Nat.le_max_right _ _))))
      simp only [sigmaB0MapStr, satSigmaB0, NumTerm.eval, h1, h2]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .le t₁ t₂, ρ, h => by
      have h1 := evalLen_numTermMapStr renS ρ (fun X => (σ X).length) (fun X => (σ' X).length) t₁
        (fun X hX => congrArg List.length (h X (Nat.le_trans hX (Nat.le_max_left _ _))))
      have h2 := evalLen_numTermMapStr renS ρ (fun X => (σ X).length) (fun X => (σ' X).length) t₂
        (fun X hX => congrArg List.length (h X (Nat.le_trans hX (Nat.le_max_right _ _))))
      simp only [sigmaB0MapStr, satSigmaB0, NumTerm.eval, h1, h2]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .lt t₁ t₂, ρ, h => by
      have h1 := evalLen_numTermMapStr renS ρ (fun X => (σ X).length) (fun X => (σ' X).length) t₁
        (fun X hX => congrArg List.length (h X (Nat.le_trans hX (Nat.le_max_left _ _))))
      have h2 := evalLen_numTermMapStr renS ρ (fun X => (σ X).length) (fun X => (σ' X).length) t₂
        (fun X hX => congrArg List.length (h X (Nat.le_trans hX (Nat.le_max_right _ _))))
      simp only [sigmaB0MapStr, satSigmaB0, NumTerm.eval, h1, h2]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .mem t X, ρ, h => by
      dsimp only [sigmaB0MapStr, satSigmaB0, NumTerm.eval]
      rw [evalLen_numTermMapStr renS ρ _ _ t (fun Y hY => congrArg List.length
            (h Y (Nat.le_trans hY (Nat.le_max_left _ _)))),
          h X (Nat.le_max_right _ _)]
  | .const _, _, _ => rfl
  | .neg φ, ρ, h => congrArg (!·) (satSigmaB0_mapStr renS σ σ' φ ρ h)
  | .and φ ψ, ρ, h => by
      dsimp only [sigmaB0MapStr, satSigmaB0]
      rw [satSigmaB0_mapStr renS σ σ' φ ρ (fun X hX => h X (Nat.le_trans hX (Nat.le_max_left _ _))),
          satSigmaB0_mapStr renS σ σ' ψ ρ (fun X hX => h X (Nat.le_trans hX (Nat.le_max_right _ _)))]
  | .or φ ψ, ρ, h => by
      dsimp only [sigmaB0MapStr, satSigmaB0]
      rw [satSigmaB0_mapStr renS σ σ' φ ρ (fun X hX => h X (Nat.le_trans hX (Nat.le_max_left _ _))),
          satSigmaB0_mapStr renS σ σ' ψ ρ (fun X hX => h X (Nat.le_trans hX (Nat.le_max_right _ _)))]
  | .bAll x b φ, ρ, h => by
      dsimp only [sigmaB0MapStr, satSigmaB0, NumTerm.eval]
      rw [evalLen_numTermMapStr renS ρ _ _ b (fun X hX => congrArg List.length
            (h X (Nat.le_trans hX (Nat.le_max_left _ _))))]
      congr 1; funext k
      exact satSigmaB0_mapStr renS σ σ' φ (updateEnv ρ x k)
        (fun X hX => h X (Nat.le_trans hX (Nat.le_max_right _ _)))
  | .bEx x b φ, ρ, h => by
      dsimp only [sigmaB0MapStr, satSigmaB0, NumTerm.eval]
      rw [evalLen_numTermMapStr renS ρ _ _ b (fun X hX => congrArg List.length
            (h X (Nat.le_trans hX (Nat.le_max_left _ _))))]
      congr 1; funext k
      exact satSigmaB0_mapStr renS σ σ' φ (updateEnv ρ x k)
        (fun X hX => h X (Nat.le_trans hX (Nat.le_max_right _ _)))

/-- Freshen all bound number and string variables in an `SOFormula` using fresh indices starting
at `(nextN, nextS)`, simultaneously renaming free variables via `(renN, renS)`. -/
def SOFormula.freshen :
    SOFormula → (Nat → Nat) → (Nat → Nat) → Nat → Nat → SOFormula × Nat × Nat
  | .s0 φ, renN, renS, nextN, nextS =>
      let p := (sigmaB0MapStr renS φ).freshen renN nextN
      (.s0 p.1, p.2, nextS)
  | .neg φ, renN, renS, nextN, nextS =>
      let p := φ.freshen renN renS nextN nextS
      (.neg p.1, p.2.1, p.2.2)
  | .and φ ψ, renN, renS, nextN, nextS =>
      let p₁ := φ.freshen renN renS nextN nextS
      let p₂ := ψ.freshen renN renS p₁.2.1 p₁.2.2
      (.and p₁.1 p₂.1, p₂.2.1, p₂.2.2)
  | .or φ ψ, renN, renS, nextN, nextS =>
      let p₁ := φ.freshen renN renS nextN nextS
      let p₂ := ψ.freshen renN renS p₁.2.1 p₁.2.2
      (.or p₁.1 p₂.1, p₂.2.1, p₂.2.2)
  | .imp φ ψ, renN, renS, nextN, nextS =>
      let p₁ := φ.freshen renN renS nextN nextS
      let p₂ := ψ.freshen renN renS p₁.2.1 p₁.2.2
      (.imp p₁.1 p₂.1, p₂.2.1, p₂.2.2)
  | .bAll x b φ, renN, renS, nextN, nextS =>
      let p := φ.freshen (updateEnv renN x nextN) renS (nextN + 1) nextS
      (.bAll nextN ((numTermMapStr renS b).mapVar renN) p.1, p.2.1, p.2.2)
  | .bEx x b φ, renN, renS, nextN, nextS =>
      let p := φ.freshen (updateEnv renN x nextN) renS (nextN + 1) nextS
      (.bEx nextN ((numTermMapStr renS b).mapVar renN) p.1, p.2.1, p.2.2)
  | .exStr X t φ, renN, renS, nextN, nextS =>
      let p := φ.freshen renN (updateEnv renS X nextS) nextN (nextS + 1)
      (.exStr nextS ((numTermMapStr renS t).mapVar renN) p.1, p.2.1, p.2.2)
  | .allStr X t φ, renN, renS, nextN, nextS =>
      let p := φ.freshen renN (updateEnv renS X nextS) nextN (nextS + 1)
      (.allStr nextS ((numTermMapStr renS t).mapVar renN) p.1, p.2.1, p.2.2)

/-- Predicate stating that every bound number variable is `≥ lbN` and every bound string variable
is `≥ lbS` in an `SOFormula`. -/
def SOFormula.boundsGe (lbN lbS : Nat) : SOFormula → Prop
  | .s0 φ => φ.boundVarsGe lbN
  | .neg φ => φ.boundsGe lbN lbS
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.boundsGe lbN lbS ∧ ψ.boundsGe lbN lbS
  | .bAll x _ φ | .bEx x _ φ => lbN ≤ x ∧ φ.boundsGe lbN lbS
  | .exStr X _ φ | .allStr X _ φ => lbS ≤ X ∧ φ.boundsGe lbN lbS

private theorem SOFormula.boundsGe_mono {n₁ n₂ s₁ s₂ : Nat} (hn : n₁ ≤ n₂) (hs : s₁ ≤ s₂) :
    ∀ (φ : SOFormula), φ.boundsGe n₂ s₂ → φ.boundsGe n₁ s₁
  | .s0 φ, h => boundVarsGe_mono hn φ h
  | .neg φ, h => SOFormula.boundsGe_mono hn hs φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ | .imp φ ψ, ⟨h1, h2⟩ =>
      ⟨SOFormula.boundsGe_mono hn hs φ h1, SOFormula.boundsGe_mono hn hs ψ h2⟩
  | .bAll _ _ φ, ⟨hx, h⟩ | .bEx _ _ φ, ⟨hx, h⟩ =>
      ⟨Nat.le_trans hn hx, SOFormula.boundsGe_mono hn hs φ h⟩
  | .exStr _ _ φ, ⟨hX, h⟩ | .allStr _ _ φ, ⟨hX, h⟩ =>
      ⟨Nat.le_trans hs hX, SOFormula.boundsGe_mono hn hs φ h⟩

private theorem SOFormula.freshen_spec :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nextN nextS : Nat),
      nextN ≤ (φ.freshen renN renS nextN nextS).2.1 ∧
      nextS ≤ (φ.freshen renN renS nextN nextS).2.2 ∧
      (φ.freshen renN renS nextN nextS).1.boundsGe nextN nextS
  | .s0 φ, renN, renS, nextN, nextS =>
      ⟨SigmaB0Form.freshen_le_snd renN (sigmaB0MapStr renS φ) nextN,
       Nat.le_refl nextS,
       SigmaB0Form.freshen_boundVarsGe renN (sigmaB0MapStr renS φ) nextN⟩
  | .neg φ, renN, renS, nextN, nextS => SOFormula.freshen_spec φ renN renS nextN nextS
  | .and φ ψ, renN, renS, nextN, nextS
  | .or φ ψ, renN, renS, nextN, nextS
  | .imp φ ψ, renN, renS, nextN, nextS => by
      have h1 := SOFormula.freshen_spec φ renN renS nextN nextS
      let p₁ := φ.freshen renN renS nextN nextS
      have h2 := SOFormula.freshen_spec ψ renN renS p₁.2.1 p₁.2.2
      exact ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1,
        h1.2.2, SOFormula.boundsGe_mono h1.1 h1.2.1 _ h2.2.2⟩
  | .bAll x b φ, renN, renS, nextN, nextS
  | .bEx x b φ, renN, renS, nextN, nextS => by
      have h := SOFormula.freshen_spec φ (updateEnv renN x nextN) renS (nextN + 1) nextS
      exact ⟨Nat.le_trans (Nat.le_succ nextN) h.1, h.2.1,
        Nat.le_refl nextN, SOFormula.boundsGe_mono (Nat.le_succ nextN) (Nat.le_refl nextS) _ h.2.2⟩
  | .exStr X t φ, renN, renS, nextN, nextS
  | .allStr X t φ, renN, renS, nextN, nextS => by
      have h := SOFormula.freshen_spec φ renN (updateEnv renS X nextS) nextN (nextS + 1)
      exact ⟨h.1, Nat.le_trans (Nat.le_succ nextS) h.2.1,
        Nat.le_refl nextS, SOFormula.boundsGe_mono (Nat.le_refl nextN) (Nat.le_succ nextS) _ h.2.2⟩

private theorem evalSOBool_freshen :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nextN nextS : Nat)
      (ρ ρ' : Nat → Nat) (σ σ' : Nat → Word),
      (∀ y ≤ φ.maxNumVar, renN y < nextN) →
      (∀ y ≤ φ.maxNumVar, ρ' (renN y) = ρ y) →
      (∀ X ≤ φ.maxStrVar, renS X < nextS) →
      (∀ X ≤ φ.maxStrVar, σ' (renS X) = σ X) →
      evalSOBool ρ' σ' (φ.freshen renN renS nextN nextS).1 = evalSOBool ρ σ φ
  | .s0 φ, renN, renS, nextN, _, ρ, ρ', σ, σ', hltN, heqN, _, heqS => by
      dsimp only [SOFormula.freshen, evalSOBool]
      rw [satSigmaB0_freshen σ' (sigmaB0MapStr renS φ) renN ρ ρ' nextN
            (fun y hy => hltN y (by rwa [sigmaB0MapStr_maxVar] at hy))
            (fun y hy => heqN y (by rwa [sigmaB0MapStr_maxVar] at hy)),
          satSigmaB0_mapStr renS σ σ' φ ρ heqS]
  | .neg φ, renN, renS, nextN, nextS, ρ, ρ', σ, σ', hltN, heqN, hltS, heqS =>
      congrArg (!·) (evalSOBool_freshen φ renN renS nextN nextS ρ ρ' σ σ' hltN heqN hltS heqS)
  | .and φ ψ, renN, renS, nextN, nextS, ρ, ρ', σ, σ', hltN, heqN, hltS, heqS => by
      have hs := SOFormula.freshen_spec φ renN renS nextN nextS
      dsimp only [SOFormula.freshen, evalSOBool]
      rw [evalSOBool_freshen φ renN renS nextN nextS ρ ρ' σ σ'
            (fun y hy => hltN y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun y hy => heqN y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun X hX => hltS X (Nat.le_trans hX (Nat.le_max_left _ _)))
            (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_left _ _))),
          evalSOBool_freshen ψ renN renS _ _ ρ ρ' σ σ'
            (fun y hy => Nat.lt_of_lt_of_le (hltN y (Nat.le_trans hy (Nat.le_max_right _ _))) hs.1)
            (fun y hy => heqN y (Nat.le_trans hy (Nat.le_max_right _ _)))
            (fun X hX => Nat.lt_of_lt_of_le (hltS X (Nat.le_trans hX (Nat.le_max_right _ _))) hs.2.1)
            (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_right _ _)))]
  | .or φ ψ, renN, renS, nextN, nextS, ρ, ρ', σ, σ', hltN, heqN, hltS, heqS => by
      have hs := SOFormula.freshen_spec φ renN renS nextN nextS
      dsimp only [SOFormula.freshen, evalSOBool]
      rw [evalSOBool_freshen φ renN renS nextN nextS ρ ρ' σ σ'
            (fun y hy => hltN y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun y hy => heqN y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun X hX => hltS X (Nat.le_trans hX (Nat.le_max_left _ _)))
            (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_left _ _))),
          evalSOBool_freshen ψ renN renS _ _ ρ ρ' σ σ'
            (fun y hy => Nat.lt_of_lt_of_le (hltN y (Nat.le_trans hy (Nat.le_max_right _ _))) hs.1)
            (fun y hy => heqN y (Nat.le_trans hy (Nat.le_max_right _ _)))
            (fun X hX => Nat.lt_of_lt_of_le (hltS X (Nat.le_trans hX (Nat.le_max_right _ _))) hs.2.1)
            (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_right _ _)))]
  | .imp φ ψ, renN, renS, nextN, nextS, ρ, ρ', σ, σ', hltN, heqN, hltS, heqS => by
      have hs := SOFormula.freshen_spec φ renN renS nextN nextS
      dsimp only [SOFormula.freshen, evalSOBool]
      rw [evalSOBool_freshen φ renN renS nextN nextS ρ ρ' σ σ'
            (fun y hy => hltN y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun y hy => heqN y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun X hX => hltS X (Nat.le_trans hX (Nat.le_max_left _ _)))
            (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_left _ _))),
          evalSOBool_freshen ψ renN renS _ _ ρ ρ' σ σ'
            (fun y hy => Nat.lt_of_lt_of_le (hltN y (Nat.le_trans hy (Nat.le_max_right _ _))) hs.1)
            (fun y hy => heqN y (Nat.le_trans hy (Nat.le_max_right _ _)))
            (fun X hX => Nat.lt_of_lt_of_le (hltS X (Nat.le_trans hX (Nat.le_max_right _ _))) hs.2.1)
            (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_right _ _)))]
  | .bAll x b φ, renN, renS, nextN, nextS, ρ, ρ', σ, σ', hltN, heqN, hltS, heqS => by
      dsimp only [SOFormula.freshen, evalSOBool]
      have hb : ((numTermMapStr renS b).mapVar renN).eval ρ' σ' = b.eval ρ σ := by
        dsimp only [NumTerm.eval]
        rw [NumTerm.evalLen_mapVar renN ρ ρ' _ (numTermMapStr renS b) (fun y hy =>
              heqN y (Nat.le_trans (by rwa [numTermMapStr_maxVar] at hy)
                (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))),
            evalLen_numTermMapStr renS ρ _ _ b (fun X hX => congrArg List.length
              (heqS X (Nat.le_trans hX (Nat.le_max_left _ _))))]
      rw [hb]
      congr 1; funext k
      refine evalSOBool_freshen φ (updateEnv renN x nextN) renS (nextN + 1) nextS
        (updateEnv ρ x k) (updateEnv ρ' nextN k) σ σ' ?_ ?_
        (fun X hX => hltS X (Nat.le_trans hX (Nat.le_max_right _ _)))
        (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_right _ _)))
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [updateEnv, hyx, ↓reduceIte]
          exact Nat.lt_succ_of_lt (hltN y (Nat.le_trans hy
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [updateEnv, hyx, ↓reduceIte]
          have hne : renN y ≠ nextN := Nat.ne_of_lt (hltN y (Nat.le_trans hy
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          simp only [hne, ↓reduceIte]
          exact heqN y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .bEx x b φ, renN, renS, nextN, nextS, ρ, ρ', σ, σ', hltN, heqN, hltS, heqS => by
      dsimp only [SOFormula.freshen, evalSOBool]
      have hb : ((numTermMapStr renS b).mapVar renN).eval ρ' σ' = b.eval ρ σ := by
        dsimp only [NumTerm.eval]
        rw [NumTerm.evalLen_mapVar renN ρ ρ' _ (numTermMapStr renS b) (fun y hy =>
              heqN y (Nat.le_trans (by rwa [numTermMapStr_maxVar] at hy)
                (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))),
            evalLen_numTermMapStr renS ρ _ _ b (fun X hX => congrArg List.length
              (heqS X (Nat.le_trans hX (Nat.le_max_left _ _))))]
      rw [hb]
      congr 1; funext k
      refine evalSOBool_freshen φ (updateEnv renN x nextN) renS (nextN + 1) nextS
        (updateEnv ρ x k) (updateEnv ρ' nextN k) σ σ' ?_ ?_
        (fun X hX => hltS X (Nat.le_trans hX (Nat.le_max_right _ _)))
        (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_right _ _)))
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [updateEnv, hyx, ↓reduceIte]
          exact Nat.lt_succ_of_lt (hltN y (Nat.le_trans hy
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [updateEnv, hyx, ↓reduceIte]
          have hne : renN y ≠ nextN := Nat.ne_of_lt (hltN y (Nat.le_trans hy
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          simp only [hne, ↓reduceIte]
          exact heqN y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .exStr X t φ, renN, renS, nextN, nextS, ρ, ρ', σ, σ', hltN, heqN, hltS, heqS => by
      dsimp only [SOFormula.freshen, evalSOBool]
      have ht : ((numTermMapStr renS t).mapVar renN).eval ρ' σ' = t.eval ρ σ := by
        dsimp only [NumTerm.eval]
        rw [NumTerm.evalLen_mapVar renN ρ ρ' _ (numTermMapStr renS t) (fun y hy =>
              heqN y (Nat.le_trans (by rwa [numTermMapStr_maxVar] at hy) (Nat.le_max_left _ _))),
            evalLen_numTermMapStr renS ρ _ _ t (fun Y hY => congrArg List.length
              (heqS Y (Nat.le_trans hY (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))))]
      rw [ht]
      congr 1; funext w
      refine evalSOBool_freshen φ renN (updateEnv renS X nextS) nextN (nextS + 1)
        ρ ρ' (updateEnv σ X w) (updateEnv σ' nextS w)
        (fun y hy => hltN y (Nat.le_trans hy (Nat.le_max_right _ _)))
        (fun y hy => heqN y (Nat.le_trans hy (Nat.le_max_right _ _))) ?_ ?_
      · intro Y hY
        by_cases hYX : Y = X
        · subst hYX; simp
        · simp only [updateEnv, hYX, ↓reduceIte]
          exact Nat.lt_succ_of_lt (hltS Y (Nat.le_trans hY
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      · intro Y hY
        by_cases hYX : Y = X
        · subst hYX; simp
        · simp only [updateEnv, hYX, ↓reduceIte]
          have hne : renS Y ≠ nextS := Nat.ne_of_lt (hltS Y (Nat.le_trans hY
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          simp only [hne, ↓reduceIte]
          exact heqS Y (Nat.le_trans hY (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .allStr X t φ, renN, renS, nextN, nextS, ρ, ρ', σ, σ', hltN, heqN, hltS, heqS => by
      dsimp only [SOFormula.freshen, evalSOBool]
      have ht : ((numTermMapStr renS t).mapVar renN).eval ρ' σ' = t.eval ρ σ := by
        dsimp only [NumTerm.eval]
        rw [NumTerm.evalLen_mapVar renN ρ ρ' _ (numTermMapStr renS t) (fun y hy =>
              heqN y (Nat.le_trans (by rwa [numTermMapStr_maxVar] at hy) (Nat.le_max_left _ _))),
            evalLen_numTermMapStr renS ρ _ _ t (fun Y hY => congrArg List.length
              (heqS Y (Nat.le_trans hY (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))))]
      rw [ht]
      congr 1; funext w
      refine evalSOBool_freshen φ renN (updateEnv renS X nextS) nextN (nextS + 1)
        ρ ρ' (updateEnv σ X w) (updateEnv σ' nextS w)
        (fun y hy => hltN y (Nat.le_trans hy (Nat.le_max_right _ _)))
        (fun y hy => heqN y (Nat.le_trans hy (Nat.le_max_right _ _))) ?_ ?_
      · intro Y hY
        by_cases hYX : Y = X
        · subst hYX; simp
        · simp only [updateEnv, hYX, ↓reduceIte]
          exact Nat.lt_succ_of_lt (hltS Y (Nat.le_trans hY
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      · intro Y hY
        by_cases hYX : Y = X
        · subst hYX; simp
        · simp only [updateEnv, hYX, ↓reduceIte]
          have hne : renS Y ≠ nextS := Nat.ne_of_lt (hltS Y (Nat.le_trans hY
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          simp only [hne, ↓reduceIte]
          exact heqS Y (Nat.le_trans hY (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

private theorem isRank_freshen :
    ∀ (i : Nat) (φ : SOFormula) (renN renS : Nat → Nat) (nextN nextS : Nat),
      IsSigmaB i (φ.freshen renN renS nextN nextS).1 = IsSigmaB i φ ∧
      IsPiB i (φ.freshen renN renS nextN nextS).1 = IsPiB i φ := by
  intro i
  induction i with
  | zero =>
      intro φ
      induction φ with
      | s0 _ => intros; exact ⟨rfl, rfl⟩
      | neg ψ ih => intro rN rS nN nS; exact ih rN rS nN nS
      | and ψ₁ ψ₂ ih1 ih2 | or ψ₁ ψ₂ ih1 ih2 | imp ψ₁ ψ₂ ih1 ih2 =>
          intro rN rS nN nS
          have h1 := ih1 rN rS nN nS
          have h2 := ih2 rN rS (ψ₁.freshen rN rS nN nS).2.1 (ψ₁.freshen rN rS nN nS).2.2
          simp only [SOFormula.freshen, isSigmaB_zero, isPiB_zero, hasNoStrQuant] at h1 h2 ⊢
          exact ⟨by rw [h1.1, h2.1], by rw [h1.2, h2.2]⟩
      | bAll x b ψ ih | bEx x b ψ ih =>
          intro rN rS nN nS; exact ih (updateEnv rN x nN) rS (nN + 1) nS
      | exStr _ _ _ _ | allStr _ _ _ _ => intros; exact ⟨rfl, rfl⟩
  | succ i ih_i =>
      intro φ
      induction φ with
      | s0 _ => intros; exact ⟨rfl, rfl⟩
      | neg ψ ih =>
          intro rN rS nN nS
          have h := ih rN rS nN nS
          exact ⟨h.2, h.1⟩
      | and ψ₁ ψ₂ ih1 ih2 | or ψ₁ ψ₂ ih1 ih2 =>
          intro rN rS nN nS
          have h1 := ih1 rN rS nN nS
          have h2 := ih2 rN rS (ψ₁.freshen rN rS nN nS).2.1 (ψ₁.freshen rN rS nN nS).2.2
          simp only [SOFormula.freshen, isSigmaB_succ_and, isPiB_succ_and,
            isSigmaB_succ_or, isPiB_succ_or, h1.1, h1.2, h2.1, h2.2, and_self]
      | imp ψ₁ ψ₂ ih1 ih2 =>
          intro rN rS nN nS
          have h1 := ih1 rN rS nN nS
          have h2 := ih2 rN rS (ψ₁.freshen rN rS nN nS).2.1 (ψ₁.freshen rN rS nN nS).2.2
          simp only [SOFormula.freshen, isSigmaB_succ_imp, isPiB_succ_imp,
            h1.1, h1.2, h2.1, h2.2, and_self]
      | bAll x b ψ ih | bEx x b ψ ih =>
          intro rN rS nN nS; exact ih (updateEnv rN x nN) rS (nN + 1) nS
      | exStr X t ψ ih =>
          intro rN rS nN nS
          have h1 := ih rN (updateEnv rS X nS) nN (nS + 1)
          have h2 := (ih_i (.exStr X t ψ) rN rS nN nS).1
          exact ⟨h1.1, h2⟩
      | allStr X t ψ ih =>
          intro rN rS nN nS
          have h1 := ih rN (updateEnv rS X nS) nN (nS + 1)
          have h2 := (ih_i (.allStr X t ψ) rN rS nN nS).2
          exact ⟨h2, h1.2⟩

/-- Raw number-term substitution `φ[s/x]` assuming all bound number and string variables avoid `s`. -/
def SOFormula.substNumRaw (x : Nat) (s : NumTerm) : SOFormula → SOFormula
  | .s0 φ => .s0 (φ.substNum x s)
  | .neg φ => .neg (φ.substNumRaw x s)
  | .and φ ψ => .and (φ.substNumRaw x s) (ψ.substNumRaw x s)
  | .or φ ψ => .or (φ.substNumRaw x s) (ψ.substNumRaw x s)
  | .imp φ ψ => .imp (φ.substNumRaw x s) (ψ.substNumRaw x s)
  | .bAll y b φ =>
      .bAll y (b.substNum x s) (if y = x then φ else φ.substNumRaw x s)
  | .bEx y b φ =>
      .bEx y (b.substNum x s) (if y = x then φ else φ.substNumRaw x s)
  | .exStr X t φ => .exStr X (t.substNum x s) (φ.substNumRaw x s)
  | .allStr X t φ => .allStr X (t.substNum x s) (φ.substNumRaw x s)

/-- Check whether string variable `Z` appears as a *bound* string quantifier variable in `φ`. -/
def SOFormula.hasBoundStrVar (Z : Nat) : SOFormula → Bool
  | .s0 _ => false
  | .neg φ => φ.hasBoundStrVar Z
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.hasBoundStrVar Z || ψ.hasBoundStrVar Z
  | .bAll _ _ φ | .bEx _ _ φ => φ.hasBoundStrVar Z
  | .exStr W _ φ | .allStr W _ φ => decide (W = Z) || φ.hasBoundStrVar Z

/-- If `Z` does not occur anywhere in `φ`, then `Z` is not a bound string variable of `φ`. -/
theorem SOFormula.hasBoundStrVar_false_of_hasStrVar_false {Z : Nat} :
    ∀ φ : SOFormula, φ.hasStrVar Z = false → φ.hasBoundStrVar Z = false
  | .s0 _, _ => rfl
  | .neg φ, h => SOFormula.hasBoundStrVar_false_of_hasStrVar_false φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff]
      exact ⟨SOFormula.hasBoundStrVar_false_of_hasStrVar_false φ h.1,
        SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ h.2⟩
  | .bAll _ _ φ, h | .bEx _ _ φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      exact SOFormula.hasBoundStrVar_false_of_hasStrVar_false φ h.2
  | .exStr W _ φ, h | .allStr W _ φ, h => by
      simp only [SOFormula.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff]
      exact ⟨h.1, SOFormula.hasBoundStrVar_false_of_hasStrVar_false φ h.2.2⟩

/-- Total capture-free number-term substitution `φ[s/x]` on `SOFormula`. Preserves `.s0` directly
(`(.s0 φ).substNum x s = .s0 (φ.substNum x s)`) and avoids unnecessary binder renaming when `s`
cannot be captured. -/
def SOFormula.substNum (x : Nat) (s : NumTerm) : SOFormula → SOFormula
  | .s0 φ => .s0 (φ.substNum x s)
  | .neg φ => .neg (φ.substNum x s)
  | .and φ ψ => .and (φ.substNum x s) (ψ.substNum x s)
  | .or φ ψ => .or (φ.substNum x s) (ψ.substNum x s)
  | .imp φ ψ => .imp (φ.substNum x s) (ψ.substNum x s)
  | .bAll y b φ =>
      let b' := b.substNum x s
      if y = x then .bAll y b' φ
      else if y ≤ s.maxVar then
        let nextN := max φ.maxNumVar (max x (max y s.maxVar)) + 1
        let nextS := max φ.maxStrVar (numTermMaxStrVar s) + 1
        let p := φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS
        .bAll nextN b' (p.1.substNumRaw x s)
      else
        .bAll y b' (φ.substNum x s)
  | .bEx y b φ =>
      let b' := b.substNum x s
      if y = x then .bEx y b' φ
      else if y ≤ s.maxVar then
        let nextN := max φ.maxNumVar (max x (max y s.maxVar)) + 1
        let nextS := max φ.maxStrVar (numTermMaxStrVar s) + 1
        let p := φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS
        .bEx nextN b' (p.1.substNumRaw x s)
      else
        .bEx y b' (φ.substNum x s)
  | .exStr X t φ =>
      let t' := t.substNum x s
      if s.hasStrVar X then
        let nextN := max φ.maxNumVar (max x s.maxVar) + 1
        let nextS := max φ.maxStrVar (max X (numTermMaxStrVar s)) + 1
        let p := φ.freshen id (updateEnv id X nextS) nextN (nextS + 1)
        .exStr nextS t' (p.1.substNumRaw x s)
      else
        .exStr X t' (φ.substNum x s)
  | .allStr X t φ =>
      let t' := t.substNum x s
      if s.hasStrVar X then
        let nextN := max φ.maxNumVar (max x s.maxVar) + 1
        let nextS := max φ.maxStrVar (max X (numTermMaxStrVar s)) + 1
        let p := φ.freshen id (updateEnv id X nextS) nextN (nextS + 1)
        .allStr nextS t' (p.1.substNumRaw x s)
      else
        .allStr X t' (φ.substNum x s)

private theorem evalSOBool_substNumRaw (x : Nat) (s : NumTerm) :
    ∀ (φ : SOFormula) (ρ : Nat → Nat) (σ : Nat → Word),
      φ.boundsGe (s.maxVar + 1) (numTermMaxStrVar s + 1) →
      evalSOBool ρ σ (φ.substNumRaw x s) = evalSOBool (updateEnv ρ x (s.eval ρ σ)) σ φ
  | .s0 φ, ρ, σ, _ => satSigmaB0_substNum x s φ ρ σ
  | .neg φ, ρ, σ, h => congrArg (!·) (evalSOBool_substNumRaw x s φ ρ σ h)
  | .and φ ψ, ρ, σ, ⟨h1, h2⟩ => by
      dsimp only [SOFormula.substNumRaw, evalSOBool]
      rw [evalSOBool_substNumRaw x s φ ρ σ h1, evalSOBool_substNumRaw x s ψ ρ σ h2]
  | .or φ ψ, ρ, σ, ⟨h1, h2⟩ => by
      dsimp only [SOFormula.substNumRaw, evalSOBool]
      rw [evalSOBool_substNumRaw x s φ ρ σ h1, evalSOBool_substNumRaw x s ψ ρ σ h2]
  | .imp φ ψ, ρ, σ, ⟨h1, h2⟩ => by
      dsimp only [SOFormula.substNumRaw, evalSOBool]
      rw [evalSOBool_substNumRaw x s φ ρ σ h1, evalSOBool_substNumRaw x s ψ ρ σ h2]
  | .bAll y b φ, ρ, σ, ⟨hy, hφ⟩ => by
      dsimp only [SOFormula.substNumRaw, evalSOBool]
      rw [show (b.substNum x s).eval ρ σ = b.eval (updateEnv ρ x (s.eval ρ σ)) σ from
        NumTerm.evalLen_substNum x s ρ _ b]
      congr 1; funext k
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hyx, ↓reduceIte]
        rw [evalSOBool_substNumRaw x s φ (updateEnv ρ y k) σ hφ,
          SecondOrderPSpaceExpArith.eval_update_fresh y k ρ σ s (by omega),
          SecondOrderPSpaceExpArith.updateEnv_comm ρ k (s.eval ρ σ) hyx]
  | .bEx y b φ, ρ, σ, ⟨hy, hφ⟩ => by
      dsimp only [SOFormula.substNumRaw, evalSOBool]
      rw [show (b.substNum x s).eval ρ σ = b.eval (updateEnv ρ x (s.eval ρ σ)) σ from
        NumTerm.evalLen_substNum x s ρ _ b]
      congr 1; funext k
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hyx, ↓reduceIte]
        rw [evalSOBool_substNumRaw x s φ (updateEnv ρ y k) σ hφ,
          SecondOrderPSpaceExpArith.eval_update_fresh y k ρ σ s (by omega),
          SecondOrderPSpaceExpArith.updateEnv_comm ρ k (s.eval ρ σ) hyx]
  | .exStr X t φ, ρ, σ, ⟨hX, hφ⟩ => by
      dsimp only [SOFormula.substNumRaw, evalSOBool]
      rw [show (t.substNum x s).eval ρ σ = t.eval (updateEnv ρ x (s.eval ρ σ)) σ from
        NumTerm.evalLen_substNum x s ρ _ t]
      congr 1; funext w
      rw [evalSOBool_substNumRaw x s φ ρ (updateEnv σ X w) hφ,
        SecondOrderPSpaceExpArith.eval_updateStr_unused X w ρ σ s (numTerm_hasStrVar_of_gt s (by omega))]
  | .allStr X t φ, ρ, σ, ⟨hX, hφ⟩ => by
      dsimp only [SOFormula.substNumRaw, evalSOBool]
      rw [show (t.substNum x s).eval ρ σ = t.eval (updateEnv ρ x (s.eval ρ σ)) σ from
        NumTerm.evalLen_substNum x s ρ _ t]
      congr 1; funext w
      rw [evalSOBool_substNumRaw x s φ ρ (updateEnv σ X w) hφ,
        SecondOrderPSpaceExpArith.eval_updateStr_unused X w ρ σ s (numTerm_hasStrVar_of_gt s (by omega))]

/-- Exact computable evaluation lemma for capture-free `SOFormula.substNum`. -/
theorem evalSOBool_substNum (x : Nat) (s : NumTerm) :
    ∀ (φ : SOFormula) (ρ : Nat → Nat) (σ : Nat → Word),
      evalSOBool ρ σ (φ.substNum x s) = evalSOBool (updateEnv ρ x (s.eval ρ σ)) σ φ
  | .s0 φ, ρ, σ => satSigmaB0_substNum x s φ ρ σ
  | .neg φ, ρ, σ => congrArg (!·) (evalSOBool_substNum x s φ ρ σ)
  | .and φ ψ, ρ, σ => by
      dsimp only [SOFormula.substNum, evalSOBool]
      rw [evalSOBool_substNum x s φ ρ σ, evalSOBool_substNum x s ψ ρ σ]
  | .or φ ψ, ρ, σ => by
      dsimp only [SOFormula.substNum, evalSOBool]
      rw [evalSOBool_substNum x s φ ρ σ, evalSOBool_substNum x s ψ ρ σ]
  | .imp φ ψ, ρ, σ => by
      dsimp only [SOFormula.substNum, evalSOBool]
      rw [evalSOBool_substNum x s φ ρ σ, evalSOBool_substNum x s ψ ρ σ]
  | .bAll y b φ, ρ, σ => by
      dsimp only [SOFormula.substNum]
      have hb : (b.substNum x s).eval ρ σ = b.eval (updateEnv ρ x (s.eval ρ σ)) σ :=
        NumTerm.evalLen_substNum x s ρ _ b
      split_ifs with hyx hyle
      · subst hyx
        dsimp only [evalSOBool]; rw [hb]
        congr 1; funext k; rw [SecondOrderPSpaceExpArith.updateEnv_idem]
      · dsimp only [evalSOBool]; rw [hb]
        congr 1; funext k
        set nextN := max φ.maxNumVar (max x (max y s.maxVar)) + 1
        set nextS := max φ.maxStrVar (numTermMaxStrVar s) + 1
        have hspec := (SOFormula.freshen_spec φ (updateEnv id y nextN) id (nextN + 1) nextS).2.2
        have hge := SOFormula.boundsGe_mono (n₁ := s.maxVar + 1) (s₁ := numTermMaxStrVar s + 1)
          (by omega) (by omega) _ hspec
        rw [evalSOBool_substNumRaw x s _ (updateEnv ρ nextN k) σ hge,
          SecondOrderPSpaceExpArith.eval_update_fresh nextN k ρ σ s (by omega)]
        refine evalSOBool_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS
          (updateEnv (updateEnv ρ x (s.eval ρ σ)) y k)
          (updateEnv (updateEnv ρ nextN k) x (s.eval ρ σ)) σ σ ?_ ?_
          (fun X hX => by dsimp only [id, nextS]; omega) (fun _ _ => rfl)
        · intro u hu
          by_cases huy : u = y
          · subst huy; simp
          · simp only [updateEnv, huy, ↓reduceIte, id]; omega
        · intro u hu
          by_cases huy : u = y
          · subst huy
            have hne : nextN ≠ x := by omega
            simp [updateEnv, hne]
          · by_cases hux : u = x
            · subst hux; simp [updateEnv, huy]
            · have hun : u ≠ nextN := by omega
              simp [updateEnv, huy, hux, hun]
      · dsimp only [evalSOBool]; rw [hb]
        congr 1; funext k
        rw [evalSOBool_substNum x s φ (updateEnv ρ y k) σ,
          SecondOrderPSpaceExpArith.eval_update_fresh y k ρ σ s (by omega),
          SecondOrderPSpaceExpArith.updateEnv_comm ρ k (s.eval ρ σ) hyx]
  | .bEx y b φ, ρ, σ => by
      dsimp only [SOFormula.substNum]
      have hb : (b.substNum x s).eval ρ σ = b.eval (updateEnv ρ x (s.eval ρ σ)) σ :=
        NumTerm.evalLen_substNum x s ρ _ b
      split_ifs with hyx hyle
      · subst hyx
        dsimp only [evalSOBool]; rw [hb]
        congr 1; funext k; rw [SecondOrderPSpaceExpArith.updateEnv_idem]
      · dsimp only [evalSOBool]; rw [hb]
        congr 1; funext k
        set nextN := max φ.maxNumVar (max x (max y s.maxVar)) + 1
        set nextS := max φ.maxStrVar (numTermMaxStrVar s) + 1
        have hspec := (SOFormula.freshen_spec φ (updateEnv id y nextN) id (nextN + 1) nextS).2.2
        have hge := SOFormula.boundsGe_mono (n₁ := s.maxVar + 1) (s₁ := numTermMaxStrVar s + 1)
          (by omega) (by omega) _ hspec
        rw [evalSOBool_substNumRaw x s _ (updateEnv ρ nextN k) σ hge,
          SecondOrderPSpaceExpArith.eval_update_fresh nextN k ρ σ s (by omega)]
        refine evalSOBool_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS
          (updateEnv (updateEnv ρ x (s.eval ρ σ)) y k)
          (updateEnv (updateEnv ρ nextN k) x (s.eval ρ σ)) σ σ ?_ ?_
          (fun X hX => by dsimp only [id, nextS]; omega) (fun _ _ => rfl)
        · intro u hu
          by_cases huy : u = y
          · subst huy; simp
          · simp only [updateEnv, huy, ↓reduceIte, id]; omega
        · intro u hu
          by_cases huy : u = y
          · subst huy
            have hne : nextN ≠ x := by omega
            simp [updateEnv, hne]
          · by_cases hux : u = x
            · subst hux; simp [updateEnv, huy]
            · have hun : u ≠ nextN := by omega
              simp [updateEnv, huy, hux, hun]
      · dsimp only [evalSOBool]; rw [hb]
        congr 1; funext k
        rw [evalSOBool_substNum x s φ (updateEnv ρ y k) σ,
          SecondOrderPSpaceExpArith.eval_update_fresh y k ρ σ s (by omega),
          SecondOrderPSpaceExpArith.updateEnv_comm ρ k (s.eval ρ σ) hyx]
  | .exStr X t φ, ρ, σ => by
      dsimp only [SOFormula.substNum]
      have ht : (t.substNum x s).eval ρ σ = t.eval (updateEnv ρ x (s.eval ρ σ)) σ :=
        NumTerm.evalLen_substNum x s ρ _ t
      cases hsX : s.hasStrVar X with
      | true =>
          simp only [↓reduceIte, evalSOBool]; rw [ht]
          congr 1; funext w
          set nextN := max φ.maxNumVar (max x s.maxVar) + 1
          set nextS := max φ.maxStrVar (max X (numTermMaxStrVar s)) + 1
          have hspec := (SOFormula.freshen_spec φ id (updateEnv id X nextS) nextN (nextS + 1)).2.2
          have hge := SOFormula.boundsGe_mono (n₁ := s.maxVar + 1) (s₁ := numTermMaxStrVar s + 1)
            (by omega) (by omega) _ hspec
          rw [evalSOBool_substNumRaw x s _ ρ (updateEnv σ nextS w) hge,
            SecondOrderPSpaceExpArith.eval_updateStr_unused nextS w ρ σ s
              (numTerm_hasStrVar_of_gt s (by omega))]
          refine evalSOBool_freshen φ id (updateEnv id X nextS) nextN (nextS + 1)
            (updateEnv ρ x (s.eval ρ σ)) (updateEnv ρ x (s.eval ρ σ))
            (updateEnv σ X w) (updateEnv σ nextS w)
            (fun y hy => by dsimp only [id, nextN]; omega) (fun _ _ => rfl) ?_ ?_
          · intro U hU
            by_cases hUX : U = X
            · subst hUX; simp
            · simp only [updateEnv, hUX, ↓reduceIte, id]; omega
          · intro U hU
            by_cases hUX : U = X
            · subst hUX; simp
            · have hUn : U ≠ nextS := by omega
              simp [updateEnv, hUX, hUn]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalSOBool]; rw [ht]
          congr 1; funext w
          rw [evalSOBool_substNum x s φ ρ (updateEnv σ X w),
            SecondOrderPSpaceExpArith.eval_updateStr_unused X w ρ σ s hsX]
  | .allStr X t φ, ρ, σ => by
      dsimp only [SOFormula.substNum]
      have ht : (t.substNum x s).eval ρ σ = t.eval (updateEnv ρ x (s.eval ρ σ)) σ :=
        NumTerm.evalLen_substNum x s ρ _ t
      cases hsX : s.hasStrVar X with
      | true =>
          simp only [↓reduceIte, evalSOBool]; rw [ht]
          congr 1; funext w
          set nextN := max φ.maxNumVar (max x s.maxVar) + 1
          set nextS := max φ.maxStrVar (max X (numTermMaxStrVar s)) + 1
          have hspec := (SOFormula.freshen_spec φ id (updateEnv id X nextS) nextN (nextS + 1)).2.2
          have hge := SOFormula.boundsGe_mono (n₁ := s.maxVar + 1) (s₁ := numTermMaxStrVar s + 1)
            (by omega) (by omega) _ hspec
          rw [evalSOBool_substNumRaw x s _ ρ (updateEnv σ nextS w) hge,
            SecondOrderPSpaceExpArith.eval_updateStr_unused nextS w ρ σ s
              (numTerm_hasStrVar_of_gt s (by omega))]
          refine evalSOBool_freshen φ id (updateEnv id X nextS) nextN (nextS + 1)
            (updateEnv ρ x (s.eval ρ σ)) (updateEnv ρ x (s.eval ρ σ))
            (updateEnv σ X w) (updateEnv σ nextS w)
            (fun y hy => by dsimp only [id, nextN]; omega) (fun _ _ => rfl) ?_ ?_
          · intro U hU
            by_cases hUX : U = X
            · subst hUX; simp
            · simp only [updateEnv, hUX, ↓reduceIte, id]; omega
          · intro U hU
            by_cases hUX : U = X
            · subst hUX; simp
            · have hUn : U ≠ nextS := by omega
              simp [updateEnv, hUX, hUn]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalSOBool]; rw [ht]
          congr 1; funext w
          rw [evalSOBool_substNum x s φ ρ (updateEnv σ X w),
            SecondOrderPSpaceExpArith.eval_updateStr_unused X w ρ σ s hsX]

/-- Exact semantic satisfaction lemma for capture-free `SOFormula.substNum`. -/
theorem satSO_substNum (x : Nat) (s : NumTerm) (φ : SOFormula) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSO ρ σ (φ.substNum x s) ↔ satSO (updateEnv ρ x (s.eval ρ σ)) σ φ := by
  rw [← evalSOBool_iff_satSO, ← evalSOBool_iff_satSO, evalSOBool_substNum]

private theorem isRank_substNumRaw (x : Nat) (s : NumTerm) :
    ∀ (i : Nat) (φ : SOFormula),
      IsSigmaB i (φ.substNumRaw x s) = IsSigmaB i φ ∧
      IsPiB i (φ.substNumRaw x s) = IsPiB i φ := by
  intro i
  induction i with
  | zero =>
      intro φ
      induction φ with
      | s0 _ => exact ⟨rfl, rfl⟩
      | neg _ ih => exact ih
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
          simp only [SOFormula.substNumRaw, isSigmaB_zero, isPiB_zero, hasNoStrQuant] at ih1 ih2 ⊢
          exact ⟨by rw [ih1.1, ih2.1], by rw [ih1.2, ih2.2]⟩
      | bAll y _ ψ ih | bEx y _ ψ ih =>
          dsimp only [SOFormula.substNumRaw]
          by_cases h : y = x
          · simp only [h, ↓reduceIte, isSigmaB_zero, isPiB_zero, hasNoStrQuant, and_self]
          · simp only [h, ↓reduceIte]; exact ih
      | exStr _ _ _ _ | allStr _ _ _ _ => exact ⟨rfl, rfl⟩
  | succ i ih_i =>
      intro φ
      induction φ with
      | s0 _ => exact ⟨rfl, rfl⟩
      | neg _ ih => exact ⟨ih.2, ih.1⟩
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
          simp only [SOFormula.substNumRaw, isSigmaB_succ_and, isPiB_succ_and,
            isSigmaB_succ_or, isPiB_succ_or, ih1.1, ih1.2, ih2.1, ih2.2, and_self]
      | imp _ _ ih1 ih2 =>
          simp only [SOFormula.substNumRaw, isSigmaB_succ_imp, isPiB_succ_imp,
            ih1.1, ih1.2, ih2.1, ih2.2, and_self]
      | bAll y _ ψ ih | bEx y _ ψ ih =>
          dsimp only [SOFormula.substNumRaw]
          by_cases h : y = x
          · simp only [h, ↓reduceIte, isSigmaB_succ_bAll, isPiB_succ_bAll,
              isSigmaB_succ_bEx, isPiB_succ_bEx, and_self]
          · simp only [h, ↓reduceIte]; exact ih
      | exStr X t ψ ih => exact ⟨ih.1, (ih_i (.exStr X t ψ)).1⟩
      | allStr X t ψ ih => exact ⟨(ih_i (.allStr X t ψ)).2, ih.2⟩

private theorem isRank_substNum (x : Nat) (s : NumTerm) :
    ∀ (i : Nat) (φ : SOFormula),
      IsSigmaB i (φ.substNum x s) = IsSigmaB i φ ∧
      IsPiB i (φ.substNum x s) = IsPiB i φ := by
  intro i
  induction i with
  | zero =>
      intro φ
      induction φ with
      | s0 _ => exact ⟨rfl, rfl⟩
      | neg _ ih => exact ih
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
          simp only [SOFormula.substNum, isSigmaB_zero, isPiB_zero, hasNoStrQuant] at ih1 ih2 ⊢
          exact ⟨by rw [ih1.1, ih2.1], by rw [ih1.2, ih2.2]⟩
      | bAll y b ψ ih | bEx y b ψ ih =>
          dsimp only [SOFormula.substNum]
          split_ifs with h1 h2
          · exact ⟨rfl, rfl⟩
          · let nextN := max ψ.maxNumVar (max x (max y s.maxVar)) + 1
            let nextS := max ψ.maxStrVar (numTermMaxStrVar s) + 1
            have hr := isRank_substNumRaw x s 0
              (ψ.freshen (updateEnv id y nextN) id (nextN + 1) nextS).1
            have hf := isRank_freshen 0 ψ (updateEnv id y nextN) id (nextN + 1) nextS
            exact ⟨hr.1.trans hf.1, hr.2.trans hf.2⟩
          · exact ih
      | exStr X t ψ _ | allStr X t ψ _ =>
          dsimp only [SOFormula.substNum]; split_ifs <;> exact ⟨rfl, rfl⟩
  | succ i ih_i =>
      intro φ
      induction φ with
      | s0 _ => exact ⟨rfl, rfl⟩
      | neg _ ih => exact ⟨ih.2, ih.1⟩
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
          simp only [SOFormula.substNum, isSigmaB_succ_and, isPiB_succ_and,
            isSigmaB_succ_or, isPiB_succ_or, ih1.1, ih1.2, ih2.1, ih2.2, and_self]
      | imp _ _ ih1 ih2 =>
          simp only [SOFormula.substNum, isSigmaB_succ_imp, isPiB_succ_imp,
            ih1.1, ih1.2, ih2.1, ih2.2, and_self]
      | bAll y b ψ ih | bEx y b ψ ih =>
          dsimp only [SOFormula.substNum]
          split_ifs with h1 h2
          · exact ⟨rfl, rfl⟩
          · let nextN := max ψ.maxNumVar (max x (max y s.maxVar)) + 1
            let nextS := max ψ.maxStrVar (numTermMaxStrVar s) + 1
            have hr := isRank_substNumRaw x s (i + 1)
              (ψ.freshen (updateEnv id y nextN) id (nextN + 1) nextS).1
            have hf := isRank_freshen (i + 1) ψ (updateEnv id y nextN) id (nextN + 1) nextS
            exact ⟨hr.1.trans hf.1, hr.2.trans hf.2⟩
          · exact ih
      | exStr X t ψ ih =>
          dsimp only [SOFormula.substNum]
          have hprev := (ih_i (.exStr X t ψ)).1
          dsimp only [SOFormula.substNum] at hprev
          cases hsX : s.hasStrVar X with
          | true =>
              simp only [hsX, ↓reduceIte] at hprev ⊢
              let nextN := max ψ.maxNumVar (max x s.maxVar) + 1
              let nextS := max ψ.maxStrVar (max X (numTermMaxStrVar s)) + 1
              have hr := isRank_substNumRaw x s (i + 1)
                (ψ.freshen id (updateEnv id X nextS) nextN (nextS + 1)).1
              have hf := isRank_freshen (i + 1) ψ id (updateEnv id X nextS) nextN (nextS + 1)
              exact ⟨hr.1.trans hf.1, hprev⟩
          | false =>
              simp only [hsX, Bool.false_eq_true, ↓reduceIte] at hprev ⊢
              exact ⟨ih.1, hprev⟩
      | allStr X t ψ ih =>
          dsimp only [SOFormula.substNum]
          have hprev := (ih_i (.allStr X t ψ)).2
          dsimp only [SOFormula.substNum] at hprev
          cases hsX : s.hasStrVar X with
          | true =>
              simp only [hsX, ↓reduceIte] at hprev ⊢
              let nextN := max ψ.maxNumVar (max x s.maxVar) + 1
              let nextS := max ψ.maxStrVar (max X (numTermMaxStrVar s)) + 1
              have hr := isRank_substNumRaw x s (i + 1)
                (ψ.freshen id (updateEnv id X nextS) nextN (nextS + 1)).1
              have hf := isRank_freshen (i + 1) ψ id (updateEnv id X nextS) nextN (nextS + 1)
              exact ⟨hprev, hr.2.trans hf.2⟩
          | false =>
              simp only [hsX, Bool.false_eq_true, ↓reduceIte] at hprev ⊢
              exact ⟨hprev, ih.2⟩

/-- `SOFormula.substNum` preserves `IsSigmaB i`. -/
@[simp] theorem isSigmaB_substNum (i x : Nat) (s : NumTerm) (φ : SOFormula) :
    IsSigmaB i (φ.substNum x s) = IsSigmaB i φ :=
  (isRank_substNum x s i φ).1

/-- `SOFormula.substNum` preserves `IsPiB i`. -/
@[simp] theorem isPiB_substNum (i x : Nat) (s : NumTerm) (φ : SOFormula) :
    IsPiB i (φ.substNum x s) = IsPiB i φ :=
  (isRank_substNum x s i φ).2

/-- `SOFormula.substNum` preserves `IsSigmaOrPiB i`. -/
@[simp] theorem isSigmaOrPiB_substNum (i x : Nat) (s : NumTerm) (φ : SOFormula) :
    IsSigmaOrPiB i (φ.substNum x s) = IsSigmaOrPiB i φ := by
  simp only [IsSigmaOrPiB, isSigmaB_substNum, isPiB_substNum]

/-- Rename free occurrences of string variable `Y` to `Z` inside an `SOFormula`. -/
def SOFormula.renameStr (Y Z : Nat) : SOFormula → SOFormula
  | .s0 φ => .s0 (sigmaB0RenameStr Y Z φ)
  | .neg φ => .neg (φ.renameStr Y Z)
  | .and φ ψ => .and (φ.renameStr Y Z) (ψ.renameStr Y Z)
  | .or φ ψ => .or (φ.renameStr Y Z) (ψ.renameStr Y Z)
  | .imp φ ψ => .imp (φ.renameStr Y Z) (ψ.renameStr Y Z)
  | .bAll x b φ => .bAll x (numTermRenameStr Y Z b) (φ.renameStr Y Z)
  | .bEx x b φ => .bEx x (numTermRenameStr Y Z b) (φ.renameStr Y Z)
  | .exStr W t φ =>
      .exStr W (numTermRenameStr Y Z t) (if W = Y then φ else φ.renameStr Y Z)
  | .allStr W t φ =>
      .allStr W (numTermRenameStr Y Z t) (if W = Y then φ else φ.renameStr Y Z)

/-- Exact computable evaluation of `SOFormula.renameStr Y Z` when `Z = Y` or `Z` is not a bound
string variable in `φ`. -/
theorem evalSOBool_renameStr (Y Z : Nat) :
    ∀ (φ : SOFormula) (ρ : Nat → Nat) (σ : Nat → Word),
      (Z = Y ∨ φ.hasBoundStrVar Z = false) →
      evalSOBool ρ σ (φ.renameStr Y Z) = evalSOBool ρ (updateEnv σ Y (σ Z)) φ
  | .s0 φ, ρ, σ, _ => satSigmaB0_renameStr Y Z σ φ ρ
  | .neg φ, ρ, σ, h => congrArg (!·) (evalSOBool_renameStr Y Z φ ρ σ h)
  | .and φ ψ, ρ, σ, h => by
      have h1 : Z = Y ∨ φ.hasBoundStrVar Z = false := h.imp id (fun hh => by
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.1)
      have h2 : Z = Y ∨ ψ.hasBoundStrVar Z = false := h.imp id (fun hh => by
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.2)
      dsimp only [SOFormula.renameStr, evalSOBool]
      rw [evalSOBool_renameStr Y Z φ ρ σ h1, evalSOBool_renameStr Y Z ψ ρ σ h2]
  | .or φ ψ, ρ, σ, h => by
      have h1 : Z = Y ∨ φ.hasBoundStrVar Z = false := h.imp id (fun hh => by
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.1)
      have h2 : Z = Y ∨ ψ.hasBoundStrVar Z = false := h.imp id (fun hh => by
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.2)
      dsimp only [SOFormula.renameStr, evalSOBool]
      rw [evalSOBool_renameStr Y Z φ ρ σ h1, evalSOBool_renameStr Y Z ψ ρ σ h2]
  | .imp φ ψ, ρ, σ, h => by
      have h1 : Z = Y ∨ φ.hasBoundStrVar Z = false := h.imp id (fun hh => by
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.1)
      have h2 : Z = Y ∨ ψ.hasBoundStrVar Z = false := h.imp id (fun hh => by
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.2)
      dsimp only [SOFormula.renameStr, evalSOBool]
      rw [evalSOBool_renameStr Y Z φ ρ σ h1, evalSOBool_renameStr Y Z ψ ρ σ h2]
  | .bAll x b φ, ρ, σ, h => by
      dsimp only [SOFormula.renameStr, evalSOBool]
      rw [numTerm_eval_renameStr Y Z ρ σ b]
      congr 1; funext k
      exact evalSOBool_renameStr Y Z φ (updateEnv ρ x k) σ h
  | .bEx x b φ, ρ, σ, h => by
      dsimp only [SOFormula.renameStr, evalSOBool]
      rw [numTerm_eval_renameStr Y Z ρ σ b]
      congr 1; funext k
      exact evalSOBool_renameStr Y Z φ (updateEnv ρ x k) σ h
  | .exStr W t φ, ρ, σ, h => by
      dsimp only [SOFormula.renameStr, evalSOBool]
      rw [numTerm_eval_renameStr Y Z ρ σ t]
      congr 1; funext w
      by_cases hWY : W = Y
      · subst hWY
        simp only [↓reduceIte, SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hWY, ↓reduceIte]
        have hWZ : W ≠ Z := by
          rcases h with rfl | hh
          · exact hWY
          · simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff,
              decide_eq_false_iff_not] at hh
            exact hh.1
        have hφ : Z = Y ∨ φ.hasBoundStrVar Z = false := h.imp id (fun hh => by
          simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.2)
        rw [evalSOBool_renameStr Y Z φ ρ (updateEnv σ W w) hφ,
          updateEnv_ne σ w (Ne.symm hWZ),
          SecondOrderPSpaceExpArith.updateEnv_comm σ w (σ Z) hWY]
  | .allStr W t φ, ρ, σ, h => by
      dsimp only [SOFormula.renameStr, evalSOBool]
      rw [numTerm_eval_renameStr Y Z ρ σ t]
      congr 1; funext w
      by_cases hWY : W = Y
      · subst hWY
        simp only [↓reduceIte, SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hWY, ↓reduceIte]
        have hWZ : W ≠ Z := by
          rcases h with rfl | hh
          · exact hWY
          · simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff,
              decide_eq_false_iff_not] at hh
            exact hh.1
        have hφ : Z = Y ∨ φ.hasBoundStrVar Z = false := h.imp id (fun hh => by
          simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.2)
        rw [evalSOBool_renameStr Y Z φ ρ (updateEnv σ W w) hφ,
          updateEnv_ne σ w (Ne.symm hWZ),
          SecondOrderPSpaceExpArith.updateEnv_comm σ w (σ Z) hWY]

/-- Exact satisfaction lemma for `SOFormula.renameStr`. -/
theorem satSO_renameStr (Y Z : Nat) (φ : SOFormula) (ρ : Nat → Nat) (σ : Nat → Word)
    (h : Z = Y ∨ φ.hasBoundStrVar Z = false) :
    satSO ρ σ (φ.renameStr Y Z) ↔ satSO ρ (updateEnv σ Y (σ Z)) φ := by
  rw [← evalSOBool_iff_satSO, ← evalSOBool_iff_satSO, evalSOBool_renameStr Y Z φ ρ σ h]

private theorem isRank_renameStr (Y Z : Nat) :
    ∀ (i : Nat) (φ : SOFormula),
      IsSigmaB i (φ.renameStr Y Z) = IsSigmaB i φ ∧
      IsPiB i (φ.renameStr Y Z) = IsPiB i φ := by
  intro i
  induction i with
  | zero =>
      intro φ
      induction φ with
      | s0 _ => exact ⟨rfl, rfl⟩
      | neg _ ih => exact ih
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
          simp only [SOFormula.renameStr, isSigmaB_zero, isPiB_zero, hasNoStrQuant] at ih1 ih2 ⊢
          exact ⟨by rw [ih1.1, ih2.1], by rw [ih1.2, ih2.2]⟩
      | bAll _ _ _ ih | bEx _ _ _ ih => exact ih
      | exStr _ _ _ _ | allStr _ _ _ _ => exact ⟨rfl, rfl⟩
  | succ i ih_i =>
      intro φ
      induction φ with
      | s0 _ => exact ⟨rfl, rfl⟩
      | neg _ ih => exact ⟨ih.2, ih.1⟩
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
          simp only [SOFormula.renameStr, isSigmaB_succ_and, isPiB_succ_and,
            isSigmaB_succ_or, isPiB_succ_or, ih1.1, ih1.2, ih2.1, ih2.2, and_self]
      | imp _ _ ih1 ih2 =>
          simp only [SOFormula.renameStr, isSigmaB_succ_imp, isPiB_succ_imp,
            ih1.1, ih1.2, ih2.1, ih2.2, and_self]
      | bAll _ _ _ ih | bEx _ _ _ ih => exact ih
      | exStr W t ψ ih =>
          dsimp only [SOFormula.renameStr]
          by_cases h : W = Y
          · simp only [h, ↓reduceIte, isSigmaB_succ_exStr, isPiB_succ_exStr]
            refine ⟨trivial, ?_⟩
            have hprev := (ih_i (.exStr Y t ψ)).1
            dsimp only [SOFormula.renameStr] at hprev
            simpa only [↓reduceIte] using hprev
          · simp only [h, ↓reduceIte, isSigmaB_succ_exStr, isPiB_succ_exStr]
            refine ⟨ih.1, ?_⟩
            have hprev := (ih_i (.exStr W t ψ)).1
            dsimp only [SOFormula.renameStr] at hprev
            simpa only [h, ↓reduceIte] using hprev
      | allStr W t ψ ih =>
          dsimp only [SOFormula.renameStr]
          by_cases h : W = Y
          · simp only [h, ↓reduceIte, isSigmaB_succ_allStr, isPiB_succ_allStr]
            refine ⟨?_, trivial⟩
            have hprev := (ih_i (.allStr Y t ψ)).2
            dsimp only [SOFormula.renameStr] at hprev
            simpa only [↓reduceIte] using hprev
          · simp only [h, ↓reduceIte, isSigmaB_succ_allStr, isPiB_succ_allStr]
            refine ⟨?_, ih.2⟩
            have hprev := (ih_i (.allStr W t ψ)).2
            dsimp only [SOFormula.renameStr] at hprev
            simpa only [h, ↓reduceIte] using hprev

/-- `SOFormula.renameStr` preserves `IsSigmaB i`. -/
@[simp] theorem isSigmaB_renameStr (i Y Z : Nat) (φ : SOFormula) :
    IsSigmaB i (φ.renameStr Y Z) = IsSigmaB i φ :=
  (isRank_renameStr Y Z i φ).1

/-- `SOFormula.renameStr` preserves `IsPiB i`. -/
@[simp] theorem isPiB_renameStr (i Y Z : Nat) (φ : SOFormula) :
    IsPiB i (φ.renameStr Y Z) = IsPiB i φ :=
  (isRank_renameStr Y Z i φ).2

/-- `SOFormula.renameStr` preserves `IsSigmaOrPiB i`. -/
@[simp] theorem isSigmaOrPiB_renameStr (i Y Z : Nat) (φ : SOFormula) :
    IsSigmaOrPiB i (φ.renameStr Y Z) = IsSigmaOrPiB i φ := by
  simp only [IsSigmaOrPiB, isSigmaB_renameStr, isPiB_renameStr]

/-- Maximum string variable index occurring in a `SigmaB0StrDef`. -/
def strDefMaxStrVar (F : SigmaB0StrDef) : Nat :=
  max (numTermMaxStrVar F.lenTerm) (sigmaB0MaxStrVar F.bitForm)

private theorem strDef_eval_updateStr_unused (F : SigmaB0StrDef) (W : Nat) (w : Word)
    (ρ : Nat → Nat) (σ : Nat → Word) (hW : strDefMaxStrVar F < W) :
    F.eval ρ (updateEnv σ W w) = F.eval ρ σ := by
  dsimp only [strDefMaxStrVar] at hW
  have hl := SecondOrderPSpaceExpArith.eval_updateStr_unused W w ρ σ F.lenTerm
    (numTerm_hasStrVar_of_gt F.lenTerm (by omega))
  dsimp only [SigmaB0StrDef.eval]
  rw [hl]
  apply List.map_congr_left
  intro k _
  exact satSigmaB0_updateStr_unused W w σ F.bitForm (updateEnv ρ F.bitVar k)
    (sigmaB0_hasStrVar_of_gt F.bitForm (by omega))

private theorem strDef_eval_updateNum_fresh (F : SigmaB0StrDef) (x k : Nat)
    (ρ : Nat → Nat) (σ : Nat → Word) (hx : F.maxVar < x) :
    F.eval (updateEnv ρ x k) σ = F.eval ρ σ := by
  dsimp only [SigmaB0StrDef.maxVar] at hx
  have hl := SecondOrderPSpaceExpArith.eval_update_fresh x k ρ σ F.lenTerm (by omega)
  dsimp only [SigmaB0StrDef.eval]
  rw [hl]
  apply List.map_congr_left
  intro j _
  have hne : x ≠ F.bitVar := by omega
  rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ k j hne]
  exact SecondOrderPSpaceExpArith.sat_update_fresh x k (updateEnv ρ F.bitVar j) σ F.bitForm
    (by omega)

/-- Raw substitution of `Σ^B_0`-definable string function `F` for string variable `Y` inside an
`SOFormula`, assuming bound variables avoid `F`. -/
def SOFormula.substStrRaw (Y : Nat) (F : SigmaB0StrDef) : SOFormula → SOFormula
  | .s0 φ => .s0 (φ.substStr Y F)
  | .neg φ => .neg (φ.substStrRaw Y F)
  | .and φ ψ => .and (φ.substStrRaw Y F) (ψ.substStrRaw Y F)
  | .or φ ψ => .or (φ.substStrRaw Y F) (ψ.substStrRaw Y F)
  | .imp φ ψ => .imp (φ.substStrRaw Y F) (ψ.substStrRaw Y F)
  | .bAll x b φ => .bAll x (b.substStrLen Y F.lenTerm) (φ.substStrRaw Y F)
  | .bEx x b φ => .bEx x (b.substStrLen Y F.lenTerm) (φ.substStrRaw Y F)
  | .exStr W t φ =>
      .exStr W (t.substStrLen Y F.lenTerm) (if W = Y then φ else φ.substStrRaw Y F)
  | .allStr W t φ =>
      .allStr W (t.substStrLen Y F.lenTerm) (if W = Y then φ else φ.substStrRaw Y F)

/-- Total capture-free substitution of `Σ^B_0`-definable string `F` for string variable `Y` in an
`SOFormula`. Preserves `.s0` directly (`(.s0 φ).substStr Y F = .s0 (φ.substStr Y F)`). -/
def SOFormula.substStr (Y : Nat) (F : SigmaB0StrDef) : SOFormula → SOFormula
  | .s0 φ => .s0 (φ.substStr Y F)
  | φ =>
      let nextN := max φ.maxNumVar F.maxVar + 1
      let nextS := max φ.maxStrVar (max Y (strDefMaxStrVar F)) + 1
      (φ.freshen id id nextN nextS).1.substStrRaw Y F

private theorem evalLen_substStrLen_eq (Y : Nat) (F : SigmaB0StrDef) (ρ : Nat → Nat)
    (σ : Nat → Word) (t : NumTerm) :
    (t.substStrLen Y F.lenTerm).eval ρ σ = t.eval ρ (updateEnv σ Y (F.eval ρ σ)) := by
  dsimp only [NumTerm.eval]
  rw [SecondOrderPSpaceExpArith.lens_update, SigmaB0StrDef.eval_length]
  induction t with
  | var _ | zero | one => rfl
  | len Z =>
      dsimp only [NumTerm.substStrLen, NumTerm.evalLen, updateEnv]
      by_cases h : Z = Y <;> simp [h, NumTerm.eval, NumTerm.evalLen]
  | add t₁ t₂ ih1 ih2 => dsimp only [NumTerm.substStrLen, NumTerm.evalLen]; rw [ih1, ih2]
  | mul t₁ t₂ ih1 ih2 => dsimp only [NumTerm.substStrLen, NumTerm.evalLen]; rw [ih1, ih2]

private theorem evalSOBool_substStrRaw (Y : Nat) (F : SigmaB0StrDef) :
    ∀ (φ : SOFormula) (ρ : Nat → Nat) (σ : Nat → Word),
      φ.boundsGe (F.maxVar + 1) (max Y (strDefMaxStrVar F) + 1) →
      evalSOBool ρ σ (φ.substStrRaw Y F) = evalSOBool ρ (updateEnv σ Y (F.eval ρ σ)) φ
  | .s0 φ, ρ, σ, _ => satSigmaB0_substStr Y F φ ρ σ
  | .neg φ, ρ, σ, h => congrArg (!·) (evalSOBool_substStrRaw Y F φ ρ σ h)
  | .and φ ψ, ρ, σ, ⟨h1, h2⟩ => by
      dsimp only [SOFormula.substStrRaw, evalSOBool]
      rw [evalSOBool_substStrRaw Y F φ ρ σ h1, evalSOBool_substStrRaw Y F ψ ρ σ h2]
  | .or φ ψ, ρ, σ, ⟨h1, h2⟩ => by
      dsimp only [SOFormula.substStrRaw, evalSOBool]
      rw [evalSOBool_substStrRaw Y F φ ρ σ h1, evalSOBool_substStrRaw Y F ψ ρ σ h2]
  | .imp φ ψ, ρ, σ, ⟨h1, h2⟩ => by
      dsimp only [SOFormula.substStrRaw, evalSOBool]
      rw [evalSOBool_substStrRaw Y F φ ρ σ h1, evalSOBool_substStrRaw Y F ψ ρ σ h2]
  | .bAll x b φ, ρ, σ, ⟨hx, hφ⟩ => by
      dsimp only [SOFormula.substStrRaw, evalSOBool]
      rw [evalLen_substStrLen_eq Y F ρ σ b]
      congr 1; funext k
      rw [evalSOBool_substStrRaw Y F φ (updateEnv ρ x k) σ hφ,
        strDef_eval_updateNum_fresh F x k ρ σ (by omega)]
  | .bEx x b φ, ρ, σ, ⟨hx, hφ⟩ => by
      dsimp only [SOFormula.substStrRaw, evalSOBool]
      rw [evalLen_substStrLen_eq Y F ρ σ b]
      congr 1; funext k
      rw [evalSOBool_substStrRaw Y F φ (updateEnv ρ x k) σ hφ,
        strDef_eval_updateNum_fresh F x k ρ σ (by omega)]
  | .exStr W t φ, ρ, σ, ⟨hW, hφ⟩ => by
      dsimp only [SOFormula.substStrRaw, evalSOBool]
      rw [evalLen_substStrLen_eq Y F ρ σ t]
      have hWY : W ≠ Y := by omega
      simp only [hWY, ↓reduceIte]
      congr 1; funext w
      rw [evalSOBool_substStrRaw Y F φ ρ (updateEnv σ W w) hφ,
        strDef_eval_updateStr_unused F W w ρ σ (by omega),
        SecondOrderPSpaceExpArith.updateEnv_comm σ w (F.eval ρ σ) hWY]
  | .allStr W t φ, ρ, σ, ⟨hW, hφ⟩ => by
      dsimp only [SOFormula.substStrRaw, evalSOBool]
      rw [evalLen_substStrLen_eq Y F ρ σ t]
      have hWY : W ≠ Y := by omega
      simp only [hWY, ↓reduceIte]
      congr 1; funext w
      rw [evalSOBool_substStrRaw Y F φ ρ (updateEnv σ W w) hφ,
        strDef_eval_updateStr_unused F W w ρ σ (by omega),
        SecondOrderPSpaceExpArith.updateEnv_comm σ w (F.eval ρ σ) hWY]

/-- Exact computable evaluation lemma for capture-free `SOFormula.substStr`. -/
theorem evalSOBool_substStr (Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula) (ρ : Nat → Nat)
    (σ : Nat → Word) :
    evalSOBool ρ σ (φ.substStr Y F) = evalSOBool ρ (updateEnv σ Y (F.eval ρ σ)) φ := by
  cases φ with
  | s0 φ₀ => exact satSigmaB0_substStr Y F φ₀ ρ σ
  | neg _ | and _ _ | or _ _ | imp _ _ | bAll _ _ _ | bEx _ _ _ | exStr _ _ _ | allStr _ _ _ =>
      dsimp only [SOFormula.substStr]
      set φ' : SOFormula := _
      set nextN := max φ'.maxNumVar F.maxVar + 1
      set nextS := max φ'.maxStrVar (max Y (strDefMaxStrVar F)) + 1
      have hspec := (SOFormula.freshen_spec φ' id id nextN nextS).2.2
      have hge := SOFormula.boundsGe_mono (n₁ := F.maxVar + 1)
        (s₁ := max Y (strDefMaxStrVar F) + 1) (by omega) (by omega) _ hspec
      rw [evalSOBool_substStrRaw Y F _ ρ σ hge]
      exact evalSOBool_freshen φ' id id nextN nextS ρ ρ
        (updateEnv σ Y (F.eval ρ σ)) (updateEnv σ Y (F.eval ρ σ))
        (fun y hy => by dsimp only [id, nextN]; omega) (fun _ _ => rfl)
        (fun X hX => by dsimp only [id, nextS]; omega) (fun _ _ => rfl)

/-- Exact semantic satisfaction lemma for capture-free `SOFormula.substStr`. -/
theorem satSO_substStr (Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula) (ρ : Nat → Nat)
    (σ : Nat → Word) :
    satSO ρ σ (φ.substStr Y F) ↔ satSO ρ (updateEnv σ Y (F.eval ρ σ)) φ := by
  rw [← evalSOBool_iff_satSO, ← evalSOBool_iff_satSO, evalSOBool_substStr]

private theorem isRank_substStrRaw (Y : Nat) (F : SigmaB0StrDef) :
    ∀ (i : Nat) (φ : SOFormula),
      IsSigmaB i (φ.substStrRaw Y F) = IsSigmaB i φ ∧
      IsPiB i (φ.substStrRaw Y F) = IsPiB i φ := by
  intro i
  induction i with
  | zero =>
      intro φ
      induction φ with
      | s0 _ => exact ⟨rfl, rfl⟩
      | neg _ ih => exact ih
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
          simp only [SOFormula.substStrRaw, isSigmaB_zero, isPiB_zero, hasNoStrQuant] at ih1 ih2 ⊢
          exact ⟨by rw [ih1.1, ih2.1], by rw [ih1.2, ih2.2]⟩
      | bAll _ _ _ ih | bEx _ _ _ ih => exact ih
      | exStr _ _ _ _ | allStr _ _ _ _ => exact ⟨rfl, rfl⟩
  | succ i ih_i =>
      intro φ
      induction φ with
      | s0 _ => exact ⟨rfl, rfl⟩
      | neg _ ih => exact ⟨ih.2, ih.1⟩
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
          simp only [SOFormula.substStrRaw, isSigmaB_succ_and, isPiB_succ_and,
            isSigmaB_succ_or, isPiB_succ_or, ih1.1, ih1.2, ih2.1, ih2.2, and_self]
      | imp _ _ ih1 ih2 =>
          simp only [SOFormula.substStrRaw, isSigmaB_succ_imp, isPiB_succ_imp,
            ih1.1, ih1.2, ih2.1, ih2.2, and_self]
      | bAll _ _ _ ih | bEx _ _ _ ih => exact ih
      | exStr W t ψ ih =>
          dsimp only [SOFormula.substStrRaw]
          by_cases h : W = Y
          · simp only [h, ↓reduceIte, isSigmaB_succ_exStr, isPiB_succ_exStr]
            refine ⟨trivial, ?_⟩
            have hprev := (ih_i (.exStr Y t ψ)).1
            dsimp only [SOFormula.substStrRaw] at hprev
            simpa only [↓reduceIte] using hprev
          · simp only [h, ↓reduceIte, isSigmaB_succ_exStr, isPiB_succ_exStr]
            refine ⟨ih.1, ?_⟩
            have hprev := (ih_i (.exStr W t ψ)).1
            dsimp only [SOFormula.substStrRaw] at hprev
            simpa only [h, ↓reduceIte] using hprev
      | allStr W t ψ ih =>
          dsimp only [SOFormula.substStrRaw]
          by_cases h : W = Y
          · simp only [h, ↓reduceIte, isSigmaB_succ_allStr, isPiB_succ_allStr]
            refine ⟨?_, trivial⟩
            have hprev := (ih_i (.allStr Y t ψ)).2
            dsimp only [SOFormula.substStrRaw] at hprev
            simpa only [↓reduceIte] using hprev
          · simp only [h, ↓reduceIte, isSigmaB_succ_allStr, isPiB_succ_allStr]
            refine ⟨?_, ih.2⟩
            have hprev := (ih_i (.allStr W t ψ)).2
            dsimp only [SOFormula.substStrRaw] at hprev
            simpa only [h, ↓reduceIte] using hprev

/-- `SOFormula.substStr` preserves `IsSigmaB i`. -/
@[simp] theorem isSigmaB_substStr (i Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula) :
    IsSigmaB i (φ.substStr Y F) = IsSigmaB i φ := by
  cases φ with
  | s0 _ => simp only [SOFormula.substStr, isSigmaB_s0]
  | neg _ | and _ _ | or _ _ | imp _ _ | bAll _ _ _ | bEx _ _ _ | exStr _ _ _ | allStr _ _ _ =>
      dsimp only [SOFormula.substStr]
      rw [(isRank_substStrRaw Y F i _).1, (isRank_freshen i _ id id _ _).1]

/-- `SOFormula.substStr` preserves `IsPiB i`. -/
@[simp] theorem isPiB_substStr (i Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula) :
    IsPiB i (φ.substStr Y F) = IsPiB i φ := by
  cases φ with
  | s0 _ => simp only [SOFormula.substStr, isPiB_s0]
  | neg _ | and _ _ | or _ _ | imp _ _ | bAll _ _ _ | bEx _ _ _ | exStr _ _ _ | allStr _ _ _ =>
      dsimp only [SOFormula.substStr]
      rw [(isRank_substStrRaw Y F i _).2, (isRank_freshen i _ id id _ _).2]

/-- `SOFormula.substStr` preserves `IsSigmaOrPiB i`. -/
@[simp] theorem isSigmaOrPiB_substStr (i Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula) :
    IsSigmaOrPiB i (φ.substStr Y F) = IsSigmaOrPiB i φ := by
  simp only [IsSigmaOrPiB, isSigmaB_substStr, isPiB_substStr]

/-! ## Section 3: Unified Gentzen Sequent Calculus `ViProof i` (`V^i`), Soundness & Monotonicity -/

/-- Exact syntactic lifting relation connecting `SigmaB0Form` connectives inside `.s0` to their
corresponding `SOFormula` constructors (translation-invariant in `G_i`). -/
inductive S0Lift : SigmaB0Form → SOFormula → Prop where
  | neg (φ : SigmaB0Form) : S0Lift (.neg φ) (.neg (.s0 φ))
  | and (φ ψ : SigmaB0Form) : S0Lift (.and φ ψ) (.and (.s0 φ) (.s0 ψ))
  | or (φ ψ : SigmaB0Form) : S0Lift (.or φ ψ) (.or (.s0 φ) (.s0 ψ))
  | bAll (x : Nat) (b : NumTerm) (φ : SigmaB0Form) : S0Lift (.bAll x b φ) (.bAll x b (.s0 φ))
  | bEx (x : Nat) (b : NumTerm) (φ : SigmaB0Form) : S0Lift (.bEx x b φ) (.bEx x b (.s0 φ))

/-- Semantic agreement for `S0Lift`. -/
theorem S0Lift.sat_iff {φ : SigmaB0Form} {ψ : SOFormula} (h : S0Lift φ ψ)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSO ρ σ (.s0 φ) ↔ satSO ρ σ ψ := by
  cases h with
  | neg φ₀ => simp [satSO, satSigmaB0]
  | and φ₀ ψ₀ => simp [satSO, satSigmaB0]
  | or φ₀ ψ₀ => simp [satSO, satSigmaB0]
  | bAll x b φ₀ => simp [satSO, satSigmaB0]
  | bEx x b φ₀ => simp [satSO, satSigmaB0]

/-- `S0Lift` target formulas are always string-quantifier-free (`IsSigmaOrPiB i = true`). -/
theorem S0Lift.isSigmaOrPiB {φ : SigmaB0Form} {ψ : SOFormula} (h : S0Lift φ ψ) (i : Nat) :
    IsSigmaOrPiB i ψ = true := by
  cases h <;> cases i <;> rfl

/-- Standard-model satisfaction of a string-length declaration context `L : List (Nat × NumTerm)`. -/
def satSOLenCtx (ρ : Nat → Nat) (σ : Nat → Word) (L : List (Nat × NumTerm)) : Prop :=
  ∀ p ∈ L, (σ p.1).length = p.2.eval ρ σ

/-- Standard-model satisfaction of a two-sorted sequent `L; Γ ⊢ Δ`. -/
def satSOSequent (ρ : Nat → Nat) (σ : Nat → Word)
    (L : List (Nat × NumTerm)) (Γ Δ : List SOFormula) : Prop :=
  satSOLenCtx ρ σ L →
  (∀ γ ∈ Γ, satSO ρ σ γ) →
  ∃ δ ∈ Δ, satSO ρ σ δ

/-- Unified anchored Gentzen two-sorted sequent calculus `ViProof i L Γ Δ` for Cook–Nguyen's
arbitrary-level second-order bounded arithmetic theory `V^i` (`2-BASIC` + `Σ^B_0-COMP` +
`Σ^B_i-IND`), with `Σ^B_i ∪ Π^B_i` cuts (and `Σ^B_1` comprehension cuts at `i = 0`). -/
inductive ViProof (i : Nat) :
    List (Nat × NumTerm) → List SOFormula → List SOFormula → Type where
  | ofV0 {L : List (Nat × NumTerm)} {Γ Δ : List SigmaB0Form} :
      V0Proof Γ Δ → ViProof i L (Γ.map .s0) (Δ.map .s0)
  | ofV0Ext {L : List (Nat × NumTerm)} {Γ Δ : List SigmaB0Form} :
      V0ExtProof Γ Δ → ViProof i L (Γ.map .s0) (Δ.map .s0)
  | ax {L : List (Nat × NumTerm)} (φ : SOFormula) :
      ViProof i L [φ] [φ]
  | lenAx {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
      (X : Nat) (t : NumTerm) (hL : (X, t) ∈ L) :
      ViProof i L Γ (.s0 (.eq (.len X) t) :: Δ)
  | weakLen {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula} (p : Nat × NumTerm) :
      ViProof i L Γ Δ → ViProof i (p :: L) Γ Δ
  | weakL {L Γ Δ} (φ : SOFormula) :
      ViProof i L Γ Δ → ViProof i L (φ :: Γ) Δ
  | weakR {L Γ Δ} (φ : SOFormula) :
      ViProof i L Γ Δ → ViProof i L Γ (φ :: Δ)
  | contrL {L Γ Δ} (φ : SOFormula) :
      ViProof i L (φ :: φ :: Γ) Δ → ViProof i L (φ :: Γ) Δ
  | contrR {L Γ Δ} (φ : SOFormula) :
      ViProof i L Γ (φ :: φ :: Δ) → ViProof i L Γ (φ :: Δ)
  | exchL {L Γ₁ Γ₂ Δ} (φ ψ : SOFormula) :
      ViProof i L (Γ₁ ++ φ :: ψ :: Γ₂) Δ → ViProof i L (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {L Γ Δ₁ Δ₂} (φ ψ : SOFormula) :
      ViProof i L Γ (Δ₁ ++ φ :: ψ :: Δ₂) → ViProof i L Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  | s0LiftL {L Γ Δ} {φ : SigmaB0Form} {ψ : SOFormula} (hl : S0Lift φ ψ) :
      ViProof i L (ψ :: Γ) Δ → ViProof i L (.s0 φ :: Γ) Δ
  | s0UnliftL {L Γ Δ} {φ : SigmaB0Form} {ψ : SOFormula} (hl : S0Lift φ ψ) :
      ViProof i L (.s0 φ :: Γ) Δ → ViProof i L (ψ :: Γ) Δ
  | s0LiftR {L Γ Δ} {φ : SigmaB0Form} {ψ : SOFormula} (hl : S0Lift φ ψ) :
      ViProof i L Γ (ψ :: Δ) → ViProof i L Γ (.s0 φ :: Δ)
  | s0UnliftR {L Γ Δ} {φ : SigmaB0Form} {ψ : SOFormula} (hl : S0Lift φ ψ) :
      ViProof i L Γ (.s0 φ :: Δ) → ViProof i L Γ (ψ :: Δ)
  | negL {L Γ Δ} (φ : SOFormula) :
      ViProof i L Γ (φ :: Δ) → ViProof i L (.neg φ :: Γ) Δ
  | negR {L Γ Δ} (φ : SOFormula) :
      ViProof i L (φ :: Γ) Δ → ViProof i L Γ (.neg φ :: Δ)
  | andL {L Γ Δ} (φ ψ : SOFormula) :
      ViProof i L (φ :: ψ :: Γ) Δ → ViProof i L (.and φ ψ :: Γ) Δ
  | andR {L Γ Δ} (φ ψ : SOFormula) :
      ViProof i L Γ (φ :: Δ) → ViProof i L Γ (ψ :: Δ) → ViProof i L Γ (.and φ ψ :: Δ)
  | orL {L Γ Δ} (φ ψ : SOFormula) :
      ViProof i L (φ :: Γ) Δ → ViProof i L (ψ :: Γ) Δ → ViProof i L (.or φ ψ :: Γ) Δ
  | orR {L Γ Δ} (φ ψ : SOFormula) :
      ViProof i L Γ (φ :: ψ :: Δ) → ViProof i L Γ (.or φ ψ :: Δ)
  | impL {L Γ Δ} (φ ψ : SOFormula) :
      ViProof i L Γ (φ :: Δ) → ViProof i L (ψ :: Γ) Δ → ViProof i L (.imp φ ψ :: Γ) Δ
  | impR {L Γ Δ} (φ ψ : SOFormula) :
      ViProof i L (φ :: Γ) (ψ :: Δ) → ViProof i L Γ (.imp φ ψ :: Δ)
  | bAllL {L Γ Δ} (x : Nat) (b s : NumTerm) (φ : SOFormula) :
      ViProof i L (φ.substNum x s :: Γ) Δ →
      ViProof i L (.s0 (.lt s b) :: .bAll x b φ :: Γ) Δ
  | bAllR {L Γ Δ} (x z : Nat) (b : NumTerm) (φ : SOFormula)
      (hΓlow : AllSigmaOrPiB (max 1 i) Γ = true)
      (hΔlow : AllSigmaOrPiB (max 1 i) Δ = true)
      (hfresh : (∀ p ∈ L, p.2.maxVar < z) ∧ b.maxVar < z ∧ φ.maxNumVar < z ∧
        (∀ γ ∈ Γ, γ.maxNumVar < z) ∧ (∀ δ ∈ Δ, δ.maxNumVar < z)) :
      ViProof i L (.s0 (.lt (.var z) b) :: Γ) (φ.substNum x (.var z) :: Δ) →
      ViProof i L Γ (.bAll x b φ :: Δ)
  | bExL {L Γ Δ} (x z : Nat) (b : NumTerm) (φ : SOFormula)
      (hΓlow : AllSigmaOrPiB (max 1 i) Γ = true)
      (hΔlow : AllSigmaOrPiB (max 1 i) Δ = true)
      (hfresh : (∀ p ∈ L, p.2.maxVar < z) ∧ b.maxVar < z ∧ φ.maxNumVar < z ∧
        (∀ γ ∈ Γ, γ.maxNumVar < z) ∧ (∀ δ ∈ Δ, δ.maxNumVar < z)) :
      ViProof i L (.s0 (.lt (.var z) b) :: φ.substNum x (.var z) :: Γ) Δ →
      ViProof i L (.bEx x b φ :: Γ) Δ
  | bExR {L Γ Δ} (x : Nat) (b s : NumTerm) (φ : SOFormula) :
      ViProof i L Γ (φ.substNum x s :: Δ) →
      ViProof i L (.s0 (.lt s b) :: Γ) (.bEx x b φ :: Δ)
  | exStrR {L Γ Δ} (Y : Nat) (t : NumTerm) (φ : SOFormula)
      (F : SigmaB0StrDef) (hlen : F.lenTerm = t) :
      ViProof i L Γ (φ.substStr Y F :: Δ) →
      ViProof i L Γ (.exStr Y t φ :: Δ)
  | exStrRename {L Γ Δ} (Y Z : Nat) (t : NumTerm) (φ : SOFormula)
      (hL : (Z, t) ∈ L) (hZφ : Z = Y ∨ φ.hasBoundStrVar Z = false) :
      ViProof i L Γ (φ.renameStr Y Z :: Δ) →
      ViProof i L Γ (.exStr Y t φ :: Δ)
  | exStrL {L Γ Δ} (Y Z : Nat) (t : NumTerm) (φ : SOFormula)
      (hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
      (hZt : t.hasStrVar Z = false)
      (hZΓ : ∀ γ ∈ Γ, γ.hasFreeStrVar Z = false)
      (hZΔ : ∀ δ ∈ Δ, δ.hasFreeStrVar Z = false)
      (hZφ : Z = Y ∨ φ.hasStrVar Z = false) :
      ViProof i ((Z, t) :: L) (φ.renameStr Y Z :: Γ) Δ →
      ViProof i L (.exStr Y t φ :: Γ) Δ
  | allStrL {L Γ Δ} (Y : Nat) (t : NumTerm) (φ : SOFormula)
      (F : SigmaB0StrDef) (hlen : F.lenTerm = t) :
      ViProof i L (φ.substStr Y F :: Γ) Δ →
      ViProof i L (.allStr Y t φ :: Γ) Δ
  | allStrRename {L Γ Δ} (Y Z : Nat) (t : NumTerm) (φ : SOFormula)
      (hL : (Z, t) ∈ L) (hZφ : Z = Y ∨ φ.hasBoundStrVar Z = false) :
      ViProof i L (φ.renameStr Y Z :: Γ) Δ →
      ViProof i L (.allStr Y t φ :: Γ) Δ
  | allStrR {L Γ Δ} (Y Z : Nat) (t : NumTerm) (φ : SOFormula)
      (hZL : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
      (hZt : t.hasStrVar Z = false)
      (hZΓ : ∀ γ ∈ Γ, γ.hasFreeStrVar Z = false)
      (hZΔ : ∀ δ ∈ Δ, δ.hasFreeStrVar Z = false)
      (hZφ : Z = Y ∨ φ.hasStrVar Z = false) :
      ViProof i ((Z, t) :: L) Γ (φ.renameStr Y Z :: Δ) →
      ViProof i L Γ (.allStr Y t φ :: Δ)
  | comp {L Γ Δ} (Y : Nat) (t : NumTerm) (ψ : SigmaB0Form) (x : Nat)
      (hx : t.maxVar < x) (hYt : t.hasStrVar Y = false) (hYψ : ψ.hasStrVar Y = false) :
      ViProof i L Γ (.exStr Y t (.s0 (.bAll x t (.iff (.mem (.var x) Y) ψ))) :: Δ)
  | cut {L Γ Δ} (φ : SOFormula) (hcut : IsSigmaOrPiB (max 1 i) φ = true) :
      ViProof i L Γ (φ :: Δ) → ViProof i L (φ :: Γ) Δ → ViProof i L Γ Δ
  | ind {L Γ Δ} (x : Nat) (t : NumTerm) (φ : SOFormula)
      (hφrank : IsSigmaB i φ = true)
      (hΓlow : AllSigmaOrPiB (max 1 i) Γ = true)
      (hΔlow : AllSigmaOrPiB (max 1 i) Δ = true)
      (hfresh : (∀ p ∈ L, p.2.maxVar < x) ∧ t.maxVar < x ∧
        (∀ γ ∈ Γ, γ.maxNumVar < x) ∧ (∀ δ ∈ Δ, δ.maxNumVar < x)) :
      ViProof i L Γ (φ.substNum x .zero :: Δ) →
      ViProof i L (.s0 (.lt (.var x) t) :: φ :: Γ)
        (φ.substNum x (.add (.var x) .one) :: Δ) →
      ViProof i L Γ (φ.substNum x t :: Δ)

/-- Union theory `V = ⋃_i V^i` of all levels of the Cook–Nguyen second-order bounded arithmetic
hierarchy. -/
structure VFullProof (L : List (Nat × NumTerm)) (Γ Δ : List SOFormula) : Type where
  level : Nat
  derivation : ViProof level L Γ Δ

private theorem satSOLenCtx_updateNum_fresh {z v : Nat} {ρ : Nat → Nat} {σ : Nat → Word}
    {L : List (Nat × NumTerm)} (hL : satSOLenCtx ρ σ L)
    (hz : ∀ p ∈ L, p.2.maxVar < z) :
    satSOLenCtx (updateEnv ρ z v) σ L := by
  intro p hp
  rw [SecondOrderPSpaceExpArith.eval_update_fresh z v ρ σ p.2 (hz p hp)]
  exact hL p hp

private theorem satSOLenCtx_updateStr_fresh {Z : Nat} {w : Word} {ρ : Nat → Nat} {σ : Nat → Word}
    {L : List (Nat × NumTerm)} (hL : satSOLenCtx ρ σ L)
    (hZ : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false) :
    satSOLenCtx ρ (updateEnv σ Z w) L := by
  intro p hp
  have ⟨hne, hhas⟩ := hZ p hp
  rw [updateEnv_ne σ w hne, SecondOrderPSpaceExpArith.eval_updateStr_unused Z w ρ σ p.2 hhas]
  exact hL p hp

private theorem satSO_update_fresh_subst (x z k : Nat) (φ : SOFormula) (ρ : Nat → Nat)
    (σ : Nat → Word) (hz : φ.maxNumVar < z) :
    satSO (updateEnv ρ z k) σ (φ.substNum x (.var z)) ↔ satSO (updateEnv ρ x k) σ φ := by
  rw [satSO_substNum]
  simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
  rw [← evalSOBool_iff_satSO, ← evalSOBool_iff_satSO]
  apply iff_of_eq
  congr 1
  refine evalSOBool_congr_num φ _ _ σ fun y hy => ?_
  by_cases hyx : y = x
  · subst hyx; simp
  · have hyz : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hz)
    simp [updateEnv, hyx, hyz]

private theorem satSO_update_fresh_succ (x z k : Nat) (φ : SOFormula) (ρ : Nat → Nat)
    (σ : Nat → Word) (hz : φ.maxNumVar < z) :
    satSO (updateEnv ρ z k) σ (φ.substNum x (.add (.var z) .one)) ↔
      satSO (updateEnv ρ x (k + 1)) σ φ := by
  rw [satSO_substNum]
  simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
  rw [← evalSOBool_iff_satSO, ← evalSOBool_iff_satSO]
  apply iff_of_eq
  congr 1
  refine evalSOBool_congr_num φ _ _ σ fun y hy => ?_
  by_cases hyx : y = x
  · subst hyx; simp
  · have hyz : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hz)
    simp [updateEnv, hyx, hyz]

/-- **Unconditional Standard-Model Soundness of `V^i` (`viProof_sound`, `[propext, Quot.sound]`):**
Every `ViProof i L Γ Δ` sequent is valid in the standard two-sorted model `(ℕ, Word)`. -/
theorem viProof_sound {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (π : ViProof i L Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word), satSOSequent ρ σ L Γ Δ := by
  induction π with
  | ofV0 π₀ =>
      intro ρ σ _ hΓ
      obtain ⟨δ, hδ, hsat⟩ := v0Proof_sound π₀ ρ σ (fun γ hγ => hΓ (.s0 γ) (List.mem_map_of_mem hγ))
      exact ⟨.s0 δ, List.mem_map_of_mem hδ, hsat⟩
  | ofV0Ext π₀ =>
      intro ρ σ _ hΓ
      obtain ⟨δ, hδ, hsat⟩ := v0ExtProof_sound π₀ ρ σ (fun γ hγ => hΓ (.s0 γ) (List.mem_map_of_mem hγ))
      exact ⟨.s0 δ, List.mem_map_of_mem hδ, hsat⟩
  | ax φ =>
      intro ρ σ _ hΓ
      exact ⟨φ, List.mem_cons_self, hΓ φ List.mem_cons_self⟩
  | lenAx X t hL =>
      intro ρ σ hLen _
      exact ⟨.s0 (.eq (.len X) t), List.mem_cons_self, by
        dsimp only [satSO, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
        exact decide_eq_true (hLen (X, t) hL)⟩
  | weakLen _ _ ih =>
      exact fun ρ σ hLen hΓ => ih ρ σ (fun p hp => hLen p (List.mem_cons_of_mem _ hp)) hΓ
  | weakL _ _ ih =>
      exact fun ρ σ hLen hΓ => ih ρ σ hLen (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
  | weakR _ _ ih =>
      exact fun ρ σ hLen hΓ =>
        let ⟨δ, hδ, hsat⟩ := ih ρ σ hLen hΓ
        ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩
  | contrL _ _ ih =>
      exact fun ρ σ hLen hΓ => ih ρ σ hLen fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · exact hΓ γ List.mem_cons_self
        · exact hΓ γ h1
  | contrR _ _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with rfl | h1
      · exact ⟨δ, List.mem_cons_self, hsat⟩
      · exact ⟨δ, h1, hsat⟩
  | exchL _ _ _ ih =>
      exact fun ρ σ hLen hΓ => ih ρ σ hLen fun γ hγ => hΓ γ (by
        simp only [List.mem_append, List.mem_cons] at hγ ⊢
        exact hγ.elim Or.inl fun h => h.elim (fun e => Or.inr (Or.inr (Or.inl e)))
          fun h => h.elim (fun e => Or.inr (Or.inl e)) (Or.inr ∘ Or.inr ∘ Or.inr))
  | exchR _ _ _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hLen hΓ
      refine ⟨δ, ?_, hsat⟩
      simp only [List.mem_append, List.mem_cons] at hδ ⊢
      exact hδ.elim Or.inl fun h => h.elim (fun e => Or.inr (Or.inr (Or.inl e)))
        fun h => h.elim (fun e => Or.inr (Or.inl e)) (Or.inr ∘ Or.inr ∘ Or.inr)
  | s0LiftL hl _ ih =>
      intro ρ σ hLen hΓ
      refine ih ρ σ hLen fun γ hγ => ?_
      rcases List.mem_cons.mp hγ with rfl | hrest
      · exact (hl.sat_iff ρ σ).mp (hΓ _ List.mem_cons_self)
      · exact hΓ γ (List.mem_cons_of_mem _ hrest)
  | s0UnliftL hl _ ih =>
      intro ρ σ hLen hΓ
      refine ih ρ σ hLen fun γ hγ => ?_
      rcases List.mem_cons.mp hγ with rfl | hrest
      · exact (hl.sat_iff ρ σ).mpr (hΓ _ List.mem_cons_self)
      · exact hΓ γ (List.mem_cons_of_mem _ hrest)
  | s0LiftR hl _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact ⟨_, List.mem_cons_self, (hl.sat_iff ρ σ).mpr hsat⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hsat⟩
  | s0UnliftR hl _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact ⟨_, List.mem_cons_self, (hl.sat_iff ρ σ).mp hsat⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hsat⟩
  | negL φ _ ih =>
      intro ρ σ hLen hΓ
      have hneg : ¬ satSO ρ σ φ := hΓ (.neg φ) List.mem_cons_self
      obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hLen (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact False.elim (hneg hsat)
      · exact ⟨δ, hrest, hsat⟩
  | negR φ _ ih =>
      intro ρ σ hLen hΓ
      rcases satSO_em ρ σ φ with hφ | hnφ
      · obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hLen (fun γ hγ =>
          (List.mem_cons.mp hγ).elim (fun e => e ▸ hφ) (hΓ γ))
        exact ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩
      · exact ⟨.neg φ, List.mem_cons_self, hnφ⟩
  | andL φ ψ _ ih =>
      intro ρ σ hLen hΓ
      have hand : satSO ρ σ φ ∧ satSO ρ σ ψ := hΓ (.and φ ψ) List.mem_cons_self
      refine ih ρ σ hLen fun γ hγ => ?_
      rcases List.mem_cons.mp hγ with rfl | h1
      · exact hand.1
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hand.2
        · exact hΓ γ (List.mem_cons_of_mem _ h2)
  | andR φ ψ _ _ ih1 ih2 =>
      intro ρ σ hLen hΓ
      obtain ⟨δ₁, hδ₁, hsat₁⟩ := ih1 ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ₁ with hEq1 | h1
      · rw [hEq1] at hsat₁
        obtain ⟨δ₂, hδ₂, hsat₂⟩ := ih2 ρ σ hLen hΓ
        rcases List.mem_cons.mp hδ₂ with hEq2 | h2
        · rw [hEq2] at hsat₂
          exact ⟨.and φ ψ, List.mem_cons_self, ⟨hsat₁, hsat₂⟩⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ h2, hsat₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ h1, hsat₁⟩
  | orL φ ψ _ _ ih1 ih2 =>
      intro ρ σ hLen hΓ
      have hor : satSO ρ σ φ ∨ satSO ρ σ ψ := hΓ (.or φ ψ) List.mem_cons_self
      rcases hor with hφ | hψ
      · exact ih1 ρ σ hLen fun γ hγ =>
          (List.mem_cons.mp hγ).elim (fun e => e ▸ hφ) (fun h => hΓ γ (List.mem_cons_of_mem _ h))
      · exact ih2 ρ σ hLen fun γ hγ =>
          (List.mem_cons.mp hγ).elim (fun e => e ▸ hψ) (fun h => hΓ γ (List.mem_cons_of_mem _ h))
  | orR φ ψ _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with hEq1 | h1
      · rw [hEq1] at hsat
        exact ⟨.or φ ψ, List.mem_cons_self, Or.inl hsat⟩
      · rcases List.mem_cons.mp h1 with hEq2 | h2
        · rw [hEq2] at hsat
          exact ⟨.or φ ψ, List.mem_cons_self, Or.inr hsat⟩
        · exact ⟨δ, List.mem_cons_of_mem _ h2, hsat⟩
  | impL φ ψ _ _ ih1 ih2 =>
      intro ρ σ hLen hΓ
      have himp : satSO ρ σ φ → satSO ρ σ ψ := hΓ (.imp φ ψ) List.mem_cons_self
      obtain ⟨δ, hδ, hsat⟩ := ih1 ρ σ hLen (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
      rcases List.mem_cons.mp hδ with hEq | hrest
      · rw [hEq] at hsat
        exact ih2 ρ σ hLen fun γ hγ =>
          (List.mem_cons.mp hγ).elim (fun e => e ▸ himp hsat)
            (fun h => hΓ γ (List.mem_cons_of_mem _ h))
      · exact ⟨δ, hrest, hsat⟩
  | impR φ ψ _ ih =>
      intro ρ σ hLen hΓ
      rcases satSO_em ρ σ φ with hφ | hnφ
      · obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hLen (fun γ hγ =>
          (List.mem_cons.mp hγ).elim (fun e => e ▸ hφ) (hΓ γ))
        rcases List.mem_cons.mp hδ with hEq | hrest
        · rw [hEq] at hsat
          exact ⟨.imp φ ψ, List.mem_cons_self, fun _ => hsat⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hrest, hsat⟩
      · exact ⟨.imp φ ψ, List.mem_cons_self, fun h => False.elim (hnφ h)⟩
  | bAllL x b s φ _ ih =>
      intro ρ σ hLen hΓ
      have hlt : s.eval ρ σ < b.eval ρ σ := by
        have h := hΓ (.s0 (.lt s b)) List.mem_cons_self
        simpa [satSO, satSigmaB0] using h
      have hall : ∀ k, k < b.eval ρ σ → satSO (updateEnv ρ x k) σ φ :=
        hΓ (.bAll x b φ) (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ih ρ σ hLen fun γ hγ => ?_
      rcases List.mem_cons.mp hγ with rfl | hrest
      · exact (satSO_substNum x s φ ρ σ).mpr (hall (s.eval ρ σ) hlt)
      · exact hΓ γ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest))
  | @bAllR L Γ Δ x z b φ _ _ hfresh _ ih =>
      intro ρ σ hLen hΓ
      rcases satSO_em ρ σ (.bAll x b φ) with hall | hnot
      · exact ⟨.bAll x b φ, List.mem_cons_self, hall⟩
      · have hex : ∃ k, k < b.eval ρ σ ∧ ¬ satSO (updateEnv ρ x k) σ φ := by
          have hf : evalSOBool ρ σ (.bAll x b φ) = false := by
            cases hb : evalSOBool ρ σ (.bAll x b φ) with
            | false => rfl
            | true => exact False.elim (hnot ((evalSOBool_iff_satSO _ ρ σ).mp hb))
          simp only [evalSOBool, List.all_eq_false, List.mem_range] at hf
          obtain ⟨k, hk, hfk⟩ := hf
          refine ⟨k, hk, fun hsat => ?_⟩
          have ht := (evalSOBool_iff_satSO φ (updateEnv ρ x k) σ).mpr hsat
          rw [ht] at hfk
          exact hfk rfl
        obtain ⟨k, hk, hnk⟩ := hex
        have hLen' := satSOLenCtx_updateNum_fresh (v := k) hLen hfresh.1
        obtain ⟨δ, hδ, hsat⟩ := ih (updateEnv ρ z k) σ hLen' fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | hrest
          · dsimp only [satSO, satSigmaB0]
            rw [SecondOrderPSpaceExpArith.eval_update_fresh z k ρ σ b hfresh.2.1]
            simpa [NumTerm.eval, NumTerm.evalLen] using hk
          · exact (satSO_updateNum_fresh z k ρ σ γ (hfresh.2.2.2.1 γ hrest)).mpr (hΓ γ hrest)
        rcases List.mem_cons.mp hδ with rfl | hrest
        · exact False.elim (hnk ((satSO_update_fresh_subst x z k φ ρ σ hfresh.2.2.1).mp hsat))
        · exact ⟨δ, List.mem_cons_of_mem _ hrest,
            (satSO_updateNum_fresh z k ρ σ δ (hfresh.2.2.2.2 δ hrest)).mp hsat⟩
  | @bExL L Γ Δ x z b φ _ _ hfresh _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨k, hk, hsatk⟩ := hΓ (.bEx x b φ) List.mem_cons_self
      have hLen' := satSOLenCtx_updateNum_fresh (v := k) hLen hfresh.1
      obtain ⟨δ, hδ, hsat⟩ := ih (updateEnv ρ z k) σ hLen' fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · dsimp only [satSO, satSigmaB0]
          rw [SecondOrderPSpaceExpArith.eval_update_fresh z k ρ σ b hfresh.2.1]
          simpa [NumTerm.eval, NumTerm.evalLen] using hk
        · rcases List.mem_cons.mp h1 with rfl | hrest
          · exact (satSO_update_fresh_subst x z k φ ρ σ hfresh.2.2.1).mpr hsatk
          · exact (satSO_updateNum_fresh z k ρ σ γ (hfresh.2.2.2.1 γ hrest)).mpr
              (hΓ γ (List.mem_cons_of_mem _ hrest))
      exact ⟨δ, hδ, (satSO_updateNum_fresh z k ρ σ δ (hfresh.2.2.2.2 δ hδ)).mp hsat⟩
  | bExR x b s φ _ ih =>
      intro ρ σ hLen hΓ
      have hlt : s.eval ρ σ < b.eval ρ σ := by
        have h := hΓ (.s0 (.lt s b)) List.mem_cons_self
        simpa [satSO, satSigmaB0] using h
      obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hLen (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact ⟨.bEx x b φ, List.mem_cons_self, s.eval ρ σ, hlt,
          (satSO_substNum x s φ ρ σ).mp hsat⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hsat⟩
  | exStrR Y t φ F hlen _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with rfl | hrest
      · refine ⟨.exStr Y t φ, List.mem_cons_self, F.eval ρ σ, ?_, ?_⟩
        · rw [SigmaB0StrDef.eval_length, hlen]
        · exact (satSO_substStr Y F φ ρ σ).mp hsat
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hsat⟩
  | exStrRename Y Z t φ hL hZφ _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact ⟨.exStr Y t φ, List.mem_cons_self, σ Z, hLen (Z, t) hL,
          (satSO_renameStr Y Z φ ρ σ hZφ).mp hsat⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hsat⟩
  | @exStrL L Γ Δ Y Z t φ hZL hZt hZΓ hZΔ hZφ _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨w, hwlen, hsatw⟩ := hΓ (.exStr Y t φ) List.mem_cons_self
      let σ' := updateEnv σ Z w
      have hZb : Z = Y ∨ φ.hasBoundStrVar Z = false :=
        hZφ.imp id (SOFormula.hasBoundStrVar_false_of_hasStrVar_false φ)
      have hLen' : satSOLenCtx ρ σ' ((Z, t) :: L) := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · dsimp only [σ']
          rw [updateEnv_same, SecondOrderPSpaceExpArith.eval_updateStr_unused Z w ρ σ t hZt]
          exact hwlen
        · exact satSOLenCtx_updateStr_fresh (w := w) hLen hZL p hrest
      obtain ⟨δ, hδ, hsat⟩ := ih ρ σ' hLen' fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hrest
        · rw [satSO_renameStr Y Z φ ρ σ' hZb]
          dsimp only [σ']
          rw [updateEnv_same]
          rcases hZφ with rfl | hnoZ
          · rwa [SecondOrderPSpaceExpArith.updateEnv_idem]
          · by_cases hZY' : Z = Y
            · subst hZY'; rwa [SecondOrderPSpaceExpArith.updateEnv_idem]
            · rw [SecondOrderPSpaceExpArith.updateEnv_comm σ w w hZY']
              exact (satSO_updateStr_unused Z w φ ρ (updateEnv σ Y w)
                (SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ hnoZ)).mpr hsatw
        · exact (satSO_updateStr_unused Z w γ ρ σ (hZΓ γ hrest)).mpr
            (hΓ γ (List.mem_cons_of_mem _ hrest))
      exact ⟨δ, hδ, (satSO_updateStr_unused Z w δ ρ σ (hZΔ δ hδ)).mp hsat⟩
  | allStrL Y t φ F hlen _ ih =>
      intro ρ σ hLen hΓ
      have hall : ∀ w : Word, w.length = t.eval ρ σ → satSO ρ (updateEnv σ Y w) φ :=
        hΓ (.allStr Y t φ) List.mem_cons_self
      refine ih ρ σ hLen fun γ hγ => ?_
      rcases List.mem_cons.mp hγ with rfl | hrest
      · exact (satSO_substStr Y F φ ρ σ).mpr (hall (F.eval ρ σ) (by rw [SigmaB0StrDef.eval_length, hlen]))
      · exact hΓ γ (List.mem_cons_of_mem _ hrest)
  | allStrRename Y Z t φ hL hZφ _ ih =>
      intro ρ σ hLen hΓ
      have hall : ∀ w : Word, w.length = t.eval ρ σ → satSO ρ (updateEnv σ Y w) φ :=
        hΓ (.allStr Y t φ) List.mem_cons_self
      refine ih ρ σ hLen fun γ hγ => ?_
      rcases List.mem_cons.mp hγ with rfl | hrest
      · exact (satSO_renameStr Y Z φ ρ σ hZφ).mpr (hall (σ Z) (hLen (Z, t) hL))
      · exact hΓ γ (List.mem_cons_of_mem _ hrest)
  | @allStrR L Γ Δ Y Z t φ hZL hZt hZΓ hZΔ hZφ _ ih =>
      intro ρ σ hLen hΓ
      have hZb : Z = Y ∨ φ.hasBoundStrVar Z = false :=
        hZφ.imp id (SOFormula.hasBoundStrVar_false_of_hasStrVar_false φ)
      rcases satSO_em ρ σ (.allStr Y t φ) with hall | hnot
      · exact ⟨.allStr Y t φ, List.mem_cons_self, hall⟩
      · have hex : ∃ w : Word, w.length = t.eval ρ σ ∧ ¬ satSO ρ (updateEnv σ Y w) φ := by
          have hf : evalSOBool ρ σ (.allStr Y t φ) = false := by
            cases hb : evalSOBool ρ σ (.allStr Y t φ) with
            | false => rfl
            | true => exact False.elim (hnot ((evalSOBool_iff_satSO _ ρ σ).mp hb))
          simp only [evalSOBool, List.all_eq_false, mem_allWordsOfLen_iff] at hf
          obtain ⟨w, hw, hfw⟩ := hf
          refine ⟨w, hw, fun hsat => ?_⟩
          have ht := (evalSOBool_iff_satSO φ ρ (updateEnv σ Y w)).mpr hsat
          rw [ht] at hfw
          exact hfw rfl
        obtain ⟨w, hwlen, hnw⟩ := hex
        let σ' := updateEnv σ Z w
        have hLen' : satSOLenCtx ρ σ' ((Z, t) :: L) := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hrest
          · dsimp only [σ']
            rw [updateEnv_same, SecondOrderPSpaceExpArith.eval_updateStr_unused Z w ρ σ t hZt]
            exact hwlen
          · exact satSOLenCtx_updateStr_fresh (w := w) hLen hZL p hrest
        obtain ⟨δ, hδ, hsat⟩ := ih ρ σ' hLen' fun γ hγ =>
          (satSO_updateStr_unused Z w γ ρ σ (hZΓ γ hγ)).mpr (hΓ γ hγ)
        rcases List.mem_cons.mp hδ with rfl | hrest
        · rw [satSO_renameStr Y Z φ ρ σ' hZb] at hsat
          dsimp only [σ'] at hsat
          rw [updateEnv_same] at hsat
          rcases hZφ with rfl | hnoZ
          · rw [SecondOrderPSpaceExpArith.updateEnv_idem] at hsat
            exact False.elim (hnw hsat)
          · by_cases hZY : Z = Y
            · subst hZY
              rw [SecondOrderPSpaceExpArith.updateEnv_idem] at hsat
              exact False.elim (hnw hsat)
            · rw [SecondOrderPSpaceExpArith.updateEnv_comm σ w w hZY] at hsat
              exact False.elim (hnw ((satSO_updateStr_unused Z w φ ρ (updateEnv σ Y w)
                (SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ hnoZ)).mp hsat))
        · exact ⟨δ, List.mem_cons_of_mem _ hrest,
            (satSO_updateStr_unused Z w δ ρ σ (hZΔ δ hrest)).mp hsat⟩
  | comp Y t ψ x hx hYt hYψ =>
      intro ρ σ _ _
      let w : Word := (List.range (t.eval ρ σ)).map fun k => satSigmaB0 (updateEnv ρ x k) σ ψ
      refine ⟨_, List.mem_cons_self, w, by simp [w], ?_⟩
      dsimp only [satSO, satSigmaB0]
      rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Y w ρ σ t hYt, List.all_eq_true]
      intro k hk
      have hklt : k < t.eval ρ σ := List.mem_range.mp hk
      rw [satSigmaB0_iff]
      have hlu : satSigmaB0 (updateEnv ρ x k) (updateEnv σ Y w) (.mem (.var x) Y) =
          satSigmaB0 (updateEnv ρ x k) σ ψ := by
        dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, w, OracleCircuit.lookup]
        simp only [updateEnv_same]
        rw [List.getElem?_eq_getElem (by simpa [w, NumTerm.eval] using hklt), Option.getD_some,
          List.getElem_map, List.getElem_range]
      rw [hlu, satSigmaB0_updateStr_unused Y w σ ψ (updateEnv ρ x k) hYψ, beq_self_eq_true]
  | cut φ _ _ _ ih1 ih2 =>
      intro ρ σ hLen hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih1 ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact ih2 ρ σ hLen fun γ hγ =>
          (List.mem_cons.mp hγ).elim (fun e => e ▸ hsat) (hΓ γ)
      · exact ⟨δ, hrest, hsat⟩
  | @ind L Γ Δ x t φ _ _ _ hfresh _ _ ih0 ihs =>
      intro ρ σ hLen hΓ
      have hclaim : ∀ k : Nat, k ≤ t.eval ρ σ →
          satSO (updateEnv ρ x k) σ φ ∨ ∃ δ ∈ Δ, satSO ρ σ δ := by
        intro k
        induction k with
        | zero =>
            intro _
            obtain ⟨δ, hδ, hsat⟩ := ih0 ρ σ hLen hΓ
            rcases List.mem_cons.mp hδ with rfl | hrest
            · exact Or.inl ((satSO_substNum x .zero φ ρ σ).mp hsat)
            · exact Or.inr ⟨δ, hrest, hsat⟩
        | succ k ihk =>
            intro hkle
            rcases ihk (Nat.le_of_succ_le hkle) with hsatk | hΔ
            · have hLen' := satSOLenCtx_updateNum_fresh (v := k) hLen hfresh.1
              obtain ⟨δ, hδ, hsat⟩ := ihs (updateEnv ρ x k) σ hLen' fun γ hγ => by
                rcases List.mem_cons.mp hγ with rfl | h1
                · dsimp only [satSO, satSigmaB0]
                  rw [SecondOrderPSpaceExpArith.eval_update_fresh x k ρ σ t hfresh.2.1]
                  simpa [NumTerm.eval, NumTerm.evalLen] using hkle
                · rcases List.mem_cons.mp h1 with rfl | hrest
                  · exact hsatk
                  · exact (satSO_updateNum_fresh x k ρ σ γ (hfresh.2.2.1 γ hrest)).mpr (hΓ γ hrest)
              rcases List.mem_cons.mp hδ with rfl | hrest
              · rw [satSO_substNum] at hsat
                simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same,
                  SecondOrderPSpaceExpArith.updateEnv_idem] at hsat
                exact Or.inl hsat
              · exact Or.inr ⟨δ, hrest,
                  (satSO_updateNum_fresh x k ρ σ δ (hfresh.2.2.2 δ hrest)).mp hsat⟩
            · exact Or.inr hΔ
      rcases hclaim (t.eval ρ σ) (Nat.le_refl _) with hsatt | ⟨δ, hδ, hsat⟩
      · exact ⟨φ.substNum x t, List.mem_cons_self, (satSO_substNum x t φ ρ σ).mpr hsatt⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩

/-- Unconditional standard-model soundness of the union theory `V = ⋃_i V^i`. -/
theorem vFullProof_sound {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (π : VFullProof L Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word), satSOSequent ρ σ L Γ Δ :=
  viProof_sound π.derivation

/-- **Single-Step Hierarchy Monotonicity (`V^i ⊆ V^{i+1}`, `vi_embeds_in_v_succ`):**
Every `ViProof i` derivation embeds constructively into `ViProof (i + 1)`. -/
def vi_embeds_in_v_succ {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula} :
    ViProof i L Γ Δ → ViProof (i + 1) L Γ Δ
  | .ofV0 p => .ofV0 p
  | .ofV0Ext p => .ofV0Ext p
  | .ax φ => .ax φ
  | .lenAx X t hL => .lenAx X t hL
  | .weakLen p d => .weakLen p (vi_embeds_in_v_succ d)
  | .weakL φ d => .weakL φ (vi_embeds_in_v_succ d)
  | .weakR φ d => .weakR φ (vi_embeds_in_v_succ d)
  | .contrL φ d => .contrL φ (vi_embeds_in_v_succ d)
  | .contrR φ d => .contrR φ (vi_embeds_in_v_succ d)
  | .exchL φ ψ d => .exchL φ ψ (vi_embeds_in_v_succ d)
  | .exchR φ ψ d => .exchR φ ψ (vi_embeds_in_v_succ d)
  | .s0LiftL hl d => .s0LiftL hl (vi_embeds_in_v_succ d)
  | .s0UnliftL hl d => .s0UnliftL hl (vi_embeds_in_v_succ d)
  | .s0LiftR hl d => .s0LiftR hl (vi_embeds_in_v_succ d)
  | .s0UnliftR hl d => .s0UnliftR hl (vi_embeds_in_v_succ d)
  | .negL φ d => .negL φ (vi_embeds_in_v_succ d)
  | .negR φ d => .negR φ (vi_embeds_in_v_succ d)
  | .andL φ ψ d => .andL φ ψ (vi_embeds_in_v_succ d)
  | .andR φ ψ d₁ d₂ => .andR φ ψ (vi_embeds_in_v_succ d₁) (vi_embeds_in_v_succ d₂)
  | .orL φ ψ d₁ d₂ => .orL φ ψ (vi_embeds_in_v_succ d₁) (vi_embeds_in_v_succ d₂)
  | .orR φ ψ d => .orR φ ψ (vi_embeds_in_v_succ d)
  | .impL φ ψ d₁ d₂ => .impL φ ψ (vi_embeds_in_v_succ d₁) (vi_embeds_in_v_succ d₂)
  | .impR φ ψ d => .impR φ ψ (vi_embeds_in_v_succ d)
  | .bAllL x b s φ d => .bAllL x b s φ (vi_embeds_in_v_succ d)
  | .bAllR x z b φ hΓ hΔ hf d =>
      .bAllR x z b φ (allSigmaOrPiB_mono (by omega) hΓ) (allSigmaOrPiB_mono (by omega) hΔ)
        hf (vi_embeds_in_v_succ d)
  | .bExL x z b φ hΓ hΔ hf d =>
      .bExL x z b φ (allSigmaOrPiB_mono (by omega) hΓ) (allSigmaOrPiB_mono (by omega) hΔ)
        hf (vi_embeds_in_v_succ d)
  | .bExR x b s φ d => .bExR x b s φ (vi_embeds_in_v_succ d)
  | .exStrR Y t φ F hlen d => .exStrR Y t φ F hlen (vi_embeds_in_v_succ d)
  | .exStrRename Y Z t φ hL hZ d => .exStrRename Y Z t φ hL hZ (vi_embeds_in_v_succ d)
  | .exStrL Y Z t φ hZL hZt hZΓ hZΔ hZφ d =>
      .exStrL Y Z t φ hZL hZt hZΓ hZΔ hZφ (vi_embeds_in_v_succ d)
  | .allStrL Y t φ F hlen d => .allStrL Y t φ F hlen (vi_embeds_in_v_succ d)
  | .allStrRename Y Z t φ hL hZ d => .allStrRename Y Z t φ hL hZ (vi_embeds_in_v_succ d)
  | .allStrR Y Z t φ hZL hZt hZΓ hZΔ hZφ d =>
      .allStrR Y Z t φ hZL hZt hZΓ hZΔ hZφ (vi_embeds_in_v_succ d)
  | .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | .cut φ hcut d₁ d₂ =>
      .cut φ (isSigmaOrPiB_mono (by omega) hcut) (vi_embeds_in_v_succ d₁) (vi_embeds_in_v_succ d₂)
  | .ind x t φ hφ hΓ hΔ hf d₀ ds =>
      .ind x t φ ((isSigmaPiB_succ_step i φ).1 hφ)
        (allSigmaOrPiB_mono (by omega) hΓ) (allSigmaOrPiB_mono (by omega) hΔ)
        hf (vi_embeds_in_v_succ d₀) (vi_embeds_in_v_succ ds)

private def vi_embeds_in_v_add {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula} :
    ∀ (d : Nat), ViProof i L Γ Δ → ViProof (i + d) L Γ Δ
  | 0, π => π
  | d + 1, π => vi_embeds_in_v_succ (vi_embeds_in_v_add d π)

/-- **Arbitrary-Step Hierarchy Monotonicity (`V^i ⊆ V^j` for `i ≤ j`):**
Every `ViProof i` derivation embeds constructively into `ViProof j`. -/
def vi_embeds_in_v_mono {i j : Nat} (hij : i ≤ j) {L : List (Nat × NumTerm)}
    {Γ Δ : List SOFormula} (π : ViProof i L Γ Δ) : ViProof j L Γ Δ :=
  Nat.add_sub_of_le hij ▸ vi_embeds_in_v_add (j - i) π

/-- Embed any `V^i` derivation into the full union theory `V = ⋃_i V^i`. -/
def vi_embeds_in_vFull {i : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (π : ViProof i L Γ Δ) : VFullProof L Γ Δ :=
  ⟨i, π⟩

private theorem allSigmaOrPiB_map_s0 (i : Nat) (Γ : List SigmaB0Form) :
    AllSigmaOrPiB i (Γ.map .s0) = true := by
  induction Γ with
  | nil => rfl
  | cons φ rest ih =>
      simp only [List.map_cons, AllSigmaOrPiB, List.all_cons, IsSigmaOrPiB, isSigmaB_s0,
        Bool.true_or, Bool.true_and] at ih ⊢
      exact ih

private theorem allSigmaOrPiB_map_ofSigmaB1 {i : Nat} (hi : 1 ≤ i) (Δ : List SigmaB1Form) :
    AllSigmaOrPiB i (Δ.map SOFormula.ofSigmaB1) = true := by
  induction Δ with
  | nil => rfl
  | cons δ rest ih =>
      simp only [List.map_cons, AllSigmaOrPiB, List.all_cons, IsSigmaOrPiB, Bool.and_eq_true,
        Bool.or_eq_true] at ih ⊢
      exact ⟨Or.inl (isSigmaB_mono hi _ (isSigmaB_ofSigmaB1 δ)), ih⟩

private theorem hasStrVar_ofSigmaB1 (Z : Nat) :
    ∀ δ : SigmaB1Form, (SOFormula.ofSigmaB1 δ).hasStrVar Z = δ.hasStrVar Z
  | .s0 _ => rfl
  | .bExStr _ _ _ => by simp only [SOFormula.ofSigmaB1, SOFormula.hasStrVar, SigmaB1Form.hasStrVar,
      Bool.or_assoc]

private theorem maxNumVar_ofSigmaB1 :
    ∀ δ : SigmaB1Form, (SOFormula.ofSigmaB1 δ).maxNumVar = sigmaB1MaxNumVar δ
  | .s0 _ => rfl
  | .bExStr _ _ _ => rfl

private theorem numTerm_substNum_unused (x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, t.maxVar < x → t.substNum x s = t
  | .var y, h => by
      dsimp only [NumTerm.maxVar] at h
      have hne : y ≠ x := by omega
      simp [NumTerm.substNum, hne]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add t₁ t₂, h => by
      dsimp only [NumTerm.maxVar] at h
      dsimp only [NumTerm.substNum]
      rw [numTerm_substNum_unused x s t₁ (by omega), numTerm_substNum_unused x s t₂ (by omega)]
  | .mul t₁ t₂, h => by
      dsimp only [NumTerm.maxVar] at h
      dsimp only [NumTerm.substNum]
      rw [numTerm_substNum_unused x s t₁ (by omega), numTerm_substNum_unused x s t₂ (by omega)]

private theorem exStr_s0_substNum_eq (x Y : Nat) (lenTerm s : NumTerm) (φ : SigmaB0Form)
    (hlen : lenTerm.maxVar < x) (hsY : s.hasStrVar Y = false) :
    (SOFormula.exStr Y lenTerm (.s0 φ)).substNum x s =
      .exStr Y lenTerm (.s0 (φ.substNum x s)) := by
  dsimp only [SOFormula.substNum]
  simp only [hsY, Bool.false_eq_true, ↓reduceIte, numTerm_substNum_unused x s lenTerm hlen]

private def v0Calc_to_vi0 :
    ∀ {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form},
      V0CalcProof L Γ Δ → ViProof 0 L (Γ.map .s0) (Δ.map SOFormula.ofSigmaB1)
  | _, _, _, .ofV0 (Δ := Δ') p =>
      have hmap : (Δ'.map SigmaB1Form.s0).map SOFormula.ofSigmaB1 = Δ'.map SOFormula.s0 := by
        simp [List.map_map, Function.comp_def, SOFormula.ofSigmaB1]
      hmap ▸ .ofV0 p
  | _, _, _, .ofV0Ext (Δ := Δ') p =>
      have hmap : (Δ'.map SigmaB1Form.s0).map SOFormula.ofSigmaB1 = Δ'.map SOFormula.s0 := by
        simp [List.map_map, Function.comp_def, SOFormula.ofSigmaB1]
      hmap ▸ .ofV0Ext p
  | _, _, _, .lenAx X t hL => .lenAx X t hL
  | _, _, _, .weakLen p d => .weakLen p (v0Calc_to_vi0 d)
  | _, _, _, .weakL φ d => .weakL (.s0 φ) (v0Calc_to_vi0 d)
  | _, _, _, .weakR δ d => .weakR (SOFormula.ofSigmaB1 δ) (v0Calc_to_vi0 d)
  | _, _, _, .contrL φ d => .contrL (.s0 φ) (v0Calc_to_vi0 d)
  | _, _, _, .contrR δ d => .contrR (SOFormula.ofSigmaB1 δ) (v0Calc_to_vi0 d)
  | _, _, _, .exchL (Γ₁ := Γ₁) (Γ₂ := Γ₂) φ ψ d => by
      simpa only [List.map_append, List.map_cons] using
        ViProof.exchL (.s0 φ) (.s0 ψ)
          (by simpa only [List.map_append, List.map_cons] using v0Calc_to_vi0 d)
  | _, _, _, .exchR (Δ₁ := Δ₁) (Δ₂ := Δ₂) δ₁ δ₂ d => by
      simpa only [List.map_append, List.map_cons] using
        ViProof.exchR (SOFormula.ofSigmaB1 δ₁) (SOFormula.ofSigmaB1 δ₂)
          (by simpa only [List.map_append, List.map_cons] using v0Calc_to_vi0 d)
  | _, _, _, .exStrR Y t φ F hlen d => .exStrR Y t (.s0 φ) F hlen (v0Calc_to_vi0 d)
  | _, _, _, .exStrRename Y Z t φ hL d => .exStrRename Y Z t (.s0 φ) hL (Or.inr rfl) (v0Calc_to_vi0 d)
  | _, _, _, .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | _, _, _, .cutSigmaB0 φ d₁ d₂ => .cut (.s0 φ) rfl (v0Calc_to_vi0 d₁) (v0Calc_to_vi0 d₂)
  | _, _, _, .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ d₁ d₂ =>
      .cut (.exStr Y t (.s0 φ)) rfl (v0Calc_to_vi0 d₁)
        (.exStrL Y Z t (.s0 φ) hZL hZt
          (fun γ hγ => by
            rcases List.mem_map.mp hγ with ⟨γ₀, hγ₀, rfl⟩
            exact hZΓ γ₀ hγ₀)
          (fun δ hδ => by
            rcases List.mem_map.mp hδ with ⟨δ₀, hδ₀, rfl⟩
            exact SOFormula.hasFreeStrVar_false_of_hasStrVar_false _
              (by rw [hasStrVar_ofSigmaB1]; exact hZΔ δ₀ hδ₀))
          hZφ (v0Calc_to_vi0 d₂))
  | _, _, _, .numOnesAx hT .. => by cases hT
  | _, _, _, .bfvAx hT .. => by cases hT
  | _, _, _, .indSigmaB1 hT .. => by cases hT

/-- **Embedding `V⁰` (`V0CalcProof`) into `V^i` for every `i : Nat` (`v0_embeds_in_vi`):**
Every `SecondOrderProof .v0` derivation embeds constructively into `ViProof i`. -/
def v0_embeds_in_vi (i : Nat) {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form}
    {Δ : List SigmaB1Form} (π : V0CalcProof L Γ Δ) :
    ViProof i L (Γ.map .s0) (Δ.map SOFormula.ofSigmaB1) :=
  vi_embeds_in_v_mono (Nat.zero_le i) (v0Calc_to_vi0 π)

/-- **Embedding `V¹` (`SecondOrderBoundedArith.V1Proof`) into `ViProof 1` (`v1_embeds_in_v1_calc`):**
Every `SecondOrderProof .v1` derivation (including `Σ^B_1`-induction) embeds constructively into
`ViProof 1`. -/
def v1_embeds_in_v1_calc :
    ∀ {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form},
      SecondOrderBoundedArith.V1Proof L Γ Δ →
      ViProof 1 L (Γ.map .s0) (Δ.map SOFormula.ofSigmaB1)
  | _, _, _, .ofV0 (Δ := Δ') p =>
      have hmap : (Δ'.map SigmaB1Form.s0).map SOFormula.ofSigmaB1 = Δ'.map SOFormula.s0 := by
        simp [List.map_map, Function.comp_def, SOFormula.ofSigmaB1]
      hmap ▸ .ofV0 p
  | _, _, _, .ofV0Ext (Δ := Δ') p =>
      have hmap : (Δ'.map SigmaB1Form.s0).map SOFormula.ofSigmaB1 = Δ'.map SOFormula.s0 := by
        simp [List.map_map, Function.comp_def, SOFormula.ofSigmaB1]
      hmap ▸ .ofV0Ext p
  | _, _, _, .lenAx X t hL => .lenAx X t hL
  | _, _, _, .weakLen p d => .weakLen p (v1_embeds_in_v1_calc d)
  | _, _, _, .weakL φ d => .weakL (.s0 φ) (v1_embeds_in_v1_calc d)
  | _, _, _, .weakR δ d => .weakR (SOFormula.ofSigmaB1 δ) (v1_embeds_in_v1_calc d)
  | _, _, _, .contrL φ d => .contrL (.s0 φ) (v1_embeds_in_v1_calc d)
  | _, _, _, .contrR δ d => .contrR (SOFormula.ofSigmaB1 δ) (v1_embeds_in_v1_calc d)
  | _, _, _, .exchL (Γ₁ := Γ₁) (Γ₂ := Γ₂) φ ψ d => by
      simpa only [List.map_append, List.map_cons] using
        ViProof.exchL (.s0 φ) (.s0 ψ)
          (by simpa only [List.map_append, List.map_cons] using v1_embeds_in_v1_calc d)
  | _, _, _, .exchR (Δ₁ := Δ₁) (Δ₂ := Δ₂) δ₁ δ₂ d => by
      simpa only [List.map_append, List.map_cons] using
        ViProof.exchR (SOFormula.ofSigmaB1 δ₁) (SOFormula.ofSigmaB1 δ₂)
          (by simpa only [List.map_append, List.map_cons] using v1_embeds_in_v1_calc d)
  | _, _, _, .exStrR Y t φ F hlen d => .exStrR Y t (.s0 φ) F hlen (v1_embeds_in_v1_calc d)
  | _, _, _, .exStrRename Y Z t φ hL d =>
      .exStrRename Y Z t (.s0 φ) hL (Or.inr rfl) (v1_embeds_in_v1_calc d)
  | _, _, _, .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | _, _, _, .cutSigmaB0 φ d₁ d₂ =>
      .cut (.s0 φ) rfl (v1_embeds_in_v1_calc d₁) (v1_embeds_in_v1_calc d₂)
  | _, _, _, .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ d₁ d₂ =>
      .cut (.exStr Y t (.s0 φ)) rfl (v1_embeds_in_v1_calc d₁)
        (.exStrL Y Z t (.s0 φ) hZL hZt
          (fun γ hγ => by
            rcases List.mem_map.mp hγ with ⟨γ₀, hγ₀, rfl⟩
            exact hZΓ γ₀ hγ₀)
          (fun δ hδ => by
            rcases List.mem_map.mp hδ with ⟨δ₀, hδ₀, rfl⟩
            exact SOFormula.hasFreeStrVar_false_of_hasStrVar_false _
              (by rw [hasStrVar_ofSigmaB1]; exact hZΔ δ₀ hδ₀))
          hZφ (v1_embeds_in_v1_calc d₂))
  | _, _, _, .numOnesAx hT .. => by cases hT
  | _, _, _, .bfvAx hT .. => by cases hT
  | _, _, _, .indSigmaB1 (L := L') (Γ := Γ') (Δ := Δ') _ x boundTerm lenTerm Y Z φ
      hxL hxΓ hxΔ hxb hxlen hZL hZb hZlen hZΓ hZΔ hZφ hYb d₀ ds => by
      have h0eq : (SOFormula.exStr Y lenTerm (.s0 φ)).substNum x .zero =
          .exStr Y lenTerm (.s0 (φ.substNum x .zero)) :=
        exStr_s0_substNum_eq x Y lenTerm .zero φ hxlen rfl
      have h1eq : (SOFormula.exStr Y lenTerm (.s0 φ)).substNum x (.add (.var x) .one) =
          .exStr Y lenTerm (.s0 (φ.substNum x (.add (.var x) .one))) :=
        exStr_s0_substNum_eq x Y lenTerm (.add (.var x) .one) φ hxlen rfl
      have hbeq : (SOFormula.exStr Y lenTerm (.s0 φ)).substNum x boundTerm =
          .exStr Y lenTerm (.s0 (φ.substNum x boundTerm)) :=
        exStr_s0_substNum_eq x Y lenTerm boundTerm φ hxlen hYb
      have hstep : ViProof 1 L'
          (.s0 (.lt (.var x) boundTerm) :: .exStr Y lenTerm (.s0 φ) :: Γ'.map .s0)
          ((SOFormula.exStr Y lenTerm (.s0 φ)).substNum x (.add (.var x) .one) ::
            Δ'.map SOFormula.ofSigmaB1) := by
        rw [h1eq]
        refine .exchL (Γ₁ := []) (.exStr Y lenTerm (.s0 φ)) (.s0 (.lt (.var x) boundTerm)) ?_
        refine .exStrL Y Z lenTerm (.s0 φ) hZL hZlen
          (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hrest
            · simpa only [SOFormula.hasFreeStrVar, SigmaB0Form.hasStrVar, NumTerm.hasStrVar,
                Bool.false_or] using hZb
            · rcases List.mem_map.mp hrest with ⟨γ₀, hγ₀, rfl⟩
              exact hZΓ γ₀ hγ₀)
          (fun δ hδ => by
            rcases List.mem_cons.mp hδ with rfl | hrest
            · dsimp only [SOFormula.hasFreeStrVar]
              rw [hZlen, Bool.false_or]
              by_cases hYZ : Y = Z
              · simp [hYZ]
              · simp only [hYZ, ↓reduceIte]
                rcases hZφ with rfl | hnoZ
                · exact absurd rfl hYZ
                · exact sigmaB0_hasStrVar_substNum Z x (.add (.var x) .one) rfl φ hnoZ
            · rcases List.mem_map.mp hrest with ⟨δ₀, hδ₀, rfl⟩
              exact SOFormula.hasFreeStrVar_false_of_hasStrVar_false _
                (by rw [hasStrVar_ofSigmaB1]; exact hZΔ δ₀ hδ₀))
          hZφ ?_
        exact .exchL (Γ₁ := []) (.s0 (.lt (.var x) boundTerm)) (.s0 (sigmaB0RenameStr Y Z φ))
          (v1_embeds_in_v1_calc ds)
      change ViProof 1 L' (Γ'.map .s0)
        (.exStr Y lenTerm (.s0 (φ.substNum x boundTerm)) :: Δ'.map SOFormula.ofSigmaB1)
      rw [← hbeq]
      exact .ind x boundTerm (.exStr Y lenTerm (.s0 φ)) rfl
        (allSigmaOrPiB_map_s0 1 Γ')
        (allSigmaOrPiB_map_ofSigmaB1 (Nat.le_refl 1) Δ')
        ⟨hxL, hxb,
          fun γ hγ => by
            rcases List.mem_map.mp hγ with ⟨γ₀, hγ₀, rfl⟩
            exact hxΓ γ₀ hγ₀,
          fun δ hδ => by
            rcases List.mem_map.mp hδ with ⟨δ₀, hδ₀, rfl⟩
            rw [maxNumVar_ofSigmaB1]; exact hxΔ δ₀ hδ₀⟩
        (h0eq ▸ v1_embeds_in_v1_calc d₀) hstep

/-- **Embedding `V^i` into Buss's `U¹₂` (`vi_embeds_in_u12`):**
Every `V^i`-provable `Σ^B_0` sequent `Γ ⊢ φ` holds in `SecondOrderPSpaceExpArith.U12Proof` (and
hence in `V¹₂`). -/
def vi_embeds_in_u12 {i : Nat} {Γ : List SigmaB0Form} {φ : SigmaB0Form}
    (π : ViProof i [] (Γ.map .s0) [.s0 φ]) :
    SecondOrderPSpaceExpArith.U12Proof Γ [.s0 φ] :=
  .ax φ [] fun ρ σ hΓ => by
    obtain ⟨δ, hδ, hsat⟩ := viProof_sound π ρ σ (fun _ h => absurd h List.not_mem_nil)
      (fun γ hγ => by
        rcases List.mem_map.mp hγ with ⟨γ₀, hγ₀, rfl⟩
        exact hΓ γ₀ hγ₀)
    rcases List.mem_singleton.mp hδ with rfl
    exact hsat

/-- **Embedding the full union `V = ⋃_i V^i` into `U¹₂` (`vFull_embeds_in_u12`):**
Every `V`-provable `Σ^B_0` sequent embeds into `U¹₂` and `V¹₂`. -/
def vFull_embeds_in_u12 {Γ : List SigmaB0Form} {φ : SigmaB0Form}
    (π : VFullProof [] (Γ.map .s0) [.s0 φ]) :
    SecondOrderPSpaceExpArith.U12Proof Γ [.s0 φ] :=
  vi_embeds_in_u12 π.derivation

/-- **Unified Second-Order Bounded Arithmetic Inclusion Chain (`second_order_hierarchy_chain`):**
Packages standard-model soundness and constructive inclusions across the full Cook–Nguyen / Buss
second-order hierarchy `V⁰ ⊆ V¹ ⊆ V² ⊆ ⋯ ⊆ V^i ⊆ V^{i+1} ⊆ V ⊆ U¹₂ ⊆ V¹₂`. -/
theorem second_order_hierarchy_chain :
    (∀ {i L Γ Δ}, ViProof i L Γ Δ → ∀ ρ σ, satSOSequent ρ σ L Γ Δ) ∧
    (∀ {L Γ Δ}, VFullProof L Γ Δ → ∀ ρ σ, satSOSequent ρ σ L Γ Δ) ∧
    (∀ {i L Γ Δ}, V0CalcProof L Γ Δ →
      Nonempty (ViProof i L (Γ.map .s0) (Δ.map SOFormula.ofSigmaB1))) ∧
    (∀ {L Γ Δ}, SecondOrderBoundedArith.V1Proof L Γ Δ →
      Nonempty (ViProof 1 L (Γ.map .s0) (Δ.map SOFormula.ofSigmaB1))) ∧
    (∀ {i j L Γ Δ}, i ≤ j → ViProof i L Γ Δ → Nonempty (ViProof j L Γ Δ)) ∧
    (∀ {i L Γ Δ}, ViProof i L Γ Δ → Nonempty (VFullProof L Γ Δ)) ∧
    (∀ {Γ : List SigmaB0Form} {φ : SigmaB0Form},
      VFullProof [] (Γ.map .s0) [.s0 φ] →
      Nonempty (SecondOrderPSpaceExpArith.U12Proof Γ [.s0 φ])) ∧
    (∀ {Γ : List SigmaB0Form} {Δ : List SecondOrderPSpaceExpArith.Sig11},
      SecondOrderPSpaceExpArith.U12Proof Γ Δ →
      Nonempty (SecondOrderPSpaceExpArith.V12Proof Γ Δ)) :=
  ⟨fun π => viProof_sound π,
   fun π => vFullProof_sound π,
   fun π => ⟨v0_embeds_in_vi _ π⟩,
   fun π => ⟨v1_embeds_in_v1_calc π⟩,
   fun hij π => ⟨vi_embeds_in_v_mono hij π⟩,
   fun π => ⟨vi_embeds_in_vFull π⟩,
   fun π => ⟨vFull_embeds_in_u12 π⟩,
   fun π => ⟨SecondOrderPSpaceExpArith.u12_to_v12 π⟩⟩

end PNP.SecondOrderPHHierarchy

