/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ExtendedAndSubstitutionFregeEquiv
import PNP.FregeTreeAndDepthCore

/-!
# Renaming Frege (`rF`), Tree-Like Renaming/Substitution Frege (`trF`, `tSF`), and Serial Frege Core

Constructive, choice-free (`[propext, Quot.sound]`) foundation for Samuel R. Buss's structural
proof-length framework (*Some Remarks on Lengths of Propositional Proofs*, Arch. Math. Logic
34(6):377–394, 1995), bridging directly to `PNP.ExtendedAndSubstitutionFregeEquiv` (`PForm`,
`FDeriv`, `GenFregeDeriv`, `PEFDeriv`, `SFDeriv`, `SF01Deriv`) and `PNP.FregeTreeAndDepthCore`
(`BForm`, `TreeFregeProof`, `DAGFregeProof`, `dagToTreeFrege`).

## Main Components

1. **Literal & Variable Renaming Algebra (`Section 1`):**
   - `LitTarget` (`var`, `negVar`, `bot`, `top`) and `LitRenaming := Nat → LitTarget`, distinguishing
     pure variable renamings (`IsPureVar`), pure literal renamings (`IsPureLit`, without constants),
     and literal-or-constant renamings.
   - Exact formula depth (`PForm.formDepth`), single-step renaming size/depth bounds
     (`formSize_subst_litRenaming_le`, `formSize_subst_pureVar_eq`, `formDepth_subst_litRenaming_le`),
     and the sharp additive iterated-renaming bound (`formSize_comp_litRenaming_le`: each nested
     literal renaming increases maximum substituted formula size by at most `+2`, never `3×`).
2. **DAG Renaming Frege (`RFDeriv`, `RFBuilder`) & Soundness (`Section 2`):**
   - Line-based DAG Frege augmented with simultaneous literal/variable renaming (`RFStep`, `RFDeriv`),
     tracking `proofLines`, `proofSize`, `renameCount`, and purity (`RFDeriv.IsPureLit`).
   - Choice-free soundness (`rfDeriv_sound`), zero-overhead embeddings `rfToSF` (`rF ≤_p SF`) and
     `sf01ToRF` (`SF₀₁ ≤_p rF`), and the incremental builder `RFBuilder`.
3. **Tree-Like Renaming Frege (`TRFDeriv`) & Tree-Like Substitution Frege (`TSFDeriv`) (`Section 3`):**
   - Inductive tree-like derivations `TRFDeriv` and `TSFDeriv` with exact `treeLines`, `treeSize`,
     `treeDepth`, `renameDepth`/`substDepth`, and `renameCount`/`substCount` measures.
   - Choice-free soundness (`trfDeriv_sound`, `tsfDeriv_sound`) and exact linear tree-to-DAG
     flattening embeddings (`trfToRF`, `trfToTSF`, `tsfToSF`).
4. **Serial / Single-Branch Frege (`SerialFregeProof`) & `PForm`–`BForm` Bridge (`Section 4`):**
   - Right-linear single-spine Frege proofs `SerialFregeProof` over `BForm` with `spineLen`,
     `maxStepSize`, exact `toTree` embedding, and choice-free soundness (`serialFrege_sound`).
   - Exact `pformToBForm` / `bformToPForm` round-trip (`bformToPForm_pformToBForm`), linear compilers
     `dagPFormToDAGBForm` and `treeBFormToFDeriv`, and the direct cubic DAG-to-tree compiler
     `dagPFormToFDeriv` on `PForm` via `PNP.FregeTreeAndDepth.dagToTreeFrege`.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RenamingAndTreeSubstitutionFregeCore

open PNP.ExtendedAndSubstitutionFrege
open PNP.FregeTreeAndDepth

/-! ## Section 1: Formula Depth and Literal / Variable Renaming Algebra -/

/-- Connective nesting depth of a `PForm` (`0` on variables and `⊥`). -/
def pformDepth : PForm → Nat
  | .var _ => 0
  | .bot => 0
  | .imp φ ψ => max (pformDepth φ) (pformDepth ψ) + 1

/-- Connective depth is strictly smaller than syntactic AST size. -/
theorem pformDepth_lt_formSize : ∀ φ : PForm, pformDepth φ < φ.formSize
  | .var _ => Nat.zero_lt_one
  | .bot => Nat.zero_lt_one
  | .imp φ ψ => by
      have h1 := pformDepth_lt_formSize φ
      have h2 := pformDepth_lt_formSize ψ
      simp only [pformDepth, PForm.formSize]
      omega

/-- Formula depth of `neg φ` is `pformDepth φ + 1`. -/
@[simp] theorem pformDepth_neg (φ : PForm) : pformDepth φ.neg = pformDepth φ + 1 := by
  simp [PForm.neg, pformDepth]

/-- Formula depth of `top` is `1`. -/
@[simp] theorem pformDepth_top : pformDepth PForm.top = 1 := rfl

/-- Depth bound under arbitrary simultaneous substitution `σ`. -/
theorem pformDepth_subst_le (σ : Nat → PForm) (D : Nat)
    (hσ : ∀ v, pformDepth (σ v) ≤ D) : ∀ φ : PForm,
    pformDepth (φ.subst σ) ≤ pformDepth φ + D
  | .var v => by simpa [PForm.subst, pformDepth] using hσ v
  | .bot => Nat.zero_le _
  | .imp φ ψ => by
      have h1 := pformDepth_subst_le σ D hσ φ
      have h2 := pformDepth_subst_le σ D hσ ψ
      simp only [PForm.subst, pformDepth]
      omega

/-- Size bound under arbitrary simultaneous substitution `σ` with `∀ v, (σ v).formSize ≤ M` (`1 ≤ M`). -/
theorem pformSize_subst_le_mul (σ : Nat → PForm) (M : Nat) (hM : 1 ≤ M)
    (hσ : ∀ v, (σ v).formSize ≤ M) : ∀ φ : PForm,
    (φ.subst σ).formSize ≤ φ.formSize * M
  | .var v => by simpa [PForm.subst, PForm.formSize] using hσ v
  | .bot => by simpa [PForm.subst, PForm.formSize] using hM
  | .imp φ ψ => by
      have h1 := pformSize_subst_le_mul σ M hM hσ φ
      have h2 := pformSize_subst_le_mul σ M hM hσ ψ
      simp only [PForm.subst, PForm.formSize, Nat.add_mul, Nat.one_mul]
      omega

/-- Target of a single variable under Buss's propositional renaming rule: a variable, a negated
variable, or a Boolean constant (`⊥` / `⊤`). -/
inductive LitTarget where
  | var (v : Nat)
  | negVar (v : Nat)
  | bot
  | top
  deriving DecidableEq, Repr, Inhabited

namespace LitTarget

/-- Translate a `LitTarget` to its `PForm` representation. -/
def toPForm : LitTarget → PForm
  | .var v => PForm.var v
  | .negVar v => (PForm.var v).neg
  | .bot => PForm.bot
  | .top => PForm.top

/-- True iff the target is a pure literal (`var v` or `negVar v`, without constants `⊥`/`⊤`). -/
def isPureLit : LitTarget → Bool
  | .var _ => true
  | .negVar _ => true
  | .bot => false
  | .top => false

/-- True iff the target is a pure positive variable (`var v`). -/
def isPureVar : LitTarget → Bool
  | .var _ => true
  | _ => false

/-- Every `LitTarget` has `PForm` syntactic size at most `3`. -/
theorem formSize_toPForm_le (t : LitTarget) : t.toPForm.formSize ≤ 3 := by
  cases t <;> simp [toPForm, PForm.formSize, PForm.neg, PForm.top]

/-- Every `LitTarget` has `PForm` connective depth at most `1`. -/
theorem formDepth_toPForm_le (t : LitTarget) : pformDepth t.toPForm ≤ 1 := by
  cases t <;> simp [toPForm, pformDepth, PForm.neg, PForm.top]

/-- A pure variable target has exact `formSize = 1`. -/
theorem formSize_toPForm_pureVar {t : LitTarget} (h : t.isPureVar = true) :
    t.toPForm.formSize = 1 := by
  cases t with
  | var _ => rfl
  | negVar _ | bot | top => cases h

/-- A pure variable target has exact `formDepth = 0`. -/
theorem formDepth_toPForm_pureVar {t : LitTarget} (h : t.isPureVar = true) :
    pformDepth t.toPForm = 0 := by
  cases t with
  | var _ => rfl
  | negVar _ | bot | top => cases h

end LitTarget

/-- Simultaneous variable/literal renaming map `Nat → LitTarget`. -/
abbrev LitRenaming := Nat → LitTarget

namespace LitRenaming

/-- Underlying `PForm` substitution induced by a `LitRenaming`. -/
def toSubst (ρ : LitRenaming) : Nat → PForm :=
  fun v => (ρ v).toPForm

/-- Predicate asserting that `ρ` maps every variable strictly to a literal (`var` or `negVar`),
never to a truth constant `⊥` or `⊤`. -/
def IsPureLit (ρ : LitRenaming) : Prop :=
  ∀ v, (ρ v).isPureLit = true

/-- Predicate asserting that `ρ` maps every variable strictly to a variable (`var`). -/
def IsPureVar (ρ : LitRenaming) : Prop :=
  ∀ v, (ρ v).isPureVar = true

/-- Every pure variable renaming is also a pure literal renaming. -/
theorem IsPureVar.isPureLit {ρ : LitRenaming} (h : ρ.IsPureVar) : ρ.IsPureLit := by
  intro v
  have hv := h v
  cases hrv : ρ v with
  | var _ => rfl
  | negVar _ | bot | top => rw [hrv] at hv; cases hv

/-- Single-variable renaming `u ↦ var w` (fixing all other variables). -/
def singleVar (u w : Nat) : LitRenaming :=
  fun v => if v = u then .var w else .var v

/-- Single-variable negated renaming `u ↦ ¬(var w)` (fixing all other variables). -/
def singleNegVar (u w : Nat) : LitRenaming :=
  fun v => if v = u then .negVar w else .var v

/-- Single-variable constant substitution `u ↦ ⊤/⊥` (fixing all other variables). -/
def singleConst (u : Nat) (b : Bool) : LitRenaming :=
  fun v => if v = u then (if b then .top else .bot) else .var v

/-- `singleVar u w` is a pure variable renaming. -/
theorem singleVar_isPureVar (u w : Nat) : (singleVar u w).IsPureVar := by
  intro v; dsimp only [singleVar]; split <;> rfl

/-- `singleVar u w` is a pure literal renaming. -/
theorem singleVar_isPureLit (u w : Nat) : (singleVar u w).IsPureLit :=
  (singleVar_isPureVar u w).isPureLit

/-- `singleNegVar u w` is a pure literal renaming (uses no constants `⊥`/`⊤`). -/
theorem singleNegVar_isPureLit (u w : Nat) : (singleNegVar u w).IsPureLit := by
  intro v; dsimp only [singleNegVar]; split <;> rfl

/-- Evaluation of `(singleVar u w).toSubst`. -/
theorem singleVar_toSubst (u w v : Nat) :
    (singleVar u w).toSubst v = if v = u then PForm.var w else PForm.var v := by
  dsimp only [toSubst, singleVar]; split <;> rfl

/-- Evaluation of `(singleNegVar u w).toSubst`. -/
theorem singleNegVar_toSubst (u w v : Nat) :
    (singleNegVar u w).toSubst v = if v = u then (PForm.var w).neg else PForm.var v := by
  dsimp only [toSubst, singleNegVar]; split <;> rfl

/-- Evaluation of `(singleConst u b).toSubst`. -/
theorem singleConst_toSubst (u : Nat) (b : Bool) (v : Nat) :
    (singleConst u b).toSubst v =
      if v = u then (if b then PForm.top else PForm.bot) else PForm.var v := by
  dsimp only [toSubst, singleConst]
  split
  · cases b <;> rfl
  · rfl

end LitRenaming

/-- Applying a single `LitRenaming` increases `formSize` by at most a factor of `3`. -/
theorem formSize_subst_litRenaming_le (ρ : LitRenaming) (φ : PForm) :
    (φ.subst ρ.toSubst).formSize ≤ 3 * φ.formSize := by
  have h := pformSize_subst_le_mul ρ.toSubst 3 (by omega)
    (fun v => (ρ v).formSize_toPForm_le) φ
  rw [Nat.mul_comm] at h
  exact h

/-- Applying a pure variable renaming preserves `formSize` identically. -/
theorem formSize_subst_pureVar_eq (ρ : LitRenaming) (hρ : ρ.IsPureVar) : ∀ φ : PForm,
    (φ.subst ρ.toSubst).formSize = φ.formSize
  | .var v => (ρ v).formSize_toPForm_pureVar (hρ v)
  | .bot => rfl
  | .imp φ ψ => by
      simp only [PForm.subst, PForm.formSize,
        formSize_subst_pureVar_eq ρ hρ φ, formSize_subst_pureVar_eq ρ hρ ψ]

/-- Applying a single `LitRenaming` increases `pformDepth` by at most `1`. -/
theorem formDepth_subst_litRenaming_le (ρ : LitRenaming) (φ : PForm) :
    pformDepth (φ.subst ρ.toSubst) ≤ pformDepth φ + 1 :=
  pformDepth_subst_le ρ.toSubst 1 (fun v => (ρ v).formDepth_toPForm_le) φ

/-- Applying a pure variable renaming preserves `pformDepth` identically. -/
theorem formDepth_subst_pureVar_eq (ρ : LitRenaming) (hρ : ρ.IsPureVar) : ∀ φ : PForm,
    pformDepth (φ.subst ρ.toSubst) = pformDepth φ
  | .var v => (ρ v).formDepth_toPForm_pureVar (hρ v)
  | .bot => rfl
  | .imp φ ψ => by
      simp only [PForm.subst, pformDepth,
        formDepth_subst_pureVar_eq ρ hρ φ, formDepth_subst_pureVar_eq ρ hρ ψ]

/-- **Sharp Additive Iterated-Renaming Bound:**
Composing a substitution `σ` (with `∀ v, (σ v).formSize ≤ M` and `1 ≤ M`) after any `LitRenaming ρ`
increases the maximum image size by **at most `+2`** (not `3×`!), because a literal target wraps at
most one negation around a single variable occurrence. -/
theorem formSize_comp_litRenaming_le (ρ : LitRenaming) (σ : Nat → PForm) (M : Nat)
    (hM : 1 ≤ M) (hσ : ∀ v, (σ v).formSize ≤ M) (v : Nat) :
    ((ρ.toSubst v).subst σ).formSize ≤ M + 2 := by
  dsimp only [LitRenaming.toSubst]
  cases h : ρ v with
  | var w =>
      have hw := hσ w
      simp only [LitTarget.toPForm, PForm.subst]; omega
  | negVar w =>
      have hw := hσ w
      simp only [LitTarget.toPForm, PForm.neg, PForm.subst, PForm.formSize]; omega
  | bot =>
      simp only [LitTarget.toPForm, PForm.subst, PForm.formSize]; omega
  | top =>
      simp only [LitTarget.toPForm, PForm.top, PForm.subst, PForm.formSize]; omega

/-- Composing a substitution `σ` after a pure variable renaming preserves the exact size bound `M`. -/
theorem formSize_comp_pureVar_le (ρ : LitRenaming) (hρ : ρ.IsPureVar) (σ : Nat → PForm) (M : Nat)
    (hσ : ∀ v, (σ v).formSize ≤ M) (v : Nat) :
    ((ρ.toSubst v).subst σ).formSize ≤ M := by
  have hv := hρ v
  dsimp only [LitRenaming.toSubst]
  cases h : ρ v with
  | var w => simpa [LitTarget.toPForm, PForm.subst] using hσ w
  | negVar _ | bot | top => rw [h] at hv; cases hv

/-! ## Section 2: DAG Renaming Frege (`RFDeriv`) and Incremental Builder (`RFBuilder`) -/

/-- Single inference step in closed **Renaming Frege (`rF`)**: Hilbert axioms (`K`, `S`, `DN`),
Modus Ponens, or simultaneous variable/literal renaming. -/
inductive RFStep where
  | axK (φ ψ : PForm)
  | axS (φ ψ χ : PForm)
  | axDN (φ : PForm)
  | mp (i j : Nat)
  | rename (i : Nat) (ρ : LitRenaming)

/-- Embed an `RFStep` directly into `SFStep` with zero structural overhead. -/
def RFStep.toSFStep : RFStep → SFStep
  | .axK φ ψ => .axK φ ψ
  | .axS φ ψ χ => .axS φ ψ χ
  | .axDN φ => .axDN φ
  | .mp i j => .mp i j
  | .rename i ρ => .subst i ρ.toSubst

/-- Predicate asserting that an `RFStep` uses only pure literal renamings (`var` / `negVar`,
no truth constants `⊥` / `⊤`). -/
def RFStep.IsPureLit : RFStep → Prop
  | .rename _ ρ => ρ.IsPureLit
  | _ => True

/-- Indicator returning `1` for a renaming step and `0` otherwise. -/
def RFStep.isRenameNat : RFStep → Nat
  | .rename _ _ => 1
  | _ => 0

/-- **Closed DAG Renaming Frege (`rF`) Derivation** of `goal`. -/
structure RFDeriv (goal : PForm) where
  steps : List RFStep
  valid : sfStepsValid [] (steps.map RFStep.toSFStep) = true
  nonempty : steps ≠ []
  last_eq : (sfRun [] (steps.map RFStep.toSFStep)).getD (steps.length - 1) PForm.bot = goal

/-- Number of lines in an `RFDeriv`. -/
def RFDeriv.proofLines {goal : PForm} (π : RFDeriv goal) : Nat :=
  π.steps.length

/-- Total syntactic symbol size (sum of `formSize` across all derived lines) of an `RFDeriv`. -/
def RFDeriv.proofSize {goal : PForm} (π : RFDeriv goal) : Nat :=
  PForm.listFormSize (sfRun [] (π.steps.map RFStep.toSFStep))

/-- Number of renaming steps used in an `RFDeriv`. -/
def RFDeriv.renameCount {goal : PForm} (π : RFDeriv goal) : Nat :=
  (π.steps.map RFStep.isRenameNat).sum

/-- Predicate asserting that an `RFDeriv` uses exclusively pure literal renamings (no constants). -/
def RFDeriv.IsPureLit {goal : PForm} (π : RFDeriv goal) : Prop :=
  ∀ s ∈ π.steps, s.IsPureLit

/-- Zero-overhead embedding `rF ≤_p SF`: every `RFDeriv` is directly an `SFDeriv` with identical
lines and symbol size. -/
def rfToSF {goal : PForm} (π : RFDeriv goal) : SFDeriv goal where
  steps := π.steps.map RFStep.toSFStep
  valid := π.valid
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  last_eq := by rw [List.length_map]; exact π.last_eq

/-- `rfToSF` preserves `proofLines` identically. -/
theorem rfToSF_proofLines {goal : PForm} (π : RFDeriv goal) :
    (rfToSF π).proofLines = π.proofLines := by
  simp only [rfToSF, SFDeriv.proofLines, RFDeriv.proofLines, List.length_map]

/-- `rfToSF` preserves `proofSize` identically. -/
theorem rfToSF_proofSize {goal : PForm} (π : RFDeriv goal) :
    (rfToSF π).proofSize = π.proofSize := rfl

/-- Number of lines in an `RFDeriv` is bounded by its `proofSize`. -/
theorem RFDeriv.proofLines_le_proofSize {goal : PForm} (π : RFDeriv goal) :
    π.proofLines ≤ π.proofSize := by
  rw [← rfToSF_proofLines, ← rfToSF_proofSize]
  exact (rfToSF π).proofLines_le_proofSize

/-- Every `RFDeriv` has strictly positive `proofSize` (`1 ≤ π.proofSize`). -/
theorem RFDeriv.proofSize_pos {goal : PForm} (π : RFDeriv goal) :
    1 ≤ π.proofSize := by
  rw [← rfToSF_proofSize]
  exact (rfToSF π).proofSize_pos

/-- **Soundness of Renaming Frege (`[propext, Quot.sound]`):**
every formula derivable in `RFDeriv` is a classical propositional tautology. -/
theorem rfDeriv_sound {goal : PForm} (π : RFDeriv goal) (ρ : Nat → Bool) :
    goal.eval ρ = true :=
  sfDeriv_sound (rfToSF π) ρ

/-- Embed an `SF01Step` directly as an `RFStep` (constant renaming `singleConst`). -/
def sf01StepToRFStep : SF01Step → RFStep
  | .axK φ ψ => .axK φ ψ
  | .axS φ ψ χ => .axS φ ψ χ
  | .axDN φ => .axDN φ
  | .mp i j => .mp i j
  | .subst01 i v b => .rename i (LitRenaming.singleConst v b)

private theorem sf01StepToRFStep_toSFStep (s : SF01Step) :
    (sf01StepToRFStep s).toSFStep = s.toSFStep := by
  cases s with
  | axK _ _ | axS _ _ _ | axDN _ | mp _ _ => rfl
  | subst01 i v b =>
      dsimp only [sf01StepToRFStep, RFStep.toSFStep, SF01Step.toSFStep]
      congr 1
      funext w
      exact LitRenaming.singleConst_toSubst v b w

/-- Exact zero-overhead embedding `SF₀₁ ≤_p rF` preserving both `proofLines` and `proofSize`. -/
def sf01ToRF {goal : PForm} (π : SF01Deriv goal) : RFDeriv goal where
  steps := π.steps.map sf01StepToRFStep
  valid := by
    rw [List.map_map]
    have hfun : (RFStep.toSFStep ∘ sf01StepToRFStep) = SF01Step.toSFStep := by
      funext s; exact sf01StepToRFStep_toSFStep s
    rw [hfun]; exact π.valid
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  last_eq := by
    rw [List.length_map, List.map_map]
    have hfun : (RFStep.toSFStep ∘ sf01StepToRFStep) = SF01Step.toSFStep := by
      funext s; exact sf01StepToRFStep_toSFStep s
    rw [hfun]; exact π.last_eq

/-- `sf01ToRF` preserves `proofLines` identically. -/
theorem sf01ToRF_proofLines {goal : PForm} (π : SF01Deriv goal) :
    (sf01ToRF π).proofLines = π.proofLines := by
  simp only [sf01ToRF, RFDeriv.proofLines, SF01Deriv.proofLines, List.length_map]

/-- `sf01ToRF` preserves `proofSize` identically. -/
theorem sf01ToRF_proofSize {goal : PForm} (π : SF01Deriv goal) :
    (sf01ToRF π).proofSize = π.proofSize := by
  dsimp only [sf01ToRF, RFDeriv.proofSize, SF01Deriv.proofSize]
  rw [List.map_map]
  have hfun : (RFStep.toSFStep ∘ sf01StepToRFStep) = SF01Step.toSFStep := by
    funext s; exact sf01StepToRFStep_toSFStep s
  rw [hfun]

/-! ### Incremental `RFBuilder` with Pure-Literal Tracking -/

/-- Incremental builder for `RFDeriv` proofs with exact formula-size and purity tracking. -/
structure RFBuilder where
  steps : List RFStep
  valid : sfStepsValid [] (steps.map RFStep.toSFStep) = true

/-- Empty `RFBuilder`. -/
def RFBuilder.empty : RFBuilder where
  steps := []
  valid := rfl

/-- Sequence of derived formulas accumulated in an `RFBuilder`. -/
def RFBuilder.lines (b : RFBuilder) : List PForm :=
  sfRun [] (b.steps.map RFStep.toSFStep)

/-- Total syntactic symbol size accumulated in an `RFBuilder`. -/
def RFBuilder.linesSize (b : RFBuilder) : Nat :=
  PForm.listFormSize b.lines

/-- Purity predicate asserting every step in `b : RFBuilder` is pure-literal. -/
def RFBuilder.IsPureLit (b : RFBuilder) : Prop :=
  ∀ s ∈ b.steps, s.IsPureLit

/-- Length of `b.lines` equals `b.steps.length`. -/
theorem RFBuilder.lines_length (b : RFBuilder) : b.lines.length = b.steps.length := by
  simp [RFBuilder.lines, sfRun_length]

/-- Append one validated `RFStep` onto `b : RFBuilder`. -/
def RFBuilder.push (b : RFBuilder) (s : RFStep)
    (hv : s.toSFStep.isValid b.lines = true) : RFBuilder where
  steps := b.steps ++ [s]
  valid := by
    rw [List.map_append, List.map_singleton, sfStepsValid_append, b.valid]
    simp only [RFBuilder.lines] at hv
    simp only [sfStepsValid, hv, Bool.and_true]

/-- Pushing one step increases `steps.length` by `1`. -/
theorem RFBuilder.push_len (b : RFBuilder) (s : RFStep)
    (hv : s.toSFStep.isValid b.lines = true) :
    (b.push s hv).steps.length = b.steps.length + 1 := by
  simp [RFBuilder.push]

/-- Derived lines after pushing one step. -/
theorem RFBuilder.push_lines (b : RFBuilder) (s : RFStep)
    (hv : s.toSFStep.isValid b.lines = true) :
    (b.push s hv).lines = b.lines ++ [s.toSFStep.formula b.lines] := by
  simp [RFBuilder.push, RFBuilder.lines, sfRun_append, sfRun]

/-- Pushing preserves every earlier line index. -/
theorem RFBuilder.push_getD_old (b : RFBuilder) (s : RFStep)
    (hv : s.toSFStep.isValid b.lines = true) {k : Nat} (hk : k < b.steps.length) :
    (b.push s hv).lines.getD k PForm.bot = b.lines.getD k PForm.bot := by
  rw [b.push_lines s hv, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (b.lines_length.symm ▸ hk)]

/-- The newly appended line holds `s.toSFStep.formula b.lines`. -/
theorem RFBuilder.push_getD_new (b : RFBuilder) (s : RFStep)
    (hv : s.toSFStep.isValid b.lines = true) :
    (b.push s hv).lines.getD b.steps.length PForm.bot = s.toSFStep.formula b.lines := by
  rw [b.push_lines s hv, ← b.lines_length, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Pushing increases `linesSize` by the new line's `formSize`. -/
theorem RFBuilder.push_linesSize (b : RFBuilder) (s : RFStep)
    (hv : s.toSFStep.isValid b.lines = true) :
    (b.push s hv).linesSize = b.linesSize + (s.toSFStep.formula b.lines).formSize := by
  simp [RFBuilder.linesSize, b.push_lines s hv, PForm.listFormSize]

/-- Pushing a pure-literal step preserves `RFBuilder.IsPureLit`. -/
theorem RFBuilder.push_isPureLit {b : RFBuilder} (hb : b.IsPureLit) {s : RFStep}
    (hs : s.IsPureLit) (hv : s.toSFStep.isValid b.lines = true) :
    (b.push s hv).IsPureLit := by
  intro x hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact hb x h1
  · rw [List.mem_singleton.mp h2]; exact hs

/-- Push Modus Ponens from lines `iImp` (`A → B`) and `iAnt` (`A`) onto an `RFBuilder`. -/
def RFBuilder.pushMP (b : RFBuilder) {A B : PForm} (iImp iAnt : Nat)
    (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp PForm.bot = A.imp B)
    (hg2 : b.lines.getD iAnt PForm.bot = A) : RFBuilder :=
  b.push (.mp iImp iAnt) (by
    have h1' : iImp < b.lines.length := b.lines_length.symm ▸ h1
    have h2' : iAnt < b.lines.length := b.lines_length.symm ▸ h2
    simp only [RFStep.toSFStep, SFStep.isValid, hg1, hg2, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h1', h2'⟩, trivial⟩)

/-- Push a literal renaming step `rename i ρ` onto an `RFBuilder`. -/
def RFBuilder.pushRename (b : RFBuilder) (i : Nat) (ρ : LitRenaming)
    (hi : i < b.steps.length) : RFBuilder :=
  b.push (.rename i ρ) (by
    have hi' : i < b.lines.length := b.lines_length.symm ▸ hi
    simp only [RFStep.toSFStep, SFStep.isValid, decide_eq_true_eq]
    exact hi')

/-- Length increment of `RFBuilder.pushMP`. -/
theorem RFBuilder.pushMP_len (b : RFBuilder) {A B : PForm} (iImp iAnt : Nat)
    (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp PForm.bot = A.imp B)
    (hg2 : b.lines.getD iAnt PForm.bot = A) :
    (b.pushMP iImp iAnt h1 h2 hg1 hg2).steps.length = b.steps.length + 1 :=
  b.push_len _ _

/-- New formula appended by `RFBuilder.pushMP` is `B`. -/
theorem RFBuilder.pushMP_getD_new (b : RFBuilder) {A B : PForm} (iImp iAnt : Nat)
    (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp PForm.bot = A.imp B)
    (hg2 : b.lines.getD iAnt PForm.bot = A) :
    (b.pushMP iImp iAnt h1 h2 hg1 hg2).lines.getD b.steps.length PForm.bot = B := by
  dsimp only [RFBuilder.pushMP]
  rw [b.push_getD_new]
  simp only [RFStep.toSFStep, SFStep.formula, hg1]

/-- Size increment of `RFBuilder.pushMP` is `B.formSize`. -/
theorem RFBuilder.pushMP_linesSize (b : RFBuilder) {A B : PForm} (iImp iAnt : Nat)
    (h1 : iImp < b.steps.length) (h2 : iAnt < b.steps.length)
    (hg1 : b.lines.getD iImp PForm.bot = A.imp B)
    (hg2 : b.lines.getD iAnt PForm.bot = A) :
    (b.pushMP iImp iAnt h1 h2 hg1 hg2).linesSize = b.linesSize + B.formSize := by
  dsimp only [RFBuilder.pushMP]
  rw [b.push_linesSize]
  simp only [RFStep.toSFStep, SFStep.formula, hg1]

/-- Length increment of `RFBuilder.pushRename`. -/
theorem RFBuilder.pushRename_len (b : RFBuilder) (i : Nat) (ρ : LitRenaming)
    (hi : i < b.steps.length) :
    (b.pushRename i ρ hi).steps.length = b.steps.length + 1 :=
  b.push_len _ _

/-- New formula appended by `RFBuilder.pushRename` is `(b.lines.getD i PForm.bot).subst ρ.toSubst`. -/
theorem RFBuilder.pushRename_getD_new (b : RFBuilder) (i : Nat) (ρ : LitRenaming)
    (hi : i < b.steps.length) :
    (b.pushRename i ρ hi).lines.getD b.steps.length PForm.bot =
      (b.lines.getD i PForm.bot).subst ρ.toSubst := by
  dsimp only [RFBuilder.pushRename]
  rw [b.push_getD_new]; rfl

/-- Size increment of `RFBuilder.pushRename`. -/
theorem RFBuilder.pushRename_linesSize (b : RFBuilder) (i : Nat) (ρ : LitRenaming)
    (hi : i < b.steps.length) :
    (b.pushRename i ρ hi).linesSize =
      b.linesSize + ((b.lines.getD i PForm.bot).subst ρ.toSubst).formSize := by
  dsimp only [RFBuilder.pushRename]
  rw [b.push_linesSize]; rfl

private theorem rfAxK_val (b : RFBuilder) (φ ψ : PForm) :
    (RFStep.axK φ ψ).toSFStep.isValid b.lines = true := rfl

private theorem rfAxS_val (b : RFBuilder) (φ ψ χ : PForm) :
    (RFStep.axS φ ψ χ).toSFStep.isValid b.lines = true := rfl

private theorem rfAxDN_val (b : RFBuilder) (φ : PForm) :
    (RFStep.axDN φ).toSFStep.isValid b.lines = true := rfl

/-- Compile a closed `FDeriv [] φ` into `RFStep`s starting at line index `off`. -/
def compileFDerivToRF (off : Nat) : {φ : PForm} → FDeriv [] φ → List RFStep
  | _, .hyp _ _ hm => nomatch hm
  | _, .axK _ φ ψ => [.axK φ ψ]
  | _, .axS _ φ ψ χ => [.axS φ ψ χ]
  | _, .axDN _ φ => [.axDN φ]
  | _, .mp d1 d2 =>
      let s1 := compileFDerivToRF off d1
      let s2 := compileFDerivToRF (off + s1.length) d2
      s1 ++ s2 ++ [.mp (off + s1.length - 1) (off + s1.length + s2.length - 1)]

private theorem compileFDerivToRF_spec :
    {φ : PForm} → (d : FDeriv [] φ) → ∀ (prev : List PForm),
      let ss := compileFDerivToRF prev.length d
      0 < ss.length ∧
      sfStepsValid prev (ss.map RFStep.toSFStep) = true ∧
      (sfRun prev (ss.map RFStep.toSFStep)).getD (prev.length + ss.length - 1) PForm.bot = φ ∧
      PForm.listFormSize (sfRun prev (ss.map RFStep.toSFStep)) = PForm.listFormSize prev + d.treeSize ∧
      (∀ s ∈ ss, s.IsPureLit)
  | _, .hyp _ _ hm, _ => nomatch hm
  | _, .axK _ φ ψ, prev => by
      refine ⟨by simp [compileFDerivToRF], by simp [compileFDerivToRF, sfStepsValid, RFStep.toSFStep, SFStep.isValid],
        ?_, ?_, ?_⟩
      · simp only [compileFDerivToRF, List.map_cons, List.map_nil, sfRun, List.length_singleton]
        rw [show prev.length + 1 - 1 = prev.length by omega, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · simp [compileFDerivToRF, sfRun, PForm.listFormSize, FDeriv.treeSize, RFStep.toSFStep, SFStep.formula]
      · intro s hs; rw [List.mem_singleton.mp hs]; trivial
  | _, .axS _ φ ψ χ, prev => by
      refine ⟨by simp [compileFDerivToRF], by simp [compileFDerivToRF, sfStepsValid, RFStep.toSFStep, SFStep.isValid],
        ?_, ?_, ?_⟩
      · simp only [compileFDerivToRF, List.map_cons, List.map_nil, sfRun, List.length_singleton]
        rw [show prev.length + 1 - 1 = prev.length by omega, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · simp [compileFDerivToRF, sfRun, PForm.listFormSize, FDeriv.treeSize, RFStep.toSFStep, SFStep.formula]
      · intro s hs; rw [List.mem_singleton.mp hs]; trivial
  | _, .axDN _ φ, prev => by
      refine ⟨by simp [compileFDerivToRF], by simp [compileFDerivToRF, sfStepsValid, RFStep.toSFStep, SFStep.isValid],
        ?_, ?_, ?_⟩
      · simp only [compileFDerivToRF, List.map_cons, List.map_nil, sfRun, List.length_singleton]
        rw [show prev.length + 1 - 1 = prev.length by omega, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · simp [compileFDerivToRF, sfRun, PForm.listFormSize, FDeriv.treeSize, RFStep.toSFStep, SFStep.formula, PForm.neg]
      · intro s hs; rw [List.mem_singleton.mp hs]; trivial
  | B, @FDeriv.mp _ A _ d1 d2, prev => by
      let s1 := compileFDerivToRF prev.length d1
      have h1 := compileFDerivToRF_spec d1 prev
      let r1 := sfRun prev (s1.map RFStep.toSFStep)
      have hr1len : r1.length = prev.length + s1.length := by
        dsimp only [r1]; rw [sfRun_length, List.length_map]
      let s2 := compileFDerivToRF (prev.length + s1.length) d2
      have h2 := compileFDerivToRF_spec d2 r1
      rw [hr1len] at h2
      let r2 := sfRun r1 (s2.map RFStep.toSFStep)
      have hr2len : r2.length = prev.length + s1.length + s2.length := by
        dsimp only [r2]; rw [sfRun_length, List.length_map, hr1len]
      have hi1_lt_r1 : prev.length + s1.length - 1 < r1.length := by
        have := h1.1; dsimp only [s1] at *; omega
      have hi1_lt_r2 : prev.length + s1.length - 1 < r2.length := by
        have := h1.1; dsimp only [s1] at *; omega
      have hi2_lt_r2 : prev.length + s1.length + s2.length - 1 < r2.length := by
        have := h2.1; dsimp only [s1, s2] at *; omega
      have hg1 : r2.getD (prev.length + s1.length - 1) PForm.bot = A.imp B := by
        dsimp only [r2]
        rw [sfRun_getD_prefix r1 (s2.map RFStep.toSFStep) _ hi1_lt_r1]
        exact h1.2.2.1
      have hg2 : r2.getD (prev.length + s1.length + s2.length - 1) PForm.bot = A := h2.2.2.1
      have hmpVal : (SFStep.mp (prev.length + s1.length - 1)
          (prev.length + s1.length + s2.length - 1)).isValid r2 = true := by
        dsimp only [SFStep.isValid]
        rw [hg1, hg2]; simp [hi1_lt_r2, hi2_lt_r2]
      have hmpForm : (SFStep.mp (prev.length + s1.length - 1)
          (prev.length + s1.length + s2.length - 1)).formula r2 = B := by
        dsimp only [SFStep.formula]; rw [hg1]
      have hrunAll : sfRun prev ((compileFDerivToRF prev.length (FDeriv.mp d1 d2)).map RFStep.toSFStep) =
          r2 ++ [B] := by
        simp only [compileFDerivToRF, List.map_append, List.map_singleton, RFStep.toSFStep, sfRun_append]
        change sfRun r2 [SFStep.mp (prev.length + s1.length - 1)
          (prev.length + s1.length + s2.length - 1)] = r2 ++ [B]
        simp only [sfRun, hmpForm]
      refine ⟨by simp [compileFDerivToRF], ?_, ?_, ?_, ?_⟩
      · simp only [compileFDerivToRF, List.map_append, List.map_singleton, RFStep.toSFStep,
          sfStepsValid_append, sfRun_append, Bool.and_eq_true]
        refine ⟨⟨h1.2.1, h2.2.1⟩, ?_⟩
        change sfStepsValid r2 [SFStep.mp (prev.length + s1.length - 1)
          (prev.length + s1.length + s2.length - 1)] = true
        simp [sfStepsValid, hmpVal]
      · rw [hrunAll]
        have hidx : prev.length + (compileFDerivToRF prev.length (FDeriv.mp d1 d2)).length - 1 = r2.length := by
          simp only [compileFDerivToRF, List.length_append, List.length_singleton]
          dsimp only [s1, s2] at hr2len ⊢; omega
        rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · rw [hrunAll]
        have hsnoc : PForm.listFormSize (r2 ++ [B]) = PForm.listFormSize r2 + B.formSize := by
          simp [PForm.listFormSize]
        rw [hsnoc, h2.2.2.2.1, h1.2.2.2.1]
        simp only [FDeriv.treeSize]; omega
      · intro s hs
        simp only [compileFDerivToRF, List.mem_append, List.mem_singleton] at hs
        rcases hs with (h | h) | rfl
        · exact h1.2.2.2.2 s h
        · exact h2.2.2.2.2 s h
        · trivial

/-- Append a closed Hilbert tree derivation `d : FDeriv [] φ` onto an `RFBuilder`, preserving
purity and increasing `linesSize` by exactly `d.treeSize`. -/
def RFBuilder.pushFDeriv (b : RFBuilder) {φ : PForm} (d : FDeriv [] φ) :
    { b' : RFBuilder //
      b.steps.length < b'.steps.length ∧
      (∀ k < b.steps.length, b'.lines.getD k PForm.bot = b.lines.getD k PForm.bot) ∧
      b'.lines.getD (b'.steps.length - 1) PForm.bot = φ ∧
      b'.linesSize = b.linesSize + d.treeSize ∧
      (b.IsPureLit → b'.IsPureLit) } := by
  have hs := compileFDerivToRF_spec d b.lines
  rw [b.lines_length] at hs
  let ss := compileFDerivToRF b.steps.length d
  let b' : RFBuilder :=
    { steps := b.steps ++ ss
      valid := by
        rw [List.map_append, sfStepsValid_append, b.valid, Bool.true_and]
        exact hs.2.1 }
  refine ⟨b', by simp only [b', ss, List.length_append]; have := hs.1; omega, ?_, ?_, ?_, ?_⟩
  · intro k hk
    dsimp only [b', RFBuilder.lines]
    rw [List.map_append, sfRun_append]
    exact sfRun_getD_prefix b.lines (ss.map RFStep.toSFStep) k (b.lines_length.symm ▸ hk)
  · dsimp only [b', RFBuilder.lines]
    rw [List.map_append, sfRun_append, List.length_append]
    exact hs.2.2.1
  · dsimp only [b', RFBuilder.linesSize, RFBuilder.lines]
    rw [List.map_append, sfRun_append]
    exact hs.2.2.2.1
  · intro hb s hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hb s h1
    · exact hs.2.2.2.2 s h2

private def stdPFormStepToRF : GenFregeStep pformLang → RFStep
  | .hyp φ => .axDN φ
  | .rule idx ps σ =>
      match idx with
      | 0 => .axK (σ 0) (σ 1)
      | 1 => .axS (σ 0) (σ 1) (σ 2)
      | 2 => .axDN (σ 0)
      | 3 => match ps with
             | [i0, i1] => .mp i0 i1
             | _ => .axDN PForm.bot
      | _ => .axDN PForm.bot

private theorem stdPFormStepToRF_isPureLit (s : GenFregeStep pformLang) :
    (stdPFormStepToRF s).IsPureLit := by
  cases s with
  | hyp _ => trivial
  | rule idx ps σ =>
      rcases idx with _ | _ | _ | _ | _
      · trivial
      · trivial
      · trivial
      · rcases ps with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> trivial
      · trivial

private theorem stdPFormStepsToRF_spec (ss : List (GenFregeStep pformLang)) :
    ∀ prev : List pformLang.Form,
      genFregeStepsValid [] stdPFormRules prev ss = true →
      sfStepsValid prev ((ss.map stdPFormStepToRF).map RFStep.toSFStep) = true ∧
      sfRun prev ((ss.map stdPFormStepToRF).map RFStep.toSFStep) =
        genFregeRun stdPFormRules prev ss := by
  induction ss with
  | nil => intro prev _; exact ⟨rfl, rfl⟩
  | cons s ss ih =>
      intro prev hv
      simp only [genFregeStepsValid, Bool.and_eq_true] at hv
      let prevP : List PForm := prev
      have hsPair : (stdPFormStepToRF s).toSFStep.isValid prevP = true ∧
          (stdPFormStepToRF s).toSFStep.formula prevP = s.formula stdPFormRules := by
        cases s with
        | hyp φ =>
            let φP : PForm := φ
            have hm : φP ∈ ([] : List PForm) :=
              of_decide_eq_true (show decide (φP ∈ ([] : List PForm)) = true from hv.1)
            cases hm
        | rule idx ps σ =>
            have h0 := hv.1
            dsimp only [GenFregeStep.isValid] at h0
            rcases idx with _ | _ | _ | _ | idx
            · exact ⟨rfl, by simp [stdPFormStepToRF, RFStep.toSFStep, SFStep.formula,
                GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst]⟩
            · exact ⟨rfl, by simp [stdPFormStepToRF, RFStep.toSFStep, SFStep.formula,
                GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst]⟩
            · exact ⟨rfl, by simp [stdPFormStepToRF, RFStep.toSFStep, SFStep.formula,
                GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, PForm.neg]⟩
            · have hr3 : stdPFormRules[3]'(by decide) =
                  { premises := [(PForm.var 0).imp (PForm.var 1), PForm.var 0],
                    concl := PForm.var 1 } := rfl
              simp only [show (3 : Nat) < stdPFormRules.length by decide, ↓reduceDIte, hr3,
                Bool.and_eq_true] at h0
              rcases h0 with ⟨hlen3, hall⟩
              rcases ps with _ | ⟨i0, _ | ⟨i1, _ | _⟩⟩
              · cases hlen3
              · cases hlen3
              · simp only [List.zip, List.zipWith, List.all_cons, List.all_nil, Bool.and_true,
                  Bool.and_eq_true, pformLang, PForm.subst] at hall
                have hi0 : i0 < prevP.length := of_decide_eq_true hall.1.1
                have hi1 : i1 < prevP.length := of_decide_eq_true hall.2.1
                let s0 : PForm := σ 0
                let s1 : PForm := σ 1
                have hg0 : prevP.getD i0 PForm.bot = s0.imp s1 :=
                  of_decide_eq_true (show decide (prevP.getD i0 PForm.bot = s0.imp s1) = true from hall.1.2)
                have hg1 : prevP.getD i1 PForm.bot = s0 :=
                  of_decide_eq_true (show decide (prevP.getD i1 PForm.bot = s0) = true from hall.2.2)
                constructor
                · change (SFStep.mp i0 i1).isValid prevP = true
                  dsimp only [SFStep.isValid]
                  rw [hg0, hg1]; simp [hi0, hi1]
                · change (match prevP.getD i0 PForm.bot with | .imp _ ψ => ψ | _ => PForm.bot) = s1
                  rw [hg0]
              · cases hlen3
            · have hge : ¬ (idx + 4 < stdPFormRules.length) := by
                simp only [stdPFormRules, List.length_cons, List.length_nil]; omega
              simp only [hge, ↓reduceDIte] at h0; cases h0
      have ih' := ih (prev ++ [s.formula stdPFormRules]) hv.2
      simp only [List.map_cons, sfStepsValid, sfRun, Bool.and_eq_true]
      rw [show (stdPFormStepToRF s).toSFStep.formula prev = s.formula stdPFormRules from hsPair.2]
      exact ⟨⟨hsPair.1, ih'.1⟩, ih'.2⟩

/-- Convert any closed `GenFregeDeriv stdPFormRules [] goal` into a pure-literal `RFBuilder` with
identical lines and identical symbol size. -/
def stdPFormToRFBuilder {goal : PForm} (π : GenFregeDeriv stdPFormRules [] goal) :
    { b : RFBuilder //
      b.steps.length = π.steps.length ∧
      b.lines = genFregeRun stdPFormRules [] π.steps ∧
      b.linesSize = π.proofSize ∧
      b.IsPureLit } :=
  have hs := stdPFormStepsToRF_spec π.steps [] π.valid
  ⟨{ steps := π.steps.map stdPFormStepToRF, valid := hs.1 },
   by simp only [List.length_map], hs.2,
   by
     change PForm.listFormSize (sfRun [] ((π.steps.map stdPFormStepToRF).map RFStep.toSFStep)) =
       PForm.listFormSize (genFregeRun stdPFormRules [] π.steps)
     exact congrArg PForm.listFormSize hs.2,
   by
     intro x hx
     rcases List.mem_map.mp hx with ⟨st, _, rfl⟩
     exact stdPFormStepToRF_isPureLit st⟩

/-! ## Section 3: Tree-Like Renaming Frege (`TRFDeriv`) and Tree-Like Substitution Frege (`TSFDeriv`) -/

/-- **Tree-Like Renaming Frege (`trF`) Derivation:** every subproof is an independent tree with zero
line reuse, closing under Hilbert axioms (`K`, `S`, `DN`), Modus Ponens, and literal renaming. -/
inductive TRFDeriv : PForm → Type where
  | axK (φ ψ : PForm) : TRFDeriv (φ.imp (ψ.imp φ))
  | axS (φ ψ χ : PForm) : TRFDeriv ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | axDN (φ : PForm) : TRFDeriv (φ.neg.neg.imp φ)
  | mp {φ ψ : PForm} (d₁ : TRFDeriv (φ.imp ψ)) (d₂ : TRFDeriv φ) : TRFDeriv ψ
  | rename {φ : PForm} (ρ : LitRenaming) (d : TRFDeriv φ) : TRFDeriv (φ.subst ρ.toSubst)

namespace TRFDeriv

/-- Number of inference nodes (lines) in a `TRFDeriv`. -/
def treeLines : {φ : PForm} → TRFDeriv φ → Nat
  | _, .axK _ _ => 1
  | _, .axS _ _ _ => 1
  | _, .axDN _ => 1
  | _, .mp d₁ d₂ => 1 + d₁.treeLines + d₂.treeLines
  | _, .rename _ d => 1 + d.treeLines

/-- Total syntactic symbol size (sum of `formSize` over every node) of a `TRFDeriv`. -/
def treeSize : {φ : PForm} → TRFDeriv φ → Nat
  | _, .axK φ ψ => (φ.imp (ψ.imp φ)).formSize
  | _, .axS φ ψ χ => ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).formSize
  | _, .axDN φ => (φ.neg.neg.imp φ).formSize
  | ψ, .mp d₁ d₂ => ψ.formSize + d₁.treeSize + d₂.treeSize
  | _, .rename (φ := φ) ρ d => (φ.subst ρ.toSubst).formSize + d.treeSize

/-- Proof-tree height (maximum path length from root to axiom leaf) of a `TRFDeriv`. -/
def treeDepth : {φ : PForm} → TRFDeriv φ → Nat
  | _, .axK _ _ => 0
  | _, .axS _ _ _ => 0
  | _, .axDN _ => 0
  | _, .mp d₁ d₂ => max d₁.treeDepth d₂.treeDepth + 1
  | _, .rename _ d => d.treeDepth + 1

/-- Maximum number of renaming inferences along any root-to-leaf path in a `TRFDeriv`. -/
def renameDepth : {φ : PForm} → TRFDeriv φ → Nat
  | _, .axK _ _ => 0
  | _, .axS _ _ _ => 0
  | _, .axDN _ => 0
  | _, .mp d₁ d₂ => max d₁.renameDepth d₂.renameDepth
  | _, .rename _ d => d.renameDepth + 1

/-- Total number of renaming inferences anywhere in a `TRFDeriv`. -/
def renameCount : {φ : PForm} → TRFDeriv φ → Nat
  | _, .axK _ _ => 0
  | _, .axS _ _ _ => 0
  | _, .axDN _ => 0
  | _, .mp d₁ d₂ => d₁.renameCount + d₂.renameCount
  | _, .rename _ d => d.renameCount + 1

/-- Predicate asserting every renaming step in a `TRFDeriv` is pure-literal (no `⊥`/`⊤`). -/
def IsPureLit : {φ : PForm} → TRFDeriv φ → Prop
  | _, .axK _ _ => True
  | _, .axS _ _ _ => True
  | _, .axDN _ => True
  | _, .mp d₁ d₂ => d₁.IsPureLit ∧ d₂.IsPureLit
  | _, .rename ρ d => ρ.IsPureLit ∧ d.IsPureLit

/-- Predicate asserting every renaming step in a `TRFDeriv` is a pure variable renaming. -/
def IsPureVar : {φ : PForm} → TRFDeriv φ → Prop
  | _, .axK _ _ => True
  | _, .axS _ _ _ => True
  | _, .axDN _ => True
  | _, .mp d₁ d₂ => d₁.IsPureVar ∧ d₂.IsPureVar
  | _, .rename ρ d => ρ.IsPureVar ∧ d.IsPureVar

/-- Every `TRFDeriv` has strictly positive `treeLines` (`1 ≤ d.treeLines`). -/
theorem treeLines_pos : {φ : PForm} → (d : TRFDeriv φ) → 1 ≤ d.treeLines
  | _, .axK _ _ | _, .axS _ _ _ | _, .axDN _ => Nat.le_refl 1
  | _, .mp _ _ | _, .rename _ _ => by simp only [treeLines]; omega

/-- Line count is always bounded by symbol size (`d.treeLines ≤ d.treeSize`). -/
theorem treeLines_le_treeSize : {φ : PForm} → (d : TRFDeriv φ) → d.treeLines ≤ d.treeSize
  | _, .axK φ ψ => (φ.imp (ψ.imp φ)).formSize_pos
  | _, .axS φ ψ χ => ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).formSize_pos
  | _, .axDN φ => (φ.neg.neg.imp φ).formSize_pos
  | ψ, .mp d₁ d₂ => by
      have h0 := ψ.formSize_pos
      have h1 := d₁.treeLines_le_treeSize
      have h2 := d₂.treeLines_le_treeSize
      simp only [treeLines, treeSize]; omega
  | _, .rename (φ := φ) ρ d => by
      have h0 := (φ.subst ρ.toSubst).formSize_pos
      have h1 := d.treeLines_le_treeSize
      simp only [treeLines, treeSize]; omega

/-- Goal formula size is bounded by `treeSize`. -/
theorem goal_formSize_le_treeSize : {φ : PForm} → (d : TRFDeriv φ) → φ.formSize ≤ d.treeSize
  | _, .axK _ _ => Nat.le_refl _
  | _, .axS _ _ _ => Nat.le_refl _
  | _, .axDN _ => Nat.le_refl _
  | _, .mp _ _ => by simp only [treeSize]; omega
  | _, .rename _ _ => by simp only [treeSize]; omega

/-- `renameDepth` is bounded by `treeDepth`. -/
theorem renameDepth_le_treeDepth : {φ : PForm} → (d : TRFDeriv φ) → d.renameDepth ≤ d.treeDepth
  | _, .axK _ _ | _, .axS _ _ _ | _, .axDN _ => Nat.le_refl 0
  | _, .mp d₁ d₂ => by
      have h1 := d₁.renameDepth_le_treeDepth
      have h2 := d₂.renameDepth_le_treeDepth
      simp only [renameDepth, treeDepth]; omega
  | _, .rename _ d => Nat.succ_le_succ d.renameDepth_le_treeDepth

/-- `renameDepth` is bounded by `renameCount`. -/
theorem renameDepth_le_renameCount : {φ : PForm} → (d : TRFDeriv φ) → d.renameDepth ≤ d.renameCount
  | _, .axK _ _ | _, .axS _ _ _ | _, .axDN _ => Nat.le_refl 0
  | _, .mp d₁ d₂ => by
      have h1 := d₁.renameDepth_le_renameCount
      have h2 := d₂.renameDepth_le_renameCount
      simp only [renameDepth, renameCount]; omega
  | _, .rename _ d => Nat.succ_le_succ d.renameDepth_le_renameCount

/-- `renameCount` is strictly smaller than `treeLines` (at least one axiom leaf exists). -/
theorem renameCount_lt_treeLines : {φ : PForm} → (d : TRFDeriv φ) → d.renameCount < d.treeLines
  | _, .axK _ _ | _, .axS _ _ _ | _, .axDN _ => Nat.zero_lt_one
  | _, .mp d₁ d₂ => by
      have h1 := d₁.renameCount_lt_treeLines
      have h2 := d₂.renameCount_lt_treeLines
      simp only [renameCount, treeLines]; omega
  | _, .rename _ d => by
      have h := d.renameCount_lt_treeLines
      simp only [renameCount, treeLines]; omega

end TRFDeriv

/-- **Soundness of Tree-Like Renaming Frege (`[propext, Quot.sound]`):**
every formula derivable in `TRFDeriv` is a propositional tautology. -/
theorem trfDeriv_sound : {φ : PForm} → TRFDeriv φ → ∀ ρ : Nat → Bool, φ.eval ρ = true
  | _, .axK φ ψ, ρ => by simp only [PForm.eval]; cases φ.eval ρ <;> cases ψ.eval ρ <;> rfl
  | _, .axS φ ψ χ, ρ => by
      simp only [PForm.eval]; cases φ.eval ρ <;> cases ψ.eval ρ <;> cases χ.eval ρ <;> rfl
  | _, .axDN φ, ρ => by simp only [PForm.neg, PForm.eval]; cases φ.eval ρ <;> rfl
  | _, .mp d₁ d₂, ρ => by
      have h1 := trfDeriv_sound d₁ ρ
      have h2 := trfDeriv_sound d₂ ρ
      simp only [PForm.eval, h2, Bool.not_true, Bool.false_or] at h1
      exact h1
  | _, .rename r d, ρ => by
      rw [PForm.eval_subst]
      exact trfDeriv_sound d (fun v => (r.toSubst v).eval ρ)

/-- Embed any closed tree-like Hilbert Frege derivation `FDeriv [] φ` into `TRFDeriv φ` with
zero renaming steps and identical `treeSize`. -/
def fDerivToTRF : {φ : PForm} → FDeriv [] φ → TRFDeriv φ
  | _, .hyp _ _ hm => nomatch hm
  | _, .axK _ φ ψ => .axK φ ψ
  | _, .axS _ φ ψ χ => .axS φ ψ χ
  | _, .axDN _ φ => .axDN φ
  | _, .mp d₁ d₂ => .mp (fDerivToTRF d₁) (fDerivToTRF d₂)

/-- `fDerivToTRF` preserves `treeSize` identically. -/
theorem fDerivToTRF_treeSize : {φ : PForm} → (d : FDeriv [] φ) →
    (fDerivToTRF d).treeSize = d.treeSize
  | _, .hyp _ _ hm => nomatch hm
  | _, .axK _ _ _ => rfl
  | _, .axS _ _ _ _ => rfl
  | _, .axDN _ _ => rfl
  | _, .mp d₁ d₂ => by
      simp only [fDerivToTRF, TRFDeriv.treeSize, FDeriv.treeSize,
        fDerivToTRF_treeSize d₁, fDerivToTRF_treeSize d₂]; omega

/-- `fDerivToTRF` uses zero renamings (`renameCount = 0`). -/
theorem fDerivToTRF_renameCount : {φ : PForm} → (d : FDeriv [] φ) →
    (fDerivToTRF d).renameCount = 0
  | _, .hyp _ _ hm => nomatch hm
  | _, .axK _ _ _ | _, .axS _ _ _ _ | _, .axDN _ _ => rfl
  | _, .mp d₁ d₂ => by
      simp only [fDerivToTRF, TRFDeriv.renameCount,
        fDerivToTRF_renameCount d₁, fDerivToTRF_renameCount d₂]

/-- Compile a `TRFDeriv φ` into a flat list of `RFStep`s starting at line index `off`. -/
def compileTRFToRF (off : Nat) : {φ : PForm} → TRFDeriv φ → List RFStep
  | _, .axK φ ψ => [.axK φ ψ]
  | _, .axS φ ψ χ => [.axS φ ψ χ]
  | _, .axDN φ => [.axDN φ]
  | _, .mp d₁ d₂ =>
      let s1 := compileTRFToRF off d₁
      let s2 := compileTRFToRF (off + s1.length) d₂
      s1 ++ s2 ++ [.mp (off + s1.length - 1) (off + s1.length + s2.length - 1)]
  | _, .rename ρ d =>
      let s1 := compileTRFToRF off d
      s1 ++ [.rename (off + s1.length - 1) ρ]

private theorem compileTRFToRF_spec :
    {φ : PForm} → (d : TRFDeriv φ) → ∀ (prev : List PForm),
      let ss := compileTRFToRF prev.length d
      ss.length = d.treeLines ∧
      sfStepsValid prev (ss.map RFStep.toSFStep) = true ∧
      (sfRun prev (ss.map RFStep.toSFStep)).getD (prev.length + ss.length - 1) PForm.bot = φ ∧
      PForm.listFormSize (sfRun prev (ss.map RFStep.toSFStep)) = PForm.listFormSize prev + d.treeSize ∧
      (d.IsPureLit → ∀ s ∈ ss, s.IsPureLit)
  | _, .axK φ ψ, prev => by
      refine ⟨rfl, by simp [compileTRFToRF, sfStepsValid, RFStep.toSFStep, SFStep.isValid],
        ?_, ?_, ?_⟩
      · simp only [compileTRFToRF, List.map_cons, List.map_nil, sfRun, List.length_singleton]
        rw [show prev.length + 1 - 1 = prev.length by omega, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · simp [compileTRFToRF, sfRun, PForm.listFormSize, TRFDeriv.treeSize, RFStep.toSFStep, SFStep.formula]
      · intro _ s hs; rw [List.mem_singleton.mp hs]; trivial
  | _, .axS φ ψ χ, prev => by
      refine ⟨rfl, by simp [compileTRFToRF, sfStepsValid, RFStep.toSFStep, SFStep.isValid],
        ?_, ?_, ?_⟩
      · simp only [compileTRFToRF, List.map_cons, List.map_nil, sfRun, List.length_singleton]
        rw [show prev.length + 1 - 1 = prev.length by omega, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · simp [compileTRFToRF, sfRun, PForm.listFormSize, TRFDeriv.treeSize, RFStep.toSFStep, SFStep.formula]
      · intro _ s hs; rw [List.mem_singleton.mp hs]; trivial
  | _, .axDN φ, prev => by
      refine ⟨rfl, by simp [compileTRFToRF, sfStepsValid, RFStep.toSFStep, SFStep.isValid],
        ?_, ?_, ?_⟩
      · simp only [compileTRFToRF, List.map_cons, List.map_nil, sfRun, List.length_singleton]
        rw [show prev.length + 1 - 1 = prev.length by omega, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · simp [compileTRFToRF, sfRun, PForm.listFormSize, TRFDeriv.treeSize, RFStep.toSFStep, SFStep.formula, PForm.neg]
      · intro _ s hs; rw [List.mem_singleton.mp hs]; trivial
  | B, @TRFDeriv.mp A _ d1 d2, prev => by
      let s1 := compileTRFToRF prev.length d1
      have h1 := compileTRFToRF_spec d1 prev
      let r1 := sfRun prev (s1.map RFStep.toSFStep)
      have hr1len : r1.length = prev.length + s1.length := by
        dsimp only [r1]; rw [sfRun_length, List.length_map]
      let s2 := compileTRFToRF (prev.length + s1.length) d2
      have h2 := compileTRFToRF_spec d2 r1
      rw [hr1len] at h2
      let r2 := sfRun r1 (s2.map RFStep.toSFStep)
      have hr2len : r2.length = prev.length + s1.length + s2.length := by
        dsimp only [r2]; rw [sfRun_length, List.length_map, hr1len]
      have hpos1 : 0 < s1.length := by rw [h1.1]; exact d1.treeLines_pos
      have hpos2 : 0 < s2.length := by rw [h2.1]; exact d2.treeLines_pos
      have hi1_lt_r1 : prev.length + s1.length - 1 < r1.length := by omega
      have hi1_lt_r2 : prev.length + s1.length - 1 < r2.length := by omega
      have hi2_lt_r2 : prev.length + s1.length + s2.length - 1 < r2.length := by omega
      have hg1 : r2.getD (prev.length + s1.length - 1) PForm.bot = A.imp B := by
        dsimp only [r2]
        rw [sfRun_getD_prefix r1 (s2.map RFStep.toSFStep) _ hi1_lt_r1]
        exact h1.2.2.1
      have hg2 : r2.getD (prev.length + s1.length + s2.length - 1) PForm.bot = A := h2.2.2.1
      have hmpVal : (SFStep.mp (prev.length + s1.length - 1)
          (prev.length + s1.length + s2.length - 1)).isValid r2 = true := by
        dsimp only [SFStep.isValid]
        rw [hg1, hg2]; simp [hi1_lt_r2, hi2_lt_r2]
      have hmpForm : (SFStep.mp (prev.length + s1.length - 1)
          (prev.length + s1.length + s2.length - 1)).formula r2 = B := by
        dsimp only [SFStep.formula]; rw [hg1]
      have hrunAll : sfRun prev ((compileTRFToRF prev.length (TRFDeriv.mp d1 d2)).map RFStep.toSFStep) =
          r2 ++ [B] := by
        simp only [compileTRFToRF, List.map_append, List.map_singleton, RFStep.toSFStep, sfRun_append]
        change sfRun r2 [SFStep.mp (prev.length + s1.length - 1)
          (prev.length + s1.length + s2.length - 1)] = r2 ++ [B]
        simp only [sfRun, hmpForm]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [compileTRFToRF, List.length_append, List.length_singleton, TRFDeriv.treeLines]
        have := h1.1; have := h2.1; dsimp only [s1, s2] at *; omega
      · simp only [compileTRFToRF, List.map_append, List.map_singleton, RFStep.toSFStep,
          sfStepsValid_append, sfRun_append, Bool.and_eq_true]
        refine ⟨⟨h1.2.1, h2.2.1⟩, ?_⟩
        change sfStepsValid r2 [SFStep.mp (prev.length + s1.length - 1)
          (prev.length + s1.length + s2.length - 1)] = true
        simp [sfStepsValid, hmpVal]
      · rw [hrunAll]
        have hidx : prev.length + (compileTRFToRF prev.length (TRFDeriv.mp d1 d2)).length - 1 = r2.length := by
          simp only [compileTRFToRF, List.length_append, List.length_singleton]
          dsimp only [s1, s2] at hr2len ⊢; omega
        rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · rw [hrunAll]
        have hsnoc : PForm.listFormSize (r2 ++ [B]) = PForm.listFormSize r2 + B.formSize := by
          simp [PForm.listFormSize]
        rw [hsnoc, h2.2.2.2.1, h1.2.2.2.1]
        simp only [TRFDeriv.treeSize]; omega
      · intro hd s hs
        simp only [compileTRFToRF, List.mem_append, List.mem_singleton] at hs
        rcases hs with (h | h) | rfl
        · exact h1.2.2.2.2 hd.1 s h
        · exact h2.2.2.2.2 hd.2 s h
        · trivial
  | _, @TRFDeriv.rename A ρ d, prev => by
      let s1 := compileTRFToRF prev.length d
      have h1 := compileTRFToRF_spec d prev
      let r1 := sfRun prev (s1.map RFStep.toSFStep)
      have hr1len : r1.length = prev.length + s1.length := by
        dsimp only [r1]; rw [sfRun_length, List.length_map]
      have hpos1 : 0 < s1.length := by rw [h1.1]; exact d.treeLines_pos
      have hi1_lt_r1 : prev.length + s1.length - 1 < r1.length := by omega
      have hg1 : r1.getD (prev.length + s1.length - 1) PForm.bot = A := h1.2.2.1
      have hrenVal : (SFStep.subst (prev.length + s1.length - 1) ρ.toSubst).isValid r1 = true := by
        simp only [SFStep.isValid, decide_eq_true_eq]; exact hi1_lt_r1
      have hrenForm : (SFStep.subst (prev.length + s1.length - 1) ρ.toSubst).formula r1 =
          A.subst ρ.toSubst := by
        dsimp only [SFStep.formula]; rw [hg1]
      have hrunAll : sfRun prev ((compileTRFToRF prev.length (TRFDeriv.rename ρ d)).map RFStep.toSFStep) =
          r1 ++ [A.subst ρ.toSubst] := by
        simp only [compileTRFToRF, List.map_append, List.map_singleton, RFStep.toSFStep, sfRun_append]
        change sfRun r1 [SFStep.subst (prev.length + s1.length - 1) ρ.toSubst] = r1 ++ [A.subst ρ.toSubst]
        simp only [sfRun, hrenForm]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [compileTRFToRF, List.length_append, List.length_singleton, TRFDeriv.treeLines]
        have := h1.1; dsimp only [s1] at *; omega
      · simp only [compileTRFToRF, List.map_append, List.map_singleton, RFStep.toSFStep,
          sfStepsValid_append, sfRun_append, Bool.and_eq_true]
        refine ⟨h1.2.1, ?_⟩
        change sfStepsValid r1 [SFStep.subst (prev.length + s1.length - 1) ρ.toSubst] = true
        simp [sfStepsValid, hrenVal]
      · rw [hrunAll]
        have hidx : prev.length + (compileTRFToRF prev.length (TRFDeriv.rename ρ d)).length - 1 = r1.length := by
          simp only [compileTRFToRF, List.length_append, List.length_singleton]
          dsimp only [s1] at hr1len ⊢; omega
        rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · rw [hrunAll]
        have hsnoc : PForm.listFormSize (r1 ++ [A.subst ρ.toSubst]) =
            PForm.listFormSize r1 + (A.subst ρ.toSubst).formSize := by
          simp [PForm.listFormSize]
        rw [hsnoc, h1.2.2.2.1]
        simp only [TRFDeriv.treeSize]; omega
      · intro hd s hs
        simp only [compileTRFToRF, List.mem_append, List.mem_singleton] at hs
        rcases hs with h | rfl
        · exact h1.2.2.2.2 hd.2 s h
        · exact hd.1

/-- Exact zero-overhead tree-to-DAG embedding `trF ≤_p rF` preserving `proofLines`, `proofSize`,
and purity (`IsPureLit`). -/
def trfToRF {φ : PForm} (d : TRFDeriv φ) : RFDeriv φ :=
  have hs := compileTRFToRF_spec d []
  { steps := compileTRFToRF 0 d
    valid := hs.2.1
    nonempty := List.ne_nil_of_length_pos (by
      have hlen : (compileTRFToRF 0 d).length = d.treeLines := hs.1
      rw [hlen]; exact d.treeLines_pos)
    last_eq := by simpa [List.length_nil, Nat.zero_add] using hs.2.2.1 }

/-- `trfToRF` preserves line count identically (`proofLines = treeLines`). -/
theorem trfToRF_proofLines {φ : PForm} (d : TRFDeriv φ) :
    (trfToRF d).proofLines = d.treeLines :=
  (compileTRFToRF_spec d []).1

/-- `trfToRF` preserves symbol size identically (`proofSize = treeSize`). -/
theorem trfToRF_proofSize {φ : PForm} (d : TRFDeriv φ) :
    (trfToRF d).proofSize = d.treeSize := by
  have h := (compileTRFToRF_spec d []).2.2.2.1
  simpa [trfToRF, RFDeriv.proofSize, PForm.listFormSize] using h

/-- `trfToRF` preserves `IsPureLit`. -/
theorem trfToRF_isPureLit {φ : PForm} {d : TRFDeriv φ} (hd : d.IsPureLit) :
    (trfToRF d).IsPureLit :=
  (compileTRFToRF_spec d []).2.2.2.2 hd

/-- **Tree-Like Substitution Frege (`tSF`) Derivation:** tree-like Frege augmented with arbitrary
simultaneous substitution `φ ⊢ φ[σ]` (zero line reuse). -/
inductive TSFDeriv : PForm → Type where
  | axK (φ ψ : PForm) : TSFDeriv (φ.imp (ψ.imp φ))
  | axS (φ ψ χ : PForm) : TSFDeriv ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | axDN (φ : PForm) : TSFDeriv (φ.neg.neg.imp φ)
  | mp {φ ψ : PForm} (d₁ : TSFDeriv (φ.imp ψ)) (d₂ : TSFDeriv φ) : TSFDeriv ψ
  | subst {φ : PForm} (σ : Nat → PForm) (d : TSFDeriv φ) : TSFDeriv (φ.subst σ)

namespace TSFDeriv

/-- Number of inference nodes (lines) in a `TSFDeriv`. -/
def treeLines : {φ : PForm} → TSFDeriv φ → Nat
  | _, .axK _ _ => 1
  | _, .axS _ _ _ => 1
  | _, .axDN _ => 1
  | _, .mp d₁ d₂ => 1 + d₁.treeLines + d₂.treeLines
  | _, .subst _ d => 1 + d.treeLines

/-- Total syntactic symbol size (sum of `formSize` over every node) of a `TSFDeriv`. -/
def treeSize : {φ : PForm} → TSFDeriv φ → Nat
  | _, .axK φ ψ => (φ.imp (ψ.imp φ)).formSize
  | _, .axS φ ψ χ => ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).formSize
  | _, .axDN φ => (φ.neg.neg.imp φ).formSize
  | ψ, .mp d₁ d₂ => ψ.formSize + d₁.treeSize + d₂.treeSize
  | _, .subst (φ := φ) σ d => (φ.subst σ).formSize + d.treeSize

/-- Proof-tree height of a `TSFDeriv`. -/
def treeDepth : {φ : PForm} → TSFDeriv φ → Nat
  | _, .axK _ _ => 0
  | _, .axS _ _ _ => 0
  | _, .axDN _ => 0
  | _, .mp d₁ d₂ => max d₁.treeDepth d₂.treeDepth + 1
  | _, .subst _ d => d.treeDepth + 1

/-- Maximum number of substitution inferences along any root-to-leaf path in a `TSFDeriv`. -/
def substDepth : {φ : PForm} → TSFDeriv φ → Nat
  | _, .axK _ _ => 0
  | _, .axS _ _ _ => 0
  | _, .axDN _ => 0
  | _, .mp d₁ d₂ => max d₁.substDepth d₂.substDepth
  | _, .subst _ d => d.substDepth + 1

/-- Total number of substitution inferences in a `TSFDeriv`. -/
def substCount : {φ : PForm} → TSFDeriv φ → Nat
  | _, .axK _ _ => 0
  | _, .axS _ _ _ => 0
  | _, .axDN _ => 0
  | _, .mp d₁ d₂ => d₁.substCount + d₂.substCount
  | _, .subst _ d => d.substCount + 1

/-- Every `TSFDeriv` has `1 ≤ d.treeLines`. -/
theorem treeLines_pos : {φ : PForm} → (d : TSFDeriv φ) → 1 ≤ d.treeLines
  | _, .axK _ _ | _, .axS _ _ _ | _, .axDN _ => Nat.le_refl 1
  | _, .mp _ _ | _, .subst _ _ => by simp only [treeLines]; omega

/-- Line count is bounded by symbol size (`d.treeLines ≤ d.treeSize`). -/
theorem treeLines_le_treeSize : {φ : PForm} → (d : TSFDeriv φ) → d.treeLines ≤ d.treeSize
  | _, .axK φ ψ => (φ.imp (ψ.imp φ)).formSize_pos
  | _, .axS φ ψ χ => ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).formSize_pos
  | _, .axDN φ => (φ.neg.neg.imp φ).formSize_pos
  | ψ, .mp d₁ d₂ => by
      have h0 := ψ.formSize_pos
      have h1 := d₁.treeLines_le_treeSize
      have h2 := d₂.treeLines_le_treeSize
      simp only [treeLines, treeSize]; omega
  | _, .subst (φ := φ) σ d => by
      have h0 := (φ.subst σ).formSize_pos
      have h1 := d.treeLines_le_treeSize
      simp only [treeLines, treeSize]; omega

/-- Goal formula size is bounded by `treeSize`. -/
theorem goal_formSize_le_treeSize : {φ : PForm} → (d : TSFDeriv φ) → φ.formSize ≤ d.treeSize
  | _, .axK _ _ => Nat.le_refl _
  | _, .axS _ _ _ => Nat.le_refl _
  | _, .axDN _ => Nat.le_refl _
  | _, .mp _ _ => by simp only [treeSize]; omega
  | _, .subst _ _ => by simp only [treeSize]; omega

/-- `substDepth` is bounded by `treeDepth`. -/
theorem substDepth_le_treeDepth : {φ : PForm} → (d : TSFDeriv φ) → d.substDepth ≤ d.treeDepth
  | _, .axK _ _ | _, .axS _ _ _ | _, .axDN _ => Nat.le_refl 0
  | _, .mp d₁ d₂ => by
      have h1 := d₁.substDepth_le_treeDepth
      have h2 := d₂.substDepth_le_treeDepth
      simp only [substDepth, treeDepth]; omega
  | _, .subst _ d => Nat.succ_le_succ d.substDepth_le_treeDepth

end TSFDeriv

/-- **Soundness of Tree-Like Substitution Frege (`[propext, Quot.sound]`):**
every formula derivable in `TSFDeriv` is a propositional tautology. -/
theorem tsfDeriv_sound : {φ : PForm} → TSFDeriv φ → ∀ ρ : Nat → Bool, φ.eval ρ = true
  | _, .axK φ ψ, ρ => by simp only [PForm.eval]; cases φ.eval ρ <;> cases ψ.eval ρ <;> rfl
  | _, .axS φ ψ χ, ρ => by
      simp only [PForm.eval]; cases φ.eval ρ <;> cases ψ.eval ρ <;> cases χ.eval ρ <;> rfl
  | _, .axDN φ, ρ => by simp only [PForm.neg, PForm.eval]; cases φ.eval ρ <;> rfl
  | _, .mp d₁ d₂, ρ => by
      have h1 := tsfDeriv_sound d₁ ρ
      have h2 := tsfDeriv_sound d₂ ρ
      simp only [PForm.eval, h2, Bool.not_true, Bool.false_or] at h1
      exact h1
  | _, .subst σ d, ρ => by
      rw [PForm.eval_subst]
      exact tsfDeriv_sound d (fun v => (σ v).eval ρ)

/-- Embed any `TRFDeriv φ` into `TSFDeriv φ` with identical `treeLines`, `treeSize`, and `treeDepth`. -/
def trfToTSF : {φ : PForm} → TRFDeriv φ → TSFDeriv φ
  | _, .axK φ ψ => .axK φ ψ
  | _, .axS φ ψ χ => .axS φ ψ χ
  | _, .axDN φ => .axDN φ
  | _, .mp d₁ d₂ => .mp (trfToTSF d₁) (trfToTSF d₂)
  | _, .rename ρ d => .subst ρ.toSubst (trfToTSF d)

/-- `trfToTSF` preserves `treeLines` identically. -/
theorem trfToTSF_treeLines : {φ : PForm} → (d : TRFDeriv φ) →
    (trfToTSF d).treeLines = d.treeLines
  | _, .axK _ _ | _, .axS _ _ _ | _, .axDN _ => rfl
  | _, .mp d₁ d₂ => by
      simp only [trfToTSF, TSFDeriv.treeLines, TRFDeriv.treeLines,
        trfToTSF_treeLines d₁, trfToTSF_treeLines d₂]
  | _, .rename _ d => by
      simp only [trfToTSF, TSFDeriv.treeLines, TRFDeriv.treeLines, trfToTSF_treeLines d]

/-- `trfToTSF` preserves `treeSize` identically. -/
theorem trfToTSF_treeSize : {φ : PForm} → (d : TRFDeriv φ) →
    (trfToTSF d).treeSize = d.treeSize
  | _, .axK _ _ | _, .axS _ _ _ | _, .axDN _ => rfl
  | _, .mp d₁ d₂ => by
      simp only [trfToTSF, TSFDeriv.treeSize, TRFDeriv.treeSize,
        trfToTSF_treeSize d₁, trfToTSF_treeSize d₂]
  | _, .rename _ d => by
      simp only [trfToTSF, TSFDeriv.treeSize, TRFDeriv.treeSize, trfToTSF_treeSize d]

/-- Embed any closed `FDeriv [] φ` into `TSFDeriv φ` with identical `treeSize` and `substCount = 0`. -/
def fDerivToTSF {φ : PForm} (d : FDeriv [] φ) : TSFDeriv φ :=
  trfToTSF (fDerivToTRF d)

/-- `fDerivToTSF` preserves `treeSize` identically. -/
theorem fDerivToTSF_treeSize {φ : PForm} (d : FDeriv [] φ) :
    (fDerivToTSF d).treeSize = d.treeSize := by
  rw [fDerivToTSF, trfToTSF_treeSize, fDerivToTRF_treeSize]

/-- Incremental builder for DAG `SFDeriv` proofs (used to flatten `TSFDeriv` cleanly). -/
structure SFBuilder where
  steps : List SFStep
  valid : sfStepsValid [] steps = true

/-- Empty `SFBuilder`. -/
def SFBuilder.empty : SFBuilder where
  steps := []
  valid := rfl

/-- Lines accumulated in an `SFBuilder`. -/
def SFBuilder.lines (b : SFBuilder) : List PForm :=
  sfRun [] b.steps

/-- Total symbol size accumulated in an `SFBuilder`. -/
def SFBuilder.linesSize (b : SFBuilder) : Nat :=
  PForm.listFormSize b.lines

/-- Length of `b.lines` equals `b.steps.length`. -/
theorem SFBuilder.lines_length (b : SFBuilder) : b.lines.length = b.steps.length := by
  simp [SFBuilder.lines, sfRun_length]

/-- Append one validated `SFStep` onto an `SFBuilder`. -/
def SFBuilder.push (b : SFBuilder) (s : SFStep) (hv : s.isValid b.lines = true) : SFBuilder where
  steps := b.steps ++ [s]
  valid := by
    rw [sfStepsValid_append, b.valid]
    simp only [SFBuilder.lines] at hv
    simp only [sfStepsValid, hv, Bool.and_true]

private theorem sfBuilder_push_len (b : SFBuilder) (s : SFStep) (hv : s.isValid b.lines = true) :
    (b.push s hv).steps.length = b.steps.length + 1 := by
  simp [SFBuilder.push]

private theorem sfBuilder_push_lines (b : SFBuilder) (s : SFStep) (hv : s.isValid b.lines = true) :
    (b.push s hv).lines = b.lines ++ [s.formula b.lines] := by
  simp [SFBuilder.push, SFBuilder.lines, sfRun_append, sfRun]

private theorem sfBuilder_push_old (b : SFBuilder) (s : SFStep) (hv : s.isValid b.lines = true)
    {k : Nat} (hk : k < b.steps.length) :
    (b.push s hv).lines.getD k PForm.bot = b.lines.getD k PForm.bot := by
  rw [sfBuilder_push_lines, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (b.lines_length.symm ▸ hk)]

private theorem sfBuilder_push_new (b : SFBuilder) (s : SFStep) (hv : s.isValid b.lines = true) :
    (b.push s hv).lines.getD b.steps.length PForm.bot = s.formula b.lines := by
  rw [sfBuilder_push_lines, ← b.lines_length, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem sfBuilder_push_size (b : SFBuilder) (s : SFStep) (hv : s.isValid b.lines = true) :
    (b.push s hv).linesSize = b.linesSize + (s.formula b.lines).formSize := by
  simp [SFBuilder.linesSize, sfBuilder_push_lines, PForm.listFormSize]

private theorem sfAxK_val (b : SFBuilder) (φ ψ : PForm) :
    (SFStep.axK φ ψ).isValid b.lines = true := rfl

private theorem sfAxS_val (b : SFBuilder) (φ ψ χ : PForm) :
    (SFStep.axS φ ψ χ).isValid b.lines = true := rfl

private theorem sfAxDN_val (b : SFBuilder) (φ : PForm) :
    (SFStep.axDN φ).isValid b.lines = true := rfl

/-- Compile a `TSFDeriv φ` into a flat list of `SFStep`s starting at line index `off`. -/
def compileTSFToSF (off : Nat) : {φ : PForm} → TSFDeriv φ → List SFStep
  | _, .axK φ ψ => [.axK φ ψ]
  | _, .axS φ ψ χ => [.axS φ ψ χ]
  | _, .axDN φ => [.axDN φ]
  | _, .mp d₁ d₂ =>
      let s1 := compileTSFToSF off d₁
      let s2 := compileTSFToSF (off + s1.length) d₂
      s1 ++ s2 ++ [.mp (off + s1.length - 1) (off + s1.length + s2.length - 1)]
  | _, .subst σ d =>
      let s1 := compileTSFToSF off d
      s1 ++ [.subst (off + s1.length - 1) σ]

private theorem compileTSFToSF_spec :
    {φ : PForm} → (d : TSFDeriv φ) → ∀ (prev : List PForm),
      let ss := compileTSFToSF prev.length d
      ss.length = d.treeLines ∧
      sfStepsValid prev ss = true ∧
      (sfRun prev ss).getD (prev.length + ss.length - 1) PForm.bot = φ ∧
      PForm.listFormSize (sfRun prev ss) = PForm.listFormSize prev + d.treeSize
  | _, .axK φ ψ, prev => by
      refine ⟨rfl, by simp [compileTSFToSF, sfStepsValid, SFStep.isValid], ?_, ?_⟩
      · simp only [compileTSFToSF, sfRun, List.length_singleton]
        rw [show prev.length + 1 - 1 = prev.length by omega, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · simp [compileTSFToSF, sfRun, PForm.listFormSize, TSFDeriv.treeSize, SFStep.formula]
  | _, .axS φ ψ χ, prev => by
      refine ⟨rfl, by simp [compileTSFToSF, sfStepsValid, SFStep.isValid], ?_, ?_⟩
      · simp only [compileTSFToSF, sfRun, List.length_singleton]
        rw [show prev.length + 1 - 1 = prev.length by omega, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · simp [compileTSFToSF, sfRun, PForm.listFormSize, TSFDeriv.treeSize, SFStep.formula]
  | _, .axDN φ, prev => by
      refine ⟨rfl, by simp [compileTSFToSF, sfStepsValid, SFStep.isValid], ?_, ?_⟩
      · simp only [compileTSFToSF, sfRun, List.length_singleton]
        rw [show prev.length + 1 - 1 = prev.length by omega, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · simp [compileTSFToSF, sfRun, PForm.listFormSize, TSFDeriv.treeSize, SFStep.formula, PForm.neg]
  | B, @TSFDeriv.mp A _ d1 d2, prev => by
      let s1 := compileTSFToSF prev.length d1
      have h1 := compileTSFToSF_spec d1 prev
      let r1 := sfRun prev s1
      have hr1len : r1.length = prev.length + s1.length := by
        dsimp only [r1]; rw [sfRun_length]
      let s2 := compileTSFToSF (prev.length + s1.length) d2
      have h2 := compileTSFToSF_spec d2 r1
      rw [hr1len] at h2
      let r2 := sfRun r1 s2
      have hr2len : r2.length = prev.length + s1.length + s2.length := by
        dsimp only [r2]; rw [sfRun_length, hr1len]
      have hpos1 : 0 < s1.length := by rw [h1.1]; exact d1.treeLines_pos
      have hpos2 : 0 < s2.length := by rw [h2.1]; exact d2.treeLines_pos
      have hi1_lt_r1 : prev.length + s1.length - 1 < r1.length := by omega
      have hi1_lt_r2 : prev.length + s1.length - 1 < r2.length := by omega
      have hi2_lt_r2 : prev.length + s1.length + s2.length - 1 < r2.length := by omega
      have hg1 : r2.getD (prev.length + s1.length - 1) PForm.bot = A.imp B := by
        dsimp only [r2]
        rw [sfRun_getD_prefix r1 s2 _ hi1_lt_r1]
        exact h1.2.2.1
      have hg2 : r2.getD (prev.length + s1.length + s2.length - 1) PForm.bot = A := h2.2.2.1
      have hmpVal : (SFStep.mp (prev.length + s1.length - 1)
          (prev.length + s1.length + s2.length - 1)).isValid r2 = true := by
        dsimp only [SFStep.isValid]
        rw [hg1, hg2]; simp [hi1_lt_r2, hi2_lt_r2]
      have hmpForm : (SFStep.mp (prev.length + s1.length - 1)
          (prev.length + s1.length + s2.length - 1)).formula r2 = B := by
        dsimp only [SFStep.formula]; rw [hg1]
      have hrunAll : sfRun prev (compileTSFToSF prev.length (TSFDeriv.mp d1 d2)) = r2 ++ [B] := by
        simp only [compileTSFToSF, sfRun_append]
        change sfRun r2 [SFStep.mp (prev.length + s1.length - 1)
          (prev.length + s1.length + s2.length - 1)] = r2 ++ [B]
        simp only [sfRun, hmpForm]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [compileTSFToSF, List.length_append, List.length_singleton, TSFDeriv.treeLines]
        have := h1.1; have := h2.1; dsimp only [s1, s2] at *; omega
      · simp only [compileTSFToSF, sfStepsValid_append, sfRun_append, Bool.and_eq_true]
        refine ⟨⟨h1.2.1, h2.2.1⟩, ?_⟩
        change sfStepsValid r2 [SFStep.mp (prev.length + s1.length - 1)
          (prev.length + s1.length + s2.length - 1)] = true
        simp [sfStepsValid, hmpVal]
      · rw [hrunAll]
        have hidx : prev.length + (compileTSFToSF prev.length (TSFDeriv.mp d1 d2)).length - 1 = r2.length := by
          simp only [compileTSFToSF, List.length_append, List.length_singleton]
          dsimp only [s1, s2] at hr2len ⊢; omega
        rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · rw [hrunAll]
        have hsnoc : PForm.listFormSize (r2 ++ [B]) = PForm.listFormSize r2 + B.formSize := by
          simp [PForm.listFormSize]
        rw [hsnoc, h2.2.2.2, h1.2.2.2]
        simp only [TSFDeriv.treeSize]; omega
  | _, @TSFDeriv.subst A σ d, prev => by
      let s1 := compileTSFToSF prev.length d
      have h1 := compileTSFToSF_spec d prev
      let r1 := sfRun prev s1
      have hr1len : r1.length = prev.length + s1.length := by
        dsimp only [r1]; rw [sfRun_length]
      have hpos1 : 0 < s1.length := by rw [h1.1]; exact d.treeLines_pos
      have hi1_lt_r1 : prev.length + s1.length - 1 < r1.length := by omega
      have hg1 : r1.getD (prev.length + s1.length - 1) PForm.bot = A := h1.2.2.1
      have hsubVal : (SFStep.subst (prev.length + s1.length - 1) σ).isValid r1 = true := by
        simp only [SFStep.isValid, decide_eq_true_eq]; exact hi1_lt_r1
      have hsubForm : (SFStep.subst (prev.length + s1.length - 1) σ).formula r1 = A.subst σ := by
        dsimp only [SFStep.formula]; rw [hg1]
      have hrunAll : sfRun prev (compileTSFToSF prev.length (TSFDeriv.subst σ d)) =
          r1 ++ [A.subst σ] := by
        simp only [compileTSFToSF, sfRun_append]
        change sfRun r1 [SFStep.subst (prev.length + s1.length - 1) σ] = r1 ++ [A.subst σ]
        simp only [sfRun, hsubForm]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [compileTSFToSF, List.length_append, List.length_singleton, TSFDeriv.treeLines]
        have := h1.1; dsimp only [s1] at *; omega
      · simp only [compileTSFToSF, sfStepsValid_append, sfRun_append, Bool.and_eq_true]
        refine ⟨h1.2.1, ?_⟩
        change sfStepsValid r1 [SFStep.subst (prev.length + s1.length - 1) σ] = true
        simp [sfStepsValid, hsubVal]
      · rw [hrunAll]
        have hidx : prev.length + (compileTSFToSF prev.length (TSFDeriv.subst σ d)).length - 1 = r1.length := by
          simp only [compileTSFToSF, List.length_append, List.length_singleton]
          dsimp only [s1] at hr1len ⊢; omega
        rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · rw [hrunAll]
        have hsnoc : PForm.listFormSize (r1 ++ [A.subst σ]) =
            PForm.listFormSize r1 + (A.subst σ).formSize := by
          simp [PForm.listFormSize]
        rw [hsnoc, h1.2.2.2]
        simp only [TSFDeriv.treeSize]; omega

/-- Exact zero-overhead tree-to-DAG embedding `tSF ≤_p SF` preserving `proofLines` and `proofSize`. -/
def tsfToSF {φ : PForm} (d : TSFDeriv φ) : SFDeriv φ :=
  have hs := compileTSFToSF_spec d []
  { steps := compileTSFToSF 0 d
    valid := hs.2.1
    nonempty := List.ne_nil_of_length_pos (by
      have hlen : (compileTSFToSF 0 d).length = d.treeLines := hs.1
      rw [hlen]; exact d.treeLines_pos)
    last_eq := by simpa [List.length_nil, Nat.zero_add] using hs.2.2.1 }

/-- `tsfToSF` preserves `proofLines` identically. -/
theorem tsfToSF_proofLines {φ : PForm} (d : TSFDeriv φ) :
    (tsfToSF d).proofLines = d.treeLines :=
  (compileTSFToSF_spec d []).1

/-- `tsfToSF` preserves `proofSize` identically. -/
theorem tsfToSF_proofSize {φ : PForm} (d : TSFDeriv φ) :
    (tsfToSF d).proofSize = d.treeSize := by
  have h := (compileTSFToSF_spec d []).2.2.2
  simpa [tsfToSF, SFDeriv.proofSize, PForm.listFormSize] using h

/-! ## Section 4: Serial / Single-Branch Frege (`SerialFregeProof`) & `PForm`–`BForm` Bridge -/

/-- **Serial / Single-Branch Frege Proof (`SerialFregeProof`)** over `BForm`:
a right-linear deduction spine `A₀, A₀ → A₁, …, A_{m-1} → A_m` where each spine step applies Modus
Ponens to the unique running spine proof and a local transition subproof `trans`. -/
inductive SerialFregeProof : BForm → Type where
  | base {φ : BForm} (π : TreeFregeProof φ) : SerialFregeProof φ
  | step {φ ψ : BForm} (trans : TreeFregeProof (.imp φ ψ)) (prev : SerialFregeProof φ) :
      SerialFregeProof ψ

namespace SerialFregeProof

/-- Number of spine transitions in a `SerialFregeProof`. -/
def spineLen : {φ : BForm} → SerialFregeProof φ → Nat
  | _, .base _ => 0
  | _, .step _ prev => prev.spineLen + 1

/-- Exact tree-like symbol size of a `SerialFregeProof`. -/
def totalSize : {φ : BForm} → SerialFregeProof φ → Nat
  | _, .base π => π.treeSize
  | ψ, .step tr prev => ψ.bSize + tr.treeSize + prev.totalSize

/-- Maximum formula depth appearing anywhere in a `SerialFregeProof`. -/
def maxDepth : {φ : BForm} → SerialFregeProof φ → Nat
  | _, .base π => π.treeMaxDepth
  | ψ, .step tr prev => max ψ.bDepth (max tr.treeMaxDepth prev.maxDepth)

/-- Maximum symbol size of any single local transition (or base) along the spine. -/
def maxStepSize : {φ : BForm} → SerialFregeProof φ → Nat
  | _, .base π => π.treeSize
  | _, .step tr prev => max tr.treeSize prev.maxStepSize

/-- Exact size-preserving embedding of a `SerialFregeProof` into `TreeFregeProof`. -/
def toTree : {φ : BForm} → SerialFregeProof φ → TreeFregeProof φ
  | _, .base π => π
  | _, .step tr prev => .mp tr prev.toTree

/-- `toTree` preserves symbol size identically. -/
theorem toTree_treeSize : {φ : BForm} → (s : SerialFregeProof φ) →
    s.toTree.treeSize = s.totalSize
  | _, .base _ => rfl
  | _, .step _ prev => by simp only [toTree, TreeFregeProof.treeSize, totalSize, prev.toTree_treeSize]

/-- `toTree` preserves maximum formula depth identically. -/
theorem toTree_maxDepth : {φ : BForm} → (s : SerialFregeProof φ) →
    s.toTree.treeMaxDepth = s.maxDepth
  | _, .base _ => rfl
  | _, .step _ prev => by
      simp only [toTree, TreeFregeProof.treeMaxDepth, maxDepth, prev.toTree_maxDepth]

end SerialFregeProof

/-- **Soundness of Serial / Single-Branch Frege (`[propext, Quot.sound]`):**
every formula derivable by a `SerialFregeProof` is a propositional tautology. -/
theorem serialFrege_sound {φ : BForm} (s : SerialFregeProof φ) : φ.IsTautology :=
  treeFrege_sound s.toTree

/-! ### Exact `PForm` ↔ `BForm` Translation and Cubic `DAG → Tree` Frege on `PForm` -/

/-- Exact injection from `PForm` (`{var, bot, imp}`) into `BForm`. -/
def pformToBForm : PForm → BForm
  | .var v => .var v
  | .bot => .bot
  | .imp φ ψ => .imp (pformToBForm φ) (pformToBForm ψ)

/-- Linear-size projection from `BForm` back into `PForm` via derived connectives. -/
def bformToPForm : BForm → PForm
  | .var v => .var v
  | .bot => .bot
  | .top => .top
  | .neg φ => (bformToPForm φ).neg
  | .and φ ψ => (bformToPForm φ).and (bformToPForm ψ)
  | .or φ ψ => (bformToPForm φ).or (bformToPForm ψ)
  | .imp φ ψ => .imp (bformToPForm φ) (bformToPForm ψ)

/-- Exact round-trip identity `bformToPForm (pformToBForm φ) = φ`. -/
@[simp] theorem bformToPForm_pformToBForm : ∀ φ : PForm, bformToPForm (pformToBForm φ) = φ
  | .var _ => rfl
  | .bot => rfl
  | .imp φ ψ => by
      simp only [pformToBForm, bformToPForm,
        bformToPForm_pformToBForm φ, bformToPForm_pformToBForm ψ]

/-- `pformToBForm` preserves syntactic size identically. -/
@[simp] theorem bSize_pformToBForm : ∀ φ : PForm, (pformToBForm φ).bSize = φ.formSize
  | .var _ => rfl
  | .bot => rfl
  | .imp φ ψ => by
      simp only [pformToBForm, BForm.bSize, PForm.formSize,
        bSize_pformToBForm φ, bSize_pformToBForm ψ]
      omega

/-- `pformToBForm` preserves classical truth evaluation identically. -/
@[simp] theorem bEval_pformToBForm (ρ : Nat → Bool) : ∀ φ : PForm,
    (pformToBForm φ).bEval ρ = φ.eval ρ
  | .var _ => rfl
  | .bot => rfl
  | .imp φ ψ => by
      simp only [pformToBForm, BForm.bEval, PForm.eval,
        bEval_pformToBForm ρ φ, bEval_pformToBForm ρ ψ]

/-- `bformToPForm` expands syntactic size by at most a linear factor of `5`. -/
theorem formSize_bformToPForm_le : ∀ φ : BForm, (bformToPForm φ).formSize ≤ 5 * φ.bSize
  | .var _ => by simp [bformToPForm, PForm.formSize, BForm.bSize]
  | .bot => by simp [bformToPForm, PForm.formSize, BForm.bSize]
  | .top => by simp [bformToPForm, PForm.formSize_top, BForm.bSize]
  | .neg φ => by
      have h := formSize_bformToPForm_le φ
      simp only [bformToPForm, PForm.formSize_neg, BForm.bSize]; omega
  | .and φ ψ => by
      have h1 := formSize_bformToPForm_le φ
      have h2 := formSize_bformToPForm_le ψ
      simp only [bformToPForm, PForm.formSize_and, BForm.bSize]; omega
  | .or φ ψ => by
      have h1 := formSize_bformToPForm_le φ
      have h2 := formSize_bformToPForm_le ψ
      simp only [bformToPForm, PForm.formSize_or, BForm.bSize]; omega
  | .imp φ ψ => by
      have h1 := formSize_bformToPForm_le φ
      have h2 := formSize_bformToPForm_le ψ
      simp only [bformToPForm, PForm.formSize, BForm.bSize]; omega

/-- `bformToPForm` preserves classical truth evaluation identically. -/
@[simp] theorem eval_bformToPForm (ρ : Nat → Bool) : ∀ φ : BForm,
    (bformToPForm φ).eval ρ = φ.bEval ρ
  | .var _ => rfl
  | .bot => rfl
  | .top => rfl
  | .neg φ => by simp only [bformToPForm, PForm.eval_neg, BForm.bEval, eval_bformToPForm ρ φ]
  | .and φ ψ => by
      simp only [bformToPForm, PForm.eval_and, BForm.bEval,
        eval_bformToPForm ρ φ, eval_bformToPForm ρ ψ]
  | .or φ ψ => by
      simp only [bformToPForm, PForm.eval_or, BForm.bEval,
        eval_bformToPForm ρ φ, eval_bformToPForm ρ ψ]
  | .imp φ ψ => by
      simp only [bformToPForm, PForm.eval, BForm.bEval,
        eval_bformToPForm ρ φ, eval_bformToPForm ρ ψ]

/-! ### Linear Translation `GenFregeDeriv stdPFormRules [] φ → DAGFregeProof (pformToBForm φ)` -/

/-- Tree-like `BForm` derivation of implicational double-negation elimination `((A → ⊥) → ⊥) → A`. -/
private def bformImpDN (A : BForm) : TreeFregeProof (.imp (.imp (.imp A .bot) .bot) A) :=
  let P := BForm.neg A
  let Q := BForm.imp A .bot
  let H := BForm.imp Q .bot
  let d1 : TreeFregeProof (.imp H (.imp P .bot)) :=
    tfMP_under (tfSyl (.ax (.axK H P)) (.ax (.axS P Q .bot))) (tfWeaken H (.ax (.axNegE A)))
  tfSyl (tfSyl d1 (.ax (.axNegI P))) (.ax (.axDNE A))

private theorem bformImpDN_size_le (A : BForm) :
    (bformImpDN A).treeSize ≤ 450 * A.bSize + 600 := by
  dsimp only [bformImpDN]
  have h1 := tfSyl_size (tfSyl (tfMP_under (tfSyl (.ax (.axK (.imp (.imp A .bot) .bot) (.neg A)))
    (.ax (.axS (.neg A) (.imp A .bot) .bot)))
    (tfWeaken (.imp (.imp A .bot) .bot) (.ax (.axNegE A)))) (.ax (.axNegI (.neg A))))
    (.ax (.axDNE A))
  have h2 := tfSyl_size (tfMP_under (tfSyl (.ax (.axK (.imp (.imp A .bot) .bot) (.neg A)))
    (.ax (.axS (.neg A) (.imp A .bot) .bot)))
    (tfWeaken (.imp (.imp A .bot) .bot) (.ax (.axNegE A)))) (.ax (.axNegI (.neg A)))
  have h3 := tfMP_under_size (tfSyl (.ax (.axK (.imp (.imp A .bot) .bot) (.neg A)))
    (.ax (.axS (.neg A) (.imp A .bot) .bot)))
    (tfWeaken (.imp (.imp A .bot) .bot) (.ax (.axNegE A)))
  have h4 := tfSyl_size (.ax (.axK (.imp (.imp A .bot) .bot) (.neg A)))
    (.ax (.axS (.neg A) (.imp A .bot) .bot))
  have h5 := tfWeaken_size (.imp (.imp A .bot) .bot) (.ax (.axNegE A))
  simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3 h4 h5
  omega

private abbrev dagBGet (B : DAGBuilder) (i : Nat) : Option BForm :=
  let L := B.steps.map DAGStep.formula
  L[i]?

private theorem dagBuilder_pushAx_size (B : DAGBuilder) (a : FregeAxiom) :
    (B.pushAx a).1.size = B.size + a.formula.bSize := by
  simp [DAGBuilder.pushAx, DAGBuilder.size, DAGStep.formula]

private theorem dagBuilder_pushMP_size (B : DAGBuilder) (i j : Nat) (ant concl : BForm)
    (hi : dagBGet B i = some (.imp ant concl))
    (hj : dagBGet B j = some ant) :
    (B.pushMP i j ant concl hi hj).1.size = B.size + concl.bSize := by
  simp [DAGBuilder.pushMP, DAGBuilder.size, DAGStep.formula]

private theorem dagBuilder_pushAx_preserve (B : DAGBuilder) (a : FregeAxiom)
    {k : Nat} {x : BForm} (hk : dagBGet B k = some x) :
    dagBGet (B.pushAx a).1 k = some x := by
  dsimp only [dagBGet, DAGBuilder.pushAx]; rw [List.map_append]; exact getElem?_append_preserve _ _ hk

private theorem dagBuilder_pushMP_preserve (B : DAGBuilder) (i j : Nat) (ant concl : BForm)
    (hi : dagBGet B i = some (.imp ant concl))
    (hj : dagBGet B j = some ant)
    {k : Nat} {x : BForm} (hk : dagBGet B k = some x) :
    dagBGet (B.pushMP i j ant concl hi hj).1 k = some x := by
  dsimp only [dagBGet, DAGBuilder.pushMP]; rw [List.map_append]; exact getElem?_append_preserve _ _ hk

private theorem dagBuilder_embedTree_preserve (B : DAGBuilder) {φ : BForm} (π : TreeFregeProof φ)
    {k : Nat} {x : BForm} (hk : dagBGet B k = some x) :
    dagBGet (B.embedTree π).1 k = some x := by
  dsimp only [dagBGet, DAGBuilder.embedTree, DAGBuilder.appendProof]
  rw [List.map_append]; exact getElem?_append_preserve _ _ hk

private theorem stdPForm_formula_0 (ps : List Nat) (σ : Nat → pformLang.Form) :
    ((GenFregeStep.rule (L := pformLang) 0 ps σ).formula stdPFormRules : PForm) =
      (σ 0 : PForm).imp ((σ 1 : PForm).imp (σ 0 : PForm)) := rfl

private theorem stdPForm_formula_1 (ps : List Nat) (σ : Nat → pformLang.Form) :
    ((GenFregeStep.rule (L := pformLang) 1 ps σ).formula stdPFormRules : PForm) =
      ((σ 0 : PForm).imp ((σ 1 : PForm).imp (σ 2 : PForm))).imp
        (((σ 0 : PForm).imp (σ 1 : PForm)).imp ((σ 0 : PForm).imp (σ 2 : PForm))) := rfl

private theorem stdPForm_formula_2 (ps : List Nat) (σ : Nat → pformLang.Form) :
    ((GenFregeStep.rule (L := pformLang) 2 ps σ).formula stdPFormRules : PForm) =
      (σ 0 : PForm).neg.neg.imp (σ 0 : PForm) := rfl

private theorem stdPForm_formula_3 (ps : List Nat) (σ : Nat → pformLang.Form) :
    ((GenFregeStep.rule (L := pformLang) 3 ps σ).formula stdPFormRules : PForm) = (σ 1 : PForm) := rfl

private def compileStdPFormStep (s : GenFregeStep pformLang) (prev : List pformLang.Form)
    (hval : s.isValid [] stdPFormRules prev = true)
    (B : DAGBuilder) (idxMap : List Nat)
    (hinv : ∀ k < prev.length,
      dagBGet B (idxMap.getD k 0) =
        some (pformToBForm (prev.getD k pformLang.botForm))) :
    { p : DAGBuilder × Nat //
      (∀ k < prev.length,
        dagBGet p.1 (idxMap.getD k 0) =
          some (pformToBForm (prev.getD k pformLang.botForm))) ∧
      dagBGet p.1 p.2 = some (pformToBForm (s.formula stdPFormRules)) ∧
      p.1.size ≤ B.size + 450 * pformLang.formSize (s.formula stdPFormRules) } := by
  let prevP : List PForm := prev
  cases s with
  | hyp φ =>
      let φP : PForm := φ
      have hmem : φP ∈ ([] : List PForm) :=
        of_decide_eq_true (show decide (φP ∈ ([] : List PForm)) = true from hval)
      exact False.elim (List.not_mem_nil hmem)
  | rule idx ps σ =>
      match idx with
      | 0 =>
          let s0 : PForm := σ 0; let s1 : PForm := σ 1
          let A := pformToBForm s0; let C := pformToBForm s1
          let res := B.pushAx (.axK A C)
          refine ⟨res, fun k hk => dagBuilder_pushAx_preserve B _ (hinv k hk), ?_, ?_⟩
          · change dagBGet res.1 res.2 = some (pformToBForm (s0.imp (s1.imp s0)))
            exact B.pushAx_getElem? (.axK A C)
          · change res.1.size ≤ B.size + 450 * (s0.imp (s1.imp s0)).formSize
            rw [dagBuilder_pushAx_size]
            simp only [FregeAxiom.formula, BForm.bSize, PForm.formSize, A, C, bSize_pformToBForm]
            omega
      | 1 =>
          let s0 : PForm := σ 0; let s1 : PForm := σ 1; let s2 : PForm := σ 2
          let A := pformToBForm s0; let C := pformToBForm s1; let D := pformToBForm s2
          let res := B.pushAx (.axS A C D)
          refine ⟨res, fun k hk => dagBuilder_pushAx_preserve B _ (hinv k hk), ?_, ?_⟩
          · change dagBGet res.1 res.2 =
              some (pformToBForm ((s0.imp (s1.imp s2)).imp ((s0.imp s1).imp (s0.imp s2))))
            exact B.pushAx_getElem? (.axS A C D)
          · change res.1.size ≤
              B.size + 450 * ((s0.imp (s1.imp s2)).imp ((s0.imp s1).imp (s0.imp s2))).formSize
            rw [dagBuilder_pushAx_size]
            simp only [FregeAxiom.formula, BForm.bSize, PForm.formSize, A, C, D, bSize_pformToBForm]
            omega
      | 2 =>
          let s0 : PForm := σ 0
          let A := pformToBForm s0
          let res := B.embedTree (bformImpDN A)
          refine ⟨res, fun k hk => dagBuilder_embedTree_preserve B _ (hinv k hk), ?_, ?_⟩
          · change dagBGet res.1 res.2 = some (pformToBForm (s0.neg.neg.imp s0))
            exact B.embedTree_getElem? (bformImpDN A)
          · change res.1.size ≤ B.size + 450 * (s0.neg.neg.imp s0).formSize
            rw [B.embedTree_size]
            have hdn := bformImpDN_size_le A
            have hbA : A.bSize = s0.formSize := bSize_pformToBForm s0
            have hsz : (s0.neg.neg.imp s0).formSize = 2 * s0.formSize + 5 := by
              simp only [PForm.neg, PForm.formSize]; omega
            omega
      | 3 =>
          have h0 := hval
          dsimp only [GenFregeStep.isValid] at h0
          have hr3 : stdPFormRules[3]'(by decide) =
              { premises := [(PForm.var 0).imp (PForm.var 1), PForm.var 0],
                concl := PForm.var 1 } := rfl
          simp only [show (3 : Nat) < stdPFormRules.length by decide, ↓reduceDIte, hr3,
            Bool.and_eq_true] at h0
          rcases h0 with ⟨hlen3, hall⟩
          match ps with
          | [i0, i1] =>
              simp only [List.zip, List.zipWith, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true, pformLang, PForm.subst] at hall
              have hi0 : i0 < prevP.length := of_decide_eq_true hall.1.1
              have hi1 : i1 < prevP.length := of_decide_eq_true hall.2.1
              let s0 : PForm := σ 0
              let s1 : PForm := σ 1
              have hg0 : prevP.getD i0 PForm.bot = s0.imp s1 :=
                of_decide_eq_true (show decide (prevP.getD i0 PForm.bot = s0.imp s1) = true from hall.1.2)
              have hg1 : prevP.getD i1 PForm.bot = s0 :=
                of_decide_eq_true (show decide (prevP.getD i1 PForm.bot = s0) = true from hall.2.2)
              have hbi0 : dagBGet B (idxMap.getD i0 0) =
                  some (.imp (pformToBForm s0) (pformToBForm s1)) := by
                have h := hinv i0 hi0
                change dagBGet B (idxMap.getD i0 0) = some (pformToBForm (prevP.getD i0 PForm.bot)) at h
                rw [hg0] at h; exact h
              have hbi1 : dagBGet B (idxMap.getD i1 0) = some (pformToBForm s0) := by
                have h := hinv i1 hi1
                change dagBGet B (idxMap.getD i1 0) = some (pformToBForm (prevP.getD i1 PForm.bot)) at h
                rw [hg1] at h; exact h
              let res := B.pushMP (idxMap.getD i0 0) (idxMap.getD i1 0)
                (pformToBForm s0) (pformToBForm s1) hbi0 hbi1
              refine ⟨res, fun k hk => dagBuilder_pushMP_preserve B _ _ _ _ hbi0 hbi1 (hinv k hk),
                ?_, ?_⟩
              · change dagBGet res.1 res.2 = some (pformToBForm s1)
                exact B.pushMP_getElem? (idxMap.getD i0 0) (idxMap.getD i1 0)
                  (pformToBForm s0) (pformToBForm s1) hbi0 hbi1
              · change res.1.size ≤ B.size + 450 * s1.formSize
                rw [dagBuilder_pushMP_size, bSize_pformToBForm]
                omega
          | [] | [_] | _ :: _ :: _ :: _ => cases hlen3
      | idx + 4 =>
          have h0 := hval
          dsimp only [GenFregeStep.isValid] at h0
          have hge : ¬ (idx + 4 < stdPFormRules.length) := by
            simp only [stdPFormRules, List.length_cons, List.length_nil]; omega
          simp only [hge, ↓reduceDIte] at h0
          exact False.elim (Bool.false_ne_true h0)

private theorem langListFormSize_snoc_pform (prev : List pformLang.Form) (x : pformLang.Form) :
    langListFormSize (prev ++ [x]) = langListFormSize prev + pformLang.formSize x := by
  simp [langListFormSize]

private theorem compileStdPFormExtendInv (s : GenFregeStep pformLang) (prev : List pformLang.Form)
    (B' : DAGBuilder) (idxMap : List Nat) (newIdx : Nat)
    (hOld : ∀ k < prev.length,
      dagBGet B' (idxMap.getD k 0) =
        some (pformToBForm (prev.getD k pformLang.botForm)))
    (hNew : dagBGet B' newIdx = some (pformToBForm (s.formula stdPFormRules))) :
    let nextIdxMap : List Nat :=
      idxMap.take prev.length ++ List.replicate (prev.length - idxMap.length) 0 ++ [newIdx]
    ∀ k < (prev ++ [s.formula stdPFormRules]).length,
      dagBGet B' (nextIdxMap.getD k 0) =
        some (pformToBForm ((prev ++ [s.formula stdPFormRules]).getD k pformLang.botForm)) := by
  intro nextIdxMap k hk
  have hNextLen : (idxMap.take prev.length ++ List.replicate (prev.length - idxMap.length) 0).length =
      prev.length := by
    simp only [List.length_append, List.length_take, List.length_replicate]; omega
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < prev.length
  · have hgetIdx : nextIdxMap.getD k 0 = idxMap.getD k 0 := by
      dsimp only [nextIdxMap]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      by_cases hki : k < idxMap.length
      · rw [List.getElem?_append_left (by rw [List.length_take]; omega),
          List.getElem?_take_of_lt hlt, List.getD_eq_getElem?_getD]
      · rw [List.getElem?_append_right (by rw [List.length_take]; omega)]
        have hrep : k - (idxMap.take prev.length).length < prev.length - idxMap.length := by
          rw [List.length_take]; omega
        rw [List.getElem?_replicate_of_lt hrep, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    have hgetPrev : (prev ++ [s.formula stdPFormRules]).getD k pformLang.botForm =
        prev.getD k pformLang.botForm := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getD_eq_getElem?_getD]
    rw [hgetIdx, hgetPrev]
    exact hOld k hlt
  · have heq : k = prev.length := by omega
    subst heq
    have hgetIdx : nextIdxMap.getD prev.length 0 = newIdx := by
      dsimp only [nextIdxMap]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        hNextLen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have hgetPrev : (prev ++ [s.formula stdPFormRules]).getD prev.length pformLang.botForm =
        s.formula stdPFormRules := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rw [hgetIdx, hgetPrev]
    exact hNew

private theorem compileStdPFormCombineBound (s : GenFregeStep pformLang)
    (ss : List (GenFregeStep pformLang)) (prev : List pformLang.Form) (B B1 B2 : DAGBuilder)
    (hst : B1.size ≤ B.size + 450 * pformLang.formSize (s.formula stdPFormRules))
    (htot : B2.size + 450 * langListFormSize (prev ++ [s.formula stdPFormRules]) ≤
      B1.size + 450 * langListFormSize (genFregeRun stdPFormRules (prev ++ [s.formula stdPFormRules]) ss)) :
    B2.size + 450 * langListFormSize prev ≤
      B.size + 450 * langListFormSize (genFregeRun stdPFormRules prev (s :: ss)) := by
  have hsnoc := langListFormSize_snoc_pform prev (s.formula stdPFormRules)
  dsimp only [genFregeRun]
  omega

private theorem genFregeStepsValid_cons_split (s : GenFregeStep pformLang)
    (ss : List (GenFregeStep pformLang)) (prev : List pformLang.Form)
    (hval : genFregeStepsValid [] stdPFormRules prev (s :: ss) = true) :
    s.isValid [] stdPFormRules prev = true ∧
      genFregeStepsValid [] stdPFormRules (prev ++ [s.formula stdPFormRules]) ss = true := by
  simpa only [genFregeStepsValid, Bool.and_eq_true] using hval

private def compileStdPFormLoopTight :
    (ss : List (GenFregeStep pformLang)) → (prev : List pformLang.Form) →
    genFregeStepsValid [] stdPFormRules prev ss = true →
    (B : DAGBuilder) → (idxMap : List Nat) →
    (∀ k < prev.length,
      dagBGet B (idxMap.getD k 0) =
        some (pformToBForm (prev.getD k pformLang.botForm))) →
    { r : DAGBuilder × List Nat //
      (∀ k < (genFregeRun stdPFormRules prev ss).length,
        dagBGet r.1 (r.2.getD k 0) =
          some (pformToBForm ((genFregeRun stdPFormRules prev ss).getD k pformLang.botForm))) ∧
      r.1.size + 450 * langListFormSize prev ≤
        B.size + 450 * langListFormSize (genFregeRun stdPFormRules prev ss) }
  | [], _, _, B, idxMap, hinv =>
      ⟨(B, idxMap), hinv, Nat.le_refl _⟩
  | s :: ss, prev, hval, B, idxMap, hinv =>
      let hvSplit := genFregeStepsValid_cons_split s ss prev hval
      let hStep := compileStdPFormStep s prev hvSplit.1 B idxMap hinv
      let nextIdxMap : List Nat :=
        idxMap.take prev.length ++ List.replicate (prev.length - idxMap.length) 0 ++ [hStep.1.2]
      let hNextInv := compileStdPFormExtendInv s prev hStep.1.1 idxMap hStep.1.2 hStep.2.1 hStep.2.2.1
      let recRes := compileStdPFormLoopTight ss (prev ++ [s.formula stdPFormRules]) hvSplit.2
        hStep.1.1 nextIdxMap hNextInv
      ⟨recRes.1, recRes.2.1,
        compileStdPFormCombineBound s ss prev B hStep.1.1 recRes.1.1 hStep.2.2.2 recRes.2.2⟩

/-- Linear-size compilation from any closed `GenFregeDeriv stdPFormRules [] goal` to a
`DAGFregeProof (pformToBForm goal)` over `BForm`. -/
def dagPFormToDAGBForm {goal : PForm} (π : GenFregeDeriv stdPFormRules [] goal) :
    { π' : DAGFregeProof (pformToBForm goal) // π'.dagSize ≤ 500 * π.proofSize + 20 } := by
  let res := compileStdPFormLoopTight π.steps [] π.valid DAGBuilder.empty [] (fun _ h => by cases h)
  let run := genFregeRun stdPFormRules [] π.steps
  have hrunLen : run.length = π.steps.length := by
    dsimp only [run]; rw [genFregeRun_length, List.length_nil, Nat.zero_add]
  have hlastLt : π.steps.length - 1 < run.length := by
    have := List.length_pos_of_ne_nil π.nonempty; omega
  have hgoalAt := res.2.1 (π.steps.length - 1) hlastLt
  change dagBGet res.1.1 (res.1.2.getD (π.steps.length - 1) 0) =
    some (pformToBForm (run.getD (π.steps.length - 1) pformLang.botForm)) at hgoalAt
  rw [show run.getD (π.steps.length - 1) pformLang.botForm = goal from π.last_eq] at hgoalAt
  let kGoal := res.1.2.getD (π.steps.length - 1) 0
  let pId := res.1.1.embedTree (tfId (pformToBForm goal))
  have hgoalAt' : dagBGet pId.1 kGoal = some (pformToBForm goal) :=
    dagBuilder_embedTree_preserve res.1.1 _ hgoalAt
  have hIdAt : dagBGet pId.1 pId.2 =
      some (.imp (pformToBForm goal) (pformToBForm goal)) :=
    res.1.1.embedTree_getElem? (tfId (pformToBForm goal))
  let pEnd := pId.1.pushMP pId.2 kGoal (pformToBForm goal) (pformToBForm goal) hIdAt hgoalAt'
  have hne : pEnd.1.steps ≠ [] := by
    dsimp only [pEnd, DAGBuilder.pushMP]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : (pEnd.1.steps.getLast hne).formula = pformToBForm goal := by
    dsimp only [pEnd, DAGBuilder.pushMP]
    rw [List.getLast_append_singleton]; rfl
  refine ⟨pEnd.1.toProof hne hlast, ?_⟩
  have hgoalLe : goal.formSize ≤ π.proofSize := by
    have hmem : run[π.steps.length - 1]'hlastLt ∈ run := List.getElem_mem hlastLt
    have heq : run[π.steps.length - 1]'hlastLt = goal := by
      simpa [run, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlastLt] using π.last_eq
    rw [heq] at hmem
    have hsum : goal.formSize ∈ (run : List PForm).map PForm.formSize :=
      List.mem_map.mpr ⟨goal, hmem, rfl⟩
    exact nat_le_sum_of_mem hsum
  have hszEnd : pEnd.1.size = res.1.1.size + (tfId (pformToBForm goal)).treeSize +
      (pformToBForm goal).bSize := by
    dsimp only [pEnd, pId]
    rw [dagBuilder_pushMP_size, res.1.1.embedTree_size]
  have hszRes : res.1.1.size ≤ 450 * π.proofSize := by
    have h := res.2.2
    change res.1.1.size + 450 * 0 ≤ 0 + 450 * π.proofSize at h
    omega
  have hszId := tfId_size (pformToBForm goal)
  have hdagEq : (pEnd.1.toProof hne hlast).dagSize = pEnd.1.size := rfl
  rw [hdagEq, hszEnd, bSize_pformToBForm] at *
  omega

/-! ### Linear Translation `TreeFregeProof φ → FDeriv [] (bformToPForm φ)` -/

private def cComp (A B C : PForm) :
    FDeriv [] ((B.imp C).imp ((A.imp B).imp (A.imp C))) :=
  fDeriv_comp (.axS [] A B C) (.axK [] (B.imp C) A)

private def cFlip {P Q R : PForm} (d : FDeriv [] (P.imp (Q.imp R))) :
    FDeriv [] (Q.imp (P.imp R)) :=
  fDeriv_comp (.mp (.axS [] P Q R) d) (.axK [] Q P)

private def cSwap (A B : PForm) : FDeriv [] (A.imp ((A.imp B).imp B)) :=
  cFlip (fDeriv_id [] (A.imp B))

private def cLiftBin (G : PForm) {P Q R : PForm} (d : FDeriv [] (P.imp (Q.imp R))) :
    FDeriv [] ((G.imp P).imp ((G.imp Q).imp (G.imp R))) :=
  fDeriv_comp (.axS [] G Q R) (.mp (.axS [] G P (Q.imp R)) (fDeriv_liftImp G d))

private def pformSchemaAndI :
    FDeriv [] ((PForm.var 0).imp ((PForm.var 1).imp ((PForm.var 0).and (PForm.var 1)))) :=
  let A := PForm.var 0; let B := PForm.var 1; let H := A.imp (B.imp PForm.bot)
  let d2 := fDeriv_comp (cComp H (B.imp PForm.bot) PForm.bot) (cSwap B PForm.bot)
  fDeriv_comp (cFlip d2) (cSwap A (B.imp PForm.bot))

private def pformSchemaAndEL :
    FDeriv [] (((PForm.var 0).and (PForm.var 1)).imp (PForm.var 0)) :=
  let A := PForm.var 0; let B := PForm.var 1
  let d1 := FDeriv.mp (cComp A PForm.bot B.neg) (fDeriv_efq [] B.neg)
  fDeriv_comp (.axDN [] A) (.mp (cFlip (cComp A.neg (A.imp B.neg) PForm.bot)) d1)

private def pformSchemaAndER :
    FDeriv [] (((PForm.var 0).and (PForm.var 1)).imp (PForm.var 1)) :=
  let A := PForm.var 0; let B := PForm.var 1
  fDeriv_comp (.axDN [] B) (.mp (cFlip (cComp B.neg (A.imp B.neg) PForm.bot)) (.axK [] B.neg A))

private def pformSchemaOrIL :
    FDeriv [] ((PForm.var 0).imp ((PForm.var 0).or (PForm.var 1))) :=
  let A := PForm.var 0; let B := PForm.var 1
  fDeriv_comp (.mp (cComp A.neg PForm.bot B) (fDeriv_efq [] B)) (cSwap A PForm.bot)

private def pformSchemaOrE :
    FDeriv [] (((PForm.var 0).imp (PForm.var 2)).imp
      (((PForm.var 1).imp (PForm.var 2)).imp (((PForm.var 0).or (PForm.var 1)).imp (PForm.var 2)))) :=
  let A := PForm.var 0; let B := PForm.var 1; let C := PForm.var 2
  -- First prove `(A → C) → (¬A → C) → C` directly without `fDeriv_deduction_cons`:
  let dContA : FDeriv [] ((A.imp C).imp (C.neg.imp A.neg)) := cFlip (cComp A C PForm.bot)
  let dContNA : FDeriv [] ((A.neg.imp C).imp (C.neg.imp A.neg.neg)) := cFlip (cComp A.neg C PForm.bot)
  let dComb : FDeriv [] ((C.neg.imp A.neg).imp ((C.neg.imp A.neg.neg).imp (C.neg.imp PForm.bot))) :=
    cFlip (.axS [] C.neg A.neg PForm.bot)
  let dCases1 : FDeriv [] ((A.imp C).imp ((A.neg.imp C).imp C.neg.neg)) :=
    fDeriv_comp (.mp (cFlip (cComp (A.neg.imp C) (C.neg.imp A.neg.neg) C.neg.neg)) dContNA)
      (fDeriv_comp dComb dContA)
  let dCases : FDeriv [] ((A.imp C).imp ((A.neg.imp C).imp C)) :=
    fDeriv_comp (cComp (A.neg.imp C) C.neg.neg C |>.mp (.axDN [] C)) dCases1
  -- Now compose with `cComp A.neg B C : (B → C) → (¬A → B) → (¬A → C)`:
  let dLift : FDeriv [] (((A.neg.imp C).imp C).imp (((B.imp C).imp ((A.neg.imp B).imp C)))) :=
    cFlip (fDeriv_comp (cFlip (cComp (A.neg.imp B) (A.neg.imp C) C)) (cComp A.neg B C))
  fDeriv_comp dLift dCases

private def pformSchemaBound : Nat := 20000

private theorem pformSchemaAndI_le : pformSchemaAndI.treeSize ≤ pformSchemaBound := by decide
private theorem pformSchemaAndEL_le : pformSchemaAndEL.treeSize ≤ pformSchemaBound := by decide
private theorem pformSchemaAndER_le : pformSchemaAndER.treeSize ≤ pformSchemaBound := by decide
private theorem pformSchemaOrIL_le : pformSchemaOrIL.treeSize ≤ pformSchemaBound := by decide
private theorem pformSchemaOrE_le : pformSchemaOrE.treeSize ≤ pformSchemaBound := by decide

/-- Constant linear factor for translating `TreeFregeProof` over `BForm` into `FDeriv` over `PForm`. -/
def bformToPFormTreeConst : Nat := 5 * pformSchemaBound + 5

private def translateBFormAx (a : FregeAxiom) : FDeriv [] (bformToPForm a.formula) :=
  match a with
  | .axK φ ψ => .axK [] (bformToPForm φ) (bformToPForm ψ)
  | .axS φ ψ χ => .axS [] (bformToPForm φ) (bformToPForm ψ) (bformToPForm χ)
  | .axTop => fDeriv_id [] PForm.bot
  | .axBotE φ => fDeriv_efq [] (bformToPForm φ)
  | .axNegI φ => fDeriv_id [] (bformToPForm φ).neg
  | .axNegE φ => fDeriv_id [] (bformToPForm φ).neg
  | .axDNE φ => .axDN [] (bformToPForm φ)
  | .axAndI φ ψ =>
      pformSchemaAndI.subst (fun v => if v = 0 then bformToPForm φ else bformToPForm ψ)
  | .axAndEL φ ψ =>
      pformSchemaAndEL.subst (fun v => if v = 0 then bformToPForm φ else bformToPForm ψ)
  | .axAndER φ ψ =>
      pformSchemaAndER.subst (fun v => if v = 0 then bformToPForm φ else bformToPForm ψ)
  | .axOrIL φ ψ =>
      pformSchemaOrIL.subst (fun v => if v = 0 then bformToPForm φ else bformToPForm ψ)
  | .axOrIR φ ψ => .axK [] (bformToPForm ψ) (bformToPForm φ).neg
  | .axOrE φ ψ χ =>
      pformSchemaOrE.subst (fun v =>
        if v = 0 then bformToPForm φ else if v = 1 then bformToPForm ψ else bformToPForm χ)

private theorem translateBFormAx_size_le (a : FregeAxiom) :
    (translateBFormAx a).treeSize ≤ bformToPFormTreeConst * a.formula.bSize := by
  have hsub2 : ∀ {F : PForm} (d : FDeriv [] F) (hd : d.treeSize ≤ pformSchemaBound) (φ ψ : BForm)
      (hφ : φ.bSize ≤ a.formula.bSize) (hψ : ψ.bSize ≤ a.formula.bSize),
      (d.subst (fun v => if v = 0 then bformToPForm φ else bformToPForm ψ)).treeSize ≤
        bformToPFormTreeConst * a.formula.bSize := by
    intro F d hd φ ψ hφ hψ
    have hMpos : 1 ≤ 5 * a.formula.bSize := by have := a.formula.bSize_pos; omega
    have hσ : ∀ v, (if v = 0 then bformToPForm φ else bformToPForm ψ).formSize ≤
        5 * a.formula.bSize := by
      intro v; split
      · exact Nat.le_trans (formSize_bformToPForm_le φ) (Nat.mul_le_mul_left 5 hφ)
      · exact Nat.le_trans (formSize_bformToPForm_le ψ) (Nat.mul_le_mul_left 5 hψ)
    have h1 := FDeriv.treeSize_subst_le _ d (5 * a.formula.bSize) hMpos hσ
    have h2 : d.treeSize * (5 * a.formula.bSize) ≤ pformSchemaBound * (5 * a.formula.bSize) :=
      Nat.mul_le_mul_right _ hd
    have h3 : pformSchemaBound * (5 * a.formula.bSize) ≤ bformToPFormTreeConst * a.formula.bSize := by
      rw [← Nat.mul_assoc, Nat.mul_comm pformSchemaBound 5]
      exact Nat.mul_le_mul_right _ (by dsimp only [bformToPFormTreeConst]; omega)
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)
  cases a with
  | axK φ ψ =>
      have h := formSize_bformToPForm_le (FregeAxiom.axK φ ψ).formula
      simp only [translateBFormAx, FDeriv.treeSize, FregeAxiom.formula, bformToPForm] at h ⊢
      have hc : 5 ≤ bformToPFormTreeConst := by dsimp only [bformToPFormTreeConst]; omega
      exact Nat.le_trans h (Nat.mul_le_mul_right _ hc)
  | axS φ ψ χ =>
      have h := formSize_bformToPForm_le (FregeAxiom.axS φ ψ χ).formula
      simp only [translateBFormAx, FDeriv.treeSize, FregeAxiom.formula, bformToPForm] at h ⊢
      have hc : 5 ≤ bformToPFormTreeConst := by dsimp only [bformToPFormTreeConst]; omega
      exact Nat.le_trans h (Nat.mul_le_mul_right _ hc)
  | axDNE φ =>
      have h := formSize_bformToPForm_le (FregeAxiom.axDNE φ).formula
      simp only [translateBFormAx, FDeriv.treeSize, FregeAxiom.formula, bformToPForm, PForm.neg] at h ⊢
      have hc : 5 ≤ bformToPFormTreeConst := by dsimp only [bformToPFormTreeConst]; omega
      exact Nat.le_trans h (Nat.mul_le_mul_right _ hc)
  | axOrIR φ ψ =>
      have h := formSize_bformToPForm_le (FregeAxiom.axOrIR φ ψ).formula
      simp only [translateBFormAx, FDeriv.treeSize, FregeAxiom.formula, bformToPForm, PForm.or] at h ⊢
      have hc : 5 ≤ bformToPFormTreeConst := by dsimp only [bformToPFormTreeConst]; omega
      exact Nat.le_trans h (Nat.mul_le_mul_right _ hc)
  | axTop =>
      have h := fDeriv_id_treeSize_le [] PForm.bot
      change (fDeriv_id [] PForm.bot).treeSize ≤ bformToPFormTreeConst * (FregeAxiom.axTop).formula.bSize
      simp only [FregeAxiom.formula, BForm.bSize, PForm.formSize,
        bformToPFormTreeConst, pformSchemaBound] at *
      omega
  | axBotE φ =>
      have h1 := fDeriv_efq_treeSize_le [] (bformToPForm φ)
      have h2 := formSize_bformToPForm_le φ
      change (fDeriv_efq [] (bformToPForm φ)).treeSize ≤
        bformToPFormTreeConst * (FregeAxiom.axBotE φ).formula.bSize
      simp only [FregeAxiom.formula, BForm.bSize, bformToPFormTreeConst, pformSchemaBound]
      omega
  | axNegI φ =>
      have h1 := fDeriv_id_treeSize_le [] (bformToPForm φ).neg
      have h2 := formSize_bformToPForm_le φ
      simp only [PForm.formSize_neg] at h1
      change (fDeriv_id [] (bformToPForm φ).neg).treeSize ≤
        bformToPFormTreeConst * (FregeAxiom.axNegI φ).formula.bSize
      simp only [FregeAxiom.formula, BForm.bSize, bformToPFormTreeConst, pformSchemaBound]
      omega
  | axNegE φ =>
      have h1 := fDeriv_id_treeSize_le [] (bformToPForm φ).neg
      have h2 := formSize_bformToPForm_le φ
      simp only [PForm.formSize_neg] at h1
      change (fDeriv_id [] (bformToPForm φ).neg).treeSize ≤
        bformToPFormTreeConst * (FregeAxiom.axNegE φ).formula.bSize
      simp only [FregeAxiom.formula, BForm.bSize, bformToPFormTreeConst, pformSchemaBound]
      omega
  | axAndI φ ψ =>
      exact hsub2 pformSchemaAndI pformSchemaAndI_le φ ψ
        (by simp [FregeAxiom.formula, BForm.bSize]; omega)
        (by simp [FregeAxiom.formula, BForm.bSize]; omega)
  | axAndEL φ ψ =>
      exact hsub2 pformSchemaAndEL pformSchemaAndEL_le φ ψ
        (by simp [FregeAxiom.formula, BForm.bSize]; omega)
        (by simp [FregeAxiom.formula, BForm.bSize]; omega)
  | axAndER φ ψ =>
      exact hsub2 pformSchemaAndER pformSchemaAndER_le φ ψ
        (by simp [FregeAxiom.formula, BForm.bSize]; omega)
        (by simp [FregeAxiom.formula, BForm.bSize]; omega)
  | axOrIL φ ψ =>
      exact hsub2 pformSchemaOrIL pformSchemaOrIL_le φ ψ
        (by simp [FregeAxiom.formula, BForm.bSize]; omega)
        (by simp [FregeAxiom.formula, BForm.bSize]; omega)
  | axOrE φ ψ χ =>
      have hMpos : 1 ≤ 5 * (FregeAxiom.axOrE φ ψ χ).formula.bSize := by
        have := (FregeAxiom.axOrE φ ψ χ).formula.bSize_pos; omega
      have hσ : ∀ v, (if v = 0 then bformToPForm φ else if v = 1 then bformToPForm ψ else
          bformToPForm χ).formSize ≤ 5 * (FregeAxiom.axOrE φ ψ χ).formula.bSize := by
        intro v
        have hφ : φ.bSize ≤ (FregeAxiom.axOrE φ ψ χ).formula.bSize := by
          simp [FregeAxiom.formula, BForm.bSize]; omega
        have hψ : ψ.bSize ≤ (FregeAxiom.axOrE φ ψ χ).formula.bSize := by
          simp [FregeAxiom.formula, BForm.bSize]; omega
        have hχ : χ.bSize ≤ (FregeAxiom.axOrE φ ψ χ).formula.bSize := by
          simp [FregeAxiom.formula, BForm.bSize]; omega
        split
        · exact Nat.le_trans (formSize_bformToPForm_le φ) (Nat.mul_le_mul_left 5 hφ)
        · split
          · exact Nat.le_trans (formSize_bformToPForm_le ψ) (Nat.mul_le_mul_left 5 hψ)
          · exact Nat.le_trans (formSize_bformToPForm_le χ) (Nat.mul_le_mul_left 5 hχ)
      have h1 := FDeriv.treeSize_subst_le _ pformSchemaOrE _ hMpos hσ
      have h2 := Nat.mul_le_mul_right (5 * (FregeAxiom.axOrE φ ψ χ).formula.bSize) pformSchemaOrE_le
      have h3 : pformSchemaBound * (5 * (FregeAxiom.axOrE φ ψ χ).formula.bSize) ≤
          bformToPFormTreeConst * (FregeAxiom.axOrE φ ψ χ).formula.bSize := by
        rw [← Nat.mul_assoc, Nat.mul_comm pformSchemaBound 5]
        exact Nat.mul_le_mul_right _ (by dsimp only [bformToPFormTreeConst]; omega)
      exact Nat.le_trans h1 (Nat.le_trans h2 h3)

/-- Linear-size compilation from any `TreeFregeProof φ` over `BForm` to a tree-like `FDeriv []`
derivation of `bformToPForm φ` over `PForm`. -/
def treeBFormToFDeriv : {φ : BForm} → TreeFregeProof φ → FDeriv [] (bformToPForm φ)
  | _, .ax a => translateBFormAx a
  | _, .mp p1 p2 => .mp (treeBFormToFDeriv p1) (treeBFormToFDeriv p2)

/-- Linear symbol-size bound for `treeBFormToFDeriv`. -/
theorem treeBFormToFDeriv_treeSize_le : {φ : BForm} → (π : TreeFregeProof φ) →
    (treeBFormToFDeriv π).treeSize ≤ bformToPFormTreeConst * π.treeSize
  | _, .ax a => translateBFormAx_size_le a
  | ψ, .mp p1 p2 => by
      have h1 := treeBFormToFDeriv_treeSize_le p1
      have h2 := treeBFormToFDeriv_treeSize_le p2
      have hψ := formSize_bformToPForm_le ψ
      change (treeBFormToFDeriv p1).treeSize + (treeBFormToFDeriv p2).treeSize +
          (bformToPForm ψ).formSize ≤
        bformToPFormTreeConst * (ψ.bSize + p1.treeSize + p2.treeSize)
      rw [Nat.mul_add, Nat.mul_add]
      have hc : 5 ≤ bformToPFormTreeConst := by dsimp only [bformToPFormTreeConst]; omega
      have hψ' : (bformToPForm ψ).formSize ≤ bformToPFormTreeConst * ψ.bSize :=
        Nat.le_trans hψ (Nat.mul_le_mul_right _ hc)
      omega

/-- Explicit cubic constant for compiling DAG `GenFregeDeriv stdPFormRules [] goal` into
tree-like `FDeriv [] goal` over `PForm`. -/
def dagToTreePFormConst : Nat := bformToPFormTreeConst * 3500 * 521 ^ 3

/-- **Cubic DAG-to-Tree Frege Compiler on `PForm` (`dagPFormToFDeriv`):**
compiles any closed DAG Frege derivation `GenFregeDeriv stdPFormRules [] goal` into a tree-like
Hilbert derivation `FDeriv [] goal` via `PNP.FregeTreeAndDepth.dagToTreeFrege`. -/
def dagPFormToFDeriv {goal : PForm} (π : GenFregeDeriv stdPFormRules [] goal) : FDeriv [] goal :=
  have heq : bformToPForm (pformToBForm goal) = goal := bformToPForm_pformToBForm goal
  heq ▸ treeBFormToFDeriv (dagToTreeFrege (dagPFormToDAGBForm π).1)

/-- Explicit cubic tree-size bound for `dagPFormToFDeriv`. -/
theorem dagPFormToFDeriv_treeSize_le {goal : PForm} (π : GenFregeDeriv stdPFormRules [] goal) :
    (dagPFormToFDeriv π).treeSize ≤ dagToTreePFormConst * (π.proofSize + 1) ^ 3 := by
  dsimp only [dagPFormToFDeriv]
  have hcast : ∀ {φ ψ : PForm} (h : φ = ψ) (d : FDeriv [] φ), (h ▸ d).treeSize = d.treeSize := by
    intro φ ψ h d; subst h; rfl
  rw [hcast]
  let dB := dagPFormToDAGBForm π
  have h1 := treeBFormToFDeriv_treeSize_le (dagToTreeFrege dB.1)
  have h2 := treeFrege_p_simulates_dagFrege dB.1
  have h3 : dB.1.dagSize + 1 ≤ 521 * (π.proofSize + 1) := by
    have := dB.2; omega
  have h4 : (dB.1.dagSize + 1) ^ 3 ≤ (521 * (π.proofSize + 1)) ^ 3 :=
    Nat.pow_le_pow_left h3 3
  rw [Nat.mul_pow] at h4
  have h5 : (dagToTreeFrege dB.1).treeSize ≤ 3500 * 521 ^ 3 * (π.proofSize + 1) ^ 3 := by
    have := Nat.mul_le_mul_left 3500 h4
    rw [← Nat.mul_assoc] at this
    exact Nat.le_trans h2 this
  have h6 := Nat.mul_le_mul_left bformToPFormTreeConst h5
  rw [← Nat.mul_assoc] at h6
  exact Nat.le_trans h1 h6

end PNP.RenamingAndTreeSubstitutionFregeCore
