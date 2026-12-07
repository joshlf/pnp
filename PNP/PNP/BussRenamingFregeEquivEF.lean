/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RenamingAndTreeSubstitutionFregeCore
import PNP.FregeTreeAndLogDepthEquiv

/-!
# Buss (1995) Structural Proof-Length Equivalences: `rF ≡_p tSF ≡_p SF ≡_p EF` & `trF ≡_p SerialF ≡_p tF ≡_p F`

Constructive polynomial-size simulations establishing the core structural proof-length theorems of
Samuel R. Buss (*Some Remarks on Lengths of Propositional Proofs*, Arch. Math. Logic
34(6):377–394, 1995):

## Main Results

1. **Tree-Like Renaming Frege Collapses to Plain Frege (`Section 1`, `trF ≡_p tF ≡_p F`):**
   - `trfPushSubst` pushes every literal renaming inference up to the axiom leaves of a `TRFDeriv`.
   - Using the sharp `+2` iterated-renaming bound (`formSize_comp_litRenaming_le`), `trfToFDeriv`
     compiles any `TRFDeriv φ` into a plain tree-like Hilbert proof `FDeriv [] φ` with symbol size
     `≤ (1 + 2 * d.renameDepth) * d.treeSize ≤ 3 * d.treeSize ^ 2`, and strictly `≤ d.treeSize`
     when every renaming is a pure variable renaming (`trfToFDeriv_treeSize_pureVar_le`).
   - Bundled in `trf_p_equiv_tF` and `trf_p_equiv_F`.
2. **DAG Renaming Frege Equals Extended & Substitution Frege (`Section 2`, `rF ≡_p EF ≡_p SF ≡_p SF₀₁`):**
   - `efToPureRF` compiles any closed Extended Frege derivation `PEFDeriv [] goal` into a
     **pure-literal** DAG Renaming Frege derivation `RFDeriv goal` (`(efToPureRF π).IsPureLit`,
     using **strictly** variables and negated variables — zero truth constants `⊥`/`⊤`) of cubic
     symbol size `≤ pureRFSimEFConst * (π.proofSize + 1) ^ 3`.
   - Each extension variable `v` in `(var v ↔ D) → B` (`v ∉ D, B`) is eliminated via two pure
     literal renamings (`v ↦ var 0` and `v ↦ ¬(var 0)`) and the constant-size classical schema
     `((p ↔ D) → B) → (((¬p ↔ D) → B) → B)`.
   - Combined with `rfToSF` (`rF ≤_p SF`), `sfToEF` (`SF ≤_p EF`), and `sf01ToRF` (`SF₀₁ ≤_p rF`),
     yields `rf_p_equiv_ef`, `rf_p_equiv_sf`, and `rf_p_equiv_sf01`.
3. **Tree-Like Substitution Frege Equals DAG `SF` & `EF` (`Section 3`, `tSF ≡_p SF ≡_p EF ≡_p rF`):**
   - `efToTSF` wraps a closed `PEFDeriv [] goal` into a DAG Frege proof of `wrapImp extRev goal`,
     converts it to a tree-like Frege proof via `dagPFormToFDeriv`, and eliminates each extension
     variable `v` with a **single-use** substitution `v ↦ D` (`(D ↔ D) → B`) detached against
     `D ↔ D`, avoiding exponential tree duplication!
   - Combined with `tsfToSF` (`tSF ≤_p SF`) and `sfToEF` (`SF ≤_p EF`), yields `tsf_p_simulates_ef`,
     `tsf_p_simulates_sf`, `tsf_p_equiv_ef`, `tsf_p_equiv_sf`, and `tsf_p_equiv_rf`.
4. **Serial / Single-Branch Frege, Tree-Like Frege, & `O(log S)` Balancing (`Section 4`):**
   - `dagToSerialFrege` extracts the right-linear deduction spine of `dagToTreeFrege`, proving
     `SerialFrege ≡_p TreeFrege ≡_p DAGFrege` with exact spine length `π.steps.length + 1`,
     quadratic per-step transition size `≤ 3000 * (π.dagSize + 1) ^ 2`, cubic total size, and
     `O(log S)` depth overhead, linked directly to `logDepthFrege_p_simulates_frege`.
   - Synthesizes the complete Buss (1995) structural equivalence dichotomy in
     `buss95_frege_structural_equivalences`.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussRenamingFregeEquivEF

open PNP.ExtendedAndSubstitutionFrege
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.RenamingAndTreeSubstitutionFregeCore

/-! ## Section 1: Tree-Like Renaming Frege Collapses to Plain Frege (`trF ≡_p tF ≡_p F`) -/

/-- Push a simultaneous substitution `σ` through a `TRFDeriv φ` to produce a plain tree-like
Hilbert derivation `FDeriv [] (φ.subst σ)` with zero renaming rules. -/
def trfPushSubst (σ : Nat → PForm) : {φ : PForm} → TRFDeriv φ → FDeriv [] (φ.subst σ)
  | _, .axK A B => .axK [] (A.subst σ) (B.subst σ)
  | _, .axS A B C => .axS [] (A.subst σ) (B.subst σ) (C.subst σ)
  | _, .axDN A => .axDN [] (A.subst σ)
  | _, .mp d₁ d₂ => .mp (trfPushSubst σ d₁) (trfPushSubst σ d₂)
  | _, .rename (φ := A) ρ d =>
      (PForm.subst_comp ρ.toSubst σ A).symm ▸ trfPushSubst (fun v => (ρ.toSubst v).subst σ) d

private theorem fDeriv_treeSize_cast {φ ψ : PForm} (h : φ = ψ) (d : FDeriv [] φ) :
    (h ▸ d).treeSize = d.treeSize := by
  subst h; rfl

/-- Exact additive-depth size bound for `trfPushSubst`: every nested literal renaming along a
branch adds at most `+2` to the maximum substituted formula size `M`. -/
theorem trfPushSubst_treeSize_le :
    {φ : PForm} → (d : TRFDeriv φ) → ∀ (σ : Nat → PForm) (M : Nat),
      1 ≤ M → (∀ v, (σ v).formSize ≤ M) →
      (trfPushSubst σ d).treeSize ≤ (M + 2 * d.renameDepth) * d.treeSize
  | _, .axK A B, σ, M, hM, hσ => by
      have h := pformSize_subst_le_mul σ M hM hσ (A.imp (B.imp A))
      simpa [trfPushSubst, FDeriv.treeSize, TRFDeriv.treeSize, TRFDeriv.renameDepth,
        PForm.subst, Nat.mul_comm] using h
  | _, .axS A B C, σ, M, hM, hσ => by
      have h := pformSize_subst_le_mul σ M hM hσ
        ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
      simpa [trfPushSubst, FDeriv.treeSize, TRFDeriv.treeSize, TRFDeriv.renameDepth,
        PForm.subst, Nat.mul_comm] using h
  | _, .axDN A, σ, M, hM, hσ => by
      have h := pformSize_subst_le_mul σ M hM hσ (A.neg.neg.imp A)
      simpa [trfPushSubst, FDeriv.treeSize, TRFDeriv.treeSize, TRFDeriv.renameDepth,
        PForm.subst, PForm.neg, Nat.mul_comm] using h
  | B, @TRFDeriv.mp A _ d₁ d₂, σ, M, hM, hσ => by
      have h1 := trfPushSubst_treeSize_le d₁ σ M hM hσ
      have h2 := trfPushSubst_treeSize_le d₂ σ M hM hσ
      have hB := pformSize_subst_le_mul σ M hM hσ B
      set K := M + 2 * max d₁.renameDepth d₂.renameDepth
      have h1' : (trfPushSubst σ d₁).treeSize ≤ K * d₁.treeSize :=
        Nat.le_trans h1 (Nat.mul_le_mul_right _ (by dsimp only [K]; omega))
      have h2' : (trfPushSubst σ d₂).treeSize ≤ K * d₂.treeSize :=
        Nat.le_trans h2 (Nat.mul_le_mul_right _ (by dsimp only [K]; omega))
      have hB' : (B.subst σ).formSize ≤ K * B.formSize := by
        rw [Nat.mul_comm] at hB
        exact Nat.le_trans hB (Nat.mul_le_mul_right _ (by dsimp only [K]; omega))
      change (trfPushSubst σ d₁).treeSize + (trfPushSubst σ d₂).treeSize + (B.subst σ).formSize ≤
        K * (B.formSize + d₁.treeSize + d₂.treeSize)
      rw [Nat.mul_add, Nat.mul_add]
      omega
  | _, @TRFDeriv.rename A ρ d, σ, M, hM, hσ => by
      dsimp only [trfPushSubst]
      rw [fDeriv_treeSize_cast]
      have hσ' : ∀ v, ((ρ.toSubst v).subst σ).formSize ≤ M + 2 :=
        formSize_comp_litRenaming_le ρ σ M hM hσ
      have ih := trfPushSubst_treeSize_le d (fun v => (ρ.toSubst v).subst σ) (M + 2) (by omega) hσ'
      have hK : M + 2 + 2 * d.renameDepth = M + 2 * (d.renameDepth + 1) := by omega
      rw [hK] at ih
      change (trfPushSubst (fun v => (ρ.toSubst v).subst σ) d).treeSize ≤
        (M + 2 * (d.renameDepth + 1)) * ((A.subst ρ.toSubst).formSize + d.treeSize)
      exact Nat.le_trans ih (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

/-- Zero-blowup size bound for `trfPushSubst` when every renaming step is a pure variable renaming. -/
theorem trfPushSubst_treeSize_pureVar_le :
    {φ : PForm} → (d : TRFDeriv φ) → d.IsPureVar → ∀ (σ : Nat → PForm) (M : Nat),
      1 ≤ M → (∀ v, (σ v).formSize ≤ M) →
      (trfPushSubst σ d).treeSize ≤ M * d.treeSize
  | _, .axK A B, _, σ, M, hM, hσ => by
      have h := pformSize_subst_le_mul σ M hM hσ (A.imp (B.imp A))
      simpa [trfPushSubst, FDeriv.treeSize, TRFDeriv.treeSize, PForm.subst, Nat.mul_comm] using h
  | _, .axS A B C, _, σ, M, hM, hσ => by
      have h := pformSize_subst_le_mul σ M hM hσ
        ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
      simpa [trfPushSubst, FDeriv.treeSize, TRFDeriv.treeSize, PForm.subst, Nat.mul_comm] using h
  | _, .axDN A, _, σ, M, hM, hσ => by
      have h := pformSize_subst_le_mul σ M hM hσ (A.neg.neg.imp A)
      simpa [trfPushSubst, FDeriv.treeSize, TRFDeriv.treeSize, PForm.subst, PForm.neg, Nat.mul_comm] using h
  | B, @TRFDeriv.mp A _ d₁ d₂, hp, σ, M, hM, hσ => by
      have h1 := trfPushSubst_treeSize_pureVar_le d₁ hp.1 σ M hM hσ
      have h2 := trfPushSubst_treeSize_pureVar_le d₂ hp.2 σ M hM hσ
      have hB := pformSize_subst_le_mul σ M hM hσ B
      rw [Nat.mul_comm] at hB
      change (trfPushSubst σ d₁).treeSize + (trfPushSubst σ d₂).treeSize + (B.subst σ).formSize ≤
        M * (B.formSize + d₁.treeSize + d₂.treeSize)
      rw [Nat.mul_add, Nat.mul_add]
      omega
  | _, @TRFDeriv.rename A ρ d, hp, σ, M, hM, hσ => by
      dsimp only [trfPushSubst]
      rw [fDeriv_treeSize_cast]
      have hσ' : ∀ v, ((ρ.toSubst v).subst σ).formSize ≤ M :=
        formSize_comp_pureVar_le ρ hp.1 σ M hσ
      have ih := trfPushSubst_treeSize_pureVar_le d hp.2 (fun v => (ρ.toSubst v).subst σ) M hM hσ'
      change (trfPushSubst (fun v => (ρ.toSubst v).subst σ) d).treeSize ≤
        M * ((A.subst ρ.toSubst).formSize + d.treeSize)
      exact Nat.le_trans ih (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

/-- Compile any tree-like Renaming Frege derivation `TRFDeriv φ` into a plain tree-like Hilbert
Frege derivation `FDeriv [] φ` by pushing all renamings to the leaves. -/
def trfToFDeriv {φ : PForm} (d : TRFDeriv φ) : FDeriv [] φ :=
  PForm.subst_var φ ▸ trfPushSubst PForm.var d

/-- **Buss (1995) Collapse of Tree-Like Renaming Frege (`trF ≤_p tF`):**
every `TRFDeriv φ` compiles to a plain tree-like Frege derivation `FDeriv [] φ` of size
`≤ (1 + 2 * d.renameDepth) * d.treeSize ≤ 3 * d.treeSize ^ 2`. -/
theorem trfToFDeriv_treeSize_le {φ : PForm} (d : TRFDeriv φ) :
    (trfToFDeriv d).treeSize ≤ (1 + 2 * d.renameDepth) * d.treeSize := by
  dsimp only [trfToFDeriv]
  rw [fDeriv_treeSize_cast]
  exact trfPushSubst_treeSize_le d PForm.var 1 (Nat.le_refl 1) (fun _ => Nat.le_refl 1)

/-- Explicit quadratic bound `(trfToFDeriv d).treeSize ≤ 3 * d.treeSize ^ 2`. -/
theorem trfToFDeriv_treeSize_sq_le {φ : PForm} (d : TRFDeriv φ) :
    (trfToFDeriv d).treeSize ≤ 3 * d.treeSize ^ 2 := by
  have h1 := trfToFDeriv_treeSize_le d
  have hd : d.renameDepth ≤ d.treeSize :=
    Nat.le_trans d.renameDepth_le_renameCount
      (Nat.le_trans (Nat.le_of_lt d.renameCount_lt_treeLines) d.treeLines_le_treeSize)
  have hpos : 1 ≤ d.treeSize := Nat.le_trans d.treeLines_pos d.treeLines_le_treeSize
  have h2 : 1 + 2 * d.renameDepth ≤ 3 * d.treeSize := by omega
  have h3 := Nat.mul_le_mul_right d.treeSize h2
  rw [Nat.mul_assoc, ← Nat.pow_two] at h3
  exact Nat.le_trans h1 h3

/-- **Zero-Blowup Pure-Variable Collapse:** when every renaming step in `TRFDeriv φ` is a pure
variable renaming (`d.IsPureVar`), eliminating all renamings never increases `treeSize`. -/
theorem trfToFDeriv_treeSize_pureVar_le {φ : PForm} {d : TRFDeriv φ} (hp : d.IsPureVar) :
    (trfToFDeriv d).treeSize ≤ d.treeSize := by
  dsimp only [trfToFDeriv]
  rw [fDeriv_treeSize_cast]
  have h := trfPushSubst_treeSize_pureVar_le d hp PForm.var 1 (Nat.le_refl 1) (fun _ => Nat.le_refl 1)
  simpa only [Nat.one_mul] using h

/-- **Bundled Equivalence `trF ≡_p tF`:** Tree-like Renaming Frege and plain Tree-like Frege
polynomially simulate each other (`1×` forward, `≤ 3 * S^2` backward). -/
theorem trf_p_equiv_tF :
    (∀ {φ : PForm} (d : FDeriv [] φ), ∃ d' : TRFDeriv φ, d'.treeSize ≤ d.treeSize) ∧
    (∀ {φ : PForm} (d : TRFDeriv φ), ∃ d' : FDeriv [] φ, d'.treeSize ≤ 3 * d.treeSize ^ 2) :=
  ⟨fun d => ⟨fDerivToTRF d, Nat.le_of_eq (fDerivToTRF_treeSize d)⟩,
   fun d => ⟨trfToFDeriv d, trfToFDeriv_treeSize_sq_le d⟩⟩

/-- **Bundled Equivalence `tF ≡_p F` on `PForm`:** Tree-like Frege (`FDeriv []`) and DAG Frege
(`GenFregeDeriv stdPFormRules []`) polynomially simulate each other (`1×` forward, `O(S^3)` backward). -/
theorem tF_p_equiv_F_pform :
    (∀ {φ : PForm} (d : FDeriv [] φ),
      ∃ π : GenFregeDeriv stdPFormRules [] φ, π.proofSize ≤ d.treeSize) ∧
    (∀ {φ : PForm} (π : GenFregeDeriv stdPFormRules [] φ),
      ∃ d : FDeriv [] φ, d.treeSize ≤ dagToTreePFormConst * (π.proofSize + 1) ^ 3) :=
  ⟨fun d => ⟨fDerivToGenFrege d, Nat.le_of_eq (fDerivToGenFrege_bounds d).1⟩,
   fun π => ⟨dagPFormToFDeriv π, dagPFormToFDeriv_treeSize_le π⟩⟩

/-- **Bundled Equivalence `trF ≡_p F`:** Tree-like Renaming Frege and DAG Frege polynomially
simulate each other (`O(S^2)` forward, `O(S^3)` backward). -/
theorem trf_p_equiv_F :
    (∀ {φ : PForm} (d : TRFDeriv φ),
      ∃ π : GenFregeDeriv stdPFormRules [] φ, π.proofSize ≤ 3 * d.treeSize ^ 2) ∧
    (∀ {φ : PForm} (π : GenFregeDeriv stdPFormRules [] φ),
      ∃ d : TRFDeriv φ, d.treeSize ≤ dagToTreePFormConst * (π.proofSize + 1) ^ 3) :=
  ⟨fun d => ⟨fDerivToGenFrege (trfToFDeriv d),
      Nat.le_trans (Nat.le_of_eq (fDerivToGenFrege_bounds (trfToFDeriv d)).1)
        (trfToFDeriv_treeSize_sq_le d)⟩,
   fun π => ⟨fDerivToTRF (dagPFormToFDeriv π), by
      rw [fDerivToTRF_treeSize]; exact dagPFormToFDeriv_treeSize_le π⟩⟩

/-! ## Section 2: DAG Renaming Frege Equals Extended & Substitution Frege (`rF ≡_p EF ≡_p SF`) -/

/-! ### Compact Direct Hilbert Schemas for Pure-Literal Extension Elimination -/

private def rfComp (A B C : PForm) : FDeriv [] ((B.imp C).imp ((A.imp B).imp (A.imp C))) :=
  fDeriv_comp (.axS [] A B C) (.axK [] (B.imp C) A)

private def rfFlip {P Q R : PForm} (d : FDeriv [] (P.imp (Q.imp R))) :
    FDeriv [] (Q.imp (P.imp R)) :=
  fDeriv_comp (.mp (.axS [] P Q R) d) (.axK [] Q P)

private def rfSwap (A B : PForm) : FDeriv [] (A.imp ((A.imp B).imp B)) :=
  rfFlip (fDeriv_id [] (A.imp B))

private def rfLiftBin (G : PForm) {P Q R : PForm} (d : FDeriv [] (P.imp (Q.imp R))) :
    FDeriv [] ((G.imp P).imp ((G.imp Q).imp (G.imp R))) :=
  fDeriv_comp (.axS [] G Q R) (.mp (.axS [] G P (Q.imp R)) (fDeriv_liftImp G d))

private def rfAndIntroSchema (A B : PForm) : FDeriv [] (A.imp (B.imp (A.and B))) :=
  let H := A.imp (B.imp PForm.bot)
  let d2 := fDeriv_comp (rfComp H (B.imp PForm.bot) PForm.bot) (rfSwap B PForm.bot)
  fDeriv_comp (rfFlip d2) (rfSwap A (B.imp PForm.bot))

private def rfCasesSchema (A C : PForm) :
    FDeriv [] ((A.imp C).imp ((A.neg.imp C).imp C)) :=
  let dContA : FDeriv [] ((A.imp C).imp (C.neg.imp A.neg)) := rfFlip (rfComp A C PForm.bot)
  let dContNA : FDeriv [] ((A.neg.imp C).imp (C.neg.imp A.neg.neg)) := rfFlip (rfComp A.neg C PForm.bot)
  let dComb : FDeriv [] ((C.neg.imp A.neg).imp ((C.neg.imp A.neg.neg).imp (C.neg.imp PForm.bot))) :=
    rfFlip (.axS [] C.neg A.neg PForm.bot)
  let dCases1 : FDeriv [] ((A.imp C).imp ((A.neg.imp C).imp C.neg.neg)) :=
    fDeriv_comp (.mp (rfFlip (rfComp (A.neg.imp C) (C.neg.imp A.neg.neg) C.neg.neg)) dContNA)
      (fDeriv_comp dComb dContA)
  fDeriv_comp (.mp (rfComp (A.neg.imp C) C.neg.neg C) (.axDN [] C)) dCases1

/-- Direct Hilbert derivation of `¬(A ↔ D) → (¬A ↔ D)` on `A = var 0`, `D = var 1`. -/
private def negIffToNegLeftIffSchema :
    FDeriv [] (((PForm.var 0).iff (PForm.var 1)).neg.imp ((PForm.var 0).neg.iff (PForm.var 1))) :=
  let A := PForm.var 0; let D := PForm.var 1
  let H := (A.iff D).neg
  let dUnpack : FDeriv [] (H.imp ((A.imp D).imp ((D.imp A).imp PForm.bot))) :=
    .axDN [] ((A.imp D).imp ((D.imp A).imp PForm.bot))
  -- Part 1: `H → (¬A → D)` via `nA → (A → D)` and `nD → (D → A)` feeding into `dUnpack`
  let dNAtoAD : FDeriv [] (A.neg.imp (A.imp D)) := .mp (rfComp A PForm.bot D) (fDeriv_efq [] D)
  let dNDtoDA : FDeriv [] (D.neg.imp (D.imp A)) := .mp (rfComp D PForm.bot A) (fDeriv_efq [] A)
  let d1a : FDeriv [] (H.imp (A.neg.imp ((D.imp A).imp PForm.bot))) :=
    fDeriv_comp (.mp (rfFlip (rfComp A.neg (A.imp D) ((D.imp A).imp PForm.bot))) dNAtoAD) dUnpack
  let d1b : FDeriv [] (H.imp (A.neg.imp (D.neg.imp PForm.bot))) :=
    fDeriv_comp (rfComp A.neg ((D.imp A).imp PForm.bot) (D.neg.imp PForm.bot) |>.mp
      (.mp (rfFlip (rfComp D.neg (D.imp A) PForm.bot)) dNDtoDA)) d1a
  let dPart1 : FDeriv [] (H.imp (A.neg.imp D)) :=
    fDeriv_comp (rfComp A.neg D.neg.neg D |>.mp (.axDN [] D)) d1b
  -- Part 2: `H → (D → ¬A)` via `D → (A → D)` and `A → (D → A)` feeding into `dUnpack`
  let d2a : FDeriv [] (H.imp (D.imp ((D.imp A).imp PForm.bot))) :=
    fDeriv_comp (.mp (rfFlip (rfComp D (A.imp D) ((D.imp A).imp PForm.bot))) (.axK [] D A)) dUnpack
  let dPart2 : FDeriv [] (H.imp (D.imp A.neg)) :=
    fDeriv_comp (rfComp D ((D.imp A).imp PForm.bot) A.neg |>.mp
      (.mp (rfFlip (rfComp A (D.imp A) PForm.bot)) (.axK [] A D))) d2a
  -- Combine `dPart1` and `dPart2` with `rfAndIntroSchema`
  .mp (.mp (rfLiftBin H (rfAndIntroSchema (A.neg.imp D) (D.imp A.neg))) dPart1) dPart2

/-- Core 3-variable Frege schema for pure-literal extension elimination:
`⊢ ((p ↔ D) → B) → (((¬p ↔ D) → B) → B)`. -/
private def pureLitElimSchema :
    FDeriv [] ((((PForm.var 0).iff (PForm.var 1)).imp (PForm.var 2)).imp
      ((((PForm.var 0).neg.iff (PForm.var 1)).imp (PForm.var 2)).imp (PForm.var 2))) :=
  let A := PForm.var 0; let D := PForm.var 1; let B := PForm.var 2
  let dCases := rfCasesSchema (A.iff D) B
  let dLift : FDeriv [] (((A.iff D).neg.imp B).imp B |>.imp
      (((A.neg.iff D).imp B).imp B)) :=
    .mp (rfFlip (rfComp ((A.neg.iff D).imp B) ((A.iff D).neg.imp B) B))
      (.mp (rfFlip (rfComp (A.iff D).neg (A.neg.iff D) B)) negIffToNegLeftIffSchema)
  fDeriv_comp dLift dCases

private def pureLitElimSchemaBound : Nat := 120000

private theorem pureLitElimSchema_treeSize_le :
    pureLitElimSchema.treeSize ≤ pureLitElimSchemaBound := by decide

/-- Constant per-extension formula-size overhead for pure-literal elimination in `RFBuilder`. -/
def pureRFElimStepConst : Nat := pureLitElimSchemaBound + 45

private theorem subst_singleVar_iff_imp (v : Nat) (D B : PForm)
    (hD : D.occursIn v = false) (hB : B.occursIn v = false) :
    (((PForm.var v).iff D).imp B).subst (LitRenaming.singleVar v 0).toSubst =
      ((PForm.var 0).iff D).imp B := by
  have hfun : (LitRenaming.singleVar v 0).toSubst =
      fun w => if w = v then PForm.var 0 else PForm.var w := by
    funext w; exact LitRenaming.singleVar_toSubst v 0 w
  rw [hfun]
  have h1 : D.subst (fun w => if w = v then PForm.var 0 else PForm.var w) = D :=
    PForm.subst_single_unused (PForm.var 0) hD
  have h2 : B.subst (fun w => if w = v then PForm.var 0 else PForm.var w) = B :=
    PForm.subst_single_unused (PForm.var 0) hB
  simp only [PForm.subst, PForm.iff, PForm.and, PForm.neg, ↓reduceIte]
  rw [h1, h2]

private theorem subst_singleNegVar_iff_imp (v : Nat) (D B : PForm)
    (hD : D.occursIn v = false) (hB : B.occursIn v = false) :
    (((PForm.var v).iff D).imp B).subst (LitRenaming.singleNegVar v 0).toSubst =
      ((PForm.var 0).neg.iff D).imp B := by
  have hfun : (LitRenaming.singleNegVar v 0).toSubst =
      fun w => if w = v then (PForm.var 0).neg else PForm.var w := by
    funext w; exact LitRenaming.singleNegVar_toSubst v 0 w
  rw [hfun]
  have h1 : D.subst (fun w => if w = v then (PForm.var 0).neg else PForm.var w) = D :=
    PForm.subst_single_unused (PForm.var 0).neg hD
  have h2 : B.subst (fun w => if w = v then (PForm.var 0).neg else PForm.var w) = B :=
    PForm.subst_single_unused (PForm.var 0).neg hB
  simp only [PForm.neg] at h1 h2
  simp only [PForm.subst, PForm.iff, PForm.and, PForm.neg, ↓reduceIte]
  rw [h1, h2]

/-- Eliminate one extension variable `v` from `(var v ↔ D) → B` (`v ∉ D, B`) inside an `RFBuilder`
using ONLY two **pure-literal** renamings (`v ↦ var 0` and `v ↦ ¬(var 0)`), zero truth constants. -/
private def elimOneExtVarPureRF (b : RFBuilder) (v : Nat) (D B : PForm)
    (hD : D.occursIn v = false) (hB : B.occursIn v = false)
    (hpos : 0 < b.steps.length)
    (hlast : b.lines.getD (b.steps.length - 1) PForm.bot = ((PForm.var v).iff D).imp B) :
    { b' : RFBuilder //
      b.steps.length < b'.steps.length ∧
      b'.lines.getD (b'.steps.length - 1) PForm.bot = B ∧
      b'.linesSize ≤ b.linesSize + pureRFElimStepConst * (D.formSize + B.formSize) ∧
      (b.IsPureLit → b'.IsPureLit) } := by
  let iOrig := b.steps.length - 1
  have hiOrig : iOrig < b.steps.length := by dsimp only [iOrig]; omega
  -- Step 1: pure variable renaming `v ↦ var 0` → `(var 0 ↔ D) → B`
  let b1 := b.pushRename iOrig (LitRenaming.singleVar v 0) hiOrig
  have hlen1 : b1.steps.length = b.steps.length + 1 := b.pushRename_len _ _ _
  have hgPos : b1.lines.getD b.steps.length PForm.bot = ((PForm.var 0).iff D).imp B := by
    dsimp only [b1]
    rw [b.pushRename_getD_new, hlast, subst_singleVar_iff_imp v D B hD hB]
  have hOrig1 : b1.lines.getD iOrig PForm.bot = ((PForm.var v).iff D).imp B := by
    dsimp only [b1, RFBuilder.pushRename]; rw [b.push_getD_old _ _ hiOrig]; exact hlast
  -- Step 2: pure negated-variable renaming `v ↦ ¬(var 0)` → `(¬var 0 ↔ D) → B`
  have hiOrig1 : iOrig < b1.steps.length := by omega
  let b2 := b1.pushRename iOrig (LitRenaming.singleNegVar v 0) hiOrig1
  have hlen2 : b2.steps.length = b1.steps.length + 1 := b1.pushRename_len _ _ _
  have hgNeg : b2.lines.getD b1.steps.length PForm.bot = ((PForm.var 0).neg.iff D).imp B := by
    dsimp only [b2]
    rw [b1.pushRename_getD_new, hOrig1, subst_singleNegVar_iff_imp v D B hD hB]
  have hgPos2 : b2.lines.getD b.steps.length PForm.bot = ((PForm.var 0).iff D).imp B := by
    dsimp only [b2, RFBuilder.pushRename]
    rw [b1.push_getD_old _ _ (by omega)]; exact hgPos
  -- Step 3: push instantiated `pureLitElimSchema`
  let σ : Nat → PForm := fun k => if k = 0 then PForm.var 0 else if k = 1 then D else B
  let dElim : FDeriv [] ((((PForm.var 0).iff D).imp B).imp
      ((((PForm.var 0).neg.iff D).imp B).imp B)) := pureLitElimSchema.subst σ
  let r3 := b2.pushFDeriv dElim
  let b3 := r3.1
  have hb3gt : b2.steps.length < b3.steps.length := r3.2.1
  have hgPos3 : b3.lines.getD b.steps.length PForm.bot = ((PForm.var 0).iff D).imp B := by
    rw [r3.2.2.1 _ (by omega)]; exact hgPos2
  have hgNeg3 : b3.lines.getD b1.steps.length PForm.bot = ((PForm.var 0).neg.iff D).imp B := by
    rw [r3.2.2.1 _ (by omega)]; exact hgNeg
  -- Step 4: MP with `(var 0 ↔ D) → B`
  let b4 := b3.pushMP (b3.steps.length - 1) b.steps.length (by omega) (by omega) r3.2.2.2.1 hgPos3
  have hlen4 : b4.steps.length = b3.steps.length + 1 := b3.pushMP_len _ _ _ _ _ _
  have hgMid : b4.lines.getD b3.steps.length PForm.bot = (((PForm.var 0).neg.iff D).imp B).imp B :=
    b3.pushMP_getD_new _ _ _ _ _ _
  have hgNeg4 : b4.lines.getD b1.steps.length PForm.bot = ((PForm.var 0).neg.iff D).imp B := by
    dsimp only [b4, RFBuilder.pushMP]
    rw [b3.push_getD_old _ _ (by omega)]; exact hgNeg3
  -- Step 5: MP with `(¬var 0 ↔ D) → B` → `B`
  let b5 := b4.pushMP b3.steps.length b1.steps.length (by omega) (by omega) hgMid hgNeg4
  have hlen5 : b5.steps.length = b4.steps.length + 1 := b4.pushMP_len _ _ _ _ _ _
  refine ⟨b5, by omega, ?_, ?_, ?_⟩
  · rw [show b5.steps.length - 1 = b4.steps.length by omega]
    exact b4.pushMP_getD_new _ _ _ _ _ _
  · have hsz1 : b1.linesSize = b.linesSize + (((PForm.var 0).iff D).imp B).formSize := by
      dsimp only [b1]; rw [b.pushRename_linesSize, hlast, subst_singleVar_iff_imp v D B hD hB]
    have hsz2 : b2.linesSize = b1.linesSize + (((PForm.var 0).neg.iff D).imp B).formSize := by
      dsimp only [b2]; rw [b1.pushRename_linesSize, hOrig1, subst_singleNegVar_iff_imp v D B hD hB]
    have hsz3 : b3.linesSize = b2.linesSize + dElim.treeSize := r3.2.2.2.2.1
    have hsz4 : b4.linesSize = b3.linesSize + ((((PForm.var 0).neg.iff D).imp B).imp B).formSize :=
      b3.pushMP_linesSize _ _ _ _ _ _
    have hsz5 : b5.linesSize = b4.linesSize + B.formSize :=
      b4.pushMP_linesSize _ _ _ _ _ _
    have hDpos := D.formSize_pos
    have hBpos := B.formSize_pos
    have hσBound : ∀ k, (σ k).formSize ≤ D.formSize + B.formSize := by
      intro k; dsimp only [σ]
      split
      · simp only [PForm.formSize]; omega
      · split <;> omega
    have hdElimLe : dElim.treeSize ≤ pureLitElimSchemaBound * (D.formSize + B.formSize) :=
      Nat.le_trans (FDeriv.treeSize_subst_le σ pureLitElimSchema (D.formSize + B.formSize)
        (by omega) hσBound) (Nat.mul_le_mul_right _ pureLitElimSchema_treeSize_le)
    have hf1 : (((PForm.var 0).iff D).imp B).formSize = 2 * D.formSize + B.formSize + 10 := by
      simp only [PForm.formSize, PForm.formSize_iff]; omega
    have hf2 : (((PForm.var 0).neg.iff D).imp B).formSize = 2 * D.formSize + B.formSize + 14 := by
      simp only [PForm.formSize, PForm.formSize_iff, PForm.formSize_neg]; omega
    have hf4 : ((((PForm.var 0).neg.iff D).imp B).imp B).formSize =
        2 * D.formSize + 2 * B.formSize + 15 := by
      simp only [PForm.formSize, PForm.formSize_iff, PForm.formSize_neg]; omega
    dsimp only [pureRFElimStepConst]
    rw [Nat.add_mul]
    omega
  · intro hb
    have hb1 : b1.IsPureLit :=
      b.push_isPureLit hb (s := .rename iOrig (LitRenaming.singleVar v 0))
        (LitRenaming.singleVar_isPureLit v 0) _
    have hb2 : b2.IsPureLit :=
      b1.push_isPureLit hb1 (s := .rename iOrig (LitRenaming.singleNegVar v 0))
        (LitRenaming.singleNegVar_isPureLit v 0) _
    have hb3 : b3.IsPureLit := r3.2.2.2.2.2 hb2
    have hb4 : b4.IsPureLit := b3.push_isPureLit hb3 (s := .mp _ _) trivial _
    exact b4.push_isPureLit hb4 (s := .mp _ _) trivial _

private theorem pefExtHyps_reverse_snoc_local (base : Nat) (init : List PForm) (D : PForm) :
    (pefExtHyps base (init ++ [D])).reverse =
      ((PForm.var (base + init.length)).iff D) :: (pefExtHyps base init).reverse := by
  rw [pefExtHyps_append, pefExtHyps, pefExtHyps, List.reverse_append]
  rfl

private theorem occursIn_false_of_maxVarSucc_le_local {v : Nat} {φ : PForm}
    (h : φ.maxVarSucc ≤ v) : φ.occursIn v = false := by
  cases ho : φ.occursIn v with
  | false => rfl
  | true =>
      have hlt := PForm.lt_maxVarSucc_of_occursIn ho
      omega

private theorem maxVarSucc_pefExtHyps_le_local (base : Nat) (defs : List PForm)
    (hv : pefExtValid base defs) :
    ∀ h ∈ pefExtHyps base defs, h.maxVarSucc ≤ base + defs.length := by
  induction defs generalizing base with
  | nil => intro _ hm; cases hm
  | cons D rest ih =>
      rcases hv with ⟨hD, hrest⟩
      intro h hm
      simp only [pefExtHyps, List.mem_cons] at hm
      rcases hm with rfl | hmem
      · simp only [PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc, List.length_cons]
        omega
      · have h1 := ih (base + 1) hrest h hmem
        simp only [List.length_cons]
        omega

private theorem maxVarSucc_wrapImp_le_local (Γ : List PForm) (φ : PForm) (N : Nat)
    (hΓ : ∀ h ∈ Γ, h.maxVarSucc ≤ N) (hφ : φ.maxVarSucc ≤ N) :
    (PForm.wrapImp Γ φ).maxVarSucc ≤ N := by
  induction Γ with
  | nil => exact hφ
  | cons a rest ih =>
      simp only [PForm.wrapImp, PForm.maxVarSucc]
      exact Nat.max_le.mpr ⟨hΓ a List.mem_cons_self,
        ih (fun h hm => hΓ h (List.mem_cons_of_mem _ hm))⟩

private theorem listFormSize_reverse_local (xs : List PForm) :
    PForm.listFormSize xs.reverse = PForm.listFormSize xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.reverse_cons, PForm.listFormSize, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at ih ⊢
      omega

private theorem list_length_le_listFormSize_local (xs : List PForm) :
    xs.length ≤ PForm.listFormSize xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      have hx := x.formSize_pos
      simp only [List.length_cons, PForm.listFormSize, List.map_cons, List.sum_cons] at ih ⊢; omega

private def elimExtLoopPureRF (base : Nat) (goal : PForm) (hgoal : goal.maxVarSucc ≤ base)
    (W : Nat) :
    (defs : List PForm) → pefExtValid base defs →
    PForm.listFormSize (pefExtHyps base defs) + defs.length + goal.formSize ≤ W →
    (b : RFBuilder) → 0 < b.steps.length →
    b.lines.getD (b.steps.length - 1) PForm.bot = PForm.wrapImp (pefExtHyps base defs).reverse goal →
    { b' : RFBuilder //
      b.steps.length ≤ b'.steps.length ∧
      b'.lines.getD (b'.steps.length - 1) PForm.bot = goal ∧
      b'.linesSize ≤ b.linesSize + defs.length * (pureRFElimStepConst * W) ∧
      (b.IsPureLit → b'.IsPureLit) } := fun defs =>
  List.reverseRecOn defs
    (fun _ _ b _ hlast => ⟨b, Nat.le_refl _, hlast, by simp, fun hb => hb⟩)
    (fun init D ih hvalid hW b hpos hlast => by
      have hvSplit := (pefExtValid_append base init [D]).mp hvalid
      have hvInit : pefExtValid base init := hvSplit.1
      have hDmax : D.maxVarSucc ≤ base + init.length := hvSplit.2.1
      have hrev := pefExtHyps_reverse_snoc_local base init D
      rw [hrev, PForm.wrapImp_cons] at hlast
      let v := base + init.length
      let B := PForm.wrapImp (pefExtHyps base init).reverse goal
      have hDv : D.occursIn v = false := occursIn_false_of_maxVarSucc_le_local hDmax
      have hBmax : B.maxVarSucc ≤ v :=
        maxVarSucc_wrapImp_le_local _ _ v
          (fun h hm => maxVarSucc_pefExtHyps_le_local base init hvInit h (List.mem_reverse.mp hm))
          (Nat.le_trans hgoal (Nat.le_add_right base init.length))
      have hBv : B.occursIn v = false := occursIn_false_of_maxVarSucc_le_local hBmax
      let hStep := elimOneExtVarPureRF b v D B hDv hBv hpos hlast
      have hExtApp : PForm.listFormSize (pefExtHyps base (init ++ [D])) =
          PForm.listFormSize (pefExtHyps base init) + ((PForm.var v).iff D).formSize := by
        rw [pefExtHyps_append, pefExtHyps, pefExtHyps]
        simp only [PForm.listFormSize, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
        rfl
      have hDB_le_W : D.formSize + B.formSize ≤ W := by
        have hBs : B.formSize =
            init.length + PForm.listFormSize (pefExtHyps base init) + goal.formSize := by
          dsimp only [B]
          rw [PForm.formSize_wrapImp, List.length_reverse, pefExtHyps_length]
          have hr := listFormSize_reverse_local (pefExtHyps base init)
          simp only [PForm.listFormSize] at hr ⊢; rw [hr]
        have hIffD : D.formSize ≤ ((PForm.var v).iff D).formSize := by
          simp only [PForm.iff, PForm.and, PForm.neg, PForm.formSize]; omega
        rw [hExtApp, List.length_append, List.length_singleton] at hW
        omega
      have hWinit : PForm.listFormSize (pefExtHyps base init) + init.length + goal.formSize ≤ W := by
        rw [hExtApp, List.length_append, List.length_singleton] at hW
        omega
      let recRes := ih hvInit hWinit hStep.1 (by have := hStep.2.1; omega) hStep.2.2.1
      refine ⟨recRes.1, Nat.le_trans (Nat.le_of_lt hStep.2.1) recRes.2.1, recRes.2.2.1, ?_,
        fun hb => recRes.2.2.2.2 (hStep.2.2.2.2 hb)⟩
      have h1 := hStep.2.2.2.1
      have h2 := recRes.2.2.2.1
      have hmul : pureRFElimStepConst * (D.formSize + B.formSize) ≤ pureRFElimStepConst * W :=
        Nat.mul_le_mul_left _ hDB_le_W
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul] at h2 ⊢
      omega)

private theorem genFregeStepsValid_weaken_local {Γ Δ : List PForm}
    (rules : List (GenFregeRule pformLang)) (hsub : ∀ φ ∈ Γ, φ ∈ Δ) :
    ∀ (prev : List pformLang.Form) (ss : List (GenFregeStep pformLang)),
      genFregeStepsValid (Γ : List pformLang.Form) rules prev ss = true →
      genFregeStepsValid (Δ : List pformLang.Form) rules prev ss = true
  | _, [], _ => rfl
  | prev, s :: ss, hv => by
      simp only [genFregeStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, genFregeStepsValid_weaken_local rules hsub _ ss hv.2⟩
      cases s with
      | hyp φ =>
          simp only [GenFregeStep.isValid, decide_eq_true_eq] at hv ⊢
          exact hsub φ hv.1
      | rule idx ps σ => exact hv.1

/-- Explicit cubic polynomial constant for pure-literal Renaming Frege simulating Extended Frege. -/
def pureRFSimEFConst : Nat := 726 + 3 * pureRFElimStepConst

private def efToPureRFWithBound {goal : PForm} (π : PEFDeriv [] goal) :
    { π' : RFDeriv goal //
      π'.proofSize ≤ pureRFSimEFConst * (π.proofSize + 1) ^ 3 ∧ π'.IsPureLit } :=
  let extRev := (pefExtHyps π.base π.defs).reverse
  have hweaken : genFregeStepsValid (extRev ++ []) stdPFormRules [] π.proof.steps = true :=
    genFregeStepsValid_weaken_local stdPFormRules
      (fun h hm => by
        have hm' : (h : PForm) ∈ pefExtHyps π.base π.defs := by
          rcases List.mem_append.mp hm with h1 | h2
          · exact h1
          · cases h2
        exact List.mem_append_left [] (List.mem_reverse.mpr hm'))
      [] π.proof.steps π.proof.valid
  let π_rev : GenFregeDeriv stdPFormRules (extRev ++ []) goal :=
    { steps := π.proof.steps, valid := hweaken, nonempty := π.proof.nonempty, last_eq := π.proof.last_eq }
  let dWrap := dagWrapImp extRev [] π_rev
  let b0 := stdPFormToRFBuilder dWrap.1
  have hpos0 : 0 < b0.1.steps.length := by
    rw [b0.2.1]; exact List.length_pos_of_ne_nil dWrap.1.nonempty
  have hlast0 : b0.1.lines.getD (b0.1.steps.length - 1) PForm.bot = PForm.wrapImp extRev goal := by
    rw [b0.2.1, b0.2.2.1]; exact dWrap.1.last_eq
  let W := PForm.listFormSize (pefExtHyps π.base π.defs) + π.defs.length + goal.formSize
  let res := elimExtLoopPureRF π.base goal π.goal_lt W π.defs π.extValid (Nat.le_refl _) b0.1 hpos0 hlast0
  ⟨{ steps := res.1.steps
     valid := res.1.valid
     nonempty := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le hpos0 res.2.1)
     last_eq := res.2.2.1 },
   ⟨by
     change res.1.linesSize ≤ pureRFSimEFConst * (π.proofSize + 1) ^ 3
     set S := π.proofSize
     have hExtLe : PForm.listFormSize (pefExtHyps π.base π.defs) ≤ S := Nat.le_add_right _ _
     have hPrfLe : π.proof.proofSize ≤ S := Nat.le_add_left _ _
     have hDefsLen : π.defs.length ≤ PForm.listFormSize (pefExtHyps π.base π.defs) := by
       rw [← pefExtHyps_length π.base π.defs]; exact list_length_le_listFormSize_local _
     have hGoalLe : goal.formSize ≤ π.proof.proofSize := by
       let run := genFregeRun stdPFormRules [] π.proof.steps
       have hrunLen : run.length = π.proof.steps.length := by
         dsimp only [run]; rw [genFregeRun_length, List.length_nil, Nat.zero_add]
       have hpos : π.proof.steps.length - 1 < run.length := by
         have := List.length_pos_of_ne_nil π.proof.nonempty; omega
       have hmem : run[π.proof.steps.length - 1]'hpos ∈ run := List.getElem_mem hpos
       have heq : run[π.proof.steps.length - 1]'hpos = goal := by
         simpa [run, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos] using π.proof.last_eq
       rw [heq] at hmem
       exact nat_le_sum_of_mem (List.mem_map.mpr ⟨goal, hmem, rfl⟩)
     have hWle : W ≤ 3 * S := by dsimp only [W]; omega
     have hRevSz : PForm.listFormSize extRev + extRev.length ≤ 2 * S := by
       dsimp only [extRev]
       rw [listFormSize_reverse_local, List.length_reverse, pefExtHyps_length]; omega
     have hLinesLe : π_rev.proofLines ≤ S :=
       Nat.le_trans π.proof.proofLines_le_proofSize hPrfLe
     have hWrapBound : b0.1.linesSize ≤ 726 * (S + 1) ^ 3 := by
       have h0 := b0.2.2.2.1
       have h1 : dWrap.1.proofSize ≤
           π_rev.proofLines * (121 * (PForm.listFormSize extRev + extRev.length + 1) *
             (PForm.listFormSize extRev + extRev.length + π.proof.proofSize + 2)) := dWrap.2
       have hf1 : PForm.listFormSize extRev + extRev.length + 1 ≤ 2 * (S + 1) := by omega
       have hf2 : PForm.listFormSize extRev + extRev.length + π.proof.proofSize + 2 ≤ 3 * (S + 1) := by
         omega
       have hf0 : π_rev.proofLines ≤ S + 1 := by omega
       have hprod1 : 121 * (PForm.listFormSize extRev + extRev.length + 1) *
           (PForm.listFormSize extRev + extRev.length + π.proof.proofSize + 2) ≤
           121 * (2 * (S + 1)) * (3 * (S + 1)) :=
         Nat.mul_le_mul (Nat.mul_le_mul_left 121 hf1) hf2
       have hprod2 : π_rev.proofLines *
           (121 * (PForm.listFormSize extRev + extRev.length + 1) *
             (PForm.listFormSize extRev + extRev.length + π.proof.proofSize + 2)) ≤
           (S + 1) * (121 * (2 * (S + 1)) * (3 * (S + 1))) :=
         Nat.mul_le_mul hf0 hprod1
       have halg : (S + 1) * (121 * (2 * (S + 1)) * (3 * (S + 1))) = 726 * (S + 1) ^ 3 := by
         rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
         simp only [Nat.mul_assoc]
         rw [Nat.mul_left_comm (S + 1) 121, Nat.mul_left_comm (S + 1) 2,
           Nat.mul_left_comm (S + 1) 3, Nat.mul_left_comm (S + 1) 3,
           ← Nat.mul_assoc 121 2, ← Nat.mul_assoc (121 * 2) 3]
       exact Nat.le_trans (Nat.le_of_eq h0) (Nat.le_trans h1 (Nat.le_trans hprod2 (Nat.le_of_eq halg)))
     have hElimBound : π.defs.length * (pureRFElimStepConst * W) ≤
         (3 * pureRFElimStepConst) * (S + 1) ^ 3 := by
       have h1 : π.defs.length ≤ S + 1 := by omega
       have h2 : pureRFElimStepConst * W ≤ pureRFElimStepConst * (3 * (S + 1)) :=
         Nat.mul_le_mul_left _ (by omega)
       have h3 : π.defs.length * (pureRFElimStepConst * W) ≤
           (S + 1) * (pureRFElimStepConst * (3 * (S + 1))) :=
         Nat.mul_le_mul h1 h2
       have h4 : (S + 1) * (pureRFElimStepConst * (3 * (S + 1))) ≤
           (S + 1) * ((S + 1) * (pureRFElimStepConst * (3 * (S + 1)))) :=
         Nat.le_mul_of_pos_left _ (by omega)
       have halg : (S + 1) * ((S + 1) * (pureRFElimStepConst * (3 * (S + 1)))) =
           (3 * pureRFElimStepConst) * (S + 1) ^ 3 := by
         rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
         simp only [Nat.mul_assoc]
         rw [Nat.mul_left_comm (S + 1) pureRFElimStepConst, Nat.mul_left_comm (S + 1) pureRFElimStepConst,
           Nat.mul_left_comm (S + 1) 3, Nat.mul_left_comm (S + 1) 3]
         exact Nat.mul_left_comm pureRFElimStepConst 3 _
       omega
     have hRes := res.2.2.2.1
     dsimp only [pureRFSimEFConst]
     rw [Nat.add_mul]
     omega,
    res.2.2.2.2 b0.2.2.2.2⟩⟩

/-- Constructive pure-literal compiler from Extended Frege (`PEFDeriv [] goal`) to DAG Renaming
Frege (`RFDeriv goal`). -/
def efToPureRF {goal : PForm} (π : PEFDeriv [] goal) : RFDeriv goal :=
  (efToPureRFWithBound π).1

/-- Every step emitted by `efToPureRF` uses strictly pure literal renamings (`var` / `negVar`),
with zero truth constants (`⊥` / `⊤`). -/
theorem efToPureRF_isPureLit {goal : PForm} (π : PEFDeriv [] goal) :
    (efToPureRF π).IsPureLit :=
  (efToPureRFWithBound π).2.2

/-- **Buss (1995) Pure-Literal `EF ≤_p rF`:**
DAG Renaming Frege (even restricted to pure literal renamings without truth constants) `p`-simulates
Extended Frege with an explicit cubic bound `≤ pureRFSimEFConst * (π.proofSize + 1) ^ 3`. -/
theorem pureRF_p_simulates_ef {goal : PForm} (π : PEFDeriv [] goal) :
    (efToPureRF π).proofSize ≤ pureRFSimEFConst * (π.proofSize + 1) ^ 3 :=
  (efToPureRFWithBound π).2.1

/-- **Backward Simulation `rF ≤_p EF`:**
Extended Frege `p`-simulates DAG Renaming Frege via `rfToSF` and Dowd / Krajíček–Pudlák `sfToEF`. -/
theorem ef_p_simulates_rf {goal : PForm} (π : RFDeriv goal) :
    (sfToEF (rfToSF π)).proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4 := by
  have h := ef_p_simulates_sf (rfToSF π)
  rwa [rfToSF_proofSize] at h

/-- **Buss (1995) Equivalence `rF ≡_p EF`:**
DAG Renaming Frege (even pure-literal `rF`) and Extended Frege mutually `p`-simulate each other
(`O(S^3)` forward, `O(S^4)` backward). -/
theorem rf_p_equiv_ef :
    (∀ {goal : PForm} (π : PEFDeriv [] goal),
      ∃ π' : RFDeriv goal, π'.IsPureLit ∧ π'.proofSize ≤ pureRFSimEFConst * (π.proofSize + 1) ^ 3) ∧
    (∀ {goal : PForm} (π : RFDeriv goal),
      ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4) :=
  ⟨fun π => ⟨efToPureRF π, efToPureRF_isPureLit π, pureRF_p_simulates_ef π⟩,
   fun π => ⟨sfToEF (rfToSF π), ef_p_simulates_rf π⟩⟩

/-- **Buss (1995) Equivalence `rF ≡_p SF`:**
DAG Renaming Frege and DAG Substitution Frege mutually `p`-simulate each other (`1×` forward,
polynomial backward via `sfToEF` then `efToPureRF`). -/
theorem rf_p_equiv_sf :
    (∀ {goal : PForm} (π : RFDeriv goal), ∃ π' : SFDeriv goal, π'.proofSize ≤ π.proofSize) ∧
    (∀ {goal : PForm} (π : SFDeriv goal),
      ∃ π' : RFDeriv goal, π'.IsPureLit ∧
        π'.proofSize ≤ pureRFSimEFConst * (sfToEFConst * (π.proofSize + 1) ^ 4 + 1) ^ 3) :=
  ⟨fun π => ⟨rfToSF π, Nat.le_of_eq (rfToSF_proofSize π)⟩,
   fun π =>
     let πEF := sfToEF π
     have hEF := ef_p_simulates_sf π
     ⟨efToPureRF πEF, efToPureRF_isPureLit πEF,
      Nat.le_trans (pureRF_p_simulates_ef πEF)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hEF 1) 3))⟩⟩

/-- **Equivalence `rF ≡_p SF₀₁`:**
DAG Renaming Frege and `0/1`-Substitution Frege mutually `p`-simulate each other. -/
theorem rf_p_equiv_sf01 :
    (∀ {goal : PForm} (π : SF01Deriv goal), ∃ π' : RFDeriv goal, π'.proofSize ≤ π.proofSize) ∧
    (∀ {goal : PForm} (π : RFDeriv goal),
      ∃ π' : SF01Deriv goal,
        π'.proofSize ≤ cookReckhowEFToSFConst * (sfToEFConst * (π.proofSize + 1) ^ 4 + 1) ^ 3) :=
  ⟨fun π => ⟨sf01ToRF π, Nat.le_of_eq (sf01ToRF_proofSize π)⟩,
   fun π =>
     let πEF := sfToEF (rfToSF π)
     have hEF := ef_p_simulates_rf π
     ⟨efToSF01 πEF, Nat.le_trans (sf01_p_simulates_ef πEF)
       (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hEF 1) 3))⟩⟩

/-! ## Section 3: Tree-Like Substitution Frege Equals DAG `SF` & `EF` (`tSF ≡_p SF ≡_p EF`) -/

private def pformIffReflSchema : FDeriv [] ((PForm.var 0).iff (PForm.var 0)) :=
  .mp (.mp (rfAndIntroSchema ((PForm.var 0).imp (PForm.var 0)) ((PForm.var 0).imp (PForm.var 0)))
    (fDeriv_id [] (PForm.var 0))) (fDeriv_id [] (PForm.var 0))

private def pformIffReflBound : Nat := 4000

private theorem pformIffReflSchema_treeSize_le :
    pformIffReflSchema.treeSize ≤ pformIffReflBound := by decide

private def pformIffRefl (D : PForm) : FDeriv [] (D.iff D) :=
  pformIffReflSchema.subst (fun _ => D)

private theorem pformIffRefl_treeSize_le (D : PForm) :
    (pformIffRefl D).treeSize ≤ pformIffReflBound * D.formSize :=
  Nat.le_trans (FDeriv.treeSize_subst_le (fun _ => D) pformIffReflSchema D.formSize
    D.formSize_pos (fun _ => Nat.le_refl _)) (Nat.mul_le_mul_right _ pformIffReflSchema_treeSize_le)

private theorem subst_def_iff_imp (v : Nat) (D B : PForm)
    (hD : D.occursIn v = false) (hB : B.occursIn v = false) :
    (((PForm.var v).iff D).imp B).subst (fun w => if w = v then D else PForm.var w) =
      (D.iff D).imp B := by
  have h1 : D.subst (fun w => if w = v then D else PForm.var w) = D :=
    PForm.subst_single_unused D hD
  have h2 : B.subst (fun w => if w = v then D else PForm.var w) = B :=
    PForm.subst_single_unused D hB
  simp only [PForm.subst, PForm.iff, PForm.and, PForm.neg, ↓reduceIte]
  rw [h1, h2]

private theorem tsfDeriv_treeSize_cast {φ ψ : PForm} (h : φ = ψ) (d : TSFDeriv φ) :
    (h ▸ d).treeSize = d.treeSize := by
  subst h; rfl

/-- Constant additive overhead per extension variable in single-use tree-like substitution elimination. -/
def tsfElimStepConst : Nat := pformIffReflBound + 20

/-- **Single-Use Tree-Like Extension Elimination (`elimOneExtVarTSF`):**
given a tree-like substitution proof `t : TSFDeriv (((var v).iff D).imp B)` with `v ∉ D, B`,
substitutes `v ↦ D` **once** (no tree duplication!) and detaches `D ↔ D`, adding only
`O(|D| + |B|)` to `treeSize`. -/
def elimOneExtVarTSF (v : Nat) (D B : PForm)
    (hD : D.occursIn v = false) (hB : B.occursIn v = false)
    (t : TSFDeriv (((PForm.var v).iff D).imp B)) : TSFDeriv B :=
  let σ : Nat → PForm := fun w => if w = v then D else PForm.var w
  let tSub : TSFDeriv ((D.iff D).imp B) :=
    subst_def_iff_imp v D B hD hB ▸ TSFDeriv.subst σ t
  .mp tSub (fDerivToTSF (pformIffRefl D))

/-- Linear additive size bound for `elimOneExtVarTSF`. -/
theorem elimOneExtVarTSF_treeSize_le (v : Nat) (D B : PForm)
    (hD : D.occursIn v = false) (hB : B.occursIn v = false)
    (t : TSFDeriv (((PForm.var v).iff D).imp B)) :
    (elimOneExtVarTSF v D B hD hB t).treeSize ≤
      t.treeSize + tsfElimStepConst * (D.formSize + B.formSize) := by
  dsimp only [elimOneExtVarTSF, TSFDeriv.treeSize]
  rw [tsfDeriv_treeSize_cast, fDerivToTSF_treeSize]
  dsimp only [TSFDeriv.treeSize]
  rw [subst_def_iff_imp v D B hD hB]
  have hrefl := pformIffRefl_treeSize_le D
  have hDpos := D.formSize_pos
  have hBpos := B.formSize_pos
  have hf : ((D.iff D).imp B).formSize = 4 * D.formSize + B.formSize + 8 := by
    simp only [PForm.formSize, PForm.formSize_iff]; omega
  dsimp only [tsfElimStepConst]
  rw [Nat.add_mul, Nat.mul_add]
  omega

private def elimExtLoopTSF (base : Nat) (goal : PForm) (hgoal : goal.maxVarSucc ≤ base)
    (W : Nat) :
    (defs : List PForm) → pefExtValid base defs →
    PForm.listFormSize (pefExtHyps base defs) + defs.length + goal.formSize ≤ W →
    (t : TSFDeriv (PForm.wrapImp (pefExtHyps base defs).reverse goal)) →
    { t' : TSFDeriv goal //
      t'.treeSize ≤ t.treeSize + defs.length * (tsfElimStepConst * W) } := fun defs =>
  List.reverseRecOn defs
    (fun _ _ t => ⟨t, by simp only [List.length_nil, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _⟩)
    (fun init D ih hvalid hW t => by
      have hvSplit := (pefExtValid_append base init [D]).mp hvalid
      have hvInit : pefExtValid base init := hvSplit.1
      have hDmax : D.maxVarSucc ≤ base + init.length := hvSplit.2.1
      have hrev := pefExtHyps_reverse_snoc_local base init D
      let v := base + init.length
      let B := PForm.wrapImp (pefExtHyps base init).reverse goal
      have hDv : D.occursIn v = false := occursIn_false_of_maxVarSucc_le_local hDmax
      have hBmax : B.maxVarSucc ≤ v :=
        maxVarSucc_wrapImp_le_local _ _ v
          (fun h hm => maxVarSucc_pefExtHyps_le_local base init hvInit h (List.mem_reverse.mp hm))
          (Nat.le_trans hgoal (Nat.le_add_right base init.length))
      have hBv : B.occursIn v = false := occursIn_false_of_maxVarSucc_le_local hBmax
      have hCastEq : PForm.wrapImp (pefExtHyps base (init ++ [D])).reverse goal =
          ((PForm.var v).iff D).imp B := by
        rw [hrev, PForm.wrapImp_cons]
      let tCast : TSFDeriv (((PForm.var v).iff D).imp B) := hCastEq ▸ t
      let tNext : TSFDeriv B := elimOneExtVarTSF v D B hDv hBv tCast
      have hExtApp : PForm.listFormSize (pefExtHyps base (init ++ [D])) =
          PForm.listFormSize (pefExtHyps base init) + ((PForm.var v).iff D).formSize := by
        rw [pefExtHyps_append, pefExtHyps, pefExtHyps]
        simp only [PForm.listFormSize, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
        rfl
      have hDB_le_W : D.formSize + B.formSize ≤ W := by
        have hBs : B.formSize =
            init.length + PForm.listFormSize (pefExtHyps base init) + goal.formSize := by
          dsimp only [B]
          rw [PForm.formSize_wrapImp, List.length_reverse, pefExtHyps_length]
          have hr := listFormSize_reverse_local (pefExtHyps base init)
          simp only [PForm.listFormSize] at hr ⊢; rw [hr]
        have hIffD : D.formSize ≤ ((PForm.var v).iff D).formSize := by
          simp only [PForm.iff, PForm.and, PForm.neg, PForm.formSize]; omega
        rw [hExtApp, List.length_append, List.length_singleton] at hW
        omega
      have hWinit : PForm.listFormSize (pefExtHyps base init) + init.length + goal.formSize ≤ W := by
        rw [hExtApp, List.length_append, List.length_singleton] at hW
        omega
      let recRes := ih hvInit hWinit tNext
      refine ⟨recRes.1, ?_⟩
      have h1 := elimOneExtVarTSF_treeSize_le v D B hDv hBv tCast
      rw [tsfDeriv_treeSize_cast hCastEq t] at h1
      have h2 := recRes.2
      dsimp only [tNext] at h2
      have hmul : tsfElimStepConst * (D.formSize + B.formSize) ≤ tsfElimStepConst * W :=
        Nat.mul_le_mul_left _ hDB_le_W
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul] at h2 ⊢
      omega)

/-- Explicit polynomial constant for `EF ≤_p tSF` (`O(S^9)` tree-size bound). -/
def efToTSFConst : Nat := dagToTreePFormConst * 727 ^ 3 + 3 * tsfElimStepConst

private def efToTSFWithBound {goal : PForm} (π : PEFDeriv [] goal) :
    { t : TSFDeriv goal // t.treeSize ≤ efToTSFConst * (π.proofSize + 1) ^ 9 } := by
  let extRev := (pefExtHyps π.base π.defs).reverse
  have hweaken : genFregeStepsValid (extRev ++ []) stdPFormRules [] π.proof.steps = true :=
    genFregeStepsValid_weaken_local stdPFormRules
      (fun h hm => by
        have hm' : (h : PForm) ∈ pefExtHyps π.base π.defs := by
          rcases List.mem_append.mp hm with h1 | h2
          · exact h1
          · cases h2
        exact List.mem_append_left [] (List.mem_reverse.mpr hm'))
      [] π.proof.steps π.proof.valid
  let π_rev : GenFregeDeriv stdPFormRules (extRev ++ []) goal :=
    { steps := π.proof.steps, valid := hweaken, nonempty := π.proof.nonempty, last_eq := π.proof.last_eq }
  let dWrap := dagWrapImp extRev [] π_rev
  let dTree : FDeriv [] (PForm.wrapImp extRev goal) := dagPFormToFDeriv dWrap.1
  let t0 : TSFDeriv (PForm.wrapImp extRev goal) := fDerivToTSF dTree
  let W := PForm.listFormSize (pefExtHyps π.base π.defs) + π.defs.length + goal.formSize
  let res := elimExtLoopTSF π.base goal π.goal_lt W π.defs π.extValid (Nat.le_refl _) t0
  refine ⟨res.1, ?_⟩
  set S := π.proofSize
  have hExtLe : PForm.listFormSize (pefExtHyps π.base π.defs) ≤ S := Nat.le_add_right _ _
  have hPrfLe : π.proof.proofSize ≤ S := Nat.le_add_left _ _
  have hDefsLen : π.defs.length ≤ PForm.listFormSize (pefExtHyps π.base π.defs) := by
    rw [← pefExtHyps_length π.base π.defs]; exact list_length_le_listFormSize_local _
  have hGoalLe : goal.formSize ≤ π.proof.proofSize := by
    let run := genFregeRun stdPFormRules [] π.proof.steps
    have hrunLen : run.length = π.proof.steps.length := by
      dsimp only [run]; rw [genFregeRun_length, List.length_nil, Nat.zero_add]
    have hpos : π.proof.steps.length - 1 < run.length := by
      have := List.length_pos_of_ne_nil π.proof.nonempty; omega
    have hmem : run[π.proof.steps.length - 1]'hpos ∈ run := List.getElem_mem hpos
    have heq : run[π.proof.steps.length - 1]'hpos = goal := by
      simpa [run, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos] using π.proof.last_eq
    rw [heq] at hmem
    exact nat_le_sum_of_mem (List.mem_map.mpr ⟨goal, hmem, rfl⟩)
  have hWle : W ≤ 3 * S := by dsimp only [W]; omega
  have hRevSz : PForm.listFormSize extRev + extRev.length ≤ 2 * S := by
    dsimp only [extRev]
    rw [listFormSize_reverse_local, List.length_reverse, pefExtHyps_length]; omega
  have hLinesLe : π_rev.proofLines ≤ S :=
    Nat.le_trans π.proof.proofLines_le_proofSize hPrfLe
  have hWrapLe : dWrap.1.proofSize ≤ 726 * (S + 1) ^ 3 := by
    have h1 := dWrap.2
    have hf1 : PForm.listFormSize extRev + extRev.length + 1 ≤ 2 * (S + 1) := by omega
    have hf2 : PForm.listFormSize extRev + extRev.length + π.proof.proofSize + 2 ≤ 3 * (S + 1) := by
      omega
    have hf0 : π_rev.proofLines ≤ S + 1 := by omega
    have hprod1 : 121 * (PForm.listFormSize extRev + extRev.length + 1) *
        (PForm.listFormSize extRev + extRev.length + π.proof.proofSize + 2) ≤
        121 * (2 * (S + 1)) * (3 * (S + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 121 hf1) hf2
    have hprod2 := Nat.mul_le_mul hf0 hprod1
    have halg : (S + 1) * (121 * (2 * (S + 1)) * (3 * (S + 1))) = 726 * (S + 1) ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm (S + 1) 121, Nat.mul_left_comm (S + 1) 2,
        Nat.mul_left_comm (S + 1) 3, Nat.mul_left_comm (S + 1) 3,
        ← Nat.mul_assoc 121 2, ← Nat.mul_assoc (121 * 2) 3]
    exact Nat.le_trans h1 (Nat.le_trans hprod2 (Nat.le_of_eq halg))
  have hWrapPlus1 : dWrap.1.proofSize + 1 ≤ 727 * (S + 1) ^ 3 := by
    have hpowPos : 1 ≤ (S + 1) ^ 3 := Nat.one_le_pow 3 (S + 1) (Nat.succ_pos S)
    omega
  have hTreeLe : t0.treeSize ≤ dagToTreePFormConst * 727 ^ 3 * (S + 1) ^ 9 := by
    dsimp only [t0]
    rw [fDerivToTSF_treeSize]
    have ht1 := dagPFormToFDeriv_treeSize_le dWrap.1
    have ht2 : (dWrap.1.proofSize + 1) ^ 3 ≤ (727 * (S + 1) ^ 3) ^ 3 :=
      Nat.pow_le_pow_left hWrapPlus1 3
    rw [Nat.mul_pow, ← Nat.pow_mul] at ht2
    have ht3 : dagToTreePFormConst * (dWrap.1.proofSize + 1) ^ 3 ≤
        dagToTreePFormConst * (727 ^ 3 * (S + 1) ^ 9) :=
      Nat.mul_le_mul_left dagToTreePFormConst ht2
    exact Nat.le_trans ht1 (Nat.le_trans ht3 (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  have hPow29 : (S + 1) ^ 2 ≤ (S + 1) ^ 9 :=
    Nat.pow_le_pow_right (Nat.succ_pos S) (by decide)
  have hElimLe : π.defs.length * (tsfElimStepConst * W) ≤ (3 * tsfElimStepConst) * (S + 1) ^ 9 := by
    have h1 : π.defs.length ≤ S + 1 := by omega
    have h2 : tsfElimStepConst * W ≤ tsfElimStepConst * (3 * (S + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : π.defs.length * (tsfElimStepConst * W) ≤
        (S + 1) * (tsfElimStepConst * (3 * (S + 1))) :=
      Nat.mul_le_mul h1 h2
    have halg : (S + 1) * (tsfElimStepConst * (3 * (S + 1))) = (3 * tsfElimStepConst) * (S + 1) ^ 2 := by
      rw [Nat.pow_two]; simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm (S + 1) tsfElimStepConst, Nat.mul_left_comm (S + 1) 3]
      exact Nat.mul_left_comm tsfElimStepConst 3 _
    exact Nat.le_trans h3 (Nat.le_trans (Nat.le_of_eq halg) (Nat.mul_le_mul_left _ hPow29))
  have hRes := res.2
  dsimp only [efToTSFConst]
  rw [Nat.add_mul]
  omega

/-- Constructive polynomial-size compiler from Extended Frege (`PEFDeriv [] goal`) to Tree-like
Substitution Frege (`TSFDeriv goal`). -/
def efToTSF {goal : PForm} (π : PEFDeriv [] goal) : TSFDeriv goal :=
  (efToTSFWithBound π).1

/-- **Buss (1995) Theorem (`EF ≤_p tSF`):**
Tree-like Substitution Frege `p`-simulates Extended Frege with an explicit polynomial tree-size
bound `(efToTSF π).treeSize ≤ efToTSFConst * (π.proofSize + 1) ^ 9`. -/
theorem tsf_p_simulates_ef {goal : PForm} (π : PEFDeriv [] goal) :
    (efToTSF π).treeSize ≤ efToTSFConst * (π.proofSize + 1) ^ 9 :=
  (efToTSFWithBound π).2

/-- Constructive polynomial-size compiler from DAG Substitution Frege (`SFDeriv goal`) to
Tree-like Substitution Frege (`TSFDeriv goal`) via `sfToEF` and `efToTSF`. -/
def sfToTSF {goal : PForm} (π : SFDeriv goal) : TSFDeriv goal :=
  efToTSF (sfToEF π)

/-- **Buss (1995) Theorem (`SF ≤_p tSF`):**
Tree-like Substitution Frege `p`-simulates DAG Substitution Frege with explicit polynomial size. -/
theorem tsf_p_simulates_sf {goal : PForm} (π : SFDeriv goal) :
    (sfToTSF π).treeSize ≤
      efToTSFConst * (sfToEFConst * (π.proofSize + 1) ^ 4 + 1) ^ 9 := by
  dsimp only [sfToTSF]
  have hEF := ef_p_simulates_sf π
  exact Nat.le_trans (tsf_p_simulates_ef (sfToEF π))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hEF 1) 9))

/-- **Buss (1995) Equivalence `tSF ≡_p SF`:**
Tree-like Substitution Frege and DAG Substitution Frege mutually `p`-simulate each other. -/
theorem tsf_p_equiv_sf :
    (∀ {goal : PForm} (π : TSFDeriv goal), ∃ π' : SFDeriv goal, π'.proofSize ≤ π.treeSize) ∧
    (∀ {goal : PForm} (π : SFDeriv goal),
      ∃ π' : TSFDeriv goal,
        π'.treeSize ≤ efToTSFConst * (sfToEFConst * (π.proofSize + 1) ^ 4 + 1) ^ 9) :=
  ⟨fun π => ⟨tsfToSF π, Nat.le_of_eq (tsfToSF_proofSize π)⟩,
   fun π => ⟨sfToTSF π, tsf_p_simulates_sf π⟩⟩

/-- **Buss (1995) Equivalence `tSF ≡_p EF`:**
Tree-like Substitution Frege and Extended Frege mutually `p`-simulate each other. -/
theorem tsf_p_equiv_ef :
    (∀ {goal : PForm} (π : TSFDeriv goal),
      ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ sfToEFConst * (π.treeSize + 1) ^ 4) ∧
    (∀ {goal : PForm} (π : PEFDeriv [] goal),
      ∃ π' : TSFDeriv goal, π'.treeSize ≤ efToTSFConst * (π.proofSize + 1) ^ 9) :=
  ⟨fun π => ⟨sfToEF (tsfToSF π), by
      have h := ef_p_simulates_sf (tsfToSF π); rwa [tsfToSF_proofSize] at h⟩,
   fun π => ⟨efToTSF π, tsf_p_simulates_ef π⟩⟩

/-- **Buss (1995) Equivalence `tSF ≡_p rF`:**
Tree-like Substitution Frege and DAG Renaming Frege mutually `p`-simulate each other. -/
theorem tsf_p_equiv_rf :
    (∀ {goal : PForm} (π : TSFDeriv goal),
      ∃ π' : RFDeriv goal, π'.IsPureLit ∧
        π'.proofSize ≤ pureRFSimEFConst * (sfToEFConst * (π.treeSize + 1) ^ 4 + 1) ^ 3) ∧
    (∀ {goal : PForm} (π : RFDeriv goal),
      ∃ π' : TSFDeriv goal,
        π'.treeSize ≤ efToTSFConst * (sfToEFConst * (π.proofSize + 1) ^ 4 + 1) ^ 9) :=
  ⟨fun π =>
     let πEF := sfToEF (tsfToSF π)
     have hEF : πEF.proofSize ≤ sfToEFConst * (π.treeSize + 1) ^ 4 := by
       have h := ef_p_simulates_sf (tsfToSF π); rwa [tsfToSF_proofSize] at h
     ⟨efToPureRF πEF, efToPureRF_isPureLit πEF,
      Nat.le_trans (pureRF_p_simulates_ef πEF)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hEF 1) 3))⟩,
   fun π => ⟨sfToTSF (rfToSF π), by
     have h := tsf_p_simulates_sf (rfToSF π); rwa [rfToSF_proofSize] at h⟩⟩

/-! ## Section 4: Serial / Single-Branch Frege (`SerialFrege ≡_p tF ≡_p F ≡_p NC¹-F`) -/

private def dagToSerialRun (steps : List DAGStep) (hv : DAGStepsValid steps) :
    (m : Nat) → (hm : m ≤ steps.length) →
    SerialFregeProof (forestForm (dagToTreeRun steps hv m hm).forest)
  | 0, _ => .base (.ax .axTop)
  | m + 1, hm =>
      let hk : m < steps.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      let st := dagToTreeRun steps hv m (Nat.le_of_lt hk)
      let Lk := (steps[m]).formula
      let F := st.forest
      let h_imp := dagToTreeStepImp steps hv m hk st
      let h_step : TreeFregeProof (.imp (forestForm F) (forestForm (forestPush Lk F))) :=
        tfSyl (tfAndI_under (tfId (forestForm F)) h_imp) (tfForestPushTree (.leaf Lk) F)
      .step h_step (dagToSerialRun steps hv m (Nat.le_of_lt hk))

private theorem dagToSerialRun_toTree (steps : List DAGStep) (hv : DAGStepsValid steps) :
    ∀ (m : Nat) (hm : m ≤ steps.length),
      (dagToSerialRun steps hv m hm).toTree = (dagToTreeRun steps hv m hm).proof
  | 0, _ => rfl
  | m + 1, hm => by
      dsimp only [dagToSerialRun, SerialFregeProof.toTree, dagToTreeRun, dagToTreeStepClean]
      rw [dagToSerialRun_toTree steps hv m (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm))]

private theorem dagToSerialRun_spineLen (steps : List DAGStep) (hv : DAGStepsValid steps) :
    ∀ (m : Nat) (hm : m ≤ steps.length),
      (dagToSerialRun steps hv m hm).spineLen = m
  | 0, _ => rfl
  | m + 1, hm => by
      dsimp only [dagToSerialRun, SerialFregeProof.spineLen]
      rw [dagToSerialRun_spineLen steps hv m (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm))]

private theorem dagToSerialRun_maxStepSize (steps : List DAGStep) (hv : DAGStepsValid steps) :
    ∀ (m : Nat) (hm : m ≤ steps.length),
      (dagToSerialRun steps hv m hm).maxStepSize ≤
        3000 * (((steps.map DAGStep.formula).map BForm.bSize).sum + 1) ^ 2
  | 0, _ => by
      dsimp only [dagToSerialRun, SerialFregeProof.maxStepSize, TreeFregeProof.treeSize,
        FregeAxiom.formula, BForm.bSize]
      have hpos : 1 ≤ (((steps.map DAGStep.formula).map BForm.bSize).sum + 1) ^ 2 :=
        Nat.one_le_pow 2 _ (Nat.succ_pos _)
      omega
  | m + 1, hm => by
      have hk : m < steps.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      have ih := dagToSerialRun_maxStepSize steps hv m (Nat.le_of_lt hk)
      have hstep := dagToTreeStepClean_size_le steps hv m hk (dagToTreeRun steps hv m (Nat.le_of_lt hk))
      dsimp only at hstep
      rw [Nat.add_comm ((dagToTreeRun steps hv m (Nat.le_of_lt hk)).proof.treeSize)] at hstep
      exact Nat.max_le.mpr
        ⟨Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_add_le_add_right hstep), ih⟩

private theorem dag_last_mem_local {φ : BForm} (π : DAGFregeProof φ) :
    φ ∈ forestLeaves (dagToTreeRun π.steps π.valid π.steps.length (Nat.le_refl _)).forest := by
  have hpos := list_length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos Nat.zero_lt_one
  have hmem := (dagToTreeRun π.steps π.valid π.steps.length (Nat.le_refl _)).mem_prefix
    (π.steps.length - 1) hlt hlt
  rwa [← List.getLast_eq_getElem π.nonempty, π.concl_eq] at hmem

/-- **Serial / Single-Branch Frege Compiler (`dagToSerialFrege`):**
compiles any `DAGFregeProof φ` into a right-linear single-spine `SerialFregeProof φ` whose
`toTree` projection equals `dagToTreeFrege π` definitionally! -/
def dagToSerialFrege {φ : BForm} (π : DAGFregeProof φ) : SerialFregeProof φ :=
  .step (tfForestProj _ φ (dag_last_mem_local π))
    (dagToSerialRun π.steps π.valid π.steps.length (Nat.le_refl _))

/-- Exact definitional tree equivalence `(dagToSerialFrege π).toTree = dagToTreeFrege π`. -/
theorem dagToSerialFrege_toTree {φ : BForm} (π : DAGFregeProof φ) :
    (dagToSerialFrege π).toTree = dagToTreeFrege π := by
  dsimp only [dagToSerialFrege, SerialFregeProof.toTree, dagToTreeFrege]
  rw [dagToSerialRun_toTree]

/-- Exact spine length `(dagToSerialFrege π).spineLen = π.steps.length + 1`. -/
theorem dagToSerialFrege_spineLen {φ : BForm} (π : DAGFregeProof φ) :
    (dagToSerialFrege π).spineLen = π.steps.length + 1 := by
  dsimp only [dagToSerialFrege, SerialFregeProof.spineLen]
  rw [dagToSerialRun_spineLen]

/-- Cubic total symbol-size bound for `dagToSerialFrege`. -/
theorem serialFrege_p_simulates_dagFrege {φ : BForm} (π : DAGFregeProof φ) :
    (dagToSerialFrege π).totalSize ≤ 3500 * (π.dagSize + 1) ^ 3 := by
  rw [← (dagToSerialFrege π).toTree_treeSize, dagToSerialFrege_toTree]
  exact treeFrege_p_simulates_dagFrege π

/-- `O(log S)` formula-depth bound for `dagToSerialFrege`. -/
theorem dagToSerialFrege_maxDepth_le {φ : BForm} (π : DAGFregeProof φ) :
    (dagToSerialFrege π).maxDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1) + 18 := by
  rw [← (dagToSerialFrege π).toTree_maxDepth, dagToSerialFrege_toTree]
  exact dagToTreeFrege_depth_le π

/-- Quadratic per-step local transition size bound along the spine of `dagToSerialFrege`. -/
theorem dagToSerialFrege_maxStepSize_le {φ : BForm} (π : DAGFregeProof φ) :
    (dagToSerialFrege π).maxStepSize ≤ 3500 * (π.dagSize + 1) ^ 3 := by
  have h1 : (dagToSerialFrege π).maxStepSize ≤ (dagToSerialFrege π).totalSize := by
    have haux : ∀ {ψ : BForm} (s : SerialFregeProof ψ), s.maxStepSize ≤ s.totalSize := by
      intro ψ s
      induction s with
      | base p => exact Nat.le_refl _
      | step tr prev ih =>
          dsimp only [SerialFregeProof.maxStepSize, SerialFregeProof.totalSize]
          exact Nat.max_le.mpr ⟨by omega, by omega⟩
    exact haux (dagToSerialFrege π)
  exact Nat.le_trans h1 (serialFrege_p_simulates_dagFrege π)

/-- **Equivalence `SerialFrege ≡_p TreeFrege ≡_p DAGFrege`:**
single-branch serial Frege, tree-like Frege, and DAG Frege mutually `p`-simulate each other with
simultaneous `O(log S)` depth overhead. -/
theorem serialFrege_p_equiv_dagFrege :
    (∀ {φ : BForm} (s : SerialFregeProof φ),
      ∃ π : DAGFregeProof φ, π.dagSize ≤ s.totalSize ∧ π.dagMaxDepth ≤ s.maxDepth) ∧
    (∀ {φ : BForm} (π : DAGFregeProof φ),
      ∃ s : SerialFregeProof φ,
        s.spineLen = π.steps.length + 1 ∧
        s.totalSize ≤ 3500 * (π.dagSize + 1) ^ 3 ∧
        s.maxDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1) + 18) :=
  ⟨fun s =>
     let ⟨π, hsz, hd⟩ := dagFrege_p_simulates_treeFrege s.toTree
     ⟨π, by rwa [s.toTree_treeSize] at hsz, by rwa [s.toTree_maxDepth] at hd⟩,
   fun π => ⟨dagToSerialFrege π, dagToSerialFrege_spineLen π,
     serialFrege_p_simulates_dagFrege π, dagToSerialFrege_maxDepth_le π⟩⟩

/-- **Grand Synthesis of Buss (1995) Propositional Proof-Length Equivalences:**
unites the two sharp structural equivalence classes proved constructively in this module:
1. **Frege Class (`F ≡_p tF ≡_p trF ≡_p SerialF ≡_p NC¹-F`):** tree-like Frege, tree-like Renaming
   Frege (even with literal renamings, collapsing with zero blowup for pure variable renamings),
   single-branch serial Frege, and `O(log S)`-depth `NC¹`-Frege all `p`-simulate DAG Frege.
2. **Extended / Substitution Frege Class (`rF ≡_p tSF ≡_p SF ≡_p SF₀₁ ≡_p EF`):** DAG Renaming
   Frege (even pure-literal `rF` with zero constants) and Tree-like Substitution Frege both
   mutually `p`-simulate DAG Substitution Frege and Extended Frege. -/
theorem buss95_frege_structural_equivalences :
    -- (1) `trF ≡_p tF ≡_p F`
    ((∀ {φ : PForm} (d : TRFDeriv φ),
        ∃ π : GenFregeDeriv stdPFormRules [] φ, π.proofSize ≤ 3 * d.treeSize ^ 2) ∧
     (∀ {φ : PForm} (π : GenFregeDeriv stdPFormRules [] φ),
        ∃ d : TRFDeriv φ, d.treeSize ≤ dagToTreePFormConst * (π.proofSize + 1) ^ 3)) ∧
    -- (2) `SerialF ≡_p tF ≡_p F` with `O(log S)` depth
    ((∀ {φ : BForm} (s : SerialFregeProof φ),
        ∃ π : DAGFregeProof φ, π.dagSize ≤ s.totalSize ∧ π.dagMaxDepth ≤ s.maxDepth) ∧
     (∀ {φ : BForm} (π : DAGFregeProof φ),
        ∃ s : SerialFregeProof φ,
          s.spineLen = π.steps.length + 1 ∧
          s.totalSize ≤ 3500 * (π.dagSize + 1) ^ 3 ∧
          s.maxDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1) + 18)) ∧
    -- (3) `rF ≡_p EF` (with pure-literal `EF ≤_p rF`)
    ((∀ {goal : PForm} (π : PEFDeriv [] goal),
        ∃ π' : RFDeriv goal, π'.IsPureLit ∧
          π'.proofSize ≤ pureRFSimEFConst * (π.proofSize + 1) ^ 3) ∧
     (∀ {goal : PForm} (π : RFDeriv goal),
        ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4)) ∧
    -- (4) `tSF ≡_p SF ≡_p EF`
    ((∀ {goal : PForm} (π : TSFDeriv goal),
        ∃ π' : SFDeriv goal, π'.proofSize ≤ π.treeSize) ∧
     (∀ {goal : PForm} (π : SFDeriv goal),
        ∃ π' : TSFDeriv goal,
          π'.treeSize ≤ efToTSFConst * (sfToEFConst * (π.proofSize + 1) ^ 4 + 1) ^ 9)) :=
  ⟨trf_p_equiv_F, serialFrege_p_equiv_dagFrege, rf_p_equiv_ef, tsf_p_equiv_sf⟩

end PNP.BussRenamingFregeEquivEF
