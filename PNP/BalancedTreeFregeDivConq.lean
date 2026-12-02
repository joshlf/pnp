/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GeneralFregeSystemsAndBasesCore
import PNP.BasisFormulaBalancing
import PNP.ReckhowBasisIndependenceTheorem

/-!
# Balanced Divide-and-Conquer `DAG-Frege → Tree-Frege` Compiler over Arbitrary Bases

Provides the core tree-balancing infrastructure for the Bonet–Buss (*J. Symbolic Logic*
58(2):688–709, 1993; *Inf. Process. Lett.* 49(3):151–156, 1994) and Krajíček (*J. Symbolic Logic*
59(1):73–86, 1994) proof-structure robustness theorems parameterized over **arbitrary** functionally
complete finite Boolean bases `B` and **arbitrary** sound implicationally complete Frege rule sets
`R` (including single-connective bases such as `{NAND}` where derived conjunction and implication
duplicate subformulas):

1. **Fixed-Arity Combinator Templates & Rule-Under-Implication Lifting (`BalancedTemplates`, `ruleLiftTmpl`):**
   - Synthesizes `19` reusable `TreeFregeDeriv` combinators once per `KalmarKernel B R ops`
     (`top`, `impRefl`, `kLift`, `mp`, `syl`, `contract`, `andIntro`, `andProjL/R`, `stepBase/Left/Right`,
     `weakenBase/Left/Right`, `pushBase/Left/Right`, `comp2`), plus rule lifting `ruleLiftTmpl`
     converting every rule `r ∈ R` into a derivation from `[A → P₁, …, A → P_k]` to `A → C`.
2. **Fixed-Height Balanced Prefix Conjunction Trees (`maskTree`):**
   - Represents any prefix `A_0, …, A_{k-1}` of a DAG derivation (or active assumption stack of a
     Deduction Frege proof) as a complete height-`h` binary tree (`2^h` slots, `h = Nat.log2 L + 1`)
     over `ops.and` and `ops.topF`.
   - Proves additive `O(log L)` formula-depth growth (`formDepth_maskTree_le`) and polynomial formula
     symbol size (`formSize_maskTree_le`) even when `ops.and` duplicates both inputs.
3. **Balanced Divide-and-Conquer `DAG-Frege → Tree-Frege` (`dagToTreeDivConq`):**
   - Compiles any `DAGFregeDeriv B R Γ φ` (open or closed) into a `TreeFregeDeriv B R Γ φ` over the
     exact same basis `B`, rule set `R`, hypotheses `Γ`, and conclusion `φ`, with simultaneously
     `O(log L)` balanced proof-tree depth, `d.dagMaxDepth + O(log L)` formula depth, and polynomial
     symbol size (`dagToTreeDivConq_bounds`).
-/

namespace PNP.BalancedTreeFregeDivConq

open PNP.GeneralFregeRobustness
open PNP.BasisFormulaBalancing
open PNP.ReckhowBasisIndependence
open PNP.PigeonholeTreeResolution
open PNP.BoundedDepthFregeAndInterpolation

/-! ## Section 1: `TreeFregeDeriv` Graft/Depth Bounds and Fixed-Arity Combinator Templates -/

section TreeGraftAndTemplates

private theorem finSum_add : ∀ (n : Nat) (f g : Fin n → Nat),
    finSum n (fun i => f i + g i) = finSum n f + finSum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [finSum]
      have ih := finSum_add n (fun i => f i.succ) (fun i => g i.succ)
      omega

private theorem finSum_mul_right : ∀ (n : Nat) (f : Fin n → Nat) (c : Nat),
    finSum n (fun i => f i * c) = finSum n f * c
  | 0, _, _ => by simp [finSum]
  | n + 1, f, c => by
      simp only [finSum]
      rw [finSum_mul_right n (fun i => f i.succ) c, Nat.add_mul]

private theorem finMax_le_add_right (n : Nat) (f g : Fin n → Nat) (D : Nat)
    (h : ∀ i, f i ≤ g i + D) : finMax n f ≤ finMax n g + D :=
  (finMax_le_iff n f (finMax n g + D)).mpr fun i =>
    Nat.le_trans (h i) (Nat.add_le_add_right (le_finMax n g i) D)

private theorem finMax_le_max_right (n : Nat) (f g : Fin n → Nat) (F : Nat)
    (h : ∀ i, f i ≤ max (g i) F) : finMax n f ≤ max (finMax n g) F :=
  (finMax_le_iff n f (max (finMax n g) F)).mpr fun i =>
    Nat.le_trans (h i) (Nat.max_le.mpr ⟨Nat.le_trans (le_finMax n g i) (Nat.le_max_left _ _),
      Nat.le_max_right _ _⟩)

mutual
  private theorem raw_occurs_depth_le {B : ConnectiveSig} (σ : Nat → RawBasisForm B)
      (φ : RawBasisForm B) (v : Nat) (hv : φ.occursIn v = true) :
      (σ v).formDepth ≤ (φ.subst σ).formDepth :=
    match φ with
    | .var w => by
        simp only [RawBasisForm.occursIn, decide_eq_true_eq] at hv
        subst hv
        exact Nat.le_refl _
    | .app _ [] => by simp [RawBasisForm.occursIn, RawBasisForm.occursInList] at hv
    | .app c (a :: as) => by
        simp only [RawBasisForm.occursIn] at hv
        have h1 := rawList_occurs_depth_le σ (a :: as) v hv
        simp only [RawBasisForm.substList] at h1
        simp only [RawBasisForm.subst, RawBasisForm.substList, RawBasisForm.formDepth]
        omega
  termination_by sizeOf φ

  private theorem rawList_occurs_depth_le {B : ConnectiveSig} (σ : Nat → RawBasisForm B)
      (args : List (RawBasisForm B)) (v : Nat) (hv : RawBasisForm.occursInList v args = true) :
      (σ v).formDepth ≤ RawBasisForm.formDepthList (RawBasisForm.substList σ args) :=
    match args with
    | [] => by simp [RawBasisForm.occursInList] at hv
    | a :: as => by
        simp only [RawBasisForm.occursInList, Bool.or_eq_true] at hv
        simp only [RawBasisForm.substList, RawBasisForm.formDepthList]
        rcases hv with h1 | h2
        · exact Nat.le_trans (raw_occurs_depth_le σ a v h1) (Nat.le_max_left _ _)
        · exact Nat.le_trans (rawList_occurs_depth_le σ as v h2) (Nat.le_max_right _ _)
  termination_by sizeOf args
end

/-- If variable `v` occurs in `φ : BasisForm B`, then `(σ v).formDepth ≤ (φ.subst σ).formDepth`. -/
theorem formDepth_occurs_var_le {B : ConnectiveSig} (σ : Nat → BasisForm B) (φ : BasisForm B)
    {v : Nat} (hv : φ.occursIn v = true) : (σ v).formDepth ≤ (φ.subst σ).formDepth :=
  raw_occurs_depth_le (fun w => (σ w).val) φ.val v hv

/-- `TreeFregeDeriv.weaken` preserves `treeMaxFormulaDepth` identically. -/
@[simp] theorem treeMaxFormulaDepth_weaken {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ Γ' : List (BasisForm B)} (hsub : ∀ ψ ∈ Γ, ψ ∈ Γ') {φ : BasisForm B} :
    ∀ (d : TreeFregeDeriv B R Γ φ), (d.weaken hsub).treeMaxFormulaDepth = d.treeMaxFormulaDepth
  | .hyp _ => rfl
  | .rule _ _ children => by
      simp only [TreeFregeDeriv.weaken, TreeFregeDeriv.treeMaxFormulaDepth]
      congr 1
      exact finMax_congr _ _ _ fun i => treeMaxFormulaDepth_weaken hsub (children i)

/-- Maximum formula depth under `TreeFregeDeriv.subst` increases by at most `D`. -/
theorem treeMaxFormulaDepth_subst_le {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} (τ : Nat → BasisForm B) (D : Nat) (hD : ∀ v, (τ v).formDepth ≤ D)
    {φ : BasisForm B} : ∀ (d : TreeFregeDeriv B R Γ φ),
      (d.subst τ).treeMaxFormulaDepth ≤ d.treeMaxFormulaDepth + D
  | .hyp _ => BasisForm.formDepth_subst_le τ _ D (fun v _ => hD v)
  | .rule (r := r) _ σ children => by
      simp only [TreeFregeDeriv.subst, TreeFregeDeriv.treeMaxFormulaDepth,
        TreeFregeDeriv.treeMaxFormulaDepth_castConcl]
      have h1 : (r.concl.subst (fun v => (σ v).subst τ)).formDepth ≤
          (r.concl.subst σ).formDepth + D := by
        rw [← BasisForm.subst_comp]
        exact BasisForm.formDepth_subst_le τ _ D (fun v _ => hD v)
      have h2 : finMax r.prems.length
          (fun i => ((children i).subst τ).treeMaxFormulaDepth) ≤
          finMax r.prems.length (fun i => (children i).treeMaxFormulaDepth) + D :=
        finMax_le_add_right r.prems.length _ _ D fun i =>
          treeMaxFormulaDepth_subst_le τ D hD (children i)
      omega

/-- Proof-tree depth under `TreeFregeDeriv.graft` is additive in the maximum leaf depth `D`. -/
theorem treeProofDepth_graft_le {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ Γ' : List (BasisForm B)}
    (resolve : ∀ ψ, ψ ∈ Γ' → TreeFregeDeriv B R Γ ψ) (D : Nat)
    (hD : ∀ ψ hψ, (resolve ψ hψ).treeProofDepth ≤ D) {φ : BasisForm B} :
    ∀ (d : TreeFregeDeriv B R Γ' φ), (d.graft resolve).treeProofDepth ≤ d.treeProofDepth + D
  | .hyp hmem => by
      simp only [TreeFregeDeriv.graft, TreeFregeDeriv.treeProofDepth, Nat.zero_add]
      exact hD _ hmem
  | .rule (r := r) _ _ children => by
      simp only [TreeFregeDeriv.graft, TreeFregeDeriv.treeProofDepth]
      have h1 := finMax_le_add_right r.prems.length
        (fun i => ((children i).graft resolve).treeProofDepth)
        (fun i => (children i).treeProofDepth) D
        (fun i => treeProofDepth_graft_le resolve D hD (children i))
      omega

/-- Symbol size under `TreeFregeDeriv.graft` is bounded by `d.treeSymbolSize + d.treeLines * S`. -/
theorem treeSymbolSize_graft_le {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ Γ' : List (BasisForm B)}
    (resolve : ∀ ψ, ψ ∈ Γ' → TreeFregeDeriv B R Γ ψ) (S : Nat)
    (hS : ∀ ψ hψ, (resolve ψ hψ).treeSymbolSize ≤ S) {φ : BasisForm B} :
    ∀ (d : TreeFregeDeriv B R Γ' φ),
      (d.graft resolve).treeSymbolSize ≤ d.treeSymbolSize + d.treeLines * S
  | .hyp hmem => by
      simp only [TreeFregeDeriv.graft, TreeFregeDeriv.treeSymbolSize, TreeFregeDeriv.treeLines,
        Nat.one_mul]
      exact Nat.le_trans (hS _ hmem) (Nat.le_add_left _ _)
  | .rule (r := r) _ _ children => by
      simp only [TreeFregeDeriv.graft, TreeFregeDeriv.treeSymbolSize, TreeFregeDeriv.treeLines]
      have h1 : finSum r.prems.length (fun i => ((children i).graft resolve).treeSymbolSize) ≤
          finSum r.prems.length (fun i => (children i).treeSymbolSize + (children i).treeLines * S) :=
        finSum_le_finSum _ _ _ fun i => treeSymbolSize_graft_le resolve S hS (children i)
      rw [finSum_add, finSum_mul_right] at h1
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Maximum formula depth under `TreeFregeDeriv.graft` is bounded by `max d.treeMaxFormulaDepth F`. -/
theorem treeMaxFormulaDepth_graft_le {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ Γ' : List (BasisForm B)}
    (resolve : ∀ ψ, ψ ∈ Γ' → TreeFregeDeriv B R Γ ψ) (F : Nat)
    (hF : ∀ ψ hψ, (resolve ψ hψ).treeMaxFormulaDepth ≤ F) {φ : BasisForm B} :
    ∀ (d : TreeFregeDeriv B R Γ' φ),
      (d.graft resolve).treeMaxFormulaDepth ≤ max d.treeMaxFormulaDepth F
  | .hyp hmem => by
      simp only [TreeFregeDeriv.graft, TreeFregeDeriv.treeMaxFormulaDepth]
      exact Nat.le_trans (hF _ hmem) (Nat.le_max_right _ _)
  | .rule (r := r) _ _ children => by
      simp only [TreeFregeDeriv.graft, TreeFregeDeriv.treeMaxFormulaDepth]
      have h1 := finMax_le_max_right r.prems.length
        (fun i => ((children i).graft resolve).treeMaxFormulaDepth)
        (fun i => (children i).treeMaxFormulaDepth) F
        (fun i => treeMaxFormulaDepth_graft_le resolve F hF (children i))
      omega

/-- Four-slot substitution mapping variables `0, 1, 2, ≥ 3` to `a, b, c, d`. -/
def subst4 {B : ConnectiveSig} (a b c d : BasisForm B) : Nat → BasisForm B
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- Uniform formula-size upper bound for the 4-slot substitution `subst4`. -/
theorem formSize_subst4_le {B : ConnectiveSig} (a b c d : BasisForm B) (M : Nat)
    (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) (hc : c.formSize ≤ M) (hd : d.formSize ≤ M)
    (v : Nat) : (subst4 a b c d v).formSize ≤ M := by
  cases v with
  | zero => exact ha
  | succ v1 =>
      cases v1 with
      | zero => exact hb
      | succ v2 =>
          cases v2 with
          | zero => exact hc
          | succ _ => exact hd

/-- Uniform formula-depth upper bound for the 4-slot substitution `subst4`. -/
theorem formDepth_subst4_le {B : ConnectiveSig} (a b c d : BasisForm B) (D : Nat)
    (ha : a.formDepth ≤ D) (hb : b.formDepth ≤ D) (hc : c.formDepth ≤ D) (hd : d.formDepth ≤ D)
    (v : Nat) : (subst4 a b c d v).formDepth ≤ D := by
  cases v with
  | zero => exact ha
  | succ v1 =>
      cases v1 with
      | zero => exact hb
      | succ v2 =>
          cases v2 with
          | zero => exact hc
          | succ _ => exact hd

/-- Apply a 0-premise `TreeFregeDeriv` template `T` instantiated by `τ` inside context `Γ`. -/
def applyTmpl0 {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {Q : BasisForm B} (T : TreeFregeDeriv B R [] Q) (τ : Nat → BasisForm B) :
    TreeFregeDeriv B R Γ (Q.subst τ) :=
  (T.subst τ).weaken (fun _ h => by cases h)

/-- Apply a 1-premise `TreeFregeDeriv` template `T` instantiated by `τ` to `d₁`. -/
def applyTmpl1 {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {P Q : BasisForm B} (T : TreeFregeDeriv B R [P] Q) (τ : Nat → BasisForm B)
    (d₁ : TreeFregeDeriv B R Γ (P.subst τ)) : TreeFregeDeriv B R Γ (Q.subst τ) :=
  (T.subst τ).graft (fun ψ hψ => by
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hψ
    exact d₁.castConcl hψ.symm)

private def resolveTmpl2 {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {P₁ P₂ : BasisForm B} (τ : Nat → BasisForm B)
    (d₁ : TreeFregeDeriv B R Γ (P₁.subst τ)) (d₂ : TreeFregeDeriv B R Γ (P₂.subst τ))
    (ψ : BasisForm B) (hψ : ψ ∈ [P₁, P₂].map (BasisForm.subst τ)) : TreeFregeDeriv B R Γ ψ :=
  if heq : ψ = P₁.subst τ then d₁.castConcl heq.symm
  else d₂.castConcl (by
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hψ
    exact (hψ.resolve_left heq).symm)

/-- Apply a 2-premise `TreeFregeDeriv` template `T` instantiated by `τ` to `d₁` and `d₂`. -/
def applyTmpl2 {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {P₁ P₂ Q : BasisForm B} (T : TreeFregeDeriv B R [P₁, P₂] Q) (τ : Nat → BasisForm B)
    (d₁ : TreeFregeDeriv B R Γ (P₁.subst τ)) (d₂ : TreeFregeDeriv B R Γ (P₂.subst τ)) :
    TreeFregeDeriv B R Γ (Q.subst τ) :=
  (T.subst τ).graft (resolveTmpl2 τ d₁ d₂)

private theorem applyTmpl0_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {Q : BasisForm B} (T : TreeFregeDeriv B R [] Q)
    (τ : Nat → BasisForm B) (M D : Nat) (hM : 1 ≤ M)
    (hτM : ∀ v, (τ v).formSize ≤ M) (hτD : ∀ v, (τ v).formDepth ≤ D) :
    (applyTmpl0 (Γ := Γ) T τ).treeProofDepth = T.treeProofDepth ∧
    (applyTmpl0 (Γ := Γ) T τ).treeSymbolSize ≤ T.treeSymbolSize * M ∧
    (applyTmpl0 (Γ := Γ) T τ).treeMaxFormulaDepth ≤ T.treeMaxFormulaDepth + D := by
  dsimp only [applyTmpl0]
  exact ⟨by simp,
    by rw [TreeFregeDeriv.treeSymbolSize_weaken]; exact TreeFregeDeriv.treeSymbolSize_subst_le τ M hM hτM T,
    by rw [treeMaxFormulaDepth_weaken]; exact treeMaxFormulaDepth_subst_le τ D hτD T⟩

private theorem applyTmpl1_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {P Q : BasisForm B} (T : TreeFregeDeriv B R [P] Q)
    (τ : Nat → BasisForm B) (d₁ : TreeFregeDeriv B R Γ (P.subst τ))
    (M D : Nat) (hM : 1 ≤ M)
    (hτM : ∀ v, (τ v).formSize ≤ M) (hτD : ∀ v, (τ v).formDepth ≤ D) :
    (applyTmpl1 T τ d₁).treeProofDepth ≤ T.treeProofDepth + d₁.treeProofDepth ∧
    (applyTmpl1 T τ d₁).treeSymbolSize ≤ T.treeSymbolSize * M + T.treeLines * d₁.treeSymbolSize ∧
    (applyTmpl1 T τ d₁).treeMaxFormulaDepth ≤
      max (T.treeMaxFormulaDepth + D) d₁.treeMaxFormulaDepth := by
  dsimp only [applyTmpl1]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := treeProofDepth_graft_le
      (fun ψ hψ => d₁.castConcl (by simpa using hψ : ψ = P.subst τ).symm)
      d₁.treeProofDepth (fun ψ hψ => by simp) (T.subst τ)
    simpa only [TreeFregeDeriv.treeProofDepth_subst] using h1
  · have h1 := treeSymbolSize_graft_le
      (fun ψ hψ => d₁.castConcl (by simpa using hψ : ψ = P.subst τ).symm)
      d₁.treeSymbolSize (fun ψ hψ => by simp) (T.subst τ)
    rw [TreeFregeDeriv.treeLines_subst] at h1
    exact Nat.le_trans h1 (Nat.add_le_add_right (TreeFregeDeriv.treeSymbolSize_subst_le τ M hM hτM T) _)
  · have h1 := treeMaxFormulaDepth_graft_le
      (fun ψ hψ => d₁.castConcl (by simpa using hψ : ψ = P.subst τ).symm)
      d₁.treeMaxFormulaDepth (fun ψ hψ => by simp) (T.subst τ)
    have h2 := treeMaxFormulaDepth_subst_le τ D hτD T
    omega

private theorem applyTmpl2_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {P₁ P₂ Q : BasisForm B} (T : TreeFregeDeriv B R [P₁, P₂] Q)
    (τ : Nat → BasisForm B)
    (d₁ : TreeFregeDeriv B R Γ (P₁.subst τ)) (d₂ : TreeFregeDeriv B R Γ (P₂.subst τ))
    (M D : Nat) (hM : 1 ≤ M)
    (hτM : ∀ v, (τ v).formSize ≤ M) (hτD : ∀ v, (τ v).formDepth ≤ D) :
    (applyTmpl2 T τ d₁ d₂).treeProofDepth ≤
      T.treeProofDepth + max d₁.treeProofDepth d₂.treeProofDepth ∧
    (applyTmpl2 T τ d₁ d₂).treeSymbolSize ≤
      T.treeSymbolSize * M + T.treeLines * max d₁.treeSymbolSize d₂.treeSymbolSize ∧
    (applyTmpl2 T τ d₁ d₂).treeMaxFormulaDepth ≤
      max (T.treeMaxFormulaDepth + D) (max d₁.treeMaxFormulaDepth d₂.treeMaxFormulaDepth) := by
  dsimp only [applyTmpl2]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := treeProofDepth_graft_le (resolveTmpl2 τ d₁ d₂)
      (max d₁.treeProofDepth d₂.treeProofDepth)
      (fun ψ hψ => by dsimp only [resolveTmpl2]; split_ifs <;> simp)
      (T.subst τ)
    simpa only [TreeFregeDeriv.treeProofDepth_subst] using h1
  · have h1 := treeSymbolSize_graft_le (resolveTmpl2 τ d₁ d₂)
      (max d₁.treeSymbolSize d₂.treeSymbolSize)
      (fun ψ hψ => by dsimp only [resolveTmpl2]; split_ifs <;> simp)
      (T.subst τ)
    rw [TreeFregeDeriv.treeLines_subst] at h1
    exact Nat.le_trans h1 (Nat.add_le_add_right (TreeFregeDeriv.treeSymbolSize_subst_le τ M hM hτM T) _)
  · have h1 := treeMaxFormulaDepth_graft_le (resolveTmpl2 τ d₁ d₂)
      (max d₁.treeMaxFormulaDepth d₂.treeMaxFormulaDepth)
      (fun ψ hψ => by dsimp only [resolveTmpl2]; split_ifs <;> simp)
      (T.subst τ)
    have h2 := treeMaxFormulaDepth_subst_le τ D hτD T
    omega

/-- Fixed propositional combinator templates synthesized once from `kk : KalmarKernel B R ops`. -/
structure BalancedTemplates {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) where
  top : TreeFregeDeriv B R [] ops.topF
  impRefl : TreeFregeDeriv B R [] (ops.imp (.var 0) (.var 0))
  kLift : TreeFregeDeriv B R [.var 1] (ops.imp (.var 0) (.var 1))
  mp : TreeFregeDeriv B R [.var 0, ops.imp (.var 0) (.var 1)] (.var 1)
  syl : TreeFregeDeriv B R [ops.imp (.var 0) (.var 1), ops.imp (.var 1) (.var 2)]
    (ops.imp (.var 0) (.var 2))
  contract : TreeFregeDeriv B R [ops.imp (.var 0) (ops.imp (.var 0) (.var 1))]
    (ops.imp (.var 0) (.var 1))
  andIntro : TreeFregeDeriv B R [.var 0, .var 1] (ops.and (.var 0) (.var 1))
  andProjLSyl : TreeFregeDeriv B R [ops.imp (.var 0) (.var 2)]
    (ops.imp (ops.and (.var 0) (.var 1)) (.var 2))
  andProjRSyl : TreeFregeDeriv B R [ops.imp (.var 1) (.var 2)]
    (ops.imp (ops.and (.var 0) (.var 1)) (.var 2))
  andProjLImp : TreeFregeDeriv B R [ops.imp (.var 0) (ops.and (.var 1) (.var 2))]
    (ops.imp (.var 0) (.var 1))
  andProjRImp : TreeFregeDeriv B R [ops.imp (.var 0) (ops.and (.var 1) (.var 2))]
    (ops.imp (.var 0) (.var 2))
  andMono : TreeFregeDeriv B R [ops.imp (.var 0) (.var 2), ops.imp (.var 1) (.var 3)]
    (ops.imp (ops.and (.var 0) (.var 1)) (ops.and (.var 2) (.var 3)))
  stepBase : TreeFregeDeriv B R [ops.imp (.var 0) (.var 1)]
    (ops.imp (.var 0) (ops.imp (.var 2) (.var 1)))
  stepLeft : TreeFregeDeriv B R [ops.imp (.var 0) (ops.imp (.var 1) (.var 2))]
    (ops.imp (.var 0) (ops.imp (ops.and (.var 1) (.var 3)) (ops.and (.var 2) (.var 3))))
  stepRight : TreeFregeDeriv B R [ops.imp (.var 0) (ops.imp (.var 1) (.var 2))]
    (ops.imp (.var 0) (ops.imp (ops.and (.var 3) (.var 1)) (ops.and (.var 3) (.var 2))))
  pushBase : TreeFregeDeriv B R [] (ops.imp (.var 0) (ops.imp (.var 1) (.var 1)))
  pushLeft : TreeFregeDeriv B R [ops.imp (.var 0) (ops.imp (.var 1) (.var 2))]
    (ops.imp (ops.and (.var 0) (.var 3)) (ops.imp (.var 1) (ops.and (.var 2) (.var 3))))
  pushRight : TreeFregeDeriv B R [ops.imp (.var 0) (ops.imp (.var 1) (.var 2))]
    (ops.imp (ops.and (.var 3) (.var 0)) (ops.imp (.var 1) (ops.and (.var 3) (.var 2))))
  comp2 : TreeFregeDeriv B R [ops.imp (.var 0) (ops.imp (.var 1) (.var 2)), ops.imp (.var 2) (.var 3)]
    (ops.imp (.var 0) (ops.imp (.var 1) (.var 3)))

private theorem eval_bvar {B : ConnectiveSig} (ρ : Nat → Bool) (v : Nat) :
    (BasisForm.var v : BasisForm B).eval ρ = ρ v := rfl

/-- Construct all 19 fixed-arity combinator templates constructively from `kk : KalmarKernel B R ops`. -/
def mkBalancedTemplates {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) : BalancedTemplates kk where
  top := treeDerivOfEntails kk [] ops.topF (fun ρ _ => ops.eval_top ρ)
  impRefl := treeDerivOfEntails kk [] (ops.imp (.var 0) (.var 0)) (fun ρ _ => by
    simp only [BasisOps.eval_imp, eval_bvar]
    cases ρ 0 <;> rfl)
  kLift := treeDerivOfEntails kk [.var 1] (ops.imp (.var 0) (.var 1)) (fun ρ h => by
    have h1 := h (.var 1) List.mem_cons_self
    simp only [BasisOps.eval_imp, h1, Bool.or_true])
  mp := kk.mp
  syl := treeDerivOfEntails kk [ops.imp (.var 0) (.var 1), ops.imp (.var 1) (.var 2)]
    (ops.imp (.var 0) (.var 2)) (fun ρ h => by
      have h1 := h _ List.mem_cons_self
      have h2 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [BasisOps.eval_imp, eval_bvar] at h1 h2 ⊢
      cases _ : ρ 0 <;> cases _ : ρ 1 <;> cases _ : ρ 2 <;> simp_all)
  contract := treeDerivOfEntails kk [ops.imp (.var 0) (ops.imp (.var 0) (.var 1))]
    (ops.imp (.var 0) (.var 1)) (fun ρ h => by
      have h1 := h _ List.mem_cons_self
      simp only [BasisOps.eval_imp, eval_bvar] at h1 ⊢
      cases _ : ρ 0 <;> cases _ : ρ 1 <;> simp_all)
  andIntro := treeDerivOfEntails kk [.var 0, .var 1] (ops.and (.var 0) (.var 1)) (fun ρ h => by
    have h0 := h _ List.mem_cons_self
    have h1 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [BasisOps.eval_and, h0, h1]; rfl)
  andProjLSyl := treeDerivOfEntails kk [ops.imp (.var 0) (.var 2)]
    (ops.imp (ops.and (.var 0) (.var 1)) (.var 2)) (fun ρ h => by
      have h1 := h _ List.mem_cons_self
      simp only [BasisOps.eval_imp, BasisOps.eval_and, eval_bvar] at h1 ⊢
      cases _ : ρ 0 <;> cases _ : ρ 1 <;> cases _ : ρ 2 <;> simp_all)
  andProjRSyl := treeDerivOfEntails kk [ops.imp (.var 1) (.var 2)]
    (ops.imp (ops.and (.var 0) (.var 1)) (.var 2)) (fun ρ h => by
      have h1 := h _ List.mem_cons_self
      simp only [BasisOps.eval_imp, BasisOps.eval_and, eval_bvar] at h1 ⊢
      cases _ : ρ 0 <;> cases _ : ρ 1 <;> cases _ : ρ 2 <;> simp_all)
  andProjLImp := treeDerivOfEntails kk [ops.imp (.var 0) (ops.and (.var 1) (.var 2))]
    (ops.imp (.var 0) (.var 1)) (fun ρ h => by
      have h1 := h _ List.mem_cons_self
      simp only [BasisOps.eval_imp, BasisOps.eval_and, eval_bvar] at h1 ⊢
      cases _ : ρ 0 <;> cases _ : ρ 1 <;> cases _ : ρ 2 <;> simp_all)
  andProjRImp := treeDerivOfEntails kk [ops.imp (.var 0) (ops.and (.var 1) (.var 2))]
    (ops.imp (.var 0) (.var 2)) (fun ρ h => by
      have h1 := h _ List.mem_cons_self
      simp only [BasisOps.eval_imp, BasisOps.eval_and, eval_bvar] at h1 ⊢
      cases _ : ρ 0 <;> cases _ : ρ 1 <;> cases _ : ρ 2 <;> simp_all)
  andMono := treeDerivOfEntails kk [ops.imp (.var 0) (.var 2), ops.imp (.var 1) (.var 3)]
    (ops.imp (ops.and (.var 0) (.var 1)) (ops.and (.var 2) (.var 3))) (fun ρ h => by
      have h1 := h _ List.mem_cons_self
      have h2 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [BasisOps.eval_imp, BasisOps.eval_and, eval_bvar] at h1 h2 ⊢
      cases _ : ρ 0 <;> cases _ : ρ 1 <;> cases _ : ρ 2 <;> cases _ : ρ 3 <;> simp_all)
  stepBase := treeDerivOfEntails kk [ops.imp (.var 0) (.var 1)]
    (ops.imp (.var 0) (ops.imp (.var 2) (.var 1))) (fun ρ h => by
      have h1 := h _ List.mem_cons_self
      simp only [BasisOps.eval_imp, eval_bvar] at h1 ⊢
      cases _ : ρ 0 <;> cases _ : ρ 1 <;> cases _ : ρ 2 <;> simp_all)
  stepLeft := treeDerivOfEntails kk [ops.imp (.var 0) (ops.imp (.var 1) (.var 2))]
    (ops.imp (.var 0) (ops.imp (ops.and (.var 1) (.var 3)) (ops.and (.var 2) (.var 3)))) (fun ρ h => by
      have h1 := h _ List.mem_cons_self
      simp only [BasisOps.eval_imp, BasisOps.eval_and, eval_bvar] at h1 ⊢
      cases _ : ρ 0 <;> cases _ : ρ 1 <;> cases _ : ρ 2 <;> cases _ : ρ 3 <;> simp_all)
  stepRight := treeDerivOfEntails kk [ops.imp (.var 0) (ops.imp (.var 1) (.var 2))]
    (ops.imp (.var 0) (ops.imp (ops.and (.var 3) (.var 1)) (ops.and (.var 3) (.var 2)))) (fun ρ h => by
      have h1 := h _ List.mem_cons_self
      simp only [BasisOps.eval_imp, BasisOps.eval_and, eval_bvar] at h1 ⊢
      cases _ : ρ 0 <;> cases _ : ρ 1 <;> cases _ : ρ 2 <;> cases _ : ρ 3 <;> simp_all)
  pushBase := treeDerivOfEntails kk [] (ops.imp (.var 0) (ops.imp (.var 1) (.var 1))) (fun ρ _ => by
    simp only [BasisOps.eval_imp, eval_bvar]
    cases ρ 0 <;> cases ρ 1 <;> rfl)
  pushLeft := treeDerivOfEntails kk [ops.imp (.var 0) (ops.imp (.var 1) (.var 2))]
    (ops.imp (ops.and (.var 0) (.var 3)) (ops.imp (.var 1) (ops.and (.var 2) (.var 3)))) (fun ρ h => by
      have h1 := h _ List.mem_cons_self
      simp only [BasisOps.eval_imp, BasisOps.eval_and, eval_bvar] at h1 ⊢
      cases _ : ρ 0 <;> cases _ : ρ 1 <;> cases _ : ρ 2 <;> cases _ : ρ 3 <;> simp_all)
  pushRight := treeDerivOfEntails kk [ops.imp (.var 0) (ops.imp (.var 1) (.var 2))]
    (ops.imp (ops.and (.var 3) (.var 0)) (ops.imp (.var 1) (ops.and (.var 3) (.var 2)))) (fun ρ h => by
      have h1 := h _ List.mem_cons_self
      simp only [BasisOps.eval_imp, BasisOps.eval_and, eval_bvar] at h1 ⊢
      cases _ : ρ 0 <;> cases _ : ρ 1 <;> cases _ : ρ 2 <;> cases _ : ρ 3 <;> simp_all)
  comp2 := treeDerivOfEntails kk
    [ops.imp (.var 0) (ops.imp (.var 1) (.var 2)), ops.imp (.var 2) (.var 3)]
    (ops.imp (.var 0) (ops.imp (.var 1) (.var 3))) (fun ρ h => by
      have h1 := h _ List.mem_cons_self
      have h2 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [BasisOps.eval_imp, eval_bvar] at h1 h2 ⊢
      cases _ : ρ 0 <;> cases _ : ρ 1 <;> cases _ : ρ 2 <;> cases _ : ρ 3 <;> simp_all)

/-- Every element of a list of natural numbers is bounded by `xs.foldr max 0`. -/
theorem le_maxList : ∀ {x : Nat} {xs : List Nat}, x ∈ xs → x ≤ xs.foldr max 0
  | _, [], h => by cases h
  | x, y :: ys, h => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hys
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_maxList hys) (Nat.le_max_right _ _)

/-- Uniform upper bound (`≥ 2`) on the line count of all 19 templates in `BalancedTemplates kk`. -/
def tmplMaxLines {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) : Nat :=
  [2, T.top.treeLines, T.impRefl.treeLines, T.kLift.treeLines, T.mp.treeLines,
    T.syl.treeLines, T.contract.treeLines, T.andIntro.treeLines, T.andProjLSyl.treeLines,
    T.andProjRSyl.treeLines, T.andProjLImp.treeLines, T.andProjRImp.treeLines,
    T.andMono.treeLines, T.stepBase.treeLines, T.stepLeft.treeLines, T.stepRight.treeLines,
    T.pushBase.treeLines, T.pushLeft.treeLines, T.pushRight.treeLines, T.comp2.treeLines].foldr max 0

/-- Uniform upper bound (`≥ 1`) on the symbol size of all 19 templates in `BalancedTemplates kk`. -/
def tmplMaxSym {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) : Nat :=
  [1, T.top.treeSymbolSize, T.impRefl.treeSymbolSize, T.kLift.treeSymbolSize, T.mp.treeSymbolSize,
    T.syl.treeSymbolSize, T.contract.treeSymbolSize, T.andIntro.treeSymbolSize,
    T.andProjLSyl.treeSymbolSize, T.andProjRSyl.treeSymbolSize, T.andProjLImp.treeSymbolSize,
    T.andProjRImp.treeSymbolSize, T.andMono.treeSymbolSize, T.stepBase.treeSymbolSize,
    T.stepLeft.treeSymbolSize, T.stepRight.treeSymbolSize, T.pushBase.treeSymbolSize,
    T.pushLeft.treeSymbolSize, T.pushRight.treeSymbolSize, T.comp2.treeSymbolSize].foldr max 0

/-- Uniform upper bound (`≥ 1`) on the proof-tree depth of all 19 templates. -/
def tmplMaxDepth {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) : Nat :=
  [1, T.top.treeProofDepth, T.impRefl.treeProofDepth, T.kLift.treeProofDepth, T.mp.treeProofDepth,
    T.syl.treeProofDepth, T.contract.treeProofDepth, T.andIntro.treeProofDepth,
    T.andProjLSyl.treeProofDepth, T.andProjRSyl.treeProofDepth, T.andProjLImp.treeProofDepth,
    T.andProjRImp.treeProofDepth, T.andMono.treeProofDepth, T.stepBase.treeProofDepth,
    T.stepLeft.treeProofDepth, T.stepRight.treeProofDepth, T.pushBase.treeProofDepth,
    T.pushLeft.treeProofDepth, T.pushRight.treeProofDepth, T.comp2.treeProofDepth].foldr max 0

/-- Uniform upper bound (`≥ 1`) on the formula depth of all 19 templates. -/
def tmplMaxFormDepth {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) : Nat :=
  [1, T.top.treeMaxFormulaDepth, T.impRefl.treeMaxFormulaDepth, T.kLift.treeMaxFormulaDepth,
    T.mp.treeMaxFormulaDepth, T.syl.treeMaxFormulaDepth, T.contract.treeMaxFormulaDepth,
    T.andIntro.treeMaxFormulaDepth, T.andProjLSyl.treeMaxFormulaDepth,
    T.andProjRSyl.treeMaxFormulaDepth, T.andProjLImp.treeMaxFormulaDepth,
    T.andProjRImp.treeMaxFormulaDepth, T.andMono.treeMaxFormulaDepth,
    T.stepBase.treeMaxFormulaDepth, T.stepLeft.treeMaxFormulaDepth,
    T.stepRight.treeMaxFormulaDepth, T.pushBase.treeMaxFormulaDepth,
    T.pushLeft.treeMaxFormulaDepth, T.pushRight.treeMaxFormulaDepth,
    T.comp2.treeMaxFormulaDepth].foldr max 0

/-- Fresh variable index guaranteed not to occur in any premise or conclusion of `r : FregeRule B`. -/
def ruleFreshVar {B : ConnectiveSig} (r : FregeRule B) : Nat :=
  max r.concl.maxVarSucc (r.prems.foldr (fun p acc => max p.maxVarSucc acc) 0)

private theorem ruleFreshVar_concl_not_occurs {B : ConnectiveSig} (r : FregeRule B) :
    r.concl.occursIn (ruleFreshVar r) = false := by
  cases h : r.concl.occursIn (ruleFreshVar r)
  · rfl
  · have hlt := BasisForm.lt_maxVarSucc_of_occursIn h
    have hle : r.concl.maxVarSucc ≤ ruleFreshVar r := Nat.le_max_left _ _
    omega

private theorem maxVarSucc_le_foldr {B : ConnectiveSig} {p : BasisForm B} :
    ∀ {ps : List (BasisForm B)}, p ∈ ps →
      p.maxVarSucc ≤ ps.foldr (fun q acc => max q.maxVarSucc acc) 0
  | [], hp => by cases hp
  | q :: qs, hp => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hp with rfl | hqs
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (maxVarSucc_le_foldr hqs) (Nat.le_max_right _ _)

private theorem ruleFreshVar_prem_not_occurs {B : ConnectiveSig} (r : FregeRule B)
    {p : BasisForm B} (hp : p ∈ r.prems) : p.occursIn (ruleFreshVar r) = false := by
  cases h : p.occursIn (ruleFreshVar r)
  · rfl
  · have hlt := BasisForm.lt_maxVarSucc_of_occursIn h
    have hle : p.maxVarSucc ≤ ruleFreshVar r :=
      Nat.le_trans (maxVarSucc_le_foldr hp) (Nat.le_max_right _ _)
    omega

/-- Lift a sound rule `r ∈ R` under a fresh implicational guard `var (ruleFreshVar r)`. -/
def ruleLiftTmpl {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) {r : FregeRule B} (hr : r ∈ R) :
    TreeFregeDeriv B R (r.prems.map (ops.imp (.var (ruleFreshVar r))))
      (ops.imp (.var (ruleFreshVar r)) r.concl) :=
  treeDerivOfEntails kk _ _ fun ρ hprems => by
    simp only [BasisOps.eval_imp]
    cases hg : (BasisForm.var (ruleFreshVar r) : BasisForm B).eval ρ
    · simp
    · simp only [Bool.not_true, Bool.false_or]
      apply hsound r hr ρ
      intro p hp
      have h1 := hprems (ops.imp (.var (ruleFreshVar r)) p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp only [BasisOps.eval_imp, hg, Bool.not_true, Bool.false_or] at h1
      exact h1

/-- Guarded substitution `v ↦ A` at `ruleFreshVar r`, `σ v` on variables occurring in `r`, else `ops.topF`. -/
def ruleOccSubst {B : ConnectiveSig} (ops : BasisOps B) (r : FregeRule B)
    (A : BasisForm B) (σ : Nat → BasisForm B) (v : Nat) : BasisForm B :=
  if v = ruleFreshVar r then A else if r.occursIn v then σ v else ops.topF

/-- Instantiating the lifted rule conclusion under `ruleOccSubst` produces `A → r.concl.subst σ`. -/
theorem ruleOccSubst_concl {B : ConnectiveSig} (ops : BasisOps B) (r : FregeRule B)
    (A : BasisForm B) (σ : Nat → BasisForm B) :
    (ops.imp (.var (ruleFreshVar r)) r.concl).subst (ruleOccSubst ops r A σ) =
      ops.imp A (r.concl.subst σ) := by
  rw [BasisOps.subst_imp]
  have hvar : (BasisForm.var (ruleFreshVar r)).subst (ruleOccSubst ops r A σ) = A := by
    apply BasisForm.ext; simp [BasisForm.subst, BasisForm.var, RawBasisForm.subst, ruleOccSubst]
  rw [hvar]
  congr 1
  apply BasisForm.subst_congr_occurs
  intro v hv
  have hne : v ≠ ruleFreshVar r := by
    intro heq; subst heq; rw [ruleFreshVar_concl_not_occurs] at hv; cases hv
  have hro : r.occursIn v = true := by
    simp [FregeRule.occursIn, hv]
  simp [ruleOccSubst, hne, hro]

/-- Instantiating any lifted rule premise under `ruleOccSubst` produces `A → p.subst σ`. -/
theorem ruleOccSubst_prem {B : ConnectiveSig} (ops : BasisOps B) (r : FregeRule B)
    (A : BasisForm B) (σ : Nat → BasisForm B) {p : BasisForm B} (hp : p ∈ r.prems) :
    (ops.imp (.var (ruleFreshVar r)) p).subst (ruleOccSubst ops r A σ) =
      ops.imp A (p.subst σ) := by
  rw [BasisOps.subst_imp]
  have hvar : (BasisForm.var (ruleFreshVar r)).subst (ruleOccSubst ops r A σ) = A := by
    apply BasisForm.ext; simp [BasisForm.subst, BasisForm.var, RawBasisForm.subst, ruleOccSubst]
  rw [hvar]
  congr 1
  apply BasisForm.subst_congr_occurs
  intro v hv
  have hne : v ≠ ruleFreshVar r := by
    intro heq; subst heq; rw [ruleFreshVar_prem_not_occurs r hp] at hv; cases hv
  have hro : r.occursIn v = true := by
    simp only [FregeRule.occursIn, Bool.or_eq_true]
    exact Or.inr (List.any_eq_true.mpr ⟨p, hp, hv⟩)
  simp [ruleOccSubst, hne, hro]

/-- Uniform formula-size upper bound for every variable output of `ruleOccSubst`. -/
theorem ruleOccSubst_size_le {B : ConnectiveSig} (ops : BasisOps B) (r : FregeRule B)
    (A : BasisForm B) (σ : Nat → BasisForm B) (S : Nat)
    (hc : (r.concl.subst σ).formSize ≤ S)
    (hp : ∀ p ∈ r.prems, (p.subst σ).formSize ≤ S) (v : Nat) :
    (ruleOccSubst ops r A σ v).formSize ≤ max A.formSize (max S ops.topF.formSize) := by
  dsimp only [ruleOccSubst]
  split_ifs with h1 h2
  · exact Nat.le_max_left _ _
  · simp only [FregeRule.occursIn, Bool.or_eq_true, List.any_eq_true] at h2
    rcases h2 with hcv | ⟨p, hpm, hpv⟩
    · exact Nat.le_trans (Nat.le_trans (BasisForm.formSize_occurs_var_le σ r.concl v hcv) hc)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    · exact Nat.le_trans (Nat.le_trans (BasisForm.formSize_occurs_var_le σ p v hpv) (hp p hpm))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

/-- Uniform formula-depth upper bound for every variable output of `ruleOccSubst`. -/
theorem ruleOccSubst_depth_le {B : ConnectiveSig} (ops : BasisOps B) (r : FregeRule B)
    (A : BasisForm B) (σ : Nat → BasisForm B) (D : Nat)
    (hc : (r.concl.subst σ).formDepth ≤ D)
    (hp : ∀ p ∈ r.prems, (p.subst σ).formDepth ≤ D) (v : Nat) :
    (ruleOccSubst ops r A σ v).formDepth ≤ max A.formDepth (max D ops.topF.formDepth) := by
  dsimp only [ruleOccSubst]
  split_ifs with h1 h2
  · exact Nat.le_max_left _ _
  · simp only [FregeRule.occursIn, Bool.or_eq_true, List.any_eq_true] at h2
    rcases h2 with hcv | ⟨p, hpm, hpv⟩
    · exact Nat.le_trans (Nat.le_trans (formDepth_occurs_var_le σ r.concl hcv) hc)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    · exact Nat.le_trans (Nat.le_trans (formDepth_occurs_var_le σ p hpv) (hp p hpm))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

private def resolveRuleUnderImp {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {Γ : List (BasisForm B)} (r : FregeRule B) (A : BasisForm B) (σ : Nat → BasisForm B)
    (children : (i : Fin r.prems.length) → TreeFregeDeriv B R Γ (ops.imp A ((r.prems[i]).subst σ)))
    (ψ : BasisForm B)
    (hψ : ψ ∈ (r.prems.map (ops.imp (.var (ruleFreshVar r)))).map
      (BasisForm.subst (ruleOccSubst ops r A σ))) : TreeFregeDeriv B R Γ ψ :=
  let hmem : ψ ∈ r.prems.map (fun p => ops.imp A (p.subst σ)) :=
    List.mem_map.mpr (by
      rcases List.mem_map.mp hψ with ⟨χ, hχ, hχeq⟩
      rcases List.mem_map.mp hχ with ⟨p, hp, rfl⟩
      exact ⟨p, hp, (ruleOccSubst_prem ops r A σ hp).symm.trans hχeq⟩)
  let res := DAGFregeDeriv.findIndexMem ψ _ hmem
  have hlt0 : res.1 < (r.prems.map (fun p => ops.imp A (p.subst σ))).length := by
    by_contra hge
    have h := res.2
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
    cases h
  have hlt' : res.1 < r.prems.length := by simpa using hlt0
  have heq' : ops.imp A ((r.prems[res.1]'hlt').subst σ) = ψ := by
    have h := res.2
    rw [List.getElem?_eq_getElem hlt0] at h
    simpa using Option.some.inj h
  (children ⟨res.1, hlt'⟩).castConcl heq'

/-- Apply a sound rule `r ∈ R` directly under an implicational guard `A` inside `TreeFregeDeriv`. -/
def applyRuleUnderImp {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) {Γ : List (BasisForm B)}
    {r : FregeRule B} (hr : r ∈ R) (A : BasisForm B) (σ : Nat → BasisForm B)
    (children : (i : Fin r.prems.length) → TreeFregeDeriv B R Γ (ops.imp A ((r.prems[i]).subst σ))) :
    TreeFregeDeriv B R Γ (ops.imp A (r.concl.subst σ)) :=
  (((ruleLiftTmpl kk hsound hr).subst (ruleOccSubst ops r A σ)).graft
    (resolveRuleUnderImp r A σ children)).castConcl (ruleOccSubst_concl ops r A σ)

/-- Uniform maximum over `r ∈ R` of `ruleLiftTmpl`'s line count, symbol size, proof depth, and
formula depth. -/
private def maxOverRulesAux {B : ConnectiveSig} {R : List (FregeRule B)}
    (f : (r : FregeRule B) → r ∈ R → Nat) : (l : List (FregeRule B)) → (∀ r ∈ l, r ∈ R) → Nat
  | [], _ => 1
  | r :: rs, h => max (f r (h r List.mem_cons_self))
      (maxOverRulesAux f rs (fun q hq => h q (List.mem_cons_of_mem _ hq)))

private theorem le_maxOverRulesAux {B : ConnectiveSig} {R : List (FregeRule B)}
    (f : (r : FregeRule B) → r ∈ R → Nat) :
    ∀ (l : List (FregeRule B)) (hl : ∀ r ∈ l, r ∈ R) {r : FregeRule B} (hr : r ∈ l),
      f r (hl r hr) ≤ maxOverRulesAux f l hl
  | [], _, _, hr => by cases hr
  | q :: qs, hl, r, hr => by
      simp only [maxOverRulesAux]
      rcases List.mem_cons.mp hr with rfl | hqs
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans
          (le_maxOverRulesAux f qs (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hqs)
          (Nat.le_max_right _ _)

/-- Maximum `treeLines` of `ruleLiftTmpl` over all `r ∈ R`. -/
def maxRuleLiftLines {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) : Nat :=
  maxOverRulesAux (fun _ hr => (ruleLiftTmpl kk hsound hr).treeLines) R (fun _ h => h)

/-- Maximum `treeSymbolSize` of `ruleLiftTmpl` over all `r ∈ R`. -/
def maxRuleLiftSym {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) : Nat :=
  maxOverRulesAux (fun _ hr => (ruleLiftTmpl kk hsound hr).treeSymbolSize) R (fun _ h => h)

/-- Maximum `treeProofDepth` of `ruleLiftTmpl` over all `r ∈ R`. -/
def maxRuleLiftDepth {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) : Nat :=
  maxOverRulesAux (fun _ hr => (ruleLiftTmpl kk hsound hr).treeProofDepth) R (fun _ h => h)

/-- Maximum `treeMaxFormulaDepth` of `ruleLiftTmpl` over all `r ∈ R`. -/
def maxRuleLiftFormDepth {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) : Nat :=
  maxOverRulesAux (fun _ hr => (ruleLiftTmpl kk hsound hr).treeMaxFormulaDepth) R (fun _ h => h)

private theorem applyRuleUnderImp_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} (kk : KalmarKernel B R ops) (hsound : ruleSetSound R)
    {Γ : List (BasisForm B)} {r : FregeRule B} (hr : r ∈ R) (A : BasisForm B)
    (σ : Nat → BasisForm B)
    (children : (i : Fin r.prems.length) → TreeFregeDeriv B R Γ (ops.imp A ((r.prems[i]).subst σ)))
    (S D_ch S_ch F_ch D_form : Nat)
    (hcS : (r.concl.subst σ).formSize ≤ S) (hpS : ∀ p ∈ r.prems, (p.subst σ).formSize ≤ S)
    (hcD : (r.concl.subst σ).formDepth ≤ D_form) (hpD : ∀ p ∈ r.prems, (p.subst σ).formDepth ≤ D_form)
    (hchD : ∀ i, (children i).treeProofDepth ≤ D_ch)
    (hchS : ∀ i, (children i).treeSymbolSize ≤ S_ch)
    (hchF : ∀ i, (children i).treeMaxFormulaDepth ≤ F_ch) :
    let d := applyRuleUnderImp kk hsound hr A σ children
    let M := max A.formSize (max S ops.topF.formSize)
    let FD := max A.formDepth (max D_form ops.topF.formDepth)
    d.treeProofDepth ≤ maxRuleLiftDepth kk hsound + D_ch ∧
    d.treeSymbolSize ≤ maxRuleLiftSym kk hsound * M + maxRuleLiftLines kk hsound * S_ch ∧
    d.treeMaxFormulaDepth ≤ max (maxRuleLiftFormDepth kk hsound + FD) F_ch := by
  intro d M FD
  have hM1 : 1 ≤ M := Nat.le_trans A.formSize_pos (Nat.le_max_left _ _)
  have hL : (ruleLiftTmpl kk hsound hr).treeLines ≤ maxRuleLiftLines kk hsound :=
    le_maxOverRulesAux (fun _ hr' => (ruleLiftTmpl kk hsound hr').treeLines) R (fun _ h => h) hr
  have hS : (ruleLiftTmpl kk hsound hr).treeSymbolSize ≤ maxRuleLiftSym kk hsound :=
    le_maxOverRulesAux (fun _ hr' => (ruleLiftTmpl kk hsound hr').treeSymbolSize) R (fun _ h => h) hr
  have hD : (ruleLiftTmpl kk hsound hr).treeProofDepth ≤ maxRuleLiftDepth kk hsound :=
    le_maxOverRulesAux (fun _ hr' => (ruleLiftTmpl kk hsound hr').treeProofDepth) R (fun _ h => h) hr
  have hF : (ruleLiftTmpl kk hsound hr).treeMaxFormulaDepth ≤ maxRuleLiftFormDepth kk hsound :=
    le_maxOverRulesAux (fun _ hr' => (ruleLiftTmpl kk hsound hr').treeMaxFormulaDepth) R (fun _ h => h) hr
  dsimp only [d, applyRuleUnderImp]
  simp only [TreeFregeDeriv.treeProofDepth_castConcl, TreeFregeDeriv.treeSymbolSize_castConcl,
    TreeFregeDeriv.treeMaxFormulaDepth_castConcl]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := treeProofDepth_graft_le (resolveRuleUnderImp r A σ children) D_ch (fun ψ hψ => by
      dsimp only [resolveRuleUnderImp]
      rw [TreeFregeDeriv.treeProofDepth_castConcl]
      exact hchD _) ((ruleLiftTmpl kk hsound hr).subst (ruleOccSubst ops r A σ))
    rw [TreeFregeDeriv.treeProofDepth_subst] at h1
    omega
  · have h1 := treeSymbolSize_graft_le (resolveRuleUnderImp r A σ children) S_ch (fun ψ hψ => by
      dsimp only [resolveRuleUnderImp]
      rw [TreeFregeDeriv.treeSymbolSize_castConcl]
      exact hchS _) ((ruleLiftTmpl kk hsound hr).subst (ruleOccSubst ops r A σ))
    rw [TreeFregeDeriv.treeLines_subst] at h1
    have h2 := TreeFregeDeriv.treeSymbolSize_subst_le (ruleOccSubst ops r A σ) M hM1
      (ruleOccSubst_size_le ops r A σ S hcS hpS) (ruleLiftTmpl kk hsound hr)
    have h3 := Nat.mul_le_mul_right M hS
    have h4 := Nat.mul_le_mul_right S_ch hL
    omega
  · have h1 := treeMaxFormulaDepth_graft_le (resolveRuleUnderImp r A σ children) F_ch (fun ψ hψ => by
      dsimp only [resolveRuleUnderImp]
      rw [TreeFregeDeriv.treeMaxFormulaDepth_castConcl]
      exact hchF _) ((ruleLiftTmpl kk hsound hr).subst (ruleOccSubst ops r A σ))
    have h2 := treeMaxFormulaDepth_subst_le (ruleOccSubst ops r A σ) FD
      (ruleOccSubst_depth_le ops r A σ D_form hcD hpD) (ruleLiftTmpl kk hsound hr)
    omega

end TreeGraftAndTemplates

/-! ## Section 2: Fixed-Height Balanced Prefix Trees (`maskTree`) and Logarithmic Tree Operations -/

section MaskTreeOps

/-- Derived operator macro size `ops.maxOpSize` is always at least `1`. -/
theorem one_le_maxOpSize_bb {B : ConnectiveSig} (ops : BasisOps B) : 1 ≤ ops.maxOpSize :=
  Nat.le_trans ops.topF.formSize_pos (by dsimp only [BasisOps.maxOpSize]; omega)

/-- Formula-size bound for derived conjunction `ops.and φ ψ`. -/
theorem formSize_and_le {B : ConnectiveSig} (ops : BasisOps B) (φ ψ : BasisForm B) :
    (ops.and φ ψ).formSize ≤ ops.maxOpSize * (φ.formSize + ψ.formSize) :=
  ops.formSize_bin_le (by dsimp only [BasisOps.maxOpSize]; omega) φ ψ

/-- Formula-size bound for derived implication `ops.imp φ ψ`. -/
theorem formSize_imp_le {B : ConnectiveSig} (ops : BasisOps B) (φ ψ : BasisForm B) :
    (ops.imp φ ψ).formSize ≤ ops.maxOpSize * (φ.formSize + ψ.formSize) :=
  ops.formSize_bin_le (by dsimp only [BasisOps.maxOpSize]; omega) φ ψ

/-- Formula-depth bound for derived conjunction `ops.and φ ψ`. -/
theorem formDepth_and_le {B : ConnectiveSig} (ops : BasisOps B) (φ ψ : BasisForm B) :
    (ops.and φ ψ).formDepth ≤ max φ.formDepth ψ.formDepth + ops.maxOpDepth :=
  ops.formDepth_bin_le (by dsimp only [BasisOps.maxOpDepth]; omega) φ ψ

/-- Formula-depth bound for derived implication `ops.imp φ ψ`. -/
theorem formDepth_imp_le {B : ConnectiveSig} (ops : BasisOps B) (φ ψ : BasisForm B) :
    (ops.imp φ ψ).formDepth ≤ max φ.formDepth ψ.formDepth + ops.maxOpDepth :=
  ops.formDepth_bin_le (by dsimp only [BasisOps.maxOpDepth]; omega) φ ψ

/-- Fixed-height `h` complete binary conjunction tree over slots `lo .. lo + 2^h - 1`, masking
slots `i ≥ k` to `ops.topF`. -/
def maskTree {B : ConnectiveSig} (ops : BasisOps B) (f : Nat → BasisForm B) :
    Nat → Nat → Nat → BasisForm B
  | 0, lo, k => if lo < k then f lo else ops.topF
  | h + 1, lo, k => ops.and (maskTree ops f h lo k) (maskTree ops f h (lo + 2 ^ h) k)

/-- Complete height-`h` binary tree whose `2^h` leaves are all `ops.topF`. -/
def allTopTree {B : ConnectiveSig} (ops : BasisOps B) : Nat → BasisForm B
  | 0 => ops.topF
  | h + 1 => ops.and (allTopTree ops h) (allTopTree ops h)

/-- When `k ≤ lo`, every slot in `[lo, lo + 2^h)` is masked, so `maskTree = allTopTree`. -/
theorem maskTree_eq_allTopTree {B : ConnectiveSig} (ops : BasisOps B) (f : Nat → BasisForm B) :
    ∀ (h lo k : Nat), k ≤ lo → maskTree ops f h lo k = allTopTree ops h
  | 0, lo, k, hle => by
      simp only [maskTree, allTopTree]
      rw [ite_eq_right_iff]; intro hlt; omega
  | h + 1, lo, k, hle => by
      simp only [maskTree, allTopTree]
      rw [maskTree_eq_allTopTree ops f h lo k hle,
          maskTree_eq_allTopTree ops f h (lo + 2 ^ h) k (Nat.le_trans hle (Nat.le_add_right _ _))]

/-- Two masked trees with identical slot functions on `[lo, lo + 2^h)` are equal. -/
theorem maskTree_congr {B : ConnectiveSig} (ops : BasisOps B) {f g : Nat → BasisForm B} :
    ∀ (h lo k₁ k₂ : Nat),
      (∀ i, lo ≤ i → i < lo + 2 ^ h →
        (if i < k₁ then f i else ops.topF) = (if i < k₂ then g i else ops.topF)) →
      maskTree ops f h lo k₁ = maskTree ops g h lo k₂
  | 0, lo, k₁, k₂, hfg => hfg lo (Nat.le_refl _) (by simp)
  | h + 1, lo, k₁, k₂, hfg => by
      simp only [maskTree]
      have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ, Nat.mul_two]
      have hL := maskTree_congr ops h lo k₁ k₂ fun i h1 h2 => hfg i h1 (by omega)
      have hR := maskTree_congr ops h (lo + 2 ^ h) k₁ k₂ fun i h1 h2 => hfg i (by omega) (by omega)
      rw [hL, hR]

/-- Sum of slot formula sizes over `[lo, lo + 2^h)`. -/
def slotSizeSum {B : ConnectiveSig} (ops : BasisOps B) (f : Nat → BasisForm B) :
    Nat → Nat → Nat → Nat
  | 0, lo, k => (if lo < k then f lo else ops.topF).formSize
  | h + 1, lo, k => slotSizeSum ops f h lo k + slotSizeSum ops f h (lo + 2 ^ h) k

/-- Symbol-size bound on `maskTree`: `≤ ops.maxOpSize ^ h * slotSizeSum`. -/
theorem formSize_maskTree_le {B : ConnectiveSig} (ops : BasisOps B) (f : Nat → BasisForm B) :
    ∀ (h lo k : Nat),
      (maskTree ops f h lo k).formSize ≤ ops.maxOpSize ^ h * slotSizeSum ops f h lo k
  | 0, lo, k => by simp [maskTree, slotSizeSum]
  | h + 1, lo, k => by
      simp only [maskTree, slotSizeSum]
      have hL := formSize_maskTree_le ops f h lo k
      have hR := formSize_maskTree_le ops f h (lo + 2 ^ h) k
      have hsum := Nat.add_le_add hL hR
      rw [← Nat.mul_add] at hsum
      have h1 := Nat.le_trans (formSize_and_le ops _ _) (Nat.mul_le_mul_left ops.maxOpSize hsum)
      rw [← Nat.mul_assoc, ← Nat.pow_succ'] at h1
      exact h1

/-- Upper bound on `slotSizeSum` in terms of a sum bound `S` on the active slots `f 0 .. f (L - 1)`. -/
private theorem slotSizeSum_le_aux {B : ConnectiveSig} (ops : BasisOps B) (f : Nat → BasisForm B) :
    ∀ (h lo k : Nat),
      slotSizeSum ops f h lo k ≤
        ((List.range (2 ^ h)).map (fun j => if lo + j < k then (f (lo + j)).formSize else 0)).sum +
          2 ^ h * ops.topF.formSize
  | 0, lo, k => by
      simp only [slotSizeSum, Nat.pow_zero, List.range_one, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, Nat.one_mul]
      split_ifs <;> omega
  | h + 1, lo, k => by
      simp only [slotSizeSum]
      have hL := slotSizeSum_le_aux ops f h lo k
      have hR := slotSizeSum_le_aux ops f h (lo + 2 ^ h) k
      have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ, Nat.mul_two]
      rw [hpow, List.range_add, List.map_append, List.sum_append, List.map_map]
      have hmap : List.map ((fun j => if lo + j < k then (f (lo + j)).formSize else 0) ∘ (2 ^ h + ·))
            (List.range (2 ^ h)) =
          List.map (fun j => if lo + 2 ^ h + j < k then (f (lo + 2 ^ h + j)).formSize else 0)
            (List.range (2 ^ h)) := by
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply, Nat.add_assoc]
      rw [hmap, Nat.add_mul]
      omega

/-- Formula-depth bound on `maskTree`: `≤ D + h * ops.maxOpDepth` when every slot has depth `≤ D`. -/
theorem formDepth_maskTree_le {B : ConnectiveSig} (ops : BasisOps B) (f : Nat → BasisForm B)
    (D : Nat) (hD_top : ops.topF.formDepth ≤ D) (hD : ∀ i, (f i).formDepth ≤ D) :
    ∀ (h lo k : Nat), (maskTree ops f h lo k).formDepth ≤ D + h * ops.maxOpDepth
  | 0, lo, k => by
      simp only [maskTree, Nat.zero_mul, Nat.add_zero]
      split_ifs
      · exact hD lo
      · exact hD_top
  | h + 1, lo, k => by
      simp only [maskTree]
      have hL := formDepth_maskTree_le ops f D hD_top hD h lo k
      have hR := formDepth_maskTree_le ops f D hD_top hD h (lo + 2 ^ h) k
      have h1 := formDepth_and_le ops (maskTree ops f h lo k) (maskTree ops f h (lo + 2 ^ h) k)
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Linear recurrence solver: if `x(h + 1) ≤ A + K * x(h)` with `2 ≤ K`, then
`x(h) + A ≤ K ^ h * (x(0) + A)`. -/
private theorem linear_rec_pow_bound {K A : Nat} (hK : 2 ≤ K) (x : Nat → Nat)
    (hstep : ∀ h, x (h + 1) ≤ A + K * x h) : ∀ h, x h + A ≤ K ^ h * (x 0 + A)
  | 0 => by simp
  | h + 1 => by
      have ih := linear_rec_pow_bound hK x hstep h
      have hs := hstep h
      have h2A : 2 * A ≤ K * A := Nat.mul_le_mul_right A hK
      have h1 : x (h + 1) + A ≤ K * (x h + A) := by
        rw [Nat.mul_add]; omega
      have h2 := Nat.mul_le_mul_left K ih
      rw [← Nat.mul_assoc, ← Nat.pow_succ'] at h2
      exact Nat.le_trans h1 h2

/-- Derive `allTopTree ops h` by a balanced tree of `andIntro`s of height `h`. -/
def proveAllTopTree {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) (Γ : List (BasisForm B)) :
    (h : Nat) → TreeFregeDeriv B R Γ (allTopTree ops h)
  | 0 => T.top.weaken (fun _ h => by cases h)
  | h + 1 =>
      let d := proveAllTopTree T Γ h
      let τ := subst4 (allTopTree ops h) (allTopTree ops h) ops.topF ops.topF
      (applyTmpl2 T.andIntro τ d d).castConcl (by
        rw [allTopTree, BasisOps.subst_and]
        exact congrArg₂ ops.and (BasisForm.ext rfl) (BasisForm.ext rfl))

/-- Bounds on `proveAllTopTree` for any height `h` and uniform formula-size / depth bounds `M, D`. -/
private theorem proveAllTopTree_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} {kk : KalmarKernel B R ops} (T : BalancedTemplates kk)
    (Γ : List (BasisForm B)) (M D : Nat) (hM : 1 ≤ M) :
    ∀ h, (∀ h' ≤ h, (allTopTree ops h').formSize ≤ M) →
      (∀ h' ≤ h, (allTopTree ops h').formDepth ≤ D) →
      (proveAllTopTree T Γ h).treeProofDepth ≤ T.top.treeProofDepth + h * tmplMaxDepth T ∧
      (proveAllTopTree T Γ h).treeSymbolSize + tmplMaxSym T * M ≤
        tmplMaxLines T ^ h * (T.top.treeSymbolSize + tmplMaxSym T * M) ∧
      (proveAllTopTree T Γ h).treeMaxFormulaDepth ≤
        max T.top.treeMaxFormulaDepth (tmplMaxFormDepth T + D) := by
  intro h
  induction h with
  | zero =>
      intro _ _
      dsimp only [proveAllTopTree, allTopTree]
      rw [TreeFregeDeriv.treeProofDepth_weaken, TreeFregeDeriv.treeSymbolSize_weaken,
        treeMaxFormulaDepth_weaken]
      exact ⟨by simp, by simp, Nat.le_max_left _ _⟩
  | succ h ih =>
      intro hMs hDs
      obtain ⟨ihD, ihS, ihF⟩ := ih (fun h' hh' => hMs h' (Nat.le_succ_of_le hh'))
        (fun h' hh' => hDs h' (Nat.le_succ_of_le hh'))
      have htopM : ops.topF.formSize ≤ M := hMs 0 (Nat.zero_le _)
      have htopD : ops.topF.formDepth ≤ D := hDs 0 (Nat.zero_le _)
      have hhM : (allTopTree ops h).formSize ≤ M := hMs h (Nat.le_succ _)
      have hhD : (allTopTree ops h).formDepth ≤ D := hDs h (Nat.le_succ _)
      let τ := subst4 (allTopTree ops h) (allTopTree ops h) ops.topF ops.topF
      have hb := applyTmpl2_bounds T.andIntro τ
        (proveAllTopTree T Γ h) (proveAllTopTree T Γ h) M D hM
        (formSize_subst4_le _ _ _ _ M hhM hhM htopM htopM)
        (formDepth_subst4_le _ _ _ _ D hhD hhD htopD htopD)
      have hbD : (applyTmpl2 T.andIntro τ (proveAllTopTree T Γ h) (proveAllTopTree T Γ h)).treeProofDepth ≤
          T.andIntro.treeProofDepth +
            max (proveAllTopTree T Γ h).treeProofDepth (proveAllTopTree T Γ h).treeProofDepth := hb.1
      have hbS : (applyTmpl2 T.andIntro τ (proveAllTopTree T Γ h) (proveAllTopTree T Γ h)).treeSymbolSize ≤
          T.andIntro.treeSymbolSize * M +
            T.andIntro.treeLines *
              max (proveAllTopTree T Γ h).treeSymbolSize (proveAllTopTree T Γ h).treeSymbolSize := hb.2.1
      have hbF : (applyTmpl2 T.andIntro τ (proveAllTopTree T Γ h) (proveAllTopTree T Γ h)).treeMaxFormulaDepth ≤
          max (T.andIntro.treeMaxFormulaDepth + D)
            (max (proveAllTopTree T Γ h).treeMaxFormulaDepth (proveAllTopTree T Γ h).treeMaxFormulaDepth) := hb.2.2
      have hmaxS : max (proveAllTopTree T Γ h).treeSymbolSize (proveAllTopTree T Γ h).treeSymbolSize =
          (proveAllTopTree T Γ h).treeSymbolSize := by omega
      rw [hmaxS] at hbS
      dsimp only [τ] at hbD hbS hbF
      have hDL : T.andIntro.treeProofDepth ≤ tmplMaxDepth T := by dsimp only [tmplMaxDepth]; exact le_maxList (by simp)
      have hSL : T.andIntro.treeSymbolSize ≤ tmplMaxSym T := by dsimp only [tmplMaxSym]; exact le_maxList (by simp)
      have hLL : T.andIntro.treeLines ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
      have hFL : T.andIntro.treeMaxFormulaDepth ≤ tmplMaxFormDepth T := by
        dsimp only [tmplMaxFormDepth]; exact le_maxList (by simp)
      have h2K : 2 ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
      simp only [proveAllTopTree, TreeFregeDeriv.treeProofDepth_castConcl,
        TreeFregeDeriv.treeSymbolSize_castConcl, TreeFregeDeriv.treeMaxFormulaDepth_castConcl]
      refine ⟨?_, ?_, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]; omega
      · have hm1 := Nat.mul_le_mul_right M hSL
        have hm2 := Nat.mul_le_mul_right (proveAllTopTree T Γ h).treeSymbolSize hLL
        have h2A : 2 * (tmplMaxSym T * M) ≤ tmplMaxLines T * (tmplMaxSym T * M) :=
          Nat.mul_le_mul_right _ h2K
        have h2 := Nat.mul_le_mul_left (tmplMaxLines T) ihS
        rw [← Nat.mul_assoc, ← Nat.pow_succ'] at h2
        refine Nat.le_trans ?_ h2
        rw [Nat.mul_add]
        omega
      · omega

/-- Project leaf `idx` (`lo ≤ idx < lo + 2^h`, `idx < k`) from `maskTree ops f h lo k`
in `O(h)` proof-tree depth. -/
def projMaskTree {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) (Γ : List (BasisForm B))
    (f : Nat → BasisForm B) :
    (h lo k idx : Nat) → lo ≤ idx → idx < lo + 2 ^ h → idx < k →
      TreeFregeDeriv B R Γ (ops.imp (maskTree ops f h lo k) (f idx))
  | 0, lo, k, idx, hlo, hhi, hk => by
      have heq : lo = idx := by simp at hhi; omega
      subst heq
      have hmt : maskTree ops f 0 lo k = f lo := by simp [maskTree, hk]
      have hconcl : (ops.imp (.var 0) (.var 0)).subst (subst4 (f lo) ops.topF ops.topF ops.topF) =
          ops.imp (maskTree ops f 0 lo k) (f lo) := by
        rw [hmt, BasisOps.subst_imp]
        have hv : (BasisForm.var 0).subst (subst4 (f lo) ops.topF ops.topF ops.topF) = f lo := by
          apply BasisForm.ext; rfl
        rw [hv]
      exact (applyTmpl0 (Γ := Γ) T.impRefl (subst4 (f lo) ops.topF ops.topF ops.topF)).castConcl hconcl
  | h + 1, lo, k, idx, hlo, hhi, hk =>
      let L := maskTree ops f h lo k
      let R_tr := maskTree ops f h (lo + 2 ^ h) k
      if hlt : idx < lo + 2 ^ h then
        let sub := projMaskTree T Γ f h lo k idx hlo hlt hk
        let τ := subst4 L R_tr (f idx) ops.topF
        have hp : (ops.imp (.var 0) (.var 2)).subst τ = ops.imp L (f idx) := by
          rw [BasisOps.subst_imp]
          have h0 : (BasisForm.var 0).subst τ = L := BasisForm.ext rfl
          have h2 : (BasisForm.var 2).subst τ = f idx := BasisForm.ext rfl
          rw [h0, h2]
        have hq : (ops.imp (ops.and (.var 0) (.var 1)) (.var 2)).subst τ =
            ops.imp (maskTree ops f (h + 1) lo k) (f idx) := by
          rw [BasisOps.subst_imp, BasisOps.subst_and]
          have h0 : (BasisForm.var 0).subst τ = L := BasisForm.ext rfl
          have h1 : (BasisForm.var 1).subst τ = R_tr := BasisForm.ext rfl
          have h2 : (BasisForm.var 2).subst τ = f idx := BasisForm.ext rfl
          rw [h0, h1, h2]; rfl
        (applyTmpl1 T.andProjLSyl τ (sub.castConcl hp.symm)).castConcl hq
      else
        have hlo' : lo + 2 ^ h ≤ idx := by omega
        have hhi' : idx < lo + 2 ^ h + 2 ^ h := by
          have : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ, Nat.mul_two]
          omega
        let sub := projMaskTree T Γ f h (lo + 2 ^ h) k idx hlo' hhi' hk
        let τ := subst4 L R_tr (f idx) ops.topF
        have hp : (ops.imp (.var 1) (.var 2)).subst τ = ops.imp R_tr (f idx) := by
          rw [BasisOps.subst_imp]
          have h1 : (BasisForm.var 1).subst τ = R_tr := BasisForm.ext rfl
          have h2 : (BasisForm.var 2).subst τ = f idx := BasisForm.ext rfl
          rw [h1, h2]
        have hq : (ops.imp (ops.and (.var 0) (.var 1)) (.var 2)).subst τ =
            ops.imp (maskTree ops f (h + 1) lo k) (f idx) := by
          rw [BasisOps.subst_imp, BasisOps.subst_and]
          have h0 : (BasisForm.var 0).subst τ = L := BasisForm.ext rfl
          have h1 : (BasisForm.var 1).subst τ = R_tr := BasisForm.ext rfl
          have h2 : (BasisForm.var 2).subst τ = f idx := BasisForm.ext rfl
          rw [h0, h1, h2]; rfl
        (applyTmpl1 T.andProjRSyl τ (sub.castConcl hp.symm)).castConcl hq

/-- Proof-depth, symbol-size, and formula-depth bounds on `projMaskTree`. -/
private theorem projMaskTree_bounds {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) (Γ : List (BasisForm B))
    (f : Nat → BasisForm B) (M D : Nat) (hM : 1 ≤ M)
    (htopM : ops.topF.formSize ≤ M) (htopD : ops.topF.formDepth ≤ D) :
    ∀ (h lo k idx : Nat) (hlo : lo ≤ idx) (hhi : idx < lo + 2 ^ h) (hk : idx < k),
      (∀ h' lo', h' ≤ h → (maskTree ops f h' lo' k).formSize ≤ M) →
      (∀ h' lo', h' ≤ h → (maskTree ops f h' lo' k).formDepth ≤ D) →
      (f idx).formSize ≤ M → (f idx).formDepth ≤ D →
      let d := projMaskTree T Γ f h lo k idx hlo hhi hk
      d.treeProofDepth ≤ (h + 1) * tmplMaxDepth T ∧
      d.treeSymbolSize + tmplMaxSym T * M ≤ tmplMaxLines T ^ h * (2 * (tmplMaxSym T * M)) ∧
      d.treeMaxFormulaDepth ≤ tmplMaxFormDepth T + D := by
  intro h
  induction h with
  | zero =>
      intro lo k idx hlo hhi hk _ _ hfM hfD
      have heq : lo = idx := by simp at hhi; omega
      subst heq
      have hb := applyTmpl0_bounds (Γ := Γ) T.impRefl (subst4 (f lo) ops.topF ops.topF ops.topF)
        M D hM (formSize_subst4_le _ _ _ _ M hfM htopM htopM htopM)
        (formDepth_subst4_le _ _ _ _ D hfD htopD htopD htopD)
      have hDL : T.impRefl.treeProofDepth ≤ tmplMaxDepth T := by dsimp only [tmplMaxDepth]; exact le_maxList (by simp)
      have hSL : T.impRefl.treeSymbolSize ≤ tmplMaxSym T := by dsimp only [tmplMaxSym]; exact le_maxList (by simp)
      have hFL : T.impRefl.treeMaxFormulaDepth ≤ tmplMaxFormDepth T := by
        dsimp only [tmplMaxFormDepth]; exact le_maxList (by simp)
      dsimp only [projMaskTree]
      simp only [TreeFregeDeriv.treeProofDepth_castConcl, TreeFregeDeriv.treeSymbolSize_castConcl,
        TreeFregeDeriv.treeMaxFormulaDepth_castConcl, Nat.pow_zero, Nat.one_mul]
      have hsm := Nat.mul_le_mul_right M hSL
      omega
  | succ h ih =>
      intro lo k idx hlo hhi hk hMs hDs hfM hfD
      have hLM : (maskTree ops f h lo k).formSize ≤ M := hMs h lo (Nat.le_succ _)
      have hRM : (maskTree ops f h (lo + 2 ^ h) k).formSize ≤ M := hMs h _ (Nat.le_succ _)
      have hLD : (maskTree ops f h lo k).formDepth ≤ D := hDs h lo (Nat.le_succ _)
      have hRD : (maskTree ops f h (lo + 2 ^ h) k).formDepth ≤ D := hDs h _ (Nat.le_succ _)
      have h2K : 2 ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
      dsimp only [projMaskTree]
      split_ifs with hlt
      · obtain ⟨ihD, ihS, ihF⟩ := ih lo k idx hlo hlt hk
          (fun h' lo' hh' => hMs h' lo' (Nat.le_succ_of_le hh'))
          (fun h' lo' hh' => hDs h' lo' (Nat.le_succ_of_le hh')) hfM hfD
        let τ := subst4 (maskTree ops f h lo k) (maskTree ops f h (lo + 2 ^ h) k) (f idx) ops.topF
        have hp : (ops.imp (.var 0) (.var 2)).subst τ = ops.imp (maskTree ops f h lo k) (f idx) := by
          simp only [BasisOps.subst_imp]; exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl)
        have hb := applyTmpl1_bounds T.andProjLSyl τ
          ((projMaskTree T Γ f h lo k idx hlo hlt hk).castConcl hp.symm) M D hM
          (formSize_subst4_le _ _ _ _ M hLM hRM hfM htopM)
          (formDepth_subst4_le _ _ _ _ D hLD hRD hfD htopD)
        dsimp only [τ] at hb
        have hDL : T.andProjLSyl.treeProofDepth ≤ tmplMaxDepth T := by
          dsimp only [tmplMaxDepth]; exact le_maxList (by simp)
        have hSL : T.andProjLSyl.treeSymbolSize ≤ tmplMaxSym T := by dsimp only [tmplMaxSym]; exact le_maxList (by simp)
        have hLL : T.andProjLSyl.treeLines ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
        have hFL : T.andProjLSyl.treeMaxFormulaDepth ≤ tmplMaxFormDepth T := by
          dsimp only [tmplMaxFormDepth]; exact le_maxList (by simp)
        simp only [TreeFregeDeriv.treeProofDepth_castConcl, TreeFregeDeriv.treeSymbolSize_castConcl,
          TreeFregeDeriv.treeMaxFormulaDepth_castConcl] at hb ⊢
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.add_mul, Nat.one_mul]; omega
        · have hm1 := Nat.mul_le_mul_right M hSL
          have hm2 := Nat.mul_le_mul_right (projMaskTree T Γ f h lo k idx hlo hlt hk).treeSymbolSize hLL
          have h2A : 2 * (tmplMaxSym T * M) ≤ tmplMaxLines T * (tmplMaxSym T * M) :=
            Nat.mul_le_mul_right _ h2K
          have h2 := Nat.mul_le_mul_left (tmplMaxLines T) ihS
          rw [← Nat.mul_assoc, ← Nat.pow_succ'] at h2
          refine Nat.le_trans ?_ h2
          rw [Nat.mul_add]; omega
        · omega
      · have hlo' : lo + 2 ^ h ≤ idx := by omega
        have hhi' : idx < lo + 2 ^ h + 2 ^ h := by
          have : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ, Nat.mul_two]
          omega
        obtain ⟨ihD, ihS, ihF⟩ := ih (lo + 2 ^ h) k idx hlo' hhi' hk
          (fun h' lo' hh' => hMs h' lo' (Nat.le_succ_of_le hh'))
          (fun h' lo' hh' => hDs h' lo' (Nat.le_succ_of_le hh')) hfM hfD
        let τ := subst4 (maskTree ops f h lo k) (maskTree ops f h (lo + 2 ^ h) k) (f idx) ops.topF
        have hp : (ops.imp (.var 1) (.var 2)).subst τ =
            ops.imp (maskTree ops f h (lo + 2 ^ h) k) (f idx) := by
          simp only [BasisOps.subst_imp]; exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl)
        have hb := applyTmpl1_bounds T.andProjRSyl τ
          ((projMaskTree T Γ f h (lo + 2 ^ h) k idx hlo' hhi' hk).castConcl hp.symm) M D hM
          (formSize_subst4_le _ _ _ _ M hLM hRM hfM htopM)
          (formDepth_subst4_le _ _ _ _ D hLD hRD hfD htopD)
        dsimp only [τ] at hb
        have hDL : T.andProjRSyl.treeProofDepth ≤ tmplMaxDepth T := by
          dsimp only [tmplMaxDepth]; exact le_maxList (by simp)
        have hSL : T.andProjRSyl.treeSymbolSize ≤ tmplMaxSym T := by dsimp only [tmplMaxSym]; exact le_maxList (by simp)
        have hLL : T.andProjRSyl.treeLines ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
        have hFL : T.andProjRSyl.treeMaxFormulaDepth ≤ tmplMaxFormDepth T := by
          dsimp only [tmplMaxFormDepth]; exact le_maxList (by simp)
        simp only [TreeFregeDeriv.treeProofDepth_castConcl, TreeFregeDeriv.treeSymbolSize_castConcl,
          TreeFregeDeriv.treeMaxFormulaDepth_castConcl] at hb ⊢
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.add_mul, Nat.one_mul]; omega
        · have hm1 := Nat.mul_le_mul_right M hSL
          have hm2 := Nat.mul_le_mul_right
            (projMaskTree T Γ f h (lo + 2 ^ h) k idx hlo' hhi' hk).treeSymbolSize hLL
          have h2A : 2 * (tmplMaxSym T * M) ≤ tmplMaxLines T * (tmplMaxSym T * M) :=
            Nat.mul_le_mul_right _ h2K
          have h2 := Nat.mul_le_mul_left (tmplMaxLines T) ihS
          rw [← Nat.mul_assoc, ← Nat.pow_succ'] at h2
          refine Nat.le_trans ?_ h2
          rw [Nat.mul_add]; omega
        · omega

/-- Single-slot update `A → (maskTree h lo k → maskTree h lo (k + 1))` given `d_step : A → f k`. -/
def stepMaskTreeAux {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) {Γ : List (BasisForm B)}
    (f : Nat → BasisForm B) (A : BasisForm B) (k : Nat)
    (d_step : TreeFregeDeriv B R Γ (ops.imp A (f k))) :
    (h lo : Nat) → lo ≤ k → k < lo + 2 ^ h →
      TreeFregeDeriv B R Γ (ops.imp A (ops.imp (maskTree ops f h lo k) (maskTree ops f h lo (k + 1))))
  | 0, lo, hlo, hhi => by
      have heq : lo = k := by simp at hhi; omega
      subst heq
      let τ := subst4 A (f lo) ops.topF ops.topF
      have hp : (ops.imp (.var 0) (.var 1)).subst τ = ops.imp A (f lo) := by
        rw [BasisOps.subst_imp]
        exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl)
      have hq : (ops.imp (.var 0) (ops.imp (.var 2) (.var 1))).subst τ =
          ops.imp A (ops.imp (maskTree ops f 0 lo lo) (maskTree ops f 0 lo (lo + 1))) := by
        simp only [maskTree, Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, BasisOps.subst_imp]
        exact congrArg₂ ops.imp (BasisForm.ext rfl)
          (congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl))
      exact (applyTmpl1 T.stepBase τ (d_step.castConcl hp.symm)).castConcl hq
  | h + 1, lo, hlo, hhi =>
      if hlt : k < lo + 2 ^ h then
        let L0 := maskTree ops f h lo k
        let L1 := maskTree ops f h lo (k + 1)
        let R0 := maskTree ops f h (lo + 2 ^ h) k
        have hReq : maskTree ops f h (lo + 2 ^ h) (k + 1) = R0 :=
          maskTree_congr ops h (lo + 2 ^ h) (k + 1) k fun i h1 _ => by
            simp [show ¬ i < k + 1 by omega, show ¬ i < k by omega]
        let sub := stepMaskTreeAux T f A k d_step h lo hlo hlt
        let τ := subst4 A L0 L1 R0
        have hp : (ops.imp (.var 0) (ops.imp (.var 1) (.var 2))).subst τ =
            ops.imp A (ops.imp L0 L1) := by
          simp only [BasisOps.subst_imp]
          exact congrArg₂ ops.imp (BasisForm.ext rfl)
            (congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl))
        have hq : (ops.imp (.var 0) (ops.imp (ops.and (.var 1) (.var 3))
            (ops.and (.var 2) (.var 3)))).subst τ =
            ops.imp A (ops.imp (maskTree ops f (h + 1) lo k) (maskTree ops f (h + 1) lo (k + 1))) := by
          simp only [maskTree, hReq, BasisOps.subst_imp, BasisOps.subst_and]
          exact congrArg₂ ops.imp (BasisForm.ext rfl) (congrArg₂ ops.imp
            (congrArg₂ ops.and (BasisForm.ext rfl) (BasisForm.ext rfl))
            (congrArg₂ ops.and (BasisForm.ext rfl) (BasisForm.ext rfl)))
        (applyTmpl1 T.stepLeft τ (sub.castConcl hp.symm)).castConcl hq
      else
        have hlo' : lo + 2 ^ h ≤ k := by omega
        have hhi' : k < lo + 2 ^ h + 2 ^ h := by
          have : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ, Nat.mul_two]
          omega
        let L0 := maskTree ops f h lo k
        let R0 := maskTree ops f h (lo + 2 ^ h) k
        let R1 := maskTree ops f h (lo + 2 ^ h) (k + 1)
        have hLeq : maskTree ops f h lo (k + 1) = L0 :=
          maskTree_congr ops h lo (k + 1) k fun i _ h2 => by
            simp [show i < k + 1 by omega, show i < k by omega]
        let sub := stepMaskTreeAux T f A k d_step h (lo + 2 ^ h) hlo' hhi'
        let τ := subst4 A R0 R1 L0
        have hp : (ops.imp (.var 0) (ops.imp (.var 1) (.var 2))).subst τ =
            ops.imp A (ops.imp R0 R1) := by
          simp only [BasisOps.subst_imp]
          exact congrArg₂ ops.imp (BasisForm.ext rfl)
            (congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl))
        have hq : (ops.imp (.var 0) (ops.imp (ops.and (.var 3) (.var 1))
            (ops.and (.var 3) (.var 2)))).subst τ =
            ops.imp A (ops.imp (maskTree ops f (h + 1) lo k) (maskTree ops f (h + 1) lo (k + 1))) := by
          simp only [maskTree, hLeq, BasisOps.subst_imp, BasisOps.subst_and]
          exact congrArg₂ ops.imp (BasisForm.ext rfl) (congrArg₂ ops.imp
            (congrArg₂ ops.and (BasisForm.ext rfl) (BasisForm.ext rfl))
            (congrArg₂ ops.and (BasisForm.ext rfl) (BasisForm.ext rfl)))
        (applyTmpl1 T.stepRight τ (sub.castConcl hp.symm)).castConcl hq

private theorem stepMaskTreeAux_bounds {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) {Γ : List (BasisForm B)}
    (f : Nat → BasisForm B) (A : BasisForm B) (k : Nat)
    (d_step : TreeFregeDeriv B R Γ (ops.imp A (f k))) (M D : Nat) (hM : 1 ≤ M)
    (hAM : A.formSize ≤ M) (hAD : A.formDepth ≤ D)
    (hfM : (f k).formSize ≤ M) (hfD : (f k).formDepth ≤ D)
    (htopM : ops.topF.formSize ≤ M) (htopD : ops.topF.formDepth ≤ D) :
    ∀ (h lo : Nat) (hlo : lo ≤ k) (hhi : k < lo + 2 ^ h),
      (∀ h' lo' k', h' ≤ h → k' ≤ k + 1 → (maskTree ops f h' lo' k').formSize ≤ M) →
      (∀ h' lo' k', h' ≤ h → k' ≤ k + 1 → (maskTree ops f h' lo' k').formDepth ≤ D) →
      let d := stepMaskTreeAux T f A k d_step h lo hlo hhi
      d.treeProofDepth ≤ (h + 1) * tmplMaxDepth T + d_step.treeProofDepth ∧
      d.treeSymbolSize + tmplMaxSym T * M ≤
        tmplMaxLines T ^ (h + 1) * (d_step.treeSymbolSize + tmplMaxSym T * M) ∧
      d.treeMaxFormulaDepth ≤ max (tmplMaxFormDepth T + D) d_step.treeMaxFormulaDepth := by
  intro h
  induction h with
  | zero =>
      intro lo hlo hhi _ _
      have heq : lo = k := by simp at hhi; omega
      subst heq
      let τ := subst4 A (f lo) ops.topF ops.topF
      have hp : (ops.imp (.var 0) (.var 1)).subst τ = ops.imp A (f lo) := by
        simp only [BasisOps.subst_imp]; exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl)
      have hb := applyTmpl1_bounds T.stepBase τ (d_step.castConcl hp.symm) M D hM
        (formSize_subst4_le _ _ _ _ M hAM hfM htopM htopM)
        (formDepth_subst4_le _ _ _ _ D hAD hfD htopD htopD)
      dsimp only [τ] at hb
      have hDL : T.stepBase.treeProofDepth ≤ tmplMaxDepth T := by dsimp only [tmplMaxDepth]; exact le_maxList (by simp)
      have hSL : T.stepBase.treeSymbolSize ≤ tmplMaxSym T := by dsimp only [tmplMaxSym]; exact le_maxList (by simp)
      have hLL : T.stepBase.treeLines ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
      have hFL : T.stepBase.treeMaxFormulaDepth ≤ tmplMaxFormDepth T := by
        dsimp only [tmplMaxFormDepth]; exact le_maxList (by simp)
      have h2K : 2 ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
      dsimp only [stepMaskTreeAux]
      simp only [TreeFregeDeriv.treeProofDepth_castConcl, TreeFregeDeriv.treeSymbolSize_castConcl,
        TreeFregeDeriv.treeMaxFormulaDepth_castConcl, Nat.zero_add, Nat.pow_one] at hb ⊢
      refine ⟨?_, ?_, ?_⟩
      · omega
      · have hm1 := Nat.mul_le_mul_right M hSL
        have hm2 := Nat.mul_le_mul_right d_step.treeSymbolSize hLL
        have h2A : 2 * (tmplMaxSym T * M) ≤ tmplMaxLines T * (tmplMaxSym T * M) :=
          Nat.mul_le_mul_right _ h2K
        rw [Nat.mul_add]; omega
      · omega
  | succ h ih =>
      intro lo hlo hhi hMs hDs
      have h2K : 2 ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
      dsimp only [stepMaskTreeAux]
      split_ifs with hlt
      · obtain ⟨ihD, ihS, ihF⟩ := ih lo hlo hlt
          (fun h' lo' k' hh' hk' => hMs h' lo' k' (Nat.le_succ_of_le hh') hk')
          (fun h' lo' k' hh' hk' => hDs h' lo' k' (Nat.le_succ_of_le hh') hk')
        let τ := subst4 A (maskTree ops f h lo k) (maskTree ops f h lo (k + 1))
          (maskTree ops f h (lo + 2 ^ h) k)
        have hp : (ops.imp (.var 0) (ops.imp (.var 1) (.var 2))).subst τ =
            ops.imp A (ops.imp (maskTree ops f h lo k) (maskTree ops f h lo (k + 1))) := by
          simp only [BasisOps.subst_imp]
          exact congrArg₂ ops.imp (BasisForm.ext rfl)
            (congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl))
        have hb := applyTmpl1_bounds T.stepLeft τ
          ((stepMaskTreeAux T f A k d_step h lo hlo hlt).castConcl hp.symm) M D hM
          (formSize_subst4_le _ _ _ _ M hAM (hMs h _ k (Nat.le_succ _) (Nat.le_succ _))
            (hMs h _ (k + 1) (Nat.le_succ _) (Nat.le_refl _))
            (hMs h _ k (Nat.le_succ _) (Nat.le_succ _)))
          (formDepth_subst4_le _ _ _ _ D hAD (hDs h _ k (Nat.le_succ _) (Nat.le_succ _))
            (hDs h _ (k + 1) (Nat.le_succ _) (Nat.le_refl _))
            (hDs h _ k (Nat.le_succ _) (Nat.le_succ _)))
        dsimp only [τ] at hb
        have hDL : T.stepLeft.treeProofDepth ≤ tmplMaxDepth T := by
          dsimp only [tmplMaxDepth]; exact le_maxList (by simp)
        have hSL : T.stepLeft.treeSymbolSize ≤ tmplMaxSym T := by dsimp only [tmplMaxSym]; exact le_maxList (by simp)
        have hLL : T.stepLeft.treeLines ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
        have hFL : T.stepLeft.treeMaxFormulaDepth ≤ tmplMaxFormDepth T := by
          dsimp only [tmplMaxFormDepth]; exact le_maxList (by simp)
        simp only [TreeFregeDeriv.treeProofDepth_castConcl, TreeFregeDeriv.treeSymbolSize_castConcl,
          TreeFregeDeriv.treeMaxFormulaDepth_castConcl] at hb ⊢
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.add_mul, Nat.one_mul]; omega
        · have hm1 := Nat.mul_le_mul_right M hSL
          have hm2 := Nat.mul_le_mul_right (stepMaskTreeAux T f A k d_step h lo hlo hlt).treeSymbolSize hLL
          have h2A : 2 * (tmplMaxSym T * M) ≤ tmplMaxLines T * (tmplMaxSym T * M) :=
            Nat.mul_le_mul_right _ h2K
          have h2 := Nat.mul_le_mul_left (tmplMaxLines T) ihS
          rw [← Nat.mul_assoc, ← Nat.pow_succ'] at h2
          refine Nat.le_trans ?_ h2
          rw [Nat.mul_add]; omega
        · omega
      · have hlo' : lo + 2 ^ h ≤ k := by omega
        have hhi' : k < lo + 2 ^ h + 2 ^ h := by
          have : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ, Nat.mul_two]
          omega
        obtain ⟨ihD, ihS, ihF⟩ := ih (lo + 2 ^ h) hlo' hhi'
          (fun h' lo' k' hh' hk' => hMs h' lo' k' (Nat.le_succ_of_le hh') hk')
          (fun h' lo' k' hh' hk' => hDs h' lo' k' (Nat.le_succ_of_le hh') hk')
        let τ := subst4 A (maskTree ops f h (lo + 2 ^ h) k) (maskTree ops f h (lo + 2 ^ h) (k + 1))
          (maskTree ops f h lo k)
        have hp : (ops.imp (.var 0) (ops.imp (.var 1) (.var 2))).subst τ =
            ops.imp A (ops.imp (maskTree ops f h (lo + 2 ^ h) k) (maskTree ops f h (lo + 2 ^ h) (k + 1))) := by
          simp only [BasisOps.subst_imp]
          exact congrArg₂ ops.imp (BasisForm.ext rfl)
            (congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl))
        have hb := applyTmpl1_bounds T.stepRight τ
          ((stepMaskTreeAux T f A k d_step h (lo + 2 ^ h) hlo' hhi').castConcl hp.symm) M D hM
          (formSize_subst4_le _ _ _ _ M hAM (hMs h _ k (Nat.le_succ _) (Nat.le_succ _))
            (hMs h _ (k + 1) (Nat.le_succ _) (Nat.le_refl _))
            (hMs h _ k (Nat.le_succ _) (Nat.le_succ _)))
          (formDepth_subst4_le _ _ _ _ D hAD (hDs h _ k (Nat.le_succ _) (Nat.le_succ _))
            (hDs h _ (k + 1) (Nat.le_succ _) (Nat.le_refl _))
            (hDs h _ k (Nat.le_succ _) (Nat.le_succ _)))
        dsimp only [τ] at hb
        have hDL : T.stepRight.treeProofDepth ≤ tmplMaxDepth T := by
          dsimp only [tmplMaxDepth]; exact le_maxList (by simp)
        have hSL : T.stepRight.treeSymbolSize ≤ tmplMaxSym T := by dsimp only [tmplMaxSym]; exact le_maxList (by simp)
        have hLL : T.stepRight.treeLines ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
        have hFL : T.stepRight.treeMaxFormulaDepth ≤ tmplMaxFormDepth T := by
          dsimp only [tmplMaxFormDepth]; exact le_maxList (by simp)
        simp only [TreeFregeDeriv.treeProofDepth_castConcl, TreeFregeDeriv.treeSymbolSize_castConcl,
          TreeFregeDeriv.treeMaxFormulaDepth_castConcl] at hb ⊢
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.add_mul, Nat.one_mul]; omega
        · have hm1 := Nat.mul_le_mul_right M hSL
          have hm2 := Nat.mul_le_mul_right
            (stepMaskTreeAux T f A k d_step h (lo + 2 ^ h) hlo' hhi').treeSymbolSize hLL
          have h2A : 2 * (tmplMaxSym T * M) ≤ tmplMaxLines T * (tmplMaxSym T * M) :=
            Nat.mul_le_mul_right _ h2K
          have h2 := Nat.mul_le_mul_left (tmplMaxLines T) ihS
          rw [← Nat.mul_assoc, ← Nat.pow_succ'] at h2
          refine Nat.le_trans ?_ h2
          rw [Nat.mul_add]; omega
        · omega

/-- Root single-step transition `maskTree h 0 k → maskTree h 0 (k + 1)` from `maskTree h 0 k → f k`. -/
def stepMaskTree {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) {Γ : List (BasisForm B)}
    (f : Nat → BasisForm B) (h k : Nat) (hk : k < 2 ^ h)
    (d_step : TreeFregeDeriv B R Γ (ops.imp (maskTree ops f h 0 k) (f k))) :
    TreeFregeDeriv B R Γ (ops.imp (maskTree ops f h 0 k) (maskTree ops f h 0 (k + 1))) :=
  let P0 := maskTree ops f h 0 k
  let P1 := maskTree ops f h 0 (k + 1)
  let sub := stepMaskTreeAux T f P0 k d_step h 0 (Nat.zero_le k) (by simpa using hk)
  let τ := subst4 P0 P1 ops.topF ops.topF
  have hp : (ops.imp (.var 0) (ops.imp (.var 0) (.var 1))).subst τ = ops.imp P0 (ops.imp P0 P1) := by
    simp only [BasisOps.subst_imp]
    exact congrArg₂ ops.imp (BasisForm.ext rfl) (congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl))
  have hq : (ops.imp (.var 0) (.var 1)).subst τ = ops.imp P0 P1 := by
    simp only [BasisOps.subst_imp]
    exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl)
  (applyTmpl1 T.contract τ (sub.castConcl hp.symm)).castConcl hq

end MaskTreeOps

/-! ## Section 3: Divide-and-Conquer Balanced `DAG-Frege → Tree-Frege` (`O(log L)` Proof Depth) -/

section DAGToBalancedTree

/-- Divide-and-conquer binary halving chain `P(a) → P(b)` over `[a, b]` using `syl` in depth
`O(log (b - a))`. -/
def chainImpDivConq {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) {Γ : List (BasisForm B)}
    (P : Nat → BasisForm B) {b₀ : Nat}
    (step : (k : Nat) → k < b₀ → TreeFregeDeriv B R Γ (ops.imp (P k) (P (k + 1)))) :
    (fuel a b : Nat) → a ≤ b → b ≤ b₀ → b - a ≤ 2 ^ fuel →
      TreeFregeDeriv B R Γ (ops.imp (P a) (P b))
  | 0, a, b, hab, hbb, hlen =>
      if heq : a = b then
        let τ := subst4 (P a) ops.topF ops.topF ops.topF
        (applyTmpl0 (Γ := Γ) T.impRefl τ).castConcl (by
          subst heq; simp only [BasisOps.subst_imp]
          exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl))
      else
        have hba : b = a + 1 := by simp at hlen; omega
        (step a (by omega)).castConcl (by rw [hba])
  | fuel + 1, a, b, hab, hbb, hlen =>
      if hsmall : b - a ≤ 1 then
        chainImpDivConq T P step 0 a b hab hbb (by simp; omega)
      else
        let m := a + (b - a) / 2
        have ham : a ≤ m := Nat.le_add_right _ _
        have hmb : m ≤ b := by dsimp only [m]; omega
        have hlenL : m - a ≤ 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_two]
          dsimp only [m]; omega
        have hlenR : b - m ≤ 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_two]
          dsimp only [m]; omega
        let dL := chainImpDivConq T P step fuel a m ham (Nat.le_trans hmb hbb) hlenL
        let dR := chainImpDivConq T P step fuel m b hmb hbb hlenR
        let τ := subst4 (P a) (P m) (P b) ops.topF
        have hp1 : (ops.imp (.var 0) (.var 1)).subst τ = ops.imp (P a) (P m) := by
          simp only [BasisOps.subst_imp]; exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl)
        have hp2 : (ops.imp (.var 1) (.var 2)).subst τ = ops.imp (P m) (P b) := by
          simp only [BasisOps.subst_imp]; exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl)
        have hq : (ops.imp (.var 0) (.var 2)).subst τ = ops.imp (P a) (P b) := by
          simp only [BasisOps.subst_imp]; exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl)
        (applyTmpl2 T.syl τ (dL.castConcl hp1.symm) (dR.castConcl hp2.symm)).castConcl hq

private theorem chainImpDivConq_bounds {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) {Γ : List (BasisForm B)}
    (P : Nat → BasisForm B) {b₀ : Nat}
    (step : (k : Nat) → k < b₀ → TreeFregeDeriv B R Γ (ops.imp (P k) (P (k + 1))))
    (M D D_st S_st F_st : Nat) (hM : 1 ≤ M)
    (htopM : ops.topF.formSize ≤ M) (htopD : ops.topF.formDepth ≤ D)
    (hPM : ∀ k ≤ b₀, (P k).formSize ≤ M) (hPD : ∀ k ≤ b₀, (P k).formDepth ≤ D)
    (hStD : ∀ k hk, (step k hk).treeProofDepth ≤ D_st)
    (hStS : ∀ k hk, (step k hk).treeSymbolSize ≤ S_st)
    (hStF : ∀ k hk, (step k hk).treeMaxFormulaDepth ≤ F_st) :
    ∀ (fuel a b : Nat) (hab : a ≤ b) (hbb : b ≤ b₀) (hlen : b - a ≤ 2 ^ fuel),
      let d := chainImpDivConq T P step fuel a b hab hbb hlen
      d.treeProofDepth ≤ (fuel + 1) * tmplMaxDepth T + D_st ∧
      d.treeSymbolSize + tmplMaxSym T * M ≤
        tmplMaxLines T ^ fuel * (S_st + 2 * (tmplMaxSym T * M)) ∧
      d.treeMaxFormulaDepth ≤ max (tmplMaxFormDepth T + D) F_st := by
  have hbase : ∀ (a b : Nat) (hab : a ≤ b) (hbb : b ≤ b₀) (hlen : b - a ≤ 2 ^ 0),
      let d := chainImpDivConq T P step 0 a b hab hbb hlen
      d.treeProofDepth ≤ 1 * tmplMaxDepth T + D_st ∧
      d.treeSymbolSize + tmplMaxSym T * M ≤ S_st + 2 * (tmplMaxSym T * M) ∧
      d.treeMaxFormulaDepth ≤ max (tmplMaxFormDepth T + D) F_st := by
    intro a b hab hbb hlen
    unfold chainImpDivConq
    split_ifs with heq
    · subst heq
      have hb := applyTmpl0_bounds (Γ := Γ) T.impRefl (subst4 (P a) ops.topF ops.topF ops.topF)
        M D hM (formSize_subst4_le _ _ _ _ M (hPM a hbb) htopM htopM htopM)
        (formDepth_subst4_le _ _ _ _ D (hPD a hbb) htopD htopD htopD)
      have hDL : T.impRefl.treeProofDepth ≤ tmplMaxDepth T := by dsimp only [tmplMaxDepth]; exact le_maxList (by simp)
      have hSL : T.impRefl.treeSymbolSize ≤ tmplMaxSym T := by dsimp only [tmplMaxSym]; exact le_maxList (by simp)
      have hFL : T.impRefl.treeMaxFormulaDepth ≤ tmplMaxFormDepth T := by
        dsimp only [tmplMaxFormDepth]; exact le_maxList (by simp)
      simp only [TreeFregeDeriv.treeProofDepth_castConcl, TreeFregeDeriv.treeSymbolSize_castConcl,
        TreeFregeDeriv.treeMaxFormulaDepth_castConcl]
      have hsm := Nat.mul_le_mul_right M hSL
      omega
    · simp only [TreeFregeDeriv.treeProofDepth_castConcl, TreeFregeDeriv.treeSymbolSize_castConcl,
        TreeFregeDeriv.treeMaxFormulaDepth_castConcl]
      have h1 := hStD a (by simp at hlen; omega)
      have h2 := hStS a (by simp at hlen; omega)
      have h3 := hStF a (by simp at hlen; omega)
      omega
  intro fuel
  induction fuel with
  | zero =>
      intro a b hab hbb hlen
      simpa only [Nat.zero_add, Nat.pow_zero, Nat.one_mul] using hbase a b hab hbb hlen
  | succ fuel ih =>
      intro a b hab hbb hlen
      have h2K : 2 ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
      unfold chainImpDivConq
      split_ifs with hsmall
      · have h0 := hbase a b hab hbb (by simp; omega)
        have hp1 : 1 ≤ tmplMaxLines T ^ (fuel + 1) := Nat.pow_pos (by omega)
        have hmul : S_st + 2 * (tmplMaxSym T * M) ≤
            tmplMaxLines T ^ (fuel + 1) * (S_st + 2 * (tmplMaxSym T * M)) :=
          Nat.le_mul_of_pos_left _ hp1
        refine ⟨by rw [Nat.add_mul, Nat.one_mul]; omega, Nat.le_trans h0.2.1 hmul, h0.2.2⟩
      · let m := a + (b - a) / 2
        have ham : a ≤ m := Nat.le_add_right _ _
        have hmb : m ≤ b := by dsimp only [m]; omega
        have hlenL : m - a ≤ 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_two]
          dsimp only [m]; omega
        have hlenR : b - m ≤ 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_two]
          dsimp only [m]; omega
        obtain ⟨ihLD, ihLS, ihLF⟩ := ih a (a + (b - a) / 2) ham (Nat.le_trans hmb hbb) hlenL
        obtain ⟨ihRD, ihRS, ihRF⟩ := ih (a + (b - a) / 2) b hmb hbb hlenR
        let τ := subst4 (P a) (P (a + (b - a) / 2)) (P b) ops.topF
        have hp1 : (ops.imp (.var 0) (.var 1)).subst τ = ops.imp (P a) (P (a + (b - a) / 2)) := by
          simp only [BasisOps.subst_imp]; exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl)
        have hp2 : (ops.imp (.var 1) (.var 2)).subst τ = ops.imp (P (a + (b - a) / 2)) (P b) := by
          simp only [BasisOps.subst_imp]; exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl)
        have hb := applyTmpl2_bounds T.syl τ
          ((chainImpDivConq T P step fuel a (a + (b - a) / 2) ham (Nat.le_trans hmb hbb) hlenL).castConcl hp1.symm)
          ((chainImpDivConq T P step fuel (a + (b - a) / 2) b hmb hbb hlenR).castConcl hp2.symm) M D hM
          (formSize_subst4_le _ _ _ _ M (hPM a (Nat.le_trans hab hbb))
            (hPM (a + (b - a) / 2) (Nat.le_trans hmb hbb)) (hPM b hbb) htopM)
          (formDepth_subst4_le _ _ _ _ D (hPD a (Nat.le_trans hab hbb))
            (hPD (a + (b - a) / 2) (Nat.le_trans hmb hbb)) (hPD b hbb) htopD)
        dsimp only [τ] at hb
        have hDL : T.syl.treeProofDepth ≤ tmplMaxDepth T := by dsimp only [tmplMaxDepth]; exact le_maxList (by simp)
        have hSL : T.syl.treeSymbolSize ≤ tmplMaxSym T := by dsimp only [tmplMaxSym]; exact le_maxList (by simp)
        have hLL : T.syl.treeLines ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
        have hFL : T.syl.treeMaxFormulaDepth ≤ tmplMaxFormDepth T := by
          dsimp only [tmplMaxFormDepth]; exact le_maxList (by simp)
        simp only [TreeFregeDeriv.treeProofDepth_castConcl, TreeFregeDeriv.treeSymbolSize_castConcl,
          TreeFregeDeriv.treeMaxFormulaDepth_castConcl] at hb ⊢
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.add_mul, Nat.one_mul]; omega
        · have hm1 := Nat.mul_le_mul_right M hSL
          have hmax : max
              (chainImpDivConq T P step fuel a (a + (b - a) / 2) ham (Nat.le_trans hmb hbb) hlenL).treeSymbolSize
              (chainImpDivConq T P step fuel (a + (b - a) / 2) b hmb hbb hlenR).treeSymbolSize + tmplMaxSym T * M ≤
              tmplMaxLines T ^ fuel * (S_st + 2 * (tmplMaxSym T * M)) := by omega
          have hm2 := Nat.mul_le_mul_right
            (max (chainImpDivConq T P step fuel a (a + (b - a) / 2) ham (Nat.le_trans hmb hbb) hlenL).treeSymbolSize
              (chainImpDivConq T P step fuel (a + (b - a) / 2) b hmb hbb hlenR).treeSymbolSize) hLL
          have h2A : 2 * (tmplMaxSym T * M) ≤ tmplMaxLines T * (tmplMaxSym T * M) :=
            Nat.mul_le_mul_right _ h2K
          have h2 := Nat.mul_le_mul_left (tmplMaxLines T) hmax
          rw [← Nat.mul_assoc, ← Nat.pow_succ'] at h2
          refine Nat.le_trans ?_ h2
          rw [Nat.mul_add]; omega
        · omega

/-- Slot formula extractor for a `DAGFregeDeriv`: returns line `i`'s formula if `i < d.lines.length`,
else `ops.topF`. -/
def dagSlotForm {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {φ : BasisForm B} (ops : BasisOps B) (d : DAGFregeDeriv B R Γ φ) (i : Nat) : BasisForm B :=
  if hi : i < d.lines.length then (d.lines[i]'hi).formula else ops.topF

/-- For every `n ≥ 1`, `2 ^ Nat.log2 n ≤ n`. -/
theorem two_pow_log2_le {n : Nat} (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n :=
  (Nat.le_log2 (by omega)).mp (Nat.le_refl _)

/-- For every `n ≥ 1`, `n < 2 ^ (Nat.log2 n + 1)`. -/
theorem lt_two_pow_log2_succ {n : Nat} (hn : 1 ≤ n) : n < 2 ^ (Nat.log2 n + 1) :=
  (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)

private theorem dagValid_hyp {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) {k j : Nat} (hk : k < d.lines.length)
    (hj : (d.lines[k]'hk).just = .hyp j) :
    (d.lines[k]'hk).formula ∈ Γ := by
  have hval := d.valid k hk
  dsimp only [DAGFregeLine.validAt] at hval
  rw [List.getElem?_eq_getElem hk] at hval
  dsimp only at hval
  rw [hj] at hval
  dsimp only at hval
  cases hget : Γ[j]? with
  | none => rw [hget] at hval; cases hval
  | some g =>
      rw [hget] at hval
      dsimp only at hval
      have heq : (d.lines[k]'hk).formula = g := of_decide_eq_true hval
      rw [heq]
      exact List.mem_of_getElem? hget

private theorem dagValid_rule {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) {k rIdx : Nat}
    {σ : Nat → BasisForm B} {premIdxs : List Nat} (hk : k < d.lines.length)
    (hj : (d.lines[k]'hk).just = .rule rIdx σ premIdxs) :
    ∃ hr : rIdx < R.length,
      let r := R[rIdx]'hr
      (d.lines[k]'hk).formula = r.concl.subst σ ∧
      premIdxs.length = r.prems.length ∧
      ∀ (j : Fin r.prems.length) (hjp : j.val < premIdxs.length),
        let p := premIdxs[j.val]'hjp
        p < k ∧ ∃ hp : p < d.lines.length, (d.lines[p]'hp).formula = (r.prems[j]).subst σ := by
  have hval := d.valid k hk
  dsimp only [DAGFregeLine.validAt] at hval
  rw [List.getElem?_eq_getElem hk] at hval
  dsimp only at hval
  rw [hj] at hval
  dsimp only at hval
  have hr : rIdx < R.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hval
    cases hval
  rw [List.getElem?_eq_getElem hr] at hval
  dsimp only at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  rcases hval with ⟨⟨⟨hconcl, hplen⟩, hall_lt⟩, hall_eq⟩
  refine ⟨hr, hconcl, hplen, fun j hj_lt => ?_⟩
  let r := R[rIdx]'hr
  let p := premIdxs[j.val]'hj_lt
  have hp_lt : p < k := of_decide_eq_true (List.all_eq_true.mp hall_lt p (List.getElem_mem hj_lt))
  have hp_len : p < d.lines.length := Nat.lt_trans hp_lt hk
  let z := premIdxs.zip r.prems
  have hjz : j.val < z.length := by simp only [z, r, List.length_zip, hplen, Nat.min_self]; exact j.isLt
  have hpair_mem : (p, r.prems[j]) ∈ z := by
    have hz : z[j.val]'hjz = (p, r.prems[j]) := List.getElem_zip
    exact hz ▸ List.getElem_mem hjz
  have hpair := List.all_eq_true.mp hall_eq (p, r.prems[j]) hpair_mem
  dsimp only at hpair
  rw [List.getElem?_eq_getElem hp_len] at hpair
  dsimp only at hpair
  exact ⟨hp_lt, hp_len, of_decide_eq_true hpair⟩

private theorem list_mem_le_sum : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => by cases h
  | y :: ys, x, h => by
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hys
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (list_mem_le_sum hys) (Nat.le_add_left _ _)

/-- Single DAG line `k` compiled into a tree derivation `maskTree h 0 k → dagSlotForm d k`. -/
def dagLineUnderMask {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) (hsound : ruleSetSound R)
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ)
    (h : Nat) (hh : d.lines.length ≤ 2 ^ h) (k : Nat) (hk : k < d.lines.length) :
    TreeFregeDeriv B R Γ (ops.imp (maskTree ops (dagSlotForm ops d) h 0 k) (dagSlotForm ops d k)) :=
  let P := maskTree ops (dagSlotForm ops d) h 0 k
  have hfk : dagSlotForm ops d k = (d.lines[k]'hk).formula := by simp [dagSlotForm, hk]
  match hj : (d.lines[k]'hk).just with
  | .hyp j =>
      have hmem : (d.lines[k]'hk).formula ∈ Γ := dagValid_hyp d hk hj
      let τ := subst4 P (d.lines[k]'hk).formula ops.topF ops.topF
      have hp : (BasisForm.var 1).subst τ = (d.lines[k]'hk).formula := BasisForm.ext rfl
      have hq : (ops.imp (.var 0) (.var 1)).subst τ = ops.imp P (dagSlotForm ops d k) := by
        rw [hfk, BasisOps.subst_imp]; exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl)
      (applyTmpl1 T.kLift τ ((TreeFregeDeriv.hyp hmem).castConcl hp.symm)).castConcl hq
  | .rule rIdx σ premIdxs =>
      have hr : rIdx < R.length := (dagValid_rule d hk hj).1
      let r := R[rIdx]'hr
      have hr_mem : r ∈ R := List.getElem_mem hr
      have hr_info : (d.lines[k]'hk).formula = r.concl.subst σ ∧
          premIdxs.length = r.prems.length ∧
          ∀ (j : Fin r.prems.length) (hjp : j.val < premIdxs.length),
            let p := premIdxs[j.val]'hjp
            p < k ∧ ∃ hp : p < d.lines.length, (d.lines[p]'hp).formula = (r.prems[j]).subst σ :=
        (dagValid_rule d hk hj).2
      let children : (j : Fin r.prems.length) →
          TreeFregeDeriv B R Γ (ops.imp P ((r.prems[j]).subst σ)) := fun j =>
        have hjp : j.val < premIdxs.length := by rw [hr_info.2.1]; exact j.isLt
        let p := premIdxs[j.val]'hjp
        have hp_spec := hr_info.2.2 j hjp
        have hp_slot : dagSlotForm ops d p = (r.prems[j]).subst σ := by
          obtain ⟨hp_len, hp_form⟩ := hp_spec.2
          simp only [p, r, dagSlotForm, hp_len, ↓reduceDIte, hp_form]
        (projMaskTree T Γ (dagSlotForm ops d) h 0 k p (Nat.zero_le p)
          (by simpa using Nat.lt_of_lt_of_le (Nat.lt_trans hp_spec.1 hk) hh) hp_spec.1).castConcl
          (by rw [hp_slot])
      (applyRuleUnderImp kk hsound hr_mem P σ children).castConcl (by rw [hfk, hr_info.1])

/-- **Balanced Divide-and-Conquer `DAG-Frege → Tree-Frege` Compiler (`dagToTreeDivConq`):**
Compiles any `DAGFregeDeriv B R Γ φ` (open or closed) into a `TreeFregeDeriv B R Γ φ` over the
exact same basis `B`, rule set `R`, hypotheses `Γ`, and conclusion `φ`, with `O(log L)` balanced
proof-tree height, `d.dagMaxDepth + O(log L)` formula depth, and polynomial symbol size. -/
def dagToTreeDivConq {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R)
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) :
    TreeFregeDeriv B R Γ φ :=
  let T := mkBalancedTemplates kk
  let L := d.lines.length
  let h := Nat.log2 L + 1
  have hL_lt : L < 2 ^ h := lt_two_pow_log2_succ d.dagLines_pos
  have hL_le : L ≤ 2 ^ h := Nat.le_of_lt hL_lt
  let f := dagSlotForm ops d
  let P := fun k => maskTree ops f h 0 k
  let dZero : TreeFregeDeriv B R Γ (P 0) :=
    (proveAllTopTree T Γ h).castConcl (maskTree_eq_allTopTree ops f h 0 0 (Nat.le_refl 0)).symm
  let step : (k : Nat) → k < L → TreeFregeDeriv B R Γ (ops.imp (P k) (P (k + 1))) := fun k hk =>
    stepMaskTree T f h k (Nat.lt_of_lt_of_le hk hL_le) (dagLineUnderMask T hsound d h hL_le k hk)
  let dChain : TreeFregeDeriv B R Γ (ops.imp (P 0) (P L)) :=
    chainImpDivConq T P step h 0 L (Nat.zero_le L) (Nat.le_refl L) (by simpa using hL_le)
  let dPL : TreeFregeDeriv B R Γ (P L) :=
    let τ := subst4 (P 0) (P L) ops.topF ops.topF
    have hmp1 : (ops.imp (.var 0) (.var 1)).subst τ = ops.imp (P 0) (P L) := by
      simp only [BasisOps.subst_imp]; exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl)
    (applyTmpl2 T.mp τ (dZero.castConcl (BasisForm.ext rfl))
      (dChain.castConcl hmp1.symm)).castConcl (BasisForm.ext rfl)
  let dProj : TreeFregeDeriv B R Γ (ops.imp (P L) φ) :=
    (projMaskTree T Γ f h 0 L d.outIdx (Nat.zero_le _)
      (by simpa using Nat.lt_of_lt_of_le d.out_lt hL_le) d.out_lt).castConcl (by
        have hfout : f d.outIdx = φ := by simp [f, dagSlotForm, d.out_lt, d.out_eq]
        rw [hfout])
  let τ := subst4 (P L) φ ops.topF ops.topF
  have hmp2 : (ops.imp (.var 0) (.var 1)).subst τ = ops.imp (P L) φ := by
    simp only [BasisOps.subst_imp]; exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl)
  (applyTmpl2 T.mp τ (dPL.castConcl (BasisForm.ext rfl))
    (dProj.castConcl hmp2.symm)).castConcl (BasisForm.ext rfl)

private theorem dagSlotForm_size_le {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (ops : BasisOps B) (d : DAGFregeDeriv B R Γ φ)
    (i : Nat) : (dagSlotForm ops d i).formSize ≤ d.dagSymbolSize + ops.maxOpSize := by
  dsimp only [dagSlotForm]
  split_ifs with hi
  · have hmem : (d.lines[i]'hi).formula.formSize ≤ d.dagSymbolSize :=
      list_mem_le_sum (List.mem_map.mpr ⟨d.lines[i]'hi, List.getElem_mem hi, rfl⟩)
    omega
  · have htop : ops.topF.formSize ≤ ops.maxOpSize := by dsimp only [BasisOps.maxOpSize]; omega
    omega

private theorem dagSlotForm_depth_le {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (ops : BasisOps B) (d : DAGFregeDeriv B R Γ φ)
    (i : Nat) : (dagSlotForm ops d i).formDepth ≤ d.dagMaxDepth + ops.topF.formDepth := by
  have hfold_ge : ∀ (l : List Nat) (acc : Nat), acc ≤ l.foldl max acc := by
    intro l
    induction l with
    | nil => intro acc; exact Nat.le_refl _
    | cons x xs ih => intro acc; exact Nat.le_trans (Nat.le_max_left acc x) (ih (max acc x))
  have hmem_fold : ∀ {l : List Nat} {x : Nat} (acc : Nat), x ∈ l → x ≤ l.foldl max acc := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons y ys ih =>
        intro x acc h
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp h with rfl | hys
        · exact Nat.le_trans (Nat.le_max_right acc x) (hfold_ge ys (max acc x))
        · exact ih (max acc y) hys
  dsimp only [dagSlotForm]
  split_ifs with hi
  · have hmem : (d.lines[i]'hi).formula.formDepth ≤ d.dagMaxDepth :=
      hmem_fold 0 (List.mem_map.mpr ⟨d.lines[i]'hi, List.getElem_mem hi, rfl⟩)
    omega
  · omega

private theorem list_sum_dagSlot_le {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (ops : BasisOps B) (d : DAGFregeDeriv B R Γ φ)
    (lo k len : Nat) :
    ((List.range len).map (fun j => if lo + j < k then (dagSlotForm ops d (lo + j)).formSize else 0)).sum ≤
      d.dagSymbolSize + len * ops.maxOpSize := by
  let slotRaw (idx : Nat) : Nat :=
    if h : idx < d.lines.length then (d.lines[idx]'h).formula.formSize else 0
  have h1 : ∀ (n m : Nat),
      ((List.range m).map (fun j => slotRaw (n + j))).sum ≤
        ((d.lines.drop n).map (fun l => l.formula.formSize)).sum := by
    intro n m
    induction m generalizing n with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        have hmap : List.map ((fun j => slotRaw (n + j)) ∘ Nat.succ) (List.range m) =
            List.map (fun j => slotRaw ((n + 1) + j)) (List.range m) := by
          apply List.map_congr_left; intro j _
          simp only [Function.comp_apply, show n + (j + 1) = (n + 1) + j by omega]
        rw [hmap]
        have ih' := ih (n + 1)
        by_cases hlt : n < d.lines.length
        · rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.sum_cons]
          have h0 : slotRaw (n + 0) = (d.lines[n]'hlt).formula.formSize := by
            simp [slotRaw, hlt]
          rw [h0]; omega
        · have h0 : slotRaw (n + 0) = 0 := by simp [slotRaw, hlt]
          have hdrop : d.lines.drop (n + 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [hdrop] at ih'
          simp at ih'
          omega
  have hdrop_le : ((d.lines.drop lo).map (fun l => l.formula.formSize)).sum ≤ d.dagSymbolSize := by
    have hsplit : d.lines = d.lines.take lo ++ d.lines.drop lo := (List.take_append_drop lo d.lines).symm
    have hsum : d.dagSymbolSize = ((d.lines.take lo).map (fun l => l.formula.formSize)).sum +
        ((d.lines.drop lo).map (fun l => l.formula.formSize)).sum := by
      dsimp only [DAGFregeDeriv.dagSymbolSize]
      conv_lhs => rw [hsplit]
      rw [List.map_append, List.sum_append]
    omega
  have hterm : ((List.range len).map (fun j => if lo + j < k then (dagSlotForm ops d (lo + j)).formSize else 0)).sum ≤
      ((List.range len).map (fun j => slotRaw (lo + j))).sum + len * ops.maxOpSize := by
    clear h1 hdrop_le
    induction len with
    | zero => simp
    | succ len ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, List.map_singleton, List.sum_singleton,
          Nat.add_mul, Nat.one_mul]
        have htop : ops.topF.formSize ≤ ops.maxOpSize := by dsimp only [BasisOps.maxOpSize]; omega
        have hpt : (if lo + len < k then (dagSlotForm ops d (lo + len)).formSize else 0) ≤
            slotRaw (lo + len) + ops.maxOpSize := by
          dsimp only [dagSlotForm, slotRaw]
          split_ifs <;> omega
        omega
  exact Nat.le_trans hterm (Nat.add_le_add_right (Nat.le_trans (h1 lo len) hdrop_le) _)

private theorem maskTree_dag_size_le {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (ops : BasisOps B) (d : DAGFregeDeriv B R Γ φ)
    {h h' lo k : Nat} (hh' : h' ≤ h) (hh : h = Nat.log2 d.lines.length + 1) :
    (maskTree ops (dagSlotForm ops d) h' lo k).formSize ≤
      ops.maxOpSize ^ h * (d.dagSymbolSize + 4 * d.lines.length * ops.maxOpSize) := by
  have h1op := one_le_maxOpSize_bb ops
  have hLpos : 1 ≤ d.lines.length := d.dagLines_pos
  have h2h : 2 ^ h ≤ 2 * d.lines.length := by
    subst hh
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (two_pow_log2_le hLpos)
  have h2h' : 2 ^ h' ≤ 2 * d.lines.length :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hh') h2h
  have htop : ops.topF.formSize ≤ ops.maxOpSize := by dsimp only [BasisOps.maxOpSize]; omega
  have hslot := slotSizeSum_le_aux ops (dagSlotForm ops d) h' lo k
  have hsum := list_sum_dagSlot_le ops d lo k (2 ^ h')
  have hslot' : slotSizeSum ops (dagSlotForm ops d) h' lo k ≤
      d.dagSymbolSize + 4 * d.lines.length * ops.maxOpSize := by
    have hm1 := Nat.mul_le_mul_right ops.maxOpSize h2h'
    have hm2 := Nat.mul_le_mul h2h' htop
    rw [show 4 * d.lines.length * ops.maxOpSize = 2 * d.lines.length * ops.maxOpSize +
      2 * d.lines.length * ops.maxOpSize by rw [← Nat.add_mul, ← Nat.add_mul]]
    omega
  exact Nat.le_trans (formSize_maskTree_le ops _ h' lo k)
    (Nat.mul_le_mul (Nat.pow_le_pow_right h1op hh') hslot')

/-- Logarithmic proof-depth multiplier for `dagToTreeDivConq`. -/
def dtDepthMul {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) : Nat :=
  3 * tmplMaxDepth (mkBalancedTemplates kk)

/-- Additive proof-depth constant for `dagToTreeDivConq`. -/
def dtDepthAdd {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) : Nat :=
  9 * tmplMaxDepth (mkBalancedTemplates kk) + maxRuleLiftDepth kk hsound +
    (mkBalancedTemplates kk).top.treeProofDepth

/-- Logarithmic formula-depth multiplier for `dagToTreeDivConq`. -/
def dtFormDepthMul {B : ConnectiveSig} (ops : BasisOps B) : Nat := ops.maxOpDepth

/-- Additive formula-depth constant for `dagToTreeDivConq`. -/
def dtFormDepthAdd {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) : Nat :=
  2 * tmplMaxFormDepth (mkBalancedTemplates kk) + maxRuleLiftFormDepth kk hsound +
    (mkBalancedTemplates kk).top.treeMaxFormulaDepth + 2 * ops.topF.formDepth + ops.maxOpDepth

/-- Leading constant in the polynomial symbol-size bound for `dagToTreeDivConq`. -/
def dtSymBaseC {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) : Nat :=
  let T := mkBalancedTemplates kk
  let eOp := Nat.log2 ops.maxOpSize + 1
  let eK := Nat.log2 (tmplMaxLines T) + 1
  let C_M := 2 ^ eOp * (4 * ops.maxOpSize + 1)
  let K_sym := max (tmplMaxSym T) (maxRuleLiftSym kk hsound)
  let K_lin := max (tmplMaxLines T) (maxRuleLiftLines kk hsound)
  9 * K_lin * tmplMaxLines T ^ 4 * 2 ^ (3 * eK) * (K_sym * C_M + T.top.treeSymbolSize + 1)

/-- Polynomial exponent in the symbol-size bound for `dagToTreeDivConq`. -/
def dtSymExp {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) : Nat :=
  let T := mkBalancedTemplates kk
  3 * (Nat.log2 (tmplMaxLines T) + 1) + (Nat.log2 ops.maxOpSize + 1) + 1

private theorem dt_final_pack (k4 k1 p1 b1 N e1 e2 : Nat) :
    (k4 * (p1 * N ^ e1)) * (9 * k1 * (b1 * N ^ e2)) =
      9 * k1 * k4 * p1 * b1 * N ^ (e1 + e2) := by
  rw [Nat.pow_add]; ac_rfl

private theorem dagLineUnderMask_bounds {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) (hsound : ruleSetSound R)
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ)
    (h : Nat) (hh : d.lines.length ≤ 2 ^ h) (M D : Nat) (hM1 : 1 ≤ M)
    (htopM : ops.topF.formSize ≤ M) (htopD : ops.topF.formDepth ≤ D)
    (hM_mask : ∀ h' lo k, h' ≤ h → (maskTree ops (dagSlotForm ops d) h' lo k).formSize ≤ M)
    (hD_mask : ∀ h' lo k, h' ≤ h → (maskTree ops (dagSlotForm ops d) h' lo k).formDepth ≤ D)
    (hfM : ∀ i, (dagSlotForm ops d i).formSize ≤ M)
    (hfD : ∀ i, (dagSlotForm ops d i).formDepth ≤ D)
    (k : Nat) (hk : k < d.lines.length) :
    let K_sym := max (tmplMaxSym T) (maxRuleLiftSym kk hsound)
    let K_lin := max (tmplMaxLines T) (maxRuleLiftLines kk hsound)
    let dl := dagLineUnderMask T hsound d h hh k hk
    dl.treeProofDepth ≤ (h + 1) * tmplMaxDepth T + maxRuleLiftDepth kk hsound ∧
    dl.treeSymbolSize ≤ K_lin * tmplMaxLines T ^ h * (2 * (K_sym * M)) + K_sym * M ∧
    dl.treeMaxFormulaDepth ≤ max (tmplMaxFormDepth T + D) (maxRuleLiftFormDepth kk hsound + D) := by
  intro K_sym K_lin
  have h2K : 2 ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
  have hKp : 1 ≤ tmplMaxLines T ^ h := Nat.pow_pos (by omega)
  have hS1t : 1 ≤ tmplMaxSym T := by dsimp only [tmplMaxSym]; exact le_maxList (by simp)
  dsimp only [dagLineUnderMask]
  split
  · rename_i j hj
    have hfMk : (d.lines[k]'hk).formula.formSize ≤ M := by
      have := hfM k; simp only [dagSlotForm, hk, ↓reduceDIte] at this; exact this
    have hfDk : (d.lines[k]'hk).formula.formDepth ≤ D := by
      have := hfD k; simp only [dagSlotForm, hk, ↓reduceDIte] at this; exact this
    let τ := subst4 (maskTree ops (dagSlotForm ops d) h 0 k) (d.lines[k]'hk).formula ops.topF ops.topF
    have hp : (BasisForm.var 1).subst τ = (d.lines[k]'hk).formula := BasisForm.ext rfl
    have hb := applyTmpl1_bounds T.kLift τ
      ((TreeFregeDeriv.hyp (dagValid_hyp d hk hj)).castConcl hp.symm) M D hM1
      (formSize_subst4_le _ _ _ _ M (hM_mask h 0 k (Nat.le_refl _)) hfMk htopM htopM)
      (formDepth_subst4_le _ _ _ _ D (hD_mask h 0 k (Nat.le_refl _)) hfDk htopD htopD)
    dsimp only [τ] at hb
    have hDL : T.kLift.treeProofDepth ≤ tmplMaxDepth T := by dsimp only [tmplMaxDepth]; exact le_maxList (by simp)
    have hSL : T.kLift.treeSymbolSize ≤ tmplMaxSym T := by dsimp only [tmplMaxSym]; exact le_maxList (by simp)
    have hLL : T.kLift.treeLines ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
    have hFL : T.kLift.treeMaxFormulaDepth ≤ tmplMaxFormDepth T := by
      dsimp only [tmplMaxFormDepth]; exact le_maxList (by simp)
    simp only [TreeFregeDeriv.treeProofDepth_castConcl, TreeFregeDeriv.treeSymbolSize_castConcl,
      TreeFregeDeriv.treeMaxFormulaDepth_castConcl, TreeFregeDeriv.treeProofDepth,
      TreeFregeDeriv.treeSymbolSize, TreeFregeDeriv.treeMaxFormulaDepth] at hb ⊢
    have hKS : tmplMaxSym T ≤ K_sym := Nat.le_max_left _ _
    have hKL : tmplMaxLines T ≤ K_lin := Nat.le_max_left _ _
    refine ⟨by rw [Nat.add_mul, Nat.one_mul]; omega, ?_, by omega⟩
    have hm1 : T.kLift.treeSymbolSize * M ≤ K_sym * M :=
      Nat.mul_le_mul_right M (Nat.le_trans hSL hKS)
    have hm2 : T.kLift.treeLines * (d.lines[k]'hk).formula.formSize ≤
        K_lin * tmplMaxLines T ^ h * (2 * (K_sym * M)) := by
      have ha : T.kLift.treeLines * (d.lines[k]'hk).formula.formSize ≤ K_lin * M :=
        Nat.mul_le_mul (Nat.le_trans hLL hKL) hfMk
      have hb1 : K_lin * M ≤ K_lin * (tmplMaxLines T ^ h * (2 * (K_sym * M))) := by
        refine Nat.mul_le_mul_left K_lin ?_
        have hKS1 : 1 ≤ K_sym := Nat.le_trans hS1t hKS
        have hMle : M ≤ 2 * (K_sym * M) := by
          rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_left M (by omega)
        exact Nat.le_trans hMle (Nat.le_mul_of_pos_left _ hKp)
      rw [← Nat.mul_assoc K_lin (tmplMaxLines T ^ h)] at hb1
      exact Nat.le_trans ha hb1
    omega
  · rename_i rIdx σ premIdxs hj
    obtain ⟨hr_lt, hconcl_eq, hplen_eq, hprems_spec⟩ := dagValid_rule d hk hj
    let r := R[rIdx]'hr_lt
    have hS_concl : (r.concl.subst σ).formSize ≤ M := by
      have := hfM k; simp only [dagSlotForm, hk, ↓reduceDIte] at this
      dsimp only [r]; rw [← hconcl_eq]; exact this
    have hD_concl : (r.concl.subst σ).formDepth ≤ D := by
      have := hfD k; simp only [dagSlotForm, hk, ↓reduceDIte] at this
      dsimp only [r]; rw [← hconcl_eq]; exact this
    have hS_prem : ∀ p ∈ r.prems, (p.subst σ).formSize ≤ M := by
      intro p hp
      obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem hp
      have hjlt' : j < (R[rIdx]'hr_lt).prems.length := hjlt
      have hjp : j < premIdxs.length := by omega
      obtain ⟨_, hp_len, hp_form⟩ := hprems_spec ⟨j, hjlt'⟩ hjp
      rw [Fin.getElem_fin] at hp_form
      have := hfM (premIdxs[j]'hjp)
      simp only [dagSlotForm, hp_len, ↓reduceDIte] at this
      dsimp only [r]; rw [← hp_form]; exact this
    have hD_prem : ∀ p ∈ r.prems, (p.subst σ).formDepth ≤ D := by
      intro p hp
      obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem hp
      have hjlt' : j < (R[rIdx]'hr_lt).prems.length := hjlt
      have hjp : j < premIdxs.length := by omega
      obtain ⟨_, hp_len, hp_form⟩ := hprems_spec ⟨j, hjlt'⟩ hjp
      rw [Fin.getElem_fin] at hp_form
      have := hfD (premIdxs[j]'hjp)
      simp only [dagSlotForm, hp_len, ↓reduceDIte] at this
      dsimp only [r]; rw [← hp_form]; exact this
    let children : (j : Fin r.prems.length) →
        TreeFregeDeriv B R Γ (ops.imp (maskTree ops (dagSlotForm ops d) h 0 k) ((r.prems[j]).subst σ)) :=
      fun j =>
        have hjp : j.val < premIdxs.length := by rw [hplen_eq]; exact j.isLt
        let p := premIdxs[j.val]'hjp
        have hp_spec := hprems_spec j hjp
        have hp_slot : dagSlotForm ops d p = (r.prems[j]).subst σ := by
          obtain ⟨hp_len, hp_form⟩ := hp_spec.2
          simp only [p, r, dagSlotForm, hp_len, ↓reduceDIte, hp_form]
        (projMaskTree T Γ (dagSlotForm ops d) h 0 k p (Nat.zero_le p)
          (by simpa using Nat.lt_of_lt_of_le (Nat.lt_trans hp_spec.1 hk) hh) hp_spec.1).castConcl
          (by rw [hp_slot])
    have hch_b := fun (j : Fin r.prems.length) =>
      have hjp : j.val < premIdxs.length := by rw [hplen_eq]; exact j.isLt
      have hp_spec := hprems_spec j hjp
      projMaskTree_bounds T Γ (dagSlotForm ops d) M D hM1 htopM htopD h 0 k (premIdxs[j.val]'hjp)
        (Nat.zero_le _) (by simpa using Nat.lt_of_lt_of_le (Nat.lt_trans hp_spec.1 hk) hh) hp_spec.1
        (fun h' lo' hh' => hM_mask h' lo' k hh')
        (fun h' lo' hh' => hD_mask h' lo' k hh') (hfM _) (hfD _)
    have ha := applyRuleUnderImp_bounds kk hsound (List.getElem_mem hr_lt)
      (maskTree ops (dagSlotForm ops d) h 0 k) σ children
      M ((h + 1) * tmplMaxDepth T) (tmplMaxLines T ^ h * (2 * (tmplMaxSym T * M)))
      (tmplMaxFormDepth T + D) D
      hS_concl hS_prem hD_concl hD_prem
      (fun j => by dsimp only [children]; simp only [TreeFregeDeriv.treeProofDepth_castConcl]; exact (hch_b j).1)
      (fun j => by
        dsimp only [children]; simp only [TreeFregeDeriv.treeSymbolSize_castConcl]
        have := (hch_b j).2.1; omega)
      (fun j => by dsimp only [children]; simp only [TreeFregeDeriv.treeMaxFormulaDepth_castConcl]; exact (hch_b j).2.2)
    simp only [TreeFregeDeriv.treeProofDepth_castConcl, TreeFregeDeriv.treeSymbolSize_castConcl,
      TreeFregeDeriv.treeMaxFormulaDepth_castConcl] at ha ⊢
    have hmaxM : max (maskTree ops (dagSlotForm ops d) h 0 k).formSize (max M ops.topF.formSize) = M := by
      have := hM_mask h 0 k (Nat.le_refl _); omega
    have hmaxD : max (maskTree ops (dagSlotForm ops d) h 0 k).formDepth (max D ops.topF.formDepth) = D := by
      have := hD_mask h 0 k (Nat.le_refl _); omega
    rw [hmaxM, hmaxD] at ha
    have h1 : maxRuleLiftSym kk hsound * M ≤ K_sym * M :=
      Nat.mul_le_mul_right M (Nat.le_max_right _ _)
    have h2 : maxRuleLiftLines kk hsound * (tmplMaxLines T ^ h * (2 * (tmplMaxSym T * M))) ≤
        K_lin * tmplMaxLines T ^ h * (2 * (K_sym * M)) := by
      rw [Nat.mul_assoc K_lin]
      exact Nat.mul_le_mul (Nat.le_max_right _ _)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right M (Nat.le_max_left _ _))))
    exact ⟨Nat.le_trans ha.1 (by omega), Nat.le_trans ha.2.1 (by omega), Nat.le_trans ha.2.2 (by omega)⟩

private theorem stepMaskTree_bounds {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) {Γ : List (BasisForm B)}
    (f : Nat → BasisForm B) (h k : Nat) (hk : k < 2 ^ h)
    (d_step : TreeFregeDeriv B R Γ (ops.imp (maskTree ops f h 0 k) (f k)))
    (M D : Nat) (hM1 : 1 ≤ M)
    (htopM : ops.topF.formSize ≤ M) (htopD : ops.topF.formDepth ≤ D)
    (hM_mask : ∀ h' lo k', h' ≤ h → (maskTree ops f h' lo k').formSize ≤ M)
    (hD_mask : ∀ h' lo k', h' ≤ h → (maskTree ops f h' lo k').formDepth ≤ D)
    (hfMk : (f k).formSize ≤ M) (hfDk : (f k).formDepth ≤ D) :
    let ds := stepMaskTree T f h k hk d_step
    ds.treeProofDepth ≤ (h + 2) * tmplMaxDepth T + d_step.treeProofDepth ∧
    ds.treeSymbolSize ≤ tmplMaxLines T ^ (h + 2) * (d_step.treeSymbolSize + tmplMaxSym T * M) ∧
    ds.treeMaxFormulaDepth ≤ max (tmplMaxFormDepth T + D) d_step.treeMaxFormulaDepth := by
  have h2K : 2 ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
  have hK1 : 1 ≤ tmplMaxLines T := by omega
  let P := fun i => maskTree ops f h 0 i
  have haux := stepMaskTreeAux_bounds T f (P k) k d_step
    M D hM1 (hM_mask h 0 k (Nat.le_refl _)) (hD_mask h 0 k (Nat.le_refl _))
    hfMk hfDk htopM htopD h 0 (Nat.zero_le k) (by simpa using hk)
    (fun h' lo' k' hh' _ => hM_mask h' lo' k' hh')
    (fun h' lo' k' hh' _ => hD_mask h' lo' k' hh')
  let τc := subst4 (P k) (P (k + 1)) ops.topF ops.topF
  have hpc : (ops.imp (.var 0) (ops.imp (.var 0) (.var 1))).subst τc =
      ops.imp (P k) (ops.imp (P k) (P (k + 1))) := by
    simp only [BasisOps.subst_imp]
    exact congrArg₂ ops.imp (BasisForm.ext rfl) (congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl))
  have hct := applyTmpl1_bounds T.contract τc
    ((stepMaskTreeAux T f (P k) k d_step h 0 (Nat.zero_le k) (by simpa using hk)).castConcl hpc.symm)
    M D hM1 (formSize_subst4_le _ _ _ _ M (hM_mask h 0 k (Nat.le_refl _))
      (hM_mask h 0 (k + 1) (Nat.le_refl _)) htopM htopM)
    (formDepth_subst4_le _ _ _ _ D (hD_mask h 0 k (Nat.le_refl _))
      (hD_mask h 0 (k + 1) (Nat.le_refl _)) htopD htopD)
  have hDL : T.contract.treeProofDepth ≤ tmplMaxDepth T := by dsimp only [tmplMaxDepth]; exact le_maxList (by simp)
  have hSL : T.contract.treeSymbolSize ≤ tmplMaxSym T := by dsimp only [tmplMaxSym]; exact le_maxList (by simp)
  have hLL : T.contract.treeLines ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
  have hFL : T.contract.treeMaxFormulaDepth ≤ tmplMaxFormDepth T := by
    dsimp only [tmplMaxFormDepth]; exact le_maxList (by simp)
  have hqc : (ops.imp (.var 0) (.var 1)).subst τc = ops.imp (P k) (P (k + 1)) := by
    simp only [BasisOps.subst_imp]; exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl)
  have hst_eq : stepMaskTree T f h k hk d_step =
      (applyTmpl1 T.contract τc
        ((stepMaskTreeAux T f (P k) k d_step h 0 (Nat.zero_le k)
          (by simpa using hk)).castConcl hpc.symm)).castConcl hqc := rfl
  rw [hst_eq]
  simp only [TreeFregeDeriv.treeProofDepth_castConcl, TreeFregeDeriv.treeSymbolSize_castConcl,
    TreeFregeDeriv.treeMaxFormulaDepth_castConcl] at hct ⊢
  refine ⟨?_, ?_, by omega⟩
  · simp only [Nat.add_mul, Nat.one_mul] at haux ⊢
    omega
  · have hsm : T.contract.treeSymbolSize * M ≤ tmplMaxSym T * M := Nat.mul_le_mul_right M hSL
    have hlm : T.contract.treeLines * (stepMaskTreeAux T f (P k) k d_step h 0 (Nat.zero_le k)
        (by simpa using hk)).treeSymbolSize ≤
        tmplMaxLines T * (stepMaskTreeAux T f (P k) k d_step h 0 (Nat.zero_le k)
        (by simpa using hk)).treeSymbolSize :=
      Nat.mul_le_mul_right _ hLL
    have h2 := Nat.mul_le_mul_left (tmplMaxLines T) haux.2.1
    rw [← Nat.mul_assoc, ← Nat.pow_succ'] at h2
    refine Nat.le_trans ?_ h2
    rw [Nat.mul_add]
    have : tmplMaxSym T * M ≤ tmplMaxLines T * (tmplMaxSym T * M) :=
      Nat.le_mul_of_pos_left _ hK1
    omega

/-- **Main Quantitative Bounds for `dagToTreeDivConq` (Bonet–Buss IPL 1994 / Krajíček JSL 1994):**
For any `d : DAGFregeDeriv B R Γ φ` over arbitrary complete `(B, R, ops)`:
1. **Balanced `O(log L)` Proof-Tree Depth:**
   `treeProofDepth ≤ C_d * Nat.log2 d.dagLines + D_d`.
2. **`d.dagMaxDepth + O(log L)` Formula Depth:**
   `treeMaxFormulaDepth ≤ d.dagMaxDepth + C_f * Nat.log2 d.dagLines + D_f`.
3. **Polynomial Symbol Size:**
   `treeSymbolSize ≤ C_s * (d.dagSymbolSize + 1) ^ E_s`. -/
theorem dagToTreeDivConq_bounds {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R)
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) :
    let t := dagToTreeDivConq kk hsound d
    t.treeProofDepth ≤ dtDepthMul kk * Nat.log2 d.dagLines + dtDepthAdd kk hsound ∧
    t.treeMaxFormulaDepth ≤ d.dagMaxDepth + dtFormDepthMul ops * Nat.log2 d.dagLines +
      dtFormDepthAdd kk hsound ∧
    t.treeSymbolSize ≤ dtSymBaseC kk hsound * (d.dagSymbolSize + 1) ^ dtSymExp kk := by
  let T := mkBalancedTemplates kk
  let L := d.lines.length
  let S := d.dagSymbolSize
  let h := Nat.log2 L + 1
  have hL_pos : 1 ≤ L := d.dagLines_pos
  have hL_le_S : L ≤ S := d.dagLines_le_dagSymbolSize
  have hS1 : 1 ≤ S + 1 := Nat.succ_pos S
  have hL_lt : L < 2 ^ h := lt_two_pow_log2_succ hL_pos
  have hL_le : L ≤ 2 ^ h := Nat.le_of_lt hL_lt
  have h1op := one_le_maxOpSize_bb ops
  let f := dagSlotForm ops d
  let P := fun k => maskTree ops f h 0 k
  let M := ops.maxOpSize ^ h * (S + 4 * L * ops.maxOpSize)
  let D := d.dagMaxDepth + ops.topF.formDepth + h * ops.maxOpDepth
  have hM_mask : ∀ h' lo k, h' ≤ h → (maskTree ops f h' lo k).formSize ≤ M :=
    fun h' lo k hh' => maskTree_dag_size_le ops d hh' rfl
  have hD_mask : ∀ h' lo k, h' ≤ h → (maskTree ops f h' lo k).formDepth ≤ D :=
    fun h' lo k hh' => Nat.le_trans
      (formDepth_maskTree_le ops f (d.dagMaxDepth + ops.topF.formDepth) (by omega)
        (dagSlotForm_depth_le ops d) h' lo k)
      (Nat.add_le_add_left (Nat.mul_le_mul_right ops.maxOpDepth hh') _)
  have hM1 : 1 ≤ M := by
    have hp1 : 1 ≤ ops.maxOpSize ^ h := Nat.pow_pos h1op
    have h2 : 1 ≤ S + 4 * L * ops.maxOpSize := by omega
    exact Nat.mul_pos hp1 h2
  have htopM : ops.topF.formSize ≤ M := by
    have h1 := hM_mask 0 0 0 (Nat.zero_le h)
    simpa [maskTree] using h1
  have htopD : ops.topF.formDepth ≤ D := by dsimp only [D]; omega
  have hfM : ∀ i, (f i).formSize ≤ M := fun i => by
    have h1 := dagSlotForm_size_le ops d i
    have h2 : S + ops.maxOpSize ≤ S + 4 * L * ops.maxOpSize := by
      have hm1 : ops.maxOpSize ≤ L * ops.maxOpSize := Nat.le_mul_of_pos_left _ hL_pos
      have hm2 : L * ops.maxOpSize ≤ 4 * L * ops.maxOpSize :=
        Nat.mul_le_mul_right ops.maxOpSize (by omega)
      omega
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_mul_of_pos_left _ (Nat.pow_pos h1op)))
  have hfD : ∀ i, (f i).formDepth ≤ D := fun i =>
    Nat.le_trans (dagSlotForm_depth_le ops d i) (Nat.le_add_right _ _)
  have h2K : 2 ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
  have hK1 : 1 ≤ tmplMaxLines T := by omega
  have hKp : 1 ≤ tmplMaxLines T ^ h := Nat.pow_pos hK1
  have hZero := proveAllTopTree_bounds T Γ M D hM1 h
    (fun h' hh' => by rw [← maskTree_eq_allTopTree ops f h' 0 0 (Nat.le_refl 0)]; exact hM_mask h' 0 0 hh')
    (fun h' hh' => by rw [← maskTree_eq_allTopTree ops f h' 0 0 (Nat.le_refl 0)]; exact hD_mask h' 0 0 hh')
  let K_sym := max (tmplMaxSym T) (maxRuleLiftSym kk hsound)
  let K_lin := max (tmplMaxLines T) (maxRuleLiftLines kk hsound)
  have hStep_b : ∀ (k : Nat) (hk : k < L),
      let ds := stepMaskTree T f h k (Nat.lt_of_lt_of_le hk hL_le) (dagLineUnderMask T hsound d h hL_le k hk)
      ds.treeProofDepth ≤ (2 * h + 3) * tmplMaxDepth T + maxRuleLiftDepth kk hsound ∧
      ds.treeSymbolSize ≤ tmplMaxLines T ^ (h + 2) *
        (K_lin * tmplMaxLines T ^ h * (2 * (K_sym * M)) + 3 * (K_sym * M)) ∧
      ds.treeMaxFormulaDepth ≤ max (tmplMaxFormDepth T + D) (maxRuleLiftFormDepth kk hsound + D) := by
    intro k hk
    obtain ⟨hLD, hLS, hLF⟩ := dagLineUnderMask_bounds T hsound d h hL_le M D hM1 htopM htopD
      hM_mask hD_mask hfM hfD k hk
    obtain ⟨hSD, hSS, hSF⟩ := stepMaskTree_bounds T f h k (Nat.lt_of_lt_of_le hk hL_le)
      (dagLineUnderMask T hsound d h hL_le k hk) M D hM1 htopM htopD hM_mask hD_mask (hfM k) (hfD k)
    have hKS : tmplMaxSym T * M ≤ K_sym * M := Nat.mul_le_mul_right M (Nat.le_max_left _ _)
    refine ⟨?_, ?_, by clear * - hSF hLF; omega⟩
    · have h2h : 2 * h * tmplMaxDepth T = 2 * (h * tmplMaxDepth T) := Nat.mul_assoc 2 h _
      have : (2 * h + 3) * tmplMaxDepth T = (h + 2) * tmplMaxDepth T + (h + 1) * tmplMaxDepth T := by
        simp only [Nat.add_mul, Nat.one_mul]; clear * - h2h; omega
      clear * - hSD hLD this; omega
    · change (dagLineUnderMask T hsound d h hL_le k hk).treeSymbolSize ≤
          K_lin * tmplMaxLines T ^ h * (2 * (K_sym * M)) + K_sym * M at hLS
      exact Nat.le_trans hSS (Nat.mul_le_mul_left _ (by clear * - hLS hKS; omega))
  let D_st := (2 * h + 3) * tmplMaxDepth T + maxRuleLiftDepth kk hsound
  let S_st := tmplMaxLines T ^ (h + 2) *
    (K_lin * tmplMaxLines T ^ h * (2 * (K_sym * M)) + 3 * (K_sym * M))
  let F_st := max (tmplMaxFormDepth T + D) (maxRuleLiftFormDepth kk hsound + D)
  let stepFn : (k : Nat) → k < L → TreeFregeDeriv B R Γ (ops.imp (P k) (P (k + 1))) := fun k hk =>
    stepMaskTree T f h k (Nat.lt_of_lt_of_le hk hL_le) (dagLineUnderMask T hsound d h hL_le k hk)
  let dZero : TreeFregeDeriv B R Γ (P 0) :=
    (proveAllTopTree T Γ h).castConcl (maskTree_eq_allTopTree ops f h 0 0 (Nat.le_refl 0)).symm
  let dChain : TreeFregeDeriv B R Γ (ops.imp (P 0) (P L)) :=
    chainImpDivConq T P stepFn h 0 L (Nat.zero_le L) (Nat.le_refl L) (by simpa using hL_le)
  have hChain := chainImpDivConq_bounds T P stepFn
    M D D_st S_st F_st hM1 htopM htopD
    (fun k _ => hM_mask h 0 k (Nat.le_refl _))
    (fun k _ => hD_mask h 0 k (Nat.le_refl _))
    (fun k hk => (hStep_b k hk).1)
    (fun k hk => (hStep_b k hk).2.1)
    (fun k hk => (hStep_b k hk).2.2)
    h 0 L (Nat.zero_le L) (Nat.le_refl L) (by simpa using hL_le)
  have hProj := projMaskTree_bounds T Γ f M D hM1 htopM htopD h 0 L d.outIdx (Nat.zero_le _)
    (by simpa using Nat.lt_of_lt_of_le d.out_lt hL_le) d.out_lt
    (fun h' lo' hh' => hM_mask h' lo' L hh')
    (fun h' lo' hh' => hD_mask h' lo' L hh') (hfM d.outIdx) (hfD d.outIdx)
  let τ1 := subst4 (P 0) (P L) ops.topF ops.topF
  have hmp1_0 : P 0 = (BasisForm.var 0).subst τ1 := BasisForm.ext rfl
  have hmp1_1 : (BasisForm.var 1).subst τ1 = P L := BasisForm.ext rfl
  have hmp1_eq : (ops.imp (.var 0) (.var 1)).subst τ1 = ops.imp (P 0) (P L) := by
    simp only [BasisOps.subst_imp]; exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl)
  let dPL : TreeFregeDeriv B R Γ (P L) :=
    (applyTmpl2 T.mp τ1 (dZero.castConcl hmp1_0) (dChain.castConcl hmp1_eq.symm)).castConcl hmp1_1
  have hMP1 := applyTmpl2_bounds T.mp τ1
    (dZero.castConcl hmp1_0) (dChain.castConcl hmp1_eq.symm)
    M D hM1 (formSize_subst4_le _ _ _ _ M (hM_mask h 0 0 (Nat.le_refl _))
      (hM_mask h 0 L (Nat.le_refl _)) htopM htopM)
    (formDepth_subst4_le _ _ _ _ D (hD_mask h 0 0 (Nat.le_refl _))
      (hD_mask h 0 L (Nat.le_refl _)) htopD htopD)
  have hφM : φ.formSize ≤ M := by
    have := hfM d.outIdx; simp only [f, dagSlotForm, d.out_lt, ↓reduceDIte, d.out_eq] at this; exact this
  have hφD : φ.formDepth ≤ D := by
    have := hfD d.outIdx; simp only [f, dagSlotForm, d.out_lt, ↓reduceDIte, d.out_eq] at this; exact this
  let dProj : TreeFregeDeriv B R Γ (ops.imp (P L) φ) :=
    (projMaskTree T Γ f h 0 L d.outIdx (Nat.zero_le _)
      (by simpa using Nat.lt_of_lt_of_le d.out_lt hL_le) d.out_lt).castConcl (by
        have hfout : f d.outIdx = φ := by simp [f, dagSlotForm, d.out_lt, d.out_eq]
        rw [hfout])
  let τ2 := subst4 (P L) φ ops.topF ops.topF
  have hmp2_0 : P L = (BasisForm.var 0).subst τ2 := BasisForm.ext rfl
  have hmp2_1 : (BasisForm.var 1).subst τ2 = φ := BasisForm.ext rfl
  have hmp2_eq : (ops.imp (.var 0) (.var 1)).subst τ2 = ops.imp (P L) φ := by
    simp only [BasisOps.subst_imp]; exact congrArg₂ ops.imp (BasisForm.ext rfl) (BasisForm.ext rfl)
  have hMP2 := applyTmpl2_bounds T.mp τ2
    (dPL.castConcl hmp2_0) (dProj.castConcl hmp2_eq.symm)
    M D hM1 (formSize_subst4_le _ _ _ _ M (hM_mask h 0 L (Nat.le_refl _)) hφM htopM htopM)
    (formDepth_subst4_le _ _ _ _ D (hD_mask h 0 L (Nat.le_refl _)) hφD htopD htopD)
  have hDL : T.mp.treeProofDepth ≤ tmplMaxDepth T := by dsimp only [tmplMaxDepth]; exact le_maxList (by simp)
  have hSL : T.mp.treeSymbolSize ≤ tmplMaxSym T := by dsimp only [tmplMaxSym]; exact le_maxList (by simp)
  have hLL : T.mp.treeLines ≤ tmplMaxLines T := by dsimp only [tmplMaxLines]; exact le_maxList (by simp)
  have hFL : T.mp.treeMaxFormulaDepth ≤ tmplMaxFormDepth T := by
    dsimp only [tmplMaxFormDepth]; exact le_maxList (by simp)
  have hd_eq : dagToTreeDivConq kk hsound d =
      (applyTmpl2 T.mp τ2 (dPL.castConcl hmp2_0) (dProj.castConcl hmp2_eq.symm)).castConcl hmp2_1 := rfl
  rw [hd_eq]
  have hMP1D : dPL.treeProofDepth ≤
      T.mp.treeProofDepth + max (proveAllTopTree T Γ h).treeProofDepth dChain.treeProofDepth := by
    have h1 := hMP1.1; simp only [TreeFregeDeriv.treeProofDepth_castConcl] at h1
    rw [show dPL.treeProofDepth =
      (applyTmpl2 T.mp τ1 (dZero.castConcl hmp1_0) (dChain.castConcl hmp1_eq.symm)).treeProofDepth
      from TreeFregeDeriv.treeProofDepth_castConcl _ _]
    rw [show dZero.treeProofDepth = (proveAllTopTree T Γ h).treeProofDepth
      from TreeFregeDeriv.treeProofDepth_castConcl _ _] at h1
    exact h1
  have hMP1S : dPL.treeSymbolSize ≤ T.mp.treeSymbolSize * M + T.mp.treeLines *
      max (proveAllTopTree T Γ h).treeSymbolSize dChain.treeSymbolSize := by
    have h1 := hMP1.2.1; simp only [TreeFregeDeriv.treeSymbolSize_castConcl] at h1
    rw [show dPL.treeSymbolSize =
      (applyTmpl2 T.mp τ1 (dZero.castConcl hmp1_0) (dChain.castConcl hmp1_eq.symm)).treeSymbolSize
      from TreeFregeDeriv.treeSymbolSize_castConcl _ _]
    rw [show dZero.treeSymbolSize = (proveAllTopTree T Γ h).treeSymbolSize
      from TreeFregeDeriv.treeSymbolSize_castConcl _ _] at h1
    exact h1
  have hMP1F : dPL.treeMaxFormulaDepth ≤ max (T.mp.treeMaxFormulaDepth + D)
      (max (proveAllTopTree T Γ h).treeMaxFormulaDepth dChain.treeMaxFormulaDepth) := by
    have h1 := hMP1.2.2; simp only [TreeFregeDeriv.treeMaxFormulaDepth_castConcl] at h1
    rw [show dPL.treeMaxFormulaDepth =
      (applyTmpl2 T.mp τ1 (dZero.castConcl hmp1_0) (dChain.castConcl hmp1_eq.symm)).treeMaxFormulaDepth
      from TreeFregeDeriv.treeMaxFormulaDepth_castConcl _ _]
    rw [show dZero.treeMaxFormulaDepth = (proveAllTopTree T Γ h).treeMaxFormulaDepth
      from TreeFregeDeriv.treeMaxFormulaDepth_castConcl _ _] at h1
    exact h1
  have hMP2D : (applyTmpl2 T.mp τ2 (dPL.castConcl hmp2_0) (dProj.castConcl hmp2_eq.symm)).treeProofDepth ≤
      T.mp.treeProofDepth + max dPL.treeProofDepth dProj.treeProofDepth := by
    have h1 := hMP2.1; simp only [TreeFregeDeriv.treeProofDepth_castConcl] at h1; exact h1
  have hMP2S : (applyTmpl2 T.mp τ2 (dPL.castConcl hmp2_0) (dProj.castConcl hmp2_eq.symm)).treeSymbolSize ≤
      T.mp.treeSymbolSize * M + T.mp.treeLines * max dPL.treeSymbolSize dProj.treeSymbolSize := by
    have h1 := hMP2.2.1; simp only [TreeFregeDeriv.treeSymbolSize_castConcl] at h1; exact h1
  have hMP2F : (applyTmpl2 T.mp τ2 (dPL.castConcl hmp2_0) (dProj.castConcl hmp2_eq.symm)).treeMaxFormulaDepth ≤
      max (T.mp.treeMaxFormulaDepth + D) (max dPL.treeMaxFormulaDepth dProj.treeMaxFormulaDepth) := by
    have h1 := hMP2.2.2; simp only [TreeFregeDeriv.treeMaxFormulaDepth_castConcl] at h1; exact h1
  have hdProjD : dProj.treeProofDepth ≤ (h + 1) * tmplMaxDepth T := by
    rw [show dProj.treeProofDepth = _ from TreeFregeDeriv.treeProofDepth_castConcl _ _]; exact hProj.1
  have hdProjS_raw : dProj.treeSymbolSize + tmplMaxSym T * M ≤ tmplMaxLines T ^ h * (2 * (tmplMaxSym T * M)) := by
    rw [show dProj.treeSymbolSize = _ from TreeFregeDeriv.treeSymbolSize_castConcl _ _]; exact hProj.2.1
  have hdProjF : dProj.treeMaxFormulaDepth ≤ tmplMaxFormDepth T + D := by
    rw [show dProj.treeMaxFormulaDepth = _ from TreeFregeDeriv.treeMaxFormulaDepth_castConcl _ _]; exact hProj.2.2
  simp only [TreeFregeDeriv.treeProofDepth_castConcl, TreeFregeDeriv.treeSymbolSize_castConcl,
    TreeFregeDeriv.treeMaxFormulaDepth_castConcl]
  refine ⟨?_, ?_, ?_⟩
  · have h3m : 3 * tmplMaxDepth T * Nat.log2 L = 3 * (Nat.log2 L * tmplMaxDepth T) := by ac_rfl
    have h2m : 2 * h * tmplMaxDepth T = 2 * (Nat.log2 L * tmplMaxDepth T) + 2 * tmplMaxDepth T := by
      dsimp only [h]
      rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    have h3h : (h + 1) * tmplMaxDepth T + D_st =
        3 * tmplMaxDepth T * Nat.log2 L + 7 * tmplMaxDepth T + maxRuleLiftDepth kk hsound := by
      dsimp only [D_st]
      have h1 : (h + 1) * tmplMaxDepth T = Nat.log2 L * tmplMaxDepth T + 2 * tmplMaxDepth T := by
        dsimp only [h]; simp only [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (2 * h + 3) * tmplMaxDepth T = 2 * h * tmplMaxDepth T + 3 * tmplMaxDepth T := by
        rw [Nat.add_mul]
      clear * - h3m h2m h1 h2; omega
    have hz1 : T.top.treeProofDepth + h * tmplMaxDepth T ≤
        3 * tmplMaxDepth T * Nat.log2 L + 7 * tmplMaxDepth T + maxRuleLiftDepth kk hsound +
          T.top.treeProofDepth := by
      have h1 : h * tmplMaxDepth T = Nat.log2 L * tmplMaxDepth T + tmplMaxDepth T := by
        dsimp only [h]; rw [Nat.add_mul, Nat.one_mul]
      clear * - h3m h1; omega
    have hpr1 : (h + 1) * tmplMaxDepth T ≤ 3 * tmplMaxDepth T * Nat.log2 L + 7 * tmplMaxDepth T := by
      have h1 : (h + 1) * tmplMaxDepth T = Nat.log2 L * tmplMaxDepth T + 2 * tmplMaxDepth T := by
        dsimp only [h]; simp only [Nat.add_mul, Nat.one_mul]; omega
      clear * - h3m h1; omega
    have hT_D : dtDepthMul kk = 3 * tmplMaxDepth T := rfl
    have hT_A : dtDepthAdd kk hsound =
        9 * tmplMaxDepth T + maxRuleLiftDepth kk hsound + T.top.treeProofDepth := rfl
    have hL_eq : d.dagLines = L := rfl
    rw [hT_D, hT_A, hL_eq]
    have hChD : dChain.treeProofDepth ≤ (h + 1) * tmplMaxDepth T + D_st := hChain.1
    have hZD : (proveAllTopTree T Γ h).treeProofDepth ≤ T.top.treeProofDepth + h * tmplMaxDepth T := hZero.1
    clear * - hMP2D hMP1D hChD hZD hdProjD hDL h3h hz1 hpr1
    omega
  · have hChF : dChain.treeMaxFormulaDepth ≤ max (tmplMaxFormDepth T + D) F_st := hChain.2.2
    have hZF : (proveAllTopTree T Γ h).treeMaxFormulaDepth ≤
        max T.top.treeMaxFormulaDepth (tmplMaxFormDepth T + D) := hZero.2.2
    have hD_eq : D = d.dagMaxDepth + ops.topF.formDepth + ops.maxOpDepth * Nat.log2 L + ops.maxOpDepth := by
      dsimp only [D, h]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (Nat.log2 L)]; omega
    have hT_FM : dtFormDepthMul ops = ops.maxOpDepth := rfl
    have hT_FA : dtFormDepthAdd kk hsound =
        2 * tmplMaxFormDepth T + maxRuleLiftFormDepth kk hsound +
          T.top.treeMaxFormulaDepth + 2 * ops.topF.formDepth + ops.maxOpDepth := rfl
    have hL_eq : d.dagLines = L := rfl
    rw [hT_FM, hT_FA, hL_eq]
    dsimp only [F_st] at hChF
    clear * - hMP2F hMP1F hChF hZF hdProjF hFL hD_eq
    omega
  · -- Polynomial symbol size bound via `pow_log2_poly`
    have hM_poly : M ≤ 2 ^ (Nat.log2 ops.maxOpSize + 1) * (4 * ops.maxOpSize + 1) *
        (S + 1) ^ ((Nat.log2 ops.maxOpSize + 1) + 1) := by
      have hpow := pow_log2_poly ops.maxOpSize 1 1 (S + 1) hS1
      have hlog : Nat.log2 L ≤ Nat.log2 (S + 1) := nat_log2_mono (by omega)
      have h1 : ops.maxOpSize ^ h ≤
          2 ^ (Nat.log2 ops.maxOpSize + 1) * (S + 1) ^ (Nat.log2 ops.maxOpSize + 1) := by
        have hle : h ≤ 1 * Nat.log2 (S + 1) + 1 := by dsimp only [h]; omega
        simpa only [Nat.one_mul] using Nat.le_trans (Nat.pow_le_pow_right h1op hle) hpow
      have h2 : S + 4 * L * ops.maxOpSize ≤ (4 * ops.maxOpSize + 1) * (S + 1) := by
        have hm := Nat.mul_le_mul_right ops.maxOpSize (Nat.mul_le_mul_left 4 (show L ≤ S + 1 by omega))
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (4 * ops.maxOpSize)]
        have : 4 * (S + 1) * ops.maxOpSize = (S + 1) * (4 * ops.maxOpSize) := by ac_rfl
        omega
      have hm := Nat.mul_le_mul h1 h2
      refine Nat.le_trans hm (le_of_eq ?_)
      rw [Nat.pow_succ (S + 1) (Nat.log2 ops.maxOpSize + 1)]; ac_rfl
    have hKh_poly : tmplMaxLines T ^ h ≤
        2 ^ (Nat.log2 (tmplMaxLines T) + 1) * (S + 1) ^ (Nat.log2 (tmplMaxLines T) + 1) := by
      have hpow := pow_log2_poly (tmplMaxLines T) 1 1 (S + 1) hS1
      have hle : h ≤ 1 * Nat.log2 (S + 1) + 1 := by
        have := nat_log2_mono (show L ≤ S + 1 by omega); dsimp only [h]; omega
      simpa only [Nat.one_mul] using Nat.le_trans (Nat.pow_le_pow_right hK1 hle) hpow
    have hKh3_poly : tmplMaxLines T ^ (3 * h) ≤
        2 ^ (3 * (Nat.log2 (tmplMaxLines T) + 1)) * (S + 1) ^ (3 * (Nat.log2 (tmplMaxLines T) + 1)) := by
      have h3 := Nat.pow_le_pow_left hKh_poly 3
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h3
      have he1 : h * 3 = 3 * h := Nat.mul_comm h 3
      have he2 : (Nat.log2 (tmplMaxLines T) + 1) * 3 = 3 * (Nat.log2 (tmplMaxLines T) + 1) :=
        Nat.mul_comm _ 3
      rw [he1, he2] at h3
      exact h3
    let B0 := K_sym * M + T.top.treeSymbolSize + 1
    have hKS_le : tmplMaxSym T * M ≤ K_sym * M := Nat.mul_le_mul_right M (Nat.le_max_left _ _)
    have hZero_sz : (proveAllTopTree T Γ h).treeSymbolSize ≤ tmplMaxLines T ^ h * B0 := by
      have h1 := hZero.2.1
      have h2 : T.top.treeSymbolSize + tmplMaxSym T * M ≤ B0 := by dsimp only [B0]; omega
      have := Nat.mul_le_mul_left (tmplMaxLines T ^ h) h2
      omega
    have hSt_le : S_st ≤ tmplMaxLines T ^ (2 * h + 2) * (5 * K_lin * B0) := by
      have hKL1 : 1 ≤ K_lin := Nat.le_trans hK1 (Nat.le_max_left _ _)
      have h1 : K_lin * tmplMaxLines T ^ h * (2 * (K_sym * M)) + 3 * (K_sym * M) ≤
          tmplMaxLines T ^ h * (5 * K_lin * B0) := by
        have ha : K_lin * tmplMaxLines T ^ h * (2 * (K_sym * M)) ≤
            tmplMaxLines T ^ h * (2 * K_lin * B0) := by
          have hb : K_sym * M ≤ B0 := by dsimp only [B0]; omega
          have hm := Nat.mul_le_mul_left (2 * (K_lin * tmplMaxLines T ^ h)) hb
          have heq1 : 2 * (K_lin * tmplMaxLines T ^ h) * (K_sym * M) =
              K_lin * tmplMaxLines T ^ h * (2 * (K_sym * M)) := by ac_rfl
          have heq2 : 2 * (K_lin * tmplMaxLines T ^ h) * B0 =
              tmplMaxLines T ^ h * (2 * K_lin * B0) := by ac_rfl
          rw [heq1, heq2] at hm; exact hm
        have hb : 3 * (K_sym * M) ≤ tmplMaxLines T ^ h * (3 * K_lin * B0) := by
          have h1' : K_sym * M ≤ K_lin * B0 :=
            Nat.le_trans (by dsimp only [B0]; omega) (Nat.le_mul_of_pos_left B0 hKL1)
          have h2' := Nat.mul_le_mul_left 3 h1'
          rw [← Nat.mul_assoc 3 K_lin] at h2'
          exact Nat.le_trans h2' (Nat.le_mul_of_pos_left _ hKp)
        have hsum : tmplMaxLines T ^ h * (2 * K_lin * B0) + tmplMaxLines T ^ h * (3 * K_lin * B0) =
            tmplMaxLines T ^ h * (5 * K_lin * B0) := by
          rw [← Nat.mul_add, ← Nat.add_mul, ← Nat.add_mul]
        omega
      have hmul := Nat.mul_le_mul_left (tmplMaxLines T ^ (h + 2)) h1
      rw [← Nat.mul_assoc (tmplMaxLines T ^ (h + 2)), ← Nat.pow_add, show h + 2 + h = 2 * h + 2 by omega] at hmul
      exact hmul
    have hChain_sz : dChain.treeSymbolSize ≤ tmplMaxLines T ^ (3 * h + 2) * (7 * K_lin * B0) := by
      have hKL1 : 1 ≤ K_lin := Nat.le_trans hK1 (Nat.le_max_left _ _)
      have h2B : 2 * (tmplMaxSym T * M) ≤ tmplMaxLines T ^ (2 * h + 2) * (2 * K_lin * B0) := by
        have ha : tmplMaxSym T * M ≤ K_lin * B0 :=
          Nat.le_trans (by dsimp only [B0]; omega) (Nat.le_mul_of_pos_left B0 hKL1)
        have hb := Nat.mul_le_mul_left 2 ha
        rw [← Nat.mul_assoc 2 K_lin] at hb
        exact Nat.le_trans hb (Nat.le_mul_of_pos_left _ (Nat.pow_pos hK1))
      have hsum : S_st + 2 * (tmplMaxSym T * M) ≤ tmplMaxLines T ^ (2 * h + 2) * (7 * K_lin * B0) := by
        have heq : tmplMaxLines T ^ (2 * h + 2) * (5 * K_lin * B0) +
            tmplMaxLines T ^ (2 * h + 2) * (2 * K_lin * B0) =
            tmplMaxLines T ^ (2 * h + 2) * (7 * K_lin * B0) := by
          rw [← Nat.mul_add, ← Nat.add_mul, ← Nat.add_mul]
        omega
      have hm := Nat.mul_le_mul_left (tmplMaxLines T ^ h) hsum
      rw [← Nat.mul_assoc (tmplMaxLines T ^ h), ← Nat.pow_add, show h + (2 * h + 2) = 3 * h + 2 by omega] at hm
      have hChS : dChain.treeSymbolSize + tmplMaxSym T * M ≤
          tmplMaxLines T ^ h * (S_st + 2 * (tmplMaxSym T * M)) := hChain.2.1
      omega
    have hKL1 : 1 ≤ K_lin := Nat.le_trans hK1 (Nat.le_max_left _ _)
    have hPowMono : tmplMaxLines T ^ h ≤ tmplMaxLines T ^ (3 * h + 2) :=
      Nat.pow_le_pow_right hK1 (by omega)
    have hMP1_sz : dPL.treeSymbolSize ≤ tmplMaxLines T ^ (3 * h + 3) * (8 * K_lin * B0) := by
      have hZ' : (proveAllTopTree T Γ h).treeSymbolSize ≤
          tmplMaxLines T ^ (3 * h + 2) * (7 * K_lin * B0) := by
        have ha : B0 ≤ 7 * K_lin * B0 := Nat.le_mul_of_pos_left B0 (by omega)
        exact Nat.le_trans hZero_sz (Nat.mul_le_mul hPowMono ha)
      have hmax : max (proveAllTopTree T Γ h).treeSymbolSize dChain.treeSymbolSize ≤
          tmplMaxLines T ^ (3 * h + 2) * (7 * K_lin * B0) := by omega
      have h1 : T.mp.treeSymbolSize * M ≤ tmplMaxLines T ^ (3 * h + 3) * (K_lin * B0) := by
        have ha : T.mp.treeSymbolSize * M ≤ K_lin * B0 :=
          Nat.le_trans (Nat.mul_le_mul_right M hSL)
            (Nat.le_trans (by dsimp only [B0]; omega) (Nat.le_mul_of_pos_left B0 hKL1))
        exact Nat.le_trans ha (Nat.le_mul_of_pos_left _ (Nat.pow_pos hK1))
      have h2 : T.mp.treeLines * max (proveAllTopTree T Γ h).treeSymbolSize dChain.treeSymbolSize ≤
          tmplMaxLines T ^ (3 * h + 3) * (7 * K_lin * B0) := by
        have hm := Nat.mul_le_mul hLL hmax
        rw [← Nat.mul_assoc (tmplMaxLines T), ← Nat.pow_succ'] at hm
        exact hm
      have heq : tmplMaxLines T ^ (3 * h + 3) * (K_lin * B0) +
          tmplMaxLines T ^ (3 * h + 3) * (7 * K_lin * B0) =
          tmplMaxLines T ^ (3 * h + 3) * (8 * K_lin * B0) := by
        rw [← Nat.mul_add]
        have : K_lin * B0 + 7 * K_lin * B0 = 8 * K_lin * B0 := by
          have : K_lin * B0 = 1 * K_lin * B0 := by simp
          conv_lhs => rw [this]
          rw [← Nat.add_mul, ← Nat.add_mul]
        rw [this]
      omega
    have hProj_sz : dProj.treeSymbolSize ≤ tmplMaxLines T ^ (3 * h + 3) * (8 * K_lin * B0) := by
      have hp := Nat.pow_le_pow_right hK1 (show h ≤ 3 * h + 3 by omega)
      have hb : 2 * (tmplMaxSym T * M) ≤ 8 * K_lin * B0 := by
        have : tmplMaxSym T * M ≤ K_lin * B0 :=
          Nat.le_trans (by dsimp only [B0]; omega) (Nat.le_mul_of_pos_left B0 hKL1)
        have h8 : 8 * (K_lin * B0) = 8 * K_lin * B0 := (Nat.mul_assoc 8 K_lin B0).symm
        omega
      exact Nat.le_trans (show dProj.treeSymbolSize ≤ tmplMaxLines T ^ h * (2 * (tmplMaxSym T * M)) by omega)
        (Nat.mul_le_mul hp hb)
    have hTot : (applyTmpl2 T.mp τ2 (dPL.castConcl hmp2_0) (dProj.castConcl hmp2_eq.symm)).treeSymbolSize ≤
        tmplMaxLines T ^ (3 * h + 4) * (9 * K_lin * B0) := by
      have hmax : max dPL.treeSymbolSize dProj.treeSymbolSize ≤
          tmplMaxLines T ^ (3 * h + 3) * (8 * K_lin * B0) := by omega
      have h1 : T.mp.treeSymbolSize * M ≤ tmplMaxLines T ^ (3 * h + 4) * (K_lin * B0) := by
        have ha : T.mp.treeSymbolSize * M ≤ K_lin * B0 :=
          Nat.le_trans (Nat.mul_le_mul_right M hSL)
            (Nat.le_trans (by dsimp only [B0]; omega) (Nat.le_mul_of_pos_left B0 hKL1))
        exact Nat.le_trans ha (Nat.le_mul_of_pos_left _ (Nat.pow_pos hK1))
      have h2 : T.mp.treeLines * max dPL.treeSymbolSize dProj.treeSymbolSize ≤
          tmplMaxLines T ^ (3 * h + 4) * (8 * K_lin * B0) := by
        have hm := Nat.mul_le_mul hLL hmax
        rw [← Nat.mul_assoc (tmplMaxLines T), ← Nat.pow_succ'] at hm
        exact hm
      have heq : tmplMaxLines T ^ (3 * h + 4) * (K_lin * B0) +
          tmplMaxLines T ^ (3 * h + 4) * (8 * K_lin * B0) =
          tmplMaxLines T ^ (3 * h + 4) * (9 * K_lin * B0) := by
        rw [← Nat.mul_add]
        have : K_lin * B0 + 8 * K_lin * B0 = 9 * K_lin * B0 := by
          have : K_lin * B0 = 1 * K_lin * B0 := by simp
          conv_lhs => rw [this]
          rw [← Nat.add_mul, ← Nat.add_mul]
        rw [this]
      omega
    -- Pack `tmplMaxLines T ^ (3 * h + 4) * (9 * K_lin * B0)` into `dtSymBaseC * (S + 1) ^ dtSymExp`
    have hB0_poly : B0 ≤ (K_sym * (2 ^ (Nat.log2 ops.maxOpSize + 1) * (4 * ops.maxOpSize + 1)) +
        T.top.treeSymbolSize + 1) * (S + 1) ^ ((Nat.log2 ops.maxOpSize + 1) + 1) := by
      have hp1 : 1 ≤ (S + 1) ^ ((Nat.log2 ops.maxOpSize + 1) + 1) := Nat.pow_pos hS1
      have hkm := Nat.mul_le_mul_left K_sym hM_poly
      rw [← Nat.mul_assoc K_sym (2 ^ (Nat.log2 ops.maxOpSize + 1) * (4 * ops.maxOpSize + 1))] at hkm
      have ht1 : T.top.treeSymbolSize + 1 ≤
          (T.top.treeSymbolSize + 1) * (S + 1) ^ ((Nat.log2 ops.maxOpSize + 1) + 1) :=
        Nat.le_mul_of_pos_right _ hp1
      have hadd := Nat.add_le_add hkm ht1
      rw [← Nat.add_mul, ← Nat.add_assoc] at hadd
      dsimp only [B0]
      rwa [Nat.add_assoc]
    have hK4_le : tmplMaxLines T ^ (3 * h + 4) ≤ tmplMaxLines T ^ 4 *
        (2 ^ (3 * (Nat.log2 (tmplMaxLines T) + 1)) *
          (S + 1) ^ (3 * (Nat.log2 (tmplMaxLines T) + 1))) := by
      rw [Nat.pow_add, Nat.mul_comm]
      exact Nat.mul_le_mul_left (tmplMaxLines T ^ 4) hKh3_poly
    have hLhs := Nat.mul_le_mul hK4_le (Nat.mul_le_mul_left (9 * K_lin) hB0_poly)
    have hPack := dt_final_pack (tmplMaxLines T ^ 4) K_lin
      (2 ^ (3 * (Nat.log2 (tmplMaxLines T) + 1)))
      (K_sym * (2 ^ (Nat.log2 ops.maxOpSize + 1) * (4 * ops.maxOpSize + 1)) + T.top.treeSymbolSize + 1)
      (S + 1) (3 * (Nat.log2 (tmplMaxLines T) + 1)) ((Nat.log2 ops.maxOpSize + 1) + 1)
    have hExpEq : 3 * (Nat.log2 (tmplMaxLines T) + 1) + ((Nat.log2 ops.maxOpSize + 1) + 1) =
        dtSymExp kk := (Nat.add_assoc (3 * (Nat.log2 (tmplMaxLines T) + 1)) (Nat.log2 ops.maxOpSize + 1) 1).symm
    have hBaseEq : 9 * K_lin * tmplMaxLines T ^ 4 * 2 ^ (3 * (Nat.log2 (tmplMaxLines T) + 1)) *
        (K_sym * (2 ^ (Nat.log2 ops.maxOpSize + 1) * (4 * ops.maxOpSize + 1)) + T.top.treeSymbolSize + 1) =
        dtSymBaseC kk hsound := rfl
    rw [hExpEq, hBaseEq] at hPack
    exact Nat.le_trans hTot (Nat.le_trans hLhs (le_of_eq hPack))

end DAGToBalancedTree

end PNP.BalancedTreeFregeDivConq
