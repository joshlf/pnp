/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GeneralFregeSystemsAndBasesCore
import PNP.BasisFormulaBalancing
import PNP.ReckhowBasisIndependenceTheorem
import PNP.BalancedTreeFregeDivConq

/-!
# Bonet–Buss & Krajíček Tree-Frege Balancing and Deduction-Rule Elimination over Arbitrary Bases

Formalizes the constructive polynomial-size proof-structure robustness theorems of
Bonet & Buss (*J. Symbolic Logic* 58(2):688–709, 1993; *Inf. Process. Lett.* 49(3):151–156, 1994)
and Krajíček (*J. Symbolic Logic* 59(1):73–86, 1994) parameterized over **arbitrary** functionally
complete finite Boolean bases `B` and **arbitrary** sound implicationally complete Frege rule sets
`R`:

1. **Tree-Frege vs. DAG-Frege Equivalence & Simultaneous `O(log S)` Proof/Formula Depth:**
   - Packages tree-like Frege over `(B, R, ops)` as `treeFregeCNFSystem` and proves
     `treeFrege_p_equiv_dagFrege : CNFPEquiv (treeFregeCNFSystem sys ops) (fregeCNFSystem sys ops)`.
   - Composes Spira-balanced logarithmic-depth binary Frege (`logDepthFrege_p_simulates_frege`)
     with depth-preserving basis compilation (`compileBProofDepth`) and divide-and-conquer
     balancing (`dagToTreeDivConq`) to obtain closed `TreeFregeProof`s of
     `spiraBasisTranslate ops φ` with simultaneously `O(log S)` proof-tree height, `O(log S)`
     formula depth, and polynomial symbol size (`dagToBalancedLogDepthTree_exists`).
2. **Fitch-Style Nested Deduction Frege (`DeductionFregeDeriv`) & Soundness:**
   - Formalizes nested hypothetical-box Frege derivations with unrestricted lexical reiteration
     from any enclosing box, proves choice-free soundness (`deductionFrege_sound`), and embeds
     `DAGFregeDeriv` with zero box-nesting depth (`dagToDeduction`).
3. **Single-Pass `O(L · (Nat.log2 k + 1))` Deduction Elimination Compiler (`deductionToDAG`):**
   - Represents every active assumption stack `st` (`|st| ≤ k`) as a fixed-height `h = Nat.log2 k + 1`
     balanced prefix conjunction tree `stackTree ops d.lines h st`, compiling every `.hyp`,
     `.assume`, `.rule`, and `.discharge` line in a single forward pass in `O(Nat.log2 k + 1)` DAG
     lines per step (`≤ O(L · (Nat.log2 k + 1)) ≤ O(L · (k + 1)) ≤ O(L^2)` total lines and
     polynomial symbol size).
   - Packages Deduction Frege as `deductionFregeCNFSystem` and proves `deductionFrege_p_equiv_frege`
     and the 3-way equivalence `tree_dag_deduction_frege_p_equiv` (`TreeFrege ≡_p DAGFrege ≡_p
     DeductionFrege`).
-/

namespace PNP.BonetBussTreeFregeAndDeduction

open PNP.GeneralFregeRobustness
open PNP.GeneralFregeRobustness.DAGFregeDeriv (DAGState TreeToDAGRes TreeToDAGListRes linesSymbolSize)
open PNP.BasisFormulaBalancing
open PNP.ReckhowBasisIndependence
open PNP.BalancedTreeFregeDivConq
open PNP.PigeonholeTreeResolution
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.FregeTreeAndDepth (BForm FregeAxiom)
open PNP.SpiraFormulaBalancing (spiraBalance bSize_spiraBalance_le bDepth_spiraBalance_le)
open PNP.FregeTreeAndLogDepth (logDepthFrege_p_simulates_frege)

/-! ## Section 1: Depth-Tracked Tree Grafting, `Tree-Frege ≡_p DAG-Frege`, and `O(log S)` Tree-Frege -/

section TreeFregeAndLogDepth

/-- Premise-locator witness showing every formula in `Γ₀` already appears in `st : DAGState B R Γ`. -/
abbrev PosMap {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    (st : DAGState B R Γ) (Γ₀ : List (BasisForm B)) :=
  (ψ : BasisForm B) → ψ ∈ Γ₀ →
    { p : Nat // p < st.lines.length ∧ (st.lines[p]?).map (fun l => l.formula) = some ψ }

/-- Lift a `PosMap` along any append-only extension of `DAGState`. -/
def liftPosMap {B : ConnectiveSig} {R : List (FregeRule B)} {Γ Γ₀ : List (BasisForm B)}
    {s₁ s₂ : DAGState B R Γ} (hlen : s₁.lines.length ≤ s₂.lines.length)
    (hext : ∀ i < s₁.lines.length, s₂.lines[i]? = s₁.lines[i]?)
    (pos : PosMap s₁ Γ₀) : PosMap s₂ Γ₀ := fun ψ hψ =>
  let r := pos ψ hψ
  ⟨r.val, Nat.lt_of_lt_of_le r.property.1 hlen, by rw [hext _ r.property.1]; exact r.property.2⟩

/-- Thread `step` sequentially over `n` target formulas while lifting `pos : PosMap s Γ₀`. -/
def graftChainChildren {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ Γ₀ : List (BasisForm B)} :
    (n : Nat) → (φs : Fin n → BasisForm B) →
    (step : (i : Fin n) → (s : DAGState B R Γ) → PosMap s Γ₀ → TreeToDAGRes s (φs i)) →
    (init : DAGState B R Γ) → PosMap init Γ₀ → TreeToDAGListRes init (List.ofFn φs)
  | 0, _, _, init, _ =>
      { state := init
        outIdxs := []
        rel := .nil
        len_ge := Nat.le_refl _
        sym_ge := Nat.le_refl _
        ext := fun _ _ => rfl
        addedLines := 0
        addedSym := 0
        len_eq := rfl
        sym_eq := rfl }
  | n + 1, φs, step, init, pos =>
      let r0 := step 0 init pos
      let pos' := liftPosMap r0.len_ge r0.ext pos
      let rest := graftChainChildren n (fun j => φs j.succ)
        (fun j s p => step j.succ s p) r0.state pos'
      have hr0_rel : r0.outIdx < rest.state.lines.length ∧
          (rest.state.lines[r0.outIdx]?).map (fun l => l.formula) = some (φs 0) :=
        ⟨Nat.lt_of_lt_of_le r0.out_lt rest.len_ge, by rw [rest.ext _ r0.out_lt]; exact r0.out_eq⟩
      { state := rest.state
        outIdxs := r0.outIdx :: rest.outIdxs
        rel := by rw [List.ofFn_succ]; exact .cons hr0_rel rest.rel
        len_ge := Nat.le_trans r0.len_ge rest.len_ge
        sym_ge := Nat.le_trans r0.sym_ge rest.sym_ge
        ext := fun i hi => by
          rw [rest.ext i (Nat.lt_of_lt_of_le hi r0.len_ge)]
          exact r0.ext i hi
        addedLines := r0.addedLines + rest.addedLines
        addedSym := r0.addedSym + rest.addedSym
        len_eq := by rw [rest.len_eq, r0.len_eq, Nat.add_assoc]
        sym_eq := by rw [rest.sym_eq, r0.sym_eq, Nat.add_assoc] }

private theorem graftChainChildren_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ Γ₀ : List (BasisForm B)} :
    ∀ (n : Nat) (φs : Fin n → BasisForm B) (ls ss : Fin n → Nat) (D : Nat)
      (step : (i : Fin n) → (s : DAGState B R Γ) → PosMap s Γ₀ → TreeToDAGRes s (φs i)),
      (∀ i s p, (step i s p).addedLines ≤ ls i ∧ (step i s p).addedSym ≤ ss i ∧
        ∀ l ∈ (step i s p).state.lines, l ∈ s.lines ∨ l.formula.formDepth ≤ D) →
      ∀ (init : DAGState B R Γ) (pos : PosMap init Γ₀),
      let res := graftChainChildren n φs step init pos
      res.addedLines ≤ finSum n ls ∧
      res.addedSym ≤ finSum n ss ∧
      (∀ l ∈ res.state.lines, l ∈ init.lines ∨ l.formula.formDepth ≤ D)
  | 0, _, _, _, _, _, _, _, _ => ⟨Nat.le_refl _, Nat.le_refl _, fun _ hl => Or.inl hl⟩
  | n + 1, φs, ls, ss, D, step, hspec, init, pos => by
      have h0 := hspec 0 init pos
      have ih := graftChainChildren_bounds n (fun j => φs j.succ) (fun j => ls j.succ)
        (fun j => ss j.succ) D (fun j s p => step j.succ s p) (fun j s p => hspec j.succ s p)
        (step 0 init pos).state (liftPosMap (step 0 init pos).len_ge (step 0 init pos).ext pos)
      refine ⟨?_, ?_, ?_⟩
      · simp only [graftChainChildren, finSum]; exact Nat.add_le_add h0.1 ih.1
      · simp only [graftChainChildren, finSum]; exact Nat.add_le_add h0.2.1 ih.2.1
      · intro l hl
        rcases ih.2.2 l hl with hmid | hd
        · exact h0.2.2 l hmid
        · exact Or.inr hd

/-- Graft a `TreeFregeDeriv B R Γ₀ φ` directly onto a `DAGState B R Γ` whose lines already contain
every premise in `Γ₀`, adding `0` lines for `.hyp` leaves and preserving formula-depth bounds. -/
def graftTreeOnto {B : ConnectiveSig} {R : List (FregeRule B)} {Γ Γ₀ : List (BasisForm B)} :
    {φ : BasisForm B} → (t : TreeFregeDeriv B R Γ₀ φ) →
    (init : DAGState B R Γ) → PosMap init Γ₀ → TreeToDAGRes init φ
  | ψ, .hyp hmem, init, pos =>
      let r := pos ψ hmem
      { state := init
        outIdx := r.val
        out_lt := r.property.1
        out_eq := r.property.2
        len_ge := Nat.le_refl _
        sym_ge := Nat.le_refl _
        ext := fun _ _ => rfl
        addedLines := 0
        addedSym := 0
        len_eq := rfl
        sym_eq := rfl }
  | _, @TreeFregeDeriv.rule _ _ _ r hr σ children, init, pos =>
      let rIdx := DAGFregeDeriv.findIndexMem r R hr
      let chRes := graftChainChildren r.prems.length
        (fun i => r.prems[i].subst σ)
        (fun i s p => graftTreeOnto (children i) s p) init pos
      have hofFn : List.ofFn (fun i : Fin r.prems.length => r.prems[i].subst σ) =
          r.prems.map (BasisForm.subst σ) := by
        apply List.ext_getElem (by simp)
        intro k hk1 hk2; simp
      have hrel : List.Forall₂ (fun p ψ =>
          p < chRes.state.lines.length ∧
          (chRes.state.lines[p]?).map (fun l => l.formula) = some (ψ.subst σ))
          chRes.outIdxs r.prems := by
        have h1 : List.Forall₂ (fun p ψ =>
            p < chRes.state.lines.length ∧
            (chRes.state.lines[p]?).map (fun l => l.formula) = some ψ)
            chRes.outIdxs (r.prems.map (BasisForm.subst σ)) := by
          simpa only [hofFn] using chRes.rel
        exact DAGFregeDeriv.forall₂_map_right
          (fun p ψ => p < chRes.state.lines.length ∧
            (chRes.state.lines[p]?).map (fun l => l.formula) = some ψ)
          (BasisForm.subst σ) h1
      have hchecks := DAGFregeDeriv.forall₂_rel_imp_zip_all σ hrel
      let line : DAGFregeLine B :=
        { formula := r.concl.subst σ
          just := .rule rIdx.val σ chRes.outIdxs }
      have hnew : DAGFregeLine.validAt R Γ (chRes.state.lines ++ [line])
          chRes.state.lines.length = true := by
        dsimp only [DAGFregeLine.validAt]
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem?_cons_zero, rIdx.property,
          Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, line, hchecks.1, true_and]
        refine ⟨fun p hp => hchecks.2.1 p hp, ?_⟩
        intro ⟨p, prem⟩ hzip
        have hpk : p < chRes.state.lines.length := hchecks.2.1 p (List.of_mem_zip hzip).1
        rw [List.getElem?_append_left hpk]
        exact List.all_eq_true.mp hchecks.2.2 (p, prem) hzip
      let st' := chRes.state.pushLine line hnew
      { state := st'
        outIdx := chRes.state.lines.length
        out_lt := by simp [st', DAGState.pushLine]
        out_eq := by simp [st', DAGState.pushLine, line]
        len_ge := Nat.le_trans chRes.len_ge (by simp [st', DAGState.pushLine])
        sym_ge := Nat.le_trans chRes.sym_ge
          (by simp [st', DAGState.pushLine, DAGFregeDeriv.linesSymbolSize_append_singleton])
        ext := fun i hi => by
          simp only [st', DAGState.pushLine]
          rw [List.getElem?_append_left (Nat.lt_of_lt_of_le hi chRes.len_ge)]
          exact chRes.ext i hi
        addedLines := chRes.addedLines + 1
        addedSym := chRes.addedSym + (r.concl.subst σ).formSize
        len_eq := by simp [st', DAGState.pushLine, chRes.len_eq, Nat.add_assoc]
        sym_eq := by
          simp [st', DAGState.pushLine, DAGFregeDeriv.linesSymbolSize_append_singleton, line,
            chRes.sym_eq, Nat.add_assoc] }

/-- Exact line-count, symbol-size, and formula-depth bounds for `graftTreeOnto`. -/
theorem graftTreeOnto_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ Γ₀ : List (BasisForm B)} :
    ∀ {φ : BasisForm B} (t : TreeFregeDeriv B R Γ₀ φ)
      (init : DAGState B R Γ) (pos : PosMap init Γ₀),
      let res := graftTreeOnto t init pos
      res.addedLines ≤ t.treeLines ∧
      res.addedSym ≤ t.treeSymbolSize ∧
      (∀ l ∈ res.state.lines, l ∈ init.lines ∨ l.formula.formDepth ≤ t.treeMaxFormulaDepth)
  | _, .hyp _, _, _ => ⟨Nat.zero_le _, Nat.zero_le _, fun _ hl => Or.inl hl⟩
  | _, @TreeFregeDeriv.rule _ _ _ r hr σ children, init, pos => by
      have ih := graftChainChildren_bounds r.prems.length
        (fun i => r.prems[i].subst σ)
        (fun i => (children i).treeLines)
        (fun i => (children i).treeSymbolSize)
        (finMax r.prems.length (fun i => (children i).treeMaxFormulaDepth))
        (fun i s p => graftTreeOnto (children i) s p)
        (fun i s p =>
          let h := graftTreeOnto_bounds (children i) s p
          ⟨h.1, h.2.1, fun l hl => by
            rcases h.2.2 l hl with hs | hd
            · exact Or.inl hs
            · exact Or.inr (Nat.le_trans hd
                (le_finMax r.prems.length (fun j => (children j).treeMaxFormulaDepth) i))⟩)
        init pos
      refine ⟨?_, ?_, ?_⟩
      · simp only [graftTreeOnto, TreeFregeDeriv.treeLines]; omega
      · simp only [graftTreeOnto, TreeFregeDeriv.treeSymbolSize]; omega
      · intro l hl
        simp only [graftTreeOnto, DAGState.pushLine, List.mem_append, List.mem_singleton] at hl
        rcases hl with hch | rfl
        · rcases ih.2.2 l hch with hinit | hd
          · exact Or.inl hinit
          · exact Or.inr (Nat.le_trans hd (Nat.le_max_right _ _))
        · exact Or.inr (Nat.le_max_left _ _)

/-- Apply a 0-premise `TreeFregeDeriv` template `T` instantiated by `τ` onto `init : DAGState B R Γ`. -/
def dagApplyTmpl0 {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {Q : BasisForm B} (T : TreeFregeDeriv B R [] Q) (τ : Nat → BasisForm B)
    (init : DAGState B R Γ) : TreeToDAGRes init (Q.subst τ) :=
  graftTreeOnto (T.subst τ) init (fun _ h => False.elim (by cases h))

private def posTmpl1 {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {P : BasisForm B} (τ : Nat → BasisForm B) (init : DAGState B R Γ)
    (p1 : Nat) (hp1 : p1 < init.lines.length)
    (heq1 : (init.lines[p1]?).map (fun l => l.formula) = some (P.subst τ)) :
    PosMap init ([P].map (BasisForm.subst τ)) := fun ψ hψ =>
  ⟨p1, hp1, by
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hψ
    rw [hψ]; exact heq1⟩

/-- Apply a 1-premise `TreeFregeDeriv` template `T` instantiated by `τ` onto `init : DAGState B R Γ`
using an existing line index `p1` witnessing `P.subst τ`. -/
def dagApplyTmpl1 {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {P Q : BasisForm B} (T : TreeFregeDeriv B R [P] Q) (τ : Nat → BasisForm B)
    (init : DAGState B R Γ) (p1 : Nat) (hp1 : p1 < init.lines.length)
    (heq1 : (init.lines[p1]?).map (fun l => l.formula) = some (P.subst τ)) :
    TreeToDAGRes init (Q.subst τ) :=
  graftTreeOnto (T.subst τ) init (posTmpl1 τ init p1 hp1 heq1)

private def posTmpl2 {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {P₁ P₂ : BasisForm B} (τ : Nat → BasisForm B) (init : DAGState B R Γ)
    (p1 : Nat) (hp1 : p1 < init.lines.length)
    (heq1 : (init.lines[p1]?).map (fun l => l.formula) = some (P₁.subst τ))
    (p2 : Nat) (hp2 : p2 < init.lines.length)
    (heq2 : (init.lines[p2]?).map (fun l => l.formula) = some (P₂.subst τ)) :
    PosMap init ([P₁, P₂].map (BasisForm.subst τ)) := fun ψ hψ =>
  if h1 : ψ = P₁.subst τ then
    ⟨p1, hp1, by rw [h1]; exact heq1⟩
  else
    ⟨p2, hp2, by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hψ
      rw [hψ.resolve_left h1]; exact heq2⟩

/-- Apply a 2-premise `TreeFregeDeriv` template `T` instantiated by `τ` onto `init : DAGState B R Γ`
using existing line indices `p1, p2` witnessing `P₁.subst τ` and `P₂.subst τ`. -/
def dagApplyTmpl2 {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {P₁ P₂ Q : BasisForm B} (T : TreeFregeDeriv B R [P₁, P₂] Q) (τ : Nat → BasisForm B)
    (init : DAGState B R Γ)
    (p1 : Nat) (hp1 : p1 < init.lines.length)
    (heq1 : (init.lines[p1]?).map (fun l => l.formula) = some (P₁.subst τ))
    (p2 : Nat) (hp2 : p2 < init.lines.length)
    (heq2 : (init.lines[p2]?).map (fun l => l.formula) = some (P₂.subst τ)) :
    TreeToDAGRes init (Q.subst τ) :=
  graftTreeOnto (T.subst τ) init (posTmpl2 τ init p1 hp1 heq1 p2 hp2 heq2)

private theorem dagApplyTmpl0_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {Q : BasisForm B} (T : TreeFregeDeriv B R [] Q)
    (τ : Nat → BasisForm B) (init : DAGState B R Γ) (M D : Nat) (hM : 1 ≤ M)
    (hτM : ∀ v, (τ v).formSize ≤ M) (hτD : ∀ v, (τ v).formDepth ≤ D) :
    let res := dagApplyTmpl0 T τ init
    res.addedLines ≤ T.treeLines ∧
    res.addedSym ≤ T.treeSymbolSize * M ∧
    (∀ l ∈ res.state.lines, l ∈ init.lines ∨ l.formula.formDepth ≤ T.treeMaxFormulaDepth + D) := by
  have hb := graftTreeOnto_bounds (T.subst τ) init (fun _ h => False.elim (by cases h))
  refine ⟨by rw [TreeFregeDeriv.treeLines_subst] at hb; exact hb.1,
    Nat.le_trans hb.2.1 (TreeFregeDeriv.treeSymbolSize_subst_le τ M hM hτM T),
    fun l hl => by
      rcases hb.2.2 l hl with hinit | hd
      · exact Or.inl hinit
      · exact Or.inr (Nat.le_trans hd (treeMaxFormulaDepth_subst_le τ D hτD T))⟩

private theorem dagApplyTmpl1_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {P Q : BasisForm B} (T : TreeFregeDeriv B R [P] Q)
    (τ : Nat → BasisForm B) (init : DAGState B R Γ)
    (p1 : Nat) (hp1 : p1 < init.lines.length)
    (heq1 : (init.lines[p1]?).map (fun l => l.formula) = some (P.subst τ))
    (M D : Nat) (hM : 1 ≤ M)
    (hτM : ∀ v, (τ v).formSize ≤ M) (hτD : ∀ v, (τ v).formDepth ≤ D) :
    let res := dagApplyTmpl1 T τ init p1 hp1 heq1
    res.addedLines ≤ T.treeLines ∧
    res.addedSym ≤ T.treeSymbolSize * M ∧
    (∀ l ∈ res.state.lines, l ∈ init.lines ∨ l.formula.formDepth ≤ T.treeMaxFormulaDepth + D) := by
  have hb := graftTreeOnto_bounds (T.subst τ) init (posTmpl1 τ init p1 hp1 heq1)
  refine ⟨by rw [TreeFregeDeriv.treeLines_subst] at hb; exact hb.1,
    Nat.le_trans hb.2.1 (TreeFregeDeriv.treeSymbolSize_subst_le τ M hM hτM T),
    fun l hl => by
      rcases hb.2.2 l hl with hinit | hd
      · exact Or.inl hinit
      · exact Or.inr (Nat.le_trans hd (treeMaxFormulaDepth_subst_le τ D hτD T))⟩

private theorem dagApplyTmpl2_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {Γ : List (BasisForm B)} {P₁ P₂ Q : BasisForm B} (T : TreeFregeDeriv B R [P₁, P₂] Q)
    (τ : Nat → BasisForm B) (init : DAGState B R Γ)
    (p1 : Nat) (hp1 : p1 < init.lines.length)
    (heq1 : (init.lines[p1]?).map (fun l => l.formula) = some (P₁.subst τ))
    (p2 : Nat) (hp2 : p2 < init.lines.length)
    (heq2 : (init.lines[p2]?).map (fun l => l.formula) = some (P₂.subst τ))
    (M D : Nat) (hM : 1 ≤ M)
    (hτM : ∀ v, (τ v).formSize ≤ M) (hτD : ∀ v, (τ v).formDepth ≤ D) :
    let res := dagApplyTmpl2 T τ init p1 hp1 heq1 p2 hp2 heq2
    res.addedLines ≤ T.treeLines ∧
    res.addedSym ≤ T.treeSymbolSize * M ∧
    (∀ l ∈ res.state.lines, l ∈ init.lines ∨ l.formula.formDepth ≤ T.treeMaxFormulaDepth + D) := by
  have hb := graftTreeOnto_bounds (T.subst τ) init (posTmpl2 τ init p1 hp1 heq1 p2 hp2 heq2)
  refine ⟨by rw [TreeFregeDeriv.treeLines_subst] at hb; exact hb.1,
    Nat.le_trans hb.2.1 (TreeFregeDeriv.treeSymbolSize_subst_le τ M hM hτM T),
    fun l hl => by
      rcases hb.2.2 l hl with hinit | hd
      · exact Or.inl hinit
      · exact Or.inr (Nat.le_trans hd (treeMaxFormulaDepth_subst_le τ D hτD T))⟩

/-- `CNFProofSystem` wrapper for **tree-like** Frege proofs over an arbitrary complete Frege system
`(B, R)` with derived Boolean operators `ops : BasisOps B`. -/
@[reducible] def treeFregeCNFSystem {B : ConnectiveSig} {R : List (FregeRule B)}
    (sys : FregeSystem B R) (ops : BasisOps B) : CNFProofSystem where
  Proof cnf := TreeFregeProof B R (cnfToBalBasis ops cnf)
  size t := t.treeSymbolSize
  sound {n cnf} t := unsatisfiable_of_cnfToBalBasis_taut ops
    (fun ρ => TreeFregeDeriv.treeFrege_sound sys.sound t ρ (fun _ h => by cases h))

/-- `DAG-Frege` linearly `p`-simulates `Tree-Frege` (`C = 1, E = 1`) over any complete `(B, R)`. -/
theorem dagFrege_p_simulates_treeFrege {B : ConnectiveSig} {R : List (FregeRule B)}
    (sys : FregeSystem B R) (ops : BasisOps B) :
    PSimulates (fregeCNFSystem sys ops) (treeFregeCNFSystem sys ops) :=
  ⟨1, 1, fun {n cnf} t =>
    ⟨DAGFregeDeriv.treeToDAG t, by
      show (DAGFregeDeriv.treeToDAG t).dagSymbolSize ≤ 1 * (t.treeSymbolSize + cnfSize cnf + n + 2) ^ 1
      rw [Nat.pow_one, Nat.one_mul, DAGFregeDeriv.treeToDAG_dagSymbolSize]
      omega⟩⟩

/-- **Krajíček (1994) / Bonet–Buss (1994) `Tree-Frege` `p`-Simulates `DAG-Frege`
(`treeFrege_p_simulates_dagFrege`):**
For ANY complete Frege system `(B, R)` and derived operators `ops : BasisOps B`,
`treeFregeCNFSystem sys ops` polynomially simulates `fregeCNFSystem sys ops`. -/
theorem treeFrege_p_simulates_dagFrege {B : ConnectiveSig} {R : List (FregeRule B)}
    (sys : FregeSystem B R) (ops : BasisOps B) :
    PSimulates (treeFregeCNFSystem sys ops) (fregeCNFSystem sys ops) := by
  obtain ⟨kk⟩ := kalmarKernel_of_fregeSystem sys ops
  refine ⟨dtSymBaseC kk sys.sound, dtSymExp kk, fun {n cnf} d => ?_⟩
  refine ⟨dagToTreeDivConq kk sys.sound d, ?_⟩
  have hb := (dagToTreeDivConq_bounds kk sys.sound d).2.2
  have hle : d.dagSymbolSize + 1 ≤ d.dagSymbolSize + cnfSize cnf + n + 2 := by omega
  exact Nat.le_trans hb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _))

/-- **Tree-Frege ≡_p DAG-Frege over Arbitrary Bases and Rule Sets (`treeFrege_p_equiv_dagFrege`):**
For ANY finite functionally complete Boolean basis `B`, sound implicationally complete rule set `R`,
and derived operators `ops : BasisOps B`, tree-like Frege and DAG-like Frege are polynomially
equivalent (`CNFPEquiv`). -/
theorem treeFrege_p_equiv_dagFrege {B : ConnectiveSig} {R : List (FregeRule B)}
    (sys : FregeSystem B R) (ops : BasisOps B) :
    CNFPEquiv (treeFregeCNFSystem sys ops) (fregeCNFSystem sys ops) :=
  ⟨treeFrege_p_simulates_dagFrege sys ops, dagFrege_p_simulates_treeFrege sys ops⟩

private theorem formDepth_homBForm_le {B : ConnectiveSig} (ops : BasisOps B) :
    ∀ φ : BForm, (homBForm ops φ).formDepth ≤ ops.maxOpDepth * φ.bDepth + ops.maxOpDepth
  | .var _ => by simp [homBForm, BasisForm.formDepth, BasisForm.var, RawBasisForm.formDepth]
  | .bot => by
      dsimp only [homBForm, BForm.bDepth]
      have h : ops.botF.formDepth ≤ ops.maxOpDepth := by dsimp only [BasisOps.maxOpDepth]; omega
      omega
  | .top => by
      dsimp only [homBForm, BForm.bDepth]
      have h : ops.topF.formDepth ≤ ops.maxOpDepth := by dsimp only [BasisOps.maxOpDepth]; omega
      omega
  | .neg φ => by
      have ih := formDepth_homBForm_le ops φ
      have hu : (ops.neg (homBForm ops φ)).formDepth ≤ (homBForm ops φ).formDepth + ops.maxOpDepth :=
        Nat.le_trans (ops.formDepth_neg_le _) (by dsimp only [BasisOps.maxOpDepth]; omega)
      dsimp only [homBForm, BForm.bDepth]
      rw [Nat.mul_add, Nat.mul_one]; omega
  | .and φ ψ => by
      have ih1 := formDepth_homBForm_le ops φ
      have ih2 := formDepth_homBForm_le ops ψ
      have hb := formDepth_and_le ops (homBForm ops φ) (homBForm ops ψ)
      dsimp only [homBForm, BForm.bDepth]
      have h1 : ops.maxOpDepth * φ.bDepth ≤ ops.maxOpDepth * max φ.bDepth ψ.bDepth :=
        Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
      have h2 : ops.maxOpDepth * ψ.bDepth ≤ ops.maxOpDepth * max φ.bDepth ψ.bDepth :=
        Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
      rw [Nat.mul_add, Nat.mul_one]; omega
  | .or φ ψ => by
      have ih1 := formDepth_homBForm_le ops φ
      have ih2 := formDepth_homBForm_le ops ψ
      have hb : (ops.or (homBForm ops φ) (homBForm ops ψ)).formDepth ≤
          max (homBForm ops φ).formDepth (homBForm ops ψ).formDepth + ops.maxOpDepth :=
        ops.formDepth_bin_le (by dsimp only [BasisOps.maxOpDepth]; omega) _ _
      dsimp only [homBForm, BForm.bDepth]
      have h1 : ops.maxOpDepth * φ.bDepth ≤ ops.maxOpDepth * max φ.bDepth ψ.bDepth :=
        Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
      have h2 : ops.maxOpDepth * ψ.bDepth ≤ ops.maxOpDepth * max φ.bDepth ψ.bDepth :=
        Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
      rw [Nat.mul_add, Nat.mul_one]; omega
  | .imp φ ψ => by
      have ih1 := formDepth_homBForm_le ops φ
      have ih2 := formDepth_homBForm_le ops ψ
      have hb := formDepth_imp_le ops (homBForm ops φ) (homBForm ops ψ)
      dsimp only [homBForm, BForm.bDepth]
      have h1 : ops.maxOpDepth * φ.bDepth ≤ ops.maxOpDepth * max φ.bDepth ψ.bDepth :=
        Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
      have h2 : ops.maxOpDepth * ψ.bDepth ≤ ops.maxOpDepth * max φ.bDepth ψ.bDepth :=
        Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
      rw [Nat.mul_add, Nat.mul_one]; omega

private theorem axiomTemplate_varsGe3_local (i : Fin 13) : bVarsGe3 (axiomTemplate i) = true := by
  rcases i with ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => simp [axiomTemplate, bVarsGe3]
  | _ + 13 => exact False.elim (by omega)

private theorem axiomTemplate_taut_local (i : Fin 13) (ρ : Nat → Bool) :
    (axiomTemplate i).bEval ρ = true := by
  rcases i with ⟨k, hk⟩
  match k with
  | 0 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [axiomTemplate, BForm.bEval]
      cases ρ 3 <;> cases ρ 4 <;> rfl
  | 2 => rfl
  | 1 | 12 =>
      simp only [axiomTemplate, BForm.bEval]
      cases ρ 3 <;> cases ρ 4 <;> cases ρ 5 <;> rfl
  | _ + 13 => exact False.elim (by omega)

private theorem bSubst_axiomTemplate_eq_local (a : FregeAxiom) :
    bSubst (axiomArgs a) (axiomTemplate (axiomIdx a)) = a.formula := by
  cases a <;> rfl

private theorem axiomArgs_bounds_local (a : FregeAxiom) (v : Nat) :
    (axiomArgs a v).bSize ≤ a.formula.bSize ∧ (axiomArgs a v).bDepth ≤ a.formula.bDepth := by
  cases a with
  | axTop => simp [axiomArgs, FregeAxiom.formula, BForm.bSize, BForm.bDepth]
  | _ =>
      dsimp only [axiomArgs, FregeAxiom.formula]
      split_ifs <;> simp only [BForm.bSize, BForm.bDepth] <;> exact ⟨by omega, by omega⟩

private def axTreeTmpl {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (i : Fin 13) :
    TreeFregeDeriv B R [] (homBForm ops (axiomTemplate i)) :=
  treeDerivOfEntails kk [] _ (fun ρ _ => by
    rw [eval_homBForm]; exact axiomTemplate_taut_local i ρ)

private def bDepthAxSymC {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) : Nat :=
  let axSyms : List Nat := (List.finRange 13).map (fun i => (axTreeTmpl kk i).treeSymbolSize)
  max (axSyms.foldr max 0) (max kk.mp.treeSymbolSize 1)

private def bDepthAxFormC {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) : Nat :=
  let axDeps : List Nat := (List.finRange 13).map (fun i => (axTreeTmpl kk i).treeMaxFormulaDepth)
  max (axDeps.foldr max 0) kk.mp.treeMaxFormulaDepth

private theorem axTreeTmpl_sym_le {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (i : Fin 13) :
    (axTreeTmpl kk i).treeSymbolSize ≤ bDepthAxSymC kk :=
  Nat.le_trans (le_maxList (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)) (Nat.le_max_left _ _)

private theorem axTreeTmpl_depth_le {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (i : Fin 13) :
    (axTreeTmpl kk i).treeMaxFormulaDepth ≤ bDepthAxFormC kk :=
  Nat.le_trans (le_maxList (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)) (Nat.le_max_left _ _)

private structure BDepthCompileAcc {B : ConnectiveSig} (R : List (FregeRule B))
    (ops : BasisOps B) (steps : List PNP.FregeTreeAndDepth.DAGStep) (k S_step D_lim : Nat) where
  state : DAGState B R []
  posMap : List Nat
  pos_len : posMap.length = k
  pos_spec : ∀ (q : Nat) (hq : q < k),
    let p := posMap[q]'(pos_len ▸ hq)
    p < state.lines.length ∧
      (state.lines[p]?).map (fun l => l.formula) =
        (steps[q]?).map (fun s => homBForm ops s.formula)
  sym_le : DAGFregeDeriv.linesSymbolSize state.lines ≤ k * S_step
  depth_le : ∀ l ∈ state.lines, l.formula.formDepth ≤ D_lim

private theorem getElem_append_singleton_here {α : Type*} (xs : List α) (x : α) (k : Nat)
    (hk : xs.length = k) :
    let ys := xs ++ [x]
    ys[k]'(by simp [ys, hk]) = x := by
  intro ys
  dsimp only [ys]
  rw [List.getElem_append_right (by omega : xs.length ≤ k)]
  simp [hk]

private def compileBDepthStep {B : ConnectiveSig} {R : List (FregeRule B)} (ops : BasisOps B)
    (kk : KalmarKernel B R ops) {φ : BForm} (π : BDAGProof φ) {k : Nat} (hk : k < π.steps.length)
    (acc : BDepthCompileAcc R ops π.steps k
      (bDepthAxSymC kk * (ops.maxOpSize ^ (π.dagMaxDepth + 1) * π.dagSize))
      (bDepthAxFormC kk + (ops.maxOpDepth * π.dagMaxDepth + ops.maxOpDepth))) :
    BDepthCompileAcc R ops π.steps (k + 1)
      (bDepthAxSymC kk * (ops.maxOpSize ^ (π.dagMaxDepth + 1) * π.dagSize))
      (bDepthAxFormC kk + (ops.maxOpDepth * π.dagMaxDepth + ops.maxOpDepth)) :=
  let step := π.steps[k]'hk
  let M := ops.maxOpSize ^ (π.dagMaxDepth + 1) * π.dagSize
  let D_sub := ops.maxOpDepth * π.dagMaxDepth + ops.maxOpDepth
  have h1op : 1 ≤ ops.maxOpSize := one_le_maxOpSize_bb ops
  have h1sz : 1 ≤ π.dagSize := Nat.le_trans (π.steps[k]'hk).formula.bSize_pos (π.line_bSize_le_dagSize hk)
  have h1M : 1 ≤ M := Nat.mul_pos (Nat.pow_pos h1op) h1sz
  match hst : step with
  | .ax a =>
      let τ : Nat → BasisForm B := fun v => if v < 3 then .var v else homBForm ops (axiomArgs a v)
      let i := axiomIdx a
      let res := dagApplyTmpl0 (axTreeTmpl kk i) τ acc.state
      have hconcl : (homBForm ops (axiomTemplate i)).subst τ = homBForm ops step.formula := by
        rw [homBForm_bSubst_ge3 ops (axiomArgs a) _ (axiomTemplate_varsGe3_local i),
          bSubst_axiomTemplate_eq_local a, hst]; rfl
      have hτM : ∀ v, (τ v).formSize ≤ M := fun v => by
        dsimp only [τ]; split_ifs
        · exact h1M
        · have hbd := axiomArgs_bounds_local a v
          have hd : a.formula.bDepth ≤ π.dagMaxDepth := by
            have h0 := π.bDepth_le_dagMaxDepth hk; change step.formula.bDepth ≤ _ at h0
            rw [hst] at h0; exact h0
          have hs : a.formula.bSize ≤ π.dagSize := by
            have h0 := π.line_bSize_le_dagSize hk; change step.formula.bSize ≤ _ at h0
            rw [hst] at h0; exact h0
          have hpow := Nat.pow_le_pow_right h1op (Nat.add_le_add_right (Nat.le_trans hbd.2 hd) 1)
          exact Nat.le_trans (formSize_homBForm_le ops (axiomArgs a v))
            (Nat.mul_le_mul hpow (Nat.le_trans hbd.1 hs))
      have hτD : ∀ v, (τ v).formDepth ≤ D_sub := fun v => by
        dsimp only [τ]; split_ifs
        · simp [BasisForm.formDepth, BasisForm.var, RawBasisForm.formDepth]
        · have hbd := axiomArgs_bounds_local a v
          have hd : a.formula.bDepth ≤ π.dagMaxDepth := by
            have h0 := π.bDepth_le_dagMaxDepth hk; change step.formula.bDepth ≤ _ at h0
            rw [hst] at h0; exact h0
          have hm := Nat.mul_le_mul_left ops.maxOpDepth (Nat.le_trans hbd.2 hd)
          exact Nat.le_trans (formDepth_homBForm_le ops (axiomArgs a v)) (Nat.add_le_add_right hm _)
      have hb := dagApplyTmpl0_bounds (axTreeTmpl kk i) τ acc.state M D_sub h1M hτM hτD
      { state := res.state
        posMap := acc.posMap ++ [res.outIdx]
        pos_len := by simp [acc.pos_len]
        pos_spec := fun q hq => by
          if hlt : q < k then
            rw [List.getElem_append_left (by rw [acc.pos_len]; exact hlt)]
            have hp := acc.pos_spec q hlt
            exact ⟨Nat.lt_of_lt_of_le hp.1 res.len_ge, by rw [res.ext _ hp.1]; exact hp.2⟩
          else
            have hqk : q = k := by omega
            subst hqk
            rw [getElem_append_singleton_here acc.posMap res.outIdx q acc.pos_len]
            refine ⟨res.out_lt, ?_⟩
            rw [res.out_eq, List.getElem?_eq_getElem hk, hconcl]; rfl
        sym_le := by
          have hax := Nat.mul_le_mul_right M (axTreeTmpl_sym_le kk i)
          have hresS : res.addedSym ≤ (axTreeTmpl kk i).treeSymbolSize * M := hb.2.1
          have hsym := res.sym_eq; have hacc := acc.sym_le
          dsimp only [M] at hax hresS; rw [Nat.add_mul, Nat.one_mul]; omega
        depth_le := fun l hl => by
          rcases hb.2.2 l hl with hinit | hd
          · exact acc.depth_le l hinit
          · have hax := axTreeTmpl_depth_le kk i; omega }
  | .mp i j concl =>
      have hv : step.isValid ((π.steps.take k).map PNP.FregeTreeAndDepth.DAGStep.formula) = true :=
        π.valid k hk
      have hvalid_props : ∃ ant : BForm, i < k ∧ j < k ∧
          (π.steps[i]?).map PNP.FregeTreeAndDepth.DAGStep.formula = some (.imp ant concl) ∧
          (π.steps[j]?).map PNP.FregeTreeAndDepth.DAGStep.formula = some ant := by
        rw [hst] at hv
        dsimp only [PNP.FregeTreeAndDepth.DAGStep.isValid] at hv
        split at hv
        · rename_i ant c ant' hi hj
          simp only [decide_eq_true_eq] at hv; obtain ⟨rfl, rfl⟩ := hv
          have hil : i < ((π.steps.take k).map PNP.FregeTreeAndDepth.DAGStep.formula).length := by
            by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
          have hjl : j < ((π.steps.take k).map PNP.FregeTreeAndDepth.DAGStep.formula).length := by
            by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hj; cases hj
          rw [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)] at hil hjl
          rw [List.getElem?_map, List.getElem?_take_of_lt hil] at hi
          rw [List.getElem?_map, List.getElem?_take_of_lt hjl] at hj
          exact ⟨ant, hil, hjl, hi, hj⟩
        · cases hv
      match hsi : π.steps[i]? with
      | none => False.elim (by obtain ⟨_, _, _, hi, _⟩ := hvalid_props; rw [hsi] at hi; cases hi)
      | some stepI =>
          match hfi : stepI.formula with
          | .imp ant concl' =>
              have hconcl_eq : concl' = concl ∧ i < k ∧ j < k ∧
                  (π.steps[j]?).map PNP.FregeTreeAndDepth.DAGStep.formula = some ant := by
                obtain ⟨ant₀, hik, hjk, hi, hj⟩ := hvalid_props
                rw [hsi] at hi
                simp only [Option.map_some, Option.some.injEq, hfi, BForm.imp.injEq] at hi
                obtain ⟨rfl, rfl⟩ := hi; exact ⟨rfl, hik, hjk, hj⟩
              have hce : concl' = concl := hconcl_eq.1
              have hik : i < k := hconcl_eq.2.1
              have hjk : j < k := hconcl_eq.2.2.1
              have hj_eq : (π.steps[j]?).map PNP.FregeTreeAndDepth.DAGStep.formula = some ant :=
                hconcl_eq.2.2.2
              let τ : Nat → BasisForm B := fun v => if v = 0 then homBForm ops ant else homBForm ops concl
              let pj := acc.posMap[j]'(by rw [acc.pos_len]; exact hjk)
              let pi := acc.posMap[i]'(by rw [acc.pos_len]; exact hik)
              have hpj := acc.pos_spec j hjk
              have hpi := acc.pos_spec i hik
              have heq_j : (acc.state.lines[pj]?).map (fun l => l.formula) =
                  some ((BasisForm.var 0).subst τ) := by
                have hmap : Option.map (fun s => homBForm ops s.formula) π.steps[j]? =
                    Option.map (homBForm ops)
                      (π.steps[j]?.map PNP.FregeTreeAndDepth.DAGStep.formula) := by
                  cases π.steps[j]? <;> rfl
                rw [hpj.2, hmap, hj_eq]; simp only [Option.map_some]; rfl
              have heq_i : (acc.state.lines[pi]?).map (fun l => l.formula) =
                  some ((ops.imp (.var 0) (.var 1)).subst τ) := by
                rw [hpi.2, hsi]
                simp only [Option.map_some, hfi, hce, homBForm, BasisOps.subst_imp]; rfl
              let res := dagApplyTmpl2 kk.mp τ acc.state pj hpj.1 heq_j pi hpi.1 heq_i
              have hj_lt : j < π.steps.length := Nat.lt_trans hjk hk
              have hant_d : ant.bDepth ≤ π.dagMaxDepth := by
                have hd0 := π.bDepth_le_dagMaxDepth hj_lt
                rw [List.getElem?_eq_getElem hj_lt] at hj_eq
                simp only [Option.map_some, Option.some.injEq] at hj_eq
                rwa [hj_eq] at hd0
              have hant_s : ant.bSize ≤ π.dagSize := by
                have hs0 := π.line_bSize_le_dagSize hj_lt
                rw [List.getElem?_eq_getElem hj_lt] at hj_eq
                simp only [Option.map_some, Option.some.injEq] at hj_eq
                rwa [hj_eq] at hs0
              have hconcl_d : concl.bDepth ≤ π.dagMaxDepth := by
                have hd0 := π.bDepth_le_dagMaxDepth hk
                change step.formula.bDepth ≤ π.dagMaxDepth at hd0
                rw [hst] at hd0; exact hd0
              have hconcl_s : concl.bSize ≤ π.dagSize := by
                have hs0 := π.line_bSize_le_dagSize hk
                change step.formula.bSize ≤ π.dagSize at hs0
                rw [hst] at hs0; exact hs0
              have hτM : ∀ v, (τ v).formSize ≤ M := fun v => by
                dsimp only [τ]; split_ifs
                · exact Nat.le_trans (formSize_homBForm_le ops ant)
                    (Nat.mul_le_mul (Nat.pow_le_pow_right h1op (Nat.add_le_add_right hant_d 1)) hant_s)
                · exact Nat.le_trans (formSize_homBForm_le ops concl)
                    (Nat.mul_le_mul (Nat.pow_le_pow_right h1op (Nat.add_le_add_right hconcl_d 1)) hconcl_s)
              have hτD : ∀ v, (τ v).formDepth ≤ D_sub := fun v => by
                dsimp only [τ]; split_ifs
                · exact Nat.le_trans (formDepth_homBForm_le ops ant)
                    (Nat.add_le_add_right (Nat.mul_le_mul_left ops.maxOpDepth hant_d) _)
                · exact Nat.le_trans (formDepth_homBForm_le ops concl)
                    (Nat.add_le_add_right (Nat.mul_le_mul_left ops.maxOpDepth hconcl_d) _)
              have hb := dagApplyTmpl2_bounds kk.mp τ acc.state pj hpj.1 heq_j pi hpi.1 heq_i M D_sub h1M hτM hτD
              { state := res.state
                posMap := acc.posMap ++ [res.outIdx]
                pos_len := by simp [acc.pos_len]
                pos_spec := fun q hq => by
                  if hlt : q < k then
                    rw [List.getElem_append_left (by rw [acc.pos_len]; exact hlt)]
                    have hp := acc.pos_spec q hlt
                    exact ⟨Nat.lt_of_lt_of_le hp.1 res.len_ge, by rw [res.ext _ hp.1]; exact hp.2⟩
                  else
                    have hqk : q = k := by omega
                    subst hqk
                    rw [getElem_append_singleton_here acc.posMap res.outIdx q acc.pos_len]
                    refine ⟨res.out_lt, ?_⟩
                    rw [res.out_eq, List.getElem?_eq_getElem hk]
                    simp only [Option.map_some, Option.some.injEq]
                    have hv1 : (BasisForm.var 1).subst τ = homBForm ops concl := BasisForm.ext rfl
                    rw [hv1]; change homBForm ops concl = homBForm ops step.formula; rw [hst]; rfl
                sym_le := by
                  have hmp : kk.mp.treeSymbolSize ≤ bDepthAxSymC kk :=
                    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
                  have hmul := Nat.mul_le_mul_right M hmp
                  have hresS : res.addedSym ≤ kk.mp.treeSymbolSize * M := hb.2.1
                  have hsym := res.sym_eq; have hacc := acc.sym_le
                  dsimp only [M] at hmul hresS; rw [Nat.add_mul, Nat.one_mul]; omega
                depth_le := fun l hl => by
                  rcases hb.2.2 l hl with hinit | hd
                  · exact acc.depth_le l hinit
                  · have hmp : kk.mp.treeMaxFormulaDepth ≤ bDepthAxFormC kk := Nat.le_max_right _ _
                    omega }
          | .var _ | .bot | .top | .neg _ | .and _ _ | .or _ _ =>
              False.elim (by
                obtain ⟨_, _, _, hi, _⟩ := hvalid_props
                rw [hsi] at hi; simp [hfi] at hi)

private def compileBDepthLoop {B : ConnectiveSig} {R : List (FregeRule B)} (ops : BasisOps B)
    (kk : KalmarKernel B R ops) {φ : BForm} (π : BDAGProof φ) :
    (k : Nat) → k ≤ π.steps.length →
      BDepthCompileAcc R ops π.steps k
        (bDepthAxSymC kk * (ops.maxOpSize ^ (π.dagMaxDepth + 1) * π.dagSize))
        (bDepthAxFormC kk + (ops.maxOpDepth * π.dagMaxDepth + ops.maxOpDepth))
  | 0, _ =>
      { state := DAGState.empty B R []
        posMap := []
        pos_len := rfl
        pos_spec := fun _ hq => False.elim (Nat.not_lt_zero _ hq)
        sym_le := by simp [DAGState.empty, DAGFregeDeriv.linesSymbolSize]
        depth_le := fun _ hl => by simp [DAGState.empty] at hl }
  | k + 1, hk =>
      compileBDepthStep ops kk π hk (compileBDepthLoop ops kk π k (Nat.le_of_succ_le hk))

private theorem foldl_max_le_of_forall {D : Nat} :
    ∀ (xs : List Nat) (acc : Nat), acc ≤ D → (∀ x ∈ xs, x ≤ D) → xs.foldl max acc ≤ D
  | [], _, hacc, _ => hacc
  | x :: xs, acc, hacc, hall =>
      foldl_max_le_of_forall xs (max acc x)
        (Nat.max_le.mpr ⟨hacc, hall x (List.mem_cons_self ..)⟩)
        (fun y hy => hall y (List.mem_cons_of_mem x hy))

/-- Depth-tracking compiler from binary `BDAGProof φ` into `DAGFregeProof B R (homBForm ops φ)`
over arbitrary complete `(B, R, ops)`. -/
def compileBProofDepth {B : ConnectiveSig} {R : List (FregeRule B)} (ops : BasisOps B)
    (kk : KalmarKernel B R ops) {φ : BForm} (π : BDAGProof φ) :
    DAGFregeProof B R (homBForm ops φ) :=
  let finAcc := compileBDepthLoop ops kk π π.steps.length (Nat.le_refl _)
  have hne : 0 < π.steps.length := by
    cases h : π.steps with
    | nil => exact absurd h π.nonempty
    | cons _ _ => exact Nat.succ_pos _
  let lastIdx := π.steps.length - 1
  have hlast_lt : lastIdx < π.steps.length := Nat.sub_lt hne Nat.zero_lt_one
  have hspec := finAcc.pos_spec lastIdx hlast_lt
  let outIdx := finAcc.posMap[lastIdx]'(by rw [finAcc.pos_len]; exact hlast_lt)
  { lines := finAcc.state.lines
    outIdx := outIdx
    out_lt := hspec.1
    valid := finAcc.state.valid
    out_eq := by
      have hp1 : outIdx < finAcc.state.lines.length := hspec.1
      have hp2 : (finAcc.state.lines[outIdx]?).map (fun l => l.formula) =
          (π.steps[lastIdx]?).map (fun s => homBForm ops s.formula) := hspec.2
      rw [List.getElem?_eq_getElem hp1, List.getElem?_eq_getElem hlast_lt] at hp2
      have hlast_eq : (π.steps[lastIdx]'hlast_lt).formula = φ := by
        rw [← List.getLast_eq_getElem π.nonempty]; exact π.concl_eq
      simp only [Option.map_some, Option.some.injEq] at hp2
      rw [hp2, hlast_eq] }

/-- Simultaneous symbol-size and formula-depth bounds for `compileBProofDepth`. -/
theorem compileBProofDepth_bounds {B : ConnectiveSig} {R : List (FregeRule B)} (ops : BasisOps B)
    (kk : KalmarKernel B R ops) {φ : BForm} (π : BDAGProof φ) :
    (compileBProofDepth ops kk π).dagSymbolSize ≤
      bDepthAxSymC kk * (ops.maxOpSize ^ (π.dagMaxDepth + 1) * π.dagSize ^ 2) ∧
    (compileBProofDepth ops kk π).dagMaxDepth ≤
      ops.maxOpDepth * π.dagMaxDepth + (bDepthAxFormC kk + ops.maxOpDepth) := by
  have finAcc := compileBDepthLoop ops kk π π.steps.length (Nat.le_refl _)
  refine ⟨?_, ?_⟩
  · have hfin := (compileBDepthLoop ops kk π π.steps.length (Nat.le_refl _)).sym_le
    have hlen : π.steps.length ≤ π.dagSize := π.length_le_dagSize
    dsimp only [compileBProofDepth, DAGFregeDeriv.dagSymbolSize]
    refine Nat.le_trans hfin ?_
    have hm := Nat.mul_le_mul_right (bDepthAxSymC kk * (ops.maxOpSize ^ (π.dagMaxDepth + 1) * π.dagSize)) hlen
    refine Nat.le_trans hm (le_of_eq ?_)
    rw [Nat.pow_two]; ac_rfl
  · dsimp only [compileBProofDepth, DAGFregeDeriv.dagMaxDepth]
    refine foldl_max_le_of_forall _ 0 (Nat.zero_le _) fun x hx => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    have hd := (compileBDepthLoop ops kk π π.steps.length (Nat.le_refl _)).depth_le l hl
    omega

private theorem log2_le_mul_pow_bb {X C A M : Nat} (hM : 1 ≤ M) (hX : X ≤ C * M ^ A) :
    Nat.log2 X ≤ A * Nat.log2 M + Nat.log2 (C + 1) + A := by
  have hmono : Nat.log2 X ≤ Nat.log2 (C * M ^ A + 1) := nat_log2_mono (Nat.le_trans hX (Nat.le_succ _))
  have hlt1 : C + 1 < 2 ^ (Nat.log2 (C + 1) + 1) := Nat.lt_log2_self
  have hlt2 : M < 2 ^ (Nat.log2 M + 1) := Nat.lt_log2_self
  have hp2 : M ^ A ≤ (2 ^ (Nat.log2 M + 1)) ^ A := Nat.pow_le_pow_left (Nat.le_of_lt hlt2) A
  rw [← Nat.pow_mul, Nat.mul_comm (Nat.log2 M + 1) A] at hp2
  have h1M : 1 ≤ M ^ A := Nat.pow_pos (by omega)
  have hlt : C * M ^ A + 1 < 2 ^ (A * Nat.log2 M + Nat.log2 (C + 1) + A + 1) := by
    have hmul : (C + 1) * M ^ A < 2 ^ (Nat.log2 (C + 1) + 1) * 2 ^ (A * (Nat.log2 M + 1)) :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt1 h1M) (Nat.mul_le_mul_left _ hp2)
    have hpow : 2 ^ (Nat.log2 (C + 1) + 1) * 2 ^ (A * (Nat.log2 M + 1)) =
        2 ^ (A * Nat.log2 M + Nat.log2 (C + 1) + A + 1) := by
      rw [← Nat.pow_add]; congr 1; rw [Nat.mul_add, Nat.mul_one]; omega
    have hcm : C * M ^ A + 1 ≤ (C + 1) * M ^ A := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_le_of_lt hcm (hpow ▸ hmul)
  have hlog := (Nat.log2_lt (by omega)).mpr hlt
  omega

private theorem poly_comp_bound {y x C1 E1 C2 E2 : Nat} (hx : 1 ≤ x)
    (hy : y ≤ C1 * x ^ E1) :
    C2 * (y + 1) ^ E2 ≤ (C2 * (C1 + 1) ^ E2) * x ^ (E1 * E2) := by
  have hxE : 1 ≤ x ^ E1 := Nat.pow_pos hx
  have h1 : y + 1 ≤ (C1 + 1) * x ^ E1 := by rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 := Nat.pow_le_pow_left h1 E2
  rw [Nat.mul_pow, ← Nat.pow_mul] at h2
  have h3 := Nat.mul_le_mul_left C2 h2
  rwa [← Nat.mul_assoc] at h3

private theorem mul_pow_pack_bb {a b c1 c1' c2 N e1 e2 K : Nat}
    (h1 : a ≤ K * (b * c2)) (h2 : b ≤ c1 * N ^ e1) (h3 : c2 ≤ c1' * N ^ e2) :
    a ≤ K * c1 * c1' * N ^ (e1 + e2) := by
  refine Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left K (Nat.mul_le_mul h2 h3)) (le_of_eq ?_))
  rw [Nat.pow_add]; ac_rfl

private theorem lineBCompileBound_le_mul_pow {B : ConnectiveSig} {R : List (FregeRule B)}
    (hsound : ruleSetSound R) {W : Nat} (hW : 1 ≤ W) :
    lineBCompileBound B R hsound W ≤
      lineBCompileBound B R hsound 1 * W ^ (13 + 2 * B.maxArity) := by
  dsimp only [lineBCompileBound]
  change _ * (substHomBound B _ W + _ * (40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity)) +
      10000 * 9 ^ B.maxArity * (_ * W) ^ (8 + 2 * B.maxArity) + 20) ≤
    _ * (substHomBound B _ 1 + _ * (40 * 3 ^ B.maxArity * 1 ^ (8 + 2 * B.maxArity)) +
      10000 * 9 ^ B.maxArity * (_ * 1) ^ (8 + 2 * B.maxArity) + 20) * W ^ (13 + 2 * B.maxArity)
  dsimp only [substHomBound]
  have hWe : W ^ (8 + 2 * B.maxArity) ≤ W ^ (13 + 2 * B.maxArity) :=
    Nat.pow_le_pow_right hW (by omega)
  have h1W : 1 ≤ W ^ (13 + 2 * B.maxArity) := Nat.pow_pos hW
  have h1 : ∀ a b : Nat, a * (b * W) ^ (13 + 2 * B.maxArity) =
      a * (b * 1) ^ (13 + 2 * B.maxArity) * W ^ (13 + 2 * B.maxArity) := fun a b => by
    rw [Nat.mul_one, Nat.mul_pow]; ac_rfl
  have h2 : ∀ a b : Nat, a * (b * W) ^ (8 + 2 * B.maxArity) ≤
      a * (b * 1) ^ (8 + 2 * B.maxArity) * W ^ (13 + 2 * B.maxArity) := fun a b => by
    rw [Nat.mul_one, Nat.mul_pow, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hWe
  have h3 : ∀ a : Nat, a * W ^ (8 + 2 * B.maxArity) ≤
      a * 1 ^ (8 + 2 * B.maxArity) * W ^ (13 + 2 * B.maxArity) := fun a => by
    rw [Nat.one_pow, Nat.mul_one]
    exact Nat.mul_le_mul_left a hWe
  have ht1 : ∀ c a b : Nat, c * (a * (b * W) ^ (13 + 2 * B.maxArity)) =
      c * (a * (b * 1) ^ (13 + 2 * B.maxArity)) * W ^ (13 + 2 * B.maxArity) := fun c a b => by
    rw [h1 a b]; ac_rfl
  have hs2 : ∀ d c : Nat, d * (c * W ^ (8 + 2 * B.maxArity)) ≤
      d * (c * 1 ^ (8 + 2 * B.maxArity)) * W ^ (13 + 2 * B.maxArity) := fun d c =>
    Nat.le_trans (Nat.mul_le_mul_left d (h3 c))
      (le_of_eq (Nat.mul_assoc d (c * 1 ^ (8 + 2 * B.maxArity)) _).symm)
  have hs4 : 20 ≤ 20 * W ^ (13 + 2 * B.maxArity) := Nat.le_mul_of_pos_right 20 h1W
  have hdist : ∀ a b c d e : Nat, (a + b + c + d) * e = a * e + b * e + c * e + d * e := by
    intro a b c d e; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  refine Nat.le_trans ?_ (le_of_eq (Nat.mul_assoc _ _ _).symm)
  refine Nat.mul_le_mul_left _ ?_
  refine Nat.le_trans ?_ (le_of_eq (hdist _ _ _ _ _).symm)
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) hs4
  · exact le_of_eq (ht1 _ _ _)
  · exact hs2 _ _
  · exact h2 _ _

/-- **Simultaneous `O(log S)` Proof-Depth & `O(log S)` Formula-Depth Balanced `Tree-Frege`
(`dagToBalancedLogDepthTree_exists`, Bonet–Buss 1994 / Krajíček 1994 / Spira 1971):**
For ANY complete Frege system `(B, R)` and derived operators `ops : BasisOps B`, there exist
system-only constants `(C_d, D_d, C_f, D_f, C_s, E_s)` such that every closed
`d : DAGFregeProof B R φ` compiles into a closed `TreeFregeProof B R (spiraBasisTranslate ops φ)`
having simultaneously:
1. `O(log S)` balanced proof-tree depth (`t.treeProofDepth ≤ C_d * Nat.log2 (S + 1) + D_d`),
2. `O(log S)` maximum formula depth (`t.treeMaxFormulaDepth ≤ C_f * Nat.log2 (S + 1) + D_f`), and
3. polynomial symbol size (`t.treeSymbolSize ≤ C_s * (S + 1) ^ E_s`). -/
theorem dagToBalancedLogDepthTree_exists {B : ConnectiveSig} {R : List (FregeRule B)}
    (sys : FregeSystem B R) (ops : BasisOps B) :
    ∃ C_d D_d C_f D_f C_s E_s : Nat,
      ∀ {φ : BasisForm B} (d : DAGFregeProof B R φ),
        ∃ t : TreeFregeProof B R (spiraBasisTranslate ops φ),
          t.treeProofDepth ≤ C_d * Nat.log2 (d.dagSymbolSize + 1) + D_d ∧
          t.treeMaxFormulaDepth ≤ C_f * Nat.log2 (d.dagSymbolSize + 1) + D_f ∧
          t.treeSymbolSize ≤ C_s * (d.dagSymbolSize + 1) ^ E_s := by
  obtain ⟨kk⟩ := kalmarKernel_of_fregeSystem sys ops
  obtain ⟨E_cd, hE_cd⟩ : ∃ x : Nat, x = 14 + 2 * B.maxArity := ⟨_, rfl⟩
  obtain ⟨C_cd, hC_cd⟩ : ∃ x : Nat, x = lineBCompileBound B R sys.sound 1 + 160 * 3 ^ B.maxArity + 8 :=
    ⟨_, rfl⟩
  have hCD : ∀ {φ : BasisForm B} (d : DAGFregeProof B R φ),
      (compileClosedDAGToBForm sys.sound d).dagSize + 2 ≤ C_cd * (d.dagSymbolSize + 1) ^ E_cd := by
    intro φ d
    have hS_pos : 1 ≤ d.dagSymbolSize :=
      Nat.le_trans d.dagLines_pos d.dagLines_le_dagSymbolSize
    have hS1 : 1 ≤ d.dagSymbolSize + 1 := Nat.succ_pos _
    have hmem : (d.lines[d.outIdx]'d.out_lt).formula.formSize ≤ d.dagSymbolSize := by
      have go : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum := by
        intro l; induction l with
        | nil => intro _ h; cases h
        | cons y ys ih =>
            intro x h; simp only [List.sum_cons]
            rcases List.mem_cons.mp h with rfl | hys
            · exact Nat.le_add_right _ _
            · exact Nat.le_trans (ih hys) (Nat.le_add_left _ _)
      exact go (List.mem_map.mpr ⟨_, List.getElem_mem d.out_lt, rfl⟩)
    have hφ_le : φ.formSize ≤ d.dagSymbolSize := by
      have := congrArg BasisForm.formSize d.out_eq; omega
    have hsz := compileClosedDAGToBForm_size sys.sound d
    have hl := lineBCompileBound_le_mul_pow sys.sound hS_pos
    have hl1 : lineBCompileBound B R sys.sound d.dagSymbolSize ≤
        lineBCompileBound B R sys.sound 1 * (d.dagSymbolSize + 1) ^ (13 + 2 * B.maxArity) :=
      Nat.le_trans hl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
    have hmul : d.dagSymbolSize * lineBCompileBound B R sys.sound d.dagSymbolSize ≤
        lineBCompileBound B R sys.sound 1 * (d.dagSymbolSize + 1) ^ E_cd := by
      have h1 := Nat.mul_le_mul (Nat.le_succ d.dagSymbolSize) hl1
      refine Nat.le_trans h1 (le_of_eq ?_)
      have hexp : E_cd = (13 + 2 * B.maxArity) + 1 := by clear * - hE_cd; omega
      rw [hexp, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (d.dagSymbolSize + 1), Nat.mul_assoc,
        Nat.mul_comm (d.dagSymbolSize + 1)]
    have hdy_pow : (dyadicToBForm φ).bSize ≤
        40 * 3 ^ B.maxArity * (d.dagSymbolSize + 1) ^ E_cd := by
      have hdy := (dyadicToBForm_bounds φ).2
      have hp := Nat.pow_le_pow_left (Nat.le_trans hφ_le (Nat.le_succ _)) (8 + 2 * B.maxArity)
      have hp2 := Nat.pow_le_pow_right hS1 (show 8 + 2 * B.maxArity ≤ E_cd by clear * - hE_cd; omega)
      exact Nat.le_trans hdy (Nat.mul_le_mul_left _ (Nat.le_trans hp hp2))
    have h4 : 4 * (dyadicToBForm φ).bSize ≤ 160 * 3 ^ B.maxArity * (d.dagSymbolSize + 1) ^ E_cd := by
      have hm := Nat.mul_le_mul_left 4 hdy_pow
      refine Nat.le_trans hm (le_of_eq ?_)
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have h8 : 8 ≤ 8 * (d.dagSymbolSize + 1) ^ E_cd := Nat.le_mul_of_pos_right 8 (Nat.pow_pos hS1)
    have hsum := Nat.add_le_add (Nat.add_le_add hmul h4) h8
    rw [← Nat.add_mul, ← Nat.add_mul, ← hC_cd] at hsum
    clear * - hsz hsum; omega
  obtain ⟨C_bb, hC_bb⟩ : ∃ x : Nat, x = 2 * 10 ^ 115 * C_cd ^ 40 := ⟨_, rfl⟩
  obtain ⟨E_bb, hE_bb⟩ : ∃ x : Nat, x = 40 * E_cd := ⟨_, rfl⟩
  obtain ⟨L_c, hL_c⟩ : ∃ x : Nat, x = Nat.log2 (C_cd + 1) + E_cd := ⟨_, rfl⟩
  obtain ⟨C_pow, hC_pow⟩ : ∃ x : Nat, x = 2 ^ ((60 * L_c + 821) * (Nat.log2 ops.maxOpSize + 1)) :=
    ⟨_, rfl⟩
  obtain ⟨E_pow, hE_pow⟩ : ∃ x : Nat, x = 60 * E_cd * (Nat.log2 ops.maxOpSize + 1) := ⟨_, rfl⟩
  obtain ⟨C_bal, hC_bal⟩ : ∃ x : Nat, x = bDepthAxSymC kk * C_pow * C_bb ^ 2 := ⟨_, rfl⟩
  obtain ⟨E_bal, hE_bal⟩ : ∃ x : Nat, x = E_pow + 2 * E_bb := ⟨_, rfl⟩
  obtain ⟨dm, hdm_eq⟩ : ∃ x : Nat, x = dtDepthMul kk := ⟨_, rfl⟩
  obtain ⟨da, hda_eq⟩ : ∃ x : Nat, x = dtDepthAdd kk sys.sound := ⟨_, rfl⟩
  obtain ⟨fm, hfm_eq⟩ : ∃ x : Nat, x = dtFormDepthMul ops := ⟨_, rfl⟩
  obtain ⟨fa, hfa_eq⟩ : ∃ x : Nat, x = dtFormDepthAdd kk sys.sound := ⟨_, rfl⟩
  refine ⟨dm * E_bal,
    dm * (Nat.log2 (C_bal + 1) + E_bal) + da,
    ops.maxOpDepth * (60 * E_cd) + fm * E_bal,
    ops.maxOpDepth * (60 * L_c + 820) + (bDepthAxFormC kk + ops.maxOpDepth) +
      fm * (Nat.log2 (C_bal + 1) + E_bal) + fa,
    dtSymBaseC kk sys.sound * (C_bal + 1) ^ dtSymExp kk,
    E_bal * dtSymExp kk, fun {φ} d => ?_⟩
  let N := d.dagSymbolSize + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  let dB := compileClosedDAGToBForm sys.sound d
  obtain ⟨π', hπ'_sz, hπ'_d⟩ := (logDepthFrege_p_simulates_frege dB).1
  let d_bal := compileBProofDepth ops kk π'
  let t := dagToTreeDivConq kk sys.sound d_bal
  refine ⟨t, ?_⟩
  have hcd : dB.dagSize + 2 ≤ C_cd * N ^ E_cd := hCD d
  have hcd1 : dB.dagSize + 1 ≤ C_cd * N ^ E_cd := Nat.le_trans (Nat.le_succ _) hcd
  have hπ_sz' : π'.dagSize ≤ C_bb * N ^ E_bb := by
    have hp := Nat.pow_le_pow_left hcd1 40
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm E_cd 40] at hp
    have hm := Nat.mul_le_mul_left (2 * 10 ^ 115) hp
    have h1 := Nat.le_trans hπ'_sz hm
    rw [← Nat.mul_assoc, ← hC_bb, ← hE_bb] at h1; exact h1
  have hlog_dB : Nat.log2 (dB.dagSize + 2) ≤ E_cd * Nat.log2 N + L_c := by
    have h0 := log2_le_mul_pow_bb hN1 hcd
    rw [Nat.add_assoc, ← hL_c] at h0; exact h0
  have hπ'_dN : π'.dagMaxDepth ≤ 60 * E_cd * Nat.log2 N + (60 * L_c + 820) := by
    have hm := Nat.mul_le_mul_left 60 hlog_dB
    rw [Nat.mul_add, ← Nat.mul_assoc] at hm
    exact Nat.le_trans hπ'_d (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right hm 820)
  have hpowM : ops.maxOpSize ^ (π'.dagMaxDepth + 1) ≤ C_pow * N ^ E_pow := by
    have hle : π'.dagMaxDepth + 1 ≤ (60 * E_cd) * Nat.log2 N + (60 * L_c + 821) := by
      clear * - hπ'_dN; omega
    have hp := Nat.le_trans (Nat.pow_le_pow_right (one_le_maxOpSize_bb ops) hle)
      (pow_log2_poly ops.maxOpSize (60 * E_cd) (60 * L_c + 821) N hN1)
    rwa [← hC_pow, ← hE_pow] at hp
  have hsq : π'.dagSize ^ 2 ≤ C_bb ^ 2 * N ^ (2 * E_bb) := by
    have h2 := Nat.pow_le_pow_left hπ_sz' 2
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm E_bb 2] at h2; exact h2
  have hbal_b := compileBProofDepth_bounds ops kk π'
  have hbal_sz : d_bal.dagSymbolSize ≤ C_bal * N ^ E_bal := by
    have h := mul_pow_pack_bb hbal_b.1 hpowM hsq
    rwa [← hC_bal, ← hE_bal] at h
  have hbal_lin : d_bal.dagLines ≤ C_bal * N ^ E_bal :=
    Nat.le_trans d_bal.dagLines_le_dagSymbolSize hbal_sz
  have hlog_bal : Nat.log2 d_bal.dagLines ≤ E_bal * Nat.log2 N + (Nat.log2 (C_bal + 1) + E_bal) := by
    have h0 := log2_le_mul_pow_bb hN1 hbal_lin
    rwa [Nat.add_assoc] at h0
  have ht_b := dagToTreeDivConq_bounds kk sys.sound d_bal
  refine ⟨?_, ?_, ?_⟩
  · have hdm := Nat.mul_le_mul_left dm hlog_bal
    rw [Nat.mul_add, ← Nat.mul_assoc] at hdm
    dsimp only [N] at hdm
    refine Nat.le_trans ht_b.1 ?_
    rw [← hdm_eq, ← hda_eq]
    clear * - hdm; omega
  · have hfm := Nat.mul_le_mul_left fm hlog_bal
    rw [Nat.mul_add, ← Nat.mul_assoc] at hfm
    have hop := Nat.mul_le_mul_left ops.maxOpDepth hπ'_dN
    rw [Nat.mul_add, ← Nat.mul_assoc] at hop
    dsimp only [N] at hfm hop
    have hd2 : d_bal.dagMaxDepth ≤ ops.maxOpDepth * π'.dagMaxDepth + (bDepthAxFormC kk + ops.maxOpDepth) :=
      hbal_b.2
    refine Nat.le_trans ht_b.2.1 ?_
    rw [← hfm_eq, ← hfa_eq, Nat.add_mul]
    clear * - hfm hop hd2; omega
  · have ht3 : t.treeSymbolSize ≤ dtSymBaseC kk sys.sound * (d_bal.dagSymbolSize + 1) ^ dtSymExp kk :=
      ht_b.2.2
    exact Nat.le_trans ht3 (poly_comp_bound hN1 hbal_sz)

end TreeFregeAndLogDepth

/-! ## Section 2: Fitch-Style Nested Deduction Frege (`DeductionFregeDeriv`) and Soundness -/

section DeductionFregeCore

/-- Single justification rule in a Fitch-style nested hypothetical-box Deduction Frege proof:
- `hyp j`: global hypothesis `Γ[j]`, usable at any box nesting depth;
- `assume`: open a new hypothetical sub-box assuming this line's formula (pushes step index `k`);
- `rule rIdx σ premIdxs`: apply schematic Frege rule `R[rIdx]` with substitution `σ` to earlier
  in-scope lines;
- `discharge bodyIdx`: discharge the innermost open box (opened at `openIdx` with assumption `A`):
  given an earlier in-scope line `bodyIdx` proving `C` inside that box, conclude `ops.imp A C`
  in the parent box. -/
inductive DeductionJust (B : ConnectiveSig) where
  | hyp (j : Nat)
  | assume
  | rule (rIdx : Nat) (σ : Nat → BasisForm B) (premIdxs : List Nat)
  | discharge (bodyIdx : Nat)

/-- Single line of a Fitch-style nested Deduction Frege proof. -/
structure DeductionFregeLine (B : ConnectiveSig) where
  formula : BasisForm B
  just : DeductionJust B

/-- Compute the active box stack (outermost-first list of open `.assume` line indices) in effect
at each line `0 .. lines.length - 1` of a Deduction Frege proof, together with the outgoing stack
after each step. -/
def dedStacksAux {B : ConnectiveSig} :
    List (DeductionFregeLine B) → Nat → List Nat → List (List Nat)
  | [], _, _ => []
  | l :: ls, k, cur =>
      match l.just with
      | .hyp _ => cur :: dedStacksAux ls (k + 1) cur
      | .assume => (cur ++ [k]) :: dedStacksAux ls (k + 1) (cur ++ [k])
      | .rule _ _ _ => cur :: dedStacksAux ls (k + 1) cur
      | .discharge _ => cur.dropLast :: dedStacksAux ls (k + 1) cur.dropLast

/-- Per-line active box stack table for a list of `DeductionFregeLine B`. -/
def dedLineStacks {B : ConnectiveSig} (lines : List (DeductionFregeLine B)) : List (List Nat) :=
  dedStacksAux lines 0 []

/-- Exact length preservation of `dedStacksAux`. -/
theorem dedStacksAux_length {B : ConnectiveSig} :
    ∀ (ls : List (DeductionFregeLine B)) (k : Nat) (cur : List Nat),
      (dedStacksAux ls k cur).length = ls.length
  | [], _, _ => rfl
  | l :: ls, k, cur => by
      cases hj : l.just <;> simp [dedStacksAux, hj, dedStacksAux_length ls]

/-- Exact length preservation of `dedLineStacks`. -/
@[simp] theorem dedLineStacks_length {B : ConnectiveSig} (lines : List (DeductionFregeLine B)) :
    (dedLineStacks lines).length = lines.length :=
  dedStacksAux_length lines 0 []

/-- Incoming box stack immediately before line `k` (empty before line `0`, otherwise `stacks[k - 1]`). -/
def dedIncomingStack {B : ConnectiveSig} (lines : List (DeductionFregeLine B)) (k : Nat) : List Nat :=
  match k with
  | 0 => []
  | k' + 1 => (dedLineStacks lines).getD k' []

/-- Active box stack in scope at line `k`. -/
def dedBoxStackAt {B : ConnectiveSig} (lines : List (DeductionFregeLine B)) (k : Nat) : List Nat :=
  (dedLineStacks lines).getD k []

/-- Decidable local validity check for line `k` of a Fitch-style nested Deduction Frege proof over
`(B, R, ops, Γ)`. -/
def DeductionFregeLine.validAt {B : ConnectiveSig} (R : List (FregeRule B)) (ops : BasisOps B)
    (Γ : List (BasisForm B)) (lines : List (DeductionFregeLine B)) (k : Nat) : Bool :=
  let inSt := dedIncomingStack lines k
  match lines[k]? with
  | none => false
  | some ln =>
      match ln.just with
      | .hyp j =>
          match Γ[j]? with
          | some g => decide (ln.formula = g)
          | none => false
      | .assume => true
      | .rule rIdx σ premIdxs =>
          match R[rIdx]? with
          | none => false
          | some r =>
              decide (ln.formula = r.concl.subst σ) &&
              decide (premIdxs.length = r.prems.length) &&
              premIdxs.all (fun p => decide (p < k) && (dedBoxStackAt lines p).isPrefixOf inSt) &&
              (premIdxs.zip r.prems).all (fun (p, prem) =>
                match lines[p]? with
                | some pl => decide (pl.formula = prem.subst σ)
                | none => false)
      | .discharge bodyIdx =>
          match inSt.getLast? with
          | none => false
          | some openIdx =>
              decide (bodyIdx < k) &&
              (dedBoxStackAt lines bodyIdx).isPrefixOf inSt &&
              match lines[openIdx]?, lines[bodyIdx]? with
              | some ol, some bl => decide (ln.formula = ops.imp ol.formula bl.formula)
              | _, _ => false

/-- Fitch-style nested hypothetical-box **Deduction Frege** derivation over arbitrary basis `B`,
rule set `R`, derived implication `ops.imp`, global hypotheses `Γ`, and closed-box conclusion `φ`. -/
structure DeductionFregeDeriv (B : ConnectiveSig) (R : List (FregeRule B)) (ops : BasisOps B)
    (Γ : List (BasisForm B)) (φ : BasisForm B) where
  lines : List (DeductionFregeLine B)
  outIdx : Nat
  out_lt : outIdx < lines.length
  out_eq : (lines[outIdx]'out_lt).formula = φ
  out_closed : dedBoxStackAt lines outIdx = []
  valid : ∀ k : Nat, k < lines.length → DeductionFregeLine.validAt R ops Γ lines k = true

/-- Closed Deduction Frege proof (`Γ = []`). -/
abbrev DeductionFregeProof (B : ConnectiveSig) (R : List (FregeRule B)) (ops : BasisOps B)
    (φ : BasisForm B) :=
  DeductionFregeDeriv B R ops [] φ

namespace DeductionFregeDeriv

/-- Proof-line count (`≥ 1`) of a `DeductionFregeDeriv`. -/
def dedLines {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ) : Nat :=
  d.lines.length

/-- Total symbol size (sum of AST sizes across all lines) of a `DeductionFregeDeriv`. -/
def dedSymbolSize {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ) : Nat :=
  (d.lines.map (fun l => l.formula.formSize)).sum

/-- Maximum hypothetical-box nesting depth reached anywhere in a `DeductionFregeDeriv`. -/
def dedMaxBoxDepth {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ) : Nat :=
  ((dedLineStacks d.lines).map List.length).foldl max 0

/-- Every `DeductionFregeDeriv` has at least `1` line. -/
theorem dedLines_pos {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ) :
    1 ≤ d.dedLines :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) d.out_lt

/-- Line count never exceeds total symbol size (`d.dedLines ≤ d.dedSymbolSize`). -/
theorem dedLines_le_dedSymbolSize {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ) :
    d.dedLines ≤ d.dedSymbolSize := by
  dsimp only [dedLines, dedSymbolSize]
  have go : ∀ ls : List (DeductionFregeLine B),
      ls.length ≤ (ls.map fun l => l.formula.formSize).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons x xs ih =>
        have hx := x.formula.formSize_pos
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  exact go d.lines

end DeductionFregeDeriv

private theorem dedStacksAux_step {B : ConnectiveSig} :
    ∀ (ls : List (DeductionFregeLine B)) (base : Nat) (cur : List Nat) (k : Nat)
      (hk : k < ls.length),
      let prev := match k with
        | 0 => cur
        | k' + 1 => (dedStacksAux ls base cur).getD k' []
      let nxt := match (ls[k]'hk).just with
        | .hyp _ => prev
        | .assume => prev ++ [base + k]
        | .rule _ _ _ => prev
        | .discharge _ => prev.dropLast
      (dedStacksAux ls base cur).getD k [] = nxt
  | [], _, _, _, hk => by cases hk
  | l :: ls, base, cur, 0, _ => by
      cases hj : l.just <;> simp [dedStacksAux, hj]
  | l :: ls, base, cur, k + 1, hk => by
      have hk' : k < ls.length := Nat.lt_of_succ_lt_succ hk
      cases hj : l.just
      · have ih := dedStacksAux_step ls (base + 1) cur k hk'
        cases k with
        | zero => simpa [dedStacksAux, hj, Nat.add_assoc] using ih
        | succ m => simpa [dedStacksAux, hj, Nat.add_assoc, Nat.add_comm 1] using ih
      · have ih := dedStacksAux_step ls (base + 1) (cur ++ [base]) k hk'
        cases k with
        | zero => simpa [dedStacksAux, hj, Nat.add_assoc] using ih
        | succ m => simpa [dedStacksAux, hj, Nat.add_assoc, Nat.add_comm 1] using ih
      · have ih := dedStacksAux_step ls (base + 1) cur k hk'
        cases k with
        | zero => simpa [dedStacksAux, hj, Nat.add_assoc] using ih
        | succ m => simpa [dedStacksAux, hj, Nat.add_assoc, Nat.add_comm 1] using ih
      · have ih := dedStacksAux_step ls (base + 1) cur.dropLast k hk'
        cases k with
        | zero => simpa [dedStacksAux, hj, Nat.add_assoc] using ih
        | succ m => simpa [dedStacksAux, hj, Nat.add_assoc, Nat.add_comm 1] using ih

/-- Exact recurrence for `dedBoxStackAt lines k` in terms of `dedIncomingStack lines k`. -/
theorem dedBoxStackAt_eq {B : ConnectiveSig} (lines : List (DeductionFregeLine B))
    {k : Nat} (hk : k < lines.length) :
    dedBoxStackAt lines k =
      match (lines[k]'hk).just with
      | .hyp _ => dedIncomingStack lines k
      | .assume => dedIncomingStack lines k ++ [k]
      | .rule _ _ _ => dedIncomingStack lines k
      | .discharge _ => (dedIncomingStack lines k).dropLast := by
  have h := dedStacksAux_step lines 0 [] k hk
  cases k with
  | zero => simpa [dedBoxStackAt, dedIncomingStack, dedLineStacks] using h
  | succ k' => simpa [dedBoxStackAt, dedIncomingStack, dedLineStacks] using h

private theorem dedStacksAux_elems_lt {B : ConnectiveSig} :
    ∀ (ls : List (DeductionFregeLine B)) (base : Nat) (cur : List Nat)
      (_hcur : ∀ a ∈ cur, a < base) (k : Nat) (_hk : k < ls.length) (a : Nat),
      a ∈ (dedStacksAux ls base cur).getD k [] → a ≤ base + k
  | [], _, _, _, _, hk, _, _ => by cases hk
  | l :: ls, base, cur, hcur, 0, _, a, ha => by
      cases hj : l.just <;> simp only [dedStacksAux, hj, List.getD_cons_zero] at ha
      · exact Nat.le_of_lt (by simpa using hcur a ha)
      · rcases List.mem_append.mp ha with hc | hs
        · exact Nat.le_of_lt (by simpa using hcur a hc)
        · simp only [List.mem_singleton] at hs; omega
      · exact Nat.le_of_lt (by simpa using hcur a ha)
      · exact Nat.le_of_lt (by simpa using hcur a (List.dropLast_subset cur ha))
  | l :: ls, base, cur, hcur, k + 1, hk, a, ha => by
      have hk' : k < ls.length := Nat.lt_of_succ_lt_succ hk
      cases hj : l.just <;> simp only [dedStacksAux, hj, List.getD_cons_succ] at ha
      · have ih := dedStacksAux_elems_lt ls (base + 1) cur
          (fun b hb => Nat.lt_trans (hcur b hb) (Nat.lt_succ_self _)) k hk' a ha
        omega
      · have ih := dedStacksAux_elems_lt ls (base + 1) (cur ++ [base]) (fun b hb => by
          rcases List.mem_append.mp hb with hc | hs
          · exact Nat.lt_trans (hcur b hc) (Nat.lt_succ_self _)
          · simp only [List.mem_singleton] at hs; omega) k hk' a ha
        omega
      · have ih := dedStacksAux_elems_lt ls (base + 1) cur
          (fun b hb => Nat.lt_trans (hcur b hb) (Nat.lt_succ_self _)) k hk' a ha
        omega
      · have ih := dedStacksAux_elems_lt ls (base + 1) cur.dropLast
          (fun b hb => Nat.lt_trans (hcur b (List.dropLast_subset cur hb)) (Nat.lt_succ_self _))
          k hk' a ha
        omega

/-- Every box index recorded in `dedBoxStackAt lines k` is `≤ k` (and `< lines.length`). -/
theorem mem_dedBoxStackAt_le {B : ConnectiveSig} (lines : List (DeductionFregeLine B))
    {k : Nat} (hk : k < lines.length) {a : Nat} (ha : a ∈ dedBoxStackAt lines k) :
    a ≤ k := by
  have h := dedStacksAux_elems_lt lines 0 [] (fun _ h => by cases h) k hk a ha
  omega

/-- Every box index in `dedIncomingStack lines k` is strictly `< k`. -/
theorem mem_dedIncomingStack_lt {B : ConnectiveSig} (lines : List (DeductionFregeLine B))
    {k : Nat} (hk : k < lines.length) {a : Nat} (ha : a ∈ dedIncomingStack lines k) :
    a < k := by
  cases k with
  | zero => simp [dedIncomingStack] at ha
  | succ k' =>
      have hk' : k' < lines.length := Nat.lt_of_succ_lt hk
      have h := mem_dedBoxStackAt_le lines hk' ha
      omega

/-- **Choice-Free Semantic Soundness of Nested Deduction Frege (`deductionFrege_sound`):**
Every line derived in a `DeductionFregeDeriv B R ops Γ φ` over a sound rule set `R` is semantically
entailed by `Γ` together with its currently active box assumptions; hence the closed-box output
`φ` is semantically entailed by `Γ`. -/
theorem deductionFrege_sound {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (hsound : ruleSetSound R) {Γ : List (BasisForm B)} {φ : BasisForm B}
    (d : DeductionFregeDeriv B R ops Γ φ) (ρ : Nat → Bool)
    (hΓ : ∀ g ∈ Γ, g.eval ρ = true) :
    φ.eval ρ = true := by
  have hinv : ∀ k (hk : k < d.lines.length),
      (∀ a ∈ dedBoxStackAt d.lines k,
        ∀ ha : a < d.lines.length, (d.lines[a]'ha).formula.eval ρ = true) →
      (d.lines[k]'hk).formula.eval ρ = true := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro hk hbox
        have hval := d.valid k hk
        dsimp only [DeductionFregeLine.validAt] at hval
        rw [List.getElem?_eq_getElem hk] at hval
        dsimp only at hval
        have hst_eq := dedBoxStackAt_eq d.lines hk
        cases hjust : (d.lines[k]'hk).just with
        | hyp j =>
            rw [hjust] at hval; dsimp only at hval
            cases hgj : Γ[j]? with
            | none => rw [hgj] at hval; cases hval
            | some g =>
                rw [hgj] at hval; dsimp only at hval
                have heq : (d.lines[k]'hk).formula = g := of_decide_eq_true hval
                rw [heq]; exact hΓ g (List.mem_of_getElem? hgj)
        | assume =>
            rw [hjust] at hst_eq
            have hmem : k ∈ dedBoxStackAt d.lines k := by
              rw [hst_eq]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
            exact hbox k hmem hk
        | rule rIdx σ premIdxs =>
            rw [hjust] at hval hst_eq; dsimp only at hval
            cases hr : R[rIdx]? with
            | none => rw [hr] at hval; cases hval
            | some r =>
                rw [hr] at hval; dsimp only at hval
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
                rcases hval with ⟨⟨⟨hconcl, hplen⟩, hall_p⟩, hall_eq⟩
                rw [hconcl, BasisForm.eval_subst]
                refine hsound r (List.mem_of_getElem? hr) (fun v => (σ v).eval ρ) ?_
                intro prem hprem
                rw [← BasisForm.eval_subst]
                obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hprem
                have hmp : m < premIdxs.length := hplen.symm ▸ hm
                let p := premIdxs[m]'hmp
                have hp_chk := hall_p p (List.getElem_mem hmp)
                simp only [List.isPrefixOf_iff_prefix] at hp_chk
                have hp_lt : p < k := hp_chk.1
                have hp_len : p < d.lines.length := Nat.lt_trans hp_lt hk
                have hp_pref : dedBoxStackAt d.lines p <+: dedBoxStackAt d.lines k := by
                  rw [hst_eq]; exact hp_chk.2
                have hz : (p, r.prems[m]'hm) ∈ premIdxs.zip r.prems := by
                  let z := premIdxs.zip r.prems
                  have hzl : m < z.length := by simp [z, hplen, hm]
                  have hzg : z[m]'hzl = (p, r.prems[m]'hm) := List.getElem_zip
                  exact hzg ▸ List.getElem_mem hzl
                have hpeq := hall_eq (p, r.prems[m]'hm) hz
                dsimp only at hpeq
                rw [List.getElem?_eq_getElem hp_len] at hpeq; dsimp only at hpeq
                rw [← of_decide_eq_true hpeq]
                exact ih p hp_lt hp_len (fun a ha ha_len => hbox a (hp_pref.subset ha) ha_len)
        | discharge bodyIdx =>
            rw [hjust] at hval hst_eq; dsimp only at hval
            cases hlast : (dedIncomingStack d.lines k).getLast? with
            | none => rw [hlast] at hval; cases hval
            | some openIdx =>
                rw [hlast] at hval; dsimp only at hval
                have hne : dedIncomingStack d.lines k ≠ [] := by
                  intro he; rw [he] at hlast; cases hlast
                have hsplit : dedIncomingStack d.lines k =
                    (dedIncomingStack d.lines k).dropLast ++ [openIdx] := by
                  have hgl := List.getLast?_eq_some_getLast hne
                  rw [hlast] at hgl
                  have ho : openIdx = (dedIncomingStack d.lines k).getLast hne :=
                    Option.some.inj hgl
                  rw [ho]; exact (List.dropLast_append_getLast hne).symm
                have hopen_mem : openIdx ∈ dedIncomingStack d.lines k := by
                  rw [hsplit]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
                have hopen_lt : openIdx < d.lines.length :=
                  Nat.lt_trans (mem_dedIncomingStack_lt d.lines hk hopen_mem) hk
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix] at hval
                rcases hval with ⟨⟨hbody_lt, hbody_pref⟩, hform_chk⟩
                have hbody_len : bodyIdx < d.lines.length := Nat.lt_trans hbody_lt hk
                rw [List.getElem?_eq_getElem hopen_lt, List.getElem?_eq_getElem hbody_len] at hform_chk
                dsimp only at hform_chk
                rw [of_decide_eq_true hform_chk, BasisOps.eval_imp]
                cases hA : (d.lines[openIdx]'hopen_lt).formula.eval ρ
                · rfl
                · have hC : (d.lines[bodyIdx]'hbody_len).formula.eval ρ = true := by
                    refine ih bodyIdx hbody_lt hbody_len (fun a ha ha_len => ?_)
                    have ha_in : a ∈ dedIncomingStack d.lines k := hbody_pref.subset ha
                    rw [hsplit] at ha_in
                    rcases List.mem_append.mp ha_in with hpar | hsing
                    · exact hbox a (hst_eq.symm ▸ hpar) ha_len
                    · simp only [List.mem_singleton] at hsing
                      subst hsing; exact hA
                  rw [hC]; rfl
  rw [← d.out_eq]
  exact hinv d.outIdx d.out_lt (fun a ha _ => by rw [d.out_closed] at ha; cases ha)

/-- Embed any `DAGFregeDeriv B R Γ φ` into `DeductionFregeDeriv B R ops Γ φ` with zero box-nesting
depth and identical line count and symbol size. -/
def dagToDeduction {B : ConnectiveSig} {R : List (FregeRule B)} (ops : BasisOps B)
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) :
    DeductionFregeDeriv B R ops Γ φ :=
  let conv : DAGFregeLine B → DeductionFregeLine B := fun l =>
    { formula := l.formula
      just := match l.just with
        | .hyp j => .hyp j
        | .rule rIdx σ ps => .rule rIdx σ ps }
  have hstacks_nil : ∀ (ls : List (DAGFregeLine B)) (base : Nat),
      dedStacksAux (ls.map conv) base [] = List.replicate ls.length [] := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro base
        cases hj : x.just <;> simp [conv, hj, dedStacksAux, ih, List.replicate_succ]
  have hst_empty : ∀ k, dedBoxStackAt (d.lines.map conv) k = [] := fun k => by
    dsimp only [dedBoxStackAt, dedLineStacks]; rw [hstacks_nil d.lines 0]
    rw [List.getD_eq_getElem?_getD]
    by_cases hk : k < d.lines.length
    · rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem_replicate]; rfl
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  { lines := d.lines.map conv
    outIdx := d.outIdx
    out_lt := by simpa using d.out_lt
    out_eq := by simp [conv, d.out_eq]
    out_closed := hst_empty d.outIdx
    valid := fun k hk => by
      have hk' : k < d.lines.length := by simpa using hk
      have hv := d.valid k hk'
      dsimp only [DAGFregeLine.validAt] at hv
      dsimp only [DeductionFregeLine.validAt]
      rw [List.getElem?_eq_getElem hk'] at hv
      rw [List.getElem?_map, List.getElem?_eq_getElem hk']
      dsimp only [Option.map_some, conv] at hv ⊢
      cases hj : (d.lines[k]'hk').just with
      | hyp j => rw [hj] at hv; exact hv
      | rule rIdx σ ps =>
          rw [hj] at hv; dsimp only at hv ⊢
          cases hr : R[rIdx]? with
          | none => rw [hr] at hv; cases hv
          | some r =>
              rw [hr] at hv; dsimp only at hv ⊢
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv ⊢
              rcases hv with ⟨⟨⟨heq, hlen⟩, hlt⟩, hprems⟩
              refine ⟨⟨⟨heq, hlen⟩, fun p hp => ?_⟩, fun ⟨p, prem⟩ hzip => ?_⟩
              · rw [hst_empty p]; simp [hlt p hp]
              · have hpc := hprems (p, prem) hzip
                have hp_lt : p < d.lines.length := Nat.lt_trans (hlt p (List.of_mem_zip hzip).1) hk'
                rw [List.getElem?_eq_getElem hp_lt] at hpc
                rw [List.getElem?_map, List.getElem?_eq_getElem hp_lt]
                exact hpc }

/-- Exact line-count, symbol-size, and zero box-depth preservation of `dagToDeduction`. -/
theorem dagToDeduction_metrics {B : ConnectiveSig} {R : List (FregeRule B)} (ops : BasisOps B)
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DAGFregeDeriv B R Γ φ) :
    (dagToDeduction ops d).dedLines = d.dagLines ∧
    (dagToDeduction ops d).dedSymbolSize = d.dagSymbolSize ∧
    (dagToDeduction ops d).dedMaxBoxDepth = 0 := by
  refine ⟨by simp [dagToDeduction, DeductionFregeDeriv.dedLines, DAGFregeDeriv.dagLines],
    by simp [dagToDeduction, DeductionFregeDeriv.dedSymbolSize, DAGFregeDeriv.dagSymbolSize,
      List.map_map, Function.comp_def], ?_⟩
  dsimp only [dagToDeduction, DeductionFregeDeriv.dedMaxBoxDepth]
  have hrep : dedLineStacks (d.lines.map fun l =>
      ({ formula := l.formula
         just := match l.just with
           | .hyp j => .hyp j
           | .rule rIdx σ ps => .rule rIdx σ ps } : DeductionFregeLine B)) =
      List.replicate d.lines.length [] := by
    have go : ∀ (ls : List (DAGFregeLine B)) (base : Nat),
        dedStacksAux (ls.map fun l =>
          ({ formula := l.formula
             just := match l.just with
               | .hyp j => .hyp j
               | .rule rIdx σ ps => .rule rIdx σ ps } : DeductionFregeLine B)) base [] =
          List.replicate ls.length [] := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons x xs ih => intro base; cases hj : x.just <;> simp [hj, dedStacksAux, ih, List.replicate_succ]
    exact go d.lines 0
  rw [hrep]
  have hz : ∀ n : Nat, ((List.replicate n ([] : List Nat)).map List.length).foldl max 0 = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ m ih => simpa [List.replicate_succ] using ih
  exact hz d.lines.length

end DeductionFregeCore

/-! ## Section 3: Balanced-Stack Deduction Elimination (`O(L log k)` Lines, Poly Symbols) -/

section DeductionEliminationCompiler

private theorem lt_two_pow_log2_succ_any (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  cases n with
  | zero => decide
  | succ m => exact lt_two_pow_log2_succ (Nat.succ_pos m)

private theorem foldl_max_ge_init_ded : ∀ (xs : List Nat) (init : Nat),
    init ≤ xs.foldl max init
  | [], _ => Nat.le_refl _
  | y :: ys, init =>
      Nat.le_trans (Nat.le_max_left init y) (foldl_max_ge_init_ded ys (max init y))

private theorem mem_le_foldl_max_ded : ∀ (xs : List Nat) (init x : Nat),
    x ∈ xs → x ≤ xs.foldl max init
  | [], _, _, h => by cases h
  | y :: ys, init, x, h => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hys
      · exact Nat.le_trans (Nat.le_max_right init x) (foldl_max_ge_init_ded ys (max init x))
      · exact mem_le_foldl_max_ded ys (max init y) x hys

private theorem dedStacksAux_len_le {B : ConnectiveSig} :
    ∀ (ls : List (DeductionFregeLine B)) (base : Nat) (cur : List Nat) (st : List Nat),
      st ∈ dedStacksAux ls base cur → st.length ≤ cur.length + ls.length
  | [], _, _, _, h => by cases h
  | l :: ls, base, cur, st, h => by
      cases hj : l.just <;> simp only [dedStacksAux, hj, List.mem_cons] at h
      · rcases h with rfl | htl
        · simp
        · have ih := dedStacksAux_len_le ls (base + 1) cur st htl; simp; omega
      · rcases h with rfl | htl
        · simp
        · have ih := dedStacksAux_len_le ls (base + 1) (cur ++ [base]) st htl
          simp only [List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
      · rcases h with rfl | htl
        · simp
        · have ih := dedStacksAux_len_le ls (base + 1) cur st htl; simp; omega
      · rcases h with rfl | htl
        · simp only [List.length_dropLast, List.length_cons]; omega
        · have ih := dedStacksAux_len_le ls (base + 1) cur.dropLast st htl
          simp only [List.length_dropLast, List.length_cons] at ih ⊢; omega

/-- Active box stack length at any line never exceeds `d.dedMaxBoxDepth`. -/
theorem dedBoxStackAt_len_le_maxBoxDepth {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} {Γ : List (BasisForm B)} {φ : BasisForm B}
    (d : DeductionFregeDeriv B R ops Γ φ) {k : Nat} (hk : k < d.lines.length) :
    (dedBoxStackAt d.lines k).length ≤ d.dedMaxBoxDepth := by
  let stks := dedLineStacks d.lines
  have hk' : k < stks.length := by dsimp only [stks]; rw [dedLineStacks_length]; exact hk
  have hget : dedBoxStackAt d.lines k = stks[k]'hk' := by
    dsimp only [dedBoxStackAt, stks]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; rfl
  rw [hget]
  exact mem_le_foldl_max_ded _ 0 _ (List.mem_map.mpr ⟨_, List.getElem_mem hk', rfl⟩)

/-- Incoming box stack length at any line never exceeds `d.dedMaxBoxDepth`. -/
theorem dedIncomingStack_len_le_maxBoxDepth {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} {Γ : List (BasisForm B)} {φ : BasisForm B}
    (d : DeductionFregeDeriv B R ops Γ φ) {k : Nat} (hk : k < d.lines.length) :
    (dedIncomingStack d.lines k).length ≤ d.dedMaxBoxDepth := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k' => exact dedBoxStackAt_len_le_maxBoxDepth d (Nat.lt_of_succ_lt hk)

/-- Maximum box nesting depth never exceeds the proof's line count (`dedMaxBoxDepth ≤ dedLines`). -/
theorem dedMaxBoxDepth_le_dedLines {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} {Γ : List (BasisForm B)} {φ : BasisForm B}
    (d : DeductionFregeDeriv B R ops Γ φ) :
    d.dedMaxBoxDepth ≤ d.dedLines := by
  dsimp only [DeductionFregeDeriv.dedMaxBoxDepth, DeductionFregeDeriv.dedLines]
  have go : ∀ (xs : List Nat) (init : Nat),
      init ≤ d.lines.length → (∀ x ∈ xs, x ≤ d.lines.length) →
      xs.foldl max init ≤ d.lines.length := by
    intro xs
    induction xs with
    | nil => intro init h _; exact h
    | cons y ys ih =>
        intro init hi hall
        simp only [List.foldl_cons]
        exact ih (max init y) (Nat.max_le.mpr ⟨hi, hall y List.mem_cons_self⟩)
          (fun x hx => hall x (List.mem_cons_of_mem _ hx))
  refine go _ 0 (Nat.zero_le _) ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨st, hst, rfl⟩
  have h := dedStacksAux_len_le d.lines 0 [] st hst
  simpa using h

/-- Formula stored at slot `i` of a hypothetical box stack `st` (defaulting to `ops.topF`). -/
def stackSlotForm {B : ConnectiveSig} (ops : BasisOps B) (lines : List (DeductionFregeLine B))
    (st : List Nat) (i : Nat) : BasisForm B :=
  match st[i]? with
  | none => ops.topF
  | some idx =>
      match lines[idx]? with
      | none => ops.topF
      | some l => l.formula

/-- Fixed-height `h` balanced conjunction tree encoding the active box stack `st`. -/
def stackTree {B : ConnectiveSig} (ops : BasisOps B) (lines : List (DeductionFregeLine B))
    (h : Nat) (st : List Nat) : BasisForm B :=
  maskTree ops (stackSlotForm ops lines st) h 0 st.length

private theorem stackTree_nil {B : ConnectiveSig} (ops : BasisOps B)
    (lines : List (DeductionFregeLine B)) (h : Nat) :
    stackTree ops lines h [] = allTopTree ops h :=
  maskTree_eq_allTopTree ops _ h 0 0 (Nat.zero_le _)

private theorem stackSlotForm_prefix_eq {B : ConnectiveSig} (ops : BasisOps B)
    (lines : List (DeductionFregeLine B)) {st₁ st₂ : List Nat} (hp : st₁ <+: st₂)
    {i : Nat} (hi : i < st₁.length) :
    stackSlotForm ops lines st₁ i = stackSlotForm ops lines st₂ i := by
  obtain ⟨rest, rfl⟩ := hp
  dsimp only [stackSlotForm]
  rw [List.getElem?_append_left hi]

private theorem formSize_line_le_dedSym {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} {Γ : List (BasisForm B)} {φ : BasisForm B}
    (d : DeductionFregeDeriv B R ops Γ φ) {l : DeductionFregeLine B} (hl : l ∈ d.lines) :
    l.formula.formSize ≤ d.dedSymbolSize := by
  dsimp only [DeductionFregeDeriv.dedSymbolSize]
  have go : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → x ≤ xs.sum := by
    intro xs; induction xs with
    | nil => intro _ h; cases h
    | cons y ys ih =>
        intro x h; simp only [List.sum_cons]
        rcases List.mem_cons.mp h with rfl | hys
        · exact Nat.le_add_right _ _
        · exact Nat.le_trans (ih hys) (Nat.le_add_left _ _)
  exact go (List.mem_map.mpr ⟨l, hl, rfl⟩)

private theorem formSize_stackSlotForm_le {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} {Γ : List (BasisForm B)} {φ : BasisForm B}
    (d : DeductionFregeDeriv B R ops Γ φ) (st : List Nat) (i : Nat) :
    (stackSlotForm ops d.lines st i).formSize ≤ d.dedSymbolSize + ops.maxOpSize := by
  have htop : ops.topF.formSize ≤ ops.maxOpSize := by dsimp only [BasisOps.maxOpSize]; omega
  dsimp only [stackSlotForm]
  cases hst : st[i]? with
  | none => dsimp only; omega
  | some idx =>
      dsimp only
      cases hl : d.lines[idx]? with
      | none => dsimp only; omega
      | some ln =>
          dsimp only
          have h1 := formSize_line_le_dedSym d (List.mem_of_getElem? hl)
          omega

private theorem slotSizeSum_le_pow_mul {B : ConnectiveSig} (ops : BasisOps B)
    (f : Nat → BasisForm B) (B_slot : Nat) (hf : ∀ i, (f i).formSize ≤ B_slot)
    (htop : ops.topF.formSize ≤ B_slot) :
    ∀ (r lo k : Nat), slotSizeSum ops f r lo k ≤ 2 ^ r * B_slot
  | 0, lo, k => by
      simp only [slotSizeSum, Nat.pow_zero, Nat.one_mul]
      split_ifs
      · exact hf lo
      · exact htop
  | r + 1, lo, k => by
      simp only [slotSizeSum]
      have hL := slotSizeSum_le_pow_mul ops f B_slot hf htop r lo k
      have hR := slotSizeSum_le_pow_mul ops f B_slot hf htop r (lo + 2 ^ r) k
      have hsum := Nat.add_le_add hL hR
      rw [← Nat.add_mul, ← Nat.two_mul, ← Nat.pow_succ'] at hsum
      exact hsum

private def dedStackM {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ)
    (h : Nat) : Nat :=
  (2 * ops.maxOpSize) ^ h * (d.dedSymbolSize + ops.maxOpSize)

private theorem one_le_dedStackM {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ) (h : Nat) :
    1 ≤ dedStackM d h := by
  have h1 : 1 ≤ 2 * ops.maxOpSize := by have := one_le_maxOpSize_bb ops; omega
  have h2 : 1 ≤ d.dedSymbolSize + ops.maxOpSize := by have := one_le_maxOpSize_bb ops; omega
  exact Nat.mul_pos (Nat.pow_pos h1) h2

private theorem formSize_maskTree_stack_le {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} {Γ : List (BasisForm B)} {φ : BasisForm B}
    (d : DeductionFregeDeriv B R ops Γ φ) {h r : Nat} (hr : r ≤ h)
    (st : List Nat) (lo k : Nat) :
    (maskTree ops (stackSlotForm ops d.lines st) r lo k).formSize ≤ dedStackM d h := by
  have htop : ops.topF.formSize ≤ d.dedSymbolSize + ops.maxOpSize := by
    dsimp only [BasisOps.maxOpSize]; omega
  have h1 := formSize_maskTree_le ops (stackSlotForm ops d.lines st) r lo k
  have h2 := slotSizeSum_le_pow_mul ops (stackSlotForm ops d.lines st)
    (d.dedSymbolSize + ops.maxOpSize) (formSize_stackSlotForm_le d st) htop r lo k
  have h3 := Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)
  have hpow : ops.maxOpSize ^ r * 2 ^ r = (2 * ops.maxOpSize) ^ r := by
    rw [Nat.mul_pow, Nat.mul_comm]
  rw [← Nat.mul_assoc, hpow] at h3
  have hbase : 1 ≤ 2 * ops.maxOpSize := by have := one_le_maxOpSize_bb ops; omega
  exact Nat.le_trans h3 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hbase hr))

private theorem formSize_allTopTree_le {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} {Γ : List (BasisForm B)} {φ : BasisForm B}
    (d : DeductionFregeDeriv B R ops Γ φ) {h r : Nat} (hr : r ≤ h) :
    (allTopTree ops r).formSize ≤ dedStackM d h := by
  have heq : allTopTree ops r = maskTree ops (stackSlotForm ops d.lines []) r 0 0 :=
    (maskTree_eq_allTopTree ops _ r 0 0 (Nat.zero_le _)).symm
  rw [heq]; exact formSize_maskTree_stack_le d hr [] 0 0

private theorem formSize_topF_le_dedStackM {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} {Γ : List (BasisForm B)} {φ : BasisForm B}
    (d : DeductionFregeDeriv B R ops Γ φ) (h : Nat) :
    ops.topF.formSize ≤ dedStackM d h :=
  formSize_allTopTree_le d (Nat.zero_le h)

private theorem formSize_line_le_dedStackM {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} {Γ : List (BasisForm B)} {φ : BasisForm B}
    (d : DeductionFregeDeriv B R ops Γ φ) (h : Nat) {l : DeductionFregeLine B} (hl : l ∈ d.lines) :
    l.formula.formSize ≤ dedStackM d h := by
  have h1 := formSize_line_le_dedSym d hl
  have hpow : 1 ≤ (2 * ops.maxOpSize) ^ h :=
    Nat.pow_pos (by have := one_le_maxOpSize_bb ops; omega)
  have h2 : d.dedSymbolSize ≤ d.dedSymbolSize + ops.maxOpSize := Nat.le_add_right _ _
  have h3 := Nat.le_mul_of_pos_left (d.dedSymbolSize + ops.maxOpSize) hpow
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

private def dagSeq {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {init : DAGState B R Γ} {A C : BasisForm B}
    (r1 : TreeToDAGRes init A) (r2 : TreeToDAGRes r1.state C) : TreeToDAGRes init C where
  state := r2.state
  outIdx := r2.outIdx
  out_lt := r2.out_lt
  out_eq := r2.out_eq
  len_ge := Nat.le_trans r1.len_ge r2.len_ge
  sym_ge := Nat.le_trans r1.sym_ge r2.sym_ge
  ext := fun i hi => (r2.ext i (Nat.lt_of_lt_of_le hi r1.len_ge)).trans (r1.ext i hi)
  addedLines := r1.addedLines + r2.addedLines
  addedSym := r1.addedSym + r2.addedSym
  len_eq := by rw [r2.len_eq, r1.len_eq, Nat.add_assoc]
  sym_eq := by rw [r2.sym_eq, r1.sym_eq, Nat.add_assoc]

private def dagCast {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {init : DAGState B R Γ} {A A' : BasisForm B} (heq : A = A')
    (r : TreeToDAGRes init A) : TreeToDAGRes init A' where
  state := r.state
  outIdx := r.outIdx
  out_lt := r.out_lt
  out_eq := r.out_eq.trans (congrArg some heq)
  len_ge := r.len_ge
  sym_ge := r.sym_ge
  ext := r.ext
  addedLines := r.addedLines
  addedSym := r.addedSym
  len_eq := r.len_eq
  sym_eq := r.sym_eq

private theorem dagLiftPos_lt {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {init : DAGState B R Γ} {A : BasisForm B} (r : TreeToDAGRes init A) {p : Nat}
    (hp : p < init.lines.length) : p < r.state.lines.length :=
  Nat.lt_of_lt_of_le hp r.len_ge

private theorem dagLiftPos_eq {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {init : DAGState B R Γ} {A : BasisForm B} (r : TreeToDAGRes init A) {p : Nat}
    (hp : p < init.lines.length) {ψ : BasisForm B}
    (heq : (init.lines[p]?).map (fun l => l.formula) = some ψ) :
    (r.state.lines[p]?).map (fun l => l.formula) = some ψ := by
  rw [r.ext p hp]; exact heq

private theorem dagResOut_eq {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {init : DAGState B R Γ} {A : BasisForm B} (r : TreeToDAGRes init A) :
    (r.state.lines[r.outIdx]?).map (fun l => l.formula) = some A :=
  r.out_eq

private theorem dagTmpl0_ls {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {Q : BasisForm B} (T : TreeFregeDeriv B R [] Q) (τ : Nat → BasisForm B)
    (init : DAGState B R Γ) (M : Nat) (hM : 1 ≤ M) (hτM : ∀ v, (τ v).formSize ≤ M) :
    let res := dagApplyTmpl0 T τ init
    res.addedLines ≤ T.treeLines ∧ res.addedSym ≤ T.treeSymbolSize * M := by
  have hb := graftTreeOnto_bounds (T.subst τ) init (fun _ h => False.elim (by cases h))
  exact ⟨by rw [TreeFregeDeriv.treeLines_subst] at hb; exact hb.1,
    Nat.le_trans hb.2.1 (TreeFregeDeriv.treeSymbolSize_subst_le τ M hM hτM T)⟩

private theorem dagTmpl1_ls {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {P Q : BasisForm B} (T : TreeFregeDeriv B R [P] Q) (τ : Nat → BasisForm B)
    (init : DAGState B R Γ) (p1 : Nat) (hp1 : p1 < init.lines.length)
    (heq1 : (init.lines[p1]?).map (fun l => l.formula) = some (P.subst τ))
    (M : Nat) (hM : 1 ≤ M) (hτM : ∀ v, (τ v).formSize ≤ M) :
    let res := dagApplyTmpl1 T τ init p1 hp1 heq1
    res.addedLines ≤ T.treeLines ∧ res.addedSym ≤ T.treeSymbolSize * M := by
  have hb := graftTreeOnto_bounds (T.subst τ) init (posTmpl1 τ init p1 hp1 heq1)
  exact ⟨by rw [TreeFregeDeriv.treeLines_subst] at hb; exact hb.1,
    Nat.le_trans hb.2.1 (TreeFregeDeriv.treeSymbolSize_subst_le τ M hM hτM T)⟩

private theorem dagTmpl2_ls {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    {P₁ P₂ Q : BasisForm B} (T : TreeFregeDeriv B R [P₁, P₂] Q) (τ : Nat → BasisForm B)
    (init : DAGState B R Γ)
    (p1 : Nat) (hp1 : p1 < init.lines.length)
    (heq1 : (init.lines[p1]?).map (fun l => l.formula) = some (P₁.subst τ))
    (p2 : Nat) (hp2 : p2 < init.lines.length)
    (heq2 : (init.lines[p2]?).map (fun l => l.formula) = some (P₂.subst τ))
    (M : Nat) (hM : 1 ≤ M) (hτM : ∀ v, (τ v).formSize ≤ M) :
    let res := dagApplyTmpl2 T τ init p1 hp1 heq1 p2 hp2 heq2
    res.addedLines ≤ T.treeLines ∧ res.addedSym ≤ T.treeSymbolSize * M := by
  have hb := graftTreeOnto_bounds (T.subst τ) init (posTmpl2 τ init p1 hp1 heq1 p2 hp2 heq2)
  exact ⟨by rw [TreeFregeDeriv.treeLines_subst] at hb; exact hb.1,
    Nat.le_trans hb.2.1 (TreeFregeDeriv.treeSymbolSize_subst_le τ M hM hτM T)⟩

private def dagPushHyp {B : ConnectiveSig} {R : List (FregeRule B)} {Γ : List (BasisForm B)}
    (init : DAGState B R Γ) (j : Nat) {g : BasisForm B} (hg : Γ[j]? = some g) :
    TreeToDAGRes init g :=
  let line : DAGFregeLine B := { formula := g, just := .hyp j }
  have hnew : DAGFregeLine.validAt R Γ (init.lines ++ [line]) init.lines.length = true := by
    dsimp only [DAGFregeLine.validAt]
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp [line, hg]
  let st' := init.pushLine line hnew
  { state := st'
    outIdx := init.lines.length
    out_lt := by simp [st', DAGState.pushLine]
    out_eq := by simp [st', DAGState.pushLine, line]
    len_ge := by simp [st', DAGState.pushLine]
    sym_ge := by simp [st', DAGState.pushLine, DAGFregeDeriv.linesSymbolSize_append_singleton]
    ext := fun i hi => by
      simp only [st', DAGState.pushLine]
      rw [List.getElem?_append_left hi]
    addedLines := 1
    addedSym := g.formSize
    len_eq := by simp [st', DAGState.pushLine]
    sym_eq := by simp [st', DAGState.pushLine, DAGFregeDeriv.linesSymbolSize_append_singleton, line] }

private structure TopChainRes {B : ConnectiveSig} {R : List (FregeRule B)} (ops : BasisOps B)
    {Γ : List (BasisForm B)} (init : DAGState B R Γ) (h : Nat) where
  state : DAGState B R Γ
  topPos : (r : Nat) → r ≤ h →
    { p : Nat // p < state.lines.length ∧
      (state.lines[p]?).map (fun l => l.formula) = some (allTopTree ops r) }
  len_ge : init.lines.length ≤ state.lines.length
  ext : ∀ i < init.lines.length, state.lines[i]? = init.lines[i]?
  addedLines : Nat
  addedSym : Nat
  len_eq : state.lines.length = init.lines.length + addedLines
  sym_eq : linesSymbolSize state.lines = linesSymbolSize init.lines + addedSym

private def dagAllTopChain {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) {Γ : List (BasisForm B)}
    (init : DAGState B R Γ) : (h : Nat) → TopChainRes ops init h
  | 0 =>
      let res := graftTreeOnto T.top init (fun _ h => False.elim (by cases h))
      { state := res.state
        topPos := fun r hr => by
          have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
          subst hr0
          exact ⟨res.outIdx, res.out_lt, dagResOut_eq res⟩
        len_ge := res.len_ge
        ext := res.ext
        addedLines := res.addedLines
        addedSym := res.addedSym
        len_eq := res.len_eq
        sym_eq := res.sym_eq }
  | r + 1 =>
      let prev := dagAllTopChain T init r
      let pR := prev.topPos r (Nat.le_refl r)
      let τ := subst4 (allTopTree ops r) (allTopTree ops r) ops.topF ops.topF
      let res := dagCast (A' := allTopTree ops (r + 1))
        (by simp [allTopTree, BasisOps.subst_and, τ, subst4])
        (dagApplyTmpl2 T.andIntro τ prev.state
          pR.1 pR.2.1 (by simpa [τ, subst4] using pR.2.2)
          pR.1 pR.2.1 (by simpa [τ, subst4] using pR.2.2))
      { state := res.state
        topPos := fun q hq =>
          if hle : q ≤ r then
            let pq := prev.topPos q hle
            ⟨pq.1, dagLiftPos_lt res pq.2.1, dagLiftPos_eq res pq.2.1 pq.2.2⟩
          else
            have hqe : q = r + 1 := by omega
            ⟨res.outIdx, res.out_lt, hqe ▸ dagResOut_eq res⟩
        len_ge := Nat.le_trans prev.len_ge res.len_ge
        ext := fun i hi => (res.ext i (Nat.lt_of_lt_of_le hi prev.len_ge)).trans (prev.ext i hi)
        addedLines := prev.addedLines + res.addedLines
        addedSym := prev.addedSym + res.addedSym
        len_eq := by rw [res.len_eq, prev.len_eq, Nat.add_assoc]
        sym_eq := by rw [res.sym_eq, prev.sym_eq, Nat.add_assoc] }

private theorem dagAllTopChain_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} {kk : KalmarKernel B R ops} (T : BalancedTemplates kk)
    {Γ : List (BasisForm B)} (init : DAGState B R Γ) (M : Nat) (hM : 1 ≤ M) :
    ∀ (h : Nat) (_hTop : ∀ q ≤ h, (allTopTree ops q).formSize ≤ M),
      let res := dagAllTopChain T init h
      res.addedLines ≤ (h + 1) * tmplMaxLines T ∧
      res.addedSym ≤ (h + 1) * tmplMaxSym T * M
  | 0, _ => by
      have hb := graftTreeOnto_bounds T.top init (fun _ h => False.elim (by cases h))
      have hL : T.top.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
      have hS : T.top.treeSymbolSize ≤ tmplMaxSym T := le_maxList (by simp)
      have hSM : T.top.treeSymbolSize ≤ tmplMaxSym T * M :=
        Nat.le_trans hS (Nat.le_mul_of_pos_right _ hM)
      dsimp only [dagAllTopChain]
      simp only [Nat.zero_add, Nat.one_mul]
      exact ⟨Nat.le_trans hb.1 hL, Nat.le_trans hb.2.1 hSM⟩
  | r + 1, hTop => by
      have ih := dagAllTopChain_bounds T init M hM r (fun q hq => hTop q (Nat.le_succ_of_le hq))
      have hrM : (allTopTree ops r).formSize ≤ M := hTop r (Nat.le_succ r)
      have h0M : ops.topF.formSize ≤ M := hTop 0 (Nat.zero_le _)
      let prev := dagAllTopChain T init r
      let pR := prev.topPos r (Nat.le_refl r)
      let τ := subst4 (allTopTree ops r) (allTopTree ops r) ops.topF ops.topF
      have hb := dagTmpl2_ls T.andIntro τ prev.state
        pR.1 pR.2.1 (by simpa [τ, subst4] using pR.2.2)
        pR.1 pR.2.1 (by simpa [τ, subst4] using pR.2.2)
        M hM (formSize_subst4_le _ _ _ _ M hrM hrM h0M h0M)
      have hL : T.andIntro.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
      have hS : T.andIntro.treeSymbolSize ≤ tmplMaxSym T := le_maxList (by simp)
      have hSM := Nat.mul_le_mul_right M hS
      dsimp only [dagAllTopChain, dagCast]
      refine ⟨?_, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add ih.1 (Nat.le_trans hb.1 hL)
      · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; exact Nat.add_le_add ih.2 (Nat.le_trans hb.2 hSM)

private def dagProjStack {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) {Γ : List (BasisForm B)}
    (f : Nat → BasisForm B) :
    ∀ (r lo k idx : Nat) (_hlo : lo ≤ idx) (_hhi : idx < lo + 2 ^ r) (_hk : idx < k)
      (init : DAGState B R Γ),
      TreeToDAGRes init (ops.imp (maskTree ops f r lo k) (f idx))
  | 0, lo, k, idx, hlo, hhi, hk, init => by
      have heq : lo = idx := by simp at hhi; omega
      subst heq
      have hmt : maskTree ops f 0 lo k = f lo := by simp [maskTree, hk]
      let τ := subst4 (f lo) ops.topF ops.topF ops.topF
      exact dagCast (by simp [hmt, BasisOps.subst_imp, τ, subst4])
        (dagApplyTmpl0 T.impRefl τ init)
  | r + 1, lo, k, idx, hlo, hhi, hk, init => by
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ, Nat.mul_two]
      let L := maskTree ops f r lo k
      let R' := maskTree ops f r (lo + 2 ^ r) k
      let τ := subst4 L R' (f idx) ops.topF
      by_cases hmid : idx < lo + 2 ^ r
      · let sub := dagProjStack T f r lo k idx hlo hmid hk init
        let step := dagApplyTmpl1 T.andProjLSyl τ sub.state sub.outIdx sub.out_lt
          (by simpa [BasisOps.subst_imp, τ, subst4, L] using dagResOut_eq sub)
        exact dagCast (by simp [maskTree, BasisOps.subst_imp, BasisOps.subst_and,
            τ, subst4, L, R']) (dagSeq sub step)
      · let sub := dagProjStack T f r (lo + 2 ^ r) k idx (by omega) (by omega) hk init
        let step := dagApplyTmpl1 T.andProjRSyl τ sub.state sub.outIdx sub.out_lt
          (by simpa [BasisOps.subst_imp, τ, subst4, R'] using dagResOut_eq sub)
        exact dagCast (by simp [maskTree, BasisOps.subst_imp, BasisOps.subst_and,
            τ, subst4, L, R']) (dagSeq sub step)

private theorem dagProjStack_bounds {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) {Γ : List (BasisForm B)}
    (f : Nat → BasisForm B) (M : Nat) (hM : 1 ≤ M)
    (htopM : ops.topF.formSize ≤ M) :
    ∀ (r lo k idx : Nat) (hlo : lo ≤ idx) (hhi : idx < lo + 2 ^ r) (hk : idx < k)
      (init : DAGState B R Γ)
      (_hfM : (f idx).formSize ≤ M)
      (_hmtM : ∀ q ≤ r, ∀ lo', (maskTree ops f q lo' k).formSize ≤ M),
      let res := dagProjStack T f r lo k idx hlo hhi hk init
      res.addedLines ≤ (r + 1) * tmplMaxLines T ∧
      res.addedSym ≤ (r + 1) * tmplMaxSym T * M
  | 0, lo, k, idx, hlo, hhi, hk, init, hfM, _ => by
      have heq : lo = idx := by simp at hhi; omega
      subst heq
      let τ := subst4 (f lo) ops.topF ops.topF ops.topF
      have hb := dagTmpl0_ls T.impRefl τ init M hM
        (formSize_subst4_le _ _ _ _ M hfM htopM htopM htopM)
      have hL : T.impRefl.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
      have hS : T.impRefl.treeSymbolSize ≤ tmplMaxSym T := le_maxList (by simp)
      have hSM := Nat.mul_le_mul_right M hS
      dsimp only [dagProjStack, dagCast]
      simp only [Nat.zero_add, Nat.one_mul]
      exact ⟨Nat.le_trans hb.1 hL, Nat.le_trans hb.2 hSM⟩
  | r + 1, lo, k, idx, hlo, hhi, hk, init, hfM, hmtM => by
      have hLM : (maskTree ops f r lo k).formSize ≤ M := hmtM r (Nat.le_succ r) lo
      have hRM : (maskTree ops f r (lo + 2 ^ r) k).formSize ≤ M :=
        hmtM r (Nat.le_succ r) (lo + 2 ^ r)
      have hsubM : ∀ q ≤ r, ∀ lo', (maskTree ops f q lo' k).formSize ≤ M :=
        fun q hq lo' => hmtM q (Nat.le_succ_of_le hq) lo'
      dsimp only [dagProjStack]
      split_ifs with hmid
      · have ih := dagProjStack_bounds T f M hM htopM r lo k idx hlo hmid hk init hfM hsubM
        let sub := dagProjStack T f r lo k idx hlo hmid hk init
        let τ := subst4 (maskTree ops f r lo k) (maskTree ops f r (lo + 2 ^ r) k) (f idx) ops.topF
        have hb := dagTmpl1_ls T.andProjLSyl τ sub.state sub.outIdx sub.out_lt
          (by simpa [BasisOps.subst_imp, τ, subst4] using dagResOut_eq sub)
          M hM (formSize_subst4_le _ _ _ _ M hLM hRM hfM htopM)
        have hL : T.andProjLSyl.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
        have hS : T.andProjLSyl.treeSymbolSize ≤ tmplMaxSym T := le_maxList (by simp)
        have hSM := Nat.mul_le_mul_right M hS
        dsimp only [dagCast, dagSeq]
        refine ⟨?_, ?_⟩
        · rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add ih.1 (Nat.le_trans hb.1 hL)
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; exact Nat.add_le_add ih.2 (Nat.le_trans hb.2 hSM)
      · have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ, Nat.mul_two]
        have ih := dagProjStack_bounds T f M hM htopM r (lo + 2 ^ r) k idx
          (by omega) (by omega) hk init hfM hsubM
        let sub := dagProjStack T f r (lo + 2 ^ r) k idx (by omega) (by omega) hk init
        let τ := subst4 (maskTree ops f r lo k) (maskTree ops f r (lo + 2 ^ r) k) (f idx) ops.topF
        have hb := dagTmpl1_ls T.andProjRSyl τ sub.state sub.outIdx sub.out_lt
          (by simpa [BasisOps.subst_imp, τ, subst4] using dagResOut_eq sub)
          M hM (formSize_subst4_le _ _ _ _ M hLM hRM hfM htopM)
        have hL : T.andProjRSyl.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
        have hS : T.andProjRSyl.treeSymbolSize ≤ tmplMaxSym T := le_maxList (by simp)
        have hSM := Nat.mul_le_mul_right M hS
        dsimp only [dagCast, dagSeq]
        refine ⟨?_, ?_⟩
        · rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add ih.1 (Nat.le_trans hb.1 hL)
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; exact Nat.add_le_add ih.2 (Nat.le_trans hb.2 hSM)

private def dagWeakenPrefix {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) {Γ : List (BasisForm B)}
    (f₁ f₂ : Nat → BasisForm B) (k₁ k₂ : Nat) (hk : k₁ ≤ k₂)
    (hagree : ∀ i < k₁, f₁ i = f₂ i) :
    ∀ (r lo : Nat) (init : DAGState B R Γ)
      (_topPos : (q : Nat) → q ≤ r →
        { p : Nat // p < init.lines.length ∧
          (init.lines[p]?).map (fun l => l.formula) = some (allTopTree ops q) }),
      TreeToDAGRes init (ops.imp (maskTree ops f₂ r lo k₂) (maskTree ops f₁ r lo k₁))
  | 0, lo, init, topPos =>
      if hle : k₁ ≤ lo then
        let rhs := allTopTree ops 0
        have hrhs : maskTree ops f₁ 0 lo k₁ = rhs := maskTree_eq_allTopTree ops f₁ 0 lo k₁ hle
        let pT := topPos 0 (Nat.le_refl 0)
        let τ := subst4 (maskTree ops f₂ 0 lo k₂) rhs ops.topF ops.topF
        dagCast (by simp [hrhs, BasisOps.subst_imp, τ, subst4])
          (dagApplyTmpl1 T.kLift τ init pT.1 pT.2.1
            (by simpa [τ, subst4, rhs] using pT.2.2))
      else
        have hlt1 : lo < k₁ := Nat.lt_of_not_ge hle
        have hlt2 : lo < k₂ := Nat.lt_of_lt_of_le hlt1 hk
        have heq : maskTree ops f₂ 0 lo k₂ = maskTree ops f₁ 0 lo k₁ := by
          simp [maskTree, hlt1, hlt2, hagree lo hlt1]
        let τ := subst4 (maskTree ops f₁ 0 lo k₁) ops.topF ops.topF ops.topF
        dagCast (by simp [heq, BasisOps.subst_imp, τ, subst4])
          (dagApplyTmpl0 T.impRefl τ init)
  | r + 1, lo, init, topPos =>
      if hle : k₁ ≤ lo then
        let rhs := allTopTree ops (r + 1)
        have hrhs : maskTree ops f₁ (r + 1) lo k₁ = rhs :=
          maskTree_eq_allTopTree ops f₁ (r + 1) lo k₁ hle
        let pT := topPos (r + 1) (Nat.le_refl (r + 1))
        let τ := subst4 (maskTree ops f₂ (r + 1) lo k₂) rhs ops.topF ops.topF
        dagCast (by simp [hrhs, BasisOps.subst_imp, τ, subst4])
          (dagApplyTmpl1 T.kLift τ init pT.1 pT.2.1
            (by simpa [τ, subst4, rhs] using pT.2.2))
      else if hfull : lo + 2 ^ (r + 1) ≤ k₁ then
        have heq : maskTree ops f₂ (r + 1) lo k₂ = maskTree ops f₁ (r + 1) lo k₁ :=
          maskTree_congr ops (r + 1) lo k₂ k₁ fun i _ hi2 => by
            have hi1 : i < k₁ := Nat.lt_of_lt_of_le hi2 hfull
            have hi2' : i < k₂ := Nat.lt_of_lt_of_le hi1 hk
            simp [hi1, hi2', hagree i hi1]
        let τ := subst4 (maskTree ops f₁ (r + 1) lo k₁) ops.topF ops.topF ops.topF
        dagCast (by simp [heq, BasisOps.subst_imp, τ, subst4])
          (dagApplyTmpl0 T.impRefl τ init)
      else if hmid : k₁ ≤ lo + 2 ^ r then
        let L₂ := maskTree ops f₂ r lo k₂
        let R₂ := maskTree ops f₂ r (lo + 2 ^ r) k₂
        let L₁ := maskTree ops f₁ r lo k₁
        let R₁ := maskTree ops f₁ r (lo + 2 ^ r) k₁
        let subL := dagWeakenPrefix T f₁ f₂ k₁ k₂ hk hagree r lo init
          (fun q hq => topPos q (Nat.le_succ_of_le hq))
        have hR1 : R₁ = allTopTree ops r :=
          maskTree_eq_allTopTree ops f₁ r (lo + 2 ^ r) k₁ hmid
        let pTr := topPos r (Nat.le_succ r)
        let τR := subst4 R₂ (allTopTree ops r) ops.topF ops.topF
        let stepR := dagCast (A' := ops.imp R₂ R₁) (by simp [hR1, BasisOps.subst_imp, τR, subst4])
          (dagApplyTmpl1 T.kLift τR subL.state pTr.1 (dagLiftPos_lt subL pTr.2.1)
            (by simpa [τR, subst4] using dagLiftPos_eq subL pTr.2.1 pTr.2.2))
        let τM := subst4 L₂ R₂ L₁ R₁
        let comb := dagApplyTmpl2 T.andMono τM stepR.state
          subL.outIdx (dagLiftPos_lt stepR subL.out_lt)
          (by simpa [BasisOps.subst_imp, τM, subst4, L₂, L₁] using
            dagLiftPos_eq stepR subL.out_lt (dagResOut_eq subL))
          stepR.outIdx stepR.out_lt
          (by simpa [BasisOps.subst_imp, τM, subst4, R₂, R₁] using dagResOut_eq stepR)
        dagCast (by simp [maskTree, BasisOps.subst_imp, BasisOps.subst_and,
            τM, subst4, L₂, R₂, L₁, R₁]) (dagSeq subL (dagSeq stepR comb))
      else
        let L₂ := maskTree ops f₂ r lo k₂
        let R₂ := maskTree ops f₂ r (lo + 2 ^ r) k₂
        let L₁ := maskTree ops f₁ r lo k₁
        let R₁ := maskTree ops f₁ r (lo + 2 ^ r) k₁
        have hL_eq : L₂ = L₁ := maskTree_congr ops r lo k₂ k₁ fun i _ hi2 => by
          have hi1 : i < k₁ := Nat.lt_trans hi2 (Nat.lt_of_not_ge hmid)
          have hi2' : i < k₂ := Nat.lt_of_lt_of_le hi1 hk
          simp [hi1, hi2', hagree i hi1]
        let τL := subst4 L₁ ops.topF ops.topF ops.topF
        let stepL := dagCast (A' := ops.imp L₂ L₁) (by simp [hL_eq, BasisOps.subst_imp, τL, subst4])
          (dagApplyTmpl0 T.impRefl τL init)
        let subR := dagWeakenPrefix T f₁ f₂ k₁ k₂ hk hagree r (lo + 2 ^ r) stepL.state
          (fun q hq =>
            let pq := topPos q (Nat.le_succ_of_le hq)
            ⟨pq.1, dagLiftPos_lt stepL pq.2.1, dagLiftPos_eq stepL pq.2.1 pq.2.2⟩)
        let τM := subst4 L₂ R₂ L₁ R₁
        let comb := dagApplyTmpl2 T.andMono τM subR.state
          stepL.outIdx (dagLiftPos_lt subR stepL.out_lt)
          (by simpa [BasisOps.subst_imp, τM, subst4, L₂, L₁] using
            dagLiftPos_eq subR stepL.out_lt (dagResOut_eq stepL))
          subR.outIdx subR.out_lt
          (by simpa [BasisOps.subst_imp, τM, subst4, R₂, R₁] using dagResOut_eq subR)
        dagCast (by simp [maskTree, BasisOps.subst_imp, BasisOps.subst_and,
            τM, subst4, L₂, R₂, L₁, R₁]) (dagSeq stepL (dagSeq subR comb))

private theorem dagWeakenPrefix_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} {kk : KalmarKernel B R ops} (T : BalancedTemplates kk)
    {Γ : List (BasisForm B)} (f₁ f₂ : Nat → BasisForm B) (k₁ k₂ : Nat) (hk : k₁ ≤ k₂)
    (hagree : ∀ i < k₁, f₁ i = f₂ i) (M : Nat) (hM : 1 ≤ M) (htopM : ops.topF.formSize ≤ M) :
    ∀ (r lo : Nat) (init : DAGState B R Γ)
      (topPos : (q : Nat) → q ≤ r →
        { p : Nat // p < init.lines.length ∧
          (init.lines[p]?).map (fun l => l.formula) = some (allTopTree ops q) })
      (_hm1 : ∀ q ≤ r, ∀ lo', (maskTree ops f₁ q lo' k₁).formSize ≤ M)
      (_hm2 : ∀ q ≤ r, ∀ lo', (maskTree ops f₂ q lo' k₂).formSize ≤ M)
      (_hTop : ∀ q ≤ r, (allTopTree ops q).formSize ≤ M),
      let res := dagWeakenPrefix T f₁ f₂ k₁ k₂ hk hagree r lo init topPos
      res.addedLines ≤ (2 * r + 1) * tmplMaxLines T ∧
      res.addedSym ≤ (2 * r + 1) * tmplMaxSym T * M
  | 0, lo, init, topPos, hm1, hm2, hTop => by
      dsimp only [dagWeakenPrefix]
      split_ifs with hle
      · let pT := topPos 0 (Nat.le_refl 0)
        let τ := subst4 (maskTree ops f₂ 0 lo k₂) (allTopTree ops 0) ops.topF ops.topF
        have hb := dagTmpl1_ls T.kLift τ init pT.1 pT.2.1
          (by simpa [τ, subst4] using pT.2.2) M hM
          (formSize_subst4_le _ _ _ _ M (hm2 0 (Nat.le_refl 0) lo) (hTop 0 (Nat.le_refl 0)) htopM htopM)
        have hL : T.kLift.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
        have hS : T.kLift.treeSymbolSize ≤ tmplMaxSym T := le_maxList (by simp)
        have hSM := Nat.mul_le_mul_right M hS
        dsimp only [dagCast]; simp only [Nat.mul_zero, Nat.zero_add, Nat.one_mul]
        exact ⟨Nat.le_trans hb.1 hL, Nat.le_trans hb.2 hSM⟩
      · let τ := subst4 (maskTree ops f₁ 0 lo k₁) ops.topF ops.topF ops.topF
        have hb := dagTmpl0_ls T.impRefl τ init M hM
          (formSize_subst4_le _ _ _ _ M (hm1 0 (Nat.le_refl 0) lo) htopM htopM htopM)
        have hL : T.impRefl.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
        have hS : T.impRefl.treeSymbolSize ≤ tmplMaxSym T := le_maxList (by simp)
        have hSM := Nat.mul_le_mul_right M hS
        dsimp only [dagCast]; simp only [Nat.mul_zero, Nat.zero_add, Nat.one_mul]
        exact ⟨Nat.le_trans hb.1 hL, Nat.le_trans hb.2 hSM⟩
  | r + 1, lo, init, topPos, hm1, hm2, hTop => by
      dsimp only [dagWeakenPrefix]
      split_ifs with hle hfull hmid
      · let pT := topPos (r + 1) (Nat.le_refl (r + 1))
        let τ := subst4 (maskTree ops f₂ (r + 1) lo k₂) (allTopTree ops (r + 1)) ops.topF ops.topF
        have hb := dagTmpl1_ls T.kLift τ init pT.1 pT.2.1
          (by simpa [τ, subst4] using pT.2.2) M hM
          (formSize_subst4_le _ _ _ _ M (hm2 (r + 1) (Nat.le_refl _) lo)
            (hTop (r + 1) (Nat.le_refl _)) htopM htopM)
        have hL : T.kLift.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
        have hS : T.kLift.treeSymbolSize ≤ tmplMaxSym T := le_maxList (by simp)
        have hSM := Nat.mul_le_mul_right M hS
        have hpos : 1 ≤ 2 * (r + 1) + 1 := by omega
        dsimp only [dagCast]
        exact ⟨Nat.le_trans hb.1 (Nat.le_trans hL (Nat.le_mul_of_pos_left _ hpos)),
          Nat.le_trans hb.2 (Nat.le_trans hSM
            (Nat.mul_le_mul_right M (Nat.le_mul_of_pos_left _ hpos)))⟩
      · let τ := subst4 (maskTree ops f₁ (r + 1) lo k₁) ops.topF ops.topF ops.topF
        have hb := dagTmpl0_ls T.impRefl τ init M hM
          (formSize_subst4_le _ _ _ _ M (hm1 (r + 1) (Nat.le_refl _) lo) htopM htopM htopM)
        have hL : T.impRefl.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
        have hS : T.impRefl.treeSymbolSize ≤ tmplMaxSym T := le_maxList (by simp)
        have hSM := Nat.mul_le_mul_right M hS
        have hpos : 1 ≤ 2 * (r + 1) + 1 := by omega
        dsimp only [dagCast]
        exact ⟨Nat.le_trans hb.1 (Nat.le_trans hL (Nat.le_mul_of_pos_left _ hpos)),
          Nat.le_trans hb.2 (Nat.le_trans hSM
            (Nat.mul_le_mul_right M (Nat.le_mul_of_pos_left _ hpos)))⟩
      · let L₂ := maskTree ops f₂ r lo k₂
        let R₂ := maskTree ops f₂ r (lo + 2 ^ r) k₂
        let L₁ := maskTree ops f₁ r lo k₁
        let R₁ := maskTree ops f₁ r (lo + 2 ^ r) k₁
        have ih := dagWeakenPrefix_bounds T f₁ f₂ k₁ k₂ hk hagree M hM htopM r lo init
          (fun q hq => topPos q (Nat.le_succ_of_le hq))
          (fun q hq => hm1 q (Nat.le_succ_of_le hq))
          (fun q hq => hm2 q (Nat.le_succ_of_le hq))
          (fun q hq => hTop q (Nat.le_succ_of_le hq))
        let subL := dagWeakenPrefix T f₁ f₂ k₁ k₂ hk hagree r lo init
          (fun q hq => topPos q (Nat.le_succ_of_le hq))
        let pTr := topPos r (Nat.le_succ r)
        let τR := subst4 R₂ (allTopTree ops r) ops.topF ops.topF
        have hR1 : R₁ = allTopTree ops r :=
          maskTree_eq_allTopTree ops f₁ r (lo + 2 ^ r) k₁ hmid
        have hbR := dagTmpl1_ls T.kLift τR subL.state pTr.1 (dagLiftPos_lt subL pTr.2.1)
          (by simpa [τR, subst4] using dagLiftPos_eq subL pTr.2.1 pTr.2.2) M hM
          (formSize_subst4_le _ _ _ _ M (hm2 r (Nat.le_succ r) _) (hTop r (Nat.le_succ r)) htopM htopM)
        let stepR := dagCast (A' := ops.imp R₂ R₁) (by simp [hR1, BasisOps.subst_imp, τR, subst4])
          (dagApplyTmpl1 T.kLift τR subL.state pTr.1 (dagLiftPos_lt subL pTr.2.1)
            (by simpa [τR, subst4] using dagLiftPos_eq subL pTr.2.1 pTr.2.2))
        let τM := subst4 L₂ R₂ L₁ R₁
        have hbM := dagTmpl2_ls T.andMono τM stepR.state
          subL.outIdx (dagLiftPos_lt stepR subL.out_lt)
          (by simpa [BasisOps.subst_imp, τM, subst4, L₂, L₁] using
            dagLiftPos_eq stepR subL.out_lt (dagResOut_eq subL))
          stepR.outIdx stepR.out_lt
          (by simpa [BasisOps.subst_imp, τM, subst4, R₂, R₁] using dagResOut_eq stepR)
          M hM (formSize_subst4_le _ _ _ _ M (hm2 r (Nat.le_succ r) _) (hm2 r (Nat.le_succ r) _)
            (hm1 r (Nat.le_succ r) _) (hm1 r (Nat.le_succ r) _))
        have hLk : T.kLift.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
        have hLm : T.andMono.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
        have hSk := Nat.mul_le_mul_right M (le_maxList (by simp) : T.kLift.treeSymbolSize ≤ tmplMaxSym T)
        have hSm := Nat.mul_le_mul_right M (le_maxList (by simp) : T.andMono.treeSymbolSize ≤ tmplMaxSym T)
        have hlin_id : (2 * (r + 1) + 1) * tmplMaxLines T =
            (2 * r + 1) * tmplMaxLines T + (tmplMaxLines T + tmplMaxLines T) := by
          rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 from by omega,
            Nat.add_mul (2 * r + 1) 2, Nat.two_mul (tmplMaxLines T)]
        have hsym_id : (2 * (r + 1) + 1) * tmplMaxSym T * M =
            (2 * r + 1) * tmplMaxSym T * M + (tmplMaxSym T * M + tmplMaxSym T * M) := by
          rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 from by omega,
            Nat.add_mul (2 * r + 1) 2, Nat.add_mul, Nat.two_mul (tmplMaxSym T),
            Nat.add_mul (tmplMaxSym T)]
        dsimp only [dagCast, dagSeq]
        refine ⟨?_, ?_⟩
        · rw [hlin_id]
          exact Nat.add_le_add ih.1 (Nat.add_le_add (Nat.le_trans hbR.1 hLk) (Nat.le_trans hbM.1 hLm))
        · rw [hsym_id]
          exact Nat.add_le_add ih.2 (Nat.add_le_add (Nat.le_trans hbR.2 hSk) (Nat.le_trans hbM.2 hSm))
      · let L₂ := maskTree ops f₂ r lo k₂
        let R₂ := maskTree ops f₂ r (lo + 2 ^ r) k₂
        let L₁ := maskTree ops f₁ r lo k₁
        let R₁ := maskTree ops f₁ r (lo + 2 ^ r) k₁
        have hL_eq : L₂ = L₁ := maskTree_congr ops r lo k₂ k₁ fun i _ hi2 => by
          have hi1 : i < k₁ := Nat.lt_trans hi2 (Nat.lt_of_not_ge hmid)
          have hi2' : i < k₂ := Nat.lt_of_lt_of_le hi1 hk
          simp [hi1, hi2', hagree i hi1]
        let τL := subst4 L₁ ops.topF ops.topF ops.topF
        have hbL := dagTmpl0_ls T.impRefl τL init M hM
          (formSize_subst4_le _ _ _ _ M (hm1 r (Nat.le_succ r) _) htopM htopM htopM)
        let stepL := dagCast (A' := ops.imp L₂ L₁) (by simp [hL_eq, BasisOps.subst_imp, τL, subst4])
          (dagApplyTmpl0 T.impRefl τL init)
        let topL : (q : Nat) → q ≤ r →
            { p : Nat // p < stepL.state.lines.length ∧
              (stepL.state.lines[p]?).map (fun l => l.formula) = some (allTopTree ops q) } :=
          fun q hq =>
            let pq := topPos q (Nat.le_succ_of_le hq)
            ⟨pq.1, dagLiftPos_lt stepL pq.2.1, dagLiftPos_eq stepL pq.2.1 pq.2.2⟩
        have ih := dagWeakenPrefix_bounds T f₁ f₂ k₁ k₂ hk hagree M hM htopM r (lo + 2 ^ r)
          stepL.state topL
          (fun q hq => hm1 q (Nat.le_succ_of_le hq))
          (fun q hq => hm2 q (Nat.le_succ_of_le hq))
          (fun q hq => hTop q (Nat.le_succ_of_le hq))
        let subR := dagWeakenPrefix T f₁ f₂ k₁ k₂ hk hagree r (lo + 2 ^ r) stepL.state topL
        let τM := subst4 L₂ R₂ L₁ R₁
        have hbM := dagTmpl2_ls T.andMono τM subR.state
          stepL.outIdx (dagLiftPos_lt subR stepL.out_lt)
          (by simpa [BasisOps.subst_imp, τM, subst4, L₂, L₁] using
            dagLiftPos_eq subR stepL.out_lt (dagResOut_eq stepL))
          subR.outIdx subR.out_lt
          (by simpa [BasisOps.subst_imp, τM, subst4, R₂, R₁] using dagResOut_eq subR)
          M hM (formSize_subst4_le _ _ _ _ M (hm2 r (Nat.le_succ r) _) (hm2 r (Nat.le_succ r) _)
            (hm1 r (Nat.le_succ r) _) (hm1 r (Nat.le_succ r) _))
        have hLr : T.impRefl.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
        have hLm : T.andMono.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
        have hSr := Nat.mul_le_mul_right M (le_maxList (by simp) : T.impRefl.treeSymbolSize ≤ tmplMaxSym T)
        have hSm := Nat.mul_le_mul_right M (le_maxList (by simp) : T.andMono.treeSymbolSize ≤ tmplMaxSym T)
        have hlin_id : (2 * (r + 1) + 1) * tmplMaxLines T =
            tmplMaxLines T + ((2 * r + 1) * tmplMaxLines T + tmplMaxLines T) := by
          rw [show 2 * (r + 1) + 1 = 1 + ((2 * r + 1) + 1) from by omega,
            Nat.add_mul 1, Nat.one_mul, Nat.add_mul (2 * r + 1) 1, Nat.one_mul]
        have hsym_id : (2 * (r + 1) + 1) * tmplMaxSym T * M =
            tmplMaxSym T * M + ((2 * r + 1) * tmplMaxSym T * M + tmplMaxSym T * M) := by
          rw [show 2 * (r + 1) + 1 = 1 + ((2 * r + 1) + 1) from by omega,
            Nat.add_mul 1, Nat.one_mul, Nat.add_mul (2 * r + 1) 1, Nat.one_mul,
            Nat.add_mul, Nat.add_mul]
        dsimp only [dagCast, dagSeq]
        refine ⟨?_, ?_⟩
        · rw [hlin_id]
          exact Nat.add_le_add (Nat.le_trans hbL.1 hLr) (Nat.add_le_add ih.1 (Nat.le_trans hbM.1 hLm))
        · rw [hsym_id]
          exact Nat.add_le_add (Nat.le_trans hbL.2 hSr) (Nat.add_le_add ih.2 (Nat.le_trans hbM.2 hSm))

private def dagPushSlot {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) {Γ : List (BasisForm B)}
    (f : Nat → BasisForm B) (m : Nat) :
    ∀ (r lo : Nat) (_hlo : lo ≤ m) (_hhi : m < lo + 2 ^ r) (init : DAGState B R Γ),
      TreeToDAGRes init
        (ops.imp (maskTree ops f r lo m) (ops.imp (f m) (maskTree ops f r lo (m + 1))))
  | 0, lo, hlo, hhi, init => by
      have heq : lo = m := by simp at hhi; omega
      subst heq
      have h0 : maskTree ops f 0 lo lo = ops.topF := by simp [maskTree]
      have h1 : maskTree ops f 0 lo (lo + 1) = f lo := by simp [maskTree]
      let τ := subst4 ops.topF (f lo) ops.topF ops.topF
      exact dagCast (by simp [h0, h1, BasisOps.subst_imp, τ, subst4])
        (dagApplyTmpl0 T.pushBase τ init)
  | r + 1, lo, hlo, hhi, init => by
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ, Nat.mul_two]
      let Lp := maskTree ops f r lo m
      let Lq := maskTree ops f r lo (m + 1)
      let Rp := maskTree ops f r (lo + 2 ^ r) m
      let Rq := maskTree ops f r (lo + 2 ^ r) (m + 1)
      by_cases hmid : m < lo + 2 ^ r
      · have hR_eq : Rq = Rp := by
          dsimp only [Rq, Rp]
          rw [maskTree_eq_allTopTree ops f r (lo + 2 ^ r) (m + 1) (by omega),
              maskTree_eq_allTopTree ops f r (lo + 2 ^ r) m (by omega)]
        let sub := dagPushSlot T f m r lo hlo hmid init
        let τ := subst4 Lp (f m) Lq Rp
        let step := dagApplyTmpl1 T.pushLeft τ sub.state sub.outIdx sub.out_lt
          (by simpa [BasisOps.subst_imp, τ, subst4, Lp, Lq] using dagResOut_eq sub)
        exact dagCast (by simp [maskTree, BasisOps.subst_imp, BasisOps.subst_and,
            τ, subst4, Lp, Lq, Rp, Rq, hR_eq]) (dagSeq sub step)
      · have hL_eq : Lq = Lp := maskTree_congr ops r lo (m + 1) m fun i _ hi2 => by
          have hi_m : i < m := Nat.lt_of_lt_of_le hi2 (Nat.le_of_not_lt hmid)
          have hi_m1 : i < m + 1 := Nat.lt_succ_of_lt hi_m
          simp [hi_m, hi_m1]
        let sub := dagPushSlot T f m r (lo + 2 ^ r) (by omega) (by omega) init
        let τ := subst4 Rp (f m) Rq Lp
        let step := dagApplyTmpl1 T.pushRight τ sub.state sub.outIdx sub.out_lt
          (by simpa [BasisOps.subst_imp, τ, subst4, Rp, Rq] using dagResOut_eq sub)
        exact dagCast (by simp [maskTree, BasisOps.subst_imp, BasisOps.subst_and,
            τ, subst4, Lp, Lq, Rp, Rq, hL_eq]) (dagSeq sub step)

private theorem dagPushSlot_bounds {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) {Γ : List (BasisForm B)}
    (f : Nat → BasisForm B) (m : Nat) (M : Nat) (hM : 1 ≤ M)
    (htopM : ops.topF.formSize ≤ M) (hfmM : (f m).formSize ≤ M) :
    ∀ (r lo : Nat) (hlo : lo ≤ m) (hhi : m < lo + 2 ^ r) (init : DAGState B R Γ)
      (_hmtM : ∀ q ≤ r, ∀ lo' k', (maskTree ops f q lo' k').formSize ≤ M),
      let res := dagPushSlot T f m r lo hlo hhi init
      res.addedLines ≤ (r + 1) * tmplMaxLines T ∧
      res.addedSym ≤ (r + 1) * tmplMaxSym T * M
  | 0, lo, hlo, hhi, init, _ => by
      have heq : lo = m := by simp at hhi; omega
      subst heq
      let τ := subst4 ops.topF (f lo) ops.topF ops.topF
      have hb := dagTmpl0_ls T.pushBase τ init M hM
        (formSize_subst4_le _ _ _ _ M htopM hfmM htopM htopM)
      have hL : T.pushBase.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
      have hSM := Nat.mul_le_mul_right M (le_maxList (by simp) : T.pushBase.treeSymbolSize ≤ tmplMaxSym T)
      dsimp only [dagPushSlot, dagCast]; simp only [Nat.zero_add, Nat.one_mul]
      exact ⟨Nat.le_trans hb.1 hL, Nat.le_trans hb.2 hSM⟩
  | r + 1, lo, hlo, hhi, init, hmtM => by
      have hsubM : ∀ q ≤ r, ∀ lo' k', (maskTree ops f q lo' k').formSize ≤ M :=
        fun q hq lo' k' => hmtM q (Nat.le_succ_of_le hq) lo' k'
      dsimp only [dagPushSlot]
      split_ifs with hmid
      · have ih := dagPushSlot_bounds T f m M hM htopM hfmM r lo hlo hmid init hsubM
        let sub := dagPushSlot T f m r lo hlo hmid init
        let τ := subst4 (maskTree ops f r lo m) (f m) (maskTree ops f r lo (m + 1))
          (maskTree ops f r (lo + 2 ^ r) m)
        have hb := dagTmpl1_ls T.pushLeft τ sub.state sub.outIdx sub.out_lt
          (by simpa [BasisOps.subst_imp, τ, subst4] using dagResOut_eq sub) M hM
          (formSize_subst4_le _ _ _ _ M (hmtM r (Nat.le_succ r) _ _) hfmM
            (hmtM r (Nat.le_succ r) _ _) (hmtM r (Nat.le_succ r) _ _))
        have hL : T.pushLeft.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
        have hSM := Nat.mul_le_mul_right M (le_maxList (by simp) : T.pushLeft.treeSymbolSize ≤ tmplMaxSym T)
        dsimp only [dagCast, dagSeq]
        refine ⟨?_, ?_⟩
        · rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add ih.1 (Nat.le_trans hb.1 hL)
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; exact Nat.add_le_add ih.2 (Nat.le_trans hb.2 hSM)
      · have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ, Nat.mul_two]
        have ih := dagPushSlot_bounds T f m M hM htopM hfmM r (lo + 2 ^ r)
          (by omega) (by omega) init hsubM
        let sub := dagPushSlot T f m r (lo + 2 ^ r) (by omega) (by omega) init
        let τ := subst4 (maskTree ops f r (lo + 2 ^ r) m) (f m)
          (maskTree ops f r (lo + 2 ^ r) (m + 1)) (maskTree ops f r lo m)
        have hb := dagTmpl1_ls T.pushRight τ sub.state sub.outIdx sub.out_lt
          (by simpa [BasisOps.subst_imp, τ, subst4] using dagResOut_eq sub) M hM
          (formSize_subst4_le _ _ _ _ M (hmtM r (Nat.le_succ r) _ _) hfmM
            (hmtM r (Nat.le_succ r) _ _) (hmtM r (Nat.le_succ r) _ _))
        have hL : T.pushRight.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
        have hSM := Nat.mul_le_mul_right M (le_maxList (by simp) : T.pushRight.treeSymbolSize ≤ tmplMaxSym T)
        dsimp only [dagCast, dagSeq]
        refine ⟨?_, ?_⟩
        · rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add ih.1 (Nat.le_trans hb.1 hL)
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; exact Nat.add_le_add ih.2 (Nat.le_trans hb.2 hSM)

/-- Maximum premise count across all schematic rules in `R`. -/
def dedMaxRulePrems {B : ConnectiveSig} (R : List (FregeRule B)) : Nat :=
  (R.map (fun r => r.prems.length)).foldr max 0

private theorem le_dedMaxRulePrems {B : ConnectiveSig} {R : List (FregeRule B)}
    {r : FregeRule B} (hr : r ∈ R) : r.prems.length ≤ dedMaxRulePrems R :=
  le_maxList (List.mem_map.mpr ⟨r, hr, rfl⟩)

private def dedMaxOverRules {B : ConnectiveSig} {R : List (FregeRule B)}
    (f : (r : FregeRule B) → r ∈ R → Nat) : (l : List (FregeRule B)) → (∀ r ∈ l, r ∈ R) → Nat
  | [], _ => 1
  | r :: rs, h => max (f r (h r List.mem_cons_self))
      (dedMaxOverRules f rs (fun q hq => h q (List.mem_cons_of_mem _ hq)))

private theorem le_dedMaxOverRules {B : ConnectiveSig} {R : List (FregeRule B)}
    (f : (r : FregeRule B) → r ∈ R → Nat) :
    ∀ (l : List (FregeRule B)) (hl : ∀ r ∈ l, r ∈ R) {r : FregeRule B} (hr : r ∈ l),
      f r (hl r hr) ≤ dedMaxOverRules f l hl
  | [], _, _, hr => by cases hr
  | q :: qs, hl, r, hr => by
      simp only [dedMaxOverRules]
      rcases List.mem_cons.mp hr with rfl | hqs
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans
          (le_dedMaxOverRules f qs (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hqs)
          (Nat.le_max_right _ _)

private def dedMaxRuleLiftLines {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) : Nat :=
  dedMaxOverRules (fun _ hr => (ruleLiftTmpl kk hsound hr).treeLines) R (fun _ h => h)

private def dedMaxRuleLiftSym {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) : Nat :=
  dedMaxOverRules (fun _ hr => (ruleLiftTmpl kk hsound hr).treeSymbolSize) R (fun _ h => h)

private def ruleLiftPos {B : ConnectiveSig} {R : List (FregeRule B)} (ops : BasisOps B)
    {Γ : List (BasisForm B)} (r : FregeRule B) (A : BasisForm B) (σ : Nat → BasisForm B)
    (init : DAGState B R Γ)
    (premPos : (j : Nat) → (hj : j < r.prems.length) →
      { p : Nat // p < init.lines.length ∧
        (init.lines[p]?).map (fun l => l.formula) = some (ops.imp A ((r.prems[j]'hj).subst σ)) }) :
    PosMap init ((r.prems.map (ops.imp (.var (ruleFreshVar r)))).map
      (BasisForm.subst (ruleOccSubst ops r A σ))) := fun ψ hψ =>
  have hmem : ψ ∈ r.prems.map (fun p => ops.imp A (p.subst σ)) :=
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
  let pk := premPos res.1 hlt'
  ⟨pk.1, pk.2.1, pk.2.2.trans (congrArg some heq')⟩

private def dagApplyRuleLift {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) {Γ : List (BasisForm B)}
    {r : FregeRule B} (hr : r ∈ R) (A : BasisForm B) (σ : Nat → BasisForm B)
    (init : DAGState B R Γ)
    (premPos : (j : Nat) → (hj : j < r.prems.length) →
      { p : Nat // p < init.lines.length ∧
        (init.lines[p]?).map (fun l => l.formula) = some (ops.imp A ((r.prems[j]'hj).subst σ)) }) :
    TreeToDAGRes init (ops.imp A (r.concl.subst σ)) :=
  dagCast (ruleOccSubst_concl ops r A σ)
    (graftTreeOnto ((ruleLiftTmpl kk hsound hr).subst (ruleOccSubst ops r A σ)) init
      (ruleLiftPos ops r A σ init premPos))

private theorem dagApplyRuleLift_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} (kk : KalmarKernel B R ops) (hsound : ruleSetSound R)
    {Γ : List (BasisForm B)} {r : FregeRule B} (hr : r ∈ R) (A : BasisForm B)
    (σ : Nat → BasisForm B) (init : DAGState B R Γ)
    (premPos : (j : Nat) → (hj : j < r.prems.length) →
      { p : Nat // p < init.lines.length ∧
        (init.lines[p]?).map (fun l => l.formula) = some (ops.imp A ((r.prems[j]'hj).subst σ)) })
    (S M : Nat) (hM : 1 ≤ M) (hAM : A.formSize ≤ M) (hSM : S ≤ M) (htopM : ops.topF.formSize ≤ M)
    (hcS : (r.concl.subst σ).formSize ≤ S) (hpS : ∀ p ∈ r.prems, (p.subst σ).formSize ≤ S) :
    let res := dagApplyRuleLift kk hsound hr A σ init premPos
    res.addedLines ≤ dedMaxRuleLiftLines kk hsound ∧
    res.addedSym ≤ dedMaxRuleLiftSym kk hsound * M := by
  have hτ : ∀ v, (ruleOccSubst ops r A σ v).formSize ≤ M := fun v =>
    Nat.le_trans (ruleOccSubst_size_le ops r A σ S hcS hpS v)
      (Nat.max_le.mpr ⟨hAM, Nat.max_le.mpr ⟨hSM, htopM⟩⟩)
  have hb := graftTreeOnto_bounds ((ruleLiftTmpl kk hsound hr).subst (ruleOccSubst ops r A σ)) init
    (ruleLiftPos ops r A σ init premPos)
  have hL : (ruleLiftTmpl kk hsound hr).treeLines ≤ dedMaxRuleLiftLines kk hsound :=
    le_dedMaxOverRules (fun _ hr' => (ruleLiftTmpl kk hsound hr').treeLines) R (fun _ h => h) hr
  have hS : (ruleLiftTmpl kk hsound hr).treeSymbolSize ≤ dedMaxRuleLiftSym kk hsound :=
    le_dedMaxOverRules (fun _ hr' => (ruleLiftTmpl kk hsound hr').treeSymbolSize) R (fun _ h => h) hr
  dsimp only [dagApplyRuleLift, dagCast]
  refine ⟨by rw [TreeFregeDeriv.treeLines_subst] at hb; exact Nat.le_trans hb.1 hL, ?_⟩
  exact Nat.le_trans hb.2.1 (Nat.le_trans
    (TreeFregeDeriv.treeSymbolSize_subst_le (ruleOccSubst ops r A σ) M hM hτ _)
    (Nat.mul_le_mul_right M hS))

private structure LiftedPremsRes {B : ConnectiveSig} {R : List (FregeRule B)} (ops : BasisOps B)
    {Γ : List (BasisForm B)} (init : DAGState B R Γ) (A : BasisForm B) (r : FregeRule B)
    (σ : Nat → BasisForm B) (m : Nat) where
  state : DAGState B R Γ
  premPos : (j : Nat) → j < m → (hj : j < r.prems.length) →
    { p : Nat // p < state.lines.length ∧
      (state.lines[p]?).map (fun l => l.formula) = some (ops.imp A ((r.prems[j]'hj).subst σ)) }
  len_ge : init.lines.length ≤ state.lines.length
  sym_ge : linesSymbolSize init.lines ≤ linesSymbolSize state.lines
  ext : ∀ i < init.lines.length, state.lines[i]? = init.lines[i]?
  addedLines : Nat
  addedSym : Nat
  len_eq : state.lines.length = init.lines.length + addedLines
  sym_eq : linesSymbolSize state.lines = linesSymbolSize init.lines + addedSym

private structure DedCompileAcc {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ)
    (h : Nat) (n : Nat) where
  state : DAGState B R Γ
  topPos : (q : Nat) → q ≤ h →
    { p : Nat // p < state.lines.length ∧
      (state.lines[p]?).map (fun l => l.formula) = some (allTopTree ops q) }
  linePos : (j : Nat) → j < n → (hj : j < d.lines.length) →
    { p : Nat // p < state.lines.length ∧
      (state.lines[p]?).map (fun l => l.formula) =
        some (ops.imp (stackTree ops d.lines h (dedBoxStackAt d.lines j)) (d.lines[j]'hj).formula) }

private def dagLiftRulePrems {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {kk : KalmarKernel B R ops} (T : BalancedTemplates kk) {Γ : List (BasisForm B)}
    {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ) (h n : Nat) (hn : n < d.lines.length)
    (acc : DedCompileAcc d h n) (r : FregeRule B) (σ : Nat → BasisForm B)
    (stK : List Nat) (premIdxs : List Nat) (hplen : premIdxs.length = r.prems.length)
    (hprems : ∀ j (hj : j < r.prems.length),
      let p := premIdxs[j]'(hplen.symm ▸ hj)
      p < n ∧ dedBoxStackAt d.lines p <+: stK ∧
        (d.lines[p]?).map (fun l => l.formula) = some ((r.prems[j]'hj).subst σ)) :
    ∀ (m : Nat) (_hm : m ≤ r.prems.length),
      LiftedPremsRes ops acc.state (stackTree ops d.lines h stK) r σ m
  | 0, _ =>
      { state := acc.state
        premPos := fun _ hj _ => False.elim (Nat.not_lt_zero _ hj)
        len_ge := Nat.le_refl _
        sym_ge := Nat.le_refl _
        ext := fun _ _ => rfl
        addedLines := 0
        addedSym := 0
        len_eq := rfl
        sym_eq := rfl }
  | m + 1, hm =>
      let prev := dagLiftRulePrems T d h n hn acc r σ stK premIdxs hplen hprems m
        (Nat.le_of_succ_le hm)
      have hmlt : m < r.prems.length := hm
      let p := premIdxs[m]'(hplen.symm ▸ hmlt)
      have hp_info := hprems m hmlt
      have hp_len : p < d.lines.length := Nat.lt_trans hp_info.1 hn
      let stP := dedBoxStackAt d.lines p
      have hpref : stP <+: stK := hp_info.2.1
      have hform : (d.lines[p]'hp_len).formula = (r.prems[m]'hmlt).subst σ := by
        have h1 := hp_info.2.2; rw [List.getElem?_eq_getElem hp_len] at h1
        exact Option.some.inj h1
      let weak := dagWeakenPrefix T (stackSlotForm ops d.lines stP) (stackSlotForm ops d.lines stK)
        stP.length stK.length hpref.length_le
        (fun i hi => stackSlotForm_prefix_eq ops d.lines hpref hi) h 0 prev.state
        (fun q hq =>
          let pq := acc.topPos q hq
          ⟨pq.1, Nat.lt_of_lt_of_le pq.2.1 prev.len_ge, by rw [prev.ext _ pq.2.1]; exact pq.2.2⟩)
      let pLine := acc.linePos p hp_info.1 hp_len
      let τS := subst4 (stackTree ops d.lines h stK) (stackTree ops d.lines h stP)
        ((r.prems[m]'hmlt).subst σ) ops.topF
      let syl := dagApplyTmpl2 T.syl τS weak.state
        weak.outIdx weak.out_lt
        (by simpa [BasisOps.subst_imp, τS, subst4, stackTree] using dagResOut_eq weak)
        pLine.1 (dagLiftPos_lt weak (Nat.lt_of_lt_of_le pLine.2.1 prev.len_ge))
        (by
          have h1 : (prev.state.lines[pLine.1]?).map (fun l => l.formula) =
              some (ops.imp (stackTree ops d.lines h stP) ((r.prems[m]'hmlt).subst σ)) := by
            rw [prev.ext _ pLine.2.1, ← hform]; exact pLine.2.2
          simpa [BasisOps.subst_imp, τS, subst4] using
            dagLiftPos_eq weak (Nat.lt_of_lt_of_le pLine.2.1 prev.len_ge) h1)
      let step := dagCast (A' := ops.imp (stackTree ops d.lines h stK) ((r.prems[m]'hmlt).subst σ))
        (by simp [BasisOps.subst_imp, τS, subst4]) (dagSeq weak syl)
      { state := step.state
        premPos := fun j hjm hjr =>
          if hlt : j < m then
            let pj := prev.premPos j hlt hjr
            ⟨pj.1, dagLiftPos_lt step pj.2.1, dagLiftPos_eq step pj.2.1 pj.2.2⟩
          else
            have hje : j = m := by omega
            ⟨step.outIdx, step.out_lt, by
              have hg : r.prems[j]'hjr = r.prems[m]'hmlt := by simp only [hje]
              rw [hg]; exact dagResOut_eq step⟩
        len_ge := Nat.le_trans prev.len_ge step.len_ge
        sym_ge := Nat.le_trans prev.sym_ge step.sym_ge
        ext := fun i hi => (step.ext i (Nat.lt_of_lt_of_le hi prev.len_ge)).trans (prev.ext i hi)
        addedLines := prev.addedLines + step.addedLines
        addedSym := prev.addedSym + step.addedSym
        len_eq := by rw [step.len_eq, prev.len_eq, Nat.add_assoc]
        sym_eq := by rw [step.sym_eq, prev.sym_eq, Nat.add_assoc] }

private theorem dagLiftRulePrems_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} {kk : KalmarKernel B R ops} (T : BalancedTemplates kk)
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ)
    (h n : Nat) (hn : n < d.lines.length) (acc : DedCompileAcc d h n) (r : FregeRule B)
    (σ : Nat → BasisForm B) (stK : List Nat) (premIdxs : List Nat)
    (hplen : premIdxs.length = r.prems.length)
    (hprems : ∀ j (hj : j < r.prems.length),
      let p := premIdxs[j]'(hplen.symm ▸ hj)
      p < n ∧ dedBoxStackAt d.lines p <+: stK ∧
        (d.lines[p]?).map (fun l => l.formula) = some ((r.prems[j]'hj).subst σ)) :
    ∀ (m : Nat) (hm : m ≤ r.prems.length),
      let res := dagLiftRulePrems T d h n hn acc r σ stK premIdxs hplen hprems m hm
      res.addedLines ≤ m * ((2 * h + 2) * tmplMaxLines T) ∧
      res.addedSym ≤ m * ((2 * h + 2) * tmplMaxSym T * dedStackM d h)
  | 0, _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | m + 1, hm => by
      have ih := dagLiftRulePrems_bounds T d h n hn acc r σ stK premIdxs hplen hprems m
        (Nat.le_of_succ_le hm)
      have hM1 := one_le_dedStackM d h
      have htopM := formSize_topF_le_dedStackM d h
      let prev := dagLiftRulePrems T d h n hn acc r σ stK premIdxs hplen hprems m
        (Nat.le_of_succ_le hm)
      let p := premIdxs[m]'(hplen.symm ▸ hm)
      have hp_info := hprems m hm
      have hp_len : p < d.lines.length := Nat.lt_trans hp_info.1 hn
      let stP := dedBoxStackAt d.lines p
      have hpref : stP <+: stK := hp_info.2.1
      have hform : (d.lines[p]'hp_len).formula = (r.prems[m]'hm).subst σ := by
        have h1 := hp_info.2.2; rw [List.getElem?_eq_getElem hp_len] at h1
        exact Option.some.inj h1
      let topPrev : (q : Nat) → q ≤ h →
          { p : Nat // p < prev.state.lines.length ∧
            (prev.state.lines[p]?).map (fun l => l.formula) = some (allTopTree ops q) } :=
        fun q hq =>
          let pq := acc.topPos q hq
          ⟨pq.1, Nat.lt_of_lt_of_le pq.2.1 prev.len_ge, by rw [prev.ext _ pq.2.1]; exact pq.2.2⟩
      have hwb := dagWeakenPrefix_bounds T (stackSlotForm ops d.lines stP)
        (stackSlotForm ops d.lines stK) stP.length stK.length hpref.length_le
        (fun i hi => stackSlotForm_prefix_eq ops d.lines hpref hi)
        (dedStackM d h) hM1 htopM h 0 prev.state topPrev
        (fun q hq lo' => formSize_maskTree_stack_le d hq stP lo' stP.length)
        (fun q hq lo' => formSize_maskTree_stack_le d hq stK lo' stK.length)
        (fun q hq => formSize_allTopTree_le d hq)
      let weak := dagWeakenPrefix T (stackSlotForm ops d.lines stP)
        (stackSlotForm ops d.lines stK) stP.length stK.length hpref.length_le
        (fun i hi => stackSlotForm_prefix_eq ops d.lines hpref hi) h 0 prev.state topPrev
      let pLine := acc.linePos p hp_info.1 hp_len
      let τS := subst4 (stackTree ops d.lines h stK) (stackTree ops d.lines h stP)
        ((r.prems[m]'hm).subst σ) ops.topF
      have hpremM : ((r.prems[m]'hm).subst σ).formSize ≤ dedStackM d h := by
        rw [← hform]; exact formSize_line_le_dedStackM d h (List.getElem_mem hp_len)
      have hsb := dagTmpl2_ls T.syl τS weak.state weak.outIdx weak.out_lt
        (by simpa [BasisOps.subst_imp, τS, subst4, stackTree] using dagResOut_eq weak)
        pLine.1 (dagLiftPos_lt weak (Nat.lt_of_lt_of_le pLine.2.1 prev.len_ge))
        (by
          have h1 : (prev.state.lines[pLine.1]?).map (fun l => l.formula) =
              some (ops.imp (stackTree ops d.lines h stP) ((r.prems[m]'hm).subst σ)) := by
            rw [prev.ext _ pLine.2.1, ← hform]; exact pLine.2.2
          simpa [BasisOps.subst_imp, τS, subst4] using
            dagLiftPos_eq weak (Nat.lt_of_lt_of_le pLine.2.1 prev.len_ge) h1)
        (dedStackM d h) hM1
        (formSize_subst4_le _ _ _ _ (dedStackM d h)
          (formSize_maskTree_stack_le d (Nat.le_refl h) stK 0 stK.length)
          (formSize_maskTree_stack_le d (Nat.le_refl h) stP 0 stP.length) hpremM htopM)
      have hLs : T.syl.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
      have hSs := Nat.mul_le_mul_right (dedStackM d h)
        (le_maxList (by simp) : T.syl.treeSymbolSize ≤ tmplMaxSym T)
      have hlin_step : (2 * h + 2) * tmplMaxLines T = (2 * h + 1) * tmplMaxLines T + tmplMaxLines T := by
        rw [show 2 * h + 2 = (2 * h + 1) + 1 from rfl, Nat.add_mul (2 * h + 1) 1, Nat.one_mul]
      have hsym_step : (2 * h + 2) * tmplMaxSym T * dedStackM d h =
          (2 * h + 1) * tmplMaxSym T * dedStackM d h + tmplMaxSym T * dedStackM d h := by
        rw [show 2 * h + 2 = (2 * h + 1) + 1 from rfl, Nat.add_mul (2 * h + 1) 1, Nat.one_mul,
          Nat.add_mul ((2 * h + 1) * tmplMaxSym T)]
      dsimp only [dagLiftRulePrems, dagCast, dagSeq]
      refine ⟨?_, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add ih.1 (hlin_step ▸ Nat.add_le_add hwb.1 (Nat.le_trans hsb.1 hLs))
      · rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add ih.2 (hsym_step ▸ Nat.add_le_add hwb.2 (Nat.le_trans hsb.2 hSs))

/-- Uniform system-only line-count constant for `deductionToDAG` (`O(L · log k)` lines). -/
def dedLineConst {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) : Nat :=
  let T := mkBalancedTemplates kk
  (4 * dedMaxRulePrems R + 7) * tmplMaxLines T + dedMaxRuleLiftLines kk hsound

/-- Uniform per-step symbol-size multiplier for `deductionToDAG`. -/
def dedSymStepConst {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) : Nat :=
  let T := mkBalancedTemplates kk
  (4 * dedMaxRulePrems R + 7) * tmplMaxSym T + dedMaxRuleLiftSym kk hsound + 1

private theorem dedRuleValid_spec {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ)
    {n rIdx : Nat} {σ : Nat → BasisForm B} {premIdxs : List Nat} {r : FregeRule B}
    (hn : n < d.lines.length) (hj : (d.lines[n]'hn).just = .rule rIdx σ premIdxs)
    (hr : R[rIdx]? = some r) :
    (d.lines[n]'hn).formula = r.concl.subst σ ∧
    premIdxs.length = r.prems.length ∧
    ∀ (hplen : premIdxs.length = r.prems.length) j (hj' : j < r.prems.length),
      let p := premIdxs[j]'(hplen.symm ▸ hj')
      p < n ∧ dedBoxStackAt d.lines p <+: dedBoxStackAt d.lines n ∧
        (d.lines[p]?).map (fun l => l.formula) = some ((r.prems[j]'hj').subst σ) := by
  have hval := d.valid n hn
  dsimp only [DeductionFregeLine.validAt] at hval
  rw [List.getElem?_eq_getElem hn] at hval; dsimp only at hval
  rw [hj] at hval; dsimp only at hval; rw [hr] at hval; dsimp only at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
  have hst_r : dedBoxStackAt d.lines n = dedIncomingStack d.lines n := by
    rw [dedBoxStackAt_eq d.lines hn, hj]
  refine ⟨hval.1.1.1, hval.1.1.2, fun hplen j hj' => ?_⟩
  let p := premIdxs[j]'(hplen.symm ▸ hj')
  have hp_chk := hval.1.2 p (List.getElem_mem (hplen.symm ▸ hj'))
  have hz : (p, r.prems[j]'hj') ∈ premIdxs.zip r.prems := by
    let z := premIdxs.zip r.prems
    have hzl : j < z.length := by simp [z, hplen, hj']
    have hzg : z[j]'hzl = (p, r.prems[j]'hj') := List.getElem_zip
    exact hzg ▸ List.getElem_mem hzl
  have hpeq := hval.2 (p, r.prems[j]'hj') hz
  dsimp only at hpeq
  have hmap : (d.lines[p]?).map (fun l => l.formula) = some ((r.prems[j]'hj').subst σ) := by
    cases hlp : d.lines[p]? with
    | none => rw [hlp] at hpeq; cases hpeq
    | some pl => rw [hlp] at hpeq; simpa using congrArg some (of_decide_eq_true hpeq)
  exact ⟨hp_chk.1, hst_r.symm ▸ List.isPrefixOf_iff_prefix.mp hp_chk.2, hmap⟩

private theorem dedDischargeValid_spec {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ)
    {n bodyIdx openIdx : Nat} (hn : n < d.lines.length)
    (hj : (d.lines[n]'hn).just = .discharge bodyIdx)
    (hlast : (dedIncomingStack d.lines n).getLast? = some openIdx) :
    let inSt := dedIncomingStack d.lines n
    let stN := dedBoxStackAt d.lines n
    inSt = stN ++ [openIdx] ∧
    openIdx < d.lines.length ∧
    bodyIdx < n ∧
    dedBoxStackAt d.lines bodyIdx <+: inSt ∧
    (d.lines[n]'hn).formula =
      ops.imp (d.lines[openIdx]'(Nat.lt_trans (mem_dedIncomingStack_lt d.lines hn (by
        have hne : inSt ≠ [] := fun he => by dsimp only [inSt] at he; rw [he] at hlast; cases hlast
        have hgl := List.getLast?_eq_some_getLast hne; rw [hlast] at hgl
        rw [Option.some.inj hgl]; exact List.getLast_mem hne)) hn)).formula
        (d.lines[bodyIdx]'(Nat.lt_trans (by
          have hval := d.valid n hn; dsimp only [DeductionFregeLine.validAt] at hval
          rw [List.getElem?_eq_getElem hn] at hval; dsimp only at hval
          rw [hj] at hval; dsimp only at hval; rw [hlast] at hval; dsimp only at hval
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hval; exact hval.1.1) hn)).formula := by
  let inSt := dedIncomingStack d.lines n
  have hne : inSt ≠ [] := fun he => by dsimp only [inSt] at he; rw [he] at hlast; cases hlast
  have hst_d : dedBoxStackAt d.lines n = inSt.dropLast := by rw [dedBoxStackAt_eq d.lines hn, hj]
  have hsplit : inSt = dedBoxStackAt d.lines n ++ [openIdx] := by
    rw [hst_d]; have hgl := List.getLast?_eq_some_getLast hne; rw [hlast] at hgl
    rw [Option.some.inj hgl]; exact (List.dropLast_append_getLast hne).symm
  have hopen_lt : openIdx < d.lines.length :=
    Nat.lt_trans (mem_dedIncomingStack_lt d.lines hn (by
      change openIdx ∈ inSt
      rw [hsplit]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl))) hn
  have hval := d.valid n hn; dsimp only [DeductionFregeLine.validAt] at hval
  rw [List.getElem?_eq_getElem hn] at hval; dsimp only at hval
  rw [hj] at hval; dsimp only at hval; rw [hlast] at hval; dsimp only at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix] at hval
  have hblen : bodyIdx < d.lines.length := Nat.lt_trans hval.1.1 hn
  have hf := hval.2
  rw [List.getElem?_eq_getElem hopen_lt, List.getElem?_eq_getElem hblen] at hf
  exact ⟨hsplit, hopen_lt, hval.1.1, hval.1.2, of_decide_eq_true hf⟩

private def dedCompileStepRes {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) {Γ : List (BasisForm B)}
    {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ) (n : Nat) (hn : n < d.lines.length)
    (acc : DedCompileAcc d (Nat.log2 d.dedMaxBoxDepth + 1) n) :
    TreeToDAGRes acc.state
      (ops.imp (stackTree ops d.lines (Nat.log2 d.dedMaxBoxDepth + 1) (dedBoxStackAt d.lines n))
        (d.lines[n]'hn).formula) :=
  let T := mkBalancedTemplates kk
  let h := Nat.log2 d.dedMaxBoxDepth + 1
  let stN := dedBoxStackAt d.lines n
  have hval := d.valid n hn
  have hst_eq := dedBoxStackAt_eq d.lines hn
  match hj : (d.lines[n]'hn).just with
  | .hyp j =>
      have hv : (match Γ[j]? with
          | some g => decide ((d.lines[n]'hn).formula = g)
          | none => false) = true := by
        dsimp only [DeductionFregeLine.validAt] at hval
        rw [List.getElem?_eq_getElem hn] at hval; dsimp only at hval
        rw [hj] at hval; dsimp only at hval; exact hval
      match hgj : Γ[j]? with
      | none => False.elim (by rw [hgj] at hv; cases hv)
      | some g =>
          have hfg : (d.lines[n]'hn).formula = g := of_decide_eq_true (by rw [hgj] at hv; exact hv)
          let rH := dagPushHyp acc.state j hgj
          let τ := subst4 (stackTree ops d.lines h stN) g ops.topF ops.topF
          let rK := dagApplyTmpl1 T.kLift τ rH.state rH.outIdx rH.out_lt
            (by simpa [τ, subst4] using dagResOut_eq rH)
          dagCast (by simp [hfg, BasisOps.subst_imp, τ, subst4, h, stN]) (dagSeq rH rK)
  | .assume =>
      let inSt := dedIncomingStack d.lines n
      have hst_a : stN = inSt ++ [n] := by dsimp only [stN]; rw [hst_eq, hj]
      have hlen_lt : stN.length < 2 ^ h :=
        Nat.lt_of_le_of_lt (dedBoxStackAt_len_le_maxBoxDepth d hn)
          (lt_two_pow_log2_succ_any d.dedMaxBoxDepth)
      have hidx_lt : inSt.length < stN.length := by rw [hst_a]; simp
      have hidx_pow : inSt.length < 0 + 2 ^ h := by simp; omega
      have hslot : stackSlotForm ops d.lines stN inSt.length = (d.lines[n]'hn).formula := by
        dsimp only [stackSlotForm]
        have hg1 : stN[inSt.length]? = some n := by
          rw [hst_a, List.getElem?_append_right (Nat.le_refl _)]; simp
        simp only [hg1, List.getElem?_eq_getElem hn]
      dagCast (by rw [hslot]; rfl)
        (dagProjStack T (stackSlotForm ops d.lines stN) h 0 stN.length inSt.length
          (Nat.zero_le _) hidx_pow hidx_lt acc.state)
  | .rule rIdx σ premIdxs =>
      match hr : R[rIdx]? with
      | none => False.elim (by
          dsimp only [DeductionFregeLine.validAt] at hval
          rw [List.getElem?_eq_getElem hn] at hval; dsimp only at hval
          rw [hj] at hval; dsimp only at hval; rw [hr] at hval; cases hval)
      | some r =>
          have hspec := dedRuleValid_spec d hn hj hr
          have hplen : premIdxs.length = r.prems.length := hspec.2.1
          have hprems := hspec.2.2 hplen
          let lifted := dagLiftRulePrems T d h n hn acc r σ stN premIdxs hplen hprems
            r.prems.length (Nat.le_refl _)
          let app := dagApplyRuleLift kk hsound (List.mem_of_getElem? hr)
            (stackTree ops d.lines h stN) σ lifted.state (fun j hj' => lifted.premPos j hj' hj')
          { state := app.state
            outIdx := app.outIdx
            out_lt := app.out_lt
            out_eq := by rw [app.out_eq, ← hspec.1]
            len_ge := Nat.le_trans lifted.len_ge app.len_ge
            sym_ge := Nat.le_trans lifted.sym_ge app.sym_ge
            ext := fun i hi =>
              (app.ext i (Nat.lt_of_lt_of_le hi lifted.len_ge)).trans (lifted.ext i hi)
            addedLines := lifted.addedLines + app.addedLines
            addedSym := lifted.addedSym + app.addedSym
            len_eq := by rw [app.len_eq, lifted.len_eq, Nat.add_assoc]
            sym_eq := by rw [app.sym_eq, lifted.sym_eq, Nat.add_assoc] }
  | .discharge bodyIdx =>
      let inSt := dedIncomingStack d.lines n
      match hlast : inSt.getLast? with
      | none => False.elim (by
          dsimp only [DeductionFregeLine.validAt] at hval
          rw [List.getElem?_eq_getElem hn] at hval; dsimp only at hval
          rw [hj] at hval; dsimp only at hval; rw [hlast] at hval; cases hval)
      | some openIdx =>
          have hsp := dedDischargeValid_spec d hn hj hlast
          have hsplit : inSt = stN ++ [openIdx] := hsp.1
          have hopen_lt : openIdx < d.lines.length := hsp.2.1
          have hbody_lt : bodyIdx < n := hsp.2.2.1
          have hbody_len : bodyIdx < d.lines.length := Nat.lt_trans hbody_lt hn
          have hprefB : dedBoxStackAt d.lines bodyIdx <+: inSt := hsp.2.2.2.1
          have hformD : (d.lines[n]'hn).formula =
              ops.imp (d.lines[openIdx]'hopen_lt).formula (d.lines[bodyIdx]'hbody_len).formula :=
            hsp.2.2.2.2
          let stB := dedBoxStackAt d.lines bodyIdx
          let A := (d.lines[openIdx]'hopen_lt).formula
          let C := (d.lines[bodyIdx]'hbody_len).formula
          let weak := dagWeakenPrefix T (stackSlotForm ops d.lines stB)
            (stackSlotForm ops d.lines inSt) stB.length inSt.length hprefB.length_le
            (fun i hi => stackSlotForm_prefix_eq ops d.lines hprefB hi) h 0 acc.state acc.topPos
          let pBody := acc.linePos bodyIdx hbody_lt hbody_len
          let τS := subst4 (stackTree ops d.lines h inSt) (stackTree ops d.lines h stB) C ops.topF
          let syl := dagApplyTmpl2 T.syl τS weak.state weak.outIdx weak.out_lt
            (by simpa [BasisOps.subst_imp, τS, subst4, stackTree] using dagResOut_eq weak)
            pBody.1 (dagLiftPos_lt weak pBody.2.1)
            (by simpa [BasisOps.subst_imp, τS, subst4, C] using
              dagLiftPos_eq weak pBody.2.1 pBody.2.2)
          let r1 := dagCast (A' := ops.imp (stackTree ops d.lines h inSt) C)
            (by simp [BasisOps.subst_imp, τS, subst4]) (dagSeq weak syl)
          have hlen_in : inSt.length = stN.length + 1 := by rw [hsplit]; simp
          have hm_lt : stN.length < 2 ^ h :=
            Nat.lt_of_le_of_lt (Nat.le_trans (by dsimp only [inSt] at hlen_in; clear * - hlen_in; omega)
              (dedIncomingStack_len_le_maxBoxDepth d hn))
              (lt_two_pow_log2_succ_any d.dedMaxBoxDepth)
          have hpref_par : stN <+: inSt := ⟨[openIdx], hsplit.symm⟩
          have hstN_eq : stackTree ops d.lines h stN =
              maskTree ops (stackSlotForm ops d.lines inSt) h 0 stN.length :=
            maskTree_congr ops h 0 stN.length stN.length fun i _ _ => by
              split_ifs with hi
              · exact stackSlotForm_prefix_eq ops d.lines hpref_par hi
              · rfl
          have hslot_m : stackSlotForm ops d.lines inSt stN.length = A := by
            dsimp only [stackSlotForm]
            have hg1 : inSt[stN.length]? = some openIdx := by
              rw [hsplit, List.getElem?_append_right (Nat.le_refl _)]; simp
            simp only [hg1, List.getElem?_eq_getElem hopen_lt, A]
          let push0 := dagPushSlot T (stackSlotForm ops d.lines inSt) stN.length h 0
            (Nat.zero_le _) (by simpa using hm_lt) r1.state
          let push := dagCast (show ops.imp (maskTree ops (stackSlotForm ops d.lines inSt) h 0 stN.length)
              (ops.imp (stackSlotForm ops d.lines inSt stN.length)
                (maskTree ops (stackSlotForm ops d.lines inSt) h 0 (stN.length + 1))) =
              ops.imp (stackTree ops d.lines h stN) (ops.imp A (stackTree ops d.lines h inSt)) by
            rw [← hstN_eq, hslot_m, ← hlen_in]; rfl) push0
          let τC := subst4 (stackTree ops d.lines h stN) A (stackTree ops d.lines h inSt) C
          let comb := dagApplyTmpl2 T.comp2 τC push.state
            push.outIdx push.out_lt
            (by simpa [BasisOps.subst_imp, τC, subst4] using dagResOut_eq push)
            r1.outIdx (dagLiftPos_lt push r1.out_lt)
            (by simpa [BasisOps.subst_imp, τC, subst4] using
              dagLiftPos_eq push r1.out_lt (dagResOut_eq r1))
          dagCast (by
            have hstep : (ops.imp (.var 0) (ops.imp (.var 1) (.var 3))).subst τC =
                ops.imp (stackTree ops d.lines h stN) (ops.imp A C) := by
              simp [BasisOps.subst_imp, τC, subst4]
            rw [hstep, ← hformD]) (dagSeq r1 (dagSeq push comb))

private theorem dedCompileStepRes_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} (kk : KalmarKernel B R ops) (hsound : ruleSetSound R)
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ)
    (n : Nat) (hn : n < d.lines.length)
    (acc : DedCompileAcc d (Nat.log2 d.dedMaxBoxDepth + 1) n) :
    let h := Nat.log2 d.dedMaxBoxDepth + 1
    let res := dedCompileStepRes kk hsound d n hn acc
    res.addedLines ≤ dedLineConst kk hsound * h ∧
    res.addedSym ≤ dedSymStepConst kk hsound * h * dedStackM d h := by
  let T := mkBalancedTemplates kk
  let h := Nat.log2 d.dedMaxBoxDepth + 1
  have hh1 : 1 ≤ h := Nat.succ_pos _
  have hM1 := one_le_dedStackM d h
  have htopM := formSize_topF_le_dedStackM d h
  have hTm2 : 2 ≤ tmplMaxLines T := le_maxList (by simp)
  have hval := d.valid n hn
  have hst_eq := dedBoxStackAt_eq d.lines hn
  dsimp only [dedCompileStepRes]
  split
  next j hj =>
    split
    next hgj => exact False.elim (by
      dsimp only [DeductionFregeLine.validAt] at hval
      rw [List.getElem?_eq_getElem hn] at hval; dsimp only at hval
      rw [hj] at hval; dsimp only at hval; rw [hgj] at hval; cases hval)
    next g hgj =>
      have hv : decide ((d.lines[n]'hn).formula = g) = true := by
        dsimp only [DeductionFregeLine.validAt] at hval
        rw [List.getElem?_eq_getElem hn] at hval; dsimp only at hval
        rw [hj] at hval; dsimp only at hval; rw [hgj] at hval; exact hval
      have hfg : (d.lines[n]'hn).formula = g := of_decide_eq_true hv
      have hgM : g.formSize ≤ dedStackM d h := by
        rw [← hfg]; exact formSize_line_le_dedStackM d h (List.getElem_mem hn)
      let stN := dedBoxStackAt d.lines n
      let rH := dagPushHyp acc.state j hgj
      let τ := subst4 (stackTree ops d.lines h stN) g ops.topF ops.topF
      have hbK := dagTmpl1_ls T.kLift τ rH.state rH.outIdx rH.out_lt
        (by simpa [τ, subst4] using dagResOut_eq rH) (dedStackM d h) hM1
        (formSize_subst4_le _ _ _ _ (dedStackM d h)
          (formSize_maskTree_stack_le d (Nat.le_refl h) stN 0 stN.length) hgM htopM htopM)
      have hLk : T.kLift.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
      have hSk := Nat.mul_le_mul_right (dedStackM d h)
        (le_maxList (by simp) : T.kLift.treeSymbolSize ≤ tmplMaxSym T)
      dsimp only [dagCast, dagSeq, dagPushHyp]
      refine ⟨?_, ?_⟩
      · have h1 : 1 + tmplMaxLines T ≤ dedLineConst kk hsound := by
          dsimp only [dedLineConst, T]
          have h2 : 2 * tmplMaxLines (mkBalancedTemplates kk) ≤
              (4 * dedMaxRulePrems R + 7) * tmplMaxLines (mkBalancedTemplates kk) :=
            Nat.mul_le_mul_right _ (by omega)
          dsimp only [T] at hTm2; clear * - hTm2 h2; omega
        exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hbK.1 hLk) 1)
          (Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hh1))
      · have h1 : tmplMaxSym T + 1 ≤ dedSymStepConst kk hsound := by
          dsimp only [dedSymStepConst, T]
          have h2 : 1 * tmplMaxSym (mkBalancedTemplates kk) ≤
              (4 * dedMaxRulePrems R + 7) * tmplMaxSym (mkBalancedTemplates kk) :=
            Nat.mul_le_mul_right _ (by omega)
          clear * - h2; omega
        have h2 : dedStackM d h + tmplMaxSym T * dedStackM d h ≤
            dedSymStepConst kk hsound * h * dedStackM d h := by
          have h3 : (tmplMaxSym T + 1) * dedStackM d h ≤
              dedSymStepConst kk hsound * h * dedStackM d h :=
            Nat.mul_le_mul_right _ (Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hh1))
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm] at h3; exact h3
        exact Nat.le_trans (Nat.add_le_add hgM (Nat.le_trans hbK.2 hSk)) h2
  next hj =>
    let stN := dedBoxStackAt d.lines n
    let inSt := dedIncomingStack d.lines n
    have hst_a : stN = inSt ++ [n] := by dsimp only [stN]; rw [hst_eq, hj]
    have hlen_lt : stN.length < 2 ^ h :=
      Nat.lt_of_le_of_lt (dedBoxStackAt_len_le_maxBoxDepth d hn)
        (lt_two_pow_log2_succ_any d.dedMaxBoxDepth)
    have hidx_lt : inSt.length < stN.length := by rw [hst_a]; simp
    have hidx_pow : inSt.length < 0 + 2 ^ h := by simp; omega
    have hslot : stackSlotForm ops d.lines stN inSt.length = (d.lines[n]'hn).formula := by
      dsimp only [stackSlotForm]
      have hg1 : stN[inSt.length]? = some n := by
        rw [hst_a, List.getElem?_append_right (Nat.le_refl _)]; simp
      simp only [hg1, List.getElem?_eq_getElem hn]
    have hslotM : (stackSlotForm ops d.lines stN inSt.length).formSize ≤ dedStackM d h := by
      rw [hslot]; exact formSize_line_le_dedStackM d h (List.getElem_mem hn)
    have hpb := dagProjStack_bounds T (stackSlotForm ops d.lines stN) (dedStackM d h) hM1 htopM
      h 0 stN.length inSt.length (Nat.zero_le _) hidx_pow hidx_lt acc.state hslotM
      (fun q hq lo' => formSize_maskTree_stack_le d hq stN lo' stN.length)
    dsimp only [dagCast]
    have h1 : h + 1 ≤ 2 * h := by clear * - hh1; omega
    refine ⟨Nat.le_trans hpb.1 (Nat.le_trans (Nat.mul_le_mul_right _ h1) (by
        rw [show 2 * h * tmplMaxLines T = 2 * tmplMaxLines T * h by ac_rfl]
        refine Nat.mul_le_mul_right h ?_
        dsimp only [dedLineConst, T]
        have := Nat.mul_le_mul_right (tmplMaxLines (mkBalancedTemplates kk))
          (show 2 ≤ 4 * dedMaxRulePrems R + 7 by omega)
        clear * - this; omega)),
      Nat.le_trans hpb.2 (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ h1) (by
        rw [show 2 * h * tmplMaxSym T = 2 * tmplMaxSym T * h by ac_rfl]
        refine Nat.mul_le_mul_right h ?_
        dsimp only [dedSymStepConst, T]
        have := Nat.mul_le_mul_right (tmplMaxSym (mkBalancedTemplates kk))
          (show 2 ≤ 4 * dedMaxRulePrems R + 7 by omega)
        clear * - this; omega)))⟩
  next rIdx σ premIdxs hj =>
    split
    next hr => exact False.elim (by
      dsimp only [DeductionFregeLine.validAt] at hval
      rw [List.getElem?_eq_getElem hn] at hval; dsimp only at hval
      rw [hj] at hval; dsimp only at hval; rw [hr] at hval; cases hval)
    next r hr =>
      let stN := dedBoxStackAt d.lines n
      have hspec := dedRuleValid_spec d hn hj hr
      have hplen : premIdxs.length = r.prems.length := hspec.2.1
      have hprems := hspec.2.2 hplen
      have hlb := dagLiftRulePrems_bounds T d h n hn acc r σ stN premIdxs hplen hprems
        r.prems.length (Nat.le_refl _)
      let lifted := dagLiftRulePrems T d h n hn acc r σ stN premIdxs hplen hprems
        r.prems.length (Nat.le_refl _)
      have hcS : (r.concl.subst σ).formSize ≤ d.dedSymbolSize := by
        rw [← hspec.1]; exact formSize_line_le_dedSym d (List.getElem_mem hn)
      have hpS : ∀ prem ∈ r.prems, (prem.subst σ).formSize ≤ d.dedSymbolSize := by
        intro prem hpm
        obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hpm
        have hpi := hprems j hj'
        have hp_len : premIdxs[j]'(hplen.symm ▸ hj') < d.lines.length := Nat.lt_trans hpi.1 hn
        have h1 := hpi.2.2; rw [List.getElem?_eq_getElem hp_len] at h1
        rw [← Option.some.inj h1]
        exact formSize_line_le_dedSym d (List.getElem_mem hp_len)
      have hSM : d.dedSymbolSize ≤ dedStackM d h := by
        have hpow : 1 ≤ (2 * ops.maxOpSize) ^ h :=
          Nat.pow_pos (by have := one_le_maxOpSize_bb ops; omega)
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ hpow)
      have hab := dagApplyRuleLift_bounds kk hsound (List.mem_of_getElem? hr)
        (stackTree ops d.lines h stN) σ lifted.state (fun j hj' => lifted.premPos j hj' hj')
        d.dedSymbolSize (dedStackM d h) hM1
        (formSize_maskTree_stack_le d (Nat.le_refl h) stN 0 stN.length) hSM htopM hcS hpS
      have hrp : r.prems.length ≤ dedMaxRulePrems R := le_dedMaxRulePrems (List.mem_of_getElem? hr)
      have h2h : 2 * h + 2 ≤ 4 * h := by clear * - hh1; omega
      dsimp only []
      refine ⟨?_, ?_⟩
      · have h1 : r.prems.length * ((2 * h + 2) * tmplMaxLines T) ≤
            (4 * dedMaxRulePrems R * tmplMaxLines T) * h := by
          calc r.prems.length * ((2 * h + 2) * tmplMaxLines T)
              ≤ dedMaxRulePrems R * ((4 * h) * tmplMaxLines T) :=
                Nat.mul_le_mul hrp (Nat.mul_le_mul_right _ h2h)
            _ = (4 * dedMaxRulePrems R * tmplMaxLines T) * h := by ac_rfl
        have h2 : dedMaxRuleLiftLines kk hsound ≤ dedMaxRuleLiftLines kk hsound * h :=
          Nat.le_mul_of_pos_right _ hh1
        have h3 : (4 * dedMaxRulePrems R * tmplMaxLines T) * h + dedMaxRuleLiftLines kk hsound * h ≤
            dedLineConst kk hsound * h := by
          rw [← Nat.add_mul]
          refine Nat.mul_le_mul_right h ?_
          dsimp only [dedLineConst, T]
          have := Nat.mul_le_mul_right (tmplMaxLines (mkBalancedTemplates kk))
            (show 4 * dedMaxRulePrems R ≤ 4 * dedMaxRulePrems R + 7 by omega)
          clear * - this; omega
        exact Nat.le_trans (Nat.add_le_add hlb.1 hab.1) (Nat.le_trans (Nat.add_le_add h1 h2) h3)
      · have h1 : r.prems.length * ((2 * h + 2) * tmplMaxSym T * dedStackM d h) ≤
            (4 * dedMaxRulePrems R * tmplMaxSym T) * h * dedStackM d h := by
          calc r.prems.length * ((2 * h + 2) * tmplMaxSym T * dedStackM d h)
              ≤ dedMaxRulePrems R * ((4 * h) * tmplMaxSym T * dedStackM d h) :=
                Nat.mul_le_mul hrp (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2h))
            _ = (4 * dedMaxRulePrems R * tmplMaxSym T) * h * dedStackM d h := by ac_rfl
        have h2 : dedMaxRuleLiftSym kk hsound * dedStackM d h ≤
            dedMaxRuleLiftSym kk hsound * h * dedStackM d h :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hh1)
        have h3 : (4 * dedMaxRulePrems R * tmplMaxSym T) * h * dedStackM d h +
            dedMaxRuleLiftSym kk hsound * h * dedStackM d h ≤
            dedSymStepConst kk hsound * h * dedStackM d h := by
          rw [← Nat.add_mul, ← Nat.add_mul]
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right h ?_)
          dsimp only [dedSymStepConst, T]
          have := Nat.mul_le_mul_right (tmplMaxSym (mkBalancedTemplates kk))
            (show 4 * dedMaxRulePrems R ≤ 4 * dedMaxRulePrems R + 7 by omega)
          clear * - this; omega
        exact Nat.le_trans (Nat.add_le_add hlb.2 hab.2) (Nat.le_trans (Nat.add_le_add h1 h2) h3)
  next bodyIdx hj =>
    let inSt := dedIncomingStack d.lines n
    split
    next hlast => exact False.elim (by
      dsimp only [DeductionFregeLine.validAt] at hval
      rw [List.getElem?_eq_getElem hn] at hval; dsimp only at hval
      rw [hj] at hval; dsimp only at hval; rw [hlast] at hval; cases hval)
    next openIdx hlast =>
      let stN := dedBoxStackAt d.lines n
      have hsp := dedDischargeValid_spec d hn hj hlast
      have hsplit : inSt = stN ++ [openIdx] := hsp.1
      have hopen_lt : openIdx < d.lines.length := hsp.2.1
      have hbody_lt : bodyIdx < n := hsp.2.2.1
      have hbody_len : bodyIdx < d.lines.length := Nat.lt_trans hbody_lt hn
      have hprefB : dedBoxStackAt d.lines bodyIdx <+: inSt := hsp.2.2.2.1
      let stB := dedBoxStackAt d.lines bodyIdx
      let A := (d.lines[openIdx]'hopen_lt).formula
      let C := (d.lines[bodyIdx]'hbody_len).formula
      have hAM : A.formSize ≤ dedStackM d h := formSize_line_le_dedStackM d h (List.getElem_mem hopen_lt)
      have hCM : C.formSize ≤ dedStackM d h := formSize_line_le_dedStackM d h (List.getElem_mem hbody_len)
      have hwb := dagWeakenPrefix_bounds T (stackSlotForm ops d.lines stB)
        (stackSlotForm ops d.lines inSt) stB.length inSt.length hprefB.length_le
        (fun i hi => stackSlotForm_prefix_eq ops d.lines hprefB hi)
        (dedStackM d h) hM1 htopM h 0 acc.state acc.topPos
        (fun q hq lo' => formSize_maskTree_stack_le d hq stB lo' stB.length)
        (fun q hq lo' => formSize_maskTree_stack_le d hq inSt lo' inSt.length)
        (fun q hq => formSize_allTopTree_le d hq)
      let weak := dagWeakenPrefix T (stackSlotForm ops d.lines stB)
        (stackSlotForm ops d.lines inSt) stB.length inSt.length hprefB.length_le
        (fun i hi => stackSlotForm_prefix_eq ops d.lines hprefB hi) h 0 acc.state acc.topPos
      let pBody := acc.linePos bodyIdx hbody_lt hbody_len
      let τS := subst4 (stackTree ops d.lines h inSt) (stackTree ops d.lines h stB) C ops.topF
      have hsb := dagTmpl2_ls T.syl τS weak.state weak.outIdx weak.out_lt
        (by simpa [BasisOps.subst_imp, τS, subst4, stackTree] using dagResOut_eq weak)
        pBody.1 (dagLiftPos_lt weak pBody.2.1)
        (by simpa [BasisOps.subst_imp, τS, subst4, C] using
          dagLiftPos_eq weak pBody.2.1 pBody.2.2)
        (dedStackM d h) hM1
        (formSize_subst4_le _ _ _ _ (dedStackM d h)
          (formSize_maskTree_stack_le d (Nat.le_refl h) inSt 0 inSt.length)
          (formSize_maskTree_stack_le d (Nat.le_refl h) stB 0 stB.length) hCM htopM)
      let syl := dagApplyTmpl2 T.syl τS weak.state weak.outIdx weak.out_lt
        (by simpa [BasisOps.subst_imp, τS, subst4, stackTree] using dagResOut_eq weak)
        pBody.1 (dagLiftPos_lt weak pBody.2.1)
        (by simpa [BasisOps.subst_imp, τS, subst4, C] using
          dagLiftPos_eq weak pBody.2.1 pBody.2.2)
      let r1 := dagCast (A' := ops.imp (stackTree ops d.lines h inSt) C)
        (by simp [BasisOps.subst_imp, τS, subst4]) (dagSeq weak syl)
      have hlen_in : inSt.length = stN.length + 1 := by rw [hsplit]; simp
      have hm_lt : stN.length < 2 ^ h :=
        Nat.lt_of_le_of_lt (Nat.le_trans (by dsimp only [inSt] at hlen_in; clear * - hlen_in; omega)
          (dedIncomingStack_len_le_maxBoxDepth d hn))
          (lt_two_pow_log2_succ_any d.dedMaxBoxDepth)
      have hpref_par : stN <+: inSt := ⟨[openIdx], hsplit.symm⟩
      have hstN_eq : stackTree ops d.lines h stN =
          maskTree ops (stackSlotForm ops d.lines inSt) h 0 stN.length :=
        maskTree_congr ops h 0 stN.length stN.length fun i _ _ => by
          split_ifs with hi
          · exact stackSlotForm_prefix_eq ops d.lines hpref_par hi
          · rfl
      have hslot_m : stackSlotForm ops d.lines inSt stN.length = A := by
        dsimp only [stackSlotForm]
        have hg1 : inSt[stN.length]? = some openIdx := by
          rw [hsplit, List.getElem?_append_right (Nat.le_refl _)]; simp
        simp only [hg1, List.getElem?_eq_getElem hopen_lt, A]
      have hpb := dagPushSlot_bounds T (stackSlotForm ops d.lines inSt) stN.length
        (dedStackM d h) hM1 htopM (by rw [hslot_m]; exact hAM) h 0 (Nat.zero_le _)
        (by simpa using hm_lt) r1.state
        (fun q hq lo' k' => formSize_maskTree_stack_le d hq inSt lo' k')
      let push0 := dagPushSlot T (stackSlotForm ops d.lines inSt) stN.length h 0
        (Nat.zero_le _) (by simpa using hm_lt) r1.state
      let push := dagCast (show ops.imp (maskTree ops (stackSlotForm ops d.lines inSt) h 0 stN.length)
          (ops.imp (stackSlotForm ops d.lines inSt stN.length)
            (maskTree ops (stackSlotForm ops d.lines inSt) h 0 (stN.length + 1))) =
          ops.imp (stackTree ops d.lines h stN) (ops.imp A (stackTree ops d.lines h inSt)) by
        rw [← hstN_eq, hslot_m, ← hlen_in]; rfl) push0
      let τC := subst4 (stackTree ops d.lines h stN) A (stackTree ops d.lines h inSt) C
      have hcb := dagTmpl2_ls T.comp2 τC push.state
        push.outIdx push.out_lt
        (by simpa [BasisOps.subst_imp, τC, subst4] using dagResOut_eq push)
        r1.outIdx (dagLiftPos_lt push r1.out_lt)
        (by simpa [BasisOps.subst_imp, τC, subst4] using
          dagLiftPos_eq push r1.out_lt (dagResOut_eq r1))
        (dedStackM d h) hM1
        (formSize_subst4_le _ _ _ _ (dedStackM d h)
          (formSize_maskTree_stack_le d (Nat.le_refl h) stN 0 stN.length) hAM
          (formSize_maskTree_stack_le d (Nat.le_refl h) inSt 0 inSt.length) hCM)
      have hLs : T.syl.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
      have hLc : T.comp2.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
      have hSs := Nat.mul_le_mul_right (dedStackM d h)
        (le_maxList (by simp) : T.syl.treeSymbolSize ≤ tmplMaxSym T)
      have hSc := Nat.mul_le_mul_right (dedStackM d h)
        (le_maxList (by simp) : T.comp2.treeSymbolSize ≤ tmplMaxSym T)
      have h34 : 3 * h + 4 ≤ 7 * h := by clear * - hh1; omega
      have h3 : 3 * h + 4 = (2 * h + 1 + 1) + ((h + 1) + 1) := by omega
      dsimp only [dagCast, dagSeq]
      refine ⟨?_, ?_⟩
      · have htot : (2 * h + 1) * tmplMaxLines T + tmplMaxLines T +
            ((h + 1) * tmplMaxLines T + tmplMaxLines T) = (3 * h + 4) * tmplMaxLines T := by
          rw [h3, Nat.add_mul (2 * h + 1 + 1), Nat.add_mul (2 * h + 1) 1,
            Nat.add_mul (h + 1) 1, Nat.one_mul]
        have h7 : 7 * tmplMaxLines T ≤ dedLineConst kk hsound := by
          dsimp only [dedLineConst, T]
          have := Nat.mul_le_mul_right (tmplMaxLines (mkBalancedTemplates kk))
            (show 7 ≤ 4 * dedMaxRulePrems R + 7 by omega)
          clear * - this; omega
        exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hwb.1 (Nat.le_trans hsb.1 hLs))
          (Nat.add_le_add hpb.1 (Nat.le_trans hcb.1 hLc))) (htot ▸ Nat.le_trans (Nat.mul_le_mul_right _ h34)
          (by rw [show 7 * h * tmplMaxLines T = 7 * tmplMaxLines T * h by ac_rfl]; exact Nat.mul_le_mul_right h h7))
      · have htot : (2 * h + 1) * tmplMaxSym T * dedStackM d h + tmplMaxSym T * dedStackM d h +
            ((h + 1) * tmplMaxSym T * dedStackM d h + tmplMaxSym T * dedStackM d h) =
            (3 * h + 4) * tmplMaxSym T * dedStackM d h := by
          rw [h3, Nat.add_mul (2 * h + 1 + 1), Nat.add_mul (2 * h + 1) 1, Nat.add_mul (h + 1) 1,
            Nat.one_mul, Nat.add_mul ((2 * h + 1) * tmplMaxSym T + tmplMaxSym T),
            Nat.add_mul ((2 * h + 1) * tmplMaxSym T), Nat.add_mul ((h + 1) * tmplMaxSym T)]
        have h7 : 7 * tmplMaxSym T ≤ dedSymStepConst kk hsound := by
          dsimp only [dedSymStepConst, T]
          have := Nat.mul_le_mul_right (tmplMaxSym (mkBalancedTemplates kk))
            (show 7 ≤ 4 * dedMaxRulePrems R + 7 by omega)
          clear * - this; omega
        exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hwb.2 (Nat.le_trans hsb.2 hSs))
          (Nat.add_le_add hpb.2 (Nat.le_trans hcb.2 hSc))) (htot ▸ Nat.mul_le_mul_right _
          (Nat.le_trans (Nat.mul_le_mul_right _ h34) (by
            rw [show 7 * h * tmplMaxSym T = 7 * tmplMaxSym T * h by ac_rfl]
            exact Nat.mul_le_mul_right h h7)))

private def dedCompileLoop {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) {Γ : List (BasisForm B)}
    {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ) :
    (n : Nat) → n ≤ d.lines.length → DedCompileAcc d (Nat.log2 d.dedMaxBoxDepth + 1) n
  | 0, _ =>
      let tc := dagAllTopChain (mkBalancedTemplates kk) (DAGState.empty (R := R) (Γ := Γ))
        (Nat.log2 d.dedMaxBoxDepth + 1)
      { state := tc.state
        topPos := tc.topPos
        linePos := fun _ hj _ => False.elim (Nat.not_lt_zero _ hj) }
  | n + 1, hn =>
      let prev := dedCompileLoop kk hsound d n (Nat.le_of_succ_le hn)
      let step := dedCompileStepRes kk hsound d n hn prev
      { state := step.state
        topPos := fun q hq =>
          let pq := prev.topPos q hq
          ⟨pq.1, dagLiftPos_lt step pq.2.1, dagLiftPos_eq step pq.2.1 pq.2.2⟩
        linePos := fun j hj hjlen =>
          if hlt : j < n then
            let pj := prev.linePos j hlt hjlen
            ⟨pj.1, dagLiftPos_lt step pj.2.1, dagLiftPos_eq step pj.2.1 pj.2.2⟩
          else
            have hje : j = n := by omega
            ⟨step.outIdx, step.out_lt, by
              have hg : (d.lines[j]'hjlen).formula = (d.lines[n]'hn).formula := by simp only [hje]
              have hst : dedBoxStackAt d.lines j = dedBoxStackAt d.lines n := by rw [hje]
              rw [hg, hst]; exact dagResOut_eq step⟩ }

private theorem dedCompileLoop_bounds {B : ConnectiveSig} {R : List (FregeRule B)}
    {ops : BasisOps B} (kk : KalmarKernel B R ops) (hsound : ruleSetSound R)
    {Γ : List (BasisForm B)} {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ) :
    ∀ (n : Nat) (hn : n ≤ d.lines.length),
      let h := Nat.log2 d.dedMaxBoxDepth + 1
      let acc := dedCompileLoop kk hsound d n hn
      acc.state.lines.length ≤
        (h + 1) * tmplMaxLines (mkBalancedTemplates kk) + n * (dedLineConst kk hsound * h) ∧
      linesSymbolSize acc.state.lines ≤
        (h + 1) * tmplMaxSym (mkBalancedTemplates kk) * dedStackM d h +
          n * (dedSymStepConst kk hsound * h * dedStackM d h)
  | 0, _ => by
      let h := Nat.log2 d.dedMaxBoxDepth + 1
      have htc := dagAllTopChain_bounds (mkBalancedTemplates kk) (DAGState.empty (R := R) (Γ := Γ))
        (dedStackM d h) (one_le_dedStackM d h) h (fun q hq => formSize_allTopTree_le d hq)
      dsimp only [dedCompileLoop]
      let tc := dagAllTopChain (mkBalancedTemplates kk) (DAGState.empty (R := R) (Γ := Γ)) h
      have hlen : tc.state.lines.length = tc.addedLines := by
        simpa [DAGState.empty] using tc.len_eq
      have hsym : linesSymbolSize tc.state.lines = tc.addedSym := by
        simpa [DAGState.empty, linesSymbolSize] using tc.sym_eq
      simp only [Nat.zero_mul, Nat.add_zero]
      exact ⟨hlen ▸ htc.1, hsym ▸ htc.2⟩
  | n + 1, hn => by
      let h := Nat.log2 d.dedMaxBoxDepth + 1
      have ih := dedCompileLoop_bounds kk hsound d n (Nat.le_of_succ_le hn)
      let prev := dedCompileLoop kk hsound d n (Nat.le_of_succ_le hn)
      have hsb := dedCompileStepRes_bounds kk hsound d n hn prev
      let step := dedCompileStepRes kk hsound d n hn prev
      dsimp only [dedCompileLoop]
      refine ⟨?_, ?_⟩
      · rw [step.len_eq, Nat.add_mul n 1, Nat.one_mul, ← Nat.add_assoc]
        exact Nat.add_le_add ih.1 hsb.1
      · rw [step.sym_eq, Nat.add_mul n 1, Nat.one_mul, ← Nat.add_assoc]
        exact Nat.add_le_add ih.2 hsb.2

/-- **Bonet–Buss (1993) Balanced-Stack Deduction Elimination (`deductionToDAG`):**
Compiles any Fitch-style nested Deduction Frege derivation `d : DeductionFregeDeriv B R ops Γ φ`
with `L` lines and maximum box depth `k` into a flat `DAGFregeDeriv B R Γ φ` in a single pass. -/
def deductionToDAG {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) {Γ : List (BasisForm B)}
    {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ) :
    DAGFregeDeriv B R Γ φ :=
  let T := mkBalancedTemplates kk
  let h := Nat.log2 d.dedMaxBoxDepth + 1
  let acc := dedCompileLoop kk hsound d d.lines.length (Nat.le_refl _)
  let pTop := acc.topPos h (Nat.le_refl h)
  let pOut := acc.linePos d.outIdx d.out_lt d.out_lt
  have hout_eq : (acc.state.lines[pOut.1]?).map (fun l => l.formula) =
      some (ops.imp (allTopTree ops h) φ) :=
    pOut.2.2.trans (congrArg some (by rw [d.out_closed, stackTree_nil, d.out_eq]))
  let τ := subst4 (allTopTree ops h) φ ops.topF ops.topF
  let fin := dagApplyTmpl2 T.mp τ acc.state pTop.1 pTop.2.1
    (by simpa [τ, subst4] using pTop.2.2) pOut.1 pOut.2.1
    (by simpa [BasisOps.subst_imp, τ, subst4] using hout_eq)
  { lines := fin.state.lines
    outIdx := fin.outIdx
    out_lt := fin.out_lt
    out_eq := by
      have ho := fin.out_eq
      rw [List.getElem?_eq_getElem fin.out_lt] at ho
      simpa [τ, subst4] using ho
    valid := fin.state.valid }

/-- Polynomial symbol-size multiplier for `deductionToDAG`. -/
def dedSymConst {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) : Nat :=
  dedSymStepConst kk hsound * 2 ^ (Nat.log2 (2 * ops.maxOpSize) + 1) * ops.maxOpSize

/-- Polynomial symbol-size exponent for `deductionToDAG`. -/
def dedSymExp {B : ConnectiveSig} (ops : BasisOps B) : Nat :=
  Nat.log2 (2 * ops.maxOpSize) + 4

/-- **Bonet–Buss (1993) Quantitative Deduction-Elimination Bounds (`deductionToDAG_bounds`):**
For every `d : DeductionFregeDeriv B R ops Γ φ` with `L = d.dedLines`, `k = d.dedMaxBoxDepth`,
and `S = d.dedSymbolSize`, the flat `DAGFregeDeriv` `deductionToDAG kk hsound d` satisfies:
1. `O(L · log k)` lines: `dagLines ≤ dedLineConst kk hsound * (L + 1) * (Nat.log2 k + 1)`,
2. `O(L · k)` lines: `dagLines ≤ dedLineConst kk hsound * (L + 1) * (k + 1)`,
3. `O(L²)` lines: `dagLines ≤ dedLineConst kk hsound * (L + 1) ^ 2`, and
4. polynomial symbol size: `dagSymbolSize ≤ dedSymConst kk hsound * (S + 1) ^ dedSymExp ops`. -/
theorem deductionToDAG_bounds {B : ConnectiveSig} {R : List (FregeRule B)} {ops : BasisOps B}
    (kk : KalmarKernel B R ops) (hsound : ruleSetSound R) {Γ : List (BasisForm B)}
    {φ : BasisForm B} (d : DeductionFregeDeriv B R ops Γ φ) :
    let out := deductionToDAG kk hsound d
    out.dagLines ≤ dedLineConst kk hsound * (d.dedLines + 1) * (Nat.log2 d.dedMaxBoxDepth + 1) ∧
    out.dagLines ≤ dedLineConst kk hsound * (d.dedLines + 1) * (d.dedMaxBoxDepth + 1) ∧
    out.dagLines ≤ dedLineConst kk hsound * (d.dedLines + 1) ^ 2 ∧
    out.dagSymbolSize ≤ dedSymConst kk hsound * (d.dedSymbolSize + 1) ^ dedSymExp ops := by
  let T := mkBalancedTemplates kk
  let h := Nat.log2 d.dedMaxBoxDepth + 1
  have hh1 : 1 ≤ h := Nat.succ_pos _
  have hM1 := one_le_dedStackM d h
  have htopM := formSize_topF_le_dedStackM d h
  have hφM : φ.formSize ≤ dedStackM d h :=
    Nat.le_trans (Nat.le_of_eq (congrArg BasisForm.formSize d.out_eq.symm))
      (formSize_line_le_dedStackM d h (List.getElem_mem d.out_lt))
  have hloop := dedCompileLoop_bounds kk hsound d d.lines.length (Nat.le_refl _)
  let acc := dedCompileLoop kk hsound d d.lines.length (Nat.le_refl _)
  let pTop := acc.topPos h (Nat.le_refl h)
  let pOut := acc.linePos d.outIdx d.out_lt d.out_lt
  have hout_eq : (acc.state.lines[pOut.1]?).map (fun l => l.formula) =
      some (ops.imp (allTopTree ops h) φ) :=
    pOut.2.2.trans (congrArg some (by rw [d.out_closed, stackTree_nil, d.out_eq]))
  let τ := subst4 (allTopTree ops h) φ ops.topF ops.topF
  have hmp := dagTmpl2_ls T.mp τ acc.state pTop.1 pTop.2.1
    (by simpa [τ, subst4] using pTop.2.2) pOut.1 pOut.2.1
    (by simpa [BasisOps.subst_imp, τ, subst4] using hout_eq) (dedStackM d h) hM1
    (formSize_subst4_le _ _ _ _ (dedStackM d h) (formSize_allTopTree_le d (Nat.le_refl h))
      hφM htopM htopM)
  let fin := dagApplyTmpl2 T.mp τ acc.state pTop.1 pTop.2.1
    (by simpa [τ, subst4] using pTop.2.2) pOut.1 pOut.2.1
    (by simpa [BasisOps.subst_imp, τ, subst4] using hout_eq)
  have hLm : T.mp.treeLines ≤ tmplMaxLines T := le_maxList (by simp)
  have hSm : T.mp.treeSymbolSize * dedStackM d h ≤ tmplMaxSym T * dedStackM d h :=
    Nat.mul_le_mul_right (dedStackM d h)
      (le_maxList (by simp) : T.mp.treeSymbolSize ≤ tmplMaxSym T)
  have hlin1 : (deductionToDAG kk hsound d).dagLines ≤
      dedLineConst kk hsound * (d.dedLines + 1) * h := by
    change fin.state.lines.length ≤ dedLineConst kk hsound * (d.lines.length + 1) * h
    rw [fin.len_eq]
    have h1 : (h + 1) * tmplMaxLines T + tmplMaxLines T = (h + 2) * tmplMaxLines T := by
      rw [show h + 2 = (h + 1) + 1 from rfl, Nat.add_mul (h + 1) 1, Nat.one_mul]
    have h2 : (h + 2) * tmplMaxLines T ≤ dedLineConst kk hsound * h := by
      have h3h : h + 2 ≤ 3 * h := by clear * - hh1; omega
      have h3c : 3 * tmplMaxLines T ≤ dedLineConst kk hsound := by
        dsimp only [dedLineConst, T]
        have := Nat.mul_le_mul_right (tmplMaxLines (mkBalancedTemplates kk))
          (show 3 ≤ 4 * dedMaxRulePrems R + 7 by omega)
        clear * - this; omega
      calc (h + 2) * tmplMaxLines T ≤ (3 * h) * tmplMaxLines T := Nat.mul_le_mul_right _ h3h
        _ = (3 * tmplMaxLines T) * h := by ac_rfl
        _ ≤ dedLineConst kk hsound * h := Nat.mul_le_mul_right h h3c
    have h3 : dedLineConst kk hsound * (d.lines.length + 1) * h =
        dedLineConst kk hsound * h + d.lines.length * (dedLineConst kk hsound * h) := by
      have hsub : dedLineConst kk hsound * (d.lines.length + 1) =
          dedLineConst kk hsound * d.lines.length + dedLineConst kk hsound := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hsub, Nat.add_mul]; ac_rfl
    rw [h3]
    dsimp only [T, h] at h1 h2
    exact Nat.le_trans (Nat.add_le_add hloop.1 (Nat.le_trans hmp.1 hLm))
      (by rw [Nat.add_right_comm, h1]; exact Nat.add_le_add_right h2 _)
  have hlog_le : Nat.log2 d.dedMaxBoxDepth ≤ d.dedMaxBoxDepth := Nat.log2_le_self _
  have hlin2 : (deductionToDAG kk hsound d).dagLines ≤
      dedLineConst kk hsound * (d.dedLines + 1) * (d.dedMaxBoxDepth + 1) :=
    Nat.le_trans hlin1 (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog_le 1))
  have hlin3 : (deductionToDAG kk hsound d).dagLines ≤
      dedLineConst kk hsound * (d.dedLines + 1) ^ 2 := by
    have hkL := dedMaxBoxDepth_le_dedLines d
    have h1 := Nat.le_trans hlin2 (Nat.mul_le_mul_left _ (Nat.add_le_add_right hkL 1))
    rwa [Nat.mul_assoc, ← Nat.pow_two] at h1
  refine ⟨hlin1, hlin2, hlin3, ?_⟩
  have hsym0 : (deductionToDAG kk hsound d).dagSymbolSize ≤
      dedSymStepConst kk hsound * (d.dedLines + 1) * h * dedStackM d h := by
    change linesSymbolSize fin.state.lines ≤
      dedSymStepConst kk hsound * (d.lines.length + 1) * h * dedStackM d h
    rw [fin.sym_eq]
    have h1 : (h + 1) * tmplMaxSym T * dedStackM d h + tmplMaxSym T * dedStackM d h =
        (h + 2) * tmplMaxSym T * dedStackM d h := by
      rw [show h + 2 = (h + 1) + 1 from rfl, Nat.add_mul (h + 1) 1, Nat.one_mul,
        Nat.add_mul ((h + 1) * tmplMaxSym T)]
    have h2 : (h + 2) * tmplMaxSym T * dedStackM d h ≤
        dedSymStepConst kk hsound * h * dedStackM d h :=
      Nat.mul_le_mul_right _ (by
        have h3h : h + 2 ≤ 3 * h := by clear * - hh1; omega
        have h3c : 3 * tmplMaxSym T ≤ dedSymStepConst kk hsound := by
          dsimp only [dedSymStepConst, T]
          have := Nat.mul_le_mul_right (tmplMaxSym (mkBalancedTemplates kk))
            (show 3 ≤ 4 * dedMaxRulePrems R + 7 by omega)
          clear * - this; omega
        calc (h + 2) * tmplMaxSym T ≤ (3 * h) * tmplMaxSym T := Nat.mul_le_mul_right _ h3h
          _ = (3 * tmplMaxSym T) * h := by ac_rfl
          _ ≤ dedSymStepConst kk hsound * h := Nat.mul_le_mul_right h h3c)
    have h3 : dedSymStepConst kk hsound * (d.lines.length + 1) * h * dedStackM d h =
        dedSymStepConst kk hsound * h * dedStackM d h +
          d.lines.length * (dedSymStepConst kk hsound * h * dedStackM d h) := by
      have hsub : dedSymStepConst kk hsound * (d.lines.length + 1) =
          dedSymStepConst kk hsound * d.lines.length + dedSymStepConst kk hsound := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hsub, Nat.add_mul, Nat.add_mul]; ac_rfl
    rw [h3]
    dsimp only [T, h] at h1 h2
    exact Nat.le_trans (Nat.add_le_add hloop.2 (Nat.le_trans hmp.2 hSm))
      (by rw [Nat.add_right_comm, h1]; exact Nat.add_le_add_right h2 _)
  let S := d.dedSymbolSize
  have hS1 : 1 ≤ S + 1 := Nat.succ_pos _
  have hLS : d.dedLines + 1 ≤ S + 1 := Nat.add_le_add_right d.dedLines_le_dedSymbolSize 1
  have hkS : d.dedMaxBoxDepth ≤ S + 1 :=
    Nat.le_trans (dedMaxBoxDepth_le_dedLines d)
      (Nat.le_trans d.dedLines_le_dedSymbolSize (Nat.le_succ _))
  have hh_le_S1 : h ≤ S + 1 := by
    have hlogL : Nat.log2 d.dedMaxBoxDepth ≤ d.dedLines :=
      Nat.le_trans hlog_le (dedMaxBoxDepth_le_dedLines d)
    have hLS' := d.dedLines_le_dedSymbolSize
    dsimp only [h, S]; clear * - hLS' hlogL; omega
  have hh_logS : h ≤ 1 * Nat.log2 (S + 1) + 1 := by
    rw [Nat.one_mul]
    have hmono : Nat.log2 d.dedMaxBoxDepth ≤ Nat.log2 (S + 1) := by
      cases hd0 : d.dedMaxBoxDepth with
      | zero => exact Nat.zero_le _
      | succ m =>
          by_contra hgt
          have hle1 : Nat.log2 (S + 1) + 1 ≤ Nat.log2 (m + 1) := by omega
          have h1 : S + 1 < 2 ^ (Nat.log2 (S + 1) + 1) := lt_two_pow_log2_succ hS1
          have h2 : 2 ^ (Nat.log2 (S + 1) + 1) ≤ 2 ^ Nat.log2 (m + 1) :=
            Nat.pow_le_pow_right (by decide) hle1
          have h3 : 2 ^ Nat.log2 (m + 1) ≤ m + 1 := two_pow_log2_le (Nat.succ_pos m)
          have hlt := Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)
          rw [hd0] at hkS; clear * - hlt hkS; omega
    exact Nat.add_le_add_right hmono 1
  have hpow2 : (2 * ops.maxOpSize) ^ h ≤
      2 ^ (Nat.log2 (2 * ops.maxOpSize) + 1) * (S + 1) ^ (Nat.log2 (2 * ops.maxOpSize) + 1) := by
    have hp := Nat.le_trans
      (Nat.pow_le_pow_right (by have := one_le_maxOpSize_bb ops; omega) hh_logS)
      (pow_log2_poly (2 * ops.maxOpSize) 1 1 (S + 1) hS1)
    simpa only [Nat.one_mul] using hp
  have hadd_op : S + ops.maxOpSize ≤ ops.maxOpSize * (S + 1) := by
    have h1 := one_le_maxOpSize_bb ops
    have h2 : S ≤ ops.maxOpSize * S := Nat.le_mul_of_pos_left S h1
    rw [Nat.mul_add, Nat.mul_one]; clear * - h2; omega
  have hM_poly : dedStackM d h ≤
      (2 ^ (Nat.log2 (2 * ops.maxOpSize) + 1) * ops.maxOpSize) *
        (S + 1) ^ (Nat.log2 (2 * ops.maxOpSize) + 2) := by
    have h1 := Nat.mul_le_mul hpow2 hadd_op
    refine Nat.le_trans h1 (le_of_eq ?_)
    have he : (S + 1) ^ (Nat.log2 (2 * ops.maxOpSize) + 2) =
        (S + 1) ^ (Nat.log2 (2 * ops.maxOpSize) + 1) * (S + 1) := by
      rw [show Nat.log2 (2 * ops.maxOpSize) + 2 = (Nat.log2 (2 * ops.maxOpSize) + 1) + 1 from rfl,
        Nat.pow_succ]
    rw [he, Nat.mul_assoc, Nat.mul_left_comm ((S + 1) ^ _), ← Nat.mul_assoc]
  have hL_h : (d.dedLines + 1) * h ≤ (S + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul hLS hh_le_S1
  have hfin : dedSymStepConst kk hsound * (d.dedLines + 1) * h * dedStackM d h ≤
      dedSymConst kk hsound * (S + 1) ^ dedSymExp ops := by
    have h1 : dedSymStepConst kk hsound * (d.dedLines + 1) * h * dedStackM d h =
        dedSymStepConst kk hsound * (((d.dedLines + 1) * h) * dedStackM d h) := by ac_rfl
    rw [h1]
    have h2 := Nat.mul_le_mul_left (dedSymStepConst kk hsound) (Nat.mul_le_mul hL_h hM_poly)
    refine Nat.le_trans h2 (le_of_eq ?_)
    dsimp only [dedSymConst, dedSymExp]
    have he : (S + 1) ^ (Nat.log2 (2 * ops.maxOpSize) + 4) =
        (S + 1) ^ 2 * (S + 1) ^ (Nat.log2 (2 * ops.maxOpSize) + 2) := by
      rw [show Nat.log2 (2 * ops.maxOpSize) + 4 = 2 + (Nat.log2 (2 * ops.maxOpSize) + 2) by omega,
        Nat.pow_add]
    rw [he, Nat.mul_left_comm ((S + 1) ^ 2), ← Nat.mul_assoc (dedSymStepConst kk hsound),
      ← Nat.mul_assoc (dedSymStepConst kk hsound)]
  exact Nat.le_trans hsym0 hfin

end DeductionEliminationCompiler

/-! ## Section 4: `Deduction-Frege ≡_p DAG-Frege ≡_p Tree-Frege` Over Arbitrary Complete Bases -/

section DeductionFregePEquiv

/-- `CNFProofSystem` wrapper for Fitch-style nested **Deduction Frege** proofs over an arbitrary
complete Frege system `(B, R)` with derived Boolean operators `ops : BasisOps B`. -/
@[reducible] def deductionFregeCNFSystem {B : ConnectiveSig} {R : List (FregeRule B)}
    (sys : FregeSystem B R) (ops : BasisOps B) : CNFProofSystem where
  Proof cnf := DeductionFregeProof B R ops (cnfToBalBasis ops cnf)
  size d := d.dedSymbolSize
  sound {n cnf} d := unsatisfiable_of_cnfToBalBasis_taut ops
    (fun ρ => deductionFrege_sound sys.sound d ρ (fun _ h => by cases h))

/-- `Deduction-Frege` linearly `p`-simulates `DAG-Frege` (`C = 1, E = 1`) over any complete
`(B, R, ops)`. -/
theorem deductionFrege_p_simulates_dagFrege {B : ConnectiveSig} {R : List (FregeRule B)}
    (sys : FregeSystem B R) (ops : BasisOps B) :
    PSimulates (deductionFregeCNFSystem sys ops) (fregeCNFSystem sys ops) :=
  ⟨1, 1, fun {n cnf} d =>
    ⟨dagToDeduction ops d, by
      show (dagToDeduction ops d).dedSymbolSize ≤ 1 * (d.dagSymbolSize + cnfSize cnf + n + 2) ^ 1
      rw [Nat.pow_one, Nat.one_mul, (dagToDeduction_metrics ops d).2.1]
      omega⟩⟩

/-- **Bonet–Buss (1993) `DAG-Frege` `p`-Simulates `Deduction-Frege`
(`dagFrege_p_simulates_deductionFrege`):**
For ANY complete Frege system `(B, R)` and derived operators `ops : BasisOps B`, flat
`fregeCNFSystem sys ops` polynomially simulates `deductionFregeCNFSystem sys ops`. -/
theorem dagFrege_p_simulates_deductionFrege {B : ConnectiveSig} {R : List (FregeRule B)}
    (sys : FregeSystem B R) (ops : BasisOps B) :
    PSimulates (fregeCNFSystem sys ops) (deductionFregeCNFSystem sys ops) := by
  obtain ⟨kk⟩ := kalmarKernel_of_fregeSystem sys ops
  refine ⟨dedSymConst kk sys.sound, dedSymExp ops, fun {n cnf} d => ?_⟩
  refine ⟨deductionToDAG kk sys.sound d, ?_⟩
  have hb := (deductionToDAG_bounds kk sys.sound d).2.2.2
  have hle : d.dedSymbolSize + 1 ≤ d.dedSymbolSize + cnfSize cnf + n + 2 := by omega
  exact Nat.le_trans hb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _))

/-- **Deduction-Frege ≡_p DAG-Frege over Arbitrary Bases and Rule Sets (`deductionFrege_p_equiv_frege`):**
For ANY finite functionally complete Boolean basis `B`, sound implicationally complete rule set `R`,
and derived operators `ops : BasisOps B`, nested Deduction Frege and flat DAG Frege are
polynomially equivalent (`CNFPEquiv`). -/
theorem deductionFrege_p_equiv_frege {B : ConnectiveSig} {R : List (FregeRule B)}
    (sys : FregeSystem B R) (ops : BasisOps B) :
    CNFPEquiv (deductionFregeCNFSystem sys ops) (fregeCNFSystem sys ops) :=
  ⟨deductionFrege_p_simulates_dagFrege sys ops, dagFrege_p_simulates_deductionFrege sys ops⟩

private theorem cnfPSim_trans {S₁ S₂ S₃ : CNFProofSystem}
    (h12 : PSimulates S₁ S₂) (h23 : PSimulates S₂ S₃) : PSimulates S₁ S₃ := by
  obtain ⟨c1, k1, f1⟩ := h12
  obtain ⟨c2, k2, f2⟩ := h23
  refine ⟨c1 * (c2 + 1) ^ k1, (k2 + 1) * k1, fun {n cnf} π => ?_⟩
  obtain ⟨π2, h2⟩ := f2 π
  obtain ⟨π1, h1⟩ := f1 π2
  refine ⟨π1, Nat.le_trans h1 ?_⟩
  let Z := S₃.size π + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hZp1 : Z ^ k2 ≤ Z ^ (k2 + 1) := Nat.pow_le_pow_right hZ1 (Nat.le_succ _)
  have hZ1p : Z ≤ Z ^ (k2 + 1) := by
    calc Z = Z ^ 1 := (Nat.pow_one Z).symm
      _ ≤ Z ^ (k2 + 1) := Nat.pow_le_pow_right hZ1 (Nat.succ_pos _)
  have hsum : S₂.size π2 + cnfSize cnf + n + 2 ≤ (c2 + 1) * Z ^ (k2 + 1) := by
    have h2' : S₂.size π2 ≤ c2 * Z ^ (k2 + 1) := Nat.le_trans h2 (Nat.mul_le_mul_left c2 hZp1)
    have hrest : cnfSize cnf + n + 2 ≤ Z ^ (k2 + 1) := Nat.le_trans (by dsimp only [Z]; omega) hZ1p
    rw [Nat.add_mul, Nat.one_mul]; clear * - h2' hrest; omega
  have hpow := Nat.pow_le_pow_left hsum k1
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  exact Nat.le_trans (Nat.mul_le_mul_left c1 hpow) (le_of_eq (Nat.mul_assoc c1 _ _).symm)

/-- **Three-Way Frege Proof-Geometry Equivalence (`tree_dag_deduction_frege_p_equiv`):**
For ANY complete Frege system `(B, R)` and derived operators `ops : BasisOps B`, tree-like Frege,
DAG-like Frege, and nested Fitch-style Deduction Frege are pairwise polynomially equivalent. -/
theorem tree_dag_deduction_frege_p_equiv {B : ConnectiveSig} {R : List (FregeRule B)}
    (sys : FregeSystem B R) (ops : BasisOps B) :
    CNFPEquiv (treeFregeCNFSystem sys ops) (fregeCNFSystem sys ops) ∧
    CNFPEquiv (deductionFregeCNFSystem sys ops) (fregeCNFSystem sys ops) ∧
    CNFPEquiv (treeFregeCNFSystem sys ops) (deductionFregeCNFSystem sys ops) :=
  let hTD := treeFrege_p_equiv_dagFrege sys ops
  let hDD := deductionFrege_p_equiv_frege sys ops
  ⟨hTD, hDD, ⟨cnfPSim_trans hTD.1 hDD.2, cnfPSim_trans hDD.1 hTD.2⟩⟩

end DeductionFregePEquiv

end PNP.BonetBussTreeFregeAndDeduction
