/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GeneralFregeSystemsAndBasesCore
import PNP.SpiraFormulaBalancing
import PNP.FregeTreeAndLogDepthEquiv

/-!
# Dyadic Formula Balancing Between Arbitrary Boolean Bases and Binary Formulas

This module provides polynomial-size, logarithmic-depth compilation from arbitrary finite
Boolean bases (`BasisForm B`) to standard binary formulas (`BForm`), together with
in-system equivalence proofs over Kalmár-complete binary Hilbert Frege systems.

## Main Components

1. **Kalmár Completeness & Substitution (`Section 1`):**
   - Constructive tautology completeness (`bFormComplete`) and proof substitution
     (`bSubst`, `bDagProofSubst`) for `BForm`.
2. **Truth-Table Connective Synthesis & Updates (`Section 2`):**
   - Binary truth-table combinator `tableToBForm` / `connBForm`, congruence
     (`dagCongTable`), and coordinate substitution proofs (`dagTableUpdateIte`).
3. **Dyadic Heavy-Path Balancing & Substitution Homomorphism (`Section 3`):**
   - Log-depth formula compilation (`dyadicToBForm`, `dyadicToBForm_bounds`,
     `bEval_dyadicToBForm`) and polynomial-in-weight substitution homomorphism proofs
     (`dagDyadicToBForm_subst_hom`).
-/

namespace PNP.BasisFormulaBalancing

open PNP.GeneralFregeRobustness

private theorem raw_wfList_eq_all {B : ConnectiveSig} :
    ∀ (xs : List (RawBasisForm B)), RawBasisForm.wfList xs = xs.all RawBasisForm.wf
  | [] => rfl
  | x :: xs => by simp [RawBasisForm.wfList, raw_wfList_eq_all xs]

open PNP.FregeTreeAndDepth (BForm iteForm bEval_iteForm bSize_iteForm bDepth_iteForm_le
  tfId tfId_size tfWeaken tfWeaken_size tfSyl tfSyl_size tfMP_under tfMP_under_size
  tfCurry tfCurry_size tfUncurry tfUncurry_size tfFlip tfFlip_size
  tfAndI_under tfAndI tfAndI_size tfContra tfCaseSplit tfCaseSplit_size tfNegExFalso tfOrE
  tfIffIntro tfIffIntro_size tfIffMP tfIffMPR tfIffRefl tfIffSymm tfIffTrans
  tfIteTrueFwd tfIteTrueFwd_size tfIteTrueBwd tfIteTrueBwd_size
  tfIteFalseFwd tfIteFalseFwd_size tfIteFalseBwd tfIteFalseBwd_size
  tfIffIteOfCases tfIffIteOfCases_size
  list_take_map balAnd bSize_balAnd_le bDepth_balAnd_le
  treeFrege_balAnd_proj treeFrege_balAnd_intro)
open PNP.SpiraFormulaBalancing (spiraBalance bEval_spiraBalance bDepth_spiraBalance_le
  bSize_spiraBalance_le frege_proves_spiraBalance_iff frege_proves_spiraBalance_iff_size
  dagOfTree dagOfTree_size dagMP dagMP_size dagApply1 dagApply1_size dagApply2 dagApply2_size
  dagIffTrans dagIffTrans_size dagIffRefl dagIffRefl_size dagIffSymm dagIffSymm_size
  dagIffMP dagIffMP_size dagIffMPR dagIffMPR_size dagProofCast dagProofCast_size
  tfIteCompose tfIteCompose_bounds dagCongNeg dagCongNeg_bounds dagCongAnd dagCongAnd_bounds
  dagCongOr dagCongOr_bounds dagCongImp dagCongImp_bounds dagCongIteBal dagCongIteBal_bounds)
open PNP.FregeTreeAndLogDepth (pairApply pairComp optApply optComp balChain
  logDepthFrege_p_simulates_frege cnfToBalBForm bEval_cnfToBalBForm bDepth_cnfToBalBForm_le
  dagFregeCNFSystem treeFregeCNFSystem logDepthFregeCNFSystem)

/-- Tree-like Frege proof over `BForm` (`PNP.FregeTreeAndDepth.TreeFregeProof`). -/
abbrev BTreeProof := PNP.FregeTreeAndDepth.TreeFregeProof

/-- Line-based DAG Frege proof over `BForm` (`PNP.FregeTreeAndDepth.DAGFregeProof`). -/
abbrev BDAGProof := PNP.FregeTreeAndDepth.DAGFregeProof

/-- Hilbert Frege axiom schema over `BForm` (`PNP.FregeTreeAndDepth.FregeAxiom`). -/
abbrev BAx := PNP.FregeTreeAndDepth.FregeAxiom

/-- DAG proof step over `BForm` (`PNP.FregeTreeAndDepth.DAGStep`). -/
abbrev BDAGStep := PNP.FregeTreeAndDepth.DAGStep

/-! ### Part 3.1: `BForm` Kalmar Completeness and Schema Substitution -/

private def bFormMaxVar : BForm → Nat
  | .var v => v + 1
  | .bot | .top => 0
  | .neg a => bFormMaxVar a
  | .and a b | .or a b | .imp a b => max (bFormMaxVar a) (bFormMaxVar b)

private def bFormLit (v : Nat) (b : Bool) : BForm :=
  if b then .var v else .neg (.var v)

private def bFoldImp : List (Nat × Bool) → BForm → BForm
  | [], φ => φ
  | p :: ps, φ => .imp (bFormLit p.1 p.2) (bFoldImp ps φ)

private def tfBFoldAx : (ctx : List (Nat × Bool)) → {φ : BForm} → BTreeProof φ → BTreeProof (bFoldImp ctx φ)
  | [], _, π => π | _ :: ps, _, π => tfWeaken _ (tfBFoldAx ps π)

private def tfBFoldWeak (L : BForm) : (ctx : List (Nat × Bool)) → BTreeProof (.imp L (bFoldImp ctx L))
  | [] => tfId L | q :: qs => tfCurry (tfSyl (.ax (.axAndEL L (bFormLit q.1 q.2))) (tfBFoldWeak L qs))

private def tfBFoldMPHelp : (ctx : List (Nat × Bool)) → (a b : BForm) →
    BTreeProof (.imp (bFoldImp ctx (.imp a b)) (.imp (bFoldImp ctx a) (bFoldImp ctx b)))
  | [], a, b => tfId (.imp a b)
  | p :: ps, a, b => tfSyl (.mp (.ax (.axS (bFormLit p.1 p.2) _ _)) (tfWeaken _ (tfBFoldMPHelp ps a b)))
      (.ax (.axS (bFormLit p.1 p.2) (bFoldImp ps a) (bFoldImp ps b)))

private def tfBFoldMP (ctx : List (Nat × Bool)) {a b : BForm} (p1 : BTreeProof (bFoldImp ctx (.imp a b)))
    (p2 : BTreeProof (bFoldImp ctx a)) : BTreeProof (bFoldImp ctx b) := .mp (.mp (tfBFoldMPHelp ctx a b) p1) p2

private def tfBFoldLitMem : ∀ (ctx : List (Nat × Bool)) (v : Nat) (b : Bool),
    (v, b) ∈ ctx → BTreeProof (bFoldImp ctx (bFormLit v b))
  | [], _, _, h => False.elim (List.not_mem_nil h)
  | p :: ps, v, b, h => if heq : (v, b) = p then heq ▸ tfBFoldWeak (bFormLit v b) ps
      else tfWeaken _ (tfBFoldLitMem ps v b ((List.mem_cons.mp h).resolve_left heq))

private def simTarget (ctx : List (Nat × Bool)) (φ : BForm) : Bool → BForm
  | true => bFoldImp ctx φ | false => bFoldImp ctx (.neg φ)

private def castSimTrue {ctx : List (Nat × Bool)} {φ : BForm} {b : Bool} (hb : b = true)
    (π : BTreeProof (simTarget ctx φ b)) : BTreeProof (bFoldImp ctx φ) := by subst hb; exact π

private def castSimFalse {ctx : List (Nat × Bool)} {φ : BForm} {b : Bool} (hb : b = false)
    (π : BTreeProof (simTarget ctx φ b)) : BTreeProof (bFoldImp ctx (.neg φ)) := by subst hb; exact π

private def simTargetOfTrue {ctx : List (Nat × Bool)} {φ : BForm} {b : Bool} (hb : b = true)
    (π : BTreeProof (bFoldImp ctx φ)) : BTreeProof (simTarget ctx φ b) := hb ▸ π

private def simTargetOfFalse {ctx : List (Nat × Bool)} {φ : BForm} {b : Bool} (hb : b = false)
    (π : BTreeProof (bFoldImp ctx (.neg φ))) : BTreeProof (simTarget ctx φ b) := hb ▸ π

private def tfDoubleNegI (a : BForm) : BTreeProof (.imp a (.neg (.neg a))) :=
  tfSyl (tfFlip (.ax (.axNegE a))) (.ax (.axNegI (.neg a)))

private def tfNegAndNegToNegOr (a b : BForm) :
    BTreeProof (.imp (.neg a) (.imp (.neg b) (.neg (.or a b)))) :=
  let pA : BTreeProof (.imp (.and (.neg a) (.neg b)) (.imp a .bot)) :=
    tfSyl (.ax (.axAndEL (.neg a) (.neg b))) (.ax (.axNegE a))
  let pB : BTreeProof (.imp (.and (.neg a) (.neg b)) (.imp b .bot)) :=
    tfSyl (.ax (.axAndER (.neg a) (.neg b))) (.ax (.axNegE b))
  let pOr : BTreeProof (.imp (.or a b) (.imp (.and (.neg a) (.neg b)) .bot)) :=
    tfOrE (tfFlip pA) (tfFlip pB)
  tfCurry (tfSyl (tfFlip pOr) (.ax (.axNegI (.or a b))))

private def tfPosNegToNegImp (a b : BForm) :
    BTreeProof (.imp a (.imp (.neg b) (.neg (.imp a b)))) :=
  let g1 : BTreeProof (.imp (.and (.imp a b) (.and a (.neg b))) b) :=
    tfMP_under (.ax (.axAndEL (.imp a b) (.and a (.neg b))))
      (tfSyl (.ax (.axAndER (.imp a b) (.and a (.neg b)))) (.ax (.axAndEL a (.neg b))))
  let g2 : BTreeProof (.imp (.and (.imp a b) (.and a (.neg b))) (.neg b)) :=
    tfSyl (.ax (.axAndER (.imp a b) (.and a (.neg b)))) (.ax (.axAndER a (.neg b)))
  let g3 : BTreeProof (.imp (.and (.imp a b) (.and a (.neg b))) .bot) :=
    tfMP_under (tfSyl g2 (.ax (.axNegE b))) g1
  tfCurry (tfSyl (tfFlip (tfCurry g3)) (.ax (.axNegI (.imp a b))))

private def bFormSimEval (ctx : List (Nat × Bool)) (ρ : Nat → Bool) :
    (φ : BForm) → (∀ v < bFormMaxVar φ, (v, ρ v) ∈ ctx) →
      BTreeProof (simTarget ctx φ (φ.bEval ρ))
  | .var v, hctx =>
      let hmem := hctx v (Nat.lt_succ_self v)
      match hρ : ρ v with
      | true => simTargetOfTrue hρ (tfBFoldLitMem ctx v true (hρ ▸ hmem))
      | false => simTargetOfFalse hρ (tfBFoldLitMem ctx v false (hρ ▸ hmem))
  | .top, _ => tfBFoldAx ctx (.ax .axTop)
  | .bot, _ => tfBFoldAx ctx (.mp (.ax (.axNegI .bot)) (tfId .bot))
  | .neg a, hctx =>
      let iha := bFormSimEval ctx ρ a hctx
      match ha : a.bEval ρ with
      | true =>
          let hres := tfBFoldMP ctx (tfBFoldAx ctx (tfDoubleNegI a)) (castSimTrue ha iha)
          simTargetOfFalse (by simp [BForm.bEval, ha]) hres
      | false =>
          simTargetOfTrue (by simp [BForm.bEval, ha]) (castSimFalse ha iha)
  | .and a b, hctx =>
      let iha := bFormSimEval ctx ρ a fun v hv => hctx v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))
      let ihb := bFormSimEval ctx ρ b fun v hv => hctx v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _))
      match ha : a.bEval ρ, hb : b.bEval ρ with
      | true, true => simTargetOfTrue (by simp [BForm.bEval, ha, hb])
          (tfBFoldMP ctx (tfBFoldMP ctx (tfBFoldAx ctx (.ax (.axAndI a b))) (castSimTrue ha iha)) (castSimTrue hb ihb))
      | false, _ => simTargetOfFalse (by simp [BForm.bEval, ha])
          (tfBFoldMP ctx (tfBFoldAx ctx (tfContra (.ax (.axAndEL a b)))) (castSimFalse ha iha))
      | true, false => simTargetOfFalse (by simp [BForm.bEval, ha, hb])
          (tfBFoldMP ctx (tfBFoldAx ctx (tfContra (.ax (.axAndER a b)))) (castSimFalse hb ihb))
  | .or a b, hctx =>
      let iha := bFormSimEval ctx ρ a fun v hv => hctx v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))
      let ihb := bFormSimEval ctx ρ b fun v hv => hctx v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _))
      match ha : a.bEval ρ, hb : b.bEval ρ with
      | true, _ => simTargetOfTrue (by simp [BForm.bEval, ha])
          (tfBFoldMP ctx (tfBFoldAx ctx (.ax (.axOrIL a b))) (castSimTrue ha iha))
      | false, true => simTargetOfTrue (by simp [BForm.bEval, ha, hb])
          (tfBFoldMP ctx (tfBFoldAx ctx (.ax (.axOrIR a b))) (castSimTrue hb ihb))
      | false, false => simTargetOfFalse (by simp [BForm.bEval, ha, hb])
          (tfBFoldMP ctx (tfBFoldMP ctx (tfBFoldAx ctx (tfNegAndNegToNegOr a b))
            (castSimFalse ha iha)) (castSimFalse hb ihb))
  | .imp a b, hctx =>
      let iha := bFormSimEval ctx ρ a fun v hv => hctx v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))
      let ihb := bFormSimEval ctx ρ b fun v hv => hctx v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _))
      match ha : a.bEval ρ, hb : b.bEval ρ with
      | _, true => simTargetOfTrue (by simp [BForm.bEval, hb])
          (tfBFoldMP ctx (tfBFoldAx ctx (.ax (.axK b a))) (castSimTrue hb ihb))
      | false, false => simTargetOfTrue (by simp [BForm.bEval, ha, hb])
          (tfBFoldMP ctx (tfBFoldAx ctx (tfNegExFalso a b)) (castSimFalse ha iha))
      | true, false => simTargetOfFalse (by simp [BForm.bEval, ha, hb])
          (tfBFoldMP ctx (tfBFoldMP ctx (tfBFoldAx ctx (tfPosNegToNegImp a b))
            (castSimTrue ha iha)) (castSimFalse hb ihb))

private def bFormKalmarAux (φ : BForm) (htaut : φ.IsTautology) :
    (k : Nat) → (ctx : List (Nat × Bool)) → (ρ : Nat → Bool) →
      (∀ v, k ≤ v → v < bFormMaxVar φ → (v, ρ v) ∈ ctx) →
      BTreeProof (bFoldImp ctx φ)
  | 0, ctx, ρ, hctx =>
      castSimTrue (htaut ρ) (bFormSimEval ctx ρ φ (fun v hv => hctx v (Nat.zero_le v) hv))
  | k + 1, ctx, ρ, hctx =>
      if hlt : k < bFormMaxVar φ then
        let ρT : Nat → Bool := fun v => if v = k then true else ρ v
        let ρF : Nat → Bool := fun v => if v = k then false else ρ v
        let pT : BTreeProof (.imp (.var k) (bFoldImp ctx φ)) :=
          bFormKalmarAux φ htaut k ((k, true) :: ctx) ρT (fun v hv1 hv2 => by
            rcases Nat.lt_or_eq_of_le hv1 with hv_gt | rfl
            · have hne : v ≠ k := by omega
              simp only [ρT, hne, ↓reduceIte]
              exact List.mem_cons_of_mem _ (hctx v hv_gt hv2)
            · simp only [ρT, ↓reduceIte]; exact List.mem_cons_self ..)
        let pF : BTreeProof (.imp (.neg (.var k)) (bFoldImp ctx φ)) :=
          bFormKalmarAux φ htaut k ((k, false) :: ctx) ρF (fun v hv1 hv2 => by
            rcases Nat.lt_or_eq_of_le hv1 with hv_gt | rfl
            · have hne : v ≠ k := by omega
              simp only [ρF, hne, ↓reduceIte]
              exact List.mem_cons_of_mem _ (hctx v hv_gt hv2)
            · simp only [ρF, ↓reduceIte]; exact List.mem_cons_self ..)
        tfCaseSplit pT pF
      else
        bFormKalmarAux φ htaut k ctx ρ (fun _v hv1 hv2 =>
          hctx _v (by omega) hv2)

/-- Constructive Kalmar completeness for `BForm`: every tautological `BForm` has a computable
tree-like Hilbert Frege proof (`BTreeProof φ`). -/
def bFormComplete (φ : BForm) (htaut : φ.IsTautology) : BTreeProof φ :=
  bFormKalmarAux φ htaut (bFormMaxVar φ) [] (fun _ => false)
    (fun _ hv1 hv2 => False.elim (Nat.not_lt_of_ge hv1 hv2))

/-- Syntactic variable substitution on `BForm`. -/
def bSubst (τ : Nat → BForm) : BForm → BForm
  | .var v => τ v
  | .bot => .bot
  | .top => .top
  | .neg a => .neg (bSubst τ a)
  | .and a b => .and (bSubst τ a) (bSubst τ b)
  | .or a b => .or (bSubst τ a) (bSubst τ b)
  | .imp a b => .imp (bSubst τ a) (bSubst τ b)

/-- Bound on `(bSubst τ φ).bSize`. -/
theorem bSize_bSubst_le (τ : Nat → BForm) (M : Nat) (hM : ∀ v, (τ v).bSize ≤ M) :
    ∀ φ : BForm, (bSubst τ φ).bSize ≤ φ.bSize * M
  | .var v => by simp only [bSubst, BForm.bSize, Nat.one_mul]; exact hM v
  | .bot | .top => by have hpos := Nat.le_trans (τ 0).bSize_pos (hM 0); dsimp only [bSubst, BForm.bSize]; omega
  | .neg a => by
      have ih := bSize_bSubst_le τ M hM a; have hpos := Nat.le_trans (τ 0).bSize_pos (hM 0)
      dsimp only [bSubst, BForm.bSize]; rw [Nat.add_mul, Nat.one_mul]; omega
  | .and a b | .or a b | .imp a b => by
      have iha := bSize_bSubst_le τ M hM a; have ihb := bSize_bSubst_le τ M hM b
      have hpos := Nat.le_trans (τ 0).bSize_pos (hM 0)
      dsimp only [bSubst, BForm.bSize]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

/-- Bound on `(bSubst τ φ).bDepth`. -/
theorem bDepth_bSubst_le (τ : Nat → BForm) (D : Nat) (hD : ∀ v, (τ v).bDepth ≤ D) :
    ∀ φ : BForm, (bSubst τ φ).bDepth ≤ φ.bDepth + D
  | .var v => by simpa [bSubst, BForm.bDepth] using hD v
  | .bot | .top => by dsimp only [bSubst, BForm.bDepth]; omega
  | .neg a => by have := bDepth_bSubst_le τ D hD a; dsimp only [bSubst, BForm.bDepth]; omega
  | .and a b | .or a b | .imp a b => by
      have iha := bDepth_bSubst_le τ D hD a; have ihb := bDepth_bSubst_le τ D hD b
      dsimp only [bSubst, BForm.bDepth]; omega

private def bAxSubst (τ : Nat → BForm) : BAx → BAx
  | .axK a b => .axK (bSubst τ a) (bSubst τ b) | .axS a b c => .axS (bSubst τ a) (bSubst τ b) (bSubst τ c)
  | .axTop => .axTop | .axBotE a => .axBotE (bSubst τ a) | .axNegI a => .axNegI (bSubst τ a)
  | .axNegE a => .axNegE (bSubst τ a) | .axDNE a => .axDNE (bSubst τ a)
  | .axAndI a b => .axAndI (bSubst τ a) (bSubst τ b) | .axAndEL a b => .axAndEL (bSubst τ a) (bSubst τ b)
  | .axAndER a b => .axAndER (bSubst τ a) (bSubst τ b) | .axOrIL a b => .axOrIL (bSubst τ a) (bSubst τ b)
  | .axOrIR a b => .axOrIR (bSubst τ a) (bSubst τ b) | .axOrE a b c => .axOrE (bSubst τ a) (bSubst τ b) (bSubst τ c)

private theorem bAxSubst_formula (τ : Nat → BForm) (a : BAx) : (bAxSubst τ a).formula = bSubst τ a.formula := by
  cases a <;> rfl

private def bStepSubst (τ : Nat → BForm) : BDAGStep → BDAGStep
  | .ax a => .ax (bAxSubst τ a) | .mp i j concl => .mp i j (bSubst τ concl)

private theorem bStepSubst_formula (τ : Nat → BForm) (s : BDAGStep) :
    (bStepSubst τ s).formula = bSubst τ s.formula := by
  cases s with | ax a => exact bAxSubst_formula τ a | mp _ _ _ => rfl

/-- Syntactic variable substitution applied line-by-line to a `BDAGProof`. -/
def bDagProofSubst {φ : BForm} (τ : Nat → BForm) (π : BDAGProof φ) : BDAGProof (bSubst τ φ) where
  steps := π.steps.map (bStepSubst τ)
  nonempty := by simp [π.nonempty]
  valid := by
    intro k hk; rw [List.length_map] at hk; have hv := π.valid k hk; rw [List.getElem_map]
    cases hs : π.steps[k] with
    | ax _ => rfl
    | mp i j concl =>
        rw [hs] at hv; dsimp only [bStepSubst, PNP.FregeTreeAndDepth.DAGStep.isValid] at hv ⊢
        let lines := (List.take k π.steps).map PNP.FregeTreeAndDepth.DAGStep.formula
        have hprev : (List.take k (π.steps.map (bStepSubst τ))).map PNP.FregeTreeAndDepth.DAGStep.formula =
            lines.map (bSubst τ) := by
          rw [list_take_map, List.map_map, List.map_map]
          exact List.map_congr_left (fun s _ => bStepSubst_formula τ s)
        rw [hprev]
        let lines' := lines.map (bSubst τ)
        have hmi : lines'[i]? = lines[i]?.map (bSubst τ) := by simp [lines']
        have hmj : lines'[j]? = lines[j]?.map (bSubst τ) := by simp [lines']
        change (match lines'[i]?, lines'[j]? with
          | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = bSubst τ concl) | _, _ => false) = true
        rw [hmi, hmj]
        change (match lines[i]?, lines[j]? with
          | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = concl) | _, _ => false) = true at hv
        cases hi : lines[i]? <;> cases hj : lines[j]? <;> simp only [hi, hj] at hv
        · simp at hv
        · simp at hv
        · simp at hv
        · rename_i fi fj; dsimp only [Option.map]; cases fi with
          | imp ant c =>
              dsimp only [bSubst] at hv ⊢; rw [decide_eq_true_eq] at hv ⊢
              rcases hv with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
          | _ => simp at hv
  concl_eq := by rw [List.getLast_map, bStepSubst_formula, π.concl_eq]

/-- Size bound for `bDagProofSubst`. -/
theorem bDagProofSubst_size {φ : BForm} (τ : Nat → BForm) (M : Nat)
    (hM : ∀ v, (τ v).bSize ≤ M) (π : BDAGProof φ) :
    (bDagProofSubst τ π).dagSize ≤ π.dagSize * M := by
  dsimp only [PNP.FregeTreeAndDepth.DAGFregeProof.dagSize,
    PNP.FregeTreeAndDepth.DAGFregeProof.lines, bDagProofSubst]
  rw [List.map_map]
  have haux : ∀ xs : List BDAGStep,
      (xs.map (fun s => (bSubst τ s.formula).bSize)).sum ≤
      (xs.map (fun s => s.formula.bSize)).sum * M := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, Nat.add_mul]
        have h1 := bSize_bSubst_le τ M hM x.formula
        omega
  simpa [Function.comp_def, bStepSubst_formula] using haux π.steps

/-! ### Part 3.2: Truth-Table `BForm` Connective Gadgets, Congruence, and Update Algebra -/

/-- Canonical `BForm` `iteForm`-tree implementing an `m`-ary Boolean truth table `tt`. -/
def tableToBForm : (m : Nat) → ((Fin m → Bool) → Bool) → (Fin m → BForm) → BForm
  | 0, tt, _ => if tt Fin.elim0 then .top else .bot
  | m + 1, tt, xs =>
      iteForm (xs 0)
        (tableToBForm m (fun r => tt (Fin.cons true r)) (fun j => xs j.succ))
        (tableToBForm m (fun r => tt (Fin.cons false r)) (fun j => xs j.succ))

/-- Truth-table `BForm` representation of connective `c` of basis `B` applied to `args`. -/
def connBForm (B : ConnectiveSig) (c : Fin B.numConns) (args : Fin (B.arity c) → BForm) :
    BForm :=
  tableToBForm (B.arity c) (B.sem c) args

private theorem tableToBForm_congr (m : Nat) (tt : (Fin m → Bool) → Bool)
    {xs ys : Fin m → BForm} (h : ∀ i, xs i = ys i) :
    tableToBForm m tt xs = tableToBForm m tt ys := by
  have hfn : xs = ys := funext h
  rw [hfn]

/-- Exact Boolean semantics of `tableToBForm`. -/
theorem bEval_tableToBForm (ρ : Nat → Bool) :
    ∀ (m : Nat) (tt : (Fin m → Bool) → Bool) (xs : Fin m → BForm),
      (tableToBForm m tt xs).bEval ρ = tt (fun i => (xs i).bEval ρ)
  | 0, tt, xs => by
      have hvec : (fun i : Fin 0 => (xs i).bEval ρ) = Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [hvec]; dsimp only [tableToBForm]
      cases h : tt Fin.elim0 <;> rfl
  | m + 1, tt, xs => by
      dsimp only [tableToBForm]
      rw [bEval_iteForm, bEval_tableToBForm ρ m, bEval_tableToBForm ρ m]
      have hvec : (fun i : Fin (m + 1) => (xs i).bEval ρ) =
          Fin.cons ((xs 0).bEval ρ) (fun j : Fin m => (xs j.succ).bEval ρ) :=
        funext (Fin.cases rfl (fun _ => rfl))
      rw [hvec]
      cases (xs 0).bEval ρ <;> simp

/-- Depth bound for `tableToBForm`: at most `3 * m + max_i (xs i).bDepth`. -/
theorem bDepth_tableToBForm_le :
    ∀ (m : Nat) (tt : (Fin m → Bool) → Bool) (xs : Fin m → BForm),
      (tableToBForm m tt xs).bDepth ≤ 3 * m + finMax m (fun i => (xs i).bDepth)
  | 0, tt, _ => by
      dsimp only [tableToBForm, finMax]
      cases tt Fin.elim0 <;> simp [BForm.bDepth]
  | m + 1, tt, xs => by
      dsimp only [tableToBForm]
      have hd := bDepth_iteForm_le (xs 0)
        (tableToBForm m (fun r => tt (Fin.cons true r)) (fun j => xs j.succ))
        (tableToBForm m (fun r => tt (Fin.cons false r)) (fun j => xs j.succ))
      have ihT := bDepth_tableToBForm_le m (fun r => tt (Fin.cons true r)) (fun j => xs j.succ)
      have ihF := bDepth_tableToBForm_le m (fun r => tt (Fin.cons false r)) (fun j => xs j.succ)
      have h0 := le_finMax (m + 1) (fun i => (xs i).bDepth) 0
      have htail : finMax m (fun j => (xs j.succ).bDepth) ≤
          finMax (m + 1) (fun i => (xs i).bDepth) := by
        dsimp only [finMax]; exact Nat.le_max_right _ _
      omega

/-- Size bound for `tableToBForm`: at most `8 * 3 ^ m * (1 + max_i (xs i).bSize)`. -/
theorem bSize_tableToBForm_le :
    ∀ (m : Nat) (tt : (Fin m → Bool) → Bool) (xs : Fin m → BForm),
      (tableToBForm m tt xs).bSize ≤ 8 * 3 ^ m * (1 + finMax m (fun i => (xs i).bSize))
  | 0, tt, _ => by
      dsimp only [tableToBForm, finMax]
      cases tt Fin.elim0 <;> simp [BForm.bSize]
  | m + 1, tt, xs => by
      dsimp only [tableToBForm]
      have hs := bSize_iteForm (xs 0)
        (tableToBForm m (fun r => tt (Fin.cons true r)) (fun j => xs j.succ))
        (tableToBForm m (fun r => tt (Fin.cons false r)) (fun j => xs j.succ))
      have ihT := bSize_tableToBForm_le m (fun r => tt (Fin.cons true r)) (fun j => xs j.succ)
      have ihF := bSize_tableToBForm_le m (fun r => tt (Fin.cons false r)) (fun j => xs j.succ)
      have h0 := le_finMax (m + 1) (fun i => (xs i).bSize) 0
      have htail : finMax m (fun j => (xs j.succ).bSize) ≤
          finMax (m + 1) (fun i => (xs i).bSize) := by
        dsimp only [finMax]; exact Nat.le_max_right _ _
      have hp3 : 1 ≤ 3 ^ m := Nat.pow_pos (by omega)
      let M := finMax (m + 1) (fun i => (xs i).bSize)
      let T := 3 ^ m * (1 + M)
      have hpos : 1 ≤ T := Nat.mul_pos hp3 (by omega)
      have hM : (xs 0).bSize ≤ M ∧ finMax m (fun j => (xs j.succ).bSize) ≤ M := ⟨h0, htail⟩
      have hmul1 : (xs 0).bSize ≤ T :=
        Nat.le_trans hM.1 (Nat.le_trans (Nat.le_add_left M 1) (Nat.le_mul_of_pos_left _ hp3))
      have hmulT : (tableToBForm m (fun r => tt (Fin.cons true r)) (fun j => xs j.succ)).bSize ≤
          8 * T := by
        have := Nat.mul_le_mul_left (8 * 3 ^ m) (show 1 + finMax m (fun j => (xs j.succ).bSize) ≤ 1 + M by omega)
        have heq : 8 * 3 ^ m * (1 + M) = 8 * T := by dsimp only [T]; ring
        omega
      have hmulF : (tableToBForm m (fun r => tt (Fin.cons false r)) (fun j => xs j.succ)).bSize ≤
          8 * T := by
        have := Nat.mul_le_mul_left (8 * 3 ^ m) (show 1 + finMax m (fun j => (xs j.succ).bSize) ≤ 1 + M by omega)
        have heq : 8 * 3 ^ m * (1 + M) = 8 * T := by dsimp only [T]; ring
        omega
      have hpow : 8 * 3 ^ (m + 1) * (1 + M) = 24 * T := by
        dsimp only [T]; rw [Nat.pow_succ]; ring
      rw [hpow]; omega

/-- Congruence proof in `BDAGProof` lifting child equivalences through `tableToBForm`. -/
def dagCongTable :
    (m : Nat) → (tt : (Fin m → Bool) → Bool) → (xs ys : Fin m → BForm) →
    ((i : Fin m) → BDAGProof ((xs i).iff (ys i))) →
    BDAGProof ((tableToBForm m tt xs).iff (tableToBForm m tt ys))
  | 0, tt, _, _, _ => dagIffRefl (if tt Fin.elim0 then .top else .bot)
  | m + 1, tt, xs, ys, πs =>
      dagCongIteBal (πs 0)
        (dagCongTable m (fun r => tt (Fin.cons true r)) (fun j => xs j.succ) (fun j => ys j.succ)
          (fun j => πs j.succ))
        (dagCongTable m (fun r => tt (Fin.cons false r)) (fun j => xs j.succ) (fun j => ys j.succ)
          (fun j => πs j.succ))

private theorem finMax_le_of_forall :
    ∀ (n : Nat) (f : Fin n → Nat) (bnd : Nat), (∀ i, f i ≤ bnd) → finMax n f ≤ bnd
  | 0, _, _, _ => by dsimp only [finMax]; exact Nat.zero_le _
  | n + 1, f, bnd, hf => by
      dsimp only [finMax]
      exact Nat.max_le.mpr ⟨hf 0, finMax_le_of_forall n (fun j => f j.succ) bnd fun j => hf j.succ⟩

/-- Polynomial (exponential in fixed arity `m`) size bound for `dagCongTable`. -/
theorem dagCongTable_size :
    ∀ (m : Nat) (tt : (Fin m → Bool) → Bool) (xs ys : Fin m → BForm)
      (πs : (i : Fin m) → BDAGProof ((xs i).iff (ys i))),
      (dagCongTable m tt xs ys πs).dagSize ≤
        10 ^ 8 * 4 ^ m * (1 + finMax m (fun i => (xs i).bSize + (ys i).bSize + (πs i).dagSize))
  | 0, tt, _, _, _ => by
      dsimp only [dagCongTable, finMax]
      have hsz : (if tt Fin.elim0 then (BForm.top : BForm) else .bot).bSize = 1 := by split_ifs <;> rfl
      have h := dagIffRefl_size (if tt Fin.elim0 then (BForm.top : BForm) else .bot); rw [hsz] at h
      exact Nat.le_trans h (by norm_num)
  | m + 1, tt, xs, ys, πs => by
      dsimp only [dagCongTable]
      let xs' := fun j : Fin m => xs j.succ; let ys' := fun j : Fin m => ys j.succ
      let πs' := fun j : Fin m => πs j.succ
      let ttT := fun r => tt (Fin.cons true r); let ttF := fun r => tt (Fin.cons false r)
      let xT := tableToBForm m ttT xs'; let xF := tableToBForm m ttF xs'
      let yT := tableToBForm m ttT ys'; let yF := tableToBForm m ttF ys'
      have hc := (dagCongIteBal_bounds (πs 0) (dagCongTable m ttT xs' ys' πs')
        (dagCongTable m ttF xs' ys' πs')).1
      let M := finMax (m + 1) (fun i => (xs i).bSize + (ys i).bSize + (πs i).dagSize)
      have h0 := le_finMax (m + 1) (fun i => (xs i).bSize + (ys i).bSize + (πs i).dagSize) 0
      have htail : finMax m (fun j => (xs' j).bSize + (ys' j).bSize + (πs' j).dagSize) ≤ M := Nat.le_max_right _ _
      have hp4 : 1 ≤ 4 ^ m := Nat.pow_pos (by omega); let U := 4 ^ m * (1 + M)
      have hU : 1 ≤ U := Nat.mul_pos hp4 (by omega)
      have hm_le : M ≤ U := Nat.le_trans (Nat.le_add_left M 1) (Nat.le_mul_of_pos_left _ hp4)
      have h3M : 8 * 3 ^ m * (1 + M) ≤ 8 * U := by
        simpa [U, Nat.mul_assoc] using
          Nat.mul_le_mul_right (1 + M) (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) m))
      have hbT : ∀ (z : Fin m → BForm), (∀ j, (z j).bSize ≤ M) → ∀ tt0, (tableToBForm m tt0 z).bSize ≤ 8 * U :=
        fun z hz tt0 => Nat.le_trans (bSize_tableToBForm_le m tt0 z)
          (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (finMax_le_of_forall m _ M hz) 1)) h3M)
      have hj : ∀ j, (xs' j).bSize + (ys' j).bSize + (πs' j).dagSize ≤ M := fun j =>
        Nat.le_trans (le_finMax m (fun q => (xs' q).bSize + (ys' q).bSize + (πs' q).dagSize) j) htail
      have hsxT := hbT xs' (fun j => by have := hj j; omega) ttT
      have hsxF := hbT xs' (fun j => by have := hj j; omega) ttF
      have hsyT := hbT ys' (fun j => by have := hj j; omega) ttT
      have hsyF := hbT ys' (fun j => by have := hj j; omega) ttF
      have hUeq : 10 ^ 8 * 4 ^ m * (1 + M) = 10 ^ 8 * U := by dsimp only [U]; ring
      have ihT := hUeq ▸ Nat.le_trans (dagCongTable_size m ttT xs' ys' πs') (Nat.mul_le_mul_left _ (by omega))
      have ihF := hUeq ▸ Nat.le_trans (dagCongTable_size m ttF xs' ys' πs') (Nat.mul_le_mul_left _ (by omega))
      have hpow : 10 ^ 8 * 4 ^ (m + 1) * (1 + M) = 4 * (10 ^ 8 * U) := by dsimp only [U]; rw [Nat.pow_succ]; ring
      have hxy0 : (xs 0).bSize + (ys 0).bSize + (πs 0).dagSize ≤ U := Nat.le_trans h0 hm_le
      have hszSum : (xs 0).bSize + (ys 0).bSize + xT.bSize + yT.bSize + xF.bSize + yF.bSize ≤ 33 * U := by
        dsimp only [xT, xF, yT, yF]; clear hc ihT ihF h0 htail; omega
      have hcomb := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left 2 (by omega : (πs 0).dagSize ≤ U)) ihT) ihF)
        (by have := Nat.mul_le_mul_left 800000 hszSum; omega :
          800000 * ((xs 0).bSize + (ys 0).bSize + xT.bSize + yT.bSize + xF.bSize + yF.bSize) + 1500000 ≤ 28000000 * U)
      rw [hpow]
      exact Nat.le_trans hc (Nat.le_trans (by simpa only [xT, xF, yT, yF, Nat.add_assoc] using hcomb) (by omega))

/-- Point-update of a `Fin m → BForm` vector at coordinate `i`. -/
def updateFin {m : Nat} (xs : Fin m → BForm) (i : Fin m) (x : BForm) : Fin m → BForm :=
  fun j => if j = i then x else xs j

private def tfNegBot : BTreeProof (.neg .bot) :=
  .mp (.ax (.axNegI .bot)) (tfId .bot)

private theorem tfNegBot_size : tfNegBot.treeSize ≤ 60 := by
  have hi := tfId_size .bot
  dsimp only [tfNegBot, PNP.FregeTreeAndDepth.TreeFregeProof.treeSize,
    PNP.FregeTreeAndDepth.FregeAxiom.formula, BForm.bSize] at hi ⊢
  omega

private def tfIteFwdToConst {cond src dst sub : BForm}
    (hFwd : BTreeProof (.imp cond (.imp src sub)))
    (hLift : BTreeProof (.imp sub dst)) :
    BTreeProof (.imp cond (.imp src dst)) :=
  tfCurry (tfSyl (tfUncurry hFwd) hLift)

private theorem tfIteFwdToConst_size {cond src dst sub : BForm}
    (hFwd : BTreeProof (.imp cond (.imp src sub)))
    (hLift : BTreeProof (.imp sub dst)) :
    (tfIteFwdToConst hFwd hLift).treeSize ≤
      hFwd.treeSize + hLift.treeSize +
        250 * (cond.bSize + src.bSize + dst.bSize + sub.bSize + 1) + 250 := by
  dsimp only [tfIteFwdToConst]
  have h1 := tfUncurry_size hFwd
  have h2 := tfSyl_size (tfUncurry hFwd) hLift
  have h3 := tfCurry_size (tfSyl (tfUncurry hFwd) hLift)
  have h4 : (BForm.and cond src).bSize = cond.bSize + src.bSize + 1 := rfl
  rw [h4] at h2
  omega

private def tfIteConstBranch {cond src dst sub : BForm}
    (hExt : BTreeProof (.imp src sub))
    (hBwd : BTreeProof (.imp cond (.imp sub dst))) :
    BTreeProof (.imp cond (.imp src dst)) :=
  tfCurry (tfMP_under (tfSyl (.ax (.axAndEL cond src)) hBwd)
    (tfSyl (.ax (.axAndER cond src)) hExt))

private theorem tfIteConstBranch_size {cond src dst sub : BForm}
    (hExt : BTreeProof (.imp src sub))
    (hBwd : BTreeProof (.imp cond (.imp sub dst))) :
    (tfIteConstBranch hExt hBwd).treeSize ≤
      hExt.treeSize + hBwd.treeSize +
        250 * (cond.bSize + src.bSize + dst.bSize + sub.bSize + 1) + 250 := by
  dsimp only [tfIteConstBranch]
  have hL := tfSyl_size (.ax (.axAndEL cond src)) hBwd
  have hR := tfSyl_size (.ax (.axAndER cond src)) hExt
  have hM := tfMP_under_size (tfSyl (.ax (.axAndEL cond src)) hBwd)
    (tfSyl (.ax (.axAndER cond src)) hExt)
  have hC := tfCurry_size (tfMP_under (tfSyl (.ax (.axAndEL cond src)) hBwd)
    (tfSyl (.ax (.axAndER cond src)) hExt))
  dsimp only [PNP.FregeTreeAndDepth.TreeFregeProof.treeSize,
    PNP.FregeTreeAndDepth.FregeAxiom.formula, BForm.bSize] at hL hR hM hC
  omega

private def dagIteWrap (a b c : BForm) :
    BDAGProof ((iteForm a b c).iff (iteForm a (iteForm .top b c) (iteForm .bot b c))) :=
  let hTF := tfIteFwdToConst (tfIteTrueFwd a b c) (.mp (tfIteTrueBwd .top b c) (.ax .axTop))
  let hTB := tfIteConstBranch (.mp (tfIteTrueFwd .top b c) (.ax .axTop)) (tfIteTrueBwd a b c)
  let hFF := tfIteFwdToConst (tfIteFalseFwd a b c) (.mp (tfIteFalseBwd .bot b c) tfNegBot)
  let hFB := tfIteConstBranch (.mp (tfIteFalseFwd .bot b c) tfNegBot) (tfIteFalseBwd a b c)
  dagOfTree (tfIffIteOfCases hTF hTB hFF hFB)

private theorem b_syl_le {φ ψ χ : BForm} {p₁ : BTreeProof (.imp φ ψ)} {p₂ : BTreeProof (.imp ψ χ)}
    {A B C : Nat} (h1 : p₁.treeSize ≤ A) (h2 : p₂.treeSize ≤ B)
    (hc : 8 * φ.bSize + 7 * ψ.bSize + 7 * χ.bSize + 16 ≤ C) : (tfSyl p₁ p₂).treeSize ≤ A + B + C := by
  have hs := tfSyl_size p₁ p₂; generalize p₁.treeSize = n1 at *; generalize p₂.treeSize = n2 at *; omega

private theorem b_mp_under_le {Γ φ ψ : BForm} {p₁ : BTreeProof (.imp Γ (.imp φ ψ))}
    {p₂ : BTreeProof (.imp Γ φ)} {A B C : Nat} (h1 : p₁.treeSize ≤ A) (h2 : p₂.treeSize ≤ B)
    (hc : 6 * Γ.bSize + 4 * φ.bSize + 4 * ψ.bSize + 10 ≤ C) : (tfMP_under p₁ p₂).treeSize ≤ A + B + C := by
  have hs := tfMP_under_size p₁ p₂; generalize p₁.treeSize = n1 at *; generalize p₂.treeSize = n2 at *; omega

private theorem b_curry_le {φ ψ χ : BForm} {p : BTreeProof (.imp (.and φ ψ) χ)} {A C : Nat} (h1 : p.treeSize ≤ A)
    (hc : 80 * (φ.bSize + ψ.bSize + χ.bSize) + 120 ≤ C) : (tfCurry p).treeSize ≤ A + C := by
  have hs := tfCurry_size p; generalize p.treeSize = n1 at *; omega

private theorem b_cs_le {φ ψ : BForm} {p₁ : BTreeProof (.imp φ ψ)} {p₂ : BTreeProof (.imp (.neg φ) ψ)}
    {A B C : Nat} (h1 : p₁.treeSize ≤ A) (h2 : p₂.treeSize ≤ B)
    (hc : 900 * (φ.bSize + ψ.bSize) + 2000 ≤ C) : (tfCaseSplit p₁ p₂).treeSize ≤ A + B + C := by
  have hs := tfCaseSplit_size p₁ p₂; generalize p₁.treeSize = n1 at *; generalize p₂.treeSize = n2 at *; omega

private theorem b_iteCases_le {c a t f : BForm} {hTF : BTreeProof (.imp c (.imp a t))}
    {hTB : BTreeProof (.imp c (.imp t a))} {hFF : BTreeProof (.imp (.neg c) (.imp a f))}
    {hFB : BTreeProof (.imp (.neg c) (.imp f a))} {A B C D E : Nat} (h1 : hTF.treeSize ≤ A)
    (h2 : hTB.treeSize ≤ B) (h3 : hFF.treeSize ≤ C) (h4 : hFB.treeSize ≤ D)
    (hd : 20000 * (c.bSize + a.bSize + t.bSize + f.bSize) + 35000 ≤ E) :
    (tfIffIteOfCases hTF hTB hFF hFB).treeSize ≤ A + B + C + D + E := by
  have hs := tfIffIteOfCases_size hTF hTB hFF hFB
  generalize hTF.treeSize = n1 at *; generalize hTB.treeSize = n2 at *
  generalize hFF.treeSize = n3 at *; generalize hFB.treeSize = n4 at *; omega

private theorem b_iteFwd_le {cond src dst sub : BForm} {hFwd : BTreeProof (.imp cond (.imp src sub))}
    {hLift : BTreeProof (.imp sub dst)} {A B C : Nat} (h1 : hFwd.treeSize ≤ A) (h2 : hLift.treeSize ≤ B)
    (hc : 250 * (cond.bSize + src.bSize + dst.bSize + sub.bSize + 1) + 250 ≤ C) :
    (tfIteFwdToConst hFwd hLift).treeSize ≤ A + B + C := by
  have hs := tfIteFwdToConst_size hFwd hLift
  generalize hFwd.treeSize = n1 at *; generalize hLift.treeSize = n2 at *; omega

private theorem b_iteConst_le {cond src dst sub : BForm} {hExt : BTreeProof (.imp src sub)}
    {hBwd : BTreeProof (.imp cond (.imp sub dst))} {A B C : Nat} (h1 : hExt.treeSize ≤ A)
    (h2 : hBwd.treeSize ≤ B) (hc : 250 * (cond.bSize + src.bSize + dst.bSize + sub.bSize + 1) + 250 ≤ C) :
    (tfIteConstBranch hExt hBwd).treeSize ≤ A + B + C := by
  have hs := tfIteConstBranch_size hExt hBwd
  generalize hExt.treeSize = n1 at *; generalize hBwd.treeSize = n2 at *; omega

private theorem dagIteWrap_size (a b c : BForm) :
    (dagIteWrap a b c).dagSize ≤ 10 ^ 6 * (a.bSize + b.bSize + c.bSize + 1) := by
  dsimp only [dagIteWrap]; rw [dagOfTree_size]
  let S := a.bSize + b.bSize + c.bSize + 1
  have h1S : 1 ≤ S := by dsimp only [S]; omega
  have hTop : (BForm.top : BForm).bSize = 1 := rfl; have hBot : (BForm.bot : BForm).bSize = 1 := rfl
  have hT : (iteForm .top b c).bSize ≤ 6 * S := by rw [bSize_iteForm, hTop]; dsimp only [S]; omega
  have hF : (iteForm .bot b c).bSize ≤ 6 * S := by rw [bSize_iteForm, hBot]; dsimp only [S]; omega
  have hL : (iteForm a b c).bSize ≤ 4 * S := by rw [bSize_iteForm]; dsimp only [S]; omega
  have hna : (BForm.neg a).bSize = a.bSize + 1 := rfl
  have hB : a.bSize ≤ S ∧ b.bSize ≤ S ∧ c.bSize ≤ S := by dsimp only [S]; omega
  have hAxT : (PNP.FregeTreeAndDepth.TreeFregeProof.ax (.axTop : BAx)).treeSize = 1 := rfl
  have pTB : (PNP.FregeTreeAndDepth.TreeFregeProof.mp (tfIteTrueBwd .top b c) (.ax .axTop)).treeSize ≤ 2000 * S := by
    have h := tfIteTrueBwd_size .top b c; rw [hTop] at h; dsimp only [PNP.FregeTreeAndDepth.TreeFregeProof.treeSize,
      PNP.FregeTreeAndDepth.FregeAxiom.formula, BForm.bSize] at *; omega
  have pTF : (PNP.FregeTreeAndDepth.TreeFregeProof.mp (tfIteTrueFwd .top b c) (.ax .axTop)).treeSize ≤ 6000 * S := by
    have h := tfIteTrueFwd_size .top b c; rw [hTop] at h; dsimp only [PNP.FregeTreeAndDepth.TreeFregeProof.treeSize,
      PNP.FregeTreeAndDepth.FregeAxiom.formula, BForm.bSize] at *; omega
  have pFB : (PNP.FregeTreeAndDepth.TreeFregeProof.mp (tfIteFalseBwd .bot b c) tfNegBot).treeSize ≤ 2000 * S := by
    have h := tfIteFalseBwd_size .bot b c; rw [hBot] at h; have hb := tfNegBot_size
    dsimp only [PNP.FregeTreeAndDepth.TreeFregeProof.treeSize, BForm.bSize] at *; omega
  have pFF : (PNP.FregeTreeAndDepth.TreeFregeProof.mp (tfIteFalseFwd .bot b c) tfNegBot).treeSize ≤ 10000 * S := by
    have h := tfIteFalseFwd_size .bot b c; rw [hBot] at h; have hb := tfNegBot_size
    dsimp only [PNP.FregeTreeAndDepth.TreeFregeProof.treeSize, BForm.bSize] at *; omega
  have b1 := b_iteFwd_le (h1 := tfIteTrueFwd_size a b c) (h2 := pTB) (C := 4000 * S) (by omega)
  have b2 := b_iteConst_le (h1 := pTF) (h2 := tfIteTrueBwd_size a b c) (C := 4000 * S) (by omega)
  have b3 := b_iteFwd_le (h1 := tfIteFalseFwd_size a b c) (h2 := pFB) (C := 4000 * S) (by rw [hna]; omega)
  have b4 := b_iteConst_le (h1 := pFF) (h2 := tfIteFalseBwd_size a b c) (C := 4000 * S) (by rw [hna]; omega)
  refine Nat.le_trans (b_iteCases_le (E := 500000 * S) b1 b2 b3 b4 (by omega)) ?_
  dsimp only [S] at *; omega

private def tfIteLiftBranch {cond g c t₁ t₂ f₁ f₂ a₁ a₂ : BForm}
    (fwd : BTreeProof (.imp cond (.imp (iteForm c t₁ f₁) a₁))) (mid : BTreeProof (.imp g (.imp a₁ a₂)))
    (bwd : BTreeProof (.imp cond (.imp a₂ (iteForm c t₂ f₂)))) :
    BTreeProof (.imp cond (.imp g (.imp (iteForm c t₁ f₁) (iteForm c t₂ f₂)))) :=
  let pC : BTreeProof (.imp (.and (.and cond g) (iteForm c t₁ f₁)) cond) :=
    tfSyl (.ax (.axAndEL _ _)) (.ax (.axAndEL _ _))
  let pG : BTreeProof (.imp (.and (.and cond g) (iteForm c t₁ f₁)) g) :=
    tfSyl (.ax (.axAndEL _ _)) (.ax (.axAndER _ _))
  let pI : BTreeProof (.imp (.and (.and cond g) (iteForm c t₁ f₁)) (iteForm c t₁ f₁)) := .ax (.axAndER _ _)
  tfCurry (tfCurry (tfMP_under (tfSyl pC bwd) (tfMP_under (tfSyl pG mid) (tfMP_under (tfSyl pC fwd) pI))))

private theorem tfIteLiftBranch_size {cond g c t₁ t₂ f₁ f₂ a₁ a₂ : BForm}
    (fwd : BTreeProof (.imp cond (.imp (iteForm c t₁ f₁) a₁))) (mid : BTreeProof (.imp g (.imp a₁ a₂)))
    (bwd : BTreeProof (.imp cond (.imp a₂ (iteForm c t₂ f₂)))) :
    (tfIteLiftBranch fwd mid bwd).treeSize ≤ fwd.treeSize + mid.treeSize + bwd.treeSize +
      10000 * (cond.bSize + g.bSize + c.bSize + t₁.bSize + t₂.bSize +
        f₁.bSize + f₂.bSize + a₁.bSize + a₂.bSize + 1) := by
  dsimp only [tfIteLiftBranch]
  let S := cond.bSize + g.bSize + c.bSize + t₁.bSize + t₂.bSize + f₁.bSize + f₂.bSize + a₁.bSize + a₂.bSize + 1
  have hS : 1 ≤ S := by dsimp only [S]; omega
  have hI1 : (iteForm c t₁ f₁).bSize ≤ 4 * S := by rw [bSize_iteForm]; dsimp only [S]; omega
  have hI2 : (iteForm c t₂ f₂).bSize ≤ 4 * S := by rw [bSize_iteForm]; dsimp only [S]; omega
  have hB : cond.bSize ≤ S ∧ g.bSize ≤ S ∧ a₁.bSize ≤ S ∧ a₂.bSize ≤ S := by dsimp only [S]; omega
  have hK : ((cond.and g).and (iteForm c t₁ f₁)).bSize ≤ 6 * S := by dsimp only [BForm.bSize]; omega
  have hpC : (tfSyl (.ax (.axAndEL (cond.and g) (iteForm c t₁ f₁))) (.ax (.axAndEL cond g))).treeSize ≤ 200 * S := by
    have hs := tfSyl_size (.ax (.axAndEL (cond.and g) (iteForm c t₁ f₁))) (.ax (.axAndEL cond g))
    dsimp only [PNP.FregeTreeAndDepth.TreeFregeProof.treeSize, PNP.FregeTreeAndDepth.FregeAxiom.formula, BForm.bSize]
      at hs; omega
  have hpG : (tfSyl (.ax (.axAndEL (cond.and g) (iteForm c t₁ f₁))) (.ax (.axAndER cond g))).treeSize ≤ 200 * S := by
    have hs := tfSyl_size (.ax (.axAndEL (cond.and g) (iteForm c t₁ f₁))) (.ax (.axAndER cond g))
    dsimp only [PNP.FregeTreeAndDepth.TreeFregeProof.treeSize, PNP.FregeTreeAndDepth.FregeAxiom.formula, BForm.bSize]
      at hs; omega
  have hpI : (PNP.FregeTreeAndDepth.TreeFregeProof.ax (.axAndER (cond.and g) (iteForm c t₁ f₁))).treeSize ≤ 20 * S := by
    dsimp only [PNP.FregeTreeAndDepth.TreeFregeProof.treeSize, PNP.FregeTreeAndDepth.FregeAxiom.formula, BForm.bSize]
    omega
  have hImp1 : ((iteForm c t₁ f₁).imp a₁).bSize ≤ 6 * S := by dsimp only [BForm.bSize]; omega
  have hImp2 : (a₁.imp a₂).bSize ≤ 3 * S := by dsimp only [BForm.bSize]; omega
  have hImp3 : (a₂.imp (iteForm c t₂ f₂)).bSize ≤ 6 * S := by dsimp only [BForm.bSize]; omega
  have hImp4 : ((iteForm c t₁ f₁).imp (iteForm c t₂ f₂)).bSize ≤ 9 * S := by dsimp only [BForm.bSize]; omega
  have hAnd0 : (cond.and g).bSize ≤ 3 * S := by dsimp only [BForm.bSize]; omega
  refine Nat.le_trans (b_curry_le (C := 1500 * S) (b_curry_le (C := 1500 * S) (b_mp_under_le (C := 200 * S)
    (b_syl_le (C := 200 * S) hpC (Nat.le_refl bwd.treeSize) (by omega))
    (b_mp_under_le (C := 200 * S) (b_syl_le (C := 200 * S) hpG (Nat.le_refl mid.treeSize) (by omega))
      (b_mp_under_le (C := 200 * S) (b_syl_le (C := 200 * S) hpC (Nat.le_refl fwd.treeSize) (by omega))
        hpI (by omega)) (by omega))
    (by omega)) (by dsimp only [BForm.bSize]; omega)) (by dsimp only [BForm.bSize]; omega)) (by omega)

private def tfIteBranchesLift {g c t₁ t₂ f₁ f₂ : BForm} (ht : BTreeProof (.imp g (.imp t₁ t₂)))
    (hf : BTreeProof (.imp g (.imp f₁ f₂))) : BTreeProof (.imp g (.imp (iteForm c t₁ f₁) (iteForm c t₂ f₂))) :=
  tfCaseSplit (tfIteLiftBranch (tfIteTrueFwd c t₁ f₁) ht (tfIteTrueBwd c t₂ f₂))
    (tfIteLiftBranch (tfIteFalseFwd c t₁ f₁) hf (tfIteFalseBwd c t₂ f₂))

private theorem tfIteBranchesLift_size {g c t₁ t₂ f₁ f₂ : BForm} (ht : BTreeProof (.imp g (.imp t₁ t₂)))
    (hf : BTreeProof (.imp g (.imp f₁ f₂))) : (tfIteBranchesLift (c := c) ht hf).treeSize ≤
      ht.treeSize + hf.treeSize + 120000 * (g.bSize + c.bSize + t₁.bSize + t₂.bSize + f₁.bSize + f₂.bSize + 1) := by
  dsimp only [tfIteBranchesLift]
  let S := g.bSize + c.bSize + t₁.bSize + t₂.bSize + f₁.bSize + f₂.bSize + 1
  have hS : 1 ≤ S := by dsimp only [S]; omega
  have hI1 : (iteForm c t₁ f₁).bSize ≤ 4 * S := by rw [bSize_iteForm]; dsimp only [S]; omega
  have hI2 : (iteForm c t₂ f₂).bSize ≤ 4 * S := by rw [bSize_iteForm]; dsimp only [S]; omega
  have hgS : g.bSize ≤ S := by dsimp only [S]; omega
  have hbT : (tfIteLiftBranch (tfIteTrueFwd c t₁ f₁) ht (tfIteTrueBwd c t₂ f₂)).treeSize ≤ ht.treeSize + 48000 * S := by
    have hfT := tfIteTrueFwd_size c t₁ f₁; have hbT' := tfIteTrueBwd_size c t₂ f₂
    refine Nat.le_trans (tfIteLiftBranch_size (tfIteTrueFwd c t₁ f₁) ht (tfIteTrueBwd c t₂ f₂)) ?_
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hfT (Nat.le_refl _)) hbT') _) ?_
    dsimp only [S] at *; omega
  have hbF : (tfIteLiftBranch (tfIteFalseFwd c t₁ f₁) hf (tfIteFalseBwd c t₂ f₂)).treeSize ≤
      hf.treeSize + 58000 * S := by
    have hfF := tfIteFalseFwd_size c t₁ f₁; have hbF' := tfIteFalseBwd_size c t₂ f₂
    have hnc : (BForm.neg c).bSize = c.bSize + 1 := rfl
    refine Nat.le_trans (tfIteLiftBranch_size (tfIteFalseFwd c t₁ f₁) hf (tfIteFalseBwd c t₂ f₂)) ?_; rw [hnc]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hfF (Nat.le_refl _)) hbF') _) ?_
    dsimp only [S] at *; omega
  refine Nat.le_trans (b_cs_le (C := 12000 * S) hbT hbF (by dsimp only [BForm.bSize]; omega)) ?_; omega

private def dagIteSwap (c x a₁ a₂ b₁ b₂ : BForm) :
    BDAGProof ((iteForm c (iteForm x a₁ a₂) (iteForm x b₁ b₂)).iff (iteForm x (iteForm c a₁ b₁) (iteForm c a₂ b₂))) :=
  dagOfTree (tfIffIteOfCases (tfIteBranchesLift (c := c) (tfIteTrueFwd x a₁ a₂) (tfIteTrueFwd x b₁ b₂))
    (tfIteBranchesLift (c := c) (tfIteTrueBwd x a₁ a₂) (tfIteTrueBwd x b₁ b₂))
    (tfIteBranchesLift (c := c) (tfIteFalseFwd x a₁ a₂) (tfIteFalseFwd x b₁ b₂))
    (tfIteBranchesLift (c := c) (tfIteFalseBwd x a₁ a₂) (tfIteFalseBwd x b₁ b₂)))

private theorem dagIteSwap_size (c x a₁ a₂ b₁ b₂ : BForm) : (dagIteSwap c x a₁ a₂ b₁ b₂).dagSize ≤
      10 ^ 7 * (c.bSize + x.bSize + a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize + 1) := by
  dsimp only [dagIteSwap]; rw [dagOfTree_size]
  let S := c.bSize + x.bSize + a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize + 1
  have hS : 1 ≤ S := by dsimp only [S]; omega
  have hs1 : (iteForm x a₁ a₂).bSize ≤ 4 * S := by rw [bSize_iteForm]; dsimp only [S]; omega
  have hs2 : (iteForm x b₁ b₂).bSize ≤ 4 * S := by rw [bSize_iteForm]; dsimp only [S]; omega
  have hs3 : (iteForm c (iteForm x a₁ a₂) (iteForm x b₁ b₂)).bSize ≤ 14 * S := by
    rw [bSize_iteForm]; dsimp only [S] at *; omega
  have hs4 : (iteForm c a₁ b₁).bSize ≤ 4 * S := by rw [bSize_iteForm]; dsimp only [S]; omega
  have hs5 : (iteForm c a₂ b₂).bSize ≤ 4 * S := by rw [bSize_iteForm]; dsimp only [S]; omega
  have hxS : x.bSize + 1 ≤ S := by dsimp only [S]; have := c.bSize_pos; have := b₁.bSize_pos; omega
  have b_lift_le : ∀ {g t₁ t₂ f₁ f₂ : BForm} (ht : BTreeProof (.imp g (.imp t₁ t₂)))
      (hf : BTreeProof (.imp g (.imp f₁ f₂))),
      ht.treeSize ≤ 3500 * S + 6000 → hf.treeSize ≤ 3500 * S + 6000 →
      t₁.bSize + t₂.bSize + f₁.bSize + f₂.bSize ≤ 10 * S → g.bSize ≤ S →
      (tfIteBranchesLift (c := c) ht hf).treeSize ≤ 1600000 * S := fun ht hf h1 h2 hsum hg => by
    have h := tfIteBranchesLift_size (c := c) ht hf
    refine Nat.le_trans h (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add h1 h2) _) ?_); dsimp only [S] at *; omega
  have hnx : (BForm.neg x).bSize ≤ S := by dsimp only [BForm.bSize]; omega
  have b1 := b_lift_le (tfIteTrueFwd x a₁ a₂) (tfIteTrueFwd x b₁ b₂)
    (by have := tfIteTrueFwd_size x a₁ a₂; dsimp only [S] at *; omega)
    (by have := tfIteTrueFwd_size x b₁ b₂; dsimp only [S] at *; omega) (by dsimp only [S] at *; omega) (by omega)
  have b2 := b_lift_le (tfIteTrueBwd x a₁ a₂) (tfIteTrueBwd x b₁ b₂)
    (by have := tfIteTrueBwd_size x a₁ a₂; dsimp only [S] at *; omega)
    (by have := tfIteTrueBwd_size x b₁ b₂; dsimp only [S] at *; omega) (by dsimp only [S] at *; omega) (by omega)
  have b3 := b_lift_le (tfIteFalseFwd x a₁ a₂) (tfIteFalseFwd x b₁ b₂)
    (by have := tfIteFalseFwd_size x a₁ a₂; have : (BForm.neg x).bSize = x.bSize + 1 := rfl; dsimp only [S] at *; omega)
    (by have := tfIteFalseFwd_size x b₁ b₂; have : (BForm.neg x).bSize = x.bSize + 1 := rfl; dsimp only [S] at *; omega)
    (by dsimp only [S] at *; omega) hnx
  have b4 := b_lift_le (tfIteFalseBwd x a₁ a₂) (tfIteFalseBwd x b₁ b₂)
    (by have := tfIteFalseBwd_size x a₁ a₂; have : (BForm.neg x).bSize = x.bSize + 1 := rfl; dsimp only [S] at *; omega)
    (by have := tfIteFalseBwd_size x b₁ b₂; have : (BForm.neg x).bSize = x.bSize + 1 := rfl; dsimp only [S] at *; omega)
    (by dsimp only [S] at *; omega) hnx
  exact Nat.le_trans (b_iteCases_le (E := 2000000 * S) b1 b2 b3 b4 (by omega)) (by omega)

private def tableUpdateIteConst : Nat := 10 ^ 9

private theorem one_le_tableUpdateIteConst : 1 ≤ tableUpdateIteConst := by
  dsimp only [tableUpdateIteConst]; norm_num

private def dagTableUpdateIte :
    (m : Nat) → (tt : (Fin m → Bool) → Bool) → (xs : Fin m → BForm) → (i : Fin m) → (x : BForm) →
    BDAGProof ((tableToBForm m tt (updateFin xs i x)).iff
      (iteForm x (tableToBForm m tt (updateFin xs i .top))
                 (tableToBForm m tt (updateFin xs i .bot))))
  | 0, _, _, i, _ => Fin.elim0 i
  | m + 1, tt, xs, ⟨0, hk0⟩, x => by
      have hwrap := dagIteWrap x
        (tableToBForm m (fun r => tt (Fin.cons true r)) (fun j => xs j.succ))
        (tableToBForm m (fun r => tt (Fin.cons false r)) (fun j => xs j.succ))
      have hL : tableToBForm (m + 1) tt (updateFin xs 0 x) =
          iteForm x (tableToBForm m (fun r => tt (Fin.cons true r)) (fun j => xs j.succ))
                    (tableToBForm m (fun r => tt (Fin.cons false r)) (fun j => xs j.succ)) := by
        dsimp only [tableToBForm, updateFin]; simp
      have hRT : tableToBForm (m + 1) tt (updateFin xs 0 .top) =
          iteForm .top (tableToBForm m (fun r => tt (Fin.cons true r)) (fun j => xs j.succ))
                       (tableToBForm m (fun r => tt (Fin.cons false r)) (fun j => xs j.succ)) := by
        dsimp only [tableToBForm, updateFin]; simp
      have hRF : tableToBForm (m + 1) tt (updateFin xs 0 .bot) =
          iteForm .bot (tableToBForm m (fun r => tt (Fin.cons true r)) (fun j => xs j.succ))
                       (tableToBForm m (fun r => tt (Fin.cons false r)) (fun j => xs j.succ)) := by
        dsimp only [tableToBForm, updateFin]; simp
      exact dagProofCast (by
        have hidx : (⟨0, hk0⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
        rw [hidx, hL, hRT, hRF]) hwrap
  | m + 1, tt, xs, ⟨k + 1, hk⟩, x => by
      let i' : Fin m := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      let xs' : Fin m → BForm := fun j => xs j.succ
      let ttT : (Fin m → Bool) → Bool := fun r => tt (Fin.cons true r)
      let ttF : (Fin m → Bool) → Bool := fun r => tt (Fin.cons false r)
      have ihT := dagTableUpdateIte m ttT xs' i' x
      have ihF := dagTableUpdateIte m ttF xs' i' x
      have hcong := dagCongIteBal (dagIffRefl (xs 0)) ihT ihF
      have hswap := dagIteSwap (xs 0) x
        (tableToBForm m ttT (updateFin xs' i' .top))
        (tableToBForm m ttT (updateFin xs' i' .bot))
        (tableToBForm m ttF (updateFin xs' i' .top))
        (tableToBForm m ttF (updateFin xs' i' .bot))
      have htr := dagIffTrans hcong hswap
      have hsub : ∀ (v : BForm), (fun j : Fin m => updateFin xs i'.succ v j.succ) =
          updateFin xs' i' v := by
        intro v; funext j; dsimp only [updateFin, xs']; simp
      have hz : (0 : Fin (m + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      have hL : tableToBForm (m + 1) tt (updateFin xs i'.succ x) =
          iteForm (xs 0) (tableToBForm m ttT (updateFin xs' i' x))
                         (tableToBForm m ttF (updateFin xs' i' x)) := by
        dsimp only [tableToBForm, ttT, ttF]; rw [hsub x]; simp [updateFin, hz]
      have hRT : tableToBForm (m + 1) tt (updateFin xs i'.succ .top) =
          iteForm (xs 0) (tableToBForm m ttT (updateFin xs' i' .top))
                         (tableToBForm m ttF (updateFin xs' i' .top)) := by
        dsimp only [tableToBForm, ttT, ttF]; rw [hsub .top]; simp [updateFin, hz]
      have hRF : tableToBForm (m + 1) tt (updateFin xs i'.succ .bot) =
          iteForm (xs 0) (tableToBForm m ttT (updateFin xs' i' .bot))
                         (tableToBForm m ttF (updateFin xs' i' .bot)) := by
        dsimp only [tableToBForm, ttT, ttF]; rw [hsub .bot]; simp [updateFin, hz]
      exact dagProofCast (by
        have hidx : (⟨k + 1, hk⟩ : Fin (m + 1)) = i'.succ := Fin.ext rfl
        rw [hidx, hL, hRT, hRF]) htr

private theorem dagTableUpdateIte_size :
    ∀ (m : Nat) (tt : (Fin m → Bool) → Bool) (xs : Fin m → BForm) (i : Fin m) (x : BForm),
      (dagTableUpdateIte m tt xs i x).dagSize ≤
        tableUpdateIteConst * 4 ^ m * (x.bSize + finMax m (fun j => (xs j).bSize) + 1)
  | 0, _, _, i, _ => Fin.elim0 i
  | m + 1, tt, xs, ⟨0, _⟩, x => by
      dsimp only [dagTableUpdateIte]; rw [dagProofCast_size]
      let xs' := fun j : Fin m => xs j.succ
      let tT := tableToBForm m (fun r => tt (Fin.cons true r)) xs'
      let tF := tableToBForm m (fun r => tt (Fin.cons false r)) xs'
      have hw := dagIteWrap_size x tT tF
      have sT := bSize_tableToBForm_le m (fun r => tt (Fin.cons true r)) xs'
      have sF := bSize_tableToBForm_le m (fun r => tt (Fin.cons false r)) xs'
      let M := finMax (m + 1) (fun j => (xs j).bSize); have hp4 : 1 ≤ 4 ^ m := Nat.pow_pos (by omega)
      let U := 4 ^ m * (x.bSize + M + 1); have h1U : 1 ≤ U := Nat.mul_pos hp4 (by omega)
      have hxU := Nat.le_trans (by omega : x.bSize ≤ x.bSize + M + 1) (Nat.le_mul_of_pos_left _ hp4)
      have htail : finMax m (fun j => (xs' j).bSize) ≤ M := Nat.le_max_right _ _
      have h3U : 8 * 3 ^ m * (1 + finMax m (fun j => (xs' j).bSize)) ≤ 8 * U := by
        simpa [U, Nat.mul_assoc] using
          Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) m)) (by omega)
      have hsum : 10 ^ 6 * (x.bSize + tT.bSize + tF.bSize + 1) ≤ 18 * 10 ^ 6 * U := by
        have h1 : x.bSize + tT.bSize + tF.bSize + 1 ≤ 18 * U := by dsimp only [tT, tF]; omega
        simpa only [Nat.mul_assoc, Nat.mul_left_comm] using Nat.mul_le_mul_left (10 ^ 6) h1
      have hpow : tableUpdateIteConst * 4 ^ (m + 1) * (x.bSize + M + 1) = 4 * tableUpdateIteConst * U := by
        dsimp only [U]; rw [Nat.pow_succ]; ring
      rw [hpow]; exact Nat.le_trans hw (Nat.le_trans hsum (Nat.mul_le_mul_right U (by decide)))
  | m + 1, tt, xs, ⟨k + 1, hk⟩, x => by
      dsimp only [dagTableUpdateIte]; rw [dagProofCast_size]
      let i' : Fin m := ⟨k, Nat.lt_of_succ_lt_succ hk⟩; let xs' : Fin m → BForm := fun j => xs j.succ
      let ttT := fun r => tt (Fin.cons true r); let ttF := fun r => tt (Fin.cons false r)
      let M := finMax (m + 1) (fun j => (xs j).bSize); have h0 := le_finMax (m + 1) (fun j => (xs j).bSize) 0
      have hp4 : 1 ≤ 4 ^ m := Nat.pow_pos (by omega); let U := 4 ^ m * (x.bSize + M + 1)
      have h1U : 1 ≤ U := Nat.mul_pos hp4 (by omega)
      have hxU := Nat.le_trans (by omega : x.bSize ≤ x.bSize + M + 1) (Nat.le_mul_of_pos_left _ hp4)
      have hx0U := Nat.le_trans (by omega : (xs 0).bSize ≤ x.bSize + M + 1) (Nat.le_mul_of_pos_left _ hp4)
      have htailM : finMax m (fun j => (xs' j).bSize) ≤ M := Nat.le_max_right _ _
      have bTB : ∀ (tt0 : (Fin m → Bool) → Bool) (v : BForm), v.bSize ≤ x.bSize + 1 →
          (tableToBForm m tt0 (updateFin xs' i' v)).bSize ≤ 16 * U := fun tt0 v hv => by
        have sb := bSize_tableToBForm_le m tt0 (updateFin xs' i' v)
        have hu := finMax_le_of_forall m (fun j => (updateFin xs' i' v j).bSize) (v.bSize + M) fun j => by
          dsimp only [updateFin]; split_ifs
          · omega
          · exact Nat.le_trans (le_finMax m (fun q => (xs' q).bSize) j) (Nat.le_trans htailM (Nat.le_add_left M _))
        have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega : 3 ≤ 4) m))
          (by omega : 1 + finMax m (fun j => (updateFin xs' i' v j).bSize) ≤ 2 * (x.bSize + M + 1))
        have h2 : 8 * 4 ^ m * (2 * (x.bSize + M + 1)) = 16 * U := by dsimp only [U]; ring
        omega
      have hsTT := bTB ttT .top (by simp [BForm.bSize]); have hsTB := bTB ttT .bot (by simp [BForm.bSize])
      have hsFT := bTB ttF .top (by simp [BForm.bSize]); have hsFB := bTB ttF .bot (by simp [BForm.bSize])
      have hsTx := bTB ttT x (by omega); have hsFx := bTB ttF x (by omega)
      let fTT := tableToBForm m ttT (updateFin xs' i' .top); let fTB := tableToBForm m ttT (updateFin xs' i' .bot)
      let fFT := tableToBForm m ttF (updateFin xs' i' .top); let fFB := tableToBForm m ttF (updateFin xs' i' .bot)
      let fA := iteForm (xs 0) (iteForm x fTT fTB) (iteForm x fFT fFB)
      let fB := iteForm x (iteForm (xs 0) fTT fFT) (iteForm (xs 0) fTB fFB)
      let fM := iteForm (xs 0) (tableToBForm m ttT (updateFin xs' i' x)) (tableToBForm m ttF (updateFin xs' i' x))
      have hhtr := dagIffTrans_size (dagCongIteBal (dagIffRefl (xs 0))
        (dagTableUpdateIte m ttT xs' i' x) (dagTableUpdateIte m ttF xs' i' x)) (dagIteSwap (xs 0) x fTT fTB fFT fFB)
      have hcong := (dagCongIteBal_bounds (dagIffRefl (xs 0))
        (dagTableUpdateIte m ttT xs' i' x) (dagTableUpdateIte m ttF xs' i' x)).1
      have hrefl : (dagIffRefl (xs 0)).dagSize ≤ 130 * U := by have := dagIffRefl_size (xs 0); omega
      have hUeq : tableUpdateIteConst * 4 ^ m * (x.bSize + M + 1) = tableUpdateIteConst * U := by dsimp only [U]; ring
      have hU_mul := hUeq ▸ Nat.mul_le_mul_left (tableUpdateIteConst * 4 ^ m)
        (by omega : x.bSize + finMax m (fun j => (xs' j).bSize) + 1 ≤ x.bSize + M + 1)
      have hihT' := Nat.le_trans (dagTableUpdateIte_size m ttT xs' i' x) hU_mul
      have hihF' := Nat.le_trans (dagTableUpdateIte_size m ttF xs' i' x) hU_mul
      have hite_xTT : (iteForm x fTT fTB).bSize ≤ 38 * U := by dsimp only [fTT, fTB]; rw [bSize_iteForm]; omega
      have hite_xFT : (iteForm x fFT fFB).bSize ≤ 38 * U := by dsimp only [fFT, fFB]; rw [bSize_iteForm]; omega
      have hA : fA.bSize ≤ 82 * U := by
        dsimp only [fA, fTT, fTB, fFT, fFB]; rw [bSize_iteForm, bSize_iteForm, bSize_iteForm]; omega
      have hB : fB.bSize ≤ 82 * U := by
        dsimp only [fB, fTT, fTB, fFT, fFB]; rw [bSize_iteForm, bSize_iteForm, bSize_iteForm]; omega
      have hmid_sz : fM.bSize ≤ 38 * U := by dsimp only [fM]; rw [bSize_iteForm]; omega
      have hcong_bnd : (dagCongIteBal (dagIffRefl (xs 0)) (dagTableUpdateIte m ttT xs' i' x)
          (dagTableUpdateIte m ttF xs' i' x)).dagSize ≤ 2 * tableUpdateIteConst * U + 90000000 * U := by
        have h2T : tableUpdateIteConst * U + tableUpdateIteConst * U = 2 * tableUpdateIteConst * U := by ring
        dsimp only [fTT, fTB, fFT, fFB] at hite_xTT hite_xFT; clear hhtr hA hB hmid_sz; omega
      have hsw_le : (dagIteSwap (xs 0) x fTT fTB fFT fFB).dagSize ≤ 680 * 10 ^ 6 * U := by
        have hswap := dagIteSwap_size (xs 0) x fTT fTB fFT fFB
        have hsm : (xs 0).bSize + x.bSize + fTT.bSize + fTB.bSize + fFT.bSize + fFB.bSize + 1 ≤ 68 * U := by
          dsimp only [fTT, fTB, fFT, fFB]; clear hhtr hcong hcong_bnd hA hB hswap; omega
        exact Nat.le_trans hswap ((by ring : 10 ^ 7 * (68 * U) = 680 * 10 ^ 6 * U) ▸ Nat.mul_le_mul_left _ hsm)
      have hpow : tableUpdateIteConst * 4 ^ (m + 1) * (x.bSize + M + 1) = 4 * (tableUpdateIteConst * U) := by
        dsimp only [U]; rw [Nat.pow_succ]; ring
      have hCU : 90000000 * U + 680 * 10 ^ 6 * U + 2000000 * U ≤ tableUpdateIteConst * U :=
        (by dsimp only [tableUpdateIteConst]; decide : 90000000 + 680 * 10 ^ 6 + 2000000 ≤ tableUpdateIteConst) |>
          Nat.mul_le_mul_right U |> fun h => by simpa only [Nat.add_mul] using h
      have hm1 : 5100 * (fM.bSize + fA.bSize + fB.bSize) + 8100 ≤ 2000000 * U := by
        have := Nat.add_le_add (Nat.add_le_add hmid_sz hA) hB; omega
      have hstep1 :
          (dagCongIteBal (dagIffRefl (xs 0))
            (dagTableUpdateIte m ttT xs' i' x) (dagTableUpdateIte m ttF xs' i' x)).dagSize +
          (dagIteSwap (xs 0) x fTT fTB fFT fFB).dagSize + (5100 * (fM.bSize + fA.bSize + fB.bSize) + 8100) ≤
          4 * (tableUpdateIteConst * U) := by
        have h1 := Nat.add_le_add (Nat.add_le_add hcong_bnd hsw_le) hm1
        have h2T : 2 * tableUpdateIteConst * U = 2 * (tableUpdateIteConst * U) := by ring
        clear hhtr hcong hmid_sz hA hB hm1 hsw_le hcong_bnd; omega
      rw [hpow]
      exact Nat.le_trans hhtr (by simpa only [fM, fA, fB, fTT, fTB, fFT, fFB, Nat.add_assoc] using hstep1)

/-! ### Part 3.3: Dyadic Heavy-Path `BasisForm B → BForm` Balancing & Size/Depth Bounds -/

private inductive BasisView {B : ConnectiveSig} (φ : BasisForm B) where
  | var (v : Nat) (h : φ = .var v)
  | app (c : Fin B.numConns) (args : Fin (B.arity c) → BasisForm B) (h : φ = .app c args)

private def basisView {B : ConnectiveSig} (φ : BasisForm B) : BasisView φ :=
  match hv : φ.val, φ.property with
  | .var v, _ => .var v (Subtype.ext hv)
  | .app c rawArgs, hwf =>
      have hlen : rawArgs.length = B.arity c := by
        simp only [RawBasisForm.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
        exact hwf.1
      have hall : ∀ x ∈ rawArgs, x.wf = true := by
        simp only [RawBasisForm.wf, Bool.and_eq_true, raw_wfList_eq_all, List.all_eq_true] at hwf
        exact hwf.2
      let args : Fin (B.arity c) → BasisForm B := fun i =>
        ⟨rawArgs[i.val]'(hlen.symm ▸ i.isLt), hall _ (List.getElem_mem _)⟩
      .app c args (Subtype.ext (by
        rw [hv]; dsimp only [BasisForm.app]; congr 1
        apply List.ext_getElem
        · simp [hlen]
        · intro k hk1 hk2; simp [args]))

/-- Log₂ rank `Nat.log2 φ.formSize` of a `BasisForm B`. -/
def basisRank {B : ConnectiveSig} (φ : BasisForm B) : Nat :=
  Nat.log2 φ.formSize

private theorem two_pow_basisRank_le {B : ConnectiveSig} (φ : BasisForm B) :
    2 ^ basisRank φ ≤ φ.formSize :=
  Nat.log2_self_le (by have := φ.formSize_pos; omega)

private theorem formSize_lt_two_pow_basisRank_succ {B : ConnectiveSig} (φ : BasisForm B) :
    φ.formSize < 2 ^ (basisRank φ + 1) :=
  Nat.lt_log2_self

private def pickHeavyChild {B : ConnectiveSig} :
    {m : Nat} → Nat → (Fin m → BasisForm B) → Option (Fin m)
  | 0, _, _ => none
  | _ + 1, k, args =>
      if 2 ^ k ≤ (args 0).formSize then some 0
      else (pickHeavyChild k (fun j => args j.succ)).map Fin.succ

private theorem pickHeavyChild_none {B : ConnectiveSig} :
    ∀ {m : Nat} (k : Nat) (args : Fin m → BasisForm B),
      pickHeavyChild k args = none → ∀ i : Fin m, (args i).formSize < 2 ^ k
  | 0, _, _, _, i => Fin.elim0 i
  | m + 1, k, args, hn, i => by
      dsimp only [pickHeavyChild] at hn
      split_ifs at hn with h0
      refine Fin.cases (by omega) (fun j => ?_) i
      cases hp : pickHeavyChild k (fun q => args q.succ) with
      | none => exact pickHeavyChild_none k (fun q => args q.succ) hp j
      | some idx => simp [hp] at hn

private theorem pickHeavyChild_some {B : ConnectiveSig} :
    ∀ {m : Nat} (k : Nat) (args : Fin m → BasisForm B) (i : Fin m),
      pickHeavyChild k args = some i → 2 ^ k ≤ (args i).formSize
  | 0, _, _, i, _ => Fin.elim0 i
  | m + 1, k, args, i, hs => by
      dsimp only [pickHeavyChild] at hs; split_ifs at hs with h0
      · cases hs; exact h0
      · cases hp : pickHeavyChild k (fun q => args q.succ) with
        | none => simp [hp] at hs
        | some idx => simp [hp] at hs; rw [← hs]; exact pickHeavyChild_some k (fun q => args q.succ) idx hp

private theorem le_finSum_other {m : Nat} (f : Fin m → Nat) {i j : Fin m} (hij : i ≠ j) :
    f i + f j ≤ finSum m f := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      revert hij; refine Fin.cases ?_ ?_ i
      · refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j
        dsimp only [finSum]; have := le_finSum m (fun q => f q.succ) j'; omega
      · intro i'; refine Fin.cases (fun _ => ?_) (fun j' hj' => ?_) j
        · dsimp only [finSum]; have := le_finSum m (fun q => f q.succ) i'; omega
        · have hr := ih (fun q => f q.succ) (fun heq => hj' (congrArg Fin.succ heq)); dsimp only [finSum]; omega

/-- One step along a heavy-child path in a `BasisForm B` AST. -/
structure HeavyStepB (B : ConnectiveSig) where
  conn : Fin B.numConns
  childIdx : Fin (B.arity conn)
  args : Fin (B.arity conn) → BasisForm B

/-- Conditional `BForm` transfer pair `(T, F)` induced by a `HeavyStepB`. -/
def HeavyStepB.toPair {B : ConnectiveSig} (bal : BasisForm B → BForm) (s : HeavyStepB B) :
    BForm × BForm :=
  let bArgs : Fin (B.arity s.conn) → BForm := fun j =>
    if j = s.childIdx then .bot else bal (s.args j)
  (connBForm B s.conn (updateFin bArgs s.childIdx .top),
   connBForm B s.conn (updateFin bArgs s.childIdx .bot))

private theorem finSum_eq_sum_map :
    ∀ (n : Nat) (f : Fin n → Nat), ((List.finRange n).map f).sum = finSum n f
  | 0, _ => by simp [finSum]
  | n + 1, f => by
      simp only [List.finRange_succ, List.map_cons, List.sum_cons,
        List.map_map, Function.comp_def, finSum]
      rw [finSum_eq_sum_map n]

/-- Heavy-path spine decomposition for `BasisForm B` at rank `k`. -/
def heavyDecompB {B : ConnectiveSig} (k : Nat) (φ : BasisForm B) :
    List (Nat × Nat × HeavyStepB B) × BasisForm B :=
  match basisView φ with
  | .var v _ => ([], .var v)
  | .app c args heq =>
      match pickHeavyChild k args with
      | none => ([], φ)
      | some i =>
          have _hdec : (args i).formSize < φ.formSize := by
            rw [heq, BasisForm.formSize_app]
            have hf := le_finSum (B.arity c) (fun q => (args q).formSize) i
            rw [finSum_eq_sum_map]; omega
          let recRes := heavyDecompB k (args i)
          ((φ.formSize, (args i).formSize, ⟨c, i, args⟩) :: recRes.1, recRes.2)
termination_by φ.formSize

/-- Compile a shallow leaf `BasisForm B` using `bal` on each direct child. -/
def balBottomB {B : ConnectiveSig} (bal : BasisForm B → BForm) (φ : BasisForm B) : BForm :=
  match basisView φ with
  | .var v _ => .var v
  | .app c args _ => connBForm B c (fun j => bal (args j))

/-- Dyadic heavy-path compilation `BasisForm B → BForm` at rank `k`. -/
def dyadicToBFormAux {B : ConnectiveSig} : Nat → BasisForm B → BForm
  | 0, φ =>
      match basisView φ with
      | .var v _ => .var v
      | .app c _ _ => connBForm B c (fun _ => .var 0)
  | k + 1, φ =>
      if φ.formSize < 2 ^ (k + 1) then
        dyadicToBFormAux k φ
      else
        let dec := heavyDecompB (k + 1) φ
        let ps := dec.1.map fun x => (x.1, x.2.1, x.2.2.toPair (dyadicToBFormAux k))
        optApply (balChain (k + 1) (2 ^ (k + 1)) ps) (balBottomB (dyadicToBFormAux k) dec.2)

/-- Canonical `O(log |φ|)`-depth, polynomial-size `BForm` compilation of `φ : BasisForm B`. -/
def dyadicToBForm {B : ConnectiveSig} (φ : BasisForm B) : BForm :=
  dyadicToBFormAux (basisRank φ) φ

/-! ### Part 3.4: Exact Depth and Polynomial Size Bounds for `dyadicToBForm` -/

private def K_B (B : ConnectiveSig) : Nat := 8 * 3 ^ B.maxArity
private def M_B (B : ConnectiveSig) : Nat := 32 * K_B B
private def D_B (B : ConnectiveSig) : Nat := 12 + 3 * B.maxArity

private theorem eight_le_K_B (B : ConnectiveSig) : 8 ≤ K_B B := by
  have hp : 1 ≤ 3 ^ B.maxArity := Nat.pow_pos (by omega); dsimp only [K_B]; omega

private theorem M_B_ge (B : ConnectiveSig) : 256 ≤ M_B B := by have hK := eight_le_K_B B; dsimp only [M_B]; omega

private theorem le_finSum_of_pos : ∀ (n : Nat) (f : Fin n → Nat), (∀ i, 1 ≤ f i) → n ≤ finSum n f
  | 0, _, _ => Nat.le_refl 0
  | n + 1, f, hf => by
      dsimp only [finSum]; have h0 := hf 0
      have := le_finSum_of_pos n (fun j => f j.succ) (fun j => hf j.succ); omega

/-- Monotonicity of `Nat.log2`. -/
theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  cases a with
  | zero => simp
  | succ a' =>
      have h1 : 2 ^ Nat.log2 (a' + 1) ≤ a' + 1 := Nat.log2_self_le (Nat.succ_ne_zero a')
      have h2 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
      have hlt : 2 ^ Nat.log2 (a' + 1) < 2 ^ (Nat.log2 b + 1) := Nat.lt_of_le_of_lt (Nat.le_trans h1 h) h2
      exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt)

private theorem bDepth_connBForm_le (B : ConnectiveSig) (c : Fin B.numConns) (xs : Fin (B.arity c) → BForm) :
    (connBForm B c xs).bDepth ≤ 3 * B.maxArity + finMax (B.arity c) (fun i => (xs i).bDepth) := by
  have h1 := bDepth_tableToBForm_le (B.arity c) (B.sem c) xs
  have ha := B.arity_le_maxArity c; dsimp only [connBForm]; omega

private theorem bSize_connBForm_le (B : ConnectiveSig) (c : Fin B.numConns)
    (xs : Fin (B.arity c) → BForm) :
    (connBForm B c xs).bSize ≤ K_B B * (1 + finMax (B.arity c) (fun i => (xs i).bSize)) := by
  have h1 := bSize_tableToBForm_le (B.arity c) (B.sem c) xs
  have hpow : 3 ^ B.arity c ≤ 3 ^ B.maxArity :=
    Nat.pow_le_pow_right (by omega) (B.arity_le_maxArity c)
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hpow)
    (Nat.le_refl (1 + finMax (B.arity c) (fun i => (xs i).bSize)))
  exact Nat.le_trans h1 hm

private theorem bForm_conn_zero_bounds (B : ConnectiveSig) (c : Fin B.numConns)
    (hc : B.arity c = 0) (xs : Fin (B.arity c) → BForm) :
    (connBForm B c xs).bDepth = 0 ∧ (connBForm B c xs).bSize = 1 := by
  have h0 : ∀ (n : Nat), n = 0 → ∀ (tt : (Fin n → Bool) → Bool) (ys : Fin n → BForm),
      (tableToBForm n tt ys).bDepth = 0 ∧ (tableToBForm n tt ys).bSize = 1 := by
    intro n hn; subst hn; intro tt ys
    dsimp only [tableToBForm]; cases tt Fin.elim0 <;> simp [BForm.bDepth, BForm.bSize]
  exact h0 (B.arity c) hc (B.sem c) xs

private theorem BasisForm.app_inj {B : ConnectiveSig} {c₁ c₂ : Fin B.numConns}
    {a₁ : Fin (B.arity c₁) → BasisForm B} {a₂ : Fin (B.arity c₂) → BasisForm B}
    (h : BasisForm.app c₁ a₁ = BasisForm.app c₂ a₂) :
    ∃ hc : c₁ = c₂, ∀ j, a₁ j = a₂ (hc ▸ j) := by
  have hval := congrArg Subtype.val h
  dsimp only [BasisForm.app] at hval
  rw [RawBasisForm.app.injEq] at hval
  rcases hval with ⟨rfl, hl⟩
  refine ⟨rfl, fun j => Subtype.ext ?_⟩
  have hj := congrArg (fun l => l[j.val]?) hl
  simpa [j.isLt] using hj

private theorem heavyDecompB_invariants {B : ConnectiveSig} (k : Nat) (φ : BasisForm B) :
    (∀ x ∈ (heavyDecompB k φ).1,
      2 ^ k ≤ x.2.1 ∧ x.2.1 < x.1 ∧ x.1 ≤ φ.formSize ∧
      x.1 = 1 + finSum (B.arity x.2.2.conn) (fun j => (x.2.2.args j).formSize) ∧
      x.2.1 = (x.2.2.args x.2.2.childIdx).formSize) ∧
    List.Pairwise (fun x y => y.1 ≤ x.2.1) (heavyDecompB k φ).1 ∧
    (∀ c args, (heavyDecompB k φ).2 = BasisForm.app c args → ∀ j, (args j).formSize < 2 ^ k) := by
  have heq_rec : heavyDecompB k φ =
      match basisView φ with
      | .var v _ => ([], .var v)
      | .app c args _ =>
          match pickHeavyChild k args with
          | none => ([], φ)
          | some i =>
              let recRes := heavyDecompB k (args i)
              ((φ.formSize, (args i).formSize, ⟨c, i, args⟩) :: recRes.1, recRes.2) := by
    conv_lhs => unfold heavyDecompB
  rw [heq_rec]
  cases hbv : basisView φ with
  | var v _ =>
      dsimp only
      refine ⟨fun _ h => absurd h (by simp), List.Pairwise.nil, fun c args h => ?_⟩
      have := congrArg Subtype.val h; simp [BasisForm.var, BasisForm.app] at this
  | app c args heq =>
      dsimp only
      cases hp : pickHeavyChild k args with
      | none =>
          dsimp only
          refine ⟨fun _ h => absurd h (by simp), List.Pairwise.nil, fun c' args' h' j => ?_⟩
          obtain ⟨rfl, hinj⟩ := BasisForm.app_inj (heq.symm.trans h')
          rw [← hinj j]; exact pickHeavyChild_none k args hp j
      | some i =>
          dsimp only
          have hfi : 2 ^ k ≤ (args i).formSize := pickHeavyChild_some k args i hp
          have hdec : (args i).formSize < φ.formSize := by
            rw [heq, BasisForm.formSize_app, finSum_eq_sum_map]
            have := le_finSum (B.arity c) (fun q => (args q).formSize) i; omega
          have ih := heavyDecompB_invariants k (args i)
          have hform : φ.formSize = 1 + finSum (B.arity c) (fun q => (args q).formSize) := by
            rw [heq, BasisForm.formSize_app, finSum_eq_sum_map]
          refine ⟨fun x hx => ?_, List.Pairwise.cons (fun y hy => (ih.1 y hy).2.2.1) ih.2.1, ih.2.2⟩
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact ⟨hfi, hdec, Nat.le_refl _, hform, rfl⟩
          · obtain ⟨a, b, c', d', e'⟩ := ih.1 x hmem
            exact ⟨a, b, Nat.le_trans c' (Nat.le_of_lt hdec), d', e'⟩
termination_by φ.formSize

private theorem optComp_bounds_B (o₁ o₂ : Option (BForm × BForm)) {D₁ D₂ S₁ S₂ : Nat}
    (h1 : ∀ p, o₁ = some p → max p.1.bDepth p.2.bDepth ≤ D₁ ∧ max (p.1.bSize + 2) (p.2.bSize + 2) ≤ S₁)
    (h2 : ∀ p, o₂ = some p → max p.1.bDepth p.2.bDepth ≤ D₂ ∧ max (p.1.bSize + 2) (p.2.bSize + 2) ≤ S₂) :
    ∀ p, optComp o₁ o₂ = some p →
      max p.1.bDepth p.2.bDepth ≤ max (D₂ + 3) (D₁ + 3) ∧
      max (p.1.bSize + 2) (p.2.bSize + 2) ≤ 2 * S₁ + 2 * S₂ := by
  cases o₁ with
  | none => cases o₂ with
    | none => intro _ hp; cases hp
    | some p₂ => intro _ hp; cases hp; have := h2 p₂ rfl; omega
  | some p₁ => cases o₂ with
    | none => intro _ hp; cases hp; have := h1 p₁ rfl; omega
    | some p₂ =>
        intro _ hp; cases hp
        have a1 := h1 p₁ rfl; have a2 := h2 p₂ rfl
        have d1 := bDepth_iteForm_le p₂.1 p₁.1 p₁.2; have d2 := bDepth_iteForm_le p₂.2 p₁.1 p₁.2
        have s1 := bSize_iteForm p₂.1 p₁.1 p₁.2; have s2 := bSize_iteForm p₂.2 p₁.1 p₁.2
        dsimp only [pairComp]; omega

private theorem balChain_bounds_B (B : ConnectiveSig) :
    ∀ (b base : Nat) (ps : List (Nat × Nat × BForm × BForm)),
      (∀ x ∈ ps, base ≤ x.2.1 ∧ x.2.1 < x.1 ∧ x.1 < base + 2 ^ b) →
      (∀ (m : Nat) (x : Nat × Nat × BForm × BForm), x ∈ ps → x.1 - x.2.1 < 2 ^ (m + 1) →
        max x.2.2.1.bDepth x.2.2.2.bDepth ≤ D_B B * m + 3 * B.maxArity ∧
        max (x.2.2.1.bSize + 2) (x.2.2.2.bSize + 2) ≤ 6 * K_B B ^ 2 * M_B B ^ m) →
      ∀ p, balChain b base ps = some p →
        max p.1.bDepth p.2.bDepth ≤ D_B B * b - 3 ∧
        max (p.1.bSize + 2) (p.2.bSize + 2) ≤ 40 * K_B B ^ 2 * M_B B ^ (b - 1)
  | 0, _, _, _, _, _, hp => by simp [balChain] at hp
  | b + 1, base, ps, hrange, hitem, p, hp => by
      dsimp only [balChain] at hp
      let mid := base + 2 ^ b; let upper := ps.filter fun x => decide (mid ≤ x.2.1)
      let cross := ps.find? fun x => decide (x.2.1 < mid ∧ mid ≤ x.1)
      let lower := ps.filter fun x => decide (x.1 < mid)
      have hp2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ]; omega
      have hU := balChain_bounds_B B b mid upper (fun x hx => by
          rcases List.mem_filter.mp hx with ⟨hm, hf⟩; rw [decide_eq_true_eq] at hf; have := hrange x hm; omega)
        (fun m x hx => hitem m x (List.mem_filter.mp hx).1)
      have hL := balChain_bounds_B B b base lower (fun x hx => by
          rcases List.mem_filter.mp hx with ⟨hm, hf⟩; rw [decide_eq_true_eq] at hf; have := hrange x hm; omega)
        (fun m x hx => hitem m x (List.mem_filter.mp hx).1)
      have hC : ∀ q, (cross.map fun x => x.2.2) = some q → max q.1.bDepth q.2.bDepth ≤ D_B B * b + 3 * B.maxArity ∧
          max (q.1.bSize + 2) (q.2.bSize + 2) ≤ 6 * K_B B ^ 2 * M_B B ^ b := fun q hq => by
        cases hc : ps.find? (fun x => decide (x.2.1 < mid ∧ mid ≤ x.1)) with
        | none => have hcn : cross = none := hc; rw [hcn] at hq; cases hq
        | some x =>
            have hcs : cross = some x := hc; rw [hcs] at hq; cases hq
            have hm := List.mem_of_find?_eq_some hc; have hr := hrange x hm
            have hcf := of_decide_eq_true (List.find?_some (p := fun z : Nat × Nat × BForm × BForm =>
              decide (z.2.1 < mid ∧ mid ≤ z.1)) hc)
            exact hitem b x hm (by rw [Nat.pow_succ]; omega)
      cases b with
      | zero =>
          change optComp (cross.map fun x => x.2.2) none = some p at hp; cases hm : cross.map fun x => x.2.2
          · rw [hm] at hp; cases hp
          · rename_i q; rw [hm] at hp; have hq : q = p := by cases hp; rfl
            have hC' := hC p (hq ▸ hm); let K2 := K_B B ^ 2
            have h6 : 6 * K_B B ^ 2 * M_B B ^ 0 = 6 * K2 := by dsimp only [K2]; simp
            have h40 : 40 * K_B B ^ 2 * M_B B ^ (0 + 1 - 1) = 40 * K2 := by dsimp only [K2]; simp
            have hD1 : D_B B * (0 + 1) = 12 + 3 * B.maxArity := by dsimp only [D_B]; rw [Nat.mul_one]
            rw [h6, Nat.mul_zero] at hC'; rw [h40, hD1]; omega
      | succ b' =>
          have hAll := optComp_bounds_B (balChain (b' + 1) mid upper) _ hU
            (optComp_bounds_B (cross.map fun x => x.2.2) (balChain (b' + 1) base lower) hC hL) p hp
          let Ab := K_B B ^ 2 * M_B B ^ b'; let Ab1 := K_B B ^ 2 * M_B B ^ (b' + 1); have hM := M_B_ge B
          have h240 : 240 * Ab ≤ Ab1 := by
            calc 240 * Ab = K_B B ^ 2 * (240 * M_B B ^ b') := by dsimp only [Ab]; ring
              _ ≤ K_B B ^ 2 * (M_B B * M_B B ^ b') :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
              _ = Ab1 := by dsimp only [Ab1]; rw [Nat.pow_succ]; ring
          have h40Ab : 40 * K_B B ^ 2 * M_B B ^ (b' + 1 - 1) = 40 * Ab := by
            have : b' + 1 - 1 = b' := rfl
            rw [this]; dsimp only [Ab]; ring
          have h6Ab1 : 6 * K_B B ^ 2 * M_B B ^ (b' + 1) = 6 * Ab1 := by dsimp only [Ab1]; ring
          have h40Ab1 : 40 * K_B B ^ 2 * M_B B ^ (b' + 1 + 1 - 1) = 40 * Ab1 := by
            have : b' + 1 + 1 - 1 = b' + 1 := rfl
            rw [this]; dsimp only [Ab1]; ring
          rw [h40Ab, h6Ab1] at hAll; rw [h40Ab1]
          have hDB : D_B B = 12 + 3 * B.maxArity := rfl
          have hmul1 : D_B B * (b' + 1) = D_B B * b' + D_B B := by ring
          have hmul2 : D_B B * (b' + 1 + 1) = D_B B * (b' + 1) + D_B B := by ring
          omega

private theorem dyadicToBFormAux_drop {B : ConnectiveSig} :
    ∀ (k m : Nat) (φ : BasisForm B), m ≤ k → φ.formSize < 2 ^ (m + 1) →
      dyadicToBFormAux k φ = dyadicToBFormAux m φ
  | 0, m, φ, hm, _ => by
      obtain rfl : m = 0 := by omega
      rfl
  | k + 1, m, φ, hm, hsz => by
      by_cases heq : m = k + 1
      · subst heq; rfl
      · have hlt : φ.formSize < 2 ^ (k + 1) :=
          Nat.lt_of_lt_of_le hsz (Nat.pow_le_pow_right (by omega) (by omega))
        dsimp only [dyadicToBFormAux]; split_ifs
        exact dyadicToBFormAux_drop k m φ (by omega) hsz

private theorem dyadicToBFormAux_eq_dyadicToBForm {B : ConnectiveSig} (k : Nat) (φ : BasisForm B)
    (hk : φ.formSize < 2 ^ (k + 1)) : dyadicToBFormAux k φ = dyadicToBForm φ := by
  dsimp only [dyadicToBForm]
  have h1 : 2 ^ basisRank φ < 2 ^ (k + 1) := Nat.lt_of_le_of_lt (two_pow_basisRank_le φ) hk
  have hlt : basisRank φ < k + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h1
  exact dyadicToBFormAux_drop k (basisRank φ) φ (by omega) (formSize_lt_two_pow_basisRank_succ φ)

private theorem connBForm_step_bounds (B : ConnectiveSig) (c : Fin B.numConns)
    (xs : Fin (B.arity c) → BForm) (m : Nat)
    (harg : ∀ j, (xs j).bDepth ≤ D_B B * m ∧ (xs j).bSize + 2 ≤ 5 * K_B B * M_B B ^ m) :
    (connBForm B c xs).bDepth ≤ D_B B * m + 3 * B.maxArity ∧
    (connBForm B c xs).bSize + 2 ≤ 6 * K_B B ^ 2 * M_B B ^ m := by
  have hK := eight_le_K_B B; have hMp : 1 ≤ M_B B ^ m := Nat.pow_pos (by have := M_B_ge B; omega)
  let Bm := K_B B * M_B B ^ m; let Am := K_B B ^ 2 * M_B B ^ m
  have hBm : 8 ≤ Bm := by have := Nat.mul_le_mul hK hMp; dsimp only [Bm]; omega
  have hAm : 64 ≤ Am := by
    have hK2 : 64 ≤ K_B B ^ 2 := by
      have : K_B B ^ 2 = K_B B * K_B B := by ring
      have := Nat.mul_le_mul hK hK; omega
    have := Nat.mul_le_mul hK2 hMp; dsimp only [Am]; omega
  have hd := bDepth_connBForm_le B c xs; have hs := bSize_connBForm_le B c xs
  have hmd := finMax_le_of_forall _ _ _ (fun j => (harg j).1)
  have hm0 := finMax_le_of_forall _ _ _ (fun j => show (xs j).bSize ≤ 5 * Bm - 2 by
    have := (harg j).2; have : 5 * K_B B * M_B B ^ m = 5 * Bm := by dsimp only [Bm]; ring
    omega)
  have hms : 1 + finMax (B.arity c) (fun j => (xs j).bSize) ≤ 5 * Bm := by omega
  have hK2 : K_B B * (5 * Bm) = 5 * Am := by dsimp only [Am, Bm]; ring
  have hle1 := hK2 ▸ Nat.mul_le_mul_left (K_B B) hms
  have h6Am : 6 * Am = 6 * K_B B ^ 2 * M_B B ^ m := by dsimp only [Am]; ring
  rw [← h6Am]; exact ⟨by omega, by omega⟩

private theorem heavyStepB_pair_bounds {B : ConnectiveSig} (k m : Nat) (x : Nat × Nat × HeavyStepB B)
    (hxlo : 2 ^ (k + 1) ≤ x.2.1) (hxlt : x.1 < 2 ^ (k + 2))
    (hxf : x.1 = 1 + finSum (B.arity x.2.2.conn) (fun j => (x.2.2.args j).formSize))
    (hxci : x.2.1 = (x.2.2.args x.2.2.childIdx).formSize) (hdiff : x.1 - x.2.1 < 2 ^ (m + 1))
    (ihb : ∀ m' (ψ : BasisForm B), m' ≤ k → ψ.formSize < 2 ^ (m' + 1) →
      (dyadicToBFormAux m' ψ).bDepth ≤ D_B B * m' ∧ (dyadicToBFormAux m' ψ).bSize + 2 ≤ 5 * K_B B * M_B B ^ m') :
    let p := x.2.2.toPair (dyadicToBFormAux k)
    max p.1.bDepth p.2.bDepth ≤ D_B B * m + 3 * B.maxArity ∧
    max (p.1.bSize + 2) (p.2.bSize + 2) ≤ 6 * K_B B ^ 2 * M_B B ^ m := by
  have hK := eight_le_K_B B; have hM := M_B_ge B; have hMp : 1 ≤ M_B B ^ m := Nat.pow_pos (by omega)
  have hp2k : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have hpair : ∀ v : BForm, v = .top ∨ v = .bot →
      let bArgs : Fin (B.arity x.2.2.conn) → BForm := fun j =>
        if j = x.2.2.childIdx then .bot else dyadicToBFormAux k (x.2.2.args j)
      (connBForm B x.2.2.conn (updateFin bArgs x.2.2.childIdx v)).bDepth ≤ D_B B * m + 3 * B.maxArity ∧
      (connBForm B x.2.2.conn (updateFin bArgs x.2.2.childIdx v)).bSize + 2 ≤ 6 * K_B B ^ 2 * M_B B ^ m := by
    intro v hv bArgs; refine connBForm_step_bounds B x.2.2.conn _ m fun j => ?_
    dsimp only [updateFin, bArgs]; split_ifs with hj
    · have hKM := Nat.mul_le_mul hK hMp; have h5 : 5 * K_B B * M_B B ^ m = 5 * (K_B B * M_B B ^ m) := by ring
      rcases hv with rfl | rfl <;> (simp [BForm.bDepth, BForm.bSize]; omega)
    · have hsum := le_finSum_other (fun q => (x.2.2.args q).formSize) (Ne.symm hj)
      have hjsz : (x.2.2.args j).formSize < x.1 - x.2.1 := by omega
      by_cases hmk : m ≤ k
      · rw [dyadicToBFormAux_drop k m (x.2.2.args j) hmk (by omega)]
        exact ihb m (x.2.2.args j) hmk (by omega)
      · have ihj := ihb k (x.2.2.args j) (Nat.le_refl k) (by omega)
        exact ⟨Nat.le_trans ihj.1 (Nat.mul_le_mul_left _ (by omega)),
          Nat.le_trans ihj.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))⟩
  have hT := hpair .top (Or.inl rfl); have hF := hpair .bot (Or.inr rfl)
  dsimp only [HeavyStepB.toPair]; exact ⟨Nat.max_le.mpr ⟨hT.1, hF.1⟩, Nat.max_le.mpr ⟨hT.2, hF.2⟩⟩

/-- Exact depth and polynomial size bounds for `dyadicToBFormAux`. -/
theorem dyadicToBFormAux_bounds {B : ConnectiveSig} :
    ∀ (k : Nat) (φ : BasisForm B), φ.formSize < 2 ^ (k + 1) →
      (dyadicToBFormAux k φ).bDepth ≤ D_B B * k ∧
      (dyadicToBFormAux k φ).bSize + 2 ≤ 5 * K_B B * M_B B ^ k
  | 0, φ, hsz => by
      have hK := eight_le_K_B B; dsimp only [dyadicToBFormAux]
      cases hbv : basisView φ with
      | var v _ => simp [BForm.bDepth, BForm.bSize]; omega
      | app c args heq =>
          have hf : φ.formSize = 1 + finSum (B.arity c) (fun i => (args i).formSize) := by
            rw [heq, BasisForm.formSize_app, finSum_eq_sum_map]
          have ha := le_finSum_of_pos (B.arity c) _ (fun i => (args i).formSize_pos)
          have hz := bForm_conn_zero_bounds B c (by omega) (fun _ => .var 0)
          rw [hz.1, hz.2, Nat.pow_zero]; omega
  | k + 1, φ, hsz => by
      dsimp only [dyadicToBFormAux]; split_ifs with hdrop
      · have ih := dyadicToBFormAux_bounds k φ hdrop; have hM := M_B_ge B
        have hMp : M_B B ^ k ≤ M_B B ^ (k + 1) := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
        exact ⟨Nat.le_trans ih.1 (Nat.mul_le_mul_left _ (Nat.le_succ k)), Nat.le_trans ih.2 (Nat.mul_le_mul_left _ hMp)⟩
      · have hK := eight_le_K_B B; have hM := M_B_ge B
        have hp2 : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        let dec := heavyDecompB (k + 1) φ; let ps := dec.1.map fun x => (x.1, x.2.1, x.2.2.toPair (dyadicToBFormAux k))
        have hinv := heavyDecompB_invariants (k + 1) φ
        have hps_rng : ∀ z ∈ ps, 2 ^ (k + 1) ≤ z.2.1 ∧ z.2.1 < z.1 ∧ z.1 < 2 ^ (k + 1) + 2 ^ (k + 1) := fun z hz => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; dsimp only; have := hinv.1 x hx; omega
        have hps_item : ∀ (m : Nat) (z : Nat × Nat × BForm × BForm), z ∈ ps → z.1 - z.2.1 < 2 ^ (m + 1) →
            max z.2.2.1.bDepth z.2.2.2.bDepth ≤ D_B B * m + 3 * B.maxArity ∧
            max (z.2.2.1.bSize + 2) (z.2.2.2.bSize + 2) ≤ 6 * K_B B ^ 2 * M_B B ^ m := fun m z hz hdiff => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; dsimp only at hdiff
          obtain ⟨hxlo, _, hxle, hxf, hxci⟩ := hinv.1 x hx
          exact heavyStepB_pair_bounds k m x hxlo (Nat.lt_of_le_of_lt hxle hsz) hxf hxci hdiff
            fun m' ψ (hle : m' ≤ k) hψ => dyadicToBFormAux_bounds m' ψ hψ
        let leaf := balBottomB (dyadicToBFormAux k) dec.2; let Ak := K_B B ^ 2 * M_B B ^ k
        have hAk_pos : 64 ≤ Ak := by
          have : K_B B ^ 2 = K_B B * K_B B := by ring
          have := Nat.mul_le_mul hK hK
          have := Nat.mul_le_mul (by omega : 64 ≤ K_B B ^ 2) (Nat.pow_pos (by omega) : 1 ≤ M_B B ^ k)
          dsimp only [Ak]; omega
        have hleaf : leaf.bDepth ≤ D_B B * k + 3 * B.maxArity ∧ leaf.bSize + 2 ≤ 6 * Ak := by
          dsimp only [leaf, balBottomB]; cases hbv2 : basisView dec.2 with
          | var v _ => simp [BForm.bDepth, BForm.bSize]; omega
          | app c args heq2 =>
              have hcb := connBForm_step_bounds B c (fun j => dyadicToBFormAux k (args j)) k
                fun j => dyadicToBFormAux_bounds k (args j) (hinv.2.2 c args heq2 j)
              have h6Ak : 6 * K_B B ^ 2 * M_B B ^ k = 6 * Ak := by dsimp only [Ak]; ring
              exact ⟨hcb.1, h6Ak ▸ hcb.2⟩
        have hch := balChain_bounds_B B (k + 1) (2 ^ (k + 1)) ps hps_rng hps_item
        have hDB : D_B B = 12 + 3 * B.maxArity := rfl; have hDB_succ : D_B B * (k + 1) = D_B B * k + D_B B := by ring
        have h5M : 5 * K_B B * M_B B ^ (k + 1) = 160 * Ak := by dsimp only [Ak, M_B]; rw [Nat.pow_succ]; ring
        change (optApply (balChain (k + 1) (2 ^ (k + 1)) ps) leaf).bDepth ≤ D_B B * (k + 1) ∧
          (optApply (balChain (k + 1) (2 ^ (k + 1)) ps) leaf).bSize + 2 ≤ 5 * K_B B * M_B B ^ (k + 1)
        rw [hDB_succ, h5M]; cases hres : balChain (k + 1) (2 ^ (k + 1)) ps with
        | none => dsimp only [optApply]; exact ⟨by omega, by omega⟩
        | some p =>
            dsimp only [optApply, pairApply]; have hp := hch p hres
            have hsub : (k + 1) - 1 = k := rfl
            have h40Ak : 40 * K_B B ^ 2 * M_B B ^ k = 40 * Ak := by dsimp only [Ak]; ring
            rw [hsub, h40Ak] at hp
            have := bDepth_iteForm_le leaf p.1 p.2; have := bSize_iteForm leaf p.1 p.2; omega

/-- Polynomial size and `O(log |φ|)` depth bounds for `dyadicToBForm φ`. -/
theorem dyadicToBForm_bounds {B : ConnectiveSig} (φ : BasisForm B) :
    (dyadicToBForm φ).bDepth ≤ (12 + 3 * B.maxArity) * Nat.log2 φ.formSize ∧
    (dyadicToBForm φ).bSize ≤ 40 * 3 ^ B.maxArity * φ.formSize ^ (8 + 2 * B.maxArity) := by
  have hb := dyadicToBFormAux_bounds (basisRank φ) φ (formSize_lt_two_pow_basisRank_succ φ)
  have hM : M_B B ≤ 2 ^ (8 + 2 * B.maxArity) := by
    have h34 : 3 ^ B.maxArity ≤ 4 ^ B.maxArity := Nat.pow_le_pow_left (by omega) _
    have h2 : 4 ^ B.maxArity = 2 ^ (2 * B.maxArity) := by
      calc (4 : Nat) ^ B.maxArity = (2 ^ 2) ^ B.maxArity := rfl
        _ = 2 ^ (2 * B.maxArity) := (Nat.pow_mul 2 2 B.maxArity).symm
    have h28 : 256 = 2 ^ 8 := rfl
    calc M_B B = 256 * 3 ^ B.maxArity := by dsimp only [M_B, K_B]; ring
      _ ≤ 2 ^ 8 * 2 ^ (2 * B.maxArity) := by rw [h28]; exact Nat.mul_le_mul_left _ (h34.trans h2.le)
      _ = 2 ^ (8 + 2 * B.maxArity) := (Nat.pow_add 2 8 (2 * B.maxArity)).symm
  have hpow : M_B B ^ basisRank φ ≤ φ.formSize ^ (8 + 2 * B.maxArity) := by
    calc M_B B ^ basisRank φ ≤ (2 ^ (8 + 2 * B.maxArity)) ^ basisRank φ := Nat.pow_le_pow_left hM _
      _ = (2 ^ basisRank φ) ^ (8 + 2 * B.maxArity) := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      _ ≤ φ.formSize ^ (8 + 2 * B.maxArity) := Nat.pow_le_pow_left (two_pow_basisRank_le φ) _
  have hK : 5 * K_B B = 40 * 3 ^ B.maxArity := by dsimp only [K_B]; ring
  have hsz0 : (dyadicToBForm φ).bSize ≤ 5 * K_B B * M_B B ^ basisRank φ := by
    have := hb.2; exact Nat.le_trans (Nat.le_add_right _ 2) this
  exact ⟨hb.1, Nat.le_trans hsz0 (hK ▸ Nat.mul_le_mul_left (5 * K_B B) hpow)⟩

/-! ### Part 3.5: Semantic Correctness and Polynomial `BForm`-DAG Compilation -/

open PNP.FregeTreeAndDepth (DAGBuilder dagFrege_sound getElem?_append_preserve)

private def dagOptApplyComp (o₁ o₂ : Option (BForm × BForm)) (x : BForm) :
    BDAGProof ((optApply (optComp o₁ o₂) x).iff (optApply o₁ (optApply o₂ x))) := by
  cases o₁ with
  | none => exact dagIffRefl (optApply o₂ x)
  | some p₁ => cases o₂ with
    | none => exact dagIffRefl (pairApply p₁ x)
    | some p₂ => exact dagIffSymm (dagOfTree (tfIteCompose x p₁.1 p₁.2 p₂.1 p₂.2))

private theorem dagOptApplyComp_size (o₁ o₂ : Option (BForm × BForm)) (x : BForm) (P : Nat)
    (h1 : ∀ p, o₁ = some p → p.1.bSize ≤ P ∧ p.2.bSize ≤ P)
    (h2 : ∀ p, o₂ = some p → p.1.bSize ≤ P ∧ p.2.bSize ≤ P) :
    (dagOptApplyComp o₁ o₂ x).dagSize ≤ 10 ^ 7 * (x.bSize + P + 1) := by
  cases o₁ with
  | none =>
      dsimp only [dagOptApplyComp]; refine Nat.le_trans (dagIffRefl_size _) ?_
      cases o₂ with
      | none => dsimp only [optApply]; omega
      | some p₂ => have := h2 p₂ rfl; dsimp only [optApply, pairApply]; rw [bSize_iteForm]; omega
  | some p₁ => cases o₂ with
    | none =>
        dsimp only [dagOptApplyComp]; refine Nat.le_trans (dagIffRefl_size _) ?_
        have := h1 p₁ rfl; dsimp only [optApply, pairApply]; rw [bSize_iteForm]; omega
    | some p₂ =>
        dsimp only [dagOptApplyComp]
        have a1 := h1 p₁ rfl; have a2 := h2 p₂ rfl
        have hsym := dagIffSymm_size (dagOfTree (tfIteCompose x p₁.1 p₁.2 p₂.1 p₂.2))
        rw [dagOfTree_size] at hsym; have htf := (tfIteCompose_bounds x p₁.1 p₁.2 p₂.1 p₂.2).1
        have sA : (iteForm (iteForm x p₂.1 p₂.2) p₁.1 p₁.2).bSize ≤ 4 * x.bSize + 6 * P + 12 := by
          rw [bSize_iteForm, bSize_iteForm]; omega
        have sB : (iteForm x (iteForm p₂.1 p₁.1 p₁.2) (iteForm p₂.2 p₁.1 p₁.2)).bSize ≤ 2 * x.bSize + 12 * P + 12 := by
          rw [bSize_iteForm, bSize_iteForm, bSize_iteForm]; omega
        dsimp only [optApply, optComp, pairApply, pairComp] at hsym ⊢; omega

private theorem optApply_bSize_le (o : Option (BForm × BForm)) (z : BForm) (P : Nat)
    (ho : ∀ p, o = some p → p.1.bSize ≤ P ∧ p.2.bSize ≤ P) :
    (optApply o z).bSize ≤ 2 * z.bSize + 2 * P + 4 := by
  cases o with
  | none => dsimp only [optApply]; omega
  | some p => have := ho p rfl; dsimp only [optApply, pairApply]; rw [bSize_iteForm]; omega

private theorem optComp_bSize_le (o₁ o₂ : Option (BForm × BForm)) (P : Nat)
    (h1 : ∀ p, o₁ = some p → p.1.bSize ≤ P ∧ p.2.bSize ≤ P)
    (h2 : ∀ p, o₂ = some p → p.1.bSize ≤ P ∧ p.2.bSize ≤ P) :
    ∀ p, optComp o₁ o₂ = some p → p.1.bSize ≤ 4 * P + 4 ∧ p.2.bSize ≤ 4 * P + 4 := by
  intro p hp; cases o₁ with
  | none => cases o₂ with | none => cases hp | some _ => cases hp; have := h2 p rfl; omega
  | some p₁ => cases o₂ with
    | none => cases hp; have := h1 p rfl; omega
    | some p₂ =>
        cases hp; have a := h1 p₁ rfl; have b := h2 p₂ rfl
        dsimp only [pairComp]; rw [bSize_iteForm, bSize_iteForm]; omega

private theorem balChain_nil : ∀ (b base : Nat), balChain b base [] = none
  | 0, _ => rfl
  | b + 1, base => by
      dsimp only [balChain]; simp only [List.filter_nil, List.find?_nil, Option.map_none]
      rw [balChain_nil b, balChain_nil b]; rfl

private def dagBalChainCons_B :
    (b base : Nat) → (e : Nat × Nat × BForm × BForm) → (ps : List (Nat × Nat × BForm × BForm)) →
    base ≤ e.2.1 → e.2.1 < e.1 → e.1 < base + 2 ^ b →
    (∀ y ∈ ps, base ≤ y.2.1 ∧ y.2.1 < y.1 ∧ y.1 ≤ e.2.1) → (x : BForm) →
    BDAGProof ((optApply (balChain b base (e :: ps)) x).iff (pairApply e.2.2 (optApply (balChain b base ps) x)))
  | 0, _, _, _, _, _, hhi, _, _ => absurd hhi (by omega)
  | b + 1, base, e, ps, hlo, hlt, hhi, hps, x => by
      let mid := base + 2 ^ b
      have hp2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ]; omega
      by_cases h1 : e.1 < mid
      · have hUe : (e :: ps).filter (fun z => decide (mid ≤ z.2.1)) = [] :=
          List.filter_eq_nil_iff.mpr (fun z hz hd => by
            rw [decide_eq_true_eq] at hd
            rcases List.mem_cons.mp hz with rfl | hm <;> [omega; (have := hps z hm; omega)])
        have hUp : ps.filter (fun z => decide (mid ≤ z.2.1)) = [] :=
          List.filter_eq_nil_iff.mpr (fun z hm => fun hd => by have := hps z hm; rw [decide_eq_true_eq] at hd; omega)
        have hCe : (e :: ps).find? (fun z => decide (z.2.1 < mid ∧ mid ≤ z.1)) = none :=
          List.find?_eq_none.mpr (fun z hz hd => by
            rw [decide_eq_true_eq] at hd
            rcases List.mem_cons.mp hz with rfl | hm <;> [omega; (have := hps z hm; omega)])
        have hCp : ps.find? (fun z => decide (z.2.1 < mid ∧ mid ≤ z.1)) = none :=
          List.find?_eq_none.mpr (fun z hm hd => by have := hps z hm; rw [decide_eq_true_eq] at hd; omega)
        have hLe : (e :: ps).filter (fun z => decide (z.1 < mid)) = e :: ps.filter (fun z => decide (z.1 < mid)) := by
          rw [List.filter_cons, decide_eq_true h1]; rfl
        have recB := dagBalChainCons_B b base e (ps.filter (fun z => decide (z.1 < mid))) hlo hlt h1
          (fun y hy => hps y (List.mem_filter.mp hy).1) x
        exact dagProofCast (by dsimp only [balChain]; rw [hUe, hUp, hCe, hCp, hLe, balChain_nil]; rfl) recB
      · by_cases h2 : e.2.1 < mid
        · have hUe : (e :: ps).filter (fun z => decide (mid ≤ z.2.1)) = [] :=
            List.filter_eq_nil_iff.mpr (fun z hz hd => by
              rw [decide_eq_true_eq] at hd
              rcases List.mem_cons.mp hz with rfl | hm <;> [omega; (have := hps z hm; omega)])
          have hUp : ps.filter (fun z => decide (mid ≤ z.2.1)) = [] :=
            List.filter_eq_nil_iff.mpr (fun z hm hd => by have := hps z hm; rw [decide_eq_true_eq] at hd; omega)
          have hCp : ps.find? (fun z => decide (z.2.1 < mid ∧ mid ≤ z.1)) = none :=
            List.find?_eq_none.mpr (fun z hm hd => by have := hps z hm; rw [decide_eq_true_eq] at hd; omega)
          have hCe : (e :: ps).find? (fun z => decide (z.2.1 < mid ∧ mid ≤ z.1)) = some e := by
            simp [List.find?, decide_eq_true (And.intro h2 (Nat.le_of_not_lt h1))]
          have hLp : ps.filter (fun z => decide (z.1 < mid)) = ps :=
            List.filter_eq_self.mpr (fun z hm => decide_eq_true (by have := hps z hm; omega))
          have hLe : (e :: ps).filter (fun z => decide (z.1 < mid)) = ps := by
            simp only [List.filter_cons, decide_eq_false h1, Bool.false_eq_true, hLp]; rfl
          have hcomp := dagOptApplyComp (some e.2.2) (balChain b base ps) x
          exact dagProofCast (by
            dsimp only [balChain]; rw [hUe, hUp, hCe, hCp, hLe, hLp, balChain_nil]
            simp only [Option.map_some, Option.map_none, optComp, optApply]) hcomp
        · have hme : mid ≤ e.2.1 := by omega
          let Uold := ps.filter (fun z => decide (mid ≤ z.2.1))
          let Cold := ps.find? (fun z => decide (z.2.1 < mid ∧ mid ≤ z.1))
          let Lold := ps.filter (fun z => decide (z.1 < mid))
          have hUe : (e :: ps).filter (fun z => decide (mid ≤ z.2.1)) = e :: Uold := by
            rw [List.filter_cons, decide_eq_true hme]; rfl
          have hCe : (e :: ps).find? (fun z => decide (z.2.1 < mid ∧ mid ≤ z.1)) = Cold := by
            simp [Cold, List.find?, decide_eq_false (by omega : ¬(e.2.1 < mid ∧ mid ≤ e.1))]
          have hLe : (e :: ps).filter (fun z => decide (z.1 < mid)) = Lold := by
            rw [List.filter_cons, decide_eq_false (by omega : ¬(e.1 < mid))]; rfl
          let rest := optComp (Cold.map fun z => z.2.2) (balChain b base Lold)
          let pA := dagOptApplyComp (balChain b mid (e :: Uold)) rest x
          let pB := dagBalChainCons_B b mid e Uold hme hlt (by omega)
            (fun y hy => by
              rcases List.mem_filter.mp hy with ⟨hm, hf⟩
              rw [decide_eq_true_eq] at hf; exact ⟨hf, (hps y hm).2⟩)
            (optApply rest x)
          let pC := dagCongIteBal (dagIffSymm (dagOptApplyComp (balChain b mid Uold) rest x))
            (dagIffRefl e.2.2.1) (dagIffRefl e.2.2.2)
          exact dagProofCast (by dsimp only [balChain]; rw [hUe, hCe, hLe]; rfl) (dagIffTrans (dagIffTrans pA pB) pC)

private theorem dagBalChainCons_B_size (B : ConnectiveSig) :
    ∀ (b base : Nat) (e : Nat × Nat × BForm × BForm) (ps : List (Nat × Nat × BForm × BForm))
      (hlo : base ≤ e.2.1) (hlt : e.2.1 < e.1) (hhi : e.1 < base + 2 ^ b)
      (hps : ∀ y ∈ ps, base ≤ y.2.1 ∧ y.2.1 < y.1 ∧ y.1 ≤ e.2.1),
      (∀ z ∈ e :: ps, z.1 < base + 2 ^ b) →
      (∀ (m : Nat) (z : Nat × Nat × BForm × BForm), z ∈ e :: ps → z.1 - z.2.1 < 2 ^ (m + 1) →
        max z.2.2.1.bDepth z.2.2.2.bDepth ≤ D_B B * m + 3 * B.maxArity ∧
        max (z.2.2.1.bSize + 2) (z.2.2.2.bSize + 2) ≤ 6 * K_B B ^ 2 * M_B B ^ m) →
      ∀ (x : BForm),
        (dagBalChainCons_B b base e ps hlo hlt hhi hps x).dagSize ≤
          10 ^ 10 * 4 ^ b * (x.bSize + 40 * K_B B ^ 2 * M_B B ^ b + 1)
  | 0, _, _, _, _, _, hhi, _, _, _, _ => absurd hhi (by omega)
  | b + 1, base, e, ps, hlo, hlt, hhi, hps, hrng, hitem, x => by
      dsimp only [dagBalChainCons_B]; have hK := eight_le_K_B B; have hM := M_B_ge B
      have hMp : 1 ≤ M_B B ^ b := Nat.pow_pos (by omega); have h4p : 1 ≤ 4 ^ b := Nat.pow_pos (by omega)
      let Ub := 40 * K_B B ^ 2 * M_B B ^ b; let Ub1 := 40 * K_B B ^ 2 * M_B B ^ (b + 1)
      have hK2 : 64 ≤ K_B B ^ 2 := by
        have : K_B B ^ 2 = K_B B * K_B B := by ring
        have := Nat.mul_le_mul hK hK; omega
      have hUb_pos : 2560 ≤ Ub := by
        have : Ub = 40 * (K_B B ^ 2 * M_B B ^ b) := by dsimp only [Ub]; ring
        have := Nat.mul_le_mul hK2 hMp; omega
      have hUb_le : 256 * Ub ≤ Ub1 := by
        calc 256 * Ub ≤ M_B B * Ub := Nat.mul_le_mul_right Ub hM
          _ = Ub1 := by dsimp only [Ub, Ub1]; rw [Nat.pow_succ]; ring
      let mid := base + 2 ^ b; have hp2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ]; omega
      have hfull : ∀ z ∈ e :: ps, base ≤ z.2.1 ∧ z.2.1 < z.1 ∧ z.1 < base + 2 ^ (b + 1) := fun z hz =>
        List.mem_cons.mp hz |>.elim (fun h => h ▸ ⟨hlo, hlt, hhi⟩) fun hm =>
          have := hps z hm; ⟨this.1, this.2.1, by omega⟩
      have hitem_ps : ∀ m z, z ∈ ps → z.1 - z.2.1 < 2 ^ (m + 1) →
          max z.2.2.1.bDepth z.2.2.2.bDepth ≤ D_B B * m + 3 * B.maxArity ∧
          max (z.2.2.1.bSize + 2) (z.2.2.2.bSize + 2) ≤ 6 * K_B B ^ 2 * M_B B ^ m :=
        fun m z hz => hitem m z (List.mem_cons_of_mem _ hz)
      have hMb_mul : 40 * K_B B ^ 2 * M_B B ^ (b - 1) ≤ Ub :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le b 1))
      have h6K_Ub : 6 * K_B B ^ 2 * M_B B ^ b ≤ Ub :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 6 ≤ 40))
      have h10 : 10 ^ 7 ≤ 10 ^ 10 * 4 ^ (b + 1) := by have : 1 ≤ 4 ^ (b + 1) := Nat.pow_pos (by omega); omega
      have hitem_flt : ∀ p : Nat × Nat × BForm × BForm → Bool, ∀ m z, z ∈ e :: ps.filter p →
          z.1 - z.2.1 < 2 ^ (m + 1) → max z.2.2.1.bDepth z.2.2.2.bDepth ≤ D_B B * m + 3 * B.maxArity ∧
            max (z.2.2.1.bSize + 2) (z.2.2.2.bSize + 2) ≤ 6 * K_B B ^ 2 * M_B B ^ m := fun _ m z hz =>
        hitem m z (List.mem_cons.mp hz |>.elim (fun h => h ▸ List.mem_cons_self)
          fun hm => List.mem_cons_of_mem _ (List.mem_filter.mp hm).1)
      split_ifs with h1 h2
      · rw [dagProofCast_size]
        have hih := dagBalChainCons_B_size B b base e (ps.filter fun z => decide (z.1 < mid)) hlo hlt h1
          (fun y hy => hps y (List.mem_filter.mp hy).1) (fun z hz => List.mem_cons.mp hz |>.elim (fun h => h ▸ h1)
            fun hm => of_decide_eq_true (List.mem_filter.mp hm).2) (hitem_flt _) x
        exact Nat.le_trans hih
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ b))) (by omega))
      · rw [dagProofCast_size]; have he_bnd := hitem b e List.mem_cons_self (by rw [Nat.pow_succ]; omega)
        have hch := balChain_bounds_B B b base ps (fun y hy => have := hps y hy; ⟨this.1, this.2.1, by omega⟩) hitem_ps
        have hcomp := dagOptApplyComp_size (some e.2.2) (balChain b base ps) x Ub
          (fun p hp => by cases hp; omega) (fun p hp => by have := (hch p hp).2; omega)
        exact Nat.le_trans hcomp (Nat.mul_le_mul h10 (by omega))
      · rw [dagProofCast_size]; have hme : mid ≤ e.2.1 := by omega
        let Uold := ps.filter fun z => decide (mid ≤ z.2.1)
        let Cold := ps.find? fun z => decide (z.2.1 < mid ∧ mid ≤ z.1)
        let Lold := ps.filter fun z => decide (z.1 < mid)
        let rest := optComp (Cold.map fun z => z.2.2) (balChain b base Lold)
        have hflt_bnd : ∀ (xs : List (Nat × Nat × BForm × BForm)) lo,
            (∀ z ∈ xs, lo ≤ z.2.1 ∧ z.2.1 < z.1 ∧ z.1 < lo + 2 ^ b) →
            (∀ m z, z ∈ xs → z.1 - z.2.1 < 2 ^ (m + 1) →
              max z.2.2.1.bDepth z.2.2.2.bDepth ≤ D_B B * m + 3 * B.maxArity ∧
              max (z.2.2.1.bSize + 2) (z.2.2.2.bSize + 2) ≤ 6 * K_B B ^ 2 * M_B B ^ m) →
            ∀ p, balChain b lo xs = some p → p.1.bSize ≤ Ub ∧ p.2.bSize ≤ Ub := fun xs lo h1' h2' p hp =>
          by have := (balChain_bounds_B B b lo xs h1' h2' p hp).2; omega
        have hUo := hflt_bnd Uold mid (fun z hz => by
            obtain ⟨hm, hf⟩ := List.mem_filter.mp hz; rw [decide_eq_true_eq] at hf
            have := hfull z (List.mem_cons_of_mem _ hm); omega) (fun m z hz => hitem_ps m z (List.mem_filter.mp hz).1)
        have hUn := hflt_bnd (e :: Uold) mid (fun z hz => List.mem_cons.mp hz |>.elim
          (fun h => h ▸ ⟨hme, hlt, by omega⟩) fun hm => by
            obtain ⟨hm', hf⟩ := List.mem_filter.mp hm; rw [decide_eq_true_eq] at hf
            have := hfull z (List.mem_cons_of_mem _ hm'); omega) (hitem_flt _)
        have hLo := hflt_bnd Lold base (fun z hz => by
            obtain ⟨hm, hf⟩ := List.mem_filter.mp hz; rw [decide_eq_true_eq] at hf
            have := hfull z (List.mem_cons_of_mem _ hm); omega) (fun m z hz => hitem_ps m z (List.mem_filter.mp hz).1)
        have hCold : ∀ q, (Cold.map fun z => z.2.2) = some q → q.1.bSize ≤ Ub ∧ q.2.bSize ≤ Ub := fun q hq => by
          cases hc : Cold with
          | none => rw [hc] at hq; cases hq
          | some z =>
              rw [hc] at hq; cases hq; have hm := List.mem_of_find?_eq_some hc
              have hr := hfull z (List.mem_cons_of_mem _ hm)
              have hcf := of_decide_eq_true (List.find?_some (p := fun w : Nat × Nat × BForm × BForm =>
                decide (w.2.1 < mid ∧ mid ≤ w.1)) hc)
              have := (hitem_ps b z hm (by rw [Nat.pow_succ]; omega)).2; dsimp only at *; omega
        have he_bnd := hitem b e List.mem_cons_self (by rw [Nat.pow_succ]; omega)
        have hRest := optComp_bSize_le _ _ Ub hCold hLo
        have hOp1 : ∀ p, optComp (balChain b mid (e :: Uold)) rest = some p → p.1.bSize ≤ 16 * Ub + 20 ∧
            p.2.bSize ≤ 16 * Ub + 20 := fun p hp =>
          by have := optComp_bSize_le _ _ (4 * Ub + 4) (fun q hq => by have := hUn q hq; omega) hRest p hp; omega
        have hOp2 : ∀ p, optComp (balChain b mid Uold) rest = some p → p.1.bSize ≤ 16 * Ub + 20 ∧
            p.2.bSize ≤ 16 * Ub + 20 := fun p hp =>
          by have := optComp_bSize_le _ _ (4 * Ub + 4) (fun q hq => by have := hUo q hq; omega) hRest p hp; omega
        have hy_sz := optApply_bSize_le rest x _ hRest
        have hpA := dagOptApplyComp_size (balChain b mid (e :: Uold)) rest x (4 * Ub + 4)
          (fun p hp => by have := hUn p hp; omega) hRest
        have hUold_ps : ∀ y ∈ Uold, mid ≤ y.2.1 ∧ y.2.1 < y.1 ∧ y.1 ≤ e.2.1 := fun y hy => by
          obtain ⟨hm, hf⟩ := List.mem_filter.mp hy; rw [decide_eq_true_eq] at hf; exact ⟨hf, (hps y hm).2⟩
        have hpB := dagBalChainCons_B_size B b mid e Uold hme hlt (by omega) hUold_ps (fun z hz =>
          List.mem_cons.mp hz |>.elim (fun h => by subst h; omega) fun hm => by
            have := hfull z (List.mem_cons_of_mem _ (List.mem_filter.mp hm).1); dsimp only [mid]; omega)
          (hitem_flt _) (optApply rest x)
        let dA := dagOptApplyComp (balChain b mid (e :: Uold)) rest x
        let dB := dagBalChainCons_B b mid e Uold hme hlt (by omega) hUold_ps (optApply rest x)
        let dC := dagCongIteBal (dagIffSymm (dagOptApplyComp (balChain b mid Uold) rest x))
          (dagIffRefl e.2.2.1) (dagIffRefl e.2.2.2)
        have hpCs := dagIffSymm_size (dagOptApplyComp (balChain b mid Uold) rest x)
        have hpCo := dagOptApplyComp_size (balChain b mid Uold) rest x (4 * Ub + 4)
          (fun p hp => by have := hUo p hp; omega) hRest
        have hpC := (dagCongIteBal_bounds (dagIffSymm (dagOptApplyComp (balChain b mid Uold) rest x))
          (dagIffRefl e.2.2.1) (dagIffRefl e.2.2.2)).1
        have hR1 := dagIffRefl_size e.2.2.1; have hR2 := dagIffRefl_size e.2.2.2
        have hf1 := optApply_bSize_le _ x _ hOp1; have hf2 := optApply_bSize_le _ (optApply rest x) _ hUn
        have hf4 := optApply_bSize_le _ x _ hOp2; have hf3_0 := optApply_bSize_le _ (optApply rest x) _ hUo
        have hf3 : (pairApply e.2.2 (optApply (balChain b mid Uold) (optApply rest x))).bSize ≤
            8 * x.bSize + 40 * Ub + 40 := by dsimp only [pairApply]; rw [bSize_iteForm]; omega
        have hf5 : (pairApply e.2.2 (optApply (optComp (balChain b mid Uold) rest) x)).bSize ≤
            4 * x.bSize + 66 * Ub + 92 := by dsimp only [pairApply]; rw [bSize_iteForm]; omega
        have htr1 := dagIffTrans_size dA dB; have htr2 := dagIffTrans_size (dagIffTrans dA dB) dC
        let X := x.bSize + Ub1 + 1; have hyX : (optApply rest x).bSize + Ub + 1 ≤ 2 * X := by dsimp only [X]; omega
        have hpB_X : dB.dagSize ≤ 2 * (10 ^ 10 * (4 ^ b * X)) :=
          (by ring : 10 ^ 10 * 4 ^ b * (2 * X) = 2 * (10 ^ 10 * (4 ^ b * X))) ▸
            Nat.le_trans hpB (Nat.mul_le_mul_left (10 ^ 10 * 4 ^ b) hyX)
        let rem := dA.dagSize + dC.dagSize +
          5100 * ((optApply (optComp (balChain b mid (e :: Uold)) rest) x).bSize +
            (optApply (balChain b mid (e :: Uold)) (optApply rest x)).bSize +
            (pairApply e.2.2 (optApply (balChain b mid Uold) (optApply rest x))).bSize) + 8100 +
          5100 * ((optApply (optComp (balChain b mid (e :: Uold)) rest) x).bSize +
            (pairApply e.2.2 (optApply (balChain b mid Uold) (optApply rest x))).bSize +
            (pairApply e.2.2 (optApply (optComp (balChain b mid Uold) rest) x)).bSize) + 8100
        have hrem : rem ≤ 10 ^ 9 * (4 ^ b * X) := by
          have hrem0 : rem ≤ 10 ^ 9 * X := by dsimp only [rem, dA, dC, pairApply, X] at *; omega
          simpa only [Nat.mul_assoc] using Nat.le_trans hrem0
            (Nat.mul_le_mul_right X (Nat.le_mul_of_pos_right (10 ^ 9) h4p))
        have hpow4 : 10 ^ 10 * 4 ^ (b + 1) * X = 4 * (10 ^ 10 * (4 ^ b * X)) := by rw [Nat.pow_succ]; ring
        have hsum_bd : (dagIffTrans (dagIffTrans dA dB) dC).dagSize ≤
            2 * (10 ^ 10 * (4 ^ b * X)) + 10 ^ 9 * (4 ^ b * X) := by
          dsimp only [rem, dA, dB, dC, pairApply] at *; omega
        rw [hpow4]; exact Nat.le_trans hsum_bd (by omega)

/-! ### Part 3.5b: `dyadicToBForm` Equational Proofs, Evaluation, and `DAGFrege` Simulation -/

/-- Polynomial upper bound (exponential only in fixed basis arity) for one step of `dyadicToBForm`. -/
def dyadicAppBound (B : ConnectiveSig) (s : Nat) : Nat :=
  10 ^ 14 * 4 ^ (3 * B.maxArity) * s ^ (12 + 2 * B.maxArity)

private theorem basisRank_le_of_lt_pow {B : ConnectiveSig} {k : Nat} {φ : BasisForm B}
    (h : φ.formSize < 2 ^ (k + 1)) : basisRank φ ≤ k := by
  by_contra hlt
  have h1 := two_pow_basisRank_le φ
  have h2 : 2 ^ (k + 1) ≤ 2 ^ basisRank φ := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem dyadicToBFormAux_lt_drop {B : ConnectiveSig} {k : Nat} {ψ : BasisForm B}
    (h : ψ.formSize < 2 ^ (k + 1)) : dyadicToBFormAux k ψ = dyadicToBForm ψ :=
  dyadicToBFormAux_drop k (basisRank ψ) ψ (basisRank_le_of_lt_pow h)
    (formSize_lt_two_pow_basisRank_succ ψ)

private theorem basisView_app_inj {B : ConnectiveSig} {c c' : Fin B.numConns}
    {args : Fin (B.arity c) → BasisForm B} {args' : Fin (B.arity c') → BasisForm B}
    (heq : BasisForm.app c args = BasisForm.app c' args') : c' = c ∧ HEq args' args := by
  obtain ⟨rfl, hargs⟩ := BasisForm.app_inj heq
  exact ⟨rfl, heq_of_eq (funext (fun j => (hargs j).symm))⟩

private theorem dyadicToBForm_app_of_none {B : ConnectiveSig} (c : Fin B.numConns)
    (args : Fin (B.arity c) → BasisForm B)
    (hnone : pickHeavyChild (basisRank (BasisForm.app c args)) args = none) :
    dyadicToBForm (BasisForm.app c args) = connBForm B c (fun j => dyadicToBForm (args j)) := by
  let φ := BasisForm.app c args
  cases hk : basisRank φ with
  | zero =>
      dsimp only [dyadicToBForm]; rw [hk]; dsimp only [dyadicToBFormAux]
      have hlt : φ.formSize < 2 := by simpa [hk] using formSize_lt_two_pow_basisRank_succ φ
      have har : B.arity c = 0 := by
        by_contra hne
        have hpos : 0 < B.arity c := Nat.pos_of_ne_zero hne
        have hf := le_finSum (B.arity c) (fun q => (args q).formSize) ⟨0, hpos⟩
        have ha := (args ⟨0, hpos⟩).formSize_pos
        have hfs : φ.formSize = 1 + finSum (B.arity c) (fun q => (args q).formSize) := by
          simp [φ, BasisForm.formSize_app, finSum_eq_sum_map]
        omega
      cases hbv : basisView φ with
      | var v h => exfalso; have := congrArg Subtype.val h; simp [φ, BasisForm.var, BasisForm.app] at this
      | app c' args' heq =>
          obtain ⟨rfl, rfl⟩ := basisView_app_inj heq; dsimp only
          congr 1; funext j; exact absurd j.isLt (by omega)
  | succ k =>
      have hge : 2 ^ (k + 1) ≤ φ.formSize := by simpa [hk] using two_pow_basisRank_le φ
      have hnone' : pickHeavyChild (k + 1) args = none := hk ▸ hnone
      dsimp only [φ, dyadicToBForm]; rw [hk]; dsimp only [dyadicToBFormAux]
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by dsimp only [φ] at hge; omega))]
      have hdec : heavyDecompB (k + 1) φ = ([], φ) := by
        conv_lhs => unfold heavyDecompB
        cases hbv : basisView φ with
        | var v h => exfalso; have := congrArg Subtype.val h; simp [φ, BasisForm.var, BasisForm.app] at this
        | app c' args' heq =>
            obtain ⟨rfl, hargs'⟩ := basisView_app_inj heq; dsimp only; rw [eq_of_heq hargs']; simp [hnone']
      rw [hdec, List.map_nil, balChain_nil]; dsimp only [optApply, balBottomB]
      cases hbv : basisView φ with
      | var v h => exfalso; have := congrArg Subtype.val h; simp [φ, BasisForm.var, BasisForm.app] at this
      | app c' args' heq =>
          obtain ⟨rfl, hargs'⟩ := basisView_app_inj heq; dsimp only; rw [eq_of_heq hargs']
          congr 1; funext j; exact dyadicToBFormAux_lt_drop (pickHeavyChild_none (k + 1) args hnone' j)

private theorem bSize_connBForm_poly (B : ConnectiveSig) (c : Fin B.numConns)
    (args : Fin (B.arity c) → BForm) (S : Nat) (h1 : 1 ≤ S)
    (hargs : ∀ j, (args j).bSize ≤ 40 * 3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity)) :
    (connBForm B c args).bSize ≤ 400 * 9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) := by
  have hcb := bSize_connBForm_le B c args
  have hmax := finMax_le_of_forall _ _ _ hargs
  have h3a : 3 ^ B.arity c ≤ 3 ^ B.maxArity := Nat.pow_le_pow_right (by omega) (B.arity_le_maxArity c)
  let A := 3 ^ B.maxArity; let P := S ^ (8 + 2 * B.maxArity)
  have hAP : 1 ≤ A * P := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos h1)
  have h1p : 1 + finMax (B.arity c) (fun j => (args j).bSize) ≤ 41 * (A * P) := by
    have h40 : 40 * 3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) = 40 * (A * P) := by dsimp only [A, P]; ring
    omega
  have hKeq : K_B B = 8 * 3 ^ B.maxArity := rfl
  have hlhs : K_B B * (1 + finMax (B.arity c) (fun j => (args j).bSize)) ≤ 328 * (A * A * P) := by
    rw [hKeq]; have := Nat.mul_le_mul_left (8 * A) h1p
    calc 8 * 3 ^ B.maxArity * _ ≤ 8 * A * (41 * (A * P)) := this
      _ = 328 * (A * A * P) := by ring
  have hAA : A * A = 9 ^ B.maxArity := by
    dsimp only [A]
    calc 3 ^ B.maxArity * 3 ^ B.maxArity = 3 ^ (B.maxArity + B.maxArity) := (Nat.pow_add 3 _ _).symm
      _ = (3 ^ 2) ^ B.maxArity := by rw [← Nat.pow_mul, show 2 * B.maxArity = B.maxArity + B.maxArity from by ring]
      _ = 9 ^ B.maxArity := rfl
  rw [hAA] at hlhs
  have hS : 328 * (9 ^ B.maxArity * P) ≤ 400 * 9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) := by
    dsimp only [P]; calc 328 * (9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity)) =
        328 * 9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  exact Nat.le_trans hcb (Nat.le_trans hlhs hS)

private theorem heavyDecompB_mapped_bounds {B : ConnectiveSig} (k : Nat) (φ : BasisForm B)
    (hphi_lt : φ.formSize < 2 ^ (k + 2)) :
    let dec := heavyDecompB (k + 1) φ
    let ps := dec.1.map fun x => (x.1, x.2.1, x.2.2.toPair (dyadicToBFormAux k))
    (∀ z ∈ ps, 2 ^ (k + 1) ≤ z.2.1 ∧ z.2.1 < z.1 ∧ z.1 ≤ φ.formSize) ∧
    (∀ (m : Nat) (z : Nat × Nat × BForm × BForm), z ∈ ps → z.1 - z.2.1 < 2 ^ (m + 1) →
      max z.2.2.1.bDepth z.2.2.2.bDepth ≤ D_B B * m + 3 * B.maxArity ∧
      max (z.2.2.1.bSize + 2) (z.2.2.2.bSize + 2) ≤ 6 * K_B B ^ 2 * M_B B ^ m) ∧
    (balBottomB (dyadicToBFormAux k) dec.2).bSize ≤ 6 * K_B B ^ 2 * M_B B ^ k := by
  intro dec ps; have hK := eight_le_K_B B; have hM := M_B_ge B; have hinv := heavyDecompB_invariants (k + 1) φ
  refine ⟨fun z hz => ?_, fun m z hz hdiff => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; exact ⟨(hinv.1 x hx).1, (hinv.1 x hx).2.1, (hinv.1 x hx).2.2.1⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; dsimp only at hdiff
    obtain ⟨hxlo, _, hxle, hxf, hxci⟩ := hinv.1 x hx
    exact heavyStepB_pair_bounds k m x hxlo (Nat.lt_of_le_of_lt hxle hphi_lt) hxf hxci hdiff
      fun m' ψ _ hψ => dyadicToBFormAux_bounds m' ψ hψ
  · dsimp only [balBottomB]; have hMp : 1 ≤ M_B B ^ k := Nat.pow_pos (by omega)
    have hK2 : 64 ≤ K_B B ^ 2 := by
      have : K_B B ^ 2 = K_B B * K_B B := by ring
      have := Nat.mul_le_mul hK hK; omega
    have h6 : 1 ≤ 6 * K_B B ^ 2 * M_B B ^ k := by
      have hmul : 64 ≤ K_B B ^ 2 * M_B B ^ k := by simpa using Nat.mul_le_mul hK2 hMp
      calc 1 ≤ 6 * (K_B B ^ 2 * M_B B ^ k) := by omega
        _ = 6 * K_B B ^ 2 * M_B B ^ k := by ring
    cases hbv2 : basisView dec.2 with
    | var v _ => dsimp only; simp [BForm.bSize]; omega
    | app c args heq2 =>
        dsimp only; have hcb := connBForm_step_bounds B c (fun j => dyadicToBFormAux k (args j)) k
          (fun j => dyadicToBFormAux_bounds k (args j) (hinv.2.2 c args heq2 j))
        omega

private theorem M_B_le_pow2 (B : ConnectiveSig) : M_B B ≤ 2 ^ (8 + 2 * B.maxArity) := by
  have h34 : 3 ^ B.maxArity ≤ 4 ^ B.maxArity := Nat.pow_le_pow_left (by omega) _
  have h2 : 4 ^ B.maxArity = 2 ^ (2 * B.maxArity) := by
    calc (4 : Nat) ^ B.maxArity = (2 ^ 2) ^ B.maxArity := rfl
      _ = 2 ^ (2 * B.maxArity) := (Nat.pow_mul 2 2 B.maxArity).symm
  have h28 : 256 = 2 ^ 8 := rfl
  calc M_B B = 256 * 3 ^ B.maxArity := by dsimp only [M_B, K_B]; ring
    _ ≤ 256 * 4 ^ B.maxArity := Nat.mul_le_mul_left 256 h34
    _ = 2 ^ (8 + 2 * B.maxArity) := by rw [h28, h2, Nat.pow_add]

private theorem pow2_le_dyadic_factors (B : ConnectiveSig) (k S : Nat) (hk : 2 ^ k ≤ S) :
    4 ^ k ≤ S ^ 2 ∧ M_B B ^ k ≤ S ^ (8 + 2 * B.maxArity) := by
  have h4 : 4 ^ k ≤ S ^ 2 := by
    calc (4 : Nat) ^ k = (2 ^ 2) ^ k := rfl
      _ = (2 ^ k) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      _ ≤ S ^ 2 := Nat.pow_le_pow_left hk 2
  have hM : M_B B ^ k ≤ S ^ (8 + 2 * B.maxArity) := by
    calc M_B B ^ k ≤ (2 ^ (8 + 2 * B.maxArity)) ^ k := Nat.pow_le_pow_left (M_B_le_pow2 B) k
      _ = (2 ^ k) ^ (8 + 2 * B.maxArity) := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      _ ≤ S ^ (8 + 2 * B.maxArity) := Nat.pow_le_pow_left hk _
  exact ⟨h4, hM⟩

private theorem dyadic_scale_mono (B : ConnectiveSig) (S : Nat) (hS1 : 1 ≤ S) :
    9 ^ B.maxArity ≤ 4 ^ (3 * B.maxArity) ∧
    9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) ≤ 4 ^ (3 * B.maxArity) * S ^ (10 + 2 * B.maxArity) ∧
    4 ^ (2 * B.maxArity) * S ^ (8 + 2 * B.maxArity) ≤ 4 ^ (3 * B.maxArity) * S ^ (10 + 2 * B.maxArity) ∧
    4 ^ (3 * B.maxArity) * S ^ (10 + 2 * B.maxArity) ≤ 4 ^ (3 * B.maxArity) * S ^ (12 + 2 * B.maxArity) ∧
    1 ≤ 4 ^ (3 * B.maxArity) * S ^ (10 + 2 * B.maxArity) := by
  have h3a : 3 ^ B.maxArity ≤ 4 ^ B.maxArity := Nat.pow_le_pow_left (by omega) _
  have h9le : 9 ^ B.maxArity ≤ 4 ^ (2 * B.maxArity) := by
    calc (9 : Nat) ^ B.maxArity = (3 ^ B.maxArity) ^ 2 := by
          rw [show (9 : Nat) = 3 ^ 2 from rfl, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      _ ≤ (4 ^ B.maxArity) ^ 2 := Nat.pow_le_pow_left h3a 2
      _ = 4 ^ (2 * B.maxArity) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have h4le3 : 4 ^ (2 * B.maxArity) ≤ 4 ^ (3 * B.maxArity) := Nat.pow_le_pow_right (by omega) (by omega)
  have hS10 : S ^ (8 + 2 * B.maxArity) ≤ S ^ (10 + 2 * B.maxArity) := Nat.pow_le_pow_right hS1 (by omega)
  have hS12 : S ^ (10 + 2 * B.maxArity) ≤ S ^ (12 + 2 * B.maxArity) := Nat.pow_le_pow_right hS1 (by omega)
  exact ⟨Nat.le_trans h9le h4le3, Nat.mul_le_mul (Nat.le_trans h9le h4le3) hS10,
    Nat.mul_le_mul h4le3 hS10, Nat.mul_le_mul_left _ hS12,
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hS1)⟩

private theorem dagDyadic_some_size_arith (B : ConnectiveSig)
    (k S p1Sz p2Sz leafSz phiSz pairSz connSz argISz maxFullSz uSz : Nat)
    (hS1 : 1 ≤ S) (hphi_ge : 2 ^ (k + 1) ≤ S)
    (h1s : p1Sz ≤ 10 ^ 10 * 4 ^ (k + 1) * (leafSz + 40 * K_B B ^ 2 * M_B B ^ (k + 1) + 1))
    (hleaf_b : leafSz ≤ 6 * K_B B ^ 2 * M_B B ^ (k + 1))
    (h2s_a : p2Sz ≤ uSz + 160 * (pairSz + connSz) + 260)
    (hu_sz : uSz ≤ 10 ^ 9 * 4 ^ B.maxArity * (argISz + maxFullSz + 1))
    (hphi_sz : phiSz ≤ 40 * 3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity))
    (hargI : argISz ≤ 40 * 3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity))
    (hmaxF : maxFullSz ≤ 40 * 3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity))
    (hconn : connSz ≤ 400 * 9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity))
    (hpair : pairSz ≤ 900 * 9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity)) :
    p1Sz + p2Sz + 5100 * (phiSz + pairSz + connSz) + 8100 ≤ dyadicAppBound B S := by
  have hsc := dyadic_scale_mono B S hS1; have h4kM := pow2_le_dyadic_factors B (k + 1) S hphi_ge
  have hK8 := eight_le_K_B B; have hM := M_B_ge B; have hPowS : 1 ≤ S ^ (8 + 2 * B.maxArity) := Nat.pow_pos hS1
  have hKMp : 1 ≤ K_B B ^ 2 * M_B B ^ (k + 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hK2_9 : K_B B ^ 2 = 64 * 9 ^ B.maxArity := by
    dsimp only [K_B]; rw [mul_pow, show (64 : Nat) = 8 ^ 2 from rfl]
    congr 1; rw [show (9 : Nat) = 3 ^ 2 from rfl, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  have hSexp : S ^ 2 * S ^ (8 + 2 * B.maxArity) = S ^ (10 + 2 * B.maxArity) := by
    rw [← Nat.pow_add, show 2 + (8 + 2 * B.maxArity) = 10 + 2 * B.maxArity from by omega]
  let P10 := 4 ^ (3 * B.maxArity) * S ^ (10 + 2 * B.maxArity)
  let P9 := 9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity)
  have hP9_10 := hsc.2.1; have hP10_12 := hsc.2.2.2.1; have hP10_pos := hsc.2.2.2.2
  have hp1_bd : p1Sz ≤ 4 * 10 ^ 13 * P10 := by
    have h6 : 6 * K_B B ^ 2 * M_B B ^ (k + 1) = 6 * (K_B B ^ 2 * M_B B ^ (k + 1)) := by ring
    have h40 : 40 * K_B B ^ 2 * M_B B ^ (k + 1) = 40 * (K_B B ^ 2 * M_B B ^ (k + 1)) := by ring
    have ha : leafSz + 40 * K_B B ^ 2 * M_B B ^ (k + 1) + 1 ≤ 47 * (K_B B ^ 2 * M_B B ^ (k + 1)) := by omega
    have hb : 10 ^ 10 * 4 ^ (k + 1) * (leafSz + 40 * K_B B ^ 2 * M_B B ^ (k + 1) + 1) ≤
        10 ^ 10 * S ^ 2 * (47 * (64 * 9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity))) := by
      calc _ ≤ 10 ^ 10 * S ^ 2 * (47 * (K_B B ^ 2 * M_B B ^ (k + 1))) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h4kM.1) ha
        _ = 10 ^ 10 * S ^ 2 * (47 * (64 * 9 ^ B.maxArity * M_B B ^ (k + 1))) := by rw [hK2_9]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 47 (Nat.mul_le_mul_left _ h4kM.2))
    have hc2 : 10 ^ 10 * S ^ 2 * (47 * (64 * 9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity))) ≤ 4 * 10 ^ 13 * P10 := by
      calc _ = 3008 * 10 ^ 10 * (9 ^ B.maxArity * S ^ (10 + 2 * B.maxArity)) := by rw [← hSexp]; ring
        _ ≤ 4 * 10 ^ 13 * P10 := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_right _ hsc.1)
    omega
  have hu_bd : uSz ≤ 10 ^ 12 * P10 := by
    have h43 : 4 ^ B.maxArity * 3 ^ B.maxArity ≤ 4 ^ (2 * B.maxArity) := by
      have := Nat.mul_le_mul_left (4 ^ B.maxArity) (Nat.pow_le_pow_left (by omega : 3 ≤ 4) B.maxArity)
      rwa [← Nat.pow_add, show B.maxArity + B.maxArity = 2 * B.maxArity from by ring] at this
    have hAP : 1 ≤ 3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) := Nat.mul_pos (Nat.pow_pos (by omega)) hPowS
    have : 40 * 3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) = 40 * (3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity)) := by ring
    have hsum : argISz + maxFullSz + 1 ≤ 81 * (3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity)) := by omega
    have hu1 : uSz ≤ 81 * 10 ^ 9 * (4 ^ (2 * B.maxArity) * S ^ (8 + 2 * B.maxArity)) := by
      have h1 := Nat.le_trans hu_sz (Nat.mul_le_mul_left (10 ^ 9 * 4 ^ B.maxArity) hsum)
      have heq : 10 ^ 9 * 4 ^ B.maxArity * (81 * (3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity))) =
          81 * 10 ^ 9 * (4 ^ B.maxArity * 3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity)) := by ring
      rw [heq] at h1; exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h43))
    have h410 : 4 ^ (2 * B.maxArity) * S ^ (8 + 2 * B.maxArity) ≤ P10 := hsc.2.2.1; nlinarith
  have h39 : 3 ^ B.maxArity ≤ 9 ^ B.maxArity := Nat.pow_le_pow_left (by omega) _
  have hphi_bd : phiSz ≤ 40 * P10 := by
    refine Nat.le_trans hphi_sz (Nat.le_trans ?_ (Nat.mul_le_mul_left 40 hP9_10))
    calc 40 * 3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity)
        = 40 * (3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity)) := by ring
      _ ≤ 40 * P9 := Nat.mul_le_mul_left 40 (Nat.mul_le_mul_right _ h39)
  have hconn_bd : connSz ≤ 400 * P10 := by
    have : 400 * 9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) = 400 * P9 := by dsimp only [P9]; ring
    exact Nat.le_trans hconn (this ▸ Nat.mul_le_mul_left 400 hP9_10)
  have hpair_bd : pairSz ≤ 900 * P10 := by
    have : 900 * 9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) = 900 * P9 := by dsimp only [P9]; ring
    exact Nat.le_trans hpair (this ▸ Nat.mul_le_mul_left 900 hP9_10)
  dsimp only [dyadicAppBound]
  calc _ ≤ 10 ^ 14 * P10 := by omega
    _ ≤ 10 ^ 14 * (4 ^ (3 * B.maxArity) * S ^ (12 + 2 * B.maxArity)) := Nat.mul_le_mul_left _ hP10_12
    _ = _ := by ring

/-- One-step `BDAGProof` equivalence between `dyadicToBForm (.app c args)` and `connBForm`. -/
def dagDyadicToBForm_app_aux (B : ConnectiveSig) (c : Fin B.numConns)
    (args : Fin (B.arity c) → BasisForm B) :
    { p : BDAGProof ((dyadicToBForm (BasisForm.app c args)).iff
        (connBForm B c (fun j => dyadicToBForm (args j)))) //
      p.dagSize ≤ dyadicAppBound B (BasisForm.app c args).formSize } := by
  let φ := BasisForm.app c args; let S := φ.formSize
  have hS1 : 1 ≤ S := φ.formSize_pos; have hPowS : 1 ≤ S ^ (8 + 2 * B.maxArity) := Nat.pow_pos hS1
  have hsc := dyadic_scale_mono B S hS1
  have hfs : S = 1 + finSum (B.arity c) (fun q => (args q).formSize) := by
    simp [S, φ, BasisForm.formSize_app, finSum_eq_sum_map]
  have hargS : ∀ j, (args j).formSize ≤ S := fun j => by
    have := le_finSum (B.arity c) (fun q => (args q).formSize) j; omega
  have hargB : ∀ j, (dyadicToBForm (args j)).bSize ≤ 40 * 3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) := fun j =>
    Nat.le_trans (dyadicToBForm_bounds (args j)).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hargS j) _))
  have hcb_full := bSize_connBForm_poly B c (fun j => dyadicToBForm (args j)) S hS1 hargB
  cases hp : pickHeavyChild (basisRank φ) args with
  | none =>
      refine ⟨dagProofCast (by rw [dyadicToBForm_app_of_none c args hp]) (dagIffRefl _), ?_⟩
      rw [dagProofCast_size]; have hrefl := dagIffRefl_size (connBForm B c (fun j => dyadicToBForm (args j)))
      have h9p : 1 ≤ 9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) := Nat.mul_pos (Nat.pow_pos (by omega)) hPowS
      have hcb' : (connBForm B c fun j => dyadicToBForm (args j)).bSize ≤
          400 * (9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity)) := by simpa [Nat.mul_assoc] using hcb_full
      have h1 : (dagIffRefl (connBForm B c fun j => dyadicToBForm (args j))).dagSize ≤
          30000 * (9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity)) := by omega
      have h2 := Nat.mul_le_mul (by norm_num : 30000 ≤ 10 ^ 14) (Nat.le_trans hsc.2.1 hsc.2.2.2.1)
      dsimp only [dyadicAppBound]; rw [Nat.mul_assoc]; exact Nat.le_trans h1 h2
  | some i =>
      cases hk : basisRank φ with
      | zero =>
          exfalso; have hlt : S < 2 := by simpa [S, hk] using formSize_lt_two_pow_basisRank_succ φ
          have hhi := (args i).formSize_pos; have hf := le_finSum (B.arity c) (fun q => (args q).formSize) i; omega
      | succ k =>
          have hp' : pickHeavyChild (k + 1) args = some i := hk ▸ hp
          have hphi_ge : 2 ^ (k + 1) ≤ S := by simpa [S, hk] using two_pow_basisRank_le φ
          have hphi_lt : S < 2 ^ (k + 2) := by simpa [S, hk] using formSize_lt_two_pow_basisRank_succ φ
          have hi_ge : 2 ^ (k + 1) ≤ (args i).formSize := pickHeavyChild_some (k + 1) args i hp'
          have hi_lt_phi : (args i).formSize < S := by
            have := le_finSum (B.arity c) (fun q => (args q).formSize) i; omega
          have hi_rank : basisRank (args i) = k + 1 := by
            refine Nat.le_antisymm (basisRank_le_of_lt_pow (Nat.lt_trans hi_lt_phi hphi_lt)) ?_
            by_contra hlt
            have h1 := formSize_lt_two_pow_basisRank_succ (args i)
            have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : basisRank (args i) + 1 ≤ k + 1); omega
          let dec' := heavyDecompB (k + 1) (args i)
          let ps' := dec'.1.map fun x => (x.1, x.2.1, x.2.2.toPair (dyadicToBFormAux k))
          let e : Nat × Nat × BForm × BForm :=
            (S, (args i).formSize, HeavyStepB.toPair (dyadicToBFormAux k) ⟨c, i, args⟩)
          let leaf := balBottomB (dyadicToBFormAux k) dec'.2
          have hdec_unfold : heavyDecompB (k + 1) φ = ((S, (args i).formSize, ⟨c, i, args⟩) :: dec'.1, dec'.2) := by
            conv_lhs => unfold heavyDecompB
            cases hbv : basisView φ with
            | var v h => exfalso; have := congrArg Subtype.val h; simp [φ, BasisForm.var, BasisForm.app] at this
            | app c' args' heq => obtain ⟨rfl, hargs'⟩ := basisView_app_inj heq; dsimp only; rw [eq_of_heq hargs', hp']
          have hb_phi := heavyDecompB_mapped_bounds k φ hphi_lt
          have hb_i := heavyDecompB_mapped_bounds k (args i) (Nat.lt_trans hi_lt_phi hphi_lt)
          have heq_ps : (heavyDecompB (k + 1) φ).1.map
              (fun x => (x.1, x.2.1, x.2.2.toPair (dyadicToBFormAux k))) = e :: ps' := by rw [hdec_unfold]; rfl
          dsimp only at hb_phi; rw [heq_ps] at hb_phi
          have hdy_phi : dyadicToBForm φ = optApply (balChain (k + 1) (2 ^ (k + 1)) (e :: ps')) leaf := by
            dsimp only [dyadicToBForm]; rw [hk]; dsimp only [dyadicToBFormAux]
            rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hdec_unfold]; rfl
          have hdy_i : dyadicToBForm (args i) = optApply (balChain (k + 1) (2 ^ (k + 1)) ps') leaf := by
            dsimp only [dyadicToBForm]; rw [hi_rank]; dsimp only [dyadicToBFormAux]
            exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
          have hps' : ∀ y ∈ ps', 2 ^ (k + 1) ≤ y.2.1 ∧ y.2.1 < y.1 ∧ y.1 ≤ e.2.1 := fun y hy => hb_i.1 y hy
          have hphi_rng : ∀ z ∈ e :: ps', z.1 < 2 ^ (k + 1) + 2 ^ (k + 1) := fun z hz => by
            have := (hb_phi.1 z hz).2.2; rw [Nat.pow_succ] at hphi_lt; omega
          let hbal_p := dagBalChainCons_B (k + 1) (2 ^ (k + 1)) e ps' hi_ge hi_lt_phi
            (by dsimp only [e]; rw [Nat.pow_succ] at hphi_lt; omega) hps' leaf
          have hbal_sz := dagBalChainCons_B_size B (k + 1) (2 ^ (k + 1)) e ps' hi_ge hi_lt_phi
            (by dsimp only [e]; rw [Nat.pow_succ] at hphi_lt; omega) hps' hphi_rng hb_phi.2.1 leaf
          let fullArgs : Fin (B.arity c) → BForm := fun j => dyadicToBForm (args j)
          have hch_eq : ∀ j : Fin (B.arity c), j ≠ i → dyadicToBFormAux k (args j) = fullArgs j := fun j hj => by
            have := le_finSum_other (fun q => (args q).formSize) hj; rw [Nat.pow_succ] at hphi_lt
            exact dyadicToBFormAux_lt_drop (by omega)
          have hupd_eq : ∀ v : BForm, updateFin (fun j => if j = i then .bot else dyadicToBFormAux k (args j)) i v =
              updateFin fullArgs i v := fun v => funext fun j => by
            dsimp only [updateFin]; split_ifs with hj <;> [rfl; exact hch_eq j hj]
          have hupd_id : updateFin fullArgs i (dyadicToBForm (args i)) = fullArgs :=
            funext fun j => by dsimp only [updateFin]; split_ifs with hj <;> [rw [hj]; rfl]
          have hpair_eq : pairApply e.2.2 (dyadicToBForm (args i)) =
              iteForm (dyadicToBForm (args i)) (tableToBForm (B.arity c) (B.sem c) (updateFin fullArgs i .top))
                (tableToBForm (B.arity c) (B.sem c) (updateFin fullArgs i .bot)) := by
            dsimp only [pairApply, e, HeavyStepB.toPair, connBForm]; rw [hupd_eq .top, hupd_eq .bot]
          let p1 : BDAGProof ((dyadicToBForm φ).iff (pairApply e.2.2 (dyadicToBForm (args i)))) :=
            dagProofCast (by rw [hdy_phi, hdy_i]) hbal_p
          let p2 : BDAGProof ((pairApply e.2.2 (dyadicToBForm (args i))).iff (connBForm B c fullArgs)) :=
            dagProofCast (by dsimp only [connBForm]; rw [hpair_eq, hupd_id])
              (dagIffSymm (dagTableUpdateIte (B.arity c) (B.sem c) fullArgs i (dyadicToBForm (args i))))
          let p12 := dagIffTrans p1 p2; refine ⟨p12, ?_⟩
          have htr := dagIffTrans_size p1 p2
          have h1s : p1.dagSize ≤ 10 ^ 10 * 4 ^ (k + 1) * (leaf.bSize + 40 * K_B B ^ 2 * M_B B ^ (k + 1) + 1) := by
            simpa [p1, hbal_p, dagProofCast_size] using hbal_sz
          have hleaf_b : leaf.bSize ≤ 6 * K_B B ^ 2 * M_B B ^ (k + 1) := by
            dsimp only [leaf, dec'] at *; rw [Nat.pow_succ _ k]
            exact Nat.le_trans hb_i.2.2
              (Nat.le_mul_of_pos_right _ (by have := M_B_ge B; omega : 0 < M_B B) |>.trans_eq (by ring))
          have h2s_a := dagIffSymm_size (dagTableUpdateIte (B.arity c) (B.sem c) fullArgs i (dyadicToBForm (args i)))
          have h2s_b := dagTableUpdateIte_size (B.arity c) (B.sem c) fullArgs i (dyadicToBForm (args i))
          have hu_sz : (dagTableUpdateIte (B.arity c) (B.sem c) fullArgs i (dyadicToBForm (args i))).dagSize ≤
              10 ^ 9 * 4 ^ B.maxArity * ((dyadicToBForm (args i)).bSize +
                finMax (B.arity c) (fun j => (fullArgs j).bSize) + 1) :=
            Nat.le_trans h2s_b (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left tableUpdateIteConst
                (Nat.pow_le_pow_right (by omega : 1 ≤ 4) (B.arity_le_maxArity c))))
          have hp2_sz : p2.dagSize ≤
              (dagTableUpdateIte (B.arity c) (B.sem c) fullArgs i (dyadicToBForm (args i))).dagSize +
              160 * ((pairApply e.2.2 (dyadicToBForm (args i))).bSize + (connBForm B c fullArgs).bSize) + 260 := by
            dsimp only [p2]; rw [dagProofCast_size]
            have hb1 : (tableToBForm (B.arity c) (B.sem c) (updateFin fullArgs i (dyadicToBForm (args i)))).bSize =
                (connBForm B c fullArgs).bSize := by dsimp only [connBForm]; rw [hupd_id]
            have hb2 : (iteForm (dyadicToBForm (args i))
                (tableToBForm (B.arity c) (B.sem c) (updateFin fullArgs i .top))
                (tableToBForm (B.arity c) (B.sem c) (updateFin fullArgs i .bot))).bSize =
                (pairApply e.2.2 (dyadicToBForm (args i))).bSize := by rw [← hpair_eq]
            omega
          have hupd_sz : ∀ v : BForm, v.bSize ≤ 1 →
              (tableToBForm (B.arity c) (B.sem c) (updateFin fullArgs i v)).bSize ≤
              400 * (9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity)) := fun v hv => by
            rw [← Nat.mul_assoc]; refine bSize_connBForm_poly B c _ S hS1 fun j => ?_
            dsimp only [updateFin]; split_ifs
            · have hp1 : 1 ≤ 3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) := Nat.mul_pos (Nat.pow_pos (by omega)) hPowS
              have h40 : 40 * (3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity)) =
                40 * 3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) := by ring
              omega
            · exact hargB j
          have hTsz := hupd_sz .top (by decide); have hFsz := hupd_sz .bot (by decide)
          have h9pS : 1 ≤ 9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) := Nat.mul_pos (Nat.pow_pos (by omega)) hPowS
          have hdi : (dyadicToBForm (args i)).bSize ≤ 40 * (9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity)) := by
            have := hargB i
            have := Nat.mul_le_mul_left 40
              (Nat.mul_le_mul_right (S ^ (8 + 2 * B.maxArity)) (Nat.pow_le_pow_left (by omega : 3 ≤ 9) B.maxArity))
            rw [← Nat.mul_assoc] at this; omega
          have hpsz : (pairApply e.2.2 (dyadicToBForm (args i))).bSize ≤
              900 * 9 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) := by rw [Nat.mul_assoc, hpair_eq, bSize_iteForm]; omega
          exact Nat.le_trans htr (dagDyadic_some_size_arith B k S p1.dagSize p2.dagSize leaf.bSize
            (dyadicToBForm φ).bSize (pairApply e.2.2 (dyadicToBForm (args i))).bSize (connBForm B c fullArgs).bSize
            (dyadicToBForm (args i)).bSize (finMax (B.arity c) (fun j => (fullArgs j).bSize))
            (dagTableUpdateIte (B.arity c) (B.sem c) fullArgs i (dyadicToBForm (args i))).dagSize
            hS1 hphi_ge h1s hleaf_b hp2_sz hu_sz (dyadicToBForm_bounds φ).2 (hargB i)
            (finMax_le_of_forall _ _ _ hargB) hcb_full hpsz)

/-- Soundness of `dyadicToBForm`: preserves arbitrary Boolean valuation `ρ` over any basis `B`. -/
theorem bEval_dyadicToBForm {B : ConnectiveSig} (ρ : Nat → Bool) (φ : BasisForm B) :
    (dyadicToBForm φ).bEval ρ = φ.eval ρ := by
  cases hbv : basisView φ with
  | var v heq => rw [heq]; rfl
  | app c args heq =>
      have hsnd := dagFrege_sound (dagDyadicToBForm_app_aux B c args).1 ρ
      have heq_ev : (dyadicToBForm (BasisForm.app c args)).bEval ρ =
          (connBForm B c (fun j => dyadicToBForm (args j))).bEval ρ := by
        simp only [BForm.iff, BForm.bEval] at hsnd
        cases ha : (dyadicToBForm (BasisForm.app c args)).bEval ρ <;>
          cases hb : (connBForm B c (fun j => dyadicToBForm (args j))).bEval ρ <;> simp_all
      rw [heq, heq_ev, connBForm, bEval_tableToBForm]
      simp only [BasisForm.eval_app]
      congr 1; funext j; exact bEval_dyadicToBForm ρ (args j)
termination_by φ.formSize
decreasing_by
  have hf := le_finSum (B.arity c) (fun q => (args q).formSize) j
  have hfs : φ.formSize = 1 + finSum (B.arity c) (fun q => (args q).formSize) := by
    rw [heq, BasisForm.formSize_app, finSum_eq_sum_map]
  omega

/-- Substitution distributes homomorphically across `tableToBForm`. -/
theorem tableToBForm_bSubst (τ : Nat → BForm) :
    ∀ (m : Nat) (tt : (Fin m → Bool) → Bool) (xs : Fin m → BForm),
      bSubst τ (tableToBForm m tt xs) = tableToBForm m tt (fun j => bSubst τ (xs j))
  | 0, tt, _ => by dsimp only [tableToBForm]; split_ifs <;> rfl
  | m + 1, tt, xs => by
      dsimp only [tableToBForm, iteForm, bSubst]
      rw [tableToBForm_bSubst τ m _ (fun j => xs j.succ), tableToBForm_bSubst τ m _ (fun j => xs j.succ)]

/-- Polynomial-in-weight bound (exponential only in fixed rule/template size `s` and `B.maxArity`)
for the substitution homomorphism of `dyadicToBForm`. -/
def substHomBound (B : ConnectiveSig) (s W : Nat) : Nat :=
  (10 ^ 10 * 4 ^ B.maxArity) ^ s *
    (10 ^ 18 * 4 ^ (4 * B.maxArity) * (s * W) ^ (13 + 2 * B.maxArity))

private theorem substHom_step_arith (B : ConnectiveSig) (S W : Nat) (hS : 1 ≤ S) (hW : 1 ≤ W)
    {pA_sz pC_nonIH pC_ih pB_sz b1 b2 b3 b4 : Nat}
    (hpA : pA_sz ≤ 10 ^ 14 * 4 ^ (3 * B.maxArity) * (S * W) ^ (12 + 2 * B.maxArity))
    (hpC : pC_nonIH ≤ 2 * 10 ^ 11 * 4 ^ (3 * B.maxArity) * (S * W) ^ (8 + 2 * B.maxArity))
    (hih : 100 * pC_ih ≤ substHomBound B S W)
    (hpB : pB_sz ≤ 50 * 10 ^ 14 * 4 ^ (4 * B.maxArity) * (S * W) ^ (12 + 2 * B.maxArity))
    (hb : b1 + b2 + b3 + b4 ≤ 16000 * 4 ^ (3 * B.maxArity) * (S * W) ^ (8 + 2 * B.maxArity)) :
    pA_sz + (pC_nonIH + pC_ih) + 5100 * (b1 + b2 + b3) + 8100 +
        pB_sz + 5100 * (b1 + b3 + b4) + 8100 ≤ substHomBound B S W := by
  let P8 := (S * W) ^ (8 + 2 * B.maxArity); let P12 := (S * W) ^ (12 + 2 * B.maxArity)
  let F3 := 4 ^ (3 * B.maxArity); let F4 := 4 ^ (4 * B.maxArity)
  have hSW : 1 ≤ S * W := Nat.mul_pos hS hW
  have hP8 : 1 ≤ P8 := Nat.pow_pos hSW; have hP12 : 1 ≤ P12 := Nat.pow_pos hSW
  have hF3 : 1 ≤ F3 := Nat.pow_pos (by omega); have hF4 : 1 ≤ F4 := Nat.pow_pos (by omega)
  have hP8_12 : P8 ≤ P12 := Nat.pow_le_pow_right hSW (by omega)
  have hF3_4 : F3 ≤ F4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hP12_13 : P12 ≤ (S * W) ^ (13 + 2 * B.maxArity) := Nat.pow_le_pow_right hSW (by omega)
  have hF3P8 : F3 * P8 ≤ F4 * P12 := Nat.mul_le_mul hF3_4 hP8_12
  have hF3P12 : F3 * P12 ≤ F4 * P12 := Nat.mul_le_mul_right P12 hF3_4
  have h100 : pA_sz + pC_nonIH + pB_sz + 5100 * (b1 + b2 + b3) + 5100 * (b1 + b3 + b4) + 16200 ≤
      10 ^ 16 * (F4 * P12) := by
    have h1 : pA_sz ≤ 10 ^ 14 * (F4 * P12) := by
      dsimp only [F4, P12]; rw [Nat.mul_assoc] at hpA; exact Nat.le_trans hpA (Nat.mul_le_mul_left _ hF3P12)
    have h2 : pC_nonIH ≤ 2 * 10 ^ 11 * (F4 * P12) := by
      dsimp only [F4, P12]; rw [Nat.mul_assoc] at hpC; exact Nat.le_trans hpC (Nat.mul_le_mul_left _ hF3P8)
    have h3 : pB_sz ≤ 50 * 10 ^ 14 * (F4 * P12) := by
      dsimp only [F4, P12]; rw [Nat.mul_assoc] at hpB; exact hpB
    have hb' : b1 + b2 + b3 + b4 ≤ 16000 * (F4 * P12) := by
      dsimp only [F4, P12]; rw [Nat.mul_assoc] at hb; exact Nat.le_trans hb (Nat.mul_le_mul_left _ hF3P8)
    have hFP : 1 ≤ F4 * P12 := Nat.mul_pos hF4 hP12; omega
  have hBase : 1 ≤ (10 ^ 10 * 4 ^ B.maxArity) ^ S := Nat.pow_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  have hSub : 10 ^ 18 * (F4 * P12) ≤ substHomBound B S W := by
    dsimp only [substHomBound]
    calc 10 ^ 18 * (F4 * P12)
        ≤ 1 * (10 ^ 18 * (F4 * P12)) := by omega
      _ ≤ (10 ^ 10 * 4 ^ B.maxArity) ^ S * (10 ^ 18 * 4 ^ (4 * B.maxArity) * P12) :=
          Nat.mul_le_mul hBase (by dsimp only [F4]; rw [Nat.mul_assoc])
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP12_13)
  omega

private theorem mul_pow_arith_4x3 (m : Nat) : 4 ^ (3 * m) * 3 ^ m ≤ 4 ^ (4 * m) := by
  have h : (4 ^ 3 * 3) ^ m ≤ (4 ^ 4) ^ m := Nat.pow_le_pow_left (by decide) m
  simpa only [Nat.mul_pow, ← Nat.pow_mul] using h

private theorem mul_pow_arith_9x3 (m : Nat) : 3 ^ m * 9 ^ m ≤ 4 ^ (3 * m) := by
  have h : (3 * 9) ^ m ≤ (4 ^ 3) ^ m := Nat.pow_le_pow_left (by decide) m
  simpa only [Nat.mul_pow, ← Nat.pow_mul] using h

/-- Simplification of `dyadicToBForm` on variables. -/
theorem dyadicToBForm_var {B : ConnectiveSig} (v : Nat) :
    (dyadicToBForm (.var v : BasisForm B)) = .var v := by
  have hr : basisRank (.var v : BasisForm B) = 0 := by simp [basisRank, BasisForm.formSize_var]; decide
  dsimp only [dyadicToBForm]; rw [hr]; rfl

/-- Constructive `BDAGProof` of substitution homomorphism:
`dyadicToBForm (φ.subst σ) ↔ bSubst (fun v => dyadicToBForm (σ v)) (dyadicToBForm φ)`
of polynomial size in the maximum substitution image weight `W` (and fixed-template bound in `φ`). -/
def dagDyadicToBForm_subst_hom (B : ConnectiveSig) (σ : Nat → BasisForm B) (W : Nat)
    (hW : 1 ≤ W) (hσ : ∀ v, (σ v).formSize ≤ W) (φ : BasisForm B) :
    { p : BDAGProof ((dyadicToBForm (φ.subst σ)).iff
        (bSubst (fun v => dyadicToBForm (σ v)) (dyadicToBForm φ))) //
      p.dagSize ≤ substHomBound B φ.formSize W } := by
  let τ : Nat → BForm := fun v => dyadicToBForm (σ v)
  have hτ : ∀ v, (τ v).bSize ≤ 40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity) := fun v =>
    Nat.le_trans (dyadicToBForm_bounds (σ v)).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hσ v) _))
  cases hbv : basisView φ with
  | var v heq =>
      refine ⟨dagProofCast (by rw [heq, BasisForm.subst_var_at, dyadicToBForm_var]; rfl) (dagIffRefl (τ v)), ?_⟩
      rw [dagProofCast_size]; have hr := dagIffRefl_size (τ v); have hv := hτ v
      have h34 : 3 ^ B.maxArity ≤ 4 ^ (4 * B.maxArity) :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
      have hWpow : W ^ (8 + 2 * B.maxArity) ≤ (φ.formSize * W) ^ (13 + 2 * B.maxArity) := by
        rw [heq, BasisForm.formSize_var, Nat.one_mul]; exact Nat.pow_le_pow_right hW (by omega)
      have h1 := Nat.le_trans hr (by
        have : 1 ≤ 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity) :=
          Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hW)
        have h' : (τ v).bSize ≤ 40 * (3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity)) := by
          simpa only [Nat.mul_assoc] using hv
        omega : _ ≤ 3000 * (3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity)))
      have h2 := Nat.mul_le_mul (by norm_num : 3000 ≤ 10 ^ 18) (Nat.mul_le_mul h34 hWpow)
      have hB : 1 ≤ (10 ^ 10 * 4 ^ B.maxArity) ^ φ.formSize :=
        Nat.pow_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      dsimp only [substHomBound]; rw [Nat.mul_assoc]; exact Nat.le_trans h1 (Nat.le_trans h2
        (Nat.le_mul_of_pos_left _ hB |>.trans_eq (by ring)))
  | app c args heq =>
      let S := φ.formSize; have hS1 : 1 ≤ S := φ.formSize_pos
      have hfs : S = 1 + finSum (B.arity c) (fun q => (args q).formSize) := by
        simp [S, heq, BasisForm.formSize_app, finSum_eq_sum_map]
      have harg_le : ∀ j, (args j).formSize ≤ S - 1 := fun j => by
        have := le_finSum (B.arity c) (fun q => (args q).formSize) j; omega
      let σargs := fun j => (args j).subst σ
      let lhs := fun j => dyadicToBForm (σargs j)
      let rhs := fun j => bSubst τ (dyadicToBForm (args j))
      let pA := dagDyadicToBForm_app_aux B c σargs
      let ih := fun j => dagDyadicToBForm_subst_hom B σ W hW hσ (args j)
      let pC := dagCongTable (B.arity c) (B.sem c) lhs rhs (fun j => (ih j).1)
      let q0 := dagDyadicToBForm_app_aux B c args
      let pB := dagIffSymm (bDagProofSubst τ q0.1)
      have heqA : (dyadicToBForm (BasisForm.app c σargs)).iff (connBForm B c lhs) =
          (dyadicToBForm (φ.subst σ)).iff (tableToBForm (B.arity c) (B.sem c) lhs) := by
        rw [heq, BasisForm.subst_app]; rfl
      have heqB : (bSubst τ (connBForm B c fun j => dyadicToBForm (args j))).iff
            (bSubst τ (dyadicToBForm (BasisForm.app c args))) =
          (tableToBForm (B.arity c) (B.sem c) rhs).iff (bSubst τ (dyadicToBForm φ)) := by
        dsimp only [connBForm, rhs]; rw [tableToBForm_bSubst, heq]
      let p1 := dagIffTrans (dagProofCast heqA pA.1) pC
      let p12 := dagIffTrans p1 (dagProofCast heqB pB)
      refine ⟨p12, ?_⟩
      let M := 40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity)
      let P8 := (S * W) ^ (8 + 2 * B.maxArity); let P12 := (S * W) ^ (12 + 2 * B.maxArity)
      have hSW : 1 ≤ S * W := Nat.mul_pos hS1 hW; have hP8 : 1 ≤ P8 := Nat.pow_pos hSW
      have hSubS : (φ.subst σ).formSize ≤ S * W :=
        BasisForm.formSize_subst_le σ φ W hW (fun v _ => hσ v)
      have hSubArg : ∀ j, (σargs j).formSize ≤ S * W := fun j =>
        Nat.le_trans (BasisForm.formSize_subst_le σ (args j) W hW (fun v _ => hσ v))
          (Nat.mul_le_mul_right W (by have := harg_le j; omega))
      have hpA_sz : pA.1.dagSize ≤ 10 ^ 14 * 4 ^ (3 * B.maxArity) * P12 := by
        have hSubApp : (BasisForm.app c σargs).formSize ≤ S * W := by
          rw [← BasisForm.subst_app, ← heq]; exact hSubS
        exact Nat.le_trans pA.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSubApp _))
      have hLhs_sz : ∀ j, (lhs j).bSize ≤ 40 * 3 ^ B.maxArity * P8 := fun j =>
        Nat.le_trans (dyadicToBForm_bounds (σargs j)).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hSubArg j) _))
      have hXs_sz : ∀ j, (dyadicToBForm (args j)).bSize ≤ 40 * 3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) := fun j =>
        Nat.le_trans (dyadicToBForm_bounds (args j)).2
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := harg_le j; omega) _))
      have h9eq : 3 ^ B.maxArity * 3 ^ B.maxArity = 9 ^ B.maxArity := by rw [← Nat.mul_pow]
      have hRhs_sz : ∀ j, (rhs j).bSize ≤ 1600 * 9 ^ B.maxArity * P8 := fun j => by
        refine Nat.le_trans (bSize_bSubst_le τ M hτ _) ?_
        have hmul := Nat.mul_le_mul (hXs_sz j) (le_refl M)
        have heq1 : (40 * 3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity)) * M = 1600 * 9 ^ B.maxArity * P8 := by
          dsimp only [M, P8]; rw [Nat.mul_pow, ← h9eq]; ring
        exact heq1 ▸ hmul
      have hC_ih_bnd : ∀ j, (ih j).1.dagSize ≤ if S ≤ 1 then 0 else substHomBound B (S - 1) W := fun j => by
        split_ifs with hs1
        · have := harg_le j; have := (args j).formSize_pos; omega
        · exact Nat.le_trans (ih j).2 (by
            have h1 : (args j).formSize ≤ S - 1 := harg_le j
            dsimp only [substHomBound]
            exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) h1)
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right W h1) _)))
      let ih_bnd := if S ≤ 1 then 0 else substHomBound B (S - 1) W
      have hfm : finMax (B.arity c) (fun j => (lhs j).bSize + (rhs j).bSize + (ih j).1.dagSize) ≤
          40 * 3 ^ B.maxArity * P8 + 1600 * 9 ^ B.maxArity * P8 + ih_bnd :=
        finMax_le_of_forall _ _ _ fun j => by
          have := hLhs_sz j; have := hRhs_sz j; have := hC_ih_bnd j; omega
      have h4m : 4 ^ B.arity c ≤ 4 ^ B.maxArity := Nat.pow_le_pow_right (by omega) (B.arity_le_maxArity c)
      have hpC_raw := dagCongTable_size (B.arity c) (B.sem c) lhs rhs (fun j => (ih j).1)
      have h39' : 3 ^ B.maxArity ≤ 9 ^ B.maxArity := Nat.pow_le_pow_left (by omega) _
      have hpC_split : pC.dagSize ≤ 2 * 10 ^ 11 * 4 ^ (3 * B.maxArity) * P8 + 10 ^ 8 * 4 ^ B.maxArity * ih_bnd := by
        have h9_16 : 9 ^ B.maxArity ≤ 4 ^ (2 * B.maxArity) := by
          rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) B.maxArity
        have hpC1 : 10 ^ 8 * 4 ^ B.maxArity * (1 + 40 * 3 ^ B.maxArity * P8 + 1600 * 9 ^ B.maxArity * P8) ≤
            2 * 10 ^ 11 * 4 ^ (3 * B.maxArity) * P8 := by
          have hA : 1 + 40 * 3 ^ B.maxArity * P8 + 1600 * 9 ^ B.maxArity * P8 ≤
              2000 * (4 ^ (2 * B.maxArity) * P8) := by
            have h1' : 40 * 3 ^ B.maxArity * P8 ≤ 40 * (4 ^ (2 * B.maxArity) * P8) := by
              rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 40 (Nat.mul_le_mul_right P8 (Nat.le_trans h39' h9_16))
            have h2' : 1600 * 9 ^ B.maxArity * P8 ≤ 1600 * (4 ^ (2 * B.maxArity) * P8) := by
              rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 1600 (Nat.mul_le_mul_right P8 h9_16)
            have h1p : 1 ≤ 4 ^ (2 * B.maxArity) * P8 := Nat.mul_pos (Nat.pow_pos (by omega)) hP8; omega
          calc 10 ^ 8 * 4 ^ B.maxArity * (1 + 40 * 3 ^ B.maxArity * P8 + 1600 * 9 ^ B.maxArity * P8)
              ≤ 10 ^ 8 * 4 ^ B.maxArity * (2000 * (4 ^ (2 * B.maxArity) * P8)) := Nat.mul_le_mul_left _ hA
            _ = 2 * 10 ^ 11 * (4 ^ B.maxArity * 4 ^ (2 * B.maxArity)) * P8 := by ring
            _ = 2 * 10 ^ 11 * 4 ^ (3 * B.maxArity) * P8 := by
                rw [← Nat.pow_add, show B.maxArity + 2 * B.maxArity = 3 * B.maxArity by omega]
        have hmul_max : 10 ^ 8 * 4 ^ B.arity c *
              (1 + finMax (B.arity c) (fun j => (lhs j).bSize + (rhs j).bSize + (ih j).1.dagSize)) ≤
            10 ^ 8 * 4 ^ B.maxArity * (1 + 40 * 3 ^ B.maxArity * P8 + 1600 * 9 ^ B.maxArity * P8 + ih_bnd) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h4m) (by omega)
        have := Nat.le_trans hpC_raw hmul_max
        rw [Nat.mul_add] at this; exact Nat.le_trans this (Nat.add_le_add_right hpC1 _)
      have hih_100 : 100 * (10 ^ 8 * 4 ^ B.maxArity * ih_bnd) ≤ substHomBound B S W := by
        dsimp only [ih_bnd]; split_ifs with hs1
        · simp
        · dsimp only [substHomBound]
          have hSp : S = (S - 1) + 1 := by omega
          have hMul : 100 * (10 ^ 8 * 4 ^ B.maxArity * (10 ^ 10 * 4 ^ B.maxArity) ^ (S - 1)) ≤
              (10 ^ 10 * 4 ^ B.maxArity) ^ S := by
            rw [hSp, Nat.pow_succ]; calc
              100 * (10 ^ 8 * 4 ^ B.maxArity * (10 ^ 10 * 4 ^ B.maxArity) ^ (S - 1))
                = (10 ^ 10 * 4 ^ B.maxArity) ^ (S - 1) * (10 ^ 10 * 4 ^ B.maxArity) := by ring
              _ ≤ _ := le_refl _
          have hWle : ((S - 1) * W) ^ (13 + 2 * B.maxArity) ≤ (S * W) ^ (13 + 2 * B.maxArity) :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_right W (by omega)) _
          calc 100 * (10 ^ 8 * 4 ^ B.maxArity * ((10 ^ 10 * 4 ^ B.maxArity) ^ (S - 1) *
                  (10 ^ 18 * 4 ^ (4 * B.maxArity) * ((S - 1) * W) ^ (13 + 2 * B.maxArity))))
              = (100 * (10 ^ 8 * 4 ^ B.maxArity * (10 ^ 10 * 4 ^ B.maxArity) ^ (S - 1))) *
                  (10 ^ 18 * 4 ^ (4 * B.maxArity) * ((S - 1) * W) ^ (13 + 2 * B.maxArity)) := by ring
            _ ≤ (10 ^ 10 * 4 ^ B.maxArity) ^ S *
                  (10 ^ 18 * 4 ^ (4 * B.maxArity) * (S * W) ^ (13 + 2 * B.maxArity)) :=
                Nat.mul_le_mul hMul (Nat.mul_le_mul_left _ hWle)
      have hb_dy_sub : (dyadicToBForm (φ.subst σ)).bSize ≤ 40 * 3 ^ B.maxArity * P8 :=
        Nat.le_trans (dyadicToBForm_bounds (φ.subst σ)).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSubS _))
      have hb_conn_lhs : (connBForm B c lhs).bSize ≤ 400 * 9 ^ B.maxArity * P8 :=
        bSize_connBForm_poly B c lhs (S * W) hSW hLhs_sz
      have hb_conn_rhs : (connBForm B c rhs).bSize ≤ 13000 * 4 ^ (3 * B.maxArity) * P8 := by
        have h1 := bSize_tableToBForm_le (B.arity c) (B.sem c) rhs
        have h3a : 3 ^ B.arity c ≤ 3 ^ B.maxArity := Nat.pow_le_pow_right (by omega) (B.arity_le_maxArity c)
        have hf : finMax (B.arity c) (fun j => (rhs j).bSize) ≤ 1600 * 9 ^ B.maxArity * P8 :=
          finMax_le_of_forall _ _ _ hRhs_sz
        have h9p : 1 ≤ 9 ^ B.maxArity * P8 := Nat.mul_pos (Nat.pow_pos (by omega)) hP8
        have h2 : 8 * 3 ^ B.maxArity * (1 + 1600 * 9 ^ B.maxArity * P8) ≤
            13000 * (3 ^ B.maxArity * 9 ^ B.maxArity) * P8 := by
          have hSum9 : 1 + 1600 * 9 ^ B.maxArity * P8 ≤ 1601 * (9 ^ B.maxArity * P8) := by
            rw [Nat.mul_assoc]; omega
          have hStep := Nat.mul_le_mul_left (8 * 3 ^ B.maxArity) hSum9
          have heq := (by ring :
            8 * 3 ^ B.maxArity * (1601 * (9 ^ B.maxArity * P8)) = 12808 * (3 ^ B.maxArity * 9 ^ B.maxArity) * P8)
          have h12 : 12808 * ((3 ^ B.maxArity * 9 ^ B.maxArity) * P8) ≤
              13000 * ((3 ^ B.maxArity * 9 ^ B.maxArity) * P8) := Nat.mul_le_mul_right _ (by decide)
          calc 8 * 3 ^ B.maxArity * (1 + 1600 * 9 ^ B.maxArity * P8)
              ≤ 12808 * (3 ^ B.maxArity * 9 ^ B.maxArity) * P8 := heq ▸ hStep
            _ ≤ 13000 * (3 ^ B.maxArity * 9 ^ B.maxArity) * P8 := by simpa only [Nat.mul_assoc] using h12
        exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8 h3a) (by omega))
          (Nat.le_trans h2 (Nat.mul_le_mul_right P8 (Nat.mul_le_mul_left 13000 (mul_pow_arith_9x3 B.maxArity)))))
      have hb_bsub_phi : (bSubst τ (dyadicToBForm φ)).bSize ≤ 1600 * 9 ^ B.maxArity * P8 := by
        refine Nat.le_trans (bSize_bSubst_le τ M hτ _) ?_
        have h1 := Nat.mul_le_mul (dyadicToBForm_bounds φ).2 (le_refl M)
        exact (by dsimp only [M, P8]; rw [Nat.mul_pow, ← h9eq]; ring :
            40 * 3 ^ B.maxArity * S ^ (8 + 2 * B.maxArity) * M = 1600 * 9 ^ B.maxArity * P8) ▸ h1
      have hpB_sz : pB.dagSize ≤ 50 * 10 ^ 14 * 4 ^ (4 * B.maxArity) * P12 := by
        have hs1 := dagIffSymm_size (bDagProofSubst τ q0.1)
        have hq0_S : q0.1.dagSize ≤ dyadicAppBound B S := by dsimp only [S]; rw [heq]; exact q0.2
        have hsub := Nat.le_trans (bDagProofSubst_size τ M hτ q0.1) (Nat.mul_le_mul hq0_S (le_refl M))
        have hqM : dyadicAppBound B S * M ≤ 40 * 10 ^ 14 * (4 ^ (4 * B.maxArity) * P12) := by
          dsimp only [dyadicAppBound, M, P12]
          have hWpow : W ^ (8 + 2 * B.maxArity) ≤ W ^ (12 + 2 * B.maxArity) := Nat.pow_le_pow_right hW (by omega)
          have hSWp : S ^ (12 + 2 * B.maxArity) * W ^ (8 + 2 * B.maxArity) ≤ (S * W) ^ (12 + 2 * B.maxArity) := by
            rw [Nat.mul_pow]; exact Nat.mul_le_mul_left _ hWpow
          calc 10 ^ 14 * 4 ^ (3 * B.maxArity) * S ^ (12 + 2 * B.maxArity) *
                  (40 * 3 ^ B.maxArity * W ^ (8 + 2 * B.maxArity))
              = 40 * 10 ^ 14 * ((4 ^ (3 * B.maxArity) * 3 ^ B.maxArity) *
                  (S ^ (12 + 2 * B.maxArity) * W ^ (8 + 2 * B.maxArity))) := by ring
            _ ≤ 40 * 10 ^ 14 * (4 ^ (4 * B.maxArity) * (S * W) ^ (12 + 2 * B.maxArity)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul (mul_pow_arith_4x3 B.maxArity) hSWp)
        have hF34 : 4 ^ (3 * B.maxArity) * P8 ≤ 4 ^ (4 * B.maxArity) * P12 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right hSW (by omega))
        have h9_16' : 9 ^ B.maxArity * P8 ≤ 4 ^ (4 * B.maxArity) * P12 := by
          have h9_4 : 9 ^ B.maxArity ≤ 4 ^ (4 * B.maxArity) := by
            refine Nat.le_trans (Nat.pow_le_pow_left (by omega : 9 ≤ 16) _) ?_
            rw [show (16 : Nat) = 4 ^ 2 by decide, ← Nat.pow_mul]
            exact Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.mul_le_mul h9_4 (Nat.pow_le_pow_right hSW (by omega))
        have hFP : 1 ≤ 4 ^ (4 * B.maxArity) * P12 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hSW)
        have hSub1 : (bSubst τ (dyadicToBForm (BasisForm.app c args))).bSize ≤
            1600 * (4 ^ (4 * B.maxArity) * P12) := by
          rw [show bSubst τ (dyadicToBForm (BasisForm.app c args)) = bSubst τ (dyadicToBForm φ) by rw [heq]]
          rw [Nat.mul_assoc] at hb_bsub_phi; exact Nat.le_trans hb_bsub_phi (Nat.mul_le_mul_left _ h9_16')
        have hSub2 : (bSubst τ (connBForm B c fun j => dyadicToBForm (args j))).bSize ≤
            13000 * (4 ^ (4 * B.maxArity) * P12) := by
          rw [show bSubst τ (connBForm B c fun j => dyadicToBForm (args j)) = connBForm B c rhs by
            dsimp only [connBForm, rhs]; rw [tableToBForm_bSubst]]
          rw [Nat.mul_assoc] at hb_conn_rhs; exact Nat.le_trans hb_conn_rhs (Nat.mul_le_mul_left _ hF34)
        have hdag_le : (bDagProofSubst τ q0.1).dagSize ≤ 40 * 10 ^ 14 * (4 ^ (4 * B.maxArity) * P12) :=
          Nat.le_trans hsub hqM
        have htot := Nat.le_trans hs1 (Nat.add_le_add (Nat.add_le_add hdag_le
          (Nat.mul_le_mul_left 160 (Nat.add_le_add hSub1 hSub2))) (le_refl 260))
        dsimp only [pB]; rw [Nat.mul_assoc]; exact Nat.le_trans htot (by omega)
      have htr1 := dagIffTrans_size (dagProofCast heqA pA.1) pC
      have htr2 := dagIffTrans_size p1 (dagProofCast heqB pB)
      rw [dagProofCast_size heqA pA.1] at htr1; rw [dagProofCast_size heqB pB] at htr2
      have h16k : (dyadicToBForm (φ.subst σ)).bSize + (connBForm B c lhs).bSize + (connBForm B c rhs).bSize +
          (bSubst τ (dyadicToBForm φ)).bSize ≤ 16000 * 4 ^ (3 * B.maxArity) * P8 := by
        have h33 : 3 ^ B.maxArity * P8 ≤ 4 ^ (3 * B.maxArity) * P8 := Nat.mul_le_mul_right P8
          (Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega)))
        have h93 : 9 ^ B.maxArity * P8 ≤ 4 ^ (3 * B.maxArity) * P8 := Nat.mul_le_mul_right P8
          (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide : 9 ≤ 4 ^ 3) B.maxArity)
        rw [Nat.mul_assoc] at hb_dy_sub hb_conn_lhs hb_conn_rhs hb_bsub_phi ⊢
        have h1 : (dyadicToBForm (φ.subst σ)).bSize ≤ 40 * (4 ^ (3 * B.maxArity) * P8) :=
          Nat.le_trans hb_dy_sub (Nat.mul_le_mul_left 40 h33)
        have h2 : (connBForm B c lhs).bSize ≤ 400 * (4 ^ (3 * B.maxArity) * P8) :=
          Nat.le_trans hb_conn_lhs (Nat.mul_le_mul_left 400 h93)
        have h4 : (bSubst τ (dyadicToBForm φ)).bSize ≤ 1600 * (4 ^ (3 * B.maxArity) * P8) :=
          Nat.le_trans hb_bsub_phi (Nat.mul_le_mul_left 1600 h93)
        have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) hb_conn_rhs) h4
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hsum
        exact Nat.le_trans hsum (Nat.mul_le_mul_right _ (by decide))
      let pC_rem := min pC.dagSize (2 * 10 ^ 11 * 4 ^ (3 * B.maxArity) * P8)
      let pC_ih := pC.dagSize - pC_rem
      have hpC_rem : pC_rem ≤ 2 * 10 ^ 11 * 4 ^ (3 * B.maxArity) * (S * W) ^ (8 + 2 * B.maxArity) :=
        Nat.min_le_right _ _
      have hpC_ih_le : 100 * pC_ih ≤ substHomBound B S W := by
        have h1 : pC_ih ≤ 10 ^ 8 * 4 ^ B.maxArity * ih_bnd := by
          dsimp only [pC_ih, pC_rem]
          rcases Nat.le_total pC.dagSize (2 * 10 ^ 11 * 4 ^ (3 * B.maxArity) * P8) with h | h
          · rw [Nat.min_eq_left h, Nat.sub_self]; exact Nat.zero_le _
          · rw [Nat.min_eq_right h]; omega
        exact Nat.le_trans (Nat.mul_le_mul_left 100 h1) hih_100
      have hpC_eq : pC.dagSize = pC_rem + pC_ih := (Nat.add_sub_of_le (Nat.min_le_left _ _)).symm
      have hsum_le : p12.dagSize ≤ pA.1.dagSize + (pC_rem + pC_ih) +
          5100 * ((dyadicToBForm (φ.subst σ)).bSize + (connBForm B c lhs).bSize +
            (connBForm B c rhs).bSize) + 8100 + pB.dagSize +
          5100 * ((dyadicToBForm (φ.subst σ)).bSize + (connBForm B c rhs).bSize +
            (bSubst τ (dyadicToBForm φ)).bSize) + 8100 := by
        calc p12.dagSize
            ≤ p1.dagSize + pB.dagSize + 5100 * ((dyadicToBForm (φ.subst σ)).bSize +
                (tableToBForm (B.arity c) (B.sem c) rhs).bSize + (bSubst τ (dyadicToBForm φ)).bSize) + 8100 := htr2
          _ ≤ (pA.1.dagSize + pC.dagSize + 5100 * ((dyadicToBForm (φ.subst σ)).bSize +
                (tableToBForm (B.arity c) (B.sem c) lhs).bSize +
                (tableToBForm (B.arity c) (B.sem c) rhs).bSize) + 8100) + pB.dagSize +
              5100 * ((dyadicToBForm (φ.subst σ)).bSize + (tableToBForm (B.arity c) (B.sem c) rhs).bSize +
                (bSubst τ (dyadicToBForm φ)).bSize) + 8100 :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right htr1 _) _) _
          _ = _ := by rw [hpC_eq]; dsimp only [connBForm]
      exact Nat.le_trans hsum_le (substHom_step_arith B S W hS1 hW hpA_sz hpC_rem hpC_ih_le hpB_sz h16k)
termination_by φ.formSize
decreasing_by
  have hf := le_finSum (B.arity c) (fun q => (args q).formSize) j
  have : φ.formSize = 1 + finSum (B.arity c) (fun q => (args q).formSize) := by
    rw [heq, BasisForm.formSize_app, finSum_eq_sum_map]
  omega


end PNP.BasisFormulaBalancing
