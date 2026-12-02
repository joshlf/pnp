/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BeckmannBussV2LIProvability

/-!
# All-`k` Second-Order `V^k` Provability of `k`-Dimensional Local Improvement (`LI_k`)

This module formalizes the arbitrary-dimension second-order `AC⁰` local-improvement hierarchy
`LIKAC0Instance k` (generalizing Beckmann & Buss's 1-dimensional `LLI` and 2-dimensional `LI`,
*ACM Trans. Comput. Logic* 15(1):2, 2014, `doi:10.1145/2559950`, and Skelley & Thapen's `k`-turn
game-induction hierarchy, *Proc. London Math. Soc.* 103(1):106–138, 2011):

1. `LIKAC0Instance k` with causal `Σ^B_0`-definable move strategies `initMove`, `stepMove`,
   `termMove` and `Σ^B_1` totality sentence `LIKAC0Instance.totalitySO`.
2. Direct all-`k` second-order provability `vk_proves_liK_exact` (`∀ k ≥ 1, V^k ⊢ LI_k`) via
   `Σ^B_k`-induction over the `k`-alternating game-winning invariant.
3. The second-order theory `V⁰ + LI_k` (`V0PlusLIKProof k`) with constructive upward containment
   `v0PlusLIK_subseteq_vk` (`∀ k ≥ 1, V⁰ + LI_k ⊆ V^k`) and standard-model soundness
   `v0PlusLIK_sound`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace PNP.BeckmannBussLocalImprovement

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.KNTSecondOrder
open PNP.SecondOrderPHHierarchy (SOFormula IsSigmaB IsPiB IsSigmaOrPiB AllSigmaOrPiB
  ViProof VFullProof satSO satSOLenCtx satSOSequent viProof_sound v1_embeds_in_v1_calc
  v0_embeds_in_vi vi_embeds_in_v_mono isSigmaB_mono isSigmaOrPiB_mono allSigmaOrPiB_mono
  isPiB_to_isSigmaB_succ isSigmaB_to_isPiB_succ
  viStruct viStructL viStructR viCut1 viV0Ext viRewriteR viRewriteL v0Ext_freshen_iff
  v0Ext_substStr_extCong)

/-! ## Section 2: All-`k` Second-Order `LIKAC0Instance k`, `V^k ⊢ LI_k`, & `V⁰ + LI_k ⊆ V^k` -/

/-- Apply `substStr (r + 1) (moves ⟨r, _⟩)` in ascending coordinate order `r = 0, ..., m - 1`
for coordinates matching `decide (r % 2 = 0) = evenOnly`. -/
def substMovesParityAux {k : Nat} (evenOnly : Bool) (moves : Fin k → SigmaB0StrDef) :
    (m : Nat) → m ≤ k → SigmaB0Form → SigmaB0Form
  | 0, _, φ => φ
  | m + 1, hm, φ =>
      let φ' := substMovesParityAux evenOnly moves m (Nat.le_of_succ_le hm) φ
      if decide (m % 2 = 0) = evenOnly then
        φ'.substStr (m + 1) (moves ⟨m, hm⟩)
      else φ'

/-- Apply `substStr (r + 1) (moves r)` across all `k` coordinates matching parity `evenOnly`. -/
def substMovesParity {k : Nat} (evenOnly : Bool) (moves : Fin k → SigmaB0StrDef)
    (φ : SigmaB0Form) : SigmaB0Form :=
  substMovesParityAux evenOnly moves k (Nat.le_refl k) φ

/-- Second-order `AC⁰` **`k`-Dimensional Local Improvement (`LIKAC0Instance k`)**:
`Σ^B_0`-defined `k`-turn alternating local-improvement board over stages `0 .. stageBound`,
input string `0`, play strings `1 .. k` of lengths `moveLen : Fin k → NumTerm`, stage variable
`sVar`, board predicate `boardForm`, and causal move definitions `initMove`, `stepMove`,
`termMove`. -/
structure LIKAC0Instance (k : Nat) where
  -- Stage upper bound `a(X)`.
  stageBound : NumTerm
  stageBound_str0 : numTermMaxStrVar stageBound = 0
  stageBound_closed : numTermFreeVarsIn [] stageBound = true
  -- Move string lengths for coordinates `0 .. k - 1` (string variables `1 .. k`).
  moveLen : Fin k → NumTerm
  moveLen_str0 : ∀ r : Fin k, numTermMaxStrVar (moveLen r) = 0
  moveLen_closed : ∀ r : Fin k, numTermFreeVarsIn [] (moveLen r) = true
  -- Stage number variable `sVar`.
  sVar : Nat
  -- Stage-`0` causal move definitions (even coordinates used in `initBoard`).
  initMove : Fin k → SigmaB0StrDef
  initMove_len : ∀ r : Fin k, (initMove r).lenTerm = moveLen r
  initMove_str : ∀ r : Fin k, strDefMaxStrVar (initMove r) ≤ r.val
  initMove_closed : ∀ r : Fin k,
    sigmaB0FreeVarsIn [(initMove r).bitVar] (initMove r).bitForm = true
  -- Transition causal move definitions (even: forward `s + 1`; odd: backward `s`).
  stepMove : Fin k → SigmaB0StrDef
  stepMove_len : ∀ r : Fin k, (stepMove r).lenTerm = moveLen r
  stepMove_str : ∀ r : Fin k, strDefMaxStrVar (stepMove r) ≤ r.val + 1
  stepMove_bitVar_ne : ∀ r : Fin k, (stepMove r).bitVar ≠ sVar
  stepMove_closed : ∀ r : Fin k,
    sigmaB0FreeVarsIn [(stepMove r).bitVar, sVar] (stepMove r).bitForm = true
  -- Terminal stage-`a` causal move definitions (odd coordinates used in `termBoard`).
  termMove : Fin k → SigmaB0StrDef
  termMove_len : ∀ r : Fin k, (termMove r).lenTerm = moveLen r
  termMove_str : ∀ r : Fin k, strDefMaxStrVar (termMove r) ≤ r.val
  termMove_closed : ∀ r : Fin k,
    sigmaB0FreeVarsIn [(termMove r).bitVar] (termMove r).bitForm = true
  -- `k`-dimensional board consistency predicate `boardForm(sVar, input, X_1, ..., X_k)`.
  boardForm : SigmaB0Form
  boardForm_str : sigmaB0MaxStrVar boardForm ≤ k
  boardForm_closed : sigmaB0FreeVarsIn [sVar] boardForm = true

private def likAC0MaxAllVarGo {k : Nat} (I : LIKAC0Instance k) : (m : Nat) → m ≤ k → Nat
  | 0, _ => max I.sVar (max I.stageBound.maxVar I.boardForm.maxVar)
  | m + 1, hm =>
      let r : Fin k := ⟨m, hm⟩
      max (likAC0MaxAllVarGo I m (Nat.le_of_succ_le hm))
        (max (I.moveLen r).maxVar
          (max (I.initMove r).maxVar (max (I.stepMove r).maxVar (I.termMove r).maxVar)))

/-- Maximum numeric variable index appearing anywhere across an `LIKAC0Instance k`. -/
def LIKAC0Instance.maxAllVar {k : Nat} (I : LIKAC0Instance k) : Nat :=
  likAC0MaxAllVarGo I k (Nat.le_refl k)

private theorem likAC0_maxAllVar_ge {k : Nat} (I : LIKAC0Instance k) :
    I.sVar ≤ I.maxAllVar ∧ I.stageBound.maxVar ≤ I.maxAllVar ∧
    I.boardForm.maxVar ≤ I.maxAllVar ∧
    ∀ r : Fin k, (I.moveLen r).maxVar ≤ I.maxAllVar ∧
      (I.initMove r).maxVar ≤ I.maxAllVar ∧ (I.stepMove r).maxVar ≤ I.maxAllVar ∧
      (I.termMove r).maxVar ≤ I.maxAllVar := by
  have go_ge : ∀ (m : Nat) (hm : m ≤ k),
      I.sVar ≤ likAC0MaxAllVarGo I m hm ∧
      I.stageBound.maxVar ≤ likAC0MaxAllVarGo I m hm ∧
      I.boardForm.maxVar ≤ likAC0MaxAllVarGo I m hm ∧
      ∀ (r : Fin k), r.val < m →
        (I.moveLen r).maxVar ≤ likAC0MaxAllVarGo I m hm ∧
        (I.initMove r).maxVar ≤ likAC0MaxAllVarGo I m hm ∧
        (I.stepMove r).maxVar ≤ likAC0MaxAllVarGo I m hm ∧
        (I.termMove r).maxVar ≤ likAC0MaxAllVarGo I m hm := by
    intro m; induction m with
    | zero =>
        intro _
        exact ⟨le_trans (le_refl _) (Nat.le_max_left _ _),
          le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
          le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _), fun _ hr => by omega⟩
    | succ m ih =>
        intro hm
        obtain ⟨h1, h2, h3, hr⟩ := ih (Nat.le_of_succ_le hm)
        dsimp only [likAC0MaxAllVarGo]
        refine ⟨le_trans h1 (Nat.le_max_left _ _), le_trans h2 (Nat.le_max_left _ _),
          le_trans h3 (Nat.le_max_left _ _), fun q hq => ?_⟩
        by_cases hqm : q.val < m
        · obtain ⟨a, b, c, d⟩ := hr q hqm
          exact ⟨le_trans a (Nat.le_max_left _ _), le_trans b (Nat.le_max_left _ _),
            le_trans c (Nat.le_max_left _ _), le_trans d (Nat.le_max_left _ _)⟩
        · have hqv : q.val = m := by omega
          rcases q with ⟨qv, hqlt⟩
          dsimp only at hqv; subst hqv
          refine ⟨le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
            le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _),
            le_trans (le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
              (Nat.le_max_right _ _)) (Nat.le_max_right _ _),
            le_trans (le_trans (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
              (Nat.le_max_right _ _)) (Nat.le_max_right _ _)⟩
  obtain ⟨h1, h2, h3, hr⟩ := go_ge k (Nat.le_refl k)
  exact ⟨h1, h2, h3, fun r => hr r r.isLt⟩

/-- Fresh stage index variable strictly above all numeric variables of `LIKAC0Instance k`. -/
def LIKAC0Instance.stageIdxVar {k : Nat} (I : LIKAC0Instance k) : Nat :=
  I.maxAllVar + 5

/-- Second-order `Σ^B_0` verifier `verForm` for `LIKAC0Instance k` over `(input = 0, play = 1 .. k)`:
1. `¬ boardForm[0, initMove_even]`, OR
2. `∃ i < stageBound, boardForm[i, stepMove_odd(i)] ∧ ¬ boardForm[i + 1, stepMove_even(i + 1)]`, OR
3. `boardForm[stageBound, termMove_odd]`. -/
def LIKAC0Instance.verForm {k : Nat} (I : LIKAC0Instance k) : SigmaB0Form :=
  let iv := I.stageIdxVar
  let initFail := SigmaB0Form.neg (substMovesParity true I.initMove (I.boardForm.substNum I.sVar .zero))
  let prevBoard := substMovesParity false (fun r => strDefSubstNum (I.stepMove r) I.sVar (.var iv))
    (I.boardForm.substNum I.sVar (.var iv))
  let nextBoard := substMovesParity true
    (fun r => strDefSubstNum (I.stepMove r) I.sVar (.add (.var iv) .one))
    (I.boardForm.substNum I.sVar (.add (.var iv) .one))
  let stepFail := SigmaB0Form.bEx iv I.stageBound (.and prevBoard (.neg nextBoard))
  let termFail := substMovesParity false I.termMove (I.boardForm.substNum I.sVar I.stageBound)
  .or initFail (.or stepFail termFail)

/-- Existential prefix `∃ X_{r+1} (|X_{r+1}| = len r) ... ∃ X_k (|X_k| = len (k-1)), body`. -/
def exPrefixSOAux {k : Nat} (len : Fin k → NumTerm) (body : SOFormula) :
    (rem r : Nat) → r + rem = k → SOFormula
  | 0, _, _ => body
  | m + 1, r, h =>
      .exStr (r + 1) (len ⟨r, by omega⟩) (exPrefixSOAux len body m (r + 1) (by omega))

/-- Alternating `k`-turn quantifier prefix `∃ X_1 ∀ X_2 ... Q_k X_k, body`. -/
def altPrefixSOAux {k : Nat} (len : Fin k → NumTerm) (body : SOFormula) :
    (rem r : Nat) → r + rem = k → SOFormula
  | 0, _, _ => body
  | m + 1, r, h =>
      if r % 2 = 0 then
        .exStr (r + 1) (len ⟨r, by omega⟩) (altPrefixSOAux len body m (r + 1) (by omega))
      else
        .allStr (r + 1) (len ⟨r, by omega⟩) (altPrefixSOAux len body m (r + 1) (by omega))

/-- Second-order `Σ^B_1` totality sentence `∃ X_1 ... ∃ X_k, I.verForm` of `LIKAC0Instance k`. -/
def LIKAC0Instance.totalitySO {k : Nat} (I : LIKAC0Instance k) : SOFormula :=
  exPrefixSOAux I.moveLen (.s0 I.verForm) k 0 (Nat.zero_add k)

private theorem exPrefixSOAux_isSigmaB1 {k : Nat} (len : Fin k → NumTerm) (ψ : SigmaB0Form) :
    ∀ (rem r : Nat) (h : r + rem = k), IsSigmaB 1 (exPrefixSOAux len (.s0 ψ) rem r h) = true
  | 0, _, _ => rfl
  | m + 1, r, h => by
      dsimp only [exPrefixSOAux]
      exact exPrefixSOAux_isSigmaB1 len ψ m (r + 1) (by omega)

/-- `LIKAC0Instance.totalitySO` is syntactically `Σ^B_1` for every `k`. -/
theorem LIKAC0Instance.totalitySO_isSigmaB1 {k : Nat} (I : LIKAC0Instance k) :
    IsSigmaB 1 I.totalitySO = true :=
  exPrefixSOAux_isSigmaB1 I.moveLen I.verForm k 0 (Nat.zero_add k)

private theorem altPrefixSOAux_rank {k : Nat} (len : Fin k → NumTerm) (ψ : SigmaB0Form) :
    ∀ (rem r : Nat) (h : r + rem = k),
      (r % 2 = 0 → IsSigmaB rem (altPrefixSOAux len (.s0 ψ) rem r h) = true) ∧
      (r % 2 ≠ 0 → IsPiB rem (altPrefixSOAux len (.s0 ψ) rem r h) = true)
  | 0, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | m + 1, r, h => by
      have ih := altPrefixSOAux_rank len ψ m (r + 1) (by omega)
      constructor
      · intro hev
        dsimp only [altPrefixSOAux]; simp only [hev, ↓reduceIte]
        have hodd : (r + 1) % 2 ≠ 0 := by omega
        change IsSigmaB (m + 1) (altPrefixSOAux len (.s0 ψ) m (r + 1) (by omega)) = true
        exact isPiB_to_isSigmaB_succ (ih.2 hodd)
      · intro hodd
        dsimp only [altPrefixSOAux]; simp only [hodd, ↓reduceIte]
        have hev : (r + 1) % 2 = 0 := by omega
        change IsPiB (m + 1) (altPrefixSOAux len (.s0 ψ) m (r + 1) (by omega)) = true
        exact isSigmaB_to_isPiB_succ (ih.1 hev)

private theorem numTerm_substNum_unused_bb (x : Nat) (s : NumTerm) :
    ∀ (t : NumTerm), numTermFreeVarsIn [] t = true → t.substNum x s = t
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var _, h => by simp [numTermFreeVarsIn] at h
  | .add a b, h => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at h
      simp only [NumTerm.substNum, numTerm_substNum_unused_bb x s a h.1,
        numTerm_substNum_unused_bb x s b h.2]
  | .mul a b, h => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at h
      simp only [NumTerm.substNum, numTerm_substNum_unused_bb x s a h.1,
        numTerm_substNum_unused_bb x s b h.2]

private theorem altPrefixSOAux_substNum {k : Nat} (len : Fin k → NumTerm)
    (hlenCl : ∀ r, numTermFreeVarsIn [] (len r) = true) (x : Nat) (s : NumTerm)
    (hs : ∀ r : Fin k, s.hasStrVar (r.val + 1) = false) (ψ : SigmaB0Form) :
    ∀ (rem r : Nat) (h : r + rem = k),
      (altPrefixSOAux len (.s0 ψ) rem r h).substNum x s =
      altPrefixSOAux len (.s0 (ψ.substNum x s)) rem r h
  | 0, _, _ => rfl
  | m + 1, r, h => by
      have ih := altPrefixSOAux_substNum len hlenCl x s hs ψ m (r + 1) (by omega)
      dsimp only [altPrefixSOAux]
      split
      · simp only [SOFormula.substNum, SOFormula.substNumRaw,
          numTerm_substNum_unused_bb x s (len ⟨r, by omega⟩) (hlenCl ⟨r, by omega⟩),
          hs ⟨r, by omega⟩, Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [SOFormula.substNum, SOFormula.substNumRaw,
          numTerm_substNum_unused_bb x s (len ⟨r, by omega⟩) (hlenCl ⟨r, by omega⟩),
          hs ⟨r, by omega⟩, Bool.false_eq_true, ↓reduceIte, ih]

private theorem altPrefixSOAux_renameStr {k : Nat} (len : Fin k → NumTerm)
    (hlen0 : ∀ r, numTermMaxStrVar (len r) = 0) (Y Z : Nat) (hY0 : 0 < Y) (ψ : SigmaB0Form) :
    ∀ (rem r : Nat) (h : r + rem = k), Y ≤ r →
      (∀ q : Fin k, r ≤ q.val → Z ≠ q.val + 1) →
      (altPrefixSOAux len (.s0 ψ) rem r h).renameStr Y Z =
      altPrefixSOAux len (.s0 (sigmaB0RenameStr Y Z ψ)) rem r h
  | 0, _, _, _, _ => rfl
  | m + 1, r, h, hYr, hZq => by
      have hne : r + 1 ≠ Y := by omega
      have hlu : numTermRenameStr Y Z (len ⟨r, by omega⟩) = len ⟨r, by omega⟩ :=
        numTermRenameStr_unused Y Z _ (numTerm_hasStrVar_of_gt _ (by rw [hlen0]; omega))
      have ih := altPrefixSOAux_renameStr len hlen0 Y Z hY0 ψ m (r + 1) (by omega)
        (by omega) (fun q hq => hZq q (by omega))
      dsimp only [altPrefixSOAux]
      split <;> simp only [SOFormula.renameStr, hlu, hne, ↓reduceIte] <;> exact congrArg _ ih

private theorem exPrefixSOAux_renameStr_self {k : Nat} (len : Fin k → NumTerm)
    (hlen0 : ∀ r, numTermMaxStrVar (len r) = 0) (Y : Nat) (ψ : SigmaB0Form) :
    ∀ (rem r : Nat) (h : r + rem = k), Y ≤ r →
      (exPrefixSOAux len (.s0 ψ) rem r h).renameStr Y Y =
      exPrefixSOAux len (.s0 ψ) rem r h
  | 0, _, _, _ => by dsimp only [exPrefixSOAux, SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
  | m + 1, r, h, hYr => by
      dsimp only [exPrefixSOAux, SOFormula.renameStr]
      have hne : r + 1 ≠ Y := by omega
      simp only [numTermRenameStr_self, hne, ↓reduceIte]
      exact congrArg _ (exPrefixSOAux_renameStr_self len hlen0 Y ψ m (r + 1) (by omega) (by omega))

private theorem exPrefixSOAux_hasFreeStrVar {k : Nat} (len : Fin k → NumTerm)
    (hlen0 : ∀ r, numTermMaxStrVar (len r) = 0) (ψ : SigmaB0Form) (Z : Nat) :
    ∀ (rem r : Nat) (h : r + rem = k),
      (∀ q : Fin k, r ≤ q.val → Z ≠ q.val + 1) →
      Z > 0 → ψ.hasStrVar Z = false →
      (exPrefixSOAux len (.s0 ψ) rem r h).hasFreeStrVar Z = false
  | 0, _, _, _, _, hψ => hψ
  | m + 1, r, h, hZ, hZ0, hψ => by
      dsimp only [exPrefixSOAux, SOFormula.hasFreeStrVar]
      have hl : (len ⟨r, by omega⟩).hasStrVar Z = false :=
        numTerm_hasStrVar_of_gt _ (by rw [hlen0]; omega)
      have hne : Z ≠ r + 1 := hZ ⟨r, by omega⟩ (Nat.le_refl r)
      have ih := exPrefixSOAux_hasFreeStrVar len hlen0 ψ Z m (r + 1) (by omega)
        (fun q hq => hZ q (by omega)) hZ0 hψ
      simp [hl, hne, ih]

private theorem exPrefixSOAux_hasFreeStrVar_bound {k : Nat} (len : Fin k → NumTerm)
    (hlen0 : ∀ r, numTermMaxStrVar (len r) = 0) (ψ : SigmaB0Form) (Z : Nat) :
    ∀ (rem r : Nat) (h : r + rem = k),
      r < Z → Z ≤ k →
      (exPrefixSOAux len (.s0 ψ) rem r h).hasFreeStrVar Z = false
  | 0, r, h, hrZ, hZk => by omega
  | m + 1, r, h, hrZ, hZk => by
      dsimp only [exPrefixSOAux, SOFormula.hasFreeStrVar]
      have hl : (len ⟨r, by omega⟩).hasStrVar Z = false :=
        numTerm_hasStrVar_of_gt _ (by rw [hlen0]; omega)
      by_cases hEq : Z = r + 1
      · subst hEq; simp [hl]
      · have ih := exPrefixSOAux_hasFreeStrVar_bound len hlen0 ψ Z m (r + 1) (by omega) (by omega) hZk
        simp [hl, hEq, ih]

private theorem altPrefixSOAux_hasFreeStrVar_gt {k : Nat} (len : Fin k → NumTerm)
    (hlen0 : ∀ r, numTermMaxStrVar (len r) = 0) (ψ : SigmaB0Form) (Z : Nat)
    (hZ0 : 0 < Z) (hψ : ψ.hasStrVar Z = false) :
    ∀ (rem r : Nat) (h : r + rem = k), (altPrefixSOAux len (.s0 ψ) rem r h).hasFreeStrVar Z = false
  | 0, _, _ => hψ
  | m + 1, r, h => by
      have hl : (len ⟨r, by omega⟩).hasStrVar Z = false :=
        numTerm_hasStrVar_of_gt _ (by rw [hlen0]; omega)
      dsimp only [altPrefixSOAux]
      split
      · simp only [SOFormula.hasFreeStrVar, hl, Bool.false_or]
        by_cases hEq : Z = r + 1
        · subst hEq; simp
        · simp [hEq, altPrefixSOAux_hasFreeStrVar_gt len hlen0 ψ Z hZ0 hψ m (r + 1) (by omega)]
      · simp only [SOFormula.hasFreeStrVar, hl, Bool.false_or]
        by_cases hEq : Z = r + 1
        · subst hEq; simp
        · simp [hEq, altPrefixSOAux_hasFreeStrVar_gt len hlen0 ψ Z hZ0 hψ m (r + 1) (by omega)]

private theorem altPrefixSOAux_hasBoundStrVar_gt {k : Nat} (len : Fin k → NumTerm)
    (ψ : SigmaB0Form) (Z : Nat) (hZk : k < Z) :
    ∀ (rem r : Nat) (h : r + rem = k), (altPrefixSOAux len (.s0 ψ) rem r h).hasBoundStrVar Z = false
  | 0, _, _ => rfl
  | m + 1, r, h => by
      dsimp only [altPrefixSOAux]
      have hne : r + 1 ≠ Z := by omega
      have ih := altPrefixSOAux_hasBoundStrVar_gt len ψ Z hZk m (r + 1) (by omega)
      split <;> simp [SOFormula.hasBoundStrVar, hne, ih]

private theorem numTermRenameStr_substStrLen_comm (a b Y : Nat) (lenT : NumTerm)
    (haY : a ≠ Y) (hbY : b ≠ Y) (hlen : lenT.hasStrVar a = false) :
    ∀ t : NumTerm, numTermRenameStr a b (t.substStrLen Y lenT) =
      (numTermRenameStr a b t).substStrLen Y lenT
  | .zero | .one | .var _ => rfl
  | .add t₁ t₂ => by
      simp only [NumTerm.substStrLen, numTermRenameStr,
        numTermRenameStr_substStrLen_comm a b Y lenT haY hbY hlen t₁,
        numTermRenameStr_substStrLen_comm a b Y lenT haY hbY hlen t₂]
  | .mul t₁ t₂ => by
      simp only [NumTerm.substStrLen, numTermRenameStr,
        numTermRenameStr_substStrLen_comm a b Y lenT haY hbY hlen t₁,
        numTermRenameStr_substStrLen_comm a b Y lenT haY hbY hlen t₂]
  | .len Z => by
      simp only [NumTerm.substStrLen, numTermRenameStr]
      by_cases hZY : Z = Y
      · subst hZY
        have hZa : Z ≠ a := haY.symm
        simp only [↓reduceIte, hZa, NumTerm.substStrLen, numTermRenameStr_unused a b lenT hlen]
      · by_cases hZa : Z = a
        · subst hZa; simp only [hZY, ↓reduceIte, numTermRenameStr, NumTerm.substStrLen, hbY]
        · simp only [hZY, hZa, ↓reduceIte, numTermRenameStr, NumTerm.substStrLen]

private theorem sigmaB0RenameStr_mapVar_comm (a b : Nat) (f : Nat → Nat) :
    ∀ t : NumTerm, numTermRenameStr a b (t.mapVar f) = (numTermRenameStr a b t).mapVar f
  | .zero | .one | .var _ => rfl
  | .add t₁ t₂ => by
      simp only [NumTerm.mapVar, numTermRenameStr,
        sigmaB0RenameStr_mapVar_comm a b f t₁, sigmaB0RenameStr_mapVar_comm a b f t₂]
  | .mul t₁ t₂ => by
      simp only [NumTerm.mapVar, numTermRenameStr,
        sigmaB0RenameStr_mapVar_comm a b f t₁, sigmaB0RenameStr_mapVar_comm a b f t₂]
  | .len Z => by simp [NumTerm.mapVar, numTermRenameStr]

private theorem sigmaB0RenameStr_freshen_comm (a b : Nat) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (n : Nat),
      let r1 := φ.freshen ren n
      let r2 := (sigmaB0RenameStr a b φ).freshen ren n
      sigmaB0RenameStr a b r1.1 = r2.1 ∧ r1.2 = r2.2
  | .eq t₁ t₂, ren, n | .le t₁ t₂, ren, n | .lt t₁ t₂, ren, n =>
      ⟨by simp only [SigmaB0Form.freshen, sigmaB0RenameStr, sigmaB0RenameStr_mapVar_comm], rfl⟩
  | .mem t Z, ren, n =>
      ⟨by dsimp only [SigmaB0Form.freshen, sigmaB0RenameStr]; by_cases h : Z = a <;>
            simp [h, SigmaB0Form.freshen, sigmaB0RenameStr_mapVar_comm], rfl⟩
  | .const c, _, _ => ⟨rfl, rfl⟩
  | .neg φ, ren, n => by
      obtain ⟨h1, h2⟩ := sigmaB0RenameStr_freshen_comm a b φ ren n
      exact ⟨by simp only [SigmaB0Form.freshen, sigmaB0RenameStr, h1], h2⟩
  | .and φ ψ, ren, n | .or φ ψ, ren, n => by
      obtain ⟨h1, h2⟩ := sigmaB0RenameStr_freshen_comm a b φ ren n
      obtain ⟨h3, h4⟩ := sigmaB0RenameStr_freshen_comm a b ψ ren (φ.freshen ren n).2
      have h2' : ((sigmaB0RenameStr a b φ).freshen ren n).2 = (φ.freshen ren n).2 := h2.symm
      exact ⟨by simp only [SigmaB0Form.freshen, sigmaB0RenameStr, h1, h2', h3],
        by simp only [SigmaB0Form.freshen, sigmaB0RenameStr, h2', h4]⟩
  | .bAll w bd φ, ren, n | .bEx w bd φ, ren, n => by
      obtain ⟨h1, h2⟩ := sigmaB0RenameStr_freshen_comm a b φ (updateEnv ren w n) (n + 1)
      exact ⟨by simp only [SigmaB0Form.freshen, sigmaB0RenameStr, sigmaB0RenameStr_mapVar_comm, h1], h2⟩

private theorem sigmaB0RenameStr_maxVar_eq (a b : Nat) :
    ∀ φ : SigmaB0Form, (sigmaB0RenameStr a b φ).maxVar = φ.maxVar := by
  have hmT : ∀ t : NumTerm, (numTermRenameStr a b t).maxVar = t.maxVar := by
    intro t; induction t with
    | zero | one | var _ => rfl
    | add _ _ i1 i2 | mul _ _ i1 i2 => simp [numTermRenameStr, NumTerm.maxVar, i1, i2]
    | len Z => dsimp only [numTermRenameStr]; by_cases h : Z = a <;> simp [h, NumTerm.maxVar]
  intro φ; induction φ with
  | eq _ _ | le _ _ | lt _ _ => simp [sigmaB0RenameStr, SigmaB0Form.maxVar, hmT]
  | mem _ Z => dsimp only [sigmaB0RenameStr]; by_cases h : Z = a <;> simp [h, SigmaB0Form.maxVar, hmT]
  | const _ => rfl
  | neg _ ih => exact ih
  | and _ _ i1 i2 | or _ _ i1 i2 => simp [sigmaB0RenameStr, SigmaB0Form.maxVar, i1, i2]
  | bAll _ _ _ ih | bEx _ _ _ ih => simp [sigmaB0RenameStr, SigmaB0Form.maxVar, hmT, ih]

private theorem sigmaB0RenameStr_substNumRaw_comm (a b x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, sigmaB0RenameStr a b (φ.substNumRaw x s) =
      (sigmaB0RenameStr a b φ).substNumRaw x (numTermRenameStr a b s) := by
  have hT : ∀ t : NumTerm, numTermRenameStr a b (t.substNum x s) =
      (numTermRenameStr a b t).substNum x (numTermRenameStr a b s) := by
    intro t; induction t with
    | zero | one => rfl
    | var v =>
        dsimp only [NumTerm.substNum, numTermRenameStr]
        by_cases h : v = x <;> simp only [h, ↓reduceIte, numTermRenameStr]
    | add _ _ i1 i2 | mul _ _ i1 i2 => simp [NumTerm.substNum, numTermRenameStr, i1, i2]
    | len Z => simp [NumTerm.substNum, numTermRenameStr]
  intro φ; induction φ with
  | eq _ _ | le _ _ | lt _ _ => simp [SigmaB0Form.substNumRaw, sigmaB0RenameStr, hT]
  | mem _ Z =>
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr]
      by_cases h : Z = a <;> simp [h, SigmaB0Form.substNumRaw, hT]
  | const _ => rfl
  | neg _ ih => simp [SigmaB0Form.substNumRaw, sigmaB0RenameStr, ih]
  | and _ _ i1 i2 | or _ _ i1 i2 => simp [SigmaB0Form.substNumRaw, sigmaB0RenameStr, i1, i2]
  | bAll w _ _ ih | bEx w _ _ ih =>
      simp only [SigmaB0Form.substNumRaw, sigmaB0RenameStr, hT]
      by_cases hwx : w = x <;> simp [hwx, ih]

private theorem sigmaB0RenameStr_substStrRaw_comm (a b Y : Nat) (F : SigmaB0StrDef)
    (haY : a ≠ Y) (hbY : b ≠ Y) (hFlen : F.lenTerm.hasStrVar a = false)
    (hFbit : F.bitForm.hasStrVar a = false) :
    ∀ φ : SigmaB0Form, sigmaB0RenameStr a b (φ.substStrRaw Y F) =
      (sigmaB0RenameStr a b φ).substStrRaw Y F
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => by
      simp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr,
        numTermRenameStr_substStrLen_comm a b Y F.lenTerm haY hbY hFlen]
  | .mem t Z => by
      simp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr]
      by_cases hZY : Z = Y
      · subst hZY
        have hZa : Z ≠ a := haY.symm
        simp only [↓reduceIte, hZa, SigmaB0Form.substStrRaw, SigmaB0Form.substNum, sigmaB0RenameStr]
        have hcomm := numTermRenameStr_substStrLen_comm a b Z F.lenTerm haY hbY hFlen t
        have hmt : (numTermRenameStr a b (t.substStrLen Z F.lenTerm)).maxVar =
            (t.substStrLen Z F.lenTerm).maxVar := by
          have : ∀ u : NumTerm, (numTermRenameStr a b u).maxVar = u.maxVar := by
            intro u; induction u with
            | zero | one | var _ => rfl
            | add _ _ i1 i2 | mul _ _ i1 i2 => simp [numTermRenameStr, NumTerm.maxVar, i1, i2]
            | len W => dsimp only [numTermRenameStr]; by_cases h : W = a <;> simp [h, NumTerm.maxVar]
          exact this _
        have hfr := sigmaB0RenameStr_freshen_comm a b F.bitForm id
          (max F.bitForm.maxVar (t.substStrLen Z F.lenTerm).maxVar + 1)
        rw [hcomm, numTermRenameStr_unused a b F.lenTerm hFlen, sigmaB0RenameStr_substNumRaw_comm,
          hfr.1, sigmaB0RenameStr_unused a b F.bitForm hFbit, ← hmt, hcomm]
      · by_cases hZa : Z = a
        · subst hZa
          have hcomm := numTermRenameStr_substStrLen_comm Z b Y F.lenTerm haY hbY hFlen t
          simp only [hZY, ↓reduceIte, sigmaB0RenameStr, SigmaB0Form.substStrRaw, hbY, hcomm]
        · have hcomm := numTermRenameStr_substStrLen_comm a b Y F.lenTerm haY hbY hFlen t
          simp only [hZY, hZa, ↓reduceIte, sigmaB0RenameStr, SigmaB0Form.substStrRaw, hcomm]
  | .const _ => rfl
  | .neg φ => by
      simp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr,
        sigmaB0RenameStr_substStrRaw_comm a b Y F haY hbY hFlen hFbit φ]
  | .and φ ψ | .or φ ψ => by
      simp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr,
        sigmaB0RenameStr_substStrRaw_comm a b Y F haY hbY hFlen hFbit φ,
        sigmaB0RenameStr_substStrRaw_comm a b Y F haY hbY hFlen hFbit ψ]
  | .bAll _ _ φ | .bEx _ _ φ => by
      simp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr,
        numTermRenameStr_substStrLen_comm a b Y F.lenTerm haY hbY hFlen,
        sigmaB0RenameStr_substStrRaw_comm a b Y F haY hbY hFlen hFbit φ]

private theorem sigmaB0RenameStr_substStr_comm (a b Y : Nat) (F : SigmaB0StrDef)
    (haY : a ≠ Y) (hbY : b ≠ Y) (hFlen : F.lenTerm.hasStrVar a = false)
    (hFbit : F.bitForm.hasStrVar a = false) (φ : SigmaB0Form) :
    sigmaB0RenameStr a b (φ.substStr Y F) = (sigmaB0RenameStr a b φ).substStr Y F := by
  dsimp only [SigmaB0Form.substStr]
  rw [sigmaB0RenameStr_substStrRaw_comm a b Y F haY hbY hFlen hFbit,
    (sigmaB0RenameStr_freshen_comm a b φ id (max φ.maxVar F.maxVar + 1)).1,
    sigmaB0RenameStr_maxVar_eq]

private theorem sigmaB0RenameStr_substMovesParityAux_comm {k : Nat} (evenOnly : Bool)
    (moves : Fin k → SigmaB0StrDef) (hMstr : ∀ r : Fin k, strDefMaxStrVar (moves r) ≤ r.val + 1)
    (a b : Nat) :
    ∀ (m : Nat) (hm : m ≤ k), m < a → (∀ q : Fin k, q.val < m → b ≠ q.val + 1) → ∀ φ : SigmaB0Form,
      sigmaB0RenameStr a b (substMovesParityAux evenOnly moves m hm φ) =
      substMovesParityAux evenOnly moves m hm (sigmaB0RenameStr a b φ)
  | 0, _, _, _, _ => rfl
  | m + 1, hm, hma, hbGt, φ => by
      dsimp only [substMovesParityAux]
      have ih := sigmaB0RenameStr_substMovesParityAux_comm evenOnly moves hMstr a b
        m (Nat.le_of_succ_le hm) (by omega) (fun q hq => hbGt q (Nat.lt_succ_of_lt hq)) φ
      split
      · have hms : strDefMaxStrVar (moves ⟨m, hm⟩) ≤ m + 1 := hMstr ⟨m, hm⟩
        have hfl : (moves ⟨m, hm⟩).lenTerm.hasStrVar a = false :=
          numTerm_hasStrVar_of_gt _ (by unfold strDefMaxStrVar at hms; omega)
        have hfb : (moves ⟨m, hm⟩).bitForm.hasStrVar a = false :=
          sigmaB0_hasStrVar_of_gt _ (by unfold strDefMaxStrVar at hms; omega)
        have hbq : b ≠ m + 1 := hbGt ⟨m, hm⟩ (Nat.lt_succ_self m)
        rw [sigmaB0RenameStr_substStr_comm a b (m + 1) (moves ⟨m, hm⟩) (by omega) hbq hfl hfb, ih]
      · exact ih

/-- Rename coordinates `r + 1 ↦ offset + r + 1` in descending order for parity `evenOnly`. -/
private def renameMovesParityAux (evenOnly : Bool) (offset : Nat) :
    Nat → SigmaB0Form → SigmaB0Form
  | 0, φ => φ
  | m + 1, φ =>
      let φ' := if decide (m % 2 = 0) = evenOnly then
          sigmaB0RenameStr (m + 1) (offset + m + 1) φ else φ
      renameMovesParityAux evenOnly offset m φ'

private theorem renameMovesParityAux_comm_step (evenOnly : Bool) (offset a b : Nat)
    (hba : b ≠ a) :
    ∀ (m : Nat), m < a → (∀ q < m, a ≠ offset + q + 1 ∧ b ≠ q + 1) →
      ∀ φ : SigmaB0Form,
        sigmaB0RenameStr a b (renameMovesParityAux evenOnly offset m φ) =
        renameMovesParityAux evenOnly offset m (sigmaB0RenameStr a b φ) := by
  have hswap : ∀ (x y u v : Nat), x ≠ u → x ≠ v → y ≠ u →
      ∀ ψ : SigmaB0Form, sigmaB0RenameStr x y (sigmaB0RenameStr u v ψ) =
        sigmaB0RenameStr u v (sigmaB0RenameStr x y ψ) := by
    intro x y u v hxu hxv hyu ψ
    have hT : ∀ t : NumTerm, numTermRenameStr x y (numTermRenameStr u v t) =
        numTermRenameStr u v (numTermRenameStr x y t) := by
      intro t; induction t with
      | zero | one | var _ => rfl
      | add _ _ i1 i2 | mul _ _ i1 i2 => simp [numTermRenameStr, i1, i2]
      | len Z =>
          dsimp only [numTermRenameStr]
          by_cases hZu : Z = u
          · subst hZu; simp [hxu.symm, hxv.symm]
          · by_cases hZx : Z = x
            · subst hZx; simp [hZu, hyu]
            · simp [hZu, hZx]
    induction ψ with
    | eq _ _ | le _ _ | lt _ _ => simp [sigmaB0RenameStr, hT]
    | mem t Z =>
        dsimp only [sigmaB0RenameStr]
        by_cases hZu : Z = u
        · subst hZu; simp [hxu.symm, hxv.symm, hT]
        · by_cases hZx : Z = x
          · subst hZx; simp [hZu, hyu, hT]
          · simp [hZu, hZx, hT]
    | const _ => rfl
    | neg _ ih => simp [sigmaB0RenameStr, ih]
    | and _ _ i1 i2 | or _ _ i1 i2 => simp [sigmaB0RenameStr, i1, i2]
    | bAll _ _ _ ih | bEx _ _ _ ih => simp [sigmaB0RenameStr, hT, ih]
  intro m; induction m with
  | zero => intro _ _ _; rfl
  | succ m ih =>
      intro hma hdisj φ
      dsimp only [renameMovesParityAux]
      rw [ih (by omega) (fun q hq => hdisj q (by omega))]
      split
      · have hd := hdisj m (Nat.lt_succ_self m)
        rw [hswap a b (m + 1) (offset + m + 1) (by omega) hd.1 hd.2]
      · rfl

private def v0Ext_substMovesParity_rename {k : Nat} (evenOnly : Bool) (offset : Nat)
    (len : Fin k → NumTerm) (moves : Fin k → SigmaB0StrDef)
    (hLen : ∀ r : Fin k, (moves r).lenTerm = len r)
    (hStr : ∀ r : Fin k, strDefMaxStrVar (moves r) ≤ r.val + 1)
    (jVar : Nat) (hj : ∀ r : Fin k, max (moves r).maxVar (len r).maxVar < jVar)
    (hoff : offset = 0 ∨ k ≤ offset) (Γ : List SigmaB0Form)
    (hDef : ∀ r : Fin k, decide (r.val % 2 = 0) = evenOnly →
      SigmaB0Form.bAll jVar (len r)
        (.iff (.mem (.var jVar) (offset + r.val + 1))
          ((moves r).bitForm.substNum (moves r).bitVar (.var jVar))) ∈ Γ ∧
      SigmaB0Form.eq (.len (offset + r.val + 1)) (len r) ∈ Γ) :
    ∀ (m : Nat) (hm : m ≤ k) (φ : SigmaB0Form),
      V0ExtProof Γ
        [(substMovesParityAux evenOnly moves m hm φ).iff (renameMovesParityAux evenOnly offset m φ)]
  | 0, _, φ =>
      .struct (fun _ h => by cases h) (fun _ h => h)
        (buildV0ExtTT (v0EnvOf [φ]) 1 [] [.iff (.atom 0) (.atom 0)] rfl)
  | m + 1, hm, φ => by
      dsimp only [substMovesParityAux, renameMovesParityAux]
      by_cases hp : decide (m % 2 = 0) = evenOnly
      · simp only [hp, ↓reduceIte]
        let r : Fin k := ⟨m, hm⟩
        have hd := hDef r hp
        have hstep1 : V0ExtProof Γ
            [((substMovesParityAux evenOnly moves m (Nat.le_of_succ_le hm) φ).substStr (m + 1) (moves r)).iff
             (sigmaB0RenameStr (m + 1) (offset + m + 1)
               (substMovesParityAux evenOnly moves m (Nat.le_of_succ_le hm) φ))] :=
          .struct (fun γ hγ => by
              rcases List.mem_cons.mp hγ with rfl | h'
              · exact hd.1
              · rcases List.mem_singleton.mp h' with rfl; exact hd.2)
            (fun _ h => h)
            (v0Ext_substStr_rename_gen (m + 1) (offset + m + 1) jVar (len r) (moves r)
              (hLen r) (hj r) _)
        have hcomm : sigmaB0RenameStr (m + 1) (offset + m + 1)
            (substMovesParityAux evenOnly moves m (Nat.le_of_succ_le hm) φ) =
            substMovesParityAux evenOnly moves m (Nat.le_of_succ_le hm)
              (sigmaB0RenameStr (m + 1) (offset + m + 1) φ) :=
          sigmaB0RenameStr_substMovesParityAux_comm evenOnly moves hStr (m + 1) (offset + m + 1)
            m (Nat.le_of_succ_le hm) (Nat.lt_succ_self m)
            (fun q hq => by rcases hoff with rfl | hk <;> omega) φ
        rw [hcomm] at hstep1
        have hstep2 := v0Ext_substMovesParity_rename evenOnly offset len moves hLen hStr
          jVar hj hoff Γ hDef m (Nat.le_of_succ_le hm) (sigmaB0RenameStr (m + 1) (offset + m + 1) φ)
        exact v0Cut1 _ hstep1 (v0Cut1 _ (.struct (fun γ hγ => List.mem_cons_of_mem _ hγ)
          (fun _ h => h) hstep2)
          (.struct (fun γ hγ => by
              rcases List.mem_cons.mp hγ with rfl | h'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self)
            (fun _ h => h) (v0IffTrans _ _ _)))
      · simp only [hp, ↓reduceIte]
        exact v0Ext_substMovesParity_rename evenOnly offset len moves hLen hStr
          jVar hj hoff Γ hDef m (Nat.le_of_succ_le hm) φ

private theorem renameMovesParityAux_offset0 (evenOnly : Bool) :
    ∀ (m : Nat) (φ : SigmaB0Form), renameMovesParityAux evenOnly 0 m φ = φ
  | 0, _ => rfl
  | m + 1, φ => by
      dsimp only [renameMovesParityAux]
      split
      · simp only [Nat.zero_add, sigmaB0RenameStr_self]
        exact renameMovesParityAux_offset0 evenOnly m φ
      · exact renameMovesParityAux_offset0 evenOnly m φ

private theorem freshen_snd_ge_bb (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (n : Nat), n ≤ (φ.freshen ren n).2
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => le_refl _
  | .neg φ, n => freshen_snd_ge_bb ren φ n
  | .and φ ψ, n | .or φ ψ, n =>
      le_trans (freshen_snd_ge_bb ren φ n) (freshen_snd_ge_bb ren ψ (φ.freshen ren n).2)
  | .bAll w _ φ, n | .bEx w _ φ, n =>
      le_trans (Nat.le_succ n) (freshen_snd_ge_bb (updateEnv ren w n) φ (n + 1))

private theorem evalSub_eq_evalLen (env : Nat → NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, evalSub env ρ L t = t.evalLen (fun v => (env v).evalLen ρ L) L
  | .zero | .one | .var _ | .len _ => rfl
  | .add a b | .mul a b => by
      simp only [evalSub, NumTerm.evalLen, evalSub_eq_evalLen]

private theorem numTerm_evalLen_substStrLen_closed (Y : Nat) (lenT : NumTerm)
    (hcl : numTermFreeVarsIn [] lenT = true) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, (t.substStrLen Y lenT).evalLen ρ L =
      t.evalLen ρ (updateEnv L Y (lenT.evalLen ρ L))
  | .zero | .one | .var _ => rfl
  | .add a b | .mul a b => by
      simp only [NumTerm.substStrLen, NumTerm.evalLen,
        numTerm_evalLen_substStrLen_closed Y lenT hcl ρ L]
  | .len Z => by
      simp only [NumTerm.substStrLen]
      by_cases hZY : Z = Y
      · subst hZY; simp [NumTerm.evalLen, updateEnv]
      · simp [hZY, NumTerm.evalLen, updateEnv]

private theorem numTerm_evalLen_mapVar_bb (ren : Nat → Nat) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, (t.mapVar ren).evalLen ρ L = t.evalLen (fun v => ρ (ren v)) L
  | .zero | .one | .var _ | .len _ => rfl
  | .add a b | .mul a b => by simp only [NumTerm.mapVar, NumTerm.evalLen, numTerm_evalLen_mapVar_bb]

private theorem numTerm_evalLen_substNum_bb (x : Nat) (s : NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, (t.substNum x s).evalLen ρ L = t.evalLen (updateEnv ρ x (s.evalLen ρ L)) L
  | .zero | .one | .len _ => rfl
  | .var v => by dsimp only [NumTerm.substNum]; by_cases h : v = x <;> simp [h, NumTerm.evalLen, updateEnv]
  | .add a b | .mul a b => by simp only [NumTerm.substNum, NumTerm.evalLen, numTerm_evalLen_substNum_bb]

private theorem numTerm_evalLen_congr_maxVar_bb (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ v ≤ t.maxVar, ρ₁ v = ρ₂ v) → t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var v, h => h v (le_refl v)
  | .add a b, h | .mul a b, h => by
      simp only [NumTerm.evalLen]
      exact congrArg₂ _
        (numTerm_evalLen_congr_maxVar_bb ρ₁ ρ₂ L a fun v hv => h v (le_trans hv (Nat.le_max_left _ _)))
        (numTerm_evalLen_congr_maxVar_bb ρ₁ ρ₂ L b fun v hv => h v (le_trans hv (Nat.le_max_right _ _)))

private def SameArithNat (ρ₁ ρ₂ L : Nat → Nat) : SigmaB0Form → SigmaB0Form → Prop
  | .eq a₁ b₁, .eq a₂ b₂ => (a₁.evalLen ρ₁ L = b₁.evalLen ρ₁ L) ↔ (a₂.evalLen ρ₂ L = b₂.evalLen ρ₂ L)
  | .le a₁ b₁, .le a₂ b₂ => (a₁.evalLen ρ₁ L ≤ b₁.evalLen ρ₁ L) ↔ (a₂.evalLen ρ₂ L ≤ b₂.evalLen ρ₂ L)
  | .lt a₁ b₁, .lt a₂ b₂ => (a₁.evalLen ρ₁ L < b₁.evalLen ρ₁ L) ↔ (a₂.evalLen ρ₂ L < b₂.evalLen ρ₂ L)
  | .mem a₁ Z₁, .mem a₂ Z₂ => Z₁ = Z₂ ∧ a₁.evalLen ρ₁ L = a₂.evalLen ρ₂ L
  | .const c₁, .const c₂ => c₁ = c₂
  | .neg φ₁, .neg φ₂ => SameArithNat ρ₁ ρ₂ L φ₁ φ₂
  | .and a₁ b₁, .and a₂ b₂ => SameArithNat ρ₁ ρ₂ L a₁ a₂ ∧ SameArithNat ρ₁ ρ₂ L b₁ b₂
  | .or a₁ b₁, .or a₂ b₂ => SameArithNat ρ₁ ρ₂ L a₁ a₂ ∧ SameArithNat ρ₁ ρ₂ L b₁ b₂
  | .bAll w₁ bd₁ φ₁, .bAll w₂ bd₂ φ₂ =>
      bd₁.evalLen ρ₁ L = bd₂.evalLen ρ₂ L ∧
      ∀ n : Nat, SameArithNat (updateEnv ρ₁ w₁ n) (updateEnv ρ₂ w₂ n) L φ₁ φ₂
  | .bEx w₁ bd₁ φ₁, .bEx w₂ bd₂ φ₂ =>
      bd₁.evalLen ρ₁ L = bd₂.evalLen ρ₂ L ∧
      ∀ n : Nat, SameArithNat (updateEnv ρ₁ w₁ n) (updateEnv ρ₂ w₂ n) L φ₁ φ₂
  | _, _ => False

private theorem sameArithNat_to_env :
    ∀ {φ₁ φ₂ : SigmaB0Form} {env₁ env₂ : Nat → NumTerm},
      (∀ ρ L, SameArithNat (fun v => (env₁ v).evalLen ρ L) (fun v => (env₂ v).evalLen ρ L) L φ₁ φ₂) →
      SameArithShapeEnv [] env₁ env₂ φ₁ φ₂ := by
  intro φ₁; induction φ₁ with
  | eq a₁ b₁ =>
      intro φ₂ env₁ env₂ h
      cases φ₂ with
      | eq _ _ => intro ρ L _; dsimp only [SameArithNat] at h; simpa only [evalSub_eq_evalLen] using h ρ L
      | _ => exact h (fun _ => 0) (fun _ => 0)
  | le a₁ b₁ =>
      intro φ₂ env₁ env₂ h
      cases φ₂ with
      | le _ _ => intro ρ L _; dsimp only [SameArithNat] at h; simpa only [evalSub_eq_evalLen] using h ρ L
      | _ => exact h (fun _ => 0) (fun _ => 0)
  | lt a₁ b₁ =>
      intro φ₂ env₁ env₂ h
      cases φ₂ with
      | lt _ _ => intro ρ L _; dsimp only [SameArithNat] at h; simpa only [evalSub_eq_evalLen] using h ρ L
      | _ => exact h (fun _ => 0) (fun _ => 0)
  | mem a₁ Z₁ =>
      intro φ₂ env₁ env₂ h
      cases φ₂ with
      | mem a₂ Z₂ =>
          exact ⟨(h (fun _ => 0) (fun _ => 0)).1, fun ρ L _ => by
            simpa only [evalSub_eq_evalLen] using (h ρ L).2⟩
      | _ => exact h (fun _ => 0) (fun _ => 0)
  | const c₁ =>
      intro φ₂ env₁ env₂ h; cases φ₂ <;> exact h (fun _ => 0) (fun _ => 0)
  | neg ψ₁ ih =>
      intro φ₂ env₁ env₂ h
      cases φ₂ with
      | neg ψ₂ => exact ih h
      | _ => exact h (fun _ => 0) (fun _ => 0)
  | and a₁ b₁ ih1 ih2 =>
      intro φ₂ env₁ env₂ h
      cases φ₂ with
      | and a₂ b₂ => exact ⟨ih1 (fun ρ L => (h ρ L).1), ih2 (fun ρ L => (h ρ L).2)⟩
      | _ => exact h (fun _ => 0) (fun _ => 0)
  | or a₁ b₁ ih1 ih2 =>
      intro φ₂ env₁ env₂ h
      cases φ₂ with
      | or a₂ b₂ => exact ⟨ih1 (fun ρ L => (h ρ L).1), ih2 (fun ρ L => (h ρ L).2)⟩
      | _ => exact h (fun _ => 0) (fun _ => 0)
  | bAll w₁ bd₁ ψ₁ ih =>
      intro φ₂ env₁ env₂ h
      cases φ₂ with
      | bAll w₂ bd₂ ψ₂ =>
          refine ⟨fun ρ L _ => by simpa only [evalSub_eq_evalLen] using (h ρ L).1, fun u => ih fun ρ L => ?_⟩
          have h1 : (fun v => (updateEnv env₁ w₁ u v).evalLen ρ L) =
              updateEnv (fun v => (env₁ v).evalLen ρ L) w₁ (u.evalLen ρ L) := by
            funext v; by_cases hv : v = w₁ <;> simp [updateEnv, hv]
          have h2 : (fun v => (updateEnv env₂ w₂ u v).evalLen ρ L) =
              updateEnv (fun v => (env₂ v).evalLen ρ L) w₂ (u.evalLen ρ L) := by
            funext v; by_cases hv : v = w₂ <;> simp [updateEnv, hv]
          rw [h1, h2]; exact (h ρ L).2 (u.evalLen ρ L)
      | _ => exact h (fun _ => 0) (fun _ => 0)
  | bEx w₁ bd₁ ψ₁ ih =>
      intro φ₂ env₁ env₂ h
      cases φ₂ with
      | bEx w₂ bd₂ ψ₂ =>
          refine ⟨fun ρ L _ => by simpa only [evalSub_eq_evalLen] using (h ρ L).1, fun u => ih fun ρ L => ?_⟩
          have h1 : (fun v => (updateEnv env₁ w₁ u v).evalLen ρ L) =
              updateEnv (fun v => (env₁ v).evalLen ρ L) w₁ (u.evalLen ρ L) := by
            funext v; by_cases hv : v = w₁ <;> simp [updateEnv, hv]
          have h2 : (fun v => (updateEnv env₂ w₂ u v).evalLen ρ L) =
              updateEnv (fun v => (env₂ v).evalLen ρ L) w₂ (u.evalLen ρ L) := by
            funext v; by_cases hv : v = w₂ <;> simp [updateEnv, hv]
          rw [h1, h2]; exact (h ρ L).2 (u.evalLen ρ L)
      | _ => exact h (fun _ => 0) (fun _ => 0)

private theorem sameArithNat_congr_maxVar :
    ∀ {φ₁ φ₂ : SigmaB0Form} {ρ₁ ρ₁' ρ₂ ρ₂' L : Nat → Nat},
      (∀ v ≤ φ₁.maxVar, ρ₁ v = ρ₁' v) → (∀ v ≤ φ₂.maxVar, ρ₂ v = ρ₂' v) →
      SameArithNat ρ₁ ρ₂ L φ₁ φ₂ → SameArithNat ρ₁' ρ₂' L φ₁ φ₂ := by
  intro φ₁; induction φ₁ with
  | eq a₁ b₁ | le a₁ b₁ | lt a₁ b₁ =>
      intro φ₂ ρ₁ ρ₁' ρ₂ ρ₂' L h1 h2 h
      cases φ₂ <;> try exact False.elim h
      dsimp only [SameArithNat] at h ⊢
      rw [← numTerm_evalLen_congr_maxVar_bb ρ₁ ρ₁' L _ (fun v hv => h1 v (le_trans hv (Nat.le_max_left _ _))),
        ← numTerm_evalLen_congr_maxVar_bb ρ₁ ρ₁' L _ (fun v hv => h1 v (le_trans hv (Nat.le_max_right _ _))),
        ← numTerm_evalLen_congr_maxVar_bb ρ₂ ρ₂' L _ (fun v hv => h2 v (le_trans hv (Nat.le_max_left _ _))),
        ← numTerm_evalLen_congr_maxVar_bb ρ₂ ρ₂' L _ (fun v hv => h2 v (le_trans hv (Nat.le_max_right _ _)))]
      exact h
  | mem a₁ Z₁ =>
      intro φ₂ ρ₁ ρ₁' ρ₂ ρ₂' L h1 h2 h
      cases φ₂ <;> try exact False.elim h
      refine ⟨h.1, ?_⟩
      rw [← numTerm_evalLen_congr_maxVar_bb ρ₁ ρ₁' L _ h1, ← numTerm_evalLen_congr_maxVar_bb ρ₂ ρ₂' L _ h2]
      exact h.2
  | const _ => intro φ₂ _ _ _ _ _ _ _ h; cases φ₂ <;> exact h
  | neg _ ih => intro φ₂ _ _ _ _ _ h1 h2 h; cases φ₂ with | neg _ => exact ih h1 h2 h | _ => exact h
  | and _ _ i1 i2 | or _ _ i1 i2 =>
      intro φ₂ _ _ _ _ _ h1 h2 h; cases φ₂ <;> try exact False.elim h
      exact ⟨i1 (fun v hv => h1 v (le_trans hv (Nat.le_max_left _ _)))
                (fun v hv => h2 v (le_trans hv (Nat.le_max_left _ _))) h.1,
             i2 (fun v hv => h1 v (le_trans hv (Nat.le_max_right _ _)))
                (fun v hv => h2 v (le_trans hv (Nat.le_max_right _ _))) h.2⟩
  | bAll w₁ bd₁ ψ₁ ih | bEx w₁ bd₁ ψ₁ ih =>
      intro φ₂ ρ₁ ρ₁' ρ₂ ρ₂' L h1 h2 h; cases φ₂ <;> try exact False.elim h
      rename_i w₂ bd₂ ψ₂
      refine ⟨?_, fun n => ih
          (fun v hv => by
            by_cases hvw : v = w₁
            · subst hvw; simp [updateEnv]
            · simp only [updateEnv_ne _ _ hvw]
              exact h1 v (le_trans hv (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          (fun v hv => by
            by_cases hvw : v = w₂
            · subst hvw; simp [updateEnv]
            · simp only [updateEnv_ne _ _ hvw]
              exact h2 v (le_trans hv (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          (h.2 n)⟩
      rw [← numTerm_evalLen_congr_maxVar_bb ρ₁ ρ₁' L bd₁
            (fun v hv => h1 v (le_trans hv (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))),
          ← numTerm_evalLen_congr_maxVar_bb ρ₂ ρ₂' L bd₂
            (fun v hv => h2 v (le_trans hv (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      exact h.1

private theorem sameArithNat_refl (L : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (ρ₁ ρ₂ : Nat → Nat), (∀ v ≤ φ.maxVar, ρ₁ v = ρ₂ v) → SameArithNat ρ₁ ρ₂ L φ φ := by
  intro φ; induction φ with
  | eq _ _ | le _ _ | lt _ _ =>
      intro ρ₁ ρ₂ h; dsimp only [SameArithNat]
      rw [numTerm_evalLen_congr_maxVar_bb ρ₁ ρ₂ L _ (fun v hv => h v (le_trans hv (Nat.le_max_left _ _))),
        numTerm_evalLen_congr_maxVar_bb ρ₁ ρ₂ L _ (fun v hv => h v (le_trans hv (Nat.le_max_right _ _)))]
  | mem _ _ => intro ρ₁ ρ₂ h; exact ⟨rfl, numTerm_evalLen_congr_maxVar_bb ρ₁ ρ₂ L _ h⟩
  | const _ => intro _ _ _; rfl
  | neg _ ih => intro ρ₁ ρ₂ h; exact ih ρ₁ ρ₂ h
  | and _ _ i1 i2 | or _ _ i1 i2 =>
      intro ρ₁ ρ₂ h; exact ⟨i1 ρ₁ ρ₂ (fun v hv => h v (le_trans hv (Nat.le_max_left _ _))),
        i2 ρ₁ ρ₂ (fun v hv => h v (le_trans hv (Nat.le_max_right _ _)))⟩
  | bAll w _ _ ih | bEx w _ _ ih =>
      intro ρ₁ ρ₂ h
      refine ⟨numTerm_evalLen_congr_maxVar_bb ρ₁ ρ₂ L _
          (fun v hv => h v (le_trans hv (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))),
        fun n => ih (updateEnv ρ₁ w n) (updateEnv ρ₂ w n) fun v hv => by
          by_cases hvw : v = w
          · subst hvw; simp [updateEnv]
          · simp only [updateEnv_ne _ _ hvw]
            exact h v (le_trans hv (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))⟩

private theorem sameArithNat_freshen :
    ∀ (φ₁ φ₂ : SigmaB0Form) (ren₁ ren₂ : Nat → Nat) (n₁ n₂ : Nat) (ρ₁ ρ₂ L : Nat → Nat),
      (∀ v ≤ φ₁.maxVar, ren₁ v < n₁) → (∀ v ≤ φ₂.maxVar, ren₂ v < n₂) →
      SameArithNat (fun v => ρ₁ (ren₁ v)) (fun v => ρ₂ (ren₂ v)) L φ₁ φ₂ →
      SameArithNat ρ₁ ρ₂ L (φ₁.freshen ren₁ n₁).1 (φ₂.freshen ren₂ n₂).1 := by
  intro φ₁; induction φ₁ with
  | eq _ _ | le _ _ | lt _ _ =>
      intro φ₂ ren₁ ren₂ _ _ ρ₁ ρ₂ L _ _ h; cases φ₂ <;> try exact False.elim h
      dsimp only [SigmaB0Form.freshen, SameArithNat]; simp only [numTerm_evalLen_mapVar_bb]; exact h
  | mem _ _ =>
      intro φ₂ ren₁ ren₂ _ _ ρ₁ ρ₂ L _ _ h; cases φ₂ <;> try exact False.elim h
      exact ⟨h.1, by simp only [SigmaB0Form.freshen, numTerm_evalLen_mapVar_bb]; exact h.2⟩
  | const _ => intro φ₂ _ _ _ _ _ _ _ _ _ h; cases φ₂ <;> exact h
  | neg _ ih => intro φ₂ ren₁ ren₂ n₁ n₂ ρ₁ ρ₂ L hr1 hr2 h; cases φ₂ with
                | neg _ => exact ih _ ren₁ ren₂ n₁ n₂ ρ₁ ρ₂ L hr1 hr2 h | _ => exact h
  | and a₁ b₁ i1 i2 | or a₁ b₁ i1 i2 =>
      intro φ₂ ren₁ ren₂ n₁ n₂ ρ₁ ρ₂ L hr1 hr2 h; cases φ₂ <;> try exact False.elim h
      rename_i a₂ b₂
      have hg1 := freshen_snd_ge_bb ren₁ a₁ n₁; have hg2 := freshen_snd_ge_bb ren₂ a₂ n₂
      exact ⟨i1 a₂ ren₁ ren₂ n₁ n₂ ρ₁ ρ₂ L
          (fun v hv => hr1 v (le_trans hv (Nat.le_max_left _ _)))
          (fun v hv => hr2 v (le_trans hv (Nat.le_max_left _ _))) h.1,
        i2 b₂ ren₁ ren₂ _ _ ρ₁ ρ₂ L
          (fun v hv => Nat.lt_of_lt_of_le (hr1 v (le_trans hv (Nat.le_max_right _ _))) hg1)
          (fun v hv => Nat.lt_of_lt_of_le (hr2 v (le_trans hv (Nat.le_max_right _ _))) hg2) h.2⟩
  | bAll w₁ bd₁ ψ₁ ih | bEx w₁ bd₁ ψ₁ ih =>
      intro φ₂ ren₁ ren₂ n₁ n₂ ρ₁ ρ₂ L hr1 hr2 h; cases φ₂ <;> try exact False.elim h
      rename_i w₂ bd₂ ψ₂
      refine ⟨by simp only [SigmaB0Form.freshen, numTerm_evalLen_mapVar_bb]; exact h.1, fun n => ?_⟩
      refine ih ψ₂ (updateEnv ren₁ w₁ n₁) (updateEnv ren₂ w₂ n₂) (n₁ + 1) (n₂ + 1)
        (updateEnv ρ₁ n₁ n) (updateEnv ρ₂ n₂ n) L
        (fun v hv => by
          by_cases hvw : v = w₁
          · subst hvw; simp [updateEnv]
          · simp only [updateEnv_ne _ _ hvw]
            exact Nat.lt_succ_of_lt (hr1 v (le_trans hv (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
        (fun v hv => by
          by_cases hvw : v = w₂
          · subst hvw; simp [updateEnv]
          · simp only [updateEnv_ne _ _ hvw]
            exact Nat.lt_succ_of_lt (hr2 v (le_trans hv (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))) ?_
      exact sameArithNat_congr_maxVar
        (fun v hv => by
          by_cases hvw : v = w₁
          · subst hvw; simp [updateEnv]
          · have hlt := hr1 v (le_trans hv (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
            simp [updateEnv, hvw, Nat.ne_of_lt hlt])
        (fun v hv => by
          by_cases hvw : v = w₂
          · subst hvw; simp [updateEnv]
          · have hlt := hr2 v (le_trans hv (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
            simp [updateEnv, hvw, Nat.ne_of_lt hlt]) (h.2 n)

private def hasBoundVarBB (w : Nat) : SigmaB0Form → Bool
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => false
  | .neg φ => hasBoundVarBB w φ
  | .and φ ψ | .or φ ψ => hasBoundVarBB w φ || hasBoundVarBB w ψ
  | .bAll v _ φ | .bEx v _ φ => (v == w) || hasBoundVarBB w φ

private theorem sameArithNat_symm :
    ∀ {φ₁ φ₂ : SigmaB0Form} {ρ₁ ρ₂ L : Nat → Nat},
      SameArithNat ρ₁ ρ₂ L φ₁ φ₂ → SameArithNat ρ₂ ρ₁ L φ₂ φ₁ := by
  intro φ₁; induction φ₁ with
  | eq _ _ | le _ _ | lt _ _ =>
      intro φ₂ _ _ _ h; cases φ₂ <;> try exact False.elim h
      exact h.symm
  | mem _ _ =>
      intro φ₂ _ _ _ h; cases φ₂ <;> try exact False.elim h
      exact ⟨h.1.symm, h.2.symm⟩
  | const _ => intro φ₂ _ _ _ h; cases φ₂ with | const _ => exact h.symm | _ => exact False.elim h
  | neg _ ih => intro φ₂ _ _ _ h; cases φ₂ with | neg _ => exact ih h | _ => exact False.elim h
  | and _ _ i1 i2 | or _ _ i1 i2 =>
      intro φ₂ _ _ _ h; cases φ₂ <;> try exact False.elim h
      exact ⟨i1 h.1, i2 h.2⟩
  | bAll _ _ _ ih | bEx _ _ _ ih =>
      intro φ₂ _ _ _ h; cases φ₂ <;> try exact False.elim h
      exact ⟨h.1.symm, fun n => ih (h.2 n)⟩

private theorem sameArithNat_substNumRaw_left (x : Nat) (s₁ : NumTerm) :
    ∀ (φ₁ φ₂ : SigmaB0Form) (ρ₁ ρ₂ L : Nat → Nat),
      (∀ w, hasBoundVarBB w φ₁ = true → s₁.maxVar < w) →
      SameArithNat (updateEnv ρ₁ x (s₁.evalLen ρ₁ L)) ρ₂ L φ₁ φ₂ →
      SameArithNat ρ₁ ρ₂ L (φ₁.substNumRaw x s₁) φ₂ := by
  intro φ₁; induction φ₁ with
  | eq _ _ | le _ _ | lt _ _ =>
      intro φ₂ ρ₁ ρ₂ L _ h; cases φ₂ <;> try exact False.elim h
      dsimp only [SigmaB0Form.substNumRaw, SameArithNat] at h ⊢
      simp only [numTerm_evalLen_substNum_bb]; exact h
  | mem _ _ =>
      intro φ₂ ρ₁ ρ₂ L _ h; cases φ₂ <;> try exact False.elim h
      exact ⟨h.1, by simp only [SigmaB0Form.substNumRaw, numTerm_evalLen_substNum_bb]; exact h.2⟩
  | const _ => intro φ₂ _ _ _ _ h; cases φ₂ <;> exact h
  | neg _ ih => intro φ₂ ρ₁ ρ₂ L hb1 h; cases φ₂ with | neg _ => exact ih _ ρ₁ ρ₂ L hb1 h | _ => exact h
  | and _ _ i1 i2 | or _ _ i1 i2 =>
      intro φ₂ ρ₁ ρ₂ L hb1 h; cases φ₂ <;> try exact False.elim h
      exact ⟨i1 _ ρ₁ ρ₂ L (fun w hw => hb1 w (by simp [hasBoundVarBB, hw])) h.1,
        i2 _ ρ₁ ρ₂ L (fun w hw => hb1 w (by simp [hasBoundVarBB, hw])) h.2⟩
  | bAll w₁ bd₁ ψ₁ ih | bEx w₁ bd₁ ψ₁ ih =>
      intro φ₂ ρ₁ ρ₂ L hb1 h; cases φ₂ <;> try exact False.elim h
      rename_i w₂ bd₂ ψ₂
      have hw1 := hb1 w₁ (by simp [hasBoundVarBB])
      dsimp only [SigmaB0Form.substNumRaw, SameArithNat] at h ⊢
      refine ⟨by simp only [numTerm_evalLen_substNum_bb]; exact h.1, fun n => ?_⟩
      by_cases hwx : w₁ = x
      · simp only [hwx, ↓reduceIte]
        subst hwx
        exact sameArithNat_congr_maxVar
          (fun v _ => by by_cases hv : v = w₁ <;> simp [updateEnv, hv])
          (fun _ _ => rfl) (h.2 n)
      · simp only [hwx, ↓reduceIte]
        refine ih ψ₂ (updateEnv ρ₁ w₁ n) (updateEnv ρ₂ w₂ n) L
          (fun w hw => hb1 w (by simp [hasBoundVarBB, hw])) ?_
        have hs1 : s₁.evalLen (updateEnv ρ₁ w₁ n) L = s₁.evalLen ρ₁ L :=
          numTerm_evalLen_congr_maxVar_bb _ _ L s₁ fun v hv => updateEnv_ne _ _ (by omega)
        rw [hs1]
        exact sameArithNat_congr_maxVar
          (fun v _ => by
            by_cases ha : v = x
            · subst ha; simp [updateEnv, Ne.symm hwx]
            · by_cases hb : v = w₁
              · subst hb; simp [updateEnv, hwx]
              · simp [updateEnv, ha, hb])
          (fun _ _ => rfl) (h.2 n)

private theorem freshen_hasBoundVar_ge (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (n w : Nat), hasBoundVarBB w (φ.freshen ren n).1 = true → n ≤ w
  | .eq _ _, _, _, h | .le _ _, _, _, h | .lt _ _, _, _, h
  | .mem _ _, _, _, h | .const _, _, _, h => by simp [SigmaB0Form.freshen, hasBoundVarBB] at h
  | .neg φ, n, w, h => freshen_hasBoundVar_ge ren φ n w h
  | .and φ ψ, n, w, h | .or φ ψ, n, w, h => by
      simp only [SigmaB0Form.freshen, hasBoundVarBB, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact freshen_hasBoundVar_ge ren φ n w h1
      · exact le_trans (freshen_snd_ge_bb ren φ n) (freshen_hasBoundVar_ge ren ψ _ w h2)
  | .bAll v _ φ, n, w, h | .bEx v _ φ, n, w, h => by
      simp only [SigmaB0Form.freshen, hasBoundVarBB, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h2
      · exact le_refl _
      · exact le_trans (Nat.le_succ n) (freshen_hasBoundVar_ge (updateEnv ren v n) φ (n + 1) w h2)

private theorem sameArithNat_substNum (x₁ x₂ : Nat) (s₁ s₂ : NumTerm) (φ₁ φ₂ : SigmaB0Form)
    (ρ₁ ρ₂ L : Nat → Nat)
    (h : SameArithNat (updateEnv ρ₁ x₁ (s₁.evalLen ρ₁ L)) (updateEnv ρ₂ x₂ (s₂.evalLen ρ₂ L)) L φ₁ φ₂) :
    SameArithNat ρ₁ ρ₂ L (φ₁.substNum x₁ s₁) (φ₂.substNum x₂ s₂) := by
  dsimp only [SigmaB0Form.substNum]
  have hf := sameArithNat_freshen φ₁ φ₂ id id
    (max φ₁.maxVar s₁.maxVar + 1) (max φ₂.maxVar s₂.maxVar + 1) _ _ L
    (fun v hv => by dsimp only [id]; omega) (fun v hv => by dsimp only [id]; omega) h
  have hL := sameArithNat_substNumRaw_left x₁ s₁ _ _ ρ₁ _ L
    (fun w hw => by
      have hge := freshen_hasBoundVar_ge id φ₁ (max φ₁.maxVar s₁.maxVar + 1) w hw; omega) hf
  exact sameArithNat_symm (sameArithNat_substNumRaw_left x₂ s₂ _ _ ρ₂ ρ₁ L
    (fun w hw => by
      have hge := freshen_hasBoundVar_ge id φ₂ (max φ₂.maxVar s₂.maxVar + 1) w hw; omega)
    (sameArithNat_symm hL))

private theorem sameArithNat_substStrRaw (Y : Nat) (F₁ F₂ : SigmaB0StrDef)
    (hLen : F₁.lenTerm = F₂.lenTerm) (hCl : numTermFreeVarsIn [] F₁.lenTerm = true) :
    ∀ (φ₁ φ₂ : SigmaB0Form) (ρ₁ ρ₂ L : Nat → Nat),
      (∀ w, hasBoundVarBB w φ₁ = true → F₁.maxVar < w) →
      (∀ w, hasBoundVarBB w φ₂ = true → F₂.maxVar < w) →
      (∀ L' n, SameArithNat (updateEnv ρ₁ F₁.bitVar n) (updateEnv ρ₂ F₂.bitVar n) L' F₁.bitForm F₂.bitForm) →
      SameArithNat ρ₁ ρ₂ (updateEnv L Y (F₁.lenTerm.evalLen ρ₁ L)) φ₁ φ₂ →
      SameArithNat ρ₁ ρ₂ L (φ₁.substStrRaw Y F₁) (φ₂.substStrRaw Y F₂) := by
  have hLenEq : ∀ (ρ₁ ρ₂ L : Nat → Nat), F₁.lenTerm.evalLen ρ₁ L = F₁.lenTerm.evalLen ρ₂ L := by
    intro ρ₁ ρ₂ L
    have hcl2 : ∀ (t : NumTerm), numTermFreeVarsIn [] t = true → t.evalLen ρ₁ L = t.evalLen ρ₂ L := by
      intro t; induction t with
      | zero | one | len _ => intro _; rfl
      | var _ => intro h; simp [numTermFreeVarsIn] at h
      | add _ _ i1 i2 | mul _ _ i1 i2 =>
          intro h; simp only [numTermFreeVarsIn, Bool.and_eq_true] at h
          simp only [NumTerm.evalLen, i1 h.1, i2 h.2]
    exact hcl2 F₁.lenTerm hCl
  intro φ₁; induction φ₁ with
  | eq _ _ | le _ _ | lt _ _ =>
      intro φ₂ ρ₁ ρ₂ L _ _ _ h; cases φ₂ <;> try exact False.elim h
      dsimp only [SigmaB0Form.substStrRaw, SameArithNat] at h ⊢
      simp only [← hLen, numTerm_evalLen_substStrLen_closed Y F₁.lenTerm hCl, ← hLenEq ρ₁ ρ₂ L]
      exact h
  | mem a₁ Z₁ =>
      intro φ₂ ρ₁ ρ₂ L _ _ hF h
      cases φ₂ with
      | mem a₂ Z₂ =>
          dsimp only [SameArithNat] at h
          have hZ : Z₁ = Z₂ := h.1; subst hZ
          dsimp only [SigmaB0Form.substStrRaw]
          by_cases hZY : Z₁ = Y
          · subst hZY; simp only [↓reduceIte, SameArithNat]
            have ha : (a₁.substStrLen Z₁ F₁.lenTerm).evalLen ρ₁ L =
                (a₂.substStrLen Z₁ F₂.lenTerm).evalLen ρ₂ L := by
              rw [← hLen, numTerm_evalLen_substStrLen_closed Z₁ F₁.lenTerm hCl,
                numTerm_evalLen_substStrLen_closed Z₁ F₁.lenTerm hCl, ← hLenEq ρ₁ ρ₂ L]; exact h.2
            refine ⟨by rw [ha, ← hLen, hLenEq ρ₁ ρ₂ L], ?_⟩
            have hF' := hF L ((a₁.substStrLen Z₁ F₁.lenTerm).evalLen ρ₁ L)
            refine sameArithNat_substNum F₁.bitVar F₂.bitVar _ _ F₁.bitForm F₂.bitForm ρ₁ ρ₂ L ?_
            rw [← ha]; exact hF'
          · simp only [hZY, ↓reduceIte]
            refine ⟨rfl, ?_⟩
            rw [← hLen, numTerm_evalLen_substStrLen_closed Y F₁.lenTerm hCl,
              numTerm_evalLen_substStrLen_closed Y F₁.lenTerm hCl, ← hLenEq ρ₁ ρ₂ L]; exact h.2
      | _ => exact False.elim h
  | const _ => intro φ₂ _ _ _ _ _ _ h; cases φ₂ with | const _ => exact h | _ => exact False.elim h
  | neg _ ih =>
      intro φ₂ ρ₁ ρ₂ L hb1 hb2 hF h
      cases φ₂ with | neg _ => exact ih _ ρ₁ ρ₂ L hb1 hb2 hF h | _ => exact False.elim h
  | and _ _ i1 i2 | or _ _ i1 i2 =>
      intro φ₂ ρ₁ ρ₂ L hb1 hb2 hF h; cases φ₂ <;> try exact False.elim h
      exact ⟨i1 _ ρ₁ ρ₂ L (fun w hw => hb1 w (by simp [hasBoundVarBB, hw]))
          (fun w hw => hb2 w (by simp [hasBoundVarBB, hw])) hF h.1,
        i2 _ ρ₁ ρ₂ L (fun w hw => hb1 w (by simp [hasBoundVarBB, hw]))
          (fun w hw => hb2 w (by simp [hasBoundVarBB, hw])) hF h.2⟩
  | bAll w₁ bd₁ ψ₁ ih | bEx w₁ bd₁ ψ₁ ih =>
      intro φ₂ ρ₁ ρ₂ L hb1 hb2 hF h; cases φ₂ <;> try exact False.elim h
      rename_i w₂ bd₂ ψ₂
      dsimp only [SameArithNat] at h
      have hw1 := hb1 w₁ (by simp [hasBoundVarBB])
      have hw2 := hb2 w₂ (by simp [hasBoundVarBB])
      dsimp only [SigmaB0Form.substStrRaw, SameArithNat]
      refine ⟨by rw [← hLen, numTerm_evalLen_substStrLen_closed Y F₁.lenTerm hCl,
            numTerm_evalLen_substStrLen_closed Y F₁.lenTerm hCl, ← hLenEq ρ₁ ρ₂ L]; exact h.1,
        fun n => ih ψ₂ (updateEnv ρ₁ w₁ n) (updateEnv ρ₂ w₂ n) L
          (fun w hw => hb1 w (by simp [hasBoundVarBB, hw]))
          (fun w hw => hb2 w (by simp [hasBoundVarBB, hw]))
          (fun L' m => sameArithNat_congr_maxVar
            (fun v hv => by
              have hvw : v ≠ w₁ := by dsimp [SigmaB0StrDef.maxVar] at hw1; omega
              by_cases hvb : v = F₁.bitVar
              · subst hvb; simp [updateEnv]
              · simp [updateEnv, hvb, hvw])
            (fun v hv => by
              have hvw : v ≠ w₂ := by dsimp [SigmaB0StrDef.maxVar] at hw2; omega
              by_cases hvb : v = F₂.bitVar
              · subst hvb; simp [updateEnv]
              · simp [updateEnv, hvb, hvw]) (hF L' m))
          (by rw [← hLenEq ρ₁ (updateEnv ρ₁ w₁ n) L]; exact h.2 n)⟩

private theorem sameArithNat_substStr (Y : Nat) (F₁ F₂ : SigmaB0StrDef)
    (hLen : F₁.lenTerm = F₂.lenTerm) (hCl : numTermFreeVarsIn [] F₁.lenTerm = true)
    (φ₁ φ₂ : SigmaB0Form) (ρ₁ ρ₂ L : Nat → Nat)
    (hF : ∀ L' n, SameArithNat (updateEnv ρ₁ F₁.bitVar n) (updateEnv ρ₂ F₂.bitVar n) L' F₁.bitForm F₂.bitForm)
    (hφ : SameArithNat ρ₁ ρ₂ (updateEnv L Y (F₁.lenTerm.evalLen ρ₁ L)) φ₁ φ₂) :
    SameArithNat ρ₁ ρ₂ L (φ₁.substStr Y F₁) (φ₂.substStr Y F₂) := by
  dsimp only [SigmaB0Form.substStr]
  refine sameArithNat_substStrRaw Y F₁ F₂ hLen hCl _ _ ρ₁ ρ₂ L
    (fun w hw => by
      have hge := freshen_hasBoundVar_ge id φ₁ (max φ₁.maxVar F₁.maxVar + 1) w hw; omega)
    (fun w hw => by
      have hge := freshen_hasBoundVar_ge id φ₂ (max φ₂.maxVar F₂.maxVar + 1) w hw; omega)
    hF (sameArithNat_freshen φ₁ φ₂ id id _ _ _ _ _
      (fun v hv => by dsimp only [id]; omega) (fun v hv => by dsimp only [id]; omega) hφ)

private theorem sameArithNat_substMovesParity {k : Nat} (evenOnly : Bool)
    (M₁ M₂ : Fin k → SigmaB0StrDef)
    (hLen : ∀ r, (M₁ r).lenTerm = (M₂ r).lenTerm)
    (hCl : ∀ r, numTermFreeVarsIn [] (M₁ r).lenTerm = true)
    (φ₁ φ₂ : SigmaB0Form) (ρ₁ ρ₂ : Nat → Nat)
    (hM : ∀ r L' n, SameArithNat (updateEnv ρ₁ (M₁ r).bitVar n) (updateEnv ρ₂ (M₂ r).bitVar n) L'
      (M₁ r).bitForm (M₂ r).bitForm)
    (hφ : ∀ L', SameArithNat ρ₁ ρ₂ L' φ₁ φ₂) :
    ∀ (m : Nat) (hm : m ≤ k) (L : Nat → Nat),
      SameArithNat ρ₁ ρ₂ L (substMovesParityAux evenOnly M₁ m hm φ₁)
        (substMovesParityAux evenOnly M₂ m hm φ₂)
  | 0, _, L => hφ L
  | m + 1, hm, L => by
      dsimp only [substMovesParityAux]
      split
      · let r : Fin k := ⟨m, hm⟩
        exact sameArithNat_substStr (m + 1) (M₁ r) (M₂ r) (hLen r) (hCl r) _ _ ρ₁ ρ₂ L
          (hM r) (sameArithNat_substMovesParity evenOnly M₁ M₂ hLen hCl φ₁ φ₂ ρ₁ ρ₂ hM hφ
            m (Nat.le_of_succ_le hm) _)
      · exact sameArithNat_substMovesParity evenOnly M₁ M₂ hLen hCl φ₁ φ₂ ρ₁ ρ₂ hM hφ
          m (Nat.le_of_succ_le hm) L

private theorem sameArithNat_strDefSubstNum (F : SigmaB0StrDef) (x : Nat) (s₁ s₂ : NumTerm)
    (ρ₁ ρ₂ L : Nat → Nat) (n : Nat)
    (hρ : ∀ v ≤ F.bitForm.maxVar, v ≠ x → v ≠ F.bitVar → ρ₁ v = ρ₂ v)
    (hs : s₁.evalLen ρ₁ L = s₂.evalLen ρ₂ L) :
    SameArithNat (updateEnv ρ₁ (strDefSubstNum F x s₁).bitVar n)
      (updateEnv ρ₂ (strDefSubstNum F x s₂).bitVar n) L
      (strDefSubstNum F x s₁).bitForm (strDefSubstNum F x s₂).bitForm := by
  dsimp only [strDefSubstNum]
  let b₁ := max F.maxVar (max x s₁.maxVar) + 1
  let b₂ := max F.maxVar (max x s₂.maxVar) + 1
  have hfm : F.bitForm.maxVar ≤ F.maxVar := by dsimp [SigmaB0StrDef.maxVar]; omega
  refine sameArithNat_substNum x x s₁ s₂ _ _ _ _ L ?_
  refine sameArithNat_substNum F.bitVar F.bitVar (.var b₁) (.var b₂) F.bitForm F.bitForm _ _ L ?_
  have hs1 : s₁.evalLen (updateEnv ρ₁ b₁ n) L = s₁.evalLen ρ₁ L :=
    numTerm_evalLen_congr_maxVar_bb _ _ L s₁ fun v hv => updateEnv_ne _ _ (by omega)
  have hs2 : s₂.evalLen (updateEnv ρ₂ b₂ n) L = s₂.evalLen ρ₂ L :=
    numTerm_evalLen_congr_maxVar_bb _ _ L s₂ fun v hv => updateEnv_ne _ _ (by omega)
  refine sameArithNat_refl L F.bitForm _ _ fun v hv => ?_
  by_cases hvb : v = F.bitVar
  · subst hvb
    have hne1 : b₁ ≠ x := by omega
    have hne2 : b₂ ≠ x := by omega
    dsimp only [b₁, b₂] at hne1 hne2 ⊢
    simp [updateEnv, NumTerm.evalLen, hne1, hne2]
  · by_cases hvx : v = x
    · subst hvx
      dsimp only [b₁, b₂] at hs1 hs2 ⊢
      simp [updateEnv, hvb, hs1, hs2, hs]
    · have hne1 : v ≠ b₁ := by omega
      have hne2 : v ≠ b₂ := by omega
      dsimp only [b₁, b₂] at hne1 hne2 ⊢
      simp [updateEnv, hvb, hvx, hne1, hne2, hρ v hv hvx hvb]

private theorem strDefSubstNum_lenTerm_closed (F : SigmaB0StrDef) (x : Nat) (s : NumTerm)
    (hcl : numTermFreeVarsIn [] F.lenTerm = true) :
    (strDefSubstNum F x s).lenTerm = F.lenTerm :=
  numTerm_substNum_unused_bb x s F.lenTerm hcl

private theorem strDefMaxStrVar_substNum (F : SigmaB0StrDef) (x : Nat) (s : NumTerm)
    (hs : numTermMaxStrVar s = 0) :
    strDefMaxStrVar (strDefSubstNum F x s) ≤ strDefMaxStrVar F := by
  dsimp only [strDefSubstNum, strDefMaxStrVar]
  have h1 := numTermMaxStrVar_substNum F.lenTerm x s
  have h2 := sigmaB0MaxStrVar_substNum (F.bitForm.substNum F.bitVar (.var (max F.maxVar (max x s.maxVar) + 1))) x s
  have h3 := sigmaB0MaxStrVar_substNum F.bitForm F.bitVar (.var (max F.maxVar (max x s.maxVar) + 1))
  simp only [numTermMaxStrVar, hs] at h1 h2 h3; omega

private def exPrefix_inst_all {i k : Nat} (len : Fin k → NumTerm)
    (hlen0 : ∀ r, numTermMaxStrVar (len r) = 0) (ψ : SigmaB0Form)
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (hL : ∀ r : Fin k, (r.val + 1, len r) ∈ L) :
    ∀ (rem r : Nat) (h : r + rem = k),
      ViProof i L Γ (.s0 ψ :: Δ) →
      ViProof i L Γ (exPrefixSOAux len (.s0 ψ) rem r h :: Δ)
  | 0, _, _, pf => pf
  | m + 1, r, h, pf => by
      dsimp only [exPrefixSOAux]
      refine .exStrRename (r + 1) (r + 1) (len ⟨r, by omega⟩) _ (hL ⟨r, by omega⟩) (Or.inl rfl) ?_
      rw [exPrefixSOAux_renameStr_self len hlen0 (r + 1) ψ m (r + 1) (by omega) (le_refl _)]
      exact exPrefix_inst_all len hlen0 ψ hL m (r + 1) (by omega) pf

private theorem altPrefixSOAux_maxNumVar_le {k : Nat} (len : Fin k → NumTerm) (ψ : SigmaB0Form)
    (B : Nat) (hL : ∀ r : Fin k, (len r).maxVar ≤ B) (hψ : ψ.maxVar ≤ B) :
    ∀ (rem r : Nat) (h : r + rem = k),
      (altPrefixSOAux len (.s0 ψ) rem r h).maxNumVar ≤ B
  | 0, _, _ => hψ
  | m + 1, r, h => by
      dsimp only [altPrefixSOAux]
      split
      · exact Nat.max_le.mpr ⟨hL ⟨r, by omega⟩,
          altPrefixSOAux_maxNumVar_le len ψ B hL hψ m (r + 1) (by omega)⟩
      · exact Nat.max_le.mpr ⟨hL ⟨r, by omega⟩,
          altPrefixSOAux_maxNumVar_le len ψ B hL hψ m (r + 1) (by omega)⟩

private theorem exPrefixSOAux_maxNumVar_le {k : Nat} (len : Fin k → NumTerm) (ψ : SigmaB0Form)
    (B : Nat) (hL : ∀ r : Fin k, (len r).maxVar ≤ B) (hψ : ψ.maxVar ≤ B) :
    ∀ (rem r : Nat) (h : r + rem = k),
      (exPrefixSOAux len (.s0 ψ) rem r h).maxNumVar ≤ B
  | 0, _, _ => hψ
  | m + 1, r, h =>
      Nat.max_le.mpr ⟨hL ⟨r, by omega⟩,
        exPrefixSOAux_maxNumVar_le len ψ B hL hψ m (r + 1) (by omega)⟩

private theorem sigmaB0_hasStrVar_of_maxStrVar_lt {φ : SigmaB0Form} {Y : Nat}
    (h : sigmaB0MaxStrVar φ < Y) : φ.hasStrVar Y = false :=
  sigmaB0_hasStrVar_of_gt φ h

private theorem substMovesParityAux_maxStrVar {k : Nat} (evenOnly : Bool)
    (moves : Fin k → SigmaB0StrDef) (hStr : ∀ r : Fin k, strDefMaxStrVar (moves r) ≤ k) :
    ∀ (m : Nat) (hm : m ≤ k) (φ : SigmaB0Form),
      sigmaB0MaxStrVar φ ≤ k →
      sigmaB0MaxStrVar (substMovesParityAux evenOnly moves m hm φ) ≤ k
  | 0, _, _, hφ => hφ
  | m + 1, hm, φ, hφ => by
      dsimp only [substMovesParityAux]
      have ih := substMovesParityAux_maxStrVar evenOnly moves hStr m (Nat.le_of_succ_le hm) φ hφ
      split
      · have hs := sigmaB0MaxStrVar_substStr (substMovesParityAux evenOnly moves m (Nat.le_of_succ_le hm) φ)
          (m + 1) (moves ⟨m, hm⟩)
        have hms := hStr ⟨m, hm⟩; omega
      · exact ih

private theorem likAC0_verForm_maxStrVar {k : Nat} (I : LIKAC0Instance k) :
    sigmaB0MaxStrVar I.verForm ≤ k := by
  dsimp only [LIKAC0Instance.verForm]
  have hsb : numTermMaxStrVar I.stageBound = 0 := I.stageBound_str0
  have h1 : sigmaB0MaxStrVar (substMovesParity true I.initMove (I.boardForm.substNum I.sVar .zero)) ≤ k :=
    substMovesParityAux_maxStrVar true I.initMove (fun r => by have := I.initMove_str r; omega) k (le_refl k) _
      (by have ha := sigmaB0MaxStrVar_substNum I.boardForm I.sVar .zero; have hb := I.boardForm_str
          simp only [numTermMaxStrVar] at ha; omega)
  have h2 : sigmaB0MaxStrVar (substMovesParity false
      (fun r => strDefSubstNum (I.stepMove r) I.sVar (.var I.stageIdxVar))
      (I.boardForm.substNum I.sVar (.var I.stageIdxVar))) ≤ k :=
    substMovesParityAux_maxStrVar false _
      (fun r => le_trans (strDefMaxStrVar_substNum _ _ _ rfl) (by have := I.stepMove_str r; omega))
      k (le_refl k) _
      (by have ha := sigmaB0MaxStrVar_substNum I.boardForm I.sVar (.var I.stageIdxVar); have hb := I.boardForm_str
          simp only [numTermMaxStrVar] at ha; omega)
  have h3 : sigmaB0MaxStrVar (substMovesParity true
      (fun r => strDefSubstNum (I.stepMove r) I.sVar (.add (.var I.stageIdxVar) .one))
      (I.boardForm.substNum I.sVar (.add (.var I.stageIdxVar) .one))) ≤ k :=
    substMovesParityAux_maxStrVar true _
      (fun r => le_trans (strDefMaxStrVar_substNum _ _ _ rfl) (by have := I.stepMove_str r; omega))
      k (le_refl k) _
      (by have ha := sigmaB0MaxStrVar_substNum I.boardForm I.sVar (.add (.var I.stageIdxVar) .one)
          have hb := I.boardForm_str; simp only [numTermMaxStrVar] at ha; omega)
  have h4 : sigmaB0MaxStrVar (substMovesParity false I.termMove (I.boardForm.substNum I.sVar I.stageBound)) ≤ k :=
    substMovesParityAux_maxStrVar false I.termMove (fun r => by have := I.termMove_str r; omega) k (le_refl k) _
      (by have ha := sigmaB0MaxStrVar_substNum I.boardForm I.sVar I.stageBound; have hb := I.boardForm_str
          simp only [hsb] at ha; omega)
  simp only [sigmaB0MaxStrVar, hsb]; omega

private def v0Or31 {a b c : SigmaB0Form} : V0ExtProof [a] [.or a (.or b c)] :=
  .orR₁ _ _ (.ax a)

private def v0Or32 {a b c : SigmaB0Form} : V0ExtProof [b] [.or a (.or b c)] :=
  .orR₂ _ _ (.orR₁ _ _ (.ax b))

private def v0Or33 {a b c : SigmaB0Form} : V0ExtProof [c] [.or a (.or b c)] :=
  .orR₂ _ _ (.orR₂ _ _ (.ax c))

private theorem isSigmaOrPiB_exStr_s0 {k Y : Nat} (t : NumTerm) (φ : SigmaB0Form) :
    IsSigmaOrPiB (max 1 k) (.exStr Y t (.s0 φ)) = true := by
  simp [IsSigmaOrPiB, isSigmaB_mono (Nat.le_max_left 1 k) (.exStr Y t (.s0 φ)) rfl]

private theorem isSigmaOrPiB_s0 {k : Nat} (φ : SigmaB0Form) :
    IsSigmaOrPiB (max 1 k) (.s0 φ) = true := by
  simp [IsSigmaOrPiB, isSigmaB_mono (Nat.le_max_left 1 k) (.s0 φ) rfl]

/-- **All-`k` Second-Order `V^k` Provability of `LI_k` (`vk_proves_liK_exact`):**
For every `k ≥ 1`, every `k`-dimensional second-order `LIKAC0Instance k` has a direct syntactic
proof of its `Σ^B_1` totality sentence `I.totalitySO` in `V^k` (`ViProof k [] [] [I.totalitySO]`),
using `Σ^B_k`-induction over the `k`-alternating game-winning invariant. -/
def vk_proves_liK_exact {k : Nat} (hk : 1 ≤ k) (I : LIKAC0Instance k) :
    ViProof k [] [] [I.totalitySO] := by
  let tot := I.totalitySO
  let sV : Nat := max I.maxAllVar (max I.verForm.maxVar I.stageIdxVar) + 10
  have hMax := likAC0_maxAllVar_ge I
  let φ : SOFormula :=
    altPrefixSOAux I.moveLen (.s0 (I.boardForm.substNum I.sVar (.var sV))) k 0 (Nat.zero_add k)
  have hφRank : IsSigmaB k φ = true :=
    (altPrefixSOAux_rank I.moveLen _ k 0 (Nat.zero_add k)).1 rfl
  have hsb0 : ∀ Z, 0 < Z → I.stageBound.hasStrVar Z = false := fun Z hZ =>
    numTerm_hasStrVar_of_gt _ (by rw [I.stageBound_str0]; omega)
  have hml0 : ∀ (r : Fin k) (Z : Nat), 0 < Z → (I.moveLen r).hasStrVar Z = false := fun r Z hZ =>
    numTerm_hasStrVar_of_gt _ (by rw [I.moveLen_str0 r]; omega)
  have hsubφ : ∀ t : NumTerm, (∀ r : Fin k, t.hasStrVar (r.val + 1) = false) →
      φ.substNum sV t =
        altPrefixSOAux I.moveLen (.s0 ((I.boardForm.substNum I.sVar (.var sV)).substNum sV t))
          k 0 (Nat.zero_add k) := fun t ht =>
    altPrefixSOAux_substNum I.moveLen I.moveLen_closed sV t ht _ k 0 (Nat.zero_add k)
  let jV : Nat := sV + 50
  have hjInit : ∀ r : Fin k, max (I.initMove r).maxVar (I.moveLen r).maxVar < jV := fun r => by
    have := hMax.2.2.2 r; omega
  have hjTerm : ∀ r : Fin k, max (I.termMove r).maxVar (I.moveLen r).maxVar < jV := fun r => by
    have := hMax.2.2.2 r; omega
  let stepSubPrev (r : Fin k) : SigmaB0StrDef := strDefSubstNum (I.stepMove r) I.sVar (.var sV)
  let stepSubNext (r : Fin k) : SigmaB0StrDef :=
    strDefSubstNum (I.stepMove r) I.sVar (.add (.var sV) .one)
  let jS : Nat := (List.finRange k).foldl
    (fun acc r => max acc (max (stepSubPrev r).maxVar (stepSubNext r).maxVar)) jV + 1
  have hjS_ge : jV < jS ∧ ∀ r : Fin k,
      (stepSubPrev r).maxVar < jS ∧ (stepSubNext r).maxVar < jS := by
    have hfold : ∀ (l : List (Fin k)) (init : Nat),
        init ≤ l.foldl (fun acc r => max acc (max (stepSubPrev r).maxVar (stepSubNext r).maxVar)) init ∧
        ∀ r ∈ l, max (stepSubPrev r).maxVar (stepSubNext r).maxVar ≤
          l.foldl (fun acc r => max acc (max (stepSubPrev r).maxVar (stepSubNext r).maxVar)) init := by
      intro l; induction l with
      | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
      | cons a tl ih =>
          intro init
          obtain ⟨h1, h2⟩ := ih (max init (max (stepSubPrev a).maxVar (stepSubNext a).maxVar))
          refine ⟨le_trans (Nat.le_max_left _ _) h1, fun r hr => ?_⟩
          rcases List.mem_cons.mp hr with rfl | htl
          · exact le_trans (Nat.le_max_right _ _) h1
          · exact h2 r htl
    obtain ⟨h1, h2⟩ := hfold (List.finRange k) jV
    refine ⟨by omega, fun r => ?_⟩
    have hm := h2 r (List.mem_finRange r); omega
  -- 1. Base Case: `ViProof k [] [] [φ.substNum sV .zero, tot]`:
  have hbase : ViProof k [] [] [φ.substNum sV .zero, tot] := by
    rw [hsubφ .zero (fun _ => rfl)]
    let rec buildBase : ∀ (rem r : Nat) (h : r + rem = k)
        (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form),
        (∀ q : Fin k, q.val < r → (q.val + 1, I.moveLen q) ∈ L) →
        (∀ p ∈ L, p.1 ≤ r ∧ numTermMaxStrVar p.2 = 0) →
        (∀ q : Fin k, q.val < r → q.val % 2 = 0 →
          SigmaB0Form.bAll jV (I.moveLen q)
            (.iff (.mem (.var jV) (q.val + 1))
              ((I.initMove q).bitForm.substNum (I.initMove q).bitVar (.var jV))) ∈ Γ ∧
          SigmaB0Form.eq (.len (q.val + 1)) (I.moveLen q) ∈ Γ) →
        (∀ γ ∈ Γ, sigmaB0MaxStrVar γ ≤ r) →
        ViProof k L (Γ.map .s0)
          [altPrefixSOAux I.moveLen (.s0 ((I.boardForm.substNum I.sVar (.var sV)).substNum sV .zero))
            rem r h, tot]
      | 0, r, h, L, Γ, hL, _, hDef, _ => by
          dsimp only [altPrefixSOAux]
          have hLk : ∀ q : Fin k, (q.val + 1, I.moveLen q) ∈ L := fun q => hL q (by omega)
          refine viStructR (Δ₁ := [tot, .s0 ((I.boardForm.substNum I.sVar (.var sV)).substNum sV .zero)])
            (fun δ hδ => by
              rcases List.mem_cons.mp hδ with rfl | h'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self) ?_
          refine exPrefix_inst_all I.moveLen I.moveLen_str0 I.verForm hLk k 0 (Nat.zero_add k) ?_
          refine viV0Ext (Γ := Γ) (Δ := [I.verForm, (I.boardForm.substNum I.sVar (.var sV)).substNum sV .zero]) ?_
            (fun γ hγ => List.mem_map.mpr ⟨γ, hγ, rfl⟩)
            (fun δ hδ => by
              rcases List.mem_cons.mp hδ with rfl | h'
              · exact List.mem_cons_self
              · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
          have hiff := v0Ext_substMovesParity_rename true 0 I.moveLen I.initMove I.initMove_len
            (fun q => by have := I.initMove_str q; omega) jV hjInit (Or.inl rfl) Γ
            (fun q hq => by
              have hev : q.val % 2 = 0 := of_decide_eq_true hq
              simpa [Nat.zero_add] using hDef q (by omega) hev)
            k (le_refl k) (I.boardForm.substNum I.sVar .zero)
          rw [renameMovesParityAux_offset0] at hiff
          have hcomp := v0Ext_substNum_comp_var I.sVar sV .zero I.boardForm (by omega)
          let initB := substMovesParity true I.initMove (I.boardForm.substNum I.sVar .zero)
          let b0 := I.boardForm.substNum I.sVar .zero
          have hlem : V0ExtProof [initB.iff b0] [.neg initB, b0] :=
            buildV0ExtTT (v0EnvOf [initB, b0]) 2 [.iff (.atom 0) (.atom 1)] [.neg (.atom 0), .atom 1] rfl
          have hstep1 : V0ExtProof Γ [.neg initB, b0] :=
            v0Cut1 (initB.iff b0) hiff (.struct (fun _ hm => by
                rcases List.mem_singleton.mp hm with rfl; exact List.mem_cons_self)
              (fun _ hm => hm) hlem)
          have hstep2 : V0ExtProof Γ [I.verForm, b0] :=
            .cut (.neg initB)
              (.struct (fun _ hm => hm)
                (fun δ hδ => by
                  rcases List.mem_cons.mp hδ with rfl | h'
                  · exact List.mem_cons_self
                  · rcases List.mem_singleton.mp h' with rfl
                    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hstep1)
              (.struct (fun _ hm => by rcases List.mem_singleton.mp hm with rfl; exact List.mem_cons_self)
                (fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; exact List.mem_cons_self)
                (v0Or31 (a := .neg initB)))
          exact .cut b0
            (.struct (fun _ hm => hm)
              (fun δ hδ => by
                rcases List.mem_cons.mp hδ with rfl | h'
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self) hstep2)
            (.struct (fun _ hm => by rcases List.mem_singleton.mp hm with rfl; exact List.mem_cons_self)
              (fun δ hδ => by
                rcases List.mem_singleton.mp hδ with rfl
                exact List.mem_cons_of_mem _ List.mem_cons_self) hcomp.2)
      | m + 1, r, h, L, Γ, hL, hLle, hDef, hΓmax => by
          dsimp only [altPrefixSOAux]
          let rFin : Fin k := ⟨r, by omega⟩
          by_cases hev : r % 2 = 0
          · simp only [hev, ↓reduceIte]
            let psi := (I.initMove rFin).bitForm.substNum (I.initMove rFin).bitVar (.var jV)
            have hpsiMax : sigmaB0MaxStrVar psi ≤ r := by
              have h1 := sigmaB0MaxStrVar_substNum (I.initMove rFin).bitForm (I.initMove rFin).bitVar (.var jV)
              have h2 : strDefMaxStrVar (I.initMove rFin) ≤ r := I.initMove_str rFin
              unfold strDefMaxStrVar at h2; simp only [numTermMaxStrVar] at h1; dsimp only [psi]; omega
            have hpsiFresh : psi.hasStrVar (r + 1) = false :=
              sigmaB0_hasStrVar_of_gt _ (by omega)
            let defR := SigmaB0Form.bAll jV (I.moveLen rFin) (.iff (.mem (.var jV) (r + 1)) psi)
            let eqR := SigmaB0Form.eq (.len (r + 1)) (I.moveLen rFin)
            have hdefMax : sigmaB0MaxStrVar defR ≤ r + 1 := by
              dsimp only [defR, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0MaxStrVar, numTermMaxStrVar]
              rw [I.moveLen_str0 rFin]; omega
            have heqMax : sigmaB0MaxStrVar eqR ≤ r + 1 := by
              dsimp only [eqR, sigmaB0MaxStrVar, numTermMaxStrVar]; rw [I.moveLen_str0 rFin]; omega
            refine viCut1 (.exStr (r + 1) (I.moveLen rFin) (.s0 defR))
              (isSigmaOrPiB_exStr_s0 _ _)
              (.comp (r + 1) (I.moveLen rFin) psi jV
                (by have := hMax.2.2.2 rFin; omega) (hml0 rFin (r + 1) (by omega)) hpsiFresh) ?_
            refine .exStrL (r + 1) (r + 1) (I.moveLen rFin) (.s0 defR)
              (fun p hp => ⟨by have := (hLle p hp).1; omega,
                numTerm_hasStrVar_of_gt _ (by rw [(hLle p hp).2]; omega)⟩)
              (hml0 rFin (r + 1) (by omega))
              (fun γ hγ => by
                rcases List.mem_map.mp hγ with ⟨g, hg, rfl⟩
                exact sigmaB0_hasStrVar_of_gt _ (by have := hΓmax g hg; omega))
              (fun δ hδ => by
                rcases List.mem_cons.mp hδ with rfl | h'
                · simp [SOFormula.hasFreeStrVar, hml0 ⟨r, by omega⟩ (r + 1) (by omega)]
                · rcases List.mem_singleton.mp h' with rfl
                  exact exPrefixSOAux_hasFreeStrVar_bound I.moveLen I.moveLen_str0 I.verForm
                    (r + 1) k 0 (Nat.zero_add k) (by omega) (by omega))
              (Or.inl rfl) ?_
            dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
            refine viCut1 (.s0 eqR) (isSigmaOrPiB_s0 _)
              (.lenAx (r + 1) (I.moveLen rFin) List.mem_cons_self) ?_
            refine .exStrRename (r + 1) (r + 1) (I.moveLen rFin) _ List.mem_cons_self (Or.inl rfl) ?_
            rw [altPrefixSOAux_renameStr I.moveLen I.moveLen_str0 (r + 1) (r + 1)
                  (Nat.succ_pos r) _ m (r + 1) (by omega) (le_refl _) (fun q hq => by omega),
              sigmaB0RenameStr_self]
            exact buildBase m (r + 1) (by omega) ((r + 1, I.moveLen rFin) :: L) (eqR :: defR :: Γ)
              (fun q hq => by
                by_cases hqr : q.val < r
                · exact List.mem_cons_of_mem _ (hL q hqr)
                · have hqv : q.val = r := by omega
                  have heq : q = rFin := Fin.ext hqv; subst heq; exact List.mem_cons_self)
              (fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨le_refl _, I.moveLen_str0 rFin⟩
                · exact ⟨Nat.le_succ_of_le (hLle p hp').1, (hLle p hp').2⟩)
              (fun q hq hqe => by
                by_cases hqr : q.val < r
                · obtain ⟨a, b⟩ := hDef q hqr hqe
                  exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a),
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b)⟩
                · have hqv : q.val = r := by omega
                  have heq : q = rFin := Fin.ext hqv; subst heq
                  exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩)
              (fun γ hγ => by
                rcases List.mem_cons.mp hγ with rfl | h'
                · exact heqMax
                · rcases List.mem_cons.mp h' with rfl | h''
                  · exact hdefMax
                  · exact Nat.le_succ_of_le (hΓmax γ h''))
          · simp only [hev, ↓reduceIte]
            refine .allStrR (r + 1) (r + 1) (I.moveLen rFin) _
              (fun p hp => ⟨by have := (hLle p hp).1; omega,
                numTerm_hasStrVar_of_gt _ (by rw [(hLle p hp).2]; omega)⟩)
              (hml0 rFin (r + 1) (by omega))
              (fun γ hγ => by
                rcases List.mem_map.mp hγ with ⟨g, hg, rfl⟩
                exact sigmaB0_hasStrVar_of_gt _ (by have := hΓmax g hg; omega))
              (fun δ hδ => by
                rcases List.mem_singleton.mp hδ with rfl
                exact exPrefixSOAux_hasFreeStrVar_bound I.moveLen I.moveLen_str0 I.verForm
                  (r + 1) k 0 (Nat.zero_add k) (by omega) (by omega))
              (Or.inl rfl) ?_
            rw [altPrefixSOAux_renameStr I.moveLen I.moveLen_str0 (r + 1) (r + 1)
                  (Nat.succ_pos r) _ m (r + 1) (by omega) (le_refl _) (fun q hq => by omega),
              sigmaB0RenameStr_self]
            exact buildBase m (r + 1) (by omega) ((r + 1, I.moveLen rFin) :: L) Γ
              (fun q hq => by
                by_cases hqr : q.val < r
                · exact List.mem_cons_of_mem _ (hL q hqr)
                · have hqv : q.val = r := by omega
                  have heq : q = rFin := Fin.ext hqv; subst heq; exact List.mem_cons_self)
              (fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨le_refl _, I.moveLen_str0 rFin⟩
                · exact ⟨Nat.le_succ_of_le (hLle p hp').1, (hLle p hp').2⟩)
              (fun q hq hqe => by
                have hqr : q.val < r := by
                  by_contra hge
                  have heq : q.val = r := by omega
                  rw [heq] at hqe; exact hev hqe
                exact hDef q hqr hqe)
              (fun γ hγ => Nat.le_succ_of_le (hΓmax γ hγ))
    exact buildBase k 0 (Nat.zero_add k) [] [] (fun _ h => by omega) (fun _ h => by cases h)
      (fun _ h => by omega) (fun _ h => by cases h)
  -- 2. Step Case: `ViProof k [] [.s0 (.lt (.var sV) I.stageBound), φ] [φ.substNum sV (.add (.var sV) .one), tot]`:
  have hstep : ViProof k [] [.s0 (.lt (.var sV) I.stageBound), φ]
      [φ.substNum sV (.add (.var sV) .one), tot] := by
    rw [hsubφ (.add (.var sV) .one) (fun _ => rfl)]
    let bPrev := I.boardForm.substNum I.sVar (.var sV)
    let bNext := (I.boardForm.substNum I.sVar (.var sV)).substNum sV (.add (.var sV) .one)
    have hbPrevMax : sigmaB0MaxStrVar bPrev ≤ k := by
      have ha := sigmaB0MaxStrVar_substNum I.boardForm I.sVar (.var sV); have hb := I.boardForm_str
      simp only [numTermMaxStrVar] at ha; dsimp only [bPrev]; omega
    have hbNextMax : sigmaB0MaxStrVar bNext ≤ k := by
      have ha := sigmaB0MaxStrVar_substNum bPrev sV (.add (.var sV) .one)
      simp only [numTermMaxStrVar] at ha; change sigmaB0MaxStrVar (bPrev.substNum sV (.add (.var sV) .one)) ≤ k; omega
    have hrenMax : ∀ (eo : Bool) (m : Nat), m ≤ k → ∀ (ψ : SigmaB0Form), sigmaB0MaxStrVar ψ ≤ k →
        sigmaB0MaxStrVar (renameMovesParityAux eo k m ψ) ≤ k + m := by
      have hren1 : ∀ (a b B : Nat) (ψ : SigmaB0Form), sigmaB0MaxStrVar ψ ≤ B → b ≤ B →
          sigmaB0MaxStrVar (sigmaB0RenameStr a b ψ) ≤ B := by
        have hT : ∀ (a b B : Nat) (t : NumTerm), numTermMaxStrVar t ≤ B → b ≤ B →
            numTermMaxStrVar (numTermRenameStr a b t) ≤ B := by
          intro a b B t ht hb; induction t with
          | zero | one | var _ => exact Nat.zero_le _
          | add _ _ i1 i2 | mul _ _ i1 i2 =>
              simp only [numTermRenameStr, numTermMaxStrVar] at ht ⊢
              exact Nat.max_le.mpr ⟨i1 (by omega), i2 (by omega)⟩
          | len Z =>
              dsimp only [numTermRenameStr, numTermMaxStrVar] at ht ⊢
              by_cases h : Z = a <;> simp [h, numTermMaxStrVar] <;> omega
        intro a b B ψ hψ hb; induction ψ with
        | eq _ _ | le _ _ | lt _ _ =>
            simp only [sigmaB0RenameStr, sigmaB0MaxStrVar] at hψ ⊢
            exact Nat.max_le.mpr ⟨hT a b B _ (by omega) hb, hT a b B _ (by omega) hb⟩
        | mem t Z =>
            dsimp only [sigmaB0RenameStr, sigmaB0MaxStrVar] at hψ ⊢
            by_cases h : Z = a
            · simp only [h, ↓reduceIte, sigmaB0MaxStrVar]
              exact Nat.max_le.mpr ⟨hT a b B t (by omega) hb, hb⟩
            · simp only [h, ↓reduceIte, sigmaB0MaxStrVar]
              exact Nat.max_le.mpr ⟨hT a b B t (by omega) hb, by omega⟩
        | const _ => exact Nat.zero_le _
        | neg _ ih => exact ih hψ
        | and _ _ i1 i2 | or _ _ i1 i2 =>
            simp only [sigmaB0RenameStr, sigmaB0MaxStrVar] at hψ ⊢
            exact Nat.max_le.mpr ⟨i1 (by omega), i2 (by omega)⟩
        | bAll _ _ _ ih | bEx _ _ _ ih =>
            simp only [sigmaB0RenameStr, sigmaB0MaxStrVar] at hψ ⊢
            exact Nat.max_le.mpr ⟨hT a b B _ (by omega) hb, ih (by omega)⟩
      intro eo m; induction m with
      | zero => intro _ ψ hψ; exact hψ
      | succ m ih =>
          intro hm ψ hψ; dsimp only [renameMovesParityAux]
          by_cases hp : decide (m % 2 = 0) = eo
          · simp only [hp, ↓reduceIte]
            rw [← renameMovesParityAux_comm_step eo k (m + 1) (k + m + 1) (by omega) m (Nat.lt_succ_self m)
              (fun q hq => by omega)]
            exact hren1 (m + 1) (k + m + 1) (k + m + 1) _
              (le_trans (ih (Nat.le_of_succ_le hm) ψ hψ) (Nat.le_succ _)) (le_refl _)
          · simp only [hp, ↓reduceIte]
            exact le_trans (ih (Nat.le_of_succ_le hm) ψ hψ) (Nat.le_succ _)
    let stepDef (r : Fin k) : SigmaB0StrDef :=
      if r.val % 2 = 0 then stepSubNext r else stepSubPrev r
    let rec buildStep : ∀ (rem r : Nat) (h : r + rem = k)
        (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form),
        (∀ q : Fin k, q.val < r → (q.val + 1, I.moveLen q) ∈ L ∧ (k + q.val + 1, I.moveLen q) ∈ L) →
        (∀ p ∈ L, (p.1 ≤ r ∨ (k + 1 ≤ p.1 ∧ p.1 ≤ k + r)) ∧ numTermMaxStrVar p.2 = 0) →
        SigmaB0Form.lt (.var sV) I.stageBound ∈ Γ →
        (∀ q : Fin k, q.val < r →
          SigmaB0Form.bAll jS (I.moveLen q)
            (.iff (.mem (.var jS) (k + q.val + 1))
              ((stepDef q).bitForm.substNum (stepDef q).bitVar (.var jS))) ∈ Γ ∧
          SigmaB0Form.eq (.len (k + q.val + 1)) (I.moveLen q) ∈ Γ) →
        (∀ γ ∈ Γ, ∀ Z, (r < Z ∧ Z ≤ k) ∨ k + r < Z → γ.hasStrVar Z = false) →
        ViProof k L
          (altPrefixSOAux I.moveLen (.s0 (renameMovesParityAux false k r bPrev)) rem r h :: Γ.map .s0)
          [altPrefixSOAux I.moveLen (.s0 (renameMovesParityAux true k r bNext)) rem r h, tot]
      | 0, r, h, L, Γ, hL, _, hLtMem, hDef, _ => by
          dsimp only [altPrefixSOAux]
          have hrk : r = k := by omega
          subst r
          have hLk : ∀ q : Fin k, (q.val + 1, I.moveLen q) ∈ L := fun q => (hL q q.isLt).1
          refine viStructR (Δ₁ := [tot, .s0 (renameMovesParityAux true k k bNext)])
            (fun δ hδ => by
              rcases List.mem_cons.mp hδ with rfl | h'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self) ?_
          refine exPrefix_inst_all I.moveLen I.moveLen_str0 I.verForm hLk k 0 (Nat.zero_add k) ?_
          refine viV0Ext (Γ := renameMovesParityAux false k k bPrev :: Γ)
            (Δ := [I.verForm, renameMovesParityAux true k k bNext]) ?_
            (fun γ hγ => by
              rcases List.mem_cons.mp hγ with rfl | h'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨γ, h', rfl⟩))
            (fun δ hδ => by
              rcases List.mem_cons.mp hδ with rfl | h'
              · exact List.mem_cons_self
              · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
          let Γall := renameMovesParityAux false k k bPrev :: Γ
          have hSubPrevLen : ∀ q : Fin k, (stepSubPrev q).lenTerm = I.moveLen q := fun q => by
            dsimp only [stepSubPrev]
            rw [strDefSubstNum_lenTerm_closed _ _ _ (I.stepMove_len q ▸ I.moveLen_closed q), I.stepMove_len q]
          have hSubNextLen : ∀ q : Fin k, (stepSubNext q).lenTerm = I.moveLen q := fun q => by
            dsimp only [stepSubNext]
            rw [strDefSubstNum_lenTerm_closed _ _ _ (I.stepMove_len q ▸ I.moveLen_closed q), I.stepMove_len q]
          have hPrevIff := v0Ext_substMovesParity_rename false k I.moveLen stepSubPrev hSubPrevLen
            (fun q => le_trans (strDefMaxStrVar_substNum _ _ _ rfl) (I.stepMove_str q))
            jS (fun q => Nat.max_lt.mpr ⟨(hjS_ge.2 q).1, by have := hMax.2.2.2 q; have := hjS_ge.1; omega⟩)
            (Or.inr (le_refl k)) Γall
            (fun q hq => by
              have hodd : q.val % 2 ≠ 0 := by intro he; rw [decide_eq_true he] at hq; cases hq
              obtain ⟨a, b⟩ := hDef q q.isLt
              dsimp only [stepDef] at a; simp only [hodd, ↓reduceIte] at a
              exact ⟨List.mem_cons_of_mem _ a, List.mem_cons_of_mem _ b⟩)
            k (le_refl k) bPrev
          have hNextIff := v0Ext_substMovesParity_rename true k I.moveLen stepSubNext hSubNextLen
            (fun q => le_trans (strDefMaxStrVar_substNum _ _ _ rfl) (I.stepMove_str q))
            jS (fun q => Nat.max_lt.mpr ⟨(hjS_ge.2 q).2, by have := hMax.2.2.2 q; have := hjS_ge.1; omega⟩)
            (Or.inr (le_refl k)) Γall
            (fun q hq => by
              have hev : q.val % 2 = 0 := of_decide_eq_true hq
              obtain ⟨a, b⟩ := hDef q q.isLt
              dsimp only [stepDef] at a; simp only [hev, ↓reduceIte] at a
              exact ⟨List.mem_cons_of_mem _ a, List.mem_cons_of_mem _ b⟩)
            k (le_refl k) (I.boardForm.substNum I.sVar (.add (.var sV) .one))
          have hNextShape :
              V0ExtProof [renameMovesParityAux true k k
                  (I.boardForm.substNum I.sVar (.add (.var sV) .one))]
                [renameMovesParityAux true k k bNext] := by
            have hren_s : ∀ (eo : Bool) (m : Nat) (x : Nat) (t : NumTerm) (ψ : SigmaB0Form),
                t.hasStrVar 0 = false → (∀ q < m, t.hasStrVar (q + 1) = false) →
                renameMovesParityAux eo k m (ψ.substNum x t) =
                  (renameMovesParityAux eo k m ψ).substNum x t := by
              intro eo m; induction m with
              | zero => intro _ _ _ _ _; rfl
              | succ m ih =>
                  intro x t ψ ht0 htm; dsimp only [renameMovesParityAux]
                  by_cases hp : decide (m % 2 = 0) = eo
                  · simp only [hp, ↓reduceIte]
                    rw [sigmaB0RenameStr_substNum,
                      numTermRenameStr_unused (m + 1) (k + m + 1) t (htm m (Nat.lt_succ_self m)),
                      ih x t _ ht0 (fun q hq => htm q (Nat.lt_succ_of_lt hq))]
                  · simp only [hp, ↓reduceIte]
                    exact ih x t ψ ht0 (fun q hq => htm q (Nat.lt_succ_of_lt hq))
            rw [hren_s true k I.sVar (.add (.var sV) .one) I.boardForm rfl (fun _ _ => rfl)]
            dsimp only [bNext, bPrev]
            rw [hren_s true k sV (.add (.var sV) .one) _ rfl (fun _ _ => rfl),
              hren_s true k I.sVar (.var sV) I.boardForm rfl (fun _ _ => rfl)]
            have hmR : (renameMovesParityAux true k k I.boardForm).maxVar = I.boardForm.maxVar := by
              have hrm : ∀ (m : Nat) (ψ : SigmaB0Form), (renameMovesParityAux true k m ψ).maxVar = ψ.maxVar := by
                intro m; induction m with
                | zero => intro _; rfl
                | succ m ih =>
                    intro ψ; dsimp only [renameMovesParityAux]; rw [ih]
                    split
                    · exact sigmaB0RenameStr_maxVar_eq _ _ ψ
                    · rfl
              exact hrm k I.boardForm
            exact (v0Ext_substNum_comp_var I.sVar sV (.add (.var sV) .one)
              (renameMovesParityAux true k k I.boardForm) (by omega)).2
          let pSV := substMovesParity false stepSubPrev bPrev
          let nSV := substMovesParity true stepSubNext (I.boardForm.substNum I.sVar (.add (.var sV) .one))
          let pIV := substMovesParity false
            (fun q => strDefSubstNum (I.stepMove q) I.sVar (.var I.stageIdxVar))
            (I.boardForm.substNum I.sVar (.var I.stageIdxVar))
          let nIV := substMovesParity true
            (fun q => strDefSubstNum (I.stepMove q) I.sVar (.add (.var I.stageIdxVar) .one))
            (I.boardForm.substNum I.sVar (.add (.var I.stageIdxVar) .one))
          have hPrevSV : V0ExtProof Γall [pSV] :=
            v0Cut1 (pSV.iff (renameMovesParityAux false k k bPrev)) hPrevIff
              (.struct (fun γ hγ => by
                  rcases List.mem_cons.mp hγ with rfl | h'
                  · exact List.mem_cons_self
                  · rcases List.mem_singleton.mp h' with rfl
                    exact List.mem_cons_of_mem _ List.mem_cons_self)
                (fun _ hm => hm)
                (buildV0ExtTT (v0EnvOf [pSV, renameMovesParityAux false k k bPrev]) 2
                  [.iff (.atom 0) (.atom 1), .atom 1] [.atom 0] rfl))
          have hNextSVToGoal : V0ExtProof (nSV :: Γall) [renameMovesParityAux true k k bNext] :=
            v0Cut1 (nSV.iff (renameMovesParityAux true k k (I.boardForm.substNum I.sVar (.add (.var sV) .one))))
              (.struct (fun γ hγ => List.mem_cons_of_mem _ hγ) (fun _ hm => hm) hNextIff)
              (v0Cut1 (renameMovesParityAux true k k (I.boardForm.substNum I.sVar (.add (.var sV) .one)))
                (.struct (fun γ hγ => by
                    rcases List.mem_cons.mp hγ with rfl | h'
                    · exact List.mem_cons_self
                    · rcases List.mem_singleton.mp h' with rfl
                      exact List.mem_cons_of_mem _ List.mem_cons_self)
                  (fun _ hm => hm)
                  (buildV0ExtTT
                    (v0EnvOf [nSV, renameMovesParityAux true k k
                      (I.boardForm.substNum I.sVar (.add (.var sV) .one))]) 2
                    [.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl))
                (.struct (fun γ hγ => by
                    rcases List.mem_singleton.mp hγ with rfl; exact List.mem_cons_self)
                  (fun _ hm => hm) hNextShape))
          have hSubStep : V0ExtProof [pSV, .neg nSV]
              [(SigmaB0Form.and pIV (.neg nIV)).substNum I.stageIdxVar (.var sV)] := by
            have hshP : SameArithShapeEnv []
                (updateEnv NumTerm.var I.stageIdxVar (.var sV)) NumTerm.var pIV pSV := by
              refine sameArithNat_to_env fun ρ L => ?_
              refine sameArithNat_substMovesParity false _ _
                (fun q => by
                  rw [strDefSubstNum_lenTerm_closed _ _ _ (I.stepMove_len q ▸ I.moveLen_closed q),
                    strDefSubstNum_lenTerm_closed _ _ _ (I.stepMove_len q ▸ I.moveLen_closed q)])
                (fun q => by
                  rw [strDefSubstNum_lenTerm_closed _ _ _ (I.stepMove_len q ▸ I.moveLen_closed q),
                    I.stepMove_len q]
                  exact I.moveLen_closed q) _ _ _ _
                (fun q L' n => sameArithNat_strDefSubstNum (I.stepMove q) I.sVar
                  (.var I.stageIdxVar) (.var sV) _ _ L' n
                  (fun v hv _ _ => by
                    have hvm := hMax.2.2.2 q
                    have hvne : v ≠ I.stageIdxVar := by
                      dsimp only [LIKAC0Instance.stageIdxVar, SigmaB0StrDef.maxVar] at hvm ⊢; omega
                    simp [updateEnv, hvne, NumTerm.evalLen])
                  (by simp [updateEnv, NumTerm.evalLen]))
                (fun L' => sameArithNat_substNum I.sVar I.sVar (.var I.stageIdxVar) (.var sV) _ _ _ _ L'
                  (sameArithNat_refl L' I.boardForm _ _ fun v hv => by
                    have hvne : v ≠ I.stageIdxVar := by dsimp only [LIKAC0Instance.stageIdxVar]; omega
                    by_cases hvs : v = I.sVar
                    · subst hvs; simp [updateEnv, NumTerm.evalLen]
                    · simp [updateEnv, hvs, hvne, NumTerm.evalLen])) k (le_refl k) L
            have hshN : SameArithShapeEnv []
                (updateEnv NumTerm.var I.stageIdxVar (.var sV)) NumTerm.var nIV nSV := by
              refine sameArithNat_to_env fun ρ L => ?_
              refine sameArithNat_substMovesParity true _ _
                (fun q => by
                  rw [strDefSubstNum_lenTerm_closed _ _ _ (I.stepMove_len q ▸ I.moveLen_closed q),
                    strDefSubstNum_lenTerm_closed _ _ _ (I.stepMove_len q ▸ I.moveLen_closed q)])
                (fun q => by
                  rw [strDefSubstNum_lenTerm_closed _ _ _ (I.stepMove_len q ▸ I.moveLen_closed q),
                    I.stepMove_len q]
                  exact I.moveLen_closed q) _ _ _ _
                (fun q L' n => sameArithNat_strDefSubstNum (I.stepMove q) I.sVar
                  (.add (.var I.stageIdxVar) .one) (.add (.var sV) .one) _ _ L' n
                  (fun v hv _ _ => by
                    have hvm := hMax.2.2.2 q
                    have hvne : v ≠ I.stageIdxVar := by
                      dsimp only [LIKAC0Instance.stageIdxVar, SigmaB0StrDef.maxVar] at hvm ⊢; omega
                    simp [updateEnv, hvne, NumTerm.evalLen])
                  (by simp [updateEnv, NumTerm.evalLen]))
                (fun L' => sameArithNat_substNum I.sVar I.sVar
                  (.add (.var I.stageIdxVar) .one) (.add (.var sV) .one) _ _ _ _ L'
                  (sameArithNat_refl L' I.boardForm _ _ fun v hv => by
                    have hvne : v ≠ I.stageIdxVar := by dsimp only [LIKAC0Instance.stageIdxVar]; omega
                    by_cases hvs : v = I.sVar
                    · subst hvs; simp [updateEnv, NumTerm.evalLen]
                    · simp [updateEnv, hvs, hvne, NumTerm.evalLen])) k (le_refl k) L
            have hsh := v0SubstShape I.stageIdxVar (.var sV) (.and pIV (.neg nIV)) (.and pSV (.neg nSV)) ⟨hshP, hshN⟩
            exact v0Cut1 (.and pSV (.neg nSV))
              (.andR _ _ (.struct (fun _ hm => by rcases List.mem_singleton.mp hm with rfl; exact List.mem_cons_self)
                  (fun _ hm => hm) (.ax pSV))
                (.struct (fun _ hm => by
                    rcases List.mem_singleton.mp hm with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
                  (fun _ hm => hm) (.ax (.neg nSV))))
              (.struct (fun _ hm => by rcases List.mem_singleton.mp hm with rfl; exact List.mem_cons_self)
                (fun _ hm => hm) hsh.2)
          have hNegToVer : V0ExtProof (.neg nSV :: pSV :: Γall) [I.verForm] := by
            dsimp only [LIKAC0Instance.verForm]
            refine .orR₂ _ _ (.orR₁ _ _ ?_)
            refine .struct (fun γ hγ => by
                rcases List.mem_cons.mp hγ with rfl | h'
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hLtMem))
                · exact h') (fun _ hm => hm)
              (.bExR I.stageIdxVar I.stageBound (.var sV) _
                (.struct (fun γ hγ => by
                    rcases List.mem_cons.mp hγ with rfl | h'
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self)
                  (fun _ hm => hm) hSubStep))
          exact v0Cut1 pSV hPrevSV
            (.cut nSV
              (.cut (.neg nSV)
                (.struct (Γ := []) (Δ := [.neg nSV, nSV])
                  (fun _ hm => absurd hm List.not_mem_nil)
                  (fun δ hδ => by
                    rcases List.mem_cons.mp hδ with rfl | h'
                    · exact List.mem_cons_self
                    · rcases List.mem_singleton.mp h' with rfl
                      exact List.mem_cons_of_mem _ List.mem_cons_self)
                  (buildV0ExtTT (v0EnvOf [nSV]) 1 [] [.neg (.atom 0), .atom 0] rfl))
                (.struct (fun γ hγ => hγ)
                  (fun δ hδ => by
                    rcases List.mem_singleton.mp hδ with rfl
                    exact List.mem_cons_of_mem _ List.mem_cons_self)
                  hNegToVer))
              (.struct (fun γ hγ => by
                  rcases List.mem_cons.mp hγ with rfl | h'
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
                (fun δ hδ => by
                  rcases List.mem_singleton.mp hδ with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
                hNextSVToGoal))
      | m + 1, r, h, L, Γ, hL, hLle, hLtMem, hDef, hΓfree => by
          dsimp only [altPrefixSOAux]
          let rFin : Fin k := ⟨r, by omega⟩
          let psi := (stepDef rFin).bitForm.substNum (stepDef rFin).bitVar (.var jS)
          have hpsiMax : sigmaB0MaxStrVar psi ≤ r + 1 := by
            have h1 := sigmaB0MaxStrVar_substNum (stepDef rFin).bitForm (stepDef rFin).bitVar (.var jS)
            have h2 : strDefMaxStrVar (stepDef rFin) ≤ r + 1 := by
              dsimp only [stepDef]; split <;>
                exact le_trans (strDefMaxStrVar_substNum _ _ _ rfl) (I.stepMove_str rFin)
            unfold strDefMaxStrVar at h2; simp only [numTermMaxStrVar] at h1; dsimp only [psi]; omega
          have hpsiFresh : psi.hasStrVar (k + r + 1) = false := sigmaB0_hasStrVar_of_gt _ (by omega)
          let defR := SigmaB0Form.bAll jS (I.moveLen rFin) (.iff (.mem (.var jS) (k + r + 1)) psi)
          let eqR := SigmaB0Form.eq (.len (k + r + 1)) (I.moveLen rFin)
          have hdefFree : ∀ Z, (r + 1 < Z ∧ Z ≤ k) ∨ k + (r + 1) < Z → defR.hasStrVar Z = false := by
            intro Z hZ
            have hmlZ : (I.moveLen rFin).hasStrVar Z = false := hml0 rFin Z (by rcases hZ with ⟨a, _⟩ | b <;> omega)
            have hne : Z ≠ k + r + 1 := by rcases hZ with ⟨a, b⟩ | c <;> omega
            have hne' : k + r + 1 ≠ Z := hne.symm
            have hpZ : psi.hasStrVar Z = false := sigmaB0_hasStrVar_of_gt _ (by rcases hZ with ⟨a, b⟩ | c <;> omega)
            simp [defR, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar,
              hmlZ, hne, hne', hpZ]
          have heqFree : ∀ Z, (r + 1 < Z ∧ Z ≤ k) ∨ k + (r + 1) < Z → eqR.hasStrVar Z = false := by
            intro Z hZ
            have hmlZ : (I.moveLen rFin).hasStrVar Z = false := hml0 rFin Z (by rcases hZ with ⟨a, _⟩ | b <;> omega)
            have hne : Z ≠ k + r + 1 := by rcases hZ with ⟨a, b⟩ | c <;> omega
            have hne' : k + r + 1 ≠ Z := hne.symm
            simp [eqR, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hmlZ, hne, hne']
          have htotFree : ∀ Z, (r < Z ∧ Z ≤ k) ∨ k + r < Z → tot.hasFreeStrVar Z = false := by
            intro Z hZ
            rcases hZ with ⟨h1, h2⟩ | h3
            · exact exPrefixSOAux_hasFreeStrVar_bound I.moveLen I.moveLen_str0 I.verForm Z k 0 (Nat.zero_add k)
                (by omega) h2
            · exact exPrefixSOAux_hasFreeStrVar I.moveLen I.moveLen_str0 I.verForm Z k 0 (Nat.zero_add k)
                (fun q _ => by omega) (by omega)
                (sigmaB0_hasStrVar_of_gt _ (lt_of_le_of_lt (likAC0_verForm_maxStrVar I) (by omega)))
          have hPrevFreeKR :
              (altPrefixSOAux I.moveLen (.s0 (renameMovesParityAux false k r bPrev))
                m (r + 1) (by omega)).hasFreeStrVar (k + r + 1) = false :=
            altPrefixSOAux_hasFreeStrVar_gt I.moveLen I.moveLen_str0 _ (k + r + 1) (by omega)
              (sigmaB0_hasStrVar_of_gt _
                (lt_of_le_of_lt (hrenMax false r (by omega) bPrev hbPrevMax) (by omega)))
              m (r + 1) (by omega)
          have hNextFreeKR :
              (altPrefixSOAux I.moveLen (.s0 (renameMovesParityAux true k r bNext))
                m (r + 1) (by omega)).hasFreeStrVar (k + r + 1) = false :=
            altPrefixSOAux_hasFreeStrVar_gt I.moveLen I.moveLen_str0 _ (k + r + 1) (by omega)
              (sigmaB0_hasStrVar_of_gt _
                (lt_of_le_of_lt (hrenMax true r (by omega) bNext hbNextMax) (by omega)))
              m (r + 1) (by omega)
          have hPrevBoundKR :
              (altPrefixSOAux I.moveLen (.s0 (renameMovesParityAux false k r bPrev))
                m (r + 1) (by omega)).hasBoundStrVar (k + r + 1) = false :=
            altPrefixSOAux_hasBoundStrVar_gt I.moveLen _ (k + r + 1) (by omega) m (r + 1) (by omega)
          have hNextBoundKR :
              (altPrefixSOAux I.moveLen (.s0 (renameMovesParityAux true k r bNext))
                m (r + 1) (by omega)).hasBoundStrVar (k + r + 1) = false :=
            altPrefixSOAux_hasBoundStrVar_gt I.moveLen _ (k + r + 1) (by omega) m (r + 1) (by omega)
          have hLstep : ∀ p ∈ ((k + r + 1, I.moveLen rFin) :: (r + 1, I.moveLen rFin) :: L),
              (p.1 ≤ r + 1 ∨ (k + 1 ≤ p.1 ∧ p.1 ≤ k + (r + 1))) ∧ numTermMaxStrVar p.2 = 0 := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | h'
            · exact ⟨Or.inr (by omega), I.moveLen_str0 rFin⟩
            · rcases List.mem_cons.mp h' with rfl | h''
              · exact ⟨Or.inl (by omega), I.moveLen_str0 rFin⟩
              · exact ⟨by rcases (hLle p h'').1 with h1 | ⟨h1, h2⟩; left; omega; right; omega, (hLle p h'').2⟩
          by_cases hev : r % 2 = 0
          · simp only [hev, ↓reduceIte]
            refine .exStrL (r + 1) (r + 1) (I.moveLen rFin) _
              (fun p hp => ⟨by rcases (hLle p hp).1 with h1 | ⟨h1, h2⟩ <;> omega,
                numTerm_hasStrVar_of_gt _ (by rw [(hLle p hp).2]; omega)⟩)
              (hml0 rFin (r + 1) (by omega))
              (fun γ hγ => by
                rcases List.mem_map.mp hγ with ⟨g, hg, rfl⟩
                exact hΓfree g hg (r + 1) (Or.inl ⟨by omega, by omega⟩))
              (fun δ hδ => by
                rcases List.mem_cons.mp hδ with rfl | h'
                · simp [SOFormula.hasFreeStrVar, hml0 ⟨r, by omega⟩ (r + 1) (by omega)]
                · rcases List.mem_singleton.mp h' with rfl; exact htotFree (r + 1) (Or.inl ⟨by omega, by omega⟩))
              (Or.inl rfl) ?_
            rw [altPrefixSOAux_renameStr I.moveLen I.moveLen_str0 (r + 1) (r + 1)
                  (Nat.succ_pos r) _ m (r + 1) (by omega) (le_refl _) (fun q hq => by omega),
              sigmaB0RenameStr_self]
            refine viCut1 (.exStr (k + r + 1) (I.moveLen rFin) (.s0 defR))
              (isSigmaOrPiB_exStr_s0 _ _)
              (.comp (k + r + 1) (I.moveLen rFin) psi jS
                (by have := hMax.2.2.2 rFin; have := hjS_ge.1; omega)
                (hml0 rFin (k + r + 1) (by omega)) hpsiFresh) ?_
            refine .exStrL (k + r + 1) (k + r + 1) (I.moveLen rFin) (.s0 defR)
              (fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨by omega, hml0 rFin (k + r + 1) (by omega)⟩
                · exact ⟨by rcases (hLle p hp').1 with h1 | ⟨h1, h2⟩ <;> omega,
                    numTerm_hasStrVar_of_gt _ (by rw [(hLle p hp').2]; omega)⟩)
              (hml0 rFin (k + r + 1) (by omega))
              (fun γ hγ => by
                rcases List.mem_cons.mp hγ with rfl | h'
                · exact hPrevFreeKR
                · rcases List.mem_map.mp h' with ⟨g, hg, rfl⟩; exact hΓfree g hg (k + r + 1) (Or.inr (by omega)))
              (fun δ hδ => by
                rcases List.mem_cons.mp hδ with rfl | h'
                · simp [SOFormula.hasFreeStrVar, hml0 ⟨r, by omega⟩ (k + r + 1) (by omega),
                    show k + r + 1 ≠ r + 1 from by omega, hNextFreeKR]
                · rcases List.mem_singleton.mp h' with rfl; exact htotFree (k + r + 1) (Or.inr (by omega)))
              (Or.inl rfl) ?_
            dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
            refine viCut1 (.s0 eqR) (isSigmaOrPiB_s0 _)
              (.lenAx (k + r + 1) (I.moveLen rFin) List.mem_cons_self) ?_
            refine .exStrRename (r + 1) (k + r + 1) (I.moveLen rFin) _ List.mem_cons_self
              (Or.inr hNextBoundKR) ?_
            rw [altPrefixSOAux_renameStr I.moveLen I.moveLen_str0 (r + 1) (k + r + 1)
              (Nat.succ_pos r) _ m (r + 1) (by omega) (le_refl _) (fun q hq => by omega)]
            have hNextEq : sigmaB0RenameStr (r + 1) (k + r + 1) (renameMovesParityAux true k r bNext) =
                renameMovesParityAux true k (r + 1) bNext := by
              dsimp only [renameMovesParityAux]; simp only [decide_eq_true hev, ↓reduceIte]
              exact renameMovesParityAux_comm_step true k (r + 1) (k + r + 1) (by omega) r
                (Nat.lt_succ_self r) (fun q hq => by omega) bNext
            have hPrevEq : renameMovesParityAux false k (r + 1) bPrev =
                renameMovesParityAux false k r bPrev := by
              dsimp only [renameMovesParityAux]; simp [hev]
            rw [hNextEq, ← hPrevEq]
            refine viStructL (Γ₁ := altPrefixSOAux I.moveLen (.s0 (renameMovesParityAux false k (r + 1) bPrev))
                m (r + 1) (by omega) :: (eqR :: defR :: Γ).map .s0)
              (fun γ hγ => by
                rcases List.mem_cons.mp hγ with rfl | h'
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · rcases List.mem_cons.mp h' with rfl | h''
                  · exact List.mem_cons_self
                  · rcases List.mem_cons.mp h'' with rfl | h'''
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'''))) ?_
            exact buildStep m (r + 1) (by omega) ((k + r + 1, I.moveLen rFin) :: (r + 1, I.moveLen rFin) :: L)
              (eqR :: defR :: Γ)
              (fun q hq => by
                by_cases hqr : q.val < r
                · obtain ⟨a, b⟩ := hL q hqr
                  exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a),
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b)⟩
                · have hqv : q.val = r := by omega
                  have heq : q = rFin := Fin.ext hqv; subst heq
                  exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩)
              hLstep
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hLtMem))
              (fun q hq => by
                by_cases hqr : q.val < r
                · obtain ⟨a, b⟩ := hDef q hqr
                  exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a),
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b)⟩
                · have hqv : q.val = r := by omega
                  have heq : q = rFin := Fin.ext hqv; subst heq
                  exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩)
              (fun γ hγ Z hZ => by
                rcases List.mem_cons.mp hγ with rfl | h'
                · exact heqFree Z hZ
                · rcases List.mem_cons.mp h' with rfl | h''
                  · exact hdefFree Z hZ
                  · exact hΓfree γ h'' Z (by rcases hZ with ⟨a, b⟩ | c; left; omega; right; omega))
          · simp only [hev, ↓reduceIte]
            refine .allStrR (r + 1) (r + 1) (I.moveLen rFin) _
              (fun p hp => ⟨by rcases (hLle p hp).1 with h1 | ⟨h1, h2⟩ <;> omega,
                numTerm_hasStrVar_of_gt _ (by rw [(hLle p hp).2]; omega)⟩)
              (hml0 rFin (r + 1) (by omega))
              (fun γ hγ => by
                rcases List.mem_cons.mp hγ with rfl | h'
                · simp [SOFormula.hasFreeStrVar, hml0 ⟨r, by omega⟩ (r + 1) (by omega)]
                · rcases List.mem_map.mp h' with ⟨g, hg, rfl⟩; exact hΓfree g hg (r + 1) (Or.inl ⟨by omega, by omega⟩))
              (fun δ hδ => by
                rcases List.mem_singleton.mp hδ with rfl; exact htotFree (r + 1) (Or.inl ⟨by omega, by omega⟩))
              (Or.inl rfl) ?_
            rw [altPrefixSOAux_renameStr I.moveLen I.moveLen_str0 (r + 1) (r + 1)
                  (Nat.succ_pos r) _ m (r + 1) (by omega) (le_refl _) (fun q hq => by omega),
              sigmaB0RenameStr_self]
            refine viCut1 (.exStr (k + r + 1) (I.moveLen rFin) (.s0 defR))
              (isSigmaOrPiB_exStr_s0 _ _)
              (.comp (k + r + 1) (I.moveLen rFin) psi jS
                (by have := hMax.2.2.2 rFin; have := hjS_ge.1; omega)
                (hml0 rFin (k + r + 1) (by omega)) hpsiFresh) ?_
            refine .exStrL (k + r + 1) (k + r + 1) (I.moveLen rFin) (.s0 defR)
              (fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨by omega, hml0 rFin (k + r + 1) (by omega)⟩
                · exact ⟨by rcases (hLle p hp').1 with h1 | ⟨h1, h2⟩ <;> omega,
                    numTerm_hasStrVar_of_gt _ (by rw [(hLle p hp').2]; omega)⟩)
              (hml0 rFin (k + r + 1) (by omega))
              (fun γ hγ => by
                rcases List.mem_cons.mp hγ with rfl | h'
                · simp [SOFormula.hasFreeStrVar, hml0 ⟨r, by omega⟩ (k + r + 1) (by omega),
                    show k + r + 1 ≠ r + 1 from by omega, hPrevFreeKR]
                · rcases List.mem_map.mp h' with ⟨g, hg, rfl⟩; exact hΓfree g hg (k + r + 1) (Or.inr (by omega)))
              (fun δ hδ => by
                rcases List.mem_cons.mp hδ with rfl | h'
                · exact hNextFreeKR
                · rcases List.mem_singleton.mp h' with rfl; exact htotFree (k + r + 1) (Or.inr (by omega)))
              (Or.inl rfl) ?_
            dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
            refine viCut1 (.s0 eqR) (isSigmaOrPiB_s0 _)
              (.lenAx (k + r + 1) (I.moveLen rFin) List.mem_cons_self) ?_
            refine viStructL (Γ₁ := .allStr (r + 1) (I.moveLen rFin)
                (altPrefixSOAux I.moveLen (.s0 (renameMovesParityAux false k r bPrev)) m (r + 1) (by omega)) ::
                (eqR :: defR :: Γ).map .s0)
              (fun γ hγ => by
                rcases List.mem_cons.mp hγ with rfl | h'
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · rcases List.mem_cons.mp h' with rfl | h''
                  · exact List.mem_cons_self
                  · rcases List.mem_cons.mp h'' with rfl | h'''
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'''))) ?_
            refine .allStrRename (r + 1) (k + r + 1) (I.moveLen rFin) _ List.mem_cons_self
              (Or.inr hPrevBoundKR) ?_
            rw [altPrefixSOAux_renameStr I.moveLen I.moveLen_str0 (r + 1) (k + r + 1)
              (Nat.succ_pos r) _ m (r + 1) (by omega) (le_refl _) (fun q hq => by omega)]
            have hPrevEq : sigmaB0RenameStr (r + 1) (k + r + 1) (renameMovesParityAux false k r bPrev) =
                renameMovesParityAux false k (r + 1) bPrev := by
              dsimp only [renameMovesParityAux]; simp only [decide_eq_false hev, ↓reduceIte]
              exact renameMovesParityAux_comm_step false k (r + 1) (k + r + 1) (by omega) r
                (Nat.lt_succ_self r) (fun q hq => by omega) bPrev
            have hNextEq : renameMovesParityAux true k (r + 1) bNext =
                renameMovesParityAux true k r bNext := by
              dsimp only [renameMovesParityAux]; simp [hev]
            rw [hPrevEq, ← hNextEq]
            exact buildStep m (r + 1) (by omega) ((k + r + 1, I.moveLen rFin) :: (r + 1, I.moveLen rFin) :: L)
              (eqR :: defR :: Γ)
              (fun q hq => by
                by_cases hqr : q.val < r
                · obtain ⟨a, b⟩ := hL q hqr
                  exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a),
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b)⟩
                · have hqv : q.val = r := by omega
                  have heq : q = rFin := Fin.ext hqv; subst heq
                  exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩)
              hLstep
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hLtMem))
              (fun q hq => by
                by_cases hqr : q.val < r
                · obtain ⟨a, b⟩ := hDef q hqr
                  exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a),
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b)⟩
                · have hqv : q.val = r := by omega
                  have heq : q = rFin := Fin.ext hqv; subst heq
                  exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩)
              (fun γ hγ Z hZ => by
                rcases List.mem_cons.mp hγ with rfl | h'
                · exact heqFree Z hZ
                · rcases List.mem_cons.mp h' with rfl | h''
                  · exact hdefFree Z hZ
                  · exact hΓfree γ h'' Z (by rcases hZ with ⟨a, b⟩ | c; left; omega; right; omega))
    refine viStructL (Γ₁ := [φ, .s0 (.lt (.var sV) I.stageBound)])
      (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self) ?_
    exact buildStep k 0 (Nat.zero_add k) [] [.lt (.var sV) I.stageBound]
      (fun _ h => by omega) (fun _ h => by cases h) List.mem_cons_self
      (fun _ h => by omega)
      (fun γ hγ Z hZ => by
        rcases List.mem_singleton.mp hγ with rfl
        have h1 : I.stageBound.hasStrVar Z = false := hsb0 Z (by rcases hZ with ⟨a, _⟩ | b <;> omega)
        simp [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, h1])
  -- 3. Induction + Terminal Case:
  have hind : ViProof k [] [] [φ.substNum sV I.stageBound, tot] :=
    .ind sV I.stageBound φ hφRank rfl
      (by
        have h1 : IsSigmaB k tot = true := isSigmaB_mono hk tot I.totalitySO_isSigmaB1
        rw [Nat.max_eq_right hk]; simp [AllSigmaOrPiB, IsSigmaOrPiB, h1])
      ⟨(fun _ h => by cases h), (by omega), (fun _ h => by cases h),
       (fun δ hδ => by
         rcases List.mem_singleton.mp hδ with rfl
         exact lt_of_le_of_lt (exPrefixSOAux_maxNumVar_le I.moveLen I.verForm
           (max I.maxAllVar I.verForm.maxVar)
           (fun r => le_trans (hMax.2.2.2 r).1 (Nat.le_max_left _ _))
           (Nat.le_max_right _ _) k 0 (Nat.zero_add k)) (by omega))⟩
      hbase hstep
  rw [hsubφ I.stageBound (fun r => hsb0 (r.val + 1) (by omega))] at hind
  refine .cut _ (by
      have h1 : IsSigmaB k (altPrefixSOAux I.moveLen
          (.s0 ((I.boardForm.substNum I.sVar (.var sV)).substNum sV I.stageBound)) k 0 (Nat.zero_add k)) = true :=
        (altPrefixSOAux_rank I.moveLen _ k 0 (Nat.zero_add k)).1 rfl
      rw [Nat.max_eq_right hk]; simp [IsSigmaOrPiB, h1]) hind ?_
  let rec buildTerm : ∀ (rem r : Nat) (h : r + rem = k)
      (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form),
      (∀ q : Fin k, q.val < r → (q.val + 1, I.moveLen q) ∈ L) →
      (∀ p ∈ L, p.1 ≤ r ∧ numTermMaxStrVar p.2 = 0) →
      (∀ q : Fin k, q.val < r → q.val % 2 ≠ 0 →
        SigmaB0Form.bAll jV (I.moveLen q)
          (.iff (.mem (.var jV) (q.val + 1))
            ((I.termMove q).bitForm.substNum (I.termMove q).bitVar (.var jV))) ∈ Γ ∧
        SigmaB0Form.eq (.len (q.val + 1)) (I.moveLen q) ∈ Γ) →
      (∀ γ ∈ Γ, sigmaB0MaxStrVar γ ≤ r) →
      ViProof k L
        (altPrefixSOAux I.moveLen (.s0 ((I.boardForm.substNum I.sVar (.var sV)).substNum sV I.stageBound))
          rem r h :: Γ.map .s0) [tot]
    | 0, r, h, L, Γ, hL, _, hDef, _ => by
        dsimp only [altPrefixSOAux]
        have hLk : ∀ q : Fin k, (q.val + 1, I.moveLen q) ∈ L := fun q => hL q (by omega)
        refine exPrefix_inst_all I.moveLen I.moveLen_str0 I.verForm hLk k 0 (Nat.zero_add k) ?_
        refine viV0Ext (Γ := (I.boardForm.substNum I.sVar (.var sV)).substNum sV I.stageBound :: Γ)
          (Δ := [I.verForm]) ?_
          (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | h'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨γ, h', rfl⟩))
          (fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; exact List.mem_cons_self)
        have hiff := v0Ext_substMovesParity_rename false 0 I.moveLen I.termMove I.termMove_len
          (fun q => by have := I.termMove_str q; omega) jV hjTerm (Or.inl rfl)
          ((I.boardForm.substNum I.sVar (.var sV)).substNum sV I.stageBound :: Γ)
          (fun q hq => by
            have hodd : q.val % 2 ≠ 0 := by intro he; rw [decide_eq_true he] at hq; cases hq
            obtain ⟨a, b⟩ := hDef q (by omega) hodd
            simpa [Nat.zero_add] using (⟨List.mem_cons_of_mem _ a, List.mem_cons_of_mem _ b⟩ : _ ∧ _))
          k (le_refl k) (I.boardForm.substNum I.sVar I.stageBound)
        rw [renameMovesParityAux_offset0] at hiff
        have hcomp := v0Ext_substNum_comp_var I.sVar sV I.stageBound I.boardForm (by omega)
        let termB := substMovesParity false I.termMove (I.boardForm.substNum I.sVar I.stageBound)
        let ba := I.boardForm.substNum I.sVar I.stageBound
        exact v0Cut1 ba
          (.struct (fun _ hm => by rcases List.mem_singleton.mp hm with rfl; exact List.mem_cons_self)
            (fun _ hm => hm) hcomp.1)
          (v0Cut1 (termB.iff ba) (.struct (fun γ hγ => List.mem_cons_of_mem _ hγ) (fun _ hm => hm) hiff)
            (v0Cut1 termB
              (.struct (fun γ hγ => by
                  rcases List.mem_cons.mp hγ with rfl | h'
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · rcases List.mem_singleton.mp h' with rfl; exact List.mem_cons_self)
                (fun _ hm => hm)
                (buildV0ExtTT (v0EnvOf [termB, ba]) 2 [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl))
              (.struct (fun _ hm => by rcases List.mem_singleton.mp hm with rfl; exact List.mem_cons_self)
                (fun _ hm => hm) (v0Or33 (c := termB)))))
    | m + 1, r, h, L, Γ, hL, hLle, hDef, hΓmax => by
        dsimp only [altPrefixSOAux]
        let rFin : Fin k := ⟨r, by omega⟩
        by_cases hev : r % 2 = 0
        · simp only [hev, ↓reduceIte]
          refine .exStrL (r + 1) (r + 1) (I.moveLen rFin) _
            (fun p hp => ⟨by have := (hLle p hp).1; omega,
              numTerm_hasStrVar_of_gt _ (by rw [(hLle p hp).2]; omega)⟩)
            (hml0 rFin (r + 1) (by omega))
            (fun γ hγ => by
              rcases List.mem_map.mp hγ with ⟨g, hg, rfl⟩
              exact sigmaB0_hasStrVar_of_gt _ (by have := hΓmax g hg; omega))
            (fun δ hδ => by
              rcases List.mem_singleton.mp hδ with rfl
              exact exPrefixSOAux_hasFreeStrVar_bound I.moveLen I.moveLen_str0 I.verForm
                (r + 1) k 0 (Nat.zero_add k) (by omega) (by omega))
            (Or.inl rfl) ?_
          rw [altPrefixSOAux_renameStr I.moveLen I.moveLen_str0 (r + 1) (r + 1) (Nat.succ_pos r) _ m (r + 1) (by omega)
            (le_refl _) (fun q hq => by omega), sigmaB0RenameStr_self]
          exact buildTerm m (r + 1) (by omega) ((r + 1, I.moveLen rFin) :: L) Γ
            (fun q hq => by
              by_cases hqr : q.val < r
              · exact List.mem_cons_of_mem _ (hL q hqr)
              · have hqv : q.val = r := by omega
                have heq : q = rFin := Fin.ext hqv; subst heq; exact List.mem_cons_self)
            (fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨le_refl _, I.moveLen_str0 rFin⟩
              · exact ⟨Nat.le_succ_of_le (hLle p hp').1, (hLle p hp').2⟩)
            (fun q hq hqo => by
              have hqr : q.val < r := by
                by_contra hge
                have heq : q.val = r := by omega
                rw [heq] at hqo; exact hqo hev
              exact hDef q hqr hqo)
            (fun γ hγ => Nat.le_succ_of_le (hΓmax γ hγ))
        · simp only [hev, ↓reduceIte]
          let psi := (I.termMove rFin).bitForm.substNum (I.termMove rFin).bitVar (.var jV)
          have hpsiMax : sigmaB0MaxStrVar psi ≤ r := by
            have h1 := sigmaB0MaxStrVar_substNum (I.termMove rFin).bitForm (I.termMove rFin).bitVar (.var jV)
            have h2 : strDefMaxStrVar (I.termMove rFin) ≤ r := I.termMove_str rFin
            unfold strDefMaxStrVar at h2; simp only [numTermMaxStrVar] at h1; dsimp only [psi]; omega
          have hpsiFresh : psi.hasStrVar (r + 1) = false := sigmaB0_hasStrVar_of_gt _ (by omega)
          let defR := SigmaB0Form.bAll jV (I.moveLen rFin) (.iff (.mem (.var jV) (r + 1)) psi)
          let eqR := SigmaB0Form.eq (.len (r + 1)) (I.moveLen rFin)
          have hdefMax : sigmaB0MaxStrVar defR ≤ r + 1 := by
            dsimp only [defR, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0MaxStrVar, numTermMaxStrVar]
            rw [I.moveLen_str0 rFin]; omega
          have heqMax : sigmaB0MaxStrVar eqR ≤ r + 1 := by
            dsimp only [eqR, sigmaB0MaxStrVar, numTermMaxStrVar]; rw [I.moveLen_str0 rFin]; omega
          refine viCut1 (.exStr (r + 1) (I.moveLen rFin) (.s0 defR))
            (isSigmaOrPiB_exStr_s0 _ _)
            (.comp (r + 1) (I.moveLen rFin) psi jV
              (by have := hMax.2.2.2 rFin; omega) (hml0 rFin (r + 1) (by omega)) hpsiFresh) ?_
          refine .exStrL (r + 1) (r + 1) (I.moveLen rFin) (.s0 defR)
            (fun p hp => ⟨by have := (hLle p hp).1; omega,
              numTerm_hasStrVar_of_gt _ (by rw [(hLle p hp).2]; omega)⟩)
            (hml0 rFin (r + 1) (by omega))
            (fun γ hγ => by
              rcases List.mem_cons.mp hγ with rfl | h'
              · simp [SOFormula.hasFreeStrVar, hml0 ⟨r, by omega⟩ (r + 1) (by omega)]
              · rcases List.mem_map.mp h' with ⟨g, hg, rfl⟩
                exact sigmaB0_hasStrVar_of_gt _ (by have := hΓmax g hg; omega))
            (fun δ hδ => by
              rcases List.mem_singleton.mp hδ with rfl
              exact exPrefixSOAux_hasFreeStrVar_bound I.moveLen I.moveLen_str0 I.verForm
                (r + 1) k 0 (Nat.zero_add k) (by omega) (by omega))
            (Or.inl rfl) ?_
          dsimp only [SOFormula.renameStr]; rw [sigmaB0RenameStr_self]
          refine viCut1 (.s0 eqR) (isSigmaOrPiB_s0 _)
            (.lenAx (r + 1) (I.moveLen rFin) List.mem_cons_self) ?_
          refine viStructL (Γ₁ := .allStr (r + 1) (I.moveLen rFin)
              (altPrefixSOAux I.moveLen (.s0 ((I.boardForm.substNum I.sVar (.var sV)).substNum sV I.stageBound))
                m (r + 1) (by omega)) :: (eqR :: defR :: Γ).map .s0)
            (fun γ hγ => by
              rcases List.mem_cons.mp hγ with rfl | h'
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_cons.mp h' with rfl | h''
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp h'' with rfl | h'''
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'''))) ?_
          refine .allStrRename (r + 1) (r + 1) (I.moveLen rFin) _ List.mem_cons_self (Or.inl rfl) ?_
          rw [altPrefixSOAux_renameStr I.moveLen I.moveLen_str0 (r + 1) (r + 1) (Nat.succ_pos r) _ m (r + 1) (by omega)
            (le_refl _) (fun q hq => by omega), sigmaB0RenameStr_self]
          exact buildTerm m (r + 1) (by omega) ((r + 1, I.moveLen rFin) :: L) (eqR :: defR :: Γ)
            (fun q hq => by
              by_cases hqr : q.val < r
              · exact List.mem_cons_of_mem _ (hL q hqr)
              · have hqv : q.val = r := by omega
                have heq : q = rFin := Fin.ext hqv; subst heq; exact List.mem_cons_self)
            (fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨le_refl _, I.moveLen_str0 rFin⟩
              · exact ⟨Nat.le_succ_of_le (hLle p hp').1, (hLle p hp').2⟩)
            (fun q hq hqo => by
              by_cases hqr : q.val < r
              · obtain ⟨a, b⟩ := hDef q hqr hqo
                exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a),
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b)⟩
              · have hqv : q.val = r := by omega
                have heq : q = rFin := Fin.ext hqv; subst heq
                exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩)
            (fun γ hγ => by
              rcases List.mem_cons.mp hγ with rfl | h'
              · exact heqMax
              · rcases List.mem_cons.mp h' with rfl | h''
                · exact hdefMax
                · exact Nat.le_succ_of_le (hΓmax γ h''))
  exact buildTerm k 0 (Nat.zero_add k) [] [] (fun _ h => by omega) (fun _ h => by cases h)
    (fun _ h => by omega) (fun _ h => by cases h)

/-- Second-order Gentzen sequent calculus **`V⁰ + LI_k` (`V0PlusLIKProof k`)**: extends `V⁰`
(`ViProof 0`) with the multi-use `k`-dimensional local-improvement totality axiom schema
`liKAx` and full structural / `Σ^B_k ∪ Π^B_k` cut closure. -/
inductive V0PlusLIKProof (k : Nat) :
    List (Nat × NumTerm) → List SOFormula → List SOFormula → Type where
  | ofV0 {L Γ Δ} : ViProof 0 L Γ Δ → V0PlusLIKProof k L Γ Δ
  | liKAx {L Γ Δ} (I : LIKAC0Instance k) : V0PlusLIKProof k L Γ (I.totalitySO :: Δ)
  | weakLen {L Γ Δ} (p : Nat × NumTerm) : V0PlusLIKProof k L Γ Δ → V0PlusLIKProof k (p :: L) Γ Δ
  | weakL {L Γ Δ} (φ : SOFormula) : V0PlusLIKProof k L Γ Δ → V0PlusLIKProof k L (φ :: Γ) Δ
  | weakR {L Γ Δ} (φ : SOFormula) : V0PlusLIKProof k L Γ Δ → V0PlusLIKProof k L Γ (φ :: Δ)
  | contrL {L Γ Δ} (φ : SOFormula) : V0PlusLIKProof k L (φ :: φ :: Γ) Δ → V0PlusLIKProof k L (φ :: Γ) Δ
  | contrR {L Γ Δ} (φ : SOFormula) : V0PlusLIKProof k L Γ (φ :: φ :: Δ) → V0PlusLIKProof k L Γ (φ :: Δ)
  | exchL {L Γ₁ Γ₂ Δ} (φ ψ : SOFormula) :
      V0PlusLIKProof k L (Γ₁ ++ φ :: ψ :: Γ₂) Δ → V0PlusLIKProof k L (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {L Γ Δ₁ Δ₂} (φ ψ : SOFormula) :
      V0PlusLIKProof k L Γ (Δ₁ ++ φ :: ψ :: Δ₂) → V0PlusLIKProof k L Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  | cutSO {L Γ Δ} (φ : SOFormula) (hcut : IsSigmaOrPiB k φ = true) :
      V0PlusLIKProof k L Γ (φ :: Δ) → V0PlusLIKProof k L (φ :: Γ) Δ → V0PlusLIKProof k L Γ Δ

private def viWeakLenListM3 {i : Nat} : ∀ (L : List (Nat × NumTerm)) {Γ Δ : List SOFormula},
    ViProof i [] Γ Δ → ViProof i L Γ Δ
  | [], _, _, π => π
  | p :: L, _, _, π => .weakLen p (viWeakLenListM3 L π)

/-- **All-`k` Second-Order Upward Containment `V⁰ + LI_k ⊆ V^k` (`v0PlusLIK_subseteq_vk`):**
For every `k ≥ 1`, every `V⁰ + LI_k` derivation translates constructively into `V^k`. -/
def v0PlusLIK_subseteq_vk {k : Nat} (hk : 1 ≤ k) {L Γ Δ} (π : V0PlusLIKProof k L Γ Δ) :
    ViProof k L Γ Δ :=
  match π with
  | .ofV0 π => vi_embeds_in_v_mono (by omega) π
  | .liKAx I => viStruct (fun _ h => by cases h)
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (viWeakLenListM3 L (vk_proves_liK_exact hk I))
  | .weakLen p π => .weakLen p (v0PlusLIK_subseteq_vk hk π)
  | .weakL φ π => .weakL φ (v0PlusLIK_subseteq_vk hk π)
  | .weakR φ π => .weakR φ (v0PlusLIK_subseteq_vk hk π)
  | .contrL φ π => .contrL φ (v0PlusLIK_subseteq_vk hk π)
  | .contrR φ π => .contrR φ (v0PlusLIK_subseteq_vk hk π)
  | .exchL φ ψ π => .exchL φ ψ (v0PlusLIK_subseteq_vk hk π)
  | .exchR φ ψ π => .exchR φ ψ (v0PlusLIK_subseteq_vk hk π)
  | .cutSO φ hc p₁ p₂ =>
      .cut φ (by rw [Nat.max_eq_right hk]; exact hc)
        (v0PlusLIK_subseteq_vk hk p₁) (v0PlusLIK_subseteq_vk hk p₂)

/-- Standard-model soundness of `V⁰ + LI_k` in `(ℕ, Word)` for all `k ≥ 1`. -/
theorem v0PlusLIK_sound {k : Nat} (hk : 1 ≤ k) {L Γ Δ} (π : V0PlusLIKProof k L Γ Δ)
    (ρ : Nat → Nat) (σ : Nat → Word) : satSOSequent ρ σ L Γ Δ :=
  viProof_sound (v0PlusLIK_subseteq_vk hk π) ρ σ

end PNP.BeckmannBussLocalImprovement
