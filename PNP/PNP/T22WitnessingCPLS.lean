/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SeqCPLSQuantifiers
import PNP.BoundedArithHierarchyConservativity

/-!
# Krajíček–Skelley–Thapen (2007) `T²₂` Witnessing via `CPLS` & Exact `∀Σ₁ᵇ`-Conservativity

This module completes the syntactic witnessing direction of Krajíček–Skelley–Thapen (*JSL*
72(2):649–672, 2007, Theorem 8) and packages the exact `T²₂ ↔ PV₁ + CPLS` equivalence alongside
the Buss (1990) `S²₂` vs. `T²₂` boundary:

1. **Section 1 — Linear `Σ₂ᵇ`-Induction Chain & Remaining `SeqCPLS` Rules:**
   - `scplsIndChain`: unified `T + 1`-stage `lexPackNat` induction chain for linear `Σ₂ᵇ-IND`.
   - Propositional, axiom, and equality rules (`scplsAxIdx`, `scplsSigma0bValidIdx`, `scplsBotL`,
     `scplsEqSubst`, `scplsConjL`, `scplsDisjL`, `scplsDisjR`, `scplsImplL`).
2. **Section 2 — Full 26-Rule `T²₂` Sequent Witnessing & `CPLS` Reduction:**
   - `ti2_sequent_witnessing_seqCpls`: induction over every rule of `Ti2Proof 2` (`LKBProof .ind 2 2`).
   - `seqCpls_to_unlevelled` and `t22_sigma1b_witnessed_by_cpls`: extracts an explicit `PV1CPLSInstance`
     witnessing every `T²₂`-provable `∀Σ₁ᵇ` sentence (with clocked `BinaryMachine` compilation and
     `ManyOneReduces` on `Σ₀ᵇ` matrices).
3. **Section 3 — `PV₁ + CPLS` Theory, Exact `T²₂ ↔ PV₁ + CPLS` Equivalence, & `S²₂` vs. `T²₂` Boundary:**
   - `PV1PlusCPLSProof`, soundness, embeddings into `T²₂` and `S³₂`, multi-use witnessing closure,
     exact `∀Σ₁ᵇ`-conservativity (`t22_iff_pv1_plus_cpls_sigma1b`), and the Buss (1990) boundary
     theorem (`s22_vs_t22_buss_boundary`).

## Credits & References

- `cslib-frontier` (`Computability/Complexity/Classes/TFNP/*`) for reference `TFNP` conventions.
- J. Krajíček, A. Skelley, and N. Thapen, *NP search problems in low fragments of bounded
  arithmetic*, Journal of Symbolic Logic 72(2), 649–672 (2007).
- S. R. Buss, *Axiomatizations and conservation results for fragments of bounded arithmetic*,
  Contemporary Mathematics 106, 57–84 (1990).
- A. Skelley and N. Thapen, *The provably total search problems of bounded arithmetic*,
  Proc. LMS 103(1), 106–138 (2011).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.T22WitnessingCPLS

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding evalTermPure
  notBoolFn andBoolFn orBoolFn
  evalPV1Pure_iteFn evalPV1Pure_notBoolFn evalPV1Pure_andBoolFn evalPV1Pure_orBoolFn
open PNP.BoundedArithmeticCollapseCore hiding isSigma2b_of_isSigma1b isSigma2b_of_isSigma0b
  isSigma2b_of_isPi1b
open PNP.BoundedArithHierarchyCore
open PNP.BoundedArithHierarchyWitnessing
open PNP.BoundedArithHierarchyPLSWitnessing
open PNP.BoundedArithHierarchyConservativity
open PNP.KPTStudentTeacherAndT12PLS hiding succTerm predTerm bitLenTerm
  evalTerm_succTerm evalTerm_predTerm evalTerm_bitLenTerm
  pairNat fstNat sndNat fstNat_pairNat sndNat_pairNat bitLen_le_self
open PNP.TFNPBoundedArithLattice hiding evalTermPure_succTerm evalTermPure_predTerm
open PNP.HeytingFPBinaryBridge
open PNP.ColoredPLSAndT22Core
open PNP.Sigma2bNormalForm
open PNP.SeqCPLSCombinators
open PNP.SeqCPLSPi1AndInd
open PNP.SeqCPLSQuantifiers

attribute [local simp] evalPV1Pure_proj evalPV1Pure_zero consEnv_zero consEnv_succ

/-! ## Section 1: Linear `Σ₂ᵇ`-Induction Chain & Remaining `SeqCPLS` Rules -/

/-- Linear `Σ₂ᵇ`-induction chain (`scplsIndChain`): derives `SeqCPLS Γ (φ.subst (substOne t) :: Δ)`
from base `P₀ : SeqCPLS Γ (φ.subst (substOne zeroTerm) :: Δ)` and induction step
`Pstep : SeqCPLS (φ :: .le (succTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
(φ.subst (substZeroInPlace (succTerm (.var 0))) :: Δ.map (·.rename Fin.succ))` via a unified
`T + 1`-stage `lexPackNat` DAG threading the trimmed `φ`-witness `w` directly! -/
def scplsIndChain {ctx : Nat} {Γ Δ : List (BussForm ctx)} (φ : BussForm (ctx + 1))
    (t : PV1Term false ctx) (hΓ : AllSigmaKb 2 Γ) (hΔ : AllSigmaKb 2 Δ)
    (hφ : IsSigma2b φ = true)
    (P₀ : SeqCPLS Γ (φ.subst (substOne zeroTerm) :: Δ))
    (Pstep : SeqCPLS (φ :: .le (succTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (φ.subst (substZeroInPlace (succTerm (.var 0))) :: Δ.map (·.rename Fin.succ))) :
    SeqCPLS Γ (φ.subst (substOne t) :: Δ) :=
  let envP : PolyBound := (lenPoly t.toFunc).max PolyBound.id
  let wPoly : PolyBound := (s2WitPoly φ).comp envP
  let wMask : PV1Func false ctx := polyBoundFunc (b := false) ctx wPoly
  let uStepPoly : PolyBound := pairPoly (lenPoly wMask) (pairPoly (PolyBound.const 0) PolyBound.id)
  let envPU : PolyBound := uStepPoly.max envP
  let wMask1 : PV1Func false (ctx + 1) := .comp wMask (fun i => .proj i.succ)
  let mMask1 : PV1Func false (ctx + 1) :=
    maxFn P₀.nodeBound (polyBoundFunc (b := false) (ctx + 1) ((lenPoly Pstep.nodeBound).comp envPU))
  let cStepMax1 : PV1Func false (ctx + 1) :=
    polyBoundFunc (b := false) (ctx + 1) ((lenPoly Pstep.colorBound).comp envPU)
  let cPhiT1 : PV1Func false (ctx + 1) :=
    .comp (polyBoundFunc (b := false) ctx (s2CexPoly (φ.subst (substOne t)))) (fun i => .proj i.succ)
  let t1 : PV1Func false (ctx + 1) := .comp t.toFunc (fun i => .proj i.succ)
  let wMask2 : PV1Func false (ctx + 2) := .comp wMask (fun i => .proj i.succ.succ)
  let mMask2 : PV1Func false (ctx + 2) := .comp mMask1 (fun i => .proj i.succ)
  let t2 : PV1Func false (ctx + 2) := .comp t.toFunc (fun i => .proj i.succ.succ)
  let st2 : PV1Func false (ctx + 2) := lexStageFn wMask2 mMask2 (.proj 0)
  let w2 : PV1Func false (ctx + 2) := lexWitFn wMask2 mMask2 (.proj 0)
  let in2 : PV1Func false (ctx + 2) := lexInnerFn mMask2 (.proj 0)
  let isTop2 : PV1Func false (ctx + 2) := eqBFn st2 t2
  let k2 : PV1Func false (ctx + 2) := predFn (subFn t2 st2)
  let uStep2 : PV1Func false (ctx + 2) := pairFn w2 (pairFn (.zero (ctx + 2)) (.proj 1))
  let envP0_2 : Fin (ctx + 2) → PV1Func false (ctx + 2) := Fin.cases in2 (fun i => .proj i.succ)
  let envSt1_2 : Fin (ctx + 2) → PV1Func false (ctx + 2) :=
    Fin.cases uStep2 (Fin.cases k2 (fun i => .proj i.succ.succ))
  let envSt2_2 : Fin (ctx + 3) → PV1Func false (ctx + 2) := Fin.cases in2 envSt1_2
  let m0_2 : PV1Func false (ctx + 2) := .comp P₀.nodeBound (fun i => .proj i.succ)
  let mStep2 : PV1Func false (ctx + 2) := .comp Pstep.nodeBound envSt1_2
  let valid2 : PV1Func false (ctx + 2) :=
    iteFn isTop2 (andBoolFn (eqBFn w2 (.zero (ctx + 2))) (leBFn in2 m0_2))
      (andBoolFn (leBFn st2 t2) (leBFn in2 mStep2))
  let isP0Leaf2 : PV1Func false (ctx + 2) :=
    andBoolFn (.comp P₀.isLeaf envP0_2)
      (andBoolFn (.comp P₀.leafKind envP0_2) (eqBFn (.comp P₀.leafIdx envP0_2) (.zero (ctx + 2))))
  let isStLeaf2 : PV1Func false (ctx + 2) :=
    andBoolFn (.comp Pstep.isLeaf envSt2_2)
      (andBoolFn (.comp Pstep.leafKind envSt2_2) (eqBFn (.comp Pstep.leafIdx envSt2_2) (.zero (ctx + 2))))
  let isBridge2 : PV1Func false (ctx + 2) := andBoolFn st2 (iteFn isTop2 isP0Leaf2 isStLeaf2)
  let nextK2 : PV1Func false (ctx + 2) := iteFn isTop2 (.zero (ctx + 2)) (succFn k2)
  let rawWit2 : PV1Func false (ctx + 2) :=
    iteFn isTop2 (.comp P₀.leafWit envP0_2) (.comp Pstep.leafWit envSt2_2)
  let trimNextW2 : PV1Func false (ctx + 2) :=
    .comp (trimS2Wit φ) (Fin.cases rawWit2 (Fin.cases nextK2 (fun i => .proj i.succ.succ)))
  let nextRoot2 : PV1Func false (ctx + 2) :=
    .comp Pstep.nodeBound
      (Fin.cases (pairFn trimNextW2 (pairFn (.zero (ctx + 2)) (.proj 1)))
        (Fin.cases nextK2 (fun i => .proj i.succ.succ)))
  let wMask3 : PV1Func false (ctx + 3) := .comp wMask (fun i => .proj i.succ.succ.succ)
  let mMask3 : PV1Func false (ctx + 3) := .comp mMask1 (fun i => .proj i.succ.succ)
  let t3 : PV1Func false (ctx + 3) := .comp t.toFunc (fun i => .proj i.succ.succ.succ)
  let st3 : PV1Func false (ctx + 3) := lexStageFn wMask3 mMask3 (.proj 1)
  let w3 : PV1Func false (ctx + 3) := lexWitFn wMask3 mMask3 (.proj 1)
  let in3 : PV1Func false (ctx + 3) := lexInnerFn mMask3 (.proj 1)
  let isTop3 : PV1Func false (ctx + 3) := eqBFn st3 t3
  let k3 : PV1Func false (ctx + 3) := predFn (subFn t3 st3)
  let uStep3 : PV1Func false (ctx + 3) := pairFn w3 (pairFn (.zero (ctx + 3)) (.proj 2))
  let envP0_3 : Fin (ctx + 3) → PV1Func false (ctx + 3) :=
    Fin.cases (.proj 0) (Fin.cases in3 (fun i => .proj i.succ.succ))
  let envSt1_3 : Fin (ctx + 2) → PV1Func false (ctx + 3) :=
    Fin.cases uStep3 (Fin.cases k3 (fun i => .proj i.succ.succ.succ))
  let envSt3 : Fin (ctx + 4) → PV1Func false (ctx + 3) := Fin.cases (.proj 0) (Fin.cases in3 envSt1_3)
  let m0_3 : PV1Func false (ctx + 3) := .comp P₀.nodeBound (fun i => .proj i.succ.succ)
  let c0_3 : PV1Func false (ctx + 3) := .comp P₀.colorBound (fun i => .proj i.succ.succ)
  let mStep3 : PV1Func false (ctx + 3) := .comp Pstep.nodeBound envSt1_3
  let cStep3 : PV1Func false (ctx + 3) := .comp Pstep.colorBound envSt1_3
  let valid3 : PV1Func false (ctx + 3) :=
    iteFn isTop3 (andBoolFn (eqBFn w3 (.zero (ctx + 3))) (leBFn in3 m0_3))
      (andBoolFn (leBFn st3 t3) (leBFn in3 mStep3))
  let gam3 : PV1Func false (ctx + 3) :=
    .comp (allΓCexFn Γ) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
  have hEnvK_mb : ∀ ρ k, k ≤ evalTermPure ρ t →
      maxBitLen (consEnv k ρ) ≤ envP.eval (maxBitLen ρ) := by
    intro ρ k hk
    have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc_loc] at ht
    exact maxBitLen_cons_le_poly_loc ρ k (lenPoly t.toFunc) (Nat.le_trans (bitLen_mono hk) ht)
  have hEnvPU_mb : ∀ ρ u k w, k ≤ evalTermPure ρ t → bitLen w ≤ bitLen (evalPV1Pure wMask ρ) →
      maxBitLen (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ)) ≤
        envPU.eval (maxBitLen (consEnv u ρ)) := by
    intro ρ u k w hk hw
    have hρ : maxBitLen ρ ≤ maxBitLen (consEnv u ρ) := by
      rw [maxBitLen_consEnv]; exact Nat.le_max_right _ _
    have hu_le : bitLen u ≤ PolyBound.id.eval (maxBitLen (consEnv u ρ)) := by
      rw [PolyBound.eval_id]
      exact Nat.le_trans (by rw [maxBitLen_consEnv]; exact Nat.le_max_left _ _) (Nat.le_succ _)
    have h0u : bitLen (pairNat 0 u) ≤
        (pairPoly (PolyBound.const 0) PolyBound.id).eval (maxBitLen (consEnv u ρ)) :=
      bitLen_pairNat_le_pairPoly (by rw [bitLen_zero, PolyBound.eval_const]; exact Nat.zero_le _) hu_le
    have hw_le : bitLen w ≤ (lenPoly wMask).eval (maxBitLen (consEnv u ρ)) :=
      Nat.le_trans hw (Nat.le_trans (pv1_poly_bitLen wMask ρ) (PolyBound.eval_mono _ hρ))
    have hwu : bitLen (pairNat w (pairNat 0 u)) ≤ uStepPoly.eval (maxBitLen (consEnv u ρ)) :=
      bitLen_pairNat_le_pairPoly hw_le h0u
    have hk_mb := Nat.le_trans (hEnvK_mb ρ k hk) (PolyBound.eval_mono envP hρ)
    rw [maxBitLen_consEnv]
    exact Nat.max_le.mpr ⟨Nat.le_trans hwu (PolyBound.le_eval_max_left _ _ _),
      Nat.le_trans hk_mb (PolyBound.le_eval_max_right _ _ _)⟩
  have hM0_bl : ∀ ρ u, bitLen (evalPV1Pure P₀.nodeBound (consEnv u ρ)) ≤
      bitLen (evalPV1Pure mMask1 (consEnv u ρ)) := by
    intro ρ u; simp only [mMask1, evalPV1Pure_maxFn]; exact bitLen_mono (Nat.le_max_left _ _)
  have hMStep_bl : ∀ ρ u k w, k ≤ evalTermPure ρ t → bitLen w ≤ bitLen (evalPV1Pure wMask ρ) →
      bitLen (evalPV1Pure Pstep.nodeBound (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))) ≤
        bitLen (evalPV1Pure mMask1 (consEnv u ρ)) := by
    intro ρ u k w hk hw
    have h1 := pv1_poly_bitLen Pstep.nodeBound (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))
    have h2 := PolyBound.eval_mono (lenPoly Pstep.nodeBound) (hEnvPU_mb ρ u k w hk hw)
    have h3 := PolyBound.le_eval_comp (lenPoly Pstep.nodeBound) envPU (maxBitLen (consEnv u ρ))
    have h4 := Nat.le_trans (Nat.le_trans (Nat.le_trans h1 h2) h3)
      (polyBound_le_bitLen_loc ((lenPoly Pstep.nodeBound).comp envPU) (consEnv u ρ))
    simp only [mMask1, evalPV1Pure_maxFn]
    exact Nat.le_trans h4 (bitLen_mono (Nat.le_max_right _ _))
  have hCStep_le : ∀ ρ u k w, k ≤ evalTermPure ρ t → bitLen w ≤ bitLen (evalPV1Pure wMask ρ) →
      evalPV1Pure Pstep.colorBound (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ)) ≤
        evalPV1Pure cStepMax1 (consEnv u ρ) := by
    intro ρ u k w hk hw
    have h1 := pv1_poly_bitLen Pstep.colorBound (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))
    have h2 := PolyBound.eval_mono (lenPoly Pstep.colorBound) (hEnvPU_mb ρ u k w hk hw)
    have h3 := PolyBound.le_eval_comp (lenPoly Pstep.colorBound) envPU (maxBitLen (consEnv u ρ))
    exact le_polyBoundFunc_loc ((lenPoly Pstep.colorBound).comp envPU) (consEnv u ρ)
      (Nat.le_trans (Nat.le_trans h1 h2) h3)
  have hW_bl : ∀ ρ k w, k ≤ evalTermPure ρ t →
      bitLen w ≤ (s2WitPoly φ).eval (maxBitLen (consEnv k ρ)) →
      bitLen w ≤ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ k w hk hw
    have h2 := PolyBound.eval_mono (s2WitPoly φ) (hEnvK_mb ρ k hk)
    have h3 := PolyBound.le_eval_comp (s2WitPoly φ) envP (maxBitLen ρ)
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans hw h2) h3) (polyBound_le_bitLen_loc wPoly ρ)
  have hSt2 : ∀ ρ u x, evalPV1Pure st2 (consEnv x (consEnv u ρ)) =
      (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ u x
    simp only [st2, wMask2, mMask2, evalPV1Pure_lexStageFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_comp_shift2, evalPV1Pure_comp_shift1]
  have hW2 : ∀ ρ u x, evalPV1Pure w2 (consEnv x (consEnv u ρ)) =
      (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) % 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ u x
    simp only [w2, wMask2, mMask2, evalPV1Pure_lexWitFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_comp_shift2, evalPV1Pure_comp_shift1]
  have hIn2 : ∀ ρ u x, evalPV1Pure in2 (consEnv x (consEnv u ρ)) =
      x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) := by
    intro ρ u x
    simp only [in2, mMask2, evalPV1Pure_lexInnerFn, evalPV1Pure_proj, consEnv_zero,
      evalPV1Pure_comp_shift1]
  have hT2 : ∀ ρ u x, evalPV1Pure t2 (consEnv x (consEnv u ρ)) = evalTermPure ρ t := by
    intro ρ u x; rw [evalPV1Pure_comp_shift2, evalPV1Pure_termToFunc_loc]
  have hIsTop2 : ∀ ρ u x, evalPV1Pure isTop2 (consEnv x (consEnv u ρ)) =
      if (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ) =
          evalTermPure ρ t then 1 else 0 := by
    intro ρ u x; simp only [isTop2, evalPV1Pure_eqBFn, hSt2, hT2]
  have hK2 : ∀ ρ u x, evalPV1Pure k2 (consEnv x (consEnv u ρ)) =
      evalTermPure ρ t -
        (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ) - 1 := by
    intro ρ u x; simp only [k2, evalPV1Pure_predFn, evalPV1Pure_subFn, hT2, hSt2]
  have hEnvP0_2 : ∀ ρ u x, (fun i => evalPV1Pure (envP0_2 i) (consEnv x (consEnv u ρ))) =
      consEnv (x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) (consEnv u ρ) := by
    intro ρ u x; funext i; cases i using Fin.cases with
    | zero => exact hIn2 ρ u x
    | succ _ => rfl
  have hEnvSt1_2 : ∀ ρ u x, (fun i => evalPV1Pure (envSt1_2 i) (consEnv x (consEnv u ρ))) =
      consEnv (pairNat
          ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) % 2 ^ bitLen (evalPV1Pure wMask ρ))
          (pairNat 0 u))
        (consEnv (evalTermPure ρ t -
          (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ) - 1) ρ) := by
    intro ρ u x; funext i; cases i using Fin.cases with
    | zero =>
        change evalPV1Pure uStep2 (consEnv x (consEnv u ρ)) = _
        simp only [uStep2, evalPV1Pure_pairFn, hW2, evalPV1Pure_zero, evalPV1Pure_proj]; rfl
    | succ q => cases q using Fin.cases with
      | zero => exact hK2 ρ u x
      | succ _ => rfl
  have hEnvSt2_2 : ∀ ρ u x, (fun i => evalPV1Pure (envSt2_2 i) (consEnv x (consEnv u ρ))) =
      consEnv (x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)))
        (consEnv (pairNat
            ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) % 2 ^ bitLen (evalPV1Pure wMask ρ))
            (pairNat 0 u))
          (consEnv (evalTermPure ρ t -
            (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ) - 1) ρ)) := by
    intro ρ u x; funext i; cases i using Fin.cases with
    | zero => exact hIn2 ρ u x
    | succ q => exact congrFun (hEnvSt1_2 ρ u x) q
  have hSt3 : ∀ ρ u x y, evalPV1Pure st3 (consEnv y (consEnv x (consEnv u ρ))) =
      (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ u x y
    simp only [st3, wMask3, mMask3, evalPV1Pure_lexStageFn, evalPV1Pure_proj, consEnv_one,
      evalPV1Pure_comp_shift3, evalPV1Pure_comp_shift2]
  have hW3 : ∀ ρ u x y, evalPV1Pure w3 (consEnv y (consEnv x (consEnv u ρ))) =
      (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) % 2 ^ bitLen (evalPV1Pure wMask ρ) := by
    intro ρ u x y
    simp only [w3, wMask3, mMask3, evalPV1Pure_lexWitFn, evalPV1Pure_proj, consEnv_one,
      evalPV1Pure_comp_shift3, evalPV1Pure_comp_shift2]
  have hIn3 : ∀ ρ u x y, evalPV1Pure in3 (consEnv y (consEnv x (consEnv u ρ))) =
      x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) := by
    intro ρ u x y
    simp only [in3, mMask3, evalPV1Pure_lexInnerFn, evalPV1Pure_proj, consEnv_one,
      evalPV1Pure_comp_shift2]
  have hT3 : ∀ ρ u x y, evalPV1Pure t3 (consEnv y (consEnv x (consEnv u ρ))) = evalTermPure ρ t := by
    intro ρ u x y; rw [evalPV1Pure_comp_shift3, evalPV1Pure_termToFunc_loc]
  have hIsTop3 : ∀ ρ u x y, evalPV1Pure isTop3 (consEnv y (consEnv x (consEnv u ρ))) =
      evalPV1Pure isTop2 (consEnv x (consEnv u ρ)) := by
    intro ρ u x y; simp only [isTop3, isTop2, evalPV1Pure_eqBFn, hSt3, hSt2, hT3, hT2]
  have hK3 : ∀ ρ u x y, evalPV1Pure k3 (consEnv y (consEnv x (consEnv u ρ))) =
      evalTermPure ρ t -
        (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ) - 1 := by
    intro ρ u x y; simp only [k3, evalPV1Pure_predFn, evalPV1Pure_subFn, hT3, hSt3]
  have hEnvP0_3 : ∀ ρ u x y, (fun i => evalPV1Pure (envP0_3 i) (consEnv y (consEnv x (consEnv u ρ)))) =
      consEnv y (consEnv (x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) (consEnv u ρ)) := by
    intro ρ u x y; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases with
      | zero => exact hIn3 ρ u x y
      | succ _ => rfl
  have hEnvSt1_3 : ∀ ρ u x y, (fun i => evalPV1Pure (envSt1_3 i) (consEnv y (consEnv x (consEnv u ρ)))) =
      consEnv (pairNat
          ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) % 2 ^ bitLen (evalPV1Pure wMask ρ))
          (pairNat 0 u))
        (consEnv (evalTermPure ρ t -
          (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ) - 1) ρ) := by
    intro ρ u x y; funext i; cases i using Fin.cases with
    | zero =>
        change evalPV1Pure uStep3 (consEnv y (consEnv x (consEnv u ρ))) = _
        simp only [uStep3, evalPV1Pure_pairFn, hW3, evalPV1Pure_zero, evalPV1Pure_proj]; rfl
    | succ q => cases q using Fin.cases with
      | zero => exact hK3 ρ u x y
      | succ _ => rfl
  have hEnvSt3 : ∀ ρ u x y, (fun i => evalPV1Pure (envSt3 i) (consEnv y (consEnv x (consEnv u ρ)))) =
      consEnv y (consEnv (x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)))
        (consEnv (pairNat
            ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) % 2 ^ bitLen (evalPV1Pure wMask ρ))
            (pairNat 0 u))
          (consEnv (evalTermPure ρ t -
            (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) / 2 ^ bitLen (evalPV1Pure wMask ρ) - 1) ρ))) := by
    intro ρ u x y; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases with
      | zero => exact hIn3 ρ u x y
      | succ r => exact congrFun (hEnvSt1_3 ρ u x y) r
  have hVal3 : ∀ ρ u x y, evalPV1Pure valid3 (consEnv y (consEnv x (consEnv u ρ))) =
      evalPV1Pure valid2 (consEnv x (consEnv u ρ)) := by
    intro ρ u x y
    have hm0 : evalPV1Pure m0_3 (consEnv y (consEnv x (consEnv u ρ))) =
        evalPV1Pure m0_2 (consEnv x (consEnv u ρ)) := by
      rw [evalPV1Pure_comp_shift2, evalPV1Pure_comp_shift1]
    have hmS : evalPV1Pure mStep3 (consEnv y (consEnv x (consEnv u ρ))) =
        evalPV1Pure mStep2 (consEnv x (consEnv u ρ)) := by
      simp only [mStep3, mStep2, evalPV1Pure_comp, hEnvSt1_3, hEnvSt1_2]
    simp only [valid3, valid2, evalPV1Pure_iteFn, hIsTop3, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn,
      hW3, hW2, evalPV1Pure_zero, evalPV1Pure_leBFn, hIn3, hIn2, hm0, hSt3, hSt2, hT3, hT2, hmS]
  have hGam3 : ∀ ρ u x y, evalPV1Pure gam3 (consEnv y (consEnv x (consEnv u ρ))) =
      if allΓCexBool Γ ρ u y then 1 else 0 := by
    intro ρ u x y
    simp only [gam3, evalPV1Pure_comp]
    have harg : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun q => .proj q.succ.succ) i)
        (consEnv y (consEnv x (consEnv u ρ)))) = consEnv y (consEnv u ρ) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [harg, evalPV1Pure_allΓCexFn Γ hΓ]
  have hC0_3 : ∀ ρ u x y, evalPV1Pure c0_3 (consEnv y (consEnv x (consEnv u ρ))) =
      evalPV1Pure P₀.colorBound (consEnv u ρ) :=
    fun ρ u x y => evalPV1Pure_comp_shift2 P₀.colorBound y x (consEnv u ρ)
  have hW_mod_bl : ∀ ρ u x,
      bitLen ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) % 2 ^ bitLen (evalPV1Pure wMask ρ)) ≤
        bitLen (evalPV1Pure wMask ρ) := fun ρ u x =>
    bitLen_le_iff_lt_two_pow.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  { nodeBound := lexPackFn wMask1 mMask1 t1 (.zero (ctx + 1)) P₀.nodeBound
    colorBound := maxFn (maxFn P₀.colorBound cStepMax1) cPhiT1
    isLeaf := iteFn valid2
      (iteFn isBridge2 (.zero (ctx + 2))
        (iteFn isTop2 (.comp P₀.isLeaf envP0_2) (.comp Pstep.isLeaf envSt2_2)))
      (onePV1 (ctx + 2))
    next := iteFn isBridge2
      (lexPackFn wMask2 mMask2 (predFn st2) trimNextW2 nextRoot2)
      (lexPackFn wMask2 mMask2 st2 w2
        (iteFn isTop2 (.comp P₀.next envP0_2) (.comp Pstep.next envSt2_2)))
    hasColor := iteFn valid3
      (orBoolFn gam3
        (iteFn isTop3
          (andBoolFn (leBFn (.proj 0) c0_3) (.comp P₀.hasColor envP0_3))
          (andBoolFn (leBFn (.proj 0) cStep3) (.comp Pstep.hasColor envSt3))))
      (onePV1 (ctx + 3))
    leafKind := iteFn valid2
      (iteFn isTop2 (.comp P₀.leafKind envP0_2) (.comp Pstep.leafKind envSt2_2))
      (onePV1 (ctx + 2))
    helperCol := iteFn isTop2 (.comp P₀.helperCol envP0_2) (.comp Pstep.helperCol envSt2_2)
    leafIdx := iteFn valid2
      (iteFn isTop2 (.comp P₀.leafIdx envP0_2) (.comp Pstep.leafIdx envSt2_2))
      (.zero (ctx + 2))
    leafWit := iteFn valid2
      (iteFn (eqBFn (iteFn isTop2 (.comp P₀.leafIdx envP0_2) (.comp Pstep.leafIdx envSt2_2)) (.zero (ctx + 2)))
        (.comp (trimS2Wit (φ.subst (substOne t))) (Fin.cases rawWit2 (fun i => .proj i.succ.succ)))
        (iteFn isTop2 (.comp P₀.leafWit envP0_2)
          (.comp (trimDeltaFn Δ)
            (Fin.cases (predFn (.comp Pstep.leafIdx envSt2_2))
              (Fin.cases (.comp Pstep.leafWit envSt2_2) (fun i => .proj i.succ.succ))))))
      (.zero (ctx + 2))
    step_dec := fun ρ u x _ hL => by
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      let k := evalTermPure ρ t - st - 1
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      have hmM2 : evalPV1Pure mMask2 (consEnv x (consEnv u ρ)) = mM := evalPV1Pure_comp_shift1 mMask1 x (consEnv u ρ)
      have hwM2 : evalPV1Pure wMask2 (consEnv x (consEnv u ρ)) = wM := evalPV1Pure_comp_shift2 wMask x u ρ
      have hin_def : x % 2 ^ bitLen mM = inn := rfl
      have hw_def : (x / 2 ^ bitLen mM) % 2 ^ bitLen wM = w := rfl
      have hst_def : (x / 2 ^ bitLen mM) / 2 ^ bitLen wM = st := rfl
      have hk_def : evalTermPure ρ t - st - 1 = k := rfl
      have hrepack : x = lexPackNat wM mM st w inn := (lexPackNat_repack wM mM x).symm
      have hst_ev : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := hSt2 ρ u x
      have hw_ev : evalPV1Pure w2 (consEnv x (consEnv u ρ)) = w := hW2 ρ u x
      have hin_ev : evalPV1Pure in2 (consEnv x (consEnv u ρ)) = inn := hIn2 ρ u x
      have htop_ev : evalPV1Pure isTop2 (consEnv x (consEnv u ρ)) =
          if st = evalTermPure ρ t then 1 else 0 := hIsTop2 ρ u x
      have hv : evalPV1Pure valid2 (consEnv x (consEnv u ρ)) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, hz, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_onePV1] at hL
        exact Nat.one_ne_zero hL
      by_cases hbr : evalPV1Pure isBridge2 (consEnv x (consEnv u ρ)) ≠ 0
      · have hst_pos : st ≠ 0 := by
          intro hz
          simp only [isBridge2, evalPV1Pure_andBoolFn, hst_ev, hz, ne_eq, not_true_eq_false,
            false_and, ite_false] at hbr
        simp only [evalPV1Pure_iteFn, ne_eq, hbr, not_false_eq_true, ite_true,
          evalPV1Pure_lexPackFn, hwM2, hmM2, evalPV1Pure_predFn, hst_ev]
        conv_rhs => rw [hrepack]
        exact lexPackNat_lt_stage (by omega)
      · have hbr0 : evalPV1Pure isBridge2 (consEnv x (consEnv u ρ)) = 0 := by omega
        by_cases htop : st = evalTermPure ρ t
        · have hin_le : inn ≤ evalPV1Pure P₀.nodeBound (consEnv u ρ) := by
            simp only [valid2, evalPV1Pure_iteFn, htop_ev, htop, ite_true, ne_eq, Nat.one_ne_zero,
              not_false_eq_true, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, hin_ev, m0_2,
              evalPV1Pure_comp_shift1] at hv
            by_cases hl : inn ≤ evalPV1Pure P₀.nodeBound (consEnv u ρ)
            · exact hl
            · simp only [ne_eq, hl, ite_false, not_true_eq_false, and_false, false_and] at hv
          simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hbr0,
            not_true_eq_false, ite_false, htop_ev, htop, Nat.one_ne_zero, evalPV1Pure_comp,
            hEnvP0_2, hmM, hin_def] at hL
          have hdec := P₀.step_dec ρ u inn hin_le hL
          simp only [evalPV1Pure_iteFn, ne_eq, hbr0, not_true_eq_false, ite_false,
            evalPV1Pure_lexPackFn, hwM2, hmM2, hst_ev, hw_ev, htop_ev, htop, ite_true,
            Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_comp, hEnvP0_2, hmM, hin_def]
          conv_rhs => rw [hrepack, htop]
          exact lexPackNat_lt_inner (Nat.le_trans (bitLen_mono hin_le) (hM0_bl ρ u)) hdec
        · have hv_parts : st ≤ evalTermPure ρ t ∧
              inn ≤ evalPV1Pure Pstep.nodeBound (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ)) := by
            simp only [valid2, evalPV1Pure_iteFn, htop_ev, htop, ite_false, ne_eq,
              not_true_eq_false, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, hst_ev, hT2, hin_ev,
              mStep2, evalPV1Pure_comp, hEnvSt1_2, hmM, hwM, hw_def, hst_def, hk_def] at hv
            refine ⟨?_, ?_⟩
            · by_cases h1 : st ≤ evalTermPure ρ t
              · exact h1
              · simp only [ne_eq, h1, ite_false, not_true_eq_false, and_false, false_and] at hv
            · by_cases h2 : inn ≤ evalPV1Pure Pstep.nodeBound (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))
              · exact h2
              · simp only [ne_eq, h2, ite_false, not_true_eq_false, and_false, false_and] at hv
          simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hbr0,
            not_true_eq_false, ite_false, htop_ev, htop, evalPV1Pure_comp, hEnvSt2_2, hmM, hwM,
            hin_def, hw_def, hst_def, hk_def] at hL
          have hdec := Pstep.step_dec (consEnv k ρ) (pairNat w (pairNat 0 u)) inn hv_parts.2 hL
          simp only [evalPV1Pure_iteFn, ne_eq, hbr0, not_true_eq_false, ite_false,
            evalPV1Pure_lexPackFn, hwM2, hmM2, hst_ev, hw_ev, htop_ev, htop, evalPV1Pure_comp,
            hEnvSt2_2, hmM, hwM, hin_def, hw_def, hst_def, hk_def]
          conv_rhs => rw [hrepack]
          exact lexPackNat_lt_inner
            (Nat.le_trans (bitLen_mono hv_parts.2) (hMStep_bl ρ u k w (by omega) (hW_mod_bl ρ u x)))
            hdec
    col_mono := fun ρ u x y _ hL hC => by
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      let k := evalTermPure ρ t - st - 1
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      have hmM2 : evalPV1Pure mMask2 (consEnv x (consEnv u ρ)) = mM := evalPV1Pure_comp_shift1 mMask1 x (consEnv u ρ)
      have hwM2 : evalPV1Pure wMask2 (consEnv x (consEnv u ρ)) = wM := evalPV1Pure_comp_shift2 wMask x u ρ
      have hin_def : x % 2 ^ bitLen mM = inn := rfl
      have hw_def : (x / 2 ^ bitLen mM) % 2 ^ bitLen wM = w := rfl
      have hst_def : (x / 2 ^ bitLen mM) / 2 ^ bitLen wM = st := rfl
      have hk_def : evalTermPure ρ t - st - 1 = k := rfl
      have hst_ev : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := hSt2 ρ u x
      have hw_ev : evalPV1Pure w2 (consEnv x (consEnv u ρ)) = w := hW2 ρ u x
      have hin_ev : evalPV1Pure in2 (consEnv x (consEnv u ρ)) = inn := hIn2 ρ u x
      have htop_ev : evalPV1Pure isTop2 (consEnv x (consEnv u ρ)) =
          if st = evalTermPure ρ t then 1 else 0 := hIsTop2 ρ u x
      have hv : evalPV1Pure valid2 (consEnv x (consEnv u ρ)) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, hz, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_onePV1] at hL
        exact Nat.one_ne_zero hL
      by_cases hbr : evalPV1Pure isBridge2 (consEnv x (consEnv u ρ)) ≠ 0
      · have hst_pos : st ≠ 0 := by
          intro hz
          simp only [isBridge2, evalPV1Pure_andBoolFn, hst_ev, hz, ne_eq, not_true_eq_false,
            false_and, ite_false] at hbr
        by_cases htop : st = evalTermPure ρ t
        · have hv0 : w = 0 ∧ inn ≤ evalPV1Pure P₀.nodeBound (consEnv u ρ) := by
            simp only [valid2, evalPV1Pure_iteFn, htop_ev, htop, ite_true, ne_eq, Nat.one_ne_zero,
              not_false_eq_true, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, hw_ev, evalPV1Pure_zero,
              evalPV1Pure_leBFn, hin_ev, m0_2, evalPV1Pure_comp_shift1] at hv
            refine ⟨?_, ?_⟩
            · by_cases h1 : w = 0
              · exact h1
              · simp only [ne_eq, h1, ite_false, not_true_eq_false, and_false, false_and] at hv
            · by_cases h2 : inn ≤ evalPV1Pure P₀.nodeBound (consEnv u ρ)
              · exact h2
              · simp only [ne_eq, h2, ite_false, not_true_eq_false, and_false, false_and] at hv
          have hp0_l : evalPV1Pure P₀.isLeaf (consEnv inn (consEnv u ρ)) ≠ 0 ∧
              evalPV1Pure P₀.leafKind (consEnv inn (consEnv u ρ)) ≠ 0 ∧
              evalPV1Pure P₀.leafIdx (consEnv inn (consEnv u ρ)) = 0 := by
            simp only [isBridge2, evalPV1Pure_andBoolFn, hst_ev, hst_pos, ne_eq, not_false_eq_true,
              true_and, evalPV1Pure_iteFn, htop_ev, htop, ite_true, Nat.one_ne_zero, isP0Leaf2,
              evalPV1Pure_eqBFn, evalPV1Pure_zero, evalPV1Pure_comp, hEnvP0_2, hmM, hin_def] at hbr
            refine ⟨?_, ?_, ?_⟩
            · intro hz; simp only [ne_eq, hz, ite_false, not_true_eq_false, and_false, false_and] at hbr
            · intro hz; simp only [ne_eq, hz, ite_false, not_true_eq_false, and_false, false_and] at hbr
            · by_cases hi : evalPV1Pure P₀.leafIdx (consEnv inn (consEnv u ρ)) = 0
              · exact hi
              · simp only [ne_eq, hi, ite_false, not_true_eq_false, and_false, false_and] at hbr
          let wRaw := evalPV1Pure P₀.leafWit (consEnv inn (consEnv u ρ))
          let w' := evalPV1Pure (trimS2Wit φ) (consEnv wRaw (consEnv 0 ρ))
          let rN := evalPV1Pure Pstep.nodeBound (consEnv (pairNat w' (pairNat 0 u)) (consEnv 0 ρ))
          have htrim_ev : evalPV1Pure trimNextW2 (consEnv x (consEnv u ρ)) = w' := by
            simp only [trimNextW2, evalPV1Pure_comp]
            congr 1; funext i; cases i using Fin.cases with
            | zero =>
                change evalPV1Pure rawWit2 (consEnv x (consEnv u ρ)) = wRaw
                simp only [rawWit2, evalPV1Pure_iteFn, htop_ev, htop, ite_true, ne_eq,
                  Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_comp, hEnvP0_2, hmM, hin_def]; rfl
            | succ q => cases q using Fin.cases with
              | zero =>
                  change evalPV1Pure nextK2 (consEnv x (consEnv u ρ)) = 0
                  simp only [nextK2, evalPV1Pure_iteFn, htop_ev, htop, ite_true, ne_eq,
                    Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_zero]
              | succ _ => rfl
          have hrN_ev : evalPV1Pure nextRoot2 (consEnv x (consEnv u ρ)) = rN := by
            simp only [nextRoot2, evalPV1Pure_comp]
            congr 1; funext i; cases i using Fin.cases with
            | zero =>
                change evalPV1Pure (pairFn trimNextW2 (pairFn (.zero (ctx + 2)) (.proj 1)))
                  (consEnv x (consEnv u ρ)) = pairNat w' (pairNat 0 u)
                simp only [evalPV1Pure_pairFn, htrim_ev, evalPV1Pure_zero, evalPV1Pure_proj,
                  consEnv_one]
            | succ q => cases q using Fin.cases with
              | zero =>
                  change evalPV1Pure nextK2 (consEnv x (consEnv u ρ)) = 0
                  simp only [nextK2, evalPV1Pure_iteFn, htop_ev, htop, ite_true, ne_eq,
                    Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_zero]
              | succ _ => rfl
          have hnxt_ev : evalPV1Pure (iteFn isBridge2
              (lexPackFn wMask2 mMask2 (predFn st2) trimNextW2 nextRoot2)
              (lexPackFn wMask2 mMask2 st2 w2
                (iteFn isTop2 (.comp P₀.next envP0_2) (.comp Pstep.next envSt2_2))))
              (consEnv x (consEnv u ρ)) = lexPackNat wM mM (st - 1) w' rN := by
            simp only [evalPV1Pure_iteFn, ne_eq, hbr, not_false_eq_true, ite_true,
              evalPV1Pure_lexPackFn, hwM2, hmM2, evalPV1Pure_predFn, hst_ev, htrim_ev, hrN_ev]
          rw [hnxt_ev] at hC
          obtain ⟨hw'_wb, hw'_tr⟩ := trimS2Wit_spec φ (consEnv 0 ρ) wRaw hφ
          have hw'_bl : bitLen w' ≤ bitLen wM := hW_bl ρ 0 w' (Nat.zero_le _) hw'_wb
          have hrN_bl : bitLen rN ≤ bitLen mM := hMStep_bl ρ u 0 w' (Nat.zero_le _) hw'_bl
          obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := st - 1)
            (w := w') (inner := rN) hw'_bl hrN_bl
          have hst1_ne : st - 1 ≠ evalTermPure ρ t := by omega
          have hst1_le : st - 1 ≤ evalTermPure ρ t := by omega
          have hk0 : evalTermPure ρ t - (st - 1) - 1 = 0 := by omega
          have hv_nxt : evalPV1Pure valid2 (consEnv (lexPackNat wM mM (st - 1) w' rN) (consEnv u ρ)) ≠ 0 := by
            have hrN_le : rN ≤ evalPV1Pure Pstep.nodeBound (consEnv (pairNat w' (pairNat 0 u)) (consEnv 0 ρ)) :=
              Nat.le_refl _
            simp only [valid2, evalPV1Pure_iteFn, hIsTop2, hmM, hwM, hu3, hst1_ne, ite_false,
              ne_eq, not_true_eq_false, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, hSt2, hT2, hIn2,
              hu1, hst1_le, mStep2, evalPV1Pure_comp, hEnvSt1_2, hu2, hk0, hrN_le, ite_true,
              Nat.one_ne_zero, not_false_eq_true, and_self]
          rw [evalPV1Pure_iteFn, hVal3] at hC ⊢
          simp only [ne_eq, hv_nxt, hv, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn, hGam3,
            evalPV1Pure_iteFn, hIsTop3, hIsTop2, hmM, hwM, hu3, hst1_ne, ite_false,
            not_true_eq_false, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
            evalPV1Pure_proj, consEnv_zero, hC0_3, cStep3, evalPV1Pure_comp,
            hEnvP0_3, hEnvSt1_3, hEnvSt3, hu1, hu2, hk0, hin_def, hst_def] at hC ⊢
          simp only [htop, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true] at hC ⊢
          cases hg : allΓCexBool Γ ρ u y with
          | true => simp only [ne_eq, ite_true, Nat.one_ne_zero, not_false_eq_true, true_or]
          | false =>
              simp only [ne_eq, hg, Bool.false_eq_true, ite_false, not_true_eq_false, false_or] at hC ⊢
              by_cases hlc : y ≤ evalPV1Pure Pstep.colorBound (consEnv (pairNat w' (pairNat 0 u)) (consEnv 0 ρ))
              · simp only [ne_eq, hlc, ite_true, Nat.one_ne_zero, not_false_eq_true, true_and] at hC
                have hpn : evalPV1Pure Pstep.hasColor (consEnv y (consEnv rN
                    (consEnv (pairNat w' (pairNat 0 u)) (consEnv 0 ρ)))) ≠ 0 := by
                  intro hz; simp only [ne_eq, hz, not_true_eq_false, ite_false] at hC
                have hrub := Pstep.root_ub (consEnv 0 ρ) (pairNat w' (pairNat 0 u)) y hlc hpn
                simp only [allΓCexBool, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at hrub
                rcases hrub with hφ_c | hbad | hg2
                · have hraw_c : s2CexBool (consEnv 0 ρ) wRaw y φ = true := hw'_tr y hφ_c
                  have hsub0 : s2CexBool ρ wRaw y (φ.subst (substOne zeroTerm)) = true := by
                    rw [s2CexBool_subst]
                    have heq : (fun i => evalTermPure ρ (substOne zeroTerm i)) = consEnv 0 ρ := by
                      funext i; cases i using Fin.cases <;> rfl
                    rw [heq]; exact hraw_c
                  obtain ⟨hs0, _, hcex0⟩ := P₀.delta_ok ρ u inn hv0.2 hp0_l.1 hp0_l.2.1
                  let Δ0 : List (BussForm ctx) := φ.subst (substOne zeroTerm) :: Δ
                  have hsub0' : s2CexBool ρ wRaw y
                      (Δ0[evalPV1Pure P₀.leafIdx (consEnv inn (consEnv u ρ))]'hs0) = true := by
                    simp only [Δ0, hp0_l.2.2, List.getElem_cons_zero]; exact hsub0
                  obtain ⟨hlc0, hpc0⟩ := hcex0 y hsub0'
                  simp only [ne_eq, hlc0, hpc0, ite_true, Nat.one_ne_zero, not_false_eq_true,
                    and_self]
                · exfalso
                  have h1_le : evalTermPure (consEnv 0 ρ) (succTerm (.var 0)) ≤
                      evalTermPure (consEnv 0 ρ) (t.rename Fin.succ) := by
                    have htr : evalTermPure (consEnv 0 ρ) (t.rename Fin.succ) = evalTermPure ρ t :=
                      evalTermPure_rename Fin.succ (consEnv 0 ρ) t
                    have hsc : evalTermPure (consEnv 0 ρ) (succTerm (.var 0)) = 0 + 1 :=
                      evalTermPure_succTerm (consEnv 0 ρ) (.var 0)
                    rw [hsc, htr]; omega
                  simp only [s2CexBool, Bool.and_eq_true, decide_eq_true_eq] at hbad
                  exact hbad.2 h1_le
                · exfalso
                  rw [allΓCexBool_map_rename_succ, hg] at hg2; cases hg2
              · simp only [ne_eq, hlc, ite_false, not_true_eq_false, false_and] at hC
        · have hv_parts : st ≤ evalTermPure ρ t ∧
              inn ≤ evalPV1Pure Pstep.nodeBound (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ)) := by
            simp only [valid2, evalPV1Pure_iteFn, htop_ev, htop, ite_false, ne_eq,
              not_true_eq_false, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, hst_ev, hT2, hin_ev,
              mStep2, evalPV1Pure_comp, hEnvSt1_2, hmM, hwM, hw_def, hst_def, hk_def] at hv
            refine ⟨?_, ?_⟩
            · by_cases h1 : st ≤ evalTermPure ρ t
              · exact h1
              · simp only [ne_eq, h1, ite_false, not_true_eq_false, and_false, false_and] at hv
            · by_cases h2 : inn ≤ evalPV1Pure Pstep.nodeBound (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))
              · exact h2
              · simp only [ne_eq, h2, ite_false, not_true_eq_false, and_false, false_and] at hv
          have hpS_l : evalPV1Pure Pstep.isLeaf (consEnv inn (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))) ≠ 0 ∧
              evalPV1Pure Pstep.leafKind (consEnv inn (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))) ≠ 0 ∧
              evalPV1Pure Pstep.leafIdx (consEnv inn (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))) = 0 := by
            simp only [isBridge2, evalPV1Pure_andBoolFn, hst_ev, hst_pos, ne_eq, not_false_eq_true,
              true_and, evalPV1Pure_iteFn, htop_ev, htop, ite_false, not_true_eq_false, isStLeaf2,
              evalPV1Pure_eqBFn, evalPV1Pure_zero, evalPV1Pure_comp, hEnvSt2_2, hmM, hwM, hin_def,
              hw_def, hst_def, hk_def] at hbr
            refine ⟨?_, ?_, ?_⟩
            · intro hz; simp only [ne_eq, hz, ite_false, not_true_eq_false, and_false, false_and] at hbr
            · intro hz; simp only [ne_eq, hz, ite_false, not_true_eq_false, and_false, false_and] at hbr
            · by_cases hi : evalPV1Pure Pstep.leafIdx
                  (consEnv inn (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))) = 0
              · exact hi
              · simp only [ne_eq, hi, ite_false, not_true_eq_false, and_false, false_and] at hbr
          let wRaw := evalPV1Pure Pstep.leafWit (consEnv inn (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ)))
          let w' := evalPV1Pure (trimS2Wit φ) (consEnv wRaw (consEnv (k + 1) ρ))
          let rN := evalPV1Pure Pstep.nodeBound (consEnv (pairNat w' (pairNat 0 u)) (consEnv (k + 1) ρ))
          have htrim_ev : evalPV1Pure trimNextW2 (consEnv x (consEnv u ρ)) = w' := by
            simp only [trimNextW2, evalPV1Pure_comp]
            congr 1; funext i; cases i using Fin.cases with
            | zero =>
                change evalPV1Pure rawWit2 (consEnv x (consEnv u ρ)) = wRaw
                simp only [rawWit2, evalPV1Pure_iteFn, htop_ev, htop, ite_false, ne_eq,
                  not_true_eq_false, evalPV1Pure_comp, hEnvSt2_2, hmM, hwM, hin_def, hw_def,
                  hst_def, hk_def]; rfl
            | succ q => cases q using Fin.cases with
              | zero =>
                  change evalPV1Pure nextK2 (consEnv x (consEnv u ρ)) = k + 1
                  simp only [nextK2, evalPV1Pure_iteFn, htop_ev, htop, ite_false, ne_eq,
                    not_true_eq_false, evalPV1Pure_succFn, hK2, hmM, hwM, hst_def, hk_def]
              | succ _ => rfl
          have hrN_ev : evalPV1Pure nextRoot2 (consEnv x (consEnv u ρ)) = rN := by
            simp only [nextRoot2, evalPV1Pure_comp]
            congr 1; funext i; cases i using Fin.cases with
            | zero =>
                change evalPV1Pure (pairFn trimNextW2 (pairFn (.zero (ctx + 2)) (.proj 1)))
                  (consEnv x (consEnv u ρ)) = pairNat w' (pairNat 0 u)
                simp only [evalPV1Pure_pairFn, htrim_ev, evalPV1Pure_zero, evalPV1Pure_proj,
                  consEnv_one]
            | succ q => cases q using Fin.cases with
              | zero =>
                  change evalPV1Pure nextK2 (consEnv x (consEnv u ρ)) = k + 1
                  simp only [nextK2, evalPV1Pure_iteFn, htop_ev, htop, ite_false, ne_eq,
                    not_true_eq_false, evalPV1Pure_succFn, hK2, hmM, hwM, hst_def, hk_def]
              | succ _ => rfl
          have hnxt_ev : evalPV1Pure (iteFn isBridge2
              (lexPackFn wMask2 mMask2 (predFn st2) trimNextW2 nextRoot2)
              (lexPackFn wMask2 mMask2 st2 w2
                (iteFn isTop2 (.comp P₀.next envP0_2) (.comp Pstep.next envSt2_2))))
              (consEnv x (consEnv u ρ)) = lexPackNat wM mM (st - 1) w' rN := by
            simp only [evalPV1Pure_iteFn, ne_eq, hbr, not_false_eq_true, ite_true,
              evalPV1Pure_lexPackFn, hwM2, hmM2, evalPV1Pure_predFn, hst_ev, htrim_ev, hrN_ev]
          rw [hnxt_ev] at hC
          obtain ⟨hw'_wb, hw'_tr⟩ := trimS2Wit_spec φ (consEnv (k + 1) ρ) wRaw hφ
          have hw'_bl : bitLen w' ≤ bitLen wM := hW_bl ρ (k + 1) w' (by omega) hw'_wb
          have hrN_bl : bitLen rN ≤ bitLen mM := hMStep_bl ρ u (k + 1) w' (by omega) hw'_bl
          obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := st - 1)
            (w := w') (inner := rN) hw'_bl hrN_bl
          have hst1_ne : st - 1 ≠ evalTermPure ρ t := by omega
          have hst1_le : st - 1 ≤ evalTermPure ρ t := by omega
          have hk1 : evalTermPure ρ t - (st - 1) - 1 = k + 1 := by omega
          have hv_nxt : evalPV1Pure valid2 (consEnv (lexPackNat wM mM (st - 1) w' rN) (consEnv u ρ)) ≠ 0 := by
            have hrN_le : rN ≤ evalPV1Pure Pstep.nodeBound (consEnv (pairNat w' (pairNat 0 u)) (consEnv (k + 1) ρ)) :=
              Nat.le_refl _
            simp only [valid2, evalPV1Pure_iteFn, hIsTop2, hmM, hwM, hu3, hst1_ne, ite_false,
              ne_eq, not_true_eq_false, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, hSt2, hT2, hIn2,
              hu1, hst1_le, mStep2, evalPV1Pure_comp, hEnvSt1_2, hu2, hk1, hrN_le, ite_true,
              Nat.one_ne_zero, not_false_eq_true, and_self]
          rw [evalPV1Pure_iteFn, hVal3] at hC ⊢
          simp only [ne_eq, hv_nxt, hv, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn, hGam3,
            evalPV1Pure_iteFn, hIsTop3, hIsTop2, hmM, hwM, hu3, hst1_ne, hst_def, htop, ite_false,
            not_true_eq_false, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
            consEnv_zero, cStep3, evalPV1Pure_comp, hEnvSt1_3, hEnvSt3, hu1, hu2, hk1, hin_def,
            hw_def, hk_def] at hC ⊢
          cases hg : allΓCexBool Γ ρ u y with
          | true => simp only [ne_eq, ite_true, Nat.one_ne_zero, not_false_eq_true, true_or]
          | false =>
              simp only [ne_eq, hg, Bool.false_eq_true, ite_false, not_true_eq_false, false_or] at hC ⊢
              by_cases hlc : y ≤ evalPV1Pure Pstep.colorBound (consEnv (pairNat w' (pairNat 0 u)) (consEnv (k + 1) ρ))
              · simp only [ne_eq, hlc, ite_true, Nat.one_ne_zero, not_false_eq_true, true_and] at hC
                have hpn : evalPV1Pure Pstep.hasColor (consEnv y (consEnv rN
                    (consEnv (pairNat w' (pairNat 0 u)) (consEnv (k + 1) ρ)))) ≠ 0 := by
                  intro hz; simp only [ne_eq, hz, not_true_eq_false, ite_false] at hC
                have hrub := Pstep.root_ub (consEnv (k + 1) ρ) (pairNat w' (pairNat 0 u)) y hlc hpn
                simp only [allΓCexBool, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at hrub
                rcases hrub with hφ_c | hbad | hg2
                · have hraw_c : s2CexBool (consEnv (k + 1) ρ) wRaw y φ = true := hw'_tr y hφ_c
                  have hsubk : s2CexBool (consEnv k ρ) wRaw y
                      (φ.subst (substZeroInPlace (succTerm (.var 0)))) = true := by
                    rw [s2CexBool_subst]
                    have heq : (fun i => evalTermPure (consEnv k ρ) (substZeroInPlace (succTerm (.var 0)) i)) =
                        consEnv (k + 1) ρ := by
                      funext i; cases i using Fin.cases with
                      | zero => exact evalTermPure_succTerm (consEnv k ρ) (.var 0)
                      | succ _ => rfl
                    rw [heq]; exact hraw_c
                  obtain ⟨hsS, _, hcexS⟩ := Pstep.delta_ok (consEnv k ρ) (pairNat w (pairNat 0 u))
                    inn hv_parts.2 hpS_l.1 hpS_l.2.1
                  let ΔS : List (BussForm (ctx + 1)) :=
                    φ.subst (substZeroInPlace (succTerm (.var 0))) :: Δ.map (·.rename Fin.succ)
                  have hsubk' : s2CexBool (consEnv k ρ) wRaw y
                      (ΔS[evalPV1Pure Pstep.leafIdx
                        (consEnv inn (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ)))]'hsS) =
                      true := by simp only [ΔS, hpS_l.2.2, List.getElem_cons_zero]; exact hsubk
                  obtain ⟨hlcS, hpcS⟩ := hcexS y hsubk'
                  simp only [ne_eq, hlcS, hpcS, ite_true, Nat.one_ne_zero, not_false_eq_true,
                    and_self]
                · exfalso
                  have hle_k : evalTermPure (consEnv (k + 1) ρ) (succTerm (.var 0)) ≤
                      evalTermPure (consEnv (k + 1) ρ) (t.rename Fin.succ) := by
                    have htr : evalTermPure (consEnv (k + 1) ρ) (t.rename Fin.succ) =
                        evalTermPure ρ t :=
                      evalTermPure_rename Fin.succ (consEnv (k + 1) ρ) t
                    have hsc : evalTermPure (consEnv (k + 1) ρ) (succTerm (.var 0)) = (k + 1) + 1 :=
                      evalTermPure_succTerm (consEnv (k + 1) ρ) (.var 0)
                    rw [hsc, htr]; omega
                  simp only [s2CexBool, Bool.and_eq_true, decide_eq_true_eq] at hbad
                  exact hbad.2 hle_k
                · exfalso
                  rw [allΓCexBool_map_rename_succ, hg] at hg2; cases hg2
              · simp only [ne_eq, hlc, ite_false, not_true_eq_false, false_and] at hC
      · have hbr0 : evalPV1Pure isBridge2 (consEnv x (consEnv u ρ)) = 0 := by omega
        by_cases htop : st = evalTermPure ρ t
        · have hv0 : w = 0 ∧ inn ≤ evalPV1Pure P₀.nodeBound (consEnv u ρ) := by
            simp only [valid2, evalPV1Pure_iteFn, htop_ev, htop, ite_true, ne_eq, Nat.one_ne_zero,
              not_false_eq_true, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, hw_ev, evalPV1Pure_zero,
              evalPV1Pure_leBFn, hin_ev, m0_2, evalPV1Pure_comp_shift1] at hv
            refine ⟨?_, ?_⟩
            · by_cases h1 : w = 0
              · exact h1
              · simp only [ne_eq, h1, ite_false, not_true_eq_false, and_false, false_and] at hv
            · by_cases h2 : inn ≤ evalPV1Pure P₀.nodeBound (consEnv u ρ)
              · exact h2
              · simp only [ne_eq, h2, ite_false, not_true_eq_false, and_false, false_and] at hv
          simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hbr0,
            not_true_eq_false, ite_false, htop_ev, htop, Nat.one_ne_zero, evalPV1Pure_comp,
            hEnvP0_2, hmM, hin_def] at hL
          have hdec := P₀.step_dec ρ u inn hv0.2 hL
          let nxtIn := evalPV1Pure P₀.next (consEnv inn (consEnv u ρ))
          have hnxt_ev : evalPV1Pure (iteFn isBridge2
              (lexPackFn wMask2 mMask2 (predFn st2) trimNextW2 nextRoot2)
              (lexPackFn wMask2 mMask2 st2 w2
                (iteFn isTop2 (.comp P₀.next envP0_2) (.comp Pstep.next envSt2_2))))
              (consEnv x (consEnv u ρ)) = lexPackNat wM mM st w nxtIn := by
            simp only [evalPV1Pure_iteFn, ne_eq, hbr0, not_true_eq_false, ite_false,
              evalPV1Pure_lexPackFn, hwM2, hmM2, hst_ev, hw_ev, htop_ev, htop, ite_true,
              Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_comp, hEnvP0_2, hmM, hin_def]; rfl
          rw [hnxt_ev] at hC
          have hnxt_bl : bitLen nxtIn ≤ bitLen mM :=
            Nat.le_trans (bitLen_mono (Nat.le_trans (Nat.le_of_lt hdec) hv0.2)) (hM0_bl ρ u)
          obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := st)
            (w := w) (inner := nxtIn) (hW_mod_bl ρ u x) hnxt_bl
          have hv_nxt : evalPV1Pure valid2 (consEnv (lexPackNat wM mM st w nxtIn) (consEnv u ρ)) ≠ 0 := by
            have hle_n : nxtIn ≤ evalPV1Pure P₀.nodeBound (consEnv u ρ) :=
              Nat.le_trans (Nat.le_of_lt hdec) hv0.2
            simp only [valid2, evalPV1Pure_iteFn, hIsTop2, hmM, hwM, hu3,
              evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, hW2, hu2, evalPV1Pure_zero,
              evalPV1Pure_leBFn, hIn2, hu1, m0_2, evalPV1Pure_comp_shift1, hle_n]
            simp only [htop, hv0.1, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, and_self]
          rw [evalPV1Pure_iteFn, hVal3] at hC ⊢
          simp only [ne_eq, hv_nxt, hv, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn, hGam3,
            evalPV1Pure_iteFn, hIsTop3, hIsTop2, hmM, hwM, hu3, hst_def,
            evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, hC0_3,
            evalPV1Pure_comp, hEnvP0_3, hu1, hin_def] at hC ⊢
          simp only [htop, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true] at hC ⊢
          cases hg : allΓCexBool Γ ρ u y with
          | true => simp only [ne_eq, ite_true, Nat.one_ne_zero, not_false_eq_true, true_or]
          | false =>
              simp only [ne_eq, hg, Bool.false_eq_true, ite_false, not_true_eq_false, false_or] at hC ⊢
              by_cases hlc : y ≤ evalPV1Pure P₀.colorBound (consEnv u ρ)
              · simp only [ne_eq, hlc, ite_true, Nat.one_ne_zero, not_false_eq_true, true_and] at hC ⊢
                have hpn : evalPV1Pure P₀.hasColor (consEnv y (consEnv nxtIn (consEnv u ρ))) ≠ 0 := by
                  intro hz; simp only [ne_eq, hz, not_true_eq_false, ite_false] at hC
                have hpm := P₀.col_mono ρ u inn y hv0.2 hL hpn
                simp only [ne_eq, hpm, not_false_eq_true, ite_true, Nat.one_ne_zero]
              · simp only [ne_eq, hlc, ite_false, not_true_eq_false, false_and] at hC
        · have hv_parts : st ≤ evalTermPure ρ t ∧
              inn ≤ evalPV1Pure Pstep.nodeBound (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ)) := by
            simp only [valid2, evalPV1Pure_iteFn, htop_ev, htop, ite_false, ne_eq,
              not_true_eq_false, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, hst_ev, hT2, hin_ev,
              mStep2, evalPV1Pure_comp, hEnvSt1_2, hmM, hwM, hw_def, hst_def, hk_def] at hv
            refine ⟨?_, ?_⟩
            · by_cases h1 : st ≤ evalTermPure ρ t
              · exact h1
              · simp only [ne_eq, h1, ite_false, not_true_eq_false, and_false, false_and] at hv
            · by_cases h2 : inn ≤ evalPV1Pure Pstep.nodeBound (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))
              · exact h2
              · simp only [ne_eq, h2, ite_false, not_true_eq_false, and_false, false_and] at hv
          simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hbr0,
            not_true_eq_false, ite_false, htop_ev, htop, evalPV1Pure_comp, hEnvSt2_2, hmM, hwM,
            hin_def, hw_def, hst_def, hk_def] at hL
          have hdec := Pstep.step_dec (consEnv k ρ) (pairNat w (pairNat 0 u)) inn hv_parts.2 hL
          let nxtIn := evalPV1Pure Pstep.next (consEnv inn (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ)))
          have hnxt_ev : evalPV1Pure (iteFn isBridge2
              (lexPackFn wMask2 mMask2 (predFn st2) trimNextW2 nextRoot2)
              (lexPackFn wMask2 mMask2 st2 w2
                (iteFn isTop2 (.comp P₀.next envP0_2) (.comp Pstep.next envSt2_2))))
              (consEnv x (consEnv u ρ)) = lexPackNat wM mM st w nxtIn := by
            simp only [evalPV1Pure_iteFn, ne_eq, hbr0, not_true_eq_false, ite_false,
              evalPV1Pure_lexPackFn, hwM2, hmM2, hst_ev, hw_ev, htop_ev, htop, evalPV1Pure_comp,
              hEnvSt2_2, hmM, hwM, hin_def, hw_def, hst_def, hk_def]; rfl
          rw [hnxt_ev] at hC
          have hnxt_bl : bitLen nxtIn ≤ bitLen mM :=
            Nat.le_trans (bitLen_mono (Nat.le_trans (Nat.le_of_lt hdec) hv_parts.2))
              (hMStep_bl ρ u k w (by omega) (hW_mod_bl ρ u x))
          obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := st)
            (w := w) (inner := nxtIn) (hW_mod_bl ρ u x) hnxt_bl
          have hv_nxt : evalPV1Pure valid2 (consEnv (lexPackNat wM mM st w nxtIn) (consEnv u ρ)) ≠ 0 := by
            have hle_n : nxtIn ≤ evalPV1Pure Pstep.nodeBound (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ)) :=
              Nat.le_trans (Nat.le_of_lt hdec) hv_parts.2
            simp only [valid2, evalPV1Pure_iteFn, hIsTop2, hmM, hwM, hu3, htop, ite_false, ne_eq,
              not_true_eq_false, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, hSt2, hT2, hIn2, hu1,
              hv_parts.1, mStep2, evalPV1Pure_comp, hEnvSt1_2, hu2, hk_def, hle_n, ite_true,
              Nat.one_ne_zero, not_false_eq_true, and_self]
          rw [evalPV1Pure_iteFn, hVal3] at hC ⊢
          simp only [ne_eq, hv_nxt, hv, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn, hGam3,
            evalPV1Pure_iteFn, hIsTop3, hIsTop2, hmM, hwM, hu3, hst_def,
            evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
            consEnv_zero, cStep3, evalPV1Pure_comp, hEnvSt1_3, hEnvSt3, hu1, hu2, hin_def, hw_def,
            hk_def] at hC ⊢
          simp only [htop, ite_false, ne_eq, not_true_eq_false] at hC ⊢
          cases hg : allΓCexBool Γ ρ u y with
          | true => simp only [ne_eq, ite_true, Nat.one_ne_zero, not_false_eq_true, true_or]
          | false =>
              simp only [ne_eq, hg, Bool.false_eq_true, ite_false, not_true_eq_false, false_or] at hC ⊢
              by_cases hlc : y ≤ evalPV1Pure Pstep.colorBound (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))
              · simp only [ne_eq, hlc, ite_true, Nat.one_ne_zero, not_false_eq_true, true_and] at hC ⊢
                have hpn : evalPV1Pure Pstep.hasColor (consEnv y (consEnv nxtIn
                    (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ)))) ≠ 0 := by
                  intro hz; simp only [ne_eq, hz, not_true_eq_false, ite_false] at hC
                have hpm := Pstep.col_mono (consEnv k ρ) (pairNat w (pairNat 0 u)) inn y hv_parts.2 hL hpn
                simp only [ne_eq, hpm, not_false_eq_true, ite_true, Nat.one_ne_zero]
              · simp only [ne_eq, hlc, ite_false, not_true_eq_false, false_and] at hC
    root_ub := fun ρ u y _ hC => by
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let r0 := evalPV1Pure P₀.nodeBound (consEnv u ρ)
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      have hr0_def : evalPV1Pure P₀.nodeBound (consEnv u ρ) = r0 := rfl
      simp only [evalPV1Pure_lexPackFn, wMask1, t1, evalPV1Pure_comp_shift1,
        evalPV1Pure_termToFunc_loc, evalPV1Pure_zero, hmM, hwM, hr0_def] at hC
      obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM)
        (stage := evalTermPure ρ t) (w := 0) (inner := r0)
        (by rw [bitLen_zero]; exact Nat.zero_le _) (hM0_bl ρ u)
      have hv_r : evalPV1Pure valid2 (consEnv (lexPackNat wM mM (evalTermPure ρ t) 0 r0) (consEnv u ρ)) ≠ 0 := by
        have hr_le : r0 ≤ evalPV1Pure P₀.nodeBound (consEnv u ρ) := Nat.le_refl _
        simp only [valid2, evalPV1Pure_iteFn, hIsTop2, hmM, hwM, hu3, ite_true, ne_eq,
          Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, hW2, hu2,
          evalPV1Pure_zero, evalPV1Pure_leBFn, hIn2, hu1, m0_2, evalPV1Pure_comp_shift1, hr_le,
          and_self]
      rw [evalPV1Pure_iteFn, hVal3] at hC
      simp only [ne_eq, hv_r, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn, hGam3,
        evalPV1Pure_iteFn, hIsTop3, hIsTop2, hmM, hwM, hu3, Nat.one_ne_zero, evalPV1Pure_andBoolFn,
        evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, hC0_3, evalPV1Pure_comp,
        hEnvP0_3, hu1] at hC
      cases hg : allΓCexBool Γ ρ u y with
      | true => rfl
      | false =>
          exfalso
          simp only [ne_eq, hg, Bool.false_eq_true, ite_false, not_true_eq_false, false_or] at hC
          by_cases hlc : y ≤ evalPV1Pure P₀.colorBound (consEnv u ρ)
          · simp only [ne_eq, hlc, ite_true, Nat.one_ne_zero, not_false_eq_true, true_and] at hC
            have hpn : evalPV1Pure P₀.hasColor (consEnv y (consEnv r0 (consEnv u ρ))) ≠ 0 := by
              intro hz; simp only [ne_eq, hz, not_true_eq_false, ite_false] at hC
            have hrub := P₀.root_ub ρ u y hlc hpn
            rw [hg] at hrub; cases hrub
          · simp only [ne_eq, hlc, ite_false, not_true_eq_false, false_and] at hC
    helper_ok := fun ρ u x _ hL hK => by
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      let k := evalTermPure ρ t - st - 1
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      have hin_def : x % 2 ^ bitLen mM = inn := rfl
      have hw_def : (x / 2 ^ bitLen mM) % 2 ^ bitLen wM = w := rfl
      have hst_def : (x / 2 ^ bitLen mM) / 2 ^ bitLen wM = st := rfl
      have hk_def : evalTermPure ρ t - st - 1 = k := rfl
      have hst_ev : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := hSt2 ρ u x
      have hin_ev : evalPV1Pure in2 (consEnv x (consEnv u ρ)) = inn := hIn2 ρ u x
      have htop_ev : evalPV1Pure isTop2 (consEnv x (consEnv u ρ)) =
          if st = evalTermPure ρ t then 1 else 0 := hIsTop2 ρ u x
      have hv : evalPV1Pure valid2 (consEnv x (consEnv u ρ)) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_iteFn, hz, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_onePV1] at hK
        exact Nat.one_ne_zero hK
      by_cases htop : st = evalTermPure ρ t
      · have hin_le : inn ≤ evalPV1Pure P₀.nodeBound (consEnv u ρ) := by
          simp only [valid2, evalPV1Pure_iteFn, htop_ev, htop, ite_true, ne_eq, Nat.one_ne_zero,
            not_false_eq_true, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, hin_ev, m0_2,
            evalPV1Pure_comp_shift1] at hv
          by_cases hl : inn ≤ evalPV1Pure P₀.nodeBound (consEnv u ρ)
          · exact hl
          · simp only [ne_eq, hl, ite_false, not_true_eq_false, and_false, false_and] at hv
        simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, htop_ev, htop,
          Nat.one_ne_zero, evalPV1Pure_comp, hEnvP0_2, hmM, hin_def] at hK
        have hbr0 : evalPV1Pure isBridge2 (consEnv x (consEnv u ρ)) = 0 := by
          simp only [isBridge2, evalPV1Pure_andBoolFn, evalPV1Pure_iteFn, htop_ev, htop, ite_true,
            ne_eq, Nat.one_ne_zero, not_false_eq_true, isP0Leaf2, evalPV1Pure_comp, hEnvP0_2, hmM,
            hin_def, hK, not_true_eq_false, false_and, and_false, ite_false]
        simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hbr0,
          not_true_eq_false, ite_false, htop_ev, htop, Nat.one_ne_zero, evalPV1Pure_comp, hEnvP0_2,
          hmM, hin_def] at hL
        obtain ⟨hlc, hpc⟩ := P₀.helper_ok ρ u inn hin_le hL hK
        have hcol : evalPV1Pure (iteFn isTop2 (.comp P₀.helperCol envP0_2) (.comp Pstep.helperCol envSt2_2))
            (consEnv x (consEnv u ρ)) = evalPV1Pure P₀.helperCol (consEnv inn (consEnv u ρ)) := by
          simp only [evalPV1Pure_iteFn, htop_ev, htop, ite_true, ne_eq, Nat.one_ne_zero,
            not_false_eq_true, evalPV1Pure_comp, hEnvP0_2, hmM, hin_def]
        rw [hcol]
        refine ⟨by
            simp only [evalPV1Pure_maxFn]
            exact Nat.le_trans hlc (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)), ?_⟩
        rw [evalPV1Pure_iteFn, hVal3]
        simp only [ne_eq, hv, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn, evalPV1Pure_iteFn,
          hIsTop3, htop_ev, htop, Nat.one_ne_zero, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
          evalPV1Pure_proj, consEnv_zero, hC0_3, evalPV1Pure_comp,
          hEnvP0_3, hmM, hin_def, hlc, hpc, and_self, or_true]
      · have hv_parts : st ≤ evalTermPure ρ t ∧
            inn ≤ evalPV1Pure Pstep.nodeBound (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ)) := by
          simp only [valid2, evalPV1Pure_iteFn, htop_ev, htop, ite_false, ne_eq, not_true_eq_false,
            evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, hst_ev, hT2, hin_ev, mStep2, evalPV1Pure_comp,
            hEnvSt1_2, hmM, hwM, hw_def, hst_def, hk_def] at hv
          refine ⟨?_, ?_⟩
          · by_cases h1 : st ≤ evalTermPure ρ t
            · exact h1
            · simp only [ne_eq, h1, ite_false, not_true_eq_false, and_false, false_and] at hv
          · by_cases h2 : inn ≤ evalPV1Pure Pstep.nodeBound (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))
            · exact h2
            · simp only [ne_eq, h2, ite_false, not_true_eq_false, and_false, false_and] at hv
        simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, htop_ev, htop,
          ite_false, not_true_eq_false, evalPV1Pure_comp, hEnvSt2_2, hmM, hwM, hin_def, hw_def,
          hst_def, hk_def] at hK
        have hbr0 : evalPV1Pure isBridge2 (consEnv x (consEnv u ρ)) = 0 := by
          simp only [isBridge2, evalPV1Pure_andBoolFn, evalPV1Pure_iteFn, htop_ev, htop, ite_false,
            ne_eq, not_true_eq_false, isStLeaf2, evalPV1Pure_comp, hEnvSt2_2, hmM, hwM, hin_def,
            hw_def, hst_def, hk_def, hK, false_and, and_false]
        simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hbr0,
          not_true_eq_false, ite_false, htop_ev, htop, evalPV1Pure_comp, hEnvSt2_2, hmM, hwM,
          hin_def, hw_def, hst_def, hk_def] at hL
        obtain ⟨hlc, hpc⟩ := Pstep.helper_ok (consEnv k ρ) (pairNat w (pairNat 0 u)) inn hv_parts.2 hL hK
        have hcol : evalPV1Pure (iteFn isTop2 (.comp P₀.helperCol envP0_2) (.comp Pstep.helperCol envSt2_2))
            (consEnv x (consEnv u ρ)) =
            evalPV1Pure Pstep.helperCol (consEnv inn (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))) := by
          simp only [evalPV1Pure_iteFn, htop_ev, htop, ite_false, ne_eq, not_true_eq_false,
            evalPV1Pure_comp, hEnvSt2_2, hmM, hwM, hin_def, hw_def, hst_def, hk_def]
        rw [hcol]
        refine ⟨by
            simp only [evalPV1Pure_maxFn]
            exact Nat.le_trans (Nat.le_trans hlc (hCStep_le ρ u k w (by omega) (hW_mod_bl ρ u x)))
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)), ?_⟩
        rw [evalPV1Pure_iteFn, hVal3]
        simp only [ne_eq, hv, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn, evalPV1Pure_iteFn,
          hIsTop3, htop_ev, htop, ite_false, not_true_eq_false, evalPV1Pure_andBoolFn,
          evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, cStep3, evalPV1Pure_comp, hEnvSt1_3,
          hEnvSt3, hmM, hwM, hin_def, hw_def, hst_def, hk_def, hlc, hpc, Nat.one_ne_zero,
          and_self, or_true]
    delta_ok := fun ρ u x _ hL hK => by
      let wM := evalPV1Pure wMask ρ
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      let k := evalTermPure ρ t - st - 1
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hwM : evalPV1Pure wMask ρ = wM := rfl
      have hin_def : x % 2 ^ bitLen mM = inn := rfl
      have hw_def : (x / 2 ^ bitLen mM) % 2 ^ bitLen wM = w := rfl
      have hst_def : (x / 2 ^ bitLen mM) / 2 ^ bitLen wM = st := rfl
      have hk_def : evalTermPure ρ t - st - 1 = k := rfl
      have hst_ev : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := hSt2 ρ u x
      have hin_ev : evalPV1Pure in2 (consEnv x (consEnv u ρ)) = inn := hIn2 ρ u x
      have htop_ev : evalPV1Pure isTop2 (consEnv x (consEnv u ρ)) =
          if st = evalTermPure ρ t then 1 else 0 := hIsTop2 ρ u x
      by_cases hv : evalPV1Pure valid2 (consEnv x (consEnv u ρ)) ≠ 0
      · have hbr0 : evalPV1Pure isBridge2 (consEnv x (consEnv u ρ)) = 0 := by
          by_cases hb : evalPV1Pure isBridge2 (consEnv x (consEnv u ρ)) = 0
          · exact hb
          · simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hb,
              evalPV1Pure_zero, not_true_eq_false] at hL
        by_cases htop : st = evalTermPure ρ t
        · have hin_le : inn ≤ evalPV1Pure P₀.nodeBound (consEnv u ρ) := by
            simp only [valid2, evalPV1Pure_iteFn, htop_ev, htop, ite_true, ne_eq, Nat.one_ne_zero,
              not_false_eq_true, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, hin_ev, m0_2,
              evalPV1Pure_comp_shift1] at hv
            by_cases hl : inn ≤ evalPV1Pure P₀.nodeBound (consEnv u ρ)
            · exact hl
            · simp only [ne_eq, hl, ite_false, not_true_eq_false, and_false, false_and] at hv
          simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hbr0,
            not_true_eq_false, ite_false, htop_ev, htop, Nat.one_ne_zero, evalPV1Pure_comp,
            hEnvP0_2, hmM, hin_def] at hL hK
          obtain ⟨hs0, hwb0, hcex0⟩ := P₀.delta_ok ρ u inn hin_le hL hK
          let idx := evalPV1Pure P₀.leafIdx (consEnv inn (consEnv u ρ))
          have hidx_eval : evalPV1Pure (iteFn valid2
              (iteFn isTop2 (.comp P₀.leafIdx envP0_2) (.comp Pstep.leafIdx envSt2_2))
              (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) = idx := by
            simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, htop_ev, htop,
              Nat.one_ne_zero, evalPV1Pure_comp, hEnvP0_2, hmM, hin_def]; rfl
          have hs_out : idx < (φ.subst (substOne t) :: Δ).length := hs0
          by_cases hidx0 : idx = 0
          · have hst0 : st = 0 := by
              by_contra hst_ne
              have h0' : evalPV1Pure P₀.leafIdx (consEnv inn (consEnv u ρ)) = 0 := hidx0
              simp only [isBridge2, evalPV1Pure_andBoolFn, hst_ev, hst_ne, ne_eq, not_false_eq_true,
                true_and, evalPV1Pure_iteFn, htop_ev, isP0Leaf2,
                evalPV1Pure_eqBFn, evalPV1Pure_zero, evalPV1Pure_comp, hEnvP0_2, hmM, hin_def, hL,
                hK, h0', ite_true, Nat.one_ne_zero, and_self] at hbr0
              simp only [htop, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true,
                not_true_eq_false] at hbr0
            have ht0 : evalTermPure ρ t = 0 := by omega
            let wRaw := evalPV1Pure P₀.leafWit (consEnv inn (consEnv u ρ))
            have hwit_eval : evalPV1Pure (iteFn valid2
                (iteFn (eqBFn (iteFn isTop2 (.comp P₀.leafIdx envP0_2) (.comp Pstep.leafIdx envSt2_2))
                    (.zero (ctx + 2)))
                  (.comp (trimS2Wit (φ.subst (substOne t))) (Fin.cases rawWit2 (fun i => .proj i.succ.succ)))
                  (iteFn isTop2 (.comp P₀.leafWit envP0_2)
                    (.comp (trimDeltaFn Δ)
                      (Fin.cases (predFn (.comp Pstep.leafIdx envSt2_2))
                        (Fin.cases (.comp Pstep.leafWit envSt2_2) (fun i => .proj i.succ.succ))))))
                (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) =
                evalPV1Pure (trimS2Wit (φ.subst (substOne t))) (consEnv wRaw ρ) := by
              have h0' : evalPV1Pure P₀.leafIdx (consEnv inn (consEnv u ρ)) = 0 := hidx0
              simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true,
                evalPV1Pure_eqBFn, htop_ev, htop, Nat.one_ne_zero, evalPV1Pure_comp, hEnvP0_2, hmM,
                hin_def, h0', evalPV1Pure_zero]
              congr 1; funext i; cases i using Fin.cases with
              | zero =>
                  change evalPV1Pure rawWit2 (consEnv x (consEnv u ρ)) = wRaw
                  simp only [rawWit2, evalPV1Pure_iteFn, htop_ev, htop, ite_true, ne_eq,
                    Nat.one_ne_zero, not_false_eq_true, evalPV1Pure_comp, hEnvP0_2, hmM, hin_def]; rfl
              | succ _ => rfl
            obtain ⟨hwb_t, htr_t⟩ := trimS2Wit_spec (φ.subst (substOne t)) ρ wRaw
              (by rw [isSigma2b_subst]; exact hφ)
            refine ⟨by rw [hidx_eval]; exact hs_out, ?_, fun y hy => ?_⟩
            · simp only [hidx_eval, hidx0, hwit_eval, List.getElem_cons_zero]; exact hwb_t
            · simp only [hidx_eval, hidx0, hwit_eval, List.getElem_cons_zero] at hy
              have hy_raw := htr_t y hy
              have hy_0 : s2CexBool ρ wRaw y (φ.subst (substOne zeroTerm)) = true := by
                rw [s2CexBool_subst] at hy_raw ⊢
                have heq : (fun i => evalTermPure ρ (substOne t i)) =
                    (fun i => evalTermPure ρ (substOne zeroTerm i)) := by
                  funext i; cases i using Fin.cases with
                  | zero => exact ht0
                  | succ _ => rfl
                rwa [← heq]
              let Δ0 : List (BussForm ctx) := φ.subst (substOne zeroTerm) :: Δ
              have hy_0' : s2CexBool ρ wRaw y
                  (Δ0[evalPV1Pure P₀.leafIdx (consEnv inn (consEnv u ρ))]'hs0) = true := by
                simp only [Δ0, show evalPV1Pure P₀.leafIdx (consEnv inn (consEnv u ρ)) = 0 from hidx0,
                  List.getElem_cons_zero]; exact hy_0
              obtain ⟨hlc0, hpc0⟩ := hcex0 y hy_0'
              refine ⟨by
                simp only [evalPV1Pure_maxFn]
                exact Nat.le_trans hlc0 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)), ?_⟩
              rw [evalPV1Pure_iteFn, hVal3]
              simp only [ne_eq, hv, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn,
                evalPV1Pure_iteFn, hIsTop3, htop_ev, htop, Nat.one_ne_zero, evalPV1Pure_andBoolFn,
                evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, hC0_3, evalPV1Pure_comp,
                hEnvP0_3, hmM, hin_def, hlc0, hpc0, and_self, or_true]
          · have hwit_eval : evalPV1Pure (iteFn valid2
                (iteFn (eqBFn (iteFn isTop2 (.comp P₀.leafIdx envP0_2) (.comp Pstep.leafIdx envSt2_2))
                    (.zero (ctx + 2)))
                  (.comp (trimS2Wit (φ.subst (substOne t))) (Fin.cases rawWit2 (fun i => .proj i.succ.succ)))
                  (iteFn isTop2 (.comp P₀.leafWit envP0_2)
                    (.comp (trimDeltaFn Δ)
                      (Fin.cases (predFn (.comp Pstep.leafIdx envSt2_2))
                        (Fin.cases (.comp Pstep.leafWit envSt2_2) (fun i => .proj i.succ.succ))))))
                (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) =
                evalPV1Pure P₀.leafWit (consEnv inn (consEnv u ρ)) := by
              have hne' : evalPV1Pure P₀.leafIdx (consEnv inn (consEnv u ρ)) ≠ 0 := hidx0
              simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true,
                evalPV1Pure_eqBFn, htop_ev, htop, Nat.one_ne_zero, evalPV1Pure_comp, hEnvP0_2, hmM,
                hin_def, evalPV1Pure_zero, hne', ite_false, not_true_eq_false]
            let ΔO : List (BussForm ctx) := φ.subst (substOne t) :: Δ
            let Δ0 : List (BussForm ctx) := φ.subst (substOne zeroTerm) :: Δ
            have hδ_eq : ΔO[idx]'hs_out = Δ0[idx]'hs0 := by
              rcases Nat.exists_eq_succ_of_ne_zero hidx0 with ⟨m, hm⟩
              simp [ΔO, Δ0, hm]
            refine ⟨by rw [hidx_eval]; exact hs_out, ?_, fun y hy => ?_⟩
            · simp only [hidx_eval, hwit_eval]
              change bitLen _ ≤ (s2WitPoly (ΔO[idx]'hs_out)).eval (maxBitLen ρ)
              rw [hδ_eq]; exact hwb0
            · simp only [hidx_eval, hwit_eval] at hy
              change s2CexBool ρ _ y (ΔO[idx]'hs_out) = true at hy
              rw [hδ_eq] at hy
              obtain ⟨hlc0, hpc0⟩ := hcex0 y hy
              refine ⟨by
                simp only [evalPV1Pure_maxFn]
                exact Nat.le_trans hlc0 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)), ?_⟩
              rw [evalPV1Pure_iteFn, hVal3]
              simp only [ne_eq, hv, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn,
                evalPV1Pure_iteFn, hIsTop3, htop_ev, htop, Nat.one_ne_zero, evalPV1Pure_andBoolFn,
                evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, hC0_3, evalPV1Pure_comp,
                hEnvP0_3, hmM, hin_def, hlc0, hpc0, and_self, or_true]
        · have hv_parts : st ≤ evalTermPure ρ t ∧
              inn ≤ evalPV1Pure Pstep.nodeBound (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ)) := by
            simp only [valid2, evalPV1Pure_iteFn, htop_ev, htop, ite_false, ne_eq, not_true_eq_false,
              evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, hst_ev, hT2, hin_ev, mStep2, evalPV1Pure_comp,
              hEnvSt1_2, hmM, hwM, hw_def, hst_def, hk_def] at hv
            refine ⟨?_, ?_⟩
            · by_cases h1 : st ≤ evalTermPure ρ t
              · exact h1
              · simp only [ne_eq, h1, ite_false, not_true_eq_false, and_false, false_and] at hv
            · by_cases h2 : inn ≤ evalPV1Pure Pstep.nodeBound (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))
              · exact h2
              · simp only [ne_eq, h2, ite_false, not_true_eq_false, and_false, false_and] at hv
          simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hbr0,
            not_true_eq_false, ite_false, htop_ev, htop, evalPV1Pure_comp, hEnvSt2_2, hmM, hwM,
            hin_def, hw_def, hst_def, hk_def] at hL hK
          obtain ⟨hsS, _, hcexS⟩ := Pstep.delta_ok (consEnv k ρ) (pairNat w (pairNat 0 u)) inn hv_parts.2 hL hK
          let idx := evalPV1Pure Pstep.leafIdx (consEnv inn (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ)))
          have hidx_eval : evalPV1Pure (iteFn valid2
              (iteFn isTop2 (.comp P₀.leafIdx envP0_2) (.comp Pstep.leafIdx envSt2_2))
              (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) = idx := by
            simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, htop_ev, htop,
              ite_false, not_true_eq_false, evalPV1Pure_comp, hEnvSt2_2, hmM, hwM, hin_def, hw_def,
              hst_def, hk_def]; rfl
          have hs_out : idx < (φ.subst (substOne t) :: Δ).length := by
            simp only [List.length_cons, List.length_map] at hsS ⊢; exact hsS
          by_cases hidx0 : idx = 0
          · have hst0 : st = 0 := by
              by_contra hst_ne
              have h0' : evalPV1Pure Pstep.leafIdx
                  (consEnv inn (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))) = 0 := hidx0
              simp only [isBridge2, evalPV1Pure_andBoolFn, hst_ev, hst_ne, ne_eq, not_false_eq_true,
                true_and, evalPV1Pure_iteFn, htop_ev, isStLeaf2,
                evalPV1Pure_eqBFn, evalPV1Pure_zero, evalPV1Pure_comp, hEnvSt2_2, hmM, hwM, hin_def,
                hw_def, hst_def, hk_def, hL, hK, h0', ite_true, Nat.one_ne_zero, and_self] at hbr0
              simp only [htop, ite_false, ne_eq, Nat.one_ne_zero, not_false_eq_true,
                not_true_eq_false, ite_true] at hbr0
            have hk_succ : k + 1 = evalTermPure ρ t := by omega
            let wRaw := evalPV1Pure Pstep.leafWit (consEnv inn (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ)))
            have hwit_eval : evalPV1Pure (iteFn valid2
                (iteFn (eqBFn (iteFn isTop2 (.comp P₀.leafIdx envP0_2) (.comp Pstep.leafIdx envSt2_2))
                    (.zero (ctx + 2)))
                  (.comp (trimS2Wit (φ.subst (substOne t))) (Fin.cases rawWit2 (fun i => .proj i.succ.succ)))
                  (iteFn isTop2 (.comp P₀.leafWit envP0_2)
                    (.comp (trimDeltaFn Δ)
                      (Fin.cases (predFn (.comp Pstep.leafIdx envSt2_2))
                        (Fin.cases (.comp Pstep.leafWit envSt2_2) (fun i => .proj i.succ.succ))))))
                (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) =
                evalPV1Pure (trimS2Wit (φ.subst (substOne t))) (consEnv wRaw ρ) := by
              have h0' : evalPV1Pure Pstep.leafIdx
                  (consEnv inn (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))) = 0 := hidx0
              simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true,
                evalPV1Pure_eqBFn, htop_ev, htop, ite_false, not_true_eq_false, evalPV1Pure_comp,
                hEnvSt2_2, hmM, hwM, hin_def, hw_def, hst_def, hk_def, h0', evalPV1Pure_zero,
                Nat.one_ne_zero]
              congr 1; funext i; cases i using Fin.cases with
              | zero =>
                  change evalPV1Pure rawWit2 (consEnv x (consEnv u ρ)) = wRaw
                  simp only [rawWit2, evalPV1Pure_iteFn, htop_ev, htop, ite_false, ne_eq,
                    not_true_eq_false, evalPV1Pure_comp, hEnvSt2_2, hmM, hwM, hin_def, hw_def,
                    hst_def, hk_def]; rfl
              | succ _ => rfl
            obtain ⟨hwb_t, htr_t⟩ := trimS2Wit_spec (φ.subst (substOne t)) ρ wRaw
              (by rw [isSigma2b_subst]; exact hφ)
            refine ⟨by rw [hidx_eval]; exact hs_out, ?_, fun y hy => ?_⟩
            · simp only [hidx_eval, hidx0, hwit_eval, List.getElem_cons_zero]; exact hwb_t
            · simp only [hidx_eval, hidx0, hwit_eval, List.getElem_cons_zero] at hy
              have hy_raw := htr_t y hy
              have hy_S : s2CexBool (consEnv k ρ) wRaw y
                  (φ.subst (substZeroInPlace (succTerm (.var 0)))) = true := by
                rw [s2CexBool_subst] at hy_raw ⊢
                have heq : (fun i => evalTermPure ρ (substOne t i)) =
                    (fun i => evalTermPure (consEnv k ρ) (substZeroInPlace (succTerm (.var 0)) i)) := by
                  funext i; cases i using Fin.cases with
                  | zero =>
                      have hsc : evalTermPure (consEnv k ρ) (succTerm (.var 0)) = k + 1 :=
                        evalTermPure_succTerm (consEnv k ρ) (.var 0)
                      exact hk_succ.symm.trans hsc.symm
                  | succ _ => rfl
                rwa [← heq]
              let ΔS : List (BussForm (ctx + 1)) :=
                φ.subst (substZeroInPlace (succTerm (.var 0))) :: Δ.map (·.rename Fin.succ)
              have h0S : evalPV1Pure Pstep.leafIdx
                  (consEnv inn (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))) = 0 := hidx0
              have hy_S' : s2CexBool (consEnv k ρ) wRaw y
                  (ΔS[evalPV1Pure Pstep.leafIdx
                    (consEnv inn (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ)))]'hsS) =
                  true := by
                simp only [ΔS, h0S, List.getElem_cons_zero]; exact hy_S
              obtain ⟨hlcS, hpcS⟩ := hcexS y hy_S'
              refine ⟨by
                simp only [evalPV1Pure_maxFn]
                exact Nat.le_trans (Nat.le_trans hlcS (hCStep_le ρ u k w (by omega) (hW_mod_bl ρ u x)))
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)), ?_⟩
              rw [evalPV1Pure_iteFn, hVal3]
              simp only [ne_eq, hv, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn,
                evalPV1Pure_iteFn, hIsTop3, htop_ev, htop, ite_false, not_true_eq_false,
                evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, cStep3,
                evalPV1Pure_comp, hEnvSt1_3, hEnvSt3, hmM, hwM, hin_def, hw_def, hst_def, hk_def,
                hlcS, hpcS, Nat.one_ne_zero, and_self, or_true]
          · have hs_sub : idx - 1 < Δ.length := by
              simp only [List.length_cons, List.length_map] at hsS; omega
            let wRaw := evalPV1Pure Pstep.leafWit (consEnv inn (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ)))
            have htr_ev : evalPV1Pure (.comp (trimDeltaFn Δ)
                (Fin.cases (predFn (.comp Pstep.leafIdx envSt2_2))
                  (Fin.cases (.comp Pstep.leafWit envSt2_2) (fun i => .proj i.succ.succ))))
                (consEnv x (consEnv u ρ)) =
                evalPV1Pure (trimDeltaFn Δ) (consEnv (idx - 1) (consEnv wRaw ρ)) := by
              simp only [evalPV1Pure_comp]
              congr 1; funext i; cases i using Fin.cases with
              | zero =>
                  change evalPV1Pure (predFn (.comp Pstep.leafIdx envSt2_2)) (consEnv x (consEnv u ρ)) = idx - 1
                  simp only [evalPV1Pure_predFn, evalPV1Pure_comp, hEnvSt2_2, hmM, hwM, hin_def,
                    hw_def, hst_def, hk_def]; rfl
              | succ q => cases q using Fin.cases with
                | zero =>
                    change evalPV1Pure (.comp Pstep.leafWit envSt2_2) (consEnv x (consEnv u ρ)) = wRaw
                    simp only [evalPV1Pure_comp, hEnvSt2_2, hmM, hwM, hin_def, hw_def, hst_def,
                      hk_def]; rfl
                | succ _ => rfl
            have hwit_eval : evalPV1Pure (iteFn valid2
                (iteFn (eqBFn (iteFn isTop2 (.comp P₀.leafIdx envP0_2) (.comp Pstep.leafIdx envSt2_2))
                    (.zero (ctx + 2)))
                  (.comp (trimS2Wit (φ.subst (substOne t))) (Fin.cases rawWit2 (fun i => .proj i.succ.succ)))
                  (iteFn isTop2 (.comp P₀.leafWit envP0_2)
                    (.comp (trimDeltaFn Δ)
                      (Fin.cases (predFn (.comp Pstep.leafIdx envSt2_2))
                        (Fin.cases (.comp Pstep.leafWit envSt2_2) (fun i => .proj i.succ.succ))))))
                (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) =
                evalPV1Pure (trimDeltaFn Δ) (consEnv (idx - 1) (consEnv wRaw ρ)) := by
              have hne' : evalPV1Pure Pstep.leafIdx
                  (consEnv inn (consEnv (pairNat w (pairNat 0 u)) (consEnv k ρ))) ≠ 0 := hidx0
              have hcond : evalPV1Pure (eqBFn (iteFn isTop2 (.comp P₀.leafIdx envP0_2)
                  (.comp Pstep.leafIdx envSt2_2)) (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) = 0 := by
                simp only [evalPV1Pure_eqBFn, evalPV1Pure_iteFn, htop_ev, htop, ite_false, ne_eq,
                  not_true_eq_false, evalPV1Pure_comp, hEnvSt2_2, hmM, hwM, hin_def, hw_def,
                  hst_def, hk_def, evalPV1Pure_zero, hne']
              simp only [evalPV1Pure_iteFn, ne_eq, hv, not_false_eq_true, ite_true, hcond,
                not_true_eq_false, ite_false, htop_ev, htop]
              exact htr_ev
            obtain ⟨hwb_tr, hcex_tr⟩ := evalPV1Pure_trimDeltaFn Δ hΔ (idx - 1) hs_sub ρ wRaw
            let ΔO : List (BussForm ctx) := φ.subst (substOne t) :: Δ
            let ΔS : List (BussForm (ctx + 1)) :=
              φ.subst (substZeroInPlace (succTerm (.var 0))) :: Δ.map (·.rename Fin.succ)
            have hδ_eq : ΔO[idx]'hs_out = Δ[idx - 1]'hs_sub := by
              rcases Nat.exists_eq_succ_of_ne_zero hidx0 with ⟨m, hm⟩
              simp [ΔO, hm]
            have hδS_eq : ΔS[idx]'hsS = (Δ[idx - 1]'hs_sub).rename Fin.succ := by
              rcases Nat.exists_eq_succ_of_ne_zero hidx0 with ⟨m, hm⟩
              simp [ΔS, hm]
            refine ⟨by rw [hidx_eval]; exact hs_out, ?_, fun y hy => ?_⟩
            · simp only [hidx_eval, hwit_eval]
              change bitLen _ ≤ (s2WitPoly (ΔO[idx]'hs_out)).eval (maxBitLen ρ)
              rw [hδ_eq]; exact hwb_tr
            · simp only [hidx_eval, hwit_eval] at hy
              change s2CexBool ρ _ y (ΔO[idx]'hs_out) = true at hy
              rw [hδ_eq] at hy
              have hy_raw := hcex_tr y hy
              have hy_S : s2CexBool (consEnv k ρ) wRaw y (ΔS[idx]'hsS) = true := by
                rw [hδS_eq, s2CexBool_rename]; exact hy_raw
              obtain ⟨hlcS, hpcS⟩ := hcexS y hy_S
              refine ⟨by
                simp only [evalPV1Pure_maxFn]
                exact Nat.le_trans (Nat.le_trans hlcS (hCStep_le ρ u k w (by omega) (hW_mod_bl ρ u x)))
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)), ?_⟩
              rw [evalPV1Pure_iteFn, hVal3]
              simp only [ne_eq, hv, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn,
                evalPV1Pure_iteFn, hIsTop3, htop_ev, htop, ite_false, not_true_eq_false,
                evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, cStep3,
                evalPV1Pure_comp, hEnvSt1_3, hEnvSt3, hmM, hwM, hin_def, hw_def, hst_def, hk_def,
                hlcS, hpcS, Nat.one_ne_zero, and_self, or_true]
      · have hv0 : evalPV1Pure valid2 (consEnv x (consEnv u ρ)) = 0 := by omega
        have hidx0 : evalPV1Pure (iteFn valid2
            (iteFn isTop2 (.comp P₀.leafIdx envP0_2) (.comp Pstep.leafIdx envSt2_2))
            (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) = 0 := by
          simp only [evalPV1Pure_iteFn, hv0, ne_eq, not_true_eq_false, ite_false, evalPV1Pure_zero]
        have hwit0 : evalPV1Pure (iteFn valid2
            (iteFn (eqBFn (iteFn isTop2 (.comp P₀.leafIdx envP0_2) (.comp Pstep.leafIdx envSt2_2))
                (.zero (ctx + 2)))
              (.comp (trimS2Wit (φ.subst (substOne t))) (Fin.cases rawWit2 (fun i => .proj i.succ.succ)))
              (iteFn isTop2 (.comp P₀.leafWit envP0_2)
                (.comp (trimDeltaFn Δ)
                  (Fin.cases (predFn (.comp Pstep.leafIdx envSt2_2))
                    (Fin.cases (.comp Pstep.leafWit envSt2_2) (fun i => .proj i.succ.succ))))))
            (.zero (ctx + 2))) (consEnv x (consEnv u ρ)) = 0 := by
          simp only [evalPV1Pure_iteFn, hv0, ne_eq, not_true_eq_false, ite_false, evalPV1Pure_zero]
        refine ⟨by rw [hidx0]; exact Nat.zero_lt_succ _,
          by rw [hwit0, bitLen_zero]; exact Nat.zero_le _, fun y hy => ?_⟩
        simp only [hidx0, hwit0, List.getElem_cons_zero] at hy
        have hy_le : y ≤ evalPV1Pure cPhiT1 (consEnv u ρ) :=
          le_polyBoundFunc_loc (s2CexPoly (φ.subst (substOne t))) ρ
            (s2CexBool_bitLen_le (φ.subst (substOne t)) ρ 0 y hy)
        refine ⟨by simp only [evalPV1Pure_maxFn]; exact Nat.le_trans hy_le (Nat.le_max_right _ _), ?_⟩
        rw [evalPV1Pure_iteFn, hVal3]
        simp only [ne_eq, hv0, not_true_eq_false, ite_false, evalPV1Pure_onePV1, Nat.one_ne_zero,
          not_false_eq_true] }

/-! ### Choice-Free List Membership & Sublist Extraction Helpers -/

private theorem exists_uGet_of_mem_gamma {ctx : Nat} {φ : BussForm ctx} :
    ∀ {Γ : List (BussForm ctx)}, φ ∈ Γ →
      ∃ uGet : PV1Func false (ctx + 1),
        ∀ (ρ : Fin ctx → Nat) (u y : Nat),
          s2CexBool ρ (evalPV1Pure uGet (consEnv u ρ)) y φ = true →
            allΓCexBool Γ ρ u y = true
  | [], h => by cases h
  | _ :: _, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · refine ⟨fstFn (.proj 0), fun ρ u y hy => ?_⟩
        simp only [allΓCexBool, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero] at hy ⊢
        rw [hy, Bool.true_or]
      · obtain ⟨fn, hfn⟩ := exists_uGet_of_mem_gamma hmem
        refine ⟨.comp fn (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)), fun ρ u y hy => ?_⟩
        have harg : (fun i => evalPV1Pure
            (Fin.cases (sndFn (.proj 0)) (fun j => .proj j.succ) i) (consEnv u ρ)) =
            consEnv (sndNat u) ρ := by
          funext i
          cases i using Fin.cases with
          | zero => exact evalPV1Pure_sndFn (.proj 0) (consEnv u ρ)
          | succ _ => rfl
        rw [evalPV1Pure_comp, harg] at hy
        simp only [allΓCexBool, hfn ρ (sndNat u) y hy, Bool.or_true]

private theorem exists_slot_of_mem_delta {ctx : Nat} {φ : BussForm ctx} :
    ∀ {Δ : List (BussForm ctx)}, φ ∈ Δ →
      ∃ (s : Nat) (hs : s < Δ.length), Δ[s]'hs = φ
  | [], h => by cases h
  | _ :: _, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · obtain ⟨s, hs, heq⟩ := exists_slot_of_mem_delta hmem
        exact ⟨s + 1, Nat.succ_lt_succ hs, heq⟩

private theorem exists_uMap_of_sub_gamma {ctx : Nat} {Γ₂ : List (BussForm ctx)} :
    ∀ {Γ₁ : List (BussForm ctx)}, (∀ γ ∈ Γ₁, γ ∈ Γ₂) →
      ∃ uMap : PV1Func false (ctx + 1),
        ∀ (ρ : Fin ctx → Nat) (u y : Nat),
          allΓCexBool Γ₁ ρ (evalPV1Pure uMap (consEnv u ρ)) y = true →
            allΓCexBool Γ₂ ρ u y = true
  | [], _ => ⟨.zero (ctx + 1), fun _ _ _ h => by cases h⟩
  | γ :: _, hsub => by
      obtain ⟨uHead, hHead⟩ := exists_uGet_of_mem_gamma (hsub γ List.mem_cons_self)
      obtain ⟨uTail, hTail⟩ := exists_uMap_of_sub_gamma
        (fun γ' hγ' => hsub γ' (List.mem_cons_of_mem _ hγ'))
      refine ⟨pairFn uHead uTail, fun ρ u y h => ?_⟩
      simp only [allΓCexBool, evalPV1Pure_pairFn, fstNat_pairNat, sndNat_pairNat,
        Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact hHead ρ u y h1
      · exact hTail ρ u y h2

private theorem exists_outIdxs_of_sub_delta {ctx : Nat} {Δ₂ : List (BussForm ctx)} :
    ∀ {Δ₁ : List (BussForm ctx)}, (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      ∃ outIdxs : List Nat,
        outIdxs.length = Δ₁.length ∧
        ∀ (s : Nat) (hs : s < Δ₁.length) (_ : outIdxs.length = Δ₁.length),
          ∃ (hs' : outIdxs[s]'(by omega) < Δ₂.length),
            Δ₂[outIdxs[s]'(by omega)]'hs' = Δ₁[s]'hs
  | [], _ => ⟨[], rfl, fun _ hs _ => by cases hs⟩
  | δ :: Δ₁, hsub => by
      obtain ⟨idx0, hidx0, heq0⟩ := exists_slot_of_mem_delta (hsub δ List.mem_cons_self)
      obtain ⟨rest, hlen, hrest⟩ := exists_outIdxs_of_sub_delta
        (fun δ' hδ' => hsub δ' (List.mem_cons_of_mem _ hδ'))
      refine ⟨idx0 :: rest, congrArg Nat.succ hlen, fun s hs _ => ?_⟩
      cases s with
      | zero => exact ⟨hidx0, heq0⟩
      | succ m => exact hrest m (Nat.lt_of_succ_lt_succ hs) hlen

/-! ### Remaining Propositional, Equality, Axiom, & Existential `SeqCPLS` Rules -/

/-- Identity axiom rule (`ax`) at explicit succedent slot `s` and antecedent extractor `uGet`. -/
def scplsAxIdx {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx}
    (uGet : PV1Func false (ctx + 1))
    (huGet : ∀ ρ u y, s2CexBool ρ (evalPV1Pure uGet (consEnv u ρ)) y φ = true →
      allΓCexBool Γ ρ u y = true)
    (s : Nat) (hs : s < Δ.length) (heq : Δ[s]'hs = φ) (hφ : IsSigma2b φ = true) :
    SeqCPLS Γ Δ :=
  let hΔs : IsSigma2b (Δ[s]'hs) = true := heq ▸ hφ
  let witFn : PV1Func false (ctx + 1) :=
    .comp (trimS2Wit (Δ[s]'hs)) (Fin.cases uGet (fun i => .proj i.succ))
  have hwit_ev : ∀ ρ u, evalPV1Pure witFn (consEnv u ρ) =
      evalPV1Pure (trimS2Wit (Δ[s]'hs)) (consEnv (evalPV1Pure uGet (consEnv u ρ)) ρ) := by
    intro ρ u
    rw [evalPV1Pure_comp]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
  scplsLeaf s hs hΔs witFn
    (fun ρ u => by
      rw [hwit_ev]
      exact (trimS2Wit_spec (Δ[s]'hs) ρ _ hΔs).1)
    (fun ρ u y hy => by
      rw [hwit_ev] at hy
      have hraw := (trimS2Wit_spec (Δ[s]'hs) ρ _ hΔs).2 y hy
      rw [heq] at hraw
      exact huGet ρ u y hraw)

/-- Sound `Σ₀ᵇ` axiom rule (`basicAx`, `arithAx`, `hierAx`, `topR`, `eqRefl`) at slot `s`. -/
def scplsSigma0bValidIdx {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (s : Nat) (hs : s < Δ.length) (h0 : IsSigma0b (Δ[s]'hs) = true)
    (hValid : ∀ ρ : Fin ctx → Nat, evalSigma0b ρ (Δ[s]'hs) = true) :
    SeqCPLS Γ Δ :=
  let witFn : PV1Func false (ctx + 1) :=
    .comp (sigma0bTrimWitFn (Δ[s]'hs)) (fun i => .proj i.succ)
  scplsLeaf s hs (isSigma2b_of_isSigma0b h0) witFn
    (fun ρ u => by
      rw [evalPV1Pure_comp_shift1]
      exact (sigma0bTrimWitFn_spec (Δ[s]'hs) h0 ρ).1)
    (fun ρ u y hy => by
      rw [evalPV1Pure_comp_shift1] at hy
      have hf := (sigma0bTrimWitFn_spec (Δ[s]'hs) h0 ρ).2 (hValid ρ) y
      rw [hf] at hy
      cases hy)

/-- Left falsum rule (`botL`) via antecedent extractor `uGet`. -/
def scplsBotL {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (uGet : PV1Func false (ctx + 1))
    (huGet : ∀ ρ u y, s2CexBool ρ (evalPV1Pure uGet (consEnv u ρ)) y .bot = true →
      allΓCexBool Γ ρ u y = true) :
    SeqCPLS Γ Δ :=
  scplsHelper (.zero (ctx + 1)) (fun ρ u => huGet ρ u 0 rfl)

/-- Equality substitution rule (`eqSubst`): derives
`SeqCPLS (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂) :: Δ)`. -/
def scplsEqSubst {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (t₁ t₂ : PV1Term false ctx) (φ : BussForm (ctx + 1)) (hφ : IsSigma2b φ = true) :
    SeqCPLS (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂) :: Δ) :=
  let condFn : PV1Func false (ctx + 1) :=
    .comp (eqBFn t₁.toFunc t₂.toFunc) (fun i => .proj i.succ)
  let P₁ : SeqCPLS [φ.subst (substOne t₂)] (φ.subst (substOne t₂) :: Δ) :=
    scplsAxIdx (φ := φ.subst (substOne t₂)) (fstFn (.proj 0))
      (fun ρ u y hy => by
        simp only [allΓCexBool, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero] at hy ⊢
        rw [hy, Bool.true_or])
      0 (Nat.zero_lt_succ _) rfl (by rw [isSigma2b_subst]; exact hφ)
  let P₂ : SeqCPLS [.bot] (φ.subst (substOne t₂) :: Δ) :=
    scplsBotL (fstFn (.proj 0))
      (fun ρ u y hy => by
        simp only [allΓCexBool, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero] at hy ⊢
        rw [hy, Bool.true_or])
  scplsBranch condFn
    P₁ (pairFn (fstFn (sndFn (.proj 0))) (.zero (ctx + 1)))
    (fun ρ u y hc h => by
      have heqT : evalTermPure ρ t₁ = evalTermPure ρ t₂ := by
        rw [evalPV1Pure_comp_shift1, evalPV1Pure_eqBFn, evalPV1Pure_termToFunc_loc,
          evalPV1Pure_termToFunc_loc] at hc
        by_cases ht : evalTermPure ρ t₁ = evalTermPure ρ t₂
        · exact ht
        · simp only [ht, ite_false] at hc; exact False.elim (hc rfl)
      simp only [allΓCexBool, evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_sndFn,
        evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, fstNat_pairNat, Bool.or_false] at h
      have h1 : s2CexBool ρ (fstNat (sndNat u)) y (φ.subst (substOne t₁)) = true := by
        rw [s2CexBool_subst] at h ⊢
        have hsub : (fun i => evalTermPure ρ (substOne t₁ i)) =
            (fun i => evalTermPure ρ (substOne t₂ i)) := by
          funext i
          cases i using Fin.cases with
          | zero => exact heqT
          | succ _ => rfl
        rwa [hsub]
      simp only [allΓCexBool, h1, Bool.true_or, Bool.or_true])
    P₂ (.zero (ctx + 1))
    (fun ρ u y hc h => by
      have hneT : evalTermPure ρ t₁ ≠ evalTermPure ρ t₂ := by
        intro ht
        rw [evalPV1Pure_comp_shift1, evalPV1Pure_eqBFn, evalPV1Pure_termToFunc_loc,
          evalPV1Pure_termToFunc_loc] at hc
        simp only [ht, ite_true] at hc
        exact Nat.one_ne_zero hc
      simp only [allΓCexBool, evalPV1Pure_zero, Bool.or_false, s2CexBool, decide_eq_true_eq] at h
      subst h
      simp only [allΓCexBool, s2CexBool, decide_true, Bool.true_and, decide_eq_true hneT,
        Bool.true_or])

/-- Left conjunction rule (`conjL`): unpacks `fst u` into `(fst (fst u), snd (fst u))`. -/
def scplsConjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx}
    (P : SeqCPLS (φ :: ψ :: Γ) Δ) : SeqCPLS (.conj φ ψ :: Γ) Δ :=
  scplsWeaken P
    (pairFn (fstFn (fstFn (.proj 0))) (pairFn (sndFn (fstFn (.proj 0))) (sndFn (.proj 0))))
    (List.range Δ.length)
    (fun ρ u y h => by
      simp only [allΓCexBool, evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_sndFn,
        evalPV1Pure_proj, consEnv_zero, fstNat_pairNat, sndNat_pairNat, s2CexBool,
        Bool.or_assoc] at h ⊢
      exact h)
    (List.length_range)
    (fun s hs => ⟨by simp [hs], by simp [hs]⟩)

/-- Left disjunction rule (`disjL`): branches on `fstNat (fstNat u) = 0`. -/
def scplsDisjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx}
    (P₁ : SeqCPLS (φ :: Γ) Δ) (P₂ : SeqCPLS (ψ :: Γ) Δ) :
    SeqCPLS (.disj φ ψ :: Γ) Δ :=
  let uSub : PV1Func false (ctx + 1) := pairFn (sndFn (fstFn (.proj 0))) (sndFn (.proj 0))
  scplsBranch (eqBFn (fstFn (fstFn (.proj 0))) (.zero (ctx + 1)))
    P₁ uSub
    (fun ρ u y hc h => by
      have hf0 : fstNat (fstNat u) = 0 := by
        simp only [evalPV1Pure_eqBFn, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero,
          evalPV1Pure_zero] at hc
        by_cases hz : fstNat (fstNat u) = 0
        · exact hz
        · simp only [hz, ite_false] at hc; exact False.elim (hc rfl)
      simp only [uSub, allΓCexBool, evalPV1Pure_pairFn, evalPV1Pure_sndFn, evalPV1Pure_fstFn,
        evalPV1Pure_proj, consEnv_zero, fstNat_pairNat, sndNat_pairNat, s2CexBool, hf0,
        ite_true] at h ⊢
      exact h)
    P₂ uSub
    (fun ρ u y hc h => by
      have hf0 : fstNat (fstNat u) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_eqBFn, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero,
          evalPV1Pure_zero, hz, ite_true] at hc
        exact Nat.one_ne_zero hc
      simp only [uSub, allΓCexBool, evalPV1Pure_pairFn, evalPV1Pure_sndFn, evalPV1Pure_fstFn,
        evalPV1Pure_proj, consEnv_zero, fstNat_pairNat, sndNat_pairNat, s2CexBool, hf0,
        ite_false] at h ⊢
      exact h)

/-- Right disjunction rule (`disjR`): merges succedent slots `0` (`φ`) and `1` (`ψ`) into
`.disj φ ψ` with tag `0` or `1`. -/
def scplsDisjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx}
    (P : SeqCPLS Γ (φ :: ψ :: Δ)) : SeqCPLS Γ (.disj φ ψ :: Δ) where
  nodeBound := P.nodeBound
  colorBound := P.colorBound
  isLeaf := P.isLeaf
  next := P.next
  hasColor := P.hasColor
  leafKind := P.leafKind
  helperCol := P.helperCol
  leafIdx := iteFn (eqBFn P.leafIdx (.zero (ctx + 2))) (.zero (ctx + 2)) (predFn P.leafIdx)
  leafWit := iteFn (eqBFn P.leafIdx (.zero (ctx + 2)))
    (pairFn (.zero (ctx + 2)) P.leafWit)
    (iteFn (eqBFn P.leafIdx (onePV1 (ctx + 2))) (pairFn (onePV1 (ctx + 2)) P.leafWit) P.leafWit)
  step_dec := P.step_dec
  col_mono := P.col_mono
  root_ub := P.root_ub
  helper_ok := P.helper_ok
  delta_ok := fun ρ u x hx hL hK => by
    obtain ⟨hs, hwb, hcex⟩ := P.delta_ok ρ u x hx hL hK
    let ΔP : List (BussForm ctx) := φ :: ψ :: Δ
    let ΔO : List (BussForm ctx) := .disj φ ψ :: Δ
    let idx := evalPV1Pure P.leafIdx (consEnv x (consEnv u ρ))
    let w := evalPV1Pure P.leafWit (consEnv x (consEnv u ρ))
    have hidx_def : evalPV1Pure P.leafIdx (consEnv x (consEnv u ρ)) = idx := rfl
    have hw_def : evalPV1Pure P.leafWit (consEnv x (consEnv u ρ)) = w := rfl
    simp only [evalPV1Pure_iteFn, evalPV1Pure_eqBFn, evalPV1Pure_zero, evalPV1Pure_onePV1,
      evalPV1Pure_predFn, evalPV1Pure_pairFn, hidx_def, hw_def]
    match hidx : idx with
    | 0 =>
        simp only [ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true]
        have hwb0 : bitLen w ≤ (s2WitPoly φ).eval (maxBitLen ρ) := by
          simpa [hidx_def, hw_def, hidx] using hwb
        refine ⟨Nat.zero_lt_succ _, ?_, fun y hy => ?_⟩
        · simp only [List.getElem_cons_zero]
          exact bitLen_pairNat_le_pairPoly (by rw [bitLen_zero]; exact Nat.zero_le _)
            (Nat.le_trans hwb0 (PolyBound.le_eval_max_left _ _ _))
        · simp only [List.getElem_cons_zero, s2CexBool, fstNat_pairNat, sndNat_pairNat,
            ite_true] at hy
          have hy0 : s2CexBool ρ w y (ΔP[idx]'hs) = true := by
            simpa [ΔP, hidx] using hy
          exact hcex y hy0
    | 1 =>
        simp only [Nat.one_ne_zero, ite_false, ne_eq, not_true_eq_false, ite_true,
          not_false_eq_true, Nat.sub_self]
        have hwb1 : bitLen w ≤ (s2WitPoly ψ).eval (maxBitLen ρ) := by
          simpa [hidx_def, hw_def, hidx] using hwb
        refine ⟨Nat.zero_lt_succ _, ?_, fun y hy => ?_⟩
        · simp only [List.getElem_cons_zero]
          exact bitLen_pairNat_le_pairPoly (by simp [bitLen])
            (Nat.le_trans hwb1 (PolyBound.le_eval_max_right _ _ _))
        · simp only [List.getElem_cons_zero, s2CexBool, fstNat_pairNat, sndNat_pairNat,
            Nat.one_ne_zero, ite_false] at hy
          have hy1 : s2CexBool ρ w y (ΔP[idx]'hs) = true := by
            simpa [ΔP, hidx] using hy
          exact hcex y hy1
    | k + 2 =>
        simp only [Nat.succ_ne_zero, ite_false, ne_eq, not_true_eq_false,
          show k + 2 ≠ 1 by omega, Nat.succ_sub_one]
        have hlt : k + 1 < ΔO.length := by
          simp only [ΔO, List.length_cons] at hs ⊢; omega
        have heq : ΔO[k + 1]'hlt = ΔP[idx]'hs := by
          simp [ΔO, ΔP, hidx]
        refine ⟨hlt, ?_, fun y hy => ?_⟩
        · change bitLen w ≤ (s2WitPoly (ΔO[k + 1]'hlt)).eval (maxBitLen ρ)
          rw [heq]; exact hwb
        · change s2CexBool ρ w y (ΔO[k + 1]'hlt) = true at hy
          rw [heq] at hy; exact hcex y hy

/-- Left implication rule (`implL`): branches on `fstNat (fstNat u) = 0`, delegating the `0`
branch to `scplsNegL hlo P₁` and the non-zero branch to `P₂`. -/
def scplsImplL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx}
    (hlo : IsLowerKb 2 φ = true)
    (P₁ : SeqCPLS Γ (φ :: Δ)) (P₂ : SeqCPLS (ψ :: Γ) Δ) :
    SeqCPLS (.impl φ ψ :: Γ) Δ :=
  let uSub : PV1Func false (ctx + 1) := pairFn (sndFn (fstFn (.proj 0))) (sndFn (.proj 0))
  scplsBranch (eqBFn (fstFn (fstFn (.proj 0))) (.zero (ctx + 1)))
    (scplsNegL hlo P₁) uSub
    (fun ρ u y hc h => by
      have hf0 : fstNat (fstNat u) = 0 := by
        simp only [evalPV1Pure_eqBFn, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero,
          evalPV1Pure_zero] at hc
        by_cases hz : fstNat (fstNat u) = 0
        · exact hz
        · simp only [hz, ite_false] at hc; exact False.elim (hc rfl)
      simp only [uSub, allΓCexBool, evalPV1Pure_pairFn, evalPV1Pure_sndFn, evalPV1Pure_fstFn,
        evalPV1Pure_proj, consEnv_zero, fstNat_pairNat, sndNat_pairNat, s2CexBool, hf0,
        ite_true] at h ⊢
      exact h)
    P₂ uSub
    (fun ρ u y hc h => by
      have hf0 : fstNat (fstNat u) ≠ 0 := by
        intro hz
        simp only [evalPV1Pure_eqBFn, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero,
          evalPV1Pure_zero, hz, ite_true] at hc
        exact Nat.one_ne_zero hc
      simp only [uSub, allΓCexBool, evalPV1Pure_pairFn, evalPV1Pure_sndFn, evalPV1Pure_fstFn,
        evalPV1Pure_proj, consEnv_zero, fstNat_pairNat, sndNat_pairNat, s2CexBool, hf0,
        ite_false] at h ⊢
      exact h)

/-! ## Section 2: Full 26-Rule `T²₂` Sequent Witnessing & `CPLS` Reduction -/

/-- **Krajíček–Skelley–Thapen (2007) `T²₂` Sequent Witnessing (`ti2_sequent_witnessing_seqCpls`):**
Every `Ti2Proof 2 Γ Δ` derivation over `Σ₂ᵇ` sequents (`AllSigmaKb 2 Γ`, `AllSigmaKb 2 Δ`)
constructively yields a `SeqCPLS Γ Δ` multi-formula `CPLS` object (`100%` choice-free induction in
`Prop` across all 26 rules of `LKBProof .ind 2 2`). -/
theorem ti2_sequent_witnessing_seqCpls {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΓ : AllSigmaKb 2 Γ) (hΔ : AllSigmaKb 2 Δ) (π : Ti2Proof 2 Γ Δ) :
    Nonempty (SeqCPLS Γ Δ) := by
  revert hΓ hΔ
  induction π with
  | ax hmemG hmemD hφ =>
      intro _ _
      obtain ⟨uGet, huGet⟩ := exists_uGet_of_mem_gamma hmemG
      obtain ⟨s, hs, heq⟩ := exists_slot_of_mem_delta hmemD
      rw [isSigmaKb_two] at hφ
      exact ⟨scplsAxIdx uGet huGet s hs heq hφ⟩
  | basicAx hax hmemD =>
      intro _ _
      obtain ⟨s, hs, heq⟩ := exists_slot_of_mem_delta hmemD
      exact ⟨scplsSigma0bValidIdx s hs (heq ▸ bussBasicAx_isSigma0b hax)
        (fun ρ => heq ▸ bussBasicAx_sound ρ hax)⟩
  | arithAx hax hmemD =>
      intro _ _
      obtain ⟨s, hs, heq⟩ := exists_slot_of_mem_delta hmemD
      exact ⟨scplsSigma0bValidIdx s hs (heq ▸ arithBasicAx_isSigma0b hax)
        (fun ρ => heq ▸ arithBasicAx_sound ρ hax)⟩
  | hierAx hax hmemD =>
      intro _ _
      obtain ⟨s, hs, heq⟩ := exists_slot_of_mem_delta hmemD
      have h0 := hierBasicAx_isSigma0b hax
      exact ⟨scplsSigma0bValidIdx s hs (heq ▸ h0)
        (fun ρ => heq ▸ (evalSigma0b_iff_sat ρ h0).mpr (hierBasicAx_sound ρ hax))⟩
  | botL hmemG =>
      intro _ _
      obtain ⟨uGet, huGet⟩ := exists_uGet_of_mem_gamma hmemG
      exact ⟨scplsBotL uGet huGet⟩
  | topR hmemD =>
      intro _ _
      obtain ⟨s, hs, heq⟩ := exists_slot_of_mem_delta hmemD
      exact ⟨scplsSigma0bValidIdx s hs (by rw [heq]; rfl) (fun _ => by rw [heq]; rfl)⟩
  | weaken hsubG hsubD hΔ₁ _ ih =>
      intro hΓ _
      obtain ⟨P⟩ := ih (fun γ hγ => hΓ γ (hsubG γ hγ)) hΔ₁
      obtain ⟨uMap, huMap⟩ := exists_uMap_of_sub_gamma hsubG
      obtain ⟨outIdxs, hlen, hout⟩ := exists_outIdxs_of_sub_delta hsubD
      exact ⟨scplsWeaken P uMap outIdxs huMap hlen (fun s hs => hout s hs hlen)⟩
  | eqRefl t hmemD =>
      intro _ _
      obtain ⟨s, hs, heq⟩ := exists_slot_of_mem_delta hmemD
      exact ⟨scplsSigma0bValidIdx s hs (by rw [heq]; rfl)
        (fun ρ => by rw [heq]; simp [evalSigma0b])⟩
  | eqSubst t₁ t₂ φ hφ =>
      intro _ _
      rw [isSigmaKb_two] at hφ
      exact ⟨scplsEqSubst t₁ t₂ φ hφ⟩
  | negL hlo _ ih =>
      intro hΓ hΔ
      obtain ⟨P⟩ := ih (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
        (allSigmaKb_cons (isSigmaKb_of_isLowerKb hlo) hΔ)
      exact ⟨scplsNegL hlo P⟩
  | negR hlo _ ih =>
      intro hΓ hΔ
      obtain ⟨P⟩ := ih (allSigmaKb_cons (isSigmaKb_of_isLowerKb hlo) hΓ)
        (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ))
      exact ⟨scplsNegR hΓ hlo P⟩
  | conjL _ ih =>
      intro hΓ hΔ
      have hc := hΓ _ List.mem_cons_self
      rw [isSigmaKb_two] at hc
      simp only [IsSigma2b, Bool.and_eq_true] at hc
      have hΓ_tail := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      obtain ⟨P⟩ := ih
        (allSigmaKb_cons (by rw [isSigmaKb_two]; exact hc.1)
          (allSigmaKb_cons (by rw [isSigmaKb_two]; exact hc.2) hΓ_tail)) hΔ
      exact ⟨scplsConjL P⟩
  | conjR hΔ_tail _ _ ih₁ ih₂ =>
      intro hΓ hΔ
      have hc := hΔ _ List.mem_cons_self
      rw [isSigmaKb_two] at hc
      simp only [IsSigma2b, Bool.and_eq_true] at hc
      obtain ⟨P₁⟩ := ih₁ hΓ (allSigmaKb_cons (by rw [isSigmaKb_two]; exact hc.1) hΔ_tail)
      obtain ⟨P₂⟩ := ih₂ hΓ (allSigmaKb_cons (by rw [isSigmaKb_two]; exact hc.2) hΔ_tail)
      exact ⟨scplsConjR hΓ hc.1 P₁ P₂⟩
  | disjL hφ hψ _ _ ih₁ ih₂ =>
      intro hΓ hΔ
      have hΓ_tail := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      obtain ⟨P₁⟩ := ih₁ (allSigmaKb_cons hφ hΓ_tail) hΔ
      obtain ⟨P₂⟩ := ih₂ (allSigmaKb_cons hψ hΓ_tail) hΔ
      exact ⟨scplsDisjL P₁ P₂⟩
  | disjR _ ih =>
      intro hΓ hΔ
      have hc := hΔ _ List.mem_cons_self
      rw [isSigmaKb_two] at hc
      simp only [IsSigma2b, Bool.and_eq_true] at hc
      have hΔ_tail := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      obtain ⟨P⟩ := ih hΓ
        (allSigmaKb_cons (by rw [isSigmaKb_two]; exact hc.1)
          (allSigmaKb_cons (by rw [isSigmaKb_two]; exact hc.2) hΔ_tail))
      exact ⟨scplsDisjR P⟩
  | implL hlo _ _ ih₁ ih₂ =>
      intro hΓ hΔ
      have hc := hΓ _ List.mem_cons_self
      rw [isSigmaKb_two] at hc
      simp only [IsSigma2b, Bool.and_eq_true] at hc
      have hΓ_tail := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      obtain ⟨P₁⟩ := ih₁ hΓ_tail (allSigmaKb_cons (isSigmaKb_of_isLowerKb hlo) hΔ)
      obtain ⟨P₂⟩ := ih₂ (allSigmaKb_cons (by rw [isSigmaKb_two]; exact hc.2) hΓ_tail) hΔ
      exact ⟨scplsImplL hlo P₁ P₂⟩
  | implR hlo _ ih =>
      intro hΓ hΔ
      have hc := hΔ _ List.mem_cons_self
      rw [isSigmaKb_two] at hc
      simp only [IsSigma2b, Bool.and_eq_true] at hc
      have hΔ_tail := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      obtain ⟨P⟩ := ih (allSigmaKb_cons (isSigmaKb_of_isLowerKb hlo) hΓ)
        (allSigmaKb_cons (by rw [isSigmaKb_two]; exact hc.2) hΔ_tail)
      exact ⟨scplsImplR hΓ hlo P⟩
  | cut A hA _ _ ih₁ ih₂ =>
      intro hΓ hΔ
      obtain ⟨P₁⟩ := ih₁ hΓ (allSigmaKb_cons hA hΔ)
      obtain ⟨P₂⟩ := ih₂ (allSigmaKb_cons hA hΓ) hΔ
      exact ⟨scplsCut hΓ P₁ P₂⟩
  | @exBL _ _ _ t φ _ _ ih =>
      intro hΓ hΔ
      have hc := hΓ _ List.mem_cons_self
      rw [isSigmaKb_two] at hc
      simp only [IsSigma2b] at hc
      have hΓ_tail := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have hle_ok : IsSigmaKb 2 (.le (.var 0) (t.rename Fin.succ)) = true :=
        isSigmaKb_of_isSigma0b 2 rfl
      obtain ⟨P⟩ := ih
        (allSigmaKb_cons hle_ok
          (allSigmaKb_cons (by rw [isSigmaKb_two]; exact hc)
            (allSigmaKb_map_rename Fin.succ hΓ_tail)))
        (allSigmaKb_map_rename Fin.succ hΔ)
      exact ⟨scplsExBL hΔ P⟩
  | @exBR _ _ _ t φ u _ hΔ_tail _ _ ih₁ ih₂ =>
      intro hΓ hΔ
      have hc := hΔ _ List.mem_cons_self
      rw [isSigmaKb_two] at hc
      simp only [IsSigma2b] at hc
      have hle_ok : IsSigmaKb 2 (.le u t) = true := isSigmaKb_of_isSigma0b 2 rfl
      obtain ⟨P₁⟩ := ih₁ hΓ (allSigmaKb_cons hle_ok hΔ_tail)
      obtain ⟨P₂⟩ := ih₂ hΓ
        (allSigmaKb_cons (by rw [isSigmaKb_two, isSigma2b_subst]; exact hc) hΔ_tail)
      exact ⟨scplsExBR u hc P₁ P₂⟩
  | @allBL _ _ _ t φ u _ hpi hΔ_tail _ _ ih₁ ih₂ =>
      intro hΓ _
      have hpi1 : IsPi1b φ = true := by
        change IsPiKb 1 φ = true at hpi; rw [isPiKb_one] at hpi; exact hpi
      have hΓ_tail := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have hle_ok : IsSigmaKb 2 (.le u t) = true := isSigmaKb_of_isSigma0b 2 rfl
      obtain ⟨P₁⟩ := ih₁ hΓ_tail (allSigmaKb_cons hle_ok hΔ_tail)
      have hsub2 : IsSigmaKb 2 (φ.subst (substOne u)) = true := by
        rw [isSigmaKb_two, isSigma2b_subst]
        exact isSigma2b_of_isPi1b hpi1
      obtain ⟨P₂⟩ := ih₂ (allSigmaKb_cons hsub2 hΓ_tail) hΔ_tail
      exact ⟨scplsAllBL u hΓ_tail hpi1 P₁ P₂⟩
  | @allBR _ _ _ t φ _ hpi hΔ_tail _ ih =>
      intro hΓ _
      have hpi1 : IsPi1b φ = true := by
        change IsPiKb 1 φ = true at hpi; rw [isPiKb_one] at hpi; exact hpi
      have hle_ok : IsSigmaKb 2 (.le (.var 0) (t.rename Fin.succ)) = true :=
        isSigmaKb_of_isSigma0b 2 rfl
      obtain ⟨P⟩ := ih
        (allSigmaKb_cons hle_ok (allSigmaKb_map_rename Fin.succ hΓ))
        (allSigmaKb_cons (by rw [isSigmaKb_two]; exact isSigma2b_of_isPi1b hpi1)
          (allSigmaKb_map_rename Fin.succ hΔ_tail))
      exact ⟨scplsAllBR hΓ hΔ_tail hpi1 P⟩
  | @exSharpL _ _ _ t φ _ ih =>
      intro hΓ hΔ
      have hc := hΓ _ List.mem_cons_self
      rw [isSigmaKb_two] at hc
      simp only [IsSigma2b] at hc
      have hΓ_tail := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have hle_ok : IsSigmaKb 2 (.le (.var 0) (bitLenTerm (t.rename Fin.succ))) = true :=
        isSigmaKb_of_isSigma0b 2 rfl
      obtain ⟨P⟩ := ih
        (allSigmaKb_cons hle_ok
          (allSigmaKb_cons (by rw [isSigmaKb_two]; exact hc)
            (allSigmaKb_map_rename Fin.succ hΓ_tail)))
        (allSigmaKb_map_rename Fin.succ hΔ)
      exact ⟨scplsExSharpL hΔ P⟩
  | @exSharpR _ _ _ t φ u hΔ_tail _ _ ih₁ ih₂ =>
      intro hΓ hΔ
      have hc := hΔ _ List.mem_cons_self
      rw [isSigmaKb_two] at hc
      simp only [IsSigma2b] at hc
      have hle_ok : IsSigmaKb 2 (.le u (bitLenTerm t)) = true := isSigmaKb_of_isSigma0b 2 rfl
      obtain ⟨P₁⟩ := ih₁ hΓ (allSigmaKb_cons hle_ok hΔ_tail)
      obtain ⟨P₂⟩ := ih₂ hΓ
        (allSigmaKb_cons (by rw [isSigmaKb_two, isSigma2b_subst]; exact hc) hΔ_tail)
      exact ⟨scplsExSharpR u hc P₁ P₂⟩
  | @allSharpL _ _ _ t φ u hΔ_tail _ _ ih₁ ih₂ =>
      intro hΓ _
      have hc := hΓ _ List.mem_cons_self
      rw [isSigmaKb_two] at hc
      simp only [IsSigma2b] at hc
      have hΓ_tail := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have hle_ok : IsSigmaKb 2 (.le u (bitLenTerm t)) = true := isSigmaKb_of_isSigma0b 2 rfl
      obtain ⟨P₁⟩ := ih₁ hΓ_tail (allSigmaKb_cons hle_ok hΔ_tail)
      obtain ⟨P₂⟩ := ih₂
        (allSigmaKb_cons (by rw [isSigmaKb_two, isSigma2b_subst]; exact hc) hΓ_tail) hΔ_tail
      exact ⟨scplsAllSharpL u P₁ P₂⟩
  | @allSharpR _ _ _ t φ hφ hΔ_tail _ ih =>
      intro hΓ _
      have hφ2 : IsSigma2b φ = true := by simpa only [isSigmaKb_two] using hφ
      have hle_ok : IsSigmaKb 2 (.le (.var 0) (bitLenTerm (t.rename Fin.succ))) = true :=
        isSigmaKb_of_isSigma0b 2 rfl
      obtain ⟨P⟩ := ih
        (allSigmaKb_cons hle_ok (allSigmaKb_map_rename Fin.succ hΓ))
        (allSigmaKb_cons hφ (allSigmaKb_map_rename Fin.succ hΔ_tail))
      exact ⟨scplsAllSharpR hΓ hΔ_tail hφ2 P⟩
  | pind _ _ hm _ _ _ _ _ _ => cases hm
  | ind φ t _ hφ hΔ_tail _ _ ih₀ ihstep =>
      intro hΓ _
      have hφ2 : IsSigma2b φ = true := by simpa only [isSigmaKb_two] using hφ
      obtain ⟨P₀⟩ := ih₀ hΓ
        (allSigmaKb_cons (by rw [isSigmaKb_two, isSigma2b_subst]; exact hφ2) hΔ_tail)
      have hle_ok : IsSigmaKb 2 (.le (succTerm (.var 0)) (t.rename Fin.succ)) = true :=
        isSigmaKb_of_isSigma0b 2 rfl
      obtain ⟨Pstep⟩ := ihstep
        (allSigmaKb_cons hφ (allSigmaKb_cons hle_ok (allSigmaKb_map_rename Fin.succ hΓ)))
        (allSigmaKb_cons (by rw [isSigmaKb_two, isSigma2b_subst]; exact hφ2)
          (allSigmaKb_map_rename Fin.succ hΔ_tail))
      exact ⟨scplsIndChain φ t hΓ hΔ_tail hφ2 P₀ Pstep⟩

/-- Compile any closed-antecedent `SeqCPLS [] [ψ]` (`u = 0`) into a KST Definition 2 unlevelled
`PV1UnlevelledCPLS ctx` assigning color `0` to `Δ`-leaves (`S.leafKind ≠ 0`) and `S.helperCol` to
helper leaves (`S.leafKind = 0`). -/
def seqCplsToUnlevelled {ctx : Nat} {ψ : BussForm ctx} (S : SeqCPLS [] [ψ]) :
    PV1UnlevelledCPLS ctx :=
  let env0 : Fin (ctx + 1) → PV1Func false ctx := Fin.cases (.zero ctx) (fun i => .proj i)
  let env1 : Fin (ctx + 2) → PV1Func false (ctx + 1) :=
    Fin.cases (.proj 0) (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ))
  let env2 : Fin (ctx + 3) → PV1Func false (ctx + 2) :=
    Fin.cases (.proj 0)
      (Fin.cases (.proj 1) (Fin.cases (.zero (ctx + 2)) (fun i => .proj i.succ.succ)))
  { nodeBound := .app (.comp S.nodeBound env0) PV1Term.var
    colorBound := .app (.comp S.colorBound env0) PV1Term.var
    isLeaf := .app (iteFn (.comp S.isLeaf env1) (onePV1 (ctx + 1)) (.zero (ctx + 1))) PV1Term.var
    nextRaw := .app (.comp S.next env1) PV1Term.var
    leafColRaw := .app
      (iteFn (.comp S.leafKind env1) (.zero (ctx + 1)) (.comp S.helperCol env1)) PV1Term.var
    hasColor := .app
      (iteFn (.comp S.hasColor env2) (onePV1 (ctx + 2)) (.zero (ctx + 2))) PV1Term.var }

/-- Every valid solution `sol` of `seqCplsToUnlevelled S` (`S : SeqCPLS [] [ψ]`) is necessarily a
tag-`2` `Δ`-leaf `k = KPTStudentTeacherAndT12PLS.sndNat sol ≤ S.nodeBound(0, ρ)` at which
`s2CexBool ρ (S.leafWit(k, 0, ρ)) 0 ψ` is `false`! -/
theorem seqCplsToUnlevelled_spec {ctx : Nat} {ψ : BussForm ctx} (S : SeqCPLS [] [ψ])
    (ρ : Fin ctx → Nat) (sol : Nat) (hsol : (seqCplsToUnlevelled S).IsSolution ρ sol) :
    let k := PNP.KPTStudentTeacherAndT12PLS.sndNat sol
    let w := evalPV1Pure S.leafWit (consEnv k (consEnv 0 ρ))
    PNP.KPTStudentTeacherAndT12PLS.fstNat sol = 2 ∧
    k ≤ evalPV1Pure S.nodeBound (consEnv 0 ρ) ∧
    s2CexBool ρ w 0 ψ = false := by
  let U := seqCplsToUnlevelled S
  let k0 := PNP.KPTStudentTeacherAndT12PLS.sndNat sol
  have hvar : ∀ {m : Nat} (f : PV1Func false m) (xs : Fin m → Nat),
      PNP.KPTStudentTeacherAndT12PLS.evalTermPure xs (.app f PV1Term.var) = evalPV1Pure f xs :=
    fun _ _ => rfl
  have hN : PNP.KPTStudentTeacherAndT12PLS.evalTermPure ρ U.nodeBound =
      evalPV1Pure S.nodeBound (consEnv 0 ρ) := by
    simp only [U, seqCplsToUnlevelled, hvar, evalPV1Pure_comp]
    congr 1; funext i; cases i using Fin.cases <;> rfl
  have hC : PNP.KPTStudentTeacherAndT12PLS.evalTermPure ρ U.colorBound =
      evalPV1Pure S.colorBound (consEnv 0 ρ) := by
    simp only [U, seqCplsToUnlevelled, hvar, evalPV1Pure_comp]
    congr 1; funext i; cases i using Fin.cases <;> rfl
  have hEnv1 : ∀ k, (fun i => evalPV1Pure
      (Fin.cases (.proj 0) (Fin.cases (.zero (ctx + 1)) (fun j => .proj j.succ)) i)
      (consEnv k ρ)) = consEnv k (consEnv 0 ρ) := by
    intro k; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases <;> rfl
  have hEnv2 : ∀ k y, (fun i => evalPV1Pure
      (Fin.cases (.proj 0)
        (Fin.cases (.proj 1) (Fin.cases (.zero (ctx + 2)) (fun j => .proj j.succ.succ))) i)
      (consEnv y (consEnv k ρ))) = consEnv y (consEnv k (consEnv 0 ρ)) := by
    intro k y; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases with
      | zero => rfl
      | succ r => cases r using Fin.cases <;> rfl
  have hIsL : ∀ k, U.evalIsLeaf ρ k =
      decide (evalPV1Pure S.isLeaf (consEnv k (consEnv 0 ρ)) ≠ 0) := by
    intro k
    simp only [PV1UnlevelledCPLS.evalIsLeaf, U, seqCplsToUnlevelled, hvar, evalPV1Pure_iteFn,
      evalPV1Pure_comp, hEnv1, evalPV1Pure_onePV1, evalPV1Pure_zero]
    by_cases hl : evalPV1Pure S.isLeaf (consEnv k (consEnv 0 ρ)) = 0 <;> simp [hl]
  have hHasC : ∀ k y, U.evalHasColor ρ k y =
      decide (evalPV1Pure S.hasColor (consEnv y (consEnv k (consEnv 0 ρ))) ≠ 0) := by
    intro k y
    simp only [PV1UnlevelledCPLS.evalHasColor, U, seqCplsToUnlevelled, hvar, evalPV1Pure_iteFn,
      evalPV1Pure_comp, hEnv2, evalPV1Pure_onePV1, evalPV1Pure_zero]
    by_cases hc : evalPV1Pure S.hasColor (consEnv y (consEnv k (consEnv 0 ρ))) = 0 <;> simp [hc]
  have hNxt : ∀ k, k ≤ evalPV1Pure S.nodeBound (consEnv 0 ρ) →
      evalPV1Pure S.isLeaf (consEnv k (consEnv 0 ρ)) = 0 →
      U.evalNext ρ k = evalPV1Pure S.next (consEnv k (consEnv 0 ρ)) := by
    intro k hk hnl
    have hdec := S.step_dec ρ 0 k hk hnl
    simp only [PV1UnlevelledCPLS.evalNext, PV1UnlevelledCPLS.next, evalTermPure_minTerm,
      evalTermPure_weaken, hN]
    have hraw : PNP.KPTStudentTeacherAndT12PLS.evalTermPure (consEnv k ρ) U.nextRaw =
        evalPV1Pure S.next (consEnv k (consEnv 0 ρ)) := by
      simp only [U, seqCplsToUnlevelled, hvar, evalPV1Pure_comp, hEnv1]
    rw [hraw]
    exact Nat.min_eq_left (Nat.le_trans (Nat.le_of_lt hdec) hk)
  rcases hsol with ⟨_, hkN, hnl, hge⟩ | ⟨_, hkN, _, hnl, hnextC, hcurC⟩ |
      ⟨htag2, hkN, hl, hnoC⟩ | ⟨_, hyC, hrootC⟩
  · exfalso
    change k0 ≤ PNP.KPTStudentTeacherAndT12PLS.evalTermPure ρ U.nodeBound at hkN
    change U.evalIsLeaf ρ k0 = false at hnl
    change k0 ≤ U.evalNext ρ k0 at hge
    rw [hN] at hkN
    rw [hIsL, decide_eq_false_iff_not, not_not] at hnl
    rw [hNxt _ hkN hnl] at hge
    exact Nat.not_lt.mpr hge (S.step_dec ρ 0 _ hkN hnl)
  · exfalso
    change PNP.KPTStudentTeacherAndT12PLS.fstNat k0 ≤
      PNP.KPTStudentTeacherAndT12PLS.evalTermPure ρ U.nodeBound at hkN
    change U.evalIsLeaf ρ (PNP.KPTStudentTeacherAndT12PLS.fstNat k0) = false at hnl
    change U.evalHasColor ρ (U.evalNext ρ (PNP.KPTStudentTeacherAndT12PLS.fstNat k0))
      (PNP.KPTStudentTeacherAndT12PLS.sndNat k0) = true at hnextC
    change U.evalHasColor ρ (PNP.KPTStudentTeacherAndT12PLS.fstNat k0)
      (PNP.KPTStudentTeacherAndT12PLS.sndNat k0) = false at hcurC
    rw [hN] at hkN
    rw [hIsL, decide_eq_false_iff_not, not_not] at hnl
    rw [hNxt _ hkN hnl, hHasC, decide_eq_true_eq] at hnextC
    rw [hHasC, decide_eq_false_iff_not, not_not] at hcurC
    exact S.col_mono ρ 0 _ _ hkN hnl hnextC hcurC
  · change k0 ≤ PNP.KPTStudentTeacherAndT12PLS.evalTermPure ρ U.nodeBound at hkN
    change U.evalIsLeaf ρ k0 = true at hl
    change U.evalHasColor ρ k0 (U.evalLeafCol ρ k0) = false at hnoC
    rw [hN] at hkN
    rw [hIsL, decide_eq_true_eq] at hl
    rw [hHasC, decide_eq_false_iff_not, not_not] at hnoC
    have hrawCol : PNP.KPTStudentTeacherAndT12PLS.evalTermPure (consEnv k0 ρ) U.leafColRaw =
        if evalPV1Pure S.leafKind (consEnv k0 (consEnv 0 ρ)) ≠ 0 then 0
        else evalPV1Pure S.helperCol (consEnv k0 (consEnv 0 ρ)) := by
      simp only [U, seqCplsToUnlevelled, hvar, evalPV1Pure_iteFn, evalPV1Pure_comp, hEnv1,
        evalPV1Pure_zero]
    have hK_ne : evalPV1Pure S.leafKind (consEnv k0 (consEnv 0 ρ)) ≠ 0 := by
      intro hK0
      obtain ⟨hlc, hpc⟩ := S.helper_ok ρ 0 k0 hkN hl hK0
      have hlCol : U.evalLeafCol ρ k0 =
          evalPV1Pure S.helperCol (consEnv k0 (consEnv 0 ρ)) := by
        simp only [PV1UnlevelledCPLS.evalLeafCol, PV1UnlevelledCPLS.leafCol, evalTermPure_minTerm,
          evalTermPure_weaken, hC, hrawCol, hK0, ne_eq, not_true_eq_false, ite_false]
        exact Nat.min_eq_left hlc
      rw [hlCol] at hnoC
      exact hpc hnoC
    have hlCol0 : U.evalLeafCol ρ k0 = 0 := by
      simp only [PV1UnlevelledCPLS.evalLeafCol, PV1UnlevelledCPLS.leafCol, evalTermPure_minTerm,
        evalTermPure_weaken, hC, hrawCol, ne_eq, hK_ne, not_false_eq_true, ite_true,
        Nat.zero_min]
    rw [hlCol0] at hnoC
    obtain ⟨hs, _, hcex⟩ := S.delta_ok ρ 0 k0 hkN hl hK_ne
    have hs0 : evalPV1Pure S.leafIdx (consEnv k0 (consEnv 0 ρ)) = 0 := by
      simp only [List.length_singleton] at hs; omega
    refine ⟨htag2, hkN, ?_⟩
    cases hc : s2CexBool ρ (evalPV1Pure S.leafWit (consEnv k0 (consEnv 0 ρ))) 0 ψ with
    | false => rfl
    | true =>
        exfalso
        let Δ1 : List (BussForm ctx) := [ψ]
        have hc' : s2CexBool ρ (evalPV1Pure S.leafWit (consEnv k0 (consEnv 0 ρ))) 0
            (Δ1[evalPV1Pure S.leafIdx (consEnv k0 (consEnv 0 ρ))]'hs) = true := by
          simp only [Δ1, hs0, List.getElem_cons_zero]; exact hc
        exact (hcex 0 hc').2 hnoC
  · exfalso
    change k0 ≤ PNP.KPTStudentTeacherAndT12PLS.evalTermPure ρ U.colorBound at hyC
    change U.evalHasColor ρ (PNP.KPTStudentTeacherAndT12PLS.evalTermPure ρ U.nodeBound) k0 = true
      at hrootC
    rw [hC] at hyC
    rw [hN, hHasC, decide_eq_true_eq] at hrootC
    have hrub := S.root_ub ρ 0 k0 hyC hrootC
    cases hrub

private def subBaseFn : PV1Func false 2 := (subTerm (.var 0) (.var 1)).toFunc
private def kptSndBaseFn : PV1Func false 1 := (sndTerm (.var 0)).toFunc
private def kptPairBaseFn : PV1Func false 2 := (pairTerm (.var 0) (.var 1)).toFunc

private theorem eval_subBaseFn (a b : Nat) :
    evalPV1Pure subBaseFn (vec2 a b) = a - b := by
  dsimp only [subBaseFn]
  rw [evalPV1Pure_termToFunc_loc]
  exact evalTermPure_subTerm (vec2 a b) (.var 0) (.var 1)

private theorem eval_kptSndBaseFn (a : Nat) :
    evalPV1Pure kptSndBaseFn (fun _ => a) = PNP.KPTStudentTeacherAndT12PLS.sndNat a := by
  dsimp only [kptSndBaseFn]
  rw [evalPV1Pure_termToFunc_loc]
  exact evalTermPure_sndTerm (fun _ => a) (.var 0)

private theorem eval_kptPairBaseFn (a b : Nat) :
    evalPV1Pure kptPairBaseFn (vec2 a b) = PNP.KPTStudentTeacherAndT12PLS.pairNat a b := by
  dsimp only [kptPairBaseFn]
  rw [evalPV1Pure_termToFunc_loc]
  exact PNP.TFNPBoundedArithLattice.evalTermPure_pairTerm (vec2 a b) (.var 0) (.var 1)

private def unlevelledWitMap {ctx : Nat} (nodeBound : PV1Func false (ctx + 1))
    (leafWit : PV1Func false (ctx + 2)) : PV1Func false (ctx + 1) :=
  let kFn : PV1Func false (ctx + 1) :=
    .comp subBaseFn
      (vec2 (.comp nodeBound (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
        (.comp kptSndBaseFn (fun _ => .proj 0)))
  fstFn (.comp leafWit (Fin.cases kFn (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ))))

private theorem eval_unlevelledWitMap {ctx : Nat} (nodeBound : PV1Func false (ctx + 1))
    (leafWit : PV1Func false (ctx + 2)) (ρ : Fin ctx → Nat) (sol : Nat) :
    evalPV1Pure (unlevelledWitMap nodeBound leafWit) (consEnv sol ρ) =
      fstNat (evalPV1Pure leafWit
        (consEnv (evalPV1Pure nodeBound (consEnv 0 ρ) -
          PNP.KPTStudentTeacherAndT12PLS.sndNat sol) (consEnv 0 ρ))) := by
  dsimp only [unlevelledWitMap]
  rw [evalPV1Pure_fstFn, evalPV1Pure_comp]
  congr 1
  apply congrArg (evalPV1Pure leafWit)
  funext i; cases i using Fin.cases with
  | zero =>
      dsimp only [Fin.cases_zero, consEnv_zero]
      rw [evalPV1Pure_comp]
      have hv : (fun j => evalPV1Pure
          (vec2 (.comp nodeBound (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
            (.comp kptSndBaseFn (fun _ => .proj 0)) j) (consEnv sol ρ)) =
          vec2 (evalPV1Pure nodeBound (consEnv 0 ρ))
            (PNP.KPTStudentTeacherAndT12PLS.sndNat sol) := by
        funext j; dsimp only [vec2]; split_ifs with hj
        · rw [evalPV1Pure_comp]; congr 1; funext r; cases r using Fin.cases <;> rfl
        · rw [evalPV1Pure_comp]; exact eval_kptSndBaseFn sol
      rw [hv, eval_subBaseFn]
  | succ q => cases q using Fin.cases <;> rfl

private theorem sndNat_decodeFromLevelled_of_fst_eq_two {ctx : Nat}
    (U : PV1UnlevelledCPLS ctx) (ρ : Fin ctx → Nat) (sol : Nat)
    (hfst : PNP.KPTStudentTeacherAndT12PLS.fstNat
      (evalTermPure (consEnv sol ρ) U.decodeFromLevelled) = 2) :
    PNP.KPTStudentTeacherAndT12PLS.sndNat
      (evalTermPure (consEnv sol ρ) U.decodeFromLevelled) =
      evalTermPure ρ U.nodeBound - PNP.KPTStudentTeacherAndT12PLS.sndNat sol := by
  have hp : (fun j : Fin ctx => evalTermPure (consEnv sol ρ) (.var j.succ)) = ρ := rfl
  dsimp only [PV1UnlevelledCPLS.decodeFromLevelled] at hfst ⊢
  simp only [evalTermPure_iteTerm, evalTermPure_eqBTerm, evalTermPure_ltBTerm,
    PNP.TFNPBoundedArithLattice.evalTermPure_pairTerm,
    PNP.TFNPBoundedArithLattice.evalTermPure_fstTerm,
    PNP.TFNPBoundedArithLattice.evalTermPure_sndTerm,
    PNP.TFNPBoundedArithLattice.evalTermPure_zeroTerm,
    PNP.TFNPBoundedArithLattice.evalTermPure_oneTerm,
    evalTermPure_twoTerm, evalTermPure_threeTerm, evalTermPure_subTerm,
    evalTermPure_weaken, PNP.TFNPBoundedArithLattice.evalTermPure_var, consEnv_zero,
    U.eval_nextAt, U.eval_isLeafAt, hp] at hfst ⊢
  by_cases ht0 : PNP.KPTStudentTeacherAndT12PLS.fstNat sol = 0
  · simp only [ht0, ite_true, Nat.one_ne_zero, ite_false,
      PNP.KPTStudentTeacherAndT12PLS.fstNat_pairNat] at hfst
    omega
  · simp only [ht0, ite_false, ite_true] at hfst ⊢
    by_cases ht1 : PNP.KPTStudentTeacherAndT12PLS.fstNat sol = 1
    · simp only [ht1, ite_true, Nat.one_ne_zero, ite_false] at hfst
      split_ifs at hfst <;>
        (simp only [PNP.KPTStudentTeacherAndT12PLS.fstNat_pairNat] at hfst; omega)
    · simp only [ht1, ite_false, ite_true] at hfst ⊢
      by_cases hl : evalTermPure
          (consEnv (evalTermPure ρ U.nodeBound - PNP.KPTStudentTeacherAndT12PLS.sndNat sol)
            (fun j => consEnv sol ρ j.succ)) U.isLeaf = 1
      · simp only [hl, ite_true, Nat.one_ne_zero, ite_false,
          PNP.KPTStudentTeacherAndT12PLS.sndNat_pairNat]
      · simp only [hl, ite_false, ite_true,
          PNP.KPTStudentTeacherAndT12PLS.fstNat_pairNat] at hfst
        omega

private theorem pv1Func_to_bmPolyTimeFn_decode {k : Nat} (f : PV1Func false k) :
    BMPolyTimeFn (fun w => natToBits (evalPV1Pure f (decodeNatVec w))) :=
  pv1_to_bmPolyTimeFn f

/-- **Theorem (`t22_sigma1b_witnessed_by_cpls` — Krajíček–Skelley–Thapen 2007 Theorem 8):**
Every `T²₂`-provable `∀Σ₁ᵇ` theorem `[] ⊢ [∃ z ≤ t(ρ), θ(z, ρ)]` (`IsSigma1b θ = true`) is
constructively witnessed by an explicit `PV1CPLSInstance ctx` together with a pure `PV₁`
witness-recovery function `witMap : PV1Func false (ctx + 1)`, every component compiling to a
physical clocked polynomial-time `BinaryMachine` (`BMPolyTimeFn`). -/
theorem t22_sigma1b_witnessed_by_cpls {ctx : Nat} {t : PV1Term false ctx}
    {θ : BussForm (ctx + 1)} (hθ : IsSigma1b θ = true)
    (π : Ti2Proof 2 [] [.exB t θ]) :
    ∃ (I : PV1CPLSInstance ctx) (witMap : PV1Func false (ctx + 1)),
      (∀ (ρ : Fin ctx → Nat) (sol : Nat), I.IsSolution ρ sol →
        evalPV1Pure witMap (consEnv sol ρ) ≤ evalTermPure ρ t ∧
        Sat (consEnv (evalPV1Pure witMap (consEnv sol ρ)) ρ) θ) ∧
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure witMap (decodeNatVec w))) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.aBound)) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.bBound)) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.cBound)) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.step)) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.botCol)) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.colorPred)) := by
  have hex1 : IsSigma1b (.exB t θ) = true := hθ
  have hΔ : AllSigmaKb 2 [.exB t θ] :=
    allSigmaKb_cons (by rw [isSigmaKb_two]; exact isSigma2b_of_isSigma1b hex1) (allSigmaKb_nil 2 ctx)
  obtain ⟨S⟩ := ti2_sequent_witnessing_seqCpls (allSigmaKb_nil 2 ctx) hΔ π
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := (seqCplsToUnlevelled S).toLevelled.compiles_to_bm
  refine ⟨(seqCplsToUnlevelled S).toLevelled, unlevelledWitMap S.nodeBound S.leafWit,
    fun ρ sol hsol => ?_, pv1Func_to_bmPolyTimeFn_decode (unlevelledWitMap S.nodeBound S.leafWit),
    hb1, hb2, hb3, hb4, hb5, hb6⟩
  have hdec := ((seqCplsToUnlevelled S).decodeFromLevelled_spec ρ sol hsol).2
  have hN : evalTermPure ρ (seqCplsToUnlevelled S).nodeBound =
      evalPV1Pure S.nodeBound (consEnv 0 ρ) := by
    change evalPV1Pure (.comp S.nodeBound (Fin.cases (.zero ctx) (fun i => .proj i))) ρ = _
    rw [evalPV1Pure_comp]; congr 1; funext i; cases i using Fin.cases <;> rfl
  have hk_raw : ∀ d : Nat, d = evalTermPure (consEnv sol ρ) (seqCplsToUnlevelled S).decodeFromLevelled →
      PNP.KPTStudentTeacherAndT12PLS.fstNat d = 2 →
      PNP.KPTStudentTeacherAndT12PLS.sndNat d =
        evalPV1Pure S.nodeBound (consEnv 0 ρ) - PNP.KPTStudentTeacherAndT12PLS.sndNat sol := by
    intro d hd hfst
    subst hd
    rw [sndNat_decodeFromLevelled_of_fst_eq_two (seqCplsToUnlevelled S) ρ sol hfst, hN]
  generalize hd : evalTermPure (consEnv sol ρ) (seqCplsToUnlevelled S).decodeFromLevelled = d at hdec
  have hsp := seqCplsToUnlevelled_spec S ρ d hdec
  have hk_eq : PNP.KPTStudentTeacherAndT12PLS.sndNat d =
      evalPV1Pure S.nodeBound (consEnv 0 ρ) - PNP.KPTStudentTeacherAndT12PLS.sndNat sol :=
    hk_raw d hd.symm hsp.1
  rw [eval_unlevelledWitMap S.nodeBound S.leafWit ρ sol]
  have hc0 : s2CexBool ρ
      (evalPV1Pure S.leafWit (consEnv (PNP.KPTStudentTeacherAndT12PLS.sndNat d) (consEnv 0 ρ)))
      0 (.exB t θ) = false := hsp.2.2
  rw [hk_eq] at hc0
  let w0 := evalPV1Pure S.leafWit
    (consEnv (evalPV1Pure S.nodeBound (consEnv 0 ρ) -
      PNP.KPTStudentTeacherAndT12PLS.sndNat sol) (consEnv 0 ρ))
  change fstNat w0 ≤ evalTermPure ρ t ∧ Sat (consEnv (fstNat w0) ρ) θ
  change s2CexBool ρ w0 0 (.exB t θ) = false at hc0
  simp only [s2CexBool] at hc0
  by_cases hle : fstNat w0 ≤ evalTermPure ρ t
  · simp only [hle, ite_true] at hc0
    exact ⟨hle, s2CexBool_sigma1b_zero_false_implies_sat θ _ _ hθ hc0⟩
  · simp only [hle, ite_false, decide_true] at hc0
    cases hc0

/-- Package any `T²₂`-provable `∃ z ≤ t(ρ), θ(z, ρ)` with `Σ₀ᵇ` matrix `θ` as a uniform
`PV1SearchProblem ctx`. -/
def sigma0bTheoremToSearchProblem {ctx : Nat} {t : PV1Term false ctx}
    {θ : BussForm (ctx + 1)} (h0 : IsSigma0b θ = true)
    (π : Ti2Proof 2 [] [.exB t θ]) : PV1SearchProblem ctx where
  ver := sigma0bFunc θ
  witBound := t
  total ρ := by
    have hsat := lkb_sound π ρ (fun _ h => by cases h)
    rcases hsat with ⟨_, hmem, hsat'⟩
    rw [List.mem_singleton] at hmem
    subst hmem
    rcases hsat' with ⟨z, hz, hθ_sat⟩
    refine ⟨z, hz, ?_⟩
    rw [evalPV1Pure_sigma0bFunc θ h0 (consEnv z ρ),
      (evalSigma0b_iff_sat (consEnv z ρ) h0).mpr hθ_sat]
    rfl

/-- **Syntactic `PV₁` Many-One Reduction (`t22_sigma0b_manyOneReduces_to_cpls`):**
Every `T²₂`-provable total `TFNP` search problem `∃ z ≤ t(ρ), θ(z, ρ)` (`θ ∈ Σ₀ᵇ`) many-one
reduces (`≤_m`) in `PV₁` to an explicit `PV1CPLSInstance`! -/
theorem t22_sigma0b_manyOneReduces_to_cpls {ctx : Nat} {t : PV1Term false ctx}
    {θ : BussForm (ctx + 1)} (h0 : IsSigma0b θ = true)
    (π : Ti2Proof 2 [] [.exB t θ]) :
    ∃ I : PV1CPLSInstance ctx,
      Nonempty (ManyOneReduces (sigma0bTheoremToSearchProblem h0 π) I.toSearchProblem) := by
  have h1 : IsSigma1b θ = true := by
    rw [← isSigmaKb_one]
    exact isSigmaKb_of_isSigma0b 1 h0
  obtain ⟨I, witMap, hwit, _⟩ := t22_sigma1b_witnessed_by_cpls h1 π
  refine ⟨I, ⟨{
    instMap := fun i => .proj i
    witMap := witMap
    sound := fun ρ sol hsol => by
      have hid : (fun i => evalPV1Pure (PV1Func.proj i) ρ) = ρ := rfl
      rw [hid] at hsol
      have hsol' := (I.toSearchProblem_isSolution_iff ρ sol).mp hsol
      obtain ⟨hle, hsat⟩ := hwit ρ sol hsol'.2
      refine ⟨hle, ?_⟩
      change evalPV1Pure (sigma0bFunc θ) (consEnv (evalPV1Pure witMap (consEnv sol ρ)) ρ) = 1
      rw [evalPV1Pure_sigma0bFunc θ h0, (evalSigma0b_iff_sat _ h0).mpr hsat]
      rfl }⟩⟩

/-! ## Section 3: `PV₁ + CPLS` Theory, Exact `T²₂ ↔ PV₁ + CPLS` Equivalence, & `S²₂` vs. `T²₂` Boundary -/

/-- Explicit Gentzen sequent calculus **`PV₁ + CPLS` (`PV1PlusCPLSProof`)**: extends `PV₁`
(`LKBProof .pind 1 0` — sharply bounded `Σ₀ᵇ-PIND` over `Σ₁ᵇ` sequents) with the multi-use
syntactic `CPLS` totality axiom schema `cplsAx` under arbitrary `PV₁` parameter substitutions and
full `Σ₁ᵇ` cut and logical closure rules. -/
inductive PV1PlusCPLSProof : ∀ {ctx : Nat}, List (BussForm ctx) → List (BussForm ctx) → Prop
  | pv1Base {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      LKBProof .pind 1 0 Γ Δ → PV1PlusCPLSProof Γ Δ
  | cplsAx {ic ctx : Nat} {Γ Δ : List (BussForm ctx)}
      (I : PV1CPLSInstance ic) (σ : Fin ic → PV1Term false ctx) :
      I.totalityBussForm.subst σ ∈ Δ → PV1PlusCPLSProof Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (BussForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      AllSigmaKb 1 Δ₁ →
      PV1PlusCPLSProof Γ₁ Δ₁ → PV1PlusCPLSProof Γ₂ Δ₂
  | cutSigma1b {ctx : Nat} {Γ Δ : List (BussForm ctx)} (A : BussForm ctx) :
      IsSigmaKb 1 A = true →
      PV1PlusCPLSProof Γ (A :: Δ) → PV1PlusCPLSProof (A :: Γ) Δ →
      PV1PlusCPLSProof Γ Δ
  | conjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      PV1PlusCPLSProof (φ :: ψ :: Γ) Δ → PV1PlusCPLSProof (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      AllSigmaKb 1 Δ →
      PV1PlusCPLSProof Γ (φ :: Δ) → PV1PlusCPLSProof Γ (ψ :: Δ) →
      PV1PlusCPLSProof Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigmaKb 1 φ = true → IsSigmaKb 1 ψ = true →
      PV1PlusCPLSProof (φ :: Γ) Δ → PV1PlusCPLSProof (ψ :: Γ) Δ →
      PV1PlusCPLSProof (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      PV1PlusCPLSProof Γ (φ :: ψ :: Δ) → PV1PlusCPLSProof Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma0b φ = true →
      PV1PlusCPLSProof Γ (φ :: Δ) → PV1PlusCPLSProof (ψ :: Γ) Δ →
      PV1PlusCPLSProof (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma0b φ = true →
      PV1PlusCPLSProof (φ :: Γ) (ψ :: Δ) → PV1PlusCPLSProof Γ (.impl φ ψ :: Δ)
  | exBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      PV1PlusCPLSProof
        (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      PV1PlusCPLSProof (.exB t φ :: Γ) Δ
  | exBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      AllSigmaKb 1 Δ →
      PV1PlusCPLSProof Γ (.le u t :: Δ) →
      PV1PlusCPLSProof Γ (φ.subst (substOne u) :: Δ) →
      PV1PlusCPLSProof Γ (.exB t φ :: Δ)
  | pindSigma0b {ctx : Nat} {Γ Δ : List (BussForm ctx)}
      (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      IsSigma0b φ = true → AllSigmaKb 1 Δ →
      PV1PlusCPLSProof Γ (φ.subst (substOne zeroTerm) :: Δ) →
      PV1PlusCPLSProof
        (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      PV1PlusCPLSProof Γ (φ.subst (substOne t) :: Δ)

/-- Every `PV₁ + CPLS` derivation embeds directly into `T²₂` (`Ti2Proof 2`). -/
theorem pv1_plus_cpls_to_t22 {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : PV1PlusCPLSProof Γ Δ) : Ti2Proof 2 Γ Δ := by
  induction π with
  | pv1Base h => exact si2_to_ti2 (lkb_mono (by omega) (by omega) h)
  | cplsAx I σ hmem =>
      have htot := lkb_subst (t22_proves_cpls I) σ
      have htot2 : IsSigmaKb 2 (I.totalityBussForm.subst σ) = true := by
        rw [isSigmaKb_subst]
        exact isSigmaKb_succ (by rw [isSigmaKb_one]; rfl)
      exact .weaken (fun _ h => by cases h)
        (fun _ h => by
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
          exact h ▸ hmem)
        (allSigmaKb_cons htot2 (allSigmaKb_nil 2 _)) htot
  | weaken hG hD hΔ _ ih => exact .weaken hG hD (allSigmaKb_mono (by omega) hΔ) ih
  | cutSigma1b A hA _ _ ih₁ ih₂ => exact .cut A (isSigmaKb_succ hA) ih₁ ih₂
  | conjL _ ih => exact .conjL ih
  | conjR hΔ _ _ ih₁ ih₂ => exact .conjR (allSigmaKb_mono (by omega) hΔ) ih₁ ih₂
  | disjL h₁ h₂ _ _ ih₁ ih₂ => exact .disjL (isSigmaKb_succ h₁) (isSigmaKb_succ h₂) ih₁ ih₂
  | disjR _ ih => exact .disjR ih
  | implL h0 _ _ ih₁ ih₂ => exact .implL (isLowerKb_of_isSigma0b 2 h0) ih₁ ih₂
  | implR h0 _ ih => exact .implR (isLowerKb_of_isSigma0b 2 h0) ih
  | exBL _ ih => exact .exBL (by omega) ih
  | exBR u hΔ _ _ ih₁ ih₂ => exact .exBR u (by omega) (allSigmaKb_mono (by omega) hΔ) ih₁ ih₂
  | pindSigma0b φ t h0 hΔ _ _ ih₀ ihstep =>
      exact ti2_pind_derived φ t (isSigmaKb_of_isSigma0b 2 h0)
        (allSigmaKb_mono (by omega) hΔ) ih₀ ihstep

/-- Every `PV₁ + CPLS` derivation also embeds into `S³₂` (`Si2Proof 3`) via `T²₂ ⊆ S³₂`. -/
theorem pv1_plus_cpls_to_s32 {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : PV1PlusCPLSProof Γ Δ) : Si2Proof 3 Γ Δ :=
  ti2_to_si2_succ (pv1_plus_cpls_to_t22 π)

/-- Standard-model soundness of `PV₁ + CPLS` in `Nat` (`100%` choice-free). -/
theorem pv1_plus_cpls_sound {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : PV1PlusCPLSProof Γ Δ) (ρ : Fin ctx → Nat) (hΓ : AllSat ρ Γ) : AnySat ρ Δ :=
  lkb_sound (pv1_plus_cpls_to_t22 π) ρ hΓ

/-- **Multi-Use Closure of `CPLS` Inside `PV₁ + CPLS` (`pv1_plus_cpls_sigma1b_witnessed_by_cpls`):**
Every `∀Σ₁ᵇ` theorem proved using arbitrarily many `CPLS` axiom instances and `Σ₁ᵇ` cuts in
`PV₁ + CPLS` collapses constructively to a single `PV1CPLSInstance`! -/
theorem pv1_plus_cpls_sigma1b_witnessed_by_cpls {ctx : Nat} {t : PV1Term false ctx}
    {θ : BussForm (ctx + 1)} (hθ : IsSigma1b θ = true)
    (π : PV1PlusCPLSProof [] [.exB t θ]) :
    ∃ (I : PV1CPLSInstance ctx) (witMap : PV1Func false (ctx + 1)),
      (∀ (ρ : Fin ctx → Nat) (sol : Nat), I.IsSolution ρ sol →
        evalPV1Pure witMap (consEnv sol ρ) ≤ evalTermPure ρ t ∧
        Sat (consEnv (evalPV1Pure witMap (consEnv sol ρ)) ρ) θ) ∧
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure witMap (decodeNatVec w))) := by
  obtain ⟨I, witMap, hwit, hbm, _⟩ := t22_sigma1b_witnessed_by_cpls hθ (pv1_plus_cpls_to_t22 π)
  exact ⟨I, witMap, hwit, hbm⟩

/-- **Theorem 1 — Bidirectional `T²₂ ↔ PV₁ + CPLS` `∀Σ₁ᵇ`-Characterization
(`t22_iff_pv1_plus_cpls_sigma1b` — Krajíček–Skelley–Thapen 2007):**
Packages the complete bidirectional characterization of the `∀Σ₁ᵇ` consequences of `T²₂`:
1. **Choice-free `CPLS` totality & `PLS ≤_m CPLS`:** Every `PV1CPLSInstance` is total, compiles to
   clocked `BinaryMachine` transducers, and syntactically extends `PLS` (`pls_reduces_to_cpls`).
2. **Forward provability (`PV₁ + CPLS ⊆ T²₂ ⊆ S³₂`):** Every `PV1CPLSInstance` has an explicit
   `T²₂` (and `S³₂`) proof of totality (`t22_proves_cpls`, `s32_proves_cpls`), and every
   `PV1PlusCPLSProof` embeds into `T²₂` (`pv1_plus_cpls_to_t22`).
3. **Witnessing (`T²₂ → CPLS`):** Every `T²₂`-provable `∀Σ₁ᵇ` sentence `∃ z ≤ t(ρ), θ(z, ρ)` is
   constructively witnessed by a single `PV1CPLSInstance` with a polynomial-time `BinaryMachine`
   witness-recovery transducer (`t22_sigma1b_witnessed_by_cpls`).
4. **Syntactic `TFNP` reduction (`≤_m`):** Every `T²₂`-provable `Σ₀ᵇ`-matrix search problem
   many-one reduces (`ManyOneReduces`) in `PV₁` to a `PV1CPLSInstance`. -/
theorem t22_iff_pv1_plus_cpls_sigma1b :
    (∀ {ctx : Nat} (I : PV1CPLSInstance ctx),
      PV1PlusCPLSProof [] [I.totalityBussForm] ∧
      Ti2Proof 2 [] [I.totalityBussForm] ∧
      Si2Proof 3 [] [I.totalityBussForm] ∧
      (∀ ρ : Fin ctx → Nat, ∃ sol : Nat, I.IsSolution ρ sol)) ∧
    (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)},
      PV1PlusCPLSProof Γ Δ → Ti2Proof 2 Γ Δ ∧ Si2Proof 3 Γ Δ) ∧
    (∀ {ctx : Nat} {t : PV1Term false ctx} {θ : BussForm (ctx + 1)},
      IsSigma1b θ = true → Ti2Proof 2 [] [.exB t θ] →
      ∃ (I : PV1CPLSInstance ctx) (witMap : PV1Func false (ctx + 1)),
        (∀ (ρ : Fin ctx → Nat) (sol : Nat), I.IsSolution ρ sol →
          evalPV1Pure witMap (consEnv sol ρ) ≤ evalTermPure ρ t ∧
          Sat (consEnv (evalPV1Pure witMap (consEnv sol ρ)) ρ) θ) ∧
        BMPolyTimeFn (fun w => natToBits (evalPV1Pure witMap (decodeNatVec w)))) ∧
    (∀ {ctx : Nat} {t : PV1Term false ctx} {θ : BussForm (ctx + 1)}
      (h0 : IsSigma0b θ = true) (π : Ti2Proof 2 [] [.exB t θ]),
      ∃ I : PV1CPLSInstance ctx,
        Nonempty (ManyOneReduces (sigma0bTheoremToSearchProblem h0 π) I.toSearchProblem)) := by
  refine ⟨fun I => ?_, fun π => ⟨pv1_plus_cpls_to_t22 π, pv1_plus_cpls_to_s32 π⟩,
    fun hθ π => ?_, fun h0 π => t22_sigma0b_manyOneReduces_to_cpls h0 π⟩
  · refine ⟨?_, t22_proves_cpls I, s32_proves_cpls I, fun ρ => ?_⟩
    · have hid : I.totalityBussForm.subst PV1Term.var = I.totalityBussForm :=
        bussForm_subst_id_pub I.totalityBussForm
      exact hid ▸ PV1PlusCPLSProof.cplsAx I PV1Term.var List.mem_cons_self
    · exact ⟨I.encodeSolution ρ (cpls_total (I.toAbstract ρ)),
        (I.encodeSolution_spec ρ (cpls_total (I.toAbstract ρ))).2⟩
  · obtain ⟨I, witMap, hwit, hbm, _⟩ := t22_sigma1b_witnessed_by_cpls hθ π
    exact ⟨I, witMap, hwit, hbm⟩

private def kptPairFn {k : Nat} (a b : PV1Func false k) : PV1Func false k :=
  .comp kptPairBaseFn (vec2 a b)

private theorem eval_kptPairFn {k : Nat} (a b : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (kptPairFn a b) xs =
      PNP.KPTStudentTeacherAndT12PLS.pairNat (evalPV1Pure a xs) (evalPV1Pure b xs) := by
  dsimp only [kptPairFn]
  rw [evalPV1Pure_comp]
  have hv : (fun j => evalPV1Pure (vec2 a b j) xs) = vec2 (evalPV1Pure a xs) (evalPV1Pure b xs) := by
    funext j; dsimp only [vec2]; split_ifs <;> rfl
  rw [hv, eval_kptPairBaseFn]

private theorem evalTermPure_succTerm_kpt {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term false ctx) :
    evalTermPure ρ (succTerm t) = evalTermPure ρ t + 1 :=
  BoundedArithmeticCollapseCore.evalTermPure_succTerm ρ t

/-- Pure `PV₁` function decoding any `witnessBoolK` witness `w` (`proj 0`) of `I.totalityBussForm`
into a `KPTStudentTeacherCore.pairNat`-encoded `CPLS` violation `sol` (`I.IsSolution ρ sol`). -/
def decodeTotalityFn {ctx : Nat} (I : PV1CPLSInstance ctx) : PV1Func false (ctx + 1) :=
  let y1Fn : PV1Func false (ctx + 1) := fstFn (fstFn (.proj 0))
  let w2Fn : PV1Func false (ctx + 1) := fstFn (sndFn (.proj 0))
  let i2Fn : PV1Func false (ctx + 1) := fstFn w2Fn
  let x2Fn : PV1Func false (ctx + 1) := fstFn (sndFn w2Fn)
  let y2Fn : PV1Func false (ctx + 1) := fstFn (sndFn (sndFn w2Fn))
  let x3Fn : PV1Func false (ctx + 1) := fstFn (sndFn (sndFn (.proj 0)))
  let aFn : PV1Func false (ctx + 1) := .comp I.aBound.toFunc (fun j => .proj j.succ)
  let bFn : PV1Func false (ctx + 1) := .comp I.bBound.toFunc (fun j => .proj j.succ)
  let cFn : PV1Func false (ctx + 1) := .comp I.cBound.toFunc (fun j => .proj j.succ)
  let botRaw3 : PV1Func false (ctx + 1) :=
    .comp I.botColRaw.toFunc (Fin.cases x3Fn (fun j => .proj j.succ))
  let bot3Fn : PV1Func false (ctx + 1) := iteFn (leBFn botRaw3 cFn) botRaw3 cFn
  let col1Fn : PV1Func false (ctx + 1) :=
    .comp I.colorPred.toFunc
      (Fin.cases y1Fn (Fin.cases (.zero (ctx + 1))
        (Fin.cases (.zero (ctx + 1)) (fun j => .proj j.succ))))
  let col3Fn : PV1Func false (ctx + 1) :=
    .comp I.colorPred.toFunc
      (Fin.cases bot3Fn (Fin.cases x3Fn (Fin.cases aFn (fun j => .proj j.succ))))
  let sol2Fn : PV1Func false (ctx + 1) :=
    kptPairFn (onePV1 (ctx + 1)) (kptPairFn i2Fn (kptPairFn x2Fn y2Fn))
  let twoFn : PV1Func false (ctx + 1) := .comp .s0 (fun _ => onePV1 (ctx + 1))
  let step3Fn : PV1Func false (ctx + 1) :=
    iteFn (leBFn x3Fn bFn)
      (iteFn (eqBFn col3Fn (onePV1 (ctx + 1))) sol2Fn (kptPairFn twoFn x3Fn))
      sol2Fn
  iteFn (leBFn y1Fn cFn)
    (iteFn (eqBFn col1Fn (onePV1 (ctx + 1))) (kptPairFn (.zero (ctx + 1)) y1Fn) step3Fn)
    step3Fn

private theorem type2_witnessBoolK_to_sol {ctx : Nat} (I : PV1CPLSInstance ctx)
    (ρ : Fin ctx → Nat) (w2 : Nat) (hb2 : witnessBoolK ρ w2 I.type2Buss = true) :
    let i2 := fstNat w2
    let x2 := fstNat (sndNat w2)
    let y2 := fstNat (sndNat (sndNat w2))
    I.IsSolution ρ (PNP.KPTStudentTeacherAndT12PLS.pairNat 1
      (PNP.KPTStudentTeacherAndT12PLS.pairNat i2
        (PNP.KPTStudentTeacherAndT12PLS.pairNat x2 y2))) := by
  have heq_ev : ∀ {c : Nat} (e : Fin c → Nat) (t : PV1Term false c),
      BussS12Witnessing.evalTermPure e t = PNP.KPTStudentTeacherAndT12PLS.evalTermPure e t :=
    fun _ _ => rfl
  have hex_unfold : ∀ {c : Nat} (e : Fin c → Nat) (v : Nat) (b : PV1Term false c)
      (ψ : BussForm (c + 1)),
      witnessBoolK e v (.exB b ψ) = true →
      fstNat v ≤ evalTermPure e b ∧ witnessBoolK (consEnv (fstNat v) e) (sndNat v) ψ = true := by
    intro c e v b ψ h
    change (decide (fstNat v ≤ evalTermPure e b) &&
      witnessBoolK (consEnv (fstNat v) e) (sndNat v) ψ) = true at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  obtain ⟨_, hm1⟩ := hex_unfold ρ w2 _ _ hb2
  obtain ⟨hx, hm2⟩ := hex_unfold _ (sndNat w2) _ _ hm1
  obtain ⟨hy, hm3⟩ := hex_unfold _ (sndNat (sndNat w2)) _ _ hm2
  rcases witnessBoolK_implies_sat _ _ _ hm3 with ⟨hi1, hnext, hcur⟩
  have hc1 : ∀ a b c (e : Fin ctx → Nat), consEnv a (consEnv b (consEnv c e)) 1 = b :=
    fun _ _ _ _ => rfl
  have hc2 : ∀ a b c (e : Fin ctx → Nat), consEnv a (consEnv b (consEnv c e)) 2 = c :=
    fun _ _ _ _ => rfl
  have hmap3 : ∀ a b c (e : Fin ctx → Nat),
      (fun j : Fin ctx => consEnv a (consEnv b (consEnv c e)) j.succ.succ.succ) = e :=
    fun _ _ _ _ => rfl
  refine Or.inr (Or.inl ⟨PNP.KPTStudentTeacherAndT12PLS.fstNat_pairNat 1 _,
    ?_, ?_, ?_, ?_, ?_⟩)
  · simp only [Sat, heq_ev, evalTermPure_succTerm_kpt,
      PNP.TFNPBoundedArithLattice.evalTermPure_var, hc2, evalTermPure_weaken] at hi1
    simpa only [PNP.KPTStudentTeacherAndT12PLS.sndNat_pairNat,
      PNP.KPTStudentTeacherAndT12PLS.fstNat_pairNat] using hi1
  · change fstNat (sndNat w2) ≤ BussS12Witnessing.evalTermPure _ _ at hx
    simp only [heq_ev, evalTermPure_weaken] at hx
    simpa only [PNP.KPTStudentTeacherAndT12PLS.sndNat_pairNat,
      PNP.KPTStudentTeacherAndT12PLS.fstNat_pairNat] using hx
  · change fstNat (sndNat (sndNat w2)) ≤ BussS12Witnessing.evalTermPure _ _ at hy
    simp only [heq_ev, evalTermPure_weaken] at hy
    simpa only [PNP.KPTStudentTeacherAndT12PLS.sndNat_pairNat] using hy
  · simp only [PNP.KPTStudentTeacherAndT12PLS.sndNat_pairNat,
      PNP.KPTStudentTeacherAndT12PLS.fstNat_pairNat, PV1CPLSInstance.evalHasColor,
      decide_eq_true_eq]
    simp only [PV1CPLSInstance.hasColorBuss, Sat, heq_ev, I.eval_colorPredAt,
      I.eval_stepAt, evalTermPure_succTerm_kpt,
      PNP.TFNPBoundedArithLattice.evalTermPure_oneTerm, PNP.TFNPBoundedArithLattice.evalTermPure_var,
      consEnv_zero, hc1, hc2, hmap3] at hnext
    exact hnext
  · simp only [PNP.KPTStudentTeacherAndT12PLS.sndNat_pairNat,
      PNP.KPTStudentTeacherAndT12PLS.fstNat_pairNat, PV1CPLSInstance.evalHasColor,
      decide_eq_false_iff_not]
    simp only [PV1CPLSInstance.hasColorBuss, Sat, heq_ev, I.eval_colorPredAt,
      PNP.TFNPBoundedArithLattice.evalTermPure_oneTerm, PNP.TFNPBoundedArithLattice.evalTermPure_var,
      consEnv_zero, hc1, hc2, hmap3] at hcur
    exact hcur

/-- Correctness of `decodeTotalityFn`: every `witnessBoolK` witness of `I.totalityBussForm`
decodes to a valid `I.IsSolution` violation. -/
theorem decodeTotalityFn_spec {ctx : Nat} (I : PV1CPLSInstance ctx)
    (ρ : Fin ctx → Nat) (w : Nat)
    (hw : witnessBoolK ρ w I.totalityBussForm = true) :
    I.IsSolution ρ (evalPV1Pure (decodeTotalityFn I) (consEnv w ρ)) := by
  have heq_ev : ∀ {c : Nat} (e : Fin c → Nat) (t : PV1Term false c),
      BussS12Witnessing.evalTermPure e t = PNP.KPTStudentTeacherAndT12PLS.evalTermPure e t :=
    fun _ _ => rfl
  let y1 := fstNat (fstNat w)
  let w2 := fstNat (sndNat w)
  let i2 := fstNat w2
  let x2 := fstNat (sndNat w2)
  let y2 := fstNat (sndNat (sndNat w2))
  let x3 := fstNat (sndNat (sndNat w))
  let xs := consEnv w ρ
  have ha_ev : evalPV1Pure (.comp I.aBound.toFunc (fun j => .proj j.succ)) xs =
      evalTermPure ρ I.aBound := by
    rw [evalPV1Pure_comp]; exact evalPV1Pure_termToFunc_loc I.aBound ρ
  have hb_ev : evalPV1Pure (.comp I.bBound.toFunc (fun j => .proj j.succ)) xs =
      evalTermPure ρ I.bBound := by
    rw [evalPV1Pure_comp]; exact evalPV1Pure_termToFunc_loc I.bBound ρ
  have hc_ev : evalPV1Pure (.comp I.cBound.toFunc (fun j => .proj j.succ)) xs =
      evalTermPure ρ I.cBound := by
    rw [evalPV1Pure_comp]; exact evalPV1Pure_termToFunc_loc I.cBound ρ
  have hbot_ev : evalPV1Pure
      (iteFn (leBFn (.comp I.botColRaw.toFunc
          (Fin.cases (fstFn (sndFn (sndFn (.proj 0)))) (fun j => .proj j.succ)))
          (.comp I.cBound.toFunc (fun j => .proj j.succ)))
        (.comp I.botColRaw.toFunc
          (Fin.cases (fstFn (sndFn (sndFn (.proj 0)))) (fun j => .proj j.succ)))
        (.comp I.cBound.toFunc (fun j => .proj j.succ))) xs =
      I.evalBotCol ρ x3 := by
    have hraw : evalPV1Pure (.comp I.botColRaw.toFunc
        (Fin.cases (fstFn (sndFn (sndFn (.proj 0)))) (fun j => .proj j.succ))) xs =
        evalTermPure (consEnv x3 ρ) I.botColRaw := by
      rw [evalPV1Pure_comp]
      have harg : (fun j => evalPV1Pure
          (Fin.cases (fstFn (sndFn (sndFn (.proj 0)))) (fun q => .proj q.succ) j) xs) =
          consEnv x3 ρ := by
        funext j; cases j using Fin.cases with
        | zero => simp only [Fin.cases_zero, evalPV1Pure_fstFn, evalPV1Pure_sndFn,
            evalPV1Pure_proj, xs, consEnv_zero]; rfl
        | succ _ => rfl
      rw [harg]; exact evalPV1Pure_termToFunc_loc I.botColRaw (consEnv x3 ρ)
    simp only [evalPV1Pure_iteFn, evalPV1Pure_leBFn, hraw, hc_ev, PV1CPLSInstance.evalBotCol,
      PV1CPLSInstance.botCol, evalTermPure_minTerm, evalTermPure_weaken]
    by_cases hle : evalTermPure (consEnv x3 ρ) I.botColRaw ≤ evalTermPure ρ I.cBound
    · simp only [hle, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, Nat.min_eq_left hle]
    · simp only [hle, ite_false, ne_eq, not_true_eq_false]
      exact (Nat.min_eq_right (by omega)).symm
  have hcol1_ev : evalPV1Pure (.comp I.colorPred.toFunc
      (Fin.cases (fstFn (fstFn (.proj 0))) (Fin.cases (.zero (ctx + 1))
        (Fin.cases (.zero (ctx + 1)) (fun j => .proj j.succ))))) xs =
      evalTermPure (consEnv y1 (consEnv 0 (consEnv 0 ρ))) I.colorPred := by
    rw [evalPV1Pure_comp]
    have harg : (fun j => evalPV1Pure
        (Fin.cases (fstFn (fstFn (.proj 0))) (Fin.cases (.zero (ctx + 1))
          (Fin.cases (.zero (ctx + 1)) (fun q => .proj q.succ))) j) xs) =
        consEnv y1 (consEnv 0 (consEnv 0 ρ)) := by
      funext j; cases j using Fin.cases with
      | zero => simp only [Fin.cases_zero, evalPV1Pure_fstFn, evalPV1Pure_proj, xs, consEnv_zero]; rfl
      | succ q => cases q using Fin.cases with
        | zero => rfl
        | succ r => cases r using Fin.cases <;> rfl
    rw [harg]; exact evalPV1Pure_termToFunc_loc I.colorPred _
  have hcol3_ev : evalPV1Pure (.comp I.colorPred.toFunc
      (Fin.cases
        (iteFn (leBFn (.comp I.botColRaw.toFunc
            (Fin.cases (fstFn (sndFn (sndFn (.proj 0)))) (fun j => .proj j.succ)))
            (.comp I.cBound.toFunc (fun j => .proj j.succ)))
          (.comp I.botColRaw.toFunc
            (Fin.cases (fstFn (sndFn (sndFn (.proj 0)))) (fun j => .proj j.succ)))
          (.comp I.cBound.toFunc (fun j => .proj j.succ)))
        (Fin.cases (fstFn (sndFn (sndFn (.proj 0))))
          (Fin.cases (.comp I.aBound.toFunc (fun j => .proj j.succ))
            (fun j => .proj j.succ))))) xs =
      evalTermPure (consEnv (I.evalBotCol ρ x3)
        (consEnv x3 (consEnv (evalTermPure ρ I.aBound) ρ))) I.colorPred := by
    rw [evalPV1Pure_comp]
    have harg : (fun j => evalPV1Pure
        (Fin.cases
          (iteFn (leBFn (.comp I.botColRaw.toFunc
              (Fin.cases (fstFn (sndFn (sndFn (.proj 0)))) (fun q => .proj q.succ)))
              (.comp I.cBound.toFunc (fun q => .proj q.succ)))
            (.comp I.botColRaw.toFunc
              (Fin.cases (fstFn (sndFn (sndFn (.proj 0)))) (fun q => .proj q.succ)))
            (.comp I.cBound.toFunc (fun q => .proj q.succ)))
          (Fin.cases (fstFn (sndFn (sndFn (.proj 0))))
            (Fin.cases (.comp I.aBound.toFunc (fun q => .proj q.succ))
              (fun q => .proj q.succ))) j) xs) =
        consEnv (I.evalBotCol ρ x3) (consEnv x3 (consEnv (evalTermPure ρ I.aBound) ρ)) := by
      funext j; cases j using Fin.cases with
      | zero => exact hbot_ev
      | succ q => cases q using Fin.cases with
        | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalPV1Pure_fstFn, evalPV1Pure_sndFn,
            evalPV1Pure_proj, xs, consEnv_zero]; rfl
        | succ r => cases r using Fin.cases with
          | zero => exact ha_ev
          | succ _ => rfl
    rw [harg]; exact evalPV1Pure_termToFunc_loc I.colorPred _
  have htwo_ev : evalPV1Pure (.comp .s0 (fun _ => onePV1 (ctx + 1))) xs = 2 := rfl
  let sol2V := PNP.KPTStudentTeacherAndT12PLS.pairNat 1
    (PNP.KPTStudentTeacherAndT12PLS.pairNat i2 (PNP.KPTStudentTeacherAndT12PLS.pairNat x2 y2))
  let step3V :=
    if x3 ≤ evalTermPure ρ I.bBound then
      if evalTermPure
          (consEnv (I.evalBotCol ρ x3) (consEnv x3 (consEnv (evalTermPure ρ I.aBound) ρ)))
          I.colorPred = 1 then sol2V
      else PNP.KPTStudentTeacherAndT12PLS.pairNat 2 x3
    else sol2V
  have hdec_ev : evalPV1Pure (decodeTotalityFn I) xs =
      if y1 ≤ evalTermPure ρ I.cBound then
        if evalTermPure (consEnv y1 (consEnv 0 (consEnv 0 ρ))) I.colorPred = 1 then
          PNP.KPTStudentTeacherAndT12PLS.pairNat 0 y1
        else step3V
      else step3V := by
    dsimp only [decodeTotalityFn]
    simp only [evalPV1Pure_iteFn, evalPV1Pure_leBFn, evalPV1Pure_eqBFn, eval_kptPairFn,
      evalPV1Pure_onePV1, evalPV1Pure_zero, evalPV1Pure_fstFn, evalPV1Pure_sndFn,
      evalPV1Pure_proj, hc_ev, hb_ev, hcol1_ev, hcol3_ev, htwo_ev]
    have hx0 : xs 0 = w := rfl
    simp only [hx0]
    change (if (if y1 ≤ evalTermPure ρ I.cBound then 1 else 0) ≠ 0 then
        if (if evalTermPure (consEnv y1 (consEnv 0 (consEnv 0 ρ))) I.colorPred = 1 then 1 else 0) ≠ 0
        then PNP.KPTStudentTeacherAndT12PLS.pairNat 0 y1
        else _
      else _) = _
    by_cases hy1 : y1 ≤ evalTermPure ρ I.cBound
    · simp only [hy1, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true]
      by_cases hc1 : evalTermPure (consEnv y1 (consEnv 0 (consEnv 0 ρ))) I.colorPred = 1
      · simp only [hc1, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true]
      · simp only [hc1, ite_false, ne_eq, not_true_eq_false]
        dsimp only [step3V, x3, sol2V, i2, x2, y2, w2]
        by_cases hx3 : fstNat (sndNat (sndNat w)) ≤ evalTermPure ρ I.bBound
        · simp only [hx3, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true]
          by_cases hc3 : evalTermPure
              (consEnv (I.evalBotCol ρ (fstNat (sndNat (sndNat w))))
                (consEnv (fstNat (sndNat (sndNat w))) (consEnv (evalTermPure ρ I.aBound) ρ)))
              I.colorPred = 1 <;>
            simp only [hc3, ite_true, ite_false, ne_eq, Nat.one_ne_zero, not_false_eq_true,
              not_true_eq_false]
        · simp only [hx3, ite_false, ne_eq, not_true_eq_false]
    · simp only [hy1, ite_false, ne_eq, not_true_eq_false]
      dsimp only [step3V, x3, sol2V, i2, x2, y2, w2]
      by_cases hx3 : fstNat (sndNat (sndNat w)) ≤ evalTermPure ρ I.bBound
      · simp only [hx3, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true]
        by_cases hc3 : evalTermPure
            (consEnv (I.evalBotCol ρ (fstNat (sndNat (sndNat w))))
              (consEnv (fstNat (sndNat (sndNat w))) (consEnv (evalTermPure ρ I.aBound) ρ)))
            I.colorPred = 1 <;>
          simp only [hc3, ite_true, ite_false, ne_eq, Nat.one_ne_zero, not_false_eq_true,
            not_true_eq_false]
      · simp only [hx3, ite_false, ne_eq, not_true_eq_false]
  change I.IsSolution ρ (evalPV1Pure (decodeTotalityFn I) xs)
  rw [hdec_ev]
  have hex_unfold : ∀ {c : Nat} (e : Fin c → Nat) (v : Nat) (b : PV1Term false c)
      (ψ : BussForm (c + 1)),
      witnessBoolK e v (.exB b ψ) = true →
      fstNat v ≤ evalTermPure e b ∧ witnessBoolK (consEnv (fstNat v) e) (sndNat v) ψ = true := by
    intro c e v b ψ h
    change (decide (fstNat v ≤ evalTermPure e b) &&
      witnessBoolK (consEnv (fstNat v) e) (sndNat v) ψ) = true at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  have hw_or : witnessBoolK ρ (fstNat w) I.type1Buss = true ∨
      witnessBoolK ρ w2 I.type2Buss = true ∨
      witnessBoolK ρ (sndNat (sndNat w)) I.type3Buss = true := by
    change (witnessBoolK ρ (fstNat w) I.type1Buss ||
      (witnessBoolK ρ w2 I.type2Buss ||
        witnessBoolK ρ (sndNat (sndNat w)) I.type3Buss)) = true at hw
    simpa only [Bool.or_eq_true] using hw
  have hb1_imp : witnessBoolK ρ (fstNat w) I.type1Buss = true →
      y1 ≤ evalTermPure ρ I.cBound ∧
      evalTermPure (consEnv y1 (consEnv 0 (consEnv 0 ρ))) I.colorPred = 1 := by
    intro hb1
    obtain ⟨hy, hm1⟩ := hex_unfold ρ (fstNat w) _ _ hb1
    have hcol := witnessBoolK_implies_sat _ _ _ hm1
    simp only [PV1CPLSInstance.hasColorBuss, Sat, heq_ev, I.eval_colorPredAt,
      PNP.TFNPBoundedArithLattice.evalTermPure_zeroTerm, PNP.TFNPBoundedArithLattice.evalTermPure_oneTerm,
      PNP.TFNPBoundedArithLattice.evalTermPure_var, consEnv_zero] at hcol
    exact ⟨hy, hcol⟩
  have hb3_imp : witnessBoolK ρ (sndNat (sndNat w)) I.type3Buss = true →
      x3 ≤ evalTermPure ρ I.bBound ∧
      evalTermPure
        (consEnv (I.evalBotCol ρ x3) (consEnv x3 (consEnv (evalTermPure ρ I.aBound) ρ)))
        I.colorPred ≠ 1 := by
    intro hb3
    obtain ⟨hx, hm1⟩ := hex_unfold ρ (sndNat (sndNat w)) _ _ hb3
    have hbot := witnessBoolK_implies_sat _ _ _ hm1
    simp only [PV1CPLSInstance.hasColorBuss, Sat, heq_ev, I.eval_colorPredAt,
      I.eval_botColAt, PNP.TFNPBoundedArithLattice.evalTermPure_oneTerm,
      PNP.TFNPBoundedArithLattice.evalTermPure_var, consEnv_zero,
      evalTermPure_weaken] at hbot
    exact ⟨hx, hbot⟩
  by_cases hy1 : y1 ≤ evalTermPure ρ I.cBound
  · simp only [hy1, ite_true]
    by_cases hc1 : evalTermPure (consEnv y1 (consEnv 0 (consEnv 0 ρ))) I.colorPred = 1
    · simp only [hc1, ite_true]
      exact Or.inl ⟨PNP.KPTStudentTeacherAndT12PLS.fstNat_pairNat 0 y1,
        by rw [PNP.KPTStudentTeacherAndT12PLS.sndNat_pairNat]; exact hy1,
        by rw [PNP.KPTStudentTeacherAndT12PLS.sndNat_pairNat];
           simpa only [PV1CPLSInstance.evalHasColor, decide_eq_true_eq] using hc1⟩
    · simp only [hc1, ite_false]
      dsimp only [step3V]
      by_cases hx3 : x3 ≤ evalTermPure ρ I.bBound
      · simp only [hx3, ite_true]
        by_cases hc3 : evalTermPure
            (consEnv (I.evalBotCol ρ x3) (consEnv x3 (consEnv (evalTermPure ρ I.aBound) ρ)))
            I.colorPred = 1
        · simp only [hc3, ite_true]
          rcases hw_or with hb1 | hb2 | hb3
          · exact False.elim (hc1 (hb1_imp hb1).2)
          · exact type2_witnessBoolK_to_sol I ρ w2 hb2
          · exact False.elim ((hb3_imp hb3).2 hc3)
        · simp only [hc3, ite_false]
          exact Or.inr (Or.inr ⟨PNP.KPTStudentTeacherAndT12PLS.fstNat_pairNat 2 x3,
            by rw [PNP.KPTStudentTeacherAndT12PLS.sndNat_pairNat]; exact hx3,
            by rw [PNP.KPTStudentTeacherAndT12PLS.sndNat_pairNat];
               simpa only [PV1CPLSInstance.evalHasColor, decide_eq_false_iff_not] using hc3⟩)
      · simp only [hx3, ite_false]
        rcases hw_or with hb1 | hb2 | hb3
        · exact False.elim (hc1 (hb1_imp hb1).2)
        · exact type2_witnessBoolK_to_sol I ρ w2 hb2
        · exact False.elim (hx3 (hb3_imp hb3).1)
  · simp only [hy1, ite_false]
    dsimp only [step3V]
    by_cases hx3 : x3 ≤ evalTermPure ρ I.bBound
    · simp only [hx3, ite_true]
      by_cases hc3 : evalTermPure
          (consEnv (I.evalBotCol ρ x3) (consEnv x3 (consEnv (evalTermPure ρ I.aBound) ρ)))
          I.colorPred = 1
      · simp only [hc3, ite_true]
        rcases hw_or with hb1 | hb2 | hb3
        · exact False.elim (hy1 (hb1_imp hb1).1)
        · exact type2_witnessBoolK_to_sol I ρ w2 hb2
        · exact False.elim ((hb3_imp hb3).2 hc3)
      · simp only [hc3, ite_false]
        exact Or.inr (Or.inr ⟨PNP.KPTStudentTeacherAndT12PLS.fstNat_pairNat 2 x3,
          by rw [PNP.KPTStudentTeacherAndT12PLS.sndNat_pairNat]; exact hx3,
          by rw [PNP.KPTStudentTeacherAndT12PLS.sndNat_pairNat];
             simpa only [PV1CPLSInstance.evalHasColor, decide_eq_false_iff_not] using hc3⟩)
    · simp only [hx3, ite_false]
      rcases hw_or with hb1 | hb2 | hb3
      · exact False.elim (hy1 (hb1_imp hb1).1)
      · exact type2_witnessBoolK_to_sol I ρ w2 hb2
      · exact False.elim (hx3 (hb3_imp hb3).1)

private theorem oplsMap_ofPV1_spec {ctx : Nat} (f : PV1Func false (ctx + 1))
    (P1 : OraclePLSInstance 0 ctx) (ρ : Fin ctx → Nat) (s : Nat) :
    ((oplsMap (.ofPV1 0 f) P1).IsLocalOpt ρ s ↔ P1.IsLocalOpt ρ s) ∧
    evalOPV1_i (oplsMap (.ofPV1 0 f) P1).proj (consEnv s ρ) =
      evalPV1Pure f (consEnv (evalOPV1_i P1.proj (consEnv s ρ)) ρ) := by
  have hm := oplsMap_spec (.ofPV1 0 f) P1 ρ s
  refine ⟨hm.1, ?_⟩
  rw [hm.2, evalOPV1_i_ofPV1]

/-- **Exact Buss (1990) & Krajíček–Skelley–Thapen (2007) `S²₂` vs. `T²₂` Boundary
(`s22_vs_t22_buss_boundary`):**
Contrasts `S²₂` (`Σ₂ᵇ-PIND`) with `T²₂` (`Σ₂ᵇ-IND`):
1. **`S²₂` side (Buss 1990):** `T¹₂` over `Σ₂ᵇ` sequents (`Ti2ConservProof 1`) embeds into `S²₂`,
   every `S²₂`-provable `∀Σ₂ᵇ` sentence is witnessed in `FP^{NP}` (`OraclePV1Func_i 1`), and `S²₂`
   proves logarithmic-color `CPLS` (`PV1LogColorCPLS`, which reduces in `PV₁` to `PLS`).
2. **`T²₂` side (KST 2007):** `S²₂ ⊆ T²₂ ⊆ S³₂`, `T²₂` proves full unrestricted `CPLS`
   (`t22_proves_cpls`), and every `T²₂`-provable `∀Σ₁ᵇ` sentence reduces in `PV₁` to `CPLS`
   (`t22_sigma1b_witnessed_by_cpls`).
3. **Unrelativized KST / Buss–Krajíček collapse criterion (`∀Σ₁ᵇ(T²₂) ⊆ ∀Σ₁ᵇ(T¹₂) ⇒ CPLS = PLS`):**
   If every `T²₂`-provable `Σ₁ᵇ` sentence is provable in `T¹₂` (in particular, if `T²₂` is
   `∀Σ₁ᵇ`-conservative over `S²₂`, since `∀Σ₁ᵇ(S²₂) = ∀Σ₁ᵇ(T¹₂)`), then every `PV1CPLSInstance`
   collapses constructively to a pure `PLS` instance (`OraclePLSInstance 0`)! -/
theorem s22_vs_t22_buss_boundary :
    ((∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, Ti2ConservProof 1 Γ Δ → Si2Proof 2 Γ Δ) ∧
     (∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
       Si2Proof 2 [] [.exB t φ] →
       ∃ f : OraclePV1Func_i 1 ctx,
         ∀ ρ : Fin ctx → Nat,
           evalOPV1_i f ρ ≤ evalTermPure ρ t ∧ Sat (consEnv (evalOPV1_i f ρ) ρ) φ) ∧
     (∀ {ctx : Nat} (L : PV1LogColorCPLS ctx), Si2Proof 2 [] [L.inst.totalityBussForm])) ∧
    ((∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, Si2Proof 2 Γ Δ → Ti2Proof 2 Γ Δ) ∧
     (∀ {ctx : Nat} (I : PV1CPLSInstance ctx), Ti2Proof 2 [] [I.totalityBussForm])) ∧
    ((∀ {ctx : Nat} {ψ : BussForm ctx},
       IsSigma1b ψ = true → Ti2Proof 2 [] [ψ] → Ti2Proof 1 [] [ψ]) →
     ∀ {ctx : Nat} (I : PV1CPLSInstance ctx),
       ∃ P : OraclePLSInstance 0 ctx,
         ∀ (ρ : Fin ctx → Nat) (s : Nat), P.IsLocalOpt ρ s →
           I.IsSolution ρ (evalOPV1_i P.proj (consEnv s ρ))) := by
  refine ⟨⟨(buss_si2_succ_conservative_over_ti2 1 (Nat.le_refl 1)).1,
    (buss_si2_succ_conservative_over_ti2 1 (Nat.le_refl 1)).2.2.2,
    fun L => s22_proves_logColorCpls L⟩,
    ⟨fun π => si2_to_ti2 π, fun I => t22_proves_cpls I⟩,
    fun hCollapse {ctx} I => ?_⟩
  have h1 := hCollapse I.isSigma1b_totalityBussForm.2.2.2 (t22_proves_cpls I)
  rcases ti2_sequent_witnessing_pls_i 0 h1 with ⟨P0, hP0⟩
  let P1 : OraclePLSInstance 0 ctx :=
    oplsMap (fstOPV1_i (.proj 0))
      (oplsPrecomp (Fin.cases (.zero ctx) (fun i => .proj i)) P0)
  refine ⟨oplsMap (.ofPV1 0 (decodeTotalityFn I)) P1, fun ρ s hopt => ?_⟩
  have hm := oplsMap_ofPV1_spec (decodeTotalityFn I) P1 ρ s
  have hm1 := oplsMap_spec (fstOPV1_i (.proj 0))
    (oplsPrecomp (Fin.cases (.zero ctx) (fun i => .proj i)) P0) ρ s
  have hp := oplsPrecomp_spec (Fin.cases (.zero ctx) (fun i => .proj i)) P0 ρ s
  have ha : (fun j => evalOPV1_i (lvl := 0) (Fin.cases (.zero ctx) (fun i => .proj i) j) ρ) =
      consEnv 0 ρ := by
    funext j; cases j using Fin.cases <;> rfl
  have hout := hP0 ρ 0 s rfl (by rw [← ha]; exact hp.1.mp (hm1.1.mp (hm.1.mp hopt)))
  simp only [witnessAnyK, Bool.or_false] at hout
  have hw_eq : evalOPV1_i P1.proj (consEnv s ρ) =
      fstNat (evalOPV1_i P0.proj (consEnv s (consEnv 0 ρ))) := by
    rw [hm1.2, hp.2, ha]
    simp only [evalOPV1_i_fst, evalOPV1_i, consEnv_zero]
  rw [hm.2, hw_eq]
  exact decodeTotalityFn_spec I ρ _ hout

end PNP.T22WitnessingCPLS
