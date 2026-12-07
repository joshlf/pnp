/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClassicalFregeCore
import PNP.BussFregePHPCountingCore

/-!
# Linear Combinators & Polynomial Gentzen `PK` Translation to `ClassicalFrege`

This module builds linear conjunction, disjunction, implication-chain, and classical
negation-peeling combinators over `ClassicalFrege` (`PNP.ClassicalFregeCore`), and compiles
Gentzen/PK `FregeDerivation`s (`PNP.BussFregePHP`) into `ClassicalFrege` with explicit
polynomial line-count and symbol-size bounds.

## Main Results

1. **Linear Conjunction / Disjunction / Negation-Peeling Combinators:**
   - `ipcImpChain`, `cfAndListElimMem`, `cfSubsetAndList`, `cfOrListIntroMem`, `cfSubsetOrList`,
     `cfOrListElim`, linear `cfAndListImpToImpChain`, `cfNegWrapExtract`, `cfNegTotElim`,
     `cfImpChainToOrNegList`, `cfImpNegToDisjNeg`, `cfSplitLem`, `cfCutComb`, `cfNegLComb`,
     `cfNegRComb`, `cfDistAndR`, `cfAndRCstep`.

2. **Polynomial Simulation of Gentzen/PK `FregeDerivation` (`BussFregePHP` → `ClassicalFrege`):**
   - Structural translation `ac0ToIPC` / `seqToIPC` compiling all `12` `AC0FregeStep` rules
     into `ClassicalFrege` (`fregeDerivation_to_classicalFrege`) with polynomial `lines` and
     `symbolSize` bounds.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.IntuitionisticFrege

open PNP.PigeonholeTreeResolution
open PNP.AC02FregeWRPBarrier
open PNP.ParisWilkieAC0FregeIndependence
open PNP.BussFregePHP

/-! ## Section 2: Typed Axiom Helpers, Linear List, & Rule Combinators -/

/-- Line count of `cfAxiom` is `1`. -/
@[simp] theorem cfAxiom_lines (Γ : List IPCForm) (a : ClassicalAxiom) :
    (cfAxiom Γ a).lines = 1 := rfl

/-- Line count of `cfHyp` is `1`. -/
@[simp] theorem cfHyp_lines {Γ : List IPCForm} {α : IPCForm} (h : α ∈ Γ) :
    (cfHyp h).lines = 1 := rfl

/-- `ClassicalFrege.weaken` preserves line count identically. -/
@[simp] theorem cfWeaken_lines {Γ Γ' : List IPCForm} (hsub : ∀ α ∈ Γ, α ∈ Γ')
    {goal : IPCForm} (p : ClassicalFrege Γ goal) :
    (p.weaken hsub).lines = p.lines := rfl

/-- `ClassicalFrege.castGoal` preserves line count identically. -/
@[simp] theorem cfCastGoal_lines {Γ : List IPCForm} {g₁ g₂ : IPCForm} (h : g₁ = g₂)
    (p : ClassicalFrege Γ g₁) :
    (p.castGoal h).lines = p.lines := by
  cases h
  rfl

/-- `ClassicalFrege.castGoal` preserves `cfMaxSizeBound`. -/
theorem cfCastGoal_maxSize {Γ : List IPCForm} {g₁ g₂ : IPCForm} (h : g₁ = g₂)
    {p : ClassicalFrege Γ g₁} {M : Nat} (hp : cfMaxSizeBound p M) :
    cfMaxSizeBound (p.castGoal h) M := by
  cases h
  exact hp

/-- Typed `K` axiom `α → β → α`. -/
def cfAxK (Γ : List IPCForm) (α β : IPCForm) : ClassicalFrege Γ (.imp α (.imp β α)) :=
  cfAxiom Γ (.ipc (.k α β))

/-- Line count of `cfAxK`. -/
@[simp] theorem cfAxK_lines (Γ : List IPCForm) (α β : IPCForm) : (cfAxK Γ α β).lines = 1 := rfl

/-- Size bound for `cfAxK`. -/
theorem cfAxK_maxSize (Γ : List IPCForm) (α β : IPCForm) {M : Nat}
    (h : 2 * α.size + β.size + 2 ≤ M) : cfMaxSizeBound (cfAxK Γ α β) M :=
  cfAxiom_maxSize _ _ (by simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega)

/-- Typed `S` axiom `(α → β → γ) → (α → β) → α → γ`. -/
def cfAxS (Γ : List IPCForm) (α β γ : IPCForm) :
    ClassicalFrege Γ (.imp (.imp α (.imp β γ)) (.imp (.imp α β) (.imp α γ))) :=
  cfAxiom Γ (.ipc (.s α β γ))

/-- Line count of `cfAxS`. -/
@[simp] theorem cfAxS_lines (Γ : List IPCForm) (α β γ : IPCForm) :
    (cfAxS Γ α β γ).lines = 1 := rfl

/-- Size bound for `cfAxS`. -/
theorem cfAxS_maxSize (Γ : List IPCForm) (α β γ : IPCForm) {M : Nat}
    (h : 3 * α.size + 2 * β.size + 2 * γ.size + 6 ≤ M) : cfMaxSizeBound (cfAxS Γ α β γ) M :=
  cfAxiom_maxSize _ _ (by simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega)

/-- Typed conjunction introduction axiom `α → β → α ∧ β`. -/
def cfAxConjI (Γ : List IPCForm) (α β : IPCForm) :
    ClassicalFrege Γ (.imp α (.imp β (.conj α β))) :=
  cfAxiom Γ (.ipc (.conjI α β))

/-- Line count of `cfAxConjI`. -/
@[simp] theorem cfAxConjI_lines (Γ : List IPCForm) (α β : IPCForm) :
    (cfAxConjI Γ α β).lines = 1 := rfl

/-- Size bound for `cfAxConjI`. -/
theorem cfAxConjI_maxSize (Γ : List IPCForm) (α β : IPCForm) {M : Nat}
    (h : 2 * α.size + 2 * β.size + 3 ≤ M) : cfMaxSizeBound (cfAxConjI Γ α β) M :=
  cfAxiom_maxSize _ _ (by simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega)

/-- Typed left conjunction elimination axiom `α ∧ β → α`. -/
def cfAxConjEL (Γ : List IPCForm) (α β : IPCForm) :
    ClassicalFrege Γ (.imp (.conj α β) α) :=
  cfAxiom Γ (.ipc (.conjEL α β))

/-- Line count of `cfAxConjEL`. -/
@[simp] theorem cfAxConjEL_lines (Γ : List IPCForm) (α β : IPCForm) :
    (cfAxConjEL Γ α β).lines = 1 := rfl

/-- Size bound for `cfAxConjEL`. -/
theorem cfAxConjEL_maxSize (Γ : List IPCForm) (α β : IPCForm) {M : Nat}
    (h : 2 * α.size + β.size + 2 ≤ M) : cfMaxSizeBound (cfAxConjEL Γ α β) M :=
  cfAxiom_maxSize _ _ (by simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega)

/-- Typed right conjunction elimination axiom `α ∧ β → β`. -/
def cfAxConjER (Γ : List IPCForm) (α β : IPCForm) :
    ClassicalFrege Γ (.imp (.conj α β) β) :=
  cfAxiom Γ (.ipc (.conjER α β))

/-- Line count of `cfAxConjER`. -/
@[simp] theorem cfAxConjER_lines (Γ : List IPCForm) (α β : IPCForm) :
    (cfAxConjER Γ α β).lines = 1 := rfl

/-- Size bound for `cfAxConjER`. -/
theorem cfAxConjER_maxSize (Γ : List IPCForm) (α β : IPCForm) {M : Nat}
    (h : α.size + 2 * β.size + 2 ≤ M) : cfMaxSizeBound (cfAxConjER Γ α β) M :=
  cfAxiom_maxSize _ _ (by simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega)

/-- Typed left disjunction introduction axiom `α → α ∨ β`. -/
def cfAxDisjIL (Γ : List IPCForm) (α β : IPCForm) :
    ClassicalFrege Γ (.imp α (.disj α β)) :=
  cfAxiom Γ (.ipc (.disjIL α β))

/-- Line count of `cfAxDisjIL`. -/
@[simp] theorem cfAxDisjIL_lines (Γ : List IPCForm) (α β : IPCForm) :
    (cfAxDisjIL Γ α β).lines = 1 := rfl

/-- Size bound for `cfAxDisjIL`. -/
theorem cfAxDisjIL_maxSize (Γ : List IPCForm) (α β : IPCForm) {M : Nat}
    (h : 2 * α.size + β.size + 2 ≤ M) : cfMaxSizeBound (cfAxDisjIL Γ α β) M :=
  cfAxiom_maxSize _ _ (by simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega)

/-- Typed right disjunction introduction axiom `β → α ∨ β`. -/
def cfAxDisjIR (Γ : List IPCForm) (α β : IPCForm) :
    ClassicalFrege Γ (.imp β (.disj α β)) :=
  cfAxiom Γ (.ipc (.disjIR α β))

/-- Line count of `cfAxDisjIR`. -/
@[simp] theorem cfAxDisjIR_lines (Γ : List IPCForm) (α β : IPCForm) :
    (cfAxDisjIR Γ α β).lines = 1 := rfl

/-- Size bound for `cfAxDisjIR`. -/
theorem cfAxDisjIR_maxSize (Γ : List IPCForm) (α β : IPCForm) {M : Nat}
    (h : α.size + 2 * β.size + 2 ≤ M) : cfMaxSizeBound (cfAxDisjIR Γ α β) M :=
  cfAxiom_maxSize _ _ (by simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega)

/-- Typed disjunction elimination axiom `(α → γ) → (β → γ) → (α ∨ β → γ)`. -/
def cfAxDisjE (Γ : List IPCForm) (α β γ : IPCForm) :
    ClassicalFrege Γ (.imp (.imp α γ) (.imp (.imp β γ) (.imp (.disj α β) γ))) :=
  cfAxiom Γ (.ipc (.disjE α β γ))

/-- Line count of `cfAxDisjE`. -/
@[simp] theorem cfAxDisjE_lines (Γ : List IPCForm) (α β γ : IPCForm) :
    (cfAxDisjE Γ α β γ).lines = 1 := rfl

/-- Size bound for `cfAxDisjE`. -/
theorem cfAxDisjE_maxSize (Γ : List IPCForm) (α β γ : IPCForm) {M : Nat}
    (h : 2 * α.size + 2 * β.size + 3 * γ.size + 6 ≤ M) : cfMaxSizeBound (cfAxDisjE Γ α β γ) M :=
  cfAxiom_maxSize _ _ (by simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega)

/-- Typed ex-falso-quodlibet axiom `⊥ → α`. -/
def cfAxEFQ (Γ : List IPCForm) (α : IPCForm) : ClassicalFrege Γ (.imp .bot α) :=
  cfAxiom Γ (.ipc (.efq α))

/-- Line count of `cfAxEFQ`. -/
@[simp] theorem cfAxEFQ_lines (Γ : List IPCForm) (α : IPCForm) : (cfAxEFQ Γ α).lines = 1 := rfl

/-- Size bound for `cfAxEFQ`. -/
theorem cfAxEFQ_maxSize (Γ : List IPCForm) (α : IPCForm) {M : Nat}
    (h : α.size + 2 ≤ M) : cfMaxSizeBound (cfAxEFQ Γ α) M :=
  cfAxiom_maxSize _ _ (by simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size]; omega)

/-- Typed excluded middle axiom `α ∨ (α → ⊥)`. -/
def cfAxLEM (Γ : List IPCForm) (α : IPCForm) : ClassicalFrege Γ (.disj α (.imp α .bot)) :=
  cfAxiom Γ (.lem α)

/-- Line count of `cfAxLEM`. -/
@[simp] theorem cfAxLEM_lines (Γ : List IPCForm) (α : IPCForm) : (cfAxLEM Γ α).lines = 1 := rfl

/-- Size bound for `cfAxLEM`. -/
theorem cfAxLEM_maxSize (Γ : List IPCForm) (α : IPCForm) {M : Nat}
    (h : 2 * α.size + 3 ≤ M) : cfMaxSizeBound (cfAxLEM Γ α) M :=
  cfAxiom_maxSize _ _ (by simp [ClassicalAxiom.formula, IPCForm.size]; omega)

/-- Nested implication chain `Δ[0] → Δ[1] → ... → γ` for `IPCForm`. -/
def ipcImpChain (Δ : List IPCForm) (γ : IPCForm) : IPCForm :=
  Δ.foldr IPCForm.imp γ

/-- Nil simplification for `ipcImpChain`. -/
@[simp] theorem ipcImpChain_nil (γ : IPCForm) : ipcImpChain [] γ = γ := rfl

/-- Cons simplification for `ipcImpChain`. -/
@[simp] theorem ipcImpChain_cons (a : IPCForm) (Δ : List IPCForm) (γ : IPCForm) :
    ipcImpChain (a :: Δ) γ = .imp a (ipcImpChain Δ γ) := rfl

/-- Append law for `ipcImpChain`. -/
theorem ipcImpChain_append (Δ₁ Δ₂ : List IPCForm) (γ : IPCForm) :
    ipcImpChain (Δ₁ ++ Δ₂) γ = ipcImpChain Δ₁ (ipcImpChain Δ₂ γ) := by
  induction Δ₁ with
  | nil => rfl
  | cons a ds ih => simp only [List.cons_append, ipcImpChain_cons, ih]

/-- Translating `impChain Δ γ` via `ImpForm.toIPCForm` yields `ipcImpChain`. -/
@[simp] theorem toIPCForm_impChain (Δ : List ImpForm) (γ : ImpForm) :
    (impChain Δ γ).toIPCForm = ipcImpChain (Δ.map ImpForm.toIPCForm) γ.toIPCForm := by
  induction Δ with
  | nil => rfl
  | cons a ds ih =>
      simp only [impChain_cons, ImpForm.toIPCForm, List.map_cons, ipcImpChain_cons, ih]

/-- Exact size formula for `ipcAndList`. -/
theorem ipcAndList_size_eq :
    ∀ xs : List IPCForm, (ipcAndList xs).size = (xs.map (fun x => x.size + 1)).sum + 3
  | [] => rfl
  | x :: xs => by
      simp only [ipcAndList, IPCForm.size, List.map_cons, List.sum_cons, ipcAndList_size_eq xs]
      omega

/-- Exact size formula for `ipcOrList`. -/
theorem ipcOrList_size_eq :
    ∀ xs : List IPCForm, (ipcOrList xs).size = (xs.map (fun x => x.size + 1)).sum + 1
  | [] => rfl
  | x :: xs => by
      simp only [ipcOrList, IPCForm.size, List.map_cons, List.sum_cons, ipcOrList_size_eq xs]
      omega

/-- Exact size formula for `ipcImpChain`. -/
theorem ipcImpChain_size_eq :
    ∀ (xs : List IPCForm) (γ : IPCForm),
      (ipcImpChain xs γ).size = (xs.map (fun x => x.size + 1)).sum + γ.size
  | [], _ => by simp [ipcImpChain]
  | x :: xs, γ => by
      simp only [ipcImpChain_cons, IPCForm.size, List.map_cons, List.sum_cons,
        ipcImpChain_size_eq xs γ]
      omega

/-- Every member of `xs` has size at most `(ipcAndList xs).size`. -/
theorem ipcAndList_mem_size_le :
    ∀ {xs : List IPCForm} {x : IPCForm}, x ∈ xs → x.size ≤ (ipcAndList xs).size
  | [], _, h => False.elim (List.not_mem_nil h)
  | y :: ys, x, h => by
      rcases List.mem_cons.mp h with rfl | hy
      · simp only [ipcAndList, IPCForm.size]; omega
      · have ih := ipcAndList_mem_size_le hy
        simp only [ipcAndList, IPCForm.size]
        omega

/-- Every member of `xs` has size at most `(ipcOrList xs).size`. -/
theorem ipcOrList_mem_size_le :
    ∀ {xs : List IPCForm} {x : IPCForm}, x ∈ xs → x.size ≤ (ipcOrList xs).size
  | [], _, h => False.elim (List.not_mem_nil h)
  | y :: ys, x, h => by
      rcases List.mem_cons.mp h with rfl | hy
      · simp only [ipcOrList, IPCForm.size]; omega
      · have ih := ipcOrList_mem_size_le hy
        simp only [ipcOrList, IPCForm.size]
        omega

/-- Positive syntactic size of any `IPCForm`. -/
theorem ipcForm_size_pos : ∀ φ : IPCForm, 1 ≤ φ.size
  | .var _ | .bot => by simp [IPCForm.size]
  | .imp a b | .conj a b | .disj a b => by
      have ha := ipcForm_size_pos a
      simp only [IPCForm.size]
      omega

private def cfCutCombOut (L φ R : IPCForm) :
    ClassicalFrege [.imp (.conj φ L) R, .imp L (.disj φ R)] (.imp L R) :=
  let h1F : IPCForm := .imp L (.disj φ R)
  let h2F : IPCForm := .imp (.conj φ L) R
  let f1 := cfMP (cfCurry [h2F, h1F] φ L R) (cfHyp (show h2F ∈ [h2F, h1F] by simp))
  let d := cfMP (cfMP (cfAxDisjE [h2F, h1F] φ R (.imp L R)) f1) (cfAxK [h2F, h1F] R L)
  let llR := cfSyll (cfHyp (show h1F ∈ [h2F, h1F] by simp)) d
  cfMP (cfMP (cfAxS [h2F, h1F] L L R) llR) (cfId [h2F, h1F] L)

private theorem cfCutCombOut_lines (L φ R : IPCForm) :
    (cfCutCombOut L φ R).lines ≤ 900 := by
  dsimp only [cfCutCombOut]
  have hc := cfCurry_lines [.imp (.conj φ L) R, .imp L (.disj φ R)] φ L R
  simp only [cfMP_lines, cfSyll_lines, cfAxDisjE_lines, cfAxK_lines, cfAxS_lines,
    cfHyp_lines, cfId_lines]
  omega

private theorem cfCutCombOut_maxSize (L φ R : IPCForm) :
    cfMaxSizeBound (cfCutCombOut L φ R) (400 * (L.size + φ.size + R.size + 4)) := by
  dsimp only [cfCutCombOut]
  let h1F : IPCForm := .imp L (.disj φ R)
  let h2F : IPCForm := .imp (.conj φ L) R
  let M₀ := 400 * (L.size + φ.size + R.size + 4)
  have hf1 : cfMaxSizeBound
      (cfMP (cfCurry [h2F, h1F] φ L R) (cfHyp (show h2F ∈ [h2F, h1F] by simp))) M₀ :=
    cfMP_maxSize (cfMaxSizeBound.mono (by omega) (cfCurry_maxSize [h2F, h1F] φ L R))
      (cfHyp_maxSize _ (by simp [h2F, IPCForm.size, M₀]; omega))
  have hd : cfMaxSizeBound
      (cfMP (cfMP (cfAxDisjE [h2F, h1F] φ R (.imp L R))
        (cfMP (cfCurry [h2F, h1F] φ L R) (cfHyp (show h2F ∈ [h2F, h1F] by simp))))
        (cfAxK [h2F, h1F] R L)) M₀ :=
    cfMP_maxSize (cfMP_maxSize (cfAxDisjE_maxSize _ _ _ _ (by simp [IPCForm.size, M₀]; omega)) hf1)
      (cfAxK_maxSize _ _ _ (by simp [IPCForm.size, M₀]; omega))
  have hll : cfMaxSizeBound
      (cfSyll (cfHyp (show h1F ∈ [h2F, h1F] by simp))
        (cfMP (cfMP (cfAxDisjE [h2F, h1F] φ R (.imp L R))
          (cfMP (cfCurry [h2F, h1F] φ L R) (cfHyp (show h2F ∈ [h2F, h1F] by simp))))
          (cfAxK [h2F, h1F] R L))) M₀ :=
    cfSyll_maxSize (cfHyp_maxSize _ (by simp [h1F, IPCForm.size, M₀]; omega)) hd
      (by simp [h1F, IPCForm.size, M₀]; omega)
  refine cfMP_maxSize (cfMP_maxSize (cfAxS_maxSize _ _ _ _ (by omega)) hll)
    (cfId_maxSize_le _ _ (by omega))

/-- Closed cut combinator `(L → (φ ∨ R)) → (((φ ∧ L) → R) → (L → R))`. -/
def cfCutComb (Γ : List IPCForm) (L φ R : IPCForm) :
    ClassicalFrege Γ (.imp (.imp L (.disj φ R)) (.imp (.imp (.conj φ L) R) (.imp L R))) :=
  ClassicalFrege.weaken (fun _ hc => False.elim (List.not_mem_nil hc))
    (cfDeduction (cfDeduction (cfCutCombOut L φ R)))

/-- Line-count bound for `cfCutComb`. -/
theorem cfCutComb_lines (Γ : List IPCForm) (L φ R : IPCForm) :
    (cfCutComb Γ L φ R).lines ≤ 23000 := by
  dsimp only [cfCutComb]
  rw [cfWeaken_lines]
  have h0 := cfCutCombOut_lines L φ R
  have d1 := cfDeduction_lines_le (cfCutCombOut L φ R)
  have d2 := cfDeduction_lines_le (cfDeduction (cfCutCombOut L φ R))
  omega

/-- Formula-size bound for `cfCutComb`. -/
theorem cfCutComb_maxSize (Γ : List IPCForm) (L φ R : IPCForm) :
    cfMaxSizeBound (cfCutComb Γ L φ R) (15000 * (L.size + φ.size + R.size + 4)) := by
  dsimp only [cfCutComb]
  have d1 := cfDeduction_maxSize_le (cfCutCombOut_maxSize L φ R)
    (N := 5 * ((IPCForm.imp (.conj φ L) R).size + 400 * (L.size + φ.size + R.size + 4) + 4))
    (by simp [IPCForm.size])
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le d1 ?_)
  simp only [IPCForm.size]
  omega

private def cfNegLCombOut (φ L R : IPCForm) :
    ClassicalFrege [.conj (.imp φ .bot) L, .imp L (.disj φ R)] R :=
  let npL : IPCForm := .conj (.imp φ .bot) L
  let hF : IPCForm := .imp L (.disj φ R)
  let np : ClassicalFrege [npL, hF] (.conj (.imp φ .bot) L) := cfHyp (by simp [npL])
  let nphi := cfMP (cfAxConjEL [npL, hF] (.imp φ .bot) L) np
  let l := cfMP (cfAxConjER [npL, hF] (.imp φ .bot) L) np
  let disj := cfMP (cfHyp (show hF ∈ [npL, hF] by simp)) l
  let phiR := cfSyll nphi (cfAxEFQ [npL, hF] R)
  cfMP (cfMP (cfMP (cfAxDisjE [npL, hF] φ R R) phiR) (cfId [npL, hF] R)) disj

private theorem cfNegLCombOut_lines (φ L R : IPCForm) :
    (cfNegLCombOut φ L R).lines ≤ 30 := by
  dsimp only [cfNegLCombOut]
  simp only [cfMP_lines, cfSyll_lines, cfAxConjEL_lines, cfAxConjER_lines,
    cfAxEFQ_lines, cfAxDisjE_lines, cfHyp_lines, cfId_lines]
  omega

private theorem cfNegLCombOut_maxSize (φ L R : IPCForm) :
    cfMaxSizeBound (cfNegLCombOut φ L R) (9 * (φ.size + L.size + R.size + 6)) := by
  dsimp only [cfNegLCombOut]
  let npL : IPCForm := .conj (.imp φ .bot) L
  let hF : IPCForm := .imp L (.disj φ R)
  let M₀ := 9 * (φ.size + L.size + R.size + 6)
  have h_np : cfMaxSizeBound (cfHyp (show npL ∈ [npL, hF] by simp) :
      ClassicalFrege [npL, hF] (.conj (.imp φ .bot) L)) M₀ :=
    cfHyp_maxSize _ (by simp [npL, IPCForm.size, M₀]; omega)
  have h_nphi : cfMaxSizeBound
      (cfMP (cfAxConjEL [npL, hF] (.imp φ .bot) L) (cfHyp (show npL ∈ [npL, hF] by simp))) M₀ :=
    cfMP_maxSize (cfAxConjEL_maxSize _ _ _ (by simp [IPCForm.size, M₀]; omega)) h_np
  have h_l : cfMaxSizeBound
      (cfMP (cfAxConjER [npL, hF] (.imp φ .bot) L) (cfHyp (show npL ∈ [npL, hF] by simp))) M₀ :=
    cfMP_maxSize (cfAxConjER_maxSize _ _ _ (by simp [IPCForm.size, M₀]; omega)) h_np
  have h_disj : cfMaxSizeBound
      (cfMP (cfHyp (show hF ∈ [npL, hF] by simp))
        (cfMP (cfAxConjER [npL, hF] (.imp φ .bot) L) (cfHyp (show npL ∈ [npL, hF] by simp)))) M₀ :=
    cfMP_maxSize (cfHyp_maxSize _ (by simp [hF, IPCForm.size, M₀]; omega)) h_l
  have h_phiR : cfMaxSizeBound
      (cfSyll (cfMP (cfAxConjEL [npL, hF] (.imp φ .bot) L) (cfHyp (show npL ∈ [npL, hF] by simp)))
        (cfAxEFQ [npL, hF] R)) M₀ :=
    cfSyll_maxSize h_nphi (cfAxEFQ_maxSize _ _ (by simp [M₀]; omega))
      (by simp [IPCForm.size, M₀]; omega)
  refine cfMP_maxSize (cfMP_maxSize (cfMP_maxSize
      (cfAxDisjE_maxSize _ _ _ _ (by omega)) h_phiR)
      (cfId_maxSize_le _ _ (by omega))) h_disj

/-- Closed left-negation sequent rule combinator `(L → (φ ∨ R)) → (((φ → ⊥) ∧ L) → R)`. -/
def cfNegLComb (Γ : List IPCForm) (φ L R : IPCForm) :
    ClassicalFrege Γ (.imp (.imp L (.disj φ R)) (.imp (.conj (.imp φ .bot) L) R)) :=
  ClassicalFrege.weaken (fun _ hc => False.elim (List.not_mem_nil hc))
    (cfDeduction (cfDeduction (cfNegLCombOut φ L R)))

/-- Line-count bound for `cfNegLComb`. -/
theorem cfNegLComb_lines (Γ : List IPCForm) (φ L R : IPCForm) :
    (cfNegLComb Γ φ L R).lines ≤ 800 := by
  dsimp only [cfNegLComb]
  rw [cfWeaken_lines]
  have h0 := cfNegLCombOut_lines φ L R
  have d1 := cfDeduction_lines_le (cfNegLCombOut φ L R)
  have d2 := cfDeduction_lines_le (cfDeduction (cfNegLCombOut φ L R))
  omega

/-- Formula-size bound for `cfNegLComb`. -/
theorem cfNegLComb_maxSize (Γ : List IPCForm) (φ L R : IPCForm) :
    cfMaxSizeBound (cfNegLComb Γ φ L R) (500 * (φ.size + L.size + R.size + 6)) := by
  dsimp only [cfNegLComb]
  have d1 := cfDeduction_maxSize_le (cfNegLCombOut_maxSize φ L R)
    (N := 5 * ((IPCForm.conj (.imp φ .bot) L).size + 9 * (φ.size + L.size + R.size + 6) + 4))
    (by simp [IPCForm.size])
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le d1 ?_)
  simp only [IPCForm.size]
  omega

private def cfNegRSub (φ L R : IPCForm) :
    ClassicalFrege [φ, L, .imp (.conj φ L) R] (.disj (.imp φ .bot) R) :=
  let hF : IPCForm := .imp (.conj φ L) R
  let Γ₃ : List IPCForm := [φ, L, hF]
  cfMP (cfAxDisjIR Γ₃ (.imp φ .bot) R)
    (cfMP (cfHyp (show hF ∈ Γ₃ by simp [Γ₃]))
      (cfMP (cfMP (cfAxConjI Γ₃ φ L) (cfHyp (show φ ∈ Γ₃ by simp [Γ₃])))
        (cfHyp (show L ∈ Γ₃ by simp [Γ₃]))))

private theorem cfNegRSub_lines (φ L R : IPCForm) : (cfNegRSub φ L R).lines = 9 := by
  dsimp only [cfNegRSub]
  simp only [cfMP_lines, cfAxDisjIR_lines, cfAxConjI_lines, cfHyp_lines]

private theorem cfNegRSub_maxSize (φ L R : IPCForm) :
    cfMaxSizeBound (cfNegRSub φ L R) (6 * (φ.size + L.size + R.size + 6)) := by
  dsimp only [cfNegRSub]
  let hF : IPCForm := .imp (.conj φ L) R
  refine cfMP_maxSize (cfAxDisjIR_maxSize _ _ _ (by simp [IPCForm.size]; omega))
    (cfMP_maxSize (cfHyp_maxSize _ (by simp [hF, IPCForm.size]; omega))
      (cfMP_maxSize (cfMP_maxSize (cfAxConjI_maxSize _ _ _ (by omega))
        (cfHyp_maxSize _ (by omega))) (cfHyp_maxSize _ (by omega))))

private def cfNegROut (φ L R : IPCForm) :
    ClassicalFrege [L, .imp (.conj φ L) R] (.disj (.imp φ .bot) R) :=
  let hF : IPCForm := .imp (.conj φ L) R
  cfMP (cfMP (cfMP (cfAxDisjE [L, hF] φ (.imp φ .bot) (.disj (.imp φ .bot) R))
    (cfDeduction (cfNegRSub φ L R))) (cfAxDisjIL [L, hF] (.imp φ .bot) R))
    (cfAxLEM [L, hF] φ)

/-- Closed right-negation classical sequent combinator `(((φ ∧ L) → R) → (L → ((φ → ⊥) ∨ R)))`. -/
def cfNegRComb (Γ : List IPCForm) (φ L R : IPCForm) :
    ClassicalFrege Γ (.imp (.imp (.conj φ L) R) (.imp L (.disj (.imp φ .bot) R))) :=
  ClassicalFrege.weaken (fun _ hc => False.elim (List.not_mem_nil hc))
    (cfDeduction (cfDeduction (cfNegROut φ L R)))

/-- Line-count bound for `cfNegRComb`. -/
theorem cfNegRComb_lines (Γ : List IPCForm) (φ L R : IPCForm) :
    (cfNegRComb Γ φ L R).lines ≤ 1500 := by
  dsimp only [cfNegRComb]
  rw [cfWeaken_lines]
  have hsub := cfNegRSub_lines φ L R
  have hp1 := cfDeduction_lines_le (cfNegRSub φ L R)
  have hout : (cfNegROut φ L R).lines ≤ 55 := by
    dsimp only [cfNegROut]
    simp only [cfMP_lines, cfAxDisjE_lines, cfAxDisjIL_lines, cfAxLEM_lines]
    omega
  have d1 := cfDeduction_lines_le (cfNegROut φ L R)
  have d2 := cfDeduction_lines_le (cfDeduction (cfNegROut φ L R))
  omega

/-- Formula-size bound for `cfNegRComb`. -/
theorem cfNegRComb_maxSize (Γ : List IPCForm) (φ L R : IPCForm) :
    cfMaxSizeBound (cfNegRComb Γ φ L R) (1500 * (φ.size + L.size + R.size + 6)) := by
  dsimp only [cfNegRComb]
  have hp1 := cfDeduction_maxSize_le (cfNegRSub_maxSize φ L R)
    (N := 5 * (φ.size + 6 * (φ.size + L.size + R.size + 6) + 4)) (by omega)
  have hout : cfMaxSizeBound (cfNegROut φ L R) (40 * (φ.size + L.size + R.size + 6)) := by
    dsimp only [cfNegROut]
    refine cfMP_maxSize (cfMP_maxSize (cfMP_maxSize
        (cfAxDisjE_maxSize _ _ _ _ (by simp [IPCForm.size]; omega))
        (cfMaxSizeBound.mono (by omega) hp1))
        (cfAxDisjIL_maxSize _ _ _ (by simp [IPCForm.size]; omega)))
      (cfAxLEM_maxSize _ _ (by omega))
  have d1 := cfDeduction_maxSize_le hout
    (N := 5 * (L.size + 40 * (φ.size + L.size + R.size + 6) + 4)) (by omega)
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le d1 ?_)
  simp only [IPCForm.size]
  omega

private def cfDistAndRSub1 (f R' D : IPCForm) :
    ClassicalFrege [R', f, .disj R' D] (.disj (.conj f R') D) :=
  let Γ₃ : List IPCForm := [R', f, .disj R' D]
  cfMP (cfAxDisjIL Γ₃ (.conj f R') D)
    (cfMP (cfMP (cfAxConjI Γ₃ f R') (cfHyp (show f ∈ Γ₃ by simp [Γ₃])))
      (cfHyp (show R' ∈ Γ₃ by simp [Γ₃])))

private theorem cfDistAndRSub1_maxSize (f R' D : IPCForm) :
    cfMaxSizeBound (cfDistAndRSub1 f R' D) (6 * (f.size + R'.size + D.size + 6)) := by
  dsimp only [cfDistAndRSub1]
  refine cfMP_maxSize (cfAxDisjIL_maxSize _ _ _ (by simp [IPCForm.size]; omega))
    (cfMP_maxSize (cfMP_maxSize (cfAxConjI_maxSize _ _ _ (by omega))
      (cfHyp_maxSize _ (by omega))) (cfHyp_maxSize _ (by omega)))

private def cfDistAndRStep1 (f R' D : IPCForm) :
    ClassicalFrege [f, .disj R' D] (.disj (.conj f R') D) :=
  let Γ₂ : List IPCForm := [f, .disj R' D]
  cfMP (cfMP (cfMP (cfAxDisjE Γ₂ R' D (.disj (.conj f R') D))
    (cfDeduction (cfDistAndRSub1 f R' D))) (cfAxDisjIR Γ₂ (.conj f R') D))
    (cfHyp (show .disj R' D ∈ Γ₂ by simp [Γ₂]))

private theorem cfDistAndRStep1_maxSize (f R' D : IPCForm) :
    cfMaxSizeBound (cfDistAndRStep1 f R' D) (40 * (f.size + R'.size + D.size + 6)) := by
  dsimp only [cfDistAndRStep1]
  have hd1 := cfDeduction_maxSize_le (cfDistAndRSub1_maxSize f R' D)
    (N := 5 * (R'.size + 6 * (f.size + R'.size + D.size + 6) + 4)) (by omega)
  refine cfMP_maxSize (cfMP_maxSize (cfMP_maxSize
      (cfAxDisjE_maxSize _ _ _ _ (by simp [IPCForm.size]; omega))
      (cfMaxSizeBound.mono (by omega) hd1))
      (cfAxDisjIR_maxSize _ _ _ (by simp [IPCForm.size]; omega)))
    (cfHyp_maxSize _ (by simp [IPCForm.size]; omega))

private def cfDistAndRStep2 (f R' D : IPCForm) :
    ClassicalFrege [.disj R' D] (.imp (.disj f D) (.disj (.conj f R') D)) :=
  cfMP (cfMP (cfAxDisjE [.disj R' D] f D (.disj (.conj f R') D))
    (cfDeduction (cfDistAndRStep1 f R' D))) (cfAxDisjIR [.disj R' D] (.conj f R') D)

/-- Distributivity `(R' ∨ D) → ((f ∨ D) → ((f ∧ R') ∨ D))`. -/
def cfDistAndR (Γ : List IPCForm) (f R' D : IPCForm) :
    ClassicalFrege Γ (.imp (.disj R' D) (.imp (.disj f D) (.disj (.conj f R') D))) :=
  ClassicalFrege.weaken (fun _ hc => False.elim (List.not_mem_nil hc))
    (cfDeduction (cfDistAndRStep2 f R' D))

/-- Line-count bound for `cfDistAndR`. -/
theorem cfDistAndR_lines (Γ : List IPCForm) (f R' D : IPCForm) :
    (cfDistAndR Γ f R' D).lines ≤ 1200 := by
  dsimp only [cfDistAndR]
  rw [cfWeaken_lines]
  have hsub1 : (cfDistAndRSub1 f R' D).lines = 7 := by
    dsimp only [cfDistAndRSub1]
    simp only [cfMP_lines, cfAxDisjIL_lines, cfAxConjI_lines, cfHyp_lines]
  have hd1 := cfDeduction_lines_le (cfDistAndRSub1 f R' D)
  have hs1 : (cfDistAndRStep1 f R' D).lines ≤ 45 := by
    dsimp only [cfDistAndRStep1]
    simp only [cfMP_lines, cfAxDisjE_lines, cfAxDisjIR_lines, cfHyp_lines]; omega
  have hd2 := cfDeduction_lines_le (cfDistAndRStep1 f R' D)
  have hs2 : (cfDistAndRStep2 f R' D).lines ≤ 235 := by
    dsimp only [cfDistAndRStep2]
    simp only [cfMP_lines, cfAxDisjE_lines, cfAxDisjIR_lines]; omega
  have hd3 := cfDeduction_lines_le (cfDistAndRStep2 f R' D)
  omega

/-- Formula-size bound for `cfDistAndR`. -/
theorem cfDistAndR_maxSize (Γ : List IPCForm) (f R' D : IPCForm) :
    cfMaxSizeBound (cfDistAndR Γ f R' D) (1500 * (f.size + R'.size + D.size + 6)) := by
  dsimp only [cfDistAndR]
  have hd2 := cfDeduction_maxSize_le (cfDistAndRStep1_maxSize f R' D)
    (N := 5 * (f.size + 40 * (f.size + R'.size + D.size + 6) + 4)) (by omega)
  have hs2 : cfMaxSizeBound (cfDistAndRStep2 f R' D)
      (250 * (f.size + R'.size + D.size + 6)) := by
    dsimp only [cfDistAndRStep2]
    refine cfMP_maxSize (cfMP_maxSize
        (cfAxDisjE_maxSize _ _ _ _ (by simp [IPCForm.size]; omega))
        (cfMaxSizeBound.mono (by omega) hd2))
      (cfAxDisjIR_maxSize _ _ _ (by simp [IPCForm.size]; omega))
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le hs2 ?_)
  simp only [IPCForm.size]
  omega

/-- Conjoin right-disjunctive derivations `p1 : L → (f ∨ D)` and `p2 : L → (R' ∨ D)` into
`L → ((f ∧ R') ∨ D)`. -/
def cfAndRCstep {Γ : List IPCForm} {L f R' D : IPCForm}
    (p1 : ClassicalFrege Γ (.imp L (.disj f D)))
    (p2 : ClassicalFrege Γ (.imp L (.disj R' D))) :
    ClassicalFrege Γ (.imp L (.disj (.conj f R') D)) :=
  let conjD := cfMP (cfUncurry Γ (.disj R' D) (.disj f D) (.disj (.conj f R') D))
    (cfDistAndR Γ f R' D)
  let pair := cfMP (cfMP (cfPairImp Γ L (.disj R' D) (.disj f D)) p2) p1
  cfSyll pair conjD

/-- Line-count bound for `cfAndRCstep`. -/
theorem cfAndRCstep_lines {Γ : List IPCForm} {L f R' D : IPCForm}
    (p1 : ClassicalFrege Γ (.imp L (.disj f D)))
    (p2 : ClassicalFrege Γ (.imp L (.disj R' D))) :
    (cfAndRCstep p1 p2).lines ≤ p1.lines + p2.lines + 2600 := by
  dsimp only [cfAndRCstep]
  have h1 := cfUncurry_lines Γ (.disj R' D) (.disj f D) (.disj (.conj f R') D)
  have h2 := cfDistAndR_lines Γ f R' D
  have h3 := cfPairImp_lines Γ L (.disj R' D) (.disj f D)
  rw [cfSyll_lines, cfMP_lines, cfMP_lines, cfMP_lines]
  omega

/-- Formula-size bound for `cfAndRCstep`. -/
theorem cfAndRCstep_maxSize {Γ : List IPCForm} {L f R' D : IPCForm}
    {p1 : ClassicalFrege Γ (.imp L (.disj f D))}
    {p2 : ClassicalFrege Γ (.imp L (.disj R' D))} {M : Nat}
    (h1 : cfMaxSizeBound p1 M) (h2 : cfMaxSizeBound p2 M)
    (hs : 1500 * (L.size + f.size + R'.size + D.size + 10) ≤ M) :
    cfMaxSizeBound (cfAndRCstep p1 p2) M := by
  dsimp only [cfAndRCstep]
  refine cfSyll_maxSize
    (cfMP_maxSize (cfMP_maxSize (cfMaxSizeBound.mono ?_ (cfPairImp_maxSize Γ L (.disj R' D) (.disj f D)))
      h2) h1)
    (cfMP_maxSize (cfMaxSizeBound.mono ?_
        (cfUncurry_maxSize Γ (.disj R' D) (.disj f D) (.disj (.conj f R') D)))
      (cfMaxSizeBound.mono ?_ (cfDistAndR_maxSize Γ f R' D))) ?_
  · simp [IPCForm.size]; omega
  · simp [IPCForm.size]; omega
  · omega
  · simp [IPCForm.size]; omega

private def cfNegImpLSub (A B : IPCForm) :
    ClassicalFrege [.imp A .bot, .imp (.imp A B) .bot] A :=
  let hF : IPCForm := .imp (.imp A B) .bot
  let aToB := cfSyll (cfHyp (show IPCForm.imp A .bot ∈ [.imp A .bot, hF] by simp))
    (cfAxEFQ [.imp A .bot, hF] B)
  cfMP (cfAxEFQ [.imp A .bot, hF] A) (cfMP (cfHyp (show hF ∈ [.imp A .bot, hF] by simp)) aToB)

private theorem cfNegImpLSub_maxSize (A B : IPCForm) :
    cfMaxSizeBound (cfNegImpLSub A B) (6 * (A.size + B.size + 4)) := by
  dsimp only [cfNegImpLSub]
  let hF : IPCForm := .imp (.imp A B) .bot
  have haToB : cfMaxSizeBound
      (cfSyll (cfHyp (show IPCForm.imp A .bot ∈ [.imp A .bot, hF] by simp))
        (cfAxEFQ [.imp A .bot, hF] B)) (6 * (A.size + B.size + 4)) :=
    cfSyll_maxSize (cfHyp_maxSize _ (by simp [IPCForm.size]; omega))
      (cfAxEFQ_maxSize _ _ (by omega)) (by simp [IPCForm.size]; omega)
  refine cfMP_maxSize (cfAxEFQ_maxSize _ _ (by omega))
    (cfMP_maxSize (cfHyp_maxSize _ (by simp [hF, IPCForm.size]; omega)) haToB)

private def cfNegImpLOut (A B : IPCForm) : ClassicalFrege [.imp (.imp A B) .bot] A :=
  let hF : IPCForm := .imp (.imp A B) .bot
  cfMP (cfMP (cfMP (cfAxDisjE [hF] A (.imp A .bot) A) (cfId [hF] A))
    (cfDeduction (cfNegImpLSub A B))) (cfAxLEM [hF] A)

/-- Classical double-negation implication inversion `((A → B) → ⊥) → A`. -/
def cfNegImpL (Γ : List IPCForm) (A B : IPCForm) :
    ClassicalFrege Γ (.imp (.imp (.imp A B) .bot) A) :=
  ClassicalFrege.weaken (fun _ hc => False.elim (List.not_mem_nil hc))
    (cfDeduction (cfNegImpLOut A B))

/-- Line-count bound for `cfNegImpL`. -/
theorem cfNegImpL_lines (Γ : List IPCForm) (A B : IPCForm) :
    (cfNegImpL Γ A B).lines ≤ 400 := by
  dsimp only [cfNegImpL]
  rw [cfWeaken_lines]
  have hsub : (cfNegImpLSub A B).lines = 11 := by
    dsimp only [cfNegImpLSub]
    simp only [cfMP_lines, cfSyll_lines, cfAxEFQ_lines, cfHyp_lines]
  have d1 := cfDeduction_lines_le (cfNegImpLSub A B)
  have hout : (cfNegImpLOut A B).lines ≤ 65 := by
    dsimp only [cfNegImpLOut]
    simp only [cfMP_lines, cfAxDisjE_lines, cfId_lines, cfAxLEM_lines]
    omega
  have d2 := cfDeduction_lines_le (cfNegImpLOut A B)
  omega

/-- Formula-size bound for `cfNegImpL`. -/
theorem cfNegImpL_maxSize (Γ : List IPCForm) (A B : IPCForm) :
    cfMaxSizeBound (cfNegImpL Γ A B) (500 * (A.size + B.size + 4)) := by
  dsimp only [cfNegImpL]
  have hd1 := cfDeduction_maxSize_le (cfNegImpLSub_maxSize A B)
    (N := 5 * ((IPCForm.imp A .bot).size + 6 * (A.size + B.size + 4) + 4)) (by omega)
  have hout : cfMaxSizeBound (cfNegImpLOut A B) (45 * (A.size + B.size + 4)) := by
    dsimp only [cfNegImpLOut]
    refine cfMP_maxSize (cfMP_maxSize (cfMP_maxSize
        (cfAxDisjE_maxSize _ _ _ _ (by simp [IPCForm.size]; omega))
        (cfId_maxSize_le _ _ (by omega)))
      (cfMaxSizeBound.mono (by simp [IPCForm.size]; omega) hd1))
      (cfAxLEM_maxSize _ _ (by omega))
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le hout ?_)
  simp only [IPCForm.size]
  omega

/-- Contrapositive extraction `((A → B) → ⊥) → (B → ⊥)`. -/
def cfNegImpR (Γ : List IPCForm) (A B : IPCForm) :
    ClassicalFrege Γ (.imp (.imp (.imp A B) .bot) (.imp B .bot)) :=
  let hF : IPCForm := .imp (.imp A B) .bot
  ClassicalFrege.weaken (fun _ hc => False.elim (List.not_mem_nil hc))
    (cfDeduction (cfSyll (cfAxK [hF] B A) (cfHyp (show hF ∈ [hF] by simp))))

/-- Line-count bound for `cfNegImpR`. -/
theorem cfNegImpR_lines (Γ : List IPCForm) (A B : IPCForm) :
    (cfNegImpR Γ A B).lines ≤ 40 := by
  dsimp only [cfNegImpR]
  rw [cfWeaken_lines]
  have hd := cfDeduction_lines_le (cfSyll (cfAxK [.imp (.imp A B) .bot] B A)
    (cfHyp (show IPCForm.imp (.imp A B) .bot ∈ [.imp (.imp A B) .bot] by simp)))
  simp only [cfSyll_lines, cfAxK_lines, cfHyp_lines] at hd
  omega

/-- Formula-size bound for `cfNegImpR`. -/
theorem cfNegImpR_maxSize (Γ : List IPCForm) (A B : IPCForm) :
    cfMaxSizeBound (cfNegImpR Γ A B) (50 * (A.size + B.size + 4)) := by
  dsimp only [cfNegImpR]
  let hF : IPCForm := .imp (.imp A B) .bot
  let M₀ := 6 * (A.size + B.size + 4)
  have h_in : cfMaxSizeBound
      (cfSyll (cfAxK [hF] B A) (cfHyp (show hF ∈ [hF] by simp))) M₀ :=
    cfSyll_maxSize (cfAxK_maxSize _ _ _ (by simp [M₀]; omega))
      (cfHyp_maxSize _ (by simp [hF, IPCForm.size, M₀]; omega))
      (by simp [IPCForm.size, M₀]; omega)
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le h_in ?_)
  simp only [hF, IPCForm.size, M₀]
  omega

/-- Classical split-pair extraction from `(P → U) → (P' → U) → U` and `U → ⊥` to `P ∨ P'`. -/
def cfSplitLem {Γ : List IPCForm} {P P' U : IPCForm}
    (pSplit : ClassicalFrege Γ (.imp (.imp P U) (.imp (.imp P' U) U)))
    (pNotU : ClassicalFrege Γ (.imp U .bot)) :
    ClassicalFrege Γ (.disj P P') :=
  let Γ' : List IPCForm := .imp P .bot :: Γ
  let pToU := cfSyll (cfHyp (show IPCForm.imp P .bot ∈ Γ' by simp [Γ'])) (cfAxEFQ Γ' U)
  let p'ToU := cfMP (pSplit.weaken (fun _ h => List.mem_cons_of_mem _ h)) pToU
  let nP' := cfSyll p'ToU (pNotU.weaken (fun _ h => List.mem_cons_of_mem _ h))
  let sub : ClassicalFrege Γ' (.disj P P') :=
    cfMP (cfAxDisjIR Γ' P P') (cfMP (cfNegImpL Γ' P' U) nP')
  cfMP (cfMP (cfMP (cfAxDisjE Γ P (.imp P .bot) (.disj P P'))
    (cfAxDisjIL Γ P P')) (cfDeduction sub)) (cfAxLEM Γ P)

/-- Line-count bound for `cfSplitLem`. -/
theorem cfSplitLem_lines {Γ : List IPCForm} {P P' U : IPCForm}
    (pSplit : ClassicalFrege Γ (.imp (.imp P U) (.imp (.imp P' U) U)))
    (pNotU : ClassicalFrege Γ (.imp U .bot)) :
    (cfSplitLem pSplit pNotU).lines ≤ 5 * (pSplit.lines + pNotU.lines) + 2150 := by
  dsimp only [cfSplitLem]
  have hnl := cfNegImpL_lines (.imp P .bot :: Γ) P' U
  have hd := cfDeduction_lines_le (cfMP (cfAxDisjIR (.imp P .bot :: Γ) P P')
    (cfMP (cfNegImpL (.imp P .bot :: Γ) P' U)
      (cfSyll (cfMP (pSplit.weaken (fun _ h => List.mem_cons_of_mem _ h))
          (cfSyll (cfHyp (show IPCForm.imp P .bot ∈ .imp P .bot :: Γ by simp))
            (cfAxEFQ (.imp P .bot :: Γ) U)))
        (pNotU.weaken (fun _ h => List.mem_cons_of_mem _ h)))))
  simp only [cfMP_lines, cfSyll_lines, cfWeaken_lines,
    cfAxDisjIR_lines, cfAxEFQ_lines, cfHyp_lines] at hd
  simp only [cfMP_lines, cfAxDisjE_lines, cfAxDisjIL_lines, cfAxLEM_lines]
  omega

/-- Formula-size bound for `cfSplitLem`. -/
theorem cfSplitLem_maxSize {Γ : List IPCForm} {P P' U : IPCForm}
    {pSplit : ClassicalFrege Γ (.imp (.imp P U) (.imp (.imp P' U) U))}
    {pNotU : ClassicalFrege Γ (.imp U .bot)} {M : Nat}
    (h1 : cfMaxSizeBound pSplit M) (h2 : cfMaxSizeBound pNotU M)
    (hs : 500 * (P.size + P'.size + U.size + 4) ≤ M) :
    cfMaxSizeBound (cfSplitLem pSplit pNotU) (5 * (P.size + M + 6)) := by
  dsimp only [cfSplitLem]
  let Γ' : List IPCForm := .imp P .bot :: Γ
  have hpToU : cfMaxSizeBound
      (cfSyll (cfHyp (show IPCForm.imp P .bot ∈ Γ' by simp [Γ'])) (cfAxEFQ Γ' U)) M :=
    cfSyll_maxSize (cfHyp_maxSize _ (by simp [IPCForm.size]; omega))
      (cfAxEFQ_maxSize _ _ (by omega)) (by simp [IPCForm.size]; omega)
  have hp'ToU : cfMaxSizeBound
      (cfMP (pSplit.weaken (fun _ h => List.mem_cons_of_mem _ h))
        (cfSyll (cfHyp (show IPCForm.imp P .bot ∈ Γ' by simp [Γ'])) (cfAxEFQ Γ' U))) M :=
    cfMP_maxSize (cfWeaken_maxSize _ h1) hpToU
  have hnP' : cfMaxSizeBound
      (cfSyll (cfMP (pSplit.weaken (fun _ h => List.mem_cons_of_mem _ h))
          (cfSyll (cfHyp (show IPCForm.imp P .bot ∈ Γ' by simp [Γ'])) (cfAxEFQ Γ' U)))
        (pNotU.weaken (fun _ h => List.mem_cons_of_mem _ h))) M :=
    cfSyll_maxSize hp'ToU (cfWeaken_maxSize _ h2) (by simp [IPCForm.size]; omega)
  have hsub : cfMaxSizeBound
      (cfMP (cfAxDisjIR Γ' P P') (cfMP (cfNegImpL Γ' P' U)
        (cfSyll (cfMP (pSplit.weaken (fun _ h => List.mem_cons_of_mem _ h))
            (cfSyll (cfHyp (show IPCForm.imp P .bot ∈ Γ' by simp [Γ'])) (cfAxEFQ Γ' U)))
          (pNotU.weaken (fun _ h => List.mem_cons_of_mem _ h))))) M :=
    cfMP_maxSize (cfAxDisjIR_maxSize _ _ _ (by omega))
      (cfMP_maxSize (cfMaxSizeBound.mono (by omega) (cfNegImpL_maxSize Γ' P' U)) hnP')
  have hd := cfDeduction_maxSize_le hsub
    (N := 5 * (P.size + M + 6)) (by simp [IPCForm.size]; omega)
  refine cfMP_maxSize (cfMP_maxSize (cfMP_maxSize
      (cfAxDisjE_maxSize _ _ _ _ (by simp [IPCForm.size]; omega))
      (cfAxDisjIL_maxSize _ _ _ (by omega))) hd)
    (cfAxLEM_maxSize _ _ (by omega))

private def cfNegTotSub (X v R D : IPCForm) :
    ClassicalFrege [.imp X .bot, .imp (.imp X v) R, .imp R D] (.disj X D) :=
  let Γ₃ : List IPCForm := [.imp X .bot, .imp (.imp X v) R, .imp R D]
  cfMP (cfAxDisjIR Γ₃ X D)
    (cfMP (cfHyp (show IPCForm.imp R D ∈ Γ₃ by simp [Γ₃]))
      (cfMP (cfHyp (show IPCForm.imp (.imp X v) R ∈ Γ₃ by simp [Γ₃]))
        (cfSyll (cfHyp (show IPCForm.imp X .bot ∈ Γ₃ by simp [Γ₃])) (cfAxEFQ Γ₃ v))))

private theorem cfNegTotSub_maxSize (X v R D : IPCForm) :
    cfMaxSizeBound (cfNegTotSub X v R D) (6 * (X.size + v.size + R.size + D.size + 6)) := by
  dsimp only [cfNegTotSub]
  let Γ₃ : List IPCForm := [.imp X .bot, .imp (.imp X v) R, .imp R D]
  refine cfMP_maxSize (cfAxDisjIR_maxSize _ _ _ (by omega))
    (cfMP_maxSize (cfHyp_maxSize _ (by simp [IPCForm.size]; omega))
      (cfMP_maxSize (cfHyp_maxSize _ (by simp [IPCForm.size]; omega))
        (cfSyll_maxSize (cfHyp_maxSize _ (by simp [IPCForm.size]; omega))
          (cfAxEFQ_maxSize _ _ (by omega)) (by simp [IPCForm.size]; omega))))

private def cfNegTotOut (X v R D : IPCForm) :
    ClassicalFrege [.imp (.imp X v) R, .imp R D] (.disj X D) :=
  let Γ₂ : List IPCForm := [.imp (.imp X v) R, .imp R D]
  cfMP (cfMP (cfMP (cfAxDisjE Γ₂ X (.imp X .bot) (.disj X D)) (cfAxDisjIL Γ₂ X D))
    (cfDeduction (cfNegTotSub X v R D))) (cfAxLEM Γ₂ X)

/-- Single step combinator `(R → D) → ((X → v) → R) → (X ∨ D)` for eliminating negated disjunction
chains. -/
def cfNegTotStep (Γ : List IPCForm) (X v R D : IPCForm) :
    ClassicalFrege Γ (.imp (.imp R D) (.imp (.imp (.imp X v) R) (.disj X D))) :=
  ClassicalFrege.weaken (fun _ hc => False.elim (List.not_mem_nil hc))
    (cfDeduction (cfDeduction (cfNegTotOut X v R D)))

/-- Line-count bound for `cfNegTotStep`. -/
theorem cfNegTotStep_lines (Γ : List IPCForm) (X v R D : IPCForm) :
    (cfNegTotStep Γ X v R D).lines ≤ 2250 := by
  dsimp only [cfNegTotStep]
  rw [cfWeaken_lines]
  have hsub : (cfNegTotSub X v R D).lines = 13 := by
    dsimp only [cfNegTotSub]
    simp only [cfMP_lines, cfSyll_lines, cfAxDisjIR_lines, cfAxEFQ_lines, cfHyp_lines]
  have hd1 := cfDeduction_lines_le (cfNegTotSub X v R D)
  have hout : (cfNegTotOut X v R D).lines ≤ 72 := by
    dsimp only [cfNegTotOut]
    simp only [cfMP_lines, cfAxDisjE_lines, cfAxDisjIL_lines, cfAxLEM_lines]
    omega
  have d1 := cfDeduction_lines_le (cfNegTotOut X v R D)
  have d2 := cfDeduction_lines_le (cfDeduction (cfNegTotOut X v R D))
  omega

/-- Formula-size bound for `cfNegTotStep`. -/
theorem cfNegTotStep_maxSize (Γ : List IPCForm) (X v R D : IPCForm) :
    cfMaxSizeBound (cfNegTotStep Γ X v R D) (2000 * (X.size + v.size + R.size + D.size + 6)) := by
  dsimp only [cfNegTotStep]
  have hd1 := cfDeduction_maxSize_le (cfNegTotSub_maxSize X v R D)
    (N := 5 * ((IPCForm.imp X .bot).size + 6 * (X.size + v.size + R.size + D.size + 6) + 4))
    (by simp [IPCForm.size])
  have hout : cfMaxSizeBound (cfNegTotOut X v R D)
      (45 * (X.size + v.size + R.size + D.size + 6)) := by
    dsimp only [cfNegTotOut]
    refine cfMP_maxSize (cfMP_maxSize (cfMP_maxSize
        (cfAxDisjE_maxSize _ _ _ _ (by simp [IPCForm.size]; omega))
        (cfAxDisjIL_maxSize _ _ _ (by omega)))
      (cfMaxSizeBound.mono (by simp [IPCForm.size]; omega) hd1))
      (cfAxLEM_maxSize _ _ (by omega))
  have d1 := cfDeduction_maxSize_le hout
    (N := 5 * ((IPCForm.imp (.imp X v) R).size +
      45 * (X.size + v.size + R.size + D.size + 6) + 4)) (by omega)
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le d1 ?_)
  simp only [IPCForm.size]
  omega

private def cfNegNotSub (A R D : IPCForm) :
    ClassicalFrege [A, .imp A R, .imp R D] (.disj (.imp A .bot) D) :=
  let Γ₃ : List IPCForm := [A, .imp A R, .imp R D]
  cfMP (cfAxDisjIR Γ₃ (.imp A .bot) D)
    (cfMP (cfHyp (show IPCForm.imp R D ∈ Γ₃ by simp [Γ₃]))
      (cfMP (cfHyp (show IPCForm.imp A R ∈ Γ₃ by simp [Γ₃]))
        (cfHyp (show A ∈ Γ₃ by simp [Γ₃]))))

private theorem cfNegNotSub_maxSize (A R D : IPCForm) :
    cfMaxSizeBound (cfNegNotSub A R D) (4 * (A.size + R.size + D.size + 6)) := by
  dsimp only [cfNegNotSub]
  refine cfMP_maxSize (cfAxDisjIR_maxSize _ _ _ (by simp [IPCForm.size]; omega))
    (cfMP_maxSize (cfHyp_maxSize _ (by simp [IPCForm.size]; omega))
      (cfMP_maxSize (cfHyp_maxSize _ (by simp [IPCForm.size]; omega))
        (cfHyp_maxSize _ (by omega))))

private def cfNegNotOut (A R D : IPCForm) :
    ClassicalFrege [.imp A R, .imp R D] (.disj (.imp A .bot) D) :=
  let Γ₂ : List IPCForm := [.imp A R, .imp R D]
  cfMP (cfMP (cfMP (cfAxDisjE Γ₂ A (.imp A .bot) (.disj (.imp A .bot) D))
    (cfDeduction (cfNegNotSub A R D))) (cfAxDisjIL Γ₂ (.imp A .bot) D)) (cfAxLEM Γ₂ A)

/-- Single step combinator `(R → D) → ((A → R) → ((A → ⊥) ∨ D))` for converting implication
chains into negated disjunctions. -/
def cfNegStepNot (Γ : List IPCForm) (A R D : IPCForm) :
    ClassicalFrege Γ (.imp (.imp R D) (.imp (.imp A R) (.disj (.imp A .bot) D))) :=
  ClassicalFrege.weaken (fun _ hc => False.elim (List.not_mem_nil hc))
    (cfDeduction (cfDeduction (cfNegNotOut A R D)))

/-- Line-count bound for `cfNegStepNot`. -/
theorem cfNegStepNot_lines (Γ : List IPCForm) (A R D : IPCForm) :
    (cfNegStepNot Γ A R D).lines ≤ 1200 := by
  dsimp only [cfNegStepNot]
  rw [cfWeaken_lines]
  have hsub : (cfNegNotSub A R D).lines = 7 := by
    dsimp only [cfNegNotSub]; simp only [cfMP_lines, cfAxDisjIR_lines, cfHyp_lines]
  have hd1 := cfDeduction_lines_le (cfNegNotSub A R D)
  have hout : (cfNegNotOut A R D).lines ≤ 42 := by
    dsimp only [cfNegNotOut]
    simp only [cfMP_lines, cfAxDisjE_lines, cfAxDisjIL_lines, cfAxLEM_lines]
    omega
  have d1 := cfDeduction_lines_le (cfNegNotOut A R D)
  have d2 := cfDeduction_lines_le (cfDeduction (cfNegNotOut A R D))
  omega

/-- Formula-size bound for `cfNegStepNot`. -/
theorem cfNegStepNot_maxSize (Γ : List IPCForm) (A R D : IPCForm) :
    cfMaxSizeBound (cfNegStepNot Γ A R D) (1200 * (A.size + R.size + D.size + 6)) := by
  dsimp only [cfNegStepNot]
  have hd1 := cfDeduction_maxSize_le (cfNegNotSub_maxSize A R D)
    (N := 5 * (A.size + 4 * (A.size + R.size + D.size + 6) + 4)) (by omega)
  have hout : cfMaxSizeBound (cfNegNotOut A R D) (30 * (A.size + R.size + D.size + 6)) := by
    dsimp only [cfNegNotOut]
    refine cfMP_maxSize (cfMP_maxSize (cfMP_maxSize
        (cfAxDisjE_maxSize _ _ _ _ (by simp [IPCForm.size]; omega))
        (cfMaxSizeBound.mono (by omega) hd1))
      (cfAxDisjIL_maxSize _ _ _ (by simp [IPCForm.size]; omega)))
      (cfAxLEM_maxSize _ _ (by omega))
  have d1 := cfDeduction_maxSize_le hout
    (N := 5 * ((IPCForm.imp A R).size + 30 * (A.size + R.size + D.size + 6) + 4)) (by omega)
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le d1 ?_)
  simp only [IPCForm.size]
  omega

/-- Extract a single member `x ∈ xs` from the list conjunction `ipcAndList xs`. -/
def cfAndListElimMem (Γ : List IPCForm) :
    (xs : List IPCForm) → {x : IPCForm} → x ∈ xs →
      { p : ClassicalFrege Γ (.imp (ipcAndList xs) x) //
        p.lines ≤ 6 * xs.length + 1 ∧
        cfMaxSizeBound p (8 * (ipcAndList xs).size + 8) }
  | [], _, hx => False.elim (List.not_mem_nil hx)
  | y :: ys, x, hx =>
      if hxy : x = y then
        let p0 := cfAxConjEL Γ y (ipcAndList ys)
        have hlen : p0.lines ≤ 6 * (y :: ys).length + 1 := by
          dsimp only [p0]; rw [cfAxConjEL_lines]; simp [List.length_cons]
        have hsz : cfMaxSizeBound p0 (8 * (ipcAndList (y :: ys)).size + 8) :=
          cfAxConjEL_maxSize _ _ _ (by simp [ipcAndList, IPCForm.size]; omega)
        let eqG : IPCForm.imp (.conj y (ipcAndList ys)) y = .imp (ipcAndList (y :: ys)) x :=
          congrArg (fun z => IPCForm.imp (ipcAndList (y :: ys)) z) hxy.symm
        ⟨p0.castGoal eqG, by rw [cfCastGoal_lines]; exact hlen, cfCastGoal_maxSize eqG hsz⟩
      else
        let hx' : x ∈ ys := (List.mem_cons.mp hx).elim (fun he => False.elim (hxy he)) id
        let ih := cfAndListElimMem Γ ys hx'
        let p0 := cfSyll (cfAxConjER Γ y (ipcAndList ys)) ih.1
        have hlen : p0.lines ≤ 6 * (y :: ys).length + 1 := by
          have h1 := ih.2.1
          dsimp only [p0]; rw [cfSyll_lines, cfAxConjER_lines]; simp [List.length_cons]; omega
        have hsz : cfMaxSizeBound p0 (8 * (ipcAndList (y :: ys)).size + 8) := by
          refine cfSyll_maxSize
            (cfAxConjER_maxSize _ _ _ (by simp [ipcAndList, IPCForm.size]; omega))
            (cfMaxSizeBound.mono (by simp [ipcAndList, IPCForm.size]) ih.2.2) ?_
          have hx_sz := ipcAndList_mem_size_le hx
          simp [ipcAndList, IPCForm.size] at hx_sz ⊢
          omega
        ⟨p0, hlen, hsz⟩

/-- Derive `ipcAndList ys → ipcAndList xs` whenever `∀ x ∈ xs, x ∈ ys`. -/
def cfSubsetAndList (Γ : List IPCForm) (ys : List IPCForm) :
    (xs : List IPCForm) → (∀ x ∈ xs, x ∈ ys) →
      { p : ClassicalFrege Γ (.imp (ipcAndList ys) (ipcAndList xs)) //
        p.lines ≤ xs.length * (6 * ys.length + 1130) + 7 ∧
        cfMaxSizeBound p (500 * ((ipcAndList ys).size + (ipcAndList xs).size + 4)) }
  | [], _ =>
      let p0 := cfImpConst (ipcAndList ys) (cfTop Γ)
      have hlen : p0.lines ≤ ([] : List IPCForm).length * (6 * ys.length + 1130) + 7 := by
        dsimp only [p0]; rw [cfImpConst_lines, cfTop_lines]; omega
      have hsz : cfMaxSizeBound p0
          (500 * ((ipcAndList ys).size + (ipcAndList []).size + 4)) :=
        cfImpConst_maxSize _ (cfTop_maxSize _ (by simp [ipcAndList, IPCForm.size]; omega))
          (by simp [ipcAndList, ipcTop_size, IPCForm.size]; omega)
      ⟨p0, hlen, hsz⟩
  | x :: xs, hsub =>
      let px := cfAndListElimMem Γ ys (hsub x List.mem_cons_self)
      let ih := cfSubsetAndList Γ ys xs (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
      let p0 := cfMP (cfMP (cfPairImp Γ (ipcAndList ys) x (ipcAndList xs)) px.1) ih.1
      have hlen : p0.lines ≤ (x :: xs).length * (6 * ys.length + 1130) + 7 := by
        have hp := cfPairImp_lines Γ (ipcAndList ys) x (ipcAndList xs)
        have h1 := px.2.1
        have h2 := ih.2.1
        dsimp only [p0]; rw [cfMP_lines, cfMP_lines, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      have hsz : cfMaxSizeBound p0
          (500 * ((ipcAndList ys).size + (ipcAndList (x :: xs)).size + 4)) :=
        cfMP_maxSize (cfMP_maxSize
          (cfMaxSizeBound.mono (by simp [ipcAndList, IPCForm.size]; omega)
            (cfPairImp_maxSize Γ (ipcAndList ys) x (ipcAndList xs)))
          (cfMaxSizeBound.mono (by simp [ipcAndList, IPCForm.size]; omega) px.2.2))
          (cfMaxSizeBound.mono (by simp [ipcAndList, IPCForm.size]) ih.2.2)
      ⟨p0, hlen, hsz⟩

/-- Inject a single member `x ∈ xs` into the list disjunction `ipcOrList xs`. -/
def cfOrListIntroMem (Γ : List IPCForm) :
    (xs : List IPCForm) → {x : IPCForm} → x ∈ xs →
      { p : ClassicalFrege Γ (.imp x (ipcOrList xs)) //
        p.lines ≤ 6 * xs.length + 1 ∧
        cfMaxSizeBound p (8 * (ipcOrList xs).size + 8) }
  | [], _, hx => False.elim (List.not_mem_nil hx)
  | y :: ys, x, hx =>
      if hxy : x = y then
        let p0 := cfAxDisjIL Γ y (ipcOrList ys)
        have hlen : p0.lines ≤ 6 * (y :: ys).length + 1 := by
          dsimp only [p0]; rw [cfAxDisjIL_lines]; simp [List.length_cons]
        have hsz : cfMaxSizeBound p0 (8 * (ipcOrList (y :: ys)).size + 8) :=
          cfAxDisjIL_maxSize _ _ _ (by simp [ipcOrList, IPCForm.size]; omega)
        let eqG : IPCForm.imp y (.disj y (ipcOrList ys)) = .imp x (ipcOrList (y :: ys)) :=
          congrArg (fun z => IPCForm.imp z (ipcOrList (y :: ys))) hxy.symm
        ⟨p0.castGoal eqG, by rw [cfCastGoal_lines]; exact hlen, cfCastGoal_maxSize eqG hsz⟩
      else
        let hx' : x ∈ ys := (List.mem_cons.mp hx).elim (fun he => False.elim (hxy he)) id
        let ih := cfOrListIntroMem Γ ys hx'
        let p0 := cfSyll ih.1 (cfAxDisjIR Γ y (ipcOrList ys))
        have hlen : p0.lines ≤ 6 * (y :: ys).length + 1 := by
          have h1 := ih.2.1
          dsimp only [p0]; rw [cfSyll_lines, cfAxDisjIR_lines]; simp [List.length_cons]; omega
        have hsz : cfMaxSizeBound p0 (8 * (ipcOrList (y :: ys)).size + 8) := by
          refine cfSyll_maxSize
            (cfMaxSizeBound.mono (by simp [ipcOrList, IPCForm.size]) ih.2.2)
            (cfAxDisjIR_maxSize _ _ _ (by simp [ipcOrList, IPCForm.size]; omega)) ?_
          have hx_sz := ipcOrList_mem_size_le hx
          simp [ipcOrList, IPCForm.size] at hx_sz ⊢
          omega
        ⟨p0, hlen, hsz⟩

/-- Derive `ipcOrList xs → ipcOrList ys` whenever `∀ x ∈ xs, x ∈ ys`. -/
def cfSubsetOrList (Γ : List IPCForm) :
    (xs ys : List IPCForm) → (∀ x ∈ xs, x ∈ ys) →
      { p : ClassicalFrege Γ (.imp (ipcOrList xs) (ipcOrList ys)) //
        p.lines ≤ xs.length * (6 * ys.length + 4) + 1 ∧
        cfMaxSizeBound p (8 * ((ipcOrList xs).size + (ipcOrList ys).size + 4)) }
  | [], ys, _ =>
      let p0 := cfAxEFQ Γ (ipcOrList ys)
      have hlen : p0.lines ≤ ([] : List IPCForm).length * (6 * ys.length + 4) + 1 := by
        dsimp only [p0]; rw [cfAxEFQ_lines]; simp
      have hsz : cfMaxSizeBound p0
          (8 * ((ipcOrList []).size + (ipcOrList ys).size + 4)) :=
        cfAxEFQ_maxSize _ _ (by simp [ipcOrList, IPCForm.size]; omega)
      ⟨p0, hlen, hsz⟩
  | x :: xs, ys, hsub =>
      let px := cfOrListIntroMem Γ ys (hsub x List.mem_cons_self)
      let ih := cfSubsetOrList Γ xs ys (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
      let p0 := cfMP (cfMP (cfAxDisjE Γ x (ipcOrList xs) (ipcOrList ys)) px.1) ih.1
      have hlen : p0.lines ≤ (x :: xs).length * (6 * ys.length + 4) + 1 := by
        have h1 := px.2.1
        have h2 := ih.2.1
        dsimp only [p0]
        rw [cfMP_lines, cfMP_lines, cfAxDisjE_lines, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      have hsz : cfMaxSizeBound p0
          (8 * ((ipcOrList (x :: xs)).size + (ipcOrList ys).size + 4)) :=
        cfMP_maxSize (cfMP_maxSize
          (cfAxDisjE_maxSize _ _ _ _ (by simp [ipcOrList, IPCForm.size]; omega))
          (cfMaxSizeBound.mono (by simp [ipcOrList, IPCForm.size]; omega) px.2.2))
          (cfMaxSizeBound.mono (by simp [ipcOrList, IPCForm.size]) ih.2.2)
      ⟨p0, hlen, hsz⟩

/-- Eliminate a disjunction list `ipcOrList xs` into a common conclusion `G`. -/
def cfOrListElim (Γ : List IPCForm) (G : IPCForm) (M : Nat)
    (hM : 8 * (G.size + 4) ≤ M) :
    (xs : List IPCForm) →
    (hxs : ∀ x ∈ xs, { p : ClassicalFrege Γ (.imp x G) // p.lines ≤ M ∧ cfMaxSizeBound p M }) →
    (hxs_sz : 8 * ((ipcOrList xs).size + G.size + 4) ≤ M) →
    { p : ClassicalFrege Γ (.imp (ipcOrList xs) G) //
      p.lines ≤ xs.length * (M + 3) + 1 ∧ cfMaxSizeBound p M }
  | [], _, _ =>
      let p0 := cfAxEFQ Γ G
      have hlen : p0.lines ≤ ([] : List IPCForm).length * (M + 3) + 1 := by
        dsimp only [p0]; rw [cfAxEFQ_lines]; simp
      have hsz : cfMaxSizeBound p0 M := cfAxEFQ_maxSize _ _ (by omega)
      ⟨p0, hlen, hsz⟩
  | x :: xs, hxs, hxs_sz =>
      let px := hxs x List.mem_cons_self
      let ih := cfOrListElim Γ G M hM xs (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
        (by simp [ipcOrList, IPCForm.size] at hxs_sz ⊢; omega)
      let p0 := cfMP (cfMP (cfAxDisjE Γ x (ipcOrList xs) G) px.1) ih.1
      have hlen : p0.lines ≤ (x :: xs).length * (M + 3) + 1 := by
        have h1 := px.2.1
        have h2 := ih.2.1
        dsimp only [p0]
        rw [cfMP_lines, cfMP_lines, cfAxDisjE_lines, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      have hsz : cfMaxSizeBound p0 M :=
        cfMP_maxSize (cfMP_maxSize (cfAxDisjE_maxSize _ _ _ _
          (by simp [ipcOrList, IPCForm.size] at hxs_sz ⊢; omega)) px.2.2) ih.2.2
      ⟨p0, hlen, hsz⟩

/-- Convert `(ipcAndList Hs) → G` into nested implications `ipcImpChain Hs G` linearly in
`Hs.length`. -/
def cfAndListImpToImpChain (Γ : List IPCForm) :
    (Hs : List IPCForm) → (G : IPCForm) →
      { p : ClassicalFrege Γ (.imp (.imp (ipcAndList Hs) G) (ipcImpChain Hs G)) //
        p.lines ≤ 890 * Hs.length + 40 ∧
        cfMaxSizeBound p (1000 * ((ipcAndList Hs).size + (ipcImpChain Hs G).size + G.size + 10)) }
  | [], G =>
      let p0 := cfEvalAtTop Γ G
      have hlen : p0.lines ≤ 890 * ([] : List IPCForm).length + 40 := by
        have h1 := cfEvalAtTop_lines Γ G
        dsimp only [p0]; simp only [List.length_nil]; omega
      have hsz : cfMaxSizeBound p0
          (1000 * ((ipcAndList []).size + (ipcImpChain [] G).size + G.size + 10)) :=
        cfMaxSizeBound.mono (by simp [ipcAndList, ipcImpChain, ipcTop_size]; omega)
          (cfEvalAtTop_maxSize Γ G)
      ⟨p0, hlen, hsz⟩
  | h :: Hs, G =>
      let ih := cfAndListImpToImpChain Γ Hs G
      let lifted := cfLiftImpL h ih.1
      let curry := cfCurry Γ h (ipcAndList Hs) G
      let p0 := cfSyll curry lifted
      have hlen : p0.lines ≤ 890 * (h :: Hs).length + 40 := by
        have hc := cfCurry_lines Γ h (ipcAndList Hs) G
        have hih := ih.2.1
        dsimp only [p0, lifted, curry]
        rw [cfSyll_lines, cfLiftImpL_lines, List.length_cons]
        omega
      have hsz : cfMaxSizeBound p0
          (1000 * ((ipcAndList (h :: Hs)).size + (ipcImpChain (h :: Hs) G).size + G.size + 10)) := by
        have ha : (ipcAndList Hs).size ≤ (ipcAndList (h :: Hs)).size := by
          simp [ipcAndList, IPCForm.size]
        have hsz : h.size ≤ (ipcAndList (h :: Hs)).size := by
          simp [ipcAndList, IPCForm.size]; omega
        have hch : (ipcImpChain Hs G).size ≤ (ipcImpChain (h :: Hs) G).size := by
          simp [ipcImpChain, IPCForm.size]
        have hlifted : cfMaxSizeBound lifted
            (1000 * ((ipcAndList (h :: Hs)).size + (ipcImpChain (h :: Hs) G).size + G.size + 10)) :=
          cfLiftImpL_maxSize h (cfMaxSizeBound.mono (by omega) ih.2.2)
            (by simp only [IPCForm.size]; omega)
        refine cfSyll_maxSize
          (cfMaxSizeBound.mono (by omega) (cfCurry_maxSize Γ h (ipcAndList Hs) G)) hlifted ?_
        simp only [ipcAndList, ipcImpChain, IPCForm.size] at ha hsz hch ⊢
        omega
      ⟨p0, hlen, hsz⟩

/-- Extract `v → ⊥` and every antecedent `h ∈ Δ` from `(ipcImpChain Δ v) → ⊥`. -/
def cfNegWrapExtract {Γ : List IPCForm} (v : IPCForm) :
    (Δ : List IPCForm) →
    (pNeg : ClassicalFrege Γ (.imp (ipcImpChain Δ v) .bot)) →
    (M : Nat) → (hM : cfMaxSizeBound pNeg M) →
    (hΔ : 500 * ((ipcImpChain Δ v).size + 4) ≤ M) →
      { pv : ClassicalFrege Γ (.imp v .bot) //
        pv.lines ≤ pNeg.lines + 42 * Δ.length ∧ cfMaxSizeBound pv M } ×
      (∀ h ∈ Δ, { ph : ClassicalFrege Γ h //
        ph.lines ≤ pNeg.lines + 42 * Δ.length + 402 ∧ cfMaxSizeBound ph M })
  | [], pNeg, _, hM, _ =>
      (⟨pNeg, by simp, hM⟩, fun _ h => False.elim (List.not_mem_nil h))
  | a :: Δ', pNeg, M, hM, hΔ =>
      let eqN : IPCForm.imp (ipcImpChain (a :: Δ') v) .bot =
          .imp (.imp a (ipcImpChain Δ' v)) .bot :=
        congrArg (fun z => IPCForm.imp z .bot) (ipcImpChain_cons a Δ' v)
      let pNeg' := pNeg.castGoal eqN
      let pa := cfMP (cfNegImpL Γ a (ipcImpChain Δ' v)) pNeg'
      let pRest := cfMP (cfNegImpR Γ a (ipcImpChain Δ' v)) pNeg'
      have hRest_sz : cfMaxSizeBound pRest M :=
        cfMP_maxSize (cfMaxSizeBound.mono (by
          simp only [ipcImpChain_cons, IPCForm.size] at hΔ ⊢; omega)
          (cfNegImpR_maxSize Γ a (ipcImpChain Δ' v))) (cfCastGoal_maxSize eqN hM)
      have ha_sz : cfMaxSizeBound pa M :=
        cfMP_maxSize (cfMaxSizeBound.mono (by
          simp only [ipcImpChain_cons, IPCForm.size] at hΔ ⊢; omega)
          (cfNegImpL_maxSize Γ a (ipcImpChain Δ' v))) (cfCastGoal_maxSize eqN hM)
      have hpr_len : pRest.lines ≤ pNeg.lines + 41 := by
        have hnr := cfNegImpR_lines Γ a (ipcImpChain Δ' v)
        dsimp only [pRest, pNeg']; rw [cfMP_lines, cfCastGoal_lines]; omega
      have hpa_len : pa.lines ≤ pNeg.lines + 401 := by
        have hnl := cfNegImpL_lines Γ a (ipcImpChain Δ' v)
        dsimp only [pa, pNeg']; rw [cfMP_lines, cfCastGoal_lines]; omega
      let ih := cfNegWrapExtract v Δ' pRest M hRest_sz
        (by simp only [ipcImpChain_cons, IPCForm.size] at hΔ ⊢; omega)
      (⟨ih.1.1, by
          have h1 := ih.1.2.1
          simp only [List.length_cons]
          omega,
        ih.1.2.2⟩,
       fun h hh =>
         if heq : h = a then
           ⟨pa.castGoal heq.symm, by rw [cfCastGoal_lines]; omega, cfCastGoal_maxSize heq.symm ha_sz⟩
         else
           let hh' : h ∈ Δ' := (List.mem_cons.mp hh).elim (fun h' => False.elim (heq h')) id
           let ph := ih.2 h hh'
           ⟨ph.1, by
               have h1 := ph.2.1
               simp only [List.length_cons]
               omega,
             ph.2.2⟩)

/-- Turn `v → ⊥` into `(ipcImpChain (Δ.map (· → v)) v) → ipcOrList Δ`. -/
def cfNegTotElim {Γ : List IPCForm} (v : IPCForm)
    (pv : ClassicalFrege Γ (.imp v .bot)) (M : Nat) (hM : cfMaxSizeBound pv M) :
    (Δ : List IPCForm) →
    (hΔ : 2000 * ((ipcImpChain (Δ.map (fun l => .imp l v)) v).size + (ipcOrList Δ).size +
      v.size + 6) ≤ M) →
      { p : ClassicalFrege Γ (.imp (ipcImpChain (Δ.map (fun l => .imp l v)) v) (ipcOrList Δ)) //
        p.lines ≤ pv.lines + 2255 * Δ.length ∧ cfMaxSizeBound p M }
  | [], _ => ⟨pv, Nat.le_refl _, hM⟩
  | l :: Δ', hΔ =>
      let ih := cfNegTotElim v pv M hM Δ' (by
        simp only [List.map_cons, ipcImpChain_cons, ipcOrList, IPCForm.size] at hΔ ⊢
        omega)
      let p0 := cfMP (cfNegTotStep Γ l v (ipcImpChain (Δ'.map (fun x => .imp x v)) v)
        (ipcOrList Δ')) ih.1
      have hlen : p0.lines ≤ pv.lines + 2255 * (l :: Δ').length := by
        have hs := cfNegTotStep_lines Γ l v (ipcImpChain (Δ'.map (fun x => .imp x v)) v)
          (ipcOrList Δ')
        have hih := ih.2.1
        dsimp only [p0]; rw [cfMP_lines, List.length_cons]; omega
      have hsz : cfMaxSizeBound p0 M :=
        cfMP_maxSize (cfMaxSizeBound.mono (by
          simp only [List.map_cons, ipcImpChain_cons, ipcOrList, IPCForm.size] at hΔ ⊢; omega)
          (cfNegTotStep_maxSize Γ l v (ipcImpChain (Δ'.map (fun x => .imp x v)) v)
            (ipcOrList Δ'))) ih.2.2
      ⟨p0, hlen, hsz⟩

/-- Turn `v → ⊥` into `(ipcImpChain xs v) → ipcOrList (xs.map (· → ⊥))`. -/
def cfImpChainToOrNegList {Γ : List IPCForm} (v : IPCForm)
    (pv : ClassicalFrege Γ (.imp v .bot)) (M : Nat) (hM : cfMaxSizeBound pv M) :
    (xs : List IPCForm) →
    (hxs : 1200 * ((ipcImpChain xs v).size + (ipcOrList (xs.map (fun a => .imp a .bot))).size +
      v.size + 6) ≤ M) →
      { p : ClassicalFrege Γ (.imp (ipcImpChain xs v)
          (ipcOrList (xs.map (fun a => .imp a .bot)))) //
        p.lines ≤ pv.lines + 1205 * xs.length ∧ cfMaxSizeBound p M }
  | [], _ => ⟨pv, Nat.le_refl _, hM⟩
  | x :: xs', hxs =>
      let ih := cfImpChainToOrNegList v pv M hM xs' (by
        simp only [List.map_cons, ipcImpChain_cons, ipcOrList, IPCForm.size] at hxs ⊢
        omega)
      let p0 := cfMP (cfNegStepNot Γ x (ipcImpChain xs' v)
        (ipcOrList (xs'.map (fun a => .imp a .bot)))) ih.1
      have hlen : p0.lines ≤ pv.lines + 1205 * (x :: xs').length := by
        have hs := cfNegStepNot_lines Γ x (ipcImpChain xs' v)
          (ipcOrList (xs'.map (fun a => .imp a .bot)))
        have hih := ih.2.1
        dsimp only [p0]; rw [cfMP_lines, List.length_cons]; omega
      have hsz : cfMaxSizeBound p0 M :=
        cfMP_maxSize (cfMaxSizeBound.mono (by
          simp only [List.map_cons, ipcImpChain_cons, ipcOrList, IPCForm.size] at hxs ⊢; omega)
          (cfNegStepNot_maxSize Γ x (ipcImpChain xs' v)
            (ipcOrList (xs'.map (fun a => .imp a .bot))))) ih.2.2
      ⟨p0, hlen, hsz⟩

private def cfImpNegDisjSub (X Y : IPCForm) :
    ClassicalFrege [X, .imp X (.imp Y .bot)] (.disj (.imp X .bot) (.disj (.imp Y .bot) .bot)) :=
  let Γ₃ : List IPCForm := [X, .imp X (.imp Y .bot)]
  let yNot := cfMP (cfHyp (show IPCForm.imp X (.imp Y .bot) ∈ Γ₃ by simp [Γ₃]))
    (cfHyp (show X ∈ Γ₃ by simp [Γ₃]))
  cfMP (cfAxDisjIR Γ₃ (.imp X .bot) (.disj (.imp Y .bot) .bot))
    (cfMP (cfAxDisjIL Γ₃ (.imp Y .bot) .bot) yNot)

private theorem cfImpNegDisjSub_maxSize (X Y : IPCForm) :
    cfMaxSizeBound (cfImpNegDisjSub X Y) (4 * (X.size + Y.size + 6)) := by
  dsimp only [cfImpNegDisjSub]
  refine cfMP_maxSize (cfAxDisjIR_maxSize _ _ _ (by simp [IPCForm.size]; omega))
    (cfMP_maxSize (cfAxDisjIL_maxSize _ _ _ (by simp [IPCForm.size]; omega))
      (cfMP_maxSize (cfHyp_maxSize _ (by simp [IPCForm.size]; omega))
        (cfHyp_maxSize _ (by omega))))

private def cfImpNegDisjOut (X Y : IPCForm) :
    ClassicalFrege [.imp X (.imp Y .bot)] (.disj (.imp X .bot) (.disj (.imp Y .bot) .bot)) :=
  let Γ₁ : List IPCForm := [.imp X (.imp Y .bot)]
  cfMP (cfMP (cfMP (cfAxDisjE Γ₁ X (.imp X .bot)
      (.disj (.imp X .bot) (.disj (.imp Y .bot) .bot)))
    (cfDeduction (cfImpNegDisjSub X Y)))
    (cfAxDisjIL Γ₁ (.imp X .bot) (.disj (.imp Y .bot) .bot))) (cfAxLEM Γ₁ X)

/-- Turn `X → (Y → ⊥)` into `(X → ⊥) ∨ ((Y → ⊥) ∨ ⊥)`. -/
def cfImpNegToDisjNeg (Γ : List IPCForm) (X Y : IPCForm) :
    ClassicalFrege Γ (.imp (.imp X (.imp Y .bot)) (.disj (.imp X .bot) (.disj (.imp Y .bot) .bot))) :=
  ClassicalFrege.weaken (fun _ hc => False.elim (List.not_mem_nil hc))
    (cfDeduction (cfImpNegDisjOut X Y))

/-- Line-count bound for `cfImpNegToDisjNeg`. -/
theorem cfImpNegToDisjNeg_lines (Γ : List IPCForm) (X Y : IPCForm) :
    (cfImpNegToDisjNeg Γ X Y).lines ≤ 250 := by
  dsimp only [cfImpNegToDisjNeg]
  rw [cfWeaken_lines]
  have hb : (cfImpNegDisjSub X Y).lines = 7 := by
    dsimp only [cfImpNegDisjSub]
    simp only [cfMP_lines, cfAxDisjIR_lines, cfAxDisjIL_lines, cfHyp_lines]
  have hd1 := cfDeduction_lines_le (cfImpNegDisjSub X Y)
  have hout : (cfImpNegDisjOut X Y).lines ≤ 42 := by
    dsimp only [cfImpNegDisjOut]
    simp only [cfMP_lines, cfAxDisjE_lines, cfAxDisjIL_lines, cfAxLEM_lines]
    omega
  have hd2 := cfDeduction_lines_le (cfImpNegDisjOut X Y)
  omega

/-- Formula-size bound for `cfImpNegToDisjNeg`. -/
theorem cfImpNegToDisjNeg_maxSize (Γ : List IPCForm) (X Y : IPCForm) :
    cfMaxSizeBound (cfImpNegToDisjNeg Γ X Y) (250 * (X.size + Y.size + 6)) := by
  dsimp only [cfImpNegToDisjNeg]
  have hd1 := cfDeduction_maxSize_le (cfImpNegDisjSub_maxSize X Y)
    (N := 5 * (X.size + 4 * (X.size + Y.size + 6) + 4)) (by omega)
  have hout : cfMaxSizeBound (cfImpNegDisjOut X Y) (35 * (X.size + Y.size + 6)) := by
    dsimp only [cfImpNegDisjOut]
    refine cfMP_maxSize (cfMP_maxSize (cfMP_maxSize
        (cfAxDisjE_maxSize _ _ _ _ (by simp [IPCForm.size]; omega))
        (cfMaxSizeBound.mono (by omega) hd1))
      (cfAxDisjIL_maxSize _ _ _ (by simp [IPCForm.size]; omega)))
      (cfAxLEM_maxSize _ _ (by omega))
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le hout ?_)
  simp only [IPCForm.size]
  omega

/-- Precompose on the left with a proven implication `pAB : Γ ⊢ A → B` to produce `(B → C) → (A → C)`
without invoking `cfDeduction`. -/
def cfPrecomposeLeft {Γ : List IPCForm} {A B : IPCForm} (C : IPCForm)
    (pAB : ClassicalFrege Γ (.imp A B)) :
    ClassicalFrege Γ (.imp (.imp B C) (.imp A C)) :=
  let step1 := cfSyll (cfAxK Γ (.imp B C) A) (cfAxS Γ A B C)
  let step2 := cfImpConst (.imp B C) pAB
  cfMP (cfMP (cfAxS Γ (.imp B C) (.imp A B) (.imp A C)) step1) step2

/-- Exact line-count law for `cfPrecomposeLeft`. -/
theorem cfPrecomposeLeft_lines {Γ : List IPCForm} {A B : IPCForm} (C : IPCForm)
    (pAB : ClassicalFrege Γ (.imp A B)) :
    (cfPrecomposeLeft C pAB).lines = pAB.lines + 12 := by
  dsimp only [cfPrecomposeLeft]
  simp only [cfMP_lines, cfImpConst_lines, cfSyll_lines, cfAxS_lines, cfAxK_lines]
  omega

/-- Formula-size bound for `cfPrecomposeLeft`. -/
theorem cfPrecomposeLeft_maxSize {Γ : List IPCForm} {A B : IPCForm} (C : IPCForm)
    {pAB : ClassicalFrege Γ (.imp A B)} {M : Nat} (hAB : cfMaxSizeBound pAB M)
    (h : 20 * (A.size + B.size + C.size + 4) ≤ M) :
    cfMaxSizeBound (cfPrecomposeLeft C pAB) M := by
  dsimp only [cfPrecomposeLeft]
  have hs1 : cfMaxSizeBound (cfSyll (cfAxK Γ (.imp B C) A) (cfAxS Γ A B C)) M :=
    cfSyll_maxSize (cfAxK_maxSize _ _ _ (by simp [IPCForm.size]; omega))
      (cfAxS_maxSize _ _ _ _ (by omega)) (by simp [IPCForm.size]; omega)
  have hs2 : cfMaxSizeBound (cfImpConst (.imp B C) pAB) M :=
    cfImpConst_maxSize _ hAB (by simp [IPCForm.size]; omega)
  exact cfMP_maxSize (cfMP_maxSize (cfAxS_maxSize _ _ _ _ (by simp [IPCForm.size]; omega)) hs1) hs2

/-! ## Section 3: Polynomial Simulation of `FregeDerivation` inside `ClassicalFrege` -/

/-- Translate an `AC02Formula n` (XOR-free on `AC⁰` proofs) into an `IPCForm` using atom mapping `τ`. -/
def ac0ToIPC {n : Nat} (τ : Fin n → IPCForm) : AC02Formula n → IPCForm
  | .var v => τ v
  | .const true => ipcTop
  | .const false => .bot
  | .neg φ => .imp (ac0ToIPC τ φ) .bot
  | .andList fs => ipcAndList (fs.map (ac0ToIPC τ))
  | .orList fs => ipcOrList (fs.map (ac0ToIPC τ))
  | .xorList _ => .bot

/-- Variable simplification for `ac0ToIPC`. -/
@[simp] theorem ac0ToIPC_var {n : Nat} (τ : Fin n → IPCForm) (v : Fin n) :
    ac0ToIPC τ (.var v) = τ v := by rw [ac0ToIPC]

/-- Constant simplification for `ac0ToIPC`. -/
@[simp] theorem ac0ToIPC_const {n : Nat} (τ : Fin n → IPCForm) (b : Bool) :
    ac0ToIPC τ (.const b) = if b then ipcTop else .bot := by
  cases b <;> simp [ac0ToIPC]

/-- Negation simplification for `ac0ToIPC`. -/
@[simp] theorem ac0ToIPC_neg {n : Nat} (τ : Fin n → IPCForm) (φ : AC02Formula n) :
    ac0ToIPC τ (.neg φ) = .imp (ac0ToIPC τ φ) .bot := by rw [ac0ToIPC]

/-- Conjunction-list simplification for `ac0ToIPC`. -/
@[simp] theorem ac0ToIPC_andList {n : Nat} (τ : Fin n → IPCForm) (fs : List (AC02Formula n)) :
    ac0ToIPC τ (.andList fs) = ipcAndList (fs.map (ac0ToIPC τ)) := by rw [ac0ToIPC]

/-- Disjunction-list simplification for `ac0ToIPC`. -/
@[simp] theorem ac0ToIPC_orList {n : Nat} (τ : Fin n → IPCForm) (fs : List (AC02Formula n)) :
    ac0ToIPC τ (.orList fs) = ipcOrList (fs.map (ac0ToIPC τ)) := by rw [ac0ToIPC]

/-- Translate a two-sided sequent `S : AC0Sequent n` into `(⋀ S.lhs) → (⋁ S.rhs)`. -/
def seqToIPC {n : Nat} (τ : Fin n → IPCForm) (S : AC0Sequent n) : IPCForm :=
  .imp (ipcAndList (S.lhs.map (ac0ToIPC τ))) (ipcOrList (S.rhs.map (ac0ToIPC τ)))

/-- Empty-list simplification for `AC02Formula.size.sumSize`. -/
@[simp] theorem ac0_sumSize_nil {n : Nat} :
    AC02Formula.size.sumSize ([] : List (AC02Formula n)) = 0 := rfl

/-- Cons simplification for `AC02Formula.size.sumSize`. -/
@[simp] theorem ac0_sumSize_cons {n : Nat} (f : AC02Formula n) (fs : List (AC02Formula n)) :
    AC02Formula.size.sumSize (f :: fs) = f.size + AC02Formula.size.sumSize fs := rfl

/-- Every `AC02Formula n` has positive syntactic size (`1 ≤ φ.size`). -/
theorem ac0Formula_size_pos {n : Nat} (φ : AC02Formula n) : 1 ≤ φ.size := by
  cases φ <;> simp [AC02Formula.size]

/-- Every member of `fs : List (AC02Formula n)` has size at most `sumSize fs`. -/
theorem ac0_mem_size_le_sumSize {n : Nat} {f : AC02Formula n} :
    ∀ {fs : List (AC02Formula n)}, f ∈ fs → f.size ≤ AC02Formula.size.sumSize fs
  | [], h => False.elim (List.not_mem_nil h)
  | g :: gs, h => by
      rcases List.mem_cons.mp h with rfl | hgs
      · simp only [AC02Formula.size.sumSize]; omega
      · have ih := ac0_mem_size_le_sumSize hgs
        simp only [AC02Formula.size.sumSize]
        omega

/-- Every list of `AC02Formula n` has length at most `sumSize fs`. -/
theorem ac0_length_le_sumSize {n : Nat} :
    ∀ fs : List (AC02Formula n), fs.length ≤ AC02Formula.size.sumSize fs
  | [] => Nat.le_refl 0
  | f :: fs => by
      have hf := ac0Formula_size_pos f
      have ih := ac0_length_le_sumSize fs
      simp only [List.length_cons, AC02Formula.size.sumSize]
      omega

private theorem ac0ToIPC_size_le_nat {n : Nat} (τ : Fin n → IPCForm) (B : Nat) (hB : 1 ≤ B)
    (hτ : ∀ v : Fin n, (τ v).size ≤ B) :
    ∀ (k : Nat) (φ : AC02Formula n), φ.size ≤ k → (ac0ToIPC τ φ).size + 1 ≤ 4 * B * φ.size
  | 0, φ, hk => False.elim (by have := ac0Formula_size_pos φ; omega)
  | k + 1, φ, hk => by
      cases φ with
      | var v =>
          have hv := hτ v
          simp only [ac0ToIPC, AC02Formula.size]
          omega
      | const b =>
          cases b <;> simp [ac0ToIPC, ipcTop_size, IPCForm.size, AC02Formula.size] <;> omega
      | neg ψ =>
          have hlt : ψ.size ≤ k := by simp only [AC02Formula.size] at hk; omega
          have ih := ac0ToIPC_size_le_nat τ B hB hτ k ψ hlt
          simp only [ac0ToIPC, IPCForm.size, AC02Formula.size, Nat.mul_add] at ih ⊢
          omega
      | andList fs =>
          have hsum_le : AC02Formula.size.sumSize fs ≤ k := by
            simp only [AC02Formula.size] at hk; omega
          have hlist : ∀ gs : List (AC02Formula n),
              AC02Formula.size.sumSize gs ≤ k →
              ((gs.map (ac0ToIPC τ)).map (fun x => x.size + 1)).sum ≤
                4 * B * AC02Formula.size.sumSize gs := by
            intro gs hgs
            induction gs with
            | nil => simp [AC02Formula.size.sumSize]
            | cons g gs' ihg =>
                simp only [AC02Formula.size.sumSize] at hgs
                have hg := ac0ToIPC_size_le_nat τ B hB hτ k g (by omega)
                have hgs' := ihg (by omega)
                simp only [List.map_cons, List.sum_cons, AC02Formula.size.sumSize, Nat.mul_add]
                omega
          have hl := hlist fs hsum_le
          simp only [ac0ToIPC, ipcAndList_size_eq, AC02Formula.size, Nat.mul_add]
          omega
      | orList fs =>
          have hsum_le : AC02Formula.size.sumSize fs ≤ k := by
            simp only [AC02Formula.size] at hk; omega
          have hlist : ∀ gs : List (AC02Formula n),
              AC02Formula.size.sumSize gs ≤ k →
              ((gs.map (ac0ToIPC τ)).map (fun x => x.size + 1)).sum ≤
                4 * B * AC02Formula.size.sumSize gs := by
            intro gs hgs
            induction gs with
            | nil => simp [AC02Formula.size.sumSize]
            | cons g gs' ihg =>
                simp only [AC02Formula.size.sumSize] at hgs
                have hg := ac0ToIPC_size_le_nat τ B hB hτ k g (by omega)
                have hgs' := ihg (by omega)
                simp only [List.map_cons, List.sum_cons, AC02Formula.size.sumSize, Nat.mul_add]
                omega
          have hl := hlist fs hsum_le
          simp only [ac0ToIPC, ipcOrList_size_eq, AC02Formula.size, Nat.mul_add]
          omega
      | xorList fs =>
          simp only [ac0ToIPC, IPCForm.size, AC02Formula.size, Nat.mul_add]
          omega

/-- Linear size bound on `ac0ToIPC τ φ` given atom bound `∀ v, (τ v).size ≤ B` (`1 ≤ B`). -/
theorem ac0ToIPC_size_le {n : Nat} (τ : Fin n → IPCForm) (B : Nat) (hB : 1 ≤ B)
    (hτ : ∀ v : Fin n, (τ v).size ≤ B) (φ : AC02Formula n) :
    (ac0ToIPC τ φ).size + 1 ≤ 4 * B * φ.size :=
  ac0ToIPC_size_le_nat τ B hB hτ φ.size φ (Nat.le_refl _)

/-- List-sum bound for `ac0ToIPC τ` over `fs : List (AC02Formula n)`. -/
theorem ac0ToIPC_list_size_le {n : Nat} (τ : Fin n → IPCForm) (B : Nat) (hB : 1 ≤ B)
    (hτ : ∀ v : Fin n, (τ v).size ≤ B) :
    ∀ fs : List (AC02Formula n),
      ((fs.map (ac0ToIPC τ)).map (fun x => x.size + 1)).sum ≤
        4 * B * AC02Formula.size.sumSize fs
  | [] => by simp [AC02Formula.size.sumSize]
  | f :: fs => by
      have hf := ac0ToIPC_size_le τ B hB hτ f
      have hfs := ac0ToIPC_list_size_le τ B hB hτ fs
      simp only [List.map_cons, List.sum_cons, AC02Formula.size.sumSize, Nat.mul_add]
      omega

/-- Linear size bound on `seqToIPC τ S` in terms of `S.size`. -/
theorem seqToIPC_size_le {n : Nat} (τ : Fin n → IPCForm) (B : Nat) (hB : 1 ≤ B)
    (hτ : ∀ v : Fin n, (τ v).size ≤ B) (S : AC0Sequent n) :
    (seqToIPC τ S).size ≤ 5 * B * S.size := by
  have hl := ac0ToIPC_list_size_le τ B hB hτ S.lhs
  have hr := ac0ToIPC_list_size_le τ B hB hτ S.rhs
  have hl2 : 4 * B * AC02Formula.size.sumSize S.lhs ≤ 5 * B * AC02Formula.size.sumSize S.lhs :=
    Nat.mul_le_mul_right _ (by omega)
  have hr2 : 4 * B * AC02Formula.size.sumSize S.rhs ≤ 5 * B * AC02Formula.size.sumSize S.rhs :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [seqToIPC, IPCForm.size, ipcAndList_size_eq, ipcOrList_size_eq,
    AC0Sequent.size, Nat.mul_add, Nat.mul_one] at hl hr hl2 hr2 ⊢
  omega

private theorem ac0List_ipcAnd_le {n : Nat} (τ : Fin n → IPCForm) (B S_max : Nat)
    (hτ : ∀ v : Fin n, (τ v).size ≤ B) (hB : 1 ≤ B) {fs : List (AC02Formula n)}
    (hfs : AC02Formula.size.sumSize fs ≤ S_max) :
    (ipcAndList (fs.map (ac0ToIPC τ))).size ≤ 4 * (B * S_max) + 3 := by
  have hl := ac0ToIPC_list_size_le τ B hB hτ fs
  have hm := Nat.mul_le_mul_left (4 * B) hfs
  simp only [ipcAndList_size_eq, Nat.mul_assoc] at hl hm ⊢
  omega

private theorem ac0List_ipcOr_le {n : Nat} (τ : Fin n → IPCForm) (B S_max : Nat)
    (hτ : ∀ v : Fin n, (τ v).size ≤ B) (hB : 1 ≤ B) {fs : List (AC02Formula n)}
    (hfs : AC02Formula.size.sumSize fs ≤ S_max) :
    (ipcOrList (fs.map (ac0ToIPC τ))).size ≤ 4 * (B * S_max) + 1 := by
  have hl := ac0ToIPC_list_size_le τ B hB hτ fs
  have hm := Nat.mul_le_mul_left (4 * B) hfs
  simp only [ipcOrList_size_eq, Nat.mul_assoc] at hl hm ⊢
  omega

private theorem ac0Single_ipc_le {n : Nat} (τ : Fin n → IPCForm) (B S_max : Nat)
    (hτ : ∀ v : Fin n, (τ v).size ≤ B) (hB : 1 ≤ B) {f : AC02Formula n}
    (hf : f.size ≤ S_max) :
    (ac0ToIPC τ f).size ≤ 4 * (B * S_max) := by
  have hl := ac0ToIPC_size_le τ B hB hτ f
  rw [Nat.mul_assoc] at hl
  have h1 : B * f.size ≤ B * S_max := Nat.mul_le_mul_left B hf
  have h2 : 4 * (B * f.size) ≤ 4 * (B * S_max) := Nat.mul_le_mul_left 4 h1
  omega

private theorem ac0Prev_eq_some {n : Nat} {prev : List (AC0Sequent n)} {i : Nat} {S : AC0Sequent n}
    (h : prev[i]? = some S) : i < prev.length ∧ prev.getD i ⟨[], []⟩ = S := by
  have hi : i < prev.length := (List.getElem?_eq_some_iff.mp h).1
  exact ⟨hi, by simp [List.getD_eq_getElem?_getD, h]⟩

private theorem mem_ac0FregeRun_of_mem_prev {n : Nat} :
    ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)) {S : AC0Sequent n},
      S ∈ prev → S ∈ ac0FregeRun prev steps
  | [], _, _, h => h
  | s :: ss, prev, _, h =>
      mem_ac0FregeRun_of_mem_prev ss (prev ++ [s.sequent]) (List.mem_append_left _ h)

/-- Sum fold linearity over `List (AC0Sequent n)`. -/
theorem ac0Sequents_foldl_size_eq {n : Nat} (xs : List (AC0Sequent n)) (init : Nat) :
    xs.foldl (fun acc S => acc + S.size) init =
      init + xs.foldl (fun acc S => acc + S.size) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + x.size), ih x.size]
      omega

/-- Every sequent in a list has size at most the list's `AC0Sequent.size` sum. -/
theorem mem_ac0_size_le_foldl {n : Nat} :
    ∀ {xs : List (AC0Sequent n)} {S : AC0Sequent n},
      S ∈ xs → S.size ≤ xs.foldl (fun acc T => acc + T.size) 0
  | [], _, h => False.elim (List.not_mem_nil h)
  | x :: xs, S, h => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ac0Sequents_foldl_size_eq]
      rcases List.mem_cons.mp h with rfl | hxs
      · omega
      · have ih := mem_ac0_size_le_foldl hxs
        omega

/-- Every `AC0Sequent n` has positive size `1 ≤ S.size`. -/
theorem ac0Sequent_size_pos {n : Nat} (S : AC0Sequent n) : 1 ≤ S.size := by
  simp only [AC0Sequent.size]; omega

/-- A sequent list's length is at most its total `AC0Sequent.size` sum. -/
theorem length_le_ac0_foldl {n : Nat} :
    ∀ xs : List (AC0Sequent n), xs.length ≤ xs.foldl (fun acc T => acc + T.size) 0
  | [] => Nat.le_refl 0
  | x :: xs => by
      simp only [List.length_cons, List.foldl_cons, Nat.zero_add]
      rw [ac0Sequents_foldl_size_eq]
      have hx := ac0Sequent_size_pos x
      have ih := length_le_ac0_foldl xs
      omega

/-- Valid `ClassicalFrege` trace extension starting from `base` with per-line formula bound `M`. -/
structure CFAcc (Γ : List IPCForm) (M : Nat) (base : List ClassicalFregeStep) where
  steps : List ClassicalFregeStep
  valid : cfStepsValid Γ [] steps = true
  size_le : ∀ φ ∈ cfRun [] steps, φ.size ≤ M
  len_ge : base.length ≤ steps.length
  prefix_eq : ∀ k < base.length,
    (cfRun [] steps).getD k .bot = (cfRun [] base).getD k .bot

private def CFAcc.refl {Γ : List IPCForm} {M : Nat} (base : List ClassicalFregeStep)
    (hv : cfStepsValid Γ [] base = true) (hM : ∀ φ ∈ cfRun [] base, φ.size ≤ M) :
    CFAcc Γ M base where
  steps := base
  valid := hv
  size_le := hM
  len_ge := Nat.le_refl _
  prefix_eq := fun _ _ => rfl

private def CFAcc.retarget {Γ : List IPCForm} {M : Nat} {b₁ b₂ : List ClassicalFregeStep}
    (hb : b₁.length ≤ b₂.length)
    (hpre : ∀ k < b₁.length, (cfRun [] b₂).getD k .bot = (cfRun [] b₁).getD k .bot)
    (a : CFAcc Γ M b₂) : CFAcc Γ M b₁ where
  steps := a.steps
  valid := a.valid
  size_le := a.size_le
  len_ge := Nat.le_trans hb a.len_ge
  prefix_eq := fun k hk => by
    rw [a.prefix_eq k (Nat.lt_of_lt_of_le hk hb), hpre k hk]

private def cfSpliceClosed {Γ : List IPCForm} {M : Nat} {base : List ClassicalFregeStep}
    (a : CFAcc Γ M base) {goal : IPCForm}
    (p : ClassicalFrege Γ goal) (hp : cfMaxSizeBound p M) :
    { res : CFAcc Γ M a.steps //
      0 < res.steps.length ∧
      (cfRun [] res.steps).getD (res.steps.length - 1) .bot = goal ∧
      res.steps.length = a.steps.length + p.lines } := by
  have hsh := shiftCF_inv Γ (cfRun [] a.steps) p.steps [] p.valid
  have hlen0 : (cfRun [] a.steps).length = a.steps.length := by
    rw [cfRun_length, List.length_nil, Nat.zero_add]
  let acc' := a.steps ++ p.steps.map (shiftCFStep a.steps.length)
  have hv' : cfStepsValid Γ [] acc' = true := by
    rw [show acc' = a.steps ++ p.steps.map (shiftCFStep a.steps.length) from rfl,
      cfStepsValid_append, a.valid, Bool.true_and]
    simpa [hlen0] using hsh.1
  have hrun' : cfRun [] acc' = cfRun [] a.steps ++ cfRun [] p.steps := by
    rw [show acc' = a.steps ++ p.steps.map (shiftCFStep a.steps.length) from rfl, cfRun_append]
    simpa [hlen0] using hsh.2
  have hsz' : ∀ φ ∈ cfRun [] acc', φ.size ≤ M := by
    intro φ hφ
    rw [hrun', List.mem_append] at hφ
    exact hφ.elim (a.size_le φ) (hp φ)
  have hlen' : acc'.length = a.steps.length + p.lines := by
    simp [acc', ClassicalFrege.lines]
  have hpos_p : 0 < p.steps.length := List.length_pos_of_ne_nil p.nonempty
  have hpos' : 0 < acc'.length := by simp [acc']; omega
  have hlast' : (cfRun [] acc').getD (acc'.length - 1) .bot = goal := by
    have heq : acc'.length - 1 = a.steps.length + (p.steps.length - 1) := by
      rw [hlen']; dsimp only [ClassicalFrege.lines]; omega
    rw [hrun', heq, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hlen0]; omega), hlen0,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact p.last_form
  have hpre' : ∀ k < a.steps.length,
      (cfRun [] acc').getD k .bot = (cfRun [] a.steps).getD k .bot := by
    intro k hk
    rw [hrun', List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen0 ▸ hk),
      ← List.getD_eq_getElem?_getD]
  exact ⟨⟨acc', hv', hsz', by omega, hpre'⟩, hpos', hlast', hlen'⟩

private def cfSpliceMP {Γ : List IPCForm} {M : Nat} {base : List ClassicalFregeStep}
    (a : CFAcc Γ M base) {A B : IPCForm}
    (i₁ i₂ : Nat) (hi₁ : i₁ < a.steps.length) (hi₂ : i₂ < a.steps.length)
    (hf₁ : (cfRun [] a.steps).getD i₁ .bot = .imp A B)
    (hf₂ : (cfRun [] a.steps).getD i₂ .bot = A)
    (hB : B.size ≤ M) :
    { res : CFAcc Γ M a.steps //
      0 < res.steps.length ∧
      (cfRun [] res.steps).getD (res.steps.length - 1) .bot = B ∧
      res.steps.length = a.steps.length + 1 } := by
  have hlen0 : (cfRun [] a.steps).length = a.steps.length := by
    rw [cfRun_length, List.length_nil, Nat.zero_add]
  let st : ClassicalFregeStep := .mp i₁ i₂
  let acc' := a.steps ++ [st]
  have hv_st : st.isValid Γ (cfRun [] a.steps) = true := by
    dsimp only [st, ClassicalFregeStep.isValid]
    rw [hlen0, hf₁, hf₂, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨⟨hi₁, hi₂⟩, rfl⟩
  have hv' : cfStepsValid Γ [] acc' = true := by
    rw [show acc' = a.steps ++ [st] from rfl, cfStepsValid_append, a.valid, Bool.true_and]
    simp [cfStepsValid, hv_st]
  have hf_st : st.formula (cfRun [] a.steps) = B := by
    dsimp only [st, ClassicalFregeStep.formula]; rw [hf₁]
  have hrun' : cfRun [] acc' = cfRun [] a.steps ++ [B] := by
    rw [show acc' = a.steps ++ [st] from rfl, cfRun_append, cfRun, cfRun, hf_st]
  have hsz' : ∀ φ ∈ cfRun [] acc', φ.size ≤ M := by
    intro φ hφ
    rw [hrun', List.mem_append, List.mem_singleton] at hφ
    rcases hφ with h1 | rfl
    · exact a.size_le φ h1
    · exact hB
  have hlen' : acc'.length = a.steps.length + 1 := by simp [acc']
  have hpos' : 0 < acc'.length := by omega
  have hlast' : (cfRun [] acc').getD (acc'.length - 1) .bot = B := by
    rw [hrun', hlen', Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
      ← hlen0, List.getElem?_concat_length, Option.getD_some]
  have hpre' : ∀ k < a.steps.length,
      (cfRun [] acc').getD k .bot = (cfRun [] a.steps).getD k .bot := by
    intro k hk
    rw [hrun', List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen0 ▸ hk),
      ← List.getD_eq_getElem?_getD]
  exact ⟨⟨acc', hv', hsz', by omega, hpre'⟩, hpos', hlast', hlen'⟩

private def cfSpliceUnary {Γ : List IPCForm} {M : Nat} {base : List ClassicalFregeStep}
    (a : CFAcc Γ M base) {A B : IPCForm}
    (idx : Nat) (hidx : idx < a.steps.length)
    (hf : (cfRun [] a.steps).getD idx .bot = A)
    (comb : ClassicalFrege Γ (.imp A B)) (hcomb : cfMaxSizeBound comb M)
    (hB : B.size ≤ M) :
    { res : CFAcc Γ M a.steps //
      0 < res.steps.length ∧
      (cfRun [] res.steps).getD (res.steps.length - 1) .bot = B ∧
      res.steps.length = a.steps.length + comb.lines + 1 } :=
  let c1 := cfSpliceClosed a comb hcomb
  let c2 := cfSpliceMP c1.1 (c1.1.steps.length - 1) idx (Nat.sub_lt c1.2.1 Nat.one_pos)
    (Nat.lt_of_lt_of_le hidx c1.1.len_ge) c1.2.2.1
    (by rw [c1.1.prefix_eq idx hidx, hf]) hB
  ⟨c2.1.retarget c1.1.len_ge c1.1.prefix_eq, c2.2.1, c2.2.2.1,
    by simp only [CFAcc.retarget]; rw [c2.2.2.2, c1.2.2.2]⟩

private def cfSpliceBinary {Γ : List IPCForm} {M : Nat} {base : List ClassicalFregeStep}
    (a : CFAcc Γ M base) {A B C : IPCForm}
    (i₁ i₂ : Nat) (hi₁ : i₁ < a.steps.length) (hi₂ : i₂ < a.steps.length)
    (hf₁ : (cfRun [] a.steps).getD i₁ .bot = A)
    (hf₂ : (cfRun [] a.steps).getD i₂ .bot = B)
    (comb : ClassicalFrege Γ (.imp A (.imp B C))) (hcomb : cfMaxSizeBound comb M)
    (hBC : (IPCForm.imp B C).size ≤ M) (hC : C.size ≤ M) :
    { res : CFAcc Γ M a.steps //
      0 < res.steps.length ∧
      (cfRun [] res.steps).getD (res.steps.length - 1) .bot = C ∧
      res.steps.length = a.steps.length + comb.lines + 2 } :=
  let c1 := cfSpliceUnary a i₁ hi₁ hf₁ comb hcomb hBC
  let c2 := cfSpliceMP c1.1 (c1.1.steps.length - 1) i₂ (Nat.sub_lt c1.2.1 Nat.one_pos)
    (Nat.lt_of_lt_of_le hi₂ c1.1.len_ge) c1.2.2.1
    (by rw [c1.1.prefix_eq i₂ hi₂, hf₂]) hC
  ⟨c2.1.retarget c1.1.len_ge c1.1.prefix_eq, c2.2.1, c2.2.2.1,
    by simp only [CFAcc.retarget]; rw [c2.2.2.2, c1.2.2.2]⟩

private theorem ac0Seq_M_bd {n : Nat} (τ : Fin n → IPCForm) (B S_max : Nat)
    (hB : 1 ≤ B) (hτ : ∀ v : Fin n, (τ v).size ≤ B)
    {S : AC0Sequent n} (hS : S.size ≤ S_max) :
    (seqToIPC τ S).size ≤ 5 * (B * S_max) := by
  have h1 := seqToIPC_size_le τ B hB hτ S
  have h2 := Nat.mul_le_mul_left (5 * B) hS
  have h3 := Nat.le_trans h1 h2
  rw [Nat.mul_assoc] at h3
  exact h3

private theorem ac0ToIPC_constFalse {n : Nat} (τ : Fin n → IPCForm) :
    ac0ToIPC τ (.const false) = .bot := by rw [ac0ToIPC]

private theorem ac0ToIPC_constTrue {n : Nat} (τ : Fin n → IPCForm) :
    ac0ToIPC τ (.const true) = ipcTop := by rw [ac0ToIPC]

private theorem seqToIPC_nil_nil {n : Nat} (τ : Fin n → IPCForm) :
    seqToIPC τ ⟨[], []⟩ = .imp ipcTop .bot := by
  simp only [seqToIPC, List.map_nil, ipcAndList, ipcOrList]

private theorem seqToIPC_ax {n : Nat} (τ : Fin n → IPCForm) (φ : AC02Formula n) :
    IPCForm.imp (.conj (ac0ToIPC τ φ) ipcTop) (.disj (ac0ToIPC τ φ) .bot) =
      seqToIPC τ ⟨[φ], [φ]⟩ := by
  simp only [seqToIPC, List.map_cons, List.map_nil, ipcAndList, ipcOrList]

private theorem seqToIPC_constFalseL {n : Nat} (τ : Fin n → IPCForm) :
    IPCForm.imp (.conj .bot ipcTop) .bot = seqToIPC τ ⟨[.const false], []⟩ := by
  simp only [seqToIPC, List.map_cons, List.map_nil, ac0ToIPC_constFalse, ipcAndList, ipcOrList]

private theorem seqToIPC_constTrueR {n : Nat} (τ : Fin n → IPCForm) :
    IPCForm.imp ipcTop (.disj ipcTop .bot) = seqToIPC τ ⟨[], [.const true]⟩ := by
  simp only [seqToIPC, List.map_cons, List.map_nil, ac0ToIPC_constTrue, ipcAndList, ipcOrList]

private theorem seqToIPC_consL {n : Nat} (τ : Fin n → IPCForm)
    (f : AC02Formula n) (L R : List (AC02Formula n)) :
    seqToIPC τ ⟨f :: L, R⟩ =
      .imp (.conj (ac0ToIPC τ f) (ipcAndList (L.map (ac0ToIPC τ))))
        (ipcOrList (R.map (ac0ToIPC τ))) := by
  simp only [seqToIPC, List.map_cons, ipcAndList]

private theorem seqToIPC_consR {n : Nat} (τ : Fin n → IPCForm)
    (f : AC02Formula n) (L R : List (AC02Formula n)) :
    seqToIPC τ ⟨L, f :: R⟩ =
      .imp (ipcAndList (L.map (ac0ToIPC τ)))
        (.disj (ac0ToIPC τ f) (ipcOrList (R.map (ac0ToIPC τ)))) := by
  simp only [seqToIPC, List.map_cons, ipcOrList]

private theorem seqToIPC_negL {n : Nat} (τ : Fin n → IPCForm)
    (φ : AC02Formula n) (L R : List (AC02Formula n)) :
    IPCForm.imp (.conj (.imp (ac0ToIPC τ φ) .bot) (ipcAndList (L.map (ac0ToIPC τ))))
      (ipcOrList (R.map (ac0ToIPC τ))) = seqToIPC τ ⟨.neg φ :: L, R⟩ := by
  simp only [seqToIPC, List.map_cons, ac0ToIPC_neg, ipcAndList]

private theorem seqToIPC_negR {n : Nat} (τ : Fin n → IPCForm)
    (φ : AC02Formula n) (L R : List (AC02Formula n)) :
    IPCForm.imp (ipcAndList (L.map (ac0ToIPC τ)))
      (.disj (.imp (ac0ToIPC τ φ) .bot) (ipcOrList (R.map (ac0ToIPC τ)))) =
      seqToIPC τ ⟨L, .neg φ :: R⟩ := by
  simp only [seqToIPC, List.map_cons, ac0ToIPC_neg, ipcOrList]

private theorem seqToIPC_andL {n : Nat} (τ : Fin n → IPCForm)
    (fs L R : List (AC02Formula n)) :
    IPCForm.imp (.conj (ipcAndList (fs.map (ac0ToIPC τ))) (ipcAndList (L.map (ac0ToIPC τ))))
      (ipcOrList (R.map (ac0ToIPC τ))) = seqToIPC τ ⟨.andList fs :: L, R⟩ := by
  simp only [seqToIPC, List.map_cons, ac0ToIPC_andList, ipcAndList]

private theorem seqToIPC_orR {n : Nat} (τ : Fin n → IPCForm)
    (fs L R : List (AC02Formula n)) :
    IPCForm.imp (ipcAndList (L.map (ac0ToIPC τ)))
      (.disj (ipcOrList (fs.map (ac0ToIPC τ))) (ipcOrList (R.map (ac0ToIPC τ)))) =
      seqToIPC τ ⟨L, .orList fs :: R⟩ := by
  simp only [seqToIPC, List.map_cons, ac0ToIPC_orList, ipcOrList]

private theorem seqToIPC_orL {n : Nat} (τ : Fin n → IPCForm)
    (fs L R : List (AC02Formula n)) :
    IPCForm.imp (.conj (ipcOrList (fs.map (ac0ToIPC τ))) (ipcAndList (L.map (ac0ToIPC τ))))
      (ipcOrList (R.map (ac0ToIPC τ))) = seqToIPC τ ⟨.orList fs :: L, R⟩ := by
  simp only [seqToIPC, List.map_cons, ac0ToIPC_orList, ipcAndList]

private theorem cfAndR_goal_nil {n : Nat} (τ : Fin n → IPCForm)
    (L R : List (AC02Formula n)) :
    IPCForm.imp (ipcAndList (L.map (ac0ToIPC τ)))
      (.disj ipcTop (ipcOrList (R.map (ac0ToIPC τ)))) =
      seqToIPC τ ⟨L, .andList [] :: R⟩ := by
  simp only [seqToIPC, List.map_cons, List.map_nil, ac0ToIPC_andList, ipcAndList, ipcOrList]

private theorem cfAndR_goal_any {n : Nat} (τ : Fin n → IPCForm)
    (fs L R : List (AC02Formula n)) :
    IPCForm.imp (ipcAndList (L.map (ac0ToIPC τ)))
      (.disj (ipcAndList (fs.map (ac0ToIPC τ))) (ipcOrList (R.map (ac0ToIPC τ)))) =
      seqToIPC τ ⟨L, .andList fs :: R⟩ := by
  simp only [seqToIPC, List.map_cons, ac0ToIPC_andList, ipcOrList]

private theorem cfAndR_goal_cons {n : Nat} (τ : Fin n → IPCForm)
    (f : AC02Formula n) (fs' L R : List (AC02Formula n)) :
    IPCForm.imp (ipcAndList (L.map (ac0ToIPC τ)))
      (.disj (.conj (ac0ToIPC τ f) (ipcAndList (fs'.map (ac0ToIPC τ))))
        (ipcOrList (R.map (ac0ToIPC τ)))) =
      seqToIPC τ ⟨L, .andList (f :: fs') :: R⟩ := by
  simp only [seqToIPC, List.map_cons, ac0ToIPC_andList, ipcAndList, ipcOrList]

private def cfAndRAux {n : Nat} (τ : Fin n → IPCForm) (Γ : List IPCForm)
    (M B S_max : Nat) (hB : 1 ≤ B) (hτ : ∀ v : Fin n, (τ v).size ≤ B)
    (hM : 300000 * (B * S_max) + 150000 ≤ M)
    (prev : List (AC0Sequent n)) (idxMap : List Nat)
    {base : List ClassicalFregeStep} (a₀ : CFAcc Γ M base)
    (hidx_spec : ∀ k < prev.length, idxMap.getD k 0 < a₀.steps.length ∧
      (cfRun [] a₀.steps).getD (idxMap.getD k 0) .bot = seqToIPC τ (prev.getD k ⟨[], []⟩))
    (L R : List (AC02Formula n)) (hL : AC02Formula.size.sumSize L ≤ S_max)
    (hR : AC02Formula.size.sumSize R ≤ S_max) :
    (us : List Nat) → (fs : List (AC02Formula n)) →
    us.length = fs.length →
    (∀ pr ∈ us.zip fs, pr.1 < prev.length ∧ prev.getD pr.1 ⟨[], []⟩ = ⟨L, pr.2 :: R⟩) →
    1 + AC02Formula.size.sumSize fs + AC02Formula.size.sumSize L + AC02Formula.size.sumSize R + 1 ≤
      S_max →
      { res : CFAcc Γ M a₀.steps //
        0 < res.steps.length ∧
        (cfRun [] res.steps).getD (res.steps.length - 1) .bot =
          seqToIPC τ ⟨L, .andList fs :: R⟩ ∧
        res.steps.length ≤ a₀.steps.length + 2650 * fs.length + 15 }
  | [], [], _, _, _ =>
      let L' := ipcAndList (L.map (ac0ToIPC τ))
      let R' := ipcOrList (R.map (ac0ToIPC τ))
      let pBase : ClassicalFrege Γ (.imp L' (.disj ipcTop R')) :=
        cfImpConst L' (cfMP (cfAxDisjIL Γ ipcTop R') (cfTop Γ))
      have hpBase_lines : pBase.lines = 9 := by
        dsimp only [pBase]
        rw [cfImpConst_lines, cfMP_lines, cfAxDisjIL_lines, cfTop_lines]
      have hL'_sz : L'.size ≤ 4 * (B * S_max) + 3 := ac0List_ipcAnd_le τ B S_max hτ hB hL
      have hR'_sz : R'.size ≤ 4 * (B * S_max) + 1 := ac0List_ipcOr_le τ B S_max hτ hB hR
      have hpBase_sz : cfMaxSizeBound pBase M :=
        cfImpConst_maxSize _ (cfMP_maxSize
          (cfAxDisjIL_maxSize _ _ _ (by simp [ipcTop_size]; omega))
          (cfTop_maxSize _ (by omega))) (by simp [IPCForm.size]; omega)
      let res := cfSpliceClosed a₀ pBase hpBase_sz
      ⟨res.1, res.2.1, by rw [res.2.2.1, cfAndR_goal_nil],
        by rw [res.2.2.2, hpBase_lines]; simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; omega⟩
  | _ :: _, [], hlen, _, _ => False.elim (by cases hlen)
  | [], _ :: _, hlen, _, _ => False.elim (by cases hlen)
  | u :: us, f :: fs', hlen, hall, hfs_sz =>
      have hus_len : us.length = fs'.length := by simp at hlen; exact hlen
      have hsum' : 1 + AC02Formula.size.sumSize fs' + AC02Formula.size.sumSize L +
          AC02Formula.size.sumSize R + 1 ≤ S_max := by
        have hfpos := ac0Formula_size_pos f
        simp only [AC02Formula.size.sumSize] at hfs_sz
        omega
      let ih := cfAndRAux τ Γ M B S_max hB hτ hM prev idxMap a₀ hidx_spec L R hL hR us fs' hus_len
        (fun pr hpr => hall pr (List.mem_cons_of_mem _ hpr)) hsum'
      have hhead := hall (u, f) List.mem_cons_self
      have hu_spec := hidx_spec u hhead.1
      have hidxU_lt : idxMap.getD u 0 < ih.1.steps.length :=
        Nat.lt_of_lt_of_le hu_spec.1 ih.1.len_ge
      let L' := ipcAndList (L.map (ac0ToIPC τ))
      let R' := ipcOrList (R.map (ac0ToIPC τ))
      let F := ac0ToIPC τ f
      let Fs' := ipcAndList (fs'.map (ac0ToIPC τ))
      have hidxU_f : (cfRun [] ih.1.steps).getD (idxMap.getD u 0) .bot =
          .imp L' (.disj F R') := by
        rw [ih.1.prefix_eq (idxMap.getD u 0) hu_spec.1, hu_spec.2, hhead.2, seqToIPC_consR]
      have hih_f : (cfRun [] ih.1.steps).getD (ih.1.steps.length - 1) .bot =
          .imp L' (.disj Fs' R') :=
        ih.2.2.1.trans (cfAndR_goal_any τ fs' L R).symm
      have hL'_sz : L'.size ≤ 4 * (B * S_max) + 3 := ac0List_ipcAnd_le τ B S_max hτ hB hL
      have hR'_sz : R'.size ≤ 4 * (B * S_max) + 1 := ac0List_ipcOr_le τ B S_max hτ hB hR
      have hF_sz : F.size ≤ 4 * (B * S_max) :=
        ac0Single_ipc_le τ B S_max hτ hB (by simp only [AC02Formula.size.sumSize] at hfs_sz; omega)
      have hFs'_sz : Fs'.size ≤ 4 * (B * S_max) + 3 :=
        ac0List_ipcAnd_le τ B S_max hτ hB (by simp only [AC02Formula.size.sumSize] at hfs_sz; omega)
      let pPair := cfPairImp Γ L' (.disj Fs' R') (.disj F R')
      have hpPair_sz : cfMaxSizeBound pPair M :=
        cfMaxSizeBound.mono (by simp only [IPCForm.size]; omega)
          (cfPairImp_maxSize Γ L' (.disj Fs' R') (.disj F R'))
      have hc1 := cfSpliceBinary ih.1 (ih.1.steps.length - 1) (idxMap.getD u 0)
        (Nat.sub_lt ih.2.1 Nat.one_pos) hidxU_lt hih_f hidxU_f pPair hpPair_sz
        (by simp only [IPCForm.size]; omega) (by simp only [IPCForm.size]; omega)
      let conjD := cfMP (cfUncurry Γ (.disj Fs' R') (.disj F R') (.disj (.conj F Fs') R'))
        (cfDistAndR Γ F Fs' R')
      let liftComb := cfLiftImpL L' conjD
      have hconjD_sz : cfMaxSizeBound conjD M :=
        cfMP_maxSize
          (cfMaxSizeBound.mono (by simp only [IPCForm.size]; omega)
            (cfUncurry_maxSize Γ (.disj Fs' R') (.disj F R') (.disj (.conj F Fs') R')))
          (cfMaxSizeBound.mono (by omega) (cfDistAndR_maxSize Γ F Fs' R'))
      have hlift_sz : cfMaxSizeBound liftComb M :=
        cfLiftImpL_maxSize L' hconjD_sz (by simp only [IPCForm.size]; omega)
      have hc2 := cfSpliceUnary hc1.1 (hc1.1.steps.length - 1)
        (Nat.sub_lt hc1.2.1 Nat.one_pos) hc1.2.2.1 liftComb hlift_sz
        (by simp only [IPCForm.size]; omega)
      have hlen_tot : hc2.1.steps.length ≤ a₀.steps.length + 2650 * (f :: fs').length + 15 := by
        have hih := ih.2.2.2
        have hpp : pPair.lines ≤ 1125 := cfPairImp_lines Γ L' (.disj Fs' R') (.disj F R')
        have huc := cfUncurry_lines Γ (.disj Fs' R') (.disj F R') (.disj (.conj F Fs') R')
        have hda := cfDistAndR_lines Γ F Fs' R'
        have hl1 := hc1.2.2.2
        have hl2 := hc2.2.2.2
        have hlift_lines : liftComb.lines ≤ 1430 := by
          dsimp only [liftComb, conjD]; rw [cfLiftImpL_lines, cfMP_lines]; omega
        simp only [List.length_cons, Nat.mul_add]
        omega
      ⟨(hc2.1.retarget hc1.1.len_ge hc1.1.prefix_eq).retarget ih.1.len_ge ih.1.prefix_eq,
        hc2.2.1,
        by change (cfRun [] hc2.1.steps).getD (hc2.1.steps.length - 1) .bot = _
           exact hc2.2.2.1.trans (cfAndR_goal_cons τ f fs' L R),
        by simp only [CFAcc.retarget]; exact hlen_tot⟩

private def cfOrLAux {n : Nat} (τ : Fin n → IPCForm) (Γ : List IPCForm)
    (M B S_max : Nat) (hB : 1 ≤ B) (hτ : ∀ v : Fin n, (τ v).size ≤ B)
    (hM : 300000 * (B * S_max) + 150000 ≤ M)
    (prev : List (AC0Sequent n)) (idxMap : List Nat)
    {base : List ClassicalFregeStep} (a₀ : CFAcc Γ M base)
    (hidx_spec : ∀ k < prev.length, idxMap.getD k 0 < a₀.steps.length ∧
      (cfRun [] a₀.steps).getD (idxMap.getD k 0) .bot = seqToIPC τ (prev.getD k ⟨[], []⟩))
    (L R : List (AC02Formula n)) (hL : AC02Formula.size.sumSize L ≤ S_max)
    (hR : AC02Formula.size.sumSize R ≤ S_max) :
    (us : List Nat) → (fs : List (AC02Formula n)) →
    us.length = fs.length →
    (∀ pr ∈ us.zip fs, pr.1 < prev.length ∧ prev.getD pr.1 ⟨[], []⟩ = ⟨pr.2 :: L, R⟩) →
    1 + AC02Formula.size.sumSize fs + AC02Formula.size.sumSize L + AC02Formula.size.sumSize R + 1 ≤
      S_max →
      { res : CFAcc Γ M a₀.steps //
        0 < res.steps.length ∧
        (cfRun [] res.steps).getD (res.steps.length - 1) .bot =
          .imp (ipcOrList (fs.map (ac0ToIPC τ)))
            (.imp (ipcAndList (L.map (ac0ToIPC τ))) (ipcOrList (R.map (ac0ToIPC τ)))) ∧
        res.steps.length ≤ a₀.steps.length + 900 * fs.length + 5 }
  | [], [], _, _, _ =>
      let L' := ipcAndList (L.map (ac0ToIPC τ))
      let R' := ipcOrList (R.map (ac0ToIPC τ))
      let pBase := cfAxEFQ Γ (.imp L' R')
      have hL'_sz : L'.size ≤ 4 * (B * S_max) + 3 := ac0List_ipcAnd_le τ B S_max hτ hB hL
      have hR'_sz : R'.size ≤ 4 * (B * S_max) + 1 := ac0List_ipcOr_le τ B S_max hτ hB hR
      have hpBase_sz : cfMaxSizeBound pBase M :=
        cfAxEFQ_maxSize _ _ (by simp only [IPCForm.size]; omega)
      let res := cfSpliceClosed a₀ pBase hpBase_sz
      ⟨res.1, res.2.1, by rw [res.2.2.1]; rfl,
        by rw [res.2.2.2, cfAxEFQ_lines]; simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; omega⟩
  | _ :: _, [], hlen, _, _ => False.elim (by cases hlen)
  | [], _ :: _, hlen, _, _ => False.elim (by cases hlen)
  | u :: us, f :: fs', hlen, hall, hfs_sz =>
      have hus_len : us.length = fs'.length := by simp at hlen; exact hlen
      have hsum' : 1 + AC02Formula.size.sumSize fs' + AC02Formula.size.sumSize L +
          AC02Formula.size.sumSize R + 1 ≤ S_max := by
        have hfpos := ac0Formula_size_pos f
        simp only [AC02Formula.size.sumSize] at hfs_sz
        omega
      let ih := cfOrLAux τ Γ M B S_max hB hτ hM prev idxMap a₀ hidx_spec L R hL hR us fs' hus_len
        (fun pr hpr => hall pr (List.mem_cons_of_mem _ hpr)) hsum'
      have hhead := hall (u, f) List.mem_cons_self
      have hu_spec := hidx_spec u hhead.1
      have hidxU_lt : idxMap.getD u 0 < ih.1.steps.length :=
        Nat.lt_of_lt_of_le hu_spec.1 ih.1.len_ge
      let L' := ipcAndList (L.map (ac0ToIPC τ))
      let R' := ipcOrList (R.map (ac0ToIPC τ))
      let F := ac0ToIPC τ f
      let Fs' := ipcOrList (fs'.map (ac0ToIPC τ))
      have hidxU_f : (cfRun [] ih.1.steps).getD (idxMap.getD u 0) .bot =
          .imp (.conj F L') R' := by
        rw [ih.1.prefix_eq (idxMap.getD u 0) hu_spec.1, hu_spec.2, hhead.2, seqToIPC_consL]
      have hL'_sz : L'.size ≤ 4 * (B * S_max) + 3 := ac0List_ipcAnd_le τ B S_max hτ hB hL
      have hR'_sz : R'.size ≤ 4 * (B * S_max) + 1 := ac0List_ipcOr_le τ B S_max hτ hB hR
      have hF_sz : F.size ≤ 4 * (B * S_max) :=
        ac0Single_ipc_le τ B S_max hτ hB (by simp only [AC02Formula.size.sumSize] at hfs_sz; omega)
      have hFs'_sz : Fs'.size ≤ 4 * (B * S_max) + 1 :=
        ac0List_ipcOr_le τ B S_max hτ hB (by simp only [AC02Formula.size.sumSize] at hfs_sz; omega)
      let curryComb := cfCurry Γ F L' R'
      have hcurry_sz : cfMaxSizeBound curryComb M :=
        cfMaxSizeBound.mono (by omega) (cfCurry_maxSize Γ F L' R')
      have hc1 := cfSpliceUnary ih.1 (idxMap.getD u 0) hidxU_lt hidxU_f curryComb hcurry_sz
        (by simp only [IPCForm.size]; omega)
      have hih_lt : ih.1.steps.length - 1 < hc1.1.steps.length :=
        Nat.lt_of_lt_of_le (Nat.sub_lt ih.2.1 Nat.one_pos) hc1.1.len_ge
      have hih_f : (cfRun [] hc1.1.steps).getD (ih.1.steps.length - 1) .bot =
          .imp Fs' (.imp L' R') := by
        rw [hc1.1.prefix_eq (ih.1.steps.length - 1) (Nat.sub_lt ih.2.1 Nat.one_pos), ih.2.2.1]
      let disjComb := cfAxDisjE Γ F Fs' (.imp L' R')
      have hdisj_sz : cfMaxSizeBound disjComb M :=
        cfAxDisjE_maxSize _ _ _ _ (by simp only [IPCForm.size]; omega)
      have hc2 := cfSpliceBinary hc1.1 (hc1.1.steps.length - 1) (ih.1.steps.length - 1)
        (Nat.sub_lt hc1.2.1 Nat.one_pos) hih_lt hc1.2.2.1 hih_f disjComb hdisj_sz
        (by simp only [IPCForm.size]; omega) (by simp only [IPCForm.size]; omega)
      have hlen_tot : hc2.1.steps.length ≤ a₀.steps.length + 900 * (f :: fs').length + 5 := by
        have hih := ih.2.2.2
        have hcu : curryComb.lines ≤ 875 := cfCurry_lines Γ F L' R'
        have hdj : disjComb.lines = 1 := cfAxDisjE_lines Γ F Fs' (.imp L' R')
        have hl1 := hc1.2.2.2
        have hl2 := hc2.2.2.2
        simp only [List.length_cons, Nat.mul_add]
        omega
      ⟨(hc2.1.retarget hc1.1.len_ge hc1.1.prefix_eq).retarget ih.1.len_ge ih.1.prefix_eq,
        hc2.2.1,
        by change (cfRun [] hc2.1.steps).getD (hc2.1.steps.length - 1) .bot = _
           exact hc2.2.2.1,
        by simp only [CFAcc.retarget]; exact hlen_tot⟩

private def compileFregeStep {n : Nat} (cnf : CNF n) (τ : Fin n → IPCForm) (Γ : List IPCForm)
    (hΓ : ∀ c ∈ cnf, seqToIPC τ ⟨[], [clauseToAC02 c]⟩ ∈ Γ)
    (M B S_max : Nat) (hB : 1 ≤ B) (hS_pos : 1 ≤ S_max) (hτ : ∀ v : Fin n, (τ v).size ≤ B)
    (hM : 300000 * (B * S_max) + 150000 ≤ M)
    (prev : List (AC0Sequent n)) (idxMap : List Nat)
    {base : List ClassicalFregeStep} (a : CFAcc Γ M base)
    (hidx_spec : ∀ k < prev.length, idxMap.getD k 0 < a.steps.length ∧
      (cfRun [] a.steps).getD (idxMap.getD k 0) .bot = seqToIPC τ (prev.getD k ⟨[], []⟩))
    (s : AC0FregeStep n) (hs_val : s.isValid cnf prev = true)
    (hs_sz : s.sequent.size ≤ S_max) (hprev_sz : ∀ S ∈ prev, S.size ≤ S_max) :
    { res : CFAcc Γ M a.steps //
      0 < res.steps.length ∧
      (cfRun [] res.steps).getD (res.steps.length - 1) .bot = seqToIPC τ s.sequent ∧
      res.steps.length ≤ a.steps.length + 30000 * (S_max * S_max) } := by
  have hSS_pos : 1 ≤ S_max * S_max := Nat.mul_pos hS_pos hS_pos
  have hS_SS : S_max ≤ S_max * S_max := Nat.le_mul_of_pos_left S_max hS_pos
  cases s with
  | ax φ =>
      let F := ac0ToIPC τ φ
      have hφ_sz : φ.size ≤ S_max := by
        simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize] at hs_sz
        omega
      have hF_sz : F.size ≤ 4 * (B * S_max) := ac0Single_ipc_le τ B S_max hτ hB hφ_sz
      let pAx0 : ClassicalFrege Γ (.imp (.conj F ipcTop) (.disj F .bot)) :=
        cfSyll (cfAxConjEL Γ F ipcTop) (cfAxDisjIL Γ F .bot)
      let pAx : ClassicalFrege Γ (seqToIPC τ ⟨[φ], [φ]⟩) := pAx0.castGoal (seqToIPC_ax τ φ)
      have hpAx_lines : pAx.lines = 7 := by
        dsimp only [pAx, pAx0]
        rw [cfCastGoal_lines, cfSyll_lines, cfAxConjEL_lines, cfAxDisjIL_lines]
      have hpAx_sz : cfMaxSizeBound pAx M :=
        cfCastGoal_maxSize _ (cfSyll_maxSize
          (cfAxConjEL_maxSize _ _ _ (by simp [ipcTop_size]; omega))
          (cfAxDisjIL_maxSize _ _ _ (by simp [IPCForm.size]; omega))
          (by simp [ipcTop_size, IPCForm.size]; omega))
      let r := cfSpliceClosed a pAx hpAx_sz
      exact ⟨r.1, r.2.1, r.2.2.1, by rw [r.2.2.2, hpAx_lines]; omega⟩
  | hyp c =>
      have hc : c ∈ cnf := of_decide_eq_true hs_val
      have hmem : seqToIPC τ ⟨[], [clauseToAC02 c]⟩ ∈ Γ := hΓ c hc
      have hsz_seq : (seqToIPC τ ⟨[], [clauseToAC02 c]⟩).size ≤ 5 * (B * S_max) :=
        ac0Seq_M_bd τ B S_max hB hτ hs_sz
      let pH := cfHyp hmem
      have hpH_sz : cfMaxSizeBound pH M := cfHyp_maxSize _ (by omega)
      let r := cfSpliceClosed a pH hpH_sz
      exact ⟨r.1, r.2.1, r.2.2.1, by rw [r.2.2.2, cfHyp_lines]; omega⟩
  | constFalseL =>
      let p00 : ClassicalFrege Γ (.imp (.conj .bot ipcTop) .bot) := cfAxConjEL Γ .bot ipcTop
      let p0 : ClassicalFrege Γ (seqToIPC τ ⟨[.const false], []⟩) :=
        p00.castGoal (seqToIPC_constFalseL τ)
      have hp0_lines : p0.lines = 1 := by
        dsimp only [p0, p00]; rw [cfCastGoal_lines, cfAxConjEL_lines]
      have hp0_sz : cfMaxSizeBound p0 M :=
        cfCastGoal_maxSize _ (cfAxConjEL_maxSize _ _ _ (by simp [IPCForm.size, ipcTop_size]; omega))
      let r := cfSpliceClosed a p0 hp0_sz
      exact ⟨r.1, r.2.1, r.2.2.1, by rw [r.2.2.2, hp0_lines]; omega⟩
  | constTrueR =>
      let p00 : ClassicalFrege Γ (.imp ipcTop (.disj ipcTop .bot)) :=
        cfImpConst ipcTop (cfMP (cfAxDisjIL Γ ipcTop .bot) (cfTop Γ))
      let p0 : ClassicalFrege Γ (seqToIPC τ ⟨[], [.const true]⟩) :=
        p00.castGoal (seqToIPC_constTrueR τ)
      have hp0_lines : p0.lines = 9 := by
        dsimp only [p0, p00]
        rw [cfCastGoal_lines, cfImpConst_lines, cfMP_lines, cfAxDisjIL_lines, cfTop_lines]
      have hp0_sz : cfMaxSizeBound p0 M :=
        cfCastGoal_maxSize _ (cfImpConst_maxSize _ (cfMP_maxSize
          (cfAxDisjIL_maxSize _ _ _ (by simp [ipcTop_size, IPCForm.size]; omega))
          (cfTop_maxSize _ (by omega))) (by simp [ipcTop_size, IPCForm.size]; omega))
      let r := cfSpliceClosed a p0 hp0_sz
      exact ⟨r.1, r.2.1, r.2.2.1, by rw [r.2.2.2, hp0_lines]; omega⟩
  | struct i L' R' =>
      dsimp only [AC0FregeStep.isValid] at hs_val
      cases hpi : prev[i]? with
      | none => rw [hpi] at hs_val; cases hs_val
      | some Si =>
          rw [hpi] at hs_val
          simp only [Bool.and_eq_true] at hs_val
          have hsubL : ∀ x ∈ Si.lhs, x ∈ L' :=
            (listSubsetBool_ac0_eq_true_iff _ _).mp hs_val.1.1.1
          have hsubR : ∀ y ∈ Si.rhs, y ∈ R' :=
            (listSubsetBool_ac0_eq_true_iff _ _).mp hs_val.1.1.2
          have hSi_spec := ac0Prev_eq_some hpi
          have hSi_mem : Si ∈ prev := by
            rw [← hSi_spec.2]; exact mem_getD_lt prev i ⟨[], []⟩ hSi_spec.1
          have hSi_sz := hprev_sz Si hSi_mem
          have hu_spec := hidx_spec i hSi_spec.1
          let Lᵢ := ipcAndList (Si.lhs.map (ac0ToIPC τ))
          let Rᵢ := ipcOrList (Si.rhs.map (ac0ToIPC τ))
          let L'' := ipcAndList (L'.map (ac0ToIPC τ))
          let R'' := ipcOrList (R'.map (ac0ToIPC τ))
          have hi_f : (cfRun [] a.steps).getD (idxMap.getD i 0) .bot = .imp Lᵢ Rᵢ := by
            rw [hu_spec.2, hSi_spec.2]; rfl
          have hLᵢ_sz : Lᵢ.size ≤ 4 * (B * S_max) + 3 :=
            ac0List_ipcAnd_le τ B S_max hτ hB (by simp only [AC0Sequent.size] at hSi_sz; omega)
          have hRᵢ_sz : Rᵢ.size ≤ 4 * (B * S_max) + 1 :=
            ac0List_ipcOr_le τ B S_max hτ hB (by simp only [AC0Sequent.size] at hSi_sz; omega)
          have hL''_sz : L''.size ≤ 4 * (B * S_max) + 3 :=
            ac0List_ipcAnd_le τ B S_max hτ hB
              (by simp only [AC0FregeStep.sequent, AC0Sequent.size] at hs_sz; omega)
          have hR''_sz : R''.size ≤ 4 * (B * S_max) + 1 :=
            ac0List_ipcOr_le τ B S_max hτ hB
              (by simp only [AC0FregeStep.sequent, AC0Sequent.size] at hs_sz; omega)
          have hLen_Lᵢ : Si.lhs.length ≤ S_max := by
            have := ac0_length_le_sumSize Si.lhs
            simp only [AC0Sequent.size] at hSi_sz; omega
          have hLen_L'' : L'.length ≤ S_max := by
            have := ac0_length_le_sumSize L'
            simp only [AC0FregeStep.sequent, AC0Sequent.size] at hs_sz; omega
          have hLen_Rᵢ : Si.rhs.length ≤ S_max := by
            have := ac0_length_le_sumSize Si.rhs
            simp only [AC0Sequent.size] at hSi_sz; omega
          have hLen_R'' : R'.length ≤ S_max := by
            have := ac0_length_le_sumSize R'
            simp only [AC0FregeStep.sequent, AC0Sequent.size] at hs_sz; omega
          let pL := cfSubsetAndList Γ (L'.map (ac0ToIPC τ)) (Si.lhs.map (ac0ToIPC τ)) (fun x hx => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
            exact List.mem_map.mpr ⟨z, hsubL z hz, rfl⟩)
          let pR := cfSubsetOrList Γ (Si.rhs.map (ac0ToIPC τ)) (R'.map (ac0ToIPC τ)) (fun y hy => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
            exact List.mem_map.mpr ⟨z, hsubR z hz, rfl⟩)
          have hpL_sz : cfMaxSizeBound pL.1 (500 * (L''.size + Lᵢ.size + 4)) := pL.2.2
          have hpR_sz : cfMaxSizeBound pR.1 (8 * (Rᵢ.size + R''.size + 4)) := pR.2.2
          let preL := cfPrecomposeLeft Rᵢ pL.1
          have hpreL_sz : cfMaxSizeBound preL M :=
            cfPrecomposeLeft_maxSize Rᵢ (cfMaxSizeBound.mono (by omega) hpL_sz)
              (by dsimp only [L'', Lᵢ] at hL''_sz hLᵢ_sz; omega)
          let hc1 := cfSpliceUnary a (idxMap.getD i 0) hu_spec.1 hi_f preL hpreL_sz
            (by dsimp only [L''] at hL''_sz; simp only [IPCForm.size]; omega)
          let liftR := cfLiftImpL L'' pR.1
          have hliftR_sz : cfMaxSizeBound liftR M :=
            cfLiftImpL_maxSize L'' (cfMaxSizeBound.mono (by omega) hpR_sz)
              (by dsimp only [Rᵢ, R''] at hRᵢ_sz hR''_sz; omega)
          let hc2 := cfSpliceUnary hc1.1 (hc1.1.steps.length - 1)
            (Nat.sub_lt hc1.2.1 Nat.one_pos) hc1.2.2.1 liftR hliftR_sz
            (by dsimp only [R''] at hR''_sz; simp only [IPCForm.size]; omega)
          have hlines : hc2.1.steps.length ≤ a.steps.length + 30000 * (S_max * S_max) := by
            have hpL_l := pL.2.1
            have hpR_l := pR.2.1
            have h1 := hc1.2.2.2
            have h2 := hc2.2.2.2
            have hpl1 : preL.lines = pL.1.lines + 12 := cfPrecomposeLeft_lines Rᵢ pL.1
            have hlr1 : liftR.lines = pR.1.lines + 4 := cfLiftImpL_lines L'' pR.1
            simp only [List.length_map] at hpL_l hpR_l
            have hm1 : Si.lhs.length * (6 * L'.length + 1130) ≤
                (S_max * S_max) * 6 + 1130 * S_max := by
              have hmul1 : Si.lhs.length * (6 * L'.length + 1130) ≤
                  S_max * (6 * S_max + 1130) :=
                Nat.mul_le_mul hLen_Lᵢ (by omega)
              have hexp : S_max * (6 * S_max + 1130) = (S_max * S_max) * 6 + 1130 * S_max := by
                ring
              omega
            have hm2 : Si.rhs.length * (6 * R'.length + 4) ≤
                (S_max * S_max) * 6 + 4 * S_max := by
              have hmul2 : Si.rhs.length * (6 * R'.length + 4) ≤
                  S_max * (6 * S_max + 4) :=
                Nat.mul_le_mul hLen_Rᵢ (by omega)
              have hexp : S_max * (6 * S_max + 4) = (S_max * S_max) * 6 + 4 * S_max := by
                ring
              omega
            omega
          exact ⟨hc2.1.retarget hc1.1.len_ge hc1.1.prefix_eq, hc2.2.1,
            by change (cfRun [] hc2.1.steps).getD (hc2.1.steps.length - 1) .bot = _
               exact hc2.2.2.1,
            by simp only [CFAcc.retarget]; exact hlines⟩
  | cut i j φ L R =>
      dsimp only [AC0FregeStep.isValid] at hs_val
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hs_val
      have hSi := ac0Prev_eq_some hs_val.1
      have hSj := ac0Prev_eq_some hs_val.2
      have hSi_mem : ⟨L, φ :: R⟩ ∈ prev := by rw [← hSi.2]; exact mem_getD_lt prev i ⟨[], []⟩ hSi.1
      have hSi_sz := hprev_sz ⟨L, φ :: R⟩ hSi_mem
      have hui := hidx_spec i hSi.1
      have huj := hidx_spec j hSj.1
      let L' := ipcAndList (L.map (ac0ToIPC τ))
      let R' := ipcOrList (R.map (ac0ToIPC τ))
      let Φ := ac0ToIPC τ φ
      have hi_f : (cfRun [] a.steps).getD (idxMap.getD i 0) .bot = .imp L' (.disj Φ R') := by
        rw [hui.2, hSi.2, seqToIPC_consR]
      have hj_f : (cfRun [] a.steps).getD (idxMap.getD j 0) .bot = .imp (.conj Φ L') R' := by
        rw [huj.2, hSj.2, seqToIPC_consL]
      have hL'_sz : L'.size ≤ 4 * (B * S_max) + 3 :=
        ac0List_ipcAnd_le τ B S_max hτ hB (by simp only [AC0Sequent.size] at hSi_sz; omega)
      have hR'_sz : R'.size ≤ 4 * (B * S_max) + 1 :=
        ac0List_ipcOr_le τ B S_max hτ hB
          (by simp only [AC0Sequent.size, AC02Formula.size.sumSize] at hSi_sz; omega)
      have hΦ_sz : Φ.size ≤ 4 * (B * S_max) :=
        ac0Single_ipc_le τ B S_max hτ hB
          (by simp only [AC0Sequent.size, AC02Formula.size.sumSize] at hSi_sz; omega)
      let comb := cfCutComb Γ L' Φ R'
      have hcomb_sz : cfMaxSizeBound comb M :=
        cfMaxSizeBound.mono (by omega) (cfCutComb_maxSize Γ L' Φ R')
      let r := cfSpliceBinary a (idxMap.getD i 0) (idxMap.getD j 0) hui.1 huj.1 hi_f hj_f
        comb hcomb_sz (by simp only [IPCForm.size]; omega) (by simp only [IPCForm.size]; omega)
      exact ⟨r.1, r.2.1, r.2.2.1, by
        have hc : comb.lines ≤ 23000 := cfCutComb_lines Γ L' Φ R'
        have := r.2.2.2
        omega⟩
  | negL i φ L R =>
      dsimp only [AC0FregeStep.isValid] at hs_val
      have hSi := ac0Prev_eq_some (of_decide_eq_true hs_val)
      have hui := hidx_spec i hSi.1
      let L' := ipcAndList (L.map (ac0ToIPC τ))
      let R' := ipcOrList (R.map (ac0ToIPC τ))
      let Φ := ac0ToIPC τ φ
      have hi_f : (cfRun [] a.steps).getD (idxMap.getD i 0) .bot = .imp L' (.disj Φ R') := by
        rw [hui.2, hSi.2, seqToIPC_consR]
      have hL'_sz : L'.size ≤ 4 * (B * S_max) + 3 :=
        ac0List_ipcAnd_le τ B S_max hτ hB (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega)
      have hR'_sz : R'.size ≤ 4 * (B * S_max) + 1 :=
        ac0List_ipcOr_le τ B S_max hτ hB (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega)
      have hΦ_sz : Φ.size ≤ 4 * (B * S_max) :=
        ac0Single_ipc_le τ B S_max hτ hB (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega)
      let comb := cfNegLComb Γ Φ L' R'
      have hcomb_sz : cfMaxSizeBound comb M :=
        cfMaxSizeBound.mono (by omega) (cfNegLComb_maxSize Γ Φ L' R')
      let r := cfSpliceUnary a (idxMap.getD i 0) hui.1 hi_f comb hcomb_sz
        (by simp only [IPCForm.size]; omega)
      exact ⟨r.1, r.2.1, r.2.2.1.trans (seqToIPC_negL τ φ L R), by
        have hnl : comb.lines ≤ 800 := cfNegLComb_lines Γ Φ L' R'
        have := r.2.2.2
        omega⟩
  | negR i φ L R =>
      dsimp only [AC0FregeStep.isValid] at hs_val
      have hSi := ac0Prev_eq_some (of_decide_eq_true hs_val)
      have hui := hidx_spec i hSi.1
      let L' := ipcAndList (L.map (ac0ToIPC τ))
      let R' := ipcOrList (R.map (ac0ToIPC τ))
      let Φ := ac0ToIPC τ φ
      have hi_f : (cfRun [] a.steps).getD (idxMap.getD i 0) .bot = .imp (.conj Φ L') R' := by
        rw [hui.2, hSi.2, seqToIPC_consL]
      have hL'_sz : L'.size ≤ 4 * (B * S_max) + 3 :=
        ac0List_ipcAnd_le τ B S_max hτ hB (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega)
      have hR'_sz : R'.size ≤ 4 * (B * S_max) + 1 :=
        ac0List_ipcOr_le τ B S_max hτ hB (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega)
      have hΦ_sz : Φ.size ≤ 4 * (B * S_max) :=
        ac0Single_ipc_le τ B S_max hτ hB (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega)
      let comb := cfNegRComb Γ Φ L' R'
      have hcomb_sz : cfMaxSizeBound comb M :=
        cfMaxSizeBound.mono (by omega) (cfNegRComb_maxSize Γ Φ L' R')
      let r := cfSpliceUnary a (idxMap.getD i 0) hui.1 hi_f comb hcomb_sz
        (by simp only [IPCForm.size]; omega)
      exact ⟨r.1, r.2.1, r.2.2.1.trans (seqToIPC_negR τ φ L R), by
        have hnr : comb.lines ≤ 1500 := cfNegRComb_lines Γ Φ L' R'
        have := r.2.2.2
        omega⟩
  | andL i k fs L R =>
      dsimp only [AC0FregeStep.isValid] at hs_val
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hs_val
      have hk := hs_val.1.1
      have hSi := ac0Prev_eq_some hs_val.2
      have hui := hidx_spec i hSi.1
      let L' := ipcAndList (L.map (ac0ToIPC τ))
      let R' := ipcOrList (R.map (ac0ToIPC τ))
      let Fs := ipcAndList (fs.map (ac0ToIPC τ))
      let A := ac0ToIPC τ (fs.getD k (.const false))
      have hi_f : (cfRun [] a.steps).getD (idxMap.getD i 0) .bot =
          .imp (.conj A L') R' := by
        rw [hui.2, hSi.2, seqToIPC_consL]
      have hmemA : A ∈ fs.map (ac0ToIPC τ) :=
        List.mem_map.mpr ⟨fs.getD k (.const false), mem_getD_lt fs k (.const false) hk, rfl⟩
      let pElim := cfAndListElimMem Γ (fs.map (ac0ToIPC τ)) hmemA
      let pLeft := cfMP (cfMapConjL Γ Fs A L') pElim.1
      let comb := cfPrecomposeLeft R' pLeft
      have hL'_sz : L'.size ≤ 4 * (B * S_max) + 3 :=
        ac0List_ipcAnd_le τ B S_max hτ hB (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega)
      have hR'_sz : R'.size ≤ 4 * (B * S_max) + 1 :=
        ac0List_ipcOr_le τ B S_max hτ hB (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega)
      have hFs_sz : Fs.size ≤ 4 * (B * S_max) + 3 :=
        ac0List_ipcAnd_le τ B S_max hτ hB (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega)
      have hA_sz : A.size ≤ Fs.size := ipcAndList_mem_size_le hmemA
      have hpElim_sz : cfMaxSizeBound pElim.1 (8 * Fs.size + 8) := pElim.2.2
      have hpLeft_sz : cfMaxSizeBound pLeft M :=
        cfMP_maxSize (cfMaxSizeBound.mono (by omega) (cfMapConjL_maxSize Γ Fs A L'))
          (cfMaxSizeBound.mono (by omega) hpElim_sz)
      have hcomb_sz : cfMaxSizeBound comb M :=
        cfPrecomposeLeft_maxSize R' hpLeft_sz (by simp only [IPCForm.size]; omega)
      let r := cfSpliceUnary a (idxMap.getD i 0) hui.1 hi_f comb hcomb_sz
        (by simp only [IPCForm.size]; omega)
      exact ⟨r.1, r.2.1, r.2.2.1.trans (seqToIPC_andL τ fs L R), by
        have he : pElim.1.lines ≤ 6 * fs.length + 1 := by
          have := pElim.2.1; simp only [List.length_map] at this; exact this
        have hm : (cfMapConjL Γ Fs A L').lines ≤ 275 := cfMapConjL_lines Γ Fs A L'
        have hp : comb.lines = pLeft.lines + 12 := cfPrecomposeLeft_lines R' pLeft
        have h1 := r.2.2.2
        have hfl : fs.length ≤ S_max := by
          have := ac0_length_le_sumSize fs
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega
        have hlen_pLeft : pLeft.lines = (cfMapConjL Γ Fs A L').lines + pElim.1.lines + 1 := by
          dsimp only [pLeft]; rw [cfMP_lines]
        have h6 : 6 * fs.length ≤ 6 * S_max := Nat.mul_le_mul_left 6 hfl
        have h6' : 6 * S_max ≤ 6 * (S_max * S_max) := Nat.mul_le_mul_left 6 hS_SS
        omega⟩
  | orR i k fs L R =>
      dsimp only [AC0FregeStep.isValid] at hs_val
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hs_val
      have hk := hs_val.1.1
      have hSi := ac0Prev_eq_some hs_val.2
      have hui := hidx_spec i hSi.1
      let L' := ipcAndList (L.map (ac0ToIPC τ))
      let R' := ipcOrList (R.map (ac0ToIPC τ))
      let Fs := ipcOrList (fs.map (ac0ToIPC τ))
      let A := ac0ToIPC τ (fs.getD k (.const false))
      have hi_f : (cfRun [] a.steps).getD (idxMap.getD i 0) .bot =
          .imp L' (.disj A R') := by
        rw [hui.2, hSi.2, seqToIPC_consR]
      have hmemA : A ∈ fs.map (ac0ToIPC τ) :=
        List.mem_map.mpr ⟨fs.getD k (.const false), mem_getD_lt fs k (.const false) hk, rfl⟩
      let pIntro := cfOrListIntroMem Γ (fs.map (ac0ToIPC τ)) hmemA
      let pRight := cfMP (cfMapDisjL Γ A Fs R') pIntro.1
      let comb := cfLiftImpL L' pRight
      have hL'_sz : L'.size ≤ 4 * (B * S_max) + 3 :=
        ac0List_ipcAnd_le τ B S_max hτ hB (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega)
      have hR'_sz : R'.size ≤ 4 * (B * S_max) + 1 :=
        ac0List_ipcOr_le τ B S_max hτ hB (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega)
      have hFs_sz : Fs.size ≤ 4 * (B * S_max) + 1 :=
        ac0List_ipcOr_le τ B S_max hτ hB (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega)
      have hA_sz : A.size ≤ Fs.size := ipcOrList_mem_size_le hmemA
      have hpIntro_sz : cfMaxSizeBound pIntro.1 (8 * Fs.size + 8) := pIntro.2.2
      have hpRight_sz : cfMaxSizeBound pRight M :=
        cfMP_maxSize (cfMaxSizeBound.mono (by omega) (cfMapDisjL_maxSize Γ A Fs R'))
          (cfMaxSizeBound.mono (by omega) hpIntro_sz)
      have hcomb_sz : cfMaxSizeBound comb M :=
        cfLiftImpL_maxSize L' hpRight_sz (by simp only [IPCForm.size]; omega)
      let r := cfSpliceUnary a (idxMap.getD i 0) hui.1 hi_f comb hcomb_sz
        (by simp only [IPCForm.size]; omega)
      exact ⟨r.1, r.2.1, r.2.2.1.trans (seqToIPC_orR τ fs L R), by
        have hi : pIntro.1.lines ≤ 6 * fs.length + 1 := by
          have := pIntro.2.1; simp only [List.length_map] at this; exact this
        have hm : (cfMapDisjL Γ A Fs R').lines ≤ 60 := cfMapDisjL_lines Γ A Fs R'
        have hl : comb.lines = pRight.lines + 4 := cfLiftImpL_lines L' pRight
        have h1 := r.2.2.2
        have hfl : fs.length ≤ S_max := by
          have := ac0_length_le_sumSize fs
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega
        have hlen_pRight : pRight.lines = (cfMapDisjL Γ A Fs R').lines + pIntro.1.lines + 1 := by
          dsimp only [pRight]; rw [cfMP_lines]
        have h6 : 6 * fs.length ≤ 6 * S_max := Nat.mul_le_mul_left 6 hfl
        have h6' : 6 * S_max ≤ 6 * (S_max * S_max) := Nat.mul_le_mul_left 6 hS_SS
        omega⟩
  | andR idxs fs L R =>
      dsimp only [AC0FregeStep.isValid] at hs_val
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs_val
      have hlen_eq : idxs.length = fs.length := hs_val.1.1.1
      have hall : ∀ pr ∈ idxs.zip fs,
          pr.1 < prev.length ∧ prev.getD pr.1 ⟨[], []⟩ = ⟨L, pr.2 :: R⟩ :=
        fun pr hpr => ac0Prev_eq_some (hs_val.2 pr hpr)
      have hL : AC02Formula.size.sumSize L ≤ S_max := by
        simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size] at hs_sz
        omega
      have hR : AC02Formula.size.sumSize R ≤ S_max := by
        simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size] at hs_sz
        omega
      have hfs_sz : 1 + AC02Formula.size.sumSize fs + AC02Formula.size.sumSize L +
          AC02Formula.size.sumSize R + 1 ≤ S_max := by
        simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size] at hs_sz
        omega
      let r := cfAndRAux τ Γ M B S_max hB hτ hM prev idxMap a hidx_spec L R hL hR idxs fs
        hlen_eq hall hfs_sz
      exact ⟨r.1, r.2.1, r.2.2.1, by
        have hfl : fs.length ≤ S_max := by
          have := ac0_length_le_sumSize fs
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega
        have hmul1 := Nat.mul_le_mul_left 2650 hfl
        have hmul2 := Nat.mul_le_mul_left 2650 hS_SS
        have := r.2.2.2
        omega⟩
  | orL idxs fs L R =>
      dsimp only [AC0FregeStep.isValid] at hs_val
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs_val
      have hlen_eq : idxs.length = fs.length := hs_val.1.1.1
      have hall : ∀ pr ∈ idxs.zip fs,
          pr.1 < prev.length ∧ prev.getD pr.1 ⟨[], []⟩ = ⟨pr.2 :: L, R⟩ :=
        fun pr hpr => ac0Prev_eq_some (hs_val.2 pr hpr)
      have hL : AC02Formula.size.sumSize L ≤ S_max := by
        simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size] at hs_sz
        omega
      have hR : AC02Formula.size.sumSize R ≤ S_max := by
        simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size] at hs_sz
        omega
      have hfs_sz : 1 + AC02Formula.size.sumSize fs + AC02Formula.size.sumSize L +
          AC02Formula.size.sumSize R + 1 ≤ S_max := by
        simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size] at hs_sz
        omega
      let r1 := cfOrLAux τ Γ M B S_max hB hτ hM prev idxMap a hidx_spec L R hL hR idxs fs
        hlen_eq hall hfs_sz
      let L' := ipcAndList (L.map (ac0ToIPC τ))
      let R' := ipcOrList (R.map (ac0ToIPC τ))
      let Fs := ipcOrList (fs.map (ac0ToIPC τ))
      have hL'_sz : L'.size ≤ 4 * (B * S_max) + 3 := ac0List_ipcAnd_le τ B S_max hτ hB hL
      have hR'_sz : R'.size ≤ 4 * (B * S_max) + 1 := ac0List_ipcOr_le τ B S_max hτ hB hR
      have hFs_sz : Fs.size ≤ 4 * (B * S_max) + 1 :=
        ac0List_ipcOr_le τ B S_max hτ hB (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega)
      let uc := cfUncurry Γ Fs L' R'
      have huc_sz : cfMaxSizeBound uc M :=
        cfMaxSizeBound.mono (by omega) (cfUncurry_maxSize Γ Fs L' R')
      let r2 := cfSpliceUnary r1.1 (r1.1.steps.length - 1) (Nat.sub_lt r1.2.1 Nat.one_pos)
        r1.2.2.1 uc huc_sz (by simp only [IPCForm.size]; omega)
      exact ⟨r2.1.retarget r1.1.len_ge r1.1.prefix_eq, r2.2.1,
        by change (cfRun [] r2.1.steps).getD (r2.1.steps.length - 1) .bot = _
           exact r2.2.2.1.trans (seqToIPC_orL τ fs L R),
        by
        have hfl : fs.length ≤ S_max := by
          have := ac0_length_le_sumSize fs
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hs_sz
          omega
        have hmul1 := Nat.mul_le_mul_left 900 hfl
        have hmul2 := Nat.mul_le_mul_left 900 hS_SS
        have h1 := r1.2.2.2
        have h2 := r2.2.2.2
        have huc_l : uc.lines ≤ 225 := cfUncurry_lines Γ Fs L' R'
        simp only [CFAcc.retarget]
        omega⟩

private def compileFregeAux {n : Nat} (cnf : CNF n) (τ : Fin n → IPCForm) (Γ : List IPCForm)
    (hΓ : ∀ c ∈ cnf, seqToIPC τ ⟨[], [clauseToAC02 c]⟩ ∈ Γ)
    (M B S_max : Nat) (hB : 1 ≤ B) (hS_pos : 1 ≤ S_max) (hτ : ∀ v : Fin n, (τ v).size ≤ B)
    (hM : 300000 * (B * S_max) + 150000 ≤ M) :
    (steps : List (AC0FregeStep n)) → (prev : List (AC0Sequent n)) →
    (hv : ac0FregeStepsValid cnf prev steps = true) →
    (hbound : ∀ S ∈ ac0FregeRun prev steps, S.size ≤ S_max) →
    (a : CFAcc Γ M []) → (idxMap : List Nat) →
    (hlen : idxMap.length = prev.length) →
    (hidx_spec : ∀ k < prev.length, idxMap.getD k 0 < a.steps.length ∧
      (cfRun [] a.steps).getD (idxMap.getD k 0) .bot = seqToIPC τ (prev.getD k ⟨[], []⟩)) →
    (hprev_pos : prev ≠ [] → 0 < a.steps.length ∧
      idxMap.getD (prev.length - 1) 0 = a.steps.length - 1) →
      { out : CFAcc Γ M [] × List Nat //
        out.2.length = (ac0FregeRun prev steps).length ∧
        (∀ k < (ac0FregeRun prev steps).length,
          out.2.getD k 0 < out.1.steps.length ∧
          (cfRun [] out.1.steps).getD (out.2.getD k 0) .bot =
            seqToIPC τ ((ac0FregeRun prev steps).getD k ⟨[], []⟩)) ∧
        out.1.steps.length ≤ a.steps.length + steps.length * (30000 * (S_max * S_max)) ∧
        (prev ≠ [] ∨ steps ≠ [] → 0 < out.1.steps.length ∧
          out.2.getD ((ac0FregeRun prev steps).length - 1) 0 = out.1.steps.length - 1) }
  | [] => fun prev _ _ a idxMap hlen hidx_spec hprev_pos =>
      ⟨(a, idxMap), by simp [ac0FregeRun, hlen], hidx_spec, by simp,
        fun h => hprev_pos (h.elim id (fun hf => False.elim (hf rfl)))⟩
  | s :: ss => fun prev hv hbound a idxMap hlen hidx_spec _ =>
      have hv12 : s.isValid cnf prev = true ∧
          ac0FregeStepsValid cnf (prev ++ [s.sequent]) ss = true := by
        simpa only [ac0FregeStepsValid, Bool.and_eq_true] using hv
      have hs_sz : s.sequent.size ≤ S_max :=
        hbound s.sequent (mem_ac0FregeRun_of_mem_prev ss (prev ++ [s.sequent]) (by simp))
      have hprev_sz : ∀ S ∈ prev, S.size ≤ S_max := fun S hS =>
        hbound S (mem_ac0FregeRun_of_mem_prev ss (prev ++ [s.sequent]) (List.mem_append_left _ hS))
      let r := compileFregeStep cnf τ Γ hΓ M B S_max hB hS_pos hτ hM prev idxMap a hidx_spec
        s hv12.1 hs_sz hprev_sz
      let r' : CFAcc Γ M [] :=
        r.1.retarget (Nat.zero_le _) (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
      let prev' := prev ++ [s.sequent]
      let idxMap' := idxMap ++ [r.1.steps.length - 1]
      have hlen' : idxMap'.length = prev'.length := by simp [idxMap', prev', hlen]
      have hidx' : ∀ k < prev'.length, idxMap'.getD k 0 < r'.steps.length ∧
          (cfRun [] r'.steps).getD (idxMap'.getD k 0) .bot = seqToIPC τ (prev'.getD k ⟨[], []⟩) := by
        intro k hk
        simp only [prev', List.length_append, List.length_singleton] at hk
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · have hpre := hidx_spec k hlt
          have hid : idxMap'.getD k 0 = idxMap.getD k 0 := by
            simp [idxMap', List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hlt)]
          have hpv : prev'.getD k ⟨[], []⟩ = prev.getD k ⟨[], []⟩ := by
            simp [prev', List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          rw [hid, hpv]
          exact ⟨Nat.lt_of_lt_of_le hpre.1 r.1.len_ge,
            by dsimp only [r', CFAcc.retarget]; rw [r.1.prefix_eq _ hpre.1, hpre.2]⟩
        · have hid : idxMap'.getD prev.length 0 = r.1.steps.length - 1 := by
            simp [idxMap', hlen, List.getD_eq_getElem?_getD]
          have hpv : prev'.getD prev.length ⟨[], []⟩ = s.sequent := by
            simp [prev', List.getD_eq_getElem?_getD]
          rw [hid, hpv]
          exact ⟨Nat.sub_lt r.2.1 Nat.one_pos, r.2.2.1⟩
      have hprev'_pos : prev' ≠ [] → 0 < r'.steps.length ∧
          idxMap'.getD (prev'.length - 1) 0 = r'.steps.length - 1 := fun _ =>
        ⟨r.2.1, by
          dsimp only [r', CFAcc.retarget]
          simp [idxMap', prev', hlen, List.getD_eq_getElem?_getD]⟩
      let ih := compileFregeAux cnf τ Γ hΓ M B S_max hB hS_pos hτ hM ss prev' hv12.2 hbound
        r' idxMap' hlen' hidx' hprev'_pos
      have hlen_tot : ih.1.1.steps.length ≤
          a.steps.length + (s :: ss).length * (30000 * (S_max * S_max)) := by
        have h1 := r.2.2.2
        have h2 := ih.2.2.2.1
        dsimp only [r', CFAcc.retarget] at h2
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      ⟨ih.1, ih.2.1, ih.2.2.1, hlen_tot,
        fun _ => ih.2.2.2.2 (Or.inl (by simp [prev']))⟩

/-- **Polynomial Simulation of Gentzen/PK (`FregeDerivation`) by Hilbert `ClassicalFrege`:**
Any `FregeDerivation cnf target` translates constructively under atom substitution `τ` (bounded by
`B ≥ 1`) into `ClassicalFrege Γ (seqToIPC τ target)` with lines `≤ 30000 * π.symbolSize ^ 3` and
polynomial `symbolSize`. -/
def fregeDerivation_to_classicalFrege {n : Nat} {cnf : CNF n} {target : AC0Sequent n}
    (τ : Fin n → IPCForm) (Γ : List IPCForm)
    (hΓ : ∀ c ∈ cnf, seqToIPC τ ⟨[], [clauseToAC02 c]⟩ ∈ Γ)
    (B : Nat) (hB : 1 ≤ B) (hτ : ∀ v : Fin n, (τ v).size ≤ B)
    (π : FregeDerivation cnf target) :
    { p : ClassicalFrege Γ (seqToIPC τ target) //
      p.lines ≤ 30000 * π.symbolSize ^ 3 ∧
      cfMaxSizeBound p (300000 * (B * π.symbolSize) + 150000) ∧
      p.symbolSize ≤ (30000 * π.symbolSize ^ 3) * (300000 * (B * π.symbolSize) + 150000) } := by
  let S_max := π.symbolSize
  let M := 300000 * (B * S_max) + 150000
  have hS_pos : 1 ≤ S_max := by simp [S_max, FregeDerivation.symbolSize]
  have hbound : ∀ S ∈ ac0FregeRun [] π.steps, S.size ≤ S_max := fun S hS => by
    have := mem_ac0_size_le_foldl hS
    simp only [S_max, FregeDerivation.symbolSize]
    omega
  let a0 := CFAcc.refl (Γ := Γ) (M := M) [] rfl (fun _ h => False.elim (List.not_mem_nil h))
  let out := compileFregeAux cnf τ Γ hΓ M B S_max hB hS_pos hτ (le_refl M) π.steps [] π.valid
    hbound a0 [] rfl (fun _ h => False.elim (Nat.not_lt_zero _ h))
    (fun h => False.elim (h rfl))
  have hne_info := out.2.2.2.2 (Or.inr π.nonempty)
  have hne : out.1.1.steps ≠ [] := List.ne_nil_of_length_pos hne_info.1
  have hrun_len : (ac0FregeRun [] π.steps).length = π.steps.length := by
    rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
  have hpos_steps : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (ac0FregeRun [] π.steps).length := by omega
  have hspec := out.2.2.1 (π.steps.length - 1) hlt
  have hlast_idx : out.1.2.getD (π.steps.length - 1) 0 = out.1.1.steps.length - 1 := by
    simpa [hrun_len] using hne_info.2
  have hlast_form : (cfRun [] out.1.1.steps).getD (out.1.1.steps.length - 1) .bot =
      seqToIPC τ target := by
    have hf := hspec.2
    rw [hlast_idx] at hf
    rw [hf, π.last_eq]
  let p : ClassicalFrege Γ (seqToIPC τ target) :=
    { steps := out.1.1.steps
      valid := out.1.1.valid
      nonempty := hne
      last_form := hlast_form }
  have hlen_steps : π.steps.length ≤ S_max := by
    have := length_le_ac0_foldl (ac0FregeRun [] π.steps)
    rw [hrun_len] at this
    simp only [S_max, FregeDerivation.symbolSize]
    omega
  have hp_lines : p.lines ≤ 30000 * π.symbolSize ^ 3 := by
    have hsteps_l : out.1.1.steps.length ≤ π.steps.length * (30000 * (π.symbolSize * π.symbolSize)) := by
      dsimp only [S_max] at out
      simpa [a0, CFAcc.refl] using out.2.2.2.1
    have hsteps_l' : out.1.1.steps.length ≤ π.symbolSize * (30000 * (π.symbolSize * π.symbolSize)) :=
      Nat.le_trans hsteps_l (Nat.mul_le_mul_right _ hlen_steps)
    have hpow : π.symbolSize * (30000 * (π.symbolSize * π.symbolSize)) = 30000 * π.symbolSize ^ 3 := by
      ring
    dsimp only [p, ClassicalFrege.lines]
    omega
  have hp_sz : cfMaxSizeBound p M := out.1.1.size_le
  have hsym := ClassicalFrege.symbolSize_le_mul p M hp_sz
  exact ⟨p, hp_lines, hp_sz, Nat.le_trans hsym (Nat.mul_le_mul_right M hp_lines)⟩

/-- Specialize `fregeDerivation_to_classicalFrege` on a `FregeRefutation cnf` (`target = ⟨[], []⟩`)
to obtain a direct derivation of `IPCForm.bot` (`⊥`). -/
def fregeRefutation_to_classicalFrege_bot {n : Nat} {cnf : CNF n}
    (τ : Fin n → IPCForm) (Γ : List IPCForm)
    (hΓ : ∀ c ∈ cnf, seqToIPC τ ⟨[], [clauseToAC02 c]⟩ ∈ Γ)
    (B : Nat) (hB : 1 ≤ B) (hτ : ∀ v : Fin n, (τ v).size ≤ B)
    (π : FregeRefutation cnf) :
    { p : ClassicalFrege Γ .bot //
      p.lines ≤ 30000 * π.symbolSize ^ 3 + 6 ∧
      cfMaxSizeBound p (300000 * (B * π.symbolSize) + 150000) ∧
      p.symbolSize ≤ (30000 * π.symbolSize ^ 3 + 6) * (300000 * (B * π.symbolSize) + 150000) } :=
  let r := fregeDerivation_to_classicalFrege τ Γ hΓ B hB hτ π
  let r' : ClassicalFrege Γ (.imp ipcTop .bot) := r.1.castGoal (seqToIPC_nil_nil τ)
  let pBot : ClassicalFrege Γ .bot := cfMP r' (cfTop Γ)
  have hpBot_lines : pBot.lines ≤ 30000 * π.symbolSize ^ 3 + 6 := by
    have h1 := r.2.1
    dsimp only [pBot, r']
    rw [cfMP_lines, cfCastGoal_lines, cfTop_lines]
    omega
  have hpBot_sz : cfMaxSizeBound pBot (300000 * (B * π.symbolSize) + 150000) :=
    cfMP_maxSize (cfCastGoal_maxSize _ r.2.2.1) (cfTop_maxSize Γ (by omega))
  ⟨pBot, hpBot_lines, hpBot_sz,
    Nat.le_trans (ClassicalFrege.symbolSize_le_mul pBot _ hpBot_sz) (Nat.mul_le_mul_right _ hpBot_lines)⟩

end PNP.IntuitionisticFrege

