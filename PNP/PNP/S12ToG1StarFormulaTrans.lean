import PNP.S12ToG1StarTermTrans

/-!
# Recursive Bounded-Arithmetic Formula Translation (`BussForm` / `Σ₁ᵇ` → `QForm`)

This module compiles atomic `PV₁` equalities/inequalities and arbitrary bounded-arithmetic
formulas (`BussForm ctx`, `PV1SharpFormula ctx`, `Sigma1bFormula ctx`) into polarity-indexed
quantified propositional formulas (`translateBussFormPol`, `translateBussForm`,
`translateBussFormNeg`, `translateSigma1b`), proving:

1. Quantifier-rank preservation (`IsSigma1b → IsSigmaQ 1`, `IsSigma0b → IsPiQ 1`).
2. Exact syntactic commutation with free-variable substitution (`substFVar_translateBussFormPol`)
   and first-order variable renaming (`translateBussFormPol_rename`).
3. Constructive polynomial `qSize` envelopes (`qSize_translateBussForm_le_poly`).
4. Exact standard-model truth preservation (`eval_translateBussForm_iff`,
   `eval_translateSigma1b_iff`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.S12ToG1Star

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.QuantifiedFregeG
open PNP.S12FreeCutElimination
open PNP.KPTStudentTeacherAndT12PLS hiding evalTermPure bitLenTerm bitLen_le_self

/-! ## Section 1: Atomic Predicate Circuits & Recursive Formula Translation (`translateBussForm`) -/

/-- Compile an atomic equality `t₁ = t₂` over `env` into a single `QCircuit` and output wire. -/
def compileEqCircuit {ctx : Nat} (m : Fin ctx → Nat) (env : ∀ i : Fin ctx, BitVecQ (m i))
    (t₁ t₂ : PV1Term false ctx) : QCircuit × Nat :=
  let r₁ := compileTerm QCircuit.empty m env t₁
  let r₂ := compileTerm r₁.circuit m env t₂
  let h1 := r₁.circuit.size_le_of_extends r₂.ext
  let rEq := addBvEqFlex r₂.circuit r₁.wires r₂.wires
    (fun j => Nat.lt_of_lt_of_le (r₁.lt j) h1) r₂.lt
  (rEq.circuit, rEq.wire)

/-- Compile an atomic inequality `t₁ ≤ t₂` over `env` into a single `QCircuit` and output wire. -/
def compileLeCircuit {ctx : Nat} (m : Fin ctx → Nat) (env : ∀ i : Fin ctx, BitVecQ (m i))
    (t₁ t₂ : PV1Term false ctx) : QCircuit × Nat :=
  let r₁ := compileTerm QCircuit.empty m env t₁
  let r₂ := compileTerm r₁.circuit m env t₂
  let h1 := r₁.circuit.size_le_of_extends r₂.ext
  let rLe := addBvLeFlex r₂.circuit r₁.wires r₂.wires
    (fun j => Nat.lt_of_lt_of_le (r₁.lt j) h1) r₂.lt
  (rLe.circuit, rLe.wire)

/-- Polynomial gate-count envelope for an atomic equality or inequality circuit. -/
def atomCircuitPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  ((termSizePoly t₁).add (termSizePoly t₂)).add
    (((PolyBound.const 6).mul ((termBitPoly t₁).max (termBitPoly t₂))).add (PolyBound.const 2))

/-- Complete specification of `compileEqCircuit`. -/
theorem compileEqCircuit_spec (ρ : Nat → Bool) {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hQF : ∀ i, BitVecQFree (env i))
    (t₁ t₂ : PV1Term false ctx) :
    let (c, out) := compileEqCircuit m env t₁ t₂
    out < c.size ∧
    c.size ≤ (atomCircuitPoly t₁ t₂).eval (maxBitBound m) ∧
    c.inputsQFree = true ∧
    c.maxFVar ≤ envMaxFVar m env ∧
    c.maxLeafSize ≤ envMaxQSize m env ∧
    (c.evalWire ρ out = true ↔
      evalTermPure (fun i => bvEval ρ (env i)) t₁ = evalTermPure (fun i => bvEval ρ (env i)) t₂) := by
  dsimp only [compileEqCircuit, atomCircuitPoly]
  let r₁ := compileTerm QCircuit.empty m env t₁
  have h₁ := compileTerm_spec ρ m env hQF t₁ QCircuit.empty
  let r₂ := compileTerm r₁.circuit m env t₂
  have h₂ := compileTerm_spec ρ m env hQF t₂ r₁.circuit
  let hSz := r₁.circuit.size_le_of_extends r₂.ext
  let rEq := addBvEqFlex r₂.circuit r₁.wires r₂.wires
    (fun j => Nat.lt_of_lt_of_le (r₁.lt j) hSz) r₂.lt
  have hEq := addBvEqFlex_spec r₂.circuit ρ r₁.wires r₂.wires
    (fun j => Nat.lt_of_lt_of_le (r₁.lt j) hSz) r₂.lt
  have hPres := r₂.circuit.logicExtends_preserves rEq.ext
  have hW1 := termWidth_le_poly m t₁
  have hW2 := termWidth_le_poly m t₂
  have hMaxW : Nat.max (termWidth m t₁) (termWidth m t₂) ≤
      ((termBitPoly t₁).max (termBitPoly t₂)).eval (maxBitBound m) :=
    Nat.max_le.mpr
      ⟨Nat.le_trans hW1 (PolyBound.le_eval_max_left _ _ _),
       Nat.le_trans hW2 (PolyBound.le_eval_max_right _ _ _)⟩
  have h12 := PolyBound.le_eval_add (termSizePoly t₁) (termSizePoly t₂) (maxBitBound m)
  have h6 : 6 * Nat.max (termWidth m t₁) (termWidth m t₂) ≤
      ((PolyBound.const 6).mul ((termBitPoly t₁).max (termBitPoly t₂))).eval (maxBitBound m) := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]; omega
  have h62 := PolyBound.le_eval_add
    ((PolyBound.const 6).mul ((termBitPoly t₁).max (termBitPoly t₂))) (PolyBound.const 2)
    (maxBitBound m)
  have hAll := PolyBound.le_eval_add ((termSizePoly t₁).add (termSizePoly t₂))
    (((PolyBound.const 6).mul ((termBitPoly t₁).max (termBitPoly t₂))).add (PolyBound.const 2))
    (maxBitBound m)
  simp only [PolyBound.eval_const] at h62
  have hEmptySz : QCircuit.empty.size = 0 := rfl
  have hEmptyFV : QCircuit.empty.maxFVar = 0 := rfl
  have hEmptyLf : QCircuit.empty.maxLeafSize = 1 := rfl
  have hEnvLf : 1 ≤ envMaxQSize m env := by
    have hgen : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ i : Fin k, BitVecQ (m' i)),
        1 ≤ envMaxQSize m' e := by
      intro k
      induction k with
      | zero => intro _ _; exact Nat.le_refl 1
      | succ k' ih => intro m' e; exact Nat.le_trans (one_le_maxQSizeBitVec (e 0)) (Nat.le_max_left _ _)
    exact hgen m env
  have h1Sz : r₁.circuit.size ≤ (termSizePoly t₁).eval (maxBitBound m) := by
    have h1 := h₁.1
    change r₁.circuit.size ≤ QCircuit.empty.size + (termSizePoly t₁).eval (maxBitBound m) at h1
    omega
  have h2Sz : r₂.circuit.size ≤ r₁.circuit.size + (termSizePoly t₂).eval (maxBitBound m) := h₂.1
  have hEqSz : rEq.circuit.size =
      r₂.circuit.size + 6 * Nat.max (termWidth m t₁) (termWidth m t₂) + 2 := hEq.1
  refine ⟨rEq.lt, ?_, ?_, ?_, ?_, ?_⟩
  · change rEq.circuit.size ≤ _; omega
  · rw [hPres.1]; exact h₂.2.2.1 (h₁.2.2.1 rfl)
  · rw [hPres.2.1]
    exact Nat.le_trans h₂.2.2.2.1
      (Nat.max_le.mpr ⟨Nat.le_trans h₁.2.2.2.1
        (Nat.max_le.mpr ⟨Nat.zero_le _, Nat.le_refl _⟩), Nat.le_refl _⟩)
  · rw [hPres.2.2]
    exact Nat.le_trans h₂.2.2.2.2
      (Nat.max_le.mpr ⟨Nat.le_trans h₁.2.2.2.2
        (Nat.max_le.mpr ⟨hEnvLf, Nat.le_refl _⟩), Nat.le_refl _⟩)
  · rw [hEq.2, bvEvalWires_of_extends r₂.ext ρ r₁.wires r₁.lt, h₁.2.1, h₂.2.1, decide_eq_true_iff]

/-- Complete specification of `compileLeCircuit`. -/
theorem compileLeCircuit_spec (ρ : Nat → Bool) {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hQF : ∀ i, BitVecQFree (env i))
    (t₁ t₂ : PV1Term false ctx) :
    let (c, out) := compileLeCircuit m env t₁ t₂
    out < c.size ∧
    c.size ≤ (atomCircuitPoly t₁ t₂).eval (maxBitBound m) ∧
    c.inputsQFree = true ∧
    c.maxFVar ≤ envMaxFVar m env ∧
    c.maxLeafSize ≤ envMaxQSize m env ∧
    (c.evalWire ρ out = true ↔
      evalTermPure (fun i => bvEval ρ (env i)) t₁ ≤ evalTermPure (fun i => bvEval ρ (env i)) t₂) := by
  dsimp only [compileLeCircuit, atomCircuitPoly]
  let r₁ := compileTerm QCircuit.empty m env t₁
  have h₁ := compileTerm_spec ρ m env hQF t₁ QCircuit.empty
  let r₂ := compileTerm r₁.circuit m env t₂
  have h₂ := compileTerm_spec ρ m env hQF t₂ r₁.circuit
  let hSz := r₁.circuit.size_le_of_extends r₂.ext
  let rLe := addBvLeFlex r₂.circuit r₁.wires r₂.wires
    (fun j => Nat.lt_of_lt_of_le (r₁.lt j) hSz) r₂.lt
  have hLe := addBvLeFlex_spec r₂.circuit ρ r₁.wires r₂.wires
    (fun j => Nat.lt_of_lt_of_le (r₁.lt j) hSz) r₂.lt
  have hPres := r₂.circuit.logicExtends_preserves rLe.ext
  have hW1 := termWidth_le_poly m t₁
  have hW2 := termWidth_le_poly m t₂
  have hMaxW : Nat.max (termWidth m t₁) (termWidth m t₂) ≤
      ((termBitPoly t₁).max (termBitPoly t₂)).eval (maxBitBound m) :=
    Nat.max_le.mpr
      ⟨Nat.le_trans hW1 (PolyBound.le_eval_max_left _ _ _),
       Nat.le_trans hW2 (PolyBound.le_eval_max_right _ _ _)⟩
  have h12 := PolyBound.le_eval_add (termSizePoly t₁) (termSizePoly t₂) (maxBitBound m)
  have h6 : 5 * Nat.max (termWidth m t₁) (termWidth m t₂) ≤
      ((PolyBound.const 6).mul ((termBitPoly t₁).max (termBitPoly t₂))).eval (maxBitBound m) := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]; omega
  have h62 := PolyBound.le_eval_add
    ((PolyBound.const 6).mul ((termBitPoly t₁).max (termBitPoly t₂))) (PolyBound.const 2)
    (maxBitBound m)
  have hAll := PolyBound.le_eval_add ((termSizePoly t₁).add (termSizePoly t₂))
    (((PolyBound.const 6).mul ((termBitPoly t₁).max (termBitPoly t₂))).add (PolyBound.const 2))
    (maxBitBound m)
  simp only [PolyBound.eval_const] at h62
  have hEmptySz : QCircuit.empty.size = 0 := rfl
  have hEmptyFV : QCircuit.empty.maxFVar = 0 := rfl
  have hEmptyLf : QCircuit.empty.maxLeafSize = 1 := rfl
  have hEnvLf : 1 ≤ envMaxQSize m env := by
    have hgen : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ i : Fin k, BitVecQ (m' i)),
        1 ≤ envMaxQSize m' e := by
      intro k
      induction k with
      | zero => intro _ _; exact Nat.le_refl 1
      | succ k' ih => intro m' e; exact Nat.le_trans (one_le_maxQSizeBitVec (e 0)) (Nat.le_max_left _ _)
    exact hgen m env
  have h1Sz : r₁.circuit.size ≤ (termSizePoly t₁).eval (maxBitBound m) := by
    have h1 := h₁.1
    change r₁.circuit.size ≤ QCircuit.empty.size + (termSizePoly t₁).eval (maxBitBound m) at h1
    omega
  have h2Sz : r₂.circuit.size ≤ r₁.circuit.size + (termSizePoly t₂).eval (maxBitBound m) := h₂.1
  have hLeSz : rLe.circuit.size =
      r₂.circuit.size + 5 * Nat.max (termWidth m t₁) (termWidth m t₂) + 2 := hLe.1
  refine ⟨rLe.lt, ?_, ?_, ?_, ?_, ?_⟩
  · change rLe.circuit.size ≤ _; omega
  · rw [hPres.1]; exact h₂.2.2.1 (h₁.2.2.1 rfl)
  · rw [hPres.2.1]
    exact Nat.le_trans h₂.2.2.2.1
      (Nat.max_le.mpr ⟨Nat.le_trans h₁.2.2.2.1
        (Nat.max_le.mpr ⟨Nat.zero_le _, Nat.le_refl _⟩), Nat.le_refl _⟩)
  · rw [hPres.2.2]
    exact Nat.le_trans h₂.2.2.2.2
      (Nat.max_le.mpr ⟨Nat.le_trans h₁.2.2.2.2
        (Nat.max_le.mpr ⟨hEnvLf, Nat.le_refl _⟩), Nat.le_refl _⟩)
  · rw [hLe.2, bvEvalWires_of_extends r₂.ext ρ r₁.wires r₁.lt, h₁.2.1, h₂.2.1, decide_eq_true_iff]

private theorem compileTerm_wires_congr {c₁ c₂ : QCircuit} (hc : c₁ = c₂)
    {ctx : Nat} (m : Fin ctx → Nat) (env : ∀ i : Fin ctx, BitVecQ (m i))
    (t : PV1Term false ctx) :
    (compileTerm c₁ m env t).wires = (compileTerm c₂ m env t).wires := by
  subst hc; rfl

/-- Exact syntactic invariance of `compileEqCircuit` under variable renaming. -/
theorem compileEqCircuit_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (m : Fin ctx₂ → Nat) (env : ∀ i : Fin ctx₂, BitVecQ (m i))
    (t₁ t₂ : PV1Term false ctx₁) :
    compileEqCircuit m env (t₁.rename r) (t₂.rename r) =
      compileEqCircuit (fun i => m (r i)) (fun i => env (r i)) t₁ t₂ := by
  dsimp only [compileEqCircuit]
  have h1 := compileTerm_rename r m env t₁ QCircuit.empty
  have h2 := compileTerm_rename r m env t₂
    (compileTerm QCircuit.empty (fun i => m (r i)) (fun i => env (r i)) t₁).circuit
  have hw1 := termWidth_rename r m t₁
  have hw2 := termWidth_rename r m t₂
  have hGen : ∀ (w1a w1b w2a w2b : Nat) (h1w : w1a = w1b) (h2w : w2a = w2b)
      (ca cb : QCircuit) (hc : ca = cb)
      (ua : Fin w1a → Nat) (ub : Fin w1b → Nat) (va : Fin w2a → Nat) (vb : Fin w2b → Nat)
      (hu : ∀ j ha hb, ua ⟨j, ha⟩ = ub ⟨j, hb⟩) (hv : ∀ j ha hb, va ⟨j, ha⟩ = vb ⟨j, hb⟩)
      (hua : ∀ j, ua j < ca.size) (hub : ∀ j, ub j < cb.size)
      (hva : ∀ j, va j < ca.size) (hvb : ∀ j, vb j < cb.size),
      ((addBvEqFlex ca ua va hua hva).circuit, (addBvEqFlex ca ua va hua hva).wire) =
        ((addBvEqFlex cb ub vb hub hvb).circuit, (addBvEqFlex cb ub vb hub hvb).wire) := by
    intro w1a w1b w2a w2b h1w h2w ca cb hc ua ub va vb hu hv hua hub hva hvb
    subst h1w; subst h2w; subst hc
    have hueq : ua = ub := by funext ⟨j, hj⟩; exact hu j hj hj
    have hveq : va = vb := by funext ⟨j, hj⟩; exact hv j hj hj
    subst hueq; subst hveq; rfl
  let r1a := compileTerm QCircuit.empty m env (t₁.rename r)
  let r1b := compileTerm QCircuit.empty (fun i => m (r i)) (fun i => env (r i)) t₁
  let r2a := compileTerm r1a.circuit m env (t₂.rename r)
  let r2b := compileTerm r1b.circuit (fun i => m (r i)) (fun i => env (r i)) t₂
  have hr2c : r2a.circuit = r2b.circuit := by
    dsimp only [r2a, r2b]; rw [h1.1]; exact h2.1
  have hr2w : ∀ j ha hb, r2a.wires ⟨j, ha⟩ = r2b.wires ⟨j, hb⟩ := by
    intro j ha hb
    dsimp only [r2a, r2b]
    have hCast : (compileTerm r1a.circuit m env (t₂.rename r)).wires ⟨j, ha⟩ =
        (compileTerm r1b.circuit m env (t₂.rename r)).wires ⟨j, ha⟩ :=
      congrFun (compileTerm_wires_congr h1.1 m env (t₂.rename r)) ⟨j, ha⟩
    exact hCast.trans (h2.2 j ha hb)
  exact hGen _ _ _ _ hw1 hw2 r2a.circuit r2b.circuit hr2c r1a.wires r1b.wires r2a.wires r2b.wires
    h1.2 hr2w _ _ _ _

/-- Exact syntactic invariance of `compileLeCircuit` under variable renaming. -/
theorem compileLeCircuit_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (m : Fin ctx₂ → Nat) (env : ∀ i : Fin ctx₂, BitVecQ (m i))
    (t₁ t₂ : PV1Term false ctx₁) :
    compileLeCircuit m env (t₁.rename r) (t₂.rename r) =
      compileLeCircuit (fun i => m (r i)) (fun i => env (r i)) t₁ t₂ := by
  dsimp only [compileLeCircuit]
  have h1 := compileTerm_rename r m env t₁ QCircuit.empty
  have h2 := compileTerm_rename r m env t₂
    (compileTerm QCircuit.empty (fun i => m (r i)) (fun i => env (r i)) t₁).circuit
  have hw1 := termWidth_rename r m t₁
  have hw2 := termWidth_rename r m t₂
  have hGen : ∀ (w1a w1b w2a w2b : Nat) (h1w : w1a = w1b) (h2w : w2a = w2b)
      (ca cb : QCircuit) (hc : ca = cb)
      (ua : Fin w1a → Nat) (ub : Fin w1b → Nat) (va : Fin w2a → Nat) (vb : Fin w2b → Nat)
      (hu : ∀ j ha hb, ua ⟨j, ha⟩ = ub ⟨j, hb⟩) (hv : ∀ j ha hb, va ⟨j, ha⟩ = vb ⟨j, hb⟩)
      (hua : ∀ j, ua j < ca.size) (hub : ∀ j, ub j < cb.size)
      (hva : ∀ j, va j < ca.size) (hvb : ∀ j, vb j < cb.size),
      ((addBvLeFlex ca ua va hua hva).circuit, (addBvLeFlex ca ua va hua hva).wire) =
        ((addBvLeFlex cb ub vb hub hvb).circuit, (addBvLeFlex cb ub vb hub hvb).wire) := by
    intro w1a w1b w2a w2b h1w h2w ca cb hc ua ub va vb hu hv hua hub hva hvb
    subst h1w; subst h2w; subst hc
    have hueq : ua = ub := by funext ⟨j, hj⟩; exact hu j hj hj
    have hveq : va = vb := by funext ⟨j, hj⟩; exact hv j hj hj
    subst hueq; subst hveq; rfl
  let r1a := compileTerm QCircuit.empty m env (t₁.rename r)
  let r1b := compileTerm QCircuit.empty (fun i => m (r i)) (fun i => env (r i)) t₁
  let r2a := compileTerm r1a.circuit m env (t₂.rename r)
  let r2b := compileTerm r1b.circuit (fun i => m (r i)) (fun i => env (r i)) t₂
  have hr2c : r2a.circuit = r2b.circuit := by
    dsimp only [r2a, r2b]; rw [h1.1]; exact h2.1
  have hr2w : ∀ j ha hb, r2a.wires ⟨j, ha⟩ = r2b.wires ⟨j, hb⟩ := by
    intro j ha hb
    dsimp only [r2a, r2b]
    have hCast : (compileTerm r1a.circuit m env (t₂.rename r)).wires ⟨j, ha⟩ =
        (compileTerm r1b.circuit m env (t₂.rename r)).wires ⟨j, ha⟩ :=
      congrFun (compileTerm_wires_congr h1.1 m env (t₂.rename r)) ⟨j, ha⟩
    exact hCast.trans (h2.2 j ha hb)
  exact hGen _ _ _ _ hw1 hw2 r2a.circuit r2b.circuit hr2c r1a.wires r1b.wires r2a.wires r2b.wires
    h1.2 hr2w _ _ _ _

/-- `compileEqCircuit` commutes with `QCircuit.mapLeaves f`. -/
theorem compileEqCircuit_mapLeaves (f : QForm → QForm) {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (t₁ t₂ : PV1Term false ctx) :
    compileEqCircuit m (fun i j => f (env i j)) t₁ t₂ =
      ((compileEqCircuit m env t₁ t₂).1.mapLeaves f, (compileEqCircuit m env t₁ t₂).2) := by
  dsimp only [compileEqCircuit]
  have h1 := compileTerm_mapLeaves f m env t₁ QCircuit.empty
  have h2 := compileTerm_mapLeaves f m env t₂ (compileTerm QCircuit.empty m env t₁).circuit
  let r1a := compileTerm QCircuit.empty m (fun i j => f (env i j)) t₁
  let r1b := compileTerm QCircuit.empty m env t₁
  let r2a := compileTerm r1a.circuit m (fun i j => f (env i j)) t₂
  let r2b := compileTerm r1b.circuit m env t₂
  have h1c : r1a.circuit = r1b.circuit.mapLeaves f := h1.1
  have h1w : r1a.wires = r1b.wires := h1.2
  have hr2c : r2a.circuit = r2b.circuit.mapLeaves f := by
    dsimp only [r2a, r2b]; rw [h1c]; exact h2.1
  have hr2w : r2a.wires = r2b.wires := by
    dsimp only [r2a, r2b]
    exact (compileTerm_wires_congr h1c m (fun i j => f (env i j)) t₂).trans h2.2
  have hGen : ∀ (ca cb : QCircuit) (hc : ca = cb.mapLeaves f)
      (ua ub : Fin (termWidth m t₁) → Nat) (hu : ua = ub)
      (va vb : Fin (termWidth m t₂) → Nat) (hv : va = vb)
      (hua : ∀ j, ua j < ca.size) (hub : ∀ j, ub j < cb.size)
      (hva : ∀ j, va j < ca.size) (hvb : ∀ j, vb j < cb.size),
      ((addBvEqFlex ca ua va hua hva).circuit, (addBvEqFlex ca ua va hua hva).wire) =
        ((addBvEqFlex cb ub vb hub hvb).circuit.mapLeaves f, (addBvEqFlex cb ub vb hub hvb).wire) := by
    intro ca cb hc ua ub hu va vb hv hua hub hva hvb
    subst hc; subst hu; subst hv
    let inWs : Fin 2 → Nat := Fin.cases (termWidth m t₁) (fun _ => termWidth m t₂)
    let args : ∀ i : Fin 2, Fin (inWs i) → Nat :=
      Fin.cases (motive := fun i => Fin (inWs i) → Nat) ua (fun _ => va)
    let hin : ∀ (i : Fin 2) (j : Fin (inWs i)), args i j < cb.size := fun i j => by
      cases i using Fin.cases with
      | zero => exact hub j
      | succ _ => exact hvb j
    have hCF := compileFunc_mapLeaves f .eqB cb args hin
    have hEq1 : (compileFunc cb .eqB args hin).circuit =
        (addBvEqFlex cb ua va hub hvb).circuit := rfl
    have hEq2 : (compileFunc (cb.mapLeaves f) .eqB args
          (fun i j => by rw [QCircuit.size_mapLeaves]; exact hin i j)).circuit =
        (addBvEqFlex (cb.mapLeaves f) ua va hua hva).circuit := rfl
    exact Prod.ext (by rw [← hEq2, ← hEq1]; exact hCF.1) (congrFun hCF.2 (⟨0, Nat.zero_lt_one⟩ : Fin 1))
  exact hGen r2a.circuit r2b.circuit hr2c r1a.wires r1b.wires h1w r2a.wires r2b.wires hr2w _ _ _ _

/-- `compileLeCircuit` commutes with `QCircuit.mapLeaves f`. -/
theorem compileLeCircuit_mapLeaves (f : QForm → QForm) {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (t₁ t₂ : PV1Term false ctx) :
    compileLeCircuit m (fun i j => f (env i j)) t₁ t₂ =
      ((compileLeCircuit m env t₁ t₂).1.mapLeaves f, (compileLeCircuit m env t₁ t₂).2) := by
  dsimp only [compileLeCircuit]
  have h1 := compileTerm_mapLeaves f m env t₁ QCircuit.empty
  have h2 := compileTerm_mapLeaves f m env t₂ (compileTerm QCircuit.empty m env t₁).circuit
  let r1a := compileTerm QCircuit.empty m (fun i j => f (env i j)) t₁
  let r1b := compileTerm QCircuit.empty m env t₁
  let r2a := compileTerm r1a.circuit m (fun i j => f (env i j)) t₂
  let r2b := compileTerm r1b.circuit m env t₂
  have h1c : r1a.circuit = r1b.circuit.mapLeaves f := h1.1
  have h1w : r1a.wires = r1b.wires := h1.2
  have hr2c : r2a.circuit = r2b.circuit.mapLeaves f := by
    dsimp only [r2a, r2b]; rw [h1c]; exact h2.1
  have hr2w : r2a.wires = r2b.wires := by
    dsimp only [r2a, r2b]
    exact (compileTerm_wires_congr h1c m (fun i j => f (env i j)) t₂).trans h2.2
  have hGen : ∀ (ca cb : QCircuit) (hc : ca = cb.mapLeaves f)
      (ua ub : Fin (termWidth m t₁) → Nat) (hu : ua = ub)
      (va vb : Fin (termWidth m t₂) → Nat) (hv : va = vb)
      (hua : ∀ j, ua j < ca.size) (hub : ∀ j, ub j < cb.size)
      (hva : ∀ j, va j < ca.size) (hvb : ∀ j, vb j < cb.size),
      ((addBvLeFlex ca ua va hua hva).circuit, (addBvLeFlex ca ua va hua hva).wire) =
        ((addBvLeFlex cb ub vb hub hvb).circuit.mapLeaves f, (addBvLeFlex cb ub vb hub hvb).wire) := by
    intro ca cb hc ua ub hu va vb hv hua hub hva hvb
    subst hc; subst hu; subst hv
    let inWs : Fin 2 → Nat := Fin.cases (termWidth m t₁) (fun _ => termWidth m t₂)
    let args : ∀ i : Fin 2, Fin (inWs i) → Nat :=
      Fin.cases (motive := fun i => Fin (inWs i) → Nat) ua (fun _ => va)
    let hin : ∀ (i : Fin 2) (j : Fin (inWs i)), args i j < cb.size := fun i j => by
      cases i using Fin.cases with
      | zero => exact hub j
      | succ _ => exact hvb j
    have hCF := compileFunc_mapLeaves f .leB cb args hin
    have hLe1 : (compileFunc cb .leB args hin).circuit =
        (addBvLeFlex cb ua va hub hvb).circuit := rfl
    have hLe2 : (compileFunc (cb.mapLeaves f) .leB args
          (fun i j => by rw [QCircuit.size_mapLeaves]; exact hin i j)).circuit =
        (addBvLeFlex (cb.mapLeaves f) ua va hua hva).circuit := rfl
    exact Prod.ext (by rw [← hLe2, ← hLe1]; exact hCF.1) (congrFun hCF.2 (⟨0, Nat.zero_lt_one⟩ : Fin 1))
  exact hGen r2a.circuit r2b.circuit hr2c r1a.wires r1b.wires h1w r2a.wires r2b.wires hr2w _ _ _ _

/-- Non-recursive polarity-indexed atomic inequality compiler used both for `.le` and for quantifier
guards so `translateBussFormPol` is directly structurally recursive on `BussForm`. -/
def translateLePol (pol : Bool) {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (t₁ t₂ : PV1Term false ctx) : QForm :=
  let res := compileLeCircuit m env t₁ t₂
  if pol then circuitSigma res.1 res.2 else circuitPi res.1 res.2

/-- **Polarity-Indexed Recursive Bounded-Arithmetic Formula Translation (`translateBussFormPol`):**
Compiles any `BussForm ctx` at bit-bounds `m` over quantifier-free bit-vector environment `env`
into a locally closed `QForm`:
- Atomic `=` and `≤` compile to `circuitSigma` (`pol = true`) or `circuitPi` (`pol = false`).
- Propositional connectives recurse, flipping `pol` on negative positions (`neg`, LHS of `impl`).
- Sharply bounded quantifiers `∃ y ≤ |t|` / `∀ y ≤ |t|` expand into polynomial-size disjunctions /
  conjunctions over `y = 0, ..., termWidth m t`.
- Bounded quantifiers `∃ y ≤ t` / `∀ y ≤ t` compile into blocks of propositional quantifiers
  `closeExVars` / `closeVars` over `termWidth m t` fresh witness bits. -/
def translateBussFormPol : Bool → ∀ {ctx : Nat} (m : Fin ctx → Nat),
    (∀ i : Fin ctx, BitVecQ (m i)) → BussForm ctx → QForm
  | _, _, _, _, .bot => .bot
  | _, _, _, _, .top => .top
  | pol, _, m, env, .eq t₁ t₂ =>
      let res := compileEqCircuit m env t₁ t₂
      if pol then circuitSigma res.1 res.2 else circuitPi res.1 res.2
  | pol, _, m, env, .le t₁ t₂ => translateLePol pol m env t₁ t₂
  | pol, _, m, env, .neg φ => .neg (translateBussFormPol (!pol) m env φ)
  | pol, _, m, env, .conj φ ψ =>
      .and (translateBussFormPol pol m env φ) (translateBussFormPol pol m env ψ)
  | pol, _, m, env, .disj φ ψ =>
      .or (translateBussFormPol pol m env φ) (translateBussFormPol pol m env ψ)
  | pol, _, m, env, .impl φ ψ =>
      .imp (translateBussFormPol (!pol) m env φ) (translateBussFormPol pol m env ψ)
  | pol, _, m, env, .exSharp t φ =>
      let W := termWidth m t
      let Wy := bitLen W
      qDisj ((List.range (W + 1)).map fun y =>
        let mY := consBounds Wy m
        let envY := consBitVec (bvConst Wy y) env
        let guard := translateLePol pol mY envY (.var 0) (bitLenTerm (t.rename Fin.succ))
        let body := translateBussFormPol pol mY envY φ
        .and guard body)
  | pol, _, m, env, .allSharp t φ =>
      let W := termWidth m t
      let Wy := bitLen W
      qConj ((List.range (W + 1)).map fun y =>
        let mY := consBounds Wy m
        let envY := consBitVec (bvConst Wy y) env
        let guard := translateLePol (!pol) mY envY (.var 0) (bitLenTerm (t.rename Fin.succ))
        let body := translateBussFormPol pol mY envY φ
        .imp guard body)
  | pol, _, m, env, .exB t φ =>
      let W := termWidth m t
      let base := envMaxFVar m env
      let mY := consBounds W m
      let envY := consBitVec (bvFVars base W) env
      let guard := translateLePol pol mY envY (.var 0) (t.rename Fin.succ)
      let body := translateBussFormPol pol mY envY φ
      closeExVars (varRange base W) (.and guard body)
  | pol, _, m, env, .allB t φ =>
      let W := termWidth m t
      let base := envMaxFVar m env
      let mY := consBounds W m
      let envY := consBitVec (bvFVars base W) env
      let guard := translateLePol (!pol) mY envY (.var 0) (t.rename Fin.succ)
      let body := translateBussFormPol pol mY envY φ
      closeVars (varRange base W) (.imp guard body)

/-- Canonical positive (`Σ^q_1`) propositional translation of a `BussForm` at bit-bounds `m`. -/
def translateBussForm {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx) : QForm :=
  translateBussFormPol true m (stdVarEnv m) φ

/-- Canonical negative (`Π^q_1`) propositional translation of a `BussForm` at bit-bounds `m`. -/
def translateBussFormNeg {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx) : QForm :=
  translateBussFormPol false m (stdVarEnv m) φ

/-- Helper: `IsSigmaQ 1` for `qConj` over a list of `IsSigmaQ 1` formulas. -/
theorem isSigmaQ1_qConj : ∀ fs : List QForm,
    (∀ f ∈ fs, IsSigmaQ 1 f = true) → IsSigmaQ 1 (qConj fs) = true
  | [], _ => rfl
  | f :: fs, hall =>
      isSigmaQ_and_succ (hall f (List.mem_cons_self ..))
        (isSigmaQ1_qConj fs fun g hg => hall g (List.mem_cons_of_mem _ hg))

/-- Helper: `IsSigmaQ 1` for `qDisj` over a list of `IsSigmaQ 1` formulas. -/
theorem isSigmaQ1_qDisj : ∀ fs : List QForm,
    (∀ f ∈ fs, IsSigmaQ 1 f = true) → IsSigmaQ 1 (qDisj fs) = true
  | [], _ => rfl
  | f :: fs, hall =>
      isSigmaQ_or_succ (hall f (List.mem_cons_self ..))
        (isSigmaQ1_qDisj fs fun g hg => hall g (List.mem_cons_of_mem _ hg))

private theorem hasPiRank_succ_and_eq (i : Nat) (φ ψ : QForm) :
    hasPiRank (i + 1) (.and φ ψ) = (hasPiRank (i + 1) φ && hasPiRank (i + 1) ψ) := rfl

private theorem hasPiRank_succ_or_eq (i : Nat) (φ ψ : QForm) :
    hasPiRank (i + 1) (.or φ ψ) = (hasPiRank (i + 1) φ && hasPiRank (i + 1) ψ) := rfl

/-- `IsPiQ (i + 1)` closure under conjunction. -/
theorem isPiQ_and_succ {i : Nat} {φ ψ : QForm}
    (h1 : IsPiQ (i + 1) φ = true) (h2 : IsPiQ (i + 1) ψ = true) :
    IsPiQ (i + 1) (.and φ ψ) = true := by
  simp only [IsPiQ, hasPiRank_succ_and_eq, lcQ, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- `IsPiQ (i + 1)` closure under disjunction. -/
theorem isPiQ_or_succ {i : Nat} {φ ψ : QForm}
    (h1 : IsPiQ (i + 1) φ = true) (h2 : IsPiQ (i + 1) ψ = true) :
    IsPiQ (i + 1) (.or φ ψ) = true := by
  simp only [IsPiQ, hasPiRank_succ_or_eq, lcQ, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- Helper: `IsPiQ 1` for `qConj` over a list of `IsPiQ 1` formulas. -/
theorem isPiQ1_qConj : ∀ fs : List QForm,
    (∀ f ∈ fs, IsPiQ 1 f = true) → IsPiQ 1 (qConj fs) = true
  | [], _ => rfl
  | f :: fs, hall =>
      isPiQ_and_succ (hall f (List.mem_cons_self ..))
        (isPiQ1_qConj fs fun g hg => hall g (List.mem_cons_of_mem _ hg))

/-- Helper: `IsPiQ 1` for `qDisj` over a list of `IsPiQ 1` formulas. -/
theorem isPiQ1_qDisj : ∀ fs : List QForm,
    (∀ f ∈ fs, IsPiQ 1 f = true) → IsPiQ 1 (qDisj fs) = true
  | [], _ => rfl
  | f :: fs, hall =>
      isPiQ_or_succ (hall f (List.mem_cons_self ..))
        (isPiQ1_qDisj fs fun g hg => hall g (List.mem_cons_of_mem _ hg))

private theorem bitVecQFree_consBitVec {ctx w : Nat} {m : Fin ctx → Nat}
    {v : BitVecQ w} {env : ∀ i : Fin ctx, BitVecQ (m i)}
    (hv : BitVecQFree v) (henv : ∀ i, BitVecQFree (env i)) :
    ∀ i : Fin (ctx + 1), BitVecQFree (consBitVec v env i) := fun i => by
  cases i using Fin.cases with
  | zero => exact hv
  | succ j => exact henv j

private theorem lcQ_translateLePol (pol : Bool) {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hQF : ∀ i, BitVecQFree (env i))
    (t₁ t₂ : PV1Term false ctx) :
    lcQ 0 (translateLePol pol m env t₁ t₂) = true := by
  dsimp only [translateLePol]
  have hspec := compileLeCircuit_spec (fun _ => false) m env hQF t₁ t₂
  cases pol
  · exact (Bool.and_eq_true_iff.mp (isPiQ1_circuitPiAt _ _ _ hspec.2.2.1)).2
  · exact (Bool.and_eq_true_iff.mp (isSigmaQ1_circuitSigmaAt _ _ _ hspec.2.2.1)).2

private theorem rank_translateLePol {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hQF : ∀ i, BitVecQFree (env i))
    (t₁ t₂ : PV1Term false ctx) :
    IsSigmaQ 1 (translateLePol true m env t₁ t₂) = true ∧
      IsPiQ 1 (translateLePol false m env t₁ t₂) = true := by
  have hspec := compileLeCircuit_spec (fun _ => false) m env hQF t₁ t₂
  exact ⟨isSigmaQ1_circuitSigmaAt _ _ _ hspec.2.2.1,
    isPiQ1_circuitPiAt _ _ _ hspec.2.2.1⟩

/-- Every `translateBussFormPol` output is locally closed (`lcQ 0 = true`). -/
theorem lcQ_translateBussFormPol :
    ∀ {ctx : Nat} (φ : BussForm ctx) (pol : Bool) (m : Fin ctx → Nat)
      (env : ∀ i : Fin ctx, BitVecQ (m i)),
      (∀ i, BitVecQFree (env i)) →
      lcQ 0 (translateBussFormPol pol m env φ) = true
  | _, .bot, _, _, _, _ | _, .top, _, _, _, _ => rfl
  | _, .eq t₁ t₂, pol, m, env, hQF => by
      dsimp only [translateBussFormPol]
      have hspec := compileEqCircuit_spec (fun _ => false) m env hQF t₁ t₂
      cases pol
      · exact (Bool.and_eq_true_iff.mp (isPiQ1_circuitPiAt _ _ _ hspec.2.2.1)).2
      · exact (Bool.and_eq_true_iff.mp (isSigmaQ1_circuitSigmaAt _ _ _ hspec.2.2.1)).2
  | _, .le t₁ t₂, pol, m, env, hQF => lcQ_translateLePol pol m env hQF t₁ t₂
  | _, .neg φ, pol, m, env, hQF => lcQ_translateBussFormPol φ (!pol) m env hQF
  | _, .conj φ ψ, pol, m, env, hQF | _, .disj φ ψ, pol, m, env, hQF =>
      Bool.and_eq_true_iff.mpr
        ⟨lcQ_translateBussFormPol φ pol m env hQF, lcQ_translateBussFormPol ψ pol m env hQF⟩
  | _, .impl φ ψ, pol, m, env, hQF =>
      Bool.and_eq_true_iff.mpr
        ⟨lcQ_translateBussFormPol φ (!pol) m env hQF, lcQ_translateBussFormPol ψ pol m env hQF⟩
  | _, .exSharp t φ, pol, m, env, hQF => by
      dsimp only [translateBussFormPol]
      have hgen : ∀ fs : List QForm, (∀ f ∈ fs, lcQ 0 f = true) → lcQ 0 (qDisj fs) = true := by
        intro fs
        induction fs with
        | nil => intro _; rfl
        | cons a l ih =>
            intro ha
            exact Bool.and_eq_true_iff.mpr ⟨ha a (List.mem_cons_self ..),
              ih fun b hb => ha b (List.mem_cons_of_mem _ hb)⟩
      apply hgen
      intro f hf
      rcases List.mem_map.mp hf with ⟨y, _, rfl⟩
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst (bitLen (termWidth m t)) y) hQF
      exact Bool.and_eq_true_iff.mpr
        ⟨lcQ_translateLePol pol _ _ hY _ _, lcQ_translateBussFormPol φ pol _ _ hY⟩
  | _, .allSharp t φ, pol, m, env, hQF => by
      dsimp only [translateBussFormPol]
      have hgen : ∀ fs : List QForm, (∀ f ∈ fs, lcQ 0 f = true) → lcQ 0 (qConj fs) = true := by
        intro fs
        induction fs with
        | nil => intro _; rfl
        | cons a l ih =>
            intro ha
            exact Bool.and_eq_true_iff.mpr ⟨ha a (List.mem_cons_self ..),
              ih fun b hb => ha b (List.mem_cons_of_mem _ hb)⟩
      apply hgen
      intro f hf
      rcases List.mem_map.mp hf with ⟨y, _, rfl⟩
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst (bitLen (termWidth m t)) y) hQF
      exact Bool.and_eq_true_iff.mpr
        ⟨lcQ_translateLePol (!pol) _ _ hY _ _, lcQ_translateBussFormPol φ pol _ _ hY⟩
  | _, .exB t φ, pol, m, env, hQF => by
      dsimp only [translateBussFormPol]
      apply lcQ_closeExVars
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars (envMaxFVar m env) (termWidth m t)) hQF
      exact Bool.and_eq_true_iff.mpr
        ⟨lcQ_translateLePol pol _ _ hY _ _, lcQ_translateBussFormPol φ pol _ _ hY⟩
  | _, .allB t φ, pol, m, env, hQF => by
      dsimp only [translateBussFormPol]
      apply lcQ_closeVars
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars (envMaxFVar m env) (termWidth m t)) hQF
      exact Bool.and_eq_true_iff.mpr
        ⟨lcQ_translateLePol (!pol) _ _ hY _ _, lcQ_translateBussFormPol φ pol _ _ hY⟩

/-- **Simultaneous Rank Preservation for `Σ₀ᵇ` & `Σ₁ᵇ` Formulas (`rank_translateBussFormPol`):**
- Every `IsSigma0b` formula translates to `IsSigmaQ 1` at `pol = true` and `IsPiQ 1` at `pol = false`.
- Every `IsSigma1b` formula translates to `IsSigmaQ 1` at `pol = true`. -/
theorem rank_translateBussFormPol :
    ∀ {ctx : Nat} (φ : BussForm ctx) (m : Fin ctx → Nat)
      (env : ∀ i : Fin ctx, BitVecQ (m i)),
      (∀ i, BitVecQFree (env i)) →
      (IsSigma1b φ = true → IsSigmaQ 1 (translateBussFormPol true m env φ) = true) ∧
      (IsSigma0b φ = true → IsPiQ 1 (translateBussFormPol false m env φ) = true)
  | _, .bot, _, _, _ | _, .top, _, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | _, .eq t₁ t₂, m, env, hQF => by
      have hspec := compileEqCircuit_spec (fun _ => false) m env hQF t₁ t₂
      exact ⟨fun _ => isSigmaQ1_circuitSigmaAt _ _ _ hspec.2.2.1,
        fun _ => isPiQ1_circuitPiAt _ _ _ hspec.2.2.1⟩
  | _, .le t₁ t₂, m, env, hQF => by
      have hr := rank_translateLePol m env hQF t₁ t₂
      exact ⟨fun _ => hr.1, fun _ => hr.2⟩
  | _, .neg φ, m, env, hQF => by
      have ih := rank_translateBussFormPol φ m env hQF
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simpa only [translateBussFormPol, Bool.not_true, isSigmaQ_neg] using ih.2 h
      · simpa only [translateBussFormPol, Bool.not_false, isPiQ_neg] using
          ih.1 (isSigma1b_of_isSigma0b h)
  | _, .conj φ ψ, m, env, hQF => by
      have ih1 := rank_translateBussFormPol φ m env hQF
      have ih2 := rank_translateBussFormPol ψ m env hQF
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
        exact isSigmaQ_and_succ (ih1.1 h1) (ih2.1 h2)
      · rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
        exact isPiQ_and_succ (ih1.2 h1) (ih2.2 h2)
  | _, .disj φ ψ, m, env, hQF => by
      have ih1 := rank_translateBussFormPol φ m env hQF
      have ih2 := rank_translateBussFormPol ψ m env hQF
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
        exact isSigmaQ_or_succ (ih1.1 h1) (ih2.1 h2)
      · rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
        exact isPiQ_or_succ (ih1.2 h1) (ih2.2 h2)
  | _, .impl φ ψ, m, env, hQF => by
      have ih1 := rank_translateBussFormPol φ m env hQF
      have ih2 := rank_translateBussFormPol ψ m env hQF
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
        exact isSigmaQ_imp_succ (ih1.2 h1) (ih2.1 h2)
      · rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
        exact isPiQ_imp_succ (ih1.1 (isSigma1b_of_isSigma0b h1)) (ih2.2 h2)
  | _, .exSharp t φ, m, env, hQF => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · dsimp only [translateBussFormPol]
        apply isSigmaQ1_qDisj
        intro f hf
        rcases List.mem_map.mp hf with ⟨y, _, rfl⟩
        have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst (bitLen (termWidth m t)) y) hQF
        have hG := (rank_translateLePol _ _ hY (.var 0) (bitLenTerm (t.rename Fin.succ))).1
        have hB := (rank_translateBussFormPol φ _ _ hY).1 h
        exact isSigmaQ_and_succ hG hB
      · dsimp only [translateBussFormPol]
        apply isPiQ1_qDisj
        intro f hf
        rcases List.mem_map.mp hf with ⟨y, _, rfl⟩
        have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst (bitLen (termWidth m t)) y) hQF
        have hG := (rank_translateLePol _ _ hY (.var 0) (bitLenTerm (t.rename Fin.succ))).2
        have hB := (rank_translateBussFormPol φ _ _ hY).2 h
        exact isPiQ_and_succ hG hB
  | _, .allSharp t φ, m, env, hQF => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · dsimp only [translateBussFormPol]
        apply isSigmaQ1_qConj
        intro f hf
        rcases List.mem_map.mp hf with ⟨y, _, rfl⟩
        have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst (bitLen (termWidth m t)) y) hQF
        have hG := (rank_translateLePol _ _ hY (.var 0) (bitLenTerm (t.rename Fin.succ))).2
        have hB := (rank_translateBussFormPol φ _ _ hY).1 h
        exact isSigmaQ_imp_succ hG hB
      · dsimp only [translateBussFormPol]
        apply isPiQ1_qConj
        intro f hf
        rcases List.mem_map.mp hf with ⟨y, _, rfl⟩
        have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst (bitLen (termWidth m t)) y) hQF
        have hG := (rank_translateLePol _ _ hY (.var 0) (bitLenTerm (t.rename Fin.succ))).1
        have hB := (rank_translateBussFormPol φ _ _ hY).2 h
        exact isPiQ_imp_succ hG hB
  | _, .exB t φ, m, env, hQF => by
      refine ⟨fun h => ?_, fun h => Bool.noConfusion h⟩
      dsimp only [translateBussFormPol]
      apply isSigmaQ_closeExVars
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars (envMaxFVar m env) (termWidth m t)) hQF
      have hG := (rank_translateLePol _ _ hY (.var 0) (t.rename Fin.succ)).1
      have hB := (rank_translateBussFormPol φ _ _ hY).1 h
      exact isSigmaQ_and_succ hG hB
  | _, .allB _ _, _, _, _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

/-- Every `Σ₁ᵇ` formula translates via `translateBussForm m` into a genuine `IsSigmaQ 1` formula. -/
theorem isSigmaQ1_translateBussForm {ctx : Nat} (m : Fin ctx → Nat) {φ : BussForm ctx}
    (hφ : IsSigma1b φ = true) : IsSigmaQ 1 (translateBussForm m φ) = true :=
  (rank_translateBussFormPol φ m (stdVarEnv m) (bitVecQFree_stdVarEnv m)).1 hφ

/-- Every `Σ₀ᵇ` formula translates via `translateBussFormNeg m` into a genuine `IsPiQ 1` formula. -/
theorem isPiQ1_translateBussFormNeg {ctx : Nat} (m : Fin ctx → Nat) {φ : BussForm ctx}
    (hφ : IsSigma0b φ = true) : IsPiQ 1 (translateBussFormNeg m φ) = true :=
  (rank_translateBussFormPol φ m (stdVarEnv m) (bitVecQFree_stdVarEnv m)).2 hφ

private theorem usesVarQ_qConj_imp {q : Nat} :
    ∀ {fs : List QForm}, usesVarQ q (qConj fs) = true → ∃ f ∈ fs, usesVarQ q f = true
  | [], h => Bool.noConfusion h
  | f :: fs, h => by
      rcases Bool.or_eq_true_iff.mp h with h1 | h2
      · exact ⟨f, List.mem_cons_self .., h1⟩
      · rcases usesVarQ_qConj_imp h2 with ⟨g, hg, hq⟩
        exact ⟨g, List.mem_cons_of_mem _ hg, hq⟩

private theorem usesVarQ_qDisj_imp {q : Nat} :
    ∀ {fs : List QForm}, usesVarQ q (qDisj fs) = true → ∃ f ∈ fs, usesVarQ q f = true
  | [], h => Bool.noConfusion h
  | f :: fs, h => by
      rcases Bool.or_eq_true_iff.mp h with h1 | h2
      · exact ⟨f, List.mem_cons_self .., h1⟩
      · rcases usesVarQ_qDisj_imp h2 with ⟨g, hg, hq⟩
        exact ⟨g, List.mem_cons_of_mem _ hg, hq⟩

private theorem envMaxFVar_cons_bvConst {ctx w y : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) :
    envMaxFVar (consBounds w m) (consBitVec (bvConst w y) env) = envMaxFVar m env := by
  have h0 : maxFVarBitVec (bvConst w y) = 0 := by
    have hgen : ∀ (k : Nat) (v : BitVecQ k), (∀ j, maxFVarQ (v j) = 0) → maxFVarBitVec v = 0 := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k' ih =>
          intro v hv
          simp only [maxFVarBitVec, hv 0, ih (fun j => v j.succ) (fun j => hv j.succ), Nat.max_self]
    apply hgen
    intro j
    dsimp only [bvConst]
    split <;> rfl
  change Nat.max (maxFVarBitVec (bvConst w y)) (envMaxFVar m env) = envMaxFVar m env
  rw [h0]
  exact Nat.max_eq_right (Nat.zero_le _)

private theorem maxFVarBitVec_bvFVars_le (base : Nat) :
    ∀ w : Nat, maxFVarBitVec (bvFVars base w) ≤ base + w
  | 0 => Nat.zero_le _
  | k + 1 => by
      simp only [maxFVarBitVec]
      have h0 : maxFVarQ (bvFVars base (k + 1) 0) = base + 1 := rfl
      have hTail : (fun j : Fin k => bvFVars base (k + 1) j.succ) = bvFVars (base + 1) k := by
        funext j
        simp only [bvFVars, Fin.val_succ]
        congr 1; omega
      rw [h0, hTail]
      exact Nat.max_le.mpr ⟨by omega, Nat.le_trans (maxFVarBitVec_bvFVars_le (base + 1) k) (by omega)⟩

private theorem usesVarQ_translateLePol_lt (pol : Bool) {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hQF : ∀ i, BitVecQFree (env i))
    (t₁ t₂ : PV1Term false ctx) {u : Nat}
    (hu : usesVarQ u (translateLePol pol m env t₁ t₂) = true) :
    u < envMaxFVar m env := by
  dsimp only [translateLePol] at hu
  have hspec := compileLeCircuit_spec (fun _ => false) m env hQF t₁ t₂
  cases pol
  · exact Nat.lt_of_lt_of_le (usesVarQ_circuitPiAt_lt _ hspec.1 hu) hspec.2.2.2.1
  · exact Nat.lt_of_lt_of_le (usesVarQ_circuitSigmaAt_lt _ hspec.1 hu) hspec.2.2.2.1

/-- Every free variable occurring in `translateBussFormPol pol m env φ` is strictly below
`envMaxFVar m env`. -/
theorem usesVarQ_translateBussFormPol_lt :
    ∀ {ctx : Nat} (φ : BussForm ctx) (pol : Bool) (m : Fin ctx → Nat)
      (env : ∀ i : Fin ctx, BitVecQ (m i)),
      (∀ i, BitVecQFree (env i)) →
      ∀ {u : Nat}, usesVarQ u (translateBussFormPol pol m env φ) = true →
        u < envMaxFVar m env
  | _, .bot, _, _, _, _, _, h | _, .top, _, _, _, _, _, h => Bool.noConfusion h
  | _, .eq t₁ t₂, pol, m, env, hQF, u, hu => by
      dsimp only [translateBussFormPol] at hu
      have hspec := compileEqCircuit_spec (fun _ => false) m env hQF t₁ t₂
      cases pol
      · exact Nat.lt_of_lt_of_le (usesVarQ_circuitPiAt_lt _ hspec.1 hu) hspec.2.2.2.1
      · exact Nat.lt_of_lt_of_le (usesVarQ_circuitSigmaAt_lt _ hspec.1 hu) hspec.2.2.2.1
  | _, .le t₁ t₂, pol, m, env, hQF, _, hu => usesVarQ_translateLePol_lt pol m env hQF t₁ t₂ hu
  | _, .neg φ, pol, m, env, hQF, _, hu =>
      usesVarQ_translateBussFormPol_lt φ (!pol) m env hQF hu
  | _, .conj φ ψ, pol, m, env, hQF, _, hu | _, .disj φ ψ, pol, m, env, hQF, _, hu => by
      rcases Bool.or_eq_true_iff.mp hu with h1 | h2
      · exact usesVarQ_translateBussFormPol_lt φ pol m env hQF h1
      · exact usesVarQ_translateBussFormPol_lt ψ pol m env hQF h2
  | _, .impl φ ψ, pol, m, env, hQF, _, hu => by
      rcases Bool.or_eq_true_iff.mp hu with h1 | h2
      · exact usesVarQ_translateBussFormPol_lt φ (!pol) m env hQF h1
      · exact usesVarQ_translateBussFormPol_lt ψ pol m env hQF h2
  | _, .exSharp t φ, pol, m, env, hQF, u, hu => by
      dsimp only [translateBussFormPol] at hu
      rcases usesVarQ_qDisj_imp hu with ⟨f, hf, huf⟩
      rcases List.mem_map.mp hf with ⟨y, _, rfl⟩
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst (bitLen (termWidth m t)) y) hQF
      have hlt : u < envMaxFVar (consBounds (bitLen (termWidth m t)) m)
          (consBitVec (bvConst (bitLen (termWidth m t)) y) env) := by
        rcases Bool.or_eq_true_iff.mp huf with h1 | h2
        · exact usesVarQ_translateLePol_lt pol _ _ hY _ _ h1
        · exact usesVarQ_translateBussFormPol_lt φ pol _ _ hY h2
      rwa [envMaxFVar_cons_bvConst] at hlt
  | _, .allSharp t φ, pol, m, env, hQF, u, hu => by
      dsimp only [translateBussFormPol] at hu
      rcases usesVarQ_qConj_imp hu with ⟨f, hf, huf⟩
      rcases List.mem_map.mp hf with ⟨y, _, rfl⟩
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst (bitLen (termWidth m t)) y) hQF
      have hlt : u < envMaxFVar (consBounds (bitLen (termWidth m t)) m)
          (consBitVec (bvConst (bitLen (termWidth m t)) y) env) := by
        rcases Bool.or_eq_true_iff.mp huf with h1 | h2
        · exact usesVarQ_translateLePol_lt (!pol) _ _ hY _ _ h1
        · exact usesVarQ_translateBussFormPol_lt φ pol _ _ hY h2
      rwa [envMaxFVar_cons_bvConst] at hlt
  | _, .exB t φ, pol, m, env, hQF, u, hu => by
      dsimp only [translateBussFormPol] at hu
      if hm : u ∈ varRange (envMaxFVar m env) (termWidth m t) then
        rw [usesVarQ_closeExVars_of_mem hm] at hu; exact Bool.noConfusion hu
      else
        rw [usesVarQ_closeExVars_of_not_mem hm] at hu
        have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars (envMaxFVar m env) (termWidth m t)) hQF
        have hlt : u < envMaxFVar (consBounds (termWidth m t) m)
            (consBitVec (bvFVars (envMaxFVar m env) (termWidth m t)) env) := by
          rcases Bool.or_eq_true_iff.mp hu with h1 | h2
          · exact usesVarQ_translateLePol_lt pol _ _ hY _ _ h1
          · exact usesVarQ_translateBussFormPol_lt φ pol _ _ hY h2
        have hmax : envMaxFVar (consBounds (termWidth m t) m)
            (consBitVec (bvFVars (envMaxFVar m env) (termWidth m t)) env) ≤
            envMaxFVar m env + termWidth m t :=
          Nat.max_le.mpr ⟨maxFVarBitVec_bvFVars_le _ _, Nat.le_add_right _ _⟩
        rcases Nat.lt_or_ge u (envMaxFVar m env) with hOk | hGe
        · exact hOk
        · exact absurd (mem_varRange_iff.mpr ⟨hGe, Nat.lt_of_lt_of_le hlt hmax⟩) hm
  | _, .allB t φ, pol, m, env, hQF, u, hu => by
      dsimp only [translateBussFormPol] at hu
      if hm : u ∈ varRange (envMaxFVar m env) (termWidth m t) then
        rw [usesVarQ_closeVars_of_mem hm] at hu; exact Bool.noConfusion hu
      else
        rw [usesVarQ_closeVars_of_not_mem hm] at hu
        have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars (envMaxFVar m env) (termWidth m t)) hQF
        have hlt : u < envMaxFVar (consBounds (termWidth m t) m)
            (consBitVec (bvFVars (envMaxFVar m env) (termWidth m t)) env) := by
          rcases Bool.or_eq_true_iff.mp hu with h1 | h2
          · exact usesVarQ_translateLePol_lt (!pol) _ _ hY _ _ h1
          · exact usesVarQ_translateBussFormPol_lt φ pol _ _ hY h2
        have hmax : envMaxFVar (consBounds (termWidth m t) m)
            (consBitVec (bvFVars (envMaxFVar m env) (termWidth m t)) env) ≤
            envMaxFVar m env + termWidth m t :=
          Nat.max_le.mpr ⟨maxFVarBitVec_bvFVars_le _ _, Nat.le_add_right _ _⟩
        rcases Nat.lt_or_ge u (envMaxFVar m env) with hOk | hGe
        · exact hOk
        · exact absurd (mem_varRange_iff.mpr ⟨hGe, Nat.lt_of_lt_of_le hlt hmax⟩) hm

/-- Helper: `substFVar σ` commutes with `qConj` and `qDisj`. -/
theorem substFVar_qConj (σ : Nat → QForm) :
    ∀ fs : List QForm, substFVar σ (qConj fs) = qConj (fs.map (substFVar σ))
  | [] => rfl
  | f :: fs => congrArg (QForm.and (substFVar σ f)) (substFVar_qConj σ fs)

/-- Helper: `substFVar σ` commutes with `qDisj`. -/
theorem substFVar_qDisj (σ : Nat → QForm) :
    ∀ fs : List QForm, substFVar σ (qDisj fs) = qDisj (fs.map (substFVar σ))
  | [] => rfl
  | f :: fs => congrArg (QForm.or (substFVar σ f)) (substFVar_qDisj σ fs)

private theorem substFVar_bvConst (σ : Nat → QForm) (w y : Nat) :
    (fun j => substFVar σ (bvConst w y j)) = bvConst w y := by
  funext j
  dsimp only [bvConst]
  split <;> rfl

private theorem isQFree_substFVar {σ : Nat → QForm} (hσ : ∀ u, IsQFree (σ u) = true) :
    ∀ (φ : QForm), IsQFree φ = true → IsQFree (substFVar σ φ) = true
  | .bot, _ | .top, _ => rfl
  | .fvar u, _ => hσ u
  | .bvar _, h => Bool.noConfusion h
  | .neg φ, h => isQFree_substFVar hσ φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h
      have h1 := isQFree_substFVar hσ φ (by simp only [IsQFree, h.1.1, h.2.1, Bool.and_self])
      have h2 := isQFree_substFVar hσ ψ (by simp only [IsQFree, h.1.2, h.2.2, Bool.and_self])
      simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2
      simp only [substFVar, IsQFree, noQuant, lcQ, h1.1, h1.2, h2.1, h2.2, Bool.and_self]
  | .ex _, h | .all _, h => Bool.noConfusion h

private theorem substFVar_translateLePol (σ : Nat → QForm) (pol : Bool) {ctx : Nat}
    (m : Fin ctx → Nat) (env : ∀ i : Fin ctx, BitVecQ (m i)) (hQF : ∀ i, BitVecQFree (env i))
    (t₁ t₂ : PV1Term false ctx) :
    substFVar σ (translateLePol pol m env t₁ t₂) =
      translateLePol pol m (fun i j => substFVar σ (env i j)) t₁ t₂ := by
  dsimp only [translateLePol]
  have hspec := compileLeCircuit_spec (fun _ => false) m env hQF t₁ t₂
  have hmap := compileLeCircuit_mapLeaves (substFVar σ) m env t₁ t₂
  rw [hmap]
  cases pol
  · exact substFVar_circuitPi σ _ hspec.1
  · exact substFVar_circuitSigma σ _ hspec.1

/-- **Exact Free-Variable Substitution Commutation (`substFVar_translateBussFormPol`):**
Applying any quantifier-free substitution `σ : Nat → QForm` to `translateBussFormPol pol m env φ`
produces the exact same `QForm` as translating `φ` under the substituted environment
`fun i j => substFVar σ (env i j)`. -/
theorem substFVar_translateBussFormPol (σ : Nat → QForm) (hσQF : ∀ u, IsQFree (σ u) = true) :
    ∀ {ctx : Nat} (φ : BussForm ctx) (pol : Bool) (m : Fin ctx → Nat)
      (env : ∀ i : Fin ctx, BitVecQ (m i)),
      (∀ i, BitVecQFree (env i)) →
      substFVar σ (translateBussFormPol pol m env φ) =
        translateBussFormPol pol m (fun i j => substFVar σ (env i j)) φ
  | _, .bot, _, _, _, _ | _, .top, _, _, _, _ => rfl
  | _, .eq t₁ t₂, pol, m, env, hQF => by
      dsimp only [translateBussFormPol]
      have hspec := compileEqCircuit_spec (fun _ => false) m env hQF t₁ t₂
      have hmap := compileEqCircuit_mapLeaves (substFVar σ) m env t₁ t₂
      rw [hmap]
      cases pol
      · exact substFVar_circuitPi σ _ hspec.1
      · exact substFVar_circuitSigma σ _ hspec.1
  | _, .le t₁ t₂, pol, m, env, hQF => substFVar_translateLePol σ pol m env hQF t₁ t₂
  | _, .neg φ, pol, m, env, hQF =>
      congrArg QForm.neg (substFVar_translateBussFormPol σ hσQF φ (!pol) m env hQF)
  | _, .conj φ ψ, pol, m, env, hQF =>
      congrArg₂ QForm.and
        (substFVar_translateBussFormPol σ hσQF φ pol m env hQF)
        (substFVar_translateBussFormPol σ hσQF ψ pol m env hQF)
  | _, .disj φ ψ, pol, m, env, hQF =>
      congrArg₂ QForm.or
        (substFVar_translateBussFormPol σ hσQF φ pol m env hQF)
        (substFVar_translateBussFormPol σ hσQF ψ pol m env hQF)
  | _, .impl φ ψ, pol, m, env, hQF =>
      congrArg₂ QForm.imp
        (substFVar_translateBussFormPol σ hσQF φ (!pol) m env hQF)
        (substFVar_translateBussFormPol σ hσQF ψ pol m env hQF)
  | _, .exSharp t φ, pol, m, env, hQF => by
      dsimp only [translateBussFormPol]
      rw [substFVar_qDisj, List.map_map]
      congr 1
      apply List.map_congr_left
      intro y _
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst (bitLen (termWidth m t)) y) hQF
      have hEnvEq : (fun i j => substFVar σ (consBitVec (bvConst (bitLen (termWidth m t)) y) env i j)) =
          consBitVec (bvConst (bitLen (termWidth m t)) y) (fun i j => substFVar σ (env i j)) := by
        funext i j
        cases i using Fin.cases with
        | zero => exact congrFun (substFVar_bvConst σ (bitLen (termWidth m t)) y) j
        | succ _ => rfl
      simp only [Function.comp_apply, substFVar]
      rw [substFVar_translateLePol σ pol _ _ hY _ _,
        substFVar_translateBussFormPol σ hσQF φ pol _ _ hY, hEnvEq]
  | _, .allSharp t φ, pol, m, env, hQF => by
      dsimp only [translateBussFormPol]
      rw [substFVar_qConj, List.map_map]
      congr 1
      apply List.map_congr_left
      intro y _
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst (bitLen (termWidth m t)) y) hQF
      have hEnvEq : (fun i j => substFVar σ (consBitVec (bvConst (bitLen (termWidth m t)) y) env i j)) =
          consBitVec (bvConst (bitLen (termWidth m t)) y) (fun i j => substFVar σ (env i j)) := by
        funext i j
        cases i using Fin.cases with
        | zero => exact congrFun (substFVar_bvConst σ (bitLen (termWidth m t)) y) j
        | succ _ => rfl
      simp only [Function.comp_apply, substFVar]
      rw [substFVar_translateLePol σ (!pol) _ _ hY _ _,
        substFVar_translateBussFormPol σ hσQF φ pol _ _ hY, hEnvEq]
  | _, .exB t φ, pol, m, env, hQF => by
      dsimp only [translateBussFormPol]
      let W := termWidth m t
      let env' : ∀ i, BitVecQ (m i) := fun i j => substFVar σ (env i j)
      have hQF' : ∀ i, BitVecQFree (env' i) := fun i j => isQFree_substFVar hσQF (env i j) (hQF i j)
      let b₁ := envMaxFVar m env
      let b₂ := envMaxFVar m env'
      let B := Nat.max (Nat.max b₁ b₂) (maxSubstFVar σ b₁)
      have hB1 : b₁ ≤ B := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hB2 : b₂ ≤ B := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      have hBs : maxSubstFVar σ b₁ ≤ B := Nat.le_max_right _ _
      let mY := consBounds W m
      let bodyAt (e : ∀ i, BitVecQ (m i)) (b : Nat) : QForm :=
        .and (translateLePol pol mY (consBitVec (bvFVars b W) e) (.var 0) (t.rename Fin.succ))
          (translateBussFormPol pol mY (consBitVec (bvFVars b W) e) φ)
      have hShift : ∀ (e : ∀ i, BitVecQ (m i)) (heQF : ∀ i, BitVecQFree (e i)) (b : Nat),
          envMaxFVar m e ≤ b →
          closeExVars (varRange (envMaxFVar m e) W) (bodyAt e (envMaxFVar m e)) =
            closeExVars (varRange b W) (bodyAt e b) := by
        intro e heQF b hb
        have hRen : renameFVar (shiftBlock (envMaxFVar m e) b W) (bodyAt e (envMaxFVar m e)) =
            bodyAt e b := by
          have hRenσ : ∀ u, IsQFree (.fvar (shiftBlock (envMaxFVar m e) b W u)) = true :=
            fun _ => rfl
          have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars (envMaxFVar m e) W) heQF
          have hEqEnv : (fun i j => renameFVar (shiftBlock (envMaxFVar m e) b W)
              (consBitVec (bvFVars (envMaxFVar m e) W) e i j)) =
              consBitVec (bvFVars b W) e := by
            funext i j
            cases i using Fin.cases with
            | zero =>
                change QForm.fvar (shiftBlock (envMaxFVar m e) b W (envMaxFVar m e + j.val)) =
                  .fvar (b + j.val)
                have hc : envMaxFVar m e ≤ envMaxFVar m e + j.val ∧
                    envMaxFVar m e + j.val < envMaxFVar m e + W :=
                  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
                simp only [shiftBlock, hc, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
            | succ i' =>
                change renameFVar (shiftBlock (envMaxFVar m e) b W) (e i' j) = e i' j
                have hid : renameFVar (shiftBlock (envMaxFVar m e) b W) (e i' j) =
                    renameFVar id (e i' j) := by
                  apply renameFVar_congr
                  intro u hu
                  have hlt : u < envMaxFVar m e := lt_envMaxFVar m e i' j hu
                  have hnc : ¬(envMaxFVar m e ≤ u ∧ u < envMaxFVar m e + W) := by omega
                  simp only [shiftBlock, hnc, ↓reduceIte, id]
                rw [hid, renameFVar_id]
          dsimp only [bodyAt, renameFVar]
          simp only [substFVar]
          rw [substFVar_translateLePol _ pol mY _ hY _ _,
            substFVar_translateBussFormPol _ hRenσ φ pol mY _ hY]
          have hEqEnv' : (fun i j => substFVar (fun u => QForm.fvar (shiftBlock (envMaxFVar m e) b W u))
              (consBitVec (bvFVars (envMaxFVar m e) W) e i j)) = consBitVec (bvFVars b W) e :=
            hEqEnv
          rw [hEqEnv']
        rw [← hRen]
        symm
        apply closeExVars_shiftBlock_eq (envMaxFVar m e) b W
        · intro u hu
          have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars (envMaxFVar m e) W) heQF
          have hlt : u < envMaxFVar mY (consBitVec (bvFVars (envMaxFVar m e) W) e) := by
            rcases Bool.or_eq_true_iff.mp hu with h1 | h2
            · exact usesVarQ_translateLePol_lt pol mY _ hY _ _ h1
            · exact usesVarQ_translateBussFormPol_lt φ pol mY _ hY h2
          have hmax : envMaxFVar mY (consBitVec (bvFVars (envMaxFVar m e) W) e) ≤
              envMaxFVar m e + W :=
            Nat.max_le.mpr ⟨maxFVarBitVec_bvFVars_le _ _, Nat.le_add_right _ _⟩
          rcases Nat.lt_or_ge u (envMaxFVar m e) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨h2, Nat.lt_of_lt_of_le hlt hmax⟩
        · intro u _ hlt; omega
      change substFVar σ (closeExVars (varRange b₁ W) (bodyAt env b₁)) =
        closeExVars (varRange b₂ W) (bodyAt env' b₂)
      rw [hShift env hQF B hB1, hShift env' hQF' B hB2]
      let σB : Nat → QForm := fun u => if B ≤ u ∧ u < B + W then .fvar u else σ u
      have hσBQF : ∀ u, IsQFree (σB u) = true := fun u => by
        dsimp only [σB]; split
        · rfl
        · exact hσQF u
      have hCongr : substFVar σ (closeExVars (varRange B W) (bodyAt env B)) =
          substFVar σB (closeExVars (varRange B W) (bodyAt env B)) := by
        apply substFVar_congr
        intro u hu
        have hlt : u < b₁ := by
          rw [← hShift env hQF B hB1] at hu
          exact usesVarQ_translateBussFormPol_lt (.exB t φ) pol m env hQF hu
        have hnc : ¬(B ≤ u ∧ u < B + W) := by omega
        simp only [σB, hnc, ↓reduceIte]
      rw [hCongr]
      have hFix : ∀ v ∈ varRange B W, σB v = .fvar v := by
        intro v hv
        have hm := mem_varRange_iff.mp hv
        simp only [σB, hm, and_self, ↓reduceIte]
      have hFr : ∀ v ∈ varRange B W, ∀ u, u ≠ v →
          usesVarQ u (bodyAt env B) = true → usesVarQ v (σB u) = false := by
        intro v hv u hne hu
        have hvR := mem_varRange_iff.mp hv
        have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars B W) hQF
        have hlt : u < envMaxFVar mY (consBitVec (bvFVars B W) env) := by
          rcases Bool.or_eq_true_iff.mp hu with h1 | h2
          · exact usesVarQ_translateLePol_lt pol mY _ hY _ _ h1
          · exact usesVarQ_translateBussFormPol_lt φ pol mY _ hY h2
        have hmax : envMaxFVar mY (consBitVec (bvFVars B W) env) ≤ B + W :=
          Nat.max_le.mpr ⟨maxFVarBitVec_bvFVars_le B W, by change b₁ ≤ B + W; omega⟩
        rcases Nat.lt_or_ge u B with hltB | hgeB
        · have hltb1 : u < b₁ := by
            have hnm : u ∉ varRange B W := fun hm => by
              have := mem_varRange_iff.mp hm; omega
            have huClose : usesVarQ u (closeExVars (varRange B W) (bodyAt env B)) = true := by
              rw [usesVarQ_closeExVars_of_not_mem hnm]; exact hu
            rw [← hShift env hQF B hB1] at huClose
            exact usesVarQ_translateBussFormPol_lt (.exB t φ) pol m env hQF huClose
          have hnc : ¬(B ≤ u ∧ u < B + W) := by omega
          simp only [σB, hnc, ↓reduceIte]
          apply usesVarQ_false_of_ge_maxFVarQ
          exact Nat.le_trans (maxFVarQ_le_maxSubstFVar σ hltb1) (by omega)
        · have hR : B ≤ u ∧ u < B + W := ⟨hgeB, Nat.lt_of_lt_of_le hlt hmax⟩
          simp only [σB, hR, and_self, ↓reduceIte]
          exact decide_eq_false hne
      rw [substFVar_closeExVars_fresh σB (varRange B W) hFix hFr]
      congr 1
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars B W) hQF
      have hEnvEq : (fun i j => substFVar σB (consBitVec (bvFVars B W) env i j)) =
          consBitVec (bvFVars B W) env' := by
        funext i j
        cases i using Fin.cases with
        | zero =>
            change σB (B + j.val) = .fvar (B + j.val)
            exact hFix (B + j.val) (mem_varRange_iff.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩)
        | succ i' =>
            change substFVar σB (env i' j) = substFVar σ (env i' j)
            apply substFVar_congr
            intro u hu
            have hlt : u < b₁ := lt_envMaxFVar m env i' j hu
            have hnc : ¬(B ≤ u ∧ u < B + W) := by omega
            simp only [σB, hnc, ↓reduceIte]
      dsimp only [bodyAt]
      simp only [substFVar]
      rw [substFVar_translateLePol σB pol mY _ hY _ _,
        substFVar_translateBussFormPol σB hσBQF φ pol mY _ hY, hEnvEq]
  | _, .allB t φ, pol, m, env, hQF => by
      dsimp only [translateBussFormPol]
      let W := termWidth m t
      let env' : ∀ i, BitVecQ (m i) := fun i j => substFVar σ (env i j)
      have hQF' : ∀ i, BitVecQFree (env' i) := fun i j => isQFree_substFVar hσQF (env i j) (hQF i j)
      let b₁ := envMaxFVar m env
      let b₂ := envMaxFVar m env'
      let B := Nat.max (Nat.max b₁ b₂) (maxSubstFVar σ b₁)
      have hB1 : b₁ ≤ B := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hB2 : b₂ ≤ B := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      have hBs : maxSubstFVar σ b₁ ≤ B := Nat.le_max_right _ _
      let mY := consBounds W m
      let bodyAt (e : ∀ i, BitVecQ (m i)) (b : Nat) : QForm :=
        .imp (translateLePol (!pol) mY (consBitVec (bvFVars b W) e) (.var 0) (t.rename Fin.succ))
          (translateBussFormPol pol mY (consBitVec (bvFVars b W) e) φ)
      have hShift : ∀ (e : ∀ i, BitVecQ (m i)) (heQF : ∀ i, BitVecQFree (e i)) (b : Nat),
          envMaxFVar m e ≤ b →
          closeVars (varRange (envMaxFVar m e) W) (bodyAt e (envMaxFVar m e)) =
            closeVars (varRange b W) (bodyAt e b) := by
        intro e heQF b hb
        have hRen : renameFVar (shiftBlock (envMaxFVar m e) b W) (bodyAt e (envMaxFVar m e)) =
            bodyAt e b := by
          have hRenσ : ∀ u, IsQFree (.fvar (shiftBlock (envMaxFVar m e) b W u)) = true :=
            fun _ => rfl
          have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars (envMaxFVar m e) W) heQF
          have hEqEnv : (fun i j => renameFVar (shiftBlock (envMaxFVar m e) b W)
              (consBitVec (bvFVars (envMaxFVar m e) W) e i j)) =
              consBitVec (bvFVars b W) e := by
            funext i j
            cases i using Fin.cases with
            | zero =>
                change QForm.fvar (shiftBlock (envMaxFVar m e) b W (envMaxFVar m e + j.val)) =
                  .fvar (b + j.val)
                have hc : envMaxFVar m e ≤ envMaxFVar m e + j.val ∧
                    envMaxFVar m e + j.val < envMaxFVar m e + W :=
                  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
                simp only [shiftBlock, hc, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
            | succ i' =>
                change renameFVar (shiftBlock (envMaxFVar m e) b W) (e i' j) = e i' j
                have hid : renameFVar (shiftBlock (envMaxFVar m e) b W) (e i' j) =
                    renameFVar id (e i' j) := by
                  apply renameFVar_congr
                  intro u hu
                  have hlt : u < envMaxFVar m e := lt_envMaxFVar m e i' j hu
                  have hnc : ¬(envMaxFVar m e ≤ u ∧ u < envMaxFVar m e + W) := by omega
                  simp only [shiftBlock, hnc, ↓reduceIte, id]
                rw [hid, renameFVar_id]
          dsimp only [bodyAt, renameFVar]
          simp only [substFVar]
          rw [substFVar_translateLePol _ (!pol) mY _ hY _ _,
            substFVar_translateBussFormPol _ hRenσ φ pol mY _ hY]
          have hEqEnv' : (fun i j => substFVar (fun u => QForm.fvar (shiftBlock (envMaxFVar m e) b W u))
              (consBitVec (bvFVars (envMaxFVar m e) W) e i j)) = consBitVec (bvFVars b W) e :=
            hEqEnv
          rw [hEqEnv']
        rw [← hRen]
        symm
        apply closeVars_shiftBlock_eq (envMaxFVar m e) b W
        · intro u hu
          have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars (envMaxFVar m e) W) heQF
          have hlt : u < envMaxFVar mY (consBitVec (bvFVars (envMaxFVar m e) W) e) := by
            rcases Bool.or_eq_true_iff.mp hu with h1 | h2
            · exact usesVarQ_translateLePol_lt (!pol) mY _ hY _ _ h1
            · exact usesVarQ_translateBussFormPol_lt φ pol mY _ hY h2
          have hmax : envMaxFVar mY (consBitVec (bvFVars (envMaxFVar m e) W) e) ≤
              envMaxFVar m e + W :=
            Nat.max_le.mpr ⟨maxFVarBitVec_bvFVars_le _ _, Nat.le_add_right _ _⟩
          rcases Nat.lt_or_ge u (envMaxFVar m e) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨h2, Nat.lt_of_lt_of_le hlt hmax⟩
        · intro u _ hlt; omega
      change substFVar σ (closeVars (varRange b₁ W) (bodyAt env b₁)) =
        closeVars (varRange b₂ W) (bodyAt env' b₂)
      rw [hShift env hQF B hB1, hShift env' hQF' B hB2]
      let σB : Nat → QForm := fun u => if B ≤ u ∧ u < B + W then .fvar u else σ u
      have hσBQF : ∀ u, IsQFree (σB u) = true := fun u => by
        dsimp only [σB]; split
        · rfl
        · exact hσQF u
      have hCongr : substFVar σ (closeVars (varRange B W) (bodyAt env B)) =
          substFVar σB (closeVars (varRange B W) (bodyAt env B)) := by
        apply substFVar_congr
        intro u hu
        have hlt : u < b₁ := by
          rw [← hShift env hQF B hB1] at hu
          exact usesVarQ_translateBussFormPol_lt (.allB t φ) pol m env hQF hu
        have hnc : ¬(B ≤ u ∧ u < B + W) := by omega
        simp only [σB, hnc, ↓reduceIte]
      rw [hCongr]
      have hFix : ∀ v ∈ varRange B W, σB v = .fvar v := by
        intro v hv
        have hm := mem_varRange_iff.mp hv
        simp only [σB, hm, and_self, ↓reduceIte]
      have hFr : ∀ v ∈ varRange B W, ∀ u, u ≠ v →
          usesVarQ u (bodyAt env B) = true → usesVarQ v (σB u) = false := by
        intro v hv u hne hu
        have hvR := mem_varRange_iff.mp hv
        have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars B W) hQF
        have hlt : u < envMaxFVar mY (consBitVec (bvFVars B W) env) := by
          rcases Bool.or_eq_true_iff.mp hu with h1 | h2
          · exact usesVarQ_translateLePol_lt (!pol) mY _ hY _ _ h1
          · exact usesVarQ_translateBussFormPol_lt φ pol mY _ hY h2
        have hmax : envMaxFVar mY (consBitVec (bvFVars B W) env) ≤ B + W :=
          Nat.max_le.mpr ⟨maxFVarBitVec_bvFVars_le B W, by change b₁ ≤ B + W; omega⟩
        rcases Nat.lt_or_ge u B with hltB | hgeB
        · have hltb1 : u < b₁ := by
            have hnm : u ∉ varRange B W := fun hm => by
              have := mem_varRange_iff.mp hm; omega
            have huClose : usesVarQ u (closeVars (varRange B W) (bodyAt env B)) = true := by
              rw [usesVarQ_closeVars_of_not_mem hnm]; exact hu
            rw [← hShift env hQF B hB1] at huClose
            exact usesVarQ_translateBussFormPol_lt (.allB t φ) pol m env hQF huClose
          have hnc : ¬(B ≤ u ∧ u < B + W) := by omega
          simp only [σB, hnc, ↓reduceIte]
          apply usesVarQ_false_of_ge_maxFVarQ
          exact Nat.le_trans (maxFVarQ_le_maxSubstFVar σ hltb1) (by omega)
        · have hR : B ≤ u ∧ u < B + W := ⟨hgeB, Nat.lt_of_lt_of_le hlt hmax⟩
          simp only [σB, hR, and_self, ↓reduceIte]
          exact decide_eq_false hne
      rw [substFVar_closeVars_fresh σB (varRange B W) hFix hFr]
      congr 1
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars B W) hQF
      have hEnvEq : (fun i j => substFVar σB (consBitVec (bvFVars B W) env i j)) =
          consBitVec (bvFVars B W) env' := by
        funext i j
        cases i using Fin.cases with
        | zero =>
            change σB (B + j.val) = .fvar (B + j.val)
            exact hFix (B + j.val) (mem_varRange_iff.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩)
        | succ i' =>
            change substFVar σB (env i' j) = substFVar σ (env i' j)
            apply substFVar_congr
            intro u hu
            have hlt : u < b₁ := lt_envMaxFVar m env i' j hu
            have hnc : ¬(B ≤ u ∧ u < B + W) := by omega
            simp only [σB, hnc, ↓reduceIte]
      dsimp only [bodyAt]
      simp only [substFVar]
      rw [substFVar_translateLePol σB (!pol) mY _ hY _ _,
        substFVar_translateBussFormPol σB hσBQF φ pol mY _ hY, hEnvEq]

/-- Exact commutation of free-variable renaming `renameFVar f` with `translateBussFormPol`. -/
theorem renameFVar_translateBussFormPol (f : Nat → Nat) {ctx : Nat} (φ : BussForm ctx)
    (pol : Bool) (m : Fin ctx → Nat) (env : ∀ i : Fin ctx, BitVecQ (m i))
    (hQF : ∀ i, BitVecQFree (env i)) :
    renameFVar f (translateBussFormPol pol m env φ) =
      translateBussFormPol pol m (fun i j => renameFVar f (env i j)) φ :=
  substFVar_translateBussFormPol (fun u => .fvar (f u)) (fun _ => rfl) φ pol m env hQF

private theorem envMaxFVar_rename_le {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (m : Fin ctx₂ → Nat) (env : ∀ i : Fin ctx₂, BitVecQ (m i)) :
    envMaxFVar (fun i => m (r i)) (fun i => env (r i)) ≤ envMaxFVar m env := by
  have hElt : ∀ (i : Fin ctx₂), maxFVarBitVec (env i) ≤ envMaxFVar m env := by
    have hgen : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ j : Fin k, BitVecQ (m' j)) (j : Fin k),
        maxFVarBitVec (e j) ≤ envMaxFVar m' e := by
      intro k
      induction k with
      | zero => intro _ _ j; exact Fin.elim0 j
      | succ k' ih =>
          intro m' e j
          cases j using Fin.cases with
          | zero => exact Nat.le_max_left _ _
          | succ j' =>
              exact Nat.le_trans (ih (fun x => m' x.succ) (fun x => e x.succ) j')
                (Nat.le_max_right _ _)
    exact hgen m env
  have hAll : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ j : Fin k, BitVecQ (m' j)) (B : Nat),
      (∀ j, maxFVarBitVec (e j) ≤ B) → envMaxFVar m' e ≤ B := by
    intro k
    induction k with
    | zero => intro _ _ _ _; exact Nat.zero_le _
    | succ k' ih =>
        intro m' e B hB
        exact Nat.max_le.mpr ⟨hB 0, ih (fun x => m' x.succ) (fun x => e x.succ) B (fun x => hB x.succ)⟩
  exact hAll (fun i => m (r i)) (fun i => env (r i)) (envMaxFVar m env) (fun i => hElt (r i))

private theorem translateLePol_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (m : Fin ctx₂ → Nat) (env : ∀ i : Fin ctx₂, BitVecQ (m i))
    (t₁ t₂ : PV1Term false ctx₁) (pol : Bool) :
    translateLePol pol m env (t₁.rename r) (t₂.rename r) =
      translateLePol pol (fun i => m (r i)) (fun i => env (r i)) t₁ t₂ := by
  simp only [translateLePol, compileLeCircuit_rename]

private theorem translateLePol_congr_env {ctx : Nat} (pol : Bool)
    (m₁ m₂ : Fin ctx → Nat) (hm : m₁ = m₂)
    (e₁ : ∀ i, BitVecQ (m₁ i)) (e₂ : ∀ i, BitVecQ (m₂ i))
    (he : ∀ i j h1 h2, e₁ i ⟨j, h1⟩ = e₂ i ⟨j, h2⟩)
    (t₁ t₂ : PV1Term false ctx) :
    translateLePol pol m₁ e₁ t₁ t₂ = translateLePol pol m₂ e₂ t₁ t₂ := by
  subst hm
  have heq : e₁ = e₂ := by funext i ⟨j, hj⟩; exact he i j hj hj
  subst heq; rfl

/-- **Exact Syntactic Invariance under First-Order Variable Renaming (`translateBussFormPol_rename`):**
Translating `φ.rename r` under `(m, env)` produces the exact same `QForm` as translating `φ`
under the pulled-back bounds and bit-vectors `(m ∘ r, env ∘ r)`. -/
theorem translateBussFormPol_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (m : Fin ctx₂ → Nat) (env : ∀ i : Fin ctx₂, BitVecQ (m i))
    (hQF : ∀ i, BitVecQFree (env i)) :
    ∀ (φ : BussForm ctx₁) (pol : Bool),
      translateBussFormPol pol m env (φ.rename r) =
        translateBussFormPol pol (fun i => m (r i)) (fun i => env (r i)) φ
  | .bot, _ | .top, _ => rfl
  | .eq t₁ t₂, pol => by
      simp only [BussForm.rename, translateBussFormPol, compileEqCircuit_rename]
  | .le t₁ t₂, pol => translateLePol_rename r m env t₁ t₂ pol
  | .neg φ, pol => congrArg QForm.neg (translateBussFormPol_rename r m env hQF φ (!pol))
  | .conj φ ψ, pol =>
      congrArg₂ QForm.and
        (translateBussFormPol_rename r m env hQF φ pol)
        (translateBussFormPol_rename r m env hQF ψ pol)
  | .disj φ ψ, pol =>
      congrArg₂ QForm.or
        (translateBussFormPol_rename r m env hQF φ pol)
        (translateBussFormPol_rename r m env hQF ψ pol)
  | .impl φ ψ, pol =>
      congrArg₂ QForm.imp
        (translateBussFormPol_rename r m env hQF φ (!pol))
        (translateBussFormPol_rename r m env hQF ψ pol)
  | .exSharp t φ, pol => by
      dsimp only [BussForm.rename, translateBussFormPol]
      have hw : termWidth m (t.rename r) = termWidth (fun i => m (r i)) t := termWidth_rename r m t
      rw [hw]
      apply congrArg qDisj
      apply List.map_congr_left
      intro y _
      let W := termWidth (fun i => m (r i)) t
      let Wy := bitLen W
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst Wy y) hQF
      have hLiftM : (fun i => consBounds Wy m (liftRen r i)) =
          consBounds Wy (fun i => m (r i)) := by
        funext i; cases i using Fin.cases <;> rfl
      have hGuardT1 : (PV1Term.var 0 : PV1Term false (ctx₂ + 1)) =
          (PV1Term.var 0 : PV1Term false (ctx₁ + 1)).rename (liftRen r) := rfl
      have hGuardT2 : bitLenTerm ((t.rename r).rename Fin.succ) =
          (bitLenTerm (t.rename Fin.succ)).rename (liftRen r) := by
        simp only [bitLenTerm_rename, PV1Term.rename_rename]; rfl
      have hGuard : translateLePol pol (consBounds Wy m) (consBitVec (bvConst Wy y) env)
            (.var 0) (bitLenTerm ((t.rename r).rename Fin.succ)) =
          translateLePol pol (consBounds Wy (fun i => m (r i)))
            (consBitVec (bvConst Wy y) (fun i => env (r i)))
            (.var 0) (bitLenTerm (t.rename Fin.succ)) := by
        rw [hGuardT1, hGuardT2, translateLePol_rename]
        apply translateLePol_congr_env pol _ _ hLiftM
        intro i j h1 h2; cases i using Fin.cases <;> rfl
      have hBody : translateBussFormPol pol (consBounds Wy m) (consBitVec (bvConst Wy y) env)
            (φ.rename (liftRen r)) =
          translateBussFormPol pol (consBounds Wy (fun i => m (r i)))
            (consBitVec (bvConst Wy y) (fun i => env (r i))) φ := by
        rw [translateBussFormPol_rename (liftRen r) (consBounds Wy m) (consBitVec (bvConst Wy y) env) hY φ pol]
        have hDep : ∀ (m₁ m₂ : Fin (ctx₁ + 1) → Nat) (hm : m₁ = m₂)
            (e₁ : ∀ i, BitVecQ (m₁ i)) (e₂ : ∀ i, BitVecQ (m₂ i)),
            (∀ i j h1 h2, e₁ i ⟨j, h1⟩ = e₂ i ⟨j, h2⟩) →
            translateBussFormPol pol m₁ e₁ φ = translateBussFormPol pol m₂ e₂ φ := by
          intro m₁ m₂ hm e₁ e₂ he
          subst hm
          have heq : e₁ = e₂ := by funext i ⟨j, hj⟩; exact he i j hj hj
          subst heq; rfl
        apply hDep _ _ hLiftM
        intro i j h1 h2; cases i using Fin.cases <;> rfl
      exact congrArg₂ QForm.and hGuard hBody
  | .allSharp t φ, pol => by
      dsimp only [BussForm.rename, translateBussFormPol]
      have hw : termWidth m (t.rename r) = termWidth (fun i => m (r i)) t := termWidth_rename r m t
      rw [hw]
      apply congrArg qConj
      apply List.map_congr_left
      intro y _
      let W := termWidth (fun i => m (r i)) t
      let Wy := bitLen W
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst Wy y) hQF
      have hLiftM : (fun i => consBounds Wy m (liftRen r i)) =
          consBounds Wy (fun i => m (r i)) := by
        funext i; cases i using Fin.cases <;> rfl
      have hGuardT1 : (PV1Term.var 0 : PV1Term false (ctx₂ + 1)) =
          (PV1Term.var 0 : PV1Term false (ctx₁ + 1)).rename (liftRen r) := rfl
      have hGuardT2 : bitLenTerm ((t.rename r).rename Fin.succ) =
          (bitLenTerm (t.rename Fin.succ)).rename (liftRen r) := by
        simp only [bitLenTerm_rename, PV1Term.rename_rename]; rfl
      have hGuard : translateLePol (!pol) (consBounds Wy m) (consBitVec (bvConst Wy y) env)
            (.var 0) (bitLenTerm ((t.rename r).rename Fin.succ)) =
          translateLePol (!pol) (consBounds Wy (fun i => m (r i)))
            (consBitVec (bvConst Wy y) (fun i => env (r i)))
            (.var 0) (bitLenTerm (t.rename Fin.succ)) := by
        rw [hGuardT1, hGuardT2, translateLePol_rename]
        apply translateLePol_congr_env (!pol) _ _ hLiftM
        intro i j h1 h2; cases i using Fin.cases <;> rfl
      have hBody : translateBussFormPol pol (consBounds Wy m) (consBitVec (bvConst Wy y) env)
            (φ.rename (liftRen r)) =
          translateBussFormPol pol (consBounds Wy (fun i => m (r i)))
            (consBitVec (bvConst Wy y) (fun i => env (r i))) φ := by
        rw [translateBussFormPol_rename (liftRen r) (consBounds Wy m) (consBitVec (bvConst Wy y) env) hY φ pol]
        have hDep : ∀ (m₁ m₂ : Fin (ctx₁ + 1) → Nat) (hm : m₁ = m₂)
            (e₁ : ∀ i, BitVecQ (m₁ i)) (e₂ : ∀ i, BitVecQ (m₂ i)),
            (∀ i j h1 h2, e₁ i ⟨j, h1⟩ = e₂ i ⟨j, h2⟩) →
            translateBussFormPol pol m₁ e₁ φ = translateBussFormPol pol m₂ e₂ φ := by
          intro m₁ m₂ hm e₁ e₂ he
          subst hm
          have heq : e₁ = e₂ := by funext i ⟨j, hj⟩; exact he i j hj hj
          subst heq; rfl
        apply hDep _ _ hLiftM
        intro i j h1 h2; cases i using Fin.cases <;> rfl
      exact congrArg₂ QForm.imp hGuard hBody
  | .exB t φ, pol => by
      dsimp only [BussForm.rename, translateBussFormPol]
      have hw : termWidth m (t.rename r) = termWidth (fun i => m (r i)) t := termWidth_rename r m t
      let W := termWidth (fun i => m (r i)) t
      let b₂ := envMaxFVar m env
      let b₁ := envMaxFVar (fun i => m (r i)) (fun i => env (r i))
      have hb12 : b₁ ≤ b₂ := envMaxFVar_rename_le r m env
      have hLiftM : (fun i => consBounds W m (liftRen r i)) =
          consBounds W (fun i => m (r i)) := by
        funext i; cases i using Fin.cases <;> rfl
      have hGuardT1 : (PV1Term.var 0 : PV1Term false (ctx₂ + 1)) =
          (PV1Term.var 0 : PV1Term false (ctx₁ + 1)).rename (liftRen r) := rfl
      have hGuardT2 : (t.rename r).rename Fin.succ = (t.rename Fin.succ).rename (liftRen r) := by
        simp only [PV1Term.rename_rename]; rfl
      have hLhsEq : closeExVars (varRange b₂ (termWidth m (t.rename r)))
          (.and (translateLePol pol (consBounds (termWidth m (t.rename r)) m)
              (consBitVec (bvFVars b₂ (termWidth m (t.rename r))) env)
              (.var 0) ((t.rename r).rename Fin.succ))
            (translateBussFormPol pol (consBounds (termWidth m (t.rename r)) m)
              (consBitVec (bvFVars b₂ (termWidth m (t.rename r))) env) (φ.rename (liftRen r)))) =
          closeExVars (varRange b₂ W)
            (.and (translateLePol pol (consBounds W (fun i => m (r i)))
                (consBitVec (bvFVars b₂ W) (fun i => env (r i))) (.var 0) (t.rename Fin.succ))
              (translateBussFormPol pol (consBounds W (fun i => m (r i)))
                (consBitVec (bvFVars b₂ W) (fun i => env (r i))) φ)) := by
        have hGenG : ∀ (W' : Nat) (hW' : W' = W),
            translateLePol pol (consBounds W' m) (consBitVec (bvFVars b₂ W') env)
              (.var 0) ((t.rename r).rename Fin.succ) =
            translateLePol pol (consBounds W (fun i => m (r i)))
              (consBitVec (bvFVars b₂ W) (fun i => env (r i))) (.var 0) (t.rename Fin.succ) := by
          intro W' hW'
          subst hW'
          rw [hGuardT1, hGuardT2, translateLePol_rename]
          apply translateLePol_congr_env pol _ _ hLiftM
          intro i j h1 h2; cases i using Fin.cases <;> rfl
        have hGenB : ∀ (W' : Nat) (hW' : W' = W),
            translateBussFormPol pol (consBounds W' m) (consBitVec (bvFVars b₂ W') env)
              (φ.rename (liftRen r)) =
            translateBussFormPol pol (consBounds W (fun i => m (r i)))
              (consBitVec (bvFVars b₂ W) (fun i => env (r i))) φ := by
          intro W' hW'
          subst hW'
          have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars b₂ W) hQF
          rw [translateBussFormPol_rename (liftRen r) (consBounds W m) (consBitVec (bvFVars b₂ W) env) hY φ pol]
          have hDep : ∀ (m₁ m₂ : Fin (ctx₁ + 1) → Nat) (hm : m₁ = m₂)
              (e₁ : ∀ i, BitVecQ (m₁ i)) (e₂ : ∀ i, BitVecQ (m₂ i)),
              (∀ i j h1 h2, e₁ i ⟨j, h1⟩ = e₂ i ⟨j, h2⟩) →
              translateBussFormPol pol m₁ e₁ φ = translateBussFormPol pol m₂ e₂ φ := by
            intro m₁ m₂ hm e₁ e₂ he
            subst hm
            have heq : e₁ = e₂ := by funext i ⟨j, hj⟩; exact he i j hj hj
            subst heq; rfl
          apply hDep _ _ hLiftM
          intro i j h1 h2; cases i using Fin.cases <;> rfl
        rw [hGenG _ hw, hGenB _ hw, hw]
      rw [hLhsEq]
      have hQF1 : ∀ i, BitVecQFree (env (r i)) := fun i => hQF (r i)
      have hY1 := bitVecQFree_consBitVec (bitVecQFree_bvFVars b₁ W) hQF1
      have hRen : renameFVar (shiftBlock b₁ b₂ W)
          (.and (translateLePol pol (consBounds W (fun i => m (r i)))
              (consBitVec (bvFVars b₁ W) (fun i => env (r i))) (.var 0) (t.rename Fin.succ))
            (translateBussFormPol pol (consBounds W (fun i => m (r i)))
              (consBitVec (bvFVars b₁ W) (fun i => env (r i))) φ)) =
          .and (translateLePol pol (consBounds W (fun i => m (r i)))
              (consBitVec (bvFVars b₂ W) (fun i => env (r i))) (.var 0) (t.rename Fin.succ))
            (translateBussFormPol pol (consBounds W (fun i => m (r i)))
              (consBitVec (bvFVars b₂ W) (fun i => env (r i))) φ) := by
        have hEqEnv : (fun i j => renameFVar (shiftBlock b₁ b₂ W)
            (consBitVec (bvFVars b₁ W) (fun k => env (r k)) i j)) =
            consBitVec (bvFVars b₂ W) (fun k => env (r k)) := by
          funext i j
          cases i using Fin.cases with
          | zero =>
              change QForm.fvar (shiftBlock b₁ b₂ W (b₁ + j.val)) = .fvar (b₂ + j.val)
              have hc : b₁ ≤ b₁ + j.val ∧ b₁ + j.val < b₁ + W :=
                ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
              simp only [shiftBlock, hc, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          | succ i' =>
              change renameFVar (shiftBlock b₁ b₂ W) (env (r i') j) = env (r i') j
              have hid : renameFVar (shiftBlock b₁ b₂ W) (env (r i') j) =
                  renameFVar id (env (r i') j) := by
                apply renameFVar_congr
                intro u hu
                have hlt : u < b₁ := lt_envMaxFVar (fun k => m (r k)) (fun k => env (r k)) i' j hu
                have hnc : ¬(b₁ ≤ u ∧ u < b₁ + W) := by omega
                simp only [shiftBlock, hnc, ↓reduceIte, id]
              rw [hid, renameFVar_id]
        simp only [renameFVar, substFVar]
        rw [substFVar_translateLePol _ pol _ _ hY1 _ _,
          substFVar_translateBussFormPol _ (fun _ => rfl) φ pol _ _ hY1]
        have hEqEnv' : (fun i j => substFVar (fun u => QForm.fvar (shiftBlock b₁ b₂ W u))
            (consBitVec (bvFVars b₁ W) (fun k => env (r k)) i j)) =
            consBitVec (bvFVars b₂ W) (fun k => env (r k)) := hEqEnv
        rw [hEqEnv']
      rw [← hRen]
      apply closeExVars_shiftBlock_eq b₁ b₂ W
      · intro u hu
        have hlt : u < envMaxFVar (consBounds W (fun i => m (r i)))
            (consBitVec (bvFVars b₁ W) (fun i => env (r i))) := by
          rcases Bool.or_eq_true_iff.mp hu with h1 | h2
          · exact usesVarQ_translateLePol_lt pol _ _ hY1 _ _ h1
          · exact usesVarQ_translateBussFormPol_lt φ pol _ _ hY1 h2
        have hmax : envMaxFVar (consBounds W (fun i => m (r i)))
            (consBitVec (bvFVars b₁ W) (fun i => env (r i))) ≤ b₁ + W :=
          Nat.max_le.mpr ⟨maxFVarBitVec_bvFVars_le b₁ W, Nat.le_add_right _ _⟩
        rcases Nat.lt_or_ge u b₁ with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨h2, Nat.lt_of_lt_of_le hlt hmax⟩
      · intro u _ hlt; omega
  | .allB t φ, pol => by
      dsimp only [BussForm.rename, translateBussFormPol]
      have hw : termWidth m (t.rename r) = termWidth (fun i => m (r i)) t := termWidth_rename r m t
      let W := termWidth (fun i => m (r i)) t
      let b₂ := envMaxFVar m env
      let b₁ := envMaxFVar (fun i => m (r i)) (fun i => env (r i))
      have hb12 : b₁ ≤ b₂ := envMaxFVar_rename_le r m env
      have hLiftM : (fun i => consBounds W m (liftRen r i)) =
          consBounds W (fun i => m (r i)) := by
        funext i; cases i using Fin.cases <;> rfl
      have hGuardT1 : (PV1Term.var 0 : PV1Term false (ctx₂ + 1)) =
          (PV1Term.var 0 : PV1Term false (ctx₁ + 1)).rename (liftRen r) := rfl
      have hGuardT2 : (t.rename r).rename Fin.succ = (t.rename Fin.succ).rename (liftRen r) := by
        simp only [PV1Term.rename_rename]; rfl
      have hLhsEq : closeVars (varRange b₂ (termWidth m (t.rename r)))
          (.imp (translateLePol (!pol) (consBounds (termWidth m (t.rename r)) m)
              (consBitVec (bvFVars b₂ (termWidth m (t.rename r))) env)
              (.var 0) ((t.rename r).rename Fin.succ))
            (translateBussFormPol pol (consBounds (termWidth m (t.rename r)) m)
              (consBitVec (bvFVars b₂ (termWidth m (t.rename r))) env) (φ.rename (liftRen r)))) =
          closeVars (varRange b₂ W)
            (.imp (translateLePol (!pol) (consBounds W (fun i => m (r i)))
                (consBitVec (bvFVars b₂ W) (fun i => env (r i))) (.var 0) (t.rename Fin.succ))
              (translateBussFormPol pol (consBounds W (fun i => m (r i)))
                (consBitVec (bvFVars b₂ W) (fun i => env (r i))) φ)) := by
        have hGenG : ∀ (W' : Nat) (hW' : W' = W),
            translateLePol (!pol) (consBounds W' m) (consBitVec (bvFVars b₂ W') env)
              (.var 0) ((t.rename r).rename Fin.succ) =
            translateLePol (!pol) (consBounds W (fun i => m (r i)))
              (consBitVec (bvFVars b₂ W) (fun i => env (r i))) (.var 0) (t.rename Fin.succ) := by
          intro W' hW'
          subst hW'
          rw [hGuardT1, hGuardT2, translateLePol_rename]
          apply translateLePol_congr_env (!pol) _ _ hLiftM
          intro i j h1 h2; cases i using Fin.cases <;> rfl
        have hGenB : ∀ (W' : Nat) (hW' : W' = W),
            translateBussFormPol pol (consBounds W' m) (consBitVec (bvFVars b₂ W') env)
              (φ.rename (liftRen r)) =
            translateBussFormPol pol (consBounds W (fun i => m (r i)))
              (consBitVec (bvFVars b₂ W) (fun i => env (r i))) φ := by
          intro W' hW'
          subst hW'
          have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars b₂ W) hQF
          rw [translateBussFormPol_rename (liftRen r) (consBounds W m) (consBitVec (bvFVars b₂ W) env) hY φ pol]
          have hDep : ∀ (m₁ m₂ : Fin (ctx₁ + 1) → Nat) (hm : m₁ = m₂)
              (e₁ : ∀ i, BitVecQ (m₁ i)) (e₂ : ∀ i, BitVecQ (m₂ i)),
              (∀ i j h1 h2, e₁ i ⟨j, h1⟩ = e₂ i ⟨j, h2⟩) →
              translateBussFormPol pol m₁ e₁ φ = translateBussFormPol pol m₂ e₂ φ := by
            intro m₁ m₂ hm e₁ e₂ he
            subst hm
            have heq : e₁ = e₂ := by funext i ⟨j, hj⟩; exact he i j hj hj
            subst heq; rfl
          apply hDep _ _ hLiftM
          intro i j h1 h2; cases i using Fin.cases <;> rfl
        rw [hGenG _ hw, hGenB _ hw, hw]
      rw [hLhsEq]
      have hQF1 : ∀ i, BitVecQFree (env (r i)) := fun i => hQF (r i)
      have hY1 := bitVecQFree_consBitVec (bitVecQFree_bvFVars b₁ W) hQF1
      have hRen : renameFVar (shiftBlock b₁ b₂ W)
          (.imp (translateLePol (!pol) (consBounds W (fun i => m (r i)))
              (consBitVec (bvFVars b₁ W) (fun i => env (r i))) (.var 0) (t.rename Fin.succ))
            (translateBussFormPol pol (consBounds W (fun i => m (r i)))
              (consBitVec (bvFVars b₁ W) (fun i => env (r i))) φ)) =
          .imp (translateLePol (!pol) (consBounds W (fun i => m (r i)))
              (consBitVec (bvFVars b₂ W) (fun i => env (r i))) (.var 0) (t.rename Fin.succ))
            (translateBussFormPol pol (consBounds W (fun i => m (r i)))
              (consBitVec (bvFVars b₂ W) (fun i => env (r i))) φ) := by
        have hEqEnv : (fun i j => renameFVar (shiftBlock b₁ b₂ W)
            (consBitVec (bvFVars b₁ W) (fun k => env (r k)) i j)) =
            consBitVec (bvFVars b₂ W) (fun k => env (r k)) := by
          funext i j
          cases i using Fin.cases with
          | zero =>
              change QForm.fvar (shiftBlock b₁ b₂ W (b₁ + j.val)) = .fvar (b₂ + j.val)
              have hc : b₁ ≤ b₁ + j.val ∧ b₁ + j.val < b₁ + W :=
                ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
              simp only [shiftBlock, hc, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          | succ i' =>
              change renameFVar (shiftBlock b₁ b₂ W) (env (r i') j) = env (r i') j
              have hid : renameFVar (shiftBlock b₁ b₂ W) (env (r i') j) =
                  renameFVar id (env (r i') j) := by
                apply renameFVar_congr
                intro u hu
                have hlt : u < b₁ := lt_envMaxFVar (fun k => m (r k)) (fun k => env (r k)) i' j hu
                have hnc : ¬(b₁ ≤ u ∧ u < b₁ + W) := by omega
                simp only [shiftBlock, hnc, ↓reduceIte, id]
              rw [hid, renameFVar_id]
        simp only [renameFVar, substFVar]
        rw [substFVar_translateLePol _ (!pol) _ _ hY1 _ _,
          substFVar_translateBussFormPol _ (fun _ => rfl) φ pol _ _ hY1]
        have hEqEnv' : (fun i j => substFVar (fun u => QForm.fvar (shiftBlock b₁ b₂ W u))
            (consBitVec (bvFVars b₁ W) (fun k => env (r k)) i j)) =
            consBitVec (bvFVars b₂ W) (fun k => env (r k)) := hEqEnv
        rw [hEqEnv']
      rw [← hRen]
      apply closeVars_shiftBlock_eq b₁ b₂ W
      · intro u hu
        have hlt : u < envMaxFVar (consBounds W (fun i => m (r i)))
            (consBitVec (bvFVars b₁ W) (fun i => env (r i))) := by
          rcases Bool.or_eq_true_iff.mp hu with h1 | h2
          · exact usesVarQ_translateLePol_lt (!pol) _ _ hY1 _ _ h1
          · exact usesVarQ_translateBussFormPol_lt φ pol _ _ hY1 h2
        have hmax : envMaxFVar (consBounds W (fun i => m (r i)))
            (consBitVec (bvFVars b₁ W) (fun i => env (r i))) ≤ b₁ + W :=
          Nat.max_le.mpr ⟨maxFVarBitVec_bvFVars_le b₁ W, Nat.le_add_right _ _⟩
        rcases Nat.lt_or_ge u b₁ with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨h2, Nat.lt_of_lt_of_le hlt hmax⟩
      · intro u _ hlt; omega

/-! ## Section 2: Polynomial Size Bounds & Exact Standard-Model Truth Bijection -/

/-- Non-recursive polynomial formula-size envelope for a single atomic equality or inequality. -/
def atomSizePoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  ((PolyBound.const 15).mul (atomCircuitPoly t₁ t₂)).add (PolyBound.const 5)

/-- Constructive polynomial formula-size envelope `formSizePoly φ` dominating
`qSize (translateBussFormPol pol m env φ) / envMaxQSize m env`. -/
def formSizePoly {ctx : Nat} : BussForm ctx → PolyBound
  | .bot | .top => PolyBound.const 1
  | .eq t₁ t₂ | .le t₁ t₂ => atomSizePoly t₁ t₂
  | .neg φ => (formSizePoly φ).add (PolyBound.const 1)
  | .conj φ ψ | .disj φ ψ | .impl φ ψ =>
      ((formSizePoly φ).add (formSizePoly ψ)).add (PolyBound.const 1)
  | .exSharp t φ | .allSharp t φ =>
      let pW := termBitPoly t
      let pEnv := pW.max PolyBound.id
      let pGuard := (atomSizePoly (.var 0) (bitLenTerm (t.rename Fin.succ))).comp pEnv
      let pBody := (formSizePoly φ).comp pEnv
      let pBranch := (pGuard.add pBody).add (PolyBound.const 3)
      ((pW.add (PolyBound.const 1)).mul pBranch).add (PolyBound.const 1)
  | .exB t φ | .allB t φ =>
      let pW := termBitPoly t
      let pEnv := pW.max PolyBound.id
      let pGuard := (atomSizePoly (.var 0) (t.rename Fin.succ)).comp pEnv
      let pBody := (formSizePoly φ).comp pEnv
      ((pGuard.add pBody).add pW).add (PolyBound.const 2)

private theorem qListSize_map_le {α : Type} (f : α → QForm) (B : Nat) :
    ∀ l : List α, (∀ x ∈ l, qSize (f x) ≤ B) → qListSize (l.map f) ≤ l.length * B
  | [], _ => by simp only [List.map_nil, qListSize, List.length_nil, Nat.zero_mul]; exact Nat.le_refl 0
  | a :: l, hall => by
      simp only [List.map_cons, qListSize, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := hall a (List.mem_cons_self ..)
      have h2 := qListSize_map_le f B l (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      omega

private theorem envMaxQSize_cons_one {ctx w : Nat} (m : Fin ctx → Nat)
    (v : BitVecQ w) (env : ∀ i : Fin ctx, BitVecQ (m i))
    (hv : ∀ j, qSize (v j) = 1) :
    envMaxQSize (consBounds w m) (consBitVec v env) = envMaxQSize m env := by
  have h1 : maxQSizeBitVec v ≤ 1 :=
    maxQSizeBitVec_le_of_all (Nat.le_refl 1) v (fun j => Nat.le_of_eq (hv j))
  have h2 : 1 ≤ envMaxQSize m env := by
    have hgen : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ i : Fin k, BitVecQ (m' i)),
        1 ≤ envMaxQSize m' e := by
      intro k
      induction k with
      | zero => intro _ _; exact Nat.le_refl 1
      | succ k' ih => intro m' e; exact Nat.le_trans (one_le_maxQSizeBitVec (e 0)) (Nat.le_max_left _ _)
    exact hgen m env
  change Nat.max (maxQSizeBitVec v) (envMaxQSize m env) = envMaxQSize m env
  exact Nat.max_eq_right (Nat.le_trans h1 h2)

private theorem qSize_translateLePol_le (pol : Bool) {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hQF : ∀ i, BitVecQFree (env i))
    (t₁ t₂ : PV1Term false ctx) :
    qSize (translateLePol pol m env t₁ t₂) ≤
      (atomSizePoly t₁ t₂).eval (maxBitBound m) * envMaxQSize m env := by
  dsimp only [translateLePol, atomSizePoly]
  have hspec := compileLeCircuit_spec (fun _ => false) m env hQF t₁ t₂
  set res := compileLeCircuit m env t₁ t₂
  have hS : 1 ≤ envMaxQSize m env := by
    have hgen : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ i : Fin k, BitVecQ (m' i)),
        1 ≤ envMaxQSize m' e := by
      intro k
      induction k with
      | zero => intro _ _; exact Nat.le_refl 1
      | succ k' ih => intro m' e; exact Nat.le_trans (one_le_maxQSizeBitVec (e 0)) (Nat.le_max_left _ _)
    exact hgen m env
  have hq : qSize (if pol then circuitSigma res.1 res.2 else circuitPi res.1 res.2) ≤
      res.1.size * (2 * res.1.maxLeafSize + 11) + 3 := by
    cases pol
    · exact qSize_circuitPiAt_le res.1 res.2 res.1.maxFVar
    · exact qSize_circuitSigmaAt_le res.1 res.2 res.1.maxFVar
  have hSzRes : res.1.size ≤ (atomCircuitPoly t₁ t₂).eval (maxBitBound m) := hspec.2.1
  have hLfRes : res.1.maxLeafSize ≤ envMaxQSize m env := hspec.2.2.2.2.1
  have h1 : 2 * res.1.maxLeafSize + 11 ≤ 13 * envMaxQSize m env := by omega
  have h2 : res.1.size * (2 * res.1.maxLeafSize + 11) ≤
      (atomCircuitPoly t₁ t₂).eval (maxBitBound m) * (13 * envMaxQSize m env) :=
    Nat.mul_le_mul hSzRes h1
  have h3 : (atomCircuitPoly t₁ t₂).eval (maxBitBound m) * (13 * envMaxQSize m env) =
      13 * (atomCircuitPoly t₁ t₂).eval (maxBitBound m) * envMaxQSize m env := by
    rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hAdd := PolyBound.le_eval_add ((PolyBound.const 15).mul (atomCircuitPoly t₁ t₂))
    (PolyBound.const 5) (maxBitBound m)
  rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at hAdd
  have hMul := Nat.mul_le_mul_right (envMaxQSize m env) hAdd
  rw [Nat.add_mul] at hMul
  have h16 : 13 * (atomCircuitPoly t₁ t₂).eval (maxBitBound m) * envMaxQSize m env ≤
      (15 + 1) * (atomCircuitPoly t₁ t₂).eval (maxBitBound m) * envMaxQSize m env :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  omega

/-- Linear-in-`envMaxQSize` polynomial `qSize` upper bound for `translateBussFormPol`. -/
theorem qSize_translateBussFormPol_le :
    ∀ {ctx : Nat} (φ : BussForm ctx) (pol : Bool) (m : Fin ctx → Nat)
      (env : ∀ i : Fin ctx, BitVecQ (m i)),
      (∀ i, BitVecQFree (env i)) →
      qSize (translateBussFormPol pol m env φ) ≤
        (formSizePoly φ).eval (maxBitBound m) * envMaxQSize m env
  | _, .bot, _, m, env, _ | _, .top, _, m, env, _ => by
      simp only [translateBussFormPol, qSize, formSizePoly, PolyBound.eval_const]
      have hS : 1 ≤ envMaxQSize m env := by
        have hgen : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ i : Fin k, BitVecQ (m' i)),
            1 ≤ envMaxQSize m' e := by
          intro k
          induction k with
          | zero => intro _ _; exact Nat.le_refl 1
          | succ k' ih => intro m' e; exact Nat.le_trans (one_le_maxQSizeBitVec (e 0)) (Nat.le_max_left _ _)
        exact hgen m env
      omega
  | _, .eq t₁ t₂, pol, m, env, hQF => by
      dsimp only [translateBussFormPol, formSizePoly, atomSizePoly]
      have hspec := compileEqCircuit_spec (fun _ => false) m env hQF t₁ t₂
      set res := compileEqCircuit m env t₁ t₂
      have hS : 1 ≤ envMaxQSize m env := by
        have hgen : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ i : Fin k, BitVecQ (m' i)),
            1 ≤ envMaxQSize m' e := by
          intro k
          induction k with
          | zero => intro _ _; exact Nat.le_refl 1
          | succ k' ih => intro m' e; exact Nat.le_trans (one_le_maxQSizeBitVec (e 0)) (Nat.le_max_left _ _)
        exact hgen m env
      have hq : qSize (if pol then circuitSigma res.1 res.2 else circuitPi res.1 res.2) ≤
          res.1.size * (2 * res.1.maxLeafSize + 11) + 3 := by
        cases pol
        · exact qSize_circuitPiAt_le res.1 res.2 res.1.maxFVar
        · exact qSize_circuitSigmaAt_le res.1 res.2 res.1.maxFVar
      have hSzRes : res.1.size ≤ (atomCircuitPoly t₁ t₂).eval (maxBitBound m) := hspec.2.1
      have hLfRes : res.1.maxLeafSize ≤ envMaxQSize m env := hspec.2.2.2.2.1
      have h1 : 2 * res.1.maxLeafSize + 11 ≤ 13 * envMaxQSize m env := by omega
      have h2 : res.1.size * (2 * res.1.maxLeafSize + 11) ≤
          (atomCircuitPoly t₁ t₂).eval (maxBitBound m) * (13 * envMaxQSize m env) :=
        Nat.mul_le_mul hSzRes h1
      have h3 : (atomCircuitPoly t₁ t₂).eval (maxBitBound m) * (13 * envMaxQSize m env) =
          13 * (atomCircuitPoly t₁ t₂).eval (maxBitBound m) * envMaxQSize m env := by
        rw [Nat.mul_left_comm, Nat.mul_assoc]
      have hAdd := PolyBound.le_eval_add ((PolyBound.const 15).mul (atomCircuitPoly t₁ t₂))
        (PolyBound.const 5) (maxBitBound m)
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at hAdd
      have hMul := Nat.mul_le_mul_right (envMaxQSize m env) hAdd
      rw [Nat.add_mul] at hMul
      have h16 : 13 * (atomCircuitPoly t₁ t₂).eval (maxBitBound m) * envMaxQSize m env ≤
          (15 + 1) * (atomCircuitPoly t₁ t₂).eval (maxBitBound m) * envMaxQSize m env :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      omega
  | _, .le t₁ t₂, pol, m, env, hQF => qSize_translateLePol_le pol m env hQF t₁ t₂
  | _, .neg φ, pol, m, env, hQF => by
      have ih := qSize_translateBussFormPol_le φ (!pol) m env hQF
      have hAdd := PolyBound.le_eval_add (formSizePoly φ) (PolyBound.const 1) (maxBitBound m)
      rw [PolyBound.eval_const] at hAdd
      have hMul := Nat.mul_le_mul_right (envMaxQSize m env) hAdd
      rw [Nat.add_mul] at hMul
      have hS : 1 ≤ envMaxQSize m env := by
        have hgen : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ i : Fin k, BitVecQ (m' i)),
            1 ≤ envMaxQSize m' e := by
          intro k
          induction k with
          | zero => intro _ _; exact Nat.le_refl 1
          | succ k' ih => intro m' e; exact Nat.le_trans (one_le_maxQSizeBitVec (e 0)) (Nat.le_max_left _ _)
        exact hgen m env
      simp only [translateBussFormPol, qSize, formSizePoly] at hMul ⊢
      omega
  | _, .conj φ ψ, pol, m, env, hQF | _, .disj φ ψ, pol, m, env, hQF => by
      have ih1 := qSize_translateBussFormPol_le φ pol m env hQF
      have ih2 := qSize_translateBussFormPol_le ψ pol m env hQF
      have hA1 := PolyBound.le_eval_add (formSizePoly φ) (formSizePoly ψ) (maxBitBound m)
      have hA2 := PolyBound.le_eval_add ((formSizePoly φ).add (formSizePoly ψ))
        (PolyBound.const 1) (maxBitBound m)
      rw [PolyBound.eval_const] at hA2
      have hMul := Nat.mul_le_mul_right (envMaxQSize m env) (Nat.le_trans (Nat.add_le_add_right hA1 2) hA2)
      rw [Nat.add_mul, Nat.add_mul] at hMul
      have hS : 1 ≤ envMaxQSize m env := by
        have hgen : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ i : Fin k, BitVecQ (m' i)),
            1 ≤ envMaxQSize m' e := by
          intro k
          induction k with
          | zero => intro _ _; exact Nat.le_refl 1
          | succ k' ih => intro m' e; exact Nat.le_trans (one_le_maxQSizeBitVec (e 0)) (Nat.le_max_left _ _)
        exact hgen m env
      simp only [translateBussFormPol, qSize, formSizePoly] at hMul ⊢
      omega
  | _, .impl φ ψ, pol, m, env, hQF => by
      have ih1 := qSize_translateBussFormPol_le φ (!pol) m env hQF
      have ih2 := qSize_translateBussFormPol_le ψ pol m env hQF
      have hA1 := PolyBound.le_eval_add (formSizePoly φ) (formSizePoly ψ) (maxBitBound m)
      have hA2 := PolyBound.le_eval_add ((formSizePoly φ).add (formSizePoly ψ))
        (PolyBound.const 1) (maxBitBound m)
      rw [PolyBound.eval_const] at hA2
      have hMul := Nat.mul_le_mul_right (envMaxQSize m env) (Nat.le_trans (Nat.add_le_add_right hA1 2) hA2)
      rw [Nat.add_mul, Nat.add_mul] at hMul
      have hS : 1 ≤ envMaxQSize m env := by
        have hgen : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ i : Fin k, BitVecQ (m' i)),
            1 ≤ envMaxQSize m' e := by
          intro k
          induction k with
          | zero => intro _ _; exact Nat.le_refl 1
          | succ k' ih => intro m' e; exact Nat.le_trans (one_le_maxQSizeBitVec (e 0)) (Nat.le_max_left _ _)
        exact hgen m env
      simp only [translateBussFormPol, qSize, formSizePoly] at hMul ⊢
      omega
  | _, .exSharp t φ, pol, m, env, hQF => by
      dsimp only [translateBussFormPol, formSizePoly]
      let M := maxBitBound m
      let S := envMaxQSize m env
      let W := termWidth m t
      let Wy := bitLen W
      let pW := termBitPoly t
      let pEnv := pW.max PolyBound.id
      let pGuard := (atomSizePoly (.var 0) (bitLenTerm (t.rename Fin.succ))).comp pEnv
      let pBody := (formSizePoly φ).comp pEnv
      let pBranch := (pGuard.add pBody).add (PolyBound.const 3)
      have hS : 1 ≤ S := by
        have hgen : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ i : Fin k, BitVecQ (m' i)),
            1 ≤ envMaxQSize m' e := by
          intro k
          induction k with
          | zero => intro _ _; exact Nat.le_refl 1
          | succ k' ih => intro m' e; exact Nat.le_trans (one_le_maxQSizeBitVec (e 0)) (Nat.le_max_left _ _)
        exact hgen m env
      have hWLe : W ≤ pW.eval M := termWidth_le_poly m t
      have hEnvM : maxBitBound (consBounds Wy m) ≤ pEnv.eval M := by
        simp only [maxBitBound_consBounds]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans (bitLen_le_self W) (Nat.le_trans hWLe (PolyBound.le_eval_max_left _ _ M)),
           Nat.le_trans (by rw [PolyBound.eval_id]; omega) (PolyBound.le_eval_max_right _ _ M)⟩
      have hEach : ∀ y ∈ List.range (W + 1),
          qSize (.and (translateLePol pol (consBounds Wy m) (consBitVec (bvConst Wy y) env)
                (.var 0) (bitLenTerm (t.rename Fin.succ)))
              (translateBussFormPol pol (consBounds Wy m) (consBitVec (bvConst Wy y) env) φ)) + 1 ≤
            pBranch.eval M * S := by
        intro y _
        have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst Wy y) hQF
        have hSEq : envMaxQSize (consBounds Wy m) (consBitVec (bvConst Wy y) env) = S :=
          envMaxQSize_cons_one m (bvConst Wy y) env (qSize_bvConst Wy y)
        have hG := qSize_translateLePol_le pol (consBounds Wy m) (consBitVec (bvConst Wy y) env) hY
          (.var 0) (bitLenTerm (t.rename Fin.succ))
        have hB := qSize_translateBussFormPol_le φ pol (consBounds Wy m)
          (consBitVec (bvConst Wy y) env) hY
        rw [hSEq] at hG hB
        have hG' : (atomSizePoly (.var 0) (bitLenTerm (t.rename Fin.succ))).eval
            (maxBitBound (consBounds Wy m)) ≤ pGuard.eval M :=
          Nat.le_trans ((atomSizePoly _ _).eval_mono hEnvM) (PolyBound.le_eval_comp _ _ M)
        have hB' : (formSizePoly φ).eval (maxBitBound (consBounds Wy m)) ≤ pBody.eval M :=
          Nat.le_trans ((formSizePoly φ).eval_mono hEnvM) (PolyBound.le_eval_comp _ _ M)
        have hA1 := PolyBound.le_eval_add pGuard pBody M
        have hA2 := PolyBound.le_eval_add (pGuard.add pBody) (PolyBound.const 3) M
        rw [PolyBound.eval_const] at hA2
        have hMul := Nat.mul_le_mul_right S (Nat.le_trans (Nat.add_le_add_right hA1 4) hA2)
        rw [Nat.add_mul, Nat.add_mul] at hMul
        have hGM := Nat.mul_le_mul_right S hG'
        have hBM := Nat.mul_le_mul_right S hB'
        simp only [qSize]
        change qSize (translateLePol pol (consBounds Wy m) (consBitVec (bvConst Wy y) env)
            (.var 0) (bitLenTerm (t.rename Fin.succ))) +
          qSize (translateBussFormPol pol (consBounds Wy m) (consBitVec (bvConst Wy y) env) φ) + 1 + 1 ≤
          ((pGuard.add pBody).add (PolyBound.const 3)).eval M * S
        omega
      rw [qSize_qDisj]
      let f : Nat → QForm := fun y => QForm.and
        (translateLePol pol (consBounds Wy m) (consBitVec (bvConst Wy y) env)
          (.var 0) (bitLenTerm (t.rename Fin.succ)))
        (translateBussFormPol pol (consBounds Wy m) (consBitVec (bvConst Wy y) env) φ)
      have hList := qListSize_map_le f (pBranch.eval M * S - 1) (List.range (W + 1)) (fun y hy => by
        have := hEach y hy; dsimp only [f]; omega)
      rw [List.length_range] at hList
      rw [List.length_map, List.length_range]
      have hStep1 : qListSize ((List.range (W + 1)).map f) + (W + 1) ≤
          (W + 1) * (pBranch.eval M * S) := by
        have hpos : 1 ≤ pBranch.eval M * S := by
          have := pBranch.eval_pos M
          have := Nat.mul_le_mul this hS
          simpa only [Nat.one_mul] using this
        have hSub : (W + 1) * (pBranch.eval M * S - 1) + (W + 1) = (W + 1) * (pBranch.eval M * S) := by
          have : (pBranch.eval M * S - 1) + 1 = pBranch.eval M * S := by omega
          rw [← Nat.mul_add_one, this]
        omega
      have hW1 : W + 1 ≤ (pW.add (PolyBound.const 1)).eval M := by
        have := PolyBound.le_eval_add pW (PolyBound.const 1) M
        rw [PolyBound.eval_const] at this; omega
      have hProd : (W + 1) * (pBranch.eval M * S) ≤
          ((pW.add (PolyBound.const 1)).mul pBranch).eval M * S := by
        rw [PolyBound.eval_mul, Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ hW1
      have hFinal := PolyBound.le_eval_add ((pW.add (PolyBound.const 1)).mul pBranch)
        (PolyBound.const 1) M
      rw [PolyBound.eval_const] at hFinal
      have hFMul := Nat.mul_le_mul_right S hFinal
      rw [Nat.add_mul] at hFMul
      change qListSize ((List.range (W + 1)).map f) + (W + 1) + 1 ≤
        (((pW.add (PolyBound.const 1)).mul pBranch).add (PolyBound.const 1)).eval M * S
      omega
  | _, .allSharp t φ, pol, m, env, hQF => by
      dsimp only [translateBussFormPol, formSizePoly]
      let M := maxBitBound m
      let S := envMaxQSize m env
      let W := termWidth m t
      let Wy := bitLen W
      let pW := termBitPoly t
      let pEnv := pW.max PolyBound.id
      let pGuard := (atomSizePoly (.var 0) (bitLenTerm (t.rename Fin.succ))).comp pEnv
      let pBody := (formSizePoly φ).comp pEnv
      let pBranch := (pGuard.add pBody).add (PolyBound.const 3)
      have hS : 1 ≤ S := by
        have hgen : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ i : Fin k, BitVecQ (m' i)),
            1 ≤ envMaxQSize m' e := by
          intro k
          induction k with
          | zero => intro _ _; exact Nat.le_refl 1
          | succ k' ih => intro m' e; exact Nat.le_trans (one_le_maxQSizeBitVec (e 0)) (Nat.le_max_left _ _)
        exact hgen m env
      have hWLe : W ≤ pW.eval M := termWidth_le_poly m t
      have hEnvM : maxBitBound (consBounds Wy m) ≤ pEnv.eval M := by
        simp only [maxBitBound_consBounds]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans (bitLen_le_self W) (Nat.le_trans hWLe (PolyBound.le_eval_max_left _ _ M)),
           Nat.le_trans (by rw [PolyBound.eval_id]; omega) (PolyBound.le_eval_max_right _ _ M)⟩
      have hEach : ∀ y ∈ List.range (W + 1),
          qSize (.imp (translateLePol (!pol) (consBounds Wy m) (consBitVec (bvConst Wy y) env)
                (.var 0) (bitLenTerm (t.rename Fin.succ)))
              (translateBussFormPol pol (consBounds Wy m) (consBitVec (bvConst Wy y) env) φ)) + 1 ≤
            pBranch.eval M * S := by
        intro y _
        have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst Wy y) hQF
        have hSEq : envMaxQSize (consBounds Wy m) (consBitVec (bvConst Wy y) env) = S :=
          envMaxQSize_cons_one m (bvConst Wy y) env (qSize_bvConst Wy y)
        have hG := qSize_translateLePol_le (!pol) (consBounds Wy m) (consBitVec (bvConst Wy y) env) hY
          (.var 0) (bitLenTerm (t.rename Fin.succ))
        have hB := qSize_translateBussFormPol_le φ pol (consBounds Wy m)
          (consBitVec (bvConst Wy y) env) hY
        rw [hSEq] at hG hB
        have hG' : (atomSizePoly (.var 0) (bitLenTerm (t.rename Fin.succ))).eval
            (maxBitBound (consBounds Wy m)) ≤ pGuard.eval M :=
          Nat.le_trans ((atomSizePoly _ _).eval_mono hEnvM) (PolyBound.le_eval_comp _ _ M)
        have hB' : (formSizePoly φ).eval (maxBitBound (consBounds Wy m)) ≤ pBody.eval M :=
          Nat.le_trans ((formSizePoly φ).eval_mono hEnvM) (PolyBound.le_eval_comp _ _ M)
        have hA1 := PolyBound.le_eval_add pGuard pBody M
        have hA2 := PolyBound.le_eval_add (pGuard.add pBody) (PolyBound.const 3) M
        rw [PolyBound.eval_const] at hA2
        have hMul := Nat.mul_le_mul_right S (Nat.le_trans (Nat.add_le_add_right hA1 4) hA2)
        rw [Nat.add_mul, Nat.add_mul] at hMul
        have hGM := Nat.mul_le_mul_right S hG'
        have hBM := Nat.mul_le_mul_right S hB'
        simp only [qSize]
        change qSize (translateLePol (!pol) (consBounds Wy m) (consBitVec (bvConst Wy y) env)
            (.var 0) (bitLenTerm (t.rename Fin.succ))) +
          qSize (translateBussFormPol pol (consBounds Wy m) (consBitVec (bvConst Wy y) env) φ) + 1 + 1 ≤
          ((pGuard.add pBody).add (PolyBound.const 3)).eval M * S
        omega
      rw [qSize_qConj]
      let f : Nat → QForm := fun y => QForm.imp
        (translateLePol (!pol) (consBounds Wy m) (consBitVec (bvConst Wy y) env)
          (.var 0) (bitLenTerm (t.rename Fin.succ)))
        (translateBussFormPol pol (consBounds Wy m) (consBitVec (bvConst Wy y) env) φ)
      have hList := qListSize_map_le f (pBranch.eval M * S - 1) (List.range (W + 1)) (fun y hy => by
        have := hEach y hy; dsimp only [f]; omega)
      rw [List.length_range] at hList
      rw [List.length_map, List.length_range]
      have hStep1 : qListSize ((List.range (W + 1)).map f) + (W + 1) ≤
          (W + 1) * (pBranch.eval M * S) := by
        have hpos : 1 ≤ pBranch.eval M * S := by
          have := pBranch.eval_pos M
          have := Nat.mul_le_mul this hS
          simpa only [Nat.one_mul] using this
        have hSub : (W + 1) * (pBranch.eval M * S - 1) + (W + 1) = (W + 1) * (pBranch.eval M * S) := by
          have : (pBranch.eval M * S - 1) + 1 = pBranch.eval M * S := by omega
          rw [← Nat.mul_add_one, this]
        omega
      have hW1 : W + 1 ≤ (pW.add (PolyBound.const 1)).eval M := by
        have := PolyBound.le_eval_add pW (PolyBound.const 1) M
        rw [PolyBound.eval_const] at this; omega
      have hProd : (W + 1) * (pBranch.eval M * S) ≤
          ((pW.add (PolyBound.const 1)).mul pBranch).eval M * S := by
        rw [PolyBound.eval_mul, Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ hW1
      have hFinal := PolyBound.le_eval_add ((pW.add (PolyBound.const 1)).mul pBranch)
        (PolyBound.const 1) M
      rw [PolyBound.eval_const] at hFinal
      have hFMul := Nat.mul_le_mul_right S hFinal
      rw [Nat.add_mul] at hFMul
      change qListSize ((List.range (W + 1)).map f) + (W + 1) + 1 ≤
        (((pW.add (PolyBound.const 1)).mul pBranch).add (PolyBound.const 1)).eval M * S
      omega
  | _, .exB t φ, pol, m, env, hQF => by
      dsimp only [translateBussFormPol, formSizePoly]
      let M := maxBitBound m
      let S := envMaxQSize m env
      let W := termWidth m t
      let base := envMaxFVar m env
      let pW := termBitPoly t
      let pEnv := pW.max PolyBound.id
      let pGuard := (atomSizePoly (.var 0) (t.rename Fin.succ)).comp pEnv
      let pBody := (formSizePoly φ).comp pEnv
      have hS : 1 ≤ S := by
        have hgen : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ i : Fin k, BitVecQ (m' i)),
            1 ≤ envMaxQSize m' e := by
          intro k
          induction k with
          | zero => intro _ _; exact Nat.le_refl 1
          | succ k' ih => intro m' e; exact Nat.le_trans (one_le_maxQSizeBitVec (e 0)) (Nat.le_max_left _ _)
        exact hgen m env
      have hWLe : W ≤ pW.eval M := termWidth_le_poly m t
      have hEnvM : maxBitBound (consBounds W m) ≤ pEnv.eval M := by
        simp only [maxBitBound_consBounds]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans hWLe (PolyBound.le_eval_max_left _ _ M),
           Nat.le_trans (by rw [PolyBound.eval_id]; omega) (PolyBound.le_eval_max_right _ _ M)⟩
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars base W) hQF
      have hSEq : envMaxQSize (consBounds W m) (consBitVec (bvFVars base W) env) = S :=
        envMaxQSize_cons_one m (bvFVars base W) env (qSize_bvFVars base W)
      have hG := qSize_translateLePol_le pol (consBounds W m) (consBitVec (bvFVars base W) env) hY
        (.var 0) (t.rename Fin.succ)
      have hB := qSize_translateBussFormPol_le φ pol (consBounds W m)
        (consBitVec (bvFVars base W) env) hY
      rw [hSEq] at hG hB
      have hG' : (atomSizePoly (.var 0) (t.rename Fin.succ)).eval
          (maxBitBound (consBounds W m)) ≤ pGuard.eval M :=
        Nat.le_trans ((atomSizePoly _ _).eval_mono hEnvM) (PolyBound.le_eval_comp _ _ M)
      have hB' : (formSizePoly φ).eval (maxBitBound (consBounds W m)) ≤ pBody.eval M :=
        Nat.le_trans ((formSizePoly φ).eval_mono hEnvM) (PolyBound.le_eval_comp _ _ M)
      have hGM := Nat.mul_le_mul_right S hG'
      have hBM := Nat.mul_le_mul_right S hB'
      have hWM : W ≤ pW.eval M * S :=
        Nat.le_trans hWLe (Nat.le_mul_of_pos_right _ hS)
      have hA1 := PolyBound.le_eval_add pGuard pBody M
      have hA2 := PolyBound.le_eval_add (pGuard.add pBody) pW M
      have hA3 := PolyBound.le_eval_add ((pGuard.add pBody).add pW) (PolyBound.const 2) M
      rw [PolyBound.eval_const] at hA3
      have hMul := Nat.mul_le_mul_right S
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right hA1 _) hA2) 3) hA3)
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at hMul
      rw [qSize_closeExVars, varRange_length]
      simp only [qSize]
      change qSize (translateLePol pol (consBounds W m) (consBitVec (bvFVars base W) env)
          (.var 0) (t.rename Fin.succ)) +
        qSize (translateBussFormPol pol (consBounds W m) (consBitVec (bvFVars base W) env) φ) + 1 + W ≤
        (((pGuard.add pBody).add pW).add (PolyBound.const 2)).eval M * S
      omega
  | _, .allB t φ, pol, m, env, hQF => by
      dsimp only [translateBussFormPol, formSizePoly]
      let M := maxBitBound m
      let S := envMaxQSize m env
      let W := termWidth m t
      let base := envMaxFVar m env
      let pW := termBitPoly t
      let pEnv := pW.max PolyBound.id
      let pGuard := (atomSizePoly (.var 0) (t.rename Fin.succ)).comp pEnv
      let pBody := (formSizePoly φ).comp pEnv
      have hS : 1 ≤ S := by
        have hgen : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ i : Fin k, BitVecQ (m' i)),
            1 ≤ envMaxQSize m' e := by
          intro k
          induction k with
          | zero => intro _ _; exact Nat.le_refl 1
          | succ k' ih => intro m' e; exact Nat.le_trans (one_le_maxQSizeBitVec (e 0)) (Nat.le_max_left _ _)
        exact hgen m env
      have hWLe : W ≤ pW.eval M := termWidth_le_poly m t
      have hEnvM : maxBitBound (consBounds W m) ≤ pEnv.eval M := by
        simp only [maxBitBound_consBounds]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans hWLe (PolyBound.le_eval_max_left _ _ M),
           Nat.le_trans (by rw [PolyBound.eval_id]; omega) (PolyBound.le_eval_max_right _ _ M)⟩
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars base W) hQF
      have hSEq : envMaxQSize (consBounds W m) (consBitVec (bvFVars base W) env) = S :=
        envMaxQSize_cons_one m (bvFVars base W) env (qSize_bvFVars base W)
      have hG := qSize_translateLePol_le (!pol) (consBounds W m) (consBitVec (bvFVars base W) env) hY
        (.var 0) (t.rename Fin.succ)
      have hB := qSize_translateBussFormPol_le φ pol (consBounds W m)
        (consBitVec (bvFVars base W) env) hY
      rw [hSEq] at hG hB
      have hG' : (atomSizePoly (.var 0) (t.rename Fin.succ)).eval
          (maxBitBound (consBounds W m)) ≤ pGuard.eval M :=
        Nat.le_trans ((atomSizePoly _ _).eval_mono hEnvM) (PolyBound.le_eval_comp _ _ M)
      have hB' : (formSizePoly φ).eval (maxBitBound (consBounds W m)) ≤ pBody.eval M :=
        Nat.le_trans ((formSizePoly φ).eval_mono hEnvM) (PolyBound.le_eval_comp _ _ M)
      have hGM := Nat.mul_le_mul_right S hG'
      have hBM := Nat.mul_le_mul_right S hB'
      have hWM : W ≤ pW.eval M * S :=
        Nat.le_trans hWLe (Nat.le_mul_of_pos_right _ hS)
      have hA1 := PolyBound.le_eval_add pGuard pBody M
      have hA2 := PolyBound.le_eval_add (pGuard.add pBody) pW M
      have hA3 := PolyBound.le_eval_add ((pGuard.add pBody).add pW) (PolyBound.const 2) M
      rw [PolyBound.eval_const] at hA3
      have hMul := Nat.mul_le_mul_right S
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right hA1 _) hA2) 3) hA3)
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at hMul
      have hCloseSz : ∀ (vs : List Nat) (ψ : QForm), qSize (closeVars vs ψ) = qSize ψ + vs.length := by
        intro vs ψ
        induction vs with
        | nil => simp [closeVars]
        | cons v vs ih => simp [closeVars, qSize, qSize_closeOne, ih]; omega
      rw [hCloseSz, varRange_length]
      simp only [qSize]
      change qSize (translateLePol (!pol) (consBounds W m) (consBitVec (bvFVars base W) env)
          (.var 0) (t.rename Fin.succ)) +
        qSize (translateBussFormPol pol (consBounds W m) (consBitVec (bvFVars base W) env) φ) + 1 + W ≤
        (((pGuard.add pBody).add pW).add (PolyBound.const 2)).eval M * S
      omega

/-- Polynomial formula-size bound for `translateBussForm m φ`. -/
theorem qSize_translateBussForm_le_poly {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx) :
    qSize (translateBussForm m φ) ≤ (formSizePoly φ).eval (maxBitBound m) := by
  have h := qSize_translateBussFormPol_le φ true m (stdVarEnv m) (bitVecQFree_stdVarEnv m)
  rwa [envMaxQSize_stdVarEnv, Nat.mul_one] at h

/-- Polynomial formula-size bound for `translateBussFormNeg m φ`. -/
theorem qSize_translateBussFormNeg_le_poly {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx) :
    qSize (translateBussFormNeg m φ) ≤ (formSizePoly φ).eval (maxBitBound m) := by
  have h := qSize_translateBussFormPol_le φ false m (stdVarEnv m) (bitVecQFree_stdVarEnv m)
  rwa [envMaxQSize_stdVarEnv, Nat.mul_one] at h

private theorem evalTermPure_lt_two_pow_termWidth {ctx : Nat} (ρ : Nat → Bool)
    (m : Fin ctx → Nat) (env : ∀ i : Fin ctx, BitVecQ (m i)) (hQF : ∀ i, BitVecQFree (env i))
    (t : PV1Term false ctx) :
    evalTermPure (fun i => bvEval ρ (env i)) t < 2 ^ termWidth m t := by
  have hspec := compileTerm_spec ρ m env hQF t QCircuit.empty
  rw [← hspec.2.1]
  exact bvEvalWires_lt_two_pow _ _ _

private theorem qEval_qDisj_iff (ρ : Nat → Bool) :
    ∀ fs : List QForm, qEval ρ (qDisj fs) = true ↔ ∃ f ∈ fs, qEval ρ f = true
  | [] => ⟨fun h => Bool.noConfusion h, fun ⟨_, hm, _⟩ => by cases hm⟩
  | f :: fs => by
      change (qEval ρ f || qEval ρ (qDisj fs)) = true ↔ _
      rw [Bool.or_eq_true, qEval_qDisj_iff ρ fs]
      constructor
      · rintro (h | ⟨g, hg, hq⟩)
        · exact ⟨f, List.mem_cons_self .., h⟩
        · exact ⟨g, List.mem_cons_of_mem _ hg, hq⟩
      · rintro ⟨g, hg, hq⟩
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact Or.inl hq
        · exact Or.inr ⟨g, hg', hq⟩

private theorem qEval_qConj_iff (ρ : Nat → Bool) :
    ∀ fs : List QForm, qEval ρ (qConj fs) = true ↔ ∀ f ∈ fs, qEval ρ f = true
  | [] => ⟨(fun _ _ hm => by cases hm), fun _ => rfl⟩
  | f :: fs => by
      change (qEval ρ f && qEval ρ (qConj fs)) = true ↔ _
      rw [Bool.and_eq_true, qEval_qConj_iff ρ fs]
      constructor
      · rintro ⟨h1, h2⟩ g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact h1
        · exact h2 g hg'
      · intro hall
        exact ⟨hall f (List.mem_cons_self ..), fun g hg => hall g (List.mem_cons_of_mem _ hg)⟩

private theorem bussEvalTermPure_weaken {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat)
    (t : PV1Term false ctx) :
    evalTermPure (consEnv y ρ) (t.rename Fin.succ) = evalTermPure ρ t := by
  dsimp only [evalTermPure]; rw [evalTerm_rename]; rfl

private theorem eval_translateLePol_iff (pol : Bool) {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hQF : ∀ i, BitVecQFree (env i))
    (t₁ t₂ : PV1Term false ctx) (ρ : Nat → Bool) :
    qEval ρ (translateLePol pol m env t₁ t₂) = true ↔
      evalTermPure (fun i => bvEval ρ (env i)) t₁ ≤ evalTermPure (fun i => bvEval ρ (env i)) t₂ := by
  dsimp only [translateLePol]
  have hspec := compileLeCircuit_spec ρ m env hQF t₁ t₂
  cases pol
  · exact (qEval_circuitPi_iff _ ρ hspec.2.2.1 hspec.1).trans hspec.2.2.2.2.2
  · exact (qEval_circuitSigma_iff _ ρ hspec.2.2.1 hspec.1).trans hspec.2.2.2.2.2

/-- **Exact Truth-Preservation Bijection for `translateBussFormPol` (`eval_translateBussFormPol_iff`):**
For every polarity `pol`, bit-bounds `m`, quantifier-free environment `env`, Boolean assignment `ρ`,
and bounded-arithmetic formula `φ`, `translateBussFormPol pol m env φ` evaluates to `true` under `ρ`
if and only if `Sat (fun i => bvEval ρ (env i)) φ` holds in `ℕ`. -/
theorem eval_translateBussFormPol_iff :
    ∀ {ctx : Nat} (φ : BussForm ctx) (pol : Bool) (m : Fin ctx → Nat)
      (env : ∀ i : Fin ctx, BitVecQ (m i)),
      (∀ i, BitVecQFree (env i)) →
      ∀ ρ : Nat → Bool,
        qEval ρ (translateBussFormPol pol m env φ) = true ↔
          Sat (fun i => bvEval ρ (env i)) φ
  | _, .bot, _, _, _, _, _ => ⟨fun h => Bool.noConfusion h, False.elim⟩
  | _, .top, _, _, _, _, _ => ⟨fun _ => trivial, fun _ => rfl⟩
  | _, .eq t₁ t₂, pol, m, env, hQF, ρ => by
      dsimp only [translateBussFormPol, Sat]
      have hspec := compileEqCircuit_spec ρ m env hQF t₁ t₂
      cases pol
      · exact (qEval_circuitPi_iff _ ρ hspec.2.2.1 hspec.1).trans hspec.2.2.2.2.2
      · exact (qEval_circuitSigma_iff _ ρ hspec.2.2.1 hspec.1).trans hspec.2.2.2.2.2
  | _, .le t₁ t₂, pol, m, env, hQF, ρ => eval_translateLePol_iff pol m env hQF t₁ t₂ ρ
  | _, .neg φ, pol, m, env, hQF, ρ => by
      dsimp only [translateBussFormPol, Sat]
      have ih := eval_translateBussFormPol_iff φ (!pol) m env hQF ρ
      change (!(qEval ρ (translateBussFormPol (!pol) m env φ))) = true ↔ _
      rw [Bool.not_eq_true']
      constructor
      · intro hf ht
        have htrue := ih.mpr ht
        rw [hf] at htrue
        exact Bool.noConfusion htrue
      · intro hnot
        cases hq : qEval ρ (translateBussFormPol (!pol) m env φ) with
        | false => rfl
        | true => exact (hnot (ih.mp hq)).elim
  | _, .conj φ ψ, pol, m, env, hQF, ρ => by
      dsimp only [translateBussFormPol, Sat]
      change (qEval ρ _ && qEval ρ _) = true ↔ _
      rw [Bool.and_eq_true]
      exact and_congr (eval_translateBussFormPol_iff φ pol m env hQF ρ)
        (eval_translateBussFormPol_iff ψ pol m env hQF ρ)
  | _, .disj φ ψ, pol, m, env, hQF, ρ => by
      dsimp only [translateBussFormPol, Sat]
      change (qEval ρ _ || qEval ρ _) = true ↔ _
      rw [Bool.or_eq_true]
      exact or_congr (eval_translateBussFormPol_iff φ pol m env hQF ρ)
        (eval_translateBussFormPol_iff ψ pol m env hQF ρ)
  | _, .impl φ ψ, pol, m, env, hQF, ρ => by
      dsimp only [translateBussFormPol, Sat]
      have ih1 := eval_translateBussFormPol_iff φ (!pol) m env hQF ρ
      have ih2 := eval_translateBussFormPol_iff ψ pol m env hQF ρ
      change (!(qEval ρ _) || qEval ρ _) = true ↔ _
      rw [Bool.or_eq_true, Bool.not_eq_true']
      constructor
      · intro h hp
        rcases h with hf | ht
        · have h1 := ih1.mpr hp
          rw [hf] at h1; exact Bool.noConfusion h1
        · exact ih2.mp ht
      · intro himp
        cases hq : qEval ρ (translateBussFormPol (!pol) m env φ) with
        | false => exact Or.inl rfl
        | true => exact Or.inr (ih2.mpr (himp (ih1.mp hq)))
  | _, .exSharp t φ, pol, m, env, hQF, ρ => by
      dsimp only [translateBussFormPol, Sat]
      let W := termWidth m t
      let Wy := bitLen W
      rw [qEval_qDisj_iff]
      have hBL : bitLen (evalTermPure (fun i => bvEval ρ (env i)) t) ≤ W :=
        bitLen_le_iff_lt_two_pow.mpr (evalTermPure_lt_two_pow_termWidth ρ m env hQF t)
      constructor
      · rintro ⟨f, hf, hq⟩
        rcases List.mem_map.mp hf with ⟨y, hy, rfl⟩
        have hyW : y ≤ W := Nat.le_of_lt_succ (List.mem_range.mp hy)
        have hyBL : bitLen y ≤ Wy := bitLen_mono hyW
        have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst Wy y) hQF
        have hEnvVal : (fun i => bvEval ρ (consBitVec (bvConst Wy y) env i)) =
            consEnv y (fun i => bvEval ρ (env i)) := by
          funext i
          cases i using Fin.cases with
          | zero => exact bvEval_bvConst ρ hyBL
          | succ _ => rfl
        simp only [qEval, evalQ, Bool.and_eq_true] at hq
        have hG := (eval_translateLePol_iff pol (consBounds Wy m) (consBitVec (bvConst Wy y) env) hY
          (.var 0) (bitLenTerm (t.rename Fin.succ)) ρ).mp hq.1
        have hB := (eval_translateBussFormPol_iff φ pol (consBounds Wy m)
          (consBitVec (bvConst Wy y) env) hY ρ).mp hq.2
        rw [hEnvVal] at hG hB
        change y ≤ evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (bitLenTerm (t.rename Fin.succ)) at hG
        rw [evalTermPure_bitLenTerm, bussEvalTermPure_weaken] at hG
        exact ⟨y, hG, hB⟩
      · rintro ⟨y, hy, hsat⟩
        have hyW : y ≤ W := Nat.le_trans hy hBL
        have hyBL : bitLen y ≤ Wy := bitLen_mono hyW
        have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst Wy y) hQF
        have hEnvVal : (fun i => bvEval ρ (consBitVec (bvConst Wy y) env i)) =
            consEnv y (fun i => bvEval ρ (env i)) := by
          funext i
          cases i using Fin.cases with
          | zero => exact bvEval_bvConst ρ hyBL
          | succ _ => rfl
        refine ⟨_, List.mem_map.mpr ⟨y, List.mem_range.mpr (Nat.lt_succ_of_le hyW), rfl⟩, ?_⟩
        simp only [qEval, evalQ, Bool.and_eq_true]
        refine ⟨(eval_translateLePol_iff pol (consBounds Wy m) (consBitVec (bvConst Wy y) env) hY
            (.var 0) (bitLenTerm (t.rename Fin.succ)) ρ).mpr ?_,
          (eval_translateBussFormPol_iff φ pol (consBounds Wy m)
            (consBitVec (bvConst Wy y) env) hY ρ).mpr ?_⟩
        · rw [hEnvVal]
          change y ≤ evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (bitLenTerm (t.rename Fin.succ))
          rw [evalTermPure_bitLenTerm, bussEvalTermPure_weaken]
          exact hy
        · rw [hEnvVal]; exact hsat
  | _, .allSharp t φ, pol, m, env, hQF, ρ => by
      dsimp only [translateBussFormPol, Sat]
      let W := termWidth m t
      let Wy := bitLen W
      rw [qEval_qConj_iff]
      have hBL : bitLen (evalTermPure (fun i => bvEval ρ (env i)) t) ≤ W :=
        bitLen_le_iff_lt_two_pow.mpr (evalTermPure_lt_two_pow_termWidth ρ m env hQF t)
      constructor
      · intro hall y hy
        have hyW : y ≤ W := Nat.le_trans hy hBL
        have hyBL : bitLen y ≤ Wy := bitLen_mono hyW
        have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst Wy y) hQF
        have hEnvVal : (fun i => bvEval ρ (consBitVec (bvConst Wy y) env i)) =
            consEnv y (fun i => bvEval ρ (env i)) := by
          funext i
          cases i using Fin.cases with
          | zero => exact bvEval_bvConst ρ hyBL
          | succ _ => rfl
        have hf := hall _ (List.mem_map.mpr ⟨y, List.mem_range.mpr (Nat.lt_succ_of_le hyW), rfl⟩)
        change (!(qEval ρ _) || qEval ρ _) = true at hf
        rcases Bool.or_eq_true_iff.mp hf with hGf | hBt
        · have hGtrue : qEval ρ (translateLePol (!pol) (consBounds Wy m)
              (consBitVec (bvConst Wy y) env) (.var 0) (bitLenTerm (t.rename Fin.succ))) = true := by
            apply (eval_translateLePol_iff (!pol) _ _ hY _ _ ρ).mpr
            rw [hEnvVal]
            change y ≤ evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (bitLenTerm (t.rename Fin.succ))
            rw [evalTermPure_bitLenTerm, bussEvalTermPure_weaken]
            exact hy
          rw [hGtrue] at hGf; exact Bool.noConfusion hGf
        · have hB := (eval_translateBussFormPol_iff φ pol _ _ hY ρ).mp hBt
          rwa [hEnvVal] at hB
      · intro hall f hf
        rcases List.mem_map.mp hf with ⟨y, hy, rfl⟩
        have hyW : y ≤ W := Nat.le_of_lt_succ (List.mem_range.mp hy)
        have hyBL : bitLen y ≤ Wy := bitLen_mono hyW
        have hY := bitVecQFree_consBitVec (bitVecQFree_bvConst Wy y) hQF
        have hEnvVal : (fun i => bvEval ρ (consBitVec (bvConst Wy y) env i)) =
            consEnv y (fun i => bvEval ρ (env i)) := by
          funext i
          cases i using Fin.cases with
          | zero => exact bvEval_bvConst ρ hyBL
          | succ _ => rfl
        change (!(qEval ρ _) || qEval ρ _) = true
        cases hq : qEval ρ (translateLePol (!pol) (consBounds Wy m)
            (consBitVec (bvConst Wy y) env) (.var 0) (bitLenTerm (t.rename Fin.succ))) with
        | false => rfl
        | true =>
            apply Bool.or_eq_true_iff.mpr; right
            have hG := (eval_translateLePol_iff (!pol) _ _ hY _ _ ρ).mp hq
            rw [hEnvVal] at hG
            change y ≤ evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (bitLenTerm (t.rename Fin.succ)) at hG
            rw [evalTermPure_bitLenTerm, bussEvalTermPure_weaken] at hG
            apply (eval_translateBussFormPol_iff φ pol _ _ hY ρ).mpr
            rw [hEnvVal]
            exact hall y hG
  | _, .exB t φ, pol, m, env, hQF, ρ => by
      dsimp only [translateBussFormPol, Sat]
      let W := termWidth m t
      let base := envMaxFVar m env
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars base W) hQF
      have hlc : lcQ 0 (.and (translateLePol pol (consBounds W m)
            (consBitVec (bvFVars base W) env) (.var 0) (t.rename Fin.succ))
          (translateBussFormPol pol (consBounds W m) (consBitVec (bvFVars base W) env) φ)) = true :=
        Bool.and_eq_true_iff.mpr
          ⟨lcQ_translateLePol pol _ _ hY _ _, lcQ_translateBussFormPol φ pol _ _ hY⟩
      rw [qEval_closeExVars_iff ρ hlc (varRange base W)]
      have hTailEq : ∀ (bs : List Bool), bs.length = W →
          ∀ i : Fin _, bvEval (updateEnvList ρ (varRange base W) bs) (env i) = bvEval ρ (env i) := by
        intro bs hlen i
        apply bvEval_eq_of_testBit
        intro j
        rcases Nat.lt_or_ge j (m i) with hj | hj
        · simp only [hj, ↓reduceDIte]
          apply qEval_congr_env
          intro u hu
          have hlt : u < base := lt_envMaxFVar m env i ⟨j, hj⟩ hu
          rw [updateEnvList_varRange ρ base W bs hlen u]
          have hnc : ¬(base ≤ u ∧ u < base + W) := by omega
          simp only [hnc, ↓reduceDIte]
        · have hnot : ¬(j < m i) := Nat.not_lt.mpr hj
          simp only [hnot, ↓reduceDIte]
      constructor
      · rintro ⟨bs, hlen, hq⟩
        rw [varRange_length] at hlen
        let ρ' := updateEnvList ρ (varRange base W) bs
        let y := bvEval ρ' (bvFVars base W)
        have hEnvVal : (fun i => bvEval ρ' (consBitVec (bvFVars base W) env i)) =
            consEnv y (fun i => bvEval ρ (env i)) := by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => exact hTailEq bs hlen j
        simp only [qEval, evalQ, Bool.and_eq_true] at hq
        have hG := (eval_translateLePol_iff pol (consBounds W m) (consBitVec (bvFVars base W) env) hY
          (.var 0) (t.rename Fin.succ) ρ').mp hq.1
        have hB := (eval_translateBussFormPol_iff φ pol (consBounds W m)
          (consBitVec (bvFVars base W) env) hY ρ').mp hq.2
        rw [hEnvVal] at hG hB
        change y ≤ evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (t.rename Fin.succ) at hG
        rw [bussEvalTermPure_weaken] at hG
        exact ⟨y, hG, hB⟩
      · rintro ⟨y, hy, hsat⟩
        have htLt : evalTermPure (fun i => bvEval ρ (env i)) t < 2 ^ W :=
          evalTermPure_lt_two_pow_termWidth ρ m env hQF t
        have hyBL : bitLen y ≤ W := bitLen_le_iff_lt_two_pow.mpr (Nat.lt_of_le_of_lt hy htLt)
        let bs := natToBitList W y
        have hlen : bs.length = W := natToBitList_length W y
        refine ⟨bs, by rw [varRange_length, hlen], ?_⟩
        let ρ' := updateEnvList ρ (varRange base W) bs
        have hEnvVal : (fun i => bvEval ρ' (consBitVec (bvFVars base W) env i)) =
            consEnv y (fun i => bvEval ρ (env i)) := by
          funext i
          cases i using Fin.cases with
          | zero => exact bvEval_bvFVars_update_nat ρ base W y hyBL
          | succ j => exact hTailEq bs hlen j
        simp only [qEval, evalQ, Bool.and_eq_true]
        refine ⟨(eval_translateLePol_iff pol (consBounds W m) (consBitVec (bvFVars base W) env) hY
            (.var 0) (t.rename Fin.succ) ρ').mpr ?_,
          (eval_translateBussFormPol_iff φ pol (consBounds W m)
            (consBitVec (bvFVars base W) env) hY ρ').mpr ?_⟩
        · rw [hEnvVal]
          change y ≤ evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (t.rename Fin.succ)
          rw [bussEvalTermPure_weaken]; exact hy
        · rw [hEnvVal]; exact hsat
  | _, .allB t φ, pol, m, env, hQF, ρ => by
      dsimp only [translateBussFormPol, Sat]
      let W := termWidth m t
      let base := envMaxFVar m env
      have hY := bitVecQFree_consBitVec (bitVecQFree_bvFVars base W) hQF
      have hlc : lcQ 0 (.imp (translateLePol (!pol) (consBounds W m)
            (consBitVec (bvFVars base W) env) (.var 0) (t.rename Fin.succ))
          (translateBussFormPol pol (consBounds W m) (consBitVec (bvFVars base W) env) φ)) = true :=
        Bool.and_eq_true_iff.mpr
          ⟨lcQ_translateLePol (!pol) _ _ hY _ _, lcQ_translateBussFormPol φ pol _ _ hY⟩
      rw [qEval_closeVars_iff ρ hlc (varRange base W)]
      have hTailEq : ∀ (bs : List Bool), bs.length = W →
          ∀ i : Fin _, bvEval (updateEnvList ρ (varRange base W) bs) (env i) = bvEval ρ (env i) := by
        intro bs hlen i
        apply bvEval_eq_of_testBit
        intro j
        rcases Nat.lt_or_ge j (m i) with hj | hj
        · simp only [hj, ↓reduceDIte]
          apply qEval_congr_env
          intro u hu
          have hlt : u < base := lt_envMaxFVar m env i ⟨j, hj⟩ hu
          rw [updateEnvList_varRange ρ base W bs hlen u]
          have hnc : ¬(base ≤ u ∧ u < base + W) := by omega
          simp only [hnc, ↓reduceDIte]
        · have hnot : ¬(j < m i) := Nat.not_lt.mpr hj
          simp only [hnot, ↓reduceDIte]
      constructor
      · intro hall y hy
        have htLt : evalTermPure (fun i => bvEval ρ (env i)) t < 2 ^ W :=
          evalTermPure_lt_two_pow_termWidth ρ m env hQF t
        have hyBL : bitLen y ≤ W := bitLen_le_iff_lt_two_pow.mpr (Nat.lt_of_le_of_lt hy htLt)
        let bs := natToBitList W y
        have hlen : bs.length = W := natToBitList_length W y
        let ρ' := updateEnvList ρ (varRange base W) bs
        have hEnvVal : (fun i => bvEval ρ' (consBitVec (bvFVars base W) env i)) =
            consEnv y (fun i => bvEval ρ (env i)) := by
          funext i
          cases i using Fin.cases with
          | zero => exact bvEval_bvFVars_update_nat ρ base W y hyBL
          | succ j => exact hTailEq bs hlen j
        have hsat := hall bs (by rw [varRange_length, hlen])
        change (!(qEval ρ' _) || qEval ρ' _) = true at hsat
        rcases Bool.or_eq_true_iff.mp hsat with hGf | hBt
        · have hGtrue : qEval ρ' (translateLePol (!pol) (consBounds W m)
              (consBitVec (bvFVars base W) env) (.var 0) (t.rename Fin.succ)) = true := by
            apply (eval_translateLePol_iff (!pol) _ _ hY _ _ ρ').mpr
            rw [hEnvVal]
            change y ≤ evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (t.rename Fin.succ)
            rw [bussEvalTermPure_weaken]; exact hy
          rw [hGtrue] at hGf; exact Bool.noConfusion hGf
        · have hB := (eval_translateBussFormPol_iff φ pol _ _ hY ρ').mp hBt
          rwa [hEnvVal] at hB
      · intro hall bs hlen
        rw [varRange_length] at hlen
        let ρ' := updateEnvList ρ (varRange base W) bs
        let y := bvEval ρ' (bvFVars base W)
        have hEnvVal : (fun i => bvEval ρ' (consBitVec (bvFVars base W) env i)) =
            consEnv y (fun i => bvEval ρ (env i)) := by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => exact hTailEq bs hlen j
        change (!(qEval ρ' _) || qEval ρ' _) = true
        cases hq : qEval ρ' (translateLePol (!pol) (consBounds W m)
            (consBitVec (bvFVars base W) env) (.var 0) (t.rename Fin.succ)) with
        | false => rfl
        | true =>
            apply Bool.or_eq_true_iff.mpr; right
            have hG := (eval_translateLePol_iff (!pol) _ _ hY _ _ ρ').mp hq
            rw [hEnvVal] at hG
            change y ≤ evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (t.rename Fin.succ) at hG
            rw [bussEvalTermPure_weaken] at hG
            apply (eval_translateBussFormPol_iff φ pol _ _ hY ρ').mpr
            rw [hEnvVal]
            exact hall y hG

/-- **Exact Truth-Preservation Bijection (`eval_translateBussForm_iff`):**
For every `BussForm ctx`, bit-bounds `m`, and standard-model assignment `ρ : Fin ctx → Nat`
satisfying `∀ i, bitLen (ρ i) ≤ m i`, `translateBussForm m φ` evaluates to `true` under
`encodeEnvBits m ρ` if and only if `Sat ρ φ` holds in `ℕ`. -/
theorem eval_translateBussForm_iff {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx)
    (ρ : Fin ctx → Nat) (hρ : ∀ i : Fin ctx, bitLen (ρ i) ≤ m i) :
    qEval (encodeEnvBits m ρ) (translateBussForm m φ) = true ↔ Sat ρ φ := by
  have h := eval_translateBussFormPol_iff φ true m (stdVarEnv m) (bitVecQFree_stdVarEnv m)
    (encodeEnvBits m ρ)
  have hEnv : (fun i => bvEval (encodeEnvBits m ρ) (stdVarEnv m i)) = ρ :=
    funext (bvEval_stdVarEnv_encodeEnvBits m ρ hρ)
  rwa [hEnv] at h

/-- Exact truth-preservation bijection for the negative (`Π^q_1`) translation `translateBussFormNeg`. -/
theorem eval_translateBussFormNeg_iff {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx)
    (ρ : Fin ctx → Nat) (hρ : ∀ i : Fin ctx, bitLen (ρ i) ≤ m i) :
    qEval (encodeEnvBits m ρ) (translateBussFormNeg m φ) = true ↔ Sat ρ φ := by
  have h := eval_translateBussFormPol_iff φ false m (stdVarEnv m) (bitVecQFree_stdVarEnv m)
    (encodeEnvBits m ρ)
  have hEnv : (fun i => bvEval (encodeEnvBits m ρ) (stdVarEnv m i)) = ρ :=
    funext (bvEval_stdVarEnv_encodeEnvBits m ρ hρ)
  rwa [hEnv] at h

/-! ## Section 3: Unified Embedding & Translation of `T¹₂` `PV1SharpFormula` and `Sigma1bFormula` -/

/-- Embed a sharply bounded `PV1SharpFormula` into `BussForm`. -/
def sharpToBussForm {ctx : Nat} : PV1SharpFormula ctx → BussForm ctx
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq t₁ t₂
  | .le t₁ t₂ => .le t₁ t₂
  | .neg φ => .neg (sharpToBussForm φ)
  | .conj φ ψ => .conj (sharpToBussForm φ) (sharpToBussForm ψ)
  | .disj φ ψ => .disj (sharpToBussForm φ) (sharpToBussForm ψ)
  | .impl φ ψ => .impl (sharpToBussForm φ) (sharpToBussForm ψ)
  | .sAll b φ => .allSharp b (sharpToBussForm φ)
  | .sEx b φ => .exSharp b (sharpToBussForm φ)

/-- Embed a `T¹₂` `Sigma1bFormula` into `BussForm`. -/
def sigma1bToBussForm {ctx : Nat} : Sigma1bFormula ctx → BussForm ctx
  | .sharp q => sharpToBussForm q
  | .conj φ ψ => .conj (sigma1bToBussForm φ) (sigma1bToBussForm ψ)
  | .disj φ ψ => .disj (sigma1bToBussForm φ) (sigma1bToBussForm ψ)
  | .bEx b body => .exB b (sigma1bToBussForm body)

/-- Every `sharpToBussForm q` satisfies `IsSigma0b = true`. -/
theorem isSigma0b_sharpToBussForm {ctx : Nat} :
    ∀ q : PV1SharpFormula ctx, IsSigma0b (sharpToBussForm q) = true
  | .bot | .top | .eq _ _ | .le _ _ => rfl
  | .neg φ => isSigma0b_sharpToBussForm φ
  | .conj φ ψ | .disj φ ψ | .impl φ ψ =>
      Bool.and_eq_true_iff.mpr ⟨isSigma0b_sharpToBussForm φ, isSigma0b_sharpToBussForm ψ⟩
  | .sAll _ φ | .sEx _ φ => isSigma0b_sharpToBussForm φ

/-- Every `sigma1bToBussForm φ` satisfies `IsSigma1b = true`. -/
theorem isSigma1b_sigma1bToBussForm {ctx : Nat} :
    ∀ φ : Sigma1bFormula ctx, IsSigma1b (sigma1bToBussForm φ) = true
  | .sharp q => isSigma1b_of_isSigma0b (isSigma0b_sharpToBussForm q)
  | .conj φ ψ | .disj φ ψ =>
      Bool.and_eq_true_iff.mpr ⟨isSigma1b_sigma1bToBussForm φ, isSigma1b_sigma1bToBussForm ψ⟩
  | .bEx _ body => isSigma1b_sigma1bToBussForm body

/-- `sharpToBussForm` commutes identically with variable renaming. -/
theorem sharpToBussForm_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) :
    ∀ q : PV1SharpFormula ctx₁, sharpToBussForm (q.rename r) = (sharpToBussForm q).rename r
  | .bot | .top | .eq _ _ | .le _ _ => rfl
  | .neg φ => congrArg BussForm.neg (sharpToBussForm_rename r φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (sharpToBussForm_rename r φ) (sharpToBussForm_rename r ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (sharpToBussForm_rename r φ) (sharpToBussForm_rename r ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (sharpToBussForm_rename r φ) (sharpToBussForm_rename r ψ)
  | .sAll _ φ => congrArg (BussForm.allSharp _) (sharpToBussForm_rename (liftRen r) φ)
  | .sEx _ φ => congrArg (BussForm.exSharp _) (sharpToBussForm_rename (liftRen r) φ)

/-- `sharpToBussForm` commutes identically with term substitution. -/
theorem sharpToBussForm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) :
    ∀ q : PV1SharpFormula ctx₁, sharpToBussForm (q.subst σ) = (sharpToBussForm q).subst σ
  | .bot | .top | .eq _ _ | .le _ _ => rfl
  | .neg φ => congrArg BussForm.neg (sharpToBussForm_subst σ φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (sharpToBussForm_subst σ φ) (sharpToBussForm_subst σ ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (sharpToBussForm_subst σ φ) (sharpToBussForm_subst σ ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (sharpToBussForm_subst σ φ) (sharpToBussForm_subst σ ψ)
  | .sAll _ φ => congrArg (BussForm.allSharp _) (sharpToBussForm_subst (liftSubst σ) φ)
  | .sEx _ φ => congrArg (BussForm.exSharp _) (sharpToBussForm_subst (liftSubst σ) φ)

/-- `sigma1bToBussForm` commutes identically with variable renaming. -/
theorem sigma1bToBussForm_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) :
    ∀ φ : Sigma1bFormula ctx₁, sigma1bToBussForm (φ.rename r) = (sigma1bToBussForm φ).rename r
  | .sharp q => sharpToBussForm_rename r q
  | .conj φ ψ => congrArg₂ BussForm.conj (sigma1bToBussForm_rename r φ) (sigma1bToBussForm_rename r ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (sigma1bToBussForm_rename r φ) (sigma1bToBussForm_rename r ψ)
  | .bEx _ body => congrArg (BussForm.exB _) (sigma1bToBussForm_rename (liftRen r) body)

/-- `sigma1bToBussForm` commutes identically with term substitution. -/
theorem sigma1bToBussForm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) :
    ∀ φ : Sigma1bFormula ctx₁, sigma1bToBussForm (φ.subst σ) = (sigma1bToBussForm φ).subst σ
  | .sharp q => sharpToBussForm_subst σ q
  | .conj φ ψ => congrArg₂ BussForm.conj (sigma1bToBussForm_subst σ φ) (sigma1bToBussForm_subst σ ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (sigma1bToBussForm_subst σ φ) (sigma1bToBussForm_subst σ ψ)
  | .bEx _ body => congrArg (BussForm.exB _) (sigma1bToBussForm_subst (liftSubst σ) body)

/-- Exact semantic agreement between `Sat ρ (sharpToBussForm q)` and `evalSharp ρ q = true`. -/
theorem sat_sharpToBussForm_iff {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ q : PV1SharpFormula ctx, Sat ρ (sharpToBussForm q) ↔ evalSharp ρ q = true
  | .bot => ⟨False.elim, fun h => Bool.noConfusion h⟩
  | .top => ⟨fun _ => rfl, fun _ => trivial⟩
  | .eq _ _ => by dsimp only [sharpToBussForm, Sat, evalSharp]; exact decide_eq_true_iff.symm
  | .le _ _ => by dsimp only [sharpToBussForm, Sat, evalSharp]; exact decide_eq_true_iff.symm
  | .neg φ => by
      simp only [sharpToBussForm, Sat, evalSharp, Bool.not_eq_true']
      have ih := sat_sharpToBussForm_iff ρ φ
      constructor
      · intro hnot
        cases he : evalSharp ρ φ with
        | false => rfl
        | true => exact (hnot (ih.mpr he)).elim
      · intro hf ht
        have he := ih.mp ht
        rw [hf] at he; exact Bool.noConfusion he
  | .conj φ ψ => by
      simp only [sharpToBussForm, Sat, evalSharp, Bool.and_eq_true]
      exact and_congr (sat_sharpToBussForm_iff ρ φ) (sat_sharpToBussForm_iff ρ ψ)
  | .disj φ ψ => by
      simp only [sharpToBussForm, Sat, evalSharp, Bool.or_eq_true]
      exact or_congr (sat_sharpToBussForm_iff ρ φ) (sat_sharpToBussForm_iff ρ ψ)
  | .impl φ ψ => by
      simp only [sharpToBussForm, Sat, evalSharp, Bool.or_eq_true, Bool.not_eq_true']
      have ih1 := sat_sharpToBussForm_iff ρ φ
      have ih2 := sat_sharpToBussForm_iff ρ ψ
      constructor
      · intro himp
        cases he : evalSharp ρ φ with
        | false => exact Or.inl rfl
        | true => exact Or.inr (ih2.mp (himp (ih1.mpr he)))
      · intro h hp
        rcases h with hf | ht
        · have he := ih1.mp hp; rw [hf] at he; exact Bool.noConfusion he
        · exact ih2.mpr ht
  | .sAll b φ => by
      simp only [sharpToBussForm, Sat, evalSharp_sAll_iff]
      constructor
      · intro h y hy; exact (sat_sharpToBussForm_iff (consEnv y ρ) φ).mp (h y hy)
      · intro h y hy; exact (sat_sharpToBussForm_iff (consEnv y ρ) φ).mpr (h y hy)
  | .sEx b φ => by
      simp only [sharpToBussForm, Sat, evalSharp_sEx_iff]
      constructor
      · rintro ⟨y, hy, h⟩; exact ⟨y, hy, (sat_sharpToBussForm_iff (consEnv y ρ) φ).mp h⟩
      · rintro ⟨y, hy, h⟩; exact ⟨y, hy, (sat_sharpToBussForm_iff (consEnv y ρ) φ).mpr h⟩

/-- Exact semantic agreement between `Sat ρ (sigma1bToBussForm φ)` and `evalSigma1b ρ φ`. -/
theorem sat_sigma1bToBussForm_iff {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ φ : Sigma1bFormula ctx, Sat ρ (sigma1bToBussForm φ) ↔ evalSigma1b ρ φ
  | .sharp q => sat_sharpToBussForm_iff ρ q
  | .conj φ ψ => and_congr (sat_sigma1bToBussForm_iff ρ φ) (sat_sigma1bToBussForm_iff ρ ψ)
  | .disj φ ψ => or_congr (sat_sigma1bToBussForm_iff ρ φ) (sat_sigma1bToBussForm_iff ρ ψ)
  | .bEx _ body => by
      simp only [sigma1bToBussForm, Sat, evalSigma1b]
      constructor
      · rintro ⟨y, hy, h⟩; exact ⟨y, hy, (sat_sigma1bToBussForm_iff (consEnv y ρ) body).mp h⟩
      · rintro ⟨y, hy, h⟩; exact ⟨y, hy, (sat_sigma1bToBussForm_iff (consEnv y ρ) body).mpr h⟩

/-- Canonical `Σ^q_1` propositional translation of a `T¹₂` `Sigma1bFormula` at bit-bounds `m`. -/
def translateSigma1b {ctx : Nat} (m : Fin ctx → Nat) (φ : Sigma1bFormula ctx) : QForm :=
  translateBussForm m (sigma1bToBussForm φ)

/-- Every `translateSigma1b m φ` belongs to `IsSigmaQ 1`. -/
theorem isSigmaQ1_translateSigma1b {ctx : Nat} (m : Fin ctx → Nat) (φ : Sigma1bFormula ctx) :
    IsSigmaQ 1 (translateSigma1b m φ) = true :=
  isSigmaQ1_translateBussForm m (isSigma1b_sigma1bToBussForm φ)

/-- Polynomial formula-size bound for `translateSigma1b m φ`. -/
theorem qSize_translateSigma1b_le_poly {ctx : Nat} (m : Fin ctx → Nat) (φ : Sigma1bFormula ctx) :
    qSize (translateSigma1b m φ) ≤ (formSizePoly (sigma1bToBussForm φ)).eval (maxBitBound m) :=
  qSize_translateBussForm_le_poly m (sigma1bToBussForm φ)

/-- **Exact Truth-Preservation Bijection for `T¹₂` Formulas (`eval_translateSigma1b_iff`):**
For every `Sigma1bFormula ctx`, bit-bounds `m`, and `ρ : Fin ctx → Nat` with
`∀ i, bitLen (ρ i) ≤ m i`, `translateSigma1b m φ` evaluates to `true` under `encodeEnvBits m ρ`
if and only if `evalSigma1b ρ φ` holds in `ℕ`. -/
theorem eval_translateSigma1b_iff {ctx : Nat} (m : Fin ctx → Nat) (φ : Sigma1bFormula ctx)
    (ρ : Fin ctx → Nat) (hρ : ∀ i : Fin ctx, bitLen (ρ i) ≤ m i) :
    qEval (encodeEnvBits m ρ) (translateSigma1b m φ) = true ↔ evalSigma1b ρ φ :=
  (eval_translateBussForm_iff m (sigma1bToBussForm φ) ρ hρ).trans
    (sat_sigma1bToBussForm_iff ρ φ)

end PNP.S12ToG1Star
