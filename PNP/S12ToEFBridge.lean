/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.S12ToG1StarCompiler

/-!
# Quantifier-Free Tseitin Bridge and `S¹₂ → Extended Frege` Proof Compiler

This module bridges the recursive `S¹₂ → G_1^*` structural proof compiler
(`PNP.S12ToG1StarCompiler`) to Extended Frege (`EFDeriv` via `QuantifiedFregeGEquiv.efOfG1Star`
and `ef_p_simulates_g1Star`).

Because `translateBussForm m φ` introduces existential circuit-wire quantifiers even for sharply
bounded (`Σ₀ᵇ`) formulas, `QuantifiedFregeGEquiv.efOfG1Star` requires quantifier-free end-sequents
(`allSigOrPi 0 Γ = true`, `allSigOrPi 0 Δ = true`). We compile every `Σ₀ᵇ` formula `φ` into a
single polynomial-size Boolean circuit `compileSigma0bCircuit` and define the quantifier-free
Tseitin formula
`translateBussFormQFree m φ := qConj (circuitDefList r.circuit (totalBits m)) → fvar (totalBits m + r.wire)`
over `qFreeVarCount m φ := totalBits m + r.circuit.size` propositional variables.

## Contents

1. **Section 1 — Single-Circuit Compilation of `Σ₀ᵇ` Formulas (`compileSigma0bCircuit`):**
   `ExtCWire`, `rangeFrom`, `compileFoldOr`, `compileFoldAnd`, `sigma0bCircPoly`,
   `compileSigma0bCircuit`, and `compileSigma0bCircuit_spec`.
2. **Section 2 — Quantifier-Free Tseitin Translation and Exact Semantics:**
   `translateBussFormQFree`, `qFreeVarCount`, `isQFree_translateBussFormQFree`,
   `qVarsLt_translateBussFormQFree`, `tseitinAssign`, `eval_translateBussFormQFree_iff`,
   `eval_translateBussFormQFree_tseitinAssign_iff`, and `valid_translateBussFormQFree_iff`.
3. **Section 3 — Constructive `G_1^*` Equivalence Bridge (`g1StarB_sigma0b_circuit_equiv`):**
   `gStarB_qIff_mp`, `gStarB_qIff_mpr`, gate-level `G_1^*` equivalences, fold equivalences,
   `g1StarB_sigma0b_circuit_equiv`, and `g1StarB_translateBussForm_to_qFree`.
4. **Section 4 — `S¹₂ → Extended Frege` Compilation Theorems:**
   `s12_proof_compiles_to_poly_ef`, `is12_proof_compiles_to_poly_ef`,
   `fullS12_proof_compiles_to_poly_ef`, `fullIS12_proof_compiles_to_poly_ef`,
   `foS12_proof_compiles_to_poly_ef`, and multi-formula `Σ₀ᵇ` sequent compilation
   (`bussSeqForm`, `s12_seq_proof_compiles_to_poly_ef`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.S12ToG1Star

open PNP.QuantifiedFregeG
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing

/-! ## Section 1: Single-Circuit Compilation of `Σ₀ᵇ` Formulas -/

/-- General circuit extension (`c0.Extends circuit`) returning a single output wire. -/
structure ExtCWire (c0 : QCircuit) : Type where
  circuit : QCircuit
  wire : Nat
  ext : c0.Extends circuit
  lt : wire < circuit.size

/-- Embed a pure-logic `CWire c0` into an `ExtCWire c0`. -/
def CWire.toExtCWire {c0 : QCircuit} (r : CWire c0) : ExtCWire c0 :=
  ⟨r.circuit, r.wire, c0.extends_of_logicExtends r.ext, r.lt⟩

/-- Contiguous natural-number list `[start, start + 1, …, start + len - 1]`. -/
def rangeFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: rangeFrom (start + 1) n

/-- `rangeFrom s n` equals `(List.range n).map (· + s)`. -/
theorem rangeFrom_eq_map_range (s : Nat) :
    ∀ n : Nat, rangeFrom s n = (List.range n).map (fun k => s + k)
  | 0 => rfl
  | n + 1 => by
      have h1 : List.range (n + 1) = 0 :: (List.range n).map Nat.succ := by
        induction n with
        | zero => rfl
        | succ m ih =>
            conv_lhs => rw [List.range_succ, ih]
            conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton]
            rfl
      rw [h1, List.map_cons, List.map_map, rangeFrom, rangeFrom_eq_map_range (s + 1) n]
      simp only [Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro k _
      change s + 1 + k = s + (k + 1)
      omega

/-- `rangeFrom 0 n` equals `List.range n`. -/
theorem rangeFrom_zero_eq_range (n : Nat) : rangeFrom 0 n = List.range n := by
  rw [rangeFrom_eq_map_range 0 n]
  simpa only [Nat.zero_add] using List.map_id' (List.range n)

/-- Compile the right-nested disjunction of a `len`-step wire family starting at index `start`. -/
def compileFoldOr (c : QCircuit) (start : Nat) :
    (len : Nat) → (∀ (_y : Nat) (c' : QCircuit), c.Extends c' → ExtCWire c') → ExtCWire c
  | 0, _ => (addConstFalse c).toExtCWire
  | n + 1, f =>
      let r1 := f start c c.extends_refl
      let r2 := compileFoldOr r1.circuit (start + 1) n (fun y c' hExt =>
        f y c' (c.extends_trans r1.ext hExt))
      let rOr := addOr r2.circuit r1.wire r2.wire
        (Nat.lt_of_lt_of_le r1.lt (r1.circuit.size_le_of_extends r2.ext)) r2.lt
      ⟨rOr.circuit, rOr.wire,
        c.extends_trans (c.extends_trans r1.ext r2.ext)
          (r2.circuit.extends_of_logicExtends rOr.ext), rOr.lt⟩

/-- Compile the right-nested conjunction of a `len`-step wire family starting at index `start`. -/
def compileFoldAnd (c : QCircuit) (start : Nat) :
    (len : Nat) → (∀ (_y : Nat) (c' : QCircuit), c.Extends c' → ExtCWire c') → ExtCWire c
  | 0, _ => (addConstTrue c).toExtCWire
  | n + 1, f =>
      let r1 := f start c c.extends_refl
      let r2 := compileFoldAnd r1.circuit (start + 1) n (fun y c' hExt =>
        f y c' (c.extends_trans r1.ext hExt))
      let rAnd := addAnd r2.circuit r1.wire r2.wire
        (Nat.lt_of_lt_of_le r1.lt (r1.circuit.size_le_of_extends r2.ext)) r2.lt
      ⟨rAnd.circuit, rAnd.wire,
        c.extends_trans (c.extends_trans r1.ext r2.ext)
          (r2.circuit.extends_of_logicExtends rAnd.ext), rAnd.lt⟩

/-- Combined size, well-formedness, and evaluation specification for `compileFoldOr`. -/
theorem compileFoldOr_spec (ρ : Nat → Bool) (c : QCircuit) (start : Nat) :
    ∀ (len : Nat) (f : ∀ (_y : Nat) (c' : QCircuit), c.Extends c' → ExtCWire c')
      (S F L : Nat) (g : Nat → Bool),
      (∀ y c' hExt,
        (f y c' hExt).circuit.size ≤ c'.size + S ∧
        (c'.inputsQFree = true → (f y c' hExt).circuit.inputsQFree = true) ∧
        (f y c' hExt).circuit.maxFVar ≤ Nat.max c'.maxFVar F ∧
        (f y c' hExt).circuit.maxLeafSize ≤ Nat.max c'.maxLeafSize L ∧
        (f y c' hExt).circuit.evalWire ρ (f y c' hExt).wire = g y) →
      let r := compileFoldOr c start len f
      r.circuit.size ≤ c.size + len * (S + 1) + 1 ∧
      (c.inputsQFree = true → r.circuit.inputsQFree = true) ∧
      r.circuit.maxFVar ≤ Nat.max c.maxFVar F ∧
      r.circuit.maxLeafSize ≤ Nat.max c.maxLeafSize L ∧
      r.circuit.evalWire ρ r.wire = (rangeFrom start len).any g
  | 0, f, S, F, L, g, _ => by
      dsimp only [compileFoldOr, CWire.toExtCWire, rangeFrom, List.any_nil]
      have hsp := addConstFalse_spec c ρ
      have hpr := c.logicExtends_preserves (addConstFalse c).ext
      refine ⟨by omega, fun h => by rw [hpr.1]; exact h,
        by rw [hpr.2.1]; exact Nat.le_max_left _ _,
        by rw [hpr.2.2]; exact Nat.le_max_left _ _, hsp.2⟩
  | n + 1, f, S, F, L, g, hf => by
      dsimp only [compileFoldOr]
      let r1 := f start c c.extends_refl
      have h1 := hf start c c.extends_refl
      have h2 := compileFoldOr_spec ρ r1.circuit (start + 1) n
        (fun y c' hExt => f y c' (c.extends_trans r1.ext hExt)) S F L g
        (fun y c' hExt => hf y c' (c.extends_trans r1.ext hExt))
      let r2 := compileFoldOr r1.circuit (start + 1) n
        (fun y c' hExt => f y c' (c.extends_trans r1.ext hExt))
      let rOr := addOr r2.circuit r1.wire r2.wire
        (Nat.lt_of_lt_of_le r1.lt (r1.circuit.size_le_of_extends r2.ext)) r2.lt
      have hor := addOr_spec r2.circuit r1.wire r2.wire
        (Nat.lt_of_lt_of_le r1.lt (r1.circuit.size_le_of_extends r2.ext)) r2.lt ρ
      have hpr := r2.circuit.logicExtends_preserves rOr.ext
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hmul : (n + 1) * (S + 1) = n * (S + 1) + (S + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have hs1 := h1.1; have hs2 := h2.1; have hsOr := hor.1
        dsimp only [r1, r2, rOr] at hs1 hs2 hsOr ⊢; omega
      · intro hq; rw [hpr.1]; exact h2.2.1 (h1.2.1 hq)
      · rw [hpr.2.1]
        exact Nat.le_trans h2.2.2.1
          (Nat.max_le.mpr ⟨h1.2.2.1, Nat.le_max_right _ _⟩)
      · rw [hpr.2.2]
        exact Nat.le_trans h2.2.2.2.1
          (Nat.max_le.mpr ⟨h1.2.2.2.1, Nat.le_max_right _ _⟩)
      · rw [hor.2, r1.circuit.evalWire_of_extends r2.ext ρ r1.lt, h1.2.2.2.2, h2.2.2.2.2]
        rfl

/-- Combined size, well-formedness, and evaluation specification for `compileFoldAnd`. -/
theorem compileFoldAnd_spec (ρ : Nat → Bool) (c : QCircuit) (start : Nat) :
    ∀ (len : Nat) (f : ∀ (_y : Nat) (c' : QCircuit), c.Extends c' → ExtCWire c')
      (S F L : Nat) (g : Nat → Bool),
      (∀ y c' hExt,
        (f y c' hExt).circuit.size ≤ c'.size + S ∧
        (c'.inputsQFree = true → (f y c' hExt).circuit.inputsQFree = true) ∧
        (f y c' hExt).circuit.maxFVar ≤ Nat.max c'.maxFVar F ∧
        (f y c' hExt).circuit.maxLeafSize ≤ Nat.max c'.maxLeafSize L ∧
        (f y c' hExt).circuit.evalWire ρ (f y c' hExt).wire = g y) →
      let r := compileFoldAnd c start len f
      r.circuit.size ≤ c.size + len * (S + 1) + 1 ∧
      (c.inputsQFree = true → r.circuit.inputsQFree = true) ∧
      r.circuit.maxFVar ≤ Nat.max c.maxFVar F ∧
      r.circuit.maxLeafSize ≤ Nat.max c.maxLeafSize L ∧
      r.circuit.evalWire ρ r.wire = (rangeFrom start len).all g
  | 0, f, S, F, L, g, _ => by
      dsimp only [compileFoldAnd, CWire.toExtCWire, rangeFrom, List.all_nil]
      have hsp := addConstTrue_spec c ρ
      have hpr := c.logicExtends_preserves (addConstTrue c).ext
      refine ⟨by omega, fun h => by rw [hpr.1]; exact h,
        by rw [hpr.2.1]; exact Nat.le_max_left _ _,
        by rw [hpr.2.2]; exact Nat.le_max_left _ _, hsp.2⟩
  | n + 1, f, S, F, L, g, hf => by
      dsimp only [compileFoldAnd]
      let r1 := f start c c.extends_refl
      have h1 := hf start c c.extends_refl
      have h2 := compileFoldAnd_spec ρ r1.circuit (start + 1) n
        (fun y c' hExt => f y c' (c.extends_trans r1.ext hExt)) S F L g
        (fun y c' hExt => hf y c' (c.extends_trans r1.ext hExt))
      let r2 := compileFoldAnd r1.circuit (start + 1) n
        (fun y c' hExt => f y c' (c.extends_trans r1.ext hExt))
      let rAnd := addAnd r2.circuit r1.wire r2.wire
        (Nat.lt_of_lt_of_le r1.lt (r1.circuit.size_le_of_extends r2.ext)) r2.lt
      have hand := addAnd_spec r2.circuit r1.wire r2.wire
        (Nat.lt_of_lt_of_le r1.lt (r1.circuit.size_le_of_extends r2.ext)) r2.lt ρ
      have hpr := r2.circuit.logicExtends_preserves rAnd.ext
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hmul : (n + 1) * (S + 1) = n * (S + 1) + (S + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have hs1 := h1.1; have hs2 := h2.1; have hsAnd := hand.1
        dsimp only [r1, r2, rAnd] at hs1 hs2 hsAnd ⊢; omega
      · intro hq; rw [hpr.1]; exact h2.2.1 (h1.2.1 hq)
      · rw [hpr.2.1]
        exact Nat.le_trans h2.2.2.1
          (Nat.max_le.mpr ⟨h1.2.2.1, Nat.le_max_right _ _⟩)
      · rw [hpr.2.2]
        exact Nat.le_trans h2.2.2.2.1
          (Nat.max_le.mpr ⟨h1.2.2.2.1, Nat.le_max_right _ _⟩)
      · rw [hand.2, r1.circuit.evalWire_of_extends r2.ext ρ r1.lt, h1.2.2.2.2, h2.2.2.2.2]
        rfl

/-- Outer polynomial combinator `((X + 1) * (pElem + 1) + 2)` for sharply bounded quantifiers. -/
def sigma0bSharpOuter (pElem : PolyBound) : PolyBound :=
  ((PolyBound.id.add (PolyBound.const 1)).mul (pElem.add (PolyBound.const 1))).add
    (PolyBound.const 2)

/-- Polynomial circuit-size envelope for `compileSigma0bCircuit`. -/
def sigma0bCircPoly : ∀ {ctx : Nat}, BussForm ctx → PolyBound
  | _, .bot | _, .top => PolyBound.const 2
  | _, .eq t₁ t₂ | _, .le t₁ t₂ => atomCircuitPoly t₁ t₂
  | _, .neg φ => (sigma0bCircPoly φ).add (PolyBound.const 2)
  | _, .conj φ ψ | _, .disj φ ψ => ((sigma0bCircPoly φ).add (sigma0bCircPoly ψ)).add (PolyBound.const 2)
  | _, .impl φ ψ => ((sigma0bCircPoly φ).add (sigma0bCircPoly ψ)).add (PolyBound.const 4)
  | _, .exSharp t φ =>
      (sigma0bSharpOuter (((atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add
        (sigma0bCircPoly φ)).add (PolyBound.const 4))).comp (PolyBound.id.add (termBitPoly t))
  | _, .allSharp t φ =>
      (sigma0bSharpOuter (((atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add
        (sigma0bCircPoly φ)).add (PolyBound.const 6))).comp (PolyBound.id.add (termBitPoly t))
  | _, .exB _ _ | _, .allB _ _ => PolyBound.const 2

/-- Abstract composition size bound for `sigma0bSharpOuter` without unfolding concrete polynomials. -/
private theorem sigma0bSharpOuter_le (pElem pM : PolyBound) (cSz W M : Nat)
    (hW : W ≤ pM.eval M) :
    cSz + (W + 1) * (pElem.eval (pM.eval M) + 1) + 1 ≤
      cSz + ((sigma0bSharpOuter pElem).comp pM).eval M := by
  have h1 := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) (pM.eval M)
  have h2 := PolyBound.le_eval_add
    ((PolyBound.id.add (PolyBound.const 1)).mul (pElem.add (PolyBound.const 1)))
    (PolyBound.const 2) (pM.eval M)
  have hS := PolyBound.le_eval_add pElem (PolyBound.const 1) (pM.eval M)
  have hComp := PolyBound.le_eval_comp
    (((PolyBound.id.add (PolyBound.const 1)).mul (pElem.add (PolyBound.const 1))).add
      (PolyBound.const 2)) pM M
  rw [PolyBound.eval_id, PolyBound.eval_const] at h1
  rw [PolyBound.eval_mul, PolyBound.eval_const] at h2
  rw [PolyBound.eval_const] at hS
  have hm : (W + 1) * (pElem.eval (pM.eval M) + 1) ≤
      (PolyBound.id.add (PolyBound.const 1)).eval (pM.eval M) *
        (pElem.add (PolyBound.const 1)).eval (pM.eval M) :=
    Nat.mul_le_mul (by omega) (by omega)
  change cSz + (W + 1) * (pElem.eval (pM.eval M) + 1) + 1 ≤
    cSz + ((((PolyBound.id.add (PolyBound.const 1)).mul (pElem.add (PolyBound.const 1))).add
      (PolyBound.const 2)).comp pM).eval M
  omega

/-- Non-recursive circuit compiler for an atomic inequality `t₁ ≤ t₂` extending `c`. -/
def compileLeCWire (c : QCircuit) {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (t₁ t₂ : PV1Term false ctx) : ExtCWire c :=
  let r₁ := compileTerm c m env t₁
  let r₂ := compileTerm r₁.circuit m env t₂
  let rLe := addBvLeFlex r₂.circuit r₁.wires r₂.wires
    (fun j => Nat.lt_of_lt_of_le (r₁.lt j) (r₁.circuit.size_le_of_extends r₂.ext)) r₂.lt
  ⟨rLe.circuit, rLe.wire,
    c.extends_trans (c.extends_trans r₁.ext r₂.ext)
      (r₂.circuit.extends_of_logicExtends rLe.ext), rLe.lt⟩

/-- Full specification of `compileLeCWire`. -/
theorem compileLeCWire_spec (ρ : Nat → Bool) {ctx : Nat} (c : QCircuit) (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hQF : ∀ i, BitVecQFree (env i))
    (t₁ t₂ : PV1Term false ctx) :
    let r := compileLeCWire c m env t₁ t₂
    r.circuit.size ≤ c.size + (atomCircuitPoly t₁ t₂).eval (maxBitBound m) ∧
    (c.inputsQFree = true → r.circuit.inputsQFree = true) ∧
    r.circuit.maxFVar ≤ Nat.max c.maxFVar (envMaxFVar m env) ∧
    r.circuit.maxLeafSize ≤ Nat.max c.maxLeafSize (Nat.max 1 (envMaxQSize m env)) ∧
    r.circuit.evalWire ρ r.wire = evalSigma0b (fun i => bvEval ρ (env i)) (.le t₁ t₂) := by
  dsimp only [compileLeCWire, evalSigma0b]
  let r₁ := compileTerm c m env t₁
  let r₂ := compileTerm r₁.circuit m env t₂
  let h12 := r₁.circuit.size_le_of_extends r₂.ext
  let rLe := addBvLeFlex r₂.circuit r₁.wires r₂.wires
    (fun j => Nat.lt_of_lt_of_le (r₁.lt j) h12) r₂.lt
  have sp1 := compileTerm_spec ρ m env hQF t₁ c
  have sp2 := compileTerm_spec ρ m env hQF t₂ r₁.circuit
  have spL := addBvLeFlex_spec r₂.circuit ρ r₁.wires r₂.wires
    (fun j => Nat.lt_of_lt_of_le (r₁.lt j) h12) r₂.lt
  have hpr := r₂.circuit.logicExtends_preserves rLe.ext
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hw1 := termWidth_le_poly m t₁
    have hw2 := termWidth_le_poly m t₂
    have hm1 := PolyBound.le_eval_max_left (termBitPoly t₁) (termBitPoly t₂) (maxBitBound m)
    have hm2 := PolyBound.le_eval_max_right (termBitPoly t₁) (termBitPoly t₂) (maxBitBound m)
    have ha1 := PolyBound.le_eval_add (termSizePoly t₁) (termSizePoly t₂) (maxBitBound m)
    have ha2 := PolyBound.le_eval_add ((PolyBound.const 6).mul
      ((termBitPoly t₁).max (termBitPoly t₂))) (PolyBound.const 2) (maxBitBound m)
    have ha3 := PolyBound.le_eval_add ((termSizePoly t₁).add (termSizePoly t₂))
      (((PolyBound.const 6).mul ((termBitPoly t₁).max (termBitPoly t₂))).add (PolyBound.const 2))
      (maxBitBound m)
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at ha2
    have hMax : Nat.max (termWidth m t₁) (termWidth m t₂) ≤
        ((termBitPoly t₁).max (termBitPoly t₂)).eval (maxBitBound m) :=
      Nat.max_le.mpr ⟨Nat.le_trans hw1 hm1, Nat.le_trans hw2 hm2⟩
    have hs1 := sp1.1; have hs2 := sp2.1; have hsL := spL.1
    dsimp only [atomCircuitPoly, r₁, r₂, rLe] at ha3 hs1 hs2 hsL ⊢; omega
  · intro hq; rw [hpr.1]; exact sp2.2.2.1 (sp1.2.2.1 hq)
  · rw [hpr.2.1]
    exact Nat.le_trans sp2.2.2.2.1 (Nat.max_le.mpr ⟨sp1.2.2.2.1, Nat.le_max_right _ _⟩)
  · rw [hpr.2.2]
    exact Nat.le_trans sp2.2.2.2.2
      (Nat.max_le.mpr
        ⟨Nat.le_trans sp1.2.2.2.2
          (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
            Nat.le_trans (Nat.le_max_right 1 _) (Nat.le_max_right _ _)⟩),
         Nat.le_trans (Nat.le_max_right 1 _) (Nat.le_max_right _ _)⟩)
  · rw [spL.2, bvEvalWires_of_extends r₂.ext ρ r₁.wires r₁.lt, sp1.2.1, sp2.2.1]

/-- Compile any sharply bounded (`Σ₀ᵇ`) formula `φ` into a single Boolean circuit extending `c`. -/
def compileSigma0bCircuit (c : QCircuit) :
    ∀ {ctx : Nat} (m : Fin ctx → Nat), (∀ i : Fin ctx, BitVecQ (m i)) →
      BussForm ctx → ExtCWire c
  | _, _, _, .bot => (addConstFalse c).toExtCWire
  | _, _, _, .top => (addConstTrue c).toExtCWire
  | _, m, env, .eq t₁ t₂ =>
      let r₁ := compileTerm c m env t₁
      let r₂ := compileTerm r₁.circuit m env t₂
      let rEq := addBvEqFlex r₂.circuit r₁.wires r₂.wires
        (fun j => Nat.lt_of_lt_of_le (r₁.lt j) (r₁.circuit.size_le_of_extends r₂.ext)) r₂.lt
      ⟨rEq.circuit, rEq.wire,
        c.extends_trans (c.extends_trans r₁.ext r₂.ext)
          (r₂.circuit.extends_of_logicExtends rEq.ext), rEq.lt⟩
  | _, m, env, .le t₁ t₂ => compileLeCWire c m env t₁ t₂
  | _, m, env, .neg φ =>
      let r := compileSigma0bCircuit c m env φ
      let rN := addNeg r.circuit r.wire r.lt
      ⟨rN.circuit, rN.wire,
        c.extends_trans r.ext (r.circuit.extends_of_logicExtends rN.ext), rN.lt⟩
  | _, m, env, .conj φ ψ =>
      let r₁ := compileSigma0bCircuit c m env φ
      let r₂ := compileSigma0bCircuit r₁.circuit m env ψ
      let rA := addAnd r₂.circuit r₁.wire r₂.wire
        (Nat.lt_of_lt_of_le r₁.lt (r₁.circuit.size_le_of_extends r₂.ext)) r₂.lt
      ⟨rA.circuit, rA.wire,
        c.extends_trans (c.extends_trans r₁.ext r₂.ext)
          (r₂.circuit.extends_of_logicExtends rA.ext), rA.lt⟩
  | _, m, env, .disj φ ψ =>
      let r₁ := compileSigma0bCircuit c m env φ
      let r₂ := compileSigma0bCircuit r₁.circuit m env ψ
      let rO := addOr r₂.circuit r₁.wire r₂.wire
        (Nat.lt_of_lt_of_le r₁.lt (r₁.circuit.size_le_of_extends r₂.ext)) r₂.lt
      ⟨rO.circuit, rO.wire,
        c.extends_trans (c.extends_trans r₁.ext r₂.ext)
          (r₂.circuit.extends_of_logicExtends rO.ext), rO.lt⟩
  | _, m, env, .impl φ ψ =>
      let r₁ := compileSigma0bCircuit c m env φ
      let r₂ := compileSigma0bCircuit r₁.circuit m env ψ
      let rN := addNeg r₂.circuit r₁.wire
        (Nat.lt_of_lt_of_le r₁.lt (r₁.circuit.size_le_of_extends r₂.ext))
      let rO := addOr rN.circuit rN.wire r₂.wire rN.lt
        (Nat.lt_of_lt_of_le r₂.lt (r₂.circuit.size_le_of_extends (r₂.circuit.extends_of_logicExtends rN.ext)))
      ⟨rO.circuit, rO.wire,
        c.extends_trans (c.extends_trans (c.extends_trans r₁.ext r₂.ext)
          (r₂.circuit.extends_of_logicExtends rN.ext))
          (rN.circuit.extends_of_logicExtends rO.ext), rO.lt⟩
  | _, m, env, .exSharp t φ =>
      let W := termWidth m t
      let Wy := bitLen W
      compileFoldOr c 0 (W + 1) fun y c' _ =>
        let mY := consBounds Wy m
        let envY := consBitVec (bvConst Wy y) env
        let rG := compileLeCWire c' mY envY (.var 0) (bitLenTerm (t.rename Fin.succ))
        let rB := compileSigma0bCircuit rG.circuit mY envY φ
        let rA := addAnd rB.circuit rG.wire rB.wire
          (Nat.lt_of_lt_of_le rG.lt (rG.circuit.size_le_of_extends rB.ext)) rB.lt
        ⟨rA.circuit, rA.wire,
          c'.extends_trans (c'.extends_trans rG.ext rB.ext)
            (rB.circuit.extends_of_logicExtends rA.ext), rA.lt⟩
  | _, m, env, .allSharp t φ =>
      let W := termWidth m t
      let Wy := bitLen W
      compileFoldAnd c 0 (W + 1) fun y c' _ =>
        let mY := consBounds Wy m
        let envY := consBitVec (bvConst Wy y) env
        let rG := compileLeCWire c' mY envY (.var 0) (bitLenTerm (t.rename Fin.succ))
        let rB := compileSigma0bCircuit rG.circuit mY envY φ
        let rN := addNeg rB.circuit rG.wire
          (Nat.lt_of_lt_of_le rG.lt (rG.circuit.size_le_of_extends rB.ext))
        let rO := addOr rN.circuit rN.wire rB.wire rN.lt
          (Nat.lt_of_lt_of_le rB.lt (rB.circuit.size_le_of_extends (rB.circuit.extends_of_logicExtends rN.ext)))
        ⟨rO.circuit, rO.wire,
          c'.extends_trans (c'.extends_trans (c'.extends_trans rG.ext rB.ext)
            (rB.circuit.extends_of_logicExtends rN.ext))
            (rN.circuit.extends_of_logicExtends rO.ext), rO.lt⟩
  | _, _, _, .exB _ _ | _, _, _, .allB _ _ => (addConstFalse c).toExtCWire

/-- `envMaxFVar` is unchanged by prepending a constant bit-vector `bvConst w y`. -/
private theorem envMaxFVar_cons_bvConst_ef {ctx w y : Nat} (m : Fin ctx → Nat)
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
    intro j; dsimp only [bvConst]; split <;> rfl
  change Nat.max (maxFVarBitVec (bvConst w y)) (envMaxFVar m env) = envMaxFVar m env
  rw [h0]; exact Nat.max_eq_right (Nat.zero_le _)

/-- `envMaxQSize` is unchanged (bounded by `max 1`) by prepending `bvConst w y`. -/
private theorem envMaxQSize_cons_bvConst_le {ctx w y : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) :
    envMaxQSize (consBounds w m) (consBitVec (bvConst w y) env) ≤ Nat.max 1 (envMaxQSize m env) := by
  have h0 : maxQSizeBitVec (bvConst w y) ≤ 1 :=
    maxQSizeBitVec_le_of_all (Nat.le_refl 1) (bvConst w y)
      (fun j => by dsimp only [bvConst]; split <;> exact Nat.le_refl 1)
  change Nat.max (maxQSizeBitVec (bvConst w y)) (envMaxQSize m env) ≤ _
  exact Nat.max_le.mpr ⟨Nat.le_trans h0 (Nat.le_max_left _ _), Nat.le_max_right _ _⟩

/-- `bvEval` of a constant bit-vector `bvConst w y` with `y < 2 ^ w` equals `y`. -/
private theorem bvEval_bvConst_eq (ρ : Nat → Bool) {w y : Nat} (hy : y < 2 ^ w) :
    bvEval ρ (bvConst w y) = y := by
  have hgen : ∀ k n : Nat, n < 2 ^ k → bvEval ρ (bvConst k n) = n := by
    intro k
    induction k with
    | zero => intro n hn; simp only [Nat.pow_zero] at hn; simp only [bvEval]; omega
    | succ k' ih =>
        intro n hn
        have hdiv : n / 2 < 2 ^ k' := by
          rw [Nat.pow_succ] at hn; omega
        have htail : (fun j : Fin k' => bvConst (k' + 1) n j.succ) = bvConst k' (n / 2) := by
          funext j
          simp only [bvConst, Fin.val_succ, Nat.testBit_div_two]
        have hbit : qEval ρ (bvConst (k' + 1) n 0) = n.testBit 0 := by
          change qEval ρ (if n.testBit 0 then .top else .bot) = n.testBit 0
          cases n.testBit 0 <;> rfl
        simp only [bvEval, hbit, htail, ih (n / 2) hdiv]
        have hmod : (if n.testBit 0 = true then 1 else 0) = n % 2 := by
          rw [Nat.testBit_zero]
          by_cases h1 : n % 2 = 1
          · simp only [h1, decide_true, ↓reduceIte]
          · have h0 : n % 2 = 0 := by omega
            simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hmod]; omega
  exact hgen w y hy

/-- `evalTermPure` on a `bvEval`-decoded environment is strictly below `2 ^ termWidth m t`. -/
private theorem evalTermPure_lt_two_pow_termWidth_ef (ρ : Nat → Bool) {ctx : Nat}
    (m : Fin ctx → Nat) (env : ∀ i : Fin ctx, BitVecQ (m i)) (hQF : ∀ i, BitVecQFree (env i))
    (t : PV1Term false ctx) :
    evalTermPure (fun i => bvEval ρ (env i)) t < 2 ^ termWidth m t := by
  have h := (compileTerm_spec ρ m env hQF t QCircuit.empty).2.1
  rw [← h]; exact bvEvalWires_lt_two_pow _ ρ _

/-- Pure-`Nat` arithmetic helper for `compileSigma0bCircuit_spec` sharp quantifiers. -/
private theorem sigma0b_sharp_size_arith {W S M' a1 a2 a3 pC : Nat}
    (hW : W ≤ M') (h1 : (M' + 1) + (1 + 1) ≤ a1)
    (h2 : a1 * a2 + (2 + 1) ≤ a3) (hS : S + 1 ≤ a2) (hComp : a3 ≤ pC) :
    (W + 1) * (S + 1) + 1 ≤ pC := by
  have hm : (W + 1) * (S + 1) ≤ a1 * a2 := Nat.mul_le_mul (by omega) hS
  omega

/-- Full specification of `compileSigma0bCircuit`: polynomial circuit size, `inputsQFree`,
`maxFVar`, `maxLeafSize`, and exact Boolean evaluation `evalSigma0b` on every `Σ₀ᵇ` formula. -/
theorem compileSigma0bCircuit_spec (ρ : Nat → Bool) :
    ∀ {ctx : Nat} (c : QCircuit) (m : Fin ctx → Nat) (env : ∀ i : Fin ctx, BitVecQ (m i))
      (_hQF : ∀ i, BitVecQFree (env i)) (φ : BussForm ctx) (_hφ : IsSigma0b φ = true),
      let r := compileSigma0bCircuit c m env φ
      r.circuit.size ≤ c.size + (sigma0bCircPoly φ).eval (maxBitBound m) ∧
      (c.inputsQFree = true → r.circuit.inputsQFree = true) ∧
      r.circuit.maxFVar ≤ Nat.max c.maxFVar (envMaxFVar m env) ∧
      r.circuit.maxLeafSize ≤ Nat.max c.maxLeafSize (Nat.max 1 (envMaxQSize m env)) ∧
      r.circuit.evalWire ρ r.wire = evalSigma0b (fun i => bvEval ρ (env i)) φ
  | _, c, m, env, _, .bot, _ => by
      dsimp only [compileSigma0bCircuit, CWire.toExtCWire, sigma0bCircPoly, evalSigma0b]
      have hsp := addConstFalse_spec c ρ
      have hpr := c.logicExtends_preserves (addConstFalse c).ext
      rw [PolyBound.eval_const]
      refine ⟨by omega, fun h => by rw [hpr.1]; exact h,
        by rw [hpr.2.1]; exact Nat.le_max_left _ _,
        by rw [hpr.2.2]; exact Nat.le_max_left _ _, hsp.2⟩
  | _, c, m, env, _, .top, _ => by
      dsimp only [compileSigma0bCircuit, CWire.toExtCWire, sigma0bCircPoly, evalSigma0b]
      have hsp := addConstTrue_spec c ρ
      have hpr := c.logicExtends_preserves (addConstTrue c).ext
      rw [PolyBound.eval_const]
      refine ⟨by omega, fun h => by rw [hpr.1]; exact h,
        by rw [hpr.2.1]; exact Nat.le_max_left _ _,
        by rw [hpr.2.2]; exact Nat.le_max_left _ _, hsp.2⟩
  | _, c, m, env, hQF, .eq t₁ t₂, _ => by
      dsimp only [compileSigma0bCircuit, sigma0bCircPoly, evalSigma0b]
      let r₁ := compileTerm c m env t₁
      let r₂ := compileTerm r₁.circuit m env t₂
      let h12 := r₁.circuit.size_le_of_extends r₂.ext
      let rEq := addBvEqFlex r₂.circuit r₁.wires r₂.wires
        (fun j => Nat.lt_of_lt_of_le (r₁.lt j) h12) r₂.lt
      have sp1 := compileTerm_spec ρ m env hQF t₁ c
      have sp2 := compileTerm_spec ρ m env hQF t₂ r₁.circuit
      have spE := addBvEqFlex_spec r₂.circuit ρ r₁.wires r₂.wires
        (fun j => Nat.lt_of_lt_of_le (r₁.lt j) h12) r₂.lt
      have hpr := r₂.circuit.logicExtends_preserves rEq.ext
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hw1 := termWidth_le_poly m t₁
        have hw2 := termWidth_le_poly m t₂
        have hm1 := PolyBound.le_eval_max_left (termBitPoly t₁) (termBitPoly t₂) (maxBitBound m)
        have hm2 := PolyBound.le_eval_max_right (termBitPoly t₁) (termBitPoly t₂) (maxBitBound m)
        have ha1 := PolyBound.le_eval_add (termSizePoly t₁) (termSizePoly t₂) (maxBitBound m)
        have ha2 := PolyBound.le_eval_add ((PolyBound.const 6).mul
          ((termBitPoly t₁).max (termBitPoly t₂))) (PolyBound.const 2) (maxBitBound m)
        have ha3 := PolyBound.le_eval_add ((termSizePoly t₁).add (termSizePoly t₂))
          (((PolyBound.const 6).mul ((termBitPoly t₁).max (termBitPoly t₂))).add (PolyBound.const 2))
          (maxBitBound m)
        rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at ha2
        have hMax : Nat.max (termWidth m t₁) (termWidth m t₂) ≤
            ((termBitPoly t₁).max (termBitPoly t₂)).eval (maxBitBound m) :=
          Nat.max_le.mpr ⟨Nat.le_trans hw1 hm1, Nat.le_trans hw2 hm2⟩
        have hs1 := sp1.1; have hs2 := sp2.1; have hsE := spE.1
        dsimp only [atomCircuitPoly, r₁, r₂, rEq] at ha3 hs1 hs2 hsE ⊢; omega
      · intro hq; rw [hpr.1]; exact sp2.2.2.1 (sp1.2.2.1 hq)
      · rw [hpr.2.1]
        exact Nat.le_trans sp2.2.2.2.1
          (Nat.max_le.mpr ⟨sp1.2.2.2.1, Nat.le_max_right _ _⟩)
      · rw [hpr.2.2]
        exact Nat.le_trans sp2.2.2.2.2
          (Nat.max_le.mpr
            ⟨Nat.le_trans sp1.2.2.2.2
              (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                Nat.le_trans (Nat.le_max_right 1 _) (Nat.le_max_right _ _)⟩),
             Nat.le_trans (Nat.le_max_right 1 _) (Nat.le_max_right _ _)⟩)
      · rw [spE.2, bvEvalWires_of_extends r₂.ext ρ r₁.wires r₁.lt, sp1.2.1, sp2.2.1]
  | _, c, m, env, hQF, .le t₁ t₂, _ => compileLeCWire_spec ρ c m env hQF t₁ t₂
  | _, c, m, env, hQF, .neg φ, hφ => by
      dsimp only [compileSigma0bCircuit, sigma0bCircPoly, evalSigma0b]
      have sp := compileSigma0bCircuit_spec ρ c m env hQF φ hφ
      let r := compileSigma0bCircuit c m env φ
      have hN := addNeg_spec r.circuit r.wire r.lt ρ
      have hpr := r.circuit.logicExtends_preserves (addNeg r.circuit r.wire r.lt).ext
      refine ⟨?_, fun hq => by rw [hpr.1]; exact sp.2.1 hq,
        by rw [hpr.2.1]; exact sp.2.2.1, by rw [hpr.2.2]; exact sp.2.2.2.1,
        by rw [hN.2, sp.2.2.2.2]⟩
      have ha := PolyBound.le_eval_add (sigma0bCircPoly φ) (PolyBound.const 2) (maxBitBound m)
      have hs := sp.1; have hsN := hN.1
      rw [PolyBound.eval_const] at ha; dsimp only [r] at hs hsN ⊢; omega
  | _, c, m, env, hQF, .conj φ ψ, h => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [compileSigma0bCircuit, sigma0bCircPoly, evalSigma0b]
      have sp1 := compileSigma0bCircuit_spec ρ c m env hQF φ h1
      let r₁ := compileSigma0bCircuit c m env φ
      have sp2 := compileSigma0bCircuit_spec ρ r₁.circuit m env hQF ψ h2
      let r₂ := compileSigma0bCircuit r₁.circuit m env ψ
      have hA := addAnd_spec r₂.circuit r₁.wire r₂.wire
        (Nat.lt_of_lt_of_le r₁.lt (r₁.circuit.size_le_of_extends r₂.ext)) r₂.lt ρ
      have hpr := r₂.circuit.logicExtends_preserves
        (addAnd r₂.circuit r₁.wire r₂.wire
          (Nat.lt_of_lt_of_le r₁.lt (r₁.circuit.size_le_of_extends r₂.ext)) r₂.lt).ext
      refine ⟨?_, fun hq => by rw [hpr.1]; exact sp2.2.1 (sp1.2.1 hq),
        by rw [hpr.2.1]; exact Nat.le_trans sp2.2.2.1 (Nat.max_le.mpr ⟨sp1.2.2.1, Nat.le_max_right _ _⟩),
        by rw [hpr.2.2]; exact Nat.le_trans sp2.2.2.2.1 (Nat.max_le.mpr ⟨sp1.2.2.2.1, Nat.le_max_right _ _⟩),
        by rw [hA.2, r₁.circuit.evalWire_of_extends r₂.ext ρ r₁.lt, sp1.2.2.2.2, sp2.2.2.2.2]⟩
      have ha1 := PolyBound.le_eval_add (sigma0bCircPoly φ) (sigma0bCircPoly ψ) (maxBitBound m)
      have ha2 := PolyBound.le_eval_add ((sigma0bCircPoly φ).add (sigma0bCircPoly ψ))
        (PolyBound.const 2) (maxBitBound m)
      have hs1 := sp1.1; have hs2 := sp2.1; have hsA := hA.1
      rw [PolyBound.eval_const] at ha2; dsimp only [r₁, r₂] at hs1 hs2 hsA ⊢; omega
  | _, c, m, env, hQF, .disj φ ψ, h => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [compileSigma0bCircuit, sigma0bCircPoly, evalSigma0b]
      have sp1 := compileSigma0bCircuit_spec ρ c m env hQF φ h1
      let r₁ := compileSigma0bCircuit c m env φ
      have sp2 := compileSigma0bCircuit_spec ρ r₁.circuit m env hQF ψ h2
      let r₂ := compileSigma0bCircuit r₁.circuit m env ψ
      have hO := addOr_spec r₂.circuit r₁.wire r₂.wire
        (Nat.lt_of_lt_of_le r₁.lt (r₁.circuit.size_le_of_extends r₂.ext)) r₂.lt ρ
      have hpr := r₂.circuit.logicExtends_preserves
        (addOr r₂.circuit r₁.wire r₂.wire
          (Nat.lt_of_lt_of_le r₁.lt (r₁.circuit.size_le_of_extends r₂.ext)) r₂.lt).ext
      refine ⟨?_, fun hq => by rw [hpr.1]; exact sp2.2.1 (sp1.2.1 hq),
        by rw [hpr.2.1]; exact Nat.le_trans sp2.2.2.1 (Nat.max_le.mpr ⟨sp1.2.2.1, Nat.le_max_right _ _⟩),
        by rw [hpr.2.2]; exact Nat.le_trans sp2.2.2.2.1 (Nat.max_le.mpr ⟨sp1.2.2.2.1, Nat.le_max_right _ _⟩),
        by rw [hO.2, r₁.circuit.evalWire_of_extends r₂.ext ρ r₁.lt, sp1.2.2.2.2, sp2.2.2.2.2]⟩
      have ha1 := PolyBound.le_eval_add (sigma0bCircPoly φ) (sigma0bCircPoly ψ) (maxBitBound m)
      have ha2 := PolyBound.le_eval_add ((sigma0bCircPoly φ).add (sigma0bCircPoly ψ))
        (PolyBound.const 2) (maxBitBound m)
      have hs1 := sp1.1; have hs2 := sp2.1; have hsO := hO.1
      rw [PolyBound.eval_const] at ha2; dsimp only [r₁, r₂] at hs1 hs2 hsO ⊢; omega
  | _, c, m, env, hQF, .impl φ ψ, h => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [compileSigma0bCircuit, sigma0bCircPoly, evalSigma0b]
      have sp1 := compileSigma0bCircuit_spec ρ c m env hQF φ h1
      let r₁ := compileSigma0bCircuit c m env φ
      have sp2 := compileSigma0bCircuit_spec ρ r₁.circuit m env hQF ψ h2
      let r₂ := compileSigma0bCircuit r₁.circuit m env ψ
      let rN := addNeg r₂.circuit r₁.wire
        (Nat.lt_of_lt_of_le r₁.lt (r₁.circuit.size_le_of_extends r₂.ext))
      have hN := addNeg_spec r₂.circuit r₁.wire
        (Nat.lt_of_lt_of_le r₁.lt (r₁.circuit.size_le_of_extends r₂.ext)) ρ
      have hprN := r₂.circuit.logicExtends_preserves rN.ext
      let rO := addOr rN.circuit rN.wire r₂.wire rN.lt
        (Nat.lt_of_lt_of_le r₂.lt (r₂.circuit.size_le_of_extends (r₂.circuit.extends_of_logicExtends rN.ext)))
      have hO := addOr_spec rN.circuit rN.wire r₂.wire rN.lt
        (Nat.lt_of_lt_of_le r₂.lt (r₂.circuit.size_le_of_extends (r₂.circuit.extends_of_logicExtends rN.ext))) ρ
      have hprO := rN.circuit.logicExtends_preserves rO.ext
      refine ⟨?_, fun hq => by rw [hprO.1, hprN.1]; exact sp2.2.1 (sp1.2.1 hq),
        by rw [hprO.2.1, hprN.2.1]
           exact Nat.le_trans sp2.2.2.1 (Nat.max_le.mpr ⟨sp1.2.2.1, Nat.le_max_right _ _⟩),
        by rw [hprO.2.2, hprN.2.2]
           exact Nat.le_trans sp2.2.2.2.1 (Nat.max_le.mpr ⟨sp1.2.2.2.1, Nat.le_max_right _ _⟩),
        ?_⟩
      · have ha1 := PolyBound.le_eval_add (sigma0bCircPoly φ) (sigma0bCircPoly ψ) (maxBitBound m)
        have ha2 := PolyBound.le_eval_add ((sigma0bCircPoly φ).add (sigma0bCircPoly ψ))
          (PolyBound.const 4) (maxBitBound m)
        have hs1 := sp1.1; have hs2 := sp2.1; have hsN := hN.1; have hsO := hO.1
        rw [PolyBound.eval_const] at ha2; dsimp only [r₁, r₂, rN, rO] at hs1 hs2 hsN hsO ⊢; omega
      · rw [hO.2, hN.2, r₁.circuit.evalWire_of_extends r₂.ext ρ r₁.lt,
          r₂.circuit.evalWire_of_extends (r₂.circuit.extends_of_logicExtends rN.ext) ρ r₂.lt,
          sp1.2.2.2.2, sp2.2.2.2.2]
  | _, c, m, env, hQF, .exSharp t φ, hφ => by
      dsimp only [compileSigma0bCircuit, sigma0bCircPoly]
      let W := termWidth m t
      let Wy := bitLen W
      let pM := PolyBound.id.add (termBitPoly t)
      let M' := pM.eval (maxBitBound m)
      have hMM' : maxBitBound m ≤ M' := by
        have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) (maxBitBound m)
        rw [PolyBound.eval_id] at h1; dsimp only [M', pM]; omega
      have hW : W ≤ M' := by
        have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) (maxBitBound m)
        have ht := termWidth_le_poly m t
        dsimp only [W, M', pM]; omega
      have hMY : maxBitBound (consBounds Wy m) ≤ M' :=
        Nat.le_trans (maxBitBound_consBounds_le Wy m)
          (Nat.max_le.mpr ⟨Nat.le_trans (bitLen_le_self W) hW, hMM'⟩)
      let pElem := ((atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add
        (sigma0bCircPoly φ)).add (PolyBound.const 4)
      let g : Nat → Bool := fun y =>
        decide (y ≤ bitLen (evalTermPure (fun i => bvEval ρ (env i)) t)) &&
          evalSigma0b (consEnv y (fun i => bvEval ρ (env i))) φ
      have hElem : ∀ (y : Nat) (c' : QCircuit) (_hExt : c.Extends c'),
          let mY := consBounds Wy m
          let envY := consBitVec (bvConst Wy y) env
          let rG := compileLeCWire c' mY envY (.var 0) (bitLenTerm (t.rename Fin.succ))
          let rB := compileSigma0bCircuit rG.circuit mY envY φ
          let rA := addAnd rB.circuit rG.wire rB.wire
            (Nat.lt_of_lt_of_le rG.lt (rG.circuit.size_le_of_extends rB.ext)) rB.lt
          rA.circuit.size ≤ c'.size + pElem.eval M' ∧
          (c'.inputsQFree = true → rA.circuit.inputsQFree = true) ∧
          rA.circuit.maxFVar ≤ Nat.max c'.maxFVar (envMaxFVar m env) ∧
          rA.circuit.maxLeafSize ≤ Nat.max c'.maxLeafSize (Nat.max 1 (envMaxQSize m env)) ∧
          (y ≤ W → rA.circuit.evalWire ρ rA.wire = g y) := by
        intro y c' _
        let mY := consBounds Wy m
        let envY := consBitVec (bvConst Wy y) env
        have hQFY : ∀ i, BitVecQFree (envY i) := fun i => by
          cases i using Fin.cases with
          | zero => exact bitVecQFree_of_atom (bitVecAtom_bvConst Wy y)
          | succ j => exact hQF j
        have spG := compileLeCWire_spec ρ c' mY envY hQFY (.var 0) (bitLenTerm (t.rename Fin.succ))
        let rG := compileLeCWire c' mY envY (.var 0) (bitLenTerm (t.rename Fin.succ))
        have spB := compileSigma0bCircuit_spec ρ rG.circuit mY envY hQFY φ hφ
        let rB := compileSigma0bCircuit rG.circuit mY envY φ
        have hA := addAnd_spec rB.circuit rG.wire rB.wire
          (Nat.lt_of_lt_of_le rG.lt (rG.circuit.size_le_of_extends rB.ext)) rB.lt ρ
        have hpr := rB.circuit.logicExtends_preserves
          (addAnd rB.circuit rG.wire rB.wire
            (Nat.lt_of_lt_of_le rG.lt (rG.circuit.size_le_of_extends rB.ext)) rB.lt).ext
        refine ⟨?_, fun hq => by rw [hpr.1]; exact spB.2.1 (spG.2.1 hq), ?_, ?_, ?_⟩
        · have h1 : (atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).eval (maxBitBound mY) ≤
              (atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).eval M' :=
            PolyBound.eval_mono _ hMY
          have h2 : (sigma0bCircPoly φ).eval (maxBitBound mY) ≤ (sigma0bCircPoly φ).eval M' :=
            PolyBound.eval_mono _ hMY
          have ha1 := PolyBound.le_eval_add
            (atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))) (sigma0bCircPoly φ) M'
          have ha2 := PolyBound.le_eval_add
            ((atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add (sigma0bCircPoly φ))
            (PolyBound.const 4) M'
          rw [PolyBound.eval_const] at ha2
          have hsAB : (addAnd rB.circuit rG.wire rB.wire
              (Nat.lt_of_lt_of_le rG.lt (rG.circuit.size_le_of_extends rB.ext)) rB.lt).circuit.size ≤
              c'.size + (atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).eval (maxBitBound mY) +
                (sigma0bCircPoly φ).eval (maxBitBound mY) + 1 := by
            rw [hA.1]
            exact Nat.add_le_add_right (Nat.le_trans spB.1 (Nat.add_le_add_right spG.1 _)) 1
          exact Nat.le_trans hsAB (by
            have hSum : (atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).eval (maxBitBound mY) +
                (sigma0bCircPoly φ).eval (maxBitBound mY) + 1 ≤ pElem.eval M' := by
              dsimp only [pElem]; omega
            omega)
        · rw [hpr.2.1]
          have hFV := envMaxFVar_cons_bvConst_ef (w := Wy) (y := y) m env
          rw [hFV] at spG spB
          exact Nat.le_trans spB.2.2.1 (Nat.max_le.mpr ⟨spG.2.2.1, Nat.le_max_right _ _⟩)
        · rw [hpr.2.2]
          have hQS := envMaxQSize_cons_bvConst_le (w := Wy) (y := y) m env
          have hQSM : Nat.max 1 (envMaxQSize mY envY) ≤ Nat.max 1 (envMaxQSize m env) :=
            Nat.max_le.mpr ⟨Nat.le_max_left _ _, hQS⟩
          exact Nat.le_trans spB.2.2.2.1
            (Nat.max_le.mpr
              ⟨Nat.le_trans spG.2.2.2.1 (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                Nat.le_trans hQSM (Nat.le_max_right _ _)⟩),
               Nat.le_trans hQSM (Nat.le_max_right _ _)⟩)
        · intro hy
          rw [hA.2, rG.circuit.evalWire_of_extends rB.ext ρ rG.lt, spG.2.2.2.2, spB.2.2.2.2]
          have hEnvEq : (fun i => bvEval ρ (envY i)) = consEnv y (fun i => bvEval ρ (env i)) := by
            funext i; cases i using Fin.cases with
            | zero => exact bvEval_bvConst_eq ρ (Nat.lt_of_le_of_lt hy (lt_two_pow_bitLen W))
            | succ j => rfl
          rw [hEnvEq]
          have hv0 : evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (.var 0) = y := rfl
          have hwk : evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (t.rename Fin.succ) =
              evalTermPure (fun i => bvEval ρ (env i)) t :=
            evalTerm_weaken defaultOracleFamily y (fun i => bvEval ρ (env i)) t
          simp only [evalSigma0b, evalTermPure_bitLenTerm, hv0, hwk, g]
      let gRaw : Nat → Bool := fun y =>
        evalSigma0b (fun i => bvEval ρ (consBitVec (bvConst Wy y) env i))
          (.le (.var 0) (bitLenTerm (t.rename Fin.succ))) &&
        evalSigma0b (fun i => bvEval ρ (consBitVec (bvConst Wy y) env i)) φ
      have hFold := compileFoldOr_spec ρ c 0 (W + 1)
        (fun y c' _ =>
          let mY := consBounds Wy m
          let envY := consBitVec (bvConst Wy y) env
          let rG := compileLeCWire c' mY envY (.var 0) (bitLenTerm (t.rename Fin.succ))
          let rB := compileSigma0bCircuit rG.circuit mY envY φ
          let rA := addAnd rB.circuit rG.wire rB.wire
            (Nat.lt_of_lt_of_le rG.lt (rG.circuit.size_le_of_extends rB.ext)) rB.lt
          ⟨rA.circuit, rA.wire,
            c'.extends_trans (c'.extends_trans rG.ext rB.ext)
              (rB.circuit.extends_of_logicExtends rA.ext), rA.lt⟩)
        (pElem.eval M') (envMaxFVar m env) (Nat.max 1 (envMaxQSize m env)) gRaw
        (fun y c' hExt => by
          have he := hElem y c' hExt
          refine ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, ?_⟩
          let mY := consBounds Wy m
          let envY := consBitVec (bvConst Wy y) env
          have hQFY : ∀ i, BitVecQFree (envY i) := fun i => by
            cases i using Fin.cases with
            | zero => exact bitVecQFree_of_atom (bitVecAtom_bvConst Wy y)
            | succ j => exact hQF j
          have spG := compileLeCWire_spec ρ c' mY envY hQFY (.var 0) (bitLenTerm (t.rename Fin.succ))
          let rG := compileLeCWire c' mY envY (.var 0) (bitLenTerm (t.rename Fin.succ))
          have spB := compileSigma0bCircuit_spec ρ rG.circuit mY envY hQFY φ hφ
          let rB := compileSigma0bCircuit rG.circuit mY envY φ
          have hA := addAnd_spec rB.circuit rG.wire rB.wire
            (Nat.lt_of_lt_of_le rG.lt (rG.circuit.size_le_of_extends rB.ext)) rB.lt ρ
          rw [hA.2, rG.circuit.evalWire_of_extends rB.ext ρ rG.lt, spG.2.2.2.2, spB.2.2.2.2])
      refine ⟨Nat.le_trans hFold.1 (sigma0bSharpOuter_le pElem pM c.size W (maxBitBound m) hW),
        hFold.2.1, hFold.2.2.1, hFold.2.2.2.1, ?_⟩
      · rw [hFold.2.2.2.2, rangeFrom_zero_eq_range]
        apply Bool.eq_iff_iff.mpr
        simp only [evalSigma0b, List.any_eq_true, List.mem_range, gRaw]
        constructor
        · rintro ⟨y, hy, hgy⟩
          have hyW : y ≤ W := by omega
          have hEnvEq : (fun i => bvEval ρ (consBitVec (bvConst Wy y) env i)) =
              consEnv y (fun i => bvEval ρ (env i)) := by
            funext i; cases i using Fin.cases with
            | zero => exact bvEval_bvConst_eq ρ (Nat.lt_of_le_of_lt hyW (lt_two_pow_bitLen W))
            | succ j => rfl
          rw [hEnvEq] at hgy
          have hv0 : evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (.var 0) = y := rfl
          have hwk : evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (t.rename Fin.succ) =
              evalTermPure (fun i => bvEval ρ (env i)) t :=
            evalTerm_weaken defaultOracleFamily y (fun i => bvEval ρ (env i)) t
          simp only [evalSigma0b, Bool.and_eq_true, decide_eq_true_eq,
            evalTermPure_bitLenTerm, hv0, hwk] at hgy
          exact ⟨y, Nat.lt_succ_of_le hgy.1, hgy.2⟩
        · rintro ⟨y, hy, hpy⟩
          have hltW : evalTermPure (fun i => bvEval ρ (env i)) t < 2 ^ W :=
            evalTermPure_lt_two_pow_termWidth_ef ρ m env hQF t
          have hblW : bitLen (evalTermPure (fun i => bvEval ρ (env i)) t) ≤ W :=
            bitLen_le_iff_lt_two_pow.mpr hltW
          have hyW : y ≤ W := by omega
          refine ⟨y, Nat.lt_succ_of_le hyW, ?_⟩
          have hEnvEq : (fun i => bvEval ρ (consBitVec (bvConst Wy y) env i)) =
              consEnv y (fun i => bvEval ρ (env i)) := by
            funext i; cases i using Fin.cases with
            | zero => exact bvEval_bvConst_eq ρ (Nat.lt_of_le_of_lt hyW (lt_two_pow_bitLen W))
            | succ j => rfl
          rw [hEnvEq]
          have hv0 : evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (.var 0) = y := rfl
          have hwk : evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (t.rename Fin.succ) =
              evalTermPure (fun i => bvEval ρ (env i)) t :=
            evalTerm_weaken defaultOracleFamily y (fun i => bvEval ρ (env i)) t
          simp only [evalSigma0b, Bool.and_eq_true, decide_eq_true_eq,
            evalTermPure_bitLenTerm, hv0, hwk]
          exact ⟨Nat.le_of_lt_succ hy, hpy⟩
  | _, c, m, env, hQF, .allSharp t φ, hφ => by
      dsimp only [compileSigma0bCircuit, sigma0bCircPoly]
      let W := termWidth m t
      let Wy := bitLen W
      let pM := PolyBound.id.add (termBitPoly t)
      let M' := pM.eval (maxBitBound m)
      have hMM' : maxBitBound m ≤ M' := by
        have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) (maxBitBound m)
        rw [PolyBound.eval_id] at h1; dsimp only [M', pM]; omega
      have hW : W ≤ M' := by
        have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) (maxBitBound m)
        have ht := termWidth_le_poly m t
        dsimp only [W, M', pM]; omega
      have hMY : maxBitBound (consBounds Wy m) ≤ M' :=
        Nat.le_trans (maxBitBound_consBounds_le Wy m)
          (Nat.max_le.mpr ⟨Nat.le_trans (bitLen_le_self W) hW, hMM'⟩)
      let pElem := ((atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add
        (sigma0bCircPoly φ)).add (PolyBound.const 6)
      let gRaw : Nat → Bool := fun y =>
        !(evalSigma0b (fun i => bvEval ρ (consBitVec (bvConst Wy y) env i))
          (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))) ||
        evalSigma0b (fun i => bvEval ρ (consBitVec (bvConst Wy y) env i)) φ
      have hFold := compileFoldAnd_spec ρ c 0 (W + 1)
        (fun y c' _ =>
          let mY := consBounds Wy m
          let envY := consBitVec (bvConst Wy y) env
          let rG := compileLeCWire c' mY envY (.var 0) (bitLenTerm (t.rename Fin.succ))
          let rB := compileSigma0bCircuit rG.circuit mY envY φ
          let rN := addNeg rB.circuit rG.wire
            (Nat.lt_of_lt_of_le rG.lt (rG.circuit.size_le_of_extends rB.ext))
          let rO := addOr rN.circuit rN.wire rB.wire rN.lt
            (Nat.lt_of_lt_of_le rB.lt (rB.circuit.size_le_of_extends (rB.circuit.extends_of_logicExtends rN.ext)))
          ⟨rO.circuit, rO.wire,
            c'.extends_trans (c'.extends_trans (c'.extends_trans rG.ext rB.ext)
              (rB.circuit.extends_of_logicExtends rN.ext))
              (rN.circuit.extends_of_logicExtends rO.ext), rO.lt⟩)
        (pElem.eval M') (envMaxFVar m env) (Nat.max 1 (envMaxQSize m env)) gRaw
        (fun y c' _ => by
          let mY := consBounds Wy m
          let envY := consBitVec (bvConst Wy y) env
          have hQFY : ∀ i, BitVecQFree (envY i) := fun i => by
            cases i using Fin.cases with
            | zero => exact bitVecQFree_of_atom (bitVecAtom_bvConst Wy y)
            | succ j => exact hQF j
          have spG := compileLeCWire_spec ρ c' mY envY hQFY (.var 0) (bitLenTerm (t.rename Fin.succ))
          let rG := compileLeCWire c' mY envY (.var 0) (bitLenTerm (t.rename Fin.succ))
          have spB := compileSigma0bCircuit_spec ρ rG.circuit mY envY hQFY φ hφ
          let rB := compileSigma0bCircuit rG.circuit mY envY φ
          let rN := addNeg rB.circuit rG.wire
            (Nat.lt_of_lt_of_le rG.lt (rG.circuit.size_le_of_extends rB.ext))
          have hN := addNeg_spec rB.circuit rG.wire
            (Nat.lt_of_lt_of_le rG.lt (rG.circuit.size_le_of_extends rB.ext)) ρ
          have hprN := rB.circuit.logicExtends_preserves rN.ext
          let rO := addOr rN.circuit rN.wire rB.wire rN.lt
            (Nat.lt_of_lt_of_le rB.lt (rB.circuit.size_le_of_extends (rB.circuit.extends_of_logicExtends rN.ext)))
          have hO := addOr_spec rN.circuit rN.wire rB.wire rN.lt
            (Nat.lt_of_lt_of_le rB.lt (rB.circuit.size_le_of_extends (rB.circuit.extends_of_logicExtends rN.ext))) ρ
          have hprO := rN.circuit.logicExtends_preserves rO.ext
          refine ⟨?_, fun hq => by rw [hprO.1, hprN.1]; exact spB.2.1 (spG.2.1 hq), ?_, ?_, ?_⟩
          · have h1 : (atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).eval (maxBitBound mY) ≤
                (atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).eval M' :=
              PolyBound.eval_mono _ hMY
            have h2 : (sigma0bCircPoly φ).eval (maxBitBound mY) ≤ (sigma0bCircPoly φ).eval M' :=
              PolyBound.eval_mono _ hMY
            have ha1 := PolyBound.le_eval_add
              (atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))) (sigma0bCircPoly φ) M'
            have ha2 := PolyBound.le_eval_add
              ((atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add (sigma0bCircPoly φ))
              (PolyBound.const 6) M'
            rw [PolyBound.eval_const] at ha2
            have hsNO : rO.circuit.size ≤
                c'.size + (atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).eval (maxBitBound mY) +
                  (sigma0bCircPoly φ).eval (maxBitBound mY) + 1 + 1 := by
              dsimp only [rO]; rw [hO.1]
              apply Nat.add_le_add_right
              dsimp only [rN]; rw [hN.1]
              exact Nat.add_le_add_right (Nat.le_trans spB.1 (Nat.add_le_add_right spG.1 _)) 1
            exact Nat.le_trans hsNO (by
              have hSum : (atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).eval (maxBitBound mY) +
                  (sigma0bCircPoly φ).eval (maxBitBound mY) + 1 + 1 ≤ pElem.eval M' := by
                dsimp only [pElem]; omega
              omega)
          · rw [hprO.2.1, hprN.2.1]
            have hFV := envMaxFVar_cons_bvConst_ef (w := Wy) (y := y) m env
            rw [hFV] at spG spB
            exact Nat.le_trans spB.2.2.1 (Nat.max_le.mpr ⟨spG.2.2.1, Nat.le_max_right _ _⟩)
          · rw [hprO.2.2, hprN.2.2]
            have hQS := envMaxQSize_cons_bvConst_le (w := Wy) (y := y) m env
            have hQSM : Nat.max 1 (envMaxQSize mY envY) ≤ Nat.max 1 (envMaxQSize m env) :=
              Nat.max_le.mpr ⟨Nat.le_max_left _ _, hQS⟩
            exact Nat.le_trans spB.2.2.2.1
              (Nat.max_le.mpr
                ⟨Nat.le_trans spG.2.2.2.1 (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                  Nat.le_trans hQSM (Nat.le_max_right _ _)⟩),
                 Nat.le_trans hQSM (Nat.le_max_right _ _)⟩)
          · rw [hO.2, hN.2, rG.circuit.evalWire_of_extends rB.ext ρ rG.lt,
              rB.circuit.evalWire_of_extends (rB.circuit.extends_of_logicExtends rN.ext) ρ rB.lt,
              spG.2.2.2.2, spB.2.2.2.2])
      refine ⟨Nat.le_trans hFold.1 (sigma0bSharpOuter_le pElem pM c.size W (maxBitBound m) hW),
        hFold.2.1, hFold.2.2.1, hFold.2.2.2.1, ?_⟩
      · rw [hFold.2.2.2.2, rangeFrom_zero_eq_range]
        apply Bool.eq_iff_iff.mpr
        simp only [evalSigma0b, List.all_eq_true, List.mem_range, gRaw]
        constructor
        · intro hall y hy
          have hltW : evalTermPure (fun i => bvEval ρ (env i)) t < 2 ^ W :=
            evalTermPure_lt_two_pow_termWidth_ef ρ m env hQF t
          have hblW : bitLen (evalTermPure (fun i => bvEval ρ (env i)) t) ≤ W :=
            bitLen_le_iff_lt_two_pow.mpr hltW
          have hyW : y ≤ W := by omega
          have hgy := hall y (Nat.lt_succ_of_le hyW)
          have hEnvEq : (fun i => bvEval ρ (consBitVec (bvConst Wy y) env i)) =
              consEnv y (fun i => bvEval ρ (env i)) := by
            funext i; cases i using Fin.cases with
            | zero => exact bvEval_bvConst_eq ρ (Nat.lt_of_le_of_lt hyW (lt_two_pow_bitLen W))
            | succ j => rfl
          rw [hEnvEq] at hgy
          have hv0 : evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (.var 0) = y := rfl
          have hwk : evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (t.rename Fin.succ) =
              evalTermPure (fun i => bvEval ρ (env i)) t :=
            evalTerm_weaken defaultOracleFamily y (fun i => bvEval ρ (env i)) t
          simp only [evalSigma0b, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not, evalTermPure_bitLenTerm, hv0, hwk] at hgy
          rcases hgy with hng | hok
          · exact absurd (Nat.le_of_lt_succ hy) hng
          · exact hok
        · intro hall y hy
          have hyW : y ≤ W := by omega
          have hEnvEq : (fun i => bvEval ρ (consBitVec (bvConst Wy y) env i)) =
              consEnv y (fun i => bvEval ρ (env i)) := by
            funext i; cases i using Fin.cases with
            | zero => exact bvEval_bvConst_eq ρ (Nat.lt_of_le_of_lt hyW (lt_two_pow_bitLen W))
            | succ j => rfl
          rw [hEnvEq]
          have hv0 : evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (.var 0) = y := rfl
          have hwk : evalTermPure (consEnv y (fun i => bvEval ρ (env i))) (t.rename Fin.succ) =
              evalTermPure (fun i => bvEval ρ (env i)) t :=
            evalTerm_weaken defaultOracleFamily y (fun i => bvEval ρ (env i)) t
          simp only [evalSigma0b, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not, evalTermPure_bitLenTerm, hv0, hwk]
          by_cases hle : y ≤ bitLen (evalTermPure (fun i => bvEval ρ (env i)) t)
          · exact Or.inr (hall y (Nat.lt_succ_of_le hle))
          · exact Or.inl hle
  | _, _, _, _, _, .exB _ _, h => Bool.noConfusion h
  | _, _, _, _, _, .allB _ _, h => Bool.noConfusion h

/-! ## Section 2: Quantifier-Free Tseitin Translation and Exact Semantics -/

/-- Quantifier-free Tseitin propositional translation of a sharply bounded (`Σ₀ᵇ`) formula `φ`
under bit-length bounds `m`: `circuitDef r.circuit (totalBits m) → fvar (totalBits m + r.wire)`. -/
def translateBussFormQFree {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx) : QForm :=
  let r := compileSigma0bCircuit QCircuit.empty m (stdVarEnv m) φ
  .imp (qConj (circuitDefList r.circuit (totalBits m))) (.fvar (totalBits m + r.wire))

/-- Number of propositional variables used by `translateBussFormQFree m φ`:
input bit variables `0 .. totalBits m - 1` plus circuit Tseitin wire variables
`totalBits m .. totalBits m + r.circuit.size - 1`. -/
def qFreeVarCount {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx) : Nat :=
  totalBits m + (compileSigma0bCircuit QCircuit.empty m (stdVarEnv m) φ).circuit.size

/-- Every `qConj` of quantifier-free formulas is quantifier-free. -/
private theorem isQFree_qConj_of_all : ∀ (fs : List QForm),
    (∀ ψ ∈ fs, IsQFree ψ = true) → IsQFree (qConj fs) = true
  | [], _ => rfl
  | ψ :: rest, hall => by
      have h1 := hall ψ List.mem_cons_self
      have h2 := isQFree_qConj_of_all rest (fun χ hχ => hall χ (List.mem_cons_of_mem _ hχ))
      simp only [qConj, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- `translateBussFormQFree m φ` is always quantifier-free (`IsQFree = true`). -/
theorem isQFree_translateBussFormQFree {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx)
    (hφ : IsSigma0b φ = true) :
    IsQFree (translateBussFormQFree m φ) = true := by
  have sp := compileSigma0bCircuit_spec (fun _ => false) QCircuit.empty m (stdVarEnv m)
    (bitVecQFree_stdVarEnv m) φ hφ
  have hQFree := sp.2.1 rfl
  have hDef : ∀ ψ ∈ circuitDefList (compileSigma0bCircuit QCircuit.empty m (stdVarEnv m) φ).circuit
      (totalBits m), IsQFree ψ = true := fun ψ hψ =>
    isQFree_mem_circuitDefListAux (totalBits m) hQFree ψ hψ
  have hC := isQFree_qConj_of_all _ hDef
  dsimp only [translateBussFormQFree]
  simp only [IsQFree, noQuant, lcQ, Bool.and_true] at hC ⊢
  exact hC

/-- Singleton `[translateBussFormQFree m φ]` satisfies `allSigOrPi 0 = true`. -/
theorem allSigOrPi_zero_translateBussFormQFree {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx)
    (hφ : IsSigma0b φ = true) :
    allSigOrPi 0 [translateBussFormQFree m φ] = true := by
  have h := isSigmaQ_of_isQFree 0 (isQFree_translateBussFormQFree m φ hφ)
  simp only [allSigOrPi, List.all_cons, List.all_nil, Bool.and_true, h, Bool.true_or]

/-- `maxFVarQ ψ ≤ n` implies `qVarsLt n ψ = true`. -/
theorem qVarsLt_of_maxFVarQ_le {n : Nat} : ∀ (ψ : QForm), maxFVarQ ψ ≤ n → qVarsLt n ψ = true
  | .bot, _ | .top, _ | .bvar _, _ => rfl
  | .fvar v, h => decide_eq_true (by dsimp only [maxFVarQ] at h; omega)
  | .neg φ, h | .ex φ, h | .all φ, h => qVarsLt_of_maxFVarQ_le φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      dsimp only [maxFVarQ] at h
      simp only [qVarsLt, Bool.and_eq_true]
      exact ⟨qVarsLt_of_maxFVarQ_le φ (Nat.le_trans (Nat.le_max_left _ _) h),
        qVarsLt_of_maxFVarQ_le ψ (Nat.le_trans (Nat.le_max_right _ _) h)⟩

/-- `maxFVarBitVec (bvFVars base w) ≤ base + w`. -/
private theorem maxFVarBitVec_bvFVars_le_ef (base : Nat) :
    ∀ w : Nat, maxFVarBitVec (bvFVars base w) ≤ base + w
  | 0 => Nat.zero_le _
  | k + 1 => by
      simp only [maxFVarBitVec]
      have h0 : maxFVarQ (bvFVars base (k + 1) 0) = base + 1 := rfl
      have hTail : (fun j : Fin k => bvFVars base (k + 1) j.succ) = bvFVars (base + 1) k := by
        funext j; simp only [bvFVars, Fin.val_succ]; congr 1; omega
      rw [h0, hTail]
      exact Nat.max_le.mpr ⟨by omega, Nat.le_trans (maxFVarBitVec_bvFVars_le_ef (base + 1) k) (by omega)⟩

/-- Shifted standard-variable environment `fun i => bvFVars (base + varOffset m i) (m i)` has
`envMaxFVar ≤ base + totalBits m`. -/
private theorem envMaxFVar_shifted_stdVarEnv_le :
    ∀ {ctx : Nat} (base : Nat) (m : Fin ctx → Nat),
      envMaxFVar m (fun i => bvFVars (base + varOffset m i) (m i)) ≤ base + totalBits m
  | 0, _, _ => Nat.zero_le _
  | _ + 1, base, m => by
      change Nat.max (maxFVarBitVec (bvFVars (base + 0) (m 0)))
        (envMaxFVar (fun j => m j.succ)
          (fun j => bvFVars (base + (m 0 + varOffset (fun r => m r.succ) j)) (m j.succ))) ≤
        base + (m 0 + totalBits (fun j => m j.succ))
      have hHead : maxFVarBitVec (bvFVars (base + 0) (m 0)) ≤ base + m 0 := by
        simpa only [Nat.add_zero] using maxFVarBitVec_bvFVars_le_ef base (m 0)
      have hTailEq : (fun j => bvFVars (base + (m 0 + varOffset (fun r => m r.succ) j)) (m j.succ)) =
          (fun j => bvFVars ((base + m 0) + varOffset (fun r => m r.succ) j) (m j.succ)) := by
        funext j; simp only [Nat.add_assoc]
      rw [hTailEq]
      have hTail := envMaxFVar_shifted_stdVarEnv_le (base + m 0) (fun j => m j.succ)
      exact Nat.max_le.mpr ⟨by omega, by omega⟩

/-- Every free variable in `stdVarEnv m` is strictly below `totalBits m`. -/
theorem envMaxFVar_stdVarEnv_le {ctx : Nat} (m : Fin ctx → Nat) :
    envMaxFVar m (stdVarEnv m) ≤ totalBits m := by
  have hEq : stdVarEnv m = (fun i => bvFVars (0 + varOffset m i) (m i)) := by
    funext i; simp only [stdVarEnv, Nat.zero_add]
  rw [hEq]
  simpa only [Nat.zero_add] using envMaxFVar_shifted_stdVarEnv_le 0 m

/-- Every formula in `circuitDefListAux base gs` has `maxFVarQ ≤ base + gs.length`. -/
private theorem maxFVarQ_mem_circuitDefListAux_le (base : Nat) :
    ∀ (gs : List GateOp), gatesWf gs = true → gatesMaxFVar gs ≤ base →
      ∀ ψ ∈ circuitDefListAux base gs, maxFVarQ ψ ≤ base + gs.length
  | [], _, _, _, h => nomatch h
  | op :: rest, hwf, hmax, ψ, hmem => by
      simp only [gatesWf, Bool.and_eq_true] at hwf
      simp only [gatesMaxFVar] at hmax
      have hmaxOp : op.maxFVar ≤ base := Nat.le_trans (Nat.le_max_left _ _) hmax
      have hmaxRest : gatesMaxFVar rest ≤ base := Nat.le_trans (Nat.le_max_right _ _) hmax
      rcases List.mem_cons.mp hmem with rfl | htail
      · have hOp : maxFVarQ (op.toQForm base) ≤ base + rest.length := by
          cases op with
          | input f => exact Nat.le_trans hmaxOp (Nat.le_add_right _ _)
          | constFalse | constTrue => exact Nat.zero_le _
          | copy a | neg a =>
              simp only [GateOp.wf, decide_eq_true_eq] at hwf
              simp only [GateOp.toQForm, maxFVarQ]; omega
          | and a b | or a b =>
              simp only [GateOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
              simp only [GateOp.toQForm, maxFVarQ]
              exact Nat.max_le.mpr ⟨by omega, by omega⟩
        simp only [qIff, maxFVarQ, List.length_cons]
        exact Nat.max_le.mpr
          ⟨Nat.max_le.mpr ⟨by omega, Nat.le_trans hOp (Nat.le_succ _)⟩,
           Nat.max_le.mpr ⟨Nat.le_trans hOp (Nat.le_succ _), by omega⟩⟩
      · exact Nat.le_trans (maxFVarQ_mem_circuitDefListAux_le base rest hwf.2 hmaxRest ψ htail)
          (by simp only [List.length_cons]; omega)

/-- Every `qConj` over formulas with `maxFVarQ ≤ n` satisfies `maxFVarQ ≤ n`. -/
private theorem maxFVarQ_qConj_le {n : Nat} : ∀ (fs : List QForm),
    (∀ ψ ∈ fs, maxFVarQ ψ ≤ n) → maxFVarQ (qConj fs) ≤ n
  | [], _ => Nat.zero_le n
  | ψ :: rest, hall =>
      Nat.max_le.mpr ⟨hall ψ List.mem_cons_self,
        maxFVarQ_qConj_le rest (fun χ hχ => hall χ (List.mem_cons_of_mem _ hχ))⟩

/-- Every free variable of `translateBussFormQFree m φ` is strictly below `qFreeVarCount m φ`. -/
theorem qVarsLt_translateBussFormQFree {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx)
    (hφ : IsSigma0b φ = true) :
    qVarsLt (qFreeVarCount m φ) (translateBussFormQFree m φ) = true := by
  have sp := compileSigma0bCircuit_spec (fun _ => false) QCircuit.empty m (stdVarEnv m)
    (bitVecQFree_stdVarEnv m) φ hφ
  let r := compileSigma0bCircuit QCircuit.empty m (stdVarEnv m) φ
  have hMaxC : r.circuit.maxFVar ≤ totalBits m := by
    have h0 : QCircuit.empty.maxFVar = 0 := rfl
    have hz : Nat.max 0 (envMaxFVar m (stdVarEnv m)) = envMaxFVar m (stdVarEnv m) := Nat.zero_max _
    have h1 := sp.2.2.1
    rw [h0, hz] at h1
    exact Nat.le_trans h1 (envMaxFVar_stdVarEnv_le m)
  apply qVarsLt_of_maxFVarQ_le
  dsimp only [translateBussFormQFree, qFreeVarCount, maxFVarQ]
  refine Nat.max_le.mpr ⟨maxFVarQ_qConj_le _ fun ψ hψ => ?_, ?_⟩
  · exact maxFVarQ_mem_circuitDefListAux_le (totalBits m) r.circuit.gatesRev r.circuit.wf hMaxC ψ hψ
  · have hlt := (compileSigma0bCircuit QCircuit.empty m (stdVarEnv m) φ).lt
    dsimp only [QCircuit.size] at hlt ⊢; omega

/-- Canonical Tseitin Boolean assignment extending `encodeEnvBits m ρ` with the exact wire values
of `compileSigma0bCircuit QCircuit.empty m (stdVarEnv m) φ`. -/
def tseitinAssign {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx) (ρ : Fin ctx → Nat) :
    Assignment (qFreeVarCount m φ) :=
  let r := compileSigma0bCircuit QCircuit.empty m (stdVarEnv m) φ
  fun u =>
    if u.val < totalBits m then encodeEnvBits m ρ u.val
    else r.circuit.evalWire (encodeEnvBits m ρ) (u.val - totalBits m)

/-- **Exact Semantic Validity Bijection for `translateBussFormQFree`:**
For any `Σ₀ᵇ` formula `φ` and any environment `ρ` respecting bit-bounds `m`, the quantifier-free
Frege translation `qToFrege (qFreeVarCount m φ) (translateBussFormQFree m φ)` holds under every
propositional assignment extending `encodeEnvBits m ρ` iff `Sat ρ φ`. -/
theorem eval_translateBussFormQFree_iff {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx)
    (hφ : IsSigma0b φ = true) (ρ : Fin ctx → Nat) (hρ : ∀ i, ρ i < 2 ^ m i) :
    (∀ a : Assignment (qFreeVarCount m φ),
      (∀ u : Fin (qFreeVarCount m φ), u.val < totalBits m → a u = encodeEnvBits m ρ u.val) →
      (qToFrege (qFreeVarCount m φ) (translateBussFormQFree m φ)).eval a = true) ↔
    Sat ρ φ := by
  let r := compileSigma0bCircuit QCircuit.empty m (stdVarEnv m) φ
  have sp := compileSigma0bCircuit_spec (encodeEnvBits m ρ) QCircuit.empty m (stdVarEnv m)
    (bitVecQFree_stdVarEnv m) φ hφ
  have hMaxC : r.circuit.maxFVar ≤ totalBits m := by
    have h0 : QCircuit.empty.maxFVar = 0 := rfl
    have hz : Nat.max 0 (envMaxFVar m (stdVarEnv m)) = envMaxFVar m (stdVarEnv m) := Nat.zero_max _
    have h1 := sp.2.2.1
    rw [h0, hz] at h1
    exact Nat.le_trans h1 (envMaxFVar_stdVarEnv_le m)
  have hEnv : (fun i => bvEval (encodeEnvBits m ρ) (stdVarEnv m i)) = ρ := by
    funext i
    exact bvEval_stdVarEnv_encodeEnvBits m ρ (fun j => bitLen_le_iff_lt_two_pow.mpr (hρ j)) i
  have hOut : r.circuit.evalWire (encodeEnvBits m ρ) r.wire = evalSigma0b ρ φ := by
    have h1 := sp.2.2.2.2; rwa [hEnv] at h1
  have hEvalForm : ∀ a : Assignment (qFreeVarCount m φ),
      (qToFrege (qFreeVarCount m φ) (translateBussFormQFree m φ)).eval a =
        qEval (assignToEnv a) (translateBussFormQFree m φ) := fun a =>
    qToFrege_eval a (translateBussFormQFree m φ)
      (isQFree_translateBussFormQFree m φ hφ) (qVarsLt_translateBussFormQFree m φ hφ)
  constructor
  · intro hall
    have ha := hall (tseitinAssign m φ ρ) (fun u hu => by
      simp only [tseitinAssign, hu, ↓reduceIte])
    rw [hEvalForm] at ha
    have hLow : ∀ u < totalBits m, assignToEnv (tseitinAssign m φ ρ) u = encodeEnvBits m ρ u := by
      intro u hu
      have hlt : u < qFreeVarCount m φ := by dsimp only [qFreeVarCount]; omega
      simp only [assignToEnv, hlt, ↓reduceDIte, tseitinAssign, hu, ↓reduceIte]
    have hWires : ∀ w < r.circuit.gatesRev.length,
        assignToEnv (tseitinAssign m φ ρ) (totalBits m + w) =
          evalWiresAux (encodeEnvBits m ρ) r.circuit.gatesRev w := by
      intro w hw
      have hlt : totalBits m + w < qFreeVarCount m φ := by
        dsimp only [r] at hw
        dsimp only [qFreeVarCount, QCircuit.size]; omega
      have hge : ¬(totalBits m + w < totalBits m) := by omega
      simp only [assignToEnv, hlt, ↓reduceDIte, tseitinAssign, hge, ↓reduceIte,
        Nat.add_sub_cancel_left, QCircuit.evalWire]; rfl
    have hDefTrue : qEval (assignToEnv (tseitinAssign m φ ρ))
        (qConj (circuitDefList r.circuit (totalBits m))) = true :=
      (qEval_circuitDef_iff (encodeEnvBits m ρ) (assignToEnv (tseitinAssign m φ ρ))
        (totalBits m) r.circuit.gatesRev r.circuit.wf hMaxC hLow).mpr hWires
    simp only [translateBussFormQFree, qEval, evalQ] at ha
    change ((!qEval (assignToEnv (tseitinAssign m φ ρ))
      (qConj (circuitDefList r.circuit (totalBits m)))) ||
      assignToEnv (tseitinAssign m φ ρ) (totalBits m + r.wire)) = true at ha
    rw [hDefTrue] at ha
    simp only [Bool.not_true, Bool.false_or] at ha
    have hWireVal := hWires r.wire r.lt
    rw [ha] at hWireVal
    exact (evalSigma0b_iff_sat ρ hφ).mp (by rw [← hOut]; exact hWireVal.symm)
  · intro hsat a haLow
    rw [hEvalForm]
    have hLow : ∀ u < totalBits m, assignToEnv a u = encodeEnvBits m ρ u := by
      intro u hu
      have hlt : u < qFreeVarCount m φ := by dsimp only [qFreeVarCount]; omega
      simp only [assignToEnv, hlt, ↓reduceDIte]
      exact haLow ⟨u, hlt⟩ hu
    dsimp only [translateBussFormQFree, qEval, evalQ]
    change ((!qEval (assignToEnv a) (qConj (circuitDefList r.circuit (totalBits m)))) ||
      assignToEnv a (totalBits m + r.wire)) = true
    cases hdef : qEval (assignToEnv a) (qConj (circuitDefList r.circuit (totalBits m))) with
    | false => rfl
    | true =>
        have hWires := (qEval_circuitDef_iff (encodeEnvBits m ρ) (assignToEnv a)
          (totalBits m) r.circuit.gatesRev r.circuit.wf hMaxC hLow).mp hdef
        have hOutEq : assignToEnv a (totalBits m + r.wire) = r.circuit.evalWire (encodeEnvBits m ρ) r.wire :=
          hWires r.wire r.lt
        rw [hOutEq, hOut, (evalSigma0b_iff_sat ρ hφ).mpr hsat]
        rfl

/-- Canonical single-assignment bijection: `translateBussFormQFree m φ` holds under
`tseitinAssign m φ ρ` iff `Sat ρ φ`. -/
theorem eval_translateBussFormQFree_tseitinAssign_iff {ctx : Nat} (m : Fin ctx → Nat)
    (φ : BussForm ctx) (hφ : IsSigma0b φ = true) (ρ : Fin ctx → Nat) (hρ : ∀ i, ρ i < 2 ^ m i) :
    (qToFrege (qFreeVarCount m φ) (translateBussFormQFree m φ)).eval (tseitinAssign m φ ρ) = true ↔
    Sat ρ φ := by
  constructor
  · intro ha
    let r := compileSigma0bCircuit QCircuit.empty m (stdVarEnv m) φ
    have sp := compileSigma0bCircuit_spec (encodeEnvBits m ρ) QCircuit.empty m (stdVarEnv m)
      (bitVecQFree_stdVarEnv m) φ hφ
    have hMaxC : r.circuit.maxFVar ≤ totalBits m := by
      have h0 : QCircuit.empty.maxFVar = 0 := rfl
      have hz : Nat.max 0 (envMaxFVar m (stdVarEnv m)) = envMaxFVar m (stdVarEnv m) := Nat.zero_max _
      have h1 := sp.2.2.1; rw [h0, hz] at h1
      exact Nat.le_trans h1 (envMaxFVar_stdVarEnv_le m)
    have hEnv : (fun i => bvEval (encodeEnvBits m ρ) (stdVarEnv m i)) = ρ := by
      funext i
      exact bvEval_stdVarEnv_encodeEnvBits m ρ (fun j => bitLen_le_iff_lt_two_pow.mpr (hρ j)) i
    have hOut : r.circuit.evalWire (encodeEnvBits m ρ) r.wire = evalSigma0b ρ φ := by
      have h1 := sp.2.2.2.2; rwa [hEnv] at h1
    rw [qToFrege_eval _ _ (isQFree_translateBussFormQFree m φ hφ)
      (qVarsLt_translateBussFormQFree m φ hφ)] at ha
    have hLow : ∀ u < totalBits m, assignToEnv (tseitinAssign m φ ρ) u = encodeEnvBits m ρ u := by
      intro u hu
      have hlt : u < qFreeVarCount m φ := by dsimp only [qFreeVarCount]; omega
      simp only [assignToEnv, hlt, ↓reduceDIte, tseitinAssign, hu, ↓reduceIte]
    have hWires : ∀ w < r.circuit.gatesRev.length,
        assignToEnv (tseitinAssign m φ ρ) (totalBits m + w) =
          evalWiresAux (encodeEnvBits m ρ) r.circuit.gatesRev w := by
      intro w hw
      have hlt : totalBits m + w < qFreeVarCount m φ := by
        dsimp only [r] at hw
        dsimp only [qFreeVarCount, QCircuit.size]; omega
      have hge : ¬(totalBits m + w < totalBits m) := by omega
      simp only [assignToEnv, hlt, ↓reduceDIte, tseitinAssign, hge, ↓reduceIte,
        Nat.add_sub_cancel_left, QCircuit.evalWire]; rfl
    have hDefTrue : qEval (assignToEnv (tseitinAssign m φ ρ))
        (qConj (circuitDefList r.circuit (totalBits m))) = true :=
      (qEval_circuitDef_iff (encodeEnvBits m ρ) (assignToEnv (tseitinAssign m φ ρ))
        (totalBits m) r.circuit.gatesRev r.circuit.wf hMaxC hLow).mpr hWires
    simp only [translateBussFormQFree, qEval, evalQ] at ha
    change ((!qEval (assignToEnv (tseitinAssign m φ ρ))
      (qConj (circuitDefList r.circuit (totalBits m)))) ||
      assignToEnv (tseitinAssign m φ ρ) (totalBits m + r.wire)) = true at ha
    rw [hDefTrue] at ha
    simp only [Bool.not_true, Bool.false_or] at ha
    have hWireVal := hWires r.wire r.lt
    rw [ha] at hWireVal
    exact (evalSigma0b_iff_sat ρ hφ).mp (by rw [← hOut]; exact hWireVal.symm)
  · intro hsat
    exact (eval_translateBussFormQFree_iff m φ hφ ρ hρ).mpr hsat (tseitinAssign m φ ρ)
      (fun u hu => by simp only [tseitinAssign, hu, ↓reduceIte])

/-- Decode a Boolean environment `e : Nat → Bool` back into a natural-number environment
`decodeEnvBits m e : Fin ctx → Nat` bounded by `2 ^ m i`. -/
def decodeEnvBits {ctx : Nat} (m : Fin ctx → Nat) (e : Nat → Bool) : Fin ctx → Nat :=
  fun i => bvEval e (stdVarEnv m i)

/-- Every decoded variable `decodeEnvBits m e i` is strictly below `2 ^ m i`. -/
theorem decodeEnvBits_lt {ctx : Nat} (m : Fin ctx → Nat) (e : Nat → Bool) (i : Fin ctx) :
    decodeEnvBits m e i < 2 ^ m i :=
  bvEval_lt_two_pow e (stdVarEnv m i)

/-- `encodeEnvBits m (decodeEnvBits m e)` agrees with `e` on every bit `< totalBits m`. -/
theorem encodeEnvBits_decodeEnvBits :
    ∀ {ctx : Nat} (m : Fin ctx → Nat) (e : Nat → Bool) (u : Nat),
      u < totalBits m → encodeEnvBits m (decodeEnvBits m e) u = e u
  | 0, _, _, _, hu => absurd hu (Nat.not_lt_zero _)
  | _ + 1, m, e, u, hu => by
      dsimp only [encodeEnvBits]
      by_cases h0 : u < m 0
      · simp only [h0, ↓reduceDIte]
        have htb : ∀ (base k : Nat) (j : Nat), j < k →
            (bvEval e (bvFVars base k)).testBit j = e (base + j) := by
          intro base k
          induction k generalizing base with
          | zero => intro _ hj; exact absurd hj (Nat.not_lt_zero _)
          | succ k' ih =>
              intro j hj
              have hTail : (fun r : Fin k' => bvFVars base (k' + 1) r.succ) = bvFVars (base + 1) k' := by
                funext r; simp only [bvFVars, Fin.val_succ]; congr 1; omega
              simp only [bvEval, hTail]
              have hHead : qEval e (bvFVars base (k' + 1) 0) = e base := by
                simp only [bvFVars, Fin.val_zero, Nat.add_zero, qEval, evalQ]
              rw [hHead]
              cases j with
              | zero =>
                  rw [Nat.add_zero, Nat.testBit_zero]
                  cases e base <;> simp
              | succ j' =>
                  rw [Nat.testBit_succ]
                  have hdiv : ((if e base = true then 1 else 0) + 2 * bvEval e (bvFVars (base + 1) k')) / 2 =
                      bvEval e (bvFVars (base + 1) k') := by
                    generalize bvEval e (bvFVars (base + 1) k') = X
                    cases e base <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
                  rw [hdiv, ih (base + 1) j' (by omega)]
                  congr 1; omega
        change (bvEval e (bvFVars 0 (m 0))).testBit u = e u
        simpa only [Nat.zero_add] using htb 0 (m 0) u h0
      · simp only [h0, ↓reduceDIte]
        have hu' : u - m 0 < totalBits (fun r => m r.succ) := by
          dsimp only [totalBits] at hu; omega
        let eShift : Nat → Bool := fun v => e (m 0 + v)
        have hDec : (fun r => decodeEnvBits m e r.succ) = decodeEnvBits (fun r => m r.succ) eShift := by
          funext r
          dsimp only [decodeEnvBits]
          have hgen : ∀ (k base : Nat), bvEval e (bvFVars (m 0 + base) k) = bvEval eShift (bvFVars base k) := by
            intro k
            induction k with
            | zero => intro _; rfl
            | succ k' ih =>
                intro base
                have hT1 : (fun j : Fin k' => bvFVars (m 0 + base) (k' + 1) j.succ) =
                    bvFVars (m 0 + (base + 1)) k' := by
                  funext j; simp only [bvFVars, Fin.val_succ]; congr 1; omega
                have hT2 : (fun j : Fin k' => bvFVars base (k' + 1) j.succ) =
                    bvFVars (base + 1) k' := by
                  funext j; simp only [bvFVars, Fin.val_succ]; congr 1; omega
                simp only [bvEval, hT1, hT2, ih (base + 1)]
                simp only [bvFVars, Fin.val_zero, Nat.add_zero, qEval, evalQ, eShift]
          exact hgen (m r.succ) (varOffset (fun j => m j.succ) r)
        rw [hDec, encodeEnvBits_decodeEnvBits (fun r => m r.succ) eShift (u - m 0) hu']
        exact congrArg e (Nat.add_sub_of_le (Nat.not_lt.mp h0))

/-- **Global Tautology Bijection (`valid_translateBussFormQFree_iff`):**
`qToFrege (qFreeVarCount m φ) (translateBussFormQFree m φ)` is a propositional tautology iff
`φ` holds in the standard model `ℕ` for every variable assignment `ρ` bounded by `2 ^ m i`. -/
theorem valid_translateBussFormQFree_iff {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx)
    (hφ : IsSigma0b φ = true) :
    (∀ a : Assignment (qFreeVarCount m φ),
      (qToFrege (qFreeVarCount m φ) (translateBussFormQFree m φ)).eval a = true) ↔
    (∀ ρ : Fin ctx → Nat, (∀ i, ρ i < 2 ^ m i) → Sat ρ φ) := by
  constructor
  · intro hall ρ hρ
    exact (eval_translateBussFormQFree_iff m φ hφ ρ hρ).mp (fun a _ => hall a)
  · intro hsat a
    let ρ := decodeEnvBits m (assignToEnv a)
    have hρ : ∀ i, ρ i < 2 ^ m i := decodeEnvBits_lt m (assignToEnv a)
    exact (eval_translateBussFormQFree_iff m φ hφ ρ hρ).mpr (hsat ρ hρ) a (fun u hu => by
      have h1 := encodeEnvBits_decodeEnvBits m (assignToEnv a) u.val hu
      simp only [assignToEnv, u.isLt, ↓reduceDIte] at h1
      exact h1.symm)

/-! ## Section 3: Constructive `G_1^*` Equivalence Bridge -/

/-- Extract forward implication `A :: Γ ⊢ B :: Δ` from `qIff A B ∈ Γ` in `G_r^*` (`polyCost 80`). -/
def gStarB_qIff_mp {r : Nat} {A B : QForm} {Γ Δ : List QForm} (hIff : qIff A B ∈ Γ) :
    GStarBounded r (A :: Γ) (B :: Δ) (polyCost 80 (A :: Γ) (B :: Δ)) := by
  let d1 := gStarB_impL_poly A B
    (gStarB_ax_poly (r := r) (Γ := A :: Γ) (Δ := A :: B :: Δ) A List.mem_cons_self List.mem_cons_self)
    (gStarB_ax_poly (r := r) (Γ := B :: A :: Γ) (Δ := B :: Δ) B List.mem_cons_self List.mem_cons_self)
  let d2 := gStarB_andL_poly2 (.imp A B) (.imp B A)
    (gStarB_exchangeL0 (.imp B A) (.imp A B) (gStarB_weakenL_poly (.imp B A) d1))
  exact (gStarB_absorbHeadL (List.mem_cons_of_mem _ hIff) d2).mono (polyCost_mono (by omega) _ _)

/-- Extract backward implication `B :: Γ ⊢ A :: Δ` from `qIff A B ∈ Γ` in `G_r^*` (`polyCost 80`). -/
def gStarB_qIff_mpr {r : Nat} {A B : QForm} {Γ Δ : List QForm} (hIff : qIff A B ∈ Γ) :
    GStarBounded r (B :: Γ) (A :: Δ) (polyCost 80 (B :: Γ) (A :: Δ)) := by
  let d1 := gStarB_impL_poly B A
    (gStarB_ax_poly (r := r) (Γ := B :: Γ) (Δ := B :: A :: Δ) B List.mem_cons_self List.mem_cons_self)
    (gStarB_ax_poly (r := r) (Γ := A :: B :: Γ) (Δ := A :: Δ) A List.mem_cons_self List.mem_cons_self)
  let d2 := gStarB_andL_poly2 (.imp A B) (.imp B A) (gStarB_weakenL_poly (.imp A B) d1)
  exact (gStarB_absorbHeadL (List.mem_cons_of_mem _ hIff) d2).mono (polyCost_mono (by omega) _ _)

/-- Atom-cut helper: given `qIff w A ∈ Γ` and `d : Γ ⊢ A :: Δ` (`qSize A ≤ ASz`), derive
`Γ ⊢ w :: Δ` in `G_1^*`. -/
private def gStarB_cut_qIff_mprR {A w : QForm} {Γ Δ : List QForm} {P ASz : Nat}
    (hIff : qIff w A ∈ Γ) (hASig : IsSigmaQ 1 A = true) (hASz : qSize A ≤ ASz)
    (d : GStarBounded 1 Γ (A :: Δ) (polyCost P Γ (A :: Δ))) :
    GStarBounded 1 Γ (w :: Δ) (polyCost (P + ASz + 95) Γ (w :: Δ)) :=
  (gStarB_cutR_poly A w ASz hASig hASz d (gStarB_qIff_mpr hIff)).mono
    (polyCost_mono (by omega) _ _)

/-- Atom-cut helper: given `qIff w A ∈ Γ` and `d : A :: Γ ⊢ Δ` (`qSize A ≤ ASz`), derive
`w :: Γ ⊢ Δ` in `G_1^*`. -/
private def gStarB_cut_qIff_mpL {A w : QForm} {Γ Δ : List QForm} {P ASz : Nat}
    (hIff : qIff w A ∈ Γ) (hASig : IsSigmaQ 1 A = true) (hASz : qSize A ≤ ASz)
    (d : GStarBounded 1 (A :: Γ) Δ (polyCost P (A :: Γ) Δ)) :
    GStarBounded 1 (w :: Γ) Δ (polyCost (P + ASz + 95) (w :: Γ) Δ) :=
  (gStarB_cut_poly A ASz hASig hASz (gStarB_qIff_mp hIff)
    (gStarB_exchangeL0 w A (gStarB_weakenL_poly w d))).mono
    (polyCost_mono (by omega) _ _)

/-- Equivalence propagation across a negation gate `qIff w (¬ w₁) ∈ Γ` in `G_1^*`. -/
private def g1StarB_gate_neg_equiv {A w w₁ : QForm} {Γ Δ : List QForm} {P : Nat}
    (hw₁ : IsQFree w₁ = true ∧ qSize w₁ = 1)
    (hIff : qIff w (.neg w₁) ∈ Γ)
    (dFwd : GStarBounded 1 (A :: Γ) (w₁ :: Δ) (polyCost P (A :: Γ) (w₁ :: Δ)))
    (dBwd : GStarBounded 1 (w₁ :: Γ) (A :: Δ) (polyCost P (w₁ :: Γ) (A :: Δ))) :
    GStarBounded 1 (.neg A :: Γ) (w :: Δ) (polyCost (P + 120) (.neg A :: Γ) (w :: Δ)) ×
    GStarBounded 1 (w :: Γ) (.neg A :: Δ) (polyCost (P + 120) (w :: Γ) (.neg A :: Δ)) := by
  have hNSig : IsSigmaQ 1 (.neg w₁) = true := isSigmaQ_of_isQFree 1 (by
    have h := hw₁.1; simp only [IsQFree, noQuant, lcQ] at h ⊢; exact h)
  have hNSz : qSize (.neg w₁) ≤ 2 := by simp only [qSize, hw₁.2]; decide
  let d1 : GStarBounded 1 (.neg A :: Γ) (.neg w₁ :: Δ) (polyCost (P + 6) (.neg A :: Γ) (.neg w₁ :: Δ)) :=
    (gStarB_negR_poly w₁ (gStarB_exchangeL0 (.neg A) w₁ (gStarB_negL_poly A dBwd))).mono
      (polyCost_mono (by omega) _ _)
  let d2 : GStarBounded 1 (.neg w₁ :: Γ) (.neg A :: Δ) (polyCost (P + 6) (.neg w₁ :: Γ) (.neg A :: Δ)) :=
    (gStarB_negR_poly A (gStarB_exchangeL0 (.neg w₁) A (gStarB_negL_poly w₁ dFwd))).mono
      (polyCost_mono (by omega) _ _)
  exact ((gStarB_cut_qIff_mprR (List.mem_cons_of_mem _ hIff) hNSig hNSz d1).mono
      (polyCost_mono (by omega) _ _),
    (gStarB_cut_qIff_mpL hIff hNSig hNSz d2).mono (polyCost_mono (by omega) _ _))

/-- Equivalence propagation across a conjunction gate `qIff w (w₁ ∧ w₂) ∈ Γ` in `G_1^*`. -/
private def g1StarB_gate_and_equiv {A B w w₁ w₂ : QForm} {Γ Δ : List QForm} {P₁ P₂ : Nat}
    (hw₁ : IsQFree w₁ = true ∧ qSize w₁ = 1) (hw₂ : IsQFree w₂ = true ∧ qSize w₂ = 1)
    (hIff : qIff w (.and w₁ w₂) ∈ Γ)
    (dAF : GStarBounded 1 (A :: Γ) (w₁ :: Δ) (polyCost P₁ (A :: Γ) (w₁ :: Δ)))
    (dAB : GStarBounded 1 (w₁ :: Γ) (A :: Δ) (polyCost P₁ (w₁ :: Γ) (A :: Δ)))
    (dBF : GStarBounded 1 (B :: Γ) (w₂ :: Δ) (polyCost P₂ (B :: Γ) (w₂ :: Δ)))
    (dBB : GStarBounded 1 (w₂ :: Γ) (B :: Δ) (polyCost P₂ (w₂ :: Γ) (B :: Δ))) :
    GStarBounded 1 (.and A B :: Γ) (w :: Δ) (polyCost (P₁ + P₂ + 140) (.and A B :: Γ) (w :: Δ)) ×
    GStarBounded 1 (w :: Γ) (.and A B :: Δ) (polyCost (P₁ + P₂ + 140) (w :: Γ) (.and A B :: Δ)) := by
  have hASig : IsSigmaQ 1 (.and w₁ w₂) = true := isSigmaQ_of_isQFree 1 (by
    have h1 := hw₁.1; have h2 := hw₂.1
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩)
  have hASz : qSize (.and w₁ w₂) ≤ 3 := by simp only [qSize, hw₁.2, hw₂.2]; decide
  let d1L := gStarB_andL_poly2 A B (gStarB_exchangeL0 B A (gStarB_weakenL_poly B dAF))
  let d1R := gStarB_andL_poly2 A B (gStarB_weakenL_poly A dBF)
  let d1 := gStarB_andR_poly w₁ w₂ d1L d1R
  let d2L := gStarB_andL_poly2 w₁ w₂ (gStarB_exchangeL0 w₂ w₁ (gStarB_weakenL_poly w₂ dAB))
  let d2R := gStarB_andL_poly2 w₁ w₂ (gStarB_weakenL_poly w₁ dBB)
  let d2 := gStarB_andR_poly A B d2L d2R
  exact ((gStarB_cut_qIff_mprR (List.mem_cons_of_mem _ hIff) hASig hASz d1).mono
      (polyCost_mono (by omega) _ _),
    (gStarB_cut_qIff_mpL hIff hASig hASz d2).mono (polyCost_mono (by omega) _ _))

/-- Equivalence propagation across a disjunction gate `qIff w (w₁ ∨ w₂) ∈ Γ` in `G_1^*`. -/
private def g1StarB_gate_or_equiv {A B w w₁ w₂ : QForm} {Γ Δ : List QForm} {P₁ P₂ : Nat}
    (hw₁ : IsQFree w₁ = true ∧ qSize w₁ = 1) (hw₂ : IsQFree w₂ = true ∧ qSize w₂ = 1)
    (hIff : qIff w (.or w₁ w₂) ∈ Γ)
    (dAF : GStarBounded 1 (A :: Γ) (w₁ :: Δ) (polyCost P₁ (A :: Γ) (w₁ :: Δ)))
    (dAB : GStarBounded 1 (w₁ :: Γ) (A :: Δ) (polyCost P₁ (w₁ :: Γ) (A :: Δ)))
    (dBF : GStarBounded 1 (B :: Γ) (w₂ :: Δ) (polyCost P₂ (B :: Γ) (w₂ :: Δ)))
    (dBB : GStarBounded 1 (w₂ :: Γ) (B :: Δ) (polyCost P₂ (w₂ :: Γ) (B :: Δ))) :
    GStarBounded 1 (.or A B :: Γ) (w :: Δ) (polyCost (P₁ + P₂ + 140) (.or A B :: Γ) (w :: Δ)) ×
    GStarBounded 1 (w :: Γ) (.or A B :: Δ) (polyCost (P₁ + P₂ + 140) (w :: Γ) (.or A B :: Δ)) := by
  have hOSig : IsSigmaQ 1 (.or w₁ w₂) = true := isSigmaQ_of_isQFree 1 (by
    have h1 := hw₁.1; have h2 := hw₂.1
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩)
  have hOSz : qSize (.or w₁ w₂) ≤ 3 := by simp only [qSize, hw₁.2, hw₂.2]; decide
  let d1L := gStarB_orR_poly2 w₁ w₂ (gStarB_exchangeR0 w₂ w₁ (gStarB_weakenR_poly w₂ dAF))
  let d1R := gStarB_orR_poly2 w₁ w₂ (gStarB_weakenR_poly w₁ dBF)
  let d1 := gStarB_orL_poly A B d1L d1R
  let d2L := gStarB_orR_poly2 A B (gStarB_exchangeR0 B A (gStarB_weakenR_poly B dAB))
  let d2R := gStarB_orR_poly2 A B (gStarB_weakenR_poly A dBB)
  let d2 := gStarB_orL_poly w₁ w₂ d2L d2R
  exact ((gStarB_cut_qIff_mprR (List.mem_cons_of_mem _ hIff) hOSig hOSz d1).mono
      (polyCost_mono (by omega) _ _),
    (gStarB_cut_qIff_mpL hIff hOSig hOSz d2).mono (polyCost_mono (by omega) _ _))

/-- Equivalence propagation across an implication circuit (`wN ↔ ¬w₁`, `wO ↔ wN ∨ w₂`) in `G_1^*`. -/
private def g1StarB_gate_imp_equiv {A B wO wN w₁ w₂ : QForm} {Γ Δ : List QForm} {P₁ P₂ : Nat}
    (hw₁ : IsQFree w₁ = true ∧ qSize w₁ = 1) (hw₂ : IsQFree w₂ = true ∧ qSize w₂ = 1)
    (hwN : IsQFree wN = true ∧ qSize wN = 1)
    (hIffN : qIff wN (.neg w₁) ∈ Γ) (hIffO : qIff wO (.or wN w₂) ∈ Γ)
    (dAF : GStarBounded 1 (A :: Γ) (w₁ :: Δ) (polyCost P₁ (A :: Γ) (w₁ :: Δ)))
    (dAB : GStarBounded 1 (w₁ :: Γ) (A :: Δ) (polyCost P₁ (w₁ :: Γ) (A :: Δ)))
    (dBF : GStarBounded 1 (B :: Γ) (w₂ :: Δ) (polyCost P₂ (B :: Γ) (w₂ :: Δ)))
    (dBB : GStarBounded 1 (w₂ :: Γ) (B :: Δ) (polyCost P₂ (w₂ :: Γ) (B :: Δ))) :
    GStarBounded 1 (.imp A B :: Γ) (wO :: Δ) (polyCost (P₁ + P₂ + 300) (.imp A B :: Γ) (wO :: Δ)) ×
    GStarBounded 1 (wO :: Γ) (.imp A B :: Δ) (polyCost (P₁ + P₂ + 300) (wO :: Γ) (.imp A B :: Δ)) := by
  have hNSig : IsSigmaQ 1 (.neg w₁) = true := isSigmaQ_of_isQFree 1 (by
    have h := hw₁.1; simp only [IsQFree, noQuant, lcQ] at h ⊢; exact h)
  have hOSig : IsSigmaQ 1 (.or wN w₂) = true := isSigmaQ_of_isQFree 1 (by
    have h1 := hwN.1; have h2 := hw₂.1
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩)
  have hNSz : qSize (.neg w₁) ≤ 2 := by simp only [qSize, hw₁.2]; decide
  have hOSz : qSize (.or wN w₂) ≤ 3 := by simp only [qSize, hwN.2, hw₂.2]; decide
  -- Forward: `(.imp A B) :: Γ ⊢ wO :: Δ` via `impL` + `negR w₁` + `cut (.neg w₁)` + `orR` + `cut (.or wN w₂)`.
  let dF1 := gStarB_impL_poly A B
    (gStarB_exchangeR0 w₂ A (gStarB_weakenR_poly w₂ dAB))
    (gStarB_exchangeL0 w₁ B (gStarB_weakenL_poly w₁ dBF))
  let dF2 := gStarB_negR_poly w₁ (gStarB_exchangeL0 (.imp A B) w₁ dF1)
  let dF3 := gStarB_cut_qIff_mprR (List.mem_cons_of_mem _ hIffN) hNSig hNSz dF2
  let dF4 := gStarB_orR_poly2 wN w₂ dF3
  -- Backward: `wO :: Γ ⊢ (.imp A B) :: Δ` via `orL wN w₂` + `negL w₁` + `impR A B`.
  let dB_left := gStarB_cut_qIff_mpL (List.mem_cons_of_mem _ hIffN) hNSig hNSz
    (gStarB_negL_poly w₁ (gStarB_exchangeR0 B w₁ (gStarB_weakenR_poly B dAF)))
  let dB_right := gStarB_exchangeL0 A w₂ (gStarB_weakenL_poly A dBB)
  let dB1 := gStarB_impR_poly2 A B (gStarB_exchangeL0 (.or wN w₂) A (gStarB_orL_poly wN w₂ dB_left dB_right))
  exact ((gStarB_cut_qIff_mprR (List.mem_cons_of_mem _ hIffO) hOSig hOSz dF4).mono
      (polyCost_mono (by omega) _ _),
    (gStarB_cut_qIff_mpL hIffO hOSig hOSz dB1).mono (polyCost_mono (by omega) _ _))

/-- Constructive `G_1^*` equivalence for `compileFoldOr` vs `qDisj ((rangeFrom start len).map F)`. -/
private def g1StarB_compileFoldOr_equiv {c cTot : QCircuit} {b : Nat} {Γ Δ : List QForm}
    (start : Nat) :
    ∀ (len : Nat) (f : ∀ (_y : Nat) (c' : QCircuit), c.Extends c' → ExtCWire c')
      (F : Nat → QForm) (Pelem : Nat),
      (compileFoldOr c start len f).circuit.Extends cTot →
      (∀ ψ ∈ circuitDefList cTot b, ψ ∈ Γ) →
      (∀ (y : Nat) (c' : QCircuit) (hExt : c.Extends c'),
        (f y c' hExt).circuit.Extends cTot →
        y < start + len →
        GStarBounded 1 (F y :: Γ) (.fvar (b + (f y c' hExt).wire) :: Δ)
          (polyCost Pelem (F y :: Γ) (.fvar (b + (f y c' hExt).wire) :: Δ)) ×
        GStarBounded 1 (.fvar (b + (f y c' hExt).wire) :: Γ) (F y :: Δ)
          (polyCost Pelem (.fvar (b + (f y c' hExt).wire) :: Γ) (F y :: Δ))) →
      let r := compileFoldOr c start len f
      let D := qDisj ((rangeFrom start len).map F)
      GStarBounded 1 (D :: Γ) (.fvar (b + r.wire) :: Δ)
        (polyCost (len * (Pelem + 160) + 100) (D :: Γ) (.fvar (b + r.wire) :: Δ)) ×
      GStarBounded 1 (.fvar (b + r.wire) :: Γ) (D :: Δ)
        (polyCost (len * (Pelem + 160) + 100) (.fvar (b + r.wire) :: Γ) (D :: Δ))
  | 0, f, F, Pelem, hExt, hDef, _ => by
      dsimp only [compileFoldOr, CWire.toExtCWire, rangeFrom, List.map_nil, qDisj]
      have hIff := mem_addConstFalse hExt hDef
      exact ((gStarB_botL_poly List.mem_cons_self).mono (polyCost_mono (by omega) _ _),
        (gStarB_qIff_mp hIff).mono (polyCost_mono (by omega) _ _))
  | n + 1, f, F, Pelem, hExt, hDef, hElem => by
      dsimp only [compileFoldOr, rangeFrom, List.map_cons, qDisj] at hExt ⊢
      let r1 := f start c c.extends_refl
      let fTail : ∀ (y : Nat) (c' : QCircuit), r1.circuit.Extends c' → ExtCWire c' :=
        fun y c' hE => f y c' (c.extends_trans r1.ext hE)
      let r2 := compileFoldOr r1.circuit (start + 1) n fTail
      let rOr := addOr r2.circuit r1.wire r2.wire
        (Nat.lt_of_lt_of_le r1.lt (r1.circuit.size_le_of_extends r2.ext)) r2.lt
      have e2 : r2.circuit.Extends cTot :=
        r2.circuit.extends_trans (r2.circuit.extends_of_logicExtends rOr.ext) hExt
      have e1 : r1.circuit.Extends cTot := r1.circuit.extends_trans r2.ext e2
      let p1 := hElem start c c.extends_refl e1 (by omega)
      let p2 := g1StarB_compileFoldOr_equiv (start + 1) n fTail F Pelem e2 hDef
        (fun y c' hE eC hy => hElem y c' (c.extends_trans r1.ext hE) eC (by omega))
      have hIff := mem_addOr hExt hDef
      let pOr := g1StarB_gate_or_equiv (⟨rfl, rfl⟩) (⟨rfl, rfl⟩) hIff p1.1 p1.2 p2.1 p2.2
      have hMul : (n + 1) * (Pelem + 160) = n * (Pelem + 160) + (Pelem + 160) := by
        rw [Nat.add_mul, Nat.one_mul]
      exact (pOr.1.mono (polyCost_mono (by omega) _ _),
        pOr.2.mono (polyCost_mono (by omega) _ _))

/-- Constructive `G_1^*` equivalence for `compileFoldAnd` vs `qConj ((rangeFrom start len).map F)`. -/
private def g1StarB_compileFoldAnd_equiv {c cTot : QCircuit} {b : Nat} {Γ Δ : List QForm}
    (start : Nat) :
    ∀ (len : Nat) (f : ∀ (_y : Nat) (c' : QCircuit), c.Extends c' → ExtCWire c')
      (F : Nat → QForm) (Pelem : Nat),
      (compileFoldAnd c start len f).circuit.Extends cTot →
      (∀ ψ ∈ circuitDefList cTot b, ψ ∈ Γ) →
      (∀ (y : Nat) (c' : QCircuit) (hExt : c.Extends c'),
        (f y c' hExt).circuit.Extends cTot →
        y < start + len →
        GStarBounded 1 (F y :: Γ) (.fvar (b + (f y c' hExt).wire) :: Δ)
          (polyCost Pelem (F y :: Γ) (.fvar (b + (f y c' hExt).wire) :: Δ)) ×
        GStarBounded 1 (.fvar (b + (f y c' hExt).wire) :: Γ) (F y :: Δ)
          (polyCost Pelem (.fvar (b + (f y c' hExt).wire) :: Γ) (F y :: Δ))) →
      let r := compileFoldAnd c start len f
      let C := qConj ((rangeFrom start len).map F)
      GStarBounded 1 (C :: Γ) (.fvar (b + r.wire) :: Δ)
        (polyCost (len * (Pelem + 160) + 100) (C :: Γ) (.fvar (b + r.wire) :: Δ)) ×
      GStarBounded 1 (.fvar (b + r.wire) :: Γ) (C :: Δ)
        (polyCost (len * (Pelem + 160) + 100) (.fvar (b + r.wire) :: Γ) (C :: Δ))
  | 0, f, F, Pelem, hExt, hDef, _ => by
      dsimp only [compileFoldAnd, CWire.toExtCWire, rangeFrom, List.map_nil, qConj]
      have hIff := mem_addConstTrue hExt hDef
      exact ((gStarB_qIff_mpr hIff).mono (polyCost_mono (by omega) _ _),
        (gStarB_topR_poly List.mem_cons_self).mono (polyCost_mono (by omega) _ _))
  | n + 1, f, F, Pelem, hExt, hDef, hElem => by
      dsimp only [compileFoldAnd, rangeFrom, List.map_cons, qConj] at hExt ⊢
      let r1 := f start c c.extends_refl
      let fTail : ∀ (y : Nat) (c' : QCircuit), r1.circuit.Extends c' → ExtCWire c' :=
        fun y c' hE => f y c' (c.extends_trans r1.ext hE)
      let r2 := compileFoldAnd r1.circuit (start + 1) n fTail
      let rAnd := addAnd r2.circuit r1.wire r2.wire
        (Nat.lt_of_lt_of_le r1.lt (r1.circuit.size_le_of_extends r2.ext)) r2.lt
      have e2 : r2.circuit.Extends cTot :=
        r2.circuit.extends_trans (r2.circuit.extends_of_logicExtends rAnd.ext) hExt
      have e1 : r1.circuit.Extends cTot := r1.circuit.extends_trans r2.ext e2
      let p1 := hElem start c c.extends_refl e1 (by omega)
      let p2 := g1StarB_compileFoldAnd_equiv (start + 1) n fTail F Pelem e2 hDef
        (fun y c' hE eC hy => hElem y c' (c.extends_trans r1.ext hE) eC (by omega))
      have hIff := mem_addAnd hExt hDef
      let pAnd := g1StarB_gate_and_equiv (⟨rfl, rfl⟩) (⟨rfl, rfl⟩) hIff p1.1 p1.2 p2.1 p2.2
      have hMul : (n + 1) * (Pelem + 160) = n * (Pelem + 160) + (Pelem + 160) := by
        rw [Nat.add_mul, Nat.one_mul]
      exact (pAnd.1.mono (polyCost_mono (by omega) _ _),
        pAnd.2.mono (polyCost_mono (by omega) _ _))

/-- Polynomial envelope for atomic `.eq` / `.le` equivalence between `translateBussFormPol true`
and a compiled `addBvEqFlex` / `addBvLeFlex` wire in `cTot`. -/
def atomWireEquivPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  let pCon := ((termCongrPoly t₁).add (termCongrPoly t₂)).add
    (((PolyBound.const 200000).mul ((termBitPoly t₁).add (termBitPoly t₂))).add
      (PolyBound.const 200000))
  (pCon.add ((PolyBound.const 30).mul (atomDualPoly t₁ t₂))).add (PolyBound.const 200)

/-- `polyCost` monotonicity when dropping a `bvEqList` prefix on the LHS. -/
private theorem polyCost_drop_bvEqList {W₁ W₂ P : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (Γ Δ : List QForm) :
    polyCost P (bvEqList u v ++ Γ) Δ ≤ polyCost (P + 8 * Nat.max W₁ W₂) Γ Δ := by
  have hLen : (bvEqList u v ++ Γ).length + Δ.length ≤ Γ.length + Δ.length + Nat.max W₁ W₂ := by
    simp only [List.length_append, bvEqList, bvEqListN, accumList_length]; omega
  have hSeq : seqSize (bvEqList u v ++ Γ) Δ ≤ seqSize Γ Δ + 7 * Nat.max W₁ W₂ := by
    have hq := qListSize_accumList_le (bvBitEq u v) 7 (Nat.max W₁ W₂)
      (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu hv k))
    simp only [seqSize, qListSize_append, bvEqList, bvEqListN]
    rw [Nat.mul_comm] at hq; omega
  dsimp only [polyCost]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)) (by omega)

/-- Equal-width specialization of `polyCost_drop_bvEqList` avoiding `Eq.ndrec` on `Nat.max W W`. -/
private theorem polyCost_drop_bvEqList_same {W P : Nat} {u v : BitVecQ W}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (Γ Δ : List QForm) :
    polyCost P (bvEqList u v ++ Γ) Δ ≤ polyCost (P + 8 * W) Γ Δ := by
  have h := polyCost_drop_bvEqList (P := P) hu hv Γ Δ
  have hm : Nat.max W W = W := Nat.max_self W
  rwa [hm] at h

/-- Pure-`Nat` arithmetic helper for `g1StarB_eq_wire_equiv` and `g1StarB_le_wire_equiv`. -/
private theorem atomWireEquiv_arith {c1 c2 w1 w2 tw1 tw2 a1 a2 a3 a4 : Nat}
    (hw1 : w1 ≤ tw1) (hw2 : w2 ≤ tw2)
    (h1 : c1 + c2 ≤ a1) (h2 : tw1 + tw2 ≤ a2)
    (h3 : (200000 + 1) * a2 + (200000 + 1) ≤ a3) (h4 : a1 + a3 ≤ a4) :
    (w1 + w2 + w1 + w2 + 1) * 85000 + 85000 + 8 * w2 + c2 + 8 * w1 + c1 + 300 ≤ a4 := by
  have hW : (w1 + w2 + w1 + w2 + 1) * 85000 + 8 * w2 + 8 * w1 ≤ 180000 * a2 + 85000 := by
    have hLe : w1 + w2 + w1 + w2 ≤ 2 * a2 := by omega
    have hMul : (w1 + w2 + w1 + w2) * 85000 ≤ (2 * a2) * 85000 :=
      Nat.mul_le_mul_right 85000 hLe
    have h8 : 8 * w2 + 8 * w1 ≤ 8 * a2 := by omega
    have hEq1 : (w1 + w2 + w1 + w2 + 1) * 85000 = (w1 + w2 + w1 + w2) * 85000 + 85000 := by
      rw [Nat.add_mul, Nat.one_mul]
    have hEq2 : (2 * a2) * 85000 = 170000 * a2 := by
      rw [Nat.mul_comm (2 * a2) 85000, ← Nat.mul_assoc]
    have hEq3 : 170000 * a2 + 8 * a2 ≤ 180000 * a2 := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right a2 (by decide)
    rw [hEq1]; rw [hEq2] at hMul
    generalize (w1 + w2 + w1 + w2) * 85000 = X at hMul ⊢
    generalize 170000 * a2 = Y at hMul hEq3
    generalize 8 * a2 = Z at h8 hEq3
    generalize 180000 * a2 = W at hEq3 ⊢
    omega
  have hM2 : 180000 * a2 ≤ (200000 + 1) * a2 := Nat.mul_le_mul_right a2 (by decide)
  generalize (w1 + w2 + w1 + w2 + 1) * 85000 = X at hW ⊢
  generalize 180000 * a2 = Y at hW hM2
  generalize (200000 + 1) * a2 = Z at hM2 h3
  omega

/-- Pure-`Nat` arithmetic helper for `g1StarB_le_wire_equiv` (`32000` factor). -/
private theorem atomWireEquiv_le_arith {c1 c2 w1 w2 tw1 tw2 a1 a2 a3 a4 : Nat}
    (hw1 : w1 ≤ tw1) (hw2 : w2 ≤ tw2)
    (h1 : c1 + c2 ≤ a1) (h2 : tw1 + tw2 ≤ a2)
    (h3 : (200000 + 1) * a2 + (200000 + 1) ≤ a3) (h4 : a1 + a3 ≤ a4) :
    (w1 + w2 + w1 + w2 + 1) * 32000 + 32000 + 8 * w2 + c2 + 8 * w1 + c1 + 300 ≤ a4 := by
  have hCmp : (w1 + w2 + w1 + w2 + 1) * 32000 + 32000 ≤
      (w1 + w2 + w1 + w2 + 1) * 85000 + 85000 :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (by decide)) (by decide)
  have hB := atomWireEquiv_arith hw1 hw2 h1 h2 h3 h4
  exact Nat.le_trans
    (Nat.add_le_add_right
      (Nat.add_le_add_right
        (Nat.add_le_add_right
          (Nat.add_le_add_right
            (Nat.add_le_add_right hCmp _) _) _) _) _) hB

/-- Pure-`Nat` additive step helper (`+ 93 ≤ + 300`) with zero context scanning. -/
private theorem add_93_le_300 {X P : Nat} (h : X + 300 ≤ P) :
    X + (80 + 2) + 7 + 4 ≤ P := by omega

/-- Pure-`Nat` additive step helper (`+ 231 ≤ + 300`) with zero context scanning. -/
private theorem add_231_le_300 {X P : Nat} (h : X + 300 ≤ P) :
    X + (2 * 80 + 60) + 7 + 4 ≤ P := by omega

/-- Length and `qListSize` helper for `circuitDefList` when `maxLeafSize ≤ 1`. -/
private theorem qListSize_circuitDefList_ef (c : QCircuit) (b : Nat) (hLf : c.maxLeafSize ≤ 1) :
    (circuitDefList c b).length = c.size ∧ qListSize (circuitDefList c b) ≤ 11 * c.size := by
  refine ⟨circuitDefListAux_length b c.gatesRev, ?_⟩
  have h1 := qListSize_circuitDefListAux_le b c.gatesRev
  have h2 : 2 * gatesMaxLeafSize c.gatesRev + 9 ≤ 11 := by dsimp only [QCircuit.maxLeafSize] at hLf; omega
  have h3 := Nat.mul_le_mul_left c.gatesRev.length h2
  rw [Nat.mul_comm c.gatesRev.length 11] at h3
  exact Nat.le_trans h1 h3

/-- Constructive `G_1^*` equivalence between `translateBussFormPol true m env (.eq t₁ t₂)` and the
compiled wire of `compileSigma0bCircuit c m env (.eq t₁ t₂)` inside `cTot`. -/
private def g1StarB_eq_wire_equiv {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) {c cTot : QCircuit} {b : Nat} {Γ Δ : List QForm}
    (t₁ t₂ : PV1Term false ctx)
    (hExt : (compileSigma0bCircuit c m env (.eq t₁ t₂)).circuit.Extends cTot)
    (hDef : ∀ ψ ∈ circuitDefList cTot b, ψ ∈ Γ) :
    let w := QForm.fvar (b + (compileSigma0bCircuit c m env (.eq t₁ t₂)).wire)
    let A := translateBussFormPol true m env (.eq t₁ t₂)
    GStarBounded 1 (A :: Γ) (w :: Δ) (polyCost ((atomWireEquivPoly t₁ t₂).eval M) (A :: Γ) (w :: Δ)) ×
    GStarBounded 1 (w :: Γ) (A :: Δ) (polyCost ((atomWireEquivPoly t₁ t₂).eval M) (w :: Γ) (A :: Δ)) := by
  let r₁ := compileTerm c m env t₁
  let r₂ := compileTerm r₁.circuit m env t₂
  let h12 := r₁.circuit.size_le_of_extends r₂.ext
  let rEq := addBvEqFlex r₂.circuit r₁.wires r₂.wires
    (fun j => Nat.lt_of_lt_of_le (r₁.lt j) h12) r₂.lt
  have eEq : rEq.circuit.Extends cTot := hExt
  have eR₂ : r₂.circuit.Extends cTot :=
    r₂.circuit.extends_trans (r₂.circuit.extends_of_logicExtends rEq.ext) eEq
  have eR₁ : r₁.circuit.Extends cTot := r₁.circuit.extends_trans r₂.ext eR₂
  let eqC := compileEqCircuit m env t₁ t₂
  have hSpEq := compileEqCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  let c₁ := compileTerm QCircuit.empty m env t₁
  let c₂ := compileTerm c₁.circuit m env t₂
  let hC12 := c₁.circuit.size_le_of_extends c₂.ext
  have eCEq : (addBvEqFlex c₂.circuit c₁.wires c₂.wires
      (fun j => Nat.lt_of_lt_of_le (c₁.lt j) hC12) c₂.lt).circuit.Extends eqC.1 := ⟨[], rfl⟩
  have eC₂ : c₂.circuit.Extends eqC.1 :=
    c₂.circuit.extends_trans (c₂.circuit.extends_of_logicExtends
      (addBvEqFlex c₂.circuit c₁.wires c₂.wires
        (fun j => Nat.lt_of_lt_of_le (c₁.lt j) hC12) c₂.lt).ext) eCEq
  have eC₁ : c₁.circuit.Extends eqC.1 := c₁.circuit.extends_trans c₂.ext eC₂
  let pCon := ((termCongrPoly t₁).add (termCongrPoly t₂)).add
    (((PolyBound.const 200000).mul ((termBitPoly t₁).add (termBitPoly t₂))).add
      (PolyBound.const 200000))
  have hConBound : (termWidth m t₁ + termWidth m t₂ + termWidth m t₁ + termWidth m t₂ + 1) * 85000 +
      85000 + 8 * termWidth m t₂ + (termCongrPoly t₂).eval M +
      8 * termWidth m t₁ + (termCongrPoly t₁).eval M + 300 ≤ pCon.eval M := by
    have hw1 := Nat.le_trans (termWidth_le_poly m t₁) ((termBitPoly t₁).eval_mono hM)
    have hw2 := Nat.le_trans (termWidth_le_poly m t₂) ((termBitPoly t₂).eval_mono hM)
    have h1 := PolyBound.le_eval_add (termCongrPoly t₁) (termCongrPoly t₂) M
    have h2 := PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M
    have h3 := PolyBound.le_eval_add
      ((PolyBound.const 200000).mul ((termBitPoly t₁).add (termBitPoly t₂))) (PolyBound.const 200000) M
    have h4 := PolyBound.le_eval_add ((termCongrPoly t₁).add (termCongrPoly t₂))
      (((PolyBound.const 200000).mul ((termBitPoly t₁).add (termBitPoly t₂))).add (PolyBound.const 200000)) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at h3
    exact atomWireEquiv_arith hw1 hw2 h1 h2 h3 h4
  have mkIff : ∀ {b₁ : Nat} {Γa Δa : List QForm},
      (∀ ψ ∈ circuitDefList eqC.1 b₁, ψ ∈ Γa) → (∀ ψ ∈ circuitDefList cTot b, ψ ∈ Γa) →
      GStarBounded 1 Γa (qIff (.fvar (b₁ + eqC.2)) (.fvar (b + rEq.wire)) :: Δa)
        (polyCost ((termWidth m t₁ + termWidth m t₂ + termWidth m t₁ + termWidth m t₂ + 1) * 85000 +
          85000 + 8 * termWidth m t₂ + (termCongrPoly t₂).eval M +
          8 * termWidth m t₁ + (termCongrPoly t₁).eval M)
          Γa (qIff (.fvar (b₁ + eqC.2)) (.fvar (b + rEq.wire)) :: Δa)) := by
    intro b₁ Γa Δa hDa1 hDa2
    let Q := qIff (.fvar (b₁ + eqC.2)) (.fvar (b + rEq.wire))
    let P0 := (termWidth m t₁ + termWidth m t₂ + termWidth m t₁ + termWidth m t₂ + 1) * 85000 + 85000
    let Γ1 := bvEqList (circuitBitVec b₁ c₁.wires) (circuitBitVec b r₁.wires) ++ Γa
    let d0 := (g0StarB_addBvEqFlex_congr eCEq eEq
      (fun _ h => List.mem_append_right _ (List.mem_append_right _ (hDa1 _ h)))
      (fun _ h => List.mem_append_right _ (List.mem_append_right _ (hDa2 _ h)))
      (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
      (Δ := Δa)).mono (polyCost_mono_consR _ _ _ Q)
    let d2 := g0StarB_compileTerm_sameEnv_congr t₂ env hA M hM eC₂ eR₂ _
      (fun _ h => List.mem_append_right _ (hDa1 _ h))
      (fun _ h => List.mem_append_right _ (hDa2 _ h)) d0
    let d2' : GStarBounded 0 Γ1 (Q :: Δa)
        (polyCost (P0 + 8 * termWidth m t₂ + (termCongrPoly t₂).eval M) Γ1 (Q :: Δa)) :=
      d2.mono (Nat.le_trans
        (Nat.add_le_add_right (polyCost_drop_bvEqList_same (bitVecAtom_circuitBitVec b₁ c₂.wires)
          (bitVecAtom_circuitBitVec b r₂.wires) Γ1 (Q :: Δa)) _)
        (polyCost_add_self Γ1 (Q :: Δa)))
    let d1 := g0StarB_compileTerm_sameEnv_congr t₁ env hA M hM eC₁ eR₁ _ hDa1 hDa2 d2'
    exact (d1.mono (Nat.le_trans
      (Nat.add_le_add_right (polyCost_drop_bvEqList_same (bitVecAtom_circuitBitVec b₁ c₁.wires)
        (bitVecAtom_circuitBitVec b r₁.wires) Γa (Q :: Δa)) _)
      (polyCost_add_self Γa (Q :: Δa)))).monoRank (Nat.zero_le 1)
  have hQSig : ∀ b₁ : Nat, IsSigmaQ 1 (qIff (.fvar (b₁ + eqC.2)) (.fvar (b + rEq.wire))) = true :=
    fun b₁ => isSigmaQ_of_isQFree 1 rfl
  have hQSz : ∀ b₁ : Nat, qSize (qIff (.fvar (b₁ + eqC.2)) (.fvar (b + rEq.wire))) ≤ 7 :=
    fun _ => Nat.le_refl 7
  have hPack : circuitPackBudget eqC.1 + eqC.1.size ≤ 2 * (atomDualPoly t₁ t₂).eval M :=
    circuitPack_plus_size_le eqC.1 (atomCircuitPoly t₁ t₂) M
      (Nat.le_trans hSpEq.2.1 (PolyBound.eval_mono _ hM))
      (Nat.le_trans hSpEq.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  have hLf : eqC.1.maxLeafSize ≤ 1 := Nat.le_trans hSpEq.2.2.2.2.1 (envMaxQSize_of_atom m env hA)
  -- Forward: `A :: Γ ⊢ w :: Δ` via `g1StarB_unpackSigmaL_auto`.
  let bF := freshBase eqC.1 Γ (.fvar (b + rEq.wire) :: Δ)
  let ΓF := .fvar (bF + eqC.2) :: (circuitDefList eqC.1 bF ++ Γ)
  let dFBody : GStarBounded 1 ΓF (.fvar (b + rEq.wire) :: Δ)
      (polyCost (pCon.eval M) ΓF (.fvar (b + rEq.wire) :: Δ)) :=
    (gStarB_cut_poly _ 7 (hQSig bF) (hQSz bF)
      (mkIff (fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h))
        (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ (hDef _ h))))
      (gStarB_exchangeL0 (.fvar (bF + eqC.2)) (qIff (.fvar (bF + eqC.2)) (.fvar (b + rEq.wire)))
        (gStarB_qIff_mp (r := 1)
          (Γ := qIff (.fvar (bF + eqC.2)) (.fvar (b + rEq.wire)) :: (circuitDefList eqC.1 bF ++ Γ))
          List.mem_cons_self))).mono
      (polyCost_mono (add_93_le_300 hConBound) _ _)
  let dFUnp := g1StarB_unpackSigmaL_auto eqC.1 eqC.2 Γ (.fvar (b + rEq.wire) :: Δ)
    (polyCost (pCon.eval M) ΓF (.fvar (b + rEq.wire) :: Δ)) hSpEq.1 hSpEq.2.2.1 dFBody
  let dFwd : GStarBounded 1 (translateBussFormPol true m env (.eq t₁ t₂) :: Γ)
      (.fvar (b + rEq.wire) :: Δ)
      (polyCost ((atomWireEquivPoly t₁ t₂).eval M)
        (translateBussFormPol true m env (.eq t₁ t₂) :: Γ) (.fvar (b + rEq.wire) :: Δ)) := by
    refine dFUnp.mono ?_
    have hP1 : polyCost (pCon.eval M) ΓF (.fvar (b + rEq.wire) :: Δ) ≤
        polyCost (pCon.eval M + 11 * eqC.1.size + 10)
          (translateBussFormPol true m env (.eq t₁ t₂) :: Γ) (.fvar (b + rEq.wire) :: Δ) := by
      have hC := qListSize_circuitDefList_ef eqC.1 bF hLf
      have hLen : ΓF.length + (.fvar (b + rEq.wire) :: Δ).length ≤
          (translateBussFormPol true m env (.eq t₁ t₂) :: Γ).length +
            (.fvar (b + rEq.wire) :: Δ).length + eqC.1.size := by
        simp only [ΓF, List.length_cons, List.length_append, hC.1]; omega
      have hSeq : seqSize ΓF (.fvar (b + rEq.wire) :: Δ) ≤
          seqSize (translateBussFormPol true m env (.eq t₁ t₂) :: Γ) (.fvar (b + rEq.wire) :: Δ) +
            11 * eqC.1.size + 2 := by
        simp only [ΓF, seqSize, qListSize, qListSize_append, qSize]; omega
      dsimp only [polyCost]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)) (by omega)
    have hP2 : polyCost (circuitPackBudget eqC.1) Γ (.fvar (b + rEq.wire) :: Δ) ≤
        polyCost (circuitPackBudget eqC.1)
          (translateBussFormPol true m env (.eq t₁ t₂) :: Γ) (.fvar (b + rEq.wire) :: Δ) :=
      polyCost_mono_consL _ _ _ _
    refine Nat.le_trans (Nat.add_le_add hP1 hP2) (Nat.le_trans (polyCost_add_self _ _) (polyCost_mono ?_ _ _))
    have ha1 := PolyBound.le_eval_add pCon ((PolyBound.const 30).mul (atomDualPoly t₁ t₂)) M
    have ha2 := PolyBound.le_eval_add (pCon.add ((PolyBound.const 30).mul (atomDualPoly t₁ t₂)))
      (PolyBound.const 200) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1; rw [PolyBound.eval_const] at ha2
    dsimp only [atomWireEquivPoly, pCon] at ha1 ha2 ⊢; omega
  -- Backward: `w :: Γ ⊢ A :: Δ` via `g1StarB_packSigmaR_auto`.
  let ΓB0 := QForm.fvar (b + rEq.wire) :: Γ
  let bB := freshBase eqC.1 ΓB0 Δ
  let ΓB := circuitDefList eqC.1 bB ++ ΓB0
  let dBBody : GStarBounded 1 ΓB (.fvar (bB + eqC.2) :: Δ)
      (polyCost (pCon.eval M) ΓB (.fvar (bB + eqC.2) :: Δ)) :=
    (gStarB_cut_poly _ 7 (hQSig bB) (hQSz bB)
      (mkIff (fun _ h => List.mem_append_left _ h)
        (fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ (hDef _ h))))
      (gStarB_absorbHeadL (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
        (gStarB_qIff_mpr (r := 1) (Γ := qIff (.fvar (bB + eqC.2)) (.fvar (b + rEq.wire)) :: ΓB)
          List.mem_cons_self))).mono
      (polyCost_mono (add_231_le_300 hConBound) _ _)
  let dBPack := g1StarB_packSigmaR_auto eqC.1 eqC.2 ΓB0 Δ
    (polyCost (pCon.eval M) ΓB (.fvar (bB + eqC.2) :: Δ)) hSpEq.1 hSpEq.2.2.1 dBBody
  let dBwd : GStarBounded 1 ΓB0 (translateBussFormPol true m env (.eq t₁ t₂) :: Δ)
      (polyCost ((atomWireEquivPoly t₁ t₂).eval M)
        ΓB0 (translateBussFormPol true m env (.eq t₁ t₂) :: Δ)) := by
    refine dBPack.mono ?_
    have hP1 : polyCost (pCon.eval M) ΓB (.fvar (bB + eqC.2) :: Δ) ≤
        polyCost (pCon.eval M + 11 * eqC.1.size + 10)
          ΓB0 (translateBussFormPol true m env (.eq t₁ t₂) :: Δ) := by
      have hC := qListSize_circuitDefList_ef eqC.1 bB hLf
      have hLen : ΓB.length + (.fvar (bB + eqC.2) :: Δ).length ≤
          ΓB0.length + (translateBussFormPol true m env (.eq t₁ t₂) :: Δ).length + eqC.1.size := by
        simp only [ΓB, List.length_cons, List.length_append, hC.1]; omega
      have hSeq : seqSize ΓB (.fvar (bB + eqC.2) :: Δ) ≤
          seqSize ΓB0 (translateBussFormPol true m env (.eq t₁ t₂) :: Δ) + 11 * eqC.1.size + 2 := by
        simp only [ΓB, seqSize, qListSize, qListSize_append, qSize]; omega
      dsimp only [polyCost]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)) (by omega)
    have hP2 : polyCost (circuitPackBudget eqC.1) ΓB0 Δ ≤
        polyCost (circuitPackBudget eqC.1) ΓB0 (translateBussFormPol true m env (.eq t₁ t₂) :: Δ) :=
      polyCost_mono_consR _ _ _ _
    refine Nat.le_trans (Nat.add_le_add hP1 hP2) (Nat.le_trans (polyCost_add_self _ _) (polyCost_mono ?_ _ _))
    have ha1 := PolyBound.le_eval_add pCon ((PolyBound.const 30).mul (atomDualPoly t₁ t₂)) M
    have ha2 := PolyBound.le_eval_add (pCon.add ((PolyBound.const 30).mul (atomDualPoly t₁ t₂)))
      (PolyBound.const 200) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1; rw [PolyBound.eval_const] at ha2
    dsimp only [atomWireEquivPoly, pCon] at ha1 ha2 ⊢; omega
  exact (dFwd, dBwd)

/-- Constructive `G_1^*` equivalence between `translateBussFormPol true m env (.le t₁ t₂)` and the
compiled wire of `compileSigma0bCircuit c m env (.le t₁ t₂)` inside `cTot`. -/
private def g1StarB_le_wire_equiv {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) {c cTot : QCircuit} {b : Nat} {Γ Δ : List QForm}
    (t₁ t₂ : PV1Term false ctx)
    (hExt : (compileSigma0bCircuit c m env (.le t₁ t₂)).circuit.Extends cTot)
    (hDef : ∀ ψ ∈ circuitDefList cTot b, ψ ∈ Γ) :
    let w := QForm.fvar (b + (compileSigma0bCircuit c m env (.le t₁ t₂)).wire)
    let A := translateBussFormPol true m env (.le t₁ t₂)
    GStarBounded 1 (A :: Γ) (w :: Δ) (polyCost ((atomWireEquivPoly t₁ t₂).eval M) (A :: Γ) (w :: Δ)) ×
    GStarBounded 1 (w :: Γ) (A :: Δ) (polyCost ((atomWireEquivPoly t₁ t₂).eval M) (w :: Γ) (A :: Δ)) := by
  let r₁ := compileTerm c m env t₁
  let r₂ := compileTerm r₁.circuit m env t₂
  let h12 := r₁.circuit.size_le_of_extends r₂.ext
  let rLe := addBvLeFlex r₂.circuit r₁.wires r₂.wires
    (fun j => Nat.lt_of_lt_of_le (r₁.lt j) h12) r₂.lt
  have eLe : rLe.circuit.Extends cTot := hExt
  have eR₂ : r₂.circuit.Extends cTot :=
    r₂.circuit.extends_trans (r₂.circuit.extends_of_logicExtends rLe.ext) eLe
  have eR₁ : r₁.circuit.Extends cTot := r₁.circuit.extends_trans r₂.ext eR₂
  let leC := compileLeCircuit m env t₁ t₂
  have hSpLe := compileLeCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  let c₁ := compileTerm QCircuit.empty m env t₁
  let c₂ := compileTerm c₁.circuit m env t₂
  let hC12 := c₁.circuit.size_le_of_extends c₂.ext
  have eCLe : (addBvLeFlex c₂.circuit c₁.wires c₂.wires
      (fun j => Nat.lt_of_lt_of_le (c₁.lt j) hC12) c₂.lt).circuit.Extends leC.1 := ⟨[], rfl⟩
  have eC₂ : c₂.circuit.Extends leC.1 :=
    c₂.circuit.extends_trans (c₂.circuit.extends_of_logicExtends
      (addBvLeFlex c₂.circuit c₁.wires c₂.wires
        (fun j => Nat.lt_of_lt_of_le (c₁.lt j) hC12) c₂.lt).ext) eCLe
  have eC₁ : c₁.circuit.Extends leC.1 := c₁.circuit.extends_trans c₂.ext eC₂
  let pCon := ((termCongrPoly t₁).add (termCongrPoly t₂)).add
    (((PolyBound.const 200000).mul ((termBitPoly t₁).add (termBitPoly t₂))).add
      (PolyBound.const 200000))
  have hConBound : (termWidth m t₁ + termWidth m t₂ + termWidth m t₁ + termWidth m t₂ + 1) * 32000 +
      32000 + 8 * termWidth m t₂ + (termCongrPoly t₂).eval M +
      8 * termWidth m t₁ + (termCongrPoly t₁).eval M + 300 ≤ pCon.eval M := by
    have hw1 := Nat.le_trans (termWidth_le_poly m t₁) ((termBitPoly t₁).eval_mono hM)
    have hw2 := Nat.le_trans (termWidth_le_poly m t₂) ((termBitPoly t₂).eval_mono hM)
    have h1 := PolyBound.le_eval_add (termCongrPoly t₁) (termCongrPoly t₂) M
    have h2 := PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M
    have h3 := PolyBound.le_eval_add
      ((PolyBound.const 200000).mul ((termBitPoly t₁).add (termBitPoly t₂))) (PolyBound.const 200000) M
    have h4 := PolyBound.le_eval_add ((termCongrPoly t₁).add (termCongrPoly t₂))
      (((PolyBound.const 200000).mul ((termBitPoly t₁).add (termBitPoly t₂))).add (PolyBound.const 200000)) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at h3
    exact atomWireEquiv_le_arith hw1 hw2 h1 h2 h3 h4
  have mkIff : ∀ {b₁ : Nat} {Γa Δa : List QForm},
      (∀ ψ ∈ circuitDefList leC.1 b₁, ψ ∈ Γa) → (∀ ψ ∈ circuitDefList cTot b, ψ ∈ Γa) →
      GStarBounded 1 Γa (qIff (.fvar (b₁ + leC.2)) (.fvar (b + rLe.wire)) :: Δa)
        (polyCost ((termWidth m t₁ + termWidth m t₂ + termWidth m t₁ + termWidth m t₂ + 1) * 32000 +
          32000 + 8 * termWidth m t₂ + (termCongrPoly t₂).eval M +
          8 * termWidth m t₁ + (termCongrPoly t₁).eval M)
          Γa (qIff (.fvar (b₁ + leC.2)) (.fvar (b + rLe.wire)) :: Δa)) := by
    intro b₁ Γa Δa hDa1 hDa2
    let Q := qIff (.fvar (b₁ + leC.2)) (.fvar (b + rLe.wire))
    let P0 := (termWidth m t₁ + termWidth m t₂ + termWidth m t₁ + termWidth m t₂ + 1) * 32000 + 32000
    let Γ1 := bvEqList (circuitBitVec b₁ c₁.wires) (circuitBitVec b r₁.wires) ++ Γa
    let d0 := (g0StarB_addBvLeFlex_congr eCLe eLe
      (fun _ h => List.mem_append_right _ (List.mem_append_right _ (hDa1 _ h)))
      (fun _ h => List.mem_append_right _ (List.mem_append_right _ (hDa2 _ h)))
      (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
      (Δ := Δa)).mono (polyCost_mono_consR _ _ _ Q)
    let d2 := g0StarB_compileTerm_sameEnv_congr t₂ env hA M hM eC₂ eR₂ _
      (fun _ h => List.mem_append_right _ (hDa1 _ h))
      (fun _ h => List.mem_append_right _ (hDa2 _ h)) d0
    let d2' : GStarBounded 0 Γ1 (Q :: Δa)
        (polyCost (P0 + 8 * termWidth m t₂ + (termCongrPoly t₂).eval M) Γ1 (Q :: Δa)) :=
      d2.mono (Nat.le_trans
        (Nat.add_le_add_right (polyCost_drop_bvEqList_same (bitVecAtom_circuitBitVec b₁ c₂.wires)
          (bitVecAtom_circuitBitVec b r₂.wires) Γ1 (Q :: Δa)) _)
        (polyCost_add_self Γ1 (Q :: Δa)))
    let d1 := g0StarB_compileTerm_sameEnv_congr t₁ env hA M hM eC₁ eR₁ _ hDa1 hDa2 d2'
    exact (d1.mono (Nat.le_trans
      (Nat.add_le_add_right (polyCost_drop_bvEqList_same (bitVecAtom_circuitBitVec b₁ c₁.wires)
        (bitVecAtom_circuitBitVec b r₁.wires) Γa (Q :: Δa)) _)
      (polyCost_add_self Γa (Q :: Δa)))).monoRank (Nat.zero_le 1)
  have hQSig : ∀ b₁ : Nat, IsSigmaQ 1 (qIff (.fvar (b₁ + leC.2)) (.fvar (b + rLe.wire))) = true :=
    fun _ => isSigmaQ_of_isQFree 1 rfl
  have hQSz : ∀ b₁ : Nat, qSize (qIff (.fvar (b₁ + leC.2)) (.fvar (b + rLe.wire))) ≤ 7 :=
    fun _ => Nat.le_refl 7
  have hPack : circuitPackBudget leC.1 + leC.1.size ≤ 2 * (atomDualPoly t₁ t₂).eval M :=
    circuitPack_plus_size_le leC.1 (atomCircuitPoly t₁ t₂) M
      (Nat.le_trans hSpLe.2.1 (PolyBound.eval_mono _ hM))
      (Nat.le_trans hSpLe.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  have hLf : leC.1.maxLeafSize ≤ 1 := Nat.le_trans hSpLe.2.2.2.2.1 (envMaxQSize_of_atom m env hA)
  let bF := freshBase leC.1 Γ (.fvar (b + rLe.wire) :: Δ)
  let ΓF := .fvar (bF + leC.2) :: (circuitDefList leC.1 bF ++ Γ)
  let dFBody : GStarBounded 1 ΓF (.fvar (b + rLe.wire) :: Δ)
      (polyCost (pCon.eval M) ΓF (.fvar (b + rLe.wire) :: Δ)) :=
    (gStarB_cut_poly _ 7 (hQSig bF) (hQSz bF)
      (mkIff (fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h))
        (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ (hDef _ h))))
      (gStarB_exchangeL0 (.fvar (bF + leC.2)) (qIff (.fvar (bF + leC.2)) (.fvar (b + rLe.wire)))
        (gStarB_qIff_mp (r := 1)
          (Γ := qIff (.fvar (bF + leC.2)) (.fvar (b + rLe.wire)) :: (circuitDefList leC.1 bF ++ Γ))
          List.mem_cons_self))).mono
      (polyCost_mono (add_93_le_300 hConBound) _ _)
  let dFUnp := g1StarB_unpackSigmaL_auto leC.1 leC.2 Γ (.fvar (b + rLe.wire) :: Δ)
    (polyCost (pCon.eval M) ΓF (.fvar (b + rLe.wire) :: Δ)) hSpLe.1 hSpLe.2.2.1 dFBody
  let dFwd : GStarBounded 1 (translateBussFormPol true m env (.le t₁ t₂) :: Γ)
      (.fvar (b + rLe.wire) :: Δ)
      (polyCost ((atomWireEquivPoly t₁ t₂).eval M)
        (translateBussFormPol true m env (.le t₁ t₂) :: Γ) (.fvar (b + rLe.wire) :: Δ)) := by
    refine dFUnp.mono ?_
    have hP1 : polyCost (pCon.eval M) ΓF (.fvar (b + rLe.wire) :: Δ) ≤
        polyCost (pCon.eval M + 11 * leC.1.size + 10)
          (translateBussFormPol true m env (.le t₁ t₂) :: Γ) (.fvar (b + rLe.wire) :: Δ) := by
      have hC := qListSize_circuitDefList_ef leC.1 bF hLf
      have hLen : ΓF.length + (.fvar (b + rLe.wire) :: Δ).length ≤
          (translateBussFormPol true m env (.le t₁ t₂) :: Γ).length +
            (.fvar (b + rLe.wire) :: Δ).length + leC.1.size := by
        simp only [ΓF, List.length_cons, List.length_append, hC.1]; omega
      have hSeq : seqSize ΓF (.fvar (b + rLe.wire) :: Δ) ≤
          seqSize (translateBussFormPol true m env (.le t₁ t₂) :: Γ) (.fvar (b + rLe.wire) :: Δ) +
            11 * leC.1.size + 2 := by
        simp only [ΓF, seqSize, qListSize, qListSize_append, qSize]; omega
      dsimp only [polyCost]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)) (by omega)
    have hP2 : polyCost (circuitPackBudget leC.1) Γ (.fvar (b + rLe.wire) :: Δ) ≤
        polyCost (circuitPackBudget leC.1)
          (translateBussFormPol true m env (.le t₁ t₂) :: Γ) (.fvar (b + rLe.wire) :: Δ) :=
      polyCost_mono_consL _ _ _ _
    refine Nat.le_trans (Nat.add_le_add hP1 hP2) (Nat.le_trans (polyCost_add_self _ _) (polyCost_mono ?_ _ _))
    have ha1 := PolyBound.le_eval_add pCon ((PolyBound.const 30).mul (atomDualPoly t₁ t₂)) M
    have ha2 := PolyBound.le_eval_add (pCon.add ((PolyBound.const 30).mul (atomDualPoly t₁ t₂)))
      (PolyBound.const 200) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1; rw [PolyBound.eval_const] at ha2
    dsimp only [atomWireEquivPoly, pCon] at ha1 ha2 ⊢; omega
  let ΓB0 := QForm.fvar (b + rLe.wire) :: Γ
  let bB := freshBase leC.1 ΓB0 Δ
  let ΓB := circuitDefList leC.1 bB ++ ΓB0
  let dBBody : GStarBounded 1 ΓB (.fvar (bB + leC.2) :: Δ)
      (polyCost (pCon.eval M) ΓB (.fvar (bB + leC.2) :: Δ)) :=
    (gStarB_cut_poly _ 7 (hQSig bB) (hQSz bB)
      (mkIff (fun _ h => List.mem_append_left _ h)
        (fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ (hDef _ h))))
      (gStarB_absorbHeadL (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
        (gStarB_qIff_mpr (r := 1) (Γ := qIff (.fvar (bB + leC.2)) (.fvar (b + rLe.wire)) :: ΓB)
          List.mem_cons_self))).mono
      (polyCost_mono (add_231_le_300 hConBound) _ _)
  let dBPack := g1StarB_packSigmaR_auto leC.1 leC.2 ΓB0 Δ
    (polyCost (pCon.eval M) ΓB (.fvar (bB + leC.2) :: Δ)) hSpLe.1 hSpLe.2.2.1 dBBody
  let dBwd : GStarBounded 1 ΓB0 (translateBussFormPol true m env (.le t₁ t₂) :: Δ)
      (polyCost ((atomWireEquivPoly t₁ t₂).eval M)
        ΓB0 (translateBussFormPol true m env (.le t₁ t₂) :: Δ)) := by
    refine dBPack.mono ?_
    have hP1 : polyCost (pCon.eval M) ΓB (.fvar (bB + leC.2) :: Δ) ≤
        polyCost (pCon.eval M + 11 * leC.1.size + 10)
          ΓB0 (translateBussFormPol true m env (.le t₁ t₂) :: Δ) := by
      have hC := qListSize_circuitDefList_ef leC.1 bB hLf
      have hLen : ΓB.length + (.fvar (bB + leC.2) :: Δ).length ≤
          ΓB0.length + (translateBussFormPol true m env (.le t₁ t₂) :: Δ).length + leC.1.size := by
        simp only [ΓB, List.length_cons, List.length_append, hC.1]; omega
      have hSeq : seqSize ΓB (.fvar (bB + leC.2) :: Δ) ≤
          seqSize ΓB0 (translateBussFormPol true m env (.le t₁ t₂) :: Δ) + 11 * leC.1.size + 2 := by
        simp only [ΓB, seqSize, qListSize, qListSize_append, qSize]; omega
      dsimp only [polyCost]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)) (by omega)
    have hP2 : polyCost (circuitPackBudget leC.1) ΓB0 Δ ≤
        polyCost (circuitPackBudget leC.1) ΓB0 (translateBussFormPol true m env (.le t₁ t₂) :: Δ) :=
      polyCost_mono_consR _ _ _ _
    refine Nat.le_trans (Nat.add_le_add hP1 hP2) (Nat.le_trans (polyCost_add_self _ _) (polyCost_mono ?_ _ _))
    have ha1 := PolyBound.le_eval_add pCon ((PolyBound.const 30).mul (atomDualPoly t₁ t₂)) M
    have ha2 := PolyBound.le_eval_add (pCon.add ((PolyBound.const 30).mul (atomDualPoly t₁ t₂)))
      (PolyBound.const 200) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1; rw [PolyBound.eval_const] at ha2
    dsimp only [atomWireEquivPoly, pCon] at ha1 ha2 ⊢; omega
  exact (dFwd, dBwd)

/-- Polynomial envelope for the `G_1^*` equivalence between `translateBussFormPol true m env φ`
and the output wire of `compileSigma0bCircuit c m env φ`. -/
def sigma0bEquivPoly : ∀ {ctx : Nat}, BussForm ctx → PolyBound
  | _, .bot | _, .top => PolyBound.const 120
  | _, .eq t₁ t₂ | _, .le t₁ t₂ => atomWireEquivPoly t₁ t₂
  | _, .neg φ =>
      (((sigma0bEquivPoly φ).add (polEquivPoly φ)).add (formSizePoly φ)).add (PolyBound.const 200)
  | _, .conj φ ψ | _, .disj φ ψ =>
      ((sigma0bEquivPoly φ).add (sigma0bEquivPoly ψ)).add (PolyBound.const 200)
  | _, .impl φ ψ =>
      ((((sigma0bEquivPoly φ).add (sigma0bEquivPoly ψ)).add (polEquivPoly φ)).add
        (formSizePoly φ)).add (PolyBound.const 400)
  | _, .exSharp t φ =>
      let pM := PolyBound.id.add (termBitPoly t)
      let pElem := ((atomWireEquivPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add
        (sigma0bEquivPoly φ)).add (PolyBound.const 200)
      (((PolyBound.id.add (PolyBound.const 1)).mul (pElem.add (PolyBound.const 160))).add
        (PolyBound.const 100)).comp pM
  | _, .allSharp t φ =>
      let pM := PolyBound.id.add (termBitPoly t)
      let pElem := ((((atomWireEquivPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add
        (sigma0bEquivPoly φ)).add
          (polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))).add
        (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))).add (PolyBound.const 400)
      (((PolyBound.id.add (PolyBound.const 1)).mul (pElem.add (PolyBound.const 160))).add
        (PolyBound.const 100)).comp pM
  | _, .exB _ _ | _, .allB _ _ => PolyBound.const 120

/-- Pure-`Nat` arithmetic helper for sharp-quantifier `sigma0bEquivPoly` composition bounds. -/
private theorem sigma0bEquiv_sharp_arith {W Pe M' a1 a2 a3 pC : Nat}
    (hW : W ≤ M') (h1 : (M' + 1) + (1 + 1) ≤ a1)
    (h2 : a1 * a2 + (100 + 1) ≤ a3) (hPe : Pe + (160 + 1) ≤ a2) (hComp : a3 ≤ pC) :
    (W + 1) * (Pe + 160) + 100 ≤ pC := by
  have hm : (W + 1) * (Pe + 160) ≤ a1 * a2 := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Polarity-flip wire bridge: given `⟦φ⟧^+ ↔ w`, derives `⟦φ⟧^- ↔ w` for any `Σ₀ᵇ` formula `φ`. -/
private def g1StarB_negPol_wire_equiv {ctx : Nat} {m : Fin ctx → Nat}
    (φ : BussForm ctx) (hφ : IsSigma0b φ = true)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M P : Nat} (hM : maxBitBound m ≤ M) {w : QForm} {Γ Δ : List QForm}
    (dF : GStarBounded 1 (translateBussFormPol true m env φ :: Γ) (w :: Δ)
      (polyCost P (translateBussFormPol true m env φ :: Γ) (w :: Δ)))
    (dB : GStarBounded 1 (w :: Γ) (translateBussFormPol true m env φ :: Δ)
      (polyCost P (w :: Γ) (translateBussFormPol true m env φ :: Δ))) :
    let Aneg := translateBussFormPol false m env φ
    let P' := P + (polEquivPoly φ).eval M + (formSizePoly φ).eval M + 20
    GStarBounded 1 (Aneg :: Γ) (w :: Δ) (polyCost P' (Aneg :: Γ) (w :: Δ)) ×
    GStarBounded 1 (w :: Γ) (Aneg :: Δ) (polyCost P' (w :: Γ) (Aneg :: Δ)) := by
  let Apos := translateBussFormPol true m env φ
  let Aneg := translateBussFormPol false m env φ
  let pPol := g1StarB_sigma0b_pol_equiv φ hφ env hA hM (Γ := Γ) (Δ := Δ)
  have hSig : IsSigmaQ 1 Apos = true :=
    isSigmaQ1_translateBussFormPol_of_sigma1b env hA (isSigma1b_of_isSigma0b hφ)
  have hSz : qSize Apos ≤ (formSizePoly φ).eval M :=
    qSize_translateBussFormPol_atom_le true env hA hM φ
  let d1 := gStarB_cutR_poly Apos w ((formSizePoly φ).eval M) hSig hSz pPol.2
    (gStarB_exchangeL0 Aneg Apos (gStarB_weakenL_poly Aneg dF))
  let d2 := gStarB_cutR_poly Apos Aneg ((formSizePoly φ).eval M) hSig hSz dB
    (gStarB_exchangeL0 w Apos (gStarB_weakenL_poly w pPol.1))
  exact (d1.mono (polyCost_mono (by omega) _ _), d2.mono (polyCost_mono (by omega) _ _))

/-- **Constructive `G_1^*` Equivalence Bridge (`g1StarB_sigma0b_circuit_equiv`):**
For every `Σ₀ᵇ` formula `φ` compiled into a circuit `r := compileSigma0bCircuit c m env φ`
extending to `cTot`, under `circuitDefList cTot b ⊆ Γ`, `G_1^*` proves BOTH
`translateBussFormPol true m env φ ⊢ fvar (b + r.wire)` and
`fvar (b + r.wire) ⊢ translateBussFormPol true m env φ` within `sigma0bEquivPoly φ`. -/
def g1StarB_sigma0b_circuit_equiv :
    ∀ {ctx : Nat} (φ : BussForm ctx), IsSigma0b φ = true →
      ∀ {m : Fin ctx → Nat} (env : ∀ i : Fin ctx, BitVecQ (m i)) (_hA : ∀ i, BitVecAtom (env i))
        {M : Nat} (_hM : maxBitBound m ≤ M) {c cTot : QCircuit} {b : Nat} {Γ Δ : List QForm},
        (compileSigma0bCircuit c m env φ).circuit.Extends cTot →
        (∀ ψ ∈ circuitDefList cTot b, ψ ∈ Γ) →
        let w := QForm.fvar (b + (compileSigma0bCircuit c m env φ).wire)
        let A := translateBussFormPol true m env φ
        GStarBounded 1 (A :: Γ) (w :: Δ)
          (polyCost ((sigma0bEquivPoly φ).eval M) (A :: Γ) (w :: Δ)) ×
        GStarBounded 1 (w :: Γ) (A :: Δ)
          (polyCost ((sigma0bEquivPoly φ).eval M) (w :: Γ) (A :: Δ))
  | _, .bot, _, _, _, _, _, _, _, _, _, _, _, hExt, hDef => by
      dsimp only [compileSigma0bCircuit, CWire.toExtCWire, translateBussFormPol, sigma0bEquivPoly]
      have hIff := mem_addConstFalse hExt hDef
      exact ((gStarB_botL_poly List.mem_cons_self).mono
          (polyCost_mono (by rw [PolyBound.eval_const]; omega) _ _),
        (gStarB_qIff_mp hIff).mono
          (polyCost_mono (by rw [PolyBound.eval_const]; omega) _ _))
  | _, .top, _, _, _, _, _, _, _, _, _, _, _, hExt, hDef => by
      dsimp only [compileSigma0bCircuit, CWire.toExtCWire, translateBussFormPol, sigma0bEquivPoly]
      have hIff := mem_addConstTrue hExt hDef
      exact ((gStarB_qIff_mpr hIff).mono
          (polyCost_mono (by rw [PolyBound.eval_const]; omega) _ _),
        (gStarB_topR_poly List.mem_cons_self).mono
          (polyCost_mono (by rw [PolyBound.eval_const]; omega) _ _))
  | _, .eq t₁ t₂, _, _, env, hA, _, hM, _, _, _, _, _, hExt, hDef =>
      g1StarB_eq_wire_equiv env hA hM t₁ t₂ hExt hDef
  | _, .le t₁ t₂, _, _, env, hA, _, hM, _, _, _, _, _, hExt, hDef =>
      g1StarB_le_wire_equiv env hA hM t₁ t₂ hExt hDef
  | _, .neg φ, hφ, m, env, hA, M, hM, c, cTot, b, Γ, Δ, hExt, hDef => by
      have hφ0 : IsSigma0b φ = true := hφ
      dsimp only [compileSigma0bCircuit, translateBussFormPol] at hExt ⊢
      let r := compileSigma0bCircuit c m env φ
      let rN := addNeg r.circuit r.wire r.lt
      have eR : r.circuit.Extends cTot :=
        r.circuit.extends_trans (r.circuit.extends_of_logicExtends rN.ext) hExt
      have hIff := mem_addNeg hExt hDef
      let pSub := g1StarB_sigma0b_circuit_equiv φ hφ0 env hA hM (Γ := Γ) (Δ := Δ) eR hDef
      let pNegPol := g1StarB_negPol_wire_equiv φ hφ0 env hA hM pSub.1 pSub.2
      let pGate := g1StarB_gate_neg_equiv (⟨rfl, rfl⟩) hIff pNegPol.1 pNegPol.2
      have hBnd : (sigma0bEquivPoly φ).eval M + (polEquivPoly φ).eval M +
          (formSizePoly φ).eval M + 20 + 120 ≤ (sigma0bEquivPoly (.neg φ)).eval M := by
        have h1 := PolyBound.le_eval_add (sigma0bEquivPoly φ) (polEquivPoly φ) M
        have h2 := PolyBound.le_eval_add ((sigma0bEquivPoly φ).add (polEquivPoly φ)) (formSizePoly φ) M
        have h3 := PolyBound.le_eval_add
          (((sigma0bEquivPoly φ).add (polEquivPoly φ)).add (formSizePoly φ)) (PolyBound.const 200) M
        rw [PolyBound.eval_const] at h3
        dsimp only [sigma0bEquivPoly]; omega
      exact (pGate.1.mono (polyCost_mono hBnd _ _), pGate.2.mono (polyCost_mono hBnd _ _))
  | _, .conj φ ψ, h, m, env, hA, M, hM, c, cTot, b, Γ, Δ, hExt, hDef => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [compileSigma0bCircuit, translateBussFormPol] at hExt ⊢
      let r₁ := compileSigma0bCircuit c m env φ
      let r₂ := compileSigma0bCircuit r₁.circuit m env ψ
      let rA := addAnd r₂.circuit r₁.wire r₂.wire
        (Nat.lt_of_lt_of_le r₁.lt (r₁.circuit.size_le_of_extends r₂.ext)) r₂.lt
      have e2 : r₂.circuit.Extends cTot :=
        r₂.circuit.extends_trans (r₂.circuit.extends_of_logicExtends rA.ext) hExt
      have e1 : r₁.circuit.Extends cTot := r₁.circuit.extends_trans r₂.ext e2
      have hIff := mem_addAnd hExt hDef
      let p1 := g1StarB_sigma0b_circuit_equiv φ h1 env hA hM (Γ := Γ) (Δ := Δ) e1 hDef
      let p2 := g1StarB_sigma0b_circuit_equiv ψ h2 env hA hM (Γ := Γ) (Δ := Δ) e2 hDef
      let pGate := g1StarB_gate_and_equiv (⟨rfl, rfl⟩) (⟨rfl, rfl⟩) hIff p1.1 p1.2 p2.1 p2.2
      have hBnd : (sigma0bEquivPoly φ).eval M + (sigma0bEquivPoly ψ).eval M + 140 ≤
          (sigma0bEquivPoly (.conj φ ψ)).eval M := by
        have ha1 := PolyBound.le_eval_add (sigma0bEquivPoly φ) (sigma0bEquivPoly ψ) M
        have ha2 := PolyBound.le_eval_add ((sigma0bEquivPoly φ).add (sigma0bEquivPoly ψ))
          (PolyBound.const 200) M
        rw [PolyBound.eval_const] at ha2; dsimp only [sigma0bEquivPoly]; omega
      exact (pGate.1.mono (polyCost_mono hBnd _ _), pGate.2.mono (polyCost_mono hBnd _ _))
  | _, .disj φ ψ, h, m, env, hA, M, hM, c, cTot, b, Γ, Δ, hExt, hDef => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [compileSigma0bCircuit, translateBussFormPol] at hExt ⊢
      let r₁ := compileSigma0bCircuit c m env φ
      let r₂ := compileSigma0bCircuit r₁.circuit m env ψ
      let rO := addOr r₂.circuit r₁.wire r₂.wire
        (Nat.lt_of_lt_of_le r₁.lt (r₁.circuit.size_le_of_extends r₂.ext)) r₂.lt
      have e2 : r₂.circuit.Extends cTot :=
        r₂.circuit.extends_trans (r₂.circuit.extends_of_logicExtends rO.ext) hExt
      have e1 : r₁.circuit.Extends cTot := r₁.circuit.extends_trans r₂.ext e2
      have hIff := mem_addOr hExt hDef
      let p1 := g1StarB_sigma0b_circuit_equiv φ h1 env hA hM (Γ := Γ) (Δ := Δ) e1 hDef
      let p2 := g1StarB_sigma0b_circuit_equiv ψ h2 env hA hM (Γ := Γ) (Δ := Δ) e2 hDef
      let pGate := g1StarB_gate_or_equiv (⟨rfl, rfl⟩) (⟨rfl, rfl⟩) hIff p1.1 p1.2 p2.1 p2.2
      have hBnd : (sigma0bEquivPoly φ).eval M + (sigma0bEquivPoly ψ).eval M + 140 ≤
          (sigma0bEquivPoly (.disj φ ψ)).eval M := by
        have ha1 := PolyBound.le_eval_add (sigma0bEquivPoly φ) (sigma0bEquivPoly ψ) M
        have ha2 := PolyBound.le_eval_add ((sigma0bEquivPoly φ).add (sigma0bEquivPoly ψ))
          (PolyBound.const 200) M
        rw [PolyBound.eval_const] at ha2; dsimp only [sigma0bEquivPoly]; omega
      exact (pGate.1.mono (polyCost_mono hBnd _ _), pGate.2.mono (polyCost_mono hBnd _ _))
  | _, .impl φ ψ, h, m, env, hA, M, hM, c, cTot, b, Γ, Δ, hExt, hDef => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [compileSigma0bCircuit, translateBussFormPol] at hExt ⊢
      let r₁ := compileSigma0bCircuit c m env φ
      let r₂ := compileSigma0bCircuit r₁.circuit m env ψ
      let rN := addNeg r₂.circuit r₁.wire
        (Nat.lt_of_lt_of_le r₁.lt (r₁.circuit.size_le_of_extends r₂.ext))
      let rO := addOr rN.circuit rN.wire r₂.wire rN.lt
        (Nat.lt_of_lt_of_le r₂.lt (r₂.circuit.size_le_of_extends (r₂.circuit.extends_of_logicExtends rN.ext)))
      have eN : rN.circuit.Extends cTot :=
        rN.circuit.extends_trans (rN.circuit.extends_of_logicExtends rO.ext) hExt
      have e2 : r₂.circuit.Extends cTot :=
        r₂.circuit.extends_trans (r₂.circuit.extends_of_logicExtends rN.ext) eN
      have e1 : r₁.circuit.Extends cTot := r₁.circuit.extends_trans r₂.ext e2
      have hIffN := mem_addNeg eN hDef
      have hIffO := mem_addOr hExt hDef
      let p1 := g1StarB_sigma0b_circuit_equiv φ h1 env hA hM (Γ := Γ) (Δ := Δ) e1 hDef
      let p2 := g1StarB_sigma0b_circuit_equiv ψ h2 env hA hM (Γ := Γ) (Δ := Δ) e2 hDef
      let p1Neg := g1StarB_negPol_wire_equiv φ h1 env hA hM p1.1 p1.2
      let pGate := g1StarB_gate_imp_equiv (⟨rfl, rfl⟩) (⟨rfl, rfl⟩) (⟨rfl, rfl⟩) hIffN hIffO
        p1Neg.1 p1Neg.2 p2.1 p2.2
      have hBnd : ((sigma0bEquivPoly φ).eval M + (polEquivPoly φ).eval M + (formSizePoly φ).eval M + 20) +
          (sigma0bEquivPoly ψ).eval M + 300 ≤ (sigma0bEquivPoly (.impl φ ψ)).eval M := by
        have ha1 := PolyBound.le_eval_add (sigma0bEquivPoly φ) (sigma0bEquivPoly ψ) M
        have ha2 := PolyBound.le_eval_add ((sigma0bEquivPoly φ).add (sigma0bEquivPoly ψ))
          (polEquivPoly φ) M
        have ha3 := PolyBound.le_eval_add
          (((sigma0bEquivPoly φ).add (sigma0bEquivPoly ψ)).add (polEquivPoly φ)) (formSizePoly φ) M
        have ha4 := PolyBound.le_eval_add
          ((((sigma0bEquivPoly φ).add (sigma0bEquivPoly ψ)).add (polEquivPoly φ)).add (formSizePoly φ))
          (PolyBound.const 400) M
        rw [PolyBound.eval_const] at ha4; dsimp only [sigma0bEquivPoly]; omega
      exact (pGate.1.mono (polyCost_mono hBnd _ _), pGate.2.mono (polyCost_mono hBnd _ _))
  | _, .exSharp t φ, hφ, m, env, hA, M, hM, c, cTot, b, Γ, Δ, hExt, hDef => by
      have hφ0 : IsSigma0b φ = true := hφ
      dsimp only [compileSigma0bCircuit, translateBussFormPol] at hExt ⊢
      let W := termWidth m t
      let Wy := bitLen W
      let pM := PolyBound.id.add (termBitPoly t)
      let M' := pM.eval M
      have hMM' : M ≤ M' := by
        have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) M
        rw [PolyBound.eval_id] at h1; dsimp only [M', pM]; omega
      have hW : W ≤ M' := by
        have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) M
        have ht := Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
        dsimp only [W, M', pM]; omega
      have hMY : maxBitBound (consBounds Wy m) ≤ M' :=
        Nat.le_trans (maxBitBound_consBounds_le Wy m)
          (Nat.max_le.mpr ⟨Nat.le_trans (bitLen_le_self W) hW, Nat.le_trans hM hMM'⟩)
      let pElem := ((atomWireEquivPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add
        (sigma0bEquivPoly φ)).add (PolyBound.const 200)
      let F : Nat → QForm := fun y =>
        let mY := consBounds Wy m
        let envY := consBitVec (bvConst Wy y) env
        .and (translateLePol true mY envY (.var 0) (bitLenTerm (t.rename Fin.succ)))
          (translateBussFormPol true mY envY φ)
      let pFold := g1StarB_compileFoldOr_equiv (Δ := Δ) 0 (W + 1) _ F (pElem.eval M') hExt hDef
        (fun y c' _ eC _ => by
          let mY := consBounds Wy m
          let envY := consBitVec (bvConst Wy y) env
          have hAY := bitVecAtom_consBitVec (bitVecAtom_bvConst Wy y) hA
          let rG := compileLeCWire c' mY envY (.var 0) (bitLenTerm (t.rename Fin.succ))
          let rB := compileSigma0bCircuit rG.circuit mY envY φ
          let rA := addAnd rB.circuit rG.wire rB.wire
            (Nat.lt_of_lt_of_le rG.lt (rG.circuit.size_le_of_extends rB.ext)) rB.lt
          have eA : rA.circuit.Extends cTot := eC
          have eB : rB.circuit.Extends cTot :=
            rB.circuit.extends_trans (rB.circuit.extends_of_logicExtends rA.ext) eA
          have eG : rG.circuit.Extends cTot := rG.circuit.extends_trans rB.ext eB
          have hIff := mem_addAnd eA hDef
          let pG := g1StarB_le_wire_equiv envY hAY hMY (.var 0) (bitLenTerm (t.rename Fin.succ))
            (Γ := Γ) (Δ := Δ) eG hDef
          let pB := g1StarB_sigma0b_circuit_equiv φ hφ0 envY hAY hMY (Γ := Γ) (Δ := Δ) eB hDef
          let pGate := g1StarB_gate_and_equiv (⟨rfl, rfl⟩) (⟨rfl, rfl⟩) hIff pG.1 pG.2 pB.1 pB.2
          have hBnd : (atomWireEquivPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).eval M' +
              (sigma0bEquivPoly φ).eval M' + 140 ≤ pElem.eval M' := by
            have ha1 := PolyBound.le_eval_add
              (atomWireEquivPoly (.var 0) (bitLenTerm (t.rename Fin.succ))) (sigma0bEquivPoly φ) M'
            have ha2 := PolyBound.le_eval_add
              ((atomWireEquivPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add (sigma0bEquivPoly φ))
              (PolyBound.const 200) M'
            rw [PolyBound.eval_const] at ha2; dsimp only [pElem]; omega
          exact (pGate.1.mono (polyCost_mono hBnd _ _), pGate.2.mono (polyCost_mono hBnd _ _)))
      have hRange : qDisj ((rangeFrom 0 (W + 1)).map F) = qDisj ((List.range (W + 1)).map F) := by
        rw [rangeFrom_zero_eq_range]
      have hBnd : (W + 1) * (pElem.eval M' + 160) + 100 ≤ (sigma0bEquivPoly (.exSharp t φ)).eval M := by
        have h1 := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) M'
        have h2 := PolyBound.le_eval_add
          ((PolyBound.id.add (PolyBound.const 1)).mul (pElem.add (PolyBound.const 160)))
          (PolyBound.const 100) M'
        have hPe := PolyBound.le_eval_add pElem (PolyBound.const 160) M'
        have hComp := PolyBound.le_eval_comp
          (((PolyBound.id.add (PolyBound.const 1)).mul (pElem.add (PolyBound.const 160))).add
            (PolyBound.const 100)) pM M
        rw [PolyBound.eval_id, PolyBound.eval_const] at h1
        rw [PolyBound.eval_mul, PolyBound.eval_const] at h2
        rw [PolyBound.eval_const] at hPe
        exact sigma0bEquiv_sharp_arith hW h1 h2 hPe hComp
      exact (((pFold.1.castHeadL' hRange).mono (by rw [hRange])).mono
          (polyCost_mono hBnd _ _),
        ((pFold.2.castHeadR' hRange).mono (by rw [hRange])).mono
          (polyCost_mono hBnd _ _))
  | ctx, .allSharp t φ, hφ, m, env, hA, M, hM, c, cTot, b, Γ, Δ, hExt, hDef => by
      have hφ0 : IsSigma0b φ = true := hφ
      dsimp only [compileSigma0bCircuit, translateBussFormPol] at hExt ⊢
      let W := termWidth m t
      let Wy := bitLen W
      let pM := PolyBound.id.add (termBitPoly t)
      let M' := pM.eval M
      have hMM' : M ≤ M' := by
        have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) M
        rw [PolyBound.eval_id] at h1; dsimp only [M', pM]; omega
      have hW : W ≤ M' := by
        have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) M
        have ht := Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
        dsimp only [W, M', pM]; omega
      have hMY : maxBitBound (consBounds Wy m) ≤ M' :=
        Nat.le_trans (maxBitBound_consBounds_le Wy m)
          (Nat.max_le.mpr ⟨Nat.le_trans (bitLen_le_self W) hW, Nat.le_trans hM hMM'⟩)
      let gForm : BussForm (ctx + 1) := .le (.var 0) (bitLenTerm (t.rename Fin.succ))
      let pElem := ((((atomWireEquivPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add
        (sigma0bEquivPoly φ)).add (polEquivPoly gForm)).add (formSizePoly gForm)).add (PolyBound.const 400)
      let F : Nat → QForm := fun y =>
        let mY := consBounds Wy m
        let envY := consBitVec (bvConst Wy y) env
        .imp (translateLePol false mY envY (.var 0) (bitLenTerm (t.rename Fin.succ)))
          (translateBussFormPol true mY envY φ)
      let pFold := g1StarB_compileFoldAnd_equiv (Δ := Δ) 0 (W + 1) _ F (pElem.eval M') hExt hDef
        (fun y c' _ eC _ => by
          let mY := consBounds Wy m
          let envY := consBitVec (bvConst Wy y) env
          have hAY := bitVecAtom_consBitVec (bitVecAtom_bvConst Wy y) hA
          let rG := compileLeCWire c' mY envY (.var 0) (bitLenTerm (t.rename Fin.succ))
          let rB := compileSigma0bCircuit rG.circuit mY envY φ
          let rN := addNeg rB.circuit rG.wire
            (Nat.lt_of_lt_of_le rG.lt (rG.circuit.size_le_of_extends rB.ext))
          let rO := addOr rN.circuit rN.wire rB.wire rN.lt
            (Nat.lt_of_lt_of_le rB.lt (rB.circuit.size_le_of_extends (rB.circuit.extends_of_logicExtends rN.ext)))
          have eO : rO.circuit.Extends cTot := eC
          have eN : rN.circuit.Extends cTot :=
            rN.circuit.extends_trans (rN.circuit.extends_of_logicExtends rO.ext) eO
          have eB : rB.circuit.Extends cTot :=
            rB.circuit.extends_trans (rB.circuit.extends_of_logicExtends rN.ext) eN
          have eG : rG.circuit.Extends cTot := rG.circuit.extends_trans rB.ext eB
          have hIffN := mem_addNeg eN hDef
          have hIffO := mem_addOr eO hDef
          let pG := g1StarB_le_wire_equiv envY hAY hMY (.var 0) (bitLenTerm (t.rename Fin.succ))
            (Γ := Γ) (Δ := Δ) eG hDef
          let pB := g1StarB_sigma0b_circuit_equiv φ hφ0 envY hAY hMY (Γ := Γ) (Δ := Δ) eB hDef
          let pGNeg := g1StarB_negPol_wire_equiv gForm rfl envY hAY hMY pG.1 pG.2
          let pGate := g1StarB_gate_imp_equiv (⟨rfl, rfl⟩) (⟨rfl, rfl⟩) (⟨rfl, rfl⟩) hIffN hIffO
            pGNeg.1 pGNeg.2 pB.1 pB.2
          have hBnd : ((atomWireEquivPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).eval M' +
              (polEquivPoly gForm).eval M' + (formSizePoly gForm).eval M' + 20) +
              (sigma0bEquivPoly φ).eval M' + 300 ≤ pElem.eval M' := by
            have ha1 := PolyBound.le_eval_add
              (atomWireEquivPoly (.var 0) (bitLenTerm (t.rename Fin.succ))) (sigma0bEquivPoly φ) M'
            have ha2 := PolyBound.le_eval_add
              ((atomWireEquivPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add (sigma0bEquivPoly φ))
              (polEquivPoly gForm) M'
            have ha3 := PolyBound.le_eval_add
              (((atomWireEquivPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add
                (sigma0bEquivPoly φ)).add (polEquivPoly gForm)) (formSizePoly gForm) M'
            have ha4 := PolyBound.le_eval_add
              ((((atomWireEquivPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add
                (sigma0bEquivPoly φ)).add (polEquivPoly gForm)).add (formSizePoly gForm))
              (PolyBound.const 400) M'
            rw [PolyBound.eval_const] at ha4; dsimp only [pElem]; omega
          exact (pGate.1.mono (polyCost_mono hBnd _ _), pGate.2.mono (polyCost_mono hBnd _ _)))
      have hRange : qConj ((rangeFrom 0 (W + 1)).map F) = qConj ((List.range (W + 1)).map F) := by
        rw [rangeFrom_zero_eq_range]
      have hBnd : (W + 1) * (pElem.eval M' + 160) + 100 ≤ (sigma0bEquivPoly (.allSharp t φ)).eval M := by
        have h1 := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) M'
        have h2 := PolyBound.le_eval_add
          ((PolyBound.id.add (PolyBound.const 1)).mul (pElem.add (PolyBound.const 160)))
          (PolyBound.const 100) M'
        have hPe := PolyBound.le_eval_add pElem (PolyBound.const 160) M'
        have hComp := PolyBound.le_eval_comp
          (((PolyBound.id.add (PolyBound.const 1)).mul (pElem.add (PolyBound.const 160))).add
            (PolyBound.const 100)) pM M
        rw [PolyBound.eval_id, PolyBound.eval_const] at h1
        rw [PolyBound.eval_mul, PolyBound.eval_const] at h2
        rw [PolyBound.eval_const] at hPe
        exact sigma0bEquiv_sharp_arith hW h1 h2 hPe hComp
      have hHeadEq : qConj ((List.range (W + 1)).map F) =
          qConj ((List.range (termWidth m t + 1)).map fun y =>
            (translateLePol (!true) (consBounds (bitLen (termWidth m t)) m)
              (consBitVec (bvConst (bitLen (termWidth m t)) y) env) (.var 0)
              (bitLenTerm (t.rename Fin.succ))).imp
              (translateBussFormPol true (consBounds (bitLen (termWidth m t)) m)
                (consBitVec (bvConst (bitLen (termWidth m t)) y) env) φ)) := rfl
      have hRange' : qConj ((rangeFrom 0 (W + 1)).map F) =
          qConj ((List.range (termWidth m t + 1)).map fun y =>
            (translateLePol (!true) (consBounds (bitLen (termWidth m t)) m)
              (consBitVec (bvConst (bitLen (termWidth m t)) y) env) (.var 0)
              (bitLenTerm (t.rename Fin.succ))).imp
              (translateBussFormPol true (consBounds (bitLen (termWidth m t)) m)
                (consBitVec (bvConst (bitLen (termWidth m t)) y) env) φ)) :=
        hRange.trans hHeadEq
      exact (((pFold.1.castHeadL' hRange').mono (by rw [hRange'])).mono
          (polyCost_mono hBnd _ _),
        ((pFold.2.castHeadR' hRange').mono (by rw [hRange'])).mono
          (polyCost_mono hBnd _ _))
  | _, .exB _ _, h, _, _, _, _, _, _, _, _, _, _, _, _ => Bool.noConfusion h
  | _, .allB _ _, h, _, _, _, _, _, _, _, _, _, _, _, _ => Bool.noConfusion h

/-- Zero-`kabstract` LHS list cast on `GStarBounded`. -/
private def GStarBounded.castLHS {r P : Nat} {Γ₁ Γ₂ Δ : List QForm} (h : Γ₁ = Γ₂)
    (d : GStarBounded r Γ₁ Δ (polyCost P Γ₁ Δ)) : GStarBounded r Γ₂ Δ (polyCost P Γ₂ Δ) := by
  cases h; exact d

/-- Iterated `weakenL` from empty antecedent `[]` to `E` in `G_r^*`. -/
private def gStarB_weakenL_nil {r : Nat} :
    ∀ (E : List QForm) {Δ : List QForm} {P : Nat},
      GStarBounded r [] Δ (polyCost P [] Δ) →
      GStarBounded r E Δ (polyCost (P + 2 * E.length) E Δ)
  | [], _, _, d => d.mono (polyCost_mono (by omega) _ _)
  | A :: rest, _, _, d =>
      (gStarB_weakenL_poly A (gStarB_weakenL_nil rest d)).mono
        (polyCost_mono (by simp only [List.length_cons]; omega) _ _)

/-- Polynomial `G_1^*` bridge: converts any tree-like `G_1^*` proof of `[] ⊢ [translateBussForm m φ]`
for a `Σ₀ᵇ` formula `φ` into a tree-like `G_1^*` proof of `[] ⊢ [translateBussFormQFree m φ]`. -/
def g1StarB_translateBussForm_to_qFree {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx)
    (hφ : IsSigma0b φ = true) {P : Nat}
    (d : GStarBounded 1 [] [translateBussForm m φ] (polyCost P [] [translateBussForm m φ])) :
    GStarBounded 1 [] [translateBussFormQFree m φ]
      (polyCost (P + (sigma0bEquivPoly φ).eval (maxBitBound m) +
        (formSizePoly φ).eval (maxBitBound m) +
        40 * (sigma0bCircPoly φ).eval (maxBitBound m) + 120)
        [] [translateBussFormQFree m φ]) := by
  let r := compileSigma0bCircuit QCircuit.empty m (stdVarEnv m) φ
  let base := totalBits m
  let E := circuitDefList r.circuit base
  have sp := compileSigma0bCircuit_spec (fun _ => false) QCircuit.empty m (stdVarEnv m)
    (bitVecQFree_stdVarEnv m) φ hφ
  have hSzC : r.circuit.size ≤ (sigma0bCircPoly φ).eval (maxBitBound m) := by
    have h0 : QCircuit.empty.size = 0 := rfl
    have h1 := sp.1; rw [h0, Nat.zero_add] at h1; exact h1
  let dW := gStarB_weakenL_nil E d
  let dEq := (g1StarB_sigma0b_circuit_equiv φ hφ (stdVarEnv m) (bitVecAtom_stdVarEnv m)
    (Nat.le_refl (maxBitBound m)) (c := QCircuit.empty) (cTot := r.circuit) (b := base)
    (Γ := E) (Δ := []) r.circuit.extends_refl (fun _ h => h)).1
  have hSig := isSigmaQ1_translateBussFormPol_of_sigma1b (stdVarEnv m) (bitVecAtom_stdVarEnv m)
    (isSigma1b_of_isSigma0b hφ)
  have hSzF := qSize_translateBussFormPol_atom_le true (stdVarEnv m) (bitVecAtom_stdVarEnv m)
    (Nat.le_refl (maxBitBound m)) φ
  let dCut := gStarB_cutR_poly (translateBussForm m φ) (.fvar (base + r.wire))
    ((formSizePoly φ).eval (maxBitBound m)) hSig hSzF dW dEq
  let dConj := gStarB_qConj_elim_append E [] (dCut.castLHS (List.append_nil E).symm)
  let dImp := gStarB_impR_poly2 (qConj E) (.fvar (base + r.wire)) dConj
  refine dImp.mono (polyCost_mono ?_ [] [translateBussFormQFree m φ])
  have hLenE : E.length = r.circuit.size := circuitDefListAux_length base r.circuit.gatesRev
  rw [hLenE]; omega

/-- Polynomial `qSize` bound for `translateBussFormQFree m φ`. -/
theorem qSize_translateBussFormQFree_le {ctx : Nat} (m : Fin ctx → Nat) (φ : BussForm ctx)
    (hφ : IsSigma0b φ = true) :
    qSize (translateBussFormQFree m φ) ≤ 12 * (sigma0bCircPoly φ).eval (maxBitBound m) + 4 := by
  let r := compileSigma0bCircuit QCircuit.empty m (stdVarEnv m) φ
  have sp := compileSigma0bCircuit_spec (fun _ => false) QCircuit.empty m (stdVarEnv m)
    (bitVecQFree_stdVarEnv m) φ hφ
  have hSzC : r.circuit.size ≤ (sigma0bCircPoly φ).eval (maxBitBound m) := by
    have h0 : QCircuit.empty.size = 0 := rfl
    have h1 := sp.1; rw [h0, Nat.zero_add] at h1; exact h1
  have hLfC : r.circuit.maxLeafSize ≤ 1 := by
    have h0 : QCircuit.empty.maxLeafSize = 1 := rfl
    have hm1 : Nat.max 1 1 = 1 := rfl
    have h1 := sp.2.2.2.1; rw [h0, envMaxQSize_stdVarEnv, hm1, hm1] at h1; exact h1
  have hC := qListSize_circuitDefList_ef r.circuit (totalBits m) hLfC
  have hC1 := hC.1; have hC2 := hC.2
  dsimp only [translateBussFormQFree]
  dsimp only [r] at hC1 hC2 hSzC
  simp only [qSize, qSize_qConj, hC1]
  omega

/-! ## Section 4: `S¹₂ → Extended Frege` Compilation Theorems -/

/-- Outer cubic `polyCost` wrapper over abstract input polynomials `pIn` and `pS`. -/
def s12QFreeOuter (pIn pS : PolyBound) : PolyBound :=
  let pL := pIn.add (PolyBound.const 21)
  let pSz := pS.add (pIn.add (PolyBound.const 20))
  (pIn.add (PolyBound.const 1)).mul ((pL.mul pL).mul pSz)

/-- Abstract `polyCost` bound for a single-formula RHS `[] ⊢ [A]` without unfolding concrete polynomials. -/
private theorem polyCost_single_le_s12QFreeOuter (A : QForm) (pIn pS : PolyBound) (M P : Nat)
    (hP : P ≤ pIn.eval M) (hS : qSize A ≤ pS.eval M) :
    polyCost P [] [A] ≤ (s12QFreeOuter pIn pS).eval M := by
  let pL := pIn.add (PolyBound.const 21)
  let pSz := pS.add (pIn.add (PolyBound.const 20))
  have h1 := PolyBound.le_eval_add pIn (PolyBound.const 1) M
  have h2 := PolyBound.le_eval_add pIn (PolyBound.const 21) M
  have h3 := PolyBound.le_eval_add pIn (PolyBound.const 20) M
  have h4 := PolyBound.le_eval_add pS (pIn.add (PolyBound.const 20)) M
  rw [PolyBound.eval_const] at h1 h2 h3
  have hLen : ([] : List QForm).length + [A].length + pIn.eval M + 20 ≤ pL.eval M := by
    simp only [List.length_nil, List.length_cons, pL]; omega
  have hSeq : seqSize [] [A] + pIn.eval M + 20 ≤ pSz.eval M := by
    simp only [seqSize, qListSize, pSz]; omega
  have hSq : (([] : List QForm).length + [A].length + pIn.eval M + 20) ^ 2 ≤
      (pL.mul pL).eval M := by
    rw [Nat.pow_two, PolyBound.eval_mul]; exact Nat.mul_le_mul hLen hLen
  refine Nat.le_trans (polyCost_mono hP [] [A]) ?_
  dsimp only [polyCost, s12QFreeOuter]
  rw [PolyBound.eval_mul, PolyBound.eval_mul]
  have hP1 : pIn.eval M ≤ (pIn.add (PolyBound.const 1)).eval M := by omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul hP1 hSq) hSeq
  simpa only [Nat.mul_assoc] using hm

/-- Pure polynomial envelope for `g1StarB_translateBussForm_to_qFree` applied to a `S12Deriv`. -/
def s12QFreePoly {ctx : Nat} (φ : BussForm ctx) (p : PolyBound) : PolyBound :=
  s12QFreeOuter
    ((((p.add (sigma0bEquivPoly φ)).add (formSizePoly φ)).add
      ((PolyBound.const 40).mul (sigma0bCircPoly φ))).add (PolyBound.const 120))
    (((PolyBound.const 12).mul (sigma0bCircPoly φ)).add (PolyBound.const 4))

/-- **Theorem 1 (Quantifier-Free `G_1^*` Form):**
Every `S¹₂` proof of a `Σ₀ᵇ` formula `φ` compiles to a uniform polynomial-size family of
tree-like `G_1^*` proofs of the quantifier-free Tseitin formula `translateBussFormQFree m φ`. -/
theorem s12_proof_compiles_to_poly_g1Star_qFree {ctx : Nat} {φ : BussForm ctx}
    (hφ : IsSigma0b φ = true) (π : S12Proof [] [φ]) :
    ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
      ∃ p : GStarProof 1 [] [translateBussFormQFree m φ],
        gStarSize p ≤ c * (maxBitBound m + 2) ^ k := by
  refine Nonempty.elim (s12Proof_to_nonempty_deriv π) fun d => ?_
  let pTot := s12QFreePoly φ (s12Poly d)
  refine ⟨pTot.coeff, pTot.deg, fun m => ?_⟩
  let M := maxBitBound m
  let dG : GStarBounded 1 [] [translateBussForm m φ]
      (polyCost ((s12Poly d).eval M) [] [translateBussForm m φ]) :=
    compileS12ToG1Star d (fun _ h => absurd h List.not_mem_nil)
      (allSigma1b_cons_iff.mpr ⟨isSigma1b_of_isSigma0b hφ, fun _ h => absurd h List.not_mem_nil⟩)
      (stdVarEnv m) (bitVecAtom_stdVarEnv m) (Nat.le_refl M)
  let dQF := g1StarB_translateBussForm_to_qFree m φ hφ dG
  refine ⟨dQF.proof, ?_⟩
  refine Nat.le_trans dQF.size_le (Nat.le_trans ?_ (polyBound_eval_le_pow_add2 pTot M))
  let pIn := ((((s12Poly d).add (sigma0bEquivPoly φ)).add (formSizePoly φ)).add
    ((PolyBound.const 40).mul (sigma0bCircPoly φ))).add (PolyBound.const 120)
  let pS := ((PolyBound.const 12).mul (sigma0bCircPoly φ)).add (PolyBound.const 4)
  have hIn : (s12Poly d).eval M + (sigma0bEquivPoly φ).eval M + (formSizePoly φ).eval M +
      40 * (sigma0bCircPoly φ).eval M + 120 ≤ pIn.eval M := by
    have h1 := PolyBound.le_eval_add (s12Poly d) (sigma0bEquivPoly φ) M
    have h2 := PolyBound.le_eval_add ((s12Poly d).add (sigma0bEquivPoly φ)) (formSizePoly φ) M
    have h3 := PolyBound.le_eval_add
      (((s12Poly d).add (sigma0bEquivPoly φ)).add (formSizePoly φ))
      ((PolyBound.const 40).mul (sigma0bCircPoly φ)) M
    have h4 := PolyBound.le_eval_add
      ((((s12Poly d).add (sigma0bEquivPoly φ)).add (formSizePoly φ)).add
        ((PolyBound.const 40).mul (sigma0bCircPoly φ))) (PolyBound.const 120) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at h3
    rw [PolyBound.eval_const] at h4
    dsimp only [pIn]; omega
  have hS : qSize (translateBussFormQFree m φ) ≤ pS.eval M := by
    have h1 := qSize_translateBussFormQFree_le m φ hφ
    have h2 := PolyBound.le_eval_add ((PolyBound.const 12).mul (sigma0bCircPoly φ))
      (PolyBound.const 4) M
    simp only [PolyBound.eval_mul, PolyBound.eval_const] at h2
    dsimp only [pS, M] at h2 ⊢; omega
  exact polyCost_single_le_s12QFreeOuter (translateBussFormQFree m φ) pIn pS M _ hIn hS

/-- **Theorem 1 (`S¹₂ → Extended Frege`, Krajíček & Pudlák 1990):**
Every classical `S¹₂` proof (`S12Proof [] [φ]`) of a sharply bounded (`Σ₀ᵇ`) formula `φ` compiles
via `G_1^*` and `QuantifiedFregeGEquiv.efOfG1Star` to a uniform polynomial-size family of Extended
Frege derivations of `qToFrege (qFreeVarCount m φ) (seqToForm [] [translateBussFormQFree m φ])`
of size `≤ c · (maxBitBound m + 2) ^ k`. -/
theorem s12_proof_compiles_to_poly_ef {ctx : Nat} {φ : BussForm ctx}
    (hφ : IsSigma0b φ = true) (π : S12Proof [] [φ]) :
    ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
      ∃ d : EFDeriv ([] : List (FregeFormula (qFreeVarCount m φ)))
          (qToFrege (qFreeVarCount m φ) (seqToForm [] [translateBussFormQFree m φ])),
        d.size ≤ c * (maxBitBound m + 2) ^ k := by
  obtain ⟨c0, k0, hG⟩ := s12_proof_compiles_to_poly_g1Star_qFree hφ π
  refine ⟨(33 * g1SchemaMax + 1) * c0, k0, fun m => ?_⟩
  obtain ⟨p, hp⟩ := hG m
  let d := efOfG1Star (qFreeVarCount m φ) rfl (allSigOrPi_zero_translateBussFormQFree m φ hφ) p
  refine ⟨d, ?_⟩
  have hSim := ef_p_simulates_g1Star (qFreeVarCount m φ) rfl
    (allSigOrPi_zero_translateBussFormQFree m φ hφ) p
  exact Nat.le_trans hSim (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hp)

/-- Every intuitionistic `IS¹₂` proof of a `Σ₀ᵇ` formula compiles to polynomial-size `EF` proofs. -/
theorem is12_proof_compiles_to_poly_ef {ctx : Nat} {φ : BussForm ctx}
    (hφ : IsSigma0b φ = true) (π : IS12Proof [] φ) :
    ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
      ∃ d : EFDeriv ([] : List (FregeFormula (qFreeVarCount m φ)))
          (qToFrege (qFreeVarCount m φ) (seqToForm [] [translateBussFormQFree m φ])),
        d.size ≤ c * (maxBitBound m + 2) ^ k :=
  s12_proof_compiles_to_poly_ef hφ (is12_to_s12 π)

/-- Every unrestricted `FullS12Proof [] [φ]` of a `Σ₀ᵇ` formula compiles to polynomial-size `EF` proofs. -/
theorem fullS12_proof_compiles_to_poly_ef {ctx : Nat} {φ : BussForm ctx}
    (hφ : IsSigma0b φ = true) (π : FullS12Proof [] [φ]) :
    ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
      ∃ d : EFDeriv ([] : List (FregeFormula (qFreeVarCount m φ)))
          (qToFrege (qFreeVarCount m φ) (seqToForm [] [translateBussFormQFree m φ])),
        d.size ≤ c * (maxBitBound m + 2) ^ k :=
  s12_proof_compiles_to_poly_ef hφ
    (fullS12_free_cut_elimination (fun _ h => nomatch h)
      (allSigma1b_cons_iff.mpr ⟨isSigma1b_of_isSigma0b hφ, fun _ h => nomatch h⟩) π)

/-- Every unrestricted intuitionistic `FullIS12Proof [] φ` of a `Σ₀ᵇ` formula compiles to
polynomial-size `EF` proofs. -/
theorem fullIS12_proof_compiles_to_poly_ef {ctx : Nat} {φ : BussForm ctx}
    (hφ : IsSigma0b φ = true) (π : FullIS12Proof [] φ) :
    ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
      ∃ d : EFDeriv ([] : List (FregeFormula (qFreeVarCount m φ)))
          (qToFrege (qFreeVarCount m φ) (seqToForm [] [translateBussFormQFree m φ])),
        d.size ≤ c * (maxBitBound m + 2) ^ k :=
  is12_proof_compiles_to_poly_ef hφ
    (fullIS12_free_cut_elimination (fun _ h => nomatch h) (isSigma1b_of_isSigma0b hφ) π)

/-- Every unrestricted first-order `FOS12Proof BussBasicAx [] [ofBussForm φ]` of a `Σ₀ᵇ` formula
compiles via first-order free-cut elimination to polynomial-size `EF` proofs. -/
theorem foS12_proof_compiles_to_poly_ef {ctx : Nat} {φ : BussForm ctx}
    (hφ : IsSigma0b φ = true) (π : FOS12Proof BussBasicAx [] [ofBussForm φ]) :
    ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
      ∃ d : EFDeriv ([] : List (FregeFormula (qFreeVarCount m φ)))
          (qToFrege (qFreeVarCount m φ) (seqToForm [] [translateBussFormQFree m φ])),
        d.size ≤ c * (maxBitBound m + 2) ^ k :=
  s12_proof_compiles_to_poly_ef hφ
    (foS12_free_cut_elimination_to_s12 (fun _ h => nomatch h)
      (allSigma1b_cons_iff.mpr ⟨isSigma1b_of_isSigma0b hφ, fun _ h => nomatch h⟩) π)

/-- Every formula in a `BussForm` list is sharply bounded (`Σ₀ᵇ`). -/
def AllSigma0b {ctx : Nat} (Γ : List (BussForm ctx)) : Prop :=
  ∀ φ ∈ Γ, IsSigma0b φ = true

/-- Right-nested conjunction of a `BussForm` list (`[] ↦ ⊤`). -/
def bussConj {ctx : Nat} : List (BussForm ctx) → BussForm ctx
  | [] => .top
  | φ :: rest => .conj φ (bussConj rest)

/-- Right-nested disjunction of a `BussForm` list (`[] ↦ ⊥`). -/
def bussDisj {ctx : Nat} : List (BussForm ctx) → BussForm ctx
  | [] => .bot
  | φ :: rest => .disj φ (bussDisj rest)

/-- Single-formula implication encoding `⋀ Γ → ⋁ Δ` of a `BussForm` sequent `Γ ⊢ Δ`. -/
def bussSeqForm {ctx : Nat} (Γ Δ : List (BussForm ctx)) : BussForm ctx :=
  .impl (bussConj Γ) (bussDisj Δ)

/-- `bussConj Γ` is `Σ₀ᵇ` whenever `AllSigma0b Γ`. -/
theorem isSigma0b_bussConj {ctx : Nat} : ∀ {Γ : List (BussForm ctx)},
    AllSigma0b Γ → IsSigma0b (bussConj Γ) = true
  | [], _ => rfl
  | φ :: _, h =>
      Bool.and_eq_true_iff.mpr
        ⟨h φ List.mem_cons_self, isSigma0b_bussConj (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))⟩

/-- `bussDisj Δ` is `Σ₀ᵇ` whenever `AllSigma0b Δ`. -/
theorem isSigma0b_bussDisj {ctx : Nat} : ∀ {Δ : List (BussForm ctx)},
    AllSigma0b Δ → IsSigma0b (bussDisj Δ) = true
  | [], _ => rfl
  | φ :: _, h =>
      Bool.and_eq_true_iff.mpr
        ⟨h φ List.mem_cons_self, isSigma0b_bussDisj (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))⟩

/-- `bussSeqForm Γ Δ` is `Σ₀ᵇ` whenever `AllSigma0b Γ` and `AllSigma0b Δ`. -/
theorem isSigma0b_bussSeqForm {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΓ : AllSigma0b Γ) (hΔ : AllSigma0b Δ) : IsSigma0b (bussSeqForm Γ Δ) = true :=
  Bool.and_eq_true_iff.mpr ⟨isSigma0b_bussConj hΓ, isSigma0b_bussDisj hΔ⟩

/-- Standard satisfaction of `bussSeqForm Γ Δ` is equivalent to sequent validity. -/
theorem sat_bussSeqForm_iff {ctx : Nat} (ρ : Fin ctx → Nat) (Γ Δ : List (BussForm ctx)) :
    Sat ρ (bussSeqForm Γ Δ) ↔ ((∀ γ ∈ Γ, Sat ρ γ) → ∃ δ ∈ Δ, Sat ρ δ) := by
  have hC : ∀ fs : List (BussForm ctx), Sat ρ (bussConj fs) ↔ ∀ γ ∈ fs, Sat ρ γ := by
    intro fs
    induction fs with
    | nil => exact ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => trivial⟩
    | cons f rest ih =>
        simp only [bussConj, Sat, ih, List.mem_cons, forall_eq_or_imp]
  have hD : ∀ fs : List (BussForm ctx), Sat ρ (bussDisj fs) ↔ ∃ δ ∈ fs, Sat ρ δ := by
    intro fs
    induction fs with
    | nil => exact ⟨False.elim, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
    | cons f rest ih =>
        simp only [bussDisj, Sat, ih, List.mem_cons, exists_eq_or_imp]
  simp only [bussSeqForm, Sat, hC, hD]

/-- Pack any `S12Proof Γ Δ` into `S12Proof [] [bussSeqForm Γ Δ]` when `AllSigma0b Γ` and
`AllSigma0b Δ`. -/
theorem s12Proof_to_bussSeqForm {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΓ : AllSigma0b Γ) (hΔ : AllSigma0b Δ) (π : S12Proof Γ Δ) :
    S12Proof [] [bussSeqForm Γ Δ] := by
  have hPackR : ∀ (Γ₀ Δ₀ Δe : List (BussForm ctx)),
      AllSigma0b Δ₀ → AllSigma0b Δe →
      S12Proof Γ₀ (Δ₀ ++ Δe) → S12Proof Γ₀ (bussDisj Δ₀ :: Δe) := by
    intro Γ₀ Δ₀
    induction Δ₀ with
    | nil =>
        intro Δe _ hDe d
        exact .weaken (fun _ h => h) (fun ψ hψ => List.mem_cons_of_mem _ hψ)
          (fun ψ hψ => isSigma1b_of_isSigma0b (hDe ψ hψ)) d
    | cons δ rest ih =>
        intro Δe hD hDe d
        have hδ : IsSigma0b δ = true := hD δ List.mem_cons_self
        have hRest : AllSigma0b rest := fun ψ hψ => hD ψ (List.mem_cons_of_mem _ hψ)
        have hDe' : AllSigma0b (δ :: Δe) := fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | h'
          · exact hδ
          · exact hDe ψ h'
        have hAll1 : AllSigma1b (δ :: rest ++ Δe) := fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | h'
          · exact isSigma1b_of_isSigma0b hδ
          · rcases List.mem_append.mp h' with h1 | h2
            · exact isSigma1b_of_isSigma0b (hRest ψ h1)
            · exact isSigma1b_of_isSigma0b (hDe ψ h2)
        have d1 : S12Proof Γ₀ (rest ++ (δ :: Δe)) :=
          .weaken (fun _ h => h) (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | h'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp h' with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)) hAll1 d
        have d2 : S12Proof Γ₀ (bussDisj rest :: δ :: Δe) := ih (δ :: Δe) hRest hDe' d1
        have hAll2 : AllSigma1b (bussDisj rest :: δ :: Δe) := fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | h'
          · exact isSigma1b_of_isSigma0b (isSigma0b_bussDisj hRest)
          · exact isSigma1b_of_isSigma0b (hDe' ψ h')
        have d3 : S12Proof Γ₀ (δ :: bussDisj rest :: Δe) :=
          .weaken (fun _ h => h) (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | h'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp h' with rfl | h''
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'')) hAll2 d2
        exact .disjR d3
  have hPackL : ∀ (Γ₀ Γe Δ₀ : List (BussForm ctx)),
      AllSigma0b Δ₀ →
      S12Proof (Γ₀ ++ Γe) Δ₀ → S12Proof (bussConj Γ₀ :: Γe) Δ₀ := by
    intro Γ₀
    induction Γ₀ with
    | nil =>
        intro Γe Δ₀ hD0 d
        exact .weaken (fun ψ hψ => List.mem_cons_of_mem _ hψ) (fun _ h => h)
          (fun ψ hψ => isSigma1b_of_isSigma0b (hD0 ψ hψ)) d
    | cons γ rest ih =>
        intro Γe Δ₀ hD0 d
        have d1 : S12Proof (rest ++ (γ :: Γe)) Δ₀ :=
          .weaken (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | h'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp h' with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
            (fun _ h => h) (fun ψ hψ => isSigma1b_of_isSigma0b (hD0 ψ hψ)) d
        have d2 : S12Proof (bussConj rest :: γ :: Γe) Δ₀ := ih (γ :: Γe) Δ₀ hD0 d1
        have d3 : S12Proof (γ :: bussConj rest :: Γe) Δ₀ :=
          .weaken (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | h'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp h' with rfl | h''
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h''))
            (fun _ h => h) (fun ψ hψ => isSigma1b_of_isSigma0b (hD0 ψ hψ)) d2
        exact .conjL d3
  have h1 : S12Proof Γ [bussDisj Δ] :=
    hPackR Γ Δ [] hΔ (fun _ h => nomatch h) (by simpa only [List.append_nil] using π)
  have h2 : S12Proof [bussConj Γ] [bussDisj Δ] :=
    hPackL Γ [] [bussDisj Δ]
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact isSigma0b_bussDisj hΔ)
      (by simpa only [List.append_nil] using h1)
  exact .implR (isSigma0b_bussConj hΓ) h2

/-- Multi-formula `Σ₀ᵇ` sequent compilation `S¹₂ → Extended Frege`: every `S12Proof Γ Δ` over
sharply bounded formulas compiles to polynomial-size `EF` proofs of `bussSeqForm Γ Δ`. -/
theorem s12_seq_proof_compiles_to_poly_ef {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΓ : AllSigma0b Γ) (hΔ : AllSigma0b Δ) (π : S12Proof Γ Δ) :
    ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
      ∃ d : EFDeriv ([] : List (FregeFormula (qFreeVarCount m (bussSeqForm Γ Δ))))
          (qToFrege (qFreeVarCount m (bussSeqForm Γ Δ))
            (seqToForm [] [translateBussFormQFree m (bussSeqForm Γ Δ)])),
        d.size ≤ c * (maxBitBound m + 2) ^ k :=
  s12_proof_compiles_to_poly_ef (isSigma0b_bussSeqForm hΓ hΔ) (s12Proof_to_bussSeqForm hΓ hΔ π)

end PNP.S12ToG1Star
