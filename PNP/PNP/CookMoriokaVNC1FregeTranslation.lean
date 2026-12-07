/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CookMoriokaTreeRecVNC1Core
import PNP.VNC1ToFregeTranslation
import PNP.VNC1FregeReflectionTheorem
import PNP.VTC0AndVNC1FregeReflection
import PNP.QuantifiedFregeG0AndG1Star
import PNP.QuantifiedFregeGEquiv

/-!
# Cook–Morioka (2005) Propositional Translation: `VNC¹ → Frege` / `G_0` & Converse Reflection Bridge

This module formalizes the propositional translation and bounded-arithmetic / proof-complexity
correspondence between Cook and Morioka's second-order theory `VNC¹` (`V⁰ + TreeRec` and
`V⁰ + BFV`) and propositional `Frege` / `NC¹`-Frege / `G_0` (`PK`) from Stephen Cook and
Tsuyoshi Morioka, *Quantified Propositional Calculus and a Second-Order Theory for `NC¹`*
(*Arch. Math. Logic* **44**(6):711–749, 2005) and Cook–Nguyen (2010, Chapters IX–X).

## Main Components

1. **`O(log n)`-Depth Propositional Translation `‖φ‖_n` & Explicit Tree Formula (`Section 1`):**
   - Defines `propTranslate n φ` (`‖φ‖_n`) translating bounded `Σ^B_0` formulas into `BForm`s
     of depth `O(log n)` and size `poly(n)` with exact semantic agreement (`propTranslate_eval`,
     `propTranslate_depth_le`, `propTranslate_size_le`).
   - Defines the explicit `O(log a)`-depth balanced binary-tree propositional formula
     `treeEvalFormula a leafF g0F g1F g2F i` (and `treeRecSpecFormula spec ρ E i`) directly
     witnessing `TreeRec` evaluations in logarithmic depth and polynomial size
     (`treeEvalFormula_eval`, `treeEvalFormula_depth_le`, `treeEvalFormula_size_le`,
     `treeRecSpecFormula_eval`).
2. **Constructive `DAGFrege → G_0` (`GDAGProof 0`) Compiler (`Section 2`):**
   - Translates binary propositional formulas `bformToQForm : BForm → QForm` preserving size,
     semantics, and quantifier-freeness (`bformToQForm_isQFree`, `bformToQForm_qSize`,
     `bformToQForm_eval`).
   - Compiles every `FregeAxiom` into a constant-step `G_0^*` derivation (`gStar0OfFregeAxiom`)
     and every `DAGFregeProof φ` into a `GDAGProof 0 [] [bformToQForm φ]` (`g0OfDAGFrege`) with
     explicit polynomial size bound `gDagSize ≤ 64 * π.dagSize ^ 2` (`g0OfDAGFrege_size_le`) and
     linear step bound `gDagStepCount ≤ 24 * π.steps.length` (`g0OfDAGFrege_steps_le`).
3. **Cook–Morioka Propositional Translation Theorems (`Section 3`):**
   - **`vnc1_translates_to_poly_frege`** and **`vnc1TreeRec_translates_to_poly_frege`**:
     every `VNC1Proof` and Cook–Morioka `VNC1TreeRecProof` of `[] ⇒ Δ.map .s0` (or general
     `Γ ⇒ Δ.map .s0`) translates constructively into polynomial-size, `O(log n)`-depth
     `DAGFregeProof` and `TreeFregeProof` families AND polynomial-size `G_0` (`GDAGProof 0`)
     derivations.
   - **`vnc1_sentence_translates_to_poly_frege`** and
     **`vnc1TreeRec_sentence_translates_to_poly_frege`**: sentence-level translation for
     `VNC¹ ⊢ ∀ X, φ(X)` directly targeting `propTranslate n φ` and `bformToQForm (propTranslate n φ)`.
   - **`g0_superpoly_lb_implies_vnc1_unprovable`**: superpolynomial lower bounds for `G_0` imply
     `VNC¹` (`VNC1Proof` and `VNC1TreeRecProof`) unprovability.
4. **Converse Reflection & `VNC¹ ↔ Frege / G_0` Correspondence (`Section 4`):**
   - **`cook_morioka_vnc1_frege_correspondence`**: bundles forward translation into `NC¹`-Frege,
     `DAGFrege`, `TreeFrege`, and `G_0`; converse reflection `VNC¹ ⊢ RFN(NC¹-Frege / Frege)` and
     soundness deduced via `VNC¹`; `NC¹`-Frege self-reflection; and `G_0 ≡_p Frege ≡_p TreeFrege
     ≡_p NC¹-Frege`.
-/

namespace PNP.CookMoriokaVNC1

open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.SecondOrderBoundedArith
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.VNC1ToFregeTranslation
open PNP.VNC1FregeReflection
open PNP.VTC0AndVNC1FregeReflection
open PNP.QuantifiedFregeG
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates)

private abbrev CMWord := PNP.OracleCircuit.Word

attribute [local irreducible] cDAGRule

/-! ## Section 1: `O(log n)`-Depth Translation `‖φ‖_n` & Balanced Tree Formula `treeEvalFormula` -/

/-- Standard propositional translation `‖φ‖_n` of a bounded `Σ^B_0` formula `φ` on input size `n`,
instantiating numeric variables at `0` and string variables via `stdBFormEnv n`. -/
def propTranslate (n : Nat) (φ : SigmaB0Form) : BForm :=
  bformTranslate (fun _ => 0) (stdBFormEnv n) φ

/-- Semantic faithfulness of `propTranslate n φ`: evaluating `‖φ‖_n` under any Boolean assignment
`α` agrees with `satSigmaB0 (fun _ => 0) (fun U => (stdBFormEnv n U).map (·.bEval α)) φ`. -/
theorem propTranslate_eval (n : Nat) (φ : SigmaB0Form) (α : Nat → Bool) :
    (propTranslate n φ).bEval α =
      satSigmaB0 (fun _ => 0) (fun U => (stdBFormEnv n U).map fun f => f.bEval α) φ :=
  bEval_bformTranslate_eq_satSigmaB0 α (stdBFormEnv n) φ (fun _ => 0)

/-- Logarithmic depth bound on `propTranslate n φ`: `O(log(n + 2))` uniformly in `n`. -/
theorem propTranslate_depth_le (φ : SigmaB0Form) (n : Nat) :
    (propTranslate n φ).bDepth ≤ φ.bformLogCoeff * (Nat.log2 (n + 2) + 1) + φ.bformDepthConst := by
  have h := bDepth_bformTranslate_le φ (n + 2) 0 1 (by omega) (fun _ => 0) (stdBFormEnv n)
    (fun _ => Nat.zero_le _) (stdBFormEnv_bounded n)
  simpa only [propTranslate, Nat.zero_add] using h

/-- Polynomial size bound on `propTranslate n φ`: `(n + 2) ^ φ.bformSizeExp` uniformly in `n`. -/
theorem propTranslate_size_le (φ : SigmaB0Form) (n : Nat) :
    (propTranslate n φ).bSize ≤ (n + 2) ^ φ.bformSizeExp := by
  have h := bSize_bformTranslate_le φ (n + 2) 0 1 (by omega) (Nat.le_refl 1) (fun _ => 0)
    (stdBFormEnv n) (fun _ => Nat.zero_le _) (stdBFormEnv_bounded n)
  simpa only [propTranslate, Nat.mul_one] using h

/-- Derived XOR formula on `BForm`: `(a ∧ ¬b) ∨ (¬a ∧ b)`. -/
def bformXor (a b : BForm) : BForm :=
  .or (.and a (.neg b)) (.and (.neg a) b)

/-- Semantic evaluation of `bformXor`. -/
theorem bEval_bformXor (α : Nat → Bool) (a b : BForm) :
    (bformXor a b).bEval α = xor (a.bEval α) (b.bEval α) := by
  dsimp only [bformXor, BForm.bEval]
  cases a.bEval α <;> cases b.bEval α <;> rfl

/-- Depth bound of `bformXor`. -/
theorem bDepth_bformXor_le (a b : BForm) :
    (bformXor a b).bDepth ≤ max a.bDepth b.bDepth + 3 := by
  dsimp only [bformXor, BForm.bDepth]; omega

/-- Size of `bformXor`. -/
theorem bSize_bformXor (a b : BForm) :
    (bformXor a b).bSize = 2 * a.bSize + 2 * b.bSize + 5 := by
  dsimp only [bformXor, BForm.bSize]; omega

/-- Propositional 3-bit tree gate selector matching `bfvGateEval g0 g1 g2 l r false false false
false false`: selects `AND` (`000`), `OR` (`001`), `NOT l` (`010`), `XOR` (`011`), `XOR` (`100`),
`false` (`101`), `l` (`110`), or `false` (`111`) using a fixed `iteForm` tree. -/
def bformTreeGate (g0 g1 g2 l r : BForm) : BForm :=
  let hi := iteForm g1 (iteForm g0 .bot l) (iteForm g0 .bot (bformXor l r))
  let lo := iteForm g1 (iteForm g0 (bformXor l r) (.neg l)) (iteForm g0 (.or l r) (.and l r))
  iteForm g2 hi lo

/-- Exact semantic agreement of `bformTreeGate` with `bfvGateEval` on zero-padded 1-bit trees. -/
theorem bEval_bformTreeGate (α : Nat → Bool) (g0 g1 g2 l r : BForm) :
    (bformTreeGate g0 g1 g2 l r).bEval α =
      bfvGateEval (g0.bEval α) (g1.bEval α) (g2.bEval α) (l.bEval α) (r.bEval α)
        false false false false false := by
  dsimp only [bformTreeGate, bfvGateEval]
  simp only [bEval_iteForm, bEval_bformXor, BForm.bEval]
  cases g2.bEval α <;> cases g1.bEval α <;> cases g0.bEval α <;>
    cases l.bEval α <;> cases r.bEval α <;> rfl

/-- Constant additive depth overhead of `bformTreeGate` (`≤ max + 12`). -/
theorem bDepth_bformTreeGate_le (g0 g1 g2 l r : BForm) :
    (bformTreeGate g0 g1 g2 l r).bDepth ≤
      max (max g0.bDepth (max g1.bDepth g2.bDepth)) (max l.bDepth r.bDepth) + 12 := by
  let M := max (max g0.bDepth (max g1.bDepth g2.bDepth)) (max l.bDepth r.bDepth)
  have hg0 : g0.bDepth ≤ M := by omega
  have hg1 : g1.bDepth ≤ M := by omega
  have hg2 : g2.bDepth ≤ M := by omega
  have hl : l.bDepth ≤ M := by omega
  have hr : r.bDepth ≤ M := by omega
  have hx : (bformXor l r).bDepth ≤ M + 3 :=
    Nat.le_trans (bDepth_bformXor_le l r) (by omega)
  have h1 : (iteForm g0 .bot l).bDepth ≤ M + 3 := by
    have := bDepth_iteForm_le g0 .bot l; have : BForm.bot.bDepth = 0 := rfl; omega
  have h2 : (iteForm g0 .bot (bformXor l r)).bDepth ≤ M + 6 := by
    have := bDepth_iteForm_le g0 .bot (bformXor l r); have : BForm.bot.bDepth = 0 := rfl; omega
  have h3 : (iteForm g0 (bformXor l r) (.neg l)).bDepth ≤ M + 6 := by
    have := bDepth_iteForm_le g0 (bformXor l r) (.neg l); have : l.neg.bDepth = l.bDepth + 1 := rfl; omega
  have h4 : (iteForm g0 (.or l r) (.and l r)).bDepth ≤ M + 4 := by
    have := bDepth_iteForm_le g0 (.or l r) (.and l r)
    have : (l.or r).bDepth = max l.bDepth r.bDepth + 1 := rfl
    have : (l.and r).bDepth = max l.bDepth r.bDepth + 1 := rfl
    omega
  have hhi : (iteForm g1 (iteForm g0 .bot l) (iteForm g0 .bot (bformXor l r))).bDepth ≤ M + 9 := by
    have := bDepth_iteForm_le g1 (iteForm g0 .bot l) (iteForm g0 .bot (bformXor l r)); omega
  have hlo : (iteForm g1 (iteForm g0 (bformXor l r) (.neg l))
      (iteForm g0 (.or l r) (.and l r))).bDepth ≤ M + 9 := by
    have := bDepth_iteForm_le g1 (iteForm g0 (bformXor l r) (.neg l))
      (iteForm g0 (.or l r) (.and l r))
    omega
  have htop := bDepth_iteForm_le g2
    (iteForm g1 (iteForm g0 .bot l) (iteForm g0 .bot (bformXor l r)))
    (iteForm g1 (iteForm g0 (bformXor l r) (.neg l)) (iteForm g0 (.or l r) (.and l r)))
  dsimp only [bformTreeGate]
  omega

/-- Linear size bound of `bformTreeGate`: `l` and `r` each appear at most 8 times, keeping the
tree-recursion branching factor polynomial (`16 = 2^4`). -/
theorem bSize_bformTreeGate_le (g0 g1 g2 l r : BForm) :
    (bformTreeGate g0 g1 g2 l r).bSize ≤
      16 * (g0.bSize + g1.bSize + g2.bSize) + 8 * (l.bSize + r.bSize) + 64 := by
  dsimp only [bformTreeGate]
  simp only [bSize_iteForm, bSize_bformXor, BForm.bSize]
  omega

/-- Fuel-indexed recursive balanced binary tree propositional formula builder:
for `i ≥ a`, returns `leafF i`; for `0 < i < a`, combines `treeEvalFormulaAux ... (2 * i)` and
`treeEvalFormulaAux ... (2 * i + 1)` with `bformTreeGate`. -/
def treeEvalFormulaAux (a : Nat) (leafF g0F g1F g2F : Nat → BForm) : Nat → Nat → BForm
  | 0, i => if a ≤ i then leafF i else .bot
  | fuel + 1, i =>
      if a ≤ i then leafF i
      else if i = 0 then .bot
      else bformTreeGate (g0F i) (g1F i) (g2F i)
        (treeEvalFormulaAux a leafF g0F g1F g2F fuel (2 * i))
        (treeEvalFormulaAux a leafF g0F g1F g2F fuel (2 * i + 1))

/-- Explicit `O(log a)`-depth balanced binary tree propositional formula witnessing `TreeRec` at
node `i` of a complete binary tree of size `2a - 1`. -/
def treeEvalFormula (a : Nat) (leafF g0F g1F g2F : Nat → BForm) (i : Nat) : BForm :=
  treeEvalFormulaAux a leafF g0F g1F g2F (Nat.log2 a + 1) i

private theorem treeEvalFormulaAux_eval_of_pow (a : Nat) (leafF g0F g1F g2F : Nat → BForm)
    (α : Nat → Bool) :
    ∀ (fuel i : Nat), 1 ≤ i → i < 2 * a → a ≤ i * 2 ^ fuel →
      (treeEvalFormulaAux a leafF g0F g1F g2F fuel i).bEval α =
        evalTreeRecTrace a (fun j => (leafF j).bEval α)
          (fun j l r => bfvGateEval ((g0F j.val).bEval α) ((g1F j.val).bEval α)
            ((g2F j.val).bEval α) l r false false false false false) i
  | 0, i, _, hlt2a, hpow => by
      have hai : a ≤ i := by simpa using hpow
      have htr := (treeEvalTrace_exists a (fun j => (leafF j).bEval α)
        (fun j l r => bfvGateEval ((g0F j.val).bEval α) ((g1F j.val).bEval α)
          ((g2F j.val).bEval α) l r false false false false false)).1 i hai hlt2a
      simp only [treeEvalFormulaAux, hai, ↓reduceIte, htr]
  | fuel + 1, i, hi, hlt2a, hpow => by
      dsimp only [treeEvalFormulaAux]
      have htr := treeEvalTrace_exists a (fun j => (leafF j).bEval α)
        (fun j l r => bfvGateEval ((g0F j.val).bEval α) ((g1F j.val).bEval α)
          ((g2F j.val).bEval α) l r false false false false false)
      by_cases hai : a ≤ i
      · simp only [hai, ↓reduceIte, htr.1 i hai hlt2a]
      · have hi0 : i ≠ 0 := by omega
        have hlt : i < a := by omega
        have h1 : a ≤ (2 * i) * 2 ^ fuel := by
          rw [Nat.pow_succ] at hpow
          have : (2 * i) * 2 ^ fuel = i * (2 ^ fuel * 2) := by
            rw [Nat.mul_comm 2 i, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ fuel)]
          omega
        have h2 : a ≤ (2 * i + 1) * 2 ^ fuel :=
          Nat.le_trans h1 (Nat.mul_le_mul_right _ (by omega))
        simp only [hai, hi0, ↓reduceIte]
        rw [bEval_bformTreeGate,
          treeEvalFormulaAux_eval_of_pow a leafF g0F g1F g2F α fuel (2 * i) (by omega) (by omega) h1,
          treeEvalFormulaAux_eval_of_pow a leafF g0F g1F g2F α fuel (2 * i + 1) (by omega) (by omega) h2]
        exact (htr.2 i hlt hi).symm

/-- Exact semantic correctness of `treeEvalFormula`: for every node `1 ≤ i < 2 * a`,
`treeEvalFormula` evaluates to the exact `evalTreeRecTrace` Boolean output under every truth
assignment `α`. -/
theorem treeEvalFormula_eval (a : Nat) (leafF g0F g1F g2F : Nat → BForm)
    (α : Nat → Bool) {i : Nat} (hi : 1 ≤ i) (hlt : i < 2 * a) :
    (treeEvalFormula a leafF g0F g1F g2F i).bEval α =
      evalTreeRecTrace a (fun j => (leafF j).bEval α)
        (fun j l r => bfvGateEval ((g0F j.val).bEval α) ((g1F j.val).bEval α)
          ((g2F j.val).bEval α) l r false false false false false) i := by
  dsimp only [treeEvalFormula]
  have ha_le : a ≤ 2 ^ (Nat.log2 a + 1) := by
    by_cases ha : a = 0
    · subst ha; exact Nat.zero_le _
    · exact Nat.le_of_lt ((Nat.log2_lt ha).mp (Nat.lt_succ_self _))
  have hpow : a ≤ i * 2 ^ (Nat.log2 a + 1) :=
    Nat.le_trans ha_le (Nat.le_mul_of_pos_left _ hi)
  exact treeEvalFormulaAux_eval_of_pow a leafF g0F g1F g2F α (Nat.log2 a + 1) i hi hlt hpow

private theorem treeEvalFormulaAux_depth_le (a : Nat) (leafF g0F g1F g2F : Nat → BForm)
    (D : Nat)
    (hL : ∀ j, (leafF j).bDepth ≤ D)
    (hG : ∀ j, (g0F j).bDepth ≤ D ∧ (g1F j).bDepth ≤ D ∧ (g2F j).bDepth ≤ D) :
    ∀ (fuel i : Nat), (treeEvalFormulaAux a leafF g0F g1F g2F fuel i).bDepth ≤ D + 12 * fuel
  | 0, i => by
      dsimp only [treeEvalFormulaAux]
      split
      · exact Nat.le_trans (hL i) (Nat.le_add_right D _)
      · exact Nat.zero_le _
  | fuel + 1, i => by
      dsimp only [treeEvalFormulaAux]
      split
      · exact Nat.le_trans (hL i) (Nat.le_add_right D _)
      · split
        · exact Nat.zero_le _
        · have ihL := treeEvalFormulaAux_depth_le a leafF g0F g1F g2F D hL hG fuel (2 * i)
          have ihR := treeEvalFormulaAux_depth_le a leafF g0F g1F g2F D hL hG fuel (2 * i + 1)
          have hg := bDepth_bformTreeGate_le (g0F i) (g1F i) (g2F i)
            (treeEvalFormulaAux a leafF g0F g1F g2F fuel (2 * i))
            (treeEvalFormulaAux a leafF g0F g1F g2F fuel (2 * i + 1))
          have hgi := hG i
          omega

/-- Logarithmic depth bound of `treeEvalFormula`: at most `D + 12 * (Nat.log2 a + 1)`. -/
theorem treeEvalFormula_depth_le (a : Nat) (leafF g0F g1F g2F : Nat → BForm) (D : Nat)
    (hL : ∀ j, (leafF j).bDepth ≤ D)
    (hG : ∀ j, (g0F j).bDepth ≤ D ∧ (g1F j).bDepth ≤ D ∧ (g2F j).bDepth ≤ D) (i : Nat) :
    (treeEvalFormula a leafF g0F g1F g2F i).bDepth ≤ D + 12 * (Nat.log2 a + 1) :=
  treeEvalFormulaAux_depth_le a leafF g0F g1F g2F D hL hG (Nat.log2 a + 1) i

private theorem treeEvalFormulaAux_size_le (a : Nat) (leafF g0F g1F g2F : Nat → BForm)
    (S : Nat) (hS : 1 ≤ S)
    (hL : ∀ j, (leafF j).bSize ≤ S)
    (hG : ∀ j, (g0F j).bSize ≤ S ∧ (g1F j).bSize ≤ S ∧ (g2F j).bSize ≤ S) :
    ∀ (fuel i : Nat),
      (treeEvalFormulaAux a leafF g0F g1F g2F fuel i).bSize ≤ 32 ^ fuel * (128 * S)
  | 0, i => by
      dsimp only [treeEvalFormulaAux]
      split
      · have := hL i; simp only [Nat.pow_zero, Nat.one_mul]; omega
      · simp only [BForm.bSize, Nat.pow_zero, Nat.one_mul]; omega
  | fuel + 1, i => by
      dsimp only [treeEvalFormulaAux]
      split
      · have h1 := hL i
        have hp : 1 ≤ 32 ^ (fuel + 1) := Nat.pow_pos (by decide)
        calc (leafF i).bSize ≤ 1 * (128 * S) := by omega
          _ ≤ 32 ^ (fuel + 1) * (128 * S) := Nat.mul_le_mul_right _ hp
      · split
        · have hp : 1 ≤ 32 ^ (fuel + 1) := Nat.pow_pos (by decide)
          calc BForm.bot.bSize ≤ 1 * (128 * S) := by dsimp only [BForm.bSize]; omega
            _ ≤ 32 ^ (fuel + 1) * (128 * S) := Nat.mul_le_mul_right _ hp
        · have ihL := treeEvalFormulaAux_size_le a leafF g0F g1F g2F S hS hL hG fuel (2 * i)
          have ihR := treeEvalFormulaAux_size_le a leafF g0F g1F g2F S hS hL hG fuel (2 * i + 1)
          have hg := bSize_bformTreeGate_le (g0F i) (g1F i) (g2F i)
            (treeEvalFormulaAux a leafF g0F g1F g2F fuel (2 * i))
            (treeEvalFormulaAux a leafF g0F g1F g2F fuel (2 * i + 1))
          have hgi := hG i
          have hp : 1 ≤ 32 ^ fuel := Nat.pow_pos (by decide)
          have h128 : 112 * S ≤ 32 ^ fuel * (128 * S) := by
            calc 112 * S ≤ 1 * (128 * S) := by omega
              _ ≤ 32 ^ fuel * (128 * S) := Nat.mul_le_mul_right _ hp
          have hstep : 32 ^ (fuel + 1) * (128 * S) = 32 * (32 ^ fuel * (128 * S)) := by
            rw [Nat.pow_succ, Nat.mul_comm _ 32, Nat.mul_assoc]
          rw [hstep]
          omega

/-- Polynomial size bound of `treeEvalFormula`: at most `4096 * a^5 * S` for `1 ≤ a` and `1 ≤ S`. -/
theorem treeEvalFormula_size_le {a : Nat} (ha : 1 ≤ a) (leafF g0F g1F g2F : Nat → BForm)
    {S : Nat} (hS : 1 ≤ S)
    (hL : ∀ j, (leafF j).bSize ≤ S)
    (hG : ∀ j, (g0F j).bSize ≤ S ∧ (g1F j).bSize ≤ S ∧ (g2F j).bSize ≤ S) (i : Nat) :
    (treeEvalFormula a leafF g0F g1F g2F i).bSize ≤ 4096 * a ^ 5 * S := by
  have h1 := treeEvalFormulaAux_size_le a leafF g0F g1F g2F S hS hL hG (Nat.log2 a + 1) i
  have h32 : 32 ^ (Nat.log2 a + 1) ≤ 32 * a ^ 5 := by
    have hpow := pow_log2_base_le 5 ha
    simpa only [show (2 : Nat) ^ 5 = 32 from rfl] using hpow
  calc (treeEvalFormula a leafF g0F g1F g2F i).bSize
      ≤ 32 ^ (Nat.log2 a + 1) * (128 * S) := h1
    _ ≤ (32 * a ^ 5) * (128 * S) := Nat.mul_le_mul_right _ h32
    _ = 4096 * a ^ 5 * S := by
        have hmul : (32 * a ^ 5) * (128 * S) = (32 * 128) * a ^ 5 * S := by ac_rfl
        exact hmul

/-- Explicit `O(log B)`-depth balanced binary tree propositional formula realizing a `TreeRecSpec`
under numeric assignment `ρ` and bit-formula environment `E`. -/
def treeRecSpecFormula (spec : TreeRecSpec) (ρ : Nat → Nat) (E : Nat → List BForm) (i : Nat) :
    BForm :=
  let a := spec.aTerm.evalLen ρ (fun U => (E U).length)
  treeEvalFormula a
    (fun j => bformTranslate (updateEnv ρ spec.iVar j) E spec.leaf)
    (fun j => bformTranslate (updateEnv ρ spec.iVar j) E spec.g0)
    (fun j => bformTranslate (updateEnv ρ spec.iVar j) E spec.g1)
    (fun j => bformTranslate (updateEnv ρ spec.iVar j) E spec.g2) i

/-- Exact semantic agreement between `treeRecSpecFormula` and `evalTreeRecSpec` at every node
`1 ≤ i < 2 * a`. -/
theorem treeRecSpecFormula_eval (spec : TreeRecSpec) (ρ : Nat → Nat) (E : Nat → List BForm)
    (α : Nat → Bool) {i : Nat} (hi : 1 ≤ i)
    (hlt : i < 2 * spec.aTerm.evalLen ρ (fun U => (E U).length)) :
    (treeRecSpecFormula spec ρ E i).bEval α =
      OracleCircuit.lookup (evalTreeRecSpec spec ρ (fun U => (E U).map fun f => f.bEval α)) i := by
  let σ : Nat → CMWord := fun U => (E U).map fun f => f.bEval α
  have hlen : (fun U => (σ U).length) = fun U => (E U).length := by
    funext U; simp [σ]
  have ha_eq : spec.aTerm.eval ρ σ = spec.aTerm.evalLen ρ (fun U => (E U).length) := by
    simp only [NumTerm.eval, hlen]
  dsimp only [treeRecSpecFormula, evalTreeRecSpec]
  have hL : (fun j => (bformTranslate (updateEnv ρ spec.iVar j) E spec.leaf).bEval α) =
      spec.leafVal ρ σ := by
    funext j; exact bEval_bformTranslate_eq_satSigmaB0 α E spec.leaf _
  rw [treeEvalFormula_eval _ _ _ _ _ α hi hlt,
    evalTreeRecWord_lookup (i := i) _ _ _ (ha_eq.symm ▸ hlt)]
  have htr_eq : ∀ (a₁ a₂ : Nat) (ha : a₁ = a₂)
      (g₁ : Fin a₁ → Bool → Bool → Bool) (g₂ : Fin a₂ → Bool → Bool → Bool),
      (∀ (j : Nat) (h1 : j < a₁) (h2 : j < a₂) l r, g₁ ⟨j, h1⟩ l r = g₂ ⟨j, h2⟩ l r) →
      evalTreeRecTrace a₁ (spec.leafVal ρ σ) g₁ i = evalTreeRecTrace a₂ (spec.leafVal ρ σ) g₂ i := by
    intro a₁ a₂ ha g₁ g₂ hg
    subst ha
    have hgeq : g₁ = g₂ := by funext ⟨j, hj⟩ l r; exact hg j hj hj l r
    rw [hgeq]
  rw [hL]
  exact htr_eq _ _ ha_eq.symm _ _ fun j _ _ l r => by
    dsimp only [TreeRecSpec.gateFn]
    rw [bEval_bformTranslate_eq_satSigmaB0 α E spec.g0 _,
      bEval_bformTranslate_eq_satSigmaB0 α E spec.g1 _,
      bEval_bformTranslate_eq_satSigmaB0 α E spec.g2 _]

/-! ## Section 2: Constructive Polynomial-Size `DAGFrege → G_0` (`GDAGProof 0`) Compiler -/

/-- Embedding of binary propositional formulas `BForm` into quantifier-free `QForm`. -/
def bformToQForm : BForm → QForm
  | .var k => .fvar k
  | .bot => .bot
  | .top => .top
  | .neg φ => .neg (bformToQForm φ)
  | .and φ ψ => .and (bformToQForm φ) (bformToQForm ψ)
  | .or φ ψ => .or (bformToQForm φ) (bformToQForm ψ)
  | .imp φ ψ => .imp (bformToQForm φ) (bformToQForm ψ)

/-- Every embedded `BForm` is locally closed and quantifier-free (`IsQFree = true`). -/
theorem bformToQForm_isQFree : ∀ φ : BForm, IsQFree (bformToQForm φ) = true
  | .var _ | .bot | .top => rfl
  | .neg φ => bformToQForm_isQFree φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      have h1 := bformToQForm_isQFree φ
      have h2 := bformToQForm_isQFree ψ
      simp only [bformToQForm, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- Exact AST size preservation `qSize (bformToQForm φ) = φ.bSize`. -/
theorem bformToQForm_qSize : ∀ φ : BForm, qSize (bformToQForm φ) = φ.bSize
  | .var _ | .bot | .top => rfl
  | .neg φ => by simp only [bformToQForm, qSize, BForm.bSize, bformToQForm_qSize φ]
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      simp only [bformToQForm, qSize, BForm.bSize, bformToQForm_qSize φ, bformToQForm_qSize ψ]

/-- Exact Boolean evaluation preservation `qEval ρ (bformToQForm φ) = φ.bEval ρ`. -/
theorem bformToQForm_eval (ρ : Nat → Bool) :
    ∀ φ : BForm, qEval ρ (bformToQForm φ) = φ.bEval ρ
  | .var _ | .bot | .top => rfl
  | .neg φ => by
      dsimp only [qEval, bformToQForm, evalQ, BForm.bEval]
      exact congrArg (!·) (bformToQForm_eval ρ φ)
  | .and φ ψ => by
      change (qEval ρ (bformToQForm φ) && qEval ρ (bformToQForm ψ)) = (φ.bEval ρ && ψ.bEval ρ)
      rw [bformToQForm_eval ρ φ, bformToQForm_eval ρ ψ]
  | .or φ ψ => by
      change (qEval ρ (bformToQForm φ) || qEval ρ (bformToQForm ψ)) = (φ.bEval ρ || ψ.bEval ρ)
      rw [bformToQForm_eval ρ φ, bformToQForm_eval ρ ψ]
  | .imp φ ψ => by
      change (!(qEval ρ (bformToQForm φ)) || qEval ρ (bformToQForm ψ)) = (!(φ.bEval ρ) || ψ.bEval ρ)
      rw [bformToQForm_eval ρ φ, bformToQForm_eval ρ ψ]

/-- Compile each of the 13 Hilbert Frege axioms into an explicit tree-like `G_0^*` derivation. -/
def gStar0OfFregeAxiom : (a : FregeAxiom) → GStarProof 0 [] [bformToQForm a.formula]
  | .axK φ ψ =>
      let A := bformToQForm φ; let B := bformToQForm ψ
      .impR A (.imp B A) (.impR B A (.ax A (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
  | .axS φ ψ χ =>
      let A := bformToQForm φ; let B := bformToQForm ψ; let C := bformToQForm χ
      .impR (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))
        (.impR (.imp A B) (.imp A C)
          (.impR A C
            (.exchangeL (Γ₁ := [A]) (Γ₂ := []) (.imp A (.imp B C)) (.imp A B)
              (.exchangeL (Γ₁ := []) (Γ₂ := [.imp A B]) (.imp A (.imp B C)) A
                (.impL A (.imp B C)
                  (.ax A List.mem_cons_self List.mem_cons_self)
                  (.exchangeL (Γ₁ := [.imp B C]) (Γ₂ := []) (.imp A B) A
                    (.exchangeL (Γ₁ := []) (Γ₂ := [A]) (.imp A B) (.imp B C)
                      (.impL A B
                        (.ax A (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
                        (.exchangeL (Γ₁ := []) (Γ₂ := [A]) (.imp B C) B
                          (.impL B C
                            (.ax B List.mem_cons_self List.mem_cons_self)
                            (.ax C List.mem_cons_self List.mem_cons_self)))))))))))
  | .axTop => .topR List.mem_cons_self
  | .axBotE φ => .impR .bot (bformToQForm φ) (.botL List.mem_cons_self)
  | .axNegI φ =>
      let A := bformToQForm φ
      .impR (.imp A .bot) (.neg A)
        (.negR A
          (.exchangeL (Γ₁ := []) (Γ₂ := []) (.imp A .bot) A
            (.impL A .bot (.ax A List.mem_cons_self List.mem_cons_self) (.botL List.mem_cons_self))))
  | .axNegE φ =>
      let A := bformToQForm φ
      .impR (.neg A) (.imp A .bot)
        (.impR A .bot
          (.exchangeL (Γ₁ := []) (Γ₂ := []) (.neg A) A
            (.negL A (.ax A List.mem_cons_self List.mem_cons_self))))
  | .axDNE φ =>
      let A := bformToQForm φ
      .impR (.neg (.neg A)) A
        (.negL (.neg A) (.negR A (.ax A List.mem_cons_self List.mem_cons_self)))
  | .axAndI φ ψ =>
      let A := bformToQForm φ; let B := bformToQForm ψ
      .impR A (.imp B (.and A B))
        (.impR B (.and A B)
          (.andR A B
            (.ax A (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
            (.ax B List.mem_cons_self List.mem_cons_self)))
  | .axAndEL φ ψ =>
      let A := bformToQForm φ; let B := bformToQForm ψ
      .impR (.and A B) A (.andL A B (.ax A List.mem_cons_self List.mem_cons_self))
  | .axAndER φ ψ =>
      let A := bformToQForm φ; let B := bformToQForm ψ
      .impR (.and A B) B (.andL A B (.ax B (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
  | .axOrIL φ ψ =>
      let A := bformToQForm φ; let B := bformToQForm ψ
      .impR A (.or A B) (.orR A B (.ax A List.mem_cons_self List.mem_cons_self))
  | .axOrIR φ ψ =>
      let A := bformToQForm φ; let B := bformToQForm ψ
      .impR B (.or A B) (.orR A B (.ax B List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)))
  | .axOrE φ ψ χ =>
      let A := bformToQForm φ; let B := bformToQForm ψ; let C := bformToQForm χ
      .impR (.imp A C) (.imp (.imp B C) (.imp (.or A B) C))
        (.impR (.imp B C) (.imp (.or A B) C)
          (.impR (.or A B) C
            (.orL A B
              (.exchangeL (Γ₁ := []) (Γ₂ := [.imp A C]) (.imp B C) A
                (.exchangeL (Γ₁ := [.imp B C]) (Γ₂ := []) (.imp A C) A
                  (.exchangeL (Γ₁ := []) (Γ₂ := [A]) (.imp A C) (.imp B C)
                    (.impL A C
                      (.ax A (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
                      (.ax C List.mem_cons_self List.mem_cons_self)))))
              (.exchangeL (Γ₁ := []) (Γ₂ := [.imp A C]) (.imp B C) B
                (.impL B C
                  (.ax B List.mem_cons_self List.mem_cons_self)
                  (.ax C List.mem_cons_self List.mem_cons_self))))))

/-- Step-count upper bound (`≤ 16`) on `gStar0OfFregeAxiom a`. -/
theorem gStar0OfFregeAxiom_steps_le (a : FregeAxiom) :
    gStarStepCount (gStar0OfFregeAxiom a) ≤ 16 := by
  cases a <;> simp [gStar0OfFregeAxiom, gStarStepCount]

/-- Linear proof-size upper bound (`≤ 24 * a.formula.bSize`) on `gStar0OfFregeAxiom a`. -/
theorem gStar0OfFregeAxiom_size_le (a : FregeAxiom) :
    gStarSize (gStar0OfFregeAxiom a) ≤ 24 * a.formula.bSize := by
  cases a with
  | axTop =>
      simp [gStar0OfFregeAxiom, gStarSize, seqSize, qListSize, FregeAxiom.formula, BForm.bSize,
        bformToQForm_qSize]
  | axBotE φ | axNegI φ | axNegE φ | axDNE φ =>
      have hpos := φ.bSize_pos
      simp only [gStar0OfFregeAxiom, gStarSize, seqSize, qListSize, qSize, FregeAxiom.formula,
        BForm.bSize, bformToQForm, bformToQForm_qSize, List.nil_append]
      omega
  | axK φ ψ | axAndI φ ψ | axAndEL φ ψ | axAndER φ ψ | axOrIL φ ψ | axOrIR φ ψ =>
      have h1 := φ.bSize_pos; have h2 := ψ.bSize_pos
      simp only [gStar0OfFregeAxiom, gStarSize, seqSize, qListSize, qSize, FregeAxiom.formula,
        BForm.bSize, bformToQForm, bformToQForm_qSize]
      omega
  | axS φ ψ χ | axOrE φ ψ χ =>
      have h1 := φ.bSize_pos; have h2 := ψ.bSize_pos; have h3 := χ.bSize_pos
      simp only [gStar0OfFregeAxiom, gStarSize, seqSize, qListSize, qSize, FregeAxiom.formula,
        BForm.bSize, bformToQForm, bformToQForm_qSize, List.nil_append, List.cons_append]
      omega

private structure CMG0Acc where
  lines : List GDAGLine
  valid : gDagLinesValid (some 0) [] lines = true

private def CMG0Acc.HasLine (acc : CMG0Acc) (idx : Nat) (φ : QForm) : Prop :=
  idx < acc.lines.length ∧
  (acc.lines.map (fun l => (l.lhs, l.rhs))).getD idx ([], []) = ([], [φ])

private def CMG0Acc.push (acc : CMG0Acc) (ln : GDAGLine)
    (hv : ln.isValid (some 0) (acc.lines.map (fun l => (l.lhs, l.rhs))) = true) : CMG0Acc where
  lines := acc.lines ++ [ln]
  valid := by
    rw [gDagLinesValid_append, acc.valid, Bool.true_and]
    simp only [gDagLinesValid, List.nil_append, hv, Bool.and_true]

private theorem CMG0Acc.hasLine_push_old (acc : CMG0Acc) (ln : GDAGLine) (hv)
    {i : Nat} {φ : QForm} (hi : acc.HasLine i φ) : (acc.push ln hv).HasLine i φ := by
  refine ⟨by simp only [CMG0Acc.push, List.length_append, List.length_singleton]; have := hi.1; omega, ?_⟩
  have hlt : i < (acc.lines.map (fun l => (l.lhs, l.rhs))).length := by
    simp only [List.length_map]; exact hi.1
  simp only [CMG0Acc.push, List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  simpa only [List.getD_eq_getElem?_getD] using hi.2

private theorem CMG0Acc.getD_push_self (acc : CMG0Acc) (ln : GDAGLine) (hv) :
    ((acc.push ln hv).lines.map (fun l => (l.lhs, l.rhs))).getD acc.lines.length ([], []) =
      (ln.lhs, ln.rhs) := by
  have hle : (acc.lines.map (fun l => (l.lhs, l.rhs))).length ≤ acc.lines.length := by
    simp only [List.length_map]; exact Nat.le_refl _
  simp only [CMG0Acc.push, List.map_append, List.map_singleton, List.getD_eq_getElem?_getD,
    List.getElem?_append_right hle, List.length_map, Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some]

private theorem CMG0Acc.getD_push_old (acc : CMG0Acc) (ln : GDAGLine) (hv)
    {k : Nat} (hk : k < acc.lines.length) :
    ((acc.push ln hv).lines.map (fun l => (l.lhs, l.rhs))).getD k ([], []) =
      (acc.lines.map (fun l => (l.lhs, l.rhs))).getD k ([], []) := by
  have hlt : k < (acc.lines.map (fun l => (l.lhs, l.rhs))).length := by
    simp only [List.length_map]; exact hk
  simp only [CMG0Acc.push, List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

private def CMG0Acc.appendGStar (acc : CMG0Acc) {φ : QForm} (hφ : IsQFree φ = true)
    (d : GStarProof 0 [] [φ]) : CMG0Acc :=
  let p := gStarToGDag d rfl (by simp only [allSigOrPi_cons, isSigOrPi_zero, hφ]; rfl)
  { lines := acc.lines ++ p.lines.map (shiftLineIndices acc.lines.length)
    valid := by
      rw [gDagLinesValid_append, acc.valid, Bool.true_and]
      have hsh := gDagLinesValid_shift_append (some 0) (acc.lines.map (fun l => (l.lhs, l.rhs)))
        [] p.lines p.valid
      simp only [List.append_nil, List.length_map] at hsh
      simpa only [List.nil_append] using hsh }

private theorem CMG0Acc.appendGStar_spec (acc : CMG0Acc) {φ : QForm} (hφ : IsQFree φ = true)
    (d : GStarProof 0 [] [φ]) :
    let acc' := acc.appendGStar hφ d
    acc'.lines.length = acc.lines.length + gStarStepCount d ∧
    gDagLinesSize acc'.lines = gDagLinesSize acc.lines + gStarSize d ∧
    acc'.HasLine (acc.lines.length + gStarStepCount d - 1) φ ∧
    ∀ i ψ, acc.HasLine i ψ → acc'.HasLine i ψ := by
  dsimp only [CMG0Acc.appendGStar]
  have hΔ : allSigOrPi 0 [φ] = true := by simp only [allSigOrPi_cons, isSigOrPi_zero, hφ]; rfl
  let p := gStarToGDag d rfl hΔ
  have hsz := gStar_to_gDag_size d rfl hΔ
  have hplen : p.lines.length = gStarStepCount d := hsz.2
  have hlen : (acc.lines ++ p.lines.map (shiftLineIndices acc.lines.length)).length =
      acc.lines.length + gStarStepCount d := by
    simp only [List.length_append, List.length_map, hplen]
  have hgsz : gDagLinesSize (acc.lines ++ p.lines.map (shiftLineIndices acc.lines.length)) =
      gDagLinesSize acc.lines + gStarSize d := by
    rw [gDagLinesSize_append, gDagLinesSize_map_shift]; exact congrArg _ hsz.1
  have hpos : 1 ≤ gStarStepCount d := gStarStepCount_pos d
  refine ⟨hlen, hgsz, ⟨by rw [hlen]; omega, ?_⟩, ?_⟩
  · have hle : (acc.lines.map (fun l => (l.lhs, l.rhs))).length ≤
        acc.lines.length + gStarStepCount d - 1 := by
      simp only [List.length_map]; omega
    have hsub : acc.lines.length + gStarStepCount d - 1 - acc.lines.length = p.lines.length - 1 := by
      omega
    have hlt : p.lines.length - 1 < p.lines.length := by omega
    change ((acc.lines ++ p.lines.map (shiftLineIndices acc.lines.length)).map
      (fun l => (l.lhs, l.rhs))).getD (acc.lines.length + gStarStepCount d - 1) ([], []) = ([], [φ])
    simp only [List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append_right hle,
      List.length_map, hsub, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.getD_some, shiftLineIndices]
    have hget : p.lines[p.lines.length - 1] = p.lines.getD (p.lines.length - 1) ⟨[], [], .botL⟩ := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hget]
    have hl := p.last_eq; dsimp only at hl
    exact Prod.ext hl.1 hl.2
  · intro i ψ hi
    refine ⟨by rw [hlen]; have := hi.1; omega, ?_⟩
    have hlt : i < (acc.lines.map (fun l => (l.lhs, l.rhs))).length := by
      simp only [List.length_map]; exact hi.1
    simp only [List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    simpa only [List.getD_eq_getElem?_getD] using hi.2

private def CMG0Acc.pushMP (acc : CMG0Acc) {A B : QForm}
    (hA : IsQFree A = true) (hB : IsQFree B = true)
    (pi pj : Nat) (hpi : acc.HasLine pi A) (hpj : acc.HasLine pj (.imp A B)) :
    { acc' : CMG0Acc //
      acc'.lines.length = acc.lines.length + 7 ∧
      gDagLinesSize acc'.lines ≤ gDagLinesSize acc.lines + 16 * (qSize A + qSize B) + 16 ∧
      acc'.HasLine (acc.lines.length + 6) B ∧
      ∀ k ψ, acc.HasLine k ψ → acc'.HasLine k ψ } := by
  have hImp : IsQFree (.imp A B) = true := by
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hA hB ⊢
    exact ⟨⟨hA.1, hB.1⟩, ⟨hA.2, hB.2⟩⟩
  have hSigImp : IsSigmaQ 0 (.imp A B) = true := hImp
  have hNil : allSigOrPi 0 [] = true := rfl
  let k0 := acc.lines.length
  let ln0 : GDAGLine := ⟨[], [B, A], .weakenR pi B⟩
  have hv0 : ln0.isValid (some 0) (acc.lines.map (fun l => (l.lhs, l.rhs))) = true := by
    simp only [ln0, GDAGLine.isValid, lineFormulasAllowed, hNil, allSigOrPi_cons,
      isSigOrPi_zero, hA, hB, List.length_map, hpi.1, hpi.2, decide_true, Bool.and_self]
  let acc1 := acc.push ln0 hv0
  have hlen1 : acc1.lines.length = k0 + 1 := by
    simp only [acc1, CMG0Acc.push, k0, List.length_append, List.length_singleton]
  have h0_1 : (acc1.lines.map (fun l => (l.lhs, l.rhs))).getD k0 ([], []) = ([], [B, A]) :=
    acc.getD_push_self ln0 hv0
  let ln1 : GDAGLine := ⟨[], [A, B], .exchangeR k0 [] [] B A⟩
  have hv1 : ln1.isValid (some 0) (acc1.lines.map (fun l => (l.lhs, l.rhs))) = true := by
    have hk0 : k0 < acc1.lines.length := by rw [hlen1]; omega
    simp only [ln1, GDAGLine.isValid, lineFormulasAllowed, hNil, allSigOrPi_cons,
      isSigOrPi_zero, hA, hB, List.length_map, hk0, h0_1, List.nil_append, decide_true, Bool.and_self]
  let acc2 := acc1.push ln1 hv1
  have hlen2 : acc2.lines.length = k0 + 2 := by
    simp only [acc2, CMG0Acc.push, List.length_append, List.length_singleton, hlen1]
  have h1_2 : (acc2.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 1) ([], []) = ([], [A, B]) := by
    simpa only [hlen1] using acc1.getD_push_self ln1 hv1
  let ln2 : GDAGLine := ⟨[B], [B], .ax B⟩
  have hv2 : ln2.isValid (some 0) (acc2.lines.map (fun l => (l.lhs, l.rhs))) = true := by
    simp only [ln2, GDAGLine.isValid, lineFormulasAllowed, hNil, allSigOrPi_cons,
      isSigOrPi_zero, hB, List.mem_cons_self, decide_true, Bool.and_self]
  let acc3 := acc2.push ln2 hv2
  have hlen3 : acc3.lines.length = k0 + 3 := by
    simp only [acc3, CMG0Acc.push, List.length_append, List.length_singleton, hlen2]
  have h1_3 : (acc3.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 1) ([], []) = ([], [A, B]) := by
    rw [acc2.getD_push_old ln2 hv2 (by rw [hlen2]; omega), h1_2]
  have h2_3 : (acc3.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 2) ([], []) = ([B], [B]) := by
    simpa only [hlen2] using acc2.getD_push_self ln2 hv2
  let ln3 : GDAGLine := ⟨[.imp A B], [B], .impL (k0 + 1) (k0 + 2) A B⟩
  have hv3 : ln3.isValid (some 0) (acc3.lines.map (fun l => (l.lhs, l.rhs))) = true := by
    have hk1 : k0 + 1 < acc3.lines.length := by rw [hlen3]; omega
    have hk2 : k0 + 2 < acc3.lines.length := by rw [hlen3]; omega
    simp only [ln3, GDAGLine.isValid, lineFormulasAllowed, hNil, allSigOrPi_cons,
      isSigOrPi_zero, hImp, hB, List.length_map, hk1, hk2, h1_3, h2_3, decide_true, Bool.and_self]
  let acc4 := acc3.push ln3 hv3
  have hlen4 : acc4.lines.length = k0 + 4 := by
    simp only [acc4, CMG0Acc.push, List.length_append, List.length_singleton, hlen3]
  have hpj4 : acc4.HasLine pj (.imp A B) :=
    acc3.hasLine_push_old _ _ (acc2.hasLine_push_old _ _
      (acc1.hasLine_push_old _ _ (acc.hasLine_push_old _ _ hpj)))
  have h3_4 : (acc4.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 3) ([], []) = ([.imp A B], [B]) := by
    simpa only [hlen3] using acc3.getD_push_self ln3 hv3
  let ln4 : GDAGLine := ⟨[], [B, .imp A B], .weakenR pj B⟩
  have hv4 : ln4.isValid (some 0) (acc4.lines.map (fun l => (l.lhs, l.rhs))) = true := by
    simp only [ln4, GDAGLine.isValid, lineFormulasAllowed, hNil, allSigOrPi_cons,
      isSigOrPi_zero, hImp, hB, List.length_map, hpj4.1, hpj4.2, decide_true, Bool.and_self]
  let acc5 := acc4.push ln4 hv4
  have hlen5 : acc5.lines.length = k0 + 5 := by
    simp only [acc5, CMG0Acc.push, List.length_append, List.length_singleton, hlen4]
  have h3_5 : (acc5.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 3) ([], []) = ([.imp A B], [B]) := by
    rw [acc4.getD_push_old ln4 hv4 (by rw [hlen4]; omega), h3_4]
  have h4_5 : (acc5.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 4) ([], []) = ([], [B, .imp A B]) := by
    simpa only [hlen4] using acc4.getD_push_self ln4 hv4
  let ln5 : GDAGLine := ⟨[], [.imp A B, B], .exchangeR (k0 + 4) [] [] B (.imp A B)⟩
  have hv5 : ln5.isValid (some 0) (acc5.lines.map (fun l => (l.lhs, l.rhs))) = true := by
    have hk4 : k0 + 4 < acc5.lines.length := by rw [hlen5]; omega
    simp only [ln5, GDAGLine.isValid, lineFormulasAllowed, hNil, allSigOrPi_cons,
      isSigOrPi_zero, hImp, hB, List.length_map, hk4, h4_5, List.nil_append, decide_true, Bool.and_self]
  let acc6 := acc5.push ln5 hv5
  have hlen6 : acc6.lines.length = k0 + 6 := by
    simp only [acc6, CMG0Acc.push, List.length_append, List.length_singleton, hlen5]
  have h3_6 : (acc6.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 3) ([], []) = ([.imp A B], [B]) := by
    rw [acc5.getD_push_old ln5 hv5 (by rw [hlen5]; omega), h3_5]
  have h5_6 : (acc6.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 5) ([], []) = ([], [.imp A B, B]) := by
    simpa only [hlen5] using acc5.getD_push_self ln5 hv5
  let ln6 : GDAGLine := ⟨[], [B], .cut (k0 + 5) (k0 + 3) (.imp A B)⟩
  have hv6 : ln6.isValid (some 0) (acc6.lines.map (fun l => (l.lhs, l.rhs))) = true := by
    have hk5 : k0 + 5 < acc6.lines.length := by rw [hlen6]; omega
    have hk3 : k0 + 3 < acc6.lines.length := by rw [hlen6]; omega
    simp only [ln6, GDAGLine.isValid, lineFormulasAllowed, cutFormulaAllowed, hNil, allSigOrPi_cons,
      isSigOrPi_zero, hB, hSigImp, List.length_map, hk5, hk3, h5_6, h3_6, decide_true, Bool.and_self]
  let acc7 := acc6.push ln6 hv6
  have hlen7 : acc7.lines.length = k0 + 7 := by
    simp only [acc7, CMG0Acc.push, List.length_append, List.length_singleton, hlen6]
  have h6_7 : (acc7.lines.map (fun l => (l.lhs, l.rhs))).getD (k0 + 6) ([], []) = ([], [B]) := by
    simpa only [hlen6] using acc6.getD_push_self ln6 hv6
  have hsz7 : gDagLinesSize acc7.lines ≤ gDagLinesSize acc.lines + 16 * (qSize A + qSize B) + 16 := by
    simp only [acc7, acc6, acc5, acc4, acc3, acc2, acc1, CMG0Acc.push, gDagLinesSize_append,
      gDagLinesSize, ln0, ln1, ln2, ln3, ln4, ln5, ln6, seqSize, qListSize, qSize]
    omega
  refine ⟨acc7, hlen7, hsz7, ⟨by rw [hlen7]; omega, h6_7⟩, fun k ψ hk => ?_⟩
  exact acc6.hasLine_push_old _ _ (acc5.hasLine_push_old _ _ (acc4.hasLine_push_old _ _
    (acc3.hasLine_push_old _ _ (acc2.hasLine_push_old _ _ (acc1.hasLine_push_old _ _
      (acc.hasLine_push_old _ _ hk))))))

private def compileDAGStepsToG0 (steps : List DAGStep) (hValid : DAGStepsValid steps)
    (M : Nat) (hM : ∀ (k : Nat) (hk : k < steps.length), (steps[k]).formula.bSize ≤ M) :
    ∀ (k : Nat) (hk_le : k ≤ steps.length),
      { r : CMG0Acc × List Nat //
        r.2.length = k ∧
        r.1.lines.length ≤ 16 * k ∧
        gDagLinesSize r.1.lines ≤ k * (32 * M + 16) ∧
        ∀ (j : Nat) (hj : j < k),
          r.1.HasLine (r.2.getD j 0) (bformToQForm (steps[j]'(Nat.lt_of_lt_of_le hj hk_le)).formula) }
  | 0, _ =>
      ⟨(⟨[], rfl⟩, []), rfl, Nat.zero_le _, Nat.zero_le _,
        fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | k + 1, hk => by
      have hk_lt : k < steps.length := Nat.lt_of_succ_le hk
      rcases compileDAGStepsToG0 steps hValid M hM k (Nat.le_of_lt hk_lt) with
        ⟨⟨acc, idxs⟩, hlenI, hlenL, hszL, hhas⟩
      dsimp only at hlenI hlenL hszL hhas
      have hvk := hValid k hk_lt
      cases hst : steps[k] with
      | ax a =>
          let d := gStar0OfFregeAxiom a
          let acc' := acc.appendGStar (bformToQForm_isQFree a.formula) d
          have hsp := acc.appendGStar_spec (bformToQForm_isQFree a.formula) d
          have hst_bd := gStar0OfFregeAxiom_steps_le a
          have hsz_bd := gStar0OfFregeAxiom_size_le a
          have haM : a.formula.bSize ≤ M := by
            have := hM k hk_lt; rwa [hst] at this
          refine ⟨(acc', idxs ++ [acc.lines.length + gStarStepCount d - 1]),
            by simp [hlenI],
            by dsimp only [acc', d] at *; have := hsp.1; omega,
            ?_, fun j hj => ?_⟩
          · dsimp only [acc', d] at *
            have h1 := hsp.2.1
            have h2 : gStarSize (gStar0OfFregeAxiom a) ≤ 32 * M + 16 := by omega
            have h3 : (k + 1) * (32 * M + 16) = k * (32 * M + 16) + (32 * M + 16) := by
              rw [Nat.add_mul, Nat.one_mul]
            omega
          · dsimp only
            by_cases hjk : j < k
            · have hget : (idxs ++ [acc.lines.length + gStarStepCount d - 1]).getD j 0 = idxs.getD j 0 := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlenI.symm ▸ hjk)]
              rw [hget]
              exact hsp.2.2.2 _ _ (hhas j hjk)
            · have hjeq : j = k := by omega
              subst hjeq
              have hget : (idxs ++ [acc.lines.length + gStarStepCount d - 1]).getD j 0 =
                  acc.lines.length + gStarStepCount d - 1 := by
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (show idxs.length ≤ j by omega), hlenI, Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              rw [hget]
              simpa only [hst, DAGStep.formula] using hsp.2.2.1
      | mp i1 i2 concl =>
          rw [hst] at hvk
          dsimp only [DAGStep.isValid] at hvk
          let pref := (steps.take k).map DAGStep.formula
          cases hi1 : pref[i1]? with
          | none =>
              change (match pref[i1]?, pref[i2]? with
                | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = concl)
                | _, _ => false) = true at hvk
              rw [hi1] at hvk; cases hvk
          | some f1 =>
              change (match pref[i1]?, pref[i2]? with
                | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = concl)
                | _, _ => false) = true at hvk
              rw [hi1] at hvk
              cases f1 with
              | var _ | bot | top | neg _ | and _ _ | or _ _ => simp at hvk
              | imp ant c =>
                  cases hi2 : pref[i2]? with
                  | none => simp [hi2] at hvk
                  | some ant' =>
                      rw [hi2] at hvk
                      simp only [decide_eq_true_eq] at hvk
                      obtain ⟨rfl, rfl⟩ := hvk
                      have hi1_lt : i1 < k := by
                        have hlt := (List.getElem?_eq_some_iff.mp hi1).1
                        simp only [pref, List.length_map, List.length_take] at hlt; omega
                      have hi2_lt : i2 < k := by
                        have hlt := (List.getElem?_eq_some_iff.mp hi2).1
                        simp only [pref, List.length_map, List.length_take] at hlt; omega
                      have hf1_eq : (steps[i1]'(Nat.lt_of_lt_of_le hi1_lt (Nat.le_of_lt hk_lt))).formula =
                          .imp ant c := by
                        have hg := (List.getElem?_eq_some_iff.mp hi1).2
                        simpa only [pref, List.getElem_map, List.getElem_take] using hg
                      have hf2_eq : (steps[i2]'(Nat.lt_of_lt_of_le hi2_lt (Nat.le_of_lt hk_lt))).formula =
                          ant := by
                        have hg := (List.getElem?_eq_some_iff.mp hi2).2
                        simpa only [pref, List.getElem_map, List.getElem_take] using hg
                      have hpi := hhas i2 hi2_lt
                      have hpj := hhas i1 hi1_lt
                      rw [hf2_eq] at hpi
                      rw [hf1_eq] at hpj
                      rcases acc.pushMP (bformToQForm_isQFree ant) (bformToQForm_isQFree c)
                        (idxs.getD i2 0) (idxs.getD i1 0) hpi hpj with
                        ⟨acc', hlen', hsz', hhas', hold'⟩
                      have hantM : ant.bSize ≤ M := by
                        have := hM i2 (Nat.lt_of_lt_of_le hi2_lt (Nat.le_of_lt hk_lt))
                        rwa [hf2_eq] at this
                      have hcM : c.bSize ≤ M := by
                        have := hM k hk_lt; rwa [hst] at this
                      refine ⟨(acc', idxs ++ [acc.lines.length + 6]),
                        by simp [hlenI],
                        by dsimp only; omega,
                        ?_, fun j hj => ?_⟩
                      · dsimp only
                        rw [bformToQForm_qSize, bformToQForm_qSize] at hsz'
                        have h3 : (k + 1) * (32 * M + 16) = k * (32 * M + 16) + (32 * M + 16) := by
                          rw [Nat.add_mul, Nat.one_mul]
                        omega
                      · dsimp only
                        by_cases hjk : j < k
                        · have hget : (idxs ++ [acc.lines.length + 6]).getD j 0 = idxs.getD j 0 := by
                            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlenI.symm ▸ hjk)]
                          rw [hget]
                          exact hold' _ _ (hhas j hjk)
                        · have hjeq : j = k := by omega
                          subst hjeq
                          have hget : (idxs ++ [acc.lines.length + 6]).getD j 0 = acc.lines.length + 6 := by
                            simp only [List.getD_eq_getElem?_getD,
                              List.getElem?_append_right (show idxs.length ≤ j by omega), hlenI,
                              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                          rw [hget]
                          simpa only [hst, DAGStep.formula] using hhas'

private theorem dagFrege_steps_length_le_dagSize {φ : BForm} (π : DAGFregeProof φ) :
    π.steps.length ≤ π.dagSize := by
  dsimp only [DAGFregeProof.dagSize, DAGFregeProof.lines]
  have aux : ∀ l : List DAGStep, l.length ≤ ((l.map DAGStep.formula).map BForm.bSize).sum := by
    intro l
    induction l with
    | nil => simp
    | cons s rest ih =>
        have hpos := s.formula.bSize_pos
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  exact aux π.steps

private theorem dagFrege_last_index_eq {φ : BForm} (π : DAGFregeProof φ) :
    (π.steps[π.steps.length - 1]'(by
      have := List.length_pos_iff.mpr π.nonempty; omega)).formula = φ := by
  rw [← List.getLast_eq_getElem π.nonempty]
  exact π.concl_eq

/-- **Constructive `DAGFrege → G_0` (`GDAGProof 0`) Compiler (`g0OfDAGFrege`):**
compiles any line-based `DAGFregeProof φ` directly into a quantifier-free `G_0` (`GDAGProof 0`)
sequent proof of `[] ⊢ [bformToQForm φ]`. -/
def g0OfDAGFrege {φ : BForm} (π : DAGFregeProof φ) : GDAGProof 0 [] [bformToQForm φ] :=
  let res := compileDAGStepsToG0 π.steps π.valid π.dagSize
    (fun k hk => π.line_bSize_le_dagSize hk) π.steps.length (Nat.le_refl _)
  have hlen_pos : 0 < π.steps.length := List.length_pos_iff.mpr π.nonempty
  have hlast_has := res.2.2.2.2 (π.steps.length - 1) (by omega)
  have hconcl : (π.steps[π.steps.length - 1]'(by omega)).formula = φ := dagFrege_last_index_eq π
  let acc := res.1.1
  let idx := res.1.2.getD (π.steps.length - 1) 0
  let Q := bformToQForm φ
  have hlast_has' : acc.HasLine idx Q := by
    refine ⟨hlast_has.1, ?_⟩
    have h2 := hlast_has.2
    rw [hconcl] at h2
    exact h2
  have hQ : IsQFree Q = true := bformToQForm_isQFree φ
  have hNil : allSigOrPi 0 [] = true := rfl
  let lnW : GDAGLine := ⟨[], [Q, Q], .weakenR idx Q⟩
  have hvW : lnW.isValid (some 0) (acc.lines.map (fun l => (l.lhs, l.rhs))) = true := by
    simp only [lnW, GDAGLine.isValid, lineFormulasAllowed, hNil, allSigOrPi_cons, isSigOrPi_zero,
      hQ, List.length_map, hlast_has'.1, hlast_has'.2, decide_true, Bool.and_self]
  let acc1 := acc.push lnW hvW
  have hW_get : (acc1.lines.map (fun l => (l.lhs, l.rhs))).getD acc.lines.length ([], []) = ([], [Q, Q]) :=
    acc.getD_push_self lnW hvW
  let lnC : GDAGLine := ⟨[], [Q], .contractR acc.lines.length Q⟩
  have hvC : lnC.isValid (some 0) (acc1.lines.map (fun l => (l.lhs, l.rhs))) = true := by
    have hlt : acc.lines.length < acc1.lines.length := by
      simp only [acc1, CMG0Acc.push, List.length_append, List.length_singleton]; omega
    simp only [lnC, GDAGLine.isValid, lineFormulasAllowed, hNil, allSigOrPi_cons, isSigOrPi_zero,
      hQ, List.length_map, hlt, hW_get, decide_true, Bool.and_self]
  let acc2 := acc1.push lnC hvC
  { lines := acc2.lines
    valid := acc2.valid
    nonempty := by
      simp only [acc2, CMG0Acc.push, ne_eq, List.append_eq_nil_iff, List.cons_ne_self,
        and_false, not_false_eq_true]
    last_eq := by
      have hlen2 : acc2.lines.length = acc1.lines.length + 1 := by
        simp only [acc2, CMG0Acc.push, List.length_append, List.length_singleton]
      have hlast : acc2.lines.getD (acc2.lines.length - 1) ⟨[], [], .botL⟩ = lnC := by
        rw [hlen2]
        simp only [acc2, CMG0Acc.push, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some]
      rw [hlast]; exact ⟨rfl, rfl⟩ }

/-- Linear step-count bound on `g0OfDAGFrege`: `gDagStepCount (g0OfDAGFrege π) ≤ 16 * π.steps.length + 2`. -/
theorem g0OfDAGFrege_steps_le {φ : BForm} (π : DAGFregeProof φ) :
    gDagStepCount (g0OfDAGFrege π) ≤ 16 * π.steps.length + 2 := by
  dsimp only [g0OfDAGFrege, gDagStepCount, CMG0Acc.push]
  simp only [List.length_append, List.length_singleton]
  have h1 := (compileDAGStepsToG0 π.steps π.valid π.dagSize
    (fun k hk => π.line_bSize_le_dagSize hk) π.steps.length (Nat.le_refl _)).2.2.1
  omega

/-- Polynomial proof-size bound on `g0OfDAGFrege`: `gDagSize (g0OfDAGFrege π) ≤ 64 * π.dagSize ^ 2`. -/
theorem g0OfDAGFrege_size_le {φ : BForm} (π : DAGFregeProof φ) :
    gDagSize (g0OfDAGFrege π) ≤ 64 * π.dagSize ^ 2 := by
  dsimp only [g0OfDAGFrege, gDagSize, CMG0Acc.push]
  simp only [gDagLinesSize_append, gDagLinesSize, seqSize, qListSize, bformToQForm_qSize]
  have h1 := (compileDAGStepsToG0 π.steps π.valid π.dagSize
    (fun k hk => π.line_bSize_le_dagSize hk) π.steps.length (Nat.le_refl _)).2.2.2.1
  have hlen := dagFrege_steps_length_le_dagSize π
  have hφ : φ.bSize ≤ π.dagSize := by
    have hpos := List.length_pos_iff.mpr π.nonempty
    have h := π.line_bSize_le_dagSize (k := π.steps.length - 1) (by omega)
    rwa [dagFrege_last_index_eq π] at h
  have hposD : 1 ≤ π.dagSize := Nat.le_trans φ.bSize_pos hφ
  have hsq : π.dagSize ≤ π.dagSize * π.dagSize := Nat.le_mul_of_pos_left _ hposD
  have hmul : π.steps.length * (32 * π.dagSize + 16) ≤ π.dagSize * (32 * π.dagSize + 16) :=
    Nat.mul_le_mul_right _ hlen
  have hpow : π.dagSize ^ 2 = π.dagSize * π.dagSize := Nat.pow_two π.dagSize
  have hdist : π.dagSize * (32 * π.dagSize + 16) = 32 * (π.dagSize * π.dagSize) + 16 * π.dagSize := by
    rw [Nat.mul_add]
    have h1' : π.dagSize * (32 * π.dagSize) = 32 * (π.dagSize * π.dagSize) := by ac_rfl
    have h2' : π.dagSize * 16 = 16 * π.dagSize := Nat.mul_comm _ _
    omega
  omega

/-! ## Section 3: Cook–Morioka Propositional Translation Theorems (`VNC¹ → Frege / G_0`) -/

private theorem dag_elim_imp_top {Φ : BForm} (D_dag : DAGFregeProof (.imp .top Φ)) :
    ∃ D_φ : DAGFregeProof Φ,
      D_φ.dagMaxDepth ≤ D_dag.dagMaxDepth + 64 ∧
      D_φ.dagSize ≤ (cDAGRule + 2) * D_dag.dagSize := by
  let sMP : BSchema := .imp (.imp .top (.atom 0)) (.atom 0)
  have hlen := List.length_pos_iff.mpr D_dag.nonempty
  have hΦ_dp : Φ.bDepth ≤ D_dag.dagMaxDepth := by
    have h1 := D_dag.bDepth_le_dagMaxDepth (k := D_dag.steps.length - 1) (by omega)
    rw [← List.getLast_eq_getElem D_dag.nonempty, D_dag.concl_eq] at h1
    dsimp only [BForm.bDepth] at h1; omega
  have hΦ_sz : Φ.bSize ≤ D_dag.dagSize := by
    have h1 := D_dag.line_bSize_le_dagSize (k := D_dag.steps.length - 1) (by omega)
    rw [← List.getLast_eq_getElem D_dag.nonempty, D_dag.concl_eq] at h1
    dsimp only [BForm.bSize] at h1; omega
  have hbD : ∀ ψ ∈ [Φ], ψ.bDepth ≤ Φ.bDepth := fun ψ hψ => by rw [List.mem_singleton.mp hψ]
  have hbS : ∀ ψ ∈ [Φ], ψ.bSize ≤ Φ.bSize := fun ψ hψ => by rw [List.mem_singleton.mp hψ]
  have hder0 : DAGDerives (D_dag.dagMaxDepth + 64) D_dag.dagSize (.imp .top Φ) :=
    ⟨D_dag, by omega, Nat.le_refl _⟩
  have hRule := dag_rule4 sMP rfl (by decide) (by decide) (by decide) [Φ] Φ.bDepth Φ.bSize
    (D_dag.dagMaxDepth + 64) Φ.bSize_pos hbD hbS (by omega)
  change DAGDerives (D_dag.dagMaxDepth + 64) _ (.imp (.imp .top Φ) Φ) at hRule
  obtain ⟨D_φ, hφ_dp, hφ_sz⟩ := hRule.mp hder0
  refine ⟨D_φ, hφ_dp, ?_⟩
  have hm := Nat.mul_le_mul_left cDAGRule hΦ_sz
  rw [Nat.add_mul]
  omega

/-- **Cook–Morioka Propositional Translation Theorem (`vnc1_translates_to_poly_frege`):**
every `VNC¹` (`VNC1Proof [] Γ (Δ.map .s0)`) derivation translates constructively into:
1. Polynomial-size, `O(log n)`-depth `DAGFregeProof` (`NC¹`-Frege / Frege),
2. Polynomial-size, `O(log n)`-depth `TreeFregeProof`, and
3. Polynomial-size quantifier-free `G_0` (`GDAGProof 0`) derivation of `bformToQForm` of the
   translated sequent. -/
theorem vnc1_translates_to_poly_frege {Γ Δ : List SigmaB0Form}
    (π : VNC1Proof [] Γ (Δ.map .s0)) :
    ∃ c₁ c₂ k cT₁ cT₂ kT kG : Nat, ∀ n : Nat,
      let Φ := bSeqForm (Γ.map (propTranslate n)) (Δ.map (propTranslate n))
      (∃ D_dag : DAGFregeProof Φ,
        D_dag.dagMaxDepth ≤ c₁ * (Nat.log2 (n + 2) + 1) + c₂ ∧
        D_dag.dagSize ≤ (n + 2) ^ k) ∧
      (∃ T_tree : TreeFregeProof Φ,
        T_tree.treeMaxDepth ≤ cT₁ * (Nat.log2 (n + 2) + 1) + cT₂ ∧
        T_tree.treeSize ≤ (n + 2) ^ kT) ∧
      (∃ G_0 : GDAGProof 0 [] [bformToQForm Φ],
        gDagSize G_0 ≤ (n + 2) ^ kG) := by
  obtain ⟨c₁, c₂, k, cT₁, cT₂, kT, h⟩ := vnc1_proof_translates_to_poly_nc1_frege π
  refine ⟨c₁, c₂, k, cT₁, cT₂, kT, 2 * k + 6, fun n => ?_⟩
  obtain ⟨⟨D_dag, hdp, hsz⟩, ⟨T_tree, hTdp, hTsz⟩⟩ := h n
  refine ⟨⟨D_dag, hdp, hsz⟩, ⟨T_tree, hTdp, hTsz⟩, ⟨g0OfDAGFrege D_dag, ?_⟩⟩
  have hg := g0OfDAGFrege_size_le D_dag
  have hB : 2 ≤ n + 2 := by omega
  have h64 : 64 ≤ (n + 2) ^ 6 :=
    Nat.le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_left hB 6)
  have hsq : D_dag.dagSize ^ 2 ≤ (n + 2) ^ (2 * k) := by
    calc D_dag.dagSize ^ 2 ≤ ((n + 2) ^ k) ^ 2 := Nat.pow_le_pow_left hsz 2
      _ = (n + 2) ^ (k * 2) := (Nat.pow_mul (n + 2) k 2).symm
      _ = (n + 2) ^ (2 * k) := by rw [Nat.mul_comm]
  calc gDagSize (g0OfDAGFrege D_dag)
      ≤ 64 * D_dag.dagSize ^ 2 := hg
    _ ≤ (n + 2) ^ 6 * (n + 2) ^ (2 * k) := Nat.mul_le_mul h64 hsq
    _ = (n + 2) ^ (2 * k + 6) := by rw [← Nat.pow_add, Nat.add_comm 6]

/-- **Cook–Morioka `V⁰ + TreeRec` Propositional Translation (`vnc1TreeRec_translates_to_poly_frege`):**
every derivation in Cook and Morioka's `VNC1TreeRecProof` calculus translates constructively into
polynomial-size, `O(log n)`-depth `DAGFregeProof` and `TreeFregeProof` families as well as
polynomial-size `G_0` (`GDAGProof 0`) proofs. -/
theorem vnc1TreeRec_translates_to_poly_frege {Γ Δ : List SigmaB0Form}
    (π : VNC1TreeRecProof [] Γ (Δ.map .s0)) :
    ∃ c₁ c₂ k cT₁ cT₂ kT kG : Nat, ∀ n : Nat,
      let Φ := bSeqForm (Γ.map (propTranslate n)) (Δ.map (propTranslate n))
      (∃ D_dag : DAGFregeProof Φ,
        D_dag.dagMaxDepth ≤ c₁ * (Nat.log2 (n + 2) + 1) + c₂ ∧
        D_dag.dagSize ≤ (n + 2) ^ k) ∧
      (∃ T_tree : TreeFregeProof Φ,
        T_tree.treeMaxDepth ≤ cT₁ * (Nat.log2 (n + 2) + 1) + cT₂ ∧
        T_tree.treeSize ≤ (n + 2) ^ kT) ∧
      (∃ G_0 : GDAGProof 0 [] [bformToQForm Φ],
        gDagSize G_0 ≤ (n + 2) ^ kG) :=
  vnc1_translates_to_poly_frege (vnc1TreeRec_to_vnc1 π)

/-- **Sentence-Level Translation (`VNC¹ ⊢ ∀ X, φ(X)` ⇒ poly-size `Frege` / `G_0` of `‖φ‖_n`):**
eliminates the trivial empty-antecedent wrapper `⊤ → ‖φ‖_n` so the target formula is verbatim
`propTranslate n φ` (and `bformToQForm (propTranslate n φ)` in `G_0`). -/
theorem vnc1_sentence_translates_to_poly_frege {φ : SigmaB0Form}
    (π : VNC1Proof [] [] [.s0 φ]) :
    ∃ c₁ c₂ k cT₁ cT₂ kT kG : Nat, ∀ n : Nat,
      (∃ D_dag : DAGFregeProof (propTranslate n φ),
        D_dag.dagMaxDepth ≤ c₁ * (Nat.log2 (n + 2) + 1) + c₂ ∧
        D_dag.dagSize ≤ (n + 2) ^ k) ∧
      (∃ T_tree : TreeFregeProof (propTranslate n φ),
        T_tree.treeMaxDepth ≤ cT₁ * (Nat.log2 (n + 2) + 1) + cT₂ ∧
        T_tree.treeSize ≤ (n + 2) ^ kT) ∧
      (∃ G_0 : GDAGProof 0 [] [bformToQForm (propTranslate n φ)],
        gDagSize G_0 ≤ (n + 2) ^ kG) := by
  obtain ⟨c₁, c₂, k, _, _, _, _, h⟩ := vnc1_translates_to_poly_frege (Γ := []) (Δ := [φ]) π
  let kD := k + cDAGRulePow + 1
  let cT₁ := c₁ + 2 * (kD + 2)
  let cT₂ := c₂ + 64 + 18
  let kT := 3 * (kD + 2) + 12
  let kG := 2 * kD + 6
  refine ⟨c₁, c₂ + 64, kD, cT₁, cT₂, kT, kG, fun n => ?_⟩
  obtain ⟨⟨D0, hdp0, hsz0⟩, _, _⟩ := h n
  have hSeq_eq : bSeqForm ([].map (propTranslate n)) ([φ].map (propTranslate n)) =
      .imp .top (propTranslate n φ) := by
    dsimp only [bSeqForm, List.map]; rw [bBigAnd.eq_def, balOr.eq_def]
  let D1 : DAGFregeProof (.imp .top (propTranslate n φ)) :=
    ⟨D0.steps, D0.nonempty, D0.valid, hSeq_eq ▸ D0.concl_eq⟩
  obtain ⟨D_φ, hdp_φ, hsz_φ⟩ := dag_elim_imp_top D1
  have hB : 2 ≤ n + 2 := by omega
  have hD_dp : D_φ.dagMaxDepth ≤ c₁ * (Nat.log2 (n + 2) + 1) + (c₂ + 64) := by
    have hD1 : D1.dagMaxDepth = D0.dagMaxDepth := rfl
    omega
  have hD_sz : D_φ.dagSize ≤ (n + 2) ^ kD := by
    have hD1 : D1.dagSize = D0.dagSize := rfl
    have hC_pow : 60000 * (cDAGRule + 2000) ≤ (n + 2) ^ cDAGRulePow := cDAGRule_le_pow hB
    have h2 : cDAGRule + 2 ≤ 60000 * (cDAGRule + 2000) := by
      have hle : cDAGRule + 2 ≤ cDAGRule + 2000 := Nat.add_le_add_left (by decide) cDAGRule
      exact Nat.le_trans hle (Nat.le_mul_of_pos_left _ (by decide : 0 < 60000))
    calc D_φ.dagSize ≤ (cDAGRule + 2) * D1.dagSize := hsz_φ
      _ ≤ (n + 2) ^ cDAGRulePow * (n + 2) ^ k :=
          Nat.mul_le_mul (Nat.le_trans h2 hC_pow) (hD1 ▸ hsz0)
      _ = (n + 2) ^ (cDAGRulePow + k) := (Nat.pow_add (n + 2) cDAGRulePow k).symm
      _ ≤ (n + 2) ^ kD := Nat.pow_le_pow_right (by omega)
          (Nat.le_trans (by rw [Nat.add_comm]) (Nat.le_succ (k + cDAGRulePow)))
  let T_tree := dagToTreeFrege D_φ
  have hT_dp : T_tree.treeMaxDepth ≤ D_φ.dagMaxDepth + 2 * Nat.log2 (D_φ.dagSize + 1) + 18 :=
    dagToTreeFrege_depth_le D_φ
  have hT_sz : T_tree.treeSize ≤ 3500 * (D_φ.dagSize + 1) ^ 3 :=
    treeFrege_p_simulates_dagFrege D_φ
  have h1 : D_φ.dagSize + 1 ≤ (n + 2) ^ (kD + 2) := by
    have hpos : 1 ≤ (n + 2) ^ kD := Nat.pow_pos (by omega)
    have h4 : 4 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left hB 2
    have hmul : 2 * (n + 2) ^ kD ≤ (n + 2) ^ (kD + 2) := by
      calc 2 * (n + 2) ^ kD ≤ 4 * (n + 2) ^ kD := by omega
        _ ≤ (n + 2) ^ 2 * (n + 2) ^ kD := Nat.mul_le_mul_right _ h4
        _ = (n + 2) ^ (kD + 2) := by rw [Nat.mul_comm, ← Nat.pow_add]
    omega
  have hT_dp' : T_tree.treeMaxDepth ≤ cT₁ * (Nat.log2 (n + 2) + 1) + cT₂ := by
    have hlog : Nat.log2 (D_φ.dagSize + 1) ≤ (kD + 2) * (Nat.log2 (n + 2) + 1) :=
      Nat.le_trans (nat_log2_mono h1) (nat_log2_pow_le (n + 2) (kD + 2))
    have h2m : 2 * Nat.log2 (D_φ.dagSize + 1) ≤ 2 * (kD + 2) * (Nat.log2 (n + 2) + 1) := by
      calc 2 * Nat.log2 (D_φ.dagSize + 1)
          ≤ 2 * ((kD + 2) * (Nat.log2 (n + 2) + 1)) := Nat.mul_le_mul_left 2 hlog
        _ = 2 * (kD + 2) * (Nat.log2 (n + 2) + 1) := (Nat.mul_assoc 2 _ _).symm
    have hadd : cT₁ * (Nat.log2 (n + 2) + 1) =
        c₁ * (Nat.log2 (n + 2) + 1) + 2 * (kD + 2) * (Nat.log2 (n + 2) + 1) := by
      dsimp only [cT₁]; exact Nat.add_mul _ _ _
    dsimp only [cT₂]; omega
  have hT_sz' : T_tree.treeSize ≤ (n + 2) ^ kT := by
    have hp3 : (D_φ.dagSize + 1) ^ 3 ≤ (n + 2) ^ (3 * (kD + 2)) := by
      calc (D_φ.dagSize + 1) ^ 3 ≤ ((n + 2) ^ (kD + 2)) ^ 3 := Nat.pow_le_pow_left h1 3
        _ = (n + 2) ^ (3 * (kD + 2)) := by rw [← Nat.pow_mul, Nat.mul_comm (kD + 2) 3]
    have h3500 : 3500 ≤ (n + 2) ^ 12 :=
      Nat.le_trans (by decide : 3500 ≤ 2 ^ 12) (Nat.pow_le_pow_left hB 12)
    calc T_tree.treeSize ≤ 3500 * (D_φ.dagSize + 1) ^ 3 := hT_sz
      _ ≤ (n + 2) ^ 12 * (n + 2) ^ (3 * (kD + 2)) := Nat.mul_le_mul h3500 hp3
      _ = (n + 2) ^ kT := by dsimp only [kT]; rw [← Nat.pow_add, Nat.add_comm 12]
  have hG_sz : gDagSize (g0OfDAGFrege D_φ) ≤ (n + 2) ^ kG := by
    have h64 : 64 ≤ (n + 2) ^ 6 :=
      Nat.le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_left hB 6)
    have hsq : D_φ.dagSize ^ 2 ≤ (n + 2) ^ (2 * kD) := by
      calc D_φ.dagSize ^ 2 ≤ ((n + 2) ^ kD) ^ 2 := Nat.pow_le_pow_left hD_sz 2
        _ = (n + 2) ^ (2 * kD) := by rw [← Nat.pow_mul, Nat.mul_comm kD 2]
    calc gDagSize (g0OfDAGFrege D_φ) ≤ 64 * D_φ.dagSize ^ 2 := g0OfDAGFrege_size_le D_φ
      _ ≤ (n + 2) ^ 6 * (n + 2) ^ (2 * kD) := Nat.mul_le_mul h64 hsq
      _ = (n + 2) ^ kG := by dsimp only [kG]; rw [← Nat.pow_add, Nat.add_comm 6]
  exact ⟨⟨D_φ, hD_dp, hD_sz⟩, ⟨T_tree, hT_dp', hT_sz'⟩, ⟨g0OfDAGFrege D_φ, hG_sz⟩⟩

/-- Sentence-level translation for Cook and Morioka's `VNC1TreeRecProof` (`V⁰ + TreeRec`). -/
theorem vnc1TreeRec_sentence_translates_to_poly_frege {φ : SigmaB0Form}
    (π : VNC1TreeRecProof [] [] [.s0 φ]) :
    ∃ c₁ c₂ k cT₁ cT₂ kT kG : Nat, ∀ n : Nat,
      (∃ D_dag : DAGFregeProof (propTranslate n φ),
        D_dag.dagMaxDepth ≤ c₁ * (Nat.log2 (n + 2) + 1) + c₂ ∧
        D_dag.dagSize ≤ (n + 2) ^ k) ∧
      (∃ T_tree : TreeFregeProof (propTranslate n φ),
        T_tree.treeMaxDepth ≤ cT₁ * (Nat.log2 (n + 2) + 1) + cT₂ ∧
        T_tree.treeSize ≤ (n + 2) ^ kT) ∧
      (∃ G_0 : GDAGProof 0 [] [bformToQForm (propTranslate n φ)],
        gDagSize G_0 ≤ (n + 2) ^ kG) :=
  vnc1_sentence_translates_to_poly_frege (vnc1TreeRec_to_vnc1 π)

/-- **Lower-Bound Transfer (`G_0` Superpolynomial Lower Bound ⇒ `VNC¹` Unprovability):**
if the quantifier-free `QForm` translation `bformToQForm ‖φ‖_n` requires superpolynomial `G_0`
(`GDAGProof 0`) proof size, then neither `VNC1Proof` nor `VNC1TreeRecProof` proves `[] ⇒ [.s0 φ]`. -/
theorem g0_superpoly_lb_implies_vnc1_unprovable (φ : SigmaB0Form)
    (hlb : ∀ k : Nat, ∃ n : Nat,
      ∀ G_0 : GDAGProof 0 [] [bformToQForm (propTranslate n φ)], (n + 2) ^ k < gDagSize G_0) :
    IsEmpty (VNC1Proof [] [] [.s0 φ]) ∧ IsEmpty (VNC1TreeRecProof [] [] [.s0 φ]) := by
  have h1 : IsEmpty (VNC1Proof [] [] [.s0 φ]) := by
    refine ⟨fun π => ?_⟩
    obtain ⟨_, _, _, _, _, _, kG, h⟩ := vnc1_sentence_translates_to_poly_frege π
    obtain ⟨n, hgt⟩ := hlb kG
    obtain ⟨G_0, hle⟩ := (h n).2.2
    exact Nat.not_lt_of_ge hle (hgt G_0)
  exact ⟨h1, ⟨fun π => h1.false (vnc1TreeRec_to_vnc1 π)⟩⟩

/-! ## Section 4: Converse Soundness / Reflection Bridge (`VNC¹ ↔ Frege / G_0`) -/

/-- **Cook–Morioka `VNC¹ ↔ Frege / G_0` Correspondence (`cook_morioka_vnc1_frege_correspondence`):**
unifies both directions of the bounded-arithmetic ↔ propositional proof-complexity correspondence:
1. **Forward translation (`VNC¹ → NC¹-Frege / Frege / G_0`):** every `VNC1TreeRecProof` and
   `VNC1Proof` sentence `[] ⇒ [.s0 φ]` translates constructively to polynomial-size,
   `O(log n)`-depth `DAGFregeProof` and `TreeFregeProof` families and polynomial-size `G_0`
   (`GDAGProof 0`) derivations of `‖φ‖_n`;
2. **Converse reflection (`VNC¹ ⊢ RFN(NC¹-Frege / Frege)`):** `VNC¹` internally proves the
   reflection principle for both logarithmic-depth `NC¹`-Frege and unrestricted propositional
   Frege, and semantic CNF soundness follows directly via `VNC¹` soundness;
3. **`NC¹`-Frege self-reflection and `G_0 ≡_p Frege ≡_p TreeFrege ≡_p NC¹-Frege`:** the
   propositional proof systems corresponding to `VNC¹` are mutually `p`-equivalent. -/
theorem cook_morioka_vnc1_frege_correspondence :
    -- (1) Forward translation from both `V⁰ + TreeRec` and `V⁰ + BFV` into `NC¹-Frege`, `TreeFrege`, `G_0`
    ((∀ {φ : SigmaB0Form}, VNC1TreeRecProof [] [] [.s0 φ] →
        ∃ c₁ c₂ k cT₁ cT₂ kT kG : Nat, ∀ n : Nat,
          (∃ D_dag : DAGFregeProof (propTranslate n φ),
            D_dag.dagMaxDepth ≤ c₁ * (Nat.log2 (n + 2) + 1) + c₂ ∧
            D_dag.dagSize ≤ (n + 2) ^ k) ∧
          (∃ T_tree : TreeFregeProof (propTranslate n φ),
            T_tree.treeMaxDepth ≤ cT₁ * (Nat.log2 (n + 2) + 1) + cT₂ ∧
            T_tree.treeSize ≤ (n + 2) ^ kT) ∧
          (∃ G_0 : GDAGProof 0 [] [bformToQForm (propTranslate n φ)],
            gDagSize G_0 ≤ (n + 2) ^ kG)) ∧
     (∀ {φ : SigmaB0Form}, VNC1Proof [] [] [.s0 φ] →
        ∃ c₁ c₂ k cT₁ cT₂ kT kG : Nat, ∀ n : Nat,
          (∃ D_dag : DAGFregeProof (propTranslate n φ),
            D_dag.dagMaxDepth ≤ c₁ * (Nat.log2 (n + 2) + 1) + c₂ ∧
            D_dag.dagSize ≤ (n + 2) ^ k) ∧
          (∃ T_tree : TreeFregeProof (propTranslate n φ),
            T_tree.treeMaxDepth ≤ cT₁ * (Nat.log2 (n + 2) + 1) + cT₂ ∧
            T_tree.treeSize ≤ (n + 2) ^ kT) ∧
          (∃ G_0 : GDAGProof 0 [] [bformToQForm (propTranslate n φ)],
            gDagSize G_0 ≤ (n + 2) ^ kG))) ∧
    -- (2) Converse reflection `VNC¹ ⊢ RFN(NC¹-Frege / Frege)` & soundness via `VNC¹`
    (Nonempty (VNC1Proof nc1LenCtx [nc1ValidCode, PNP.VTC0PKTReflection.pktSatCNF] []) ∧
     Nonempty (VNC1Proof nc1LenCtx [nc1ValidCode] [.s0 (.neg PNP.VTC0PKTReflection.pktSatCNF)]) ∧
     (∀ {C₁ C₂ n : Nat} {cnf : CNF n},
       (logDepthFregeCNFSystem C₁ C₂).Proof cnf → cnf.Unsatisfiable) ∧
     (∀ {n : Nat} {cnf : CNF n},
       (dagFregeCNFSystem.Proof cnf → cnf.Unsatisfiable) ∧
       (treeFregeCNFSystem.Proof cnf → cnf.Unsatisfiable))) ∧
    -- (3) `G_0 ≡_p Frege` and `NC¹-Frege` self-reflection / `p`-equivalence
    (((∀ {n : Nat} {cnf : CNF n} (π : PNP.BoundedDepthFregeAndInterpolation.FregeProof cnf),
        ∃ p : GDAGProof 0
            (cnf.map (fun c => fregeToQForm (PNP.BoundedDepthFregeAndInterpolation.clauseToFrege c))) [],
          gDagStepCount p ≤ 13 * π.size + 2) ∧
      (∀ {n : Nat} {cnf : CNF n}
        (π : GDAGProof 0
            (cnf.map (fun c => fregeToQForm (PNP.BoundedDepthFregeAndInterpolation.clauseToFrege c))) []),
        ∃ p : PNP.BoundedDepthFregeAndInterpolation.FregeProof cnf,
          p.size ≤ 5 * g0SchemaMax * (gDagSize π + cnf.length + 1) + g0SchemaMax + 1)) ∧
     (∀ C₁ C₂ : Nat, PSimulates dagFregeCNFSystem (logDepthFregeCNFSystem C₁ C₂)) ∧
     (∀ {φ : BForm} (π : DAGFregeProof φ),
        ∃ G_0 : GDAGProof 0 [] [bformToQForm φ],
          gDagStepCount G_0 ≤ 16 * π.steps.length + 2 ∧
          gDagSize G_0 ≤ 64 * π.dagSize ^ 2)) :=
  ⟨⟨fun π => vnc1TreeRec_sentence_translates_to_poly_frege π,
    fun π => vnc1_sentence_translates_to_poly_frege π⟩,
   ⟨⟨PNP.VNC1FregeReflection.vnc1_proves_frege_reflection⟩,
    ⟨PNP.VNC1FregeReflection.vnc1_proves_frege_reflection_imp⟩,
    fun π => PNP.VNC1FregeReflection.nc1_frege_refutation_sound_via_vnc1_rfn π,
    fun {_ _} => PNP.VNC1FregeReflection.frege_refutation_sound_via_vnc1_rfn⟩,
   ⟨⟨g0_p_equiv_ef_frege.2.1, g0_p_equiv_ef_frege.2.2.2⟩,
    nc1_frege_self_reflection.2.1,
    fun π => ⟨g0OfDAGFrege π, g0OfDAGFrege_steps_le π, g0OfDAGFrege_size_le π⟩⟩⟩

end PNP.CookMoriokaVNC1
