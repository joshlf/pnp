/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TreeContractionAndRakeCompressCore
import PNP.BFVPNC1Completeness

/-!
# Buss (1993) Deterministic `O(log n)`-Round Parallel Tree-Contraction Formula Evaluation (`BFVP`)

This module formalizes Samuel R. Buss's (1993) deterministic parallel tree-contraction algorithm
for the Boolean Formula Value Problem (`BFVP`) over arbitrary (possibly completely unbalanced,
linear-depth) Boolean formulas, and compiles the unrolled parallel `RAKE`/`COMPRESS` trace
directly into an explicit linear-size, `O(log N)`-depth bounded fan-in-2 Boolean circuit:

1. **Deterministic Parallel Tree-Contraction Evaluator (`Section 1`):**
   - `evalByTreeContraction ρ F` executes `rakeCompressRounds F.size = 3 * Nat.log2 F.size + 3`
     parallel `COMPRESS` + `RAKE` rounds on `ofBoolFormula ρ F` and reads the resulting leaf.
   - Proves exact semantic correctness (`evalByTreeContraction_eq_eval`), exact logarithmic round
     count (`evalByTreeContraction_rounds_le_log`), linear total work `≤ 7 * F.size + 3`
     (`evalByTreeContraction_work_le_linear`), and an explicit linear-depth caterpillar witness
     (`caterpillarFormula`) of depth `N` evaluated in `≤ 3 * Nat.log2 (2 * N + 1) + 3` rounds.
2. **Direct Linear-Size `O(log N)`-Depth Circuit Compiler (`Section 2`):**
   - Represents wire-labeled contraction states as `WireTree := BinTree Nat (Nat × Nat)` whose
     leaves carry Boolean wire IDs and whose unary nodes carry 2-bit `LinearSummary` wire pairs.
   - `emitInitTree`, `emitCompressStep`, `emitRakeStep`, and `emitRakeCompressIter` compile each
     parallel round directly into acyclic bounded fan-in-2 `NC2Gate`s (depth `+ 4` per round,
     exact telescoping gate count `≤ 8 * (|T_r| - |T_{r+1}|)` per round).
   - `treeContractionToNC1Circuit n F : NC2Circuit` achieves exact semantics
     `C.eval x = bfvpEvalWord x F`, exact logarithmic depth `C.depth ≤ 12 * Nat.log2 F.size + 12`,
     and strictly linear gate count `C.gates.length ≤ 10 * F.size`
     (`treeContractionToNC1Circuit_spec`).
   - `treeContractionToNC1Formula F : NC1Formula` unwinds `treeContractionToNC1Circuit` into an
     explicit `O(log |F|)`-depth, `poly(|F|)`-size `NC1Formula` (`≤ 2 ^ 14 * (F.size + 1) ^ 12`).
3. **`BFVP ∈ NC¹ = ALOGTIME` & Bridge to Published `FormulaEval` Infrastructure (`Section 3`):**
   - Unconditionally proves `bfvp_in_nc1_via_tree_contraction`: every language computed by a
     polynomial-size family of arbitrary unbalanced Boolean formulas lies in
     `InLogDepthCircuit`, `InAlogtime`, and `InNC1`, and reduces to `bfvpWord` via both
     `ProjReduces` and `NC1Reduces`.
   - Proves exact agreement with `PNP.BussFormulaPebbling` (`bussToCircuit`, `bussToNC1Formula`,
     `bussEvalGame`), `PNP.SpiraFormulaBalancing` (`spiraBalance`), and `PNP.AlogtimeAndBFVP`
     (`bfvpWord`, `bfvp_is_nc1_complete`).

## Primary References

- S. R. Buss, *Algorithms for Boolean formula evaluation and for tree contraction*, in
  *Arithmetic, Proof Theory, and Computational Complexity* (P. Clote & J. Krajíček, eds.),
  Oxford University Press, 1993, pp. 96–115.
- G. L. Miller and J. H. Reif, *Parallel tree contraction and its application*, FOCS 1985.
- S. R. Buss, *The Boolean formula value problem is in ALOGTIME*, STOC 1987, pp. 123–131.
- W. L. Ruzzo, *On uniform circuit complexity*, JCSS 22(3):365–383, 1981.

All definitions are computable and all proofs rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.BussTreeContractionEval

open PNP.OracleCircuit (Word lookup)
open PNP.SecondOrderBoundedArith (NC1Formula InNC1)
open PNP.VLVNLSecondOrder (NC2Gate NC2Circuit nc2EvalGates nc2Depths nc2MaxDepth nc2GateDepth
  nc2GatesValid nc2EvalGates_lookup_mono nc2EvalGates_lookup_last nc2Depths_getD_mono
  nc2Depths_getD_last nc2MaxDepth_le_of_bound)
open PNP.AlogtimeAndBFVP (BoolFormula bfvpEval bfvpEvalWord InAlogtime InLogDepthCircuit
  inLogDepthCircuit_iff_inAlogtime inAlogtime_iff_inNC1 nc2GatesValid_append_one
  nc2Depths_getD_le_maxDepth nc2CircuitToAltTree altTreeToNC1Formula unwindNC2WireToAltTree_spec
  valid_altTreeToNC1Formula depth_altTreeToNC1Formula size_altTreeToNC1Formula_le
  eval_altTreeToNC1Formula bfvpWord ProjReduces NC1Reduces bfvp_is_nc1_complete)
open PNP.BussFormulaPebbling (nat_log2_poly_le emitMux emitMux_spec emitCompose emitCompose_spec
  bussToCircuit bussToNC1Formula bussEvalGame buss_unbalanced_formula_to_log_depth_circuit
  eval_bussEvalGame)
open PNP.SpiraFormulaBalancing (spiraBalance bEval_spiraBalance)
open PNP.TreeContraction

/-! ## Section 1: Deterministic `O(log N)`-Round Tree-Contraction Formula Evaluation -/

/-- Evaluate an arbitrary (possibly unbalanced) `BoolFormula` under assignment `ρ` by running
`rakeCompressRounds F.size = 3 * Nat.log2 F.size + 3` parallel `COMPRESS` + `RAKE` rounds. -/
def evalByTreeContraction (ρ : Nat → Bool) (F : BoolFormula) : Bool :=
  (rakeCompressIter boolAlg (rakeCompressRounds F.size) (ofBoolFormula ρ F)).rootVal false

/-- Evaluate a `BoolFormula` on an input word `x : Word` via parallel tree contraction. -/
def evalByTreeContractionWord (x : Word) (F : BoolFormula) : Bool :=
  evalByTreeContraction (lookup x) F

/-- **Exact Correctness of Tree-Contraction Evaluation (`evalByTreeContraction_eq_eval`):**
For every assignment `ρ` and every Boolean formula `F`, `evalByTreeContraction ρ F = bfvpEval ρ F`. -/
theorem evalByTreeContraction_eq_eval (ρ : Nat → Bool) (F : BoolFormula) :
    evalByTreeContraction ρ F = bfvpEval ρ F := by
  dsimp only [evalByTreeContraction]
  have hleaf := rakeCompress_bool_terminates_leaf (ofBoolFormula ρ F)
    (by rw [size_ofBoolFormula])
  rw [hleaf, BinTree.rootVal, eval_ofBoolFormula]

/-- Exact word-level evaluation correctness for `evalByTreeContractionWord`. -/
theorem evalByTreeContractionWord_eq (x : Word) (F : BoolFormula) :
    evalByTreeContractionWord x F = bfvpEvalWord x F :=
  evalByTreeContraction_eq_eval (lookup x) F

/-- **Logarithmic Round Bound (`evalByTreeContraction_rounds_le_log`):**
Parallel tree contraction evaluates any formula `F` of size `N` in at most `3 * Nat.log2 N + 3`
parallel rounds, reaching a single `.leaf (bfvpEval ρ F)`. -/
theorem evalByTreeContraction_rounds_le_log (ρ : Nat → Bool) (F : BoolFormula) :
    rakeCompressRounds F.size ≤ 3 * Nat.log2 F.size + 3 ∧
    rakeCompressIter boolAlg (rakeCompressRounds F.size) (ofBoolFormula ρ F) =
      .leaf (bfvpEval ρ F) := by
  refine ⟨Nat.le_refl _, ?_⟩
  have hleaf := rakeCompress_bool_terminates_leaf (ofBoolFormula ρ F)
    (by rw [size_ofBoolFormula])
  rw [hleaf, eval_ofBoolFormula]

/-- **Linear Total Work Bound (`evalByTreeContraction_work_le_linear`):**
Across all `3 * Nat.log2 F.size + 3` parallel rounds, total node work on `ofBoolFormula ρ F`
is strictly linear (`≤ 7 * F.size + 3`). -/
theorem evalByTreeContraction_work_le_linear (ρ : Nat → Bool) (F : BoolFormula) :
    rakeCompressTotalWork boolAlg (rakeCompressRounds F.size) (ofBoolFormula ρ F) ≤
      7 * F.size + 3 := by
  have h := rakeCompressTotalWork_le boolAlg (ofBoolFormula ρ F)
  simpa only [size_ofBoolFormula] using h

/-- Explicit maximally unbalanced right-leaning caterpillar formula of depth `n` and size
`2 * n + 1` (alternating conjunctions and disjunctions of variables `0 .. n`). -/
def caterpillarFormula : Nat → BoolFormula
  | 0 => .var 0
  | n + 1 =>
      if n % 2 = 0 then .and (.var (n + 1)) (caterpillarFormula n)
      else .or (.var (n + 1)) (caterpillarFormula n)

/-- Exact size of `caterpillarFormula n` is `2 * n + 1`. -/
theorem caterpillarFormula_size : ∀ n : Nat, (caterpillarFormula n).size = 2 * n + 1
  | 0 => rfl
  | n + 1 => by
      dsimp only [caterpillarFormula]
      split <;> dsimp only [BoolFormula.size] <;> rw [caterpillarFormula_size n] <;> omega

/-- Exact depth of `caterpillarFormula n` is linear (`= n`). -/
theorem caterpillarFormula_depth : ∀ n : Nat, (caterpillarFormula n).depth = n
  | 0 => rfl
  | n + 1 => by
      dsimp only [caterpillarFormula]
      split <;> dsimp only [BoolFormula.depth] <;> rw [caterpillarFormula_depth n] <;> omega

/-- Well-formedness of `caterpillarFormula n` over `n + 1` input variables. -/
theorem caterpillarFormula_valid : ∀ n : Nat, (caterpillarFormula n).WellFormed (n + 1)
  | 0 => by dsimp only [BoolFormula.WellFormed, caterpillarFormula, BoolFormula.valid]; decide
  | n + 1 => by
      have hmono : ∀ (m k : Nat) (F : BoolFormula), m ≤ k → F.valid m = true → F.valid k = true := by
        intro m k F hmk
        induction F with
        | const _ => intro _; rfl
        | var idx => intro h; simp only [BoolFormula.valid, decide_eq_true_eq] at h ⊢; omega
        | not f ih => exact ih
        | and l r ihl ihr | or l r ihl ihr =>
            intro h
            simp only [BoolFormula.valid, Bool.and_eq_true] at h ⊢
            exact ⟨ihl h.1, ihr h.2⟩
      have ih := hmono (n + 1) (n + 2) (caterpillarFormula n) (by omega) (caterpillarFormula_valid n)
      dsimp only [BoolFormula.WellFormed, caterpillarFormula]
      split <;> simp only [BoolFormula.valid, decide_eq_true_eq, Bool.and_eq_true]
      · exact ⟨by omega, ih⟩
      · exact ⟨by omega, ih⟩

/-- Parallel tree contraction evaluates the depth-`n` linear caterpillar `caterpillarFormula n`
in `3 * Nat.log2 (2 * n + 1) + 3` rounds and linear work `≤ 14 * n + 10`. -/
theorem caterpillar_eval_log_rounds (ρ : Nat → Bool) (n : Nat) :
    (caterpillarFormula n).depth = n ∧
    evalByTreeContraction ρ (caterpillarFormula n) = bfvpEval ρ (caterpillarFormula n) ∧
    rakeCompressRounds (caterpillarFormula n).size = 3 * Nat.log2 (2 * n + 1) + 3 ∧
    rakeCompressTotalWork boolAlg (rakeCompressRounds (caterpillarFormula n).size)
      (ofBoolFormula ρ (caterpillarFormula n)) ≤ 14 * n + 10 := by
  have hsz := caterpillarFormula_size n
  have hwk := evalByTreeContraction_work_le_linear ρ (caterpillarFormula n)
  refine ⟨caterpillarFormula_depth n, evalByTreeContraction_eq_eval ρ _,
    by rw [hsz]; rfl, ?_⟩
  omega

/-! ## Section 2: Direct Linear-Size `O(log N)`-Depth Circuit Compiler -/

/-- A binary expression tree whose leaves carry circuit wire IDs `Nat` and whose unary summary
nodes carry 2-bit wire pairs `(wFalse, wTrue) : Nat × Nat`. -/
abbrev WireTree : Type := BinTree Nat (Nat × Nat)

/-- All wire indices referenced in a `WireTree` are strictly less than `n`. -/
def wireTreeValid (n : Nat) : WireTree → Prop
  | .leaf w => w < n
  | .unary p t => p.1 < n ∧ p.2 < n ∧ wireTreeValid n t
  | .node _ l r => wireTreeValid n l ∧ wireTreeValid n r

/-- Monotonicity of `wireTreeValid` under buffer growth. -/
theorem wireTreeValid_mono {m n : Nat} (hmn : m ≤ n) :
    ∀ {T : WireTree}, wireTreeValid m T → wireTreeValid n T
  | .leaf _, h => Nat.lt_of_lt_of_le h hmn
  | .unary _ _, ⟨h1, h2, ht⟩ =>
      ⟨Nat.lt_of_lt_of_le h1 hmn, Nat.lt_of_lt_of_le h2 hmn, wireTreeValid_mono hmn ht⟩
  | .node _ _ _, ⟨hl, hr⟩ => ⟨wireTreeValid_mono hmn hl, wireTreeValid_mono hmn hr⟩

/-- All wire indices referenced in a `WireTree` have circuit depth at most `D` under `ds`. -/
def wireTreeDepthLe (ds : List Nat) (D : Nat) : WireTree → Prop
  | .leaf w => ds.getD w 0 ≤ D
  | .unary p t => ds.getD p.1 0 ≤ D ∧ ds.getD p.2 0 ≤ D ∧ wireTreeDepthLe ds D t
  | .node _ l r => wireTreeDepthLe ds D l ∧ wireTreeDepthLe ds D r

/-- Monotonicity of `wireTreeDepthLe` under larger depth bounds. -/
theorem wireTreeDepthLe_monoBound {ds : List Nat} {D₁ D₂ : Nat} (hD : D₁ ≤ D₂) :
    ∀ {T : WireTree}, wireTreeDepthLe ds D₁ T → wireTreeDepthLe ds D₂ T
  | .leaf _, h => Nat.le_trans h hD
  | .unary _ _, ⟨h1, h2, ht⟩ =>
      ⟨Nat.le_trans h1 hD, Nat.le_trans h2 hD, wireTreeDepthLe_monoBound hD ht⟩
  | .node _ _ _, ⟨hl, hr⟩ => ⟨wireTreeDepthLe_monoBound hD hl, wireTreeDepthLe_monoBound hD hr⟩

/-- Monotonicity of `wireTreeDepthLe` when gates are appended to `buf`. -/
theorem wireTreeDepthLe_append {buf sfx : List NC2Gate} {D : Nat} :
    ∀ {T : WireTree}, wireTreeValid buf.length T → wireTreeDepthLe (nc2Depths buf) D T →
      wireTreeDepthLe (nc2Depths (buf ++ sfx)) D T
  | .leaf w, hv, hd => by
      dsimp only [wireTreeDepthLe] at hd ⊢
      rw [nc2Depths_getD_mono buf sfx hv]; exact hd
  | .unary p _, ⟨h1, h2, hvt⟩, ⟨d1, d2, hdt⟩ =>
      ⟨by rw [nc2Depths_getD_mono buf sfx h1]; exact d1,
       by rw [nc2Depths_getD_mono buf sfx h2]; exact d2,
       wireTreeDepthLe_append hvt hdt⟩
  | .node _ _ _, ⟨hvl, hvr⟩, ⟨hdl, hdr⟩ =>
      ⟨wireTreeDepthLe_append hvl hdl, wireTreeDepthLe_append hvr hdr⟩

/-- Semantic interpretation of a `WireTree` under input word `x` and gate buffer `buf`,
producing a ground `BinTree Bool LinearSummary`. -/
def wireTreeEval (x : Word) (buf : List NC2Gate) (T : WireTree) :
    BinTree Bool LinearSummary :=
  let vals := nc2EvalGates x buf []
  T.mapLabels (fun w => lookup vals w) (fun p => ⟨lookup vals p.1, lookup vals p.2⟩)

/-- Appending additional gates to `buf` preserves `wireTreeEval` on any valid `WireTree`. -/
theorem wireTreeEval_append (x : Word) (buf sfx : List NC2Gate) :
    ∀ {T : WireTree}, wireTreeValid buf.length T →
      wireTreeEval x (buf ++ sfx) T = wireTreeEval x buf T
  | .leaf w, hv => by
      dsimp only [wireTreeEval, BinTree.mapLabels]
      rw [nc2EvalGates_lookup_mono x buf sfx hv]
  | .unary p t, ⟨h1, h2, hvt⟩ => by
      dsimp only [wireTreeEval, BinTree.mapLabels]
      rw [nc2EvalGates_lookup_mono x buf sfx h1, nc2EvalGates_lookup_mono x buf sfx h2]
      exact congrArg (BinTree.unary _) (wireTreeEval_append x buf sfx hvt)
  | .node op l r, ⟨hvl, hvr⟩ => by
      dsimp only [wireTreeEval, BinTree.mapLabels]
      exact congrArg₂ (BinTree.node op)
        (wireTreeEval_append x buf sfx hvl) (wireTreeEval_append x buf sfx hvr)

/-- Helper: appending a single valid gate to `buf` preserves validity and bounds the new wire. -/
private theorem append_gate_props {vc : Nat} (buf : List NC2Gate) (g : NC2Gate)
    (hvb : nc2GatesValid vc buf) (hvg : g.valid vc buf.length = true) :
    let buf' := buf ++ [g]
    buf'.length = buf.length + 1 ∧
    buf.length < buf'.length ∧
    nc2GatesValid vc buf' ∧
    (nc2Depths buf').getD buf.length 0 = nc2GateDepth (nc2Depths buf) g ∧
    (∀ x : Word, lookup (nc2EvalGates x buf' []) buf.length =
      g.eval x (nc2EvalGates x buf [])) := by
  refine ⟨by simp, by simp, nc2GatesValid_append_one buf g hvb hvg,
    nc2Depths_getD_last buf g, fun x => nc2EvalGates_lookup_last x buf g⟩

/-- Emit initial depth-`0` leaf and negation-summary wires for a `BoolFormula`, producing
a `WireTree` of identical topology to `ofBoolFormula`. -/
def emitInitTree (buf : List NC2Gate) : BoolFormula → List NC2Gate × WireTree
  | .const b => (buf ++ [.const b], .leaf buf.length)
  | .var idx => (buf ++ [.input idx], .leaf buf.length)
  | .not f =>
      let wT := buf.length
      let wF := buf.length + 1
      let buf₁ := buf ++ [.const true, .const false]
      let (buf₂, t) := emitInitTree buf₁ f
      (buf₂, .unary (wT, wF) t)
  | .and l r =>
      let (buf₁, tl) := emitInitTree buf l
      let (buf₂, tr) := emitInitTree buf₁ r
      (buf₂, .node .andOp tl tr)
  | .or l r =>
      let (buf₁, tl) := emitInitTree buf l
      let (buf₂, tr) := emitInitTree buf₁ r
      (buf₂, .node .orOp tl tr)

/-- Specification of `emitInitTree`: appends `≤ 2 * F.size` valid depth-`0` gates and produces a
valid `WireTree` whose size equals `F.size` and whose semantics match `ofBoolFormula (lookup x) F`. -/
theorem emitInitTree_spec {vc : Nat} :
    ∀ (F : BoolFormula) (buf : List NC2Gate),
      nc2GatesValid vc buf → F.valid vc = true →
      let res := emitInitTree buf F
      (∃ sfx, res.1 = buf ++ sfx) ∧
      res.1.length ≤ buf.length + 2 * F.size ∧
      res.2.size = F.size ∧
      nc2GatesValid vc res.1 ∧
      wireTreeValid res.1.length res.2 ∧
      wireTreeDepthLe (nc2Depths res.1) 0 res.2 ∧
      (∀ w, buf.length ≤ w → w < res.1.length → (nc2Depths res.1).getD w 0 = 0) ∧
      (∀ x : Word, wireTreeEval x res.1 res.2 = ofBoolFormula (lookup x) F)
  | .const b, buf, hvb, _ => by
      have hp := append_gate_props buf (.const b) hvb (by simp [NC2Gate.valid])
      refine ⟨⟨[.const b], rfl⟩, by dsimp only [emitInitTree, BoolFormula.size]; simp, rfl,
        hp.2.2.1, hp.2.1, ?_, ?_, ?_⟩
      · dsimp only [emitInitTree, wireTreeDepthLe]; rw [hp.2.2.2.1]; rfl
      · intro w hw1 hw2
        dsimp only [emitInitTree] at hw2 ⊢
        rw [List.length_append, List.length_singleton] at hw2
        have heq : w = buf.length := by omega
        subst heq; exact hp.2.2.2.1
      · intro x
        dsimp only [emitInitTree, wireTreeEval, BinTree.mapLabels, ofBoolFormula]
        rw [hp.2.2.2.2 x]; rfl
  | .var idx, buf, hvb, hv => by
      simp only [BoolFormula.valid, decide_eq_true_eq] at hv
      have hp := append_gate_props buf (.input idx) hvb (by simp [NC2Gate.valid, hv])
      refine ⟨⟨[.input idx], rfl⟩, by dsimp only [emitInitTree, BoolFormula.size]; simp, rfl,
        hp.2.2.1, hp.2.1, ?_, ?_, ?_⟩
      · dsimp only [emitInitTree, wireTreeDepthLe]; rw [hp.2.2.2.1]; rfl
      · intro w hw1 hw2
        dsimp only [emitInitTree] at hw2 ⊢
        rw [List.length_append, List.length_singleton] at hw2
        have heq : w = buf.length := by omega
        subst heq; exact hp.2.2.2.1
      · intro x
        dsimp only [emitInitTree, wireTreeEval, BinTree.mapLabels, ofBoolFormula]
        rw [hp.2.2.2.2 x]; rfl
  | .not f, buf, hvb, hv => by
      let b1 := buf ++ [.const true]
      let b2 := b1 ++ [.const false]
      have hb2_eq : buf ++ [.const true, .const false] = b2 := by
        simp [b2, b1, List.append_assoc]
      have hp1 := append_gate_props buf (.const true) hvb (by simp [NC2Gate.valid])
      have hp2 := append_gate_props b1 (.const false) hp1.2.2.1 (by simp [NC2Gate.valid])
      have sp := emitInitTree_spec f b2 hp2.2.2.1 hv
      generalize hr : emitInitTree b2 f = res at sp
      rcases sp with ⟨⟨sfx, hbuf⟩, hlen, hsz, hval, htv, htd, hwd, hev⟩
      have hres : emitInitTree buf (.not f) = (res.1, .unary (buf.length, buf.length + 1) res.2) := by
        dsimp only [emitInitTree]; rw [hb2_eq, hr]
      rw [hres]
      have hlen1 : b1.length = buf.length + 1 := hp1.1
      have hlen2 : b2.length = buf.length + 2 := by rw [hp2.1, hlen1]
      have hb2_le : b2.length ≤ res.1.length := by rw [hbuf]; simp
      have hwT : buf.length < b2.length := by omega
      have hwF : buf.length + 1 < b2.length := by omega
      have hdT : (nc2Depths b2).getD buf.length 0 = 0 := by
        dsimp only [b2]; rw [nc2Depths_getD_mono b1 [.const false] hp1.2.1]; exact hp1.2.2.2.1
      have hdF : (nc2Depths b2).getD (buf.length + 1) 0 = 0 := by
        rw [← hlen1]; exact hp2.2.2.2.1
      refine ⟨⟨[.const true, .const false] ++ sfx, by
          dsimp only; rw [hbuf, ← hb2_eq, List.append_assoc]⟩,
        by dsimp only [BoolFormula.size]; omega,
        by dsimp only [BinTree.size, BoolFormula.size]; omega,
        hval, ⟨by dsimp only; omega, by dsimp only; omega, htv⟩,
        ⟨by dsimp only; rw [hbuf, nc2Depths_getD_mono b2 sfx hwT, hdT],
         by dsimp only; rw [hbuf, nc2Depths_getD_mono b2 sfx hwF, hdF],
         htd⟩, ?_, ?_⟩
      · intro w hw1 hw2
        dsimp only at hw2 ⊢
        if hlt : w < b2.length then
          rw [hbuf, nc2Depths_getD_mono b2 sfx hlt]
          have hcases : w = buf.length ∨ w = buf.length + 1 := by omega
          rcases hcases with rfl | rfl
          · exact hdT
          · exact hdF
        else
          exact hwd w (by omega) hw2
      · intro x
        dsimp only [wireTreeEval, BinTree.mapLabels, ofBoolFormula]
        have hT_val : lookup (nc2EvalGates x res.1 []) buf.length = true := by
          rw [hbuf, nc2EvalGates_lookup_mono x b2 sfx hwT]
          dsimp only [b2]
          rw [nc2EvalGates_lookup_mono x b1 [.const false] hp1.2.1, hp1.2.2.2.2 x]; rfl
        have hF_val : lookup (nc2EvalGates x res.1 []) (buf.length + 1) = false := by
          rw [hbuf, nc2EvalGates_lookup_mono x b2 sfx hwF, ← hlen1, hp2.2.2.2.2 x]; rfl
        rw [hT_val, hF_val]
        exact congrArg (BinTree.unary LinearSummary.neg) (hev x)
  | .and l r, buf, hvb, hv => by
      simp only [BoolFormula.valid, Bool.and_eq_true] at hv
      have spL := emitInitTree_spec l buf hvb hv.1
      generalize hrL : emitInitTree buf l = resL at spL
      rcases spL with ⟨⟨sfxL, hbufL⟩, hlenL, hszL, hvalL, htvL, htdL, hwdL, hevL⟩
      have spR := emitInitTree_spec r resL.1 hvalL hv.2
      generalize hrR : emitInitTree resL.1 r = resR at spR
      rcases spR with ⟨⟨sfxR, hbufR⟩, hlenR, hszR, hvalR, htvR, htdR, hwdR, hevR⟩
      have hres : emitInitTree buf (.and l r) = (resR.1, .node .andOp resL.2 resR.2) := by
        dsimp only [emitInitTree]; rw [hrL, hrR]
      rw [hres]
      have hL_le : resL.1.length ≤ resR.1.length := by rw [hbufR, List.length_append]; omega
      refine ⟨⟨sfxL ++ sfxR, by dsimp only; rw [hbufR, hbufL, List.append_assoc]⟩,
        by dsimp only [BoolFormula.size]; omega,
        by dsimp only [BinTree.size, BoolFormula.size]; omega,
        hvalR, ⟨wireTreeValid_mono hL_le htvL, htvR⟩,
        ⟨by rw [hbufR]; exact wireTreeDepthLe_append htvL htdL, htdR⟩, ?_, ?_⟩
      · intro w hw1 hw2
        dsimp only at hw2 ⊢
        if hlt : w < resL.1.length then
          rw [hbufR, nc2Depths_getD_mono resL.1 sfxR hlt]; exact hwdL w hw1 hlt
        else
          exact hwdR w (by omega) hw2
      · intro x
        dsimp only [wireTreeEval, BinTree.mapLabels, ofBoolFormula]
        have hL_eq : wireTreeEval x resR.1 resL.2 = ofBoolFormula (lookup x) l := by
          rw [hbufR, wireTreeEval_append x resL.1 sfxR htvL, hevL x]
        exact congrArg₂ (BinTree.node .andOp) hL_eq (hevR x)
  | .or l r, buf, hvb, hv => by
      simp only [BoolFormula.valid, Bool.and_eq_true] at hv
      have spL := emitInitTree_spec l buf hvb hv.1
      generalize hrL : emitInitTree buf l = resL at spL
      rcases spL with ⟨⟨sfxL, hbufL⟩, hlenL, hszL, hvalL, htvL, htdL, hwdL, hevL⟩
      have spR := emitInitTree_spec r resL.1 hvalL hv.2
      generalize hrR : emitInitTree resL.1 r = resR at spR
      rcases spR with ⟨⟨sfxR, hbufR⟩, hlenR, hszR, hvalR, htvR, htdR, hwdR, hevR⟩
      have hres : emitInitTree buf (.or l r) = (resR.1, .node .orOp resL.2 resR.2) := by
        dsimp only [emitInitTree]; rw [hrL, hrR]
      rw [hres]
      have hL_le : resL.1.length ≤ resR.1.length := by rw [hbufR, List.length_append]; omega
      refine ⟨⟨sfxL ++ sfxR, by dsimp only; rw [hbufR, hbufL, List.append_assoc]⟩,
        by dsimp only [BoolFormula.size]; omega,
        by dsimp only [BinTree.size, BoolFormula.size]; omega,
        hvalR, ⟨wireTreeValid_mono hL_le htvL, htvR⟩,
        ⟨by rw [hbufR]; exact wireTreeDepthLe_append htvL htdL, htdR⟩, ?_, ?_⟩
      · intro w hw1 hw2
        dsimp only at hw2 ⊢
        if hlt : w < resL.1.length then
          rw [hbufR, nc2Depths_getD_mono resL.1 sfxR hlt]; exact hwdL w hw1 hlt
        else
          exact hwdR w (by omega) hw2
      · intro x
        dsimp only [wireTreeEval, BinTree.mapLabels, ofBoolFormula]
        have hL_eq : wireTreeEval x resR.1 resL.2 = ofBoolFormula (lookup x) l := by
          rw [hbufR, wireTreeEval_append x resL.1 sfxR htvL, hevL x]
        exact congrArg₂ (BinTree.node .orOp) hL_eq (hevR x)

/-- Emit one parallel `COMPRESS` pass on a `WireTree`: each merged adjacent pair of `unary` nodes
emits 8 gates via `emitCompose` (depth `+ 2`, exact telescoping gate budget `8` per deleted node). -/
def emitCompressStep (buf : List NC2Gate) : WireTree → List NC2Gate × WireTree
  | .leaf w => (buf, .leaf w)
  | .unary p (.leaf w) => (buf, .unary p (.leaf w))
  | .unary (f0, f1) (.unary (g0, g1) t) =>
      let (buf₁, p') := emitCompose buf f0 f1 g0 g1
      let (buf₂, t') := emitCompressStep buf₁ t
      (buf₂, .unary p' t')
  | .unary p (.node op l r) =>
      let (buf₁, l') := emitCompressStep buf l
      let (buf₂, r') := emitCompressStep buf₁ r
      (buf₂, .unary p (.node op l' r'))
  | .node op l r =>
      let (buf₁, l') := emitCompressStep buf l
      let (buf₂, r') := emitCompressStep buf₁ r
      (buf₂, .node op l' r')

/-- Specification of `emitCompressStep`: matches `compressStep` on shape and semantics, adds at
most `8 * (T.size - T'.size)` valid gates, and raises depth by at most `+ 2`. -/
theorem emitCompressStep_spec {vc : Nat} :
    ∀ (T : WireTree) (buf : List NC2Gate) (D : Nat),
      nc2GatesValid vc buf → wireTreeValid buf.length T → wireTreeDepthLe (nc2Depths buf) D T →
      let res := emitCompressStep buf T
      (∃ sfx, res.1 = buf ++ sfx) ∧
      res.2.size ≤ T.size ∧
      res.1.length ≤ buf.length + 8 * (T.size - res.2.size) ∧
      res.2.shape = compressStep unitAlg T.shape ∧
      nc2GatesValid vc res.1 ∧
      wireTreeValid res.1.length res.2 ∧
      wireTreeDepthLe (nc2Depths res.1) (D + 2) res.2 ∧
      (∀ w, buf.length ≤ w → w < res.1.length → (nc2Depths res.1).getD w 0 ≤ D + 2) ∧
      (∀ x : Word, wireTreeEval x res.1 res.2 = compressStep boolAlg (wireTreeEval x buf T))
  | .leaf w, buf, D, hvb, htv, htd =>
      ⟨⟨[], by simp [emitCompressStep]⟩, Nat.le_refl _, by simp [emitCompressStep], rfl,
       hvb, htv, wireTreeDepthLe_monoBound (by omega) htd,
       fun _ h1 h2 => by dsimp only [emitCompressStep] at h2; omega,
       fun _ => rfl⟩
  | .unary p (.leaf w), buf, D, hvb, htv, htd =>
      ⟨⟨[], by simp [emitCompressStep]⟩, Nat.le_refl _, by simp [emitCompressStep], rfl,
       hvb, htv, wireTreeDepthLe_monoBound (by omega) htd,
       fun _ h1 h2 => by dsimp only [emitCompressStep] at h2; omega,
       fun _ => rfl⟩
  | .unary (f0, f1) (.unary (g0, g1) t), buf, D, hvb, htv, htd => by
      rcases htv with ⟨hf0, hf1, hg0, hg1, hvt⟩
      rcases htd with ⟨df0, df1, dg0, dg1, hdt⟩
      have spC := emitCompose_spec buf hvb hf0 hf1 hg0 hg1 df0 df1 dg0 dg1
      generalize hC : emitCompose buf f0 f1 g0 g1 = resC at spC
      rcases spC with ⟨⟨sfxC, hbufC⟩, hlenC, hp0, hp1, hvalC, hdepC, hevC⟩
      have hbuf_le : buf.length ≤ resC.1.length := by omega
      have hvtC : wireTreeValid resC.1.length t := wireTreeValid_mono hbuf_le hvt
      have hdtC : wireTreeDepthLe (nc2Depths resC.1) D t := by
        rw [hbufC]; exact wireTreeDepthLe_append hvt hdt
      have spT := emitCompressStep_spec t resC.1 D hvalC hvtC hdtC
      generalize hT : emitCompressStep resC.1 t = resT at spT
      rcases spT with ⟨⟨sfxT, hbufT⟩, hszT, hlenT, hshT, hvalT, htvT, htdT, hwdT, hevT⟩
      have hres : emitCompressStep buf (.unary (f0, f1) (.unary (g0, g1) t)) =
          (resT.1, .unary resC.2 resT.2) := by
        dsimp only [emitCompressStep]; rw [hC, hT]
      rw [hres]
      have hC_le : resC.1.length ≤ resT.1.length := by rw [hbufT, List.length_append]; omega
      have hge0 : buf.length ≤ resC.2.1 := by
        dsimp only [emitCompose, emitMux] at hC; rw [← hC]; simp
      have hge1 : buf.length ≤ resC.2.2 := by
        dsimp only [emitCompose, emitMux] at hC; rw [← hC]; simp; omega
      have hdp0 : (nc2Depths resC.1).getD resC.2.1 0 ≤ D + 2 := hdepC resC.2.1 hge0 hp0
      have hdp1 : (nc2Depths resC.1).getD resC.2.2 0 ≤ D + 2 := hdepC resC.2.2 hge1 hp1
      refine ⟨⟨sfxC ++ sfxT, by dsimp only; rw [hbufT, hbufC, List.append_assoc]⟩,
        by dsimp only [BinTree.size]; omega,
        by dsimp only [BinTree.size]; omega,
        by dsimp only [BinTree.shape, BinTree.mapLabels, compressStep]; exact congrArg (BinTree.unary ()) hshT,
        hvalT, ⟨Nat.lt_of_lt_of_le hp0 hC_le, Nat.lt_of_lt_of_le hp1 hC_le, htvT⟩,
        ⟨by rw [hbufT, nc2Depths_getD_mono resC.1 sfxT hp0]; exact hdp0,
         by rw [hbufT, nc2Depths_getD_mono resC.1 sfxT hp1]; exact hdp1,
         htdT⟩, ?_, ?_⟩
      · intro w hw1 hw2
        dsimp only at hw2 ⊢
        if hlt : w < resC.1.length then
          rw [hbufT, nc2Depths_getD_mono resC.1 sfxT hlt]; exact hdepC w hw1 hlt
        else
          exact hwdT w (by omega) hw2
      · intro x
        dsimp only [wireTreeEval, BinTree.mapLabels, compressStep]
        have h0 : lookup (nc2EvalGates x resT.1 []) resC.2.1 =
            (LinearSummary.comp
              ⟨lookup (nc2EvalGates x buf []) f0, lookup (nc2EvalGates x buf []) f1⟩
              ⟨lookup (nc2EvalGates x buf []) g0, lookup (nc2EvalGates x buf []) g1⟩).onFalse := by
          rw [hbufT, nc2EvalGates_lookup_mono x resC.1 sfxT hp0, (hevC x).1]; rfl
        have h1 : lookup (nc2EvalGates x resT.1 []) resC.2.2 =
            (LinearSummary.comp
              ⟨lookup (nc2EvalGates x buf []) f0, lookup (nc2EvalGates x buf []) f1⟩
              ⟨lookup (nc2EvalGates x buf []) g0, lookup (nc2EvalGates x buf []) g1⟩).onTrue := by
          rw [hbufT, nc2EvalGates_lookup_mono x resC.1 sfxT hp1, (hevC x).2]; rfl
        have ht_eq : wireTreeEval x resT.1 resT.2 = compressStep boolAlg (wireTreeEval x buf t) := by
          rw [hevT x, hbufC, wireTreeEval_append x buf sfxC hvt]
        rw [h0, h1]
        exact congrArg (BinTree.unary _) ht_eq
  | .unary p (.node op l r), buf, D, hvb, htv, htd => by
      rcases htv with ⟨hp1, hp2, hvl, hvr⟩
      rcases htd with ⟨dp1, dp2, hdl, hdr⟩
      have spL := emitCompressStep_spec l buf D hvb hvl hdl
      generalize hL : emitCompressStep buf l = resL at spL
      rcases spL with ⟨⟨sfxL, hbufL⟩, hszL, hlenL, hshL, hvalL, htvL, htdL, hwdL, hevL⟩
      have hL_le : buf.length ≤ resL.1.length := by rw [hbufL, List.length_append]; omega
      have hvrL : wireTreeValid resL.1.length r := wireTreeValid_mono hL_le hvr
      have hdrL : wireTreeDepthLe (nc2Depths resL.1) D r := by
        rw [hbufL]; exact wireTreeDepthLe_append hvr hdr
      have spR := emitCompressStep_spec r resL.1 D hvalL hvrL hdrL
      generalize hR : emitCompressStep resL.1 r = resR at spR
      rcases spR with ⟨⟨sfxR, hbufR⟩, hszR, hlenR, hshR, hvalR, htvR, htdR, hwdR, hevR⟩
      have hres : emitCompressStep buf (.unary p (.node op l r)) =
          (resR.1, .unary p (.node op resL.2 resR.2)) := by
        dsimp only [emitCompressStep]; rw [hL, hR]
      rw [hres]
      have hR_le : resL.1.length ≤ resR.1.length := by rw [hbufR, List.length_append]; omega
      have hAll_eq : resR.1 = buf ++ (sfxL ++ sfxR) := by rw [hbufR, hbufL, List.append_assoc]
      refine ⟨⟨sfxL ++ sfxR, hAll_eq⟩,
        by dsimp only [BinTree.size]; omega,
        by dsimp only [BinTree.size]; omega,
        by
          dsimp only [BinTree.shape, BinTree.mapLabels, compressStep]
          exact congrArg (BinTree.unary ()) (congrArg₂ (BinTree.node op) hshL hshR),
        hvalR,
        ⟨Nat.lt_of_lt_of_le hp1 (Nat.le_trans hL_le hR_le),
         Nat.lt_of_lt_of_le hp2 (Nat.le_trans hL_le hR_le),
         wireTreeValid_mono hR_le htvL, htvR⟩,
        ⟨by rw [hAll_eq, nc2Depths_getD_mono buf _ hp1]; omega,
         by rw [hAll_eq, nc2Depths_getD_mono buf _ hp2]; omega,
         by rw [hbufR]; exact wireTreeDepthLe_append htvL htdL, htdR⟩, ?_, ?_⟩
      · intro w hw1 hw2
        dsimp only at hw2 ⊢
        if hlt : w < resL.1.length then
          rw [hbufR, nc2Depths_getD_mono resL.1 sfxR hlt]; exact hwdL w hw1 hlt
        else
          exact hwdR w (by omega) hw2
      · intro x
        dsimp only [wireTreeEval, BinTree.mapLabels, compressStep]
        rw [hAll_eq, nc2EvalGates_lookup_mono x buf _ hp1, nc2EvalGates_lookup_mono x buf _ hp2, ← hAll_eq]
        have hL_ev : wireTreeEval x resR.1 resL.2 = compressStep boolAlg (wireTreeEval x buf l) := by
          rw [hbufR, wireTreeEval_append x resL.1 sfxR htvL, hevL x]
        have hR_ev : wireTreeEval x resR.1 resR.2 = compressStep boolAlg (wireTreeEval x buf r) := by
          rw [hevR x, hbufL, wireTreeEval_append x buf sfxL hvr]
        exact congrArg (BinTree.unary _) (congrArg₂ (BinTree.node op) hL_ev hR_ev)
  | .node op l r, buf, D, hvb, htv, htd => by
      rcases htv with ⟨hvl, hvr⟩
      rcases htd with ⟨hdl, hdr⟩
      have spL := emitCompressStep_spec l buf D hvb hvl hdl
      generalize hL : emitCompressStep buf l = resL at spL
      rcases spL with ⟨⟨sfxL, hbufL⟩, hszL, hlenL, hshL, hvalL, htvL, htdL, hwdL, hevL⟩
      have hL_le : buf.length ≤ resL.1.length := by rw [hbufL, List.length_append]; omega
      have hvrL : wireTreeValid resL.1.length r := wireTreeValid_mono hL_le hvr
      have hdrL : wireTreeDepthLe (nc2Depths resL.1) D r := by
        rw [hbufL]; exact wireTreeDepthLe_append hvr hdr
      have spR := emitCompressStep_spec r resL.1 D hvalL hvrL hdrL
      generalize hR : emitCompressStep resL.1 r = resR at spR
      rcases spR with ⟨⟨sfxR, hbufR⟩, hszR, hlenR, hshR, hvalR, htvR, htdR, hwdR, hevR⟩
      have hres : emitCompressStep buf (.node op l r) =
          (resR.1, .node op resL.2 resR.2) := by
        dsimp only [emitCompressStep]; rw [hL, hR]
      rw [hres]
      have hR_le : resL.1.length ≤ resR.1.length := by rw [hbufR, List.length_append]; omega
      refine ⟨⟨sfxL ++ sfxR, by dsimp only; rw [hbufR, hbufL, List.append_assoc]⟩,
        by dsimp only [BinTree.size]; omega,
        by dsimp only [BinTree.size]; omega,
        by
          dsimp only [BinTree.shape, BinTree.mapLabels, compressStep]
          exact congrArg₂ (BinTree.node op) hshL hshR,
        hvalR, ⟨wireTreeValid_mono hR_le htvL, htvR⟩,
        ⟨by rw [hbufR]; exact wireTreeDepthLe_append htvL htdL, htdR⟩, ?_, ?_⟩
      · intro w hw1 hw2
        dsimp only at hw2 ⊢
        if hlt : w < resL.1.length then
          rw [hbufR, nc2Depths_getD_mono resL.1 sfxR hlt]; exact hwdL w hw1 hlt
        else
          exact hwdR w (by omega) hw2
      · intro x
        dsimp only [wireTreeEval, BinTree.mapLabels, compressStep]
        have hL_ev : wireTreeEval x resR.1 resL.2 = compressStep boolAlg (wireTreeEval x buf l) := by
          rw [hbufR, wireTreeEval_append x resL.1 sfxR htvL, hevL x]
        have hR_ev : wireTreeEval x resR.1 resR.2 = compressStep boolAlg (wireTreeEval x buf r) := by
          rw [hevR x, hbufL, wireTreeEval_append x buf sfxL hvr]
        exact congrArg₂ (BinTree.node op) hL_ev hR_ev

/-- Emit a binary gate computing `op.apply (val w₁) (val w₂)` (at most 2 gates, depth `+ 1`). -/
def emitBinOp (op : BinOp) (buf : List NC2Gate) (w₁ w₂ : Nat) : List NC2Gate × Nat :=
  match op with
  | .andOp => (buf ++ [.andGate w₁ w₂], buf.length)
  | .orOp => (buf ++ [.orGate w₁ w₂], buf.length)
  | .impOp =>
      let wN := buf.length
      (buf ++ [.notGate w₁, .orGate wN w₂], buf.length + 1)

/-- Specification of `emitBinOp`: appends `≤ 2` valid gates, increases depth by `≤ 1`, and
computes `op.apply (val w₁) (val w₂)`. -/
theorem emitBinOp_spec {vc : Nat} (op : BinOp) (buf : List NC2Gate) {w₁ w₂ D : Nat}
    (hvb : nc2GatesValid vc buf) (hw₁ : w₁ < buf.length) (hw₂ : w₂ < buf.length)
    (hd₁ : (nc2Depths buf).getD w₁ 0 ≤ D) (hd₂ : (nc2Depths buf).getD w₂ 0 ≤ D) :
    let res := emitBinOp op buf w₁ w₂
    (∃ sfx, res.1 = buf ++ sfx) ∧
    res.1.length ≤ buf.length + 2 ∧
    res.2 < res.1.length ∧
    nc2GatesValid vc res.1 ∧
    (nc2Depths res.1).getD res.2 0 ≤ D + 1 ∧
    (∀ w, buf.length ≤ w → w < res.1.length → (nc2Depths res.1).getD w 0 ≤ D + 1) ∧
    (∀ x : Word, lookup (nc2EvalGates x res.1 []) res.2 =
      op.apply (lookup (nc2EvalGates x buf []) w₁) (lookup (nc2EvalGates x buf []) w₂)) := by
  cases op with
  | andOp =>
      have hp := append_gate_props buf (.andGate w₁ w₂) hvb (by simp [NC2Gate.valid, hw₁, hw₂])
      have hd : (nc2Depths (buf ++ [.andGate w₁ w₂])).getD buf.length 0 ≤ D + 1 := by
        rw [hp.2.2.2.1]; dsimp only [nc2GateDepth]; omega
      refine ⟨⟨[.andGate w₁ w₂], rfl⟩, by simp [emitBinOp], hp.2.1, hp.2.2.1, hd, ?_, ?_⟩
      · intro w hw1 hw2
        dsimp only [emitBinOp] at hw2 ⊢
        rw [List.length_append, List.length_singleton] at hw2
        have : w = buf.length := by omega
        subst this; exact hd
      · intro x; dsimp only [emitBinOp]; rw [hp.2.2.2.2 x]; rfl
  | orOp =>
      have hp := append_gate_props buf (.orGate w₁ w₂) hvb (by simp [NC2Gate.valid, hw₁, hw₂])
      have hd : (nc2Depths (buf ++ [.orGate w₁ w₂])).getD buf.length 0 ≤ D + 1 := by
        rw [hp.2.2.2.1]; dsimp only [nc2GateDepth]; omega
      refine ⟨⟨[.orGate w₁ w₂], rfl⟩, by simp [emitBinOp], hp.2.1, hp.2.2.1, hd, ?_, ?_⟩
      · intro w hw1 hw2
        dsimp only [emitBinOp] at hw2 ⊢
        rw [List.length_append, List.length_singleton] at hw2
        have : w = buf.length := by omega
        subst this; exact hd
      · intro x; dsimp only [emitBinOp]; rw [hp.2.2.2.2 x]; rfl
  | impOp =>
      let b1 := buf ++ [.notGate w₁]
      let b2 := b1 ++ [.orGate buf.length w₂]
      have hb2_eq : buf ++ [.notGate w₁, .orGate buf.length w₂] = b2 := by
        simp [b2, b1, List.append_assoc]
      have hp1 := append_gate_props buf (.notGate w₁) hvb (by simp [NC2Gate.valid, hw₁])
      have hlen1 : b1.length = buf.length + 1 := hp1.1
      have hp2 := append_gate_props b1 (.orGate buf.length w₂) hp1.2.2.1
        (by simp only [NC2Gate.valid, hlen1, decide_eq_true_eq]; omega)
      have hd1 : (nc2Depths b1).getD buf.length 0 ≤ D := by
        rw [hp1.2.2.2.1]; dsimp only [nc2GateDepth]; exact hd₁
      have hd2 : (nc2Depths b2).getD (buf.length + 1) 0 ≤ D + 1 := by
        rw [← hp1.1, hp2.2.2.2.1]; dsimp only [nc2GateDepth]
        rw [nc2Depths_getD_mono buf [.notGate w₁] hw₂]; omega
      refine ⟨⟨[.notGate w₁, .orGate buf.length w₂], rfl⟩,
        by dsimp only [emitBinOp]; rw [hb2_eq, hp2.1, hp1.1],
        by dsimp only [emitBinOp]; rw [hb2_eq, hp2.1, hp1.1]; omega,
        by dsimp only [emitBinOp]; rw [hb2_eq]; exact hp2.2.2.1,
        by dsimp only [emitBinOp]; rw [hb2_eq]; exact hd2, ?_, ?_⟩
      · intro w hw1 hw2
        dsimp only [emitBinOp] at hw2 ⊢
        rw [hb2_eq] at hw2 ⊢
        rw [hp2.1, hp1.1] at hw2
        have hc : w = buf.length ∨ w = buf.length + 1 := by omega
        rcases hc with rfl | rfl
        · dsimp only [b2]; rw [nc2Depths_getD_mono b1 [.orGate buf.length w₂] hp1.2.1]; omega
        · exact hd2
      · intro x
        dsimp only [emitBinOp]
        rw [hb2_eq, ← hp1.1, hp2.2.2.2.2 x]
        dsimp only [NC2Gate.eval, BinOp.apply]
        rw [hp1.2.2.2.2 x, nc2EvalGates_lookup_mono x buf [.notGate w₁] hw₂]; rfl

/-- Emit a 2-bit summary wire pair for `op.partialLeft (val w)` (at most 2 gates, depth `+ 0`). -/
def emitPartialLeft (op : BinOp) (buf : List NC2Gate) (w : Nat) : List NC2Gate × (Nat × Nat) :=
  match op with
  | .andOp => (buf ++ [.const false], (buf.length, w))
  | .orOp => (buf ++ [.const true], (w, buf.length))
  | .impOp =>
      let wN := buf.length
      let wT := buf.length + 1
      (buf ++ [.notGate w, .const true], (wN, wT))

/-- Specification of `emitPartialLeft`: appends `≤ 2` valid gates without increasing depth `D`,
representing `op.partialLeft (val w)`. -/
theorem emitPartialLeft_spec {vc : Nat} (op : BinOp) (buf : List NC2Gate) {w D : Nat}
    (hvb : nc2GatesValid vc buf) (hw : w < buf.length) (hdw : (nc2Depths buf).getD w 0 ≤ D) :
    let res := emitPartialLeft op buf w
    (∃ sfx, res.1 = buf ++ sfx) ∧
    res.1.length ≤ buf.length + 2 ∧
    res.2.1 < res.1.length ∧ res.2.2 < res.1.length ∧
    nc2GatesValid vc res.1 ∧
    (nc2Depths res.1).getD res.2.1 0 ≤ D ∧
    (nc2Depths res.1).getD res.2.2 0 ≤ D ∧
    (∀ k, buf.length ≤ k → k < res.1.length → (nc2Depths res.1).getD k 0 ≤ D) ∧
    (∀ x : Word,
      (⟨lookup (nc2EvalGates x res.1 []) res.2.1,
        lookup (nc2EvalGates x res.1 []) res.2.2⟩ : LinearSummary) =
      op.partialLeft (lookup (nc2EvalGates x buf []) w)) := by
  cases op with
  | andOp =>
      have hp := append_gate_props buf (.const false) hvb (by simp [NC2Gate.valid])
      refine ⟨⟨[.const false], rfl⟩, by simp [emitPartialLeft], hp.2.1,
        by dsimp only [emitPartialLeft]; rw [hp.1]; omega, hp.2.2.1,
        by dsimp only [emitPartialLeft]; rw [hp.2.2.2.1]; exact Nat.zero_le D,
        by dsimp only [emitPartialLeft]; rw [nc2Depths_getD_mono buf [.const false] hw]; exact hdw,
        ?_, ?_⟩
      · intro k hk1 hk2
        dsimp only [emitPartialLeft] at hk2 ⊢; rw [hp.1] at hk2
        have : k = buf.length := by omega
        subst this; rw [hp.2.2.2.1]; exact Nat.zero_le D
      · intro x
        dsimp only [emitPartialLeft, BinOp.partialLeft]
        rw [hp.2.2.2.2 x, nc2EvalGates_lookup_mono x buf [.const false] hw]; rfl
  | orOp =>
      have hp := append_gate_props buf (.const true) hvb (by simp [NC2Gate.valid])
      refine ⟨⟨[.const true], rfl⟩, by simp [emitPartialLeft],
        by dsimp only [emitPartialLeft]; rw [hp.1]; omega, hp.2.1, hp.2.2.1,
        by dsimp only [emitPartialLeft]; rw [nc2Depths_getD_mono buf [.const true] hw]; exact hdw,
        by dsimp only [emitPartialLeft]; rw [hp.2.2.2.1]; exact Nat.zero_le D,
        ?_, ?_⟩
      · intro k hk1 hk2
        dsimp only [emitPartialLeft] at hk2 ⊢; rw [hp.1] at hk2
        have : k = buf.length := by omega
        subst this; rw [hp.2.2.2.1]; exact Nat.zero_le D
      · intro x
        dsimp only [emitPartialLeft, BinOp.partialLeft]
        rw [hp.2.2.2.2 x, nc2EvalGates_lookup_mono x buf [.const true] hw]; rfl
  | impOp =>
      let b1 := buf ++ [.notGate w]
      let b2 := b1 ++ [.const true]
      have hb2_eq : buf ++ [.notGate w, .const true] = b2 := by simp [b2, b1, List.append_assoc]
      have hp1 := append_gate_props buf (.notGate w) hvb (by simp [NC2Gate.valid, hw])
      have hp2 := append_gate_props b1 (.const true) hp1.2.2.1 (by simp [NC2Gate.valid])
      have hdN : (nc2Depths b2).getD buf.length 0 ≤ D := by
        dsimp only [b2]; rw [nc2Depths_getD_mono b1 [.const true] hp1.2.1, hp1.2.2.2.1]; exact hdw
      have hdT : (nc2Depths b2).getD (buf.length + 1) 0 ≤ D := by
        rw [← hp1.1, hp2.2.2.2.1]; exact Nat.zero_le D
      refine ⟨⟨[.notGate w, .const true], rfl⟩,
        by dsimp only [emitPartialLeft]; rw [hb2_eq, hp2.1, hp1.1],
        by dsimp only [emitPartialLeft]; rw [hb2_eq, hp2.1, hp1.1]; omega,
        by dsimp only [emitPartialLeft]; rw [hb2_eq, hp2.1, hp1.1]; omega,
        by dsimp only [emitPartialLeft]; rw [hb2_eq]; exact hp2.2.2.1,
        by dsimp only [emitPartialLeft]; rw [hb2_eq]; exact hdN,
        by dsimp only [emitPartialLeft]; rw [hb2_eq]; exact hdT, ?_, ?_⟩
      · intro k hk1 hk2
        dsimp only [emitPartialLeft] at hk2 ⊢; rw [hb2_eq] at hk2 ⊢; rw [hp2.1, hp1.1] at hk2
        have hc : k = buf.length ∨ k = buf.length + 1 := by omega
        rcases hc with rfl | rfl
        · exact hdN
        · exact hdT
      · intro x
        dsimp only [emitPartialLeft, BinOp.partialLeft]
        rw [hb2_eq]
        have h1 : lookup (nc2EvalGates x b2 []) buf.length = !(lookup (nc2EvalGates x buf []) w) := by
          dsimp only [b2]
          rw [nc2EvalGates_lookup_mono x b1 [.const true] hp1.2.1, hp1.2.2.2.2 x]; rfl
        have h2 : lookup (nc2EvalGates x b2 []) (buf.length + 1) = true := by
          rw [← hp1.1, hp2.2.2.2.2 x]; rfl
        rw [h1, h2]

/-- Emit a 2-bit summary wire pair for `op.partialRight (val w)` (exactly 1 gate, depth `+ 0`). -/
def emitPartialRight (op : BinOp) (buf : List NC2Gate) (w : Nat) : List NC2Gate × (Nat × Nat) :=
  match op with
  | .andOp => (buf ++ [.const false], (buf.length, w))
  | .orOp => (buf ++ [.const true], (w, buf.length))
  | .impOp => (buf ++ [.const true], (buf.length, w))

/-- Specification of `emitPartialRight`: appends 1 valid gate without increasing depth `D`,
representing `op.partialRight (val w)`. -/
theorem emitPartialRight_spec {vc : Nat} (op : BinOp) (buf : List NC2Gate) {w D : Nat}
    (hvb : nc2GatesValid vc buf) (hw : w < buf.length) (hdw : (nc2Depths buf).getD w 0 ≤ D) :
    let res := emitPartialRight op buf w
    (∃ sfx, res.1 = buf ++ sfx) ∧
    res.1.length ≤ buf.length + 2 ∧
    res.2.1 < res.1.length ∧ res.2.2 < res.1.length ∧
    nc2GatesValid vc res.1 ∧
    (nc2Depths res.1).getD res.2.1 0 ≤ D ∧
    (nc2Depths res.1).getD res.2.2 0 ≤ D ∧
    (∀ k, buf.length ≤ k → k < res.1.length → (nc2Depths res.1).getD k 0 ≤ D) ∧
    (∀ x : Word,
      (⟨lookup (nc2EvalGates x res.1 []) res.2.1,
        lookup (nc2EvalGates x res.1 []) res.2.2⟩ : LinearSummary) =
      op.partialRight (lookup (nc2EvalGates x buf []) w)) := by
  cases op with
  | andOp =>
      have hp := append_gate_props buf (.const false) hvb (by simp [NC2Gate.valid])
      refine ⟨⟨[.const false], rfl⟩, by simp [emitPartialRight], hp.2.1,
        by dsimp only [emitPartialRight]; rw [hp.1]; omega, hp.2.2.1,
        by dsimp only [emitPartialRight]; rw [hp.2.2.2.1]; exact Nat.zero_le D,
        by dsimp only [emitPartialRight]; rw [nc2Depths_getD_mono buf [.const false] hw]; exact hdw,
        ?_, ?_⟩
      · intro k hk1 hk2
        dsimp only [emitPartialRight] at hk2 ⊢; rw [hp.1] at hk2
        have : k = buf.length := by omega
        subst this; rw [hp.2.2.2.1]; exact Nat.zero_le D
      · intro x
        dsimp only [emitPartialRight, BinOp.partialRight]
        rw [hp.2.2.2.2 x, nc2EvalGates_lookup_mono x buf [.const false] hw]; rfl
  | orOp =>
      have hp := append_gate_props buf (.const true) hvb (by simp [NC2Gate.valid])
      refine ⟨⟨[.const true], rfl⟩, by simp [emitPartialRight],
        by dsimp only [emitPartialRight]; rw [hp.1]; omega, hp.2.1, hp.2.2.1,
        by dsimp only [emitPartialRight]; rw [nc2Depths_getD_mono buf [.const true] hw]; exact hdw,
        by dsimp only [emitPartialRight]; rw [hp.2.2.2.1]; exact Nat.zero_le D,
        ?_, ?_⟩
      · intro k hk1 hk2
        dsimp only [emitPartialRight] at hk2 ⊢; rw [hp.1] at hk2
        have : k = buf.length := by omega
        subst this; rw [hp.2.2.2.1]; exact Nat.zero_le D
      · intro x
        dsimp only [emitPartialRight, BinOp.partialRight]
        rw [hp.2.2.2.2 x, nc2EvalGates_lookup_mono x buf [.const true] hw]; rfl
  | impOp =>
      have hp := append_gate_props buf (.const true) hvb (by simp [NC2Gate.valid])
      refine ⟨⟨[.const true], rfl⟩, by simp [emitPartialRight], hp.2.1,
        by dsimp only [emitPartialRight]; rw [hp.1]; omega, hp.2.2.1,
        by dsimp only [emitPartialRight]; rw [hp.2.2.2.1]; exact Nat.zero_le D,
        by dsimp only [emitPartialRight]; rw [nc2Depths_getD_mono buf [.const true] hw]; exact hdw,
        ?_, ?_⟩
      · intro k hk1 hk2
        dsimp only [emitPartialRight] at hk2 ⊢; rw [hp.1] at hk2
        have : k = buf.length := by omega
        subst this; rw [hp.2.2.2.1]; exact Nat.zero_le D
      · intro x
        dsimp only [emitPartialRight, BinOp.partialRight]
        rw [hp.2.2.2.2 x, nc2EvalGates_lookup_mono x buf [.const true] hw]; rfl

/-- Emit one parallel `RAKE` pass on a `WireTree`: absorbs every leaf child into its parent
using `emitMux` (4 gates, depth `+ 2`), `emitBinOp` (`≤ 2` gates, depth `+ 1`), or
`emitPartialLeft` / `emitPartialRight` (`≤ 2` gates, depth `+ 0`). -/
def emitRakeStep (buf : List NC2Gate) : WireTree → List NC2Gate × WireTree
  | .leaf w => (buf, .leaf w)
  | .unary (f0, f1) (.leaf w) =>
      let (buf₁, wOut) := emitMux buf w f1 f0
      (buf₁, .leaf wOut)
  | .unary p t =>
      let (buf₁, t') := emitRakeStep buf t
      (buf₁, .unary p t')
  | .node op (.leaf w₁) (.leaf w₂) =>
      let (buf₁, wOut) := emitBinOp op buf w₁ w₂
      (buf₁, .leaf wOut)
  | .node op (.leaf w) r =>
      let (buf₁, p') := emitPartialLeft op buf w
      let (buf₂, r') := emitRakeStep buf₁ r
      (buf₂, .unary p' r')
  | .node op l (.leaf w) =>
      let (buf₁, p') := emitPartialRight op buf w
      let (buf₂, l') := emitRakeStep buf₁ l
      (buf₂, .unary p' l')
  | .node op l r =>
      let (buf₁, l') := emitRakeStep buf l
      let (buf₂, r') := emitRakeStep buf₁ r
      (buf₂, .node op l' r')

/-- Specification of `emitRakeStep`: matches `rakeStep` on shape and semantics, adds at most
`4 * (T.size - T'.size)` valid gates, and raises depth by at most `+ 2`. -/
theorem emitRakeStep_spec {vc : Nat} :
    ∀ (T : WireTree) (buf : List NC2Gate) (D : Nat),
      nc2GatesValid vc buf → wireTreeValid buf.length T → wireTreeDepthLe (nc2Depths buf) D T →
      let res := emitRakeStep buf T
      (∃ sfx, res.1 = buf ++ sfx) ∧
      res.2.size ≤ T.size ∧
      res.1.length ≤ buf.length + 4 * (T.size - res.2.size) ∧
      res.2.shape = rakeStep unitAlg T.shape ∧
      nc2GatesValid vc res.1 ∧
      wireTreeValid res.1.length res.2 ∧
      wireTreeDepthLe (nc2Depths res.1) (D + 2) res.2 ∧
      (∀ w, buf.length ≤ w → w < res.1.length → (nc2Depths res.1).getD w 0 ≤ D + 2) ∧
      (∀ x : Word, wireTreeEval x res.1 res.2 = rakeStep boolAlg (wireTreeEval x buf T))
  | .leaf w, buf, D, hvb, htv, htd =>
      ⟨⟨[], by simp [emitRakeStep]⟩, Nat.le_refl _, by simp [emitRakeStep], rfl,
       hvb, htv, wireTreeDepthLe_monoBound (by omega) htd,
       fun _ h1 h2 => by dsimp only [emitRakeStep] at h2; omega,
       fun _ => rfl⟩
  | .unary (f0, f1) (.leaf w), buf, D, hvb, htv, htd => by
      rcases htv with ⟨hf0, hf1, hw⟩
      rcases htd with ⟨df0, df1, dw⟩
      have spM := emitMux_spec buf hvb hw hf1 hf0 dw df1 df0
      generalize hM : emitMux buf w f1 f0 = resM at spM
      rcases spM with ⟨⟨sfxM, hbufM⟩, hlenM, hwOut, hvalM, hdepM, hevM⟩
      have hres : emitRakeStep buf (.unary (f0, f1) (.leaf w)) = (resM.1, .leaf resM.2) := by
        dsimp only [emitRakeStep]; rw [hM]
      rw [hres]
      have hge : buf.length ≤ resM.2 := by
        dsimp only [emitMux] at hM; rw [← hM]; simp
      refine ⟨⟨sfxM, hbufM⟩, by dsimp only [BinTree.size]; omega,
        by dsimp only [BinTree.size]; omega, rfl, hvalM, hwOut,
        hdepM resM.2 hge hwOut, hdepM, ?_⟩
      intro x
      dsimp only [wireTreeEval, BinTree.mapLabels, rakeStep, boolAlg, LinearSummary.apply]
      rw [hevM x]
  | .unary p (.unary q t), buf, D, hvb, htv, htd => by
      rcases htv with ⟨hp1, hp2, hvt⟩
      rcases htd with ⟨dp1, dp2, hdt⟩
      have sp := emitRakeStep_spec (.unary q t) buf D hvb hvt hdt
      generalize hR : emitRakeStep buf (.unary q t) = res at sp
      rcases sp with ⟨⟨sfx, hbuf⟩, hsz, hlen, hsh, hval, htv', htd', hwd, hev⟩
      have hres : emitRakeStep buf (.unary p (.unary q t)) = (res.1, .unary p res.2) := by
        dsimp only [emitRakeStep]; rw [hR]
      rw [hres]
      have hle : buf.length ≤ res.1.length := by rw [hbuf, List.length_append]; omega
      refine ⟨⟨sfx, hbuf⟩, by dsimp only [BinTree.size] at hsz ⊢; omega,
        by dsimp only [BinTree.size] at hsz hlen ⊢; omega,
        by dsimp only [BinTree.shape, BinTree.mapLabels, rakeStep]; exact congrArg (BinTree.unary ()) hsh,
        hval, ⟨Nat.lt_of_lt_of_le hp1 hle, Nat.lt_of_lt_of_le hp2 hle, htv'⟩,
        ⟨by rw [hbuf, nc2Depths_getD_mono buf sfx hp1]; omega,
         by rw [hbuf, nc2Depths_getD_mono buf sfx hp2]; omega, htd'⟩,
        hwd, ?_⟩
      intro x
      dsimp only [wireTreeEval, BinTree.mapLabels, rakeStep]
      rw [hbuf, nc2EvalGates_lookup_mono x buf sfx hp1, nc2EvalGates_lookup_mono x buf sfx hp2, ← hbuf]
      exact congrArg (BinTree.unary _) (hev x)
  | .unary p (.node op l r), buf, D, hvb, htv, htd => by
      rcases htv with ⟨hp1, hp2, hvt⟩
      rcases htd with ⟨dp1, dp2, hdt⟩
      have sp := emitRakeStep_spec (.node op l r) buf D hvb hvt hdt
      generalize hR : emitRakeStep buf (.node op l r) = res at sp
      rcases sp with ⟨⟨sfx, hbuf⟩, hsz, hlen, hsh, hval, htv', htd', hwd, hev⟩
      have hres : emitRakeStep buf (.unary p (.node op l r)) = (res.1, .unary p res.2) := by
        dsimp only [emitRakeStep]; rw [hR]
      rw [hres]
      have hle : buf.length ≤ res.1.length := by rw [hbuf, List.length_append]; omega
      refine ⟨⟨sfx, hbuf⟩, by dsimp only [BinTree.size] at hsz ⊢; omega,
        by dsimp only [BinTree.size] at hsz hlen ⊢; omega,
        by dsimp only [BinTree.shape, BinTree.mapLabels, rakeStep]; exact congrArg (BinTree.unary ()) hsh,
        hval, ⟨Nat.lt_of_lt_of_le hp1 hle, Nat.lt_of_lt_of_le hp2 hle, htv'⟩,
        ⟨by rw [hbuf, nc2Depths_getD_mono buf sfx hp1]; omega,
         by rw [hbuf, nc2Depths_getD_mono buf sfx hp2]; omega, htd'⟩,
        hwd, ?_⟩
      intro x
      dsimp only [wireTreeEval, BinTree.mapLabels, rakeStep]
      rw [hbuf, nc2EvalGates_lookup_mono x buf sfx hp1, nc2EvalGates_lookup_mono x buf sfx hp2, ← hbuf]
      exact congrArg (BinTree.unary _) (hev x)
  | .node op (.leaf w₁) (.leaf w₂), buf, D, hvb, htv, htd => by
      rcases htv with ⟨hw1, hw2⟩
      rcases htd with ⟨dw1, dw2⟩
      have spB := emitBinOp_spec op buf hvb hw1 hw2 dw1 dw2
      generalize hB : emitBinOp op buf w₁ w₂ = resB at spB
      rcases spB with ⟨⟨sfxB, hbufB⟩, hlenB, hwOut, hvalB, hdOut, hdepB, hevB⟩
      have hres : emitRakeStep buf (.node op (.leaf w₁) (.leaf w₂)) = (resB.1, .leaf resB.2) := by
        dsimp only [emitRakeStep]; rw [hB]
      rw [hres]
      refine ⟨⟨sfxB, hbufB⟩, by dsimp only [BinTree.size]; omega,
        by dsimp only [BinTree.size]; omega, rfl, hvalB, hwOut,
        by dsimp only [wireTreeDepthLe]; omega,
        fun w h1 h2 => Nat.le_trans (hdepB w h1 h2) (by omega), ?_⟩
      intro x
      dsimp only [wireTreeEval, BinTree.mapLabels, rakeStep, boolAlg]
      rw [hevB x]
  | .node op (.leaf w) (.unary q t), buf, D, hvb, htv, htd => by
      rcases htv with ⟨hw, hvr⟩
      rcases htd with ⟨dw, hdr⟩
      have spP := emitPartialLeft_spec op buf hvb hw dw
      generalize hP : emitPartialLeft op buf w = resP at spP
      rcases spP with ⟨⟨sfxP, hbufP⟩, hlenP, hp1, hp2, hvalP, hdp1, hdp2, hdepP, hevP⟩
      have hP_le : buf.length ≤ resP.1.length := by rw [hbufP, List.length_append]; omega
      have hvrP : wireTreeValid resP.1.length (.unary q t) := wireTreeValid_mono hP_le hvr
      have hdrP : wireTreeDepthLe (nc2Depths resP.1) D (.unary q t) := by
        rw [hbufP]; exact wireTreeDepthLe_append hvr hdr
      have spR := emitRakeStep_spec (.unary q t) resP.1 D hvalP hvrP hdrP
      generalize hR : emitRakeStep resP.1 (.unary q t) = resR at spR
      rcases spR with ⟨⟨sfxR, hbufR⟩, hszR, hlenR, hshR, hvalR, htvR, htdR, hwdR, hevR⟩
      have hres : emitRakeStep buf (.node op (.leaf w) (.unary q t)) =
          (resR.1, .unary resP.2 resR.2) := by
        dsimp only [emitRakeStep]; rw [hP, hR]
      rw [hres]
      have hR_le : resP.1.length ≤ resR.1.length := by rw [hbufR, List.length_append]; omega
      refine ⟨⟨sfxP ++ sfxR, by dsimp only; rw [hbufR, hbufP, List.append_assoc]⟩,
        by dsimp only [BinTree.size] at hszR ⊢; omega,
        by dsimp only [BinTree.size] at hszR hlenR ⊢; omega,
        by dsimp only [BinTree.shape, BinTree.mapLabels, rakeStep]; exact congrArg (BinTree.unary ()) hshR,
        hvalR, ⟨Nat.lt_of_lt_of_le hp1 hR_le, Nat.lt_of_lt_of_le hp2 hR_le, htvR⟩,
        ⟨by rw [hbufR, nc2Depths_getD_mono resP.1 sfxR hp1]; omega,
         by rw [hbufR, nc2Depths_getD_mono resP.1 sfxR hp2]; omega, htdR⟩, ?_, ?_⟩
      · intro k hk1 hk2
        dsimp only at hk2 ⊢
        if hlt : k < resP.1.length then
          rw [hbufR, nc2Depths_getD_mono resP.1 sfxR hlt]
          exact Nat.le_trans (hdepP k hk1 hlt) (by omega)
        else
          exact hwdR k (by omega) hk2
      · intro x
        dsimp only [wireTreeEval, BinTree.mapLabels, rakeStep]
        rw [hbufR, nc2EvalGates_lookup_mono x resP.1 sfxR hp1,
          nc2EvalGates_lookup_mono x resP.1 sfxR hp2, ← hbufR]
        have hpe := hevP x
        have hre : wireTreeEval x resR.1 resR.2 =
            rakeStep boolAlg (wireTreeEval x buf (.unary q t)) := by
          rw [hevR x, hbufP, wireTreeEval_append x buf sfxP hvr]
        rw [hpe]
        exact congrArg (BinTree.unary _) hre
  | .node op (.leaf w) (.node op₂ l₂ r₂), buf, D, hvb, htv, htd => by
      rcases htv with ⟨hw, hvr⟩
      rcases htd with ⟨dw, hdr⟩
      have spP := emitPartialLeft_spec op buf hvb hw dw
      generalize hP : emitPartialLeft op buf w = resP at spP
      rcases spP with ⟨⟨sfxP, hbufP⟩, hlenP, hp1, hp2, hvalP, hdp1, hdp2, hdepP, hevP⟩
      have hP_le : buf.length ≤ resP.1.length := by rw [hbufP, List.length_append]; omega
      have hvrP : wireTreeValid resP.1.length (.node op₂ l₂ r₂) := wireTreeValid_mono hP_le hvr
      have hdrP : wireTreeDepthLe (nc2Depths resP.1) D (.node op₂ l₂ r₂) := by
        rw [hbufP]; exact wireTreeDepthLe_append hvr hdr
      have spR := emitRakeStep_spec (.node op₂ l₂ r₂) resP.1 D hvalP hvrP hdrP
      generalize hR : emitRakeStep resP.1 (.node op₂ l₂ r₂) = resR at spR
      rcases spR with ⟨⟨sfxR, hbufR⟩, hszR, hlenR, hshR, hvalR, htvR, htdR, hwdR, hevR⟩
      have hres : emitRakeStep buf (.node op (.leaf w) (.node op₂ l₂ r₂)) =
          (resR.1, .unary resP.2 resR.2) := by
        dsimp only [emitRakeStep]; rw [hP, hR]
      rw [hres]
      have hR_le : resP.1.length ≤ resR.1.length := by rw [hbufR, List.length_append]; omega
      refine ⟨⟨sfxP ++ sfxR, by dsimp only; rw [hbufR, hbufP, List.append_assoc]⟩,
        by dsimp only [BinTree.size] at hszR ⊢; omega,
        by dsimp only [BinTree.size] at hszR hlenR ⊢; omega,
        by dsimp only [BinTree.shape, BinTree.mapLabels, rakeStep]; exact congrArg (BinTree.unary ()) hshR,
        hvalR, ⟨Nat.lt_of_lt_of_le hp1 hR_le, Nat.lt_of_lt_of_le hp2 hR_le, htvR⟩,
        ⟨by rw [hbufR, nc2Depths_getD_mono resP.1 sfxR hp1]; omega,
         by rw [hbufR, nc2Depths_getD_mono resP.1 sfxR hp2]; omega, htdR⟩, ?_, ?_⟩
      · intro k hk1 hk2
        dsimp only at hk2 ⊢
        if hlt : k < resP.1.length then
          rw [hbufR, nc2Depths_getD_mono resP.1 sfxR hlt]
          exact Nat.le_trans (hdepP k hk1 hlt) (by omega)
        else
          exact hwdR k (by omega) hk2
      · intro x
        dsimp only [wireTreeEval, BinTree.mapLabels, rakeStep]
        rw [hbufR, nc2EvalGates_lookup_mono x resP.1 sfxR hp1,
          nc2EvalGates_lookup_mono x resP.1 sfxR hp2, ← hbufR]
        have hpe := hevP x
        have hre : wireTreeEval x resR.1 resR.2 =
            rakeStep boolAlg (wireTreeEval x buf (.node op₂ l₂ r₂)) := by
          rw [hevR x, hbufP, wireTreeEval_append x buf sfxP hvr]
        rw [hpe]
        exact congrArg (BinTree.unary _) hre
  | .node op (.unary q t) (.leaf w), buf, D, hvb, htv, htd => by
      rcases htv with ⟨hvl, hw⟩
      rcases htd with ⟨hdl, dw⟩
      have spP := emitPartialRight_spec op buf hvb hw dw
      generalize hP : emitPartialRight op buf w = resP at spP
      rcases spP with ⟨⟨sfxP, hbufP⟩, hlenP, hp1, hp2, hvalP, hdp1, hdp2, hdepP, hevP⟩
      have hP_le : buf.length ≤ resP.1.length := by rw [hbufP, List.length_append]; omega
      have hvlP : wireTreeValid resP.1.length (.unary q t) := wireTreeValid_mono hP_le hvl
      have hdlP : wireTreeDepthLe (nc2Depths resP.1) D (.unary q t) := by
        rw [hbufP]; exact wireTreeDepthLe_append hvl hdl
      have spL := emitRakeStep_spec (.unary q t) resP.1 D hvalP hvlP hdlP
      generalize hL : emitRakeStep resP.1 (.unary q t) = resL at spL
      rcases spL with ⟨⟨sfxL, hbufL⟩, hszL, hlenL, hshL, hvalL, htvL, htdL, hwdL, hevL⟩
      have hres : emitRakeStep buf (.node op (.unary q t) (.leaf w)) =
          (resL.1, .unary resP.2 resL.2) := by
        dsimp only [emitRakeStep]; rw [hP, hL]
      rw [hres]
      have hL_le : resP.1.length ≤ resL.1.length := by rw [hbufL, List.length_append]; omega
      refine ⟨⟨sfxP ++ sfxL, by dsimp only; rw [hbufL, hbufP, List.append_assoc]⟩,
        by dsimp only [BinTree.size] at hszL ⊢; omega,
        by dsimp only [BinTree.size] at hszL hlenL ⊢; omega,
        by dsimp only [BinTree.shape, BinTree.mapLabels, rakeStep]; exact congrArg (BinTree.unary ()) hshL,
        hvalL, ⟨Nat.lt_of_lt_of_le hp1 hL_le, Nat.lt_of_lt_of_le hp2 hL_le, htvL⟩,
        ⟨by rw [hbufL, nc2Depths_getD_mono resP.1 sfxL hp1]; omega,
         by rw [hbufL, nc2Depths_getD_mono resP.1 sfxL hp2]; omega, htdL⟩, ?_, ?_⟩
      · intro k hk1 hk2
        dsimp only at hk2 ⊢
        if hlt : k < resP.1.length then
          rw [hbufL, nc2Depths_getD_mono resP.1 sfxL hlt]
          exact Nat.le_trans (hdepP k hk1 hlt) (by omega)
        else
          exact hwdL k (by omega) hk2
      · intro x
        dsimp only [wireTreeEval, BinTree.mapLabels, rakeStep]
        rw [hbufL, nc2EvalGates_lookup_mono x resP.1 sfxL hp1,
          nc2EvalGates_lookup_mono x resP.1 sfxL hp2, ← hbufL]
        have hpe := hevP x
        have hle : wireTreeEval x resL.1 resL.2 =
            rakeStep boolAlg (wireTreeEval x buf (.unary q t)) := by
          rw [hevL x, hbufP, wireTreeEval_append x buf sfxP hvl]
        rw [hpe]
        exact congrArg (BinTree.unary _) hle
  | .node op (.node op₁ l₁ r₁) (.leaf w), buf, D, hvb, htv, htd => by
      rcases htv with ⟨hvl, hw⟩
      rcases htd with ⟨hdl, dw⟩
      have spP := emitPartialRight_spec op buf hvb hw dw
      generalize hP : emitPartialRight op buf w = resP at spP
      rcases spP with ⟨⟨sfxP, hbufP⟩, hlenP, hp1, hp2, hvalP, hdp1, hdp2, hdepP, hevP⟩
      have hP_le : buf.length ≤ resP.1.length := by rw [hbufP, List.length_append]; omega
      have hvlP : wireTreeValid resP.1.length (.node op₁ l₁ r₁) := wireTreeValid_mono hP_le hvl
      have hdlP : wireTreeDepthLe (nc2Depths resP.1) D (.node op₁ l₁ r₁) := by
        rw [hbufP]; exact wireTreeDepthLe_append hvl hdl
      have spL := emitRakeStep_spec (.node op₁ l₁ r₁) resP.1 D hvalP hvlP hdlP
      generalize hL : emitRakeStep resP.1 (.node op₁ l₁ r₁) = resL at spL
      rcases spL with ⟨⟨sfxL, hbufL⟩, hszL, hlenL, hshL, hvalL, htvL, htdL, hwdL, hevL⟩
      have hres : emitRakeStep buf (.node op (.node op₁ l₁ r₁) (.leaf w)) =
          (resL.1, .unary resP.2 resL.2) := by
        dsimp only [emitRakeStep]; rw [hP, hL]
      rw [hres]
      have hL_le : resP.1.length ≤ resL.1.length := by rw [hbufL, List.length_append]; omega
      refine ⟨⟨sfxP ++ sfxL, by dsimp only; rw [hbufL, hbufP, List.append_assoc]⟩,
        by dsimp only [BinTree.size] at hszL ⊢; omega,
        by dsimp only [BinTree.size] at hszL hlenL ⊢; omega,
        by dsimp only [BinTree.shape, BinTree.mapLabels, rakeStep]; exact congrArg (BinTree.unary ()) hshL,
        hvalL, ⟨Nat.lt_of_lt_of_le hp1 hL_le, Nat.lt_of_lt_of_le hp2 hL_le, htvL⟩,
        ⟨by rw [hbufL, nc2Depths_getD_mono resP.1 sfxL hp1]; omega,
         by rw [hbufL, nc2Depths_getD_mono resP.1 sfxL hp2]; omega, htdL⟩, ?_, ?_⟩
      · intro k hk1 hk2
        dsimp only at hk2 ⊢
        if hlt : k < resP.1.length then
          rw [hbufL, nc2Depths_getD_mono resP.1 sfxL hlt]
          exact Nat.le_trans (hdepP k hk1 hlt) (by omega)
        else
          exact hwdL k (by omega) hk2
      · intro x
        dsimp only [wireTreeEval, BinTree.mapLabels, rakeStep]
        rw [hbufL, nc2EvalGates_lookup_mono x resP.1 sfxL hp1,
          nc2EvalGates_lookup_mono x resP.1 sfxL hp2, ← hbufL]
        have hpe := hevP x
        have hle : wireTreeEval x resL.1 resL.2 =
            rakeStep boolAlg (wireTreeEval x buf (.node op₁ l₁ r₁)) := by
          rw [hevL x, hbufP, wireTreeEval_append x buf sfxP hvl]
        rw [hpe]
        exact congrArg (BinTree.unary _) hle
  | .node op (.unary q₁ t₁) (.unary q₂ t₂), buf, D, hvb, htv, htd => by
      rcases htv with ⟨hvl, hvr⟩
      rcases htd with ⟨hdl, hdr⟩
      have spL := emitRakeStep_spec (.unary q₁ t₁) buf D hvb hvl hdl
      generalize hL : emitRakeStep buf (.unary q₁ t₁) = resL at spL
      rcases spL with ⟨⟨sfxL, hbufL⟩, hszL, hlenL, hshL, hvalL, htvL, htdL, hwdL, hevL⟩
      have hL_le : buf.length ≤ resL.1.length := by rw [hbufL, List.length_append]; omega
      have spR := emitRakeStep_spec (.unary q₂ t₂) resL.1 D hvalL (wireTreeValid_mono hL_le hvr)
        (by rw [hbufL]; exact wireTreeDepthLe_append hvr hdr)
      generalize hR : emitRakeStep resL.1 (.unary q₂ t₂) = resR at spR
      rcases spR with ⟨⟨sfxR, hbufR⟩, hszR, hlenR, hshR, hvalR, htvR, htdR, hwdR, hevR⟩
      have hres : emitRakeStep buf (.node op (.unary q₁ t₁) (.unary q₂ t₂)) =
          (resR.1, .node op resL.2 resR.2) := by
        dsimp only [emitRakeStep]; rw [hL, hR]
      rw [hres]
      have hR_le : resL.1.length ≤ resR.1.length := by rw [hbufR, List.length_append]; omega
      refine ⟨⟨sfxL ++ sfxR, by dsimp only; rw [hbufR, hbufL, List.append_assoc]⟩,
        by dsimp only [BinTree.size] at hszL hszR ⊢; omega,
        by dsimp only [BinTree.size] at hszL hszR hlenL hlenR ⊢; omega,
        by dsimp only [BinTree.shape, BinTree.mapLabels, rakeStep]; exact congrArg₂ (BinTree.node op) hshL hshR,
        hvalR, ⟨wireTreeValid_mono hR_le htvL, htvR⟩,
        ⟨by rw [hbufR]; exact wireTreeDepthLe_append htvL htdL, htdR⟩, ?_, ?_⟩
      · intro k hk1 hk2
        dsimp only at hk2 ⊢
        if hlt : k < resL.1.length then
          rw [hbufR, nc2Depths_getD_mono resL.1 sfxR hlt]; exact hwdL k hk1 hlt
        else
          exact hwdR k (by omega) hk2
      · intro x
        dsimp only [wireTreeEval, BinTree.mapLabels, rakeStep]
        have hLe : wireTreeEval x resR.1 resL.2 =
            rakeStep boolAlg (wireTreeEval x buf (.unary q₁ t₁)) := by
          rw [hbufR, wireTreeEval_append x resL.1 sfxR htvL, hevL x]
        have hRe : wireTreeEval x resR.1 resR.2 =
            rakeStep boolAlg (wireTreeEval x buf (.unary q₂ t₂)) := by
          rw [hevR x, hbufL, wireTreeEval_append x buf sfxL hvr]
        exact congrArg₂ (BinTree.node op) hLe hRe
  | .node op (.unary q₁ t₁) (.node op₂ l₂ r₂), buf, D, hvb, htv, htd => by
      rcases htv with ⟨hvl, hvr⟩
      rcases htd with ⟨hdl, hdr⟩
      have spL := emitRakeStep_spec (.unary q₁ t₁) buf D hvb hvl hdl
      generalize hL : emitRakeStep buf (.unary q₁ t₁) = resL at spL
      rcases spL with ⟨⟨sfxL, hbufL⟩, hszL, hlenL, hshL, hvalL, htvL, htdL, hwdL, hevL⟩
      have hL_le : buf.length ≤ resL.1.length := by rw [hbufL, List.length_append]; omega
      have spR := emitRakeStep_spec (.node op₂ l₂ r₂) resL.1 D hvalL (wireTreeValid_mono hL_le hvr)
        (by rw [hbufL]; exact wireTreeDepthLe_append hvr hdr)
      generalize hR : emitRakeStep resL.1 (.node op₂ l₂ r₂) = resR at spR
      rcases spR with ⟨⟨sfxR, hbufR⟩, hszR, hlenR, hshR, hvalR, htvR, htdR, hwdR, hevR⟩
      have hres : emitRakeStep buf (.node op (.unary q₁ t₁) (.node op₂ l₂ r₂)) =
          (resR.1, .node op resL.2 resR.2) := by
        dsimp only [emitRakeStep]; rw [hL, hR]
      rw [hres]
      have hR_le : resL.1.length ≤ resR.1.length := by rw [hbufR, List.length_append]; omega
      refine ⟨⟨sfxL ++ sfxR, by dsimp only; rw [hbufR, hbufL, List.append_assoc]⟩,
        by dsimp only [BinTree.size] at hszL hszR ⊢; omega,
        by dsimp only [BinTree.size] at hszL hszR hlenL hlenR ⊢; omega,
        by dsimp only [BinTree.shape, BinTree.mapLabels, rakeStep]; exact congrArg₂ (BinTree.node op) hshL hshR,
        hvalR, ⟨wireTreeValid_mono hR_le htvL, htvR⟩,
        ⟨by rw [hbufR]; exact wireTreeDepthLe_append htvL htdL, htdR⟩, ?_, ?_⟩
      · intro k hk1 hk2
        dsimp only at hk2 ⊢
        if hlt : k < resL.1.length then
          rw [hbufR, nc2Depths_getD_mono resL.1 sfxR hlt]; exact hwdL k hk1 hlt
        else
          exact hwdR k (by omega) hk2
      · intro x
        dsimp only [wireTreeEval, BinTree.mapLabels, rakeStep]
        have hLe : wireTreeEval x resR.1 resL.2 =
            rakeStep boolAlg (wireTreeEval x buf (.unary q₁ t₁)) := by
          rw [hbufR, wireTreeEval_append x resL.1 sfxR htvL, hevL x]
        have hRe : wireTreeEval x resR.1 resR.2 =
            rakeStep boolAlg (wireTreeEval x buf (.node op₂ l₂ r₂)) := by
          rw [hevR x, hbufL, wireTreeEval_append x buf sfxL hvr]
        exact congrArg₂ (BinTree.node op) hLe hRe
  | .node op (.node op₁ l₁ r₁) (.unary q₂ t₂), buf, D, hvb, htv, htd => by
      rcases htv with ⟨hvl, hvr⟩
      rcases htd with ⟨hdl, hdr⟩
      have spL := emitRakeStep_spec (.node op₁ l₁ r₁) buf D hvb hvl hdl
      generalize hL : emitRakeStep buf (.node op₁ l₁ r₁) = resL at spL
      rcases spL with ⟨⟨sfxL, hbufL⟩, hszL, hlenL, hshL, hvalL, htvL, htdL, hwdL, hevL⟩
      have hL_le : buf.length ≤ resL.1.length := by rw [hbufL, List.length_append]; omega
      have spR := emitRakeStep_spec (.unary q₂ t₂) resL.1 D hvalL (wireTreeValid_mono hL_le hvr)
        (by rw [hbufL]; exact wireTreeDepthLe_append hvr hdr)
      generalize hR : emitRakeStep resL.1 (.unary q₂ t₂) = resR at spR
      rcases spR with ⟨⟨sfxR, hbufR⟩, hszR, hlenR, hshR, hvalR, htvR, htdR, hwdR, hevR⟩
      have hres : emitRakeStep buf (.node op (.node op₁ l₁ r₁) (.unary q₂ t₂)) =
          (resR.1, .node op resL.2 resR.2) := by
        dsimp only [emitRakeStep]; rw [hL, hR]
      rw [hres]
      have hR_le : resL.1.length ≤ resR.1.length := by rw [hbufR, List.length_append]; omega
      refine ⟨⟨sfxL ++ sfxR, by dsimp only; rw [hbufR, hbufL, List.append_assoc]⟩,
        by dsimp only [BinTree.size] at hszL hszR ⊢; omega,
        by dsimp only [BinTree.size] at hszL hszR hlenL hlenR ⊢; omega,
        by dsimp only [BinTree.shape, BinTree.mapLabels, rakeStep]; exact congrArg₂ (BinTree.node op) hshL hshR,
        hvalR, ⟨wireTreeValid_mono hR_le htvL, htvR⟩,
        ⟨by rw [hbufR]; exact wireTreeDepthLe_append htvL htdL, htdR⟩, ?_, ?_⟩
      · intro k hk1 hk2
        dsimp only at hk2 ⊢
        if hlt : k < resL.1.length then
          rw [hbufR, nc2Depths_getD_mono resL.1 sfxR hlt]; exact hwdL k hk1 hlt
        else
          exact hwdR k (by omega) hk2
      · intro x
        dsimp only [wireTreeEval, BinTree.mapLabels, rakeStep]
        have hLe : wireTreeEval x resR.1 resL.2 =
            rakeStep boolAlg (wireTreeEval x buf (.node op₁ l₁ r₁)) := by
          rw [hbufR, wireTreeEval_append x resL.1 sfxR htvL, hevL x]
        have hRe : wireTreeEval x resR.1 resR.2 =
            rakeStep boolAlg (wireTreeEval x buf (.unary q₂ t₂)) := by
          rw [hevR x, hbufL, wireTreeEval_append x buf sfxL hvr]
        exact congrArg₂ (BinTree.node op) hLe hRe
  | .node op (.node op₁ l₁ r₁) (.node op₂ l₂ r₂), buf, D, hvb, htv, htd => by
      rcases htv with ⟨hvl, hvr⟩
      rcases htd with ⟨hdl, hdr⟩
      have spL := emitRakeStep_spec (.node op₁ l₁ r₁) buf D hvb hvl hdl
      generalize hL : emitRakeStep buf (.node op₁ l₁ r₁) = resL at spL
      rcases spL with ⟨⟨sfxL, hbufL⟩, hszL, hlenL, hshL, hvalL, htvL, htdL, hwdL, hevL⟩
      have hL_le : buf.length ≤ resL.1.length := by rw [hbufL, List.length_append]; omega
      have spR := emitRakeStep_spec (.node op₂ l₂ r₂) resL.1 D hvalL (wireTreeValid_mono hL_le hvr)
        (by rw [hbufL]; exact wireTreeDepthLe_append hvr hdr)
      generalize hR : emitRakeStep resL.1 (.node op₂ l₂ r₂) = resR at spR
      rcases spR with ⟨⟨sfxR, hbufR⟩, hszR, hlenR, hshR, hvalR, htvR, htdR, hwdR, hevR⟩
      have hres : emitRakeStep buf (.node op (.node op₁ l₁ r₁) (.node op₂ l₂ r₂)) =
          (resR.1, .node op resL.2 resR.2) := by
        dsimp only [emitRakeStep]; rw [hL, hR]
      rw [hres]
      have hR_le : resL.1.length ≤ resR.1.length := by rw [hbufR, List.length_append]; omega
      refine ⟨⟨sfxL ++ sfxR, by dsimp only; rw [hbufR, hbufL, List.append_assoc]⟩,
        by dsimp only [BinTree.size] at hszL hszR ⊢; omega,
        by dsimp only [BinTree.size] at hszL hszR hlenL hlenR ⊢; omega,
        by dsimp only [BinTree.shape, BinTree.mapLabels, rakeStep]; exact congrArg₂ (BinTree.node op) hshL hshR,
        hvalR, ⟨wireTreeValid_mono hR_le htvL, htvR⟩,
        ⟨by rw [hbufR]; exact wireTreeDepthLe_append htvL htdL, htdR⟩, ?_, ?_⟩
      · intro k hk1 hk2
        dsimp only at hk2 ⊢
        if hlt : k < resL.1.length then
          rw [hbufR, nc2Depths_getD_mono resL.1 sfxR hlt]; exact hwdL k hk1 hlt
        else
          exact hwdR k (by omega) hk2
      · intro x
        dsimp only [wireTreeEval, BinTree.mapLabels, rakeStep]
        have hLe : wireTreeEval x resR.1 resL.2 =
            rakeStep boolAlg (wireTreeEval x buf (.node op₁ l₁ r₁)) := by
          rw [hbufR, wireTreeEval_append x resL.1 sfxR htvL, hevL x]
        have hRe : wireTreeEval x resR.1 resR.2 =
            rakeStep boolAlg (wireTreeEval x buf (.node op₂ l₂ r₂)) := by
          rw [hevR x, hbufL, wireTreeEval_append x buf sfxL hvr]
        exact congrArg₂ (BinTree.node op) hLe hRe

/-- Emit `k` iterated parallel `COMPRESS` + `RAKE` rounds onto `buf`. -/
def emitRakeCompressIter : Nat → List NC2Gate → WireTree → List NC2Gate × WireTree
  | 0, buf, T => (buf, T)
  | k + 1, buf, T =>
      let (buf₁, T₁) := emitCompressStep buf T
      let (buf₂, T₂) := emitRakeStep buf₁ T₁
      emitRakeCompressIter k buf₂ T₂

/-- Specification of `emitRakeCompressIter`: unrolls `k` parallel contraction rounds into
`≤ 8 * (T.size - T_k.size)` valid gates of depth `≤ D + 4 * k`, preserving shape and exact
`rakeCompressIter boolAlg k` semantics. -/
theorem emitRakeCompressIter_spec {vc : Nat} :
    ∀ (k : Nat) (buf : List NC2Gate) (T : WireTree) (D : Nat),
      nc2GatesValid vc buf → wireTreeValid buf.length T → wireTreeDepthLe (nc2Depths buf) D T →
      let res := emitRakeCompressIter k buf T
      (∃ sfx, res.1 = buf ++ sfx) ∧
      res.2.size ≤ T.size ∧
      res.1.length ≤ buf.length + 8 * (T.size - res.2.size) ∧
      res.2.shape = rakeCompressIter unitAlg k T.shape ∧
      nc2GatesValid vc res.1 ∧
      wireTreeValid res.1.length res.2 ∧
      wireTreeDepthLe (nc2Depths res.1) (D + 4 * k) res.2 ∧
      (∀ w, buf.length ≤ w → w < res.1.length → (nc2Depths res.1).getD w 0 ≤ D + 4 * k) ∧
      (∀ x : Word, wireTreeEval x res.1 res.2 = rakeCompressIter boolAlg k (wireTreeEval x buf T))
  | 0, buf, T, D, hvb, htv, htd =>
      ⟨⟨[], by simp [emitRakeCompressIter]⟩, Nat.le_refl _, by simp [emitRakeCompressIter], rfl,
       hvb, htv, by simpa [emitRakeCompressIter] using htd,
       fun _ h1 h2 => by dsimp only [emitRakeCompressIter] at h2; omega,
       fun _ => rfl⟩
  | k + 1, buf, T, D, hvb, htv, htd => by
      have spC := emitCompressStep_spec T buf D hvb htv htd
      generalize hC : emitCompressStep buf T = resC at spC
      rcases spC with ⟨⟨sfxC, hbufC⟩, hszC, hlenC, hshC, hvalC, htvC, htdC, hwdC, hevC⟩
      have spR := emitRakeStep_spec resC.2 resC.1 (D + 2) hvalC htvC htdC
      generalize hR : emitRakeStep resC.1 resC.2 = resR at spR
      rcases spR with ⟨⟨sfxR, hbufR⟩, hszR, hlenR, hshR, hvalR, htvR, htdR, hwdR, hevR⟩
      have spI := emitRakeCompressIter_spec k resR.1 resR.2 (D + 4) hvalR htvR
        (by simpa [Nat.add_assoc] using htdR)
      generalize hI : emitRakeCompressIter k resR.1 resR.2 = resI at spI
      rcases spI with ⟨⟨sfxI, hbufI⟩, hszI, hlenI, hshI, hvalI, htvI, htdI, hwdI, hevI⟩
      have hres : emitRakeCompressIter (k + 1) buf T = resI := by
        dsimp only [emitRakeCompressIter]; rw [hC, hR, hI]
      rw [hres]
      have hC_le : buf.length ≤ resC.1.length := by rw [hbufC, List.length_append]; omega
      have hR_le : resC.1.length ≤ resR.1.length := by rw [hbufR, List.length_append]; omega
      refine ⟨⟨sfxC ++ sfxR ++ sfxI, by rw [hbufI, hbufR, hbufC]; simp only [List.append_assoc]⟩,
        by omega, by omega,
        by
          dsimp only [rakeCompressIter, rakeCompressStep]
          rw [hshI, hshR, hshC],
        hvalI, htvI,
        wireTreeDepthLe_monoBound (by omega) htdI, ?_, ?_⟩
      · intro w hw1 hw2
        if hltC : w < resC.1.length then
          have hbufCR : resI.1 = resC.1 ++ (sfxR ++ sfxI) := by
            rw [hbufI, hbufR, List.append_assoc]
          rw [hbufCR, nc2Depths_getD_mono resC.1 _ hltC]
          exact Nat.le_trans (hwdC w hw1 hltC) (by omega)
        else if hltR : w < resR.1.length then
          rw [hbufI, nc2Depths_getD_mono resR.1 sfxI hltR]
          exact Nat.le_trans (hwdR w (by omega) hltR) (by omega)
        else
          exact Nat.le_trans (hwdI w (by omega) hw2) (by omega)
      · intro x
        dsimp only [rakeCompressIter, rakeCompressStep]
        rw [hevI x, hevR x, hevC x]

/-- **Buss (1993) Parallel Tree-Contraction Circuit Compiler (`treeContractionToNC1Circuit`):**
Compiles any arbitrary (even linear-depth) `BoolFormula` over `n` variables directly from its
`3 * Nat.log2 F.size + 3` parallel `COMPRESS` + `RAKE` rounds into a bounded fan-in-2 `NC2Circuit`. -/
def treeContractionToNC1Circuit (n : Nat) (F : BoolFormula) : NC2Circuit :=
  let (buf₀, T₀) := emitInitTree [] F
  let (buf₁, T₁) := emitRakeCompressIter (rakeCompressRounds F.size) buf₀ T₀
  { varCount := n, gates := buf₁, output := T₁.rootVal 0 }

/-- Unwind `treeContractionToNC1Circuit` into an explicit `O(log |F|)`-depth, `poly(|F|)`-size
`NC1Formula`. -/
def treeContractionToNC1Formula (F : BoolFormula) : NC1Formula :=
  altTreeToNC1Formula (nc2CircuitToAltTree (treeContractionToNC1Circuit 0 F))

/-- **Linear-Size `O(log |F|)`-Depth Circuit Theorem (`treeContractionToNC1Circuit_spec`):**
For every well-formed `BoolFormula` `F` over `n` variables, `C := treeContractionToNC1Circuit n F`
satisfies:
1. `C.WellFormed` and `C.varCount = n`;
2. **Exact logarithmic depth:** `C.depth ≤ 12 * Nat.log2 F.size + 12`;
3. **Strictly linear gate count:** `C.gates.length ≤ 10 * F.size`;
4. **Exact semantics:** `∀ x : Word, C.eval x = bfvpEvalWord x F`. -/
theorem treeContractionToNC1Circuit_spec (n : Nat) (F : BoolFormula) (hv : F.WellFormed n) :
    let C := treeContractionToNC1Circuit n F
    C.WellFormed ∧
    C.varCount = n ∧
    C.depth ≤ 12 * Nat.log2 F.size + 12 ∧
    C.gates.length ≤ 10 * F.size ∧
    (∀ x : Word, C.eval x = bfvpEvalWord x F) := by
  have hvb0 : nc2GatesValid n [] := fun i => absurd i.isLt (Nat.not_lt_zero _)
  have sp0 := emitInitTree_spec F [] hvb0 hv
  generalize h0 : emitInitTree [] F = res0 at sp0
  rcases sp0 with ⟨⟨sfx0, hbuf0⟩, hlen0, hsz0, hval0, htv0, htd0, hwd0, hev0⟩
  have sp1 := emitRakeCompressIter_spec (rakeCompressRounds F.size) res0.1 res0.2 0
    hval0 htv0 htd0
  generalize h1 : emitRakeCompressIter (rakeCompressRounds F.size) res0.1 res0.2 = res1 at sp1
  rcases sp1 with ⟨⟨sfx1, hbuf1⟩, hsz1, hlen1, hsh1, hval1, htv1, htd1, hwd1, hev1⟩
  have hC_eq : treeContractionToNC1Circuit n F =
      { varCount := n, gates := res1.1, output := res1.2.rootVal 0 } := by
    dsimp only [treeContractionToNC1Circuit]; rw [h0, h1]
  have hT1_sz : res1.2.size = 1 := by
    have hs : res1.2.shape.size = 1 := by
      rw [hsh1]
      exact rakeCompress_terminates_log unitAlg res0.2.shape
        (by rw [BinTree.size_shape, hsz0])
    simpa only [BinTree.size_shape] using hs
  obtain ⟨wOut, hwOut_eq⟩ := BinTree.eq_leaf_of_size_eq_one hT1_sz
  have hwOut_lt : wOut < res1.1.length := by
    rw [hwOut_eq] at htv1; exact htv1
  have hwf : (treeContractionToNC1Circuit n F).WellFormed := by
    rw [hC_eq]
    exact ⟨by rw [hwOut_eq]; exact hwOut_lt, hval1⟩
  have hdep : (treeContractionToNC1Circuit n F).depth ≤ 12 * Nat.log2 F.size + 12 := by
    rw [hC_eq]; dsimp only [NC2Circuit.depth]
    have hbound : ∀ w, w < res1.1.length →
        (nc2Depths res1.1).getD w 0 ≤ 12 * Nat.log2 F.size + 12 := by
      intro w hw
      if hlt : w < res0.1.length then
        rw [hbuf1, nc2Depths_getD_mono res0.1 sfx1 hlt, hwd0 w (by simp) hlt]
        exact Nat.zero_le _
      else
        have h := hwd1 w (by omega) hw
        dsimp only [rakeCompressRounds] at h
        omega
    exact nc2MaxDepth_le_of_bound res1.1 (12 * Nat.log2 F.size + 12) hbound
  have hgates : (treeContractionToNC1Circuit n F).gates.length ≤ 10 * F.size := by
    rw [hC_eq]; dsimp only [List.length_nil] at hlen0 ⊢
    have := F.size_pos
    omega
  have hev : ∀ x : Word, (treeContractionToNC1Circuit n F).eval x = bfvpEvalWord x F := by
    intro x
    rw [hC_eq]; dsimp only [NC2Circuit.eval]
    rw [hwOut_eq]; dsimp only [BinTree.rootVal]
    have htree := hev1 x
    rw [hwOut_eq, hev0 x] at htree
    have hleaf := rakeCompress_bool_terminates_leaf (ofBoolFormula (lookup x) F)
      (by rw [size_ofBoolFormula])
    rw [hleaf, eval_ofBoolFormula] at htree
    dsimp only [wireTreeEval, BinTree.mapLabels] at htree
    exact BinTree.leaf.inj htree
  exact ⟨hwf, by rw [hC_eq], hdep, hgates, hev⟩

/-- Specification of `treeContractionToNC1Formula`: `O(log |F|)` depth, `poly(|F|)` size,
and exact semantic equivalence with `bfvpEvalWord`. -/
theorem treeContractionToNC1Formula_spec (n : Nat) (F : BoolFormula) (hv : F.WellFormed n) :
    let Φ := treeContractionToNC1Formula F
    Φ.WellFormed n ∧
    Φ.depth ≤ 12 * Nat.log2 F.size + 12 ∧
    Φ.size ≤ 2 ^ 14 * (F.size + 1) ^ 12 ∧
    (∀ x : Word, Φ.eval x = bfvpEvalWord x F) := by
  have hC := treeContractionToNC1Circuit_spec n F hv
  have hwfC := hC.1
  have hdepC := hC.2.2.1
  have hevC := hC.2.2.2.2
  have hSame : nc2CircuitToAltTree (treeContractionToNC1Circuit 0 F) =
      nc2CircuitToAltTree (treeContractionToNC1Circuit n F) := rfl
  have hUnw := unwindNC2WireToAltTree_spec (treeContractionToNC1Circuit n F).gates hwfC.2
    (treeContractionToNC1Circuit n F).gates.length (treeContractionToNC1Circuit n F).output
    true hwfC.1 hwfC.1
  have hwfΦ : (treeContractionToNC1Formula F).WellFormed n := by
    dsimp only [treeContractionToNC1Formula, NC1Formula.WellFormed]
    rw [valid_altTreeToNC1Formula, hSame]
    exact hUnw.1
  have hdepT : (nc2CircuitToAltTree (treeContractionToNC1Circuit 0 F)).timeDepth ≤
      12 * Nat.log2 F.size + 12 := by
    rw [hSame]
    exact Nat.le_trans hUnw.2.1
      (Nat.le_trans (nc2Depths_getD_le_maxDepth (treeContractionToNC1Circuit n F).gates hwfC.1)
        hdepC)
  have hdepΦ : (treeContractionToNC1Formula F).depth ≤ 12 * Nat.log2 F.size + 12 := by
    dsimp only [treeContractionToNC1Formula]
    rw [depth_altTreeToNC1Formula]; exact hdepT
  have hszΦ : (treeContractionToNC1Formula F).size ≤ 2 ^ 14 * (F.size + 1) ^ 12 := by
    dsimp only [treeContractionToNC1Formula]
    have h1 := size_altTreeToNC1Formula_le (nc2CircuitToAltTree (treeContractionToNC1Circuit 0 F))
    have h2 := (nc2CircuitToAltTree (treeContractionToNC1Circuit 0 F)).treeSize_le_two_pow_timeDepth
    have hpow1 : 2 ^ ((nc2CircuitToAltTree (treeContractionToNC1Circuit 0 F)).timeDepth + 1) ≤
        2 ^ (12 * Nat.log2 F.size + 13) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hlog : 2 ^ Nat.log2 F.size ≤ F.size + 1 :=
      Nat.le_succ_of_le (Nat.log2_self_le (Nat.ne_of_gt F.size_pos))
    have hpow2 : 2 ^ (12 * Nat.log2 F.size + 13) ≤ 2 ^ 13 * (F.size + 1) ^ 12 := by
      calc 2 ^ (12 * Nat.log2 F.size + 13)
          = 2 ^ (12 * Nat.log2 F.size) * 2 ^ 13 := Nat.pow_add _ _ _
        _ = (2 ^ Nat.log2 F.size) ^ 12 * 2 ^ 13 := by rw [Nat.mul_comm 12, Nat.pow_mul]
        _ ≤ (F.size + 1) ^ 12 * 2 ^ 13 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlog 12)
        _ = 2 ^ 13 * (F.size + 1) ^ 12 := Nat.mul_comm _ _
    have h213 : 2 * 2 ^ 13 = 2 ^ 14 := by decide
    calc (altTreeToNC1Formula (nc2CircuitToAltTree (treeContractionToNC1Circuit 0 F))).size
        ≤ 2 * (nc2CircuitToAltTree (treeContractionToNC1Circuit 0 F)).treeSize := h1
      _ ≤ 2 * 2 ^ ((nc2CircuitToAltTree (treeContractionToNC1Circuit 0 F)).timeDepth + 1) :=
          Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_succ _) h2)
      _ ≤ 2 * 2 ^ (12 * Nat.log2 F.size + 13) := Nat.mul_le_mul_left 2 hpow1
      _ ≤ 2 * (2 ^ 13 * (F.size + 1) ^ 12) := Nat.mul_le_mul_left 2 hpow2
      _ = 2 ^ 14 * (F.size + 1) ^ 12 := by rw [← Nat.mul_assoc, h213]
  have hevΦ : ∀ x : Word, (treeContractionToNC1Formula F).eval x = bfvpEvalWord x F := by
    intro x
    dsimp only [treeContractionToNC1Formula]
    rw [eval_altTreeToNC1Formula, hSame]
    dsimp only [nc2CircuitToAltTree]
    rw [hUnw.2.2 x]
    have hc := hevC x
    dsimp only [NC2Circuit.eval] at hc
    rw [hc]
    cases bfvpEvalWord x F <;> rfl
  exact ⟨hwfΦ, hdepΦ, hszΦ, hevΦ⟩

/-! ## Section 3: Unconditional `BFVP ∈ NC¹ = ALOGTIME` via Tree Contraction & Bridges -/

/-- **Buss (1993) Unbalanced `BFVP ∈ NC¹` via Parallel Tree Contraction
(`bfvp_in_nc1_via_tree_contraction`):**
Every language `L : Word → Bool` computed by a polynomial-size family of arbitrary (possibly
completely unbalanced, linear-depth) Boolean formulas is computed directly by our `O(log n)`-depth
linear-in-`|F|` tree-contraction circuits (`InLogDepthCircuit L`), hence lies in `InAlogtime L` and
`InNC1 L`, and reduces to the canonical complete-binary-tree `bfvpWord` via both `ProjReduces` and
`NC1Reduces`. -/
theorem bfvp_in_nc1_via_tree_contraction {L : Word → Bool}
    (hF : ∃ (A k : Nat) (F : Nat → BoolFormula),
      (∀ n, (F n).WellFormed n) ∧
      (∀ n, (F n).size ≤ A * (n + 2) ^ k) ∧
      (∀ n, ∀ x : Word, x.length = n → bfvpEvalWord x (F n) = L x)) :
    InLogDepthCircuit L ∧ InAlogtime L ∧ InNC1 L ∧
    ProjReduces L bfvpWord ∧ NC1Reduces L bfvpWord := by
  rcases hF with ⟨A, k, F, hwf, hsz, hev⟩
  have hLog : InLogDepthCircuit L := by
    refine ⟨12 * k, 12 * (Nat.log2 A + k + 1) + 12, 10 * A, k,
      fun n => treeContractionToNC1Circuit n (F n),
      fun n => (treeContractionToNC1Circuit_spec n (F n) (hwf n)).1,
      fun n => (treeContractionToNC1Circuit_spec n (F n) (hwf n)).2.1,
      fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
    · have hd := (treeContractionToNC1Circuit_spec n (F n) (hwf n)).2.2.1
      have hpos : (F n).size ≠ 0 := Nat.ne_of_gt (F n).size_pos
      have hpos2 : A * (n + 2) ^ k ≠ 0 := by have := hsz n; have := (F n).size_pos; omega
      have hlog_mono : Nat.log2 (F n).size ≤ Nat.log2 (A * (n + 2) ^ k) :=
        (Nat.le_log2 hpos2).mpr (Nat.le_trans ((Nat.le_log2 hpos).mp (Nat.le_refl _)) (hsz n))
      have hpoly := nat_log2_poly_le A k n
      have h12 : 12 * (k * Nat.log2 (n + 2) + (Nat.log2 A + k + 1)) =
          12 * k * Nat.log2 (n + 2) + 12 * (Nat.log2 A + k + 1) := by
        rw [Nat.mul_add, Nat.mul_assoc]
      dsimp only; omega
    · have hg := (treeContractionToNC1Circuit_spec n (F n) (hwf n)).2.2.2.1
      have hm := Nat.mul_le_mul_left 10 (hsz n)
      rw [← Nat.mul_assoc] at hm
      exact Nat.le_trans hg hm
    · rw [(treeContractionToNC1Circuit_spec n (F n) (hwf n)).2.2.2.2 x, hev n x hx]
  have hAlog : InAlogtime L := (inLogDepthCircuit_iff_inAlogtime L).mp hLog
  have hNC1 : InNC1 L := (inAlogtime_iff_inNC1 L).mp hAlog
  have hProj : ProjReduces L bfvpWord := bfvp_is_nc1_complete.2.2.2.1 L hNC1
  have hNC1R : NC1Reduces L bfvpWord := (bfvp_is_nc1_complete.2.2.2.2.2 L).mp hNC1
  exact ⟨hLog, hAlog, hNC1, hProj, hNC1R⟩

/-- Exact semantic agreement between Buss's (1993) parallel tree-contraction evaluators
(`evalByTreeContractionWord`, `treeContractionToNC1Circuit`, `treeContractionToNC1Formula`),
Buss's (1987) centroid pebbling evaluators (`bussEvalGame`, `bussToCircuit`, `bussToNC1Formula`),
and `PNP.SpiraFormulaBalancing.spiraBalance`. -/
theorem treeContraction_agrees_with_buss87_and_spira (n : Nat) (F : BoolFormula)
    (hv : F.WellFormed n) (x : Word) :
    evalByTreeContractionWord x F = (bussToCircuit n F).eval x ∧
    (treeContractionToNC1Circuit n F).eval x = (bussToCircuit n F).eval x ∧
    (treeContractionToNC1Formula F).eval x = (bussToNC1Formula F).eval x ∧
    (treeContractionToNC1Circuit n F).eval x = (bussEvalGame F).eval x ∧
    (treeContractionToNC1Circuit n F).eval x = (spiraBalance F.toBForm).bEval (lookup x) := by
  have h87 := buss_unbalanced_formula_to_log_depth_circuit n F hv
  have h93C := treeContractionToNC1Circuit_spec n F hv
  have h93F := treeContractionToNC1Formula_spec n F hv
  have hsp : (spiraBalance F.toBForm).bEval (lookup x) = bfvpEvalWord x F := by
    rw [bEval_spiraBalance, BoolFormula.bEval_toBForm]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [evalByTreeContractionWord_eq, h87.2.2.2.2.1 x]
  · rw [h93C.2.2.2.2 x, h87.2.2.2.2.1 x]
  · rw [h93F.2.2.2 x, h87.2.2.2.2.2.2.2.2 x]
  · rw [h93C.2.2.2.2 x, eval_bussEvalGame]
  · rw [h93C.2.2.2.2 x, hsp]

end PNP.BussTreeContractionEval
