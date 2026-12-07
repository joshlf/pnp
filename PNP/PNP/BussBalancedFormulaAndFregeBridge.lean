/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TreeContractionAndRakeCompressCore
import PNP.BussTreeContractionFormulaEval
import PNP.FregeTreeAndLogDepthEquiv
import PNP.VNC1ToFregeTranslation

/-!
# Buss (1993) Constructive Formula Balancing, Tree-Contraction Pebble Games, and Frege / `VNC¹` Bridge

This module formalizes Samuel R. Buss's (1993) constructive logarithmic-depth formula balancing
via parallel `RAKE`/`COMPRESS` tree contraction, directly extracts polynomial-size `DAGFrege`
equivalence proofs from the parallel contraction trace, lifts them to `O(log N)`-depth `NC¹`-Frege
(both `DAG` and `Tree`), and builds the tree-contraction alternating pebble game and `VNC¹` bridge:

1. **Constructive Choice-Free Formula Balancing via `LinearSummary` Tree Contraction (`Section 1`):**
   - Instantiates `ContractionAlg` symbolically over `(BForm, BForm × BForm)` (`symAlg`), where
     every unary edge label `(f0, f1)` represents the symbolic `LinearSummary`
     `x ↦ iteForm x f1 f0`, and compiles any arbitrary unbalanced `φ : BForm` via
     `rakeCompressRounds φ.bSize = 3 * Nat.log2 φ.bSize + 3` parallel rounds into
     `balanceFormula φ : BForm`.
   - Proves purely constructively and choice-free (`[propext, Quot.sound]`):
     - exact semantic equivalence `balanceFormula_eval_eq`,
     - exact logarithmic depth `balanceFormula_depth_le_log` (`≤ 18 * Nat.log2 φ.bSize + 18`),
     - explicit polynomial size `balanceFormula_size_poly` (`≤ 12288 * φ.bSize ^ 12`).
2. **Proof-Carrying Tree Contraction & `O(log N)`-Depth `NC¹`-Frege Bridge (`Section 2`):**
   - Lifts `symAlg` to `proofAlg : ContractionAlg ProofLeaf ProofSummary`, attaching to every leaf
     a `DAGFregeProof (orig.iff bal)` and to every unary summary node `DAGFregeProof`s of
     `(ctx.fill ⊥).iff f0` and `(ctx.fill ⊤).iff f1`, using `SpiraFormulaBalancing.frege_ctx_shannon`
     and `dagCongIteBal` at every parallel `COMPRESS` and `RAKE` step.
   - Extracts directly from the parallel contraction trace a constructive polynomial-size
     `DAGFregeProof (φ.iff (balanceFormula φ))` (`frege_proves_balanceFormula_iff`,
     `frege_proves_balanceFormula_iff_size` with `dagSize ≤ 10 ^ 16 * φ.bSize ^ 24`).
   - Compiles via `FregeTreeAndLogDepthEquiv.logDepthFrege_p_simulates_frege` into simultaneous
     polynomial-size, **`O(log |φ|)`-depth** `DAGFregeProof` and `TreeFregeProof` derivations of
     `(spiraBalance φ).iff (balanceFormula φ)` (`logDepthFrege_spiraBalance_iff_balanceFormula`),
     and proves `logDepthFrege_p_simulates_via_balanceFormula`: every unrestricted `DAGFregeProof φ`
     of size `S` compiles to polynomial-size `O(log S)`-depth `DAG` and `Tree` Frege proofs of
     `balanceFormula φ`.
3. **Tree-Contraction Pebble Games, `ALOGTIME`, & `VNC¹` Bridge (`Section 3`):**
   - Defines `contractionEvalGame F : AltTree` and proves `O(log |F|)` alternating time depth
     (`≤ 12 * Nat.log2 F.size + 12`) and exact winning equivalence with `bfvpEvalWord x F`.
   - Defines the direct round-by-round `RAKE`/`COMPRESS` verification pebble game
     `ContractionPebbleWins ρ r T v` and proves exact soundness and completeness in
     `rakeCompressRounds T.size = 3 * Nat.log2 T.size + 3` rounds (`contractionPebble_iff_eval`).
   - Bridges to Cook–Nguyen's `VNC¹` (`vnc1_proof_translates_to_treeContraction_frege`): every
     `VNC1Proof [] Γ (Δ.map .s0)` translates into polynomial-size, `O(log n)`-depth `DAGFrege` and
     `TreeFrege` proofs of the tree-contraction-balanced sequent formula.

## Primary References

- S. R. Buss, *Algorithms for Boolean formula evaluation and for tree contraction*, in
  *Arithmetic, Proof Theory, and Computational Complexity* (P. Clote & J. Krajíček, eds.),
  Oxford University Press, 1993, pp. 96–115.
- M. L. Bonet and S. R. Buss, *Size-depth tradeoffs for Boolean formulae*,
  Inf. Process. Lett. 49(3):151–156, 1994.
- P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*, 1971.
- S. A. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge Univ. Press, 2010.

All definitions are computable and all proofs rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`), with `balanceFormula_eval_eq`,
`balanceFormula_depth_le_log`, and `balanceFormula_size_poly` entirely choice-free.
-/

namespace PNP.BussBalancedFormulaAndFrege

open PNP.OracleCircuit (Word lookup)
open PNP.FregeTreeAndDepth
open PNP.SpiraFormulaBalancing
open PNP.FregeTreeAndLogDepth
open PNP.ParisWilkieAC0FregeIndependence (SigmaB0Form)
open PNP.SecondOrderBoundedArith (VNC1Proof)
open PNP.VNC1ToFregeTranslation (bSeqForm bformTranslate stdBFormEnv
  vnc1_proof_translates_to_poly_nc1_frege)
open PNP.AlogtimeAndBFVP (BoolFormula AltTree AlogtimeAcc bfvpEvalWord InAlogtime
  nc2CircuitToAltTree unwindNC2WireToAltTree_spec nc2Depths_getD_le_maxDepth
  alogtimeAcc_iff_eval)
open PNP.BussFormulaPebbling (nat_log2_poly_le)
open PNP.TreeContraction
open PNP.BussTreeContractionEval

/-! ## Section 1: Constructive Choice-Free Formula Balancing via `LinearSummary` Contraction -/

/-- Symbolic contraction algebra on `(BForm, BForm × BForm)`: each unary label `(f0, f1)`
symbolically encodes the `LinearSummary` `x ↦ iteForm x f1 f0`. -/
def symAlg : ContractionAlg BForm (BForm × BForm) where
  applyUnary p x := iteForm x p.2 p.1
  compUnary p q := (iteForm q.1 p.2 p.1, iteForm q.2 p.2 p.1)
  evalBin op a b :=
    match op with
    | .andOp => .and a b
    | .orOp => .or a b
    | .impOp => .imp a b
  partialLeft op a :=
    match op with
    | .andOp => (.bot, a)
    | .orOp => (a, .top)
    | .impOp => (.neg a, .top)
  partialRight op b :=
    match op with
    | .andOp => (.bot, b)
    | .orOp => (b, .top)
    | .impOp => (.top, b)

/-- `symAlg` is sound with respect to `BForm.bEval ρ` for every truth assignment `ρ` (choice-free). -/
theorem symAlg_sound (ρ : Nat → Bool) :
    SoundContractionAlg symAlg (fun ψ => ψ.bEval ρ) (fun p => ⟨p.1.bEval ρ, p.2.bEval ρ⟩) where
  applyUnary_sound p x := by
    dsimp only [symAlg, LinearSummary.apply]
    rw [bEval_iteForm]
  compUnary_sound p q := by
    dsimp only [symAlg, LinearSummary.comp, LinearSummary.apply]
    rw [bEval_iteForm, bEval_iteForm]
  evalBin_sound op a b := by
    cases op <;> rfl
  partialLeft_sound op a := by
    cases op <;> rfl
  partialRight_sound op b := by
    cases op <;> rfl

/-- Embed an arbitrary `BForm` into a symbolic `BinTree BForm (BForm × BForm)` with all initial
leaf and summary formulas of depth `0` and size `1`. -/
def symTreeOfBForm : BForm → BinTree BForm (BForm × BForm)
  | .var i => .leaf (.var i)
  | .bot => .leaf .bot
  | .top => .leaf .top
  | .neg a => .unary (.top, .bot) (symTreeOfBForm a)
  | .and a b => .node .andOp (symTreeOfBForm a) (symTreeOfBForm b)
  | .or a b => .node .orOp (symTreeOfBForm a) (symTreeOfBForm b)
  | .imp a b => .node .impOp (symTreeOfBForm a) (symTreeOfBForm b)

/-- `symTreeOfBForm` preserves exact AST size (`(symTreeOfBForm φ).size = φ.bSize`). -/
@[simp] theorem size_symTreeOfBForm : ∀ φ : BForm, (symTreeOfBForm φ).size = φ.bSize
  | .var _ | .bot | .top => rfl
  | .neg a => congrArg Nat.succ (size_symTreeOfBForm a)
  | .and a b | .or a b | .imp a b => by
      dsimp only [symTreeOfBForm, BinTree.size, BForm.bSize]
      rw [size_symTreeOfBForm a, size_symTreeOfBForm b]

/-- Evaluating `symTreeOfBForm φ` under `bEval ρ` recovers `φ.bEval ρ` exactly (choice-free). -/
@[simp] theorem eval_symTreeOfBForm (ρ : Nat → Bool) :
    ∀ φ : BForm,
      ((symTreeOfBForm φ).mapLabels (fun ψ => ψ.bEval ρ)
        (fun p => ⟨p.1.bEval ρ, p.2.bEval ρ⟩)).eval = φ.bEval ρ
  | .var _ | .bot | .top => rfl
  | .neg a => by
      change LinearSummary.neg.apply
        ((symTreeOfBForm a).mapLabels (fun ψ => ψ.bEval ρ)
          (fun p => ⟨p.1.bEval ρ, p.2.bEval ρ⟩)).eval = !(a.bEval ρ)
      rw [LinearSummary.apply_neg, eval_symTreeOfBForm ρ a]
  | .and a b => by
      change (((symTreeOfBForm a).mapLabels _ _).eval &&
        ((symTreeOfBForm b).mapLabels _ _).eval) = (a.bEval ρ && b.bEval ρ)
      rw [eval_symTreeOfBForm ρ a, eval_symTreeOfBForm ρ b]
  | .or a b => by
      change (((symTreeOfBForm a).mapLabels _ _).eval ||
        ((symTreeOfBForm b).mapLabels _ _).eval) = (a.bEval ρ || b.bEval ρ)
      rw [eval_symTreeOfBForm ρ a, eval_symTreeOfBForm ρ b]
  | .imp a b => by
      change ((!((symTreeOfBForm a).mapLabels _ _).eval) ||
        ((symTreeOfBForm b).mapLabels _ _).eval) = (!(a.bEval ρ) || b.bEval ρ)
      rw [eval_symTreeOfBForm ρ a, eval_symTreeOfBForm ρ b]

/-- **Buss (1993) Constructive Formula Balancing (`balanceFormula`):**
Compiles any arbitrary unbalanced propositional formula `φ` into a balanced formula by executing
`rakeCompressRounds φ.bSize = 3 * Nat.log2 φ.bSize + 3` parallel `COMPRESS` + `RAKE` rounds in
`symAlg`. -/
def balanceFormula (φ : BForm) : BForm :=
  (rakeCompressIter symAlg (rakeCompressRounds φ.bSize) (symTreeOfBForm φ)).rootVal .bot

/-- Choice-free leaf extraction: if `T.size = 1`, then `T = .leaf (T.rootVal d)`. -/
theorem binTree_eq_leaf_rootVal_cf {α β : Type} (d : α) :
    ∀ {T : BinTree α β}, T.size = 1 → T = .leaf (T.rootVal d)
  | .leaf _, _ => rfl
  | .unary _ t, hT => by
      exfalso
      have ht := t.size_pos
      dsimp only [BinTree.size] at hT
      have h0 : t.size = 0 := Nat.succ.inj hT
      rw [h0] at ht
      exact Nat.not_succ_le_zero 0 ht
  | .node _ l r, hT => by
      exfalso
      have hl := l.size_pos
      dsimp only [BinTree.size] at hT
      have h0 : l.size + r.size = 0 := Nat.succ.inj hT
      have hle : 1 ≤ l.size + r.size := Nat.le_trans hl (Nat.le_add_right _ _)
      rw [h0] at hle
      exact Nat.not_succ_le_zero 0 hle

/-- **Exact Semantic Preservation (`balanceFormula_eval_eq`, choice-free):**
For every propositional formula `φ` and truth assignment `ρ`,
`(balanceFormula φ).bEval ρ = φ.bEval ρ`. -/
theorem balanceFormula_eval_eq (ρ : Nat → Bool) (φ : BForm) :
    (balanceFormula φ).bEval ρ = φ.bEval ρ := by
  dsimp only [balanceFormula]
  have h1 : (rakeCompressIter symAlg (rakeCompressRounds φ.bSize) (symTreeOfBForm φ)).size = 1 :=
    rakeCompress_terminates_log symAlg (symTreeOfBForm φ) (by rw [size_symTreeOfBForm])
  have hleaf := binTree_eq_leaf_rootVal_cf .bot h1
  have hmap := mapLabels_rakeCompressIter_sound (symAlg_sound ρ) (rakeCompressRounds φ.bSize)
    (symTreeOfBForm φ)
  have hev := rakeCompressIter_eval_eq (rakeCompressRounds φ.bSize)
    ((symTreeOfBForm φ).mapLabels (fun ψ => ψ.bEval ρ) (fun p => ⟨p.1.bEval ρ, p.2.bEval ρ⟩))
  rw [← hmap, hleaf] at hev
  dsimp only [BinTree.mapLabels, BinTree.eval, BinTree.evalAlg] at hev
  exact hev.trans (eval_symTreeOfBForm ρ φ)

/-- Maximum `BForm.bDepth` of any leaf or unary-summary formula stored in a symbolic tree. -/
def symTreeMaxDepth : BinTree BForm (BForm × BForm) → Nat
  | .leaf ψ => ψ.bDepth
  | .unary p t => max (max p.1.bDepth p.2.bDepth) (symTreeMaxDepth t)
  | .node _ l r => max (symTreeMaxDepth l) (symTreeMaxDepth r)

/-- Maximum `BForm.bSize` of any leaf or unary-summary formula stored in a symbolic tree. -/
def symTreeMaxSize : BinTree BForm (BForm × BForm) → Nat
  | .leaf ψ => ψ.bSize
  | .unary p t => max (max p.1.bSize p.2.bSize) (symTreeMaxSize t)
  | .node _ l r => max (symTreeMaxSize l) (symTreeMaxSize r)

/-- Every formula in `symTreeOfBForm φ` has initial depth `0`. -/
theorem symTreeMaxDepth_ofBForm : ∀ φ : BForm, symTreeMaxDepth (symTreeOfBForm φ) = 0
  | .var _ | .bot | .top => rfl
  | .neg a => by
      dsimp only [symTreeOfBForm, symTreeMaxDepth, BForm.bDepth]
      rw [symTreeMaxDepth_ofBForm a]; rfl
  | .and a b | .or a b | .imp a b => by
      dsimp only [symTreeOfBForm, symTreeMaxDepth]
      rw [symTreeMaxDepth_ofBForm a, symTreeMaxDepth_ofBForm b]; rfl

/-- Every formula in `symTreeOfBForm φ` has initial size `1`. -/
theorem symTreeMaxSize_ofBForm : ∀ φ : BForm, symTreeMaxSize (symTreeOfBForm φ) = 1
  | .var _ | .bot | .top => rfl
  | .neg a => by
      dsimp only [symTreeOfBForm, symTreeMaxSize, BForm.bSize]
      rw [symTreeMaxSize_ofBForm a]; rfl
  | .and a b | .or a b | .imp a b => by
      dsimp only [symTreeOfBForm, symTreeMaxSize]
      rw [symTreeMaxSize_ofBForm a, symTreeMaxSize_ofBForm b]; rfl

/-- One `compressStep symAlg` raises `symTreeMaxDepth` by at most `+ 3`. -/
theorem symTreeMaxDepth_compressStep :
    ∀ T : BinTree BForm (BForm × BForm),
      symTreeMaxDepth (compressStep symAlg T) ≤ symTreeMaxDepth T + 3
  | .leaf _ => Nat.le_add_right _ 3
  | .unary _ (.leaf _) => Nat.le_add_right _ 3
  | .unary p (.unary q t) => by
      have ht := symTreeMaxDepth_compressStep t
      have h1 := bDepth_iteForm_le q.1 p.2 p.1
      have h2 := bDepth_iteForm_le q.2 p.2 p.1
      dsimp only [compressStep, symAlg, symTreeMaxDepth] at ht ⊢
      omega
  | .unary p (.node op l r) => by
      have hl := symTreeMaxDepth_compressStep l
      have hr := symTreeMaxDepth_compressStep r
      dsimp only [compressStep, symTreeMaxDepth] at hl hr ⊢
      omega
  | .node op l r => by
      have hl := symTreeMaxDepth_compressStep l
      have hr := symTreeMaxDepth_compressStep r
      dsimp only [compressStep, symTreeMaxDepth] at hl hr ⊢
      omega

/-- Helper: `partialLeft` raises formula depth by at most `+ 1`. -/
private theorem symAlg_partialLeft_depth (op : BinOp) (a : BForm) :
    max (symAlg.partialLeft op a).1.bDepth (symAlg.partialLeft op a).2.bDepth ≤ a.bDepth + 1 := by
  cases op <;> dsimp only [symAlg, BForm.bDepth] <;> omega

/-- Helper: `partialRight` preserves formula depth (`+ 0`). -/
private theorem symAlg_partialRight_depth (op : BinOp) (b : BForm) :
    max (symAlg.partialRight op b).1.bDepth (symAlg.partialRight op b).2.bDepth ≤ b.bDepth := by
  cases op <;> dsimp only [symAlg, BForm.bDepth] <;> omega

/-- Helper: `evalBin` raises formula depth by at most `+ 1`. -/
private theorem symAlg_evalBin_depth (op : BinOp) (a b : BForm) :
    (symAlg.evalBin op a b).bDepth ≤ max a.bDepth b.bDepth + 1 := by
  cases op <;> dsimp only [symAlg, BForm.bDepth] <;> omega

/-- One `rakeStep symAlg` raises `symTreeMaxDepth` by at most `+ 3`. -/
theorem symTreeMaxDepth_rakeStep :
    ∀ T : BinTree BForm (BForm × BForm),
      symTreeMaxDepth (rakeStep symAlg T) ≤ symTreeMaxDepth T + 3
  | .leaf _ => Nat.le_add_right _ 3
  | .unary p (.leaf x) => by
      have h := bDepth_iteForm_le x p.2 p.1
      dsimp only [rakeStep, symAlg, symTreeMaxDepth]; omega
  | .unary p (.unary q t) => by
      have h := symTreeMaxDepth_rakeStep (.unary q t)
      dsimp only [rakeStep, symTreeMaxDepth] at h ⊢; omega
  | .unary p (.node op l r) => by
      have h := symTreeMaxDepth_rakeStep (.node op l r)
      dsimp only [rakeStep, symTreeMaxDepth] at h ⊢; omega
  | .node op (.leaf a) (.leaf b) => by
      have h := symAlg_evalBin_depth op a b
      dsimp only [rakeStep, symTreeMaxDepth]; omega
  | .node op (.leaf a) (.unary q t) => by
      have h1 := symAlg_partialLeft_depth op a
      have h2 := symTreeMaxDepth_rakeStep (.unary q t)
      dsimp only [rakeStep, symTreeMaxDepth] at h2 ⊢; omega
  | .node op (.leaf a) (.node op₂ l₂ r₂) => by
      have h1 := symAlg_partialLeft_depth op a
      have h2 := symTreeMaxDepth_rakeStep (.node op₂ l₂ r₂)
      dsimp only [rakeStep, symTreeMaxDepth] at h2 ⊢; omega
  | .node op (.unary q t) (.leaf b) => by
      have h1 := symAlg_partialRight_depth op b
      have h2 := symTreeMaxDepth_rakeStep (.unary q t)
      dsimp only [rakeStep, symTreeMaxDepth] at h2 ⊢; omega
  | .node op (.node op₁ l₁ r₁) (.leaf b) => by
      have h1 := symAlg_partialRight_depth op b
      have h2 := symTreeMaxDepth_rakeStep (.node op₁ l₁ r₁)
      dsimp only [rakeStep, symTreeMaxDepth] at h2 ⊢; omega
  | .node op (.unary q₁ t₁) (.unary q₂ t₂) => by
      have h1 := symTreeMaxDepth_rakeStep (.unary q₁ t₁)
      have h2 := symTreeMaxDepth_rakeStep (.unary q₂ t₂)
      dsimp only [rakeStep, symTreeMaxDepth] at h1 h2 ⊢; omega
  | .node op (.unary q₁ t₁) (.node op₂ l₂ r₂) => by
      have h1 := symTreeMaxDepth_rakeStep (.unary q₁ t₁)
      have h2 := symTreeMaxDepth_rakeStep (.node op₂ l₂ r₂)
      dsimp only [rakeStep, symTreeMaxDepth] at h1 h2 ⊢; omega
  | .node op (.node op₁ l₁ r₁) (.unary q₂ t₂) => by
      have h1 := symTreeMaxDepth_rakeStep (.node op₁ l₁ r₁)
      have h2 := symTreeMaxDepth_rakeStep (.unary q₂ t₂)
      dsimp only [rakeStep, symTreeMaxDepth] at h1 h2 ⊢; omega
  | .node op (.node op₁ l₁ r₁) (.node op₂ l₂ r₂) => by
      have h1 := symTreeMaxDepth_rakeStep (.node op₁ l₁ r₁)
      have h2 := symTreeMaxDepth_rakeStep (.node op₂ l₂ r₂)
      dsimp only [rakeStep, symTreeMaxDepth] at h1 h2 ⊢; omega

/-- After `k` parallel rounds, `symTreeMaxDepth` increases by at most `6 * k`. -/
theorem symTreeMaxDepth_rakeCompressIter :
    ∀ (k : Nat) (T : BinTree BForm (BForm × BForm)),
      symTreeMaxDepth (rakeCompressIter symAlg k T) ≤ symTreeMaxDepth T + 6 * k
  | 0, _ => Nat.le_refl _
  | k + 1, T => by
      dsimp only [rakeCompressIter, rakeCompressStep]
      have hk := symTreeMaxDepth_rakeCompressIter k (rakeStep symAlg (compressStep symAlg T))
      have hr := symTreeMaxDepth_rakeStep (compressStep symAlg T)
      have hc := symTreeMaxDepth_compressStep T
      omega

/-- **Logarithmic Depth Bound (`balanceFormula_depth_le_log`, choice-free):**
For every arbitrary unbalanced formula `φ`,
`(balanceFormula φ).bDepth ≤ 18 * Nat.log2 φ.bSize + 18`. -/
theorem balanceFormula_depth_le_log (φ : BForm) :
    (balanceFormula φ).bDepth ≤ 18 * Nat.log2 φ.bSize + 18 := by
  dsimp only [balanceFormula]
  have h1 : (rakeCompressIter symAlg (rakeCompressRounds φ.bSize) (symTreeOfBForm φ)).size = 1 :=
    rakeCompress_terminates_log symAlg (symTreeOfBForm φ) (by rw [size_symTreeOfBForm])
  have hleaf := binTree_eq_leaf_rootVal_cf .bot h1
  have hd := symTreeMaxDepth_rakeCompressIter (rakeCompressRounds φ.bSize) (symTreeOfBForm φ)
  rw [hleaf, symTreeMaxDepth_ofBForm] at hd
  dsimp only [symTreeMaxDepth, rakeCompressRounds] at hd ⊢
  omega

/-- One `compressStep symAlg` satisfies `maxSize' + 2 ≤ 4 * (maxSize + 2)`. -/
theorem symTreeMaxSize_compressStep :
    ∀ T : BinTree BForm (BForm × BForm),
      symTreeMaxSize (compressStep symAlg T) + 2 ≤ 4 * (symTreeMaxSize T + 2)
  | .leaf _ => by dsimp only [compressStep, symTreeMaxSize]; omega
  | .unary _ (.leaf _) => by dsimp only [compressStep, symTreeMaxSize]; omega
  | .unary p (.unary q t) => by
      have ht := symTreeMaxSize_compressStep t
      have h1 := bSize_iteForm q.1 p.2 p.1
      have h2 := bSize_iteForm q.2 p.2 p.1
      dsimp only [compressStep, symAlg, symTreeMaxSize] at ht ⊢
      omega
  | .unary p (.node op l r) => by
      have hl := symTreeMaxSize_compressStep l
      have hr := symTreeMaxSize_compressStep r
      dsimp only [compressStep, symTreeMaxSize] at hl hr ⊢
      omega
  | .node op l r => by
      have hl := symTreeMaxSize_compressStep l
      have hr := symTreeMaxSize_compressStep r
      dsimp only [compressStep, symTreeMaxSize] at hl hr ⊢
      omega

/-- Helper: `partialLeft` satisfies `maxSize + 2 ≤ 4 * (a.bSize + 2)`. -/
private theorem symAlg_partialLeft_size (op : BinOp) (a : BForm) :
    max (symAlg.partialLeft op a).1.bSize (symAlg.partialLeft op a).2.bSize + 2 ≤
      4 * (a.bSize + 2) := by
  cases op <;> dsimp only [symAlg, BForm.bSize] <;> omega

/-- Helper: `partialRight` satisfies `maxSize + 2 ≤ 4 * (b.bSize + 2)`. -/
private theorem symAlg_partialRight_size (op : BinOp) (b : BForm) :
    max (symAlg.partialRight op b).1.bSize (symAlg.partialRight op b).2.bSize + 2 ≤
      4 * (b.bSize + 2) := by
  cases op <;> dsimp only [symAlg, BForm.bSize] <;> omega

/-- Helper: `evalBin` satisfies `size + 2 ≤ 4 * (max a b + 2)`. -/
private theorem symAlg_evalBin_size (op : BinOp) (a b : BForm) :
    (symAlg.evalBin op a b).bSize + 2 ≤ 4 * (max a.bSize b.bSize + 2) := by
  cases op <;> dsimp only [symAlg, BForm.bSize] <;> omega

/-- One `rakeStep symAlg` satisfies `maxSize' + 2 ≤ 4 * (maxSize + 2)`. -/
theorem symTreeMaxSize_rakeStep :
    ∀ T : BinTree BForm (BForm × BForm),
      symTreeMaxSize (rakeStep symAlg T) + 2 ≤ 4 * (symTreeMaxSize T + 2)
  | .leaf _ => by dsimp only [rakeStep, symTreeMaxSize]; omega
  | .unary p (.leaf x) => by
      have h := bSize_iteForm x p.2 p.1
      dsimp only [rakeStep, symAlg, symTreeMaxSize]; omega
  | .unary p (.unary q t) => by
      have h := symTreeMaxSize_rakeStep (.unary q t)
      dsimp only [rakeStep, symTreeMaxSize] at h ⊢; omega
  | .unary p (.node op l r) => by
      have h := symTreeMaxSize_rakeStep (.node op l r)
      dsimp only [rakeStep, symTreeMaxSize] at h ⊢; omega
  | .node op (.leaf a) (.leaf b) => by
      have h := symAlg_evalBin_size op a b
      dsimp only [rakeStep, symTreeMaxSize]; omega
  | .node op (.leaf a) (.unary q t) => by
      have h1 := symAlg_partialLeft_size op a
      have h2 := symTreeMaxSize_rakeStep (.unary q t)
      dsimp only [rakeStep, symTreeMaxSize] at h2 ⊢; omega
  | .node op (.leaf a) (.node op₂ l₂ r₂) => by
      have h1 := symAlg_partialLeft_size op a
      have h2 := symTreeMaxSize_rakeStep (.node op₂ l₂ r₂)
      dsimp only [rakeStep, symTreeMaxSize] at h2 ⊢; omega
  | .node op (.unary q t) (.leaf b) => by
      have h1 := symAlg_partialRight_size op b
      have h2 := symTreeMaxSize_rakeStep (.unary q t)
      dsimp only [rakeStep, symTreeMaxSize] at h2 ⊢; omega
  | .node op (.node op₁ l₁ r₁) (.leaf b) => by
      have h1 := symAlg_partialRight_size op b
      have h2 := symTreeMaxSize_rakeStep (.node op₁ l₁ r₁)
      dsimp only [rakeStep, symTreeMaxSize] at h2 ⊢; omega
  | .node op (.unary q₁ t₁) (.unary q₂ t₂) => by
      have h1 := symTreeMaxSize_rakeStep (.unary q₁ t₁)
      have h2 := symTreeMaxSize_rakeStep (.unary q₂ t₂)
      dsimp only [rakeStep, symTreeMaxSize] at h1 h2 ⊢; omega
  | .node op (.unary q₁ t₁) (.node op₂ l₂ r₂) => by
      have h1 := symTreeMaxSize_rakeStep (.unary q₁ t₁)
      have h2 := symTreeMaxSize_rakeStep (.node op₂ l₂ r₂)
      dsimp only [rakeStep, symTreeMaxSize] at h1 h2 ⊢; omega
  | .node op (.node op₁ l₁ r₁) (.unary q₂ t₂) => by
      have h1 := symTreeMaxSize_rakeStep (.node op₁ l₁ r₁)
      have h2 := symTreeMaxSize_rakeStep (.unary q₂ t₂)
      dsimp only [rakeStep, symTreeMaxSize] at h1 h2 ⊢; omega
  | .node op (.node op₁ l₁ r₁) (.node op₂ l₂ r₂) => by
      have h1 := symTreeMaxSize_rakeStep (.node op₁ l₁ r₁)
      have h2 := symTreeMaxSize_rakeStep (.node op₂ l₂ r₂)
      dsimp only [rakeStep, symTreeMaxSize] at h1 h2 ⊢; omega

/-- After `k` parallel rounds, `symTreeMaxSize + 2 ≤ 16 ^ k * (symTreeMaxSize T + 2)`. -/
theorem symTreeMaxSize_rakeCompressIter :
    ∀ (k : Nat) (T : BinTree BForm (BForm × BForm)),
      symTreeMaxSize (rakeCompressIter symAlg k T) + 2 ≤ 16 ^ k * (symTreeMaxSize T + 2)
  | 0, T => by simp [rakeCompressIter]
  | k + 1, T => by
      dsimp only [rakeCompressIter, rakeCompressStep]
      have hk := symTreeMaxSize_rakeCompressIter k (rakeStep symAlg (compressStep symAlg T))
      have hr := symTreeMaxSize_rakeStep (compressStep symAlg T)
      have hc := symTreeMaxSize_compressStep T
      have h16 : symTreeMaxSize (rakeStep symAlg (compressStep symAlg T)) + 2 ≤
          16 * (symTreeMaxSize T + 2) := by omega
      calc symTreeMaxSize (rakeCompressIter symAlg k (rakeStep symAlg (compressStep symAlg T))) + 2
          ≤ 16 ^ k * (symTreeMaxSize (rakeStep symAlg (compressStep symAlg T)) + 2) := hk
        _ ≤ 16 ^ k * (16 * (symTreeMaxSize T + 2)) := Nat.mul_le_mul_left _ h16
        _ = 16 ^ (k + 1) * (symTreeMaxSize T + 2) := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- Helper power bound: `16 ^ (3 * Nat.log2 n + 3) ≤ 4096 * n ^ 12` for `1 ≤ n`. -/
theorem sixteen_pow_rakeCompressRounds_le {n : Nat} (hn : 1 ≤ n) :
    16 ^ rakeCompressRounds n ≤ 4096 * n ^ 12 := by
  dsimp only [rakeCompressRounds]
  have hlog : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have h16 : (16 : Nat) = 2 ^ 4 := rfl
  have h4096 : (16 : Nat) ^ 3 = 4096 := rfl
  calc 16 ^ (3 * Nat.log2 n + 3)
      = 16 ^ (3 * Nat.log2 n) * 16 ^ 3 := Nat.pow_add _ _ _
    _ = (2 ^ 4) ^ (3 * Nat.log2 n) * 4096 := by rw [h4096, h16]
    _ = 2 ^ (4 * (3 * Nat.log2 n)) * 4096 := by rw [← Nat.pow_mul]
    _ = 2 ^ (Nat.log2 n * 12) * 4096 := by
          have : 4 * (3 * Nat.log2 n) = Nat.log2 n * 12 := by omega
          rw [this]
    _ = (2 ^ Nat.log2 n) ^ 12 * 4096 := by rw [Nat.pow_mul]
    _ ≤ n ^ 12 * 4096 := Nat.mul_le_mul_right 4096 (Nat.pow_le_pow_left hlog 12)
    _ = 4096 * n ^ 12 := Nat.mul_comm _ _

/-- **Polynomial Size Bound (`balanceFormula_size_poly`, choice-free):**
For every arbitrary unbalanced formula `φ`,
`(balanceFormula φ).bSize ≤ 12288 * φ.bSize ^ 12`. -/
theorem balanceFormula_size_poly (φ : BForm) :
    (balanceFormula φ).bSize ≤ 12288 * φ.bSize ^ 12 := by
  dsimp only [balanceFormula]
  have h1 : (rakeCompressIter symAlg (rakeCompressRounds φ.bSize) (symTreeOfBForm φ)).size = 1 :=
    rakeCompress_terminates_log symAlg (symTreeOfBForm φ) (by rw [size_symTreeOfBForm])
  have hleaf := binTree_eq_leaf_rootVal_cf .bot h1
  have hs := symTreeMaxSize_rakeCompressIter (rakeCompressRounds φ.bSize) (symTreeOfBForm φ)
  rw [hleaf, symTreeMaxSize_ofBForm] at hs
  dsimp only [symTreeMaxSize] at hs
  have hpow := sixteen_pow_rakeCompressRounds_le φ.bSize_pos
  have hmul : 16 ^ rakeCompressRounds φ.bSize * 3 ≤ 4096 * φ.bSize ^ 12 * 3 :=
    Nat.mul_le_mul_right 3 hpow
  omega

/-! ## Section 2: Direct Proof-Carrying Tree Contraction & `O(log N)`-Depth `NC¹`-Frege Bridge -/

/-- Constant-size Frege proof of `¬⊥ ↔ ⊤`. -/
private def tfNegBotIffTop : TreeFregeProof ((BForm.neg .bot).iff .top) :=
  tfIffIntro (tfWeaken (.neg .bot) (.ax .axTop))
    (tfWeaken .top (.mp (.ax (.axNegI .bot)) (tfId .bot)))

/-- Constant-size Frege proof of `¬⊤ ↔ ⊥`. -/
private def tfNegTopIffBot : TreeFregeProof ((BForm.neg .top).iff .bot) :=
  tfIffIntro (tfMP_under (.ax (.axNegE .top)) (tfWeaken (.neg .top) (.ax .axTop)))
    (.ax (.axBotE (.neg .top)))

/-- Linear-size Frege proof of `(a ∧ ⊥) ↔ ⊥`. -/
private def tfAndBotIffBot (a : BForm) : TreeFregeProof ((BForm.and a .bot).iff .bot) :=
  tfIffIntro (.ax (.axAndER a .bot)) (.ax (.axBotE (.and a .bot)))

/-- Linear-size Frege proof of `(a ∧ ⊤) ↔ a`. -/
private def tfAndTopIffSelf (a : BForm) : TreeFregeProof ((BForm.and a .top).iff a) :=
  tfIffIntro (.ax (.axAndEL a .top)) (tfAndI_under (tfId a) (tfWeaken a (.ax .axTop)))

/-- Linear-size Frege proof of `(a ∨ ⊥) ↔ a`. -/
private def tfOrBotIffSelf (a : BForm) : TreeFregeProof ((BForm.or a .bot).iff a) :=
  tfIffIntro (.mp (.mp (.ax (.axOrE a .bot a)) (tfId a)) (.ax (.axBotE a)))
    (.ax (.axOrIL a .bot))

/-- Linear-size Frege proof of `(a ∨ ⊤) ↔ ⊤`. -/
private def tfOrTopIffTop (a : BForm) : TreeFregeProof ((BForm.or a .top).iff .top) :=
  tfIffIntro (tfWeaken (.or a .top) (.ax .axTop)) (.ax (.axOrIR a .top))

/-- Linear-size Frege proof of `(a → ⊥) ↔ ¬a`. -/
private def tfImpBotIffNeg (a : BForm) : TreeFregeProof ((BForm.imp a .bot).iff (.neg a)) :=
  tfIffIntro (.ax (.axNegI a)) (.ax (.axNegE a))

/-- Linear-size Frege proof of `(a → ⊤) ↔ ⊤`. -/
private def tfImpTopIffTop (a : BForm) : TreeFregeProof ((BForm.imp a .top).iff .top) :=
  tfIffIntro (tfWeaken (.imp a .top) (.ax .axTop)) (.ax (.axK .top a))

/-- Linear-size Frege proof of `(⊥ ∧ b) ↔ ⊥`. -/
private def tfBotAndIffBot (b : BForm) : TreeFregeProof ((BForm.and .bot b).iff .bot) :=
  tfIffIntro (.ax (.axAndEL .bot b)) (.ax (.axBotE (.and .bot b)))

/-- Linear-size Frege proof of `(⊤ ∧ b) ↔ b`. -/
private def tfTopAndIffSelf (b : BForm) : TreeFregeProof ((BForm.and .top b).iff b) :=
  tfIffIntro (.ax (.axAndER .top b)) (tfAndI_under (tfWeaken b (.ax .axTop)) (tfId b))

/-- Linear-size Frege proof of `(⊥ ∨ b) ↔ b`. -/
private def tfBotOrIffSelf (b : BForm) : TreeFregeProof ((BForm.or .bot b).iff b) :=
  tfIffIntro (.mp (.mp (.ax (.axOrE .bot b b)) (.ax (.axBotE b))) (tfId b))
    (.ax (.axOrIR .bot b))

/-- Linear-size Frege proof of `(⊤ ∨ b) ↔ ⊤`. -/
private def tfTopOrIffTop (b : BForm) : TreeFregeProof ((BForm.or .top b).iff .top) :=
  tfIffIntro (tfWeaken (.or .top b) (.ax .axTop)) (.ax (.axOrIL .top b))

/-- Linear-size Frege proof of `(⊥ → b) ↔ ⊤`. -/
private def tfBotImpIffTop (b : BForm) : TreeFregeProof ((BForm.imp .bot b).iff .top) :=
  tfIffIntro (tfWeaken (.imp .bot b) (.ax .axTop)) (tfWeaken .top (.ax (.axBotE b)))

/-- Linear-size Frege proof of `(⊤ → b) ↔ b`. -/
private def tfTopImpIffSelf (b : BForm) : TreeFregeProof ((BForm.imp .top b).iff b) :=
  tfIffIntro (tfMP_under (tfId (.imp .top b)) (tfWeaken (.imp .top b) (.ax .axTop)))
    (.ax (.axK b .top))

/-- Linear size bounds for all 12 parametric partial-evaluation base tautologies. -/
private theorem tfBasePartial_sizes (a : BForm) :
    (tfAndBotIffBot a).treeSize ≤ 300 * a.bSize + 300 ∧
    (tfAndTopIffSelf a).treeSize ≤ 300 * a.bSize + 300 ∧
    (tfOrBotIffSelf a).treeSize ≤ 300 * a.bSize + 300 ∧
    (tfOrTopIffTop a).treeSize ≤ 300 * a.bSize + 300 ∧
    (tfImpBotIffNeg a).treeSize ≤ 300 * a.bSize + 300 ∧
    (tfImpTopIffTop a).treeSize ≤ 300 * a.bSize + 300 ∧
    (tfBotAndIffBot a).treeSize ≤ 300 * a.bSize + 300 ∧
    (tfTopAndIffSelf a).treeSize ≤ 300 * a.bSize + 300 ∧
    (tfBotOrIffSelf a).treeSize ≤ 300 * a.bSize + 300 ∧
    (tfTopOrIffTop a).treeSize ≤ 300 * a.bSize + 300 ∧
    (tfBotImpIffTop a).treeSize ≤ 300 * a.bSize + 300 ∧
    (tfTopImpIffSelf a).treeSize ≤ 300 * a.bSize + 300 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := tfIffIntro_size (.ax (.axAndER a .bot)) (.ax (.axBotE (.and a .bot)))
    dsimp only [tfAndBotIffBot, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h ⊢; omega
  · have h := tfIffIntro_size (.ax (.axAndEL a .top))
      (tfAndI_under (tfId a) (tfWeaken a (.ax .axTop)))
    have h2 := tfAndI_under_size (tfId a) (tfWeaken a (.ax .axTop))
    have h3 := tfId_size a
    have h4 := tfWeaken_size a (.ax .axTop)
    dsimp only [tfAndTopIffSelf, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h h2 h3 h4 ⊢
    omega
  · have h := tfIffIntro_size (.mp (.mp (.ax (.axOrE a .bot a)) (tfId a)) (.ax (.axBotE a)))
      (.ax (.axOrIL a .bot))
    have h3 := tfId_size a
    dsimp only [tfOrBotIffSelf, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h h3 ⊢
    omega
  · have h := tfIffIntro_size (tfWeaken (.or a .top) (.ax .axTop)) (.ax (.axOrIR a .top))
    have h2 := tfWeaken_size (.or a .top) (.ax .axTop)
    dsimp only [tfOrTopIffTop, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h h2 ⊢
    omega
  · have h := tfIffIntro_size (.ax (.axNegI a)) (.ax (.axNegE a))
    dsimp only [tfImpBotIffNeg, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h ⊢
    omega
  · have h := tfIffIntro_size (tfWeaken (.imp a .top) (.ax .axTop)) (.ax (.axK .top a))
    have h2 := tfWeaken_size (.imp a .top) (.ax .axTop)
    dsimp only [tfImpTopIffTop, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h h2 ⊢
    omega
  · have h := tfIffIntro_size (.ax (.axAndEL .bot a)) (.ax (.axBotE (.and .bot a)))
    dsimp only [tfBotAndIffBot, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h ⊢
    omega
  · have h := tfIffIntro_size (.ax (.axAndER .top a))
      (tfAndI_under (tfWeaken a (.ax .axTop)) (tfId a))
    have h2 := tfAndI_under_size (tfWeaken a (.ax .axTop)) (tfId a)
    have h3 := tfId_size a
    have h4 := tfWeaken_size a (.ax .axTop)
    dsimp only [tfTopAndIffSelf, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h h2 h3 h4 ⊢
    omega
  · have h := tfIffIntro_size (.mp (.mp (.ax (.axOrE .bot a a)) (.ax (.axBotE a))) (tfId a))
      (.ax (.axOrIR .bot a))
    have h3 := tfId_size a
    dsimp only [tfBotOrIffSelf, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h h3 ⊢
    omega
  · have h := tfIffIntro_size (tfWeaken (.or .top a) (.ax .axTop)) (.ax (.axOrIL .top a))
    have h2 := tfWeaken_size (.or .top a) (.ax .axTop)
    dsimp only [tfTopOrIffTop, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h h2 ⊢
    omega
  · have h := tfIffIntro_size (tfWeaken (.imp .bot a) (.ax .axTop))
      (tfWeaken .top (.ax (.axBotE a)))
    have h2 := tfWeaken_size (.imp .bot a) (.ax .axTop)
    have h3 := tfWeaken_size .top (.ax (.axBotE a))
    dsimp only [tfBotImpIffTop, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h h2 h3 ⊢
    omega
  · have h := tfIffIntro_size
      (tfMP_under (tfId (.imp .top a)) (tfWeaken (.imp .top a) (.ax .axTop)))
      (.ax (.axK a .top))
    have h2 := tfMP_under_size (tfId (.imp .top a)) (tfWeaken (.imp .top a) (.ax .axTop))
    have h3 := tfId_size (.imp .top a)
    have h4 := tfWeaken_size (.imp .top a) (.ax .axTop)
    dsimp only [tfTopImpIffSelf, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h h2 h3 h4 ⊢
    omega

/-- Proof-carrying leaf in the parallel tree-contraction Frege compiler: tracks the original
subformula `orig`, the balanced formula `bal`, and a `DAGFregeProof (orig.iff bal)`. -/
structure ProofLeaf where
  -- Original subformula of `φ`.
  orig : BForm
  -- Balanced formula computed by parallel tree contraction.
  bal : BForm
  -- Constructive `DAGFregeProof` of `orig ↔ bal`.
  proof : DAGFregeProof (orig.iff bal)

/-- Proof-carrying unary summary in the parallel tree-contraction Frege compiler: tracks the
original one-hole context `ctx`, balanced pair `(f0, f1)`, and `DAGFregeProof`s for both holes. -/
structure ProofSummary where
  -- Original one-hole context of `φ`.
  ctx : Ctx
  -- Balanced formula representing `ctx.fill ⊥`.
  f0 : BForm
  -- Balanced formula representing `ctx.fill ⊤`.
  f1 : BForm
  -- Constructive `DAGFregeProof` of `ctx.fill ⊥ ↔ f0`.
  proof0 : DAGFregeProof ((ctx.fill .bot).iff f0)
  -- Constructive `DAGFregeProof` of `ctx.fill ⊤ ↔ f1`.
  proof1 : DAGFregeProof ((ctx.fill .top).iff f1)

/-- Proof-carrying contraction algebra lifting `symAlg` to constructive `DAGFregeProof`s via
`SpiraFormulaBalancing.frege_ctx_shannon` and `dagCongIteBal`. -/
def proofAlg : ContractionAlg ProofLeaf ProofSummary where
  applyUnary s l :=
    { orig := s.ctx.fill l.orig
      bal := iteForm l.bal s.f1 s.f0
      proof := dagIffTrans (dagOfTree (frege_ctx_shannon s.ctx l.orig))
        (dagCongIteBal l.proof s.proof1 s.proof0) }
  compUnary s₁ s₂ :=
    { ctx := s₁.ctx.comp s₂.ctx
      f0 := iteForm s₂.f0 s₁.f1 s₁.f0
      f1 := iteForm s₂.f1 s₁.f1 s₁.f0
      proof0 := dagProofCast
        (congrArg (fun x => x.iff (iteForm s₂.f0 s₁.f1 s₁.f0)) (s₁.ctx.fill_comp s₂.ctx .bot).symm)
        (dagIffTrans (dagOfTree (frege_ctx_shannon s₁.ctx (s₂.ctx.fill .bot)))
          (dagCongIteBal s₂.proof0 s₁.proof1 s₁.proof0))
      proof1 := dagProofCast
        (congrArg (fun x => x.iff (iteForm s₂.f1 s₁.f1 s₁.f0)) (s₁.ctx.fill_comp s₂.ctx .top).symm)
        (dagIffTrans (dagOfTree (frege_ctx_shannon s₁.ctx (s₂.ctx.fill .top)))
          (dagCongIteBal s₂.proof1 s₁.proof1 s₁.proof0)) }
  evalBin op l₁ l₂ :=
    match op with
    | .andOp => ⟨.and l₁.orig l₂.orig, .and l₁.bal l₂.bal, dagCongAnd l₁.proof l₂.proof⟩
    | .orOp => ⟨.or l₁.orig l₂.orig, .or l₁.bal l₂.bal, dagCongOr l₁.proof l₂.proof⟩
    | .impOp => ⟨.imp l₁.orig l₂.orig, .imp l₁.bal l₂.bal, dagCongImp l₁.proof l₂.proof⟩
  partialLeft op l :=
    match op with
    | .andOp =>
        ⟨.andR l.orig .hole, .bot, l.bal,
          dagOfTree (tfAndBotIffBot l.orig),
          dagIffTrans (dagOfTree (tfAndTopIffSelf l.orig)) l.proof⟩
    | .orOp =>
        ⟨.orR l.orig .hole, l.bal, .top,
          dagIffTrans (dagOfTree (tfOrBotIffSelf l.orig)) l.proof,
          dagOfTree (tfOrTopIffTop l.orig)⟩
    | .impOp =>
        ⟨.impR l.orig .hole, .neg l.bal, .top,
          dagIffTrans (dagOfTree (tfImpBotIffNeg l.orig)) (dagCongNeg l.proof),
          dagOfTree (tfImpTopIffTop l.orig)⟩
  partialRight op l :=
    match op with
    | .andOp =>
        ⟨.andL .hole l.orig, .bot, l.bal,
          dagOfTree (tfBotAndIffBot l.orig),
          dagIffTrans (dagOfTree (tfTopAndIffSelf l.orig)) l.proof⟩
    | .orOp =>
        ⟨.orL .hole l.orig, l.bal, .top,
          dagIffTrans (dagOfTree (tfBotOrIffSelf l.orig)) l.proof,
          dagOfTree (tfTopOrIffTop l.orig)⟩
    | .impOp =>
        ⟨.impL .hole l.orig, .top, l.bal,
          dagOfTree (tfBotImpIffTop l.orig),
          dagIffTrans (dagOfTree (tfTopImpIffSelf l.orig)) l.proof⟩

/-- Embed any `BForm` into a proof-carrying `BinTree ProofLeaf ProofSummary`. -/
def proofTreeOfBForm : BForm → BinTree ProofLeaf ProofSummary
  | .var i => .leaf ⟨.var i, .var i, dagIffRefl (.var i)⟩
  | .bot => .leaf ⟨.bot, .bot, dagIffRefl .bot⟩
  | .top => .leaf ⟨.top, .top, dagIffRefl .top⟩
  | .neg a => .unary ⟨.neg .hole, .top, .bot, dagOfTree tfNegBotIffTop, dagOfTree tfNegTopIffBot⟩
      (proofTreeOfBForm a)
  | .and a b => .node .andOp (proofTreeOfBForm a) (proofTreeOfBForm b)
  | .or a b => .node .orOp (proofTreeOfBForm a) (proofTreeOfBForm b)
  | .imp a b => .node .impOp (proofTreeOfBForm a) (proofTreeOfBForm b)

/-- Reconstruct the exact original formula represented by a proof-carrying tree. -/
def proofTreeOrig : BinTree ProofLeaf ProofSummary → BForm
  | .leaf l => l.orig
  | .unary s t => s.ctx.fill (proofTreeOrig t)
  | .node .andOp l r => .and (proofTreeOrig l) (proofTreeOrig r)
  | .node .orOp l r => .or (proofTreeOrig l) (proofTreeOrig r)
  | .node .impOp l r => .imp (proofTreeOrig l) (proofTreeOrig r)

/-- Projecting balanced formulas out of a proof-carrying tree gives a symbolic `symAlg` tree. -/
def proofTreeToSym (T : BinTree ProofLeaf ProofSummary) : BinTree BForm (BForm × BForm) :=
  T.mapLabels (fun l => l.bal) (fun s => (s.f0, s.f1))

/-- `proofTreeToSym (proofTreeOfBForm φ) = symTreeOfBForm φ`. -/
@[simp] theorem proofTreeToSym_ofBForm :
    ∀ φ : BForm, proofTreeToSym (proofTreeOfBForm φ) = symTreeOfBForm φ
  | .var _ | .bot | .top => rfl
  | .neg a => congrArg (BinTree.unary (BForm.top, BForm.bot)) (proofTreeToSym_ofBForm a)
  | .and a b => congrArg₂ (BinTree.node .andOp) (proofTreeToSym_ofBForm a) (proofTreeToSym_ofBForm b)
  | .or a b => congrArg₂ (BinTree.node .orOp) (proofTreeToSym_ofBForm a) (proofTreeToSym_ofBForm b)
  | .imp a b => congrArg₂ (BinTree.node .impOp) (proofTreeToSym_ofBForm a) (proofTreeToSym_ofBForm b)

/-- `proofTreeOfBForm` preserves exact AST size. -/
@[simp] theorem size_proofTreeOfBForm (φ : BForm) : (proofTreeOfBForm φ).size = φ.bSize := by
  have h := congrArg BinTree.size (proofTreeToSym_ofBForm φ)
  simpa only [proofTreeToSym, BinTree.size_mapLabels, size_symTreeOfBForm] using h

/-- `proofTreeOrig (proofTreeOfBForm φ) = φ`. -/
@[simp] theorem proofTreeOrig_ofBForm : ∀ φ : BForm, proofTreeOrig (proofTreeOfBForm φ) = φ
  | .var _ | .bot | .top => rfl
  | .neg a => congrArg BForm.neg (proofTreeOrig_ofBForm a)
  | .and a b => congrArg₂ BForm.and (proofTreeOrig_ofBForm a) (proofTreeOrig_ofBForm b)
  | .or a b => congrArg₂ BForm.or (proofTreeOrig_ofBForm a) (proofTreeOrig_ofBForm b)
  | .imp a b => congrArg₂ BForm.imp (proofTreeOrig_ofBForm a) (proofTreeOrig_ofBForm b)

/-- `compressStep proofAlg` preserves `proofTreeOrig` identically. -/
theorem proofTreeOrig_compressStep :
    ∀ T : BinTree ProofLeaf ProofSummary, proofTreeOrig (compressStep proofAlg T) = proofTreeOrig T
  | .leaf _ => rfl
  | .unary _ (.leaf _) => rfl
  | .unary s₁ (.unary s₂ t) => by
      change (s₁.ctx.comp s₂.ctx).fill (proofTreeOrig (compressStep proofAlg t)) =
        s₁.ctx.fill (s₂.ctx.fill (proofTreeOrig t))
      rw [s₁.ctx.fill_comp, proofTreeOrig_compressStep t]
  | .unary s (.node op l r) => by
      cases op <;> dsimp only [compressStep, proofTreeOrig] <;>
        rw [proofTreeOrig_compressStep l, proofTreeOrig_compressStep r]
  | .node op l r => by
      cases op <;> dsimp only [compressStep, proofTreeOrig] <;>
        rw [proofTreeOrig_compressStep l, proofTreeOrig_compressStep r]

/-- `rakeStep proofAlg` preserves `proofTreeOrig` identically. -/
theorem proofTreeOrig_rakeStep :
    ∀ T : BinTree ProofLeaf ProofSummary, proofTreeOrig (rakeStep proofAlg T) = proofTreeOrig T
  | .leaf _ => rfl
  | .unary _ (.leaf _) => rfl
  | .unary s (.unary s₂ t) =>
      congrArg s.ctx.fill (proofTreeOrig_rakeStep (.unary s₂ t))
  | .unary s (.node op l r) =>
      congrArg s.ctx.fill (proofTreeOrig_rakeStep (.node op l r))
  | .node op (.leaf _) (.leaf _) => by cases op <;> rfl
  | .node op (.leaf a) (.unary q t) => by
      cases op
      · exact congrArg (BForm.and a.orig) (proofTreeOrig_rakeStep (.unary q t))
      · exact congrArg (BForm.or a.orig) (proofTreeOrig_rakeStep (.unary q t))
      · exact congrArg (BForm.imp a.orig) (proofTreeOrig_rakeStep (.unary q t))
  | .node op (.leaf a) (.node op₂ l₂ r₂) => by
      cases op
      · exact congrArg (BForm.and a.orig) (proofTreeOrig_rakeStep (.node op₂ l₂ r₂))
      · exact congrArg (BForm.or a.orig) (proofTreeOrig_rakeStep (.node op₂ l₂ r₂))
      · exact congrArg (BForm.imp a.orig) (proofTreeOrig_rakeStep (.node op₂ l₂ r₂))
  | .node op (.unary q t) (.leaf b) => by
      cases op
      · exact congrArg (fun x => BForm.and x b.orig) (proofTreeOrig_rakeStep (.unary q t))
      · exact congrArg (fun x => BForm.or x b.orig) (proofTreeOrig_rakeStep (.unary q t))
      · exact congrArg (fun x => BForm.imp x b.orig) (proofTreeOrig_rakeStep (.unary q t))
  | .node op (.node op₁ l₁ r₁) (.leaf b) => by
      cases op
      · exact congrArg (fun x => BForm.and x b.orig) (proofTreeOrig_rakeStep (.node op₁ l₁ r₁))
      · exact congrArg (fun x => BForm.or x b.orig) (proofTreeOrig_rakeStep (.node op₁ l₁ r₁))
      · exact congrArg (fun x => BForm.imp x b.orig) (proofTreeOrig_rakeStep (.node op₁ l₁ r₁))
  | .node op (.unary q₁ t₁) (.unary q₂ t₂) => by
      cases op
      · exact congrArg₂ BForm.and (proofTreeOrig_rakeStep (.unary q₁ t₁))
          (proofTreeOrig_rakeStep (.unary q₂ t₂))
      · exact congrArg₂ BForm.or (proofTreeOrig_rakeStep (.unary q₁ t₁))
          (proofTreeOrig_rakeStep (.unary q₂ t₂))
      · exact congrArg₂ BForm.imp (proofTreeOrig_rakeStep (.unary q₁ t₁))
          (proofTreeOrig_rakeStep (.unary q₂ t₂))
  | .node op (.unary q₁ t₁) (.node op₂ l₂ r₂) => by
      cases op
      · exact congrArg₂ BForm.and (proofTreeOrig_rakeStep (.unary q₁ t₁))
          (proofTreeOrig_rakeStep (.node op₂ l₂ r₂))
      · exact congrArg₂ BForm.or (proofTreeOrig_rakeStep (.unary q₁ t₁))
          (proofTreeOrig_rakeStep (.node op₂ l₂ r₂))
      · exact congrArg₂ BForm.imp (proofTreeOrig_rakeStep (.unary q₁ t₁))
          (proofTreeOrig_rakeStep (.node op₂ l₂ r₂))
  | .node op (.node op₁ l₁ r₁) (.unary q₂ t₂) => by
      cases op
      · exact congrArg₂ BForm.and (proofTreeOrig_rakeStep (.node op₁ l₁ r₁))
          (proofTreeOrig_rakeStep (.unary q₂ t₂))
      · exact congrArg₂ BForm.or (proofTreeOrig_rakeStep (.node op₁ l₁ r₁))
          (proofTreeOrig_rakeStep (.unary q₂ t₂))
      · exact congrArg₂ BForm.imp (proofTreeOrig_rakeStep (.node op₁ l₁ r₁))
          (proofTreeOrig_rakeStep (.unary q₂ t₂))
  | .node op (.node op₁ l₁ r₁) (.node op₂ l₂ r₂) => by
      cases op
      · exact congrArg₂ BForm.and (proofTreeOrig_rakeStep (.node op₁ l₁ r₁))
          (proofTreeOrig_rakeStep (.node op₂ l₂ r₂))
      · exact congrArg₂ BForm.or (proofTreeOrig_rakeStep (.node op₁ l₁ r₁))
          (proofTreeOrig_rakeStep (.node op₂ l₂ r₂))
      · exact congrArg₂ BForm.imp (proofTreeOrig_rakeStep (.node op₁ l₁ r₁))
          (proofTreeOrig_rakeStep (.node op₂ l₂ r₂))

/-- Iterated `rakeCompressIter proofAlg` preserves `proofTreeOrig` identically. -/
theorem proofTreeOrig_rakeCompressIter :
    ∀ (k : Nat) (T : BinTree ProofLeaf ProofSummary),
      proofTreeOrig (rakeCompressIter proofAlg k T) = proofTreeOrig T
  | 0, _ => rfl
  | k + 1, T => by
      dsimp only [rakeCompressIter, rakeCompressStep]
      rw [proofTreeOrig_rakeCompressIter k, proofTreeOrig_rakeStep, proofTreeOrig_compressStep]

/-- `proofTreeToSym` commutes with `compressStep`. -/
theorem proofTreeToSym_compressStep :
    ∀ T : BinTree ProofLeaf ProofSummary,
      proofTreeToSym (compressStep proofAlg T) = compressStep symAlg (proofTreeToSym T)
  | .leaf _ => rfl
  | .unary _ (.leaf _) => rfl
  | .unary _ (.unary _ t) =>
      congrArg (BinTree.unary _) (proofTreeToSym_compressStep t)
  | .unary _ (.node op l r) =>
      congrArg (BinTree.unary _)
        (congrArg₂ (BinTree.node op) (proofTreeToSym_compressStep l) (proofTreeToSym_compressStep r))
  | .node op l r =>
      congrArg₂ (BinTree.node op) (proofTreeToSym_compressStep l) (proofTreeToSym_compressStep r)

/-- `proofTreeToSym` commutes with `rakeStep`. -/
theorem proofTreeToSym_rakeStep :
    ∀ T : BinTree ProofLeaf ProofSummary,
      proofTreeToSym (rakeStep proofAlg T) = rakeStep symAlg (proofTreeToSym T)
  | .leaf _ => rfl
  | .unary _ (.leaf _) => rfl
  | .unary _ (.unary s₂ t) =>
      congrArg (BinTree.unary _) (proofTreeToSym_rakeStep (.unary s₂ t))
  | .unary _ (.node op l r) =>
      congrArg (BinTree.unary _) (proofTreeToSym_rakeStep (.node op l r))
  | .node op (.leaf _) (.leaf _) => by cases op <;> rfl
  | .node op (.leaf _) (.unary q t) => by
      cases op <;> exact congrArg (BinTree.unary _) (proofTreeToSym_rakeStep (.unary q t))
  | .node op (.leaf _) (.node op₂ l₂ r₂) => by
      cases op <;> exact congrArg (BinTree.unary _) (proofTreeToSym_rakeStep (.node op₂ l₂ r₂))
  | .node op (.unary q t) (.leaf _) => by
      cases op <;> exact congrArg (BinTree.unary _) (proofTreeToSym_rakeStep (.unary q t))
  | .node op (.node op₁ l₁ r₁) (.leaf _) => by
      cases op <;> exact congrArg (BinTree.unary _) (proofTreeToSym_rakeStep (.node op₁ l₁ r₁))
  | .node op (.unary q₁ t₁) (.unary q₂ t₂) =>
      congrArg₂ (BinTree.node op)
        (proofTreeToSym_rakeStep (.unary q₁ t₁)) (proofTreeToSym_rakeStep (.unary q₂ t₂))
  | .node op (.unary q₁ t₁) (.node op₂ l₂ r₂) =>
      congrArg₂ (BinTree.node op)
        (proofTreeToSym_rakeStep (.unary q₁ t₁)) (proofTreeToSym_rakeStep (.node op₂ l₂ r₂))
  | .node op (.node op₁ l₁ r₁) (.unary q₂ t₂) =>
      congrArg₂ (BinTree.node op)
        (proofTreeToSym_rakeStep (.node op₁ l₁ r₁)) (proofTreeToSym_rakeStep (.unary q₂ t₂))
  | .node op (.node op₁ l₁ r₁) (.node op₂ l₂ r₂) =>
      congrArg₂ (BinTree.node op)
        (proofTreeToSym_rakeStep (.node op₁ l₁ r₁)) (proofTreeToSym_rakeStep (.node op₂ l₂ r₂))

/-- `proofTreeToSym` commutes with `rakeCompressIter`. -/
theorem proofTreeToSym_rakeCompressIter :
    ∀ (k : Nat) (T : BinTree ProofLeaf ProofSummary),
      proofTreeToSym (rakeCompressIter proofAlg k T) =
        rakeCompressIter symAlg k (proofTreeToSym T)
  | 0, _ => rfl
  | k + 1, T => by
      dsimp only [rakeCompressIter, rakeCompressStep]
      rw [proofTreeToSym_rakeCompressIter k, proofTreeToSym_rakeStep, proofTreeToSym_compressStep]

/-- **Direct Tree-Contraction Frege Equivalence Proof (`frege_proves_balanceFormula_iff`):**
Constructively extracts a `DAGFregeProof (φ.iff (balanceFormula φ))` directly from the
`rakeCompressRounds φ.bSize` parallel `RAKE`/`COMPRESS` rounds of `proofAlg`. -/
def frege_proves_balanceFormula_iff (φ : BForm) :
    DAGFregeProof (φ.iff (balanceFormula φ)) :=
  let Tfinal := rakeCompressIter proofAlg (rakeCompressRounds φ.bSize) (proofTreeOfBForm φ)
  have h1 : Tfinal.size = 1 :=
    rakeCompress_terminates_log proofAlg (proofTreeOfBForm φ) (by rw [size_proofTreeOfBForm])
  let defLeaf : ProofLeaf := ⟨.bot, .bot, dagIffRefl .bot⟩
  let lf := Tfinal.rootVal defLeaf
  have hleaf : Tfinal = .leaf lf := binTree_eq_leaf_rootVal_cf defLeaf h1
  have horig : lf.orig = φ := by
    have h := proofTreeOrig_rakeCompressIter (rakeCompressRounds φ.bSize) (proofTreeOfBForm φ)
    dsimp only [Tfinal] at hleaf
    rw [hleaf, proofTreeOrig_ofBForm] at h
    exact h
  have hbal : lf.bal = balanceFormula φ := by
    have h := proofTreeToSym_rakeCompressIter (rakeCompressRounds φ.bSize) (proofTreeOfBForm φ)
    dsimp only [Tfinal] at hleaf
    rw [hleaf, proofTreeToSym_ofBForm] at h
    dsimp only [proofTreeToSym, BinTree.mapLabels] at h
    dsimp only [balanceFormula]
    rw [← h]; rfl
  dagProofCast (congrArg2 BForm.iff horig hbal) lf.proof

/-- Maximum `dagSize` among all `DAGFregeProof`s stored inside a proof-carrying tree. -/
def proofTreeMaxDagSize : BinTree ProofLeaf ProofSummary → Nat
  | .leaf l => l.proof.dagSize
  | .unary s t => max (max s.proof0.dagSize s.proof1.dagSize) (proofTreeMaxDagSize t)
  | .node _ l r => max (proofTreeMaxDagSize l) (proofTreeMaxDagSize r)

/-- Every `orig` formula and every `ctx.weight` in `T` is bounded by `(proofTreeOrig T).bSize`. -/
private theorem proofTree_sub_bSize_le :
    ∀ T : BinTree ProofLeaf ProofSummary,
      (match T with
       | .leaf l => l.orig.bSize ≤ (proofTreeOrig T).bSize
       | .unary s _ => s.ctx.weight ≤ (proofTreeOrig T).bSize
       | .node _ _ _ => True) := by
  intro T
  cases T with
  | leaf _ => exact Nat.le_refl _
  | unary s t =>
      dsimp only [proofTreeOrig]; rw [s.ctx.bSize_fill]; omega
  | node _ _ _ => trivial

/-- Every original formula and context weight in `T` is at most `N` whenever `(proofTreeOrig T).bSize ≤ N`. -/
private def proofTreeOrigBounded (N : Nat) : BinTree ProofLeaf ProofSummary → Prop
  | .leaf l => l.orig.bSize ≤ N
  | .unary s t => s.ctx.weight ≤ N ∧ proofTreeOrigBounded N t
  | .node _ l r => proofTreeOrigBounded N l ∧ proofTreeOrigBounded N r

/-- Monotonicity of `proofTreeOrigBounded`. -/
private theorem proofTreeOrigBounded_mono {M N : Nat} (hMN : M ≤ N) :
    ∀ {T : BinTree ProofLeaf ProofSummary}, proofTreeOrigBounded M T → proofTreeOrigBounded N T
  | .leaf _, h => Nat.le_trans h hMN
  | .unary _ _, ⟨h1, h2⟩ => ⟨Nat.le_trans h1 hMN, proofTreeOrigBounded_mono hMN h2⟩
  | .node _ _ _, ⟨h1, h2⟩ => ⟨proofTreeOrigBounded_mono hMN h1, proofTreeOrigBounded_mono hMN h2⟩

/-- Every proof-carrying tree `T` is orig-bounded by `(proofTreeOrig T).bSize`. -/
private theorem proofTreeOrigBounded_self :
    ∀ T : BinTree ProofLeaf ProofSummary, proofTreeOrigBounded (proofTreeOrig T).bSize T
  | .leaf _ => Nat.le_refl _
  | .unary s t => by
      dsimp only [proofTreeOrigBounded, proofTreeOrig]
      rw [s.ctx.bSize_fill]
      exact ⟨by omega, proofTreeOrigBounded_mono (by omega) (proofTreeOrigBounded_self t)⟩
  | .node op l r => by
      cases op <;> dsimp only [proofTreeOrigBounded, proofTreeOrig, BForm.bSize] <;>
        exact ⟨proofTreeOrigBounded_mono (by omega) (proofTreeOrigBounded_self l),
               proofTreeOrigBounded_mono (by omega) (proofTreeOrigBounded_self r)⟩

/-- Helper size bound for `proofAlg.applyUnary`. -/
private theorem proofAlg_applyUnary_size {N M : Nat} (hNM : N ≤ M) (hN2M : N ^ 2 ≤ M)
    (hN1 : 1 ≤ N) {s : ProofSummary} {l : ProofLeaf}
    (hsW : s.ctx.weight ≤ N) (hlO : l.orig.bSize ≤ N)
    (hs0 : s.f0.bSize ≤ M) (hs1 : s.f1.bSize ≤ M) (hlB : l.bal.bSize ≤ M) :
    (proofAlg.applyUnary s l).proof.dagSize ≤
      4 * max (max s.proof0.dagSize s.proof1.dagSize) l.proof.dagSize + 15000000 * M := by
  dsimp only [proofAlg]
  have htr := dagIffTrans_size (dagOfTree (frege_ctx_shannon s.ctx l.orig))
    (dagCongIteBal l.proof s.proof1 s.proof0)
  have hsh := frege_ctx_shannon_size s.ctx l.orig
  have hcg := (dagCongIteBal_bounds l.proof s.proof1 s.proof0).1
  have hdot := dagOfTree_size (frege_ctx_shannon s.ctx l.orig)
  have hsq : (s.ctx.weight + l.orig.bSize + 1) ^ 2 ≤ 9 * N ^ 2 := by
    have hle : s.ctx.weight + l.orig.bSize + 1 ≤ 3 * N := by omega
    calc (s.ctx.weight + l.orig.bSize + 1) ^ 2
        ≤ (3 * N) ^ 2 := Nat.pow_le_pow_left hle 2
      _ = 9 * N ^ 2 := by rw [Nat.mul_pow]
  have hf1 : (s.ctx.fill l.orig).bSize ≤ 2 * N := by rw [s.ctx.bSize_fill]; omega
  have hfT : (s.ctx.fill .top).bSize ≤ N + 1 := by rw [s.ctx.bSize_fill]; dsimp [BForm.bSize]; omega
  have hfF : (s.ctx.fill .bot).bSize ≤ N + 1 := by rw [s.ctx.bSize_fill]; dsimp [BForm.bSize]; omega
  have hi1 := bSize_iteForm l.orig (s.ctx.fill .top) (s.ctx.fill .bot)
  have hi2 := bSize_iteForm l.bal s.f1 s.f0
  omega

/-- Helper size bound for `proofAlg.compUnary`. -/
private theorem proofAlg_compUnary_size {N M : Nat} (hNM : N ≤ M) (hN2M : N ^ 2 ≤ M)
    (hN1 : 1 ≤ N) {s₁ s₂ : ProofSummary}
    (hs1W : s₁.ctx.weight ≤ N) (hs2W : s₂.ctx.weight ≤ N)
    (h10 : s₁.f0.bSize ≤ M) (h11 : s₁.f1.bSize ≤ M)
    (h20 : s₂.f0.bSize ≤ M) (h21 : s₂.f1.bSize ≤ M) :
    max (proofAlg.compUnary s₁ s₂).proof0.dagSize (proofAlg.compUnary s₁ s₂).proof1.dagSize ≤
      4 * max (max s₁.proof0.dagSize s₁.proof1.dagSize)
              (max s₂.proof0.dagSize s₂.proof1.dagSize) + 15000000 * M := by
  have hcore : ∀ (b : BForm) (fb : BForm) (pb : DAGFregeProof ((s₂.ctx.fill b).iff fb)),
      b.bSize = 1 → fb.bSize ≤ M →
      (dagIffTrans (dagOfTree (frege_ctx_shannon s₁.ctx (s₂.ctx.fill b)))
        (dagCongIteBal pb s₁.proof1 s₁.proof0)).dagSize ≤
        4 * max (max s₁.proof0.dagSize s₁.proof1.dagSize) pb.dagSize + 15000000 * M := by
    intro b fb pb hb1 hfb
    have htr := dagIffTrans_size (dagOfTree (frege_ctx_shannon s₁.ctx (s₂.ctx.fill b)))
      (dagCongIteBal pb s₁.proof1 s₁.proof0)
    have hsh := frege_ctx_shannon_size s₁.ctx (s₂.ctx.fill b)
    have hcg := (dagCongIteBal_bounds pb s₁.proof1 s₁.proof0).1
    have hdot := dagOfTree_size (frege_ctx_shannon s₁.ctx (s₂.ctx.fill b))
    have h2b : (s₂.ctx.fill b).bSize ≤ N + 1 := by rw [s₂.ctx.bSize_fill]; omega
    have hsq : (s₁.ctx.weight + (s₂.ctx.fill b).bSize + 1) ^ 2 ≤ 16 * N ^ 2 := by
      have hle : s₁.ctx.weight + (s₂.ctx.fill b).bSize + 1 ≤ 4 * N := by omega
      calc (s₁.ctx.weight + (s₂.ctx.fill b).bSize + 1) ^ 2
          ≤ (4 * N) ^ 2 := Nat.pow_le_pow_left hle 2
        _ = 16 * N ^ 2 := by rw [Nat.mul_pow]
    have hf1 : (s₁.ctx.fill (s₂.ctx.fill b)).bSize ≤ 2 * N + 1 := by rw [s₁.ctx.bSize_fill]; omega
    have hfT : (s₁.ctx.fill .top).bSize ≤ N + 1 := by rw [s₁.ctx.bSize_fill]; dsimp [BForm.bSize]; omega
    have hfF : (s₁.ctx.fill .bot).bSize ≤ N + 1 := by rw [s₁.ctx.bSize_fill]; dsimp [BForm.bSize]; omega
    have hi1 := bSize_iteForm (s₂.ctx.fill b) (s₁.ctx.fill .top) (s₁.ctx.fill .bot)
    have hi2 := bSize_iteForm fb s₁.f1 s₁.f0
    omega
  dsimp only [proofAlg]
  rw [dagProofCast_size, dagProofCast_size]
  have h0 := hcore .bot s₂.f0 s₂.proof0 rfl h20
  have h1 := hcore .top s₂.f1 s₂.proof1 rfl h21
  omega

/-- Helper size bound for `proofAlg.evalBin`. -/
private theorem proofAlg_evalBin_size {N M : Nat} (hNM : N ≤ M) (hN1 : 1 ≤ N)
    (op : BinOp) {l₁ l₂ : ProofLeaf}
    (ho1 : l₁.orig.bSize ≤ N) (ho2 : l₂.orig.bSize ≤ N)
    (hb1 : l₁.bal.bSize ≤ M) (hb2 : l₂.bal.bSize ≤ M) :
    (proofAlg.evalBin op l₁ l₂).proof.dagSize ≤
      4 * max l₁.proof.dagSize l₂.proof.dagSize + 15000000 * M := by
  cases op with
  | andOp =>
      have h := (dagCongAnd_bounds l₁.proof l₂.proof).1
      dsimp only [proofAlg]; omega
  | orOp =>
      have h := (dagCongOr_bounds l₁.proof l₂.proof).1
      dsimp only [proofAlg]; omega
  | impOp =>
      have h := (dagCongImp_bounds l₁.proof l₂.proof).1
      dsimp only [proofAlg]; omega

/-- Helper size bound for `proofAlg.partialLeft`. -/
private theorem proofAlg_partialLeft_size {N M : Nat} (hNM : N ≤ M) (hN1 : 1 ≤ N)
    (op : BinOp) {l : ProofLeaf} (ho : l.orig.bSize ≤ N) (hb : l.bal.bSize ≤ M) :
    max (proofAlg.partialLeft op l).proof0.dagSize (proofAlg.partialLeft op l).proof1.dagSize ≤
      4 * l.proof.dagSize + 15000000 * M := by
  rcases tfBasePartial_sizes l.orig with ⟨hb1, hb2, hb3, hb4, hb5, hb6, _, _, _, _, _, _⟩
  cases op with
  | andOp =>
      change max (dagOfTree (tfAndBotIffBot l.orig)).dagSize
        (dagIffTrans (dagOfTree (tfAndTopIffSelf l.orig)) l.proof).dagSize ≤ _
      have h0 := dagOfTree_size (tfAndBotIffBot l.orig)
      have htr := dagIffTrans_size (dagOfTree (tfAndTopIffSelf l.orig)) l.proof
      have h1 := dagOfTree_size (tfAndTopIffSelf l.orig)
      dsimp only [BForm.bSize] at htr; omega
  | orOp =>
      change max (dagIffTrans (dagOfTree (tfOrBotIffSelf l.orig)) l.proof).dagSize
        (dagOfTree (tfOrTopIffTop l.orig)).dagSize ≤ _
      have htr := dagIffTrans_size (dagOfTree (tfOrBotIffSelf l.orig)) l.proof
      have h0 := dagOfTree_size (tfOrBotIffSelf l.orig)
      have h1 := dagOfTree_size (tfOrTopIffTop l.orig)
      dsimp only [BForm.bSize] at htr; omega
  | impOp =>
      change max (dagIffTrans (dagOfTree (tfImpBotIffNeg l.orig)) (dagCongNeg l.proof)).dagSize
        (dagOfTree (tfImpTopIffTop l.orig)).dagSize ≤ _
      have htr := dagIffTrans_size (dagOfTree (tfImpBotIffNeg l.orig)) (dagCongNeg l.proof)
      have h0 := dagOfTree_size (tfImpBotIffNeg l.orig)
      have hng := (dagCongNeg_bounds l.proof).1
      have h1 := dagOfTree_size (tfImpTopIffTop l.orig)
      dsimp only [BForm.bSize] at htr; omega

/-- Helper size bound for `proofAlg.partialRight`. -/
private theorem proofAlg_partialRight_size {N M : Nat} (hNM : N ≤ M) (hN1 : 1 ≤ N)
    (op : BinOp) {l : ProofLeaf} (ho : l.orig.bSize ≤ N) (hb : l.bal.bSize ≤ M) :
    max (proofAlg.partialRight op l).proof0.dagSize (proofAlg.partialRight op l).proof1.dagSize ≤
      4 * l.proof.dagSize + 15000000 * M := by
  rcases tfBasePartial_sizes l.orig with ⟨_, _, _, _, _, _, hb7, hb8, hb9, hb10, hb11, hb12⟩
  cases op with
  | andOp =>
      change max (dagOfTree (tfBotAndIffBot l.orig)).dagSize
        (dagIffTrans (dagOfTree (tfTopAndIffSelf l.orig)) l.proof).dagSize ≤ _
      have h0 := dagOfTree_size (tfBotAndIffBot l.orig)
      have htr := dagIffTrans_size (dagOfTree (tfTopAndIffSelf l.orig)) l.proof
      have h1 := dagOfTree_size (tfTopAndIffSelf l.orig)
      dsimp only [BForm.bSize] at htr; omega
  | orOp =>
      change max (dagIffTrans (dagOfTree (tfBotOrIffSelf l.orig)) l.proof).dagSize
        (dagOfTree (tfTopOrIffTop l.orig)).dagSize ≤ _
      have htr := dagIffTrans_size (dagOfTree (tfBotOrIffSelf l.orig)) l.proof
      have h0 := dagOfTree_size (tfBotOrIffSelf l.orig)
      have h1 := dagOfTree_size (tfTopOrIffTop l.orig)
      dsimp only [BForm.bSize] at htr; omega
  | impOp =>
      change max (dagOfTree (tfBotImpIffTop l.orig)).dagSize
        (dagIffTrans (dagOfTree (tfTopImpIffSelf l.orig)) l.proof).dagSize ≤ _
      have h0 := dagOfTree_size (tfBotImpIffTop l.orig)
      have htr := dagIffTrans_size (dagOfTree (tfTopImpIffSelf l.orig)) l.proof
      have h1 := dagOfTree_size (tfTopImpIffSelf l.orig)
      dsimp only [BForm.bSize] at htr; omega

/-- Structural unfolding lemmas for `symTreeMaxSize (proofTreeToSym T)`. -/
private theorem symTreeMaxSize_proofTreeToSym_leaf (l : ProofLeaf) :
    symTreeMaxSize (proofTreeToSym (.leaf l)) = l.bal.bSize := rfl

private theorem symTreeMaxSize_proofTreeToSym_unary (s : ProofSummary)
    (t : BinTree ProofLeaf ProofSummary) :
    symTreeMaxSize (proofTreeToSym (.unary s t)) =
      max (max s.f0.bSize s.f1.bSize) (symTreeMaxSize (proofTreeToSym t)) := rfl

private theorem symTreeMaxSize_proofTreeToSym_node (op : BinOp)
    (l r : BinTree ProofLeaf ProofSummary) :
    symTreeMaxSize (proofTreeToSym (.node op l r)) =
      max (symTreeMaxSize (proofTreeToSym l)) (symTreeMaxSize (proofTreeToSym r)) := rfl

/-- One `compressStep proofAlg` satisfies `maxDagSize' ≤ 4 * maxDagSize + 15000000 * M`. -/
private theorem proofTreeMaxDagSize_compressStep {N M : Nat} (hNM : N ≤ M) (hN2M : N ^ 2 ≤ M)
    (hN1 : 1 ≤ N) :
    ∀ T : BinTree ProofLeaf ProofSummary,
      proofTreeOrigBounded N T → symTreeMaxSize (proofTreeToSym T) ≤ M →
      proofTreeMaxDagSize (compressStep proofAlg T) ≤
        4 * proofTreeMaxDagSize T + 15000000 * M
  | .leaf _, _, _ => by dsimp only [compressStep, proofTreeMaxDagSize]; omega
  | .unary _ (.leaf _), _, _ => by dsimp only [compressStep, proofTreeMaxDagSize]; omega
  | .unary s₁ (.unary s₂ t), ⟨hw1, hw2, hbt⟩, hM => by
      simp only [symTreeMaxSize_proofTreeToSym_unary] at hM
      have ht := proofTreeMaxDagSize_compressStep hNM hN2M hN1 t hbt (by omega)
      have hc := proofAlg_compUnary_size hNM hN2M hN1 hw1 hw2
        (by omega) (by omega) (by omega) (by omega)
      dsimp only [compressStep, proofTreeMaxDagSize] at ht ⊢
      omega
  | .unary s (.node op l r), ⟨_, hbl, hbr⟩, hM => by
      simp only [symTreeMaxSize_proofTreeToSym_unary, symTreeMaxSize_proofTreeToSym_node] at hM
      have hl := proofTreeMaxDagSize_compressStep hNM hN2M hN1 l hbl (by omega)
      have hr := proofTreeMaxDagSize_compressStep hNM hN2M hN1 r hbr (by omega)
      dsimp only [compressStep, proofTreeMaxDagSize] at hl hr ⊢
      omega
  | .node op l r, ⟨hbl, hbr⟩, hM => by
      simp only [symTreeMaxSize_proofTreeToSym_node] at hM
      have hl := proofTreeMaxDagSize_compressStep hNM hN2M hN1 l hbl (by omega)
      have hr := proofTreeMaxDagSize_compressStep hNM hN2M hN1 r hbr (by omega)
      dsimp only [compressStep, proofTreeMaxDagSize] at hl hr ⊢
      omega

/-- One `rakeStep proofAlg` satisfies `maxDagSize' ≤ 4 * maxDagSize + 15000000 * M`. -/
private theorem proofTreeMaxDagSize_rakeStep {N M : Nat} (hNM : N ≤ M) (hN2M : N ^ 2 ≤ M)
    (hN1 : 1 ≤ N) :
    ∀ T : BinTree ProofLeaf ProofSummary,
      proofTreeOrigBounded N T → symTreeMaxSize (proofTreeToSym T) ≤ M →
      proofTreeMaxDagSize (rakeStep proofAlg T) ≤
        4 * proofTreeMaxDagSize T + 15000000 * M
  | .leaf _, _, _ => by dsimp only [rakeStep, proofTreeMaxDagSize]; omega
  | .unary s (.leaf l), ⟨hw, ho⟩, hM => by
      simp only [symTreeMaxSize_proofTreeToSym_unary, symTreeMaxSize_proofTreeToSym_leaf] at hM
      have ha := proofAlg_applyUnary_size hNM hN2M hN1 hw ho (by omega) (by omega) (by omega)
      dsimp only [rakeStep, proofTreeMaxDagSize]; omega
  | .unary s (.unary s₂ t), ⟨_, hbt⟩, hM => by
      rw [symTreeMaxSize_proofTreeToSym_unary] at hM
      have h := proofTreeMaxDagSize_rakeStep hNM hN2M hN1 (.unary s₂ t) hbt (by omega)
      dsimp only [rakeStep, proofTreeMaxDagSize] at h ⊢; omega
  | .unary s (.node op l r), ⟨_, hbt⟩, hM => by
      rw [symTreeMaxSize_proofTreeToSym_unary] at hM
      have h := proofTreeMaxDagSize_rakeStep hNM hN2M hN1 (.node op l r) hbt (by omega)
      dsimp only [rakeStep, proofTreeMaxDagSize] at h ⊢; omega
  | .node op (.leaf l₁) (.leaf l₂), ⟨ho1, ho2⟩, hM => by
      simp only [symTreeMaxSize_proofTreeToSym_node, symTreeMaxSize_proofTreeToSym_leaf] at hM
      have he := proofAlg_evalBin_size hNM hN1 op ho1 ho2 (by omega) (by omega)
      dsimp only [rakeStep, proofTreeMaxDagSize]; omega
  | .node op (.leaf a) (.unary s₂ t), ⟨ho, hbr⟩, hM => by
      rw [symTreeMaxSize_proofTreeToSym_node, symTreeMaxSize_proofTreeToSym_leaf] at hM
      have hp := proofAlg_partialLeft_size hNM hN1 op ho (by omega)
      have hr := proofTreeMaxDagSize_rakeStep hNM hN2M hN1 (.unary s₂ t) hbr (by omega)
      dsimp only [rakeStep, proofTreeMaxDagSize] at hr ⊢; omega
  | .node op (.leaf a) (.node op₂ l₂ r₂), ⟨ho, hbr⟩, hM => by
      rw [symTreeMaxSize_proofTreeToSym_node, symTreeMaxSize_proofTreeToSym_leaf] at hM
      have hp := proofAlg_partialLeft_size hNM hN1 op ho (by omega)
      have hr := proofTreeMaxDagSize_rakeStep hNM hN2M hN1 (.node op₂ l₂ r₂) hbr (by omega)
      dsimp only [rakeStep, proofTreeMaxDagSize] at hr ⊢; omega
  | .node op (.unary s₁ t) (.leaf b), ⟨hbl, ho⟩, hM => by
      rw [symTreeMaxSize_proofTreeToSym_node, symTreeMaxSize_proofTreeToSym_leaf] at hM
      have hp := proofAlg_partialRight_size hNM hN1 op ho (by omega)
      have hl := proofTreeMaxDagSize_rakeStep hNM hN2M hN1 (.unary s₁ t) hbl (by omega)
      dsimp only [rakeStep, proofTreeMaxDagSize] at hl ⊢; omega
  | .node op (.node op₁ l₁ r₁) (.leaf b), ⟨hbl, ho⟩, hM => by
      rw [symTreeMaxSize_proofTreeToSym_node, symTreeMaxSize_proofTreeToSym_leaf] at hM
      have hp := proofAlg_partialRight_size hNM hN1 op ho (by omega)
      have hl := proofTreeMaxDagSize_rakeStep hNM hN2M hN1 (.node op₁ l₁ r₁) hbl (by omega)
      dsimp only [rakeStep, proofTreeMaxDagSize] at hl ⊢; omega
  | .node op (.unary s₁ t₁) (.unary s₂ t₂), ⟨hbl, hbr⟩, hM => by
      rw [symTreeMaxSize_proofTreeToSym_node] at hM
      have hl := proofTreeMaxDagSize_rakeStep hNM hN2M hN1 (.unary s₁ t₁) hbl (by omega)
      have hr := proofTreeMaxDagSize_rakeStep hNM hN2M hN1 (.unary s₂ t₂) hbr (by omega)
      dsimp only [rakeStep, proofTreeMaxDagSize] at hl hr ⊢; omega
  | .node op (.unary s₁ t₁) (.node op₂ l₂ r₂), ⟨hbl, hbr⟩, hM => by
      rw [symTreeMaxSize_proofTreeToSym_node] at hM
      have hl := proofTreeMaxDagSize_rakeStep hNM hN2M hN1 (.unary s₁ t₁) hbl (by omega)
      have hr := proofTreeMaxDagSize_rakeStep hNM hN2M hN1 (.node op₂ l₂ r₂) hbr (by omega)
      dsimp only [rakeStep, proofTreeMaxDagSize] at hl hr ⊢; omega
  | .node op (.node op₁ l₁ r₁) (.unary s₂ t₂), ⟨hbl, hbr⟩, hM => by
      rw [symTreeMaxSize_proofTreeToSym_node] at hM
      have hl := proofTreeMaxDagSize_rakeStep hNM hN2M hN1 (.node op₁ l₁ r₁) hbl (by omega)
      have hr := proofTreeMaxDagSize_rakeStep hNM hN2M hN1 (.unary s₂ t₂) hbr (by omega)
      dsimp only [rakeStep, proofTreeMaxDagSize] at hl hr ⊢; omega
  | .node op (.node op₁ l₁ r₁) (.node op₂ l₂ r₂), ⟨hbl, hbr⟩, hM => by
      rw [symTreeMaxSize_proofTreeToSym_node] at hM
      have hl := proofTreeMaxDagSize_rakeStep hNM hN2M hN1 (.node op₁ l₁ r₁) hbl (by omega)
      have hr := proofTreeMaxDagSize_rakeStep hNM hN2M hN1 (.node op₂ l₂ r₂) hbr (by omega)
      dsimp only [rakeStep, proofTreeMaxDagSize] at hl hr ⊢; omega

/-- Initial proof-carrying tree `proofTreeOfBForm φ` has constant `proofTreeMaxDagSize ≤ 500`. -/
private theorem proofTreeMaxDagSize_ofBForm :
    ∀ φ : BForm, proofTreeMaxDagSize (proofTreeOfBForm φ) ≤ 500
  | .var i => by
      have h := dagIffRefl_size (.var i)
      dsimp only [proofTreeOfBForm, proofTreeMaxDagSize, BForm.bSize] at h ⊢; omega
  | .bot => by
      have h := dagIffRefl_size .bot
      dsimp only [proofTreeOfBForm, proofTreeMaxDagSize, BForm.bSize] at h ⊢; omega
  | .top => by
      have h := dagIffRefl_size .top
      dsimp only [proofTreeOfBForm, proofTreeMaxDagSize, BForm.bSize] at h ⊢; omega
  | .neg a => by
      have ha := proofTreeMaxDagSize_ofBForm a
      have h0 : (dagOfTree tfNegBotIffTop).dagSize ≤ 500 := by
        rw [dagOfTree_size]
        have h1 := tfIffIntro_size (tfWeaken (.neg .bot) (.ax .axTop))
          (tfWeaken .top (.mp (.ax (.axNegI .bot)) (tfId .bot)))
        have h2 := tfWeaken_size (.neg .bot) (.ax .axTop)
        have h3 := tfWeaken_size .top (.mp (.ax (.axNegI .bot)) (tfId .bot))
        have h4 := tfId_size .bot
        dsimp only [tfNegBotIffTop, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 h3 h4 ⊢
        omega
      have h1 : (dagOfTree tfNegTopIffBot).dagSize ≤ 500 := by
        rw [dagOfTree_size]
        have h1' := tfIffIntro_size
          (tfMP_under (.ax (.axNegE .top)) (tfWeaken (.neg .top) (.ax .axTop)))
          (.ax (.axBotE (.neg .top)))
        have h2 := tfMP_under_size (.ax (.axNegE .top)) (tfWeaken (.neg .top) (.ax .axTop))
        have h3 := tfWeaken_size (.neg .top) (.ax .axTop)
        dsimp only [tfNegTopIffBot, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1' h2 h3 ⊢
        omega
      change max (max (dagOfTree tfNegBotIffTop).dagSize (dagOfTree tfNegTopIffBot).dagSize)
        (proofTreeMaxDagSize (proofTreeOfBForm a)) ≤ 500
      omega
  | .and a b | .or a b | .imp a b => by
      have ha := proofTreeMaxDagSize_ofBForm a
      have hb := proofTreeMaxDagSize_ofBForm b
      dsimp only [proofTreeOfBForm, proofTreeMaxDagSize]; omega

/-- **Polynomial Size Bound for Tree-Contraction Frege Equivalence
(`frege_proves_balanceFormula_iff_size`):**
For every arbitrary unbalanced formula `φ`, the proof extracted directly from parallel
`RAKE`/`COMPRESS` satisfies
`(frege_proves_balanceFormula_iff φ).dagSize ≤ 2 * 10 ^ 16 * φ.bSize ^ 24`. -/
theorem frege_proves_balanceFormula_iff_size (φ : BForm) :
    (frege_proves_balanceFormula_iff φ).dagSize ≤ 2 * 10 ^ 16 * φ.bSize ^ 24 := by
  let N := φ.bSize
  have hN1 : 1 ≤ N := φ.bSize_pos
  let R := rakeCompressRounds N
  let M := 12288 * N ^ 12
  have hN_le_N12 : N ≤ N ^ 12 := by
    calc N = N ^ 1 := (Nat.pow_one N).symm
      _ ≤ N ^ 12 := Nat.pow_le_pow_right hN1 (by omega)
  have hN2_le_N12 : N ^ 2 ≤ N ^ 12 := Nat.pow_le_pow_right hN1 (by omega)
  have hNM : N ≤ M := by dsimp only [M]; omega
  have hN2M : N ^ 2 ≤ M := by dsimp only [M]; omega
  let K := 10 ^ 8 * M
  have hIter : ∀ (k : Nat) (T : BinTree ProofLeaf ProofSummary),
      (proofTreeOrig T).bSize = N →
      16 ^ k * (symTreeMaxSize (proofTreeToSym T) + 2) ≤ M →
      proofTreeMaxDagSize (rakeCompressIter proofAlg k T) + K ≤
        16 ^ k * (proofTreeMaxDagSize T + K) := by
    intro k
    induction k with
    | zero => intro T _ _; simp [rakeCompressIter]
    | succ k ih =>
        intro T hOrig hSymPow
        dsimp only [rakeCompressIter, rakeCompressStep]
        have h16k_pos : 1 ≤ 16 ^ k := Nat.pow_pos (by omega)
        have hT_sym : symTreeMaxSize (proofTreeToSym T) ≤ M := by
          have h1 : symTreeMaxSize (proofTreeToSym T) + 2 ≤
              16 ^ (k + 1) * (symTreeMaxSize (proofTreeToSym T) + 2) :=
            Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
          omega
        have hTc_sym_le : symTreeMaxSize (proofTreeToSym (compressStep proofAlg T)) + 2 ≤
            4 * (symTreeMaxSize (proofTreeToSym T) + 2) := by
          rw [proofTreeToSym_compressStep]
          exact symTreeMaxSize_compressStep (proofTreeToSym T)
        have hTc_sym : symTreeMaxSize (proofTreeToSym (compressStep proofAlg T)) ≤ M := by
          have h4 : 4 * (symTreeMaxSize (proofTreeToSym T) + 2) ≤
              16 ^ (k + 1) * (symTreeMaxSize (proofTreeToSym T) + 2) := by
            have h4le : 4 ≤ 16 ^ (k + 1) := by rw [Nat.pow_succ]; omega
            exact Nat.mul_le_mul_right _ h4le
          omega
        have hTr_sym : 16 ^ k *
            (symTreeMaxSize (proofTreeToSym (rakeStep proofAlg (compressStep proofAlg T))) + 2) ≤
            M := by
          rw [proofTreeToSym_rakeStep, proofTreeToSym_compressStep]
          have hr := symTreeMaxSize_rakeStep (compressStep symAlg (proofTreeToSym T))
          have hc := symTreeMaxSize_compressStep (proofTreeToSym T)
          have h16 : symTreeMaxSize (rakeStep symAlg (compressStep symAlg (proofTreeToSym T))) + 2 ≤
              16 * (symTreeMaxSize (proofTreeToSym T) + 2) := by omega
          calc 16 ^ k * (symTreeMaxSize (rakeStep symAlg (compressStep symAlg (proofTreeToSym T))) + 2)
              ≤ 16 ^ k * (16 * (symTreeMaxSize (proofTreeToSym T) + 2)) :=
                Nat.mul_le_mul_left _ h16
            _ = 16 ^ (k + 1) * (symTreeMaxSize (proofTreeToSym T) + 2) := by
                rw [Nat.pow_succ, Nat.mul_assoc]
            _ ≤ M := hSymPow
        have hOrigC : (proofTreeOrig (compressStep proofAlg T)).bSize = N := by
          rw [proofTreeOrig_compressStep, hOrig]
        have hOrigR : (proofTreeOrig (rakeStep proofAlg (compressStep proofAlg T))).bSize = N := by
          rw [proofTreeOrig_rakeStep, hOrigC]
        have hObT : proofTreeOrigBounded N T := by rw [← hOrig]; exact proofTreeOrigBounded_self T
        have hObC : proofTreeOrigBounded N (compressStep proofAlg T) := by
          rw [← hOrigC]; exact proofTreeOrigBounded_self _
        have hStepC := proofTreeMaxDagSize_compressStep hNM hN2M hN1 T hObT hT_sym
        have hStepR := proofTreeMaxDagSize_rakeStep hNM hN2M hN1 (compressStep proofAlg T) hObC hTc_sym
        have hOne : proofTreeMaxDagSize (rakeStep proofAlg (compressStep proofAlg T)) + K ≤
            16 * (proofTreeMaxDagSize T + K) := by
          dsimp only [K]; omega
        have hRec := ih (rakeStep proofAlg (compressStep proofAlg T)) hOrigR hTr_sym
        calc proofTreeMaxDagSize (rakeCompressIter proofAlg k (rakeStep proofAlg (compressStep proofAlg T))) + K
            ≤ 16 ^ k * (proofTreeMaxDagSize (rakeStep proofAlg (compressStep proofAlg T)) + K) := hRec
          _ ≤ 16 ^ k * (16 * (proofTreeMaxDagSize T + K)) := Nat.mul_le_mul_left _ hOne
          _ = 16 ^ (k + 1) * (proofTreeMaxDagSize T + K) := by rw [Nat.pow_succ, Nat.mul_assoc]
  have hpowR : 16 ^ R ≤ 4096 * N ^ 12 := sixteen_pow_rakeCompressRounds_le hN1
  have hSymInit : 16 ^ R * (symTreeMaxSize (proofTreeToSym (proofTreeOfBForm φ)) + 2) ≤ M := by
    rw [proofTreeToSym_ofBForm, symTreeMaxSize_ofBForm]
    have hm := Nat.mul_le_mul_right 3 hpowR
    dsimp only [M]; omega
  have hFinal := hIter R (proofTreeOfBForm φ) (by rw [proofTreeOrig_ofBForm]) hSymInit
  have hInit := proofTreeMaxDagSize_ofBForm φ
  have h1 : (rakeCompressIter proofAlg R (proofTreeOfBForm φ)).size = 1 :=
    rakeCompress_terminates_log proofAlg (proofTreeOfBForm φ) (by rw [size_proofTreeOfBForm])
  let defLeaf : ProofLeaf := ⟨.bot, .bot, dagIffRefl .bot⟩
  have hleaf := binTree_eq_leaf_rootVal_cf defLeaf h1
  dsimp only [frege_proves_balanceFormula_iff]
  rw [dagProofCast_size]
  have hM_pos : 1 ≤ M := by dsimp only [M]; have : 1 ≤ N ^ 12 := Nat.pow_pos hN1; omega
  have hleaf_sz : ((rakeCompressIter proofAlg R (proofTreeOfBForm φ)).rootVal defLeaf).proof.dagSize ≤
      proofTreeMaxDagSize (rakeCompressIter proofAlg R (proofTreeOfBForm φ)) := by
    rw [hleaf]; rfl
  have hPK : proofTreeMaxDagSize (proofTreeOfBForm φ) + K ≤ 2 * K := by dsimp only [K]; omega
  have hprod : 16 ^ R * (proofTreeMaxDagSize (proofTreeOfBForm φ) + K) ≤ 2 * 10 ^ 16 * N ^ 24 := by
    calc 16 ^ R * (proofTreeMaxDagSize (proofTreeOfBForm φ) + K)
        ≤ (4096 * N ^ 12) * (2 * K) := Nat.mul_le_mul hpowR hPK
      _ = (4096 * 2 * 10 ^ 8 * 12288) * (N ^ 12 * N ^ 12) := by
            dsimp only [K, M]; ring
      _ = (4096 * 2 * 10 ^ 8 * 12288) * N ^ 24 := by rw [← Nat.pow_add]
      _ ≤ 2 * 10 ^ 16 * N ^ 24 := Nat.mul_le_mul_right _ (by decide)
  dsimp only [N, R, defLeaf] at hprod hFinal hleaf_sz ⊢
  omega

/-- Helper: `Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1`. -/
private theorem log2_mul_le (a b : Nat) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases h : a * b = 0
  · rw [h]; exact Nat.zero_le _
  · have ha : a ≠ 0 := fun h0 => h (by simp [h0])
    have hb : b ≠ 0 := fun h0 => h (by simp [h0])
    by_contra hgt
    have hge : Nat.log2 a + Nat.log2 b + 2 ≤ Nat.log2 (a * b) := by omega
    have hp1 : 2 ^ (Nat.log2 a + Nat.log2 b + 2) ≤ a * b :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) hge) (Nat.log2_self_le h)
    have hlt_a : a < 2 ^ (Nat.log2 a + 1) := (Nat.log2_lt ha).mp (Nat.lt_succ_self _)
    have hlt_b : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
    have hmul : a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hlt_a hlt_b
    rw [← Nat.pow_add] at hmul
    have heq : Nat.log2 a + 1 + (Nat.log2 b + 1) = Nat.log2 a + Nat.log2 b + 2 := by omega
    rw [heq] at hmul; omega

/-- Helper: `Nat.log2 (x ^ k) ≤ k * (Nat.log2 x + 1)`. -/
private theorem log2_pow_le (x : Nat) : ∀ k : Nat, Nat.log2 (x ^ k) ≤ k * (Nat.log2 x + 1)
  | 0 => by simp only [Nat.pow_zero, Nat.zero_mul]; decide
  | k + 1 => by
      rw [Nat.pow_succ', Nat.add_mul, Nat.one_mul]
      have h1 := log2_mul_le x (x ^ k)
      have ih := log2_pow_le x k
      omega

/-- Helper: `10 ^ (3 * m) ≤ b ^ (10 * m)` for every `2 ≤ b` since `1000 ≤ 1024`. -/
private theorem ten_pow_three_mul_le_pow_ten_mul {b : Nat} (hb : 2 ≤ b) (m : Nat) :
    10 ^ (3 * m) ≤ b ^ (10 * m) := by
  rw [Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_le_pow_left
    (Nat.le_trans (by decide : 10 ^ 3 ≤ 2 ^ 10) (Nat.pow_le_pow_left hb 10)) m

/-- Helper: `Nat.log2 (2 * 10 ^ 201) ≤ 672`. -/
private theorem log2_two_mul_ten_201_le : Nat.log2 (2 * 10 ^ 201) ≤ 672 := by
  have h1 : 10 ^ 201 = (10 ^ 3) ^ 67 := by
    rw [← Nat.pow_mul]
  rw [h1]
  have h2 := log2_mul_le 2 ((10 ^ 3) ^ 67)
  have h3 := log2_pow_le (10 ^ 3) 67
  have h4 : Nat.log2 2 = 1 := rfl
  have h5 : Nat.log2 (10 ^ 3) = 9 := by decide
  omega

/-- **Unconditional `O(log |φ|)`-Depth `NC¹`-Frege Equivalence Between `spiraBalance φ` and
`balanceFormula φ` (`logDepthFrege_spiraBalance_iff_balanceFormula`):**
For EVERY arbitrary unbalanced formula `φ`, there exist BOTH a polynomial-size `O(log |φ|)`-depth
`DAGFregeProof ((spiraBalance φ).iff (balanceFormula φ))` AND a polynomial-size `O(log |φ|)`-depth
`TreeFregeProof ((spiraBalance φ).iff (balanceFormula φ))`. -/
theorem logDepthFrege_spiraBalance_iff_balanceFormula (φ : BForm) :
    (∃ π : DAGFregeProof ((spiraBalance φ).iff (balanceFormula φ)),
      π.dagSize ≤ 10 ^ 200 * (φ.bSize + 1) ^ 240 ∧
      π.dagMaxDepth ≤ 400 * Nat.log2 (φ.bSize + 2) + 1400) ∧
    (∃ τ : TreeFregeProof ((spiraBalance φ).iff (balanceFormula φ)),
      τ.treeSize ≤ (10 ^ 200) ^ 3 * ((φ.bSize + 1) ^ 240) ^ 3 ∧
      τ.treeMaxDepth ≤ 1000 * Nat.log2 (φ.bSize + 2) + 3500) := by
  let pSp := dagIffSymm (frege_proves_spiraBalance_iff φ)
  let pTc := frege_proves_balanceFormula_iff φ
  let pComb : DAGFregeProof ((spiraBalance φ).iff (balanceFormula φ)) := dagIffTrans pSp pTc
  have hSp_sz := frege_proves_spiraBalance_iff_size φ
  have hSym_sz := dagIffSymm_size (frege_proves_spiraBalance_iff φ)
  have hTc_sz := frege_proves_balanceFormula_iff_size φ
  have hTr_sz := dagIffTrans_size pSp pTc
  have hSpF_sz := bSize_spiraBalance_le φ
  have hTcF_sz := balanceFormula_size_poly φ
  let n := φ.bSize + 1
  have hn1 : 1 ≤ n := Nat.succ_pos _
  have hφ_n : φ.bSize ≤ n := Nat.le_succ _
  have hn4 : n ^ 4 ≤ n ^ 24 := Nat.pow_le_pow_right hn1 (by omega)
  have hn12 : φ.bSize ^ 12 ≤ n ^ 24 :=
    Nat.le_trans (Nat.pow_le_pow_left hφ_n 12) (Nat.pow_le_pow_right hn1 (by omega))
  have hn24 : φ.bSize ^ 24 ≤ n ^ 24 := Nat.pow_le_pow_left hφ_n 24
  have h1_n24 : 1 ≤ n ^ 24 := Nat.pow_pos hn1
  have hComb_sz : pComb.dagSize + 1 ≤ 3 * 10 ^ 16 * n ^ 24 := by
    have hsp_le : pSp.dagSize ≤ 10 ^ 11 * n ^ 24 := by
      have : φ.bSize ≤ n ^ 24 := Nat.le_trans hφ_n
        (by calc n = n ^ 1 := (Nat.pow_one n).symm
              _ ≤ n ^ 24 := Nat.pow_le_pow_right hn1 (by omega))
      dsimp only [pSp, n] at hSym_sz hSp_sz hSpF_sz hn4 h1_n24 this ⊢; omega
    have htc_le : pTc.dagSize ≤ 2 * 10 ^ 16 * n ^ 24 := Nat.le_trans hTc_sz (Nat.mul_le_mul_left _ hn24)
    have : φ.bSize ≤ n ^ 24 := Nat.le_trans hφ_n
      (by calc n = n ^ 1 := (Nat.pow_one n).symm
            _ ≤ n ^ 24 := Nat.pow_le_pow_right hn1 (by omega))
    dsimp only [pComb] at hTr_sz ⊢
    dsimp only [n] at hsp_le htc_le hSpF_sz hTcF_sz hn4 hn12 h1_n24 this ⊢
    omega
  have hsim := logDepthFrege_p_simulates_frege pComb
  rcases hsim with ⟨_, _, ⟨π₀, hπ_sz, hπ_d⟩, ⟨τ₀, hτ_sz, hτ_d⟩⟩
  have hlog_S : Nat.log2 (pComb.dagSize + 1) ≤ 24 * Nat.log2 (φ.bSize + 2) + 85 := by
    have h1 := Nat.le_trans (nat_log2_mono hComb_sz) (log2_mul_le (3 * 10 ^ 16) (n ^ 24))
    have h2 := log2_pow_le n 24
    have h3 : Nat.log2 (3 * 10 ^ 16) ≤ 56 := by decide
    have h4 : Nat.log2 n ≤ Nat.log2 (φ.bSize + 2) := nat_log2_mono (by omega)
    omega
  have hlog_S2 : Nat.log2 (pComb.dagSize + 2) ≤ 24 * Nat.log2 (φ.bSize + 2) + 86 := by
    have h2 : pComb.dagSize + 2 ≤ 4 * 10 ^ 16 * n ^ 24 := by omega
    have h1 := Nat.le_trans (nat_log2_mono h2) (log2_mul_le (4 * 10 ^ 16) (n ^ 24))
    have h3 := log2_pow_le n 24
    have h4 : Nat.log2 (4 * 10 ^ 16) ≤ 57 := by decide
    have h5 : Nat.log2 n ≤ Nat.log2 (φ.bSize + 2) := nat_log2_mono (by omega)
    omega
  have hgoal_d : ((spiraBalance φ).iff (balanceFormula φ)).bDepth ≤
      18 * Nat.log2 (φ.bSize + 2) + 22 := by
    rw [BForm.bDepth_iff]
    have hd1 := bDepth_spiraBalance_le φ
    have hd2 := balanceFormula_depth_le_log φ
    have hlm : Nat.log2 φ.bSize ≤ Nat.log2 (φ.bSize + 2) := nat_log2_mono (by omega)
    omega
  have hC10 : 2 * 10 ^ 11 * (3 * 10 ^ 16) ^ 10 ≤ 10 ^ 200 := by
    have h1 : (3 * 10 ^ 16) ^ 10 = 3 ^ 10 * 10 ^ 160 := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    rw [h1]
    have h2 : 2 * 10 ^ 11 * (3 ^ 10 * 10 ^ 160) = (2 * 3 ^ 10) * (10 ^ 11 * 10 ^ 160) := by ring
    rw [h2, ← Nat.pow_add]
    calc (2 * 3 ^ 10) * 10 ^ 171
        ≤ 10 ^ 6 * 10 ^ 171 := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ 177 := (Nat.pow_add 10 6 171).symm
      _ ≤ 10 ^ 200 := Nat.pow_le_pow_right (by omega) (by omega)
  have hπ_sz' : π₀.dagSize ≤ 10 ^ 200 * n ^ 240 := by
    calc π₀.dagSize
        ≤ 2 * 10 ^ 11 * (pComb.dagSize + 1) ^ 10 := hπ_sz
      _ ≤ 2 * 10 ^ 11 * (3 * 10 ^ 16 * n ^ 24) ^ 10 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hComb_sz 10)
      _ = (2 * 10 ^ 11 * (3 * 10 ^ 16) ^ 10) * (n ^ 24) ^ 10 := by
            rw [Nat.mul_pow, ← Nat.mul_assoc]
      _ = (2 * 10 ^ 11 * (3 * 10 ^ 16) ^ 10) * n ^ 240 := by rw [← Nat.pow_mul]
      _ ≤ 10 ^ 200 * n ^ 240 := Nat.mul_le_mul_right _ hC10
  have hC30 : 10 ^ 38 * ((3 * 10 ^ 16) ^ 10) ^ 3 ≤ (10 ^ 200) ^ 3 := by
    have h1 : (3 * 10 ^ 16) ^ 10 ≤ 10 ^ 165 := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      calc 3 ^ 10 * 10 ^ 160
          ≤ 10 ^ 5 * 10 ^ 160 := Nat.mul_le_mul_right _ (by decide)
        _ = 10 ^ 165 := (Nat.pow_add 10 5 160).symm
    have h2 : 10 ^ 38 ≤ (10 ^ 35) ^ 3 := by
      rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    calc 10 ^ 38 * ((3 * 10 ^ 16) ^ 10) ^ 3
        ≤ (10 ^ 35) ^ 3 * (10 ^ 165) ^ 3 :=
          Nat.mul_le_mul h2 (Nat.pow_le_pow_left h1 3)
      _ = (10 ^ 35 * 10 ^ 165) ^ 3 := (Nat.mul_pow _ _ 3).symm
      _ = (10 ^ 200) ^ 3 := by rw [← Nat.pow_add]
  have hτ_sz' : τ₀.treeSize ≤ (10 ^ 200) ^ 3 * (n ^ 240) ^ 3 := by
    have h30 : (pComb.dagSize + 1) ^ 30 = ((pComb.dagSize + 1) ^ 10) ^ 3 := by rw [← Nat.pow_mul]
    have h10 : (pComb.dagSize + 1) ^ 10 ≤ (3 * 10 ^ 16) ^ 10 * n ^ 240 := by
      calc (pComb.dagSize + 1) ^ 10
          ≤ (3 * 10 ^ 16 * n ^ 24) ^ 10 := Nat.pow_le_pow_left hComb_sz 10
        _ = (3 * 10 ^ 16) ^ 10 * (n ^ 24) ^ 10 := Nat.mul_pow _ _ 10
        _ = (3 * 10 ^ 16) ^ 10 * n ^ 240 := by rw [← Nat.pow_mul]
    calc τ₀.treeSize
        ≤ 10 ^ 38 * (pComb.dagSize + 1) ^ 30 := hτ_sz
      _ = 10 ^ 38 * ((pComb.dagSize + 1) ^ 10) ^ 3 := by rw [h30]
      _ ≤ 10 ^ 38 * ((3 * 10 ^ 16) ^ 10 * n ^ 240) ^ 3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h10 3)
      _ = (10 ^ 38 * ((3 * 10 ^ 16) ^ 10) ^ 3) * (n ^ 240) ^ 3 := by
            rw [Nat.mul_pow, ← Nat.mul_assoc]
      _ ≤ (10 ^ 200) ^ 3 * (n ^ 240) ^ 3 := Nat.mul_le_mul_right _ hC30
  exact ⟨⟨π₀, hπ_sz', by omega⟩, ⟨τ₀, hτ_sz', by omega⟩⟩

/-- **Logarithmic-Depth `NC¹`-Frege Simulation Targeting `balanceFormula φ`
(`logDepthFrege_p_simulates_via_balanceFormula`):**
Every unrestricted `DAGFregeProof φ` of size `S` constructively compiles into BOTH:
1. A polynomial-size, `O(log S)`-depth `DAGFregeProof (balanceFormula φ)`;
2. A polynomial-size, `O(log S)`-depth **tree-like** `TreeFregeProof (balanceFormula φ)`. -/
theorem logDepthFrege_p_simulates_via_balanceFormula {φ : BForm} (π : DAGFregeProof φ) :
    (∃ π' : DAGFregeProof (balanceFormula φ),
      π'.dagSize ≤ 10 ^ 201 * (π.dagSize + 1) ^ 240 ∧
      π'.dagMaxDepth ≤ 400 * Nat.log2 (π.dagSize + 2) + 1450) ∧
    (∃ τ' : TreeFregeProof (balanceFormula φ),
      τ'.treeSize ≤ (10 ^ 204) ^ 3 * ((π.dagSize + 1) ^ 240) ^ 3 ∧
      τ'.treeMaxDepth ≤ 1000 * Nat.log2 (π.dagSize + 2) + 3400) := by
  let S := π.dagSize
  have hS1 : 1 ≤ S + 1 := Nat.succ_pos S
  have hφ_le : φ.bSize ≤ S := by
    have hlen := list_length_pos_of_ne_nil π.nonempty
    have h1 := π.line_bSize_le_dagSize (k := π.steps.length - 1) (by omega)
    rw [← List.getLast_eq_getElem π.nonempty, π.concl_eq] at h1; exact h1
  obtain ⟨⟨pSp, hpSp_sz, hpSp_d⟩, _, _, _⟩ := logDepthFrege_p_simulates_frege π
  obtain ⟨⟨pEq, hpEq_sz, hpEq_d⟩, _⟩ := logDepthFrege_spiraBalance_iff_balanceFormula φ
  let π' : DAGFregeProof (balanceFormula φ) := dagMP (dagIffMP pEq) pSp
  have hmp_sz := dagMP_size (dagIffMP pEq) pSp
  have hiff_sz := dagIffMP_size pEq
  have hmp_d := dagMP_depth (dagIffMP pEq) pSp
  have hiff_d := dagIffMP_depth pEq
  have hSpF_sz := bSize_spiraBalance_le φ
  have hTcF_sz := balanceFormula_size_poly φ
  have hSpF_d := bDepth_spiraBalance_le φ
  have hTcF_d := balanceFormula_depth_le_log φ
  have hlogφ : Nat.log2 φ.bSize ≤ Nat.log2 (S + 2) := nat_log2_mono (by omega)
  have hlogφ2 : Nat.log2 (φ.bSize + 2) ≤ Nat.log2 (S + 2) := nat_log2_mono (by omega)
  have hpow40 : (S + 1) ^ 40 ≤ (S + 1) ^ 240 := Nat.pow_le_pow_right hS1 (by omega)
  have hpow240 : (φ.bSize + 1) ^ 240 ≤ (S + 1) ^ 240 := Nat.pow_le_pow_left (by omega) 240
  have hpow4 : (φ.bSize + 1) ^ 4 ≤ (S + 1) ^ 240 :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 4) (Nat.pow_le_pow_right hS1 (by omega))
  have hpow12 : φ.bSize ^ 12 ≤ (S + 1) ^ 240 :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 12) (Nat.pow_le_pow_right hS1 (by omega))
  have h1_pow : 1 ≤ (S + 1) ^ 240 := Nat.pow_pos hS1
  have hπ'_sz : π'.dagSize ≤ 10 ^ 201 * (S + 1) ^ 240 := by
    have h1 : pEq.dagSize ≤ 10 ^ 200 * (S + 1) ^ 240 :=
      Nat.le_trans hpEq_sz (Nat.mul_le_mul_left _ hpow240)
    have h2 : pSp.dagSize ≤ 2 * 10 ^ 115 * (S + 1) ^ 240 :=
      Nat.le_trans hpSp_sz (Nat.mul_le_mul_left _ hpow40)
    have h3 : 2 * 10 ^ 115 ≤ 10 ^ 200 := by
      calc 2 * 10 ^ 115 ≤ 10 * 10 ^ 115 := Nat.mul_le_mul_right _ (by omega)
        _ = 10 ^ 116 := by rw [← Nat.pow_succ']
        _ ≤ 10 ^ 200 := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 2 * 10 ^ 115 * (S + 1) ^ 240 ≤ 10 ^ 200 * (S + 1) ^ 240 :=
      Nat.mul_le_mul_right _ h3
    have h5 : 10 ^ 200 * (S + 1) ^ 240 * 10 = 10 ^ 201 * (S + 1) ^ 240 := by
      rw [Nat.mul_right_comm, ← Nat.pow_succ]
    have h6 : 10 ^ 6 ≤ 10 ^ 200 := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : 10 ^ 6 * (S + 1) ^ 240 ≤ 10 ^ 200 * (S + 1) ^ 240 :=
      Nat.mul_le_mul_right _ h6
    dsimp only [π']
    omega
  have hπ'_d : π'.dagMaxDepth ≤ 400 * Nat.log2 (S + 2) + 1450 := by
    dsimp only [π', S] at hmp_d hiff_d hpEq_d hpSp_d hlogφ hlogφ2 ⊢
    omega
  let τ' : TreeFregeProof (balanceFormula φ) := dagToTreeFrege π'
  have hτ'_sz : τ'.treeSize ≤ (10 ^ 204) ^ 3 * ((S + 1) ^ 240) ^ 3 := by
    have hbase := treeFrege_p_simulates_dagFrege π'
    have hplus : π'.dagSize + 1 ≤ 2 * 10 ^ 201 * (S + 1) ^ 240 := by
      have : 1 ≤ 10 ^ 201 * (S + 1) ^ 240 := Nat.mul_pos (Nat.pow_pos (by omega)) h1_pow
      omega
    have hC3 : 3500 * (2 * 10 ^ 201) ^ 3 ≤ (10 ^ 204) ^ 3 := by
      have h3500 : 3500 ≤ (10 ^ 2) ^ 3 := by decide
      have h20 : 2 * 10 ^ 201 ≤ 10 ^ 202 := by
        calc 2 * 10 ^ 201 ≤ 10 * 10 ^ 201 := Nat.mul_le_mul_right _ (by omega)
          _ = 10 ^ 202 := by rw [← Nat.pow_succ']
      calc 3500 * (2 * 10 ^ 201) ^ 3
          ≤ (10 ^ 2) ^ 3 * (10 ^ 202) ^ 3 :=
            Nat.mul_le_mul h3500 (Nat.pow_le_pow_left h20 3)
        _ = (10 ^ 2 * 10 ^ 202) ^ 3 := (Nat.mul_pow _ _ 3).symm
        _ = (10 ^ 204) ^ 3 := by rw [← Nat.pow_add]
    calc τ'.treeSize
        ≤ 3500 * (π'.dagSize + 1) ^ 3 := hbase
      _ ≤ 3500 * (2 * 10 ^ 201 * (S + 1) ^ 240) ^ 3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hplus 3)
      _ = (3500 * (2 * 10 ^ 201) ^ 3) * ((S + 1) ^ 240) ^ 3 := by
            rw [Nat.mul_pow, ← Nat.mul_assoc]
      _ ≤ (10 ^ 204) ^ 3 * ((S + 1) ^ 240) ^ 3 := Nat.mul_le_mul_right _ hC3
  have hτ'_d : τ'.treeMaxDepth ≤ 1000 * Nat.log2 (S + 2) + 3400 := by
    have htd := dagToTreeFrege_depth_le π'
    have hplus : π'.dagSize + 1 ≤ 2 * 10 ^ 201 * (S + 1) ^ 240 := by
      have : 1 ≤ 10 ^ 201 * (S + 1) ^ 240 := Nat.mul_pos (Nat.pow_pos (by omega)) h1_pow
      omega
    have hlog1 := Nat.le_trans (nat_log2_mono hplus) (log2_mul_le (2 * 10 ^ 201) ((S + 1) ^ 240))
    have hlog2 := log2_pow_le (S + 1) 240
    have hlogC : Nat.log2 (2 * 10 ^ 201) ≤ 672 := log2_two_mul_ten_201_le
    have hlogS : Nat.log2 (S + 1) ≤ Nat.log2 (S + 2) := nat_log2_mono (by omega)
    dsimp only [τ', S] at htd hπ'_d hlog1 hlog2 hlogS ⊢
    omega
  exact ⟨⟨π', hπ'_sz, hπ'_d⟩, ⟨τ', hτ'_sz, hτ'_d⟩⟩

/-! ## Section 3: Tree-Contraction Pebble Games, `ALOGTIME`, & `VNC¹` Bridge -/

/-- Alternating `ALOGTIME` evaluation tree extracted directly from the unrolled parallel
tree-contraction circuit `treeContractionToNC1Circuit 0 F`. -/
def contractionEvalGame (F : BoolFormula) : AltTree :=
  nc2CircuitToAltTree (treeContractionToNC1Circuit 0 F)

/-- Exact correctness, `O(log |F|)` alternating time depth, and validity of `contractionEvalGame`. -/
theorem contractionEvalGame_spec (n : Nat) (F : BoolFormula) (hv : F.WellFormed n) :
    (contractionEvalGame F).valid n = true ∧
    (contractionEvalGame F).timeDepth ≤ 12 * Nat.log2 F.size + 12 ∧
    (∀ x : Word, AlogtimeAcc (contractionEvalGame F) x ↔ bfvpEvalWord x F = true) := by
  have hC := treeContractionToNC1Circuit_spec n F hv
  have hwfC := hC.1
  have hSame : nc2CircuitToAltTree (treeContractionToNC1Circuit 0 F) =
      nc2CircuitToAltTree (treeContractionToNC1Circuit n F) := rfl
  have hUnw := unwindNC2WireToAltTree_spec (treeContractionToNC1Circuit n F).gates hwfC.2
    (treeContractionToNC1Circuit n F).gates.length (treeContractionToNC1Circuit n F).output
    true hwfC.1 hwfC.1
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [contractionEvalGame]; rw [hSame]; exact hUnw.1
  · dsimp only [contractionEvalGame]; rw [hSame]
    exact Nat.le_trans hUnw.2.1
      (Nat.le_trans (nc2Depths_getD_le_maxDepth (treeContractionToNC1Circuit n F).gates hwfC.1)
        hC.2.2.1)
  · intro x
    dsimp only [contractionEvalGame]
    rw [alogtimeAcc_iff_eval, hSame]
    dsimp only [nc2CircuitToAltTree]
    rw [hUnw.2.2 x]
    have hev := hC.2.2.2.2 x
    dsimp only [PNP.VLVNLSecondOrder.NC2Circuit.eval] at hev
    rw [hev]
    cases bfvpEvalWord x F <;> simp

/-- Direct round-by-round two-player **Tree-Contraction Pebble Game** on `BinTree Bool LinearSummary`:
- At round `0`, the Prover wins iff `T = .leaf v`;
- At round `r + 1`, the Prover asserts the post-round tree `T' = rakeCompressStep boolAlg T`
  has value `v` (via existential witness on the contracted root value) and wins the remaining
  `r`-round pebble game on `(T', v)` while maintaining local `COMPRESS`/`RAKE` consistency. -/
def ContractionPebbleWins : Nat → BinTree Bool LinearSummary → Bool → Prop
  | 0, T, v => T = .leaf v
  | r + 1, T, v =>
      ∃ v' : Bool,
        v' = v ∧
        (rakeCompressStep boolAlg T).eval = T.eval ∧
        ContractionPebbleWins r (rakeCompressStep boolAlg T) v'

/-- Exact soundness and completeness of the `O(log |T|)`-round tree-contraction pebble game:
Prover wins `ContractionPebbleWins (rakeCompressRounds T.size) T v` iff `T.eval = v`. -/
theorem contractionPebble_iff_eval (T : BinTree Bool LinearSummary) (v : Bool) :
    ContractionPebbleWins (rakeCompressRounds T.size) T v ↔ T.eval = v := by
  have hgen : ∀ (k : Nat) (U : BinTree Bool LinearSummary) (w : Bool),
      ContractionPebbleWins k U w ↔ rakeCompressIter boolAlg k U = .leaf w := by
    intro k
    induction k with
    | zero => intro U w; rfl
    | succ k ih =>
        intro U w
        dsimp only [ContractionPebbleWins, rakeCompressIter]
        constructor
        · rintro ⟨w', rfl, _, hw⟩
          exact (ih _ w').mp hw
        · intro h
          exact ⟨w, rfl, rakeCompress_eval_eq U, (ih _ w).mpr h⟩
  rw [hgen, rakeCompress_bool_terminates_leaf T (Nat.le_refl _)]
  constructor
  · intro h; exact BinTree.leaf.inj h
  · intro h; rw [h]

/-- Direct `ALOGTIME` membership of arbitrary unbalanced formula families via `contractionEvalGame`. -/
theorem contractionEvalGame_in_alogtime {L : Word → Bool}
    (hF : ∃ (A k : Nat) (F : Nat → BoolFormula),
      (∀ n, (F n).WellFormed n) ∧
      (∀ n, (F n).size ≤ A * (n + 2) ^ k) ∧
      (∀ n, ∀ x : Word, x.length = n → bfvpEvalWord x (F n) = L x)) :
    InAlogtime L := by
  rcases hF with ⟨A, k, F, hwf, hsz, hev⟩
  refine ⟨12 * k, 12 * (Nat.log2 A + k + 1) + 12, fun n => contractionEvalGame (F n),
    fun n => (contractionEvalGame_spec n (F n) (hwf n)).1, fun n => ?_, fun n x hx => ?_⟩
  · have hd := (contractionEvalGame_spec n (F n) (hwf n)).2.1
    have hpos : (F n).size ≠ 0 := Nat.ne_of_gt (F n).size_pos
    have hpos2 : A * (n + 2) ^ k ≠ 0 := by have := hsz n; have := (F n).size_pos; omega
    have hlog_mono : Nat.log2 (F n).size ≤ Nat.log2 (A * (n + 2) ^ k) :=
      (Nat.le_log2 hpos2).mpr (Nat.le_trans ((Nat.le_log2 hpos).mp (Nat.le_refl _)) (hsz n))
    have hpoly := nat_log2_poly_le A k n
    have h12 : 12 * (k * Nat.log2 (n + 2) + (Nat.log2 A + k + 1)) =
        12 * k * Nat.log2 (n + 2) + 12 * (Nat.log2 A + k + 1) := by
      rw [Nat.mul_add, Nat.mul_assoc]
    dsimp only; omega
  · rw [(contractionEvalGame_spec n (F n) (hwf n)).2.2 x, hev n x hx]

/-- **`VNC¹ → Tree-Contraction-Balanced NC¹`-Frege Translation
(`vnc1_proof_translates_to_treeContraction_frege`):**
Every `VNC1Proof [] Γ (Δ.map .s0)` translates into uniform-parameterized polynomial-size,
`O(log n)`-depth `DAGFrege` and `TreeFrege` proofs of the **tree-contraction-balanced**
propositional sequent `balanceFormula (bSeqForm ...)`. -/
theorem vnc1_proof_translates_to_treeContraction_frege
    (Γ Δ : List SigmaB0Form) (π : VNC1Proof [] Γ (Δ.map .s0)) :
    ∃ (c₁ c₂ k cT₁ cT₂ kT : Nat), ∀ n : Nat,
      let φn := bSeqForm (Γ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
                         (Δ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
      (∃ D : DAGFregeProof (balanceFormula φn),
        D.dagMaxDepth ≤ c₁ * (Nat.log2 (n + 2) + 1) + c₂ ∧
        D.dagSize ≤ (n + 2) ^ k) ∧
      (∃ T : TreeFregeProof (balanceFormula φn),
        T.treeMaxDepth ≤ cT₁ * (Nat.log2 (n + 2) + 1) + cT₂ ∧
        T.treeSize ≤ (n + 2) ^ kT) := by
  obtain ⟨c₁, c₂, k, _, _, _, htrans⟩ := vnc1_proof_translates_to_poly_nc1_frege π
  refine ⟨400 * k, 2300, 240 * (k + 1) + 670,
          1000 * k, 5500, 720 * (k + 1) + 2040, fun n => ?_⟩
  obtain ⟨⟨D0, _, hD0_sz⟩, _⟩ := htrans n
  obtain ⟨⟨D, hD_sz, hD_d⟩, ⟨T, hT_sz, hT_d⟩⟩ :=
    logDepthFrege_p_simulates_via_balanceFormula D0
  have hn2 : 2 ≤ n + 2 := by omega
  have h1_nk : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
  have hD0_p1 : D0.dagSize + 1 ≤ (n + 2) ^ (k + 1) := by
    have hmul : (n + 2) ^ k * 2 ≤ (n + 2) ^ k * (n + 2) := Nat.mul_le_mul_left _ hn2
    rw [Nat.pow_succ]; omega
  have hD0_p2 : D0.dagSize + 2 ≤ 3 * (n + 2) ^ k := by omega
  have hlogD : Nat.log2 (D0.dagSize + 2) ≤ k * (Nat.log2 (n + 2) + 1) + 2 := by
    have h1 := Nat.le_trans (nat_log2_mono hD0_p2) (log2_mul_le 3 ((n + 2) ^ k))
    have h2 := log2_pow_le (n + 2) k
    have h3 : Nat.log2 3 = 1 := rfl
    omega
  have hD_d' : D.dagMaxDepth ≤ 400 * k * (Nat.log2 (n + 2) + 1) + 2300 := by
    have hmul : 400 * (k * (Nat.log2 (n + 2) + 1) + 2) =
        400 * k * (Nat.log2 (n + 2) + 1) + 800 := by
      rw [Nat.mul_add, Nat.mul_assoc]
    have h1 : 400 * Nat.log2 (D0.dagSize + 2) ≤ 400 * (k * (Nat.log2 (n + 2) + 1) + 2) :=
      Nat.mul_le_mul_left 400 hlogD
    omega
  have hT_d' : T.treeMaxDepth ≤ 1000 * k * (Nat.log2 (n + 2) + 1) + 5500 := by
    have hmul : 1000 * (k * (Nat.log2 (n + 2) + 1) + 2) =
        1000 * k * (Nat.log2 (n + 2) + 1) + 2000 := by
      rw [Nat.mul_add, Nat.mul_assoc]
    have h1 : 1000 * Nat.log2 (D0.dagSize + 2) ≤ 1000 * (k * (Nat.log2 (n + 2) + 1) + 2) :=
      Nat.mul_le_mul_left 1000 hlogD
    omega
  have hC1 : 10 ^ 201 ≤ (n + 2) ^ 670 := by
    have h0 := ten_pow_three_mul_le_pow_ten_mul hn2 67
    have h1 : 3 * 67 = 201 := rfl
    have h2 : 10 * 67 = 670 := rfl
    rw [h1, h2] at h0
    exact h0
  have hpow_combine : ∀ {b x y c d₁ d₂ : Nat},
      x ≤ b ^ c → y ≤ (b ^ d₁) ^ d₂ → x * y ≤ b ^ (d₂ * d₁ + c) := by
    intro b x y c d₁ d₂ hx hy
    have h1 : x * y ≤ b ^ c * (b ^ d₁) ^ d₂ := Nat.mul_le_mul hx hy
    rw [← Nat.pow_mul, ← Nat.pow_add] at h1
    have hcomm : c + d₁ * d₂ = d₂ * d₁ + c := by rw [Nat.add_comm, Nat.mul_comm]
    rwa [hcomm] at h1
  have hpow_eq : ∀ {a b c d : Nat}, b * c = d → (a ^ b) ^ c = a ^ d := by
    intro a b c d h; rw [← Nat.pow_mul, h]
  have hC2 : (10 ^ 204) ^ 3 ≤ (n + 2) ^ 2040 := by
    have h0 := ten_pow_three_mul_le_pow_ten_mul hn2 68
    have h1 : 3 * 68 = 204 := rfl
    have h2 : 10 * 68 = 680 := rfl
    rw [h1, h2] at h0
    have h3 : ((n + 2) ^ 680) ^ 3 = (n + 2) ^ 2040 := hpow_eq (by decide)
    exact Nat.le_trans (Nat.pow_le_pow_left h0 3) (Nat.le_of_eq h3)
  have hD_sz' : D.dagSize ≤ (n + 2) ^ (240 * (k + 1) + 670) :=
    Nat.le_trans hD_sz (hpow_combine hC1 (Nat.pow_le_pow_left hD0_p1 240))
  have hT_sz' : T.treeSize ≤ (n + 2) ^ (720 * (k + 1) + 2040) := by
    have h1 : ((D0.dagSize + 1) ^ 240) ^ 3 ≤ (((n + 2) ^ (k + 1)) ^ 240) ^ 3 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left hD0_p1 240) 3
    have h2 : (((n + 2) ^ (k + 1)) ^ 240) ^ 3 = ((n + 2) ^ (k + 1)) ^ 720 :=
      hpow_eq (by decide)
    exact Nat.le_trans hT_sz (hpow_combine hC2 (Nat.le_trans h1 (Nat.le_of_eq h2)))
  exact ⟨⟨D, hD_d', hD_sz'⟩, ⟨T, hT_d', hT_sz'⟩⟩

end PNP.BussBalancedFormulaAndFrege
