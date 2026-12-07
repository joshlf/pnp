/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Borodin77DepthSpaceCore
import PNP.Borodin77SavitchMatrixSquareCore
import PNP.Borodin77SpaceDepthEquivTheorem
import PNP.BasisFormulaBalancing
import PNP.BerkowitzNC2DeterminantCore
import PNP.SATTimeSpaceTradeoff
import PNP.SelfReduciblePSPACE
import PNP.AC0ParityLowerBound
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Borodin (1977) Space–Depth Atlas: Cross-Module Bridges & Scope Boundary

Connects the Borodin (1977) space–depth formalization (`Borodin77DepthSpaceCore`,
`Borodin77SavitchMatrixSquareCore`, `Borodin77SpaceDepthEquivTheorem`; Allan Borodin, *On Relating
Time and Space to Size and Depth*, *SIAM Journal on Computing* 6(4):733–744, 1977,
`doi:10.1137/0206054`) to five modules of the complexity-theoretic library:

1. **Formula Depth Balancing Bridge (`PNP.BasisFormulaBalancing`):**
   - Compiles arbitrary binary formulas `BForm` into well-formed `BorCircuit n` circuits with depth
     `≤ 2 * φ.bDepth` and size `≤ 2 * φ.bSize + 1`.
   - Composes `dyadicToBForm` (`BasisFormulaBalancing`) with Borodin Theorem 1 (`dfsSpaceMachine`),
     proving `balancedBasisForm_in_log_dspace`: every `BasisForm B` of size `S` evaluates in
     deterministic space `≤ 4 * (12 + 3 * B.maxArity) * Nat.log2 S + 3` (`NC¹ ⊆ L`).

2. **Parallel Determinant Bridge (`PNP.BerkowitzNC2DeterminantCore`):**
   - Compiles every `BoolNC2Circuit V` into a topologically well-formed `BorCircuit V` preserving
     exact Boolean evaluation and exact syntactic depth with `+1` gate overhead.
   - Proves `inBoolNC2_subseteq_dspace_log_sq` and applies it to `detF2_in_NC2` to obtain
     `detF2_in_borodin_dspace_log_sq`: `DET_{𝔽₂}` lies in both `InNCkVar (fun n => n * n) 2` and
     `InDSPACEVar (fun n => n * n) (fun n => 63 * (Nat.log2 (n + 2) + 1) ^ 2)`, placing `DET_{𝔽₂}`
     inside Borodin's `NL ⊆ NC² ⊆ DSPACE(log² n)` parallel-complexity band.

3. **Time–Space vs. Space–Depth Context (`PNP.SATTimeSpaceTradeoff`):**
   - Bridges the injective `SpaceBounded S` configuration encoder `encodeSpaceConfig` to Borodin's
     `numConfigs ≤ 2 ^ space` finite-configuration bound (`spaceBounded_config_bitwidth_bridge`).
   - Contrasts Fortnow–Williams indirect-diagonalization trade-offs (`one_round_c_squared_lt_two`,
     `two_round_c_cubed_lt_two`) against Borodin's unconditional `NSPACE(S) ⊆ SIZE_DEPTH(2^{O(S)},
     O(S²))` and `DSPACE(O(S²))` compilation (`borodin77_time_space_vs_space_depth_contrast`).

4. **Self-Reducible `PSPACE` (`QBF`) Bridge (`PNP.SelfReduciblePSPACE`):**
   - Compiles every prenex `QBF` instance `(qs, f)` into a well-formed `BorCircuit 0` of depth
     `≤ qs.length + formulaDepth f` computing `evalQBF qs f` (`qbfToBorCircuit_spec`).
   - Applies Borodin Theorem 1 (`dfsSpaceMachine`) to prove `qbf_in_linear_dfs_space`
     (`≤ 2 * (qs.length + formulaDepth f) + 3` deterministic space bits), pairing directly with
     `borodin77_pspace_iff_poly_depth` (`PSPACE = DSPACE(poly) ↔ DEPTH(poly)`).

5. **`AC⁰ ⊊ NC¹ ⊆ L` Base-of-Hierarchy Separation (`PNP.AC0ParityLowerBound`):**
   - Constructs an explicit balanced binary `XOR`-tree circuit `parityBorCircuit n` of depth
     `≤ 3 * Nat.clog 2 n` and size `≤ 6 * n + 2` computing `parityVec`.
   - Proves `parityVec_in_NC1`, `parityVec_in_L`, and pairs them with `parity_not_in_AC0` to
     establish `ac0_strictly_below_nc1_and_L`.

## Honest Scope & Related Formalizations

- **Uniformity Boundary:** In `Borodin77DepthSpaceCore`, `dfsSpaceMachine C` encodes the stack and
  control mode in `2 * C.depth + 3` deterministic space bits with fixed-circuit wiring access
  (`resolveWire C`). This models non-uniform `DEPTH(D) ⊆ DSPACE(O(D))` with oracle/description
  access to gate wiring. For `L`-uniform or `DLOGTIME`-uniform circuit families, maintaining an
  explicit gate-index register adds `⌈log₂(C.size + 1)⌉` worktape bits, which remains `O(log n)`
  for polynomial-size `NC¹` circuits (`explicitDagWorktapeBits_nc1_log`, yielding `U-NC¹ ⊆ L`).
- **Exact Quantitative Constants:** Borodin's Theorem 2 compiles any `NSpaceMachine` with
  `N ≤ 2 ^ S` configurations into depth `≤ 1 + ⌈log₂ N⌉ * (⌈log₂ N⌉ + 1) ≤ (S + 1)²` and size
  `≤ 2 * N² + 2 * ⌈log₂ N⌉ * N³ + 1 ≤ 2 * (S + 1) * 2 ^ (3 * S) + 1`. Composing with Theorem 1
  yields deterministic space `≤ 2 * (S + 1)² + 3`.
- **Prior Formalizations:** Savitch's theorem (`NSPACE(S) ⊆ DSPACE(O(S²))`) has been formalized
  directly via recursive midpoint search in `cslib-frontier` (`Savitch`). The contribution here is
  Borodin's bidirectional circuit-depth-vs.-space framework—`DEPTH(D) ⊆ DSPACE(O(D))` via `2`-bit
  DFS stack frames and `NSPACE(S) ⊆ SIZE_DEPTH(2^{O(S)}, O(S²))` via parallel Boolean matrix
  squaring—from which Savitch's theorem, `NC¹ ⊆ L ⊆ NL ⊆ NC² ⊆ DSPACE(log² n)`,
  `DSPACE(polylog) = DEPTH(polylog)`, and `PSPACE = DEPTH(poly)` all emerge as corollaries.
-/

namespace PNP.SpaceDepthRelatingBorodin77Atlas

open PNP.Borodin77DepthSpaceCore
open PNP.Borodin77SavitchMatrixSquareCore
open PNP.Borodin77SpaceDepthEquivTheorem
open PNP.FregeTreeAndDepth (BForm)
open PNP.GeneralFregeRobustness (ConnectiveSig BasisForm)
open PNP.BasisFormulaBalancing
open PNP.BerkowitzNC2Determinant
open PNP.SATTimeSpaceTradeoff
open PNP.FiniteSearch (Formula Assignment extend)
open PNP.SelfReduciblePSPACE (evalQBF)
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.AC0ParityLowerBound

/-! ## Section 1: Bridge to `PNP.BasisFormulaBalancing` (`NC¹` Formula Balancing `⊆ L`) -/

/-- Pad an `n`-bit input vector `x : Fin n → Bool` with `false` above index `n`. -/
def padAssign {n : Nat} (x : Fin n → Bool) (v : Nat) : Bool :=
  if h : v < n then x ⟨v, h⟩ else false

/-- Emit a binary propositional formula `φ : BForm` into a `BorBuilder n`. -/
def emitBForm {n : Nat} (b : BorBuilder n) : BForm → BorBuilder n × Nat
  | .var v =>
      if h : v < n then b.emit (.var ⟨v, h⟩) else b.emit (.const false)
  | .bot => b.emit (.const false)
  | .top => b.emit (.const true)
  | .neg φ =>
      let (b₁, w₁) := emitBForm b φ
      b₁.emit (.not w₁)
  | .and φ ψ =>
      let (b₁, w₁) := emitBForm b φ
      let (b₂, w₂) := emitBForm b₁ ψ
      b₂.emit (.and w₁ w₂)
  | .or φ ψ =>
      let (b₁, w₁) := emitBForm b φ
      let (b₂, w₂) := emitBForm b₁ ψ
      b₂.emit (.or w₁ w₂)
  | .imp φ ψ =>
      let (b₁, w₁) := emitBForm b φ
      let (b₂, w₂) := emitBForm b₁ ψ
      let (b₃, wn) := b₂.emit (.not w₁)
      b₃.emit (.or wn w₂)

/-- Exactness, depth `≤ 2 * φ.bDepth`, and size `≤ b.size + 2 * φ.bSize` for `emitBForm`. -/
theorem emitBForm_spec {n : Nat} :
    ∀ (φ : BForm) (b : BorBuilder n),
      b.WellFormed →
      let res := emitBForm b φ
      b.IsPrefix res.1 ∧
      res.1.WellFormed ∧
      res.2 < res.1.size ∧
      res.1.size ≤ b.size + 2 * φ.bSize ∧
      depthWire res.1.gates res.2 ≤ 2 * φ.bDepth ∧
      ∀ x : Fin n → Bool, evalWire res.1.gates x res.2 = φ.bEval (padAssign x)
  | .var v, b, hb => by
      dsimp only [emitBForm, BForm.bSize, BForm.bDepth, BForm.bEval, padAssign]
      split
      · rename_i hv
        refine ⟨b.emit_isPrefix _, b.emit_wellFormed hb trivial, ?_, ?_, ?_, fun x => ?_⟩
        · rw [b.emit_size]; exact Nat.lt_succ_self _
        · rw [b.emit_size]; omega
        · rw [(b.emit_var_spec ⟨v, hv⟩ (fun _ => false)).2]
        · exact (b.emit_var_spec ⟨v, hv⟩ x).1
      · refine ⟨b.emit_isPrefix _, b.emit_wellFormed hb trivial, ?_, ?_, ?_, fun x => ?_⟩
        · rw [b.emit_size]; exact Nat.lt_succ_self _
        · rw [b.emit_size]; omega
        · rw [(b.emit_const_spec false (fun _ => false)).2]
        · exact (b.emit_const_spec false x).1
  | .bot, b, hb => by
      dsimp only [emitBForm, BForm.bSize, BForm.bDepth, BForm.bEval]
      refine ⟨b.emit_isPrefix _, b.emit_wellFormed hb trivial, ?_, ?_, ?_, fun x => ?_⟩
      · rw [b.emit_size]; exact Nat.lt_succ_self _
      · rw [b.emit_size]; omega
      · rw [(b.emit_const_spec false (fun _ => false)).2]
      · exact (b.emit_const_spec false x).1
  | .top, b, hb => by
      dsimp only [emitBForm, BForm.bSize, BForm.bDepth, BForm.bEval]
      refine ⟨b.emit_isPrefix _, b.emit_wellFormed hb trivial, ?_, ?_, ?_, fun x => ?_⟩
      · rw [b.emit_size]; exact Nat.lt_succ_self _
      · rw [b.emit_size]; omega
      · rw [(b.emit_const_spec true (fun _ => false)).2]
      · exact (b.emit_const_spec true x).1
  | .neg φ, b, hb => by
      dsimp only [emitBForm, BForm.bSize, BForm.bDepth, BForm.bEval]
      have h1 := emitBForm_spec φ b hb
      have hp2 := (emitBForm b φ).1.emit_isPrefix (.not (emitBForm b φ).2)
      have hb2 := (emitBForm b φ).1.emit_wellFormed (g := .not (emitBForm b φ).2) h1.2.1 h1.2.2.1
      refine ⟨h1.1.trans hp2, hb2, ?_, ?_, ?_, fun x => ?_⟩
      · rw [(emitBForm b φ).1.emit_size]; exact Nat.lt_succ_self _
      · rw [(emitBForm b φ).1.emit_size]; have hs := h1.2.2.2.1; omega
      · rw [((emitBForm b φ).1.emit_not_spec (emitBForm b φ).2 (fun _ => false)).2]
        have hd := h1.2.2.2.2.1; omega
      · rw [((emitBForm b φ).1.emit_not_spec (emitBForm b φ).2 x).1, h1.2.2.2.2.2 x]
  | .and φ ψ, b, hb => by
      dsimp only [emitBForm, BForm.bSize, BForm.bDepth, BForm.bEval]
      have h1 := emitBForm_spec φ b hb
      have h2 := emitBForm_spec ψ (emitBForm b φ).1 h1.2.1
      have hw1_lt2 : (emitBForm b φ).2 < (emitBForm (emitBForm b φ).1 ψ).1.size :=
        Nat.lt_of_lt_of_le h1.2.2.1 h2.1.size_le
      have hp3 := (emitBForm (emitBForm b φ).1 ψ).1.emit_isPrefix
        (.and (emitBForm b φ).2 (emitBForm (emitBForm b φ).1 ψ).2)
      have hb3 := (emitBForm (emitBForm b φ).1 ψ).1.emit_wellFormed
        (g := .and (emitBForm b φ).2 (emitBForm (emitBForm b φ).1 ψ).2)
        h2.2.1 ⟨hw1_lt2, h2.2.2.1⟩
      refine ⟨(h1.1.trans h2.1).trans hp3, hb3, ?_, ?_, ?_, fun x => ?_⟩
      · rw [(emitBForm (emitBForm b φ).1 ψ).1.emit_size]; exact Nat.lt_succ_self _
      · rw [(emitBForm (emitBForm b φ).1 ψ).1.emit_size]
        have hs1 := h1.2.2.2.1; have hs2 := h2.2.2.2.1; omega
      · rw [((emitBForm (emitBForm b φ).1 ψ).1.emit_and_spec
          (emitBForm b φ).2 (emitBForm (emitBForm b φ).1 ψ).2 (fun _ => false)).2,
          h2.1.depthWire_eq (emitBForm b φ).2 h1.2.2.1]
        have hd1 := h1.2.2.2.2.1; have hd2 := h2.2.2.2.2.1; omega
      · rw [((emitBForm (emitBForm b φ).1 ψ).1.emit_and_spec
          (emitBForm b φ).2 (emitBForm (emitBForm b φ).1 ψ).2 x).1,
          h2.1.evalWire_eq x (emitBForm b φ).2 h1.2.2.1,
          h1.2.2.2.2.2 x, h2.2.2.2.2.2 x]
  | .or φ ψ, b, hb => by
      dsimp only [emitBForm, BForm.bSize, BForm.bDepth, BForm.bEval]
      have h1 := emitBForm_spec φ b hb
      have h2 := emitBForm_spec ψ (emitBForm b φ).1 h1.2.1
      have hw1_lt2 : (emitBForm b φ).2 < (emitBForm (emitBForm b φ).1 ψ).1.size :=
        Nat.lt_of_lt_of_le h1.2.2.1 h2.1.size_le
      have hp3 := (emitBForm (emitBForm b φ).1 ψ).1.emit_isPrefix
        (.or (emitBForm b φ).2 (emitBForm (emitBForm b φ).1 ψ).2)
      have hb3 := (emitBForm (emitBForm b φ).1 ψ).1.emit_wellFormed
        (g := .or (emitBForm b φ).2 (emitBForm (emitBForm b φ).1 ψ).2)
        h2.2.1 ⟨hw1_lt2, h2.2.2.1⟩
      refine ⟨(h1.1.trans h2.1).trans hp3, hb3, ?_, ?_, ?_, fun x => ?_⟩
      · rw [(emitBForm (emitBForm b φ).1 ψ).1.emit_size]; exact Nat.lt_succ_self _
      · rw [(emitBForm (emitBForm b φ).1 ψ).1.emit_size]
        have hs1 := h1.2.2.2.1; have hs2 := h2.2.2.2.1; omega
      · rw [((emitBForm (emitBForm b φ).1 ψ).1.emit_or_spec
          (emitBForm b φ).2 (emitBForm (emitBForm b φ).1 ψ).2 (fun _ => false)).2,
          h2.1.depthWire_eq (emitBForm b φ).2 h1.2.2.1]
        have hd1 := h1.2.2.2.2.1; have hd2 := h2.2.2.2.2.1; omega
      · rw [((emitBForm (emitBForm b φ).1 ψ).1.emit_or_spec
          (emitBForm b φ).2 (emitBForm (emitBForm b φ).1 ψ).2 x).1,
          h2.1.evalWire_eq x (emitBForm b φ).2 h1.2.2.1,
          h1.2.2.2.2.2 x, h2.2.2.2.2.2 x]
  | .imp φ ψ, b, hb => by
      dsimp only [emitBForm, BForm.bSize, BForm.bDepth, BForm.bEval]
      have h1 := emitBForm_spec φ b hb
      have h2 := emitBForm_spec ψ (emitBForm b φ).1 h1.2.1
      have hw1_lt2 : (emitBForm b φ).2 < (emitBForm (emitBForm b φ).1 ψ).1.size :=
        Nat.lt_of_lt_of_le h1.2.2.1 h2.1.size_le
      have hp3 := (emitBForm (emitBForm b φ).1 ψ).1.emit_isPrefix (.not (emitBForm b φ).2)
      have hb3 := (emitBForm (emitBForm b φ).1 ψ).1.emit_wellFormed
        (g := .not (emitBForm b φ).2) h2.2.1 hw1_lt2
      have hsz3 : ((emitBForm (emitBForm b φ).1 ψ).1.emit (.not (emitBForm b φ).2)).1.size =
          (emitBForm (emitBForm b φ).1 ψ).1.size + 1 :=
        (emitBForm (emitBForm b φ).1 ψ).1.emit_size _
      have hwn_lt3 : ((emitBForm (emitBForm b φ).1 ψ).1.emit (.not (emitBForm b φ).2)).2 <
          ((emitBForm (emitBForm b φ).1 ψ).1.emit (.not (emitBForm b φ).2)).1.size := by
        rw [hsz3]; exact Nat.lt_succ_self _
      have hw2_lt3 : (emitBForm (emitBForm b φ).1 ψ).2 <
          ((emitBForm (emitBForm b φ).1 ψ).1.emit (.not (emitBForm b φ).2)).1.size :=
        Nat.lt_of_lt_of_le h2.2.2.1 hp3.size_le
      have hp4 := ((emitBForm (emitBForm b φ).1 ψ).1.emit (.not (emitBForm b φ).2)).1.emit_isPrefix
        (.or ((emitBForm (emitBForm b φ).1 ψ).1.emit (.not (emitBForm b φ).2)).2
          (emitBForm (emitBForm b φ).1 ψ).2)
      have hb4 := ((emitBForm (emitBForm b φ).1 ψ).1.emit (.not (emitBForm b φ).2)).1.emit_wellFormed
        (g := .or ((emitBForm (emitBForm b φ).1 ψ).1.emit (.not (emitBForm b φ).2)).2
          (emitBForm (emitBForm b φ).1 ψ).2)
        hb3 ⟨hwn_lt3, hw2_lt3⟩
      refine ⟨((h1.1.trans h2.1).trans hp3).trans hp4, hb4, ?_, ?_, ?_, fun x => ?_⟩
      · rw [((emitBForm (emitBForm b φ).1 ψ).1.emit (.not (emitBForm b φ).2)).1.emit_size]
        exact Nat.lt_succ_self _
      · rw [((emitBForm (emitBForm b φ).1 ψ).1.emit (.not (emitBForm b φ).2)).1.emit_size, hsz3]
        have hs1 := h1.2.2.2.1; have hs2 := h2.2.2.2.1; omega
      · rw [(((emitBForm (emitBForm b φ).1 ψ).1.emit (.not (emitBForm b φ).2)).1.emit_or_spec
          _ _ (fun _ => false)).2,
          ((emitBForm (emitBForm b φ).1 ψ).1.emit_not_spec _ (fun _ => false)).2,
          hp3.depthWire_eq (emitBForm (emitBForm b φ).1 ψ).2 h2.2.2.1,
          h2.1.depthWire_eq (emitBForm b φ).2 h1.2.2.1]
        have hd1 := h1.2.2.2.2.1; have hd2 := h2.2.2.2.2.1; omega
      · rw [(((emitBForm (emitBForm b φ).1 ψ).1.emit (.not (emitBForm b φ).2)).1.emit_or_spec
          _ _ x).1,
          ((emitBForm (emitBForm b φ).1 ψ).1.emit_not_spec _ x).1,
          hp3.evalWire_eq x (emitBForm (emitBForm b φ).1 ψ).2 h2.2.2.1,
          h2.1.evalWire_eq x (emitBForm b φ).2 h1.2.2.1,
          h1.2.2.2.2.2 x, h2.2.2.2.2.2 x]

/-- Compile a `BForm` into a standalone well-formed `BorCircuit n`. -/
def bFormToBorCircuit (n : Nat) (φ : BForm) : BorCircuit n :=
  let (b, out) := emitBForm (BorBuilder.empty n) φ
  b.toCircuit out

/-- **Bridge 1 (`balancedBasisForm_in_log_dspace`):**
Composing `PNP.BasisFormulaBalancing.dyadicToBForm` with `bFormToBorCircuit` and Borodin's
Theorem 1 (`dfsSpaceMachine`) proves that every `BasisForm B` of size `S = φ.formSize` over any
finite connective signature `B` evaluates in deterministic space
`≤ 4 * (12 + 3 * B.maxArity) * Nat.log2 S + 3` (`NC¹` formula balancing `⊆ L`). -/
theorem balancedBasisForm_in_log_dspace {B : ConnectiveSig} (n : Nat) (φ : BasisForm B) :
    let C := bFormToBorCircuit n (dyadicToBForm φ)
    let M := dfsSpaceMachine C
    C.WellFormed ∧
    C.depth ≤ 2 * (12 + 3 * B.maxArity) * Nat.log2 φ.formSize ∧
    M.space ≤ 4 * (12 + 3 * B.maxArity) * Nat.log2 φ.formSize + 3 ∧
    ∀ x : Fin n → Bool, M.accepts x ↔ φ.eval (padAssign x) = true := by
  have hem := emitBForm_spec (n := n) (dyadicToBForm φ) (BorBuilder.empty n)
    (BorBuilder.empty_wellFormed n)
  have hbal := dyadicToBForm_bounds φ
  have hwf : (bFormToBorCircuit n (dyadicToBForm φ)).WellFormed := ⟨hem.2.2.1, hem.2.1⟩
  have hdep : (bFormToBorCircuit n (dyadicToBForm φ)).depth ≤
      2 * (12 + 3 * B.maxArity) * Nat.log2 φ.formSize := by
    dsimp only [bFormToBorCircuit, BorBuilder.toCircuit, BorCircuit.depth, BorCircuit.depthWire]
    have hd1 := hem.2.2.2.2.1
    have hd2 := hbal.1
    have hmul : 2 * ((12 + 3 * B.maxArity) * Nat.log2 φ.formSize) =
        2 * (12 + 3 * B.maxArity) * Nat.log2 φ.formSize := by ring
    omega
  have hbor := borodin77_depth_subseteq_dspace hwf
  refine ⟨hwf, hdep, ?_, fun x => ?_⟩
  · have hsp := hbor.1
    have hmul2 : 2 * (2 * (12 + 3 * B.maxArity) * Nat.log2 φ.formSize) =
        4 * (12 + 3 * B.maxArity) * Nat.log2 φ.formSize := by ring
    omega
  · rw [hbor.2 x]
    dsimp only [bFormToBorCircuit, BorBuilder.toCircuit, BorCircuit.eval, BorCircuit.evalWire]
    rw [hem.2.2.2.2.2 x, bEval_dyadicToBForm]

/-! ## Section 2: Bridge to `PNP.BerkowitzNC2DeterminantCore` (`DET_{𝔽₂} ∈ NC² ⊆ DSPACE(log² n)`) -/

/-- Translate one `BoolNC2Gate V` at original index `idx` into a shifted `BorGate V` (index `idx + 1`),
routing any out-of-bounds fan-in wire `≥ idx` to the constant-`false` fallback wire `0`. -/
def shiftBoolNC2Gate {V : Nat} (idx : Nat) : BoolNC2Gate V → BorGate V
  | .const b => .const b
  | .var v => .var v
  | .not i => .not (if i < idx then i + 1 else 0)
  | .and i j => .and (if i < idx then i + 1 else 0) (if j < idx then j + 1 else 0)
  | .or i j => .or (if i < idx then i + 1 else 0) (if j < idx then j + 1 else 0)

/-- Emit a list of `BoolNC2Gate V`s starting at original index `idx` into `b : BorBuilder V`. -/
def emitBoolNC2Gates {V : Nat} (b : BorBuilder V) (idx : Nat) :
    List (BoolNC2Gate V) → BorBuilder V
  | [] => b
  | g :: gs => emitBoolNC2Gates (b.emit (shiftBoolNC2Gate idx g)).1 (idx + 1) gs

/-- Compile any `BoolNC2Circuit V` into a topologically well-formed `BorCircuit V` with exact
evaluation, exact depth, and `+1` gate overhead. -/
def boolNC2ToBorCircuit {V : Nat} (C : BoolNC2Circuit V) : BorCircuit V :=
  let b₀ := ((BorBuilder.empty V).emit (.const false)).1
  let bF := emitBoolNC2Gates b₀ 0 C.gates
  bF.toCircuit (if C.out < C.gates.length then C.out + 1 else 0)

private theorem emitBoolNC2Gates_spec {V : Nat} :
    ∀ (gs : List (BoolNC2Gate V)) (idx : Nat) (b : BorBuilder V)
      (vals : List Bool) (ds : List Nat) (x : Fin V → Bool),
      b.WellFormed →
      b.size = idx + 1 →
      vals.length = idx →
      ds.length = idx →
      evalWire b.gates x 0 = false →
      depthWire b.gates 0 = 0 →
      (∀ u < idx, evalWire b.gates x (u + 1) = vals.getD u false) →
      (∀ u < idx, depthWire b.gates (u + 1) = ds.getD u 0) →
      let bF := emitBoolNC2Gates b idx gs
      bF.WellFormed ∧
      bF.size = idx + gs.length + 1 ∧
      evalWire bF.gates x 0 = false ∧
      depthWire bF.gates 0 = 0 ∧
      (∀ u < idx + gs.length,
        evalWire bF.gates x (u + 1) = (evalBoolGates x vals gs).getD u false) ∧
      (∀ u < idx + gs.length,
        depthWire bF.gates (u + 1) = (evalBoolGateDepths ds gs).getD u 0)
  | [], idx, b, vals, ds, x, hb, hsz, _, _, h0v, h0d, hinv_v, hinv_d => by
      dsimp only [emitBoolNC2Gates, evalBoolGates, evalBoolGateDepths, List.length_nil]
      rw [Nat.add_zero]
      exact ⟨hb, hsz, h0v, h0d, hinv_v, hinv_d⟩
  | g :: gs, idx, b, vals, ds, x, hb, hsz, hvlen, hdlen, h0v, h0d, hinv_v, hinv_d => by
      dsimp only [emitBoolNC2Gates, evalBoolGates, evalBoolGateDepths]
      have hgwf : (shiftBoolNC2Gate idx g).WellFormed b.size := by
        cases g with
        | const _ => trivial
        | var _ => trivial
        | not i => dsimp only [shiftBoolNC2Gate, BorGate.WellFormed]; split <;> omega
        | and i j =>
            dsimp only [shiftBoolNC2Gate, BorGate.WellFormed]
            constructor <;> split <;> omega
        | or i j =>
            dsimp only [shiftBoolNC2Gate, BorGate.WellFormed]
            constructor <;> split <;> omega
      have hp1 : b.IsPrefix (b.emit (shiftBoolNC2Gate idx g)).1 := b.emit_isPrefix _
      have hb1 : (b.emit (shiftBoolNC2Gate idx g)).1.WellFormed := b.emit_wellFormed hb hgwf
      have hsz1 : (b.emit (shiftBoolNC2Gate idx g)).1.size = idx + 1 + 1 := by
        rw [b.emit_size, hsz]
      have hval_ref : ∀ i : Nat,
          evalWire b.gates x (if i < idx then i + 1 else 0) = vals.getD i false := by
        intro i
        split
        · rename_i hi; exact hinv_v i hi
        · rename_i hni
          rw [h0v]
          have hge : vals.length ≤ i := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
      have hdep_ref : ∀ i : Nat,
          depthWire b.gates (if i < idx then i + 1 else 0) = ds.getD i 0 := by
        intro i
        split
        · rename_i hi; exact hinv_d i hi
        · rename_i hni
          rw [h0d]
          have hge : ds.length ≤ i := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
      have hnew_v : evalWire (b.emit (shiftBoolNC2Gate idx g)).1.gates x (idx + 1) =
          evalBoolGate x vals g := by
        have hidx : (b.emit (shiftBoolNC2Gate idx g)).2 = idx + 1 := hsz
        rw [← hidx]
        cases g with
        | const c => exact (b.emit_const_spec c x).1
        | var v => exact (b.emit_var_spec v x).1
        | not i =>
            dsimp only [shiftBoolNC2Gate, evalBoolGate]
            rw [(b.emit_not_spec _ x).1, hval_ref i]
        | and i j =>
            dsimp only [shiftBoolNC2Gate, evalBoolGate]
            rw [(b.emit_and_spec _ _ x).1, hval_ref i, hval_ref j]
        | or i j =>
            dsimp only [shiftBoolNC2Gate, evalBoolGate]
            rw [(b.emit_or_spec _ _ x).1, hval_ref i, hval_ref j]
      have hnew_d : depthWire (b.emit (shiftBoolNC2Gate idx g)).1.gates (idx + 1) =
          evalBoolGateDepth ds g := by
        have hidx : (b.emit (shiftBoolNC2Gate idx g)).2 = idx + 1 := hsz
        rw [← hidx]
        cases g with
        | const c => exact (b.emit_const_spec c x).2
        | var v => exact (b.emit_var_spec v x).2
        | not i =>
            dsimp only [shiftBoolNC2Gate, evalBoolGateDepth]
            rw [(b.emit_not_spec _ x).2, hdep_ref i]
        | and i j =>
            dsimp only [shiftBoolNC2Gate, evalBoolGateDepth]
            rw [(b.emit_and_spec _ _ x).2, hdep_ref i, hdep_ref j]
        | or i j =>
            dsimp only [shiftBoolNC2Gate, evalBoolGateDepth]
            rw [(b.emit_or_spec _ _ x).2, hdep_ref i, hdep_ref j]
      have h0v1 : evalWire (b.emit (shiftBoolNC2Gate idx g)).1.gates x 0 = false := by
        rw [hp1.evalWire_eq x 0 (by omega), h0v]
      have h0d1 : depthWire (b.emit (shiftBoolNC2Gate idx g)).1.gates 0 = 0 := by
        rw [hp1.depthWire_eq 0 (by omega), h0d]
      have hvlen1 : (vals ++ [evalBoolGate x vals g]).length = idx + 1 := by
        rw [List.length_append, List.length_singleton, hvlen]
      have hdlen1 : (ds ++ [evalBoolGateDepth ds g]).length = idx + 1 := by
        rw [List.length_append, List.length_singleton, hdlen]
      have hinv_v1 : ∀ u < idx + 1,
          evalWire (b.emit (shiftBoolNC2Gate idx g)).1.gates x (u + 1) =
            (vals ++ [evalBoolGate x vals g]).getD u false := by
        intro u hu
        by_cases hult : u < idx
        · rw [hp1.evalWire_eq x (u + 1) (by omega), hinv_v u hult]
          have hu' : u < vals.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hu']
        · have hueq : u = idx := by omega
          subst hueq
          rw [hnew_v]
          simp only [List.getD_eq_getElem?_getD]
          rw [← hvlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl
      have hinv_d1 : ∀ u < idx + 1,
          depthWire (b.emit (shiftBoolNC2Gate idx g)).1.gates (u + 1) =
            (ds ++ [evalBoolGateDepth ds g]).getD u 0 := by
        intro u hu
        by_cases hult : u < idx
        · rw [hp1.depthWire_eq (u + 1) (by omega), hinv_d u hult]
          have hu' : u < ds.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hu']
        · have hueq : u = idx := by omega
          subst hueq
          rw [hnew_d]
          simp only [List.getD_eq_getElem?_getD]
          rw [← hdlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl
      have ih := emitBoolNC2Gates_spec gs (idx + 1) (b.emit (shiftBoolNC2Gate idx g)).1
        (vals ++ [evalBoolGate x vals g]) (ds ++ [evalBoolGateDepth ds g]) x
        hb1 hsz1 hvlen1 hdlen1 h0v1 h0d1 hinv_v1 hinv_d1
      have hlen_eq : idx + (g :: gs).length = idx + 1 + gs.length := by
        simp only [List.length_cons]; omega
      rw [hlen_eq]
      exact ih

private theorem evalBoolGates_len_aux {V : Nat} (x : Fin V → Bool) (vals : List Bool)
    (gs : List (BoolNC2Gate V)) :
    (evalBoolGates x vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      rw [evalBoolGates, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem evalBoolGateDepths_len_aux {V : Nat} (ds : List Nat) (gs : List (BoolNC2Gate V)) :
    (evalBoolGateDepths ds gs).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      rw [evalBoolGateDepths, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Exact soundness, exact depth, well-formedness, and `+1` size bound for `boolNC2ToBorCircuit`. -/
theorem boolNC2ToBorCircuit_spec {V : Nat} (C : BoolNC2Circuit V) :
    (boolNC2ToBorCircuit C).WellFormed ∧
    (boolNC2ToBorCircuit C).size = C.size + 1 ∧
    (boolNC2ToBorCircuit C).depth = C.depth ∧
    ∀ x : Fin V → Bool, (boolNC2ToBorCircuit C).eval x = C.eval x := by
  let b₀ := ((BorBuilder.empty V).emit (.const false)).1
  have hb₀ : b₀.WellFormed :=
    (BorBuilder.empty V).emit_wellFormed (BorBuilder.empty_wellFormed V) trivial
  have hsz₀ : b₀.size = 1 := by
    dsimp only [b₀]; rw [(BorBuilder.empty V).emit_size]; rfl
  have hspec : ∀ x : Fin V → Bool,
      let bF := emitBoolNC2Gates b₀ 0 C.gates
      bF.WellFormed ∧ bF.size = C.gates.length + 1 ∧
      evalWire bF.gates x 0 = false ∧ depthWire bF.gates 0 = 0 ∧
      (∀ u < C.gates.length, evalWire bF.gates x (u + 1) = (evalBoolGates x [] C.gates).getD u false) ∧
      (∀ u < C.gates.length, depthWire bF.gates (u + 1) = (evalBoolGateDepths [] C.gates).getD u 0) := by
    intro x
    have h0v : evalWire b₀.gates x 0 = false := ((BorBuilder.empty V).emit_const_spec false x).1
    have h0d : depthWire b₀.gates 0 = 0 := ((BorBuilder.empty V).emit_const_spec false x).2
    simpa [Nat.zero_add] using emitBoolNC2Gates_spec C.gates 0 b₀ [] [] x
      hb₀ hsz₀ rfl rfl h0v h0d (fun _ h => nomatch h) (fun _ h => nomatch h)
  have hsp0 := hspec (fun _ => false)
  refine ⟨?_, ?_, ?_, fun x => ?_⟩
  · dsimp only [boolNC2ToBorCircuit, BorBuilder.toCircuit, BorCircuit.WellFormed]
    refine ⟨?_, hsp0.1⟩
    have hszF : (emitBoolNC2Gates b₀ 0 C.gates).gates.length = C.gates.length + 1 := hsp0.2.1
    dsimp only [b₀] at hszF
    split <;> omega
  · dsimp only [boolNC2ToBorCircuit, BorBuilder.toCircuit, BorCircuit.size, BoolNC2Circuit.size]
    have hszF : (emitBoolNC2Gates b₀ 0 C.gates).gates.length = C.gates.length + 1 := hsp0.2.1
    dsimp only [b₀] at hszF
    omega
  · dsimp only [boolNC2ToBorCircuit, BorBuilder.toCircuit, BorCircuit.depth, BorCircuit.depthWire,
      BoolNC2Circuit.depth]
    split
    · rename_i hout; exact hsp0.2.2.2.2.2 C.out hout
    · rename_i hnout
      rw [hsp0.2.2.2.1]
      have hge : (evalBoolGateDepths [] C.gates).length ≤ C.out := by
        rw [evalBoolGateDepths_len_aux, List.length_nil, Nat.zero_add]; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
  · have hspx := hspec x
    dsimp only [boolNC2ToBorCircuit, BorBuilder.toCircuit, BorCircuit.eval, BorCircuit.evalWire,
      BoolNC2Circuit.eval]
    split
    · rename_i hout; exact hspx.2.2.2.2.1 C.out hout
    · rename_i hnout
      rw [hspx.2.2.1]
      have hge : (evalBoolGates x [] C.gates).length ≤ C.out := by
        rw [evalBoolGates_len_aux, List.length_nil, Nat.zero_add]; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]

/-- Every `InBoolNC2` family from `PNP.BerkowitzNC2DeterminantCore` embeds directly into Borodin's
`InNCkVar vars 2` and `InDSPACEVar vars (O(log² n))`. -/
theorem inBoolNC2_to_nc2_and_dspace {vars : Nat → Nat}
    {f : (n : Nat) → (Fin (vars n) → Bool) → Bool}
    (h : InBoolNC2 vars f) :
    InNCkVar vars 2 f ∧
    ∃ c : Nat, InDSPACEVar vars (fun n => c * (Nat.log2 (n + 2) + 1) ^ 2) f := by
  rcases h with ⟨_, C, cs, ks, cdep, hsize, hdepth, heval⟩
  have hsd :
      InSIZE_DEPTHVar vars (fun n => (cs + 1) * (n + 2) ^ ks)
        (fun n => cdep * (Nat.log2 (n + 2) + 1) ^ 2) f := by
    refine ⟨fun n => boolNC2ToBorCircuit (C n), fun n => ?_⟩
    have hs := boolNC2ToBorCircuit_spec (C n)
    refine ⟨hs.1, ?_, ?_, fun x => by rw [hs.2.2.2 x, heval n x]⟩
    · have hsz1 := hs.2.1
      have hsz2 := hsize n
      have hpow : 1 ≤ (n + 2) ^ ks := Nat.pow_pos (by omega)
      have hre : (cs + 1) * (n + 2) ^ ks = cs * (n + 2) ^ ks + (n + 2) ^ ks := by ring
      dsimp only
      omega
    · rw [hs.2.2.1]; exact hdepth n
  refine ⟨⟨cs + 1, ks, cdep, hsd⟩, 2 * cdep + 3, ?_⟩
  have hds := borodin77_depth_in_dspace_var (inSIZE_DEPTHVar_to_inDEPTHVar hsd)
  refine inDSPACEVar_mono (fun n => ?_) hds
  have hpow : 1 ≤ (Nat.log2 (n + 2) + 1) ^ 2 := Nat.pow_pos (by omega)
  have hre : (2 * cdep + 3) * (Nat.log2 (n + 2) + 1) ^ 2 =
      2 * (cdep * (Nat.log2 (n + 2) + 1) ^ 2) + 3 * (Nat.log2 (n + 2) + 1) ^ 2 := by ring
  omega

/-- **Bridge 2 (`detF2_in_borodin_dspace_log_sq`):**
Applying `inBoolNC2_to_nc2_and_dspace` to `PNP.BerkowitzNC2Determinant.detF2_in_NC2` places
Boolean determinant `DET_{𝔽₂}` inside both `InNCkVar (fun n => n * n) 2` and
`InDSPACEVar (fun n => n * n) (O(log² n))`, situating `DET_{𝔽₂}` alongside `NL ⊆ NC² ⊆ DSPACE(log² n)`. -/
theorem detF2_in_borodin_dspace_log_sq :
    InNCkVar (fun n => n * n) 2 detF2Bool ∧
    ∃ c : Nat, InDSPACEVar (fun n => n * n) (fun n => c * (Nat.log2 (n + 2) + 1) ^ 2) detF2Bool :=
  inBoolNC2_to_nc2_and_dspace detF2_in_NC2

/-! ## Section 3: Bridge to `PNP.SATTimeSpaceTradeoff` (Config Bit-Width & Time–Space Context) -/

/-- **Bridge 3a (`spaceBounded_config_bitwidth_bridge`):**
Every `SATTimeSpaceTradeoff.SpaceBounded S` Turing configuration with control state `≤ pLen`
encodes injectively into a binary word of length `≤ pLen + 2 * S + 5`, matching the
`2 ^ O(S)` finite configuration-space hypothesis of `SpaceMachine` and `NSpaceMachine`. -/
theorem spaceBounded_config_bitwidth_bridge (pLen S : Nat) :
    Function.Injective (encodeSpaceConfig pLen S) ∧
    ∀ c, c.1 ≤ pLen → SpaceBounded S c → (encodeSpaceConfig pLen S c).length ≤ pLen + 2 * S + 5 :=
  ⟨encodeSpaceConfig_injective pLen S, fun _ hq hs => encodeSpaceConfig_length_le hq hs⟩

/-- **Bridge 3b (`borodin77_time_space_vs_space_depth_contrast`):**
Pairs Fortnow–Williams indirect-diagonalization `SAT` time–space lower bounds (`c² < 2` and
`c³ < 2` for `TimeSpaceSystem`s with `D = 1`) with Borodin's unconditional space–depth simulation
(`NSPACE(S) ⊆ SIZE_DEPTH(2^{O(S)}, O(S²))` and `DSPACE(O(S²))`). -/
theorem borodin77_time_space_vs_space_depth_contrast {Lang : Type} (sys : TimeSpaceSystem Lang)
    (hD1 : sys.D = 1) {S : Nat → Nat} {f : (n : Nat) → (Fin n → Bool) → Bool}
    (hf : InNSPACE S f) :
    (∀ c : ℚ, 0 ≤ c → SATInDTIMESpace sys c 0 → ¬ (c ^ 2 < 2)) ∧
    (∀ c : ℚ, 0 ≤ c → SATInDTIMESpace sys c 0 → ¬ (c ^ 3 < 2)) ∧
    InSIZE_DEPTH (fun n => 2 * (S n + 1) * 2 ^ (3 * S n) + 1) (fun n => (S n + 1) ^ 2) f ∧
    InDSPACE (fun n => 2 * (S n + 1) ^ 2 + 3) f :=
  ⟨fun _ hc hsat hc2 => one_round_c_squared_lt_two sys hD1 hc hsat hc2,
   fun _ hc hsat hc3 => two_round_c_cubed_lt_two sys hD1 hc hsat hc3,
   borodin77_nspace_in_size_depth_var hf,
   borodin77_savitch_from_space_depth hf⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` (`QBF` in Linear DFS Space & `PSPACE = DEPTH(poly)`) -/

/-- Leaf-weighted syntactic depth of a `PNP.FiniteSearch.Formula m` (`var` has weight `1` so
substitution by `¬ ⊥` under `Formula.restrict` never increases depth). -/
def formulaDepth {m : Nat} : Formula m → Nat
  | .var _ => 1
  | .falsum => 0
  | .conj f g => max (formulaDepth f) (formulaDepth g) + 1
  | .neg f => formulaDepth f + 1

/-- Single-variable restriction never increases `formulaDepth`. -/
theorem formulaDepth_restrict_le {m : Nat} (f : Formula (m + 1)) (b : Bool) :
    formulaDepth (f.restrict b) ≤ formulaDepth f := by
  induction f with
  | var i =>
      refine Fin.cases ?_ (fun _ => Nat.le_refl 1) i
      cases b <;> simp [Formula.restrict, formulaDepth]
  | falsum => exact Nat.le_refl 0
  | conj f g ihf ihg =>
      dsimp only [Formula.restrict, formulaDepth]
      omega
  | neg f ih =>
      dsimp only [Formula.restrict, formulaDepth]
      omega

/-- Emit a closed `Formula 0` into `b : BorBuilder 0`. -/
def emitClosedFormula (b : BorBuilder 0) : Formula 0 → BorBuilder 0 × Nat
  | .var i => Fin.elim0 i
  | .falsum => b.emit (.const false)
  | .conj f g =>
      let (b₁, wf) := emitClosedFormula b f
      let (b₂, wg) := emitClosedFormula b₁ g
      b₂.emit (.and wf wg)
  | .neg f =>
      let (b₁, wf) := emitClosedFormula b f
      b₁.emit (.not wf)

/-- Exactness and depth `≤ formulaDepth f` specification for `emitClosedFormula`. -/
theorem emitClosedFormula_spec :
    ∀ (f : Formula 0) (b : BorBuilder 0),
      b.WellFormed →
      let res := emitClosedFormula b f
      b.IsPrefix res.1 ∧
      res.1.WellFormed ∧
      res.2 < res.1.size ∧
      depthWire res.1.gates res.2 ≤ formulaDepth f ∧
      evalWire res.1.gates Fin.elim0 res.2 = f.eval Fin.elim0
  | .var i, _, _ => Fin.elim0 i
  | .falsum, b, hb => by
      dsimp only [emitClosedFormula, formulaDepth, Formula.eval]
      refine ⟨b.emit_isPrefix _, b.emit_wellFormed hb trivial, ?_, ?_, ?_⟩
      · rw [b.emit_size]; exact Nat.lt_succ_self _
      · rw [(b.emit_const_spec false Fin.elim0).2]
      · exact (b.emit_const_spec false Fin.elim0).1
  | .conj f g, b, hb => by
      dsimp only [emitClosedFormula, formulaDepth, Formula.eval]
      have h1 := emitClosedFormula_spec f b hb
      have h2 := emitClosedFormula_spec g (emitClosedFormula b f).1 h1.2.1
      have hw1_lt2 : (emitClosedFormula b f).2 <
          (emitClosedFormula (emitClosedFormula b f).1 g).1.size :=
        Nat.lt_of_lt_of_le h1.2.2.1 h2.1.size_le
      have hp3 := (emitClosedFormula (emitClosedFormula b f).1 g).1.emit_isPrefix
        (.and (emitClosedFormula b f).2 (emitClosedFormula (emitClosedFormula b f).1 g).2)
      have hb3 := (emitClosedFormula (emitClosedFormula b f).1 g).1.emit_wellFormed
        (g := .and (emitClosedFormula b f).2 (emitClosedFormula (emitClosedFormula b f).1 g).2)
        h2.2.1 ⟨hw1_lt2, h2.2.2.1⟩
      refine ⟨(h1.1.trans h2.1).trans hp3, hb3, ?_, ?_, ?_⟩
      · rw [(emitClosedFormula (emitClosedFormula b f).1 g).1.emit_size]
        exact Nat.lt_succ_self _
      · rw [((emitClosedFormula (emitClosedFormula b f).1 g).1.emit_and_spec
          _ _ Fin.elim0).2, h2.1.depthWire_eq (emitClosedFormula b f).2 h1.2.2.1]
        have hd1 := h1.2.2.2.1; have hd2 := h2.2.2.2.1; omega
      · rw [((emitClosedFormula (emitClosedFormula b f).1 g).1.emit_and_spec
          _ _ Fin.elim0).1, h2.1.evalWire_eq Fin.elim0 (emitClosedFormula b f).2 h1.2.2.1,
          h1.2.2.2.2, h2.2.2.2.2]
  | .neg f, b, hb => by
      dsimp only [emitClosedFormula, formulaDepth, Formula.eval]
      have h1 := emitClosedFormula_spec f b hb
      have hp2 := (emitClosedFormula b f).1.emit_isPrefix (.not (emitClosedFormula b f).2)
      have hb2 := (emitClosedFormula b f).1.emit_wellFormed
        (g := .not (emitClosedFormula b f).2) h1.2.1 h1.2.2.1
      refine ⟨h1.1.trans hp2, hb2, ?_, ?_, ?_⟩
      · rw [(emitClosedFormula b f).1.emit_size]; exact Nat.lt_succ_self _
      · rw [((emitClosedFormula b f).1.emit_not_spec _ Fin.elim0).2]
        have hd1 := h1.2.2.2.1; omega
      · rw [((emitClosedFormula b f).1.emit_not_spec _ Fin.elim0).1, h1.2.2.2.2]

/-- Recursively emit a prenex `QBF` quantifier tree (`∃`/`∀`) matching `evalQBF qs f`. -/
def emitQBF (b : BorBuilder 0) : (qs : List Bool) → Formula qs.length → BorBuilder 0 × Nat
  | [], f => emitClosedFormula b f
  | q :: qs, f =>
      let (b₁, rF) := emitQBF b qs (f.restrict false)
      let (b₂, rT) := emitQBF b₁ qs (f.restrict true)
      if q then b₂.emit (.or rF rT) else b₂.emit (.and rF rT)

/-- Exactness and depth `≤ qs.length + formulaDepth f` specification for `emitQBF`. -/
theorem emitQBF_spec :
    ∀ (qs : List Bool) (f : Formula qs.length) (b : BorBuilder 0),
      b.WellFormed →
      let res := emitQBF b qs f
      b.IsPrefix res.1 ∧
      res.1.WellFormed ∧
      res.2 < res.1.size ∧
      depthWire res.1.gates res.2 ≤ qs.length + formulaDepth f ∧
      evalWire res.1.gates Fin.elim0 res.2 = evalQBF qs f
  | [], f, b, hb => by
      simp only [emitQBF, evalQBF, List.length_nil, Nat.zero_add]
      exact emitClosedFormula_spec f b hb
  | q :: qs, f, b, hb => by
      dsimp only [emitQBF, List.length_cons]
      have h1 := emitQBF_spec qs (f.restrict false) b hb
      have h2 := emitQBF_spec qs (f.restrict true) (emitQBF b qs (f.restrict false)).1 h1.2.1
      have hw1_lt2 : (emitQBF b qs (f.restrict false)).2 <
          (emitQBF (emitQBF b qs (f.restrict false)).1 qs (f.restrict true)).1.size :=
        Nat.lt_of_lt_of_le h1.2.2.1 h2.1.size_le
      have hdf : formulaDepth (f.restrict false) ≤ formulaDepth f := formulaDepth_restrict_le f false
      have hdt : formulaDepth (f.restrict true) ≤ formulaDepth f := formulaDepth_restrict_le f true
      cases q with
      | true =>
          simp only [↓reduceIte, evalQBF]
          have hp3 := (emitQBF (emitQBF b qs (f.restrict false)).1 qs (f.restrict true)).1.emit_isPrefix
            (.or (emitQBF b qs (f.restrict false)).2
              (emitQBF (emitQBF b qs (f.restrict false)).1 qs (f.restrict true)).2)
          have hb3 := (emitQBF (emitQBF b qs (f.restrict false)).1 qs (f.restrict true)).1.emit_wellFormed
            (g := .or (emitQBF b qs (f.restrict false)).2
              (emitQBF (emitQBF b qs (f.restrict false)).1 qs (f.restrict true)).2)
            h2.2.1 ⟨hw1_lt2, h2.2.2.1⟩
          refine ⟨(h1.1.trans h2.1).trans hp3, hb3, ?_, ?_, ?_⟩
          · rw [(emitQBF (emitQBF b qs (f.restrict false)).1 qs (f.restrict true)).1.emit_size]
            exact Nat.lt_succ_self _
          · rw [((emitQBF (emitQBF b qs (f.restrict false)).1 qs (f.restrict true)).1.emit_or_spec
              _ _ Fin.elim0).2,
              h2.1.depthWire_eq (emitQBF b qs (f.restrict false)).2 h1.2.2.1]
            have hd1 := h1.2.2.2.1; have hd2 := h2.2.2.2.1; omega
          · rw [((emitQBF (emitQBF b qs (f.restrict false)).1 qs (f.restrict true)).1.emit_or_spec
              _ _ Fin.elim0).1,
              h2.1.evalWire_eq Fin.elim0 (emitQBF b qs (f.restrict false)).2 h1.2.2.1,
              h1.2.2.2.2, h2.2.2.2.2]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalQBF]
          have hp3 := (emitQBF (emitQBF b qs (f.restrict false)).1 qs (f.restrict true)).1.emit_isPrefix
            (.and (emitQBF b qs (f.restrict false)).2
              (emitQBF (emitQBF b qs (f.restrict false)).1 qs (f.restrict true)).2)
          have hb3 := (emitQBF (emitQBF b qs (f.restrict false)).1 qs (f.restrict true)).1.emit_wellFormed
            (g := .and (emitQBF b qs (f.restrict false)).2
              (emitQBF (emitQBF b qs (f.restrict false)).1 qs (f.restrict true)).2)
            h2.2.1 ⟨hw1_lt2, h2.2.2.1⟩
          refine ⟨(h1.1.trans h2.1).trans hp3, hb3, ?_, ?_, ?_⟩
          · rw [(emitQBF (emitQBF b qs (f.restrict false)).1 qs (f.restrict true)).1.emit_size]
            exact Nat.lt_succ_self _
          · rw [((emitQBF (emitQBF b qs (f.restrict false)).1 qs (f.restrict true)).1.emit_and_spec
              _ _ Fin.elim0).2,
              h2.1.depthWire_eq (emitQBF b qs (f.restrict false)).2 h1.2.2.1]
            have hd1 := h1.2.2.2.1; have hd2 := h2.2.2.2.1; omega
          · rw [((emitQBF (emitQBF b qs (f.restrict false)).1 qs (f.restrict true)).1.emit_and_spec
              _ _ Fin.elim0).1,
              h2.1.evalWire_eq Fin.elim0 (emitQBF b qs (f.restrict false)).2 h1.2.2.1,
              h1.2.2.2.2, h2.2.2.2.2]

/-- Compile a prenex `QBF` instance `(qs, f)` into a closed well-formed `BorCircuit 0`. -/
def qbfToBorCircuit (qs : List Bool) (f : Formula qs.length) : BorCircuit 0 :=
  let (b, out) := emitQBF (BorBuilder.empty 0) qs f
  b.toCircuit out

/-- **Bridge 4 (`qbf_in_linear_dfs_space_and_pspace_eq_poly_depth`):**
Every prenex `QBF` instance `(qs, f)` from `PNP.SelfReduciblePSPACE` compiles into a circuit of
depth `≤ qs.length + formulaDepth f` and evaluates via Borodin's Theorem 1 (`dfsSpaceMachine`) in
linear deterministic space `≤ 2 * (qs.length + formulaDepth f) + 3` bits, alongside Borodin's
class-level equivalence `PSPACE = DSPACE(poly) ↔ DEPTH(poly)`. -/
theorem qbf_in_linear_dfs_space_and_pspace_eq_poly_depth (qs : List Bool) (f : Formula qs.length) :
    let C := qbfToBorCircuit qs f
    let M := dfsSpaceMachine C
    C.WellFormed ∧
    C.depth ≤ qs.length + formulaDepth f ∧
    M.space ≤ 2 * (qs.length + formulaDepth f) + 3 ∧
    (M.accepts Fin.elim0 ↔ evalQBF qs f = true) ∧
    ∀ g : (n : Nat) → (Fin n → Bool) → Bool, InPSPACE_space g ↔ InDEPTH_poly g := by
  have hem := emitQBF_spec qs f (BorBuilder.empty 0) (BorBuilder.empty_wellFormed 0)
  have hwf : (qbfToBorCircuit qs f).WellFormed := ⟨hem.2.2.1, hem.2.1⟩
  have hdep : (qbfToBorCircuit qs f).depth ≤ qs.length + formulaDepth f := hem.2.2.2.1
  have hbor := borodin77_depth_subseteq_dspace hwf
  refine ⟨hwf, hdep, ?_, ?_, fun _ => borodin77_pspace_iff_poly_depth⟩
  · have hsp := hbor.1; omega
  · rw [hbor.2 Fin.elim0]
    dsimp only [qbfToBorCircuit, BorBuilder.toCircuit, BorCircuit.eval, BorCircuit.evalWire]
    rw [hem.2.2.2.2]

/-! ## Section 5: Bridge to `PNP.AC0ParityLowerBound` (`AC⁰ ⊊ NC¹ ⊆ L`) -/

/-- Emit a 5-gate, depth-3 De Morgan `XOR` gadget `(w₁ ∧ ¬w₂) ∨ (¬w₁ ∧ w₂)` in `BorBuilder n`. -/
def emitXor {n : Nat} (b : BorBuilder n) (w₁ w₂ : Nat) : BorBuilder n × Nat :=
  let (b₁, nw₁) := b.emit (.not w₁)
  let (b₂, nw₂) := b₁.emit (.not w₂)
  let (b₃, a₁) := b₂.emit (.and w₁ nw₂)
  let (b₄, a₂) := b₃.emit (.and nw₁ w₂)
  b₄.emit (.or a₁ a₂)

/-- Exactness, `+5` gate count, and `+3` depth specification for `emitXor`. -/
theorem emitXor_spec {n : Nat} {b : BorBuilder n} (hb : b.WellFormed) {w₁ w₂ d : Nat}
    (hw₁ : w₁ < b.size ∧ depthWire b.gates w₁ ≤ d)
    (hw₂ : w₂ < b.size ∧ depthWire b.gates w₂ ≤ d) :
    let res := emitXor b w₁ w₂
    b.IsPrefix res.1 ∧
    res.1.WellFormed ∧
    res.2 < res.1.size ∧
    res.1.size = b.size + 5 ∧
    depthWire res.1.gates res.2 ≤ d + 3 ∧
    ∀ x : Fin n → Bool,
      evalWire res.1.gates x res.2 = xor (evalWire b.gates x w₁) (evalWire b.gates x w₂) := by
  dsimp only [emitXor]
  have hp1 := b.emit_isPrefix (.not w₁)
  have hb1 := b.emit_wellFormed (g := .not w₁) hb hw₁.1
  have hs1 := b.emit_size (.not w₁)
  have hnw1_lt1 : (b.emit (.not w₁)).2 < (b.emit (.not w₁)).1.size := by
    rw [hs1]; exact Nat.lt_succ_self _
  have hw2_lt1 : w₂ < (b.emit (.not w₁)).1.size := Nat.lt_of_lt_of_le hw₂.1 hp1.size_le
  have hp2 := (b.emit (.not w₁)).1.emit_isPrefix (.not w₂)
  have hb2 := (b.emit (.not w₁)).1.emit_wellFormed (g := .not w₂) hb1 hw2_lt1
  have hs2 := (b.emit (.not w₁)).1.emit_size (.not w₂)
  have hnw2_lt2 : ((b.emit (.not w₁)).1.emit (.not w₂)).2 <
      ((b.emit (.not w₁)).1.emit (.not w₂)).1.size := by
    rw [hs2]; exact Nat.lt_succ_self _
  have hp02 := hp1.trans hp2
  have hw1_lt2 : w₁ < ((b.emit (.not w₁)).1.emit (.not w₂)).1.size :=
    Nat.lt_of_lt_of_le hw₁.1 hp02.size_le
  have hw2_lt2 : w₂ < ((b.emit (.not w₁)).1.emit (.not w₂)).1.size :=
    Nat.lt_of_lt_of_le hw₂.1 hp02.size_le
  have hnw1_lt2 : (b.emit (.not w₁)).2 < ((b.emit (.not w₁)).1.emit (.not w₂)).1.size :=
    Nat.lt_of_lt_of_le hnw1_lt1 hp2.size_le
  let b₂ := ((b.emit (.not w₁)).1.emit (.not w₂)).1
  let nw₁ := (b.emit (.not w₁)).2
  let nw₂ := ((b.emit (.not w₁)).1.emit (.not w₂)).2
  have hp3 := b₂.emit_isPrefix (.and w₁ nw₂)
  have hb3 := b₂.emit_wellFormed (g := .and w₁ nw₂) hb2 ⟨hw1_lt2, hnw2_lt2⟩
  have hs3 := b₂.emit_size (.and w₁ nw₂)
  have ha1_lt3 : (b₂.emit (.and w₁ nw₂)).2 < (b₂.emit (.and w₁ nw₂)).1.size := by
    rw [hs3]; exact Nat.lt_succ_self _
  have hnw1_lt3 : nw₁ < (b₂.emit (.and w₁ nw₂)).1.size := Nat.lt_of_lt_of_le hnw1_lt2 hp3.size_le
  have hw2_lt3 : w₂ < (b₂.emit (.and w₁ nw₂)).1.size := Nat.lt_of_lt_of_le hw2_lt2 hp3.size_le
  let b₃ := (b₂.emit (.and w₁ nw₂)).1
  let a₁ := (b₂.emit (.and w₁ nw₂)).2
  have hp4 := b₃.emit_isPrefix (.and nw₁ w₂)
  have hb4 := b₃.emit_wellFormed (g := .and nw₁ w₂) hb3 ⟨hnw1_lt3, hw2_lt3⟩
  have hs4 := b₃.emit_size (.and nw₁ w₂)
  have ha2_lt4 : (b₃.emit (.and nw₁ w₂)).2 < (b₃.emit (.and nw₁ w₂)).1.size := by
    rw [hs4]; exact Nat.lt_succ_self _
  have ha1_lt4 : a₁ < (b₃.emit (.and nw₁ w₂)).1.size := Nat.lt_of_lt_of_le ha1_lt3 hp4.size_le
  let b₄ := (b₃.emit (.and nw₁ w₂)).1
  let a₂ := (b₃.emit (.and nw₁ w₂)).2
  have hp5 := b₄.emit_isPrefix (.or a₁ a₂)
  have hb5 := b₄.emit_wellFormed (g := .or a₁ a₂) hb4 ⟨ha1_lt4, ha2_lt4⟩
  have hs5 := b₄.emit_size (.or a₁ a₂)
  refine ⟨(((hp1.trans hp2).trans hp3).trans hp4).trans hp5, hb5, ?_, ?_, ?_, fun x => ?_⟩
  · rw [hs5]; exact Nat.lt_succ_self _
  · change (b₄.emit (.or a₁ a₂)).1.size = b.size + 5
    rw [hs5, hs4, hs3, hs2, hs1]
  · change depthWire (b₄.emit (.or a₁ a₂)).1.gates (b₄.emit (.or a₁ a₂)).2 ≤ d + 3
    rw [(b₄.emit_or_spec a₁ a₂ (fun _ => false)).2,
      hp4.depthWire_eq a₁ ha1_lt3,
      (b₃.emit_and_spec nw₁ w₂ (fun _ => false)).2,
      (b₂.emit_and_spec w₁ nw₂ (fun _ => false)).2,
      hp3.depthWire_eq nw₁ hnw1_lt2, hp3.depthWire_eq w₂ hw2_lt2,
      hp2.depthWire_eq nw₁ hnw1_lt1, hp02.depthWire_eq w₁ hw₁.1, hp02.depthWire_eq w₂ hw₂.1,
      ((b.emit (.not w₁)).1.emit_not_spec w₂ (fun _ => false)).2,
      hp1.depthWire_eq w₂ hw₂.1,
      (b.emit_not_spec w₁ (fun _ => false)).2]
    omega
  · change evalWire (b₄.emit (.or a₁ a₂)).1.gates x (b₄.emit (.or a₁ a₂)).2 =
        xor (evalWire b.gates x w₁) (evalWire b.gates x w₂)
    rw [(b₄.emit_or_spec a₁ a₂ x).1,
      hp4.evalWire_eq x a₁ ha1_lt3,
      (b₃.emit_and_spec nw₁ w₂ x).1,
      (b₂.emit_and_spec w₁ nw₂ x).1,
      hp3.evalWire_eq x nw₁ hnw1_lt2, hp3.evalWire_eq x w₂ hw2_lt2,
      hp2.evalWire_eq x nw₁ hnw1_lt1, hp02.evalWire_eq x w₁ hw₁.1, hp02.evalWire_eq x w₂ hw₂.1,
      ((b.emit (.not w₁)).1.emit_not_spec w₂ x).1,
      hp1.evalWire_eq x w₂ hw₂.1,
      (b.emit_not_spec w₁ x).1]
    cases evalWire b.gates x w₁ <;> cases evalWire b.gates x w₂ <;> rfl

/-- One parallel pairwise `XOR`-reduction pass over a list of wires. -/
def emitXorPass {n : Nat} (b : BorBuilder n) : List Nat → BorBuilder n × List Nat
  | [] => (b, [])
  | [w] => (b, [w])
  | w₁ :: w₂ :: ws =>
      let (b₁, w) := emitXor b w₁ w₂
      let (b₂, rs) := emitXorPass b₁ ws
      (b₂, w :: rs)

/-- Exact specification for `emitXorPass`: halves list length, increases max depth by `≤ 3`,
preserves `parityWord` semantics, and satisfies `5 * rs.length + (b'.size - b.size) = 5 * ws.length`. -/
theorem emitXorPass_spec {n : Nat} :
    ∀ (ws : List Nat) (b : BorBuilder n) (d : Nat),
      b.WellFormed →
      (∀ w ∈ ws, w < b.size ∧ depthWire b.gates w ≤ d) →
      let res := emitXorPass b ws
      b.IsPrefix res.1 ∧
      res.1.WellFormed ∧
      res.2.length = (ws.length + 1) / 2 ∧
      5 * res.2.length + (res.1.size - b.size) = 5 * ws.length ∧
      (∀ r ∈ res.2, r < res.1.size ∧ depthWire res.1.gates r ≤ d + 3) ∧
      ∀ x : Fin n → Bool,
        parityWord (res.2.map (evalWire res.1.gates x)) =
          parityWord (ws.map (evalWire b.gates x))
  | [], b, d, hb, _ => by
      dsimp only [emitXorPass]
      refine ⟨BorBuilder.IsPrefix.refl b, hb, rfl, by simp, (fun _ h => nomatch h), fun _ => rfl⟩
  | [w], b, d, hb, hws => by
      dsimp only [emitXorPass]
      have hw := hws w (List.mem_singleton_self w)
      refine ⟨BorBuilder.IsPrefix.refl b, hb, by simp, by simp, ?_, fun _ => rfl⟩
      intro r hr
      rw [List.mem_singleton] at hr
      subst hr
      exact ⟨hw.1, by omega⟩
  | w₁ :: w₂ :: ws, b, d, hb, hws => by
      dsimp only [emitXorPass]
      have hw₁ := hws w₁ (List.mem_cons_self ..)
      have hw₂ := hws w₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hx := emitXor_spec hb hw₁ hw₂
      have hws1 : ∀ w ∈ ws, w < (emitXor b w₁ w₂).1.size ∧
          depthWire (emitXor b w₁ w₂).1.gates w ≤ d := by
        intro w hw
        have h0 := hws w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
        exact ⟨Nat.lt_of_lt_of_le h0.1 hx.1.size_le, by rw [hx.1.depthWire_eq w h0.1]; exact h0.2⟩
      have ih := emitXorPass_spec ws (emitXor b w₁ w₂).1 d hx.2.1 hws1
      have hsz1 := hx.2.2.2.1
      have hsz_le12 := ih.1.size_le
      refine ⟨hx.1.trans ih.1, ih.2.1, ?_, ?_, ?_, fun x => ?_⟩
      · have hlen := ih.2.2.1
        simp only [List.length_cons]
        omega
      · have htel := ih.2.2.2.1
        simp only [List.length_cons]
        omega
      · intro r hr
        rw [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact ⟨Nat.lt_of_lt_of_le hx.2.2.1 hsz_le12,
            by rw [ih.1.depthWire_eq (emitXor b w₁ w₂).2 hx.2.2.1]; exact hx.2.2.2.2.1⟩
        · exact ih.2.2.2.2.1 r hr
      · simp only [List.map_cons, parityWord_cons]
        rw [ih.1.evalWire_eq x (emitXor b w₁ w₂).2 hx.2.2.1, hx.2.2.2.2.2 x, ih.2.2.2.2.2 x]
        have hmap : ws.map (evalWire (emitXor b w₁ w₂).1.gates x) = ws.map (evalWire b.gates x) := by
          apply List.map_congr_left
          intro w hw
          have h0 := hws w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
          exact hx.1.evalWire_eq x w h0.1
        rw [hmap, Bool.xor_assoc]

/-- Iterate `emitXorPass` for `r` parallel levels. -/
def emitXorTreeLoop {n : Nat} (b : BorBuilder n) : Nat → List Nat → BorBuilder n × List Nat
  | 0, ws => (b, ws)
  | r + 1, ws =>
      let (b₁, ws₁) := emitXorPass b ws
      emitXorTreeLoop b₁ r ws₁

/-- Exact specification for `emitXorTreeLoop` over `r` rounds. -/
theorem emitXorTreeLoop_spec {n : Nat} :
    ∀ (r : Nat) (b : BorBuilder n) (ws : List Nat) (d : Nat),
      b.WellFormed →
      (∀ w ∈ ws, w < b.size ∧ depthWire b.gates w ≤ d) →
      let res := emitXorTreeLoop b r ws
      b.IsPrefix res.1 ∧
      res.1.WellFormed ∧
      5 * res.2.length + (res.1.size - b.size) = 5 * ws.length ∧
      (ws ≠ [] → ws.length ≤ 2 ^ r → res.2.length = 1) ∧
      (∀ w ∈ res.2, w < res.1.size ∧ depthWire res.1.gates w ≤ d + 3 * r) ∧
      ∀ x : Fin n → Bool,
        parityWord (res.2.map (evalWire res.1.gates x)) =
          parityWord (ws.map (evalWire b.gates x))
  | 0, b, ws, d, hb, hws => by
      dsimp only [emitXorTreeLoop]
      refine ⟨BorBuilder.IsPrefix.refl b, hb, by simp, ?_, ?_, fun _ => rfl⟩
      · intro hne hle
        cases ws with
        | nil => exact absurd rfl hne
        | cons _ _ => simp only [List.length_cons, Nat.pow_zero] at hle ⊢; omega
      · intro w hw; simpa using hws w hw
  | r + 1, b, ws, d, hb, hws => by
      dsimp only [emitXorTreeLoop]
      have hp := emitXorPass_spec ws b d hb hws
      have ih := emitXorTreeLoop_spec r (emitXorPass b ws).1 (emitXorPass b ws).2 (d + 3)
        hp.2.1 hp.2.2.2.2.1
      have hsz01 := hp.1.size_le
      have hsz12 := ih.1.size_le
      refine ⟨hp.1.trans ih.1, ih.2.1, ?_, ?_, ?_, fun x => ?_⟩
      · have h1 := hp.2.2.2.1; have h2 := ih.2.2.1; omega
      · intro hne hle
        have hp_len := hp.2.2.1
        have hp_ne : (emitXorPass b ws).2 ≠ [] := by
          intro he
          rw [he, List.length_nil] at hp_len
          cases ws with
          | nil => exact absurd rfl hne
          | cons _ _ => simp only [List.length_cons] at hp_len; omega
        have hp_le : (emitXorPass b ws).2.length ≤ 2 ^ r := by
          rw [hp_len]
          have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        exact ih.2.2.2.1 hp_ne hp_le
      · intro w hw
        have hw' := ih.2.2.2.2.1 w hw
        exact ⟨hw'.1, by omega⟩
      · rw [ih.2.2.2.2.2 x, hp.2.2.2.2.2 x]

/-- Explicit balanced binary `XOR`-tree circuit `parityBorCircuit n` computing `parityVec` in depth
`≤ 3 * Nat.clog 2 n` (`O(log n)`) and linear size `≤ 6 * n + 2`. -/
def parityBorCircuit (n : Nat) : BorCircuit n :=
  match n with
  | 0 => ((BorBuilder.empty 0).emit (.const false)).1.toCircuit 0
  | n + 1 =>
      let (b₁, ws) := emitVarList (BorBuilder.empty (n + 1)) (List.finRange (n + 1))
      let (b₂, rs) := emitXorTreeLoop b₁ (Nat.clog 2 (n + 1)) ws
      b₂.toCircuit (rs.headD 0)

private theorem emitVarList_isPrefix {n : Nat} :
    ∀ (is : List (Fin n)) (b : BorBuilder n), b.IsPrefix (emitVarList b is).1
  | [], b => BorBuilder.IsPrefix.refl b
  | i :: is, b => (b.emit_isPrefix (.var i)).trans (emitVarList_isPrefix is (b.emit (.var i)).1)

private theorem emitVarList_map_eval {n : Nat} :
    ∀ (is : List (Fin n)) (b : BorBuilder n) (x : Fin n → Bool),
      (emitVarList b is).2.map (evalWire (emitVarList b is).1.gates x) = is.map x
  | [], _, _ => rfl
  | i :: is, b, x => by
      simp only [emitVarList, List.map_cons]
      have hp := emitVarList_isPrefix is (b.emit (.var i)).1
      have hw : (b.emit (.var i)).2 < (b.emit (.var i)).1.size := by
        rw [b.emit_size]; exact Nat.lt_succ_self _
      rw [hp.evalWire_eq x (b.emit (.var i)).2 hw, (b.emit_var_spec i x).1,
        emitVarList_map_eval is (b.emit (.var i)).1 x]

/-- Exact correctness, `O(log n)` depth, and `O(n)` size for `parityBorCircuit n`. -/
theorem parityBorCircuit_spec (n : Nat) :
    (parityBorCircuit n).WellFormed ∧
    (parityBorCircuit n).size ≤ 6 * n + 2 ∧
    (parityBorCircuit n).depth ≤ 3 * Nat.clog 2 n ∧
    ∀ x : Fin n → Bool, (parityBorCircuit n).eval x = parityVec x := by
  cases n with
  | zero =>
      dsimp only [parityBorCircuit, BorBuilder.toCircuit, BorCircuit.WellFormed, BorCircuit.size,
        BorCircuit.depth, BorCircuit.depthWire, BorCircuit.eval, BorCircuit.evalWire]
      refine ⟨⟨by simp [BorBuilder.empty, BorBuilder.emit],
        (BorBuilder.empty 0).emit_wellFormed (BorBuilder.empty_wellFormed 0) trivial⟩,
        by decide, by decide, fun x => rfl⟩
  | succ m =>
      dsimp only [parityBorCircuit, BorBuilder.toCircuit, BorCircuit.WellFormed, BorCircuit.size,
        BorCircuit.depth, BorCircuit.depthWire, BorCircuit.eval, BorCircuit.evalWire]
      have hvars := emitVarList_spec (List.finRange (m + 1))
        (BorBuilder.empty (m + 1)) (BorBuilder.empty_wellFormed (m + 1))
      have hvlen : (emitVarList (BorBuilder.empty (m + 1)) (List.finRange (m + 1))).2.length =
          m + 1 := by
        rw [hvars.2.2.1, List.length_finRange]
      have hvne : (emitVarList (BorBuilder.empty (m + 1)) (List.finRange (m + 1))).2 ≠ [] := by
        intro he; rw [he, List.length_nil] at hvlen; omega
      have hloop := emitXorTreeLoop_spec (Nat.clog 2 (m + 1))
        (emitVarList (BorBuilder.empty (m + 1)) (List.finRange (m + 1))).1
        (emitVarList (BorBuilder.empty (m + 1)) (List.finRange (m + 1))).2 0
        hvars.2.1 hvars.2.2.2.2.1
      have hlen1 : (emitXorTreeLoop
          (emitVarList (BorBuilder.empty (m + 1)) (List.finRange (m + 1))).1
          (Nat.clog 2 (m + 1))
          (emitVarList (BorBuilder.empty (m + 1)) (List.finRange (m + 1))).2).2.length = 1 :=
        hloop.2.2.2.1 hvne (by rw [hvlen]; exact Nat.le_pow_clog (by omega) (m + 1))
      cases hrs : (emitXorTreeLoop
          (emitVarList (BorBuilder.empty (m + 1)) (List.finRange (m + 1))).1
          (Nat.clog 2 (m + 1))
          (emitVarList (BorBuilder.empty (m + 1)) (List.finRange (m + 1))).2).2 with
      | nil => rw [hrs] at hlen1; simp at hlen1
      | cons r₀ rrest =>
          rw [hrs] at hlen1
          have hrnil : rrest = [] := by cases rrest with | nil => rfl | cons _ _ => simp at hlen1
          subst hrnil
          have hr₀ := hloop.2.2.2.2.1 r₀ (by rw [hrs]; exact List.mem_cons_self ..)
          refine ⟨⟨by simpa [List.headD, BorBuilder.size] using hr₀.1, hloop.2.1⟩, ?_, ?_, fun x => ?_⟩
          · have hsz1 := hvars.2.2.2.1
            rw [List.length_finRange] at hsz1
            have htel := hloop.2.2.1
            rw [hrs, List.length_singleton, hvlen] at htel
            have hle := hloop.1.size_le
            dsimp only [BorBuilder.empty, BorBuilder.size, List.length_nil] at hsz1 htel hle ⊢
            omega
          · simpa [List.headD] using hr₀.2
          · have hpar := hloop.2.2.2.2.2 x
            rw [hrs] at hpar
            simp only [List.map_cons, List.map_nil, parityWord_cons, parityWord_nil,
              Bool.xor_false] at hpar
            rw [List.headD, hpar]
            have hmap := emitVarList_map_eval (List.finRange (m + 1))
              (BorBuilder.empty (m + 1)) x
            rw [hmap]
            unfold parityVec
            congr 1
            exact List.ofFn_eq_map.symm

/-- `parityVec` belongs to `NC¹` (`InNCk 1 parityVec`). -/
theorem parityVec_in_NC1 : InNCk 1 (fun n => @parityVec n) := by
  refine ⟨6, 1, 3, parityBorCircuit, fun n => ?_⟩
  have hs := parityBorCircuit_spec n
  refine ⟨hs.1, ?_, ?_, hs.2.2.2⟩
  · have hsz := hs.2.1
    dsimp only
    have hlin : 6 * (n + 2) ^ 1 = 6 * n + 12 := by ring
    omega
  · have hd := hs.2.2.1
    have hclog_le : Nat.clog 2 n ≤ Nat.log2 (n + 2) + 1 := by
      have hpow : n ≤ 2 ^ (Nat.log2 (n + 2) + 1) := by
        have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 2)
        rw [← Nat.log2_eq_log_two] at hlt
        omega
      exact Nat.clog_le_of_le_pow hpow
    dsimp only
    have hpow1 : (Nat.log2 (n + 2) + 1) ^ 1 = Nat.log2 (n + 2) + 1 := Nat.pow_one _
    omega

/-- **Bridge 5 (`ac0_strictly_below_nc1_and_L`):**
`PARITY` witnesses the unconditional strict base separation **`AC⁰ ⊊ NC¹ ⊆ L`**:
`parityVec` lies in `InNCk 1` and hence in `InL` (by Borodin's Theorem 1), while no constant-depth
polynomial-size `AC0Circuit` family computes `parityWord` (`PNP.AC0ParityLowerBound.parity_not_in_AC0`). -/
theorem ac0_strictly_below_nc1_and_L :
    InNCk 1 (fun n => @parityVec n) ∧
    InL (fun n => @parityVec n) ∧
    ∀ (d A k : Nat) (C : Nat → AC0Circuit),
      (∀ n, (C n).WellFormed) →
      (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x) :=
  ⟨parityVec_in_NC1,
   borodin77_nc1_subseteq_L parityVec_in_NC1,
   fun d A k C hwf hvc hd hsz => parity_not_in_AC0 d A k C hwf hvc hd hsz⟩

end PNP.SpaceDepthRelatingBorodin77Atlas

