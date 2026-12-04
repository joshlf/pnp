/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cook85NC1ReducibilityCore
import PNP.Cook85DETEquivalenceWebCore
import PNP.Cook85DETInNC2AndTaxonomyTheorem
import PNP.BerkowitzNC2DeterminantCore
import PNP.BasisFormulaBalancing
import PNP.AC0ParityLowerBound
import PNP.BenOrCleveFormulaToSL3Compiler
import PNP.SecondOrderBoundedArithCarrySave

/-!
# Cook (1985) Parallel Complexity Taxonomy Atlas (`NC¹`, `L`, `NL`, `DET`, `NC²`, `NC`, `P/poly`)

Cross-module synthesis and bridge atlas connecting the mechanization of Stephen A. Cook,
*A taxonomy of problems with fast parallel algorithms*, *Information and Control* 64(1–3):2–22,
1985 (`doi:10.1016/s0019-9958(85)80041-3`), in `PNP.Cook85NC1ReducibilityCore`,
`PNP.Cook85DETEquivalenceWebCore`, and `PNP.Cook85DETInNC2AndTaxonomyTheorem` with five companion
libraries across this repository:

1. **`AC⁰ ⊊ NC¹` Bottom-of-Taxonomy Bridge (`PNP.AC0ParityLowerBound`):**
   - Compiles `PARITY` (`parityProblem`, agreeing with `parityWord` on all `n`-bit words) into a
     balanced `O(log n)`-depth De Morgan XOR tree (`parityProblem_inNC1`), placing `PARITY` in
     `NC¹ ⊆ L ⊆ NL ⊆ DET ⊆ NC²`.
   - Pairs this upper bound with `PNP.AC0ParityLowerBound.parity_not_in_AC0` to yield an
     unconditional separation witness `ac0_strictly_below_nc1_via_parity` at the base of Cook's
     parallel hierarchy.

2. **Formula Balancing (`PNP.BasisFormulaBalancing`) & `SL_3(𝔽₂)` Programs
   (`PNP.BenOrCleveFormulaToSL3Compiler`):**
   - Compiles any binary propositional formula `BForm` directly into an oracle-free `NCBuilder`
     (`emitBForm`), and composes with `dyadicToBForm` (`dyadicToBForm_bounds`, `bEval_dyadicToBForm`)
     to prove that every polynomial-size formula family over any finite connective signature
     `ConnectiveSig` belongs to `NC¹` (`balanced_basisFormula_inNC1`).
   - Contrasts `BenOrCleveFormulaToSL3Compiler.boolean_formula_to_sl3_f2_group_program` (polynomial-
     length iterated `3 × 3` matrix products over `SL_3(𝔽₂)` capturing `NC¹` formulas) with Cook's
     `itMatProd_nc1Equiv_intDet` (unbounded `n × n` integer iterated matrix products characterizing
     `DET`).

3. **Samuelson–Berkowitz Universal & `𝔽₂` Determinant Bridge (`PNP.BerkowitzNC2DeterminantCore`):**
   - Connects Cook's Boolean integer determinant upper bound `intDetProblem_inNC2` /
     `cook85_det_in_nc2` (`DET ⊆ NC²`) with the universal commutative-ring Toeplitz factorization
     `berkowitz_charpoly_eq_prod_toeplitz`, the polynomial adjugate identity
     `berkowitz_adjugate_eq_poly`, Valiant's algebraic `det_in_log2_depth_vp` (`DET ∈ VNC² ⊆ VP`),
     and Boolean `detF2_in_NC2` (`DET_{𝔽₂} ∈ NC²`).

4. **Carry-Save Arithmetic & Bounded Arithmetic Bridge (`PNP.SecondOrderBoundedArithCarrySave`):**
   - Connects Cook's `NC¹` carry-save / Wallace-tree iterated addition (`iterAddProblem_inNC1`) and
     arithmetic primitives (`ADD_2`, `MULT`, `MATMUL`) with the proof-theoretic carry-save
     derivation of `NUMONES` in `VNC¹` (`vnc1_derives_numOnes`, `vtc0_to_vnc1`: `VTC⁰ ⊆ VNC¹`).

## Honest Scope and Modeling Notes

- **Non-Uniform Circuit Families:** `NCOracleCircuit`, `NC1Reduces`, `InNCk`, `InNC`, `InL`,
  `InNL`, `InDET`, and `InPPoly` are formalized as non-uniform families of bounded fan-in Boolean
  circuits and polynomial-size branching programs / configuration graphs. Machine-level
  `DLOGTIME`-uniformity (Ruzzo, *JCSS* 1981; Barrington–Immerman–Straubing, *JCSS* 1990) is not
  imposed on the family index `n ↦ C n`.
- **Exact Bit-Width Specifications:** Integer determinant and linear-algebra problems (`INT_DET`,
  `ITMATPROD`, `MATPOW`, `ADJUGATE`, `MATINV`, `CHARPOLY`) operate on `n × n` matrices of `n`-bit
  two's-complement signed integers, with exact output widths `detOutBits n = 2 * n^2 + 2` and
  `charpolyOutBits n = 2 * n^2 + n + 4` proved sufficient to avoid overflow (`int_det_fits_detOutBits`,
  `itMatProd_fits_detOutBits`, `charpoly_coeff_fits_outBits`). Rational matrix inversion `MATINV` is
  represented by the exact pair `(adj(A), det(A))`.
- **Decision vs. Function Classes:** `InL`, `InNL`, and `cvpProblem` are single-output decision
  classes (`∀ n, f.outLen n = 1`), whereas `InNC1`, `InDET`, `InNC2`, `InNC`, and `InPPoly`
  accommodate arbitrary multi-output Boolean functions (`BoolProblem`). Accordingly, `NC¹ ⊆ L` and
  `P/poly ≤_{NC¹} CVP` carry the explicit hypothesis `∀ n, f.outLen n = 1`, while
  `NC¹ ⊆ DET ⊆ NC² ⊆ NC ⊆ P/poly` holds for all multi-output problems.
- **Open Complexity-Theoretic Separations:** Only `AC⁰ ⊊ NC¹` is unconditionally separated here
  (via `PARITY`). Whether any of the inclusions `NC¹ ⊆ L ⊆ NL ⊆ DET ⊆ NC² ⊆ NC ⊆ P/poly` is strict
  (in particular `DET ⊊ NC²` and `NC ≠ P`) remains a central open problem in complexity theory.
-/

namespace PNP.ParallelTaxonomyDETCook85Atlas

open PNP.Cook85NC1Reducibility
open PNP.Cook85DETEquivalenceWeb
open PNP.Cook85DETInNC2AndTaxonomy
open PNP.BerkowitzNC2Determinant
open PNP.IdealProofSystem
open PNP.MultilinearCircuitVsFormulaAtlas
open PNP.FregeTreeAndDepth
open PNP.GeneralFregeRobustness
open PNP.BasisFormulaBalancing
open PNP.AC0ParityLowerBound
open PNP.BenOrCleveThreeRegister
open PNP.BenOrCleveFormulaToSL3Compiler
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

/-! ## Section 1: `AC⁰ ⊊ NC¹` Separation Bridge via `PARITY` (`PNP.AC0ParityLowerBound`) -/

/-- Exact `n`-bit Boolean parity problem matching `PNP.AC0ParityLowerBound.parityVec`. -/
def parityProblem : BoolProblem where
  inLen := id
  outLen := fun _ => 1
  eval := fun _ x _ => parityVec x

private def emitXorLayer {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN) :
    List (WireRef inN) → NCBuilder g inN × List (WireRef inN)
  | [] => (b, [])
  | [w] => (b, [w])
  | w₁ :: w₂ :: rest =>
      let (b1, o) := b.emitXor w₁ w₂
      let (b2, tl) := emitXorLayer b1 rest
      (b2, o :: tl)

private theorem emitXorLayer_spec {g : BoolProblem} {inN D : Nat} :
    ∀ (ws : List (WireRef inN)) (b : NCBuilder g inN),
      (∀ w ∈ ws, b.WireOk D w) →
      let res := emitXorLayer b ws
      BuildBounds b res.1 (4 * ws.length) (D + 3) ∧
      res.2.length ≤ (ws.length + 1) / 2 ∧
      (∀ w ∈ res.2, res.1.WireOk (D + 3) w) ∧
      ∀ x, parityWord (res.2.map (res.1.evalWire x)) = parityWord (ws.map (b.evalWire x))
  | [], b, _ => by
      dsimp only [emitXorLayer]
      exact ⟨BuildBounds.refl b _ (D + 3), (by simp), (fun _ h => nomatch h), fun _ => rfl⟩
  | [w], b, hok => by
      dsimp only [emitXorLayer]
      refine ⟨BuildBounds.refl b _ (D + 3), by simp, fun u hu => ?_, fun _ => rfl⟩
      rcases List.mem_singleton.mp hu with rfl
      exact (hok _ List.mem_cons_self).mono (NCBuilder.IsPrefix.refl b) (by omega)
  | w₁ :: w₂ :: rest, b, hok => by
      dsimp only [emitXorLayer]
      have h1 := b.emitXor_spec (hok w₁ List.mem_cons_self)
        (hok w₂ (List.mem_cons_of_mem _ List.mem_cons_self))
      set b1 := (b.emitXor w₁ w₂).1; set o := (b.emitXor w₁ w₂).2
      have h2 := emitXorLayer_spec rest b1 (fun u hu =>
        (hok u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))).mono h1.1.pref (le_refl D))
      set b2 := (emitXorLayer b1 rest).1; set tl := (emitXorLayer b1 rest).2
      have htot : BuildBounds b b2 (4 * (w₁ :: w₂ :: rest).length) (D + 3) :=
        (h1.1.trans h2.1).mono (by simp only [List.length_cons]; omega) (by omega)
      refine ⟨htot, ?_, fun u hu => ?_, fun x => ?_⟩
      · have htl := h2.2.1; change (o :: tl).length ≤ _
        simp only [List.length_cons] at *; dsimp only [tl]; omega
      · rcases List.mem_cons.mp hu with rfl | htl
        · exact h1.2.1.mono h2.1.pref (le_refl _)
        · exact h2.2.2.1 u htl
      · simp only [List.map_cons, parityWord_cons]
        rw [NCBuilder.evalWire_of_isPrefix h2.1.pref x h1.2.1.1, h1.2.2 x, h2.2.2.2 x]
        have hrest : rest.map (b1.evalWire x) = rest.map (b.evalWire x) :=
          List.map_congr_left fun u hu => NCBuilder.evalWire_of_isPrefix h1.1.pref x
            (hok u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))).1
        rw [hrest, Bool.xor_assoc]

private def emitXorLoop {g : BoolProblem} {inN : Nat} :
    Nat → NCBuilder g inN → List (WireRef inN) → NCBuilder g inN × List (WireRef inN)
  | 0, b, ws => (b, ws)
  | fuel + 1, b, ws =>
      let (b1, ws1) := emitXorLayer b ws
      emitXorLoop fuel b1 ws1

private theorem emitXorLoop_spec {g : BoolProblem} {inN : Nat} :
    ∀ (fuel D : Nat) (b : NCBuilder g inN) (ws : List (WireRef inN)),
      (∀ w ∈ ws, b.WireOk D w) →
      let res := emitXorLoop fuel b ws
      BuildBounds b res.1 (4 * fuel * ws.length) (D + 3 * fuel) ∧
      (ws.length ≤ 2 ^ fuel → res.2.length ≤ 1) ∧
      (∀ w ∈ res.2, res.1.WireOk (D + 3 * fuel) w) ∧
      ∀ x, parityWord (res.2.map (res.1.evalWire x)) = parityWord (ws.map (b.evalWire x))
  | 0, D, b, ws, hok => by
      dsimp only [emitXorLoop]
      exact ⟨BuildBounds.refl b _ _, fun h => by simpa using h, by simpa using hok, fun _ => rfl⟩
  | fuel + 1, D, b, ws, hok => by
      dsimp only [emitXorLoop]
      have h1 := emitXorLayer_spec (D := D) ws b hok
      set b1 := (emitXorLayer b ws).1; set ws1 := (emitXorLayer b ws).2
      have h2 := emitXorLoop_spec fuel (D + 3) b1 ws1 h1.2.2.1
      have hlenLe : ws1.length ≤ ws.length := by have h1l := h1.2.1; dsimp only [ws1]; omega
      have hSzLe : 4 * ws.length + 4 * fuel * ws1.length ≤ 4 * (fuel + 1) * ws.length := by
        have hA : 4 * fuel * ws1.length ≤ 4 * fuel * ws.length := Nat.mul_le_mul_left _ hlenLe
        have hr : 4 * (fuel + 1) * ws.length = 4 * ws.length + 4 * fuel * ws.length := by ring
        omega
      have htot : BuildBounds b (emitXorLoop fuel b1 ws1).1
          (4 * (fuel + 1) * ws.length) (D + 3 * (fuel + 1)) :=
        (h1.1.trans h2.1).mono hSzLe (by omega)
      refine ⟨htot, fun hpow => ?_, fun u hu => ?_, fun x => ?_⟩
      · apply h2.2.1
        have hpow2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; ring
        have h1l := h1.2.1; dsimp only [ws1]; omega
      · exact (h2.2.2.1 u hu).mono (NCBuilder.IsPrefix.refl _) (by omega)
      · rw [h2.2.2.2 x, h1.2.2.2 x]

/-- **`PARITY ∈ NC¹` (`parityProblem_inNC1`):**
Computes `n`-bit parity in `O(log n)` depth and `O(n log n)` De Morgan gates via a balanced binary
XOR tree. -/
theorem parityProblem_inNC1 : InNC1 parityProblem := by
  let mkCirc : (n : Nat) → NCOracleCircuit emptyOracle n 1 := fun n =>
    let (b0, wF) := (NCBuilder.empty emptyOracle n).emitConst false
    let ws := (List.finRange n).map WireRef.inp
    let (b1, wsOut) := emitXorLoop (Nat.log2 n + 1) b0 ws
    b1.toCircuit fun _ => match wsOut with | w :: _ => w | [] => wF
  have hspec : ∀ n, (mkCirc n).IsOracleFree ∧ (mkCirc n).size ≤ 8 * (n + 2) ^ 2 ∧
      (mkCirc n).depth ≤ 10 * oracleGateDepth n ^ 1 ∧
      ∀ x, (mkCirc n).eval x = parityProblem.eval n x := by
    intro n
    have h0 := (NCBuilder.empty emptyOracle n).emitConst_spec false 0
    set b0 := ((NCBuilder.empty emptyOracle n).emitConst false).1
    set wF := ((NCBuilder.empty emptyOracle n).emitConst false).2
    let ws : List (WireRef n) := (List.finRange n).map WireRef.inp
    have hwsLen : ws.length = n := by simp [ws]
    have h1 := emitXorLoop_spec (Nat.log2 n + 1) 0 b0 ws (fun w hw => by
      rcases List.mem_map.mp hw with ⟨i, _, rfl⟩; exact b0.wireOk_inp 0 i)
    have htot := h0.1.trans h1.1
    refine ⟨htot.free (fun _ h => nomatch h), ?_, ?_, fun x => funext fun _ => ?_⟩
    · have hs : (mkCirc n).size ≤ 1 + 4 * (Nat.log2 n + 1) * n := by
        have hs0 := htot.size_le; rw [hwsLen] at hs0
        simpa [mkCirc, b0, ws, NCOracleCircuit.size, NCBuilder.toCircuit, NCBuilder.size,
          NCBuilder.empty, gatesSize] using hs0
      have hlog : Nat.log2 n ≤ n := Nat.log2_le_self n
      have hmul : (Nat.log2 n + 1) * n ≤ (n + 1) * n := Nat.mul_le_mul_right n (by omega)
      have hsq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
      nlinarith
    · have hd : (mkCirc n).depth ≤ 3 * (Nat.log2 n + 1) := by
        have hd0 := htot.depth_le
        simpa [mkCirc, b0, ws, NCOracleCircuit.depth, NCBuilder.toCircuit, NCBuilder.depth,
          NCBuilder.empty, gateDepths, listMax] using hd0
      have hlog : Nat.log2 n ≤ oracleGateDepth n :=
        le_trans (Cook85NC1Reducibility.nat_log2_mono (Nat.le_succ n)) (Nat.le_succ _)
      have hpos := oracleGateDepth_pos n
      rw [Nat.pow_one]; omega
    · have hlen1 : (emitXorLoop (Nat.log2 n + 1) b0 ws).2.length ≤ 1 :=
        h1.2.1 (by rw [hwsLen]; exact Nat.le_of_lt (lt_two_pow_log2_succ n))
      have hmapX : ws.map (b0.evalWire x) = List.ofFn x := by
        apply List.ext_getElem (by simp [ws]) fun i hi _ => by simp [ws, NCBuilder.evalWire, evalWire]
      have hpar := h1.2.2.2 x; rw [hmapX] at hpar
      dsimp only [mkCirc, parityProblem, parityVec, NCOracleCircuit.eval, NCBuilder.toCircuit]
      change (emitXorLoop (Nat.log2 n + 1) b0 ws).1.evalWire x
        (match (emitXorLoop (Nat.log2 n + 1) b0 ws).2 with | w :: _ => w | [] => wF) = _
      rcases hOut : (emitXorLoop (Nat.log2 n + 1) b0 ws).2 with _ | ⟨w, tl⟩
      · rw [hOut] at hpar; simp only [List.map_nil, parityWord_nil] at hpar
        rw [← hpar]; exact (NCBuilder.evalWire_of_isPrefix h1.1.pref x h0.2.1.1).trans (h0.2.2 x)
      · have htlNil : tl = [] := by rw [hOut] at hlen1; cases tl with | nil => rfl | cons _ _ => simp at hlen1
        subst htlNil; rw [hOut] at hpar
        simpa [parityWord_cons] using hpar
  exact ⟨mkCirc, 8, 2, 10, fun n => (hspec n).1, fun n => (hspec n).2.1,
    fun n => (hspec n).2.2.1, fun n x => (hspec n).2.2.2 x⟩

/-- **Unconditional `AC⁰ ⊊ NC¹` Separation Bridge (`ac0_strictly_below_nc1_via_parity`):**
Pairs `parityProblem ∈ NC¹ ⊆ L ⊆ NL ⊆ DET ⊆ NC²` (matching `parityWord` on every `n`-bit word)
with the unconditional `PARITY ∉ AC⁰` lower bound `PNP.AC0ParityLowerBound.parity_not_in_AC0`. -/
theorem ac0_strictly_below_nc1_via_parity :
    InNC1 parityProblem ∧ InL parityProblem ∧ InNL parityProblem ∧ InDET parityProblem ∧
    InNC2 parityProblem ∧
    (∀ (n : Nat) (w : AC0ParityLowerBound.Word), w.length = n →
      parityProblem.eval n (ConstructiveKarpLipton.wordAssignment (m := n) w) ⟨0, Nat.zero_lt_one⟩ =
        parityWord w) ∧
    (∀ (d A k : Nat) (C : Nat → AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) → (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (C n).eval x = parityWord x)) := by
  have hnc1 := parityProblem_inNC1
  have hl := inNC1_subset_inL (fun _ => rfl) hnc1
  have hnl := inL_subset_inNL hl
  have hdet := nl_subset_det hnl
  have hnc2 := cook85_det_in_nc2 hdet
  exact ⟨hnc1, hl, hnl, hdet, hnc2,
    fun _ _ hw => parityVec_wordAssignment hw,
    fun d A k C hwf hvc hdep hsz => parity_not_in_AC0 d A k C hwf hvc hdep hsz⟩

/-! ## Section 2: Formula Balancing (`PNP.BasisFormulaBalancing`) & `SL_3(𝔽₂)` Programs -/

/-- Compile any binary propositional formula `BForm` into an oracle-free `NCBuilder`. -/
def emitBForm {inN : Nat} (b : NCBuilder emptyOracle inN) :
    BForm → NCBuilder emptyOracle inN × WireRef inN
  | .var k => if hk : k < inN then (b, .inp ⟨k, hk⟩) else b.emitConst false
  | .bot => b.emitConst false
  | .top => b.emitConst true
  | .neg φ =>
      let (b1, w) := emitBForm b φ
      b1.emitNot w
  | .and φ ψ =>
      let (b1, w₁) := emitBForm b φ
      let (b2, w₂) := emitBForm b1 ψ
      b2.emitAnd w₁ w₂
  | .or φ ψ =>
      let (b1, w₁) := emitBForm b φ
      let (b2, w₂) := emitBForm b1 ψ
      b2.emitOr w₁ w₂
  | .imp φ ψ =>
      let (b1, w₁) := emitBForm b φ
      let (b2, w₂) := emitBForm b1 ψ
      let (b3, nw₁) := b2.emitNot w₁
      b3.emitOr nw₁ w₂

/-- Specification of `emitBForm`: size `≤ 2 * φ.bSize`, depth `≤ 2 * φ.bDepth`, exact evaluation. -/
theorem emitBForm_spec {inN : Nat} :
    ∀ (φ : BForm) (b : NCBuilder emptyOracle inN),
      let res := emitBForm b φ
      BuildBounds b res.1 (2 * φ.bSize) (2 * φ.bDepth) ∧
      res.1.WireOk (2 * φ.bDepth) res.2 ∧
      ∀ x, res.1.evalWire x res.2 =
        φ.bEval (fun k => if hk : k < inN then x ⟨k, hk⟩ else false)
  | .var k, b => by
      dsimp only [emitBForm, BForm.bSize, BForm.bDepth, BForm.bEval]
      by_cases hk : k < inN
      · simp only [hk, ↓reduceDIte]
        exact ⟨BuildBounds.refl b 2 0, b.wireOk_inp 0 _, fun _ => rfl⟩
      · simp only [hk, ↓reduceDIte]
        have h0 := b.emitConst_spec false 0
        exact ⟨h0.1.mono (by omega) (le_refl 0), h0.2.1, h0.2.2⟩
  | .bot, b => by
      dsimp only [emitBForm, BForm.bSize, BForm.bDepth, BForm.bEval]
      have h0 := b.emitConst_spec false 0
      exact ⟨h0.1.mono (by omega) (le_refl 0), h0.2.1, h0.2.2⟩
  | .top, b => by
      dsimp only [emitBForm, BForm.bSize, BForm.bDepth, BForm.bEval]
      have h0 := b.emitConst_spec true 0
      exact ⟨h0.1.mono (by omega) (le_refl 0), h0.2.1, h0.2.2⟩
  | .neg φ, b => by
      dsimp only [emitBForm, BForm.bSize, BForm.bDepth, BForm.bEval]
      have h1 := emitBForm_spec φ b
      have h2 := (emitBForm b φ).1.emitNot_spec h1.2.1
      refine ⟨(h1.1.trans h2.1).mono (by omega) (by omega),
        h2.2.1.mono (NCBuilder.IsPrefix.refl _) (by omega), fun x => ?_⟩
      rw [h2.2.2 x, h1.2.2 x]
  | .and φ ψ, b => by
      dsimp only [emitBForm, BForm.bSize, BForm.bDepth, BForm.bEval]
      have h1 := emitBForm_spec φ b
      set b1 := (emitBForm b φ).1; set w₁ := (emitBForm b φ).2
      have h2 := emitBForm_spec ψ b1
      set b2 := (emitBForm b1 ψ).1; set w₂ := (emitBForm b1 ψ).2
      set D := max (2 * φ.bDepth) (2 * ψ.bDepth)
      have h3 := b2.emitAnd_spec (D := D) (h1.2.1.mono h2.1.pref (le_max_left _ _))
        (h2.2.1.mono (NCBuilder.IsPrefix.refl _) (le_max_right _ _))
      refine ⟨((h1.1.trans h2.1).trans h3.1).mono (by omega) (by dsimp only [D]; omega),
        h3.2.1.mono (NCBuilder.IsPrefix.refl _) (by dsimp only [D]; omega), fun x => ?_⟩
      rw [h3.2.2 x, NCBuilder.evalWire_of_isPrefix h2.1.pref x h1.2.1.1, h1.2.2 x, h2.2.2 x]
  | .or φ ψ, b => by
      dsimp only [emitBForm, BForm.bSize, BForm.bDepth, BForm.bEval]
      have h1 := emitBForm_spec φ b
      set b1 := (emitBForm b φ).1; set w₁ := (emitBForm b φ).2
      have h2 := emitBForm_spec ψ b1
      set b2 := (emitBForm b1 ψ).1; set w₂ := (emitBForm b1 ψ).2
      set D := max (2 * φ.bDepth) (2 * ψ.bDepth)
      have h3 := b2.emitOr_spec (D := D) (h1.2.1.mono h2.1.pref (le_max_left _ _))
        (h2.2.1.mono (NCBuilder.IsPrefix.refl _) (le_max_right _ _))
      refine ⟨((h1.1.trans h2.1).trans h3.1).mono (by omega) (by dsimp only [D]; omega),
        h3.2.1.mono (NCBuilder.IsPrefix.refl _) (by dsimp only [D]; omega), fun x => ?_⟩
      rw [h3.2.2 x, NCBuilder.evalWire_of_isPrefix h2.1.pref x h1.2.1.1, h1.2.2 x, h2.2.2 x]
  | .imp φ ψ, b => by
      dsimp only [emitBForm, BForm.bSize, BForm.bDepth, BForm.bEval]
      have h1 := emitBForm_spec φ b
      set b1 := (emitBForm b φ).1; set w₁ := (emitBForm b φ).2
      have h2 := emitBForm_spec ψ b1
      set b2 := (emitBForm b1 ψ).1; set w₂ := (emitBForm b1 ψ).2
      set D := max (2 * φ.bDepth) (2 * ψ.bDepth)
      have h3 := b2.emitNot_spec (D := D) (h1.2.1.mono h2.1.pref (le_max_left _ _))
      set b3 := (b2.emitNot w₁).1; set nw₁ := (b2.emitNot w₁).2
      have h4 := b3.emitOr_spec (D := D + 1) h3.2.1
        (h2.2.1.mono h3.1.pref (le_trans (le_max_right _ _) (Nat.le_succ D)))
      refine ⟨(((h1.1.trans h2.1).trans h3.1).trans h4.1).mono (by omega) (by dsimp only [D]; omega),
        h4.2.1.mono (NCBuilder.IsPrefix.refl _) (by dsimp only [D]; omega), fun x => ?_⟩
      rw [h4.2.2 x, h3.2.2 x, NCBuilder.evalWire_of_isPrefix h2.1.pref x h1.2.1.1,
        NCBuilder.evalWire_of_isPrefix h3.1.pref x h2.2.1.1, h1.2.2 x, h2.2.2 x]

/-- **Spira / Basis-Formula Balancing Bridge into `NC¹` (`balanced_basisFormula_inNC1`):**
Every single-output Boolean problem computed by a polynomial-size family of formulas over any finite
connective signature `B : ConnectiveSig` balances via `dyadicToBForm` into `NC¹` (and hence into
`L ⊆ NL ⊆ DET ⊆ NC²`). -/
theorem balanced_basisFormula_inNC1 {B : ConnectiveSig} {f : BoolProblem}
    (hout : ∀ n, f.outLen n = 1) (φ : Nat → BasisForm B) (c d : Nat)
    (hsz : ∀ n, (φ n).formSize ≤ c * (f.inLen n + 2) ^ d)
    (hev : ∀ n x j, f.eval n x j =
      (φ n).eval (fun k => if hk : k < f.inLen n then x ⟨k, hk⟩ else false)) :
    InNC1 f ∧ InL f ∧ InDET f := by
  let ψ : Nat → BForm := fun n => dyadicToBForm (φ n)
  let mkCirc : (n : Nat) → NCOracleCircuit emptyOracle (f.inLen n) (f.outLen n) := fun n =>
    let res := emitBForm (NCBuilder.empty emptyOracle (f.inLen n)) (ψ n)
    res.1.toCircuit fun _ => res.2
  let E := 8 + 2 * B.maxArity
  obtain ⟨B_log, _, hBlog⟩ := oracleGateDepth_poly_le c d
  have hnc1 : InNC1 f := by
    refine ⟨mkCirc, 80 * 3 ^ B.maxArity * c ^ E, d * E,
      2 * (12 + 3 * B.maxArity) * B_log, fun n => ?_, fun n => ?_, fun n => ?_, fun n x => ?_⟩
    · exact (emitBForm_spec (ψ n) (NCBuilder.empty emptyOracle (f.inLen n))).1.free
        (fun _ h => nomatch h)
    · have hb := (dyadicToBForm_bounds (φ n)).2
      have he := (emitBForm_spec (ψ n) (NCBuilder.empty emptyOracle (f.inLen n))).1.size_le
      have hszC : (mkCirc n).size ≤ 2 * (ψ n).bSize := by
        simpa [mkCirc, NCOracleCircuit.size, NCBuilder.toCircuit, NCBuilder.size,
          NCBuilder.empty, gatesSize] using he
      have hpow : (φ n).formSize ^ E ≤ c ^ E * (f.inLen n + 2) ^ (d * E) := by
        calc (φ n).formSize ^ E
            ≤ (c * (f.inLen n + 2) ^ d) ^ E := Nat.pow_le_pow_left (hsz n) E
          _ = c ^ E * ((f.inLen n + 2) ^ d) ^ E := Nat.mul_pow c _ E
          _ = c ^ E * (f.inLen n + 2) ^ (d * E) := by rw [← Nat.pow_mul]
      calc (mkCirc n).size ≤ 2 * (ψ n).bSize := hszC
        _ ≤ 2 * (40 * 3 ^ B.maxArity * (φ n).formSize ^ E) := Nat.mul_le_mul_left 2 hb
        _ ≤ 2 * (40 * 3 ^ B.maxArity * (c ^ E * (f.inLen n + 2) ^ (d * E))) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hpow)
        _ = 80 * 3 ^ B.maxArity * c ^ E * (f.inLen n + 2) ^ (d * E) := by ring
    · have hb := (dyadicToBForm_bounds (φ n)).1
      have he := (emitBForm_spec (ψ n) (NCBuilder.empty emptyOracle (f.inLen n))).1.depth_le
      have hdpC : (mkCirc n).depth ≤ 2 * (ψ n).bDepth := by
        simpa [mkCirc, NCOracleCircuit.depth, NCBuilder.toCircuit, NCBuilder.depth,
          NCBuilder.empty, gateDepths, listMax] using he
      have hlog : Nat.log2 (φ n).formSize ≤ B_log * oracleGateDepth (f.inLen n) := by
        have h1 : Nat.log2 (φ n).formSize ≤ oracleGateDepth (c * (f.inLen n + 2) ^ d) :=
          le_trans (Cook85NC1Reducibility.nat_log2_mono (le_trans (hsz n) (Nat.le_succ _))) (Nat.le_succ _)
        exact le_trans h1 (hBlog (f.inLen n))
      rw [Nat.pow_one]
      calc (mkCirc n).depth ≤ 2 * (ψ n).bDepth := hdpC
        _ ≤ 2 * ((12 + 3 * B.maxArity) * Nat.log2 (φ n).formSize) := Nat.mul_le_mul_left 2 hb
        _ ≤ 2 * ((12 + 3 * B.maxArity) * (B_log * oracleGateDepth (f.inLen n))) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hlog)
        _ = 2 * (12 + 3 * B.maxArity) * B_log * oracleGateDepth (f.inLen n) := by ring
    · funext j
      rw [hev n x j, ← bEval_dyadicToBForm _ (φ n)]
      exact (emitBForm_spec (ψ n) (NCBuilder.empty emptyOracle (f.inLen n))).2.2 x
  have hl := inNC1_subset_inL hout hnc1
  exact ⟨hnc1, hl, inNC1_subset_inDET hnc1⟩

/-- **Ben-Or–Cleve `SL_3(𝔽₂)` vs. Cook `ITMATPROD` Bridge (`cook85_nc1_vs_det_matrix_product_bridge`):**
Contrasts constant-dimension (`3 × 3`) iterated matrix products over `SL_3(𝔽₂)` (which compute
every `O(log n)`-depth Boolean formula in polynomial length via `boolean_formula_to_sl3_f2_group_program`)
with unbounded-dimension (`n × n`) integer iterated matrix products (`itMatProd_nc1Equiv_intDet`,
complete for Cook's `DET`). -/
theorem cook85_nc1_vs_det_matrix_product_bridge :
    (∀ φ : BForm,
      ∃ (P : ThreeRegSLP (ZMod 2) ℕ) (σ : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)),
        σ ≠ 1 ∧ P.length ≤ 16 ^ φ.bDepth ∧
        ∀ ρ : ℕ → Bool, slpSL P (fun n => bitOf (ρ n)) = if φ.bEval ρ then σ else 1) ∧
    NC1Equiv itMatProdProblem intDetProblem :=
  ⟨boolean_formula_to_sl3_f2_group_program, itMatProd_nc1Equiv_intDet⟩

/-! ## Section 3: Samuelson–Berkowitz Universal Ring & `𝔽₂` Bridge (`PNP.BerkowitzNC2DeterminantCore`) -/

/-- **Samuelson–Berkowitz Unified Determinant Bridge (`cook85_berkowitz_det_bridge`):**
Unifies Cook's Boolean integer `DET ⊆ NC²` theorem (`intDetProblem_inNC2`, `cook85_det_in_nc2`)
with the universal commutative-ring Toeplitz factorization (`berkowitz_charpoly_eq_prod_toeplitz`),
the polynomial adjugate identity (`berkowitz_adjugate_eq_poly`), Valiant's algebraic
`DET ∈ VNC² ⊆ VP` (`det_in_log2_depth_vp`), and Boolean `DET_{𝔽₂} ∈ NC²` (`detF2_in_NC2`). -/
theorem cook85_berkowitz_det_bridge :
    InNC2 intDetProblem ∧
    (∀ f, InDET f → InNC2 f) ∧
    (∀ (R : Type) [CommRing R], InVNC2 R (detFamily R) ∧ InVP R (detFamily R)) ∧
    InBoolNC2 (fun n => n * n) detF2Bool ∧
    (∀ (R : Type) [CommRing R] {n : Nat} (A : Matrix (Fin n) (Fin n) R),
      A.adjugate = berkowitzAdjPoly A ∧
      charpolyCoeffsVec A =
        ((List.finRange n).map (berkowitzPaddedToeplitz A)).prod * berkUnitVec R n) :=
  ⟨intDetProblem_inNC2, fun _ hf => cook85_det_in_nc2 hf,
   fun R _ => det_in_log2_depth_vp R, detF2_in_NC2,
   fun _ _ _ A => ⟨(berkowitz_adjugate_eq_poly A).1, (berkowitz_charpoly_eq_prod_toeplitz A).2⟩⟩

/-! ## Section 4: Carry-Save Iterated Addition & Bounded Arithmetic (`PNP.SecondOrderBoundedArithCarrySave`) -/

/-- **Carry-Save Circuit vs. Bounded-Arithmetic Bridge (`cook85_carry_save_bounded_arith_bridge`):**
Pairs Cook's `NC¹` parallel arithmetic circuits (`ADD_2`, carry-save / Wallace-tree `ITER_ADD`,
`MULT`, `MATMUL`) with the syntactic `VTC⁰ ⊆ VNC¹` carry-save proof translation (`vtc0_to_vnc1`). -/
theorem cook85_carry_save_bounded_arith_bridge :
    InNC1 add2Problem ∧ InNC1 iterAddProblem ∧ InNC1 multProblem ∧ InNC1 matmulZModProblem ∧
    (∀ {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form},
      Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) :=
  ⟨add2Problem_inNC1, iterAddProblem_inNC1, multProblem_inNC1, matmulZModProblem_inNC1,
   fun ⟨π⟩ => ⟨vtc0_to_vnc1 π⟩⟩

/-! ## Section 5: Master Cook (1985) Parallel Taxonomy Atlas -/

/-- **Master Cook (1985) Parallel Complexity Taxonomy Atlas (`cook85_parallel_taxonomy_atlas`):**
Collects all core theorems of Cook (1985, `doi:10.1016/s0019-9958(85)80041-3`) together with the
`AC⁰ ⊊ NC¹` bottom separation and `CVP` `P/poly`-completeness boundary:
1. `≤_{NC¹}` is a preorder preserving `NC^k` (`k ≥ 1`) downward;
2. `PARITY ∈ NC¹ \ AC⁰` separates `AC⁰ ⊊ NC¹`, while `ADD_2, ITER_ADD, MULT, MATMUL ∈ NC¹`;
3. `INT_DET ≡_{NC¹} CHARPOLY ≡_{NC¹} ADJUGATE ≡_{NC¹} MATINV ≡_{NC¹} ITMATPROD`,
   `STCONN ≤_{NC¹} MATPOW ≤_{NC¹} INT_DET`, and `NL ⊆ DET`;
4. `NC¹ ⊆ L ⊆ NL ⊆ DET ⊆ NC² ⊆ NC ⊆ P/poly`, with `STCONN ∈ NC²` and `INT_DET ∈ NC²`;
5. `CVP ∈ P/poly` is `≤_{NC¹}`-complete for single-output `P/poly`, so
   `CVP ∈ NC ↔ (∀ f, single-output → f ∈ P/poly → f ∈ NC)`. -/
theorem cook85_parallel_taxonomy_atlas :
    ((∀ f, NC1Reduces f f) ∧
     (∀ f g h, NC1Reduces f g → NC1Reduces g h → NC1Reduces f h) ∧
     (∀ k, 1 ≤ k → ∀ f g, NC1Reduces f g → InNCk k g → InNCk k f)) ∧
    (InNC1 parityProblem ∧ InNC1 add2Problem ∧ InNC1 iterAddProblem ∧
     InNC1 multProblem ∧ InNC1 matmulZModProblem) ∧
    (NC1Equiv charpolyProblem intDetProblem ∧ NC1Equiv adjugateProblem intDetProblem ∧
     NC1Equiv matInvProblem intDetProblem ∧ NC1Equiv itMatProdProblem intDetProblem ∧
     NC1Reduces matPowProblem intDetProblem ∧ NC1Reduces stconnProblem matPowProblem) ∧
    ((∀ f, (∀ n, f.outLen n = 1) → InNC1 f → InL f) ∧
     (∀ f, InL f → InNL f) ∧ (∀ f, InNL f → InDET f) ∧
     (∀ f, InDET f → InNC2 f) ∧ (∀ f, InNC2 f → InNC f) ∧ (∀ f, InNC f → InPPoly f)) ∧
    (InPPoly cvpProblem ∧
     (InNC cvpProblem ↔ ∀ f, (∀ n, f.outLen n = 1) → InPPoly f → InNC f)) :=
  ⟨⟨nc1Reduces_refl, fun _ _ _ h1 h2 => nc1Reduces_trans h1 h2,
    fun _ hk _ _ hfg hg => nc1Reduces_preserves_NCk hk hfg hg⟩,
   ⟨parityProblem_inNC1, add2Problem_inNC1, iterAddProblem_inNC1,
    multProblem_inNC1, matmulZModProblem_inNC1⟩,
   ⟨charpoly_nc1Equiv_intDet, adjugate_nc1Equiv_intDet, matInv_nc1Equiv_intDet,
    itMatProd_nc1Equiv_intDet, matpow_nc1Reduces_intDet, stconn_nc1Reduces_matpow⟩,
   ⟨fun _ hout hf => inNC1_subset_inL hout hf, fun _ hf => inL_subset_inNL hf,
    fun _ hf => nl_subset_det hf, fun _ hf => cook85_det_in_nc2 hf,
    fun _ hf => inNC2_subset_inNC hf, fun _ hf => inNC_subset_inPPoly hf⟩,
   ⟨cvpProblem_inPPoly, cvp_in_nc_iff_ppoly_eq_nc⟩⟩

end PNP.ParallelTaxonomyDETCook85Atlas
