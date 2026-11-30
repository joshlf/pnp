import PNP.PV1ToExtendedFregeCore

/-!
# `PV₁` Circuit Compiler, `EF0` Combinators, and `HasGates` Projections

Builds the uniform polynomial-size bit-blasting compiler from Cobham's bounded arithmetic `PV₁`
(`PNP.PV1BoundedArithmetic`) into Extended Frege (`EF`) circuits, develops the `EF0` propositional
calculus needed to reason about compiled bit-vectors, and proves `HasGates` structural projections
for all `PV₁` function and quantifier-free formula circuits.

## Contents

1. **Uniform Polynomial-Size `PV₁` Function, Term, and Formula Compiler:**
   Compiles every pure `f : PV1Func false k` (`zero`, `proj`, `s0`, `s1`, `half`, `smash`,
   `cond`, `eqB`, `leB`, `comp`, `lrn`) into `pv1FuncCircuit f w : MultiCircuit (k * w) ((lenPoly f).eval w)`
   bounded by `pv1FuncSizePoly f`, lifts via `PV1Term.toFunc` to `pv1BitCircuit` / `pv1TermCircuit`,
   compiles quantifier-free formulas into `qfCircuit`, and proves exact semantic agreement under
   `compileMultiCircuitToExt` and `extendAssign` (`evalPV1Circuit_eq_natBits`).
2. **`EF0` Propositional Calculus & `HasGates` Circuit Projections:**
   - **Section 2A**: Constructive `EF0` rules for connectives (`top`, `notBot`, `notNotI`/`E`,
     `contra`, `andIntro`/`ElimL`/`ElimR`, `orIntroL`/`R`/`Elim`, `byCases`, `impTrans`/`Contra`,
     `iffIntro`/`TopI`/`TopE`/`BotI`/`BotE`, `impAnd`/`impPost`/`imp2And`, constant simplification
     equivalences, and `muxTrue`/`muxFalse`/`muxCongr`).
   - **Section 2B**: `HasGates` output and subcircuit projections (`PV1FuncEFSpec`,
     `pv1FuncCircuit_hasGates`, `QFHasGates`, `qfCircuit_hasGates`) for all `pv1FuncCircuit` and
     `qfCircuit` circuits.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.PV1ToExtendedFregeAxioms

open PNP.PV1BoundedArithmetic
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing
open PNP.PV1ToExtendedFregeCore

/-! ## Section 1: Uniform Polynomial-Size `PV₁` Function, Term, and Formula Compiler -/

/-- Cast the output count of a `MultiCircuit` across a `Nat` equality without changing gates. -/
def castMultiOut {N K₁ K₂ : Nat} (h : K₁ = K₂) (C : MultiCircuit N K₁) : MultiCircuit N K₂ where
  gates := C.gates
  outputs := C.outputs
  outputs_len := C.outputs_len.trans h

/-- `castMultiOut` preserves well-formedness, gate list, and evaluation. -/
theorem castMultiOut_spec {N K₁ K₂ : Nat} (h : K₁ = K₂) (C : MultiCircuit N K₁) :
    (castMultiOut h C).gates = C.gates ∧
    ((castMultiOut h C).WellFormed ↔ C.WellFormed) ∧
    ∀ (a : Assignment N) (i : Fin K₂),
      (castMultiOut h C).evalAssign a i = C.evalAssign a (i.cast h.symm) := by
  subst h; exact ⟨rfl, Iff.rfl, fun _ _ => rfl⟩

/-- Output wire lookup commutes with `castMultiOut`. -/
theorem castMultiOut_get_output {N K₁ K₂ : Nat} (h : K₁ = K₂) (C : MultiCircuit N K₁)
    (i : Fin K₂) :
    (castMultiOut h C).outputs.get (i.cast (castMultiOut h C).outputs_len.symm) =
      C.outputs.get ((i.cast h.symm).cast C.outputs_len.symm) := by
  subst h; rfl

/-- Explicit polynomial upper bound on the gate count of `pv1FuncCircuit f w`. -/
def pv1FuncSizePoly : ∀ {k : Nat}, PV1Func false k → PolyBound
  | _, .zero _ => PolyBound.const 0
  | _, .proj _ => PolyBound.const 0
  | _, .s0 => PolyBound.const 0
  | _, .s1 => PolyBound.const 0
  | _, .half => PolyBound.const 0
  | _, .smash => ⟨10, 2, by omega⟩
  | _, .cond => ⟨12, 1, by omega⟩
  | _, .eqB => ⟨10, 1, by omega⟩
  | _, .leB => ⟨12, 1, by omega⟩
  | k, .comp (m := m) g hs =>
      let wMid := maxPolyFin (fun j => lenPoly (hs j))
      let subH := sumPolyFin (fun j => ((PolyBound.const k).mul PolyBound.id).add (pv1FuncSizePoly (hs j)))
      let subG := ((PolyBound.const m).mul wMid).add ((pv1FuncSizePoly g).comp wMid)
      subH.add subG
  | _, .lrn (k := k) base step0 step1 bound =>
      let wOut := (lenPoly base).max (lenPoly bound)
      let wSt := PolyBound.id.max wOut
      let wRaw := ((lenPoly step0).comp wSt).max ((lenPoly step1).comp wSt)
      let pBase := ((PolyBound.const k).mul PolyBound.id).add (pv1FuncSizePoly base)
      let pNz : PolyBound := ⟨4, 1, by omega⟩
      let pSt0 := ((PolyBound.const (k + 2)).mul wSt).add ((pv1FuncSizePoly step0).comp wSt)
      let pSt1 := ((PolyBound.const (k + 2)).mul wSt).add ((pv1FuncSizePoly step1).comp wSt)
      let pBnd := ((PolyBound.const (k + 1)).mul PolyBound.id).add ((pv1FuncSizePoly bound).comp PolyBound.id)
      let pAux := (PolyBound.const 38).mul (wRaw.max wOut)
      let pStage := (((pNz.add pSt0).add pSt1).add pBnd).add pAux
      pBase.add (PolyBound.id.mul pStage)
  | _, .oracleF hb => by cases hb
  | _, .oracleG hb => by cases hb

/-- Helper: extract argument `i : Fin k` of a `(k * w)`-input formula assignment `inF`. -/
def argVecF {k w M : Nat} (inF : Fin (k * w) → FregeFormula M) (i : Fin k) :
    Fin w → FregeFormula M :=
  fun j => inF ⟨i.val * w + j.val, by
    have hi : i.val + 1 ≤ k := i.isLt
    have hmul : i.val * w + w ≤ k * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hi
    omega⟩

private def condMxIn {w : Nat} {b : CircuitBuilder (3 * w)}
    (hp : ∃ suf, b.gates = (CircuitBuilder.empty (3 * w)).gates ++ suf)
    (cBit : SemWire b) : Fin (1 + w + w) → SemWire b := fun idx =>
  if h0 : idx.val = 0 then cBit
  else if h1 : idx.val < 1 + w then
    (argSemWire (k := 3) (CircuitBuilder.empty (3 * w)) ⟨1, by omega⟩ ⟨idx.val - 1, by omega⟩).lift hp
  else
    (argSemWire (k := 3) (CircuitBuilder.empty (3 * w)) ⟨2, by omega⟩
      ⟨idx.val - (1 + w), by omega⟩).lift hp

private structure CondCore (w : Nat) where
  sNz : CSub (CircuitBuilder.empty (3 * w))
    (fun j => argSemWire (k := 3) (CircuitBuilder.empty (3 * w)) ⟨0, by omega⟩ j) (nzCircuit w).1
  sMx : CSub sNz.builder (condMxIn sNz.pref (sNz.outs ⟨0, Nat.one_pos⟩)) (muxVecCircuit w).1
  mc : MultiCircuit (3 * w) (w + 1)

private def mkCondCore (w : Nat) : CondCore w :=
  let b0 := CircuitBuilder.empty (3 * w)
  let sNz := mkSub b0 (fun j => argSemWire (k := 3) b0 ⟨0, by omega⟩ j) (nzCircuit w).1 (nzCircuit w).2.1.1
  let sMx := mkSub sNz.builder (condMxIn sNz.pref (sNz.outs ⟨0, Nat.one_pos⟩))
    (muxVecCircuit w).1 (muxVecCircuit w).2.1.1
  { sNz, sMx, mc := toMultiCircuit sMx.builder (fun j => padSemWire sMx.outs j.val) }

private theorem condCore_spec (w : Nat) :
    let C := (mkCondCore w).mc
    C.WellFormed ∧ C.gates.length ≤ 12 * (w + 1) ∧
    ∀ (a : Assignment (3 * w)) (j : Fin (w + 1)),
      C.evalAssign a j =
        natBit (if decodeEnv w a ⟨0, by omega⟩ = 0 then decodeEnv w a ⟨2, by omega⟩
          else decodeEnv w a ⟨1, by omega⟩) j.val := by
  let c := mkCondCore w
  have hs := toMultiCircuit_spec c.sMx.builder (fun (j : Fin (w + 1)) => padSemWire c.sMx.outs j.val)
  refine ⟨hs.1, ?_, fun a j => ?_⟩
  · have h1 := (nzCircuit w).2.1.2.1
    have h2 := (muxVecCircuit w).2.1.2.1
    have hlen1 := c.sNz.len_eq
    have hlen2 := c.sMx.len_eq
    have hb0 : (CircuitBuilder.empty (3 * w)).gates.length = 0 := rfl
    change (toMultiCircuit c.sMx.builder (fun (j : Fin (w + 1)) => padSemWire c.sMx.outs j.val)).gates.length ≤ _
    rw [hs.2.1]
    omega
  · change (toMultiCircuit c.sMx.builder (fun (j : Fin (w + 1)) => padSemWire c.sMx.outs j.val)).evalAssign a j = _
    rw [hs.2.2 a j]
    dsimp only [padSemWire]
    by_cases hlt : j.val < w
    · simp only [hlt, ↓reduceDIte, c.sMx.sem_eq, (muxVecCircuit w).2.1.2.2]
      have h0 : (condMxIn c.sNz.pref (c.sNz.outs ⟨0, Nat.one_pos⟩) ⟨0, by omega⟩).sem a =
          decide (decodeEnv w a ⟨0, by omega⟩ ≠ 0) := by
        simp only [condMxIn, ↓reduceDIte, c.sNz.sem_eq, (nzCircuit w).2.1.2.2]
        congr 2; apply eq_of_natBit_eq; intro r
        dsimp only [decodeEnv]; rw [natBit_decodeBits, natBit_decodeBits]
        by_cases hr : r < w
        · simp only [hr, ↓reduceDIte, argSemWire, SemWire.lit, beq_true]
        · simp only [hr, ↓reduceDIte]
      have h1 : (condMxIn c.sNz.pref (c.sNz.outs ⟨0, Nat.one_pos⟩) ⟨1 + j.val, by omega⟩).sem a =
          natBit (decodeEnv w a ⟨1, by omega⟩) j.val := by
        simp only [condMxIn, show 1 + j.val ≠ 0 by omega, show 1 + j.val < 1 + w by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left, SemWire.lift]
        exact argSemWire_sem (k := 3) (CircuitBuilder.empty (3 * w)) ⟨1, by omega⟩ ⟨j.val, hlt⟩ a
      have h2 : (condMxIn c.sNz.pref (c.sNz.outs ⟨0, Nat.one_pos⟩) ⟨1 + w + j.val, by omega⟩).sem a =
          natBit (decodeEnv w a ⟨2, by omega⟩) j.val := by
        simp only [condMxIn, show 1 + w + j.val ≠ 0 by omega, show ¬(1 + w + j.val < 1 + w) by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left, SemWire.lift]
        exact argSemWire_sem (k := 3) (CircuitBuilder.empty (3 * w)) ⟨2, by omega⟩ ⟨j.val, hlt⟩ a
      rw [h0, h1, h2]
      by_cases hz : decodeEnv w a ⟨0, by omega⟩ = 0
      · simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      · simp only [hz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    · simp only [hlt, ↓reduceDIte, SemWire.const]
      symm; by_cases hz : decodeEnv w a ⟨0, by omega⟩ = 0 <;>
        (simp only [hz, ↓reduceIte]; dsimp only [decodeEnv]; rw [natBit_decodeBits]; simp only [hlt, ↓reduceDIte])

private def condCore_hasGates (w : Nat) :
    let C := (mkCondCore w).mc
    ∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (3 * w) → FregeFormula M}
      {g : Nat → FregeFormula M}, HasGates hyps C.gates inF inNeg g →
      ∀ j : Fin (w + 1),
        EF0 hyps
          (fregeIff (wireFormula inF inNeg g (C.outputs.get (j.cast C.outputs_len.symm)))
            (if h : j.val < w then
              muxF (vecDisjF (argVecF inF ⟨0, by omega⟩) w)
                (argVecF inF ⟨1, by omega⟩ ⟨j.val, h⟩)
                (argVecF inF ⟨2, by omega⟩ ⟨j.val, h⟩)
             else .falsum))
          ((w + 6) * (75 * coreC)) := by
  intro C M hyps inF inNeg g h j
  let b0 := CircuitBuilder.empty (3 * w)
  let x0 : Fin w → SemWire b0 := fun v => argSemWire (k := 3) b0 ⟨0, by omega⟩ v
  let sNz := mkSub b0 x0 (nzCircuit w).1 (nzCircuit w).2.1.1
  let mxIn := condMxIn sNz.pref (sNz.outs ⟨0, Nat.one_pos⟩)
  let sMx := mkSub sNz.builder mxIn (muxVecCircuit w).1 (muxVecCircuit w).2.1.1
  change HasGates hyps (toMultiCircuit sMx.builder (fun k => padSemWire sMx.outs k.val)).gates inF inNeg g at h
  change EF0 hyps (fregeIff (wireFormula inF inNeg g
    ((toMultiCircuit sMx.builder (fun k => padSemWire sMx.outs k.val)).outputs.get (j.cast _))) _) _
  rw [toMultiCircuit_get_output]
  dsimp only [padSemWire]
  have hcore : 100 ≤ coreC := by decide
  by_cases hlt : j.val < w
  · simp only [hlt, ↓reduceDIte]
    have ⟨hsubMx, houtMx⟩ := h.ofMkSub (muxVecCircuit w).2.1.1
    have ⟨hsubNz, houtNz⟩ := (h.ofPrefix sMx.pref).ofMkSub (nzCircuit w).2.1.1
    have hx0 : (fun v : Fin w => wireFormula inF inNeg g (x0 v).wire) = argVecF inF ⟨0, by omega⟩ := by
      funext v; simp [x0, argSemWire, SemWire.lit, wireFormula, argVecF]
    have hcEq : wireFormula inF inNeg g (mxIn ⟨0, by omega⟩).wire =
        wireFormula (fun v => wireFormula inF inNeg g (x0 v).wire)
          (fun v => g (b0.gates.length + v.val)) (fun idx => g (b0.gates.length + w + idx))
          ((nzCircuit w).1.outputs.get ⟨0, by rw [(nzCircuit w).1.outputs_len]; omega⟩) := by
      dsimp only [mxIn, condMxIn]
      simp only [↓reduceDIte]
      exact houtNz ⟨0, Nat.one_pos⟩
    have hx1 : wireFormula inF inNeg g (mxIn ⟨1 + j.val, by omega⟩).wire =
        argVecF inF ⟨1, by omega⟩ ⟨j.val, hlt⟩ := by
      simp [mxIn, condMxIn, show 1 + j.val ≠ 0 by omega, show 1 + j.val < 1 + w by omega,
        argSemWire, SemWire.lit, SemWire.lift, wireFormula, argVecF]
    have hx2 : wireFormula inF inNeg g (mxIn ⟨1 + w + j.val, by omega⟩).wire =
        argVecF inF ⟨2, by omega⟩ ⟨j.val, hlt⟩ := by
      simp [mxIn, condMxIn, show 1 + w + j.val ≠ 0 by omega, show ¬(1 + w + j.val < 1 + w) by omega,
        argSemWire, SemWire.lit, SemWire.lift, wireFormula, argVecF]
    let dNz' := ((nzCircuit w).2.2 hsubNz).retype _ (by rw [← hcEq, hx0])
    let dMx' := ((muxVecCircuit w).2.2 hsubMx ⟨j.val, hlt⟩).retype _ (by rw [← houtMx ⟨j.val, hlt⟩, hx1, hx2])
    let dCongr := EF0.iffOr
      (dNz'.iffAnd (EF0.iffRefl hyps (argVecF inF ⟨1, by omega⟩ ⟨j.val, hlt⟩)))
      (dNz'.iffNot.iffAnd (EF0.iffRefl hyps (argVecF inF ⟨2, by omega⟩ ⟨j.val, hlt⟩)))
    refine (EF0.iffTrans dMx' dCongr).le ?_
    have h1 : 2 * ((w + 1) * (25 * coreC)) = (w + 1) * (50 * coreC) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (w + 1), Nat.mul_assoc, show 2 * (25 * coreC) = 50 * coreC by omega]
    have h2 : (w + 1) * (50 * coreC) ≤ (w + 1) * (75 * coreC) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (w + 6) * (75 * coreC) = (w + 1) * (75 * coreC) + 5 * (75 * coreC) := by
      rw [show w + 6 = (w + 1) + 5 from by omega, Nat.add_mul]
    omega
  · simp only [hlt, ↓reduceDIte, SemWire.const, wireFormula]
    exact (EF0.iffRefl hyps .falsum).le
      (Nat.le_trans (by omega : coreC ≤ 6 * (75 * coreC)) (Nat.mul_le_mul_right _ (by omega)))

/-- Standalone `cond` circuit (`MultiCircuit (3 * w) (w + 1)`) with bundled `HasGates` `EF0` spec. -/
def condFuncCircuit (w : Nat) :
    Σ' (C : MultiCircuit (3 * w) (w + 1)),
      (C.WellFormed ∧ C.gates.length ≤ 12 * (w + 1) ∧
      ∀ (a : Assignment (3 * w)) (j : Fin (w + 1)),
        C.evalAssign a j =
          natBit (if decodeEnv w a ⟨0, by omega⟩ = 0 then decodeEnv w a ⟨2, by omega⟩
            else decodeEnv w a ⟨1, by omega⟩) j.val) ×'
      (∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (3 * w) → FregeFormula M}
        {g : Nat → FregeFormula M}, HasGates hyps C.gates inF inNeg g →
        ∀ j : Fin (w + 1),
          EF0 hyps
            (fregeIff (wireFormula inF inNeg g (C.outputs.get (j.cast C.outputs_len.symm)))
              (if h : j.val < w then
                muxF (vecDisjF (argVecF inF ⟨0, by omega⟩) w)
                  (argVecF inF ⟨1, by omega⟩ ⟨j.val, h⟩)
                  (argVecF inF ⟨2, by omega⟩ ⟨j.val, h⟩)
               else .falsum))
            ((w + 6) * (75 * coreC))) :=
  ⟨(mkCondCore w).mc, condCore_spec w, fun h j => condCore_hasGates w h j⟩

private def qfCmpSub (isEq : Bool) (w1 w2 : Nat) :
    Σ' (C : MultiCircuit (w1 + w2) 1),
      C.WellFormed ×' C.gates.length ≤ (cond isEq 6 9) * max w1 w2 ×'
      (∀ a : Assignment (w1 + w2), C.evalAssign a ⟨0, Nat.one_pos⟩ = cond isEq
        (decide (decodeBits (fun i : Fin w1 => a ⟨i.val, by omega⟩) =
          decodeBits (fun i : Fin w2 => a ⟨w1 + i.val, by omega⟩)))
        (decide (decodeBits (fun i : Fin w1 => a ⟨i.val, by omega⟩) ≤
          decodeBits (fun i : Fin w2 => a ⟨w1 + i.val, by omega⟩)))) ×'
      ∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (w1 + w2) → FregeFormula M}
        {g : Nat → FregeFormula M}, HasGates hyps C.gates inF inNeg g →
        EF0 hyps
          (fregeIff (wireFormula inF inNeg g (C.outputs.get ⟨0, by rw [C.outputs_len]; omega⟩))
            (cond isEq
              (vecEqF (fun i : Fin w1 => inF ⟨i.val, by omega⟩)
                (fun i : Fin w2 => inF ⟨w1 + i.val, by omega⟩) (max w1 w2))
              (vecLeF (fun i : Fin w1 => inF ⟨i.val, by omega⟩)
                (fun i : Fin w2 => inF ⟨w1 + i.val, by omega⟩) (max w1 w2))))
          ((max w1 w2 + 1) * ((cond isEq 130 200) * coreC)) := by
  cases isEq
  · have leC := vecLeCircuit w1 w2
    exact ⟨leC.1, leC.2.1.1, leC.2.1.2.1, leC.2.1.2.2, fun h => leC.2.2 h⟩
  · have eqC := vecEqCircuit w1 w2
    exact ⟨eqC.1, eqC.2.1.1, eqC.2.1.2.1, eqC.2.1.2.2, fun h => eqC.2.2 h⟩

/-- Standalone `eqB`/`leB` circuit (`MultiCircuit (2 * w) 2`) with bundled `HasGates` `EF0` spec. -/
private def cmpFuncCircuit (isEq : Bool) (w : Nat) :
    Σ' (C : MultiCircuit (2 * w) 2),
      (C.WellFormed ∧ C.gates.length ≤ (cond isEq 10 12) * (w + 1) ∧
      ∀ (a : Assignment (2 * w)) (j : Fin 2),
        C.evalAssign a j =
          natBit (if (cond isEq
              (decide (decodeEnv w a ⟨0, by omega⟩ = decodeEnv w a ⟨1, by omega⟩))
              (decide (decodeEnv w a ⟨0, by omega⟩ ≤ decodeEnv w a ⟨1, by omega⟩))) then 1 else 0)
            j.val) ×'
      (∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (2 * w) → FregeFormula M}
        {g : Nat → FregeFormula M}, HasGates hyps C.gates inF inNeg g →
        EF0 hyps
          (fregeIff (wireFormula inF inNeg g (C.outputs.get ⟨0, by rw [C.outputs_len]; omega⟩))
            (cond isEq
              (vecEqF (argVecF inF ⟨0, by omega⟩) (argVecF inF ⟨1, by omega⟩) w)
              (vecLeF (argVecF inF ⟨0, by omega⟩) (argVecF inF ⟨1, by omega⟩) w)))
          ((w + 1) * ((cond isEq 130 200) * coreC)) ×'
        (C.outputs.get ⟨1, by rw [C.outputs_len]; omega⟩ = .const false)) := by
  let b0 := CircuitBuilder.empty (2 * w)
  let ins : Fin (w + w) → SemWire b0 := fun idx =>
    if h : idx.val < w then argSemWire (k := 2) b0 ⟨0, by omega⟩ ⟨idx.val, h⟩
    else argSemWire (k := 2) b0 ⟨1, by omega⟩ ⟨idx.val - w, by omega⟩
  have hdec0 : ∀ a, decodeBits (fun i : Fin w => (ins ⟨i.val, by omega⟩).sem a) =
      decodeEnv w a ⟨0, by omega⟩ := fun a =>
    congrArg decodeBits (funext fun i => by simp [ins, i.isLt, argSemWire, SemWire.lit])
  have hdec1 : ∀ a, decodeBits (fun i : Fin w => (ins ⟨w + i.val, by omega⟩).sem a) =
      decodeEnv w a ⟨1, by omega⟩ := fun a =>
    congrArg decodeBits (funext fun i => by
      simp [ins, show ¬(w + i.val < w) by omega, argSemWire, SemWire.lit, Nat.one_mul])
  have hL : ∀ {M : Nat} (inF inNeg : Fin (2 * w) → FregeFormula M) (g : Nat → FregeFormula M),
      (fun i : Fin w => wireFormula inF inNeg g (ins ⟨i.val, by omega⟩).wire) =
        argVecF inF ⟨0, by omega⟩ := fun _ _ _ => by
    funext i; simp [ins, i.isLt, argSemWire, SemWire.lit, wireFormula, argVecF]
  have hR : ∀ {M : Nat} (inF inNeg : Fin (2 * w) → FregeFormula M) (g : Nat → FregeFormula M),
      (fun i : Fin w => wireFormula inF inNeg g (ins ⟨w + i.val, by omega⟩).wire) =
        argVecF inF ⟨1, by omega⟩ := fun _ _ _ => by
    funext i; have hnl : ¬(w + i.val < w) := by omega
    simp [ins, hnl, argSemWire, SemWire.lit, wireFormula, argVecF]
  let cmpSpec := qfCmpSub isEq w w
  let sSub := mkSub b0 ins cmpSpec.1 cmpSpec.2.1
  let outs : Fin 2 → SemWire sSub.builder := fun j =>
    if j.val = 0 then sSub.outs ⟨0, Nat.one_pos⟩ else SemWire.const sSub.builder false
  let mc := toMultiCircuit sSub.builder outs
  have hs := toMultiCircuit_spec sSub.builder outs
  refine ⟨mc, ⟨hs.1, ?_, fun a j => ?_⟩, fun {M hyps inF inNeg g} h => ?_⟩
  · have h1 : cmpSpec.1.gates.length ≤ (cond isEq 6 9) * w := by
      simpa only [Nat.max_self] using cmpSpec.2.2.1
    have hlen := sSub.len_eq
    have hb0 : b0.gates.length = 0 := rfl
    rw [hs.2.1]
    cases isEq <;> dsimp only [cond] at h1 ⊢ <;> omega
  · rw [hs.2.2 a j]; dsimp only [outs]
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte, sSub.sem_eq, cmpSpec.2.2.2.1, hdec0 a, hdec1 a]
      cases cond isEq (decide (decodeEnv w a ⟨0, by omega⟩ = decodeEnv w a ⟨1, by omega⟩))
        (decide (decodeEnv w a ⟨0, by omega⟩ ≤ decodeEnv w a ⟨1, by omega⟩)) <;> rfl
    · simp only [hj, ↓reduceIte, SemWire.const, show j.val = 1 by omega]
      cases cond isEq (decide (decodeEnv w a ⟨0, by omega⟩ = decodeEnv w a ⟨1, by omega⟩))
        (decide (decodeEnv w a ⟨0, by omega⟩ ≤ decodeEnv w a ⟨1, by omega⟩)) <;> rfl
  · have ⟨hsub, hout⟩ := h.ofMkSub cmpSpec.2.1
    refine ⟨((cmpSpec.2.2.2.2 hsub).retype _ ?_).le (by simp [Nat.max_self]), ?_⟩
    · have h0 : mc.outputs.get ⟨0, by rw [mc.outputs_len]; omega⟩ = (sSub.outs ⟨0, Nat.one_pos⟩).wire := by
        have ht := toMultiCircuit_get_output sSub.builder outs ⟨0, by omega⟩
        dsimp only [Fin.cast] at ht
        simpa only [mc, outs, ↓reduceIte] using ht
      rw [h0, hout ⟨0, Nat.one_pos⟩]
      cases isEq <;> dsimp only [cond] <;> congr 1 <;> rw [hL, hR, Nat.max_self]
    · have ht := toMultiCircuit_get_output sSub.builder outs ⟨1, by omega⟩
      dsimp only [Fin.cast] at ht
      simpa only [mc, outs, Nat.one_ne_zero, ↓reduceIte, SemWire.const] using ht

/-- Standalone `eqB` circuit (`MultiCircuit (2 * w) 2`) with bundled `HasGates` `EF0` spec. -/
def eqBFuncCircuit (w : Nat) :
    Σ' (C : MultiCircuit (2 * w) 2),
      (C.WellFormed ∧ C.gates.length ≤ 10 * (w + 1) ∧
      ∀ (a : Assignment (2 * w)) (j : Fin 2),
        C.evalAssign a j =
          natBit (if decodeEnv w a ⟨0, by omega⟩ = decodeEnv w a ⟨1, by omega⟩ then 1 else 0) j.val) ×'
      (∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (2 * w) → FregeFormula M}
        {g : Nat → FregeFormula M}, HasGates hyps C.gates inF inNeg g →
        EF0 hyps
          (fregeIff (wireFormula inF inNeg g (C.outputs.get ⟨0, by rw [C.outputs_len]; omega⟩))
            (vecEqF (argVecF inF ⟨0, by omega⟩) (argVecF inF ⟨1, by omega⟩) w))
          ((w + 1) * (130 * coreC)) ×'
        (C.outputs.get ⟨1, by rw [C.outputs_len]; omega⟩ = .const false)) :=
  ⟨(cmpFuncCircuit true w).1,
    (by simpa only [cond, decide_eq_true_eq] using (cmpFuncCircuit true w).2.1),
    (fun h => (cmpFuncCircuit true w).2.2 h)⟩

/-- Standalone `leB` circuit (`MultiCircuit (2 * w) 2`) with bundled `HasGates` `EF0` spec. -/
def leBFuncCircuit (w : Nat) :
    Σ' (C : MultiCircuit (2 * w) 2),
      (C.WellFormed ∧ C.gates.length ≤ 12 * (w + 1) ∧
      ∀ (a : Assignment (2 * w)) (j : Fin 2),
        C.evalAssign a j =
          natBit (if decodeEnv w a ⟨0, by omega⟩ ≤ decodeEnv w a ⟨1, by omega⟩ then 1 else 0) j.val) ×'
      (∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (2 * w) → FregeFormula M}
        {g : Nat → FregeFormula M}, HasGates hyps C.gates inF inNeg g →
        EF0 hyps
          (fregeIff (wireFormula inF inNeg g (C.outputs.get ⟨0, by rw [C.outputs_len]; omega⟩))
            (vecLeF (argVecF inF ⟨0, by omega⟩) (argVecF inF ⟨1, by omega⟩) w))
          ((w + 1) * (200 * coreC)) ×'
        (C.outputs.get ⟨1, by rw [C.outputs_len]; omega⟩ = .const false)) :=
  ⟨(cmpFuncCircuit false w).1,
    (by simpa only [cond, decide_eq_true_eq] using (cmpFuncCircuit false w).2.1),
    (fun h => (cmpFuncCircuit false w).2.2 h)⟩

/-- Pack `m` width-`w` formula vectors into a single `Fin (m * w) → FregeFormula M`. -/
def packVecsF {M m w : Nat} (vs : Fin m → Fin w → FregeFormula M) :
    Fin (m * w) → FregeFormula M :=
  fun idx =>
    if hw : w = 0 then False.elim (by subst hw; exact Nat.not_lt_zero _ idx.isLt)
    else vs ⟨idx.val / w, Nat.div_lt_of_lt_mul (Nat.mul_comm m w ▸ idx.isLt)⟩
      ⟨idx.val % w, Nat.mod_lt _ (Nat.pos_of_ne_zero hw)⟩

/-- `argVecF` recovers the `i`-th block of `packVecsF vs` identically. -/
theorem argVecF_packVecsF {M m w : Nat} (vs : Fin m → Fin w → FregeFormula M)
    (i : Fin m) (j : Fin w) : argVecF (packVecsF vs) i j = vs i j := by
  have hw : w ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)
  dsimp only [argVecF, packVecsF]
  simp only [hw, ↓reduceDIte]
  have hdiv : (i.val * w + j.val) / w = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hw), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * w + j.val) % w = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  exact congrArg₂ vs (Fin.ext hdiv) (Fin.ext hmod)

/-- `wireFormula` commutes with `packVecs`. -/
theorem wireFormula_packVecs {N M m w : Nat} {b : CircuitBuilder N}
    (inF inNeg : Fin N → FregeFormula M) (g : Nat → FregeFormula M)
    (ws : Fin m → Fin w → SemWire b) :
    (fun idx => wireFormula inF inNeg g (packVecs ws idx).wire) =
      packVecsF (fun i j => wireFormula inF inNeg g (ws i j).wire) := by
  funext idx; dsimp only [packVecs, packVecsF]
  split_ifs with hw
  · exact False.elim (by subst hw; exact Nat.not_lt_zero _ idx.isLt)
  · rfl

/-- `wireFormula` commutes with `padSemWire`. -/
theorem wireFormula_padSemWire {N M w : Nat} {b : CircuitBuilder N}
    (inF inNeg : Fin N → FregeFormula M) (g : Nat → FregeFormula M)
    (ws : Fin w → SemWire b) (j : Nat) :
    wireFormula inF inNeg g (padSemWire ws j).wire =
      vecPadF (fun r => wireFormula inF inNeg g (ws r).wire) j := by
  dsimp only [padSemWire, vecPadF]; split_ifs <;> rfl

/-- Deterministic gate-offset layout for a composed circuit `compFuncCircuit`. -/
structure CompLayout (m : Nat) where
  offH : Fin m → Nat
  offG : Nat

/-- Helper: sum of a `Fin m → Nat` function. -/
def sumFinNat : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFinNat (fun i => f i.succ)

/-- `sumPolyFin` dominates `sumFinNat` whenever each component is bounded by its polynomial. -/
theorem sumFinNat_le_sumPolyFin : ∀ {m : Nat} (f : Fin m → Nat) (ps : Fin m → PolyBound) (w : Nat),
    (∀ i, f i ≤ (ps i).eval w) → sumFinNat f ≤ (sumPolyFin ps).eval w
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, f, ps, w, h => by
      dsimp only [sumFinNat, sumPolyFin]
      have h0 := h 0
      have hr := sumFinNat_le_sumPolyFin (fun i => f i.succ) (fun i => ps i.succ) w (fun i => h i.succ)
      exact Nat.le_trans (Nat.add_le_add h0 hr) (PolyBound.le_eval_add _ _ w)

/-- Snoc law for `sumFinNat` over prefixes of a `Fin m → Nat` function. -/
theorem sumFinNat_snoc {m : Nat} (f : Fin m → Nat) (r : Nat) (hr : r + 1 ≤ m) :
    sumFinNat (fun j : Fin (r + 1) => f ⟨j.val, by omega⟩) =
      sumFinNat (fun j : Fin r => f ⟨j.val, by omega⟩) + f ⟨r, by omega⟩ := by
  have hshift : ∀ (n : Nat) (g : Fin (n + 1) → Nat),
      sumFinNat g = sumFinNat (fun j : Fin n => g j.castSucc) + g (Fin.last n) := by
    intro n
    induction n with
    | zero => intro g; simp [sumFinNat]
    | succ n ih =>
        intro g
        change g 0 + sumFinNat (fun i : Fin (n + 1) => g i.succ) =
          (g (0 : Fin (n + 1)).castSucc + sumFinNat (fun i : Fin n => g i.succ.castSucc)) +
            g (Fin.last (n + 1))
        rw [ih (fun i : Fin (n + 1) => g i.succ)]
        have h0 : g (0 : Fin (n + 1)).castSucc = g 0 := rfl
        have hs : (fun i : Fin n => g i.succ.castSucc) = (fun i : Fin n => g i.castSucc.succ) := by
          funext i; rfl
        have hl : g (Fin.last n).succ = g (Fin.last (n + 1)) := by
          exact congrArg g (Fin.succ_last n)
        rw [h0, hs, hl]
        exact (Nat.add_assoc _ _ _).symm
  exact hshift r (fun j : Fin (r + 1) => f ⟨j.val, by omega⟩)

private structure CompSubRaw (k w wMid r : Nat) where
  b : CircuitBuilder (k * w)
  offs : Fin r → Nat
  outs : Fin r → Fin wMid → SemWire b
  hpref : ∃ suf, b.gates = (CircuitBuilder.empty (k * w)).gates ++ suf

private def mkCompSubLoop {m k w wMid : Nat} {wH : Fin m → Nat}
    (C_h : (j : Fin m) → MultiCircuit (k * w) (wH j)) (hCh : ∀ j, (C_h j).WellFormed) :
    (r : Nat) → r ≤ m → CompSubRaw k w wMid r
  | 0, _ =>
      ⟨CircuitBuilder.empty (k * w), Fin.elim0, Fin.elim0, ⟨[], by simp⟩⟩
  | r + 1, hr =>
      let prev := mkCompSubLoop C_h hCh r (by omega)
      let inW : Fin (k * w) → SemWire (CircuitBuilder.empty (k * w)) := fun v => SemWire.lit _ v true
      let sub := mkSub prev.b (fun v => (inW v).lift prev.hpref) (C_h ⟨r, by omega⟩) (hCh ⟨r, by omega⟩)
      ⟨sub.builder, Fin.snoc prev.offs prev.b.gates.length,
       Fin.snoc (fun j t => (prev.outs j t).lift sub.pref) (fun t => padSemWire sub.outs t.val),
       pref_trans prev.hpref sub.pref⟩

private theorem mkCompSubLoop_spec {m k w wMid : Nat} {wH : Fin m → Nat}
    (C_h : (j : Fin m) → MultiCircuit (k * w) (wH j)) (hCh : ∀ j, (C_h j).WellFormed)
    (r : Nat) (hr : r ≤ m) :
    let sub := mkCompSubLoop (wMid := wMid) C_h hCh r hr
    sub.b.gates.length ≤ sumFinNat (fun j : Fin r => k * w + (C_h ⟨j.val, by omega⟩).gates.length) ∧
    (∀ (j : Fin r) (t : Fin wMid) (a : Assignment (k * w)),
      (sub.outs j t).sem a = padBool (fun s => (C_h ⟨j.val, by omega⟩).evalAssign a s) t.val) ∧
    ∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (k * w) → FregeFormula M}
      {g : Nat → FregeFormula M}, HasGates hyps sub.b.gates inF inNeg g →
      ∀ j : Fin r,
        HasGates hyps (C_h ⟨j.val, by omega⟩).gates inF
          (fun v => g (sub.offs j + v.val)) (fun idx => g (sub.offs j + k * w + idx)) ∧
        ∀ t : Fin wMid,
          wireFormula inF inNeg g (sub.outs j t).wire =
            vecPadF (fun s : Fin (wH ⟨j.val, by omega⟩) =>
              wireFormula inF (fun v => g (sub.offs j + v.val))
                (fun idx => g (sub.offs j + k * w + idx))
                ((C_h ⟨j.val, by omega⟩).outputs.get (s.cast (C_h ⟨j.val, by omega⟩).outputs_len.symm)))
              t.val := by
  induction r with
  | zero => intro _; exact ⟨Nat.zero_le _, fun j => j.elim0, fun _ j => j.elim0⟩
  | succ r ih =>
      obtain ⟨hlen, hev, hhg⟩ := ih (by omega)
      dsimp only [mkCompSubLoop]
      let prev := mkCompSubLoop (wMid := wMid) C_h hCh r (by omega)
      let inW : Fin (k * w) → SemWire (CircuitBuilder.empty (k * w)) := fun v => SemWire.lit _ v true
      let jCur : Fin m := ⟨r, by omega⟩
      let sub := mkSub prev.b (fun v => (inW v).lift prev.hpref) (C_h jCur) (hCh jCur)
      refine ⟨?_, fun j t a => ?_, fun {M hyps inF inNeg g} h j => ?_⟩
      · have hsnoc := sumFinNat_snoc (fun j : Fin m => k * w + (C_h j).gates.length) r hr
        have h1 := sub.len_eq; dsimp only [jCur, sub, prev, inW] at h1; rw [h1]; omega
      · refine Fin.lastCases ?_ (fun j0 => ?_) j
        · simp only [Fin.snoc_last, Fin.val_last, padSemWire_sem, CSub.sem_eq]
          congr 1; funext s; congr 1; funext v; simp [inW, SemWire.lit, SemWire.lift]
        · simp only [Fin.snoc_castSucc, SemWire.lift]; exact hev j0 t a
      · refine Fin.lastCases ?_ (fun j0 => ?_) j
        · have ⟨hsubG, houtG⟩ := h.ofMkSub (hCh jCur)
          have hinEq : (fun v : Fin (k * w) => wireFormula inF inNeg g ((inW v).lift prev.hpref).wire) = inF := by
            funext v; simp [inW, SemWire.lit, SemWire.lift, wireFormula]
          rw [hinEq] at hsubG houtG
          refine ⟨by simpa only [Fin.snoc_last, Fin.val_last] using hsubG, fun t => ?_⟩
          simp only [Fin.snoc_last, Fin.val_last, wireFormula_padSemWire]; congr 1; funext s; exact houtG s
        · have ⟨h0, ho0⟩ := hhg (h.ofPrefix sub.pref) j0
          refine ⟨by simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using h0, fun t => ?_⟩
          simpa only [Fin.snoc_castSucc, Fin.val_castSucc, SemWire.lift] using ho0 t

private structure CompCore {m k w wMid wOut wG : Nat} {wH : Fin m → Nat}
    (C_h : (j : Fin m) → MultiCircuit (k * w) (wH j)) (hCh : ∀ j, (C_h j).WellFormed)
    (C_g : MultiCircuit (m * wMid) wG) (hCg : C_g.WellFormed) where
  subLoop : CompSubRaw k w wMid m
  subG : CSub subLoop.b (packVecs subLoop.outs) C_g
  mc : MultiCircuit (k * w) wOut
  lay : CompLayout m

private def mkCompCore {m k w wMid wOut wG : Nat} {wH : Fin m → Nat}
    (C_h : (j : Fin m) → MultiCircuit (k * w) (wH j)) (hCh : ∀ j, (C_h j).WellFormed)
    (C_g : MultiCircuit (m * wMid) wG) (hCg : C_g.WellFormed) :
    CompCore (wOut := wOut) C_h hCh C_g hCg :=
  let subLoop := mkCompSubLoop C_h hCh m (Nat.le_refl m)
  let subG := mkSub subLoop.b (packVecs subLoop.outs) C_g hCg
  { subLoop, subG, mc := toMultiCircuit subG.builder (fun i => padSemWire subG.outs i.val),
    lay := ⟨subLoop.offs, subLoop.b.gates.length⟩ }

private theorem compCore_spec {m k w wMid wOut wG : Nat} {wH : Fin m → Nat}
    (C_h : (j : Fin m) → MultiCircuit (k * w) (wH j)) (hCh : ∀ j, (C_h j).WellFormed)
    (C_g : MultiCircuit (m * wMid) wG) (hCg : C_g.WellFormed) :
    let c := mkCompCore (wOut := wOut) C_h hCh C_g hCg
    let C := c.mc; let lay := c.lay
    C.WellFormed ∧
    C.gates.length ≤ sumFinNat (fun j => k * w + (C_h j).gates.length) + m * wMid + C_g.gates.length ∧
    (∀ (a : Assignment (k * w)) (i : Fin wOut),
      C.evalAssign a i =
        if h : i.val < wG then
          C_g.evalAssign (fun idx =>
            if hw : wMid = 0 then False.elim (by subst hw; exact Nat.not_lt_zero _ idx.isLt)
            else padBool (fun r => (C_h ⟨idx.val / wMid, Nat.div_lt_of_lt_mul
              (Nat.mul_comm m wMid ▸ idx.isLt)⟩).evalAssign a r) (idx.val % wMid)) ⟨i.val, h⟩
        else false) ∧
    ∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (k * w) → FregeFormula M}
      {g : Nat → FregeFormula M}, HasGates hyps C.gates inF inNeg g →
      (∀ j : Fin m,
        HasGates hyps (C_h j).gates inF
          (fun v => g (lay.offH j + v.val)) (fun idx => g (lay.offH j + k * w + idx))) ∧
      (let subOut (j : Fin m) (r : Fin (wH j)) : FregeFormula M :=
          wireFormula inF (fun v => g (lay.offH j + v.val))
            (fun idx => g (lay.offH j + k * w + idx))
            ((C_h j).outputs.get (r.cast (C_h j).outputs_len.symm))
       let gInF : Fin (m * wMid) → FregeFormula M := packVecsF (fun j r => vecPadF (subOut j) r.val)
       HasGates hyps C_g.gates gInF
         (fun v => g (lay.offG + v.val)) (fun idx => g (lay.offG + m * wMid + idx)) ∧
       ∀ i : Fin wOut,
         wireFormula inF inNeg g (C.outputs.get (i.cast C.outputs_len.symm)) =
           vecPadF (fun r : Fin wG =>
             wireFormula gInF (fun v => g (lay.offG + v.val))
               (fun idx => g (lay.offG + m * wMid + idx))
               (C_g.outputs.get (r.cast C_g.outputs_len.symm))) i.val) := by
  intro c C lay
  let subLoop := mkCompSubLoop (wMid := wMid) C_h hCh m (Nat.le_refl m)
  let subG := mkSub subLoop.b (packVecs subLoop.outs) C_g hCg
  have hs := toMultiCircuit_spec subG.builder (fun i : Fin wOut => padSemWire subG.outs i.val)
  obtain ⟨hlenH, hevH, hhgH⟩ := mkCompSubLoop_spec (wMid := wMid) C_h hCh m (Nat.le_refl m)
  refine ⟨hs.1, ?_, fun a i => ?_, fun {M hyps inF inNeg g} h => ?_⟩
  · have hlenG := subG.len_eq
    have hsumEq : sumFinNat (fun j : Fin m => k * w + (C_h ⟨j.val, j.isLt⟩).gates.length) =
        sumFinNat (fun j : Fin m => k * w + (C_h j).gates.length) := rfl
    change (toMultiCircuit subG.builder _).gates.length ≤ _
    rw [hs.2.1]; dsimp only [subLoop] at hlenG; omega
  · change (toMultiCircuit subG.builder _).evalAssign a i = _
    rw [hs.2.2 a i]; dsimp only [padSemWire]
    by_cases hlt : i.val < wG
    · simp only [hlt, ↓reduceDIte, subG.sem_eq]
      congr 1; funext idx; dsimp only [packVecs]
      by_cases hw : wMid = 0
      · exact False.elim (by subst hw; exact Nat.not_lt_zero _ idx.isLt)
      · simp only [hw, ↓reduceDIte]; exact hevH _ _ a
    · simp only [hlt, ↓reduceDIte, SemWire.const]
  · change HasGates hyps (toMultiCircuit subG.builder _).gates inF inNeg g at h
    have hH : HasGates hyps subLoop.b.gates inF inNeg g := h.ofPrefix subG.pref
    have ⟨hsubG, houtG⟩ := h.ofMkSub hCg
    have hgIn : (fun v => wireFormula inF inNeg g (packVecs subLoop.outs v).wire) =
        packVecsF (fun j r => vecPadF (fun s : Fin (wH j) =>
          wireFormula inF (fun v => g (c.lay.offH j + v.val))
            (fun idx => g (c.lay.offH j + k * w + idx))
            ((C_h j).outputs.get (s.cast (C_h j).outputs_len.symm))) r.val) := by
      rw [wireFormula_packVecs]; congr 1; funext j r; exact (hhgH hH j).2 r
    rw [hgIn] at hsubG houtG
    refine ⟨fun j => (hhgH hH j).1, hsubG, fun i => ?_⟩
    change wireFormula inF inNeg g
      ((toMultiCircuit subG.builder (fun i : Fin wOut => padSemWire subG.outs i.val)).outputs.get _) = _
    erw [toMultiCircuit_get_output]
    rw [wireFormula_padSemWire]; congr 1; funext r; exact houtG r

/-- Composition circuit combining `m` subcircuits `C_h j` with outer circuit `C_g`, returning both
exact Boolean semantics and deterministic `CompLayout` `HasGates` projections. -/
def compFuncCircuit {m k w wMid wOut wG : Nat} {wH : Fin m → Nat}
    (C_h : (j : Fin m) → MultiCircuit (k * w) (wH j)) (hCh : ∀ j, (C_h j).WellFormed)
    (C_g : MultiCircuit (m * wMid) wG) (hCg : C_g.WellFormed)
    (hMid : ∀ j, wH j ≤ wMid) (_hOut : wG ≤ wOut) :
    Σ' (C : MultiCircuit (k * w) wOut) (lay : CompLayout m),
      C.WellFormed ∧
      C.gates.length ≤ sumFinNat (fun j => k * w + (C_h j).gates.length) + m * wMid + C_g.gates.length ∧
      (∀ (a : Assignment (k * w)) (i : Fin wOut),
        C.evalAssign a i =
          if h : i.val < wG then
            C_g.evalAssign (fun idx =>
              if hw : wMid = 0 then False.elim (by subst hw; exact Nat.not_lt_zero _ idx.isLt)
              else padBool (fun r => (C_h ⟨idx.val / wMid, Nat.div_lt_of_lt_mul
                (Nat.mul_comm m wMid ▸ idx.isLt)⟩).evalAssign a r) (idx.val % wMid)) ⟨i.val, h⟩
          else false) ∧
      ∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (k * w) → FregeFormula M}
        {g : Nat → FregeFormula M}, HasGates hyps C.gates inF inNeg g →
        (∀ j : Fin m,
          HasGates hyps (C_h j).gates inF
            (fun v => g (lay.offH j + v.val))
            (fun idx => g (lay.offH j + k * w + idx))) ∧
        (let subOut (j : Fin m) (r : Fin (wH j)) : FregeFormula M :=
            wireFormula inF (fun v => g (lay.offH j + v.val))
              (fun idx => g (lay.offH j + k * w + idx))
              ((C_h j).outputs.get (r.cast (C_h j).outputs_len.symm))
         let gInF : Fin (m * wMid) → FregeFormula M :=
            packVecsF (fun j r => vecPadF (subOut j) r.val)
         HasGates hyps C_g.gates gInF
           (fun v => g (lay.offG + v.val))
           (fun idx => g (lay.offG + m * wMid + idx)) ∧
         ∀ i : Fin wOut,
           wireFormula inF inNeg g (C.outputs.get (i.cast C.outputs_len.symm)) =
             vecPadF (fun r : Fin wG =>
               wireFormula gInF (fun v => g (lay.offG + v.val))
                 (fun idx => g (lay.offG + m * wMid + idx))
                 (C_g.outputs.get (r.cast C_g.outputs_len.symm))) i.val) :=
  let _ := hMid
  let c := mkCompCore C_h hCh C_g hCg
  ⟨c.mc, c.lay, compCore_spec C_h hCh C_g hCg⟩

/-- Deterministic gate-offset layout for a single `lrn` recursion stage. -/
structure LrnStageLayout where
  offNz : Nat
  offSt0 : Nat
  offSt1 : Nat
  offBnd : Nat
  offMuxRaw : Nat
  offLe : Nat
  offMuxMin : Nat
  offMuxNz : Nat

/-- Deterministic gate-offset layout for `lrnFuncCircuit`. -/
structure LrnLayout (k w Wout : Nat) where
  offBase : Nat
  stages : Fin w → LrnStageLayout
  stageValWires : Fin (w + 1) → Fin Wout → InterpWire ((k + 1) * w)

/-- Right-shifted `w`-bit prefix formula vector `x / 2 ^ shift` (padded with `.falsum`). -/
def shiftVecF {M w : Nat} (x : Fin w → FregeFormula M) (shift : Nat) : Fin w → FregeFormula M :=
  fun r => vecPadF x (shift + r.val)

/-- Right-shifted `w`-bit semantic wire vector `x / 2 ^ shift` (padded with `.const false`). -/
def shiftSemVec {N w : Nat} {b : CircuitBuilder N} (x : Fin w → SemWire b) (shift : Nat) :
    Fin w → SemWire b :=
  fun r => padSemWire x (shift + r.val)

/-- Semantics of `shiftSemVec`: decoding recovers `decodeBits x / 2 ^ shift`. -/
theorem decodeBits_shiftSemVec {N w : Nat} {b : CircuitBuilder N}
    (x : Fin w → SemWire b) (shift : Nat) (a : Assignment N) :
    decodeBits (fun r : Fin w => (shiftSemVec x shift r).sem a) =
      decodeBits (fun r : Fin w => (x r).sem a) / 2 ^ shift := by
  apply eq_of_natBit_eq; intro j
  rw [natBit_decodeBits, natBit_div_two_pow, natBit_decodeBits]
  by_cases hj : j < w
  · simp only [hj, ↓reduceDIte, shiftSemVec, padSemWire_sem, padBool]
  · simp only [hj, ↓reduceDIte]
    have hge : ¬(shift + j < w) := by omega
    simp only [hge, ↓reduceDIte]

/-- Prepend a single width-`w` vector to an `m`-vector family (`Fin.cases` with fixed motive). -/
def consVec {m w : Nat} {α : Type} (v : Fin w → α) (vs : Fin m → Fin w → α) :
    Fin (m + 1) → Fin w → α :=
  Fin.cases (motive := fun _ => Fin w → α) v vs

/-- Tail-argument input assignment for the `base` subcircuit of `lrnFuncCircuit`. -/
def lrnBaseAssign {k w : Nat} (a : Assignment ((k + 1) * w)) : Assignment (k * w) :=
  fun idx =>
    if hw : w = 0 then False.elim (by subst hw; exact Nat.not_lt_zero _ idx.isLt)
    else a ⟨(idx.val / w + 1) * w + idx.val % w, by
      have hd : idx.val / w < k := Nat.div_lt_of_lt_mul (Nat.mul_comm k w ▸ idx.isLt)
      have hm : idx.val % w < w := Nat.mod_lt _ (Nat.pos_of_ne_zero hw)
      have hmul : (idx.val / w + 1) * w + w ≤ (k + 1) * w := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w (by omega)
      omega⟩

/-- Packed bit-vector assignment `(cur, prev, ys)` for `step0`/`step1` in `lrnFuncCircuit`. -/
def lrnStepAssign {k Wst : Nat} (cur prev : Nat) (ys : Fin k → Nat) : Assignment ((k + 2) * Wst) :=
  fun idx =>
    if hst : Wst = 0 then False.elim (by subst hst; exact Nat.not_lt_zero _ idx.isLt)
    else
      if h0 : idx.val / Wst = 0 then natBit cur (idx.val % Wst)
      else if h1 : idx.val / Wst = 1 then natBit prev (idx.val % Wst)
      else natBit (ys ⟨idx.val / Wst - 2, by
        have hd : idx.val / Wst < k + 2 :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (k + 2) Wst ▸ idx.isLt)
        have hge : 2 ≤ idx.val / Wst := by
          cases hq : idx.val / Wst with
          | zero => exact absurd hq h0
          | succ m =>
              cases m with
              | zero => exact absurd hq h1
              | succ _ => exact Nat.le_add_left 2 _
        exact Nat.sub_lt_left_of_lt_add hge (Nat.lt_of_lt_of_eq hd (Nat.add_comm k 2))⟩) (idx.val % Wst)

/-- Packed bit-vector assignment `(cur, ys)` for `bound` in `lrnFuncCircuit`. -/
def lrnBndAssign {k w : Nat} (cur : Nat) (ys : Fin k → Nat) : Assignment ((k + 1) * w) :=
  fun idx =>
    if hw : w = 0 then False.elim (by subst hw; exact Nat.not_lt_zero _ idx.isLt)
    else
      if h0 : idx.val / w = 0 then natBit cur (idx.val % w)
      else natBit (ys ⟨idx.val / w - 1, by
        have hd : idx.val / w < k + 1 :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (k + 1) w ▸ idx.isLt)
        have hge : 1 ≤ idx.val / w := Nat.pos_of_ne_zero h0
        exact Nat.sub_lt_left_of_lt_add hge (Nat.lt_of_lt_of_eq hd (Nat.add_comm k 1))⟩) (idx.val % w)

private structure LrnStageWires {k w Wst Wst0 Wst1 Wbnd Wout M : Nat} : Type where
  prefF : Fin w → FregeFormula M
  stInF : Fin ((k + 2) * Wst) → FregeFormula M
  bndInF : Fin ((k + 1) * w) → FregeFormula M
  nzBit : FregeFormula M
  st0Out : Fin Wst0 → FregeFormula M
  st1Out : Fin Wst1 → FregeFormula M
  bndOut : Fin Wbnd → FregeFormula M
  mxRawIn : Fin (1 + max Wst0 Wst1 + max Wst0 Wst1) → FregeFormula M
  rawOut : Fin (max Wst0 Wst1) → FregeFormula M
  leIn : Fin (max Wst0 Wst1 + Wbnd) → FregeFormula M
  leBit : FregeFormula M
  mxMinIn : Fin (1 + Wout + Wout) → FregeFormula M
  minOut : Fin Wout → FregeFormula M
  mxNzIn : Fin (1 + Wout + Wout) → FregeFormula M

private def mkLrnStageWires {k w Wst Wst0 Wst1 Wbnd Wout M : Nat}
    (C_st0 : MultiCircuit ((k + 2) * Wst) Wst0)
    (C_st1 : MultiCircuit ((k + 2) * Wst) Wst1)
    (C_bnd : MultiCircuit ((k + 1) * w) Wbnd)
    (st : LrnStageLayout)
    (xF : Fin w → FregeFormula M) (ysF : Fin k → Fin w → FregeFormula M)
    (shift : Nat) (s0 sPrev : Fin Wout → FregeFormula M) (g : Nat → FregeFormula M) :
    LrnStageWires (k := k) (w := w) (Wst := Wst) (Wst0 := Wst0) (Wst1 := Wst1)
      (Wbnd := Wbnd) (Wout := Wout) (M := M) :=
  let Wraw := max Wst0 Wst1
  let prefF := shiftVecF xF shift
  let stInF : Fin ((k + 2) * Wst) → FregeFormula M :=
    packVecsF (consVec (m := k + 1) (w := Wst) (fun r : Fin Wst => vecPadF prefF r.val)
      (consVec (m := k) (w := Wst) (fun r : Fin Wst => vecPadF sPrev r.val)
        (fun (i : Fin k) (r : Fin Wst) => vecPadF (ysF i) r.val)))
  let bndInF : Fin ((k + 1) * w) → FregeFormula M :=
    packVecsF (consVec (m := k) (w := w) prefF ysF)
  let nzC := nzCircuit w; let mxRaw := muxVecCircuit Wraw
  let leC := vecLeCircuit Wraw Wbnd; let mxMin := muxVecCircuit Wout
  let nzBit := wireFormula prefF (fun v => g (st.offNz + v.val))
    (fun idx => g (st.offNz + w + idx)) (nzC.1.outputs.get ⟨0, by rw [nzC.1.outputs_len]; omega⟩)
  let st0Out (r : Fin Wst0) := wireFormula stInF (fun v => g (st.offSt0 + v.val))
    (fun idx => g (st.offSt0 + (k + 2) * Wst + idx)) (C_st0.outputs.get (r.cast C_st0.outputs_len.symm))
  let st1Out (r : Fin Wst1) := wireFormula stInF (fun v => g (st.offSt1 + v.val))
    (fun idx => g (st.offSt1 + (k + 2) * Wst + idx)) (C_st1.outputs.get (r.cast C_st1.outputs_len.symm))
  let bndOut (r : Fin Wbnd) := wireFormula bndInF (fun v => g (st.offBnd + v.val))
    (fun idx => g (st.offBnd + (k + 1) * w + idx)) (C_bnd.outputs.get (r.cast C_bnd.outputs_len.symm))
  let mxRawIn : Fin (1 + Wraw + Wraw) → FregeFormula M := fun idx =>
    if idx.val = 0 then vecPadF prefF 0
    else if idx.val < 1 + Wraw then vecPadF st1Out (idx.val - 1)
    else vecPadF st0Out (idx.val - (1 + Wraw))
  let rawOut (r : Fin Wraw) := wireFormula mxRawIn (fun v => g (st.offMuxRaw + v.val))
    (fun idx => g (st.offMuxRaw + (1 + Wraw + Wraw) + idx))
    (mxRaw.1.outputs.get (r.cast mxRaw.1.outputs_len.symm))
  let leIn : Fin (Wraw + Wbnd) → FregeFormula M := fun idx =>
    if h : idx.val < Wraw then rawOut ⟨idx.val, h⟩ else bndOut ⟨idx.val - Wraw, by omega⟩
  let leBit := wireFormula leIn (fun v => g (st.offLe + v.val))
    (fun idx => g (st.offLe + (Wraw + Wbnd) + idx)) (leC.1.outputs.get ⟨0, by rw [leC.1.outputs_len]; omega⟩)
  let mxMinIn : Fin (1 + Wout + Wout) → FregeFormula M := fun idx =>
    if idx.val = 0 then leBit
    else if idx.val < 1 + Wout then vecPadF rawOut (idx.val - 1)
    else vecPadF bndOut (idx.val - (1 + Wout))
  let minOut (r : Fin Wout) := wireFormula mxMinIn (fun v => g (st.offMuxMin + v.val))
    (fun idx => g (st.offMuxMin + (1 + Wout + Wout) + idx))
    (mxMin.1.outputs.get (r.cast mxMin.1.outputs_len.symm))
  let mxNzIn : Fin (1 + Wout + Wout) → FregeFormula M := fun idx =>
    if h0 : idx.val = 0 then nzBit
    else if h1 : idx.val < 1 + Wout then minOut ⟨idx.val - 1, by omega⟩
    else s0 ⟨idx.val - (1 + Wout), by omega⟩
  { prefF, stInF, bndInF, nzBit, st0Out, st1Out, bndOut, mxRawIn, rawOut,
    leIn, leBit, mxMinIn, minOut, mxNzIn }

/-- Single-stage `HasGates` specification for stage `j` (with shift `shift`) of `lrnFuncCircuit`:
records every subcircuit `HasGates` obligation (`nz`, `step0`, `step1`, `bound`, and the three
multiplexers/`≤` comparators) relating `s0`, `sPrev`, and `sCur`. -/
def LrnStageHasGates {k w Wst Wst0 Wst1 Wbnd Wout M : Nat}
    (C_st0 : MultiCircuit ((k + 2) * Wst) Wst0)
    (C_st1 : MultiCircuit ((k + 2) * Wst) Wst1)
    (C_bnd : MultiCircuit ((k + 1) * w) Wbnd)
    (hyps : List (FregeFormula M)) (st : LrnStageLayout)
    (xF : Fin w → FregeFormula M) (ysF : Fin k → Fin w → FregeFormula M)
    (shift : Nat) (s0 sPrev sCur : Fin Wout → FregeFormula M) (g : Nat → FregeFormula M) : Prop :=
  let Wraw := max Wst0 Wst1
  let wf := mkLrnStageWires C_st0 C_st1 C_bnd st xF ysF shift s0 sPrev g
  HasGates hyps (nzCircuit w).1.gates wf.prefF (fun v => g (st.offNz + v.val))
    (fun idx => g (st.offNz + w + idx)) ∧
  HasGates hyps C_st0.gates wf.stInF (fun v => g (st.offSt0 + v.val))
    (fun idx => g (st.offSt0 + (k + 2) * Wst + idx)) ∧
  HasGates hyps C_st1.gates wf.stInF (fun v => g (st.offSt1 + v.val))
    (fun idx => g (st.offSt1 + (k + 2) * Wst + idx)) ∧
  HasGates hyps C_bnd.gates wf.bndInF (fun v => g (st.offBnd + v.val))
    (fun idx => g (st.offBnd + (k + 1) * w + idx)) ∧
  HasGates hyps (muxVecCircuit Wraw).1.gates wf.mxRawIn (fun v => g (st.offMuxRaw + v.val))
    (fun idx => g (st.offMuxRaw + (1 + Wraw + Wraw) + idx)) ∧
  HasGates hyps (vecLeCircuit Wraw Wbnd).1.gates wf.leIn (fun v => g (st.offLe + v.val))
    (fun idx => g (st.offLe + (Wraw + Wbnd) + idx)) ∧
  HasGates hyps (muxVecCircuit Wout).1.gates wf.mxMinIn (fun v => g (st.offMuxMin + v.val))
    (fun idx => g (st.offMuxMin + (1 + Wout + Wout) + idx)) ∧
  HasGates hyps (muxVecCircuit Wout).1.gates wf.mxNzIn (fun v => g (st.offMuxNz + v.val))
    (fun idx => g (st.offMuxNz + (1 + Wout + Wout) + idx)) ∧
  ∀ r : Fin Wout,
    sCur r = wireFormula wf.mxNzIn (fun v => g (st.offMuxNz + v.val))
      (fun idx => g (st.offMuxNz + (1 + Wout + Wout) + idx))
      ((muxVecCircuit Wout).1.outputs.get (r.cast (muxVecCircuit Wout).1.outputs_len.symm))

private theorem lrnStageHasGates_congr {k w Wst Wst0 Wst1 Wbnd Wout M : Nat}
    (C_st0 : MultiCircuit ((k + 2) * Wst) Wst0)
    (C_st1 : MultiCircuit ((k + 2) * Wst) Wst1)
    (C_bnd : MultiCircuit ((k + 1) * w) Wbnd)
    {hyps : List (FregeFormula M)} {st : LrnStageLayout}
    {xF : Fin w → FregeFormula M} {ysF : Fin k → Fin w → FregeFormula M}
    {shift : Nat} {s0 s0' sPrev sPrev' sCur sCur' : Fin Wout → FregeFormula M}
    {g : Nat → FregeFormula M}
    (h0 : s0 = s0') (hP : sPrev = sPrev') (hC : sCur = sCur')
    (h : LrnStageHasGates C_st0 C_st1 C_bnd hyps st xF ysF shift s0 sPrev sCur g) :
    LrnStageHasGates C_st0 C_st1 C_bnd hyps st xF ysF shift s0' sPrev' sCur' g := by
  subst h0; subst hP; subst hC; exact h

private theorem lrn_pref_decode {k w : Nat} {b : CircuitBuilder ((k + 1) * w)}
    (hpref0 : ∃ suf, b.gates = (CircuitBuilder.empty ((k + 1) * w)).gates ++ suf)
    (shift : Nat) (a : Assignment ((k + 1) * w)) :
    decodeBits (fun i : Fin w =>
      (shiftSemVec (fun r => (argSemWire (k := k + 1) (CircuitBuilder.empty ((k + 1) * w))
        ⟨0, Nat.succ_pos k⟩ r).lift hpref0) shift i).sem a) =
      decodeEnv w a ⟨0, Nat.succ_pos k⟩ / 2 ^ shift := by
  rw [decodeBits_shiftSemVec]
  congr 1; apply eq_of_natBit_eq; intro t
  dsimp only [decodeEnv]; rw [natBit_decodeBits, natBit_decodeBits]
  by_cases ht : t < w
  · simp only [ht, ↓reduceDIte, SemWire.lift, argSemWire, SemWire.lit, beq_true]
  · simp only [ht, ↓reduceDIte]

private def lrnStInW {k w Wst Wout : Nat} {b b1 : CircuitBuilder ((k + 1) * w)}
    (hpref0 : ∃ suf, b.gates = (CircuitBuilder.empty ((k + 1) * w)).gates ++ suf)
    (hpref1 : ∃ suf, b1.gates = b.gates ++ suf)
    (prefW : Fin w → SemWire b) (vPrev : Fin Wout → SemWire b) :
    Fin ((k + 2) * Wst) → SemWire b1 :=
  packVecs
    (consVec (m := k + 1) (w := Wst)
      (fun r : Fin Wst => padSemWire (fun i => (prefW i).lift hpref1) r.val)
      (consVec (m := k) (w := Wst)
        (fun r : Fin Wst => padSemWire (fun i => (vPrev i).lift hpref1) r.val)
        (fun (i : Fin k) (r : Fin Wst) =>
          padSemWire (fun t => (argSemWire (k := k + 1) (CircuitBuilder.empty ((k + 1) * w)) i.succ t).lift
            (pref_trans hpref0 hpref1)) r.val)))

private def lrnBndInW {k w : Nat} {b b1 : CircuitBuilder ((k + 1) * w)}
    (hpref0 : ∃ suf, b.gates = (CircuitBuilder.empty ((k + 1) * w)).gates ++ suf)
    (hpref1 : ∃ suf, b1.gates = b.gates ++ suf)
    (prefW : Fin w → SemWire b) : Fin ((k + 1) * w) → SemWire b1 :=
  packVecs (consVec (m := k) (w := w) (fun r => (prefW r).lift hpref1)
    (fun i r => (argSemWire (k := k + 1) (CircuitBuilder.empty ((k + 1) * w)) i.succ r).lift
      (pref_trans hpref0 hpref1)))

private theorem lrn_stIn_sem {k w Wst Wout : Nat} {b b1 : CircuitBuilder ((k + 1) * w)}
    (hpref0 : ∃ suf, b.gates = (CircuitBuilder.empty ((k + 1) * w)).gates ++ suf)
    (hpref1 : ∃ suf, b1.gates = b.gates ++ suf)
    (prefW : Fin w → SemWire b) (vPrev : Fin Wout → SemWire b)
    (a : Assignment ((k + 1) * w)) (cur : Nat)
    (hpref_dec : decodeBits (fun i : Fin w => (prefW i).sem a) = cur) :
    (fun idx : Fin ((k + 2) * Wst) => (lrnStInW (Wst := Wst) hpref0 hpref1 prefW vPrev idx).sem a) =
      lrnStepAssign cur (decodeBits (fun i : Fin Wout => (vPrev i).sem a))
        (tailEnv (decodeEnv w a)) := by
  funext idx; dsimp only [lrnStInW, packVecs, lrnStepAssign, consVec]
  by_cases hst : Wst = 0
  · exact False.elim (by subst hst; exact Nat.not_lt_zero _ idx.isLt)
  · have hblkLt : idx.val / Wst < k + 2 := Nat.div_lt_of_lt_mul (Nat.mul_comm (k + 2) Wst ▸ idx.isLt)
    simp only [hst, ↓reduceDIte]
    by_cases h0 : idx.val / Wst = 0
    · have hdiv : (⟨idx.val / Wst, hblkLt⟩ : Fin (k + 2)) = 0 := Fin.ext h0
      rw [hdiv]; simp only [h0, ↓reduceDIte, Fin.cases_zero, padSemWire_sem, SemWire.lift,
        ← hpref_dec, natBit_decodeBits, padBool]
    · by_cases h1 : idx.val / Wst = 1
      · have hdiv : (⟨idx.val / Wst, hblkLt⟩ : Fin (k + 2)) = Fin.succ 0 := Fin.ext h1
        rw [hdiv]; simp only [h1, Nat.one_ne_zero, ↓reduceDIte, Fin.cases_succ, Fin.cases_zero,
          padSemWire_sem, SemWire.lift, padBool, natBit_decodeBits]
      · have hge : 2 ≤ idx.val / Wst := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero h0) (Ne.symm h1)
        have hltSub : idx.val / Wst - 2 < k := Nat.sub_lt_left_of_lt_add hge (Nat.add_comm k 2 ▸ hblkLt)
        have hdiv : (⟨idx.val / Wst, hblkLt⟩ : Fin (k + 2)) =
            Fin.succ (Fin.succ ⟨idx.val / Wst - 2, hltSub⟩) :=
          Fin.ext (by dsimp only [Fin.val_succ, Fin.val_mk]; have := Nat.sub_add_cancel hge; omega)
        rw [hdiv]; simp only [h0, h1, ↓reduceDIte, Fin.cases_succ, padSemWire_sem, SemWire.lift, padBool]
        by_cases hlt : idx.val % Wst < w
        · simp only [hlt, ↓reduceDIte]
          exact argSemWire_sem _ (Fin.succ ⟨idx.val / Wst - 2, hltSub⟩) ⟨idx.val % Wst, hlt⟩ a
        · simp only [hlt, ↓reduceDIte]; dsimp only [decodeEnv, tailEnv]; rw [natBit_decodeBits]
          simp only [hlt, ↓reduceDIte]

private theorem lrn_bndIn_sem {k w : Nat} {b b1 : CircuitBuilder ((k + 1) * w)}
    (hpref0 : ∃ suf, b.gates = (CircuitBuilder.empty ((k + 1) * w)).gates ++ suf)
    (hpref1 : ∃ suf, b1.gates = b.gates ++ suf)
    (prefW : Fin w → SemWire b) (a : Assignment ((k + 1) * w)) (cur : Nat)
    (hpref_dec : decodeBits (fun i : Fin w => (prefW i).sem a) = cur) :
    (fun idx : Fin ((k + 1) * w) => (lrnBndInW hpref0 hpref1 prefW idx).sem a) =
      lrnBndAssign cur (tailEnv (decodeEnv w a)) := by
  funext idx; dsimp only [lrnBndInW, packVecs, lrnBndAssign, consVec]
  by_cases hw : w = 0
  · exact False.elim (by subst hw; exact Nat.not_lt_zero _ idx.isLt)
  · have hblkLt : idx.val / w < k + 1 := Nat.div_lt_of_lt_mul (Nat.mul_comm (k + 1) w ▸ idx.isLt)
    simp only [hw, ↓reduceDIte]
    by_cases h0 : idx.val / w = 0
    · have hdiv : (⟨idx.val / w, hblkLt⟩ : Fin (k + 1)) = 0 := Fin.ext h0
      rw [hdiv]; simp only [h0, ↓reduceDIte, Fin.cases_zero, SemWire.lift, ← hpref_dec,
        natBit_decodeBits, Nat.mod_lt _ (Nat.pos_of_ne_zero hw)]
    · have hge : 1 ≤ idx.val / w := Nat.pos_of_ne_zero h0
      have hltSub : idx.val / w - 1 < k := Nat.sub_lt_left_of_lt_add hge (Nat.add_comm k 1 ▸ hblkLt)
      have hdiv : (⟨idx.val / w, hblkLt⟩ : Fin (k + 1)) =
          Fin.succ ⟨idx.val / w - 1, hltSub⟩ :=
        Fin.ext (by dsimp only [Fin.val_succ, Fin.val_mk]; have := Nat.sub_add_cancel hge; omega)
      rw [hdiv]; simp only [h0, ↓reduceDIte, Fin.cases_succ, SemWire.lift]
      have hys : tailEnv (decodeEnv w a) ⟨idx.val / w - 1, hltSub⟩ =
          decodeEnv w a (Fin.succ ⟨idx.val / w - 1, hltSub⟩) := rfl
      rw [hys]
      exact argSemWire_sem _ (Fin.succ ⟨idx.val / w - 1, hltSub⟩)
        ⟨idx.val % w, Nat.mod_lt _ (Nat.pos_of_ne_zero hw)⟩ a

private theorem lrn_mxRaw_dec {Wst0 Wst1 : Nat} (cur : Nat) (p0 : Bool)
    (st0B : Fin Wst0 → Bool) (st1B : Fin Wst1 → Bool)
    (rawB : Fin (max Wst0 Wst1) → Bool)
    (hp0 : p0 = decide (cur % 2 = 1))
    (hraw : ∀ j : Fin (max Wst0 Wst1), rawB j =
      if p0 then padBool st1B j.val else padBool st0B j.val) :
    decodeBits rawB = if cur % 2 = 0 then decodeBits st0B else decodeBits st1B := by
  let Wraw := max Wst0 Wst1
  apply eq_of_natBit_eq; intro t
  rw [natBit_decodeBits]
  by_cases ht : t < Wraw
  · simp only [ht, ↓reduceDIte, hraw ⟨t, ht⟩, hp0]
    by_cases heven : cur % 2 = 0
    · simp only [heven, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte,
        natBit_decodeBits, padBool]
      dsimp only [Wraw] at ht; by_cases hs0t : t < Wst0 <;> simp only [ht, hs0t, ↓reduceDIte]
    · have hodd : cur % 2 = 1 := by omega
      simp only [hodd, Nat.one_ne_zero, decide_true, ↓reduceIte, natBit_decodeBits, padBool]
      dsimp only [Wraw] at ht; by_cases hs1t : t < Wst1 <;> simp only [ht, hs1t, ↓reduceDIte]
  · dsimp only [Wraw] at ht; simp only [ht, ↓reduceDIte]; symm
    by_cases heven : cur % 2 = 0 <;>
      simp only [heven, ↓reduceIte, natBit_decodeBits, show ¬(t < Wst0) by omega, show ¬(t < Wst1) by omega,
        ↓reduceDIte]

private theorem lrn_stIn_wf {k w Wst Wout M : Nat} {b b1 : CircuitBuilder ((k + 1) * w)}
    (hpref0 : ∃ suf, b.gates = (CircuitBuilder.empty ((k + 1) * w)).gates ++ suf)
    (hpref1 : ∃ suf, b1.gates = b.gates ++ suf)
    (prefW : Fin w → SemWire b) (vPrev : Fin Wout → SemWire b)
    {inF inNeg : Fin ((k + 1) * w) → FregeFormula M} {g : Nat → FregeFormula M}
    {prefF : Fin w → FregeFormula M}
    (hprefEq : (fun v : Fin w => wireFormula inF inNeg g (prefW v).wire) = prefF) :
    (fun v : Fin ((k + 2) * Wst) =>
        wireFormula inF inNeg g (lrnStInW (Wst := Wst) hpref0 hpref1 prefW vPrev v).wire) =
      packVecsF (consVec (m := k + 1) (w := Wst) (fun r : Fin Wst => vecPadF prefF r.val)
        (consVec (m := k) (w := Wst)
          (fun r : Fin Wst => vecPadF (fun r => wireFormula inF inNeg g (vPrev r).wire) r.val)
          (fun (i : Fin k) (r : Fin Wst) => vecPadF (argVecF inF i.succ) r.val))) := by
  rw [show lrnStInW (Wst := Wst) hpref0 hpref1 prefW vPrev = packVecs _ from rfl, wireFormula_packVecs]
  congr 1; funext blk r; dsimp only [consVec]
  cases blk using Fin.cases with
  | zero =>
      simp only [Fin.cases_zero, wireFormula_padSemWire, SemWire.lift]
      exact congrArg (fun f => vecPadF f r.val) hprefEq
  | succ blk1 =>
      cases blk1 using Fin.cases with
      | zero => simp only [Fin.cases_succ, Fin.cases_zero, wireFormula_padSemWire, SemWire.lift]
      | succ i => simp only [Fin.cases_succ, wireFormula_padSemWire, SemWire.lift]; rfl

private theorem lrn_bndIn_wf {k w M : Nat} {b b1 : CircuitBuilder ((k + 1) * w)}
    (hpref0 : ∃ suf, b.gates = (CircuitBuilder.empty ((k + 1) * w)).gates ++ suf)
    (hpref1 : ∃ suf, b1.gates = b.gates ++ suf)
    (prefW : Fin w → SemWire b)
    {inF inNeg : Fin ((k + 1) * w) → FregeFormula M} {g : Nat → FregeFormula M}
    {prefF : Fin w → FregeFormula M}
    (hprefEq : (fun v : Fin w => wireFormula inF inNeg g (prefW v).wire) = prefF) :
    (fun v : Fin ((k + 1) * w) => wireFormula inF inNeg g (lrnBndInW hpref0 hpref1 prefW v).wire) =
      packVecsF (consVec (m := k) (w := w) prefF (fun i => argVecF inF i.succ)) := by
  rw [show lrnBndInW hpref0 hpref1 prefW = packVecs _ from rfl, wireFormula_packVecs]
  congr 1; funext blk r; dsimp only [consVec]
  cases blk using Fin.cases with
  | zero => simp only [Fin.cases_zero, SemWire.lift]; exact congrFun hprefEq r
  | succ i => simp only [Fin.cases_succ, SemWire.lift]; rfl

private theorem lrn_min_bit {Wout : Nat} (rawV bndV : Nat) (r : Fin Wout) :
    (if decide (rawV ≤ bndV) = true then natBit rawV r.val else natBit bndV r.val) =
      natBit (Nat.min rawV bndV) r.val := by
  by_cases hcmp : rawV ≤ bndV
  · simp only [hcmp, decide_true, ↓reduceIte, Nat.min_eq_left]
  · simp only [hcmp, decide_false, Bool.false_eq_true, ↓reduceIte,
      Nat.min_eq_right (Nat.le_of_not_ge hcmp)]

private structure LrnStageBundle {k w Wst Wst0 Wst1 Wbnd Wout : Nat}
    (C_st0 : MultiCircuit ((k + 2) * Wst) Wst0) (C_st1 : MultiCircuit ((k + 2) * Wst) Wst1)
    (C_bnd : MultiCircuit ((k + 1) * w) Wbnd)
    (b : CircuitBuilder ((k + 1) * w)) (v0 vPrev : Fin Wout → SemWire b) (shift : Nat) where
  builder : CircuitBuilder ((k + 1) * w)
  lay : LrnStageLayout
  outs : Fin Wout → SemWire builder
  pref : ∃ suf, builder.gates = b.gates ++ suf
  len_le : builder.gates.length ≤ b.gates.length +
    (2 * w + ((k + 2) * Wst + C_st0.gates.length) + ((k + 2) * Wst + C_st1.gates.length) +
      ((k + 1) * w + C_bnd.gates.length) + 31 * max (max Wst0 Wst1) Wout + 6)
  sem_eq : ∀ (a : Assignment ((k + 1) * w)) (r : Fin Wout),
    let x0 := decodeEnv w a ⟨0, Nat.succ_pos k⟩
    let ys := tailEnv (decodeEnv w a)
    let cur := x0 / 2 ^ shift
    let baseV := decodeBits (fun i : Fin Wout => (v0 i).sem a)
    let prevV := decodeBits (fun i : Fin Wout => (vPrev i).sem a)
    let evalStep {Wres : Nat} (C_s : MultiCircuit ((k + 2) * Wst) Wres) : Nat :=
      decodeBits (fun i => C_s.evalAssign (lrnStepAssign cur prevV ys) i)
    let evalBnd : Nat := decodeBits (fun i : Fin Wbnd => C_bnd.evalAssign (lrnBndAssign cur ys) i)
    (outs r).sem a =
      natBit (if cur = 0 then baseV
        else Nat.min (if cur % 2 = 0 then evalStep C_st0 else evalStep C_st1) evalBnd) r.val
  hasGates_spec : ∀ {M : Nat} {hyps : List (FregeFormula M)}
    {inF inNeg : Fin ((k + 1) * w) → FregeFormula M} {g : Nat → FregeFormula M},
    HasGates hyps builder.gates inF inNeg g →
    LrnStageHasGates C_st0 C_st1 C_bnd hyps lay
      (argVecF inF ⟨0, Nat.succ_pos k⟩) (fun i => argVecF inF i.succ) shift
      (fun r => wireFormula inF inNeg g (v0 r).wire)
      (fun r => wireFormula inF inNeg g (vPrev r).wire)
      (fun r => wireFormula inF inNeg g (outs r).wire) g

private def mkLrnStageBundle {k w Wst Wst0 Wst1 Wbnd Wout : Nat}
    (C_st0 : MultiCircuit ((k + 2) * Wst) Wst0) (hSt0 : C_st0.WellFormed)
    (C_st1 : MultiCircuit ((k + 2) * Wst) Wst1) (hSt1 : C_st1.WellFormed)
    (C_bnd : MultiCircuit ((k + 1) * w) Wbnd) (hBnd : C_bnd.WellFormed)
    (b : CircuitBuilder ((k + 1) * w))
    (hpref0 : ∃ suf, b.gates = (CircuitBuilder.empty ((k + 1) * w)).gates ++ suf)
    (v0 vPrev : Fin Wout → SemWire b) (shift : Nat) (hWbnd : Wbnd ≤ Wout) :
    LrnStageBundle C_st0 C_st1 C_bnd b v0 vPrev shift := by
  let Wraw := max Wst0 Wst1
  let prefW : Fin w → SemWire b := shiftSemVec
    (fun r => (argSemWire (k := k + 1) (CircuitBuilder.empty ((k + 1) * w)) ⟨0, Nat.succ_pos k⟩ r).lift hpref0)
    shift
  let sNz := mkSub b prefW (nzCircuit w).1 (nzCircuit w).2.1.1
  let stInW := lrnStInW (Wst := Wst) hpref0 sNz.pref prefW vPrev
  let sSt0 := mkSub sNz.builder stInW C_st0 hSt0
  let sSt1 := mkSub sSt0.builder (fun v => (stInW v).lift sSt0.pref) C_st1 hSt1
  let hp1 := pref_trans sNz.pref (pref_trans sSt0.pref sSt1.pref)
  let bndInW := lrnBndInW hpref0 hp1 prefW
  let sBnd := mkSub sSt1.builder bndInW C_bnd hBnd
  let hp2 := pref_trans hp1 sBnd.pref
  let mxRawInW : Fin (1 + Wraw + Wraw) → SemWire sBnd.builder := fun idx =>
    if idx.val = 0 then (padSemWire prefW 0).lift hp2
    else if idx.val < 1 + Wraw then padSemWire (fun r => (sSt1.outs r).lift sBnd.pref) (idx.val - 1)
    else padSemWire (fun r => (sSt0.outs r).lift (pref_trans sSt1.pref sBnd.pref)) (idx.val - (1 + Wraw))
  let sMxRaw := mkSub sBnd.builder mxRawInW (muxVecCircuit Wraw).1 (muxVecCircuit Wraw).2.1.1
  let leInW : Fin (Wraw + Wbnd) → SemWire sMxRaw.builder := fun idx =>
    if h : idx.val < Wraw then sMxRaw.outs ⟨idx.val, h⟩
    else (sBnd.outs ⟨idx.val - Wraw, by omega⟩).lift sMxRaw.pref
  let sLe := mkSub sMxRaw.builder leInW (vecLeCircuit Wraw Wbnd).1 (vecLeCircuit Wraw Wbnd).2.1.1
  let mxMinInW : Fin (1 + Wout + Wout) → SemWire sLe.builder := fun idx =>
    if idx.val = 0 then sLe.outs ⟨0, Nat.one_pos⟩
    else if idx.val < 1 + Wout then padSemWire (fun r => (sMxRaw.outs r).lift sLe.pref) (idx.val - 1)
    else padSemWire (fun r => (sBnd.outs r).lift (pref_trans sMxRaw.pref sLe.pref)) (idx.val - (1 + Wout))
  let sMxMin := mkSub sLe.builder mxMinInW (muxVecCircuit Wout).1 (muxVecCircuit Wout).2.1.1
  let hpAll := pref_trans hp2 (pref_trans sMxRaw.pref (pref_trans sLe.pref sMxMin.pref))
  let mxNzInW : Fin (1 + Wout + Wout) → SemWire sMxMin.builder := fun idx =>
    if h0 : idx.val = 0 then (sNz.outs ⟨0, Nat.one_pos⟩).lift
      (pref_trans sSt0.pref (pref_trans sSt1.pref (pref_trans sBnd.pref
        (pref_trans sMxRaw.pref (pref_trans sLe.pref sMxMin.pref)))))
    else if h1 : idx.val < 1 + Wout then sMxMin.outs ⟨idx.val - 1, by omega⟩
    else (v0 ⟨idx.val - (1 + Wout), by omega⟩).lift hpAll
  let sMxNz := mkSub sMxMin.builder mxNzInW (muxVecCircuit Wout).1 (muxVecCircuit Wout).2.1.1
  let curLay : LrnStageLayout :=
    ⟨b.gates.length, sNz.builder.gates.length, sSt0.builder.gates.length, sSt1.builder.gates.length,
     sBnd.builder.gates.length, sMxRaw.builder.gates.length, sLe.builder.gates.length, sMxMin.builder.gates.length⟩
  refine ⟨sMxNz.builder, curLay, sMxNz.outs, pref_trans hpAll sMxNz.pref, ?_, fun a r => ?_,
    fun {M hyps inF inNeg g} h => ?_⟩
  · have h1 := sNz.len_eq
    have h2 := sSt0.len_eq
    have h3 := sSt1.len_eq
    have h4 := sBnd.len_eq
    have h5 := sMxRaw.len_eq
    have h6 := sLe.len_eq
    have h7 := sMxMin.len_eq
    have h8 := sMxNz.len_eq
    have c1 := (nzCircuit w).2.1.2.1
    have c2 := (muxVecCircuit Wraw).2.1.2.1
    have c3 := (vecLeCircuit Wraw Wbnd).2.1.2.1
    have c4 := (muxVecCircuit Wout).2.1.2.1
    omega
  · simp only [sMxNz.sem_eq, (muxVecCircuit Wout).2.1.2.2]
    let cur := decodeEnv w a ⟨0, Nat.succ_pos k⟩ / 2 ^ shift
    let baseV := decodeBits (fun i : Fin Wout => (v0 i).sem a)
    let prevV := decodeBits (fun i : Fin Wout => (vPrev i).sem a)
    have hpref_dec : decodeBits (fun i : Fin w => (prefW i).sem a) = cur := lrn_pref_decode hpref0 shift a
    have hnz_sem : (mxNzInW ⟨0, by omega⟩).sem a = decide (cur ≠ 0) := by
      simp only [mxNzInW, ↓reduceDIte, SemWire.lift, sNz.sem_eq, (nzCircuit w).2.1.2.2, hpref_dec]
    have hstIn_eq := lrn_stIn_sem (Wst := Wst) hpref0 sNz.pref prefW vPrev a cur hpref_dec
    have hbndIn_eq := lrn_bndIn_sem hpref0 hp1 prefW a cur hpref_dec
    rw [hnz_sem]
    change _ = natBit (if cur = 0 then baseV else Nat.min
      (if cur % 2 = 0 then decodeBits (fun i => C_st0.evalAssign (lrnStepAssign cur prevV _) i)
       else decodeBits (fun i => C_st1.evalAssign (lrnStepAssign cur prevV _) i))
      (decodeBits (fun i => C_bnd.evalAssign (lrnBndAssign cur _) i))) r.val
    by_cases hcz : cur = 0
    · simp only [hcz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      simp only [mxNzInW, show 1 + Wout + r.val ≠ 0 by omega, show ¬(1 + Wout + r.val < 1 + Wout) by omega,
        ↓reduceDIte, SemWire.lift]
      rw [show (⟨1 + Wout + r.val - (1 + Wout), by omega⟩ : Fin Wout) = r from
        Fin.ext (Nat.add_sub_cancel_left (1 + Wout) r.val)]
      dsimp only [baseV]; rw [natBit_decodeBits]; simp only [r.isLt, ↓reduceDIte]
    · simp only [hcz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      simp only [mxNzInW, show 1 + r.val ≠ 0 by omega, show 1 + r.val < 1 + Wout by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left, sMxMin.sem_eq, (muxVecCircuit Wout).2.1.2.2]
      have hp0 : ((padSemWire prefW 0).lift hp2).sem a = decide (cur % 2 = 1) := by
        dsimp only [SemWire.lift]; rw [padSemWire_sem, ← hpref_dec]
        have hbit := natBit_decodeBits (fun i : Fin w => (prefW i).sem a) 0
        simp only [padBool] at hbit ⊢; simpa only [natBit, Nat.pow_zero, Nat.div_one] using hbit.symm
      have hraw_dec : decodeBits (fun i : Fin Wraw => (sMxRaw.outs i).sem a) =
          if cur % 2 = 0 then decodeBits (fun i => C_st0.evalAssign (fun idx => (stInW idx).sem a) i)
          else decodeBits (fun i => C_st1.evalAssign (fun idx => (stInW idx).sem a) i) :=
        lrn_mxRaw_dec cur (((padSemWire prefW 0).lift hp2).sem a)
          (fun i : Fin Wst0 => (sSt0.outs i).sem a)
          (fun i : Fin Wst1 => (sSt1.outs i).sem a)
          (fun i : Fin Wraw => (sMxRaw.outs i).sem a) hp0 (fun j => by
            simp only [sMxRaw.sem_eq, (muxVecCircuit Wraw).2.1.2.2]
            simp only [mxRawInW, show 1 + j.val ≠ 0 by omega, show 1 + j.val < 1 + Wraw by omega,
              show 1 + Wraw + j.val ≠ 0 by omega, show ¬(1 + Wraw + j.val < 1 + Wraw) by omega,
              ↓reduceIte, Nat.add_sub_cancel_left, padSemWire_sem, SemWire.lift])
      have hle_sem : (mxMinInW ⟨0, by omega⟩).sem a =
          decide (decodeBits (fun i : Fin Wraw => (sMxRaw.outs i).sem a) ≤
            decodeBits (fun i : Fin Wbnd => (sBnd.outs i).sem a)) := by
        simp only [mxMinInW, ↓reduceIte, sLe.sem_eq, (vecLeCircuit Wraw Wbnd).2.1.2.2]
        congr 2
        · congr 1; funext i; simp [leInW, i.isLt]
        · congr 1; funext i; simp [leInW, show ¬(Wraw + i.val < Wraw) by omega, SemWire.lift]
      have h1m : (mxMinInW ⟨1 + r.val, by omega⟩).sem a =
          natBit (decodeBits (fun i : Fin Wraw => (sMxRaw.outs i).sem a)) r.val := by
        simp only [mxMinInW, show 1 + r.val ≠ 0 by omega, show 1 + r.val < 1 + Wout by omega,
          ↓reduceIte, Nat.add_sub_cancel_left, padSemWire_sem, SemWire.lift, natBit_decodeBits, padBool]
      have h2m : (mxMinInW ⟨1 + Wout + r.val, by omega⟩).sem a =
          natBit (decodeBits (fun i : Fin Wbnd => (sBnd.outs i).sem a)) r.val := by
        simp only [mxMinInW, show 1 + Wout + r.val ≠ 0 by omega, show ¬(1 + Wout + r.val < 1 + Wout) by omega,
          ↓reduceIte, Nat.add_sub_cancel_left, padSemWire_sem, SemWire.lift, natBit_decodeBits, padBool]
      have hbnd_dec : decodeBits (fun i : Fin Wbnd => (sBnd.outs i).sem a) =
          decodeBits (fun i : Fin Wbnd => C_bnd.evalAssign (lrnBndAssign cur (tailEnv (decodeEnv w a))) i) :=
        congrArg (fun fn => decodeBits (fun i : Fin Wbnd => C_bnd.evalAssign fn i)) hbndIn_eq
      rw [hle_sem, h1m, h2m, hraw_dec, hstIn_eq, hbnd_dec]
      exact lrn_min_bit _ _ r
  · have hGMxMin := h.ofPrefix sMxNz.pref
    have hGLe := hGMxMin.ofPrefix sMxMin.pref
    have hGMxRaw := hGLe.ofPrefix sLe.pref
    have hGBnd := hGMxRaw.ofPrefix sMxRaw.pref
    have hGSt1 := hGBnd.ofPrefix sBnd.pref
    have hGSt0 := hGSt1.ofPrefix sSt1.pref
    have hGNz := hGSt0.ofPrefix sSt0.pref
    have ⟨hgNz, hoNz⟩ := hGNz.ofMkSub (nzCircuit w).2.1.1
    have ⟨hgSt0, hoSt0⟩ := hGSt0.ofMkSub hSt0
    have ⟨hgSt1, hoSt1⟩ := hGSt1.ofMkSub hSt1
    have ⟨hgBnd, hoBnd⟩ := hGBnd.ofMkSub hBnd
    have ⟨hgMxRaw, hoMxRaw⟩ := hGMxRaw.ofMkSub (muxVecCircuit Wraw).2.1.1
    have ⟨hgLe, hoLe⟩ := hGLe.ofMkSub (vecLeCircuit Wraw Wbnd).2.1.1
    have ⟨hgMxMin, hoMxMin⟩ := hGMxMin.ofMkSub (muxVecCircuit Wout).2.1.1
    have ⟨hgMxNz, hoMxNz⟩ := h.ofMkSub (muxVecCircuit Wout).2.1.1
    let wf := mkLrnStageWires C_st0 C_st1 C_bnd curLay (argVecF inF ⟨0, Nat.succ_pos k⟩)
      (fun i => argVecF inF i.succ) shift (fun r => wireFormula inF inNeg g (v0 r).wire)
      (fun r => wireFormula inF inNeg g (vPrev r).wire) g
    have hprefEq : (fun v : Fin w => wireFormula inF inNeg g (prefW v).wire) = wf.prefF := by
      funext v; dsimp only [prefW, shiftSemVec, wf, mkLrnStageWires, shiftVecF]
      rw [wireFormula_padSemWire]; rfl
    have hstInEq : (fun v : Fin ((k + 2) * Wst) => wireFormula inF inNeg g (stInW v).wire) = wf.stInF :=
      lrn_stIn_wf hpref0 sNz.pref prefW vPrev hprefEq
    have hbndInEq : (fun v : Fin ((k + 1) * w) => wireFormula inF inNeg g (bndInW v).wire) = wf.bndInF :=
      lrn_bndIn_wf hpref0 hp1 prefW hprefEq
    rw [hprefEq] at hgNz hoNz
    have hst1Lift : (fun v => wireFormula inF inNeg g ((stInW v).lift sSt0.pref).wire) =
        (fun v => wireFormula inF inNeg g (stInW v).wire) := rfl
    rw [hst1Lift] at hgSt1 hoSt1
    rw [hstInEq] at hgSt0 hoSt0 hgSt1 hoSt1
    rw [hbndInEq] at hgBnd hoBnd
    have hmxRawEq : (fun v : Fin (1 + Wraw + Wraw) => wireFormula inF inNeg g (mxRawInW v).wire) =
        wf.mxRawIn := by
      funext idx; dsimp only [mxRawInW, Wraw, wf, mkLrnStageWires]
      by_cases h0 : idx.val = 0
      · simp only [h0, ↓reduceIte, SemWire.lift]; rw [wireFormula_padSemWire, hprefEq]; rfl
      · by_cases h1 : idx.val < 1 + max Wst0 Wst1 <;>
          (simp only [h0, h1, ↓reduceIte, SemWire.lift]; rw [wireFormula_padSemWire]; congr 1; funext r)
        · exact hoSt1 r
        · exact hoSt0 r
    rw [hmxRawEq] at hgMxRaw hoMxRaw
    have hleEq : (fun v : Fin (Wraw + Wbnd) => wireFormula inF inNeg g (leInW v).wire) = wf.leIn := by
      funext idx; dsimp only [leInW, Wraw, wf, mkLrnStageWires]
      by_cases h1 : idx.val < max Wst0 Wst1 <;> simp only [h1, ↓reduceDIte]
      · exact hoMxRaw _
      · exact hoBnd _
    rw [hleEq] at hgLe hoLe
    have hmxMinEq : (fun v : Fin (1 + Wout + Wout) => wireFormula inF inNeg g (mxMinInW v).wire) =
        wf.mxMinIn := by
      funext idx; dsimp only [mxMinInW, wf, mkLrnStageWires]
      by_cases h0 : idx.val = 0
      · simp only [h0, ↓reduceIte]; exact hoLe ⟨0, Nat.one_pos⟩
      · by_cases h1 : idx.val < 1 + Wout <;>
          (simp only [h0, h1, ↓reduceIte, SemWire.lift]
           rw [wireFormula_padSemWire]
           congr 1
           funext r)
        · exact hoMxRaw r
        · exact hoBnd r
    rw [hmxMinEq] at hgMxMin hoMxMin
    have hmxNzEq : (fun v : Fin (1 + Wout + Wout) => wireFormula inF inNeg g (mxNzInW v).wire) =
        wf.mxNzIn := by
      funext idx; dsimp only [mxNzInW, wf, mkLrnStageWires]
      by_cases h0 : idx.val = 0
      · simp only [h0, ↓reduceDIte]; exact hoNz ⟨0, Nat.one_pos⟩
      · by_cases h1 : idx.val < 1 + Wout <;> simp only [h0, h1, ↓reduceDIte]
        · exact hoMxMin _
        · rfl
    rw [hmxNzEq] at hgMxNz hoMxNz
    exact ⟨hgNz, hgSt0, hgSt1, hgBnd, hgMxRaw, hgLe, hgMxMin, hgMxNz, hoMxNz⟩

private def lrnBaseSub {k w Wbase : Nat} (C_base : MultiCircuit (k * w) Wbase) (hBase : C_base.WellFormed) :=
  mkSub (CircuitBuilder.empty ((k + 1) * w))
    (packVecs (fun (i : Fin k) (r : Fin w) => argSemWire (k := k + 1) (CircuitBuilder.empty ((k + 1) * w)) i.succ r))
    C_base hBase

private structure LrnIterData {k w Wbase Wout : Nat}
    (C_base : MultiCircuit (k * w) Wbase) (hBase : C_base.WellFormed) (cnt : Nat) where
  builder : CircuitBuilder ((k + 1) * w)
  stLays : Fin cnt → LrnStageLayout
  vals : Fin (cnt + 1) → Fin Wout → SemWire builder
  pref : ∃ suf, builder.gates = (lrnBaseSub C_base hBase).builder.gates ++ suf
  v0_wire : ∀ r : Fin Wout, (vals 0 r).wire = (padSemWire (lrnBaseSub C_base hBase).outs r.val).wire

private def lrnIter {k w Wbase Wst Wst0 Wst1 Wbnd Wout : Nat}
    (C_base : MultiCircuit (k * w) Wbase) (hBase : C_base.WellFormed)
    (C_st0 : MultiCircuit ((k + 2) * Wst) Wst0) (hSt0 : C_st0.WellFormed)
    (C_st1 : MultiCircuit ((k + 2) * Wst) Wst1) (hSt1 : C_st1.WellFormed)
    (C_bnd : MultiCircuit ((k + 1) * w) Wbnd) (hBnd : C_bnd.WellFormed)
    (hWbnd : Wbnd ≤ Wout) :
    (cnt : Nat) → LrnIterData (Wout := Wout) C_base hBase cnt
  | 0 =>
      let sBase := lrnBaseSub C_base hBase
      { builder := sBase.builder, stLays := Fin.elim0
        vals := fun _ r => padSemWire sBase.outs r.val
        pref := ⟨[], (List.append_nil _).symm⟩, v0_wire := fun _ => rfl }
  | cnt + 1 =>
      let prev := lrnIter C_base hBase C_st0 hSt0 C_st1 hSt1 C_bnd hBnd hWbnd cnt
      let sBase := lrnBaseSub C_base hBase
      let st := mkLrnStageBundle C_st0 hSt0 C_st1 hSt1 C_bnd hBnd prev.builder (pref_trans sBase.pref prev.pref)
        (prev.vals 0) (prev.vals (Fin.last cnt)) (w - (cnt + 1)) hWbnd
      { builder := st.builder
        stLays := Fin.snoc prev.stLays st.lay
        vals := Fin.snoc (α := fun _ => Fin Wout → SemWire st.builder)
          (fun j r => (prev.vals j r).lift st.pref) st.outs
        pref := pref_trans prev.pref st.pref
        v0_wire := fun r => by
          rw [show (0 : Fin (cnt + 2)) = (0 : Fin (cnt + 1)).castSucc from rfl, Fin.snoc_castSucc]
          exact prev.v0_wire r }

private theorem decodeBits_eq_of_natBit {W : Nat} {f : Fin W → Bool} {v : Nat}
    (hv : v < 2 ^ W) (h : ∀ r : Fin W, f r = natBit v r.val) : decodeBits f = v := by
  apply eq_of_natBit_eq; intro t; rw [natBit_decodeBits]
  by_cases ht : t < W
  · simp only [ht, ↓reduceDIte, h ⟨t, ht⟩]
  · simp only [ht, ↓reduceDIte]; symm
    simp [natBit, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt ht)))]

private abbrev LrnIterSemSpec {k w Wbase Wst Wst0 Wst1 Wbnd Wout cnt : Nat}
    (C_base : MultiCircuit (k * w) Wbase) (C_st0 : MultiCircuit ((k + 2) * Wst) Wst0)
    (C_st1 : MultiCircuit ((k + 2) * Wst) Wst1) (C_bnd : MultiCircuit ((k + 1) * w) Wbnd)
    {b : CircuitBuilder ((k + 1) * w)} (vals : Fin (cnt + 1) → Fin Wout → SemWire b) : Prop :=
  ∀ (a : Assignment ((k + 1) * w)) (j : Fin (cnt + 1)) (r : Fin Wout),
    let x0 := decodeEnv w a ⟨0, Nat.succ_pos k⟩
    let ys := tailEnv (decodeEnv w a)
    let baseV := decodeBits (fun i : Fin Wbase =>
      C_base.evalAssign (fun idx =>
        (packVecs (fun i r => argSemWire (k := k + 1) (CircuitBuilder.empty ((k + 1) * w)) i.succ r) idx).sem a) i)
    let evalStep {Wres : Nat} (C_s : MultiCircuit ((k + 2) * Wst) Wres) (cur prev : Nat) : Nat :=
      decodeBits (fun i => C_s.evalAssign (lrnStepAssign cur prev ys) i)
    let evalBnd (cur : Nat) : Nat := decodeBits (fun i : Fin Wbnd => C_bnd.evalAssign (lrnBndAssign cur ys) i)
    (vals j r).sem a =
      natBit (evalLRN baseV (evalStep C_st0) (evalStep C_st1) evalBnd (x0 / 2 ^ (w - j.val))) r.val

private abbrev LrnIterHgSpec {k w Wst Wst0 Wst1 Wbnd Wout cnt : Nat}
    (C_st0 : MultiCircuit ((k + 2) * Wst) Wst0) (C_st1 : MultiCircuit ((k + 2) * Wst) Wst1)
    (C_bnd : MultiCircuit ((k + 1) * w) Wbnd)
    {b : CircuitBuilder ((k + 1) * w)} (stLays : Fin cnt → LrnStageLayout)
    (vals : Fin (cnt + 1) → Fin Wout → SemWire b) : Prop :=
  ∀ {M : Nat} {hyps : List (FregeFormula M)}
    {inF inNeg : Fin ((k + 1) * w) → FregeFormula M} {g : Nat → FregeFormula M},
    HasGates hyps b.gates inF inNeg g → ∀ j : Fin cnt,
      LrnStageHasGates C_st0 C_st1 C_bnd hyps (stLays j)
        (argVecF inF ⟨0, Nat.succ_pos k⟩) (fun i => argVecF inF i.succ) (w - (j.val + 1))
        (fun r => wireFormula inF inNeg g (vals 0 r).wire)
        (fun r => wireFormula inF inNeg g (vals j.castSucc r).wire)
        (fun r => wireFormula inF inNeg g (vals j.succ r).wire) g

private theorem lrnIter_succ_sem {k w Wbase Wst Wst0 Wst1 Wbnd Wout cnt : Nat}
    {C_base : MultiCircuit (k * w) Wbase} {hBase : C_base.WellFormed}
    {C_st0 : MultiCircuit ((k + 2) * Wst) Wst0} {C_st1 : MultiCircuit ((k + 2) * Wst) Wst1}
    {C_bnd : MultiCircuit ((k + 1) * w) Wbnd}
    (hWbase : Wbase ≤ Wout) (hWbnd : Wbnd ≤ Wout) (hcnt : cnt + 1 ≤ w)
    (prev : LrnIterData (Wout := Wout) C_base hBase cnt)
    (hprevSem : LrnIterSemSpec C_base C_st0 C_st1 C_bnd prev.vals)
    (st : LrnStageBundle C_st0 C_st1 C_bnd prev.builder (prev.vals 0) (prev.vals (Fin.last cnt)) (w - (cnt + 1))) :
    LrnIterSemSpec C_base C_st0 C_st1 C_bnd
      (Fin.snoc (α := fun _ => Fin Wout → SemWire st.builder)
        (fun j r => (prev.vals j r).lift st.pref) st.outs) := by
  intro a j r
  let x0 := decodeEnv w a ⟨0, Nat.succ_pos k⟩
  let ys := tailEnv (decodeEnv w a)
  let baseV := decodeBits (fun i : Fin Wbase =>
    C_base.evalAssign (fun idx =>
      (packVecs (fun i r => argSemWire (k := k + 1) (CircuitBuilder.empty ((k + 1) * w)) i.succ r) idx).sem a) i)
  let evalStep {Wres : Nat} (C_s : MultiCircuit ((k + 2) * Wst) Wres) (cur prev : Nat) : Nat :=
    decodeBits (fun i => C_s.evalAssign (lrnStepAssign cur prev ys) i)
  let evalBnd (cur : Nat) : Nat := decodeBits (fun i : Fin Wbnd => C_bnd.evalAssign (lrnBndAssign cur ys) i)
  refine Fin.lastCases ?_ (fun j0 => ?_) j
  · rw [Fin.snoc_last, st.sem_eq]
    let cur := x0 / 2 ^ (w - (cnt + 1))
    let prevIdx := x0 / 2 ^ (w - cnt)
    have hcur_div : cur / 2 = prevIdx := by
      dsimp only [cur, prevIdx]; rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      rw [Nat.succ_eq_add_one, show w - (cnt + 1) + 1 = w - cnt by omega]
    have hbase_dec : decodeBits (fun i : Fin Wout => (prev.vals 0 i).sem a) = baseV := by
      refine decodeBits_eq_of_natBit
        (Nat.lt_of_lt_of_le (decodeBits_lt _) (Nat.pow_le_pow_right (by omega) hWbase)) (fun t => ?_)
      have h0 := hprevSem a 0 t
      have hdiv0 : x0 / 2 ^ (w - (0 : Fin (cnt + 1)).val) = 0 := by
        simp only [Fin.val_zero, Nat.sub_zero]; exact Nat.div_eq_of_lt (decodeBits_lt _)
      dsimp only at h0; rw [hdiv0, evalLRN] at h0; exact h0
    have hprev_dec : decodeBits (fun i : Fin Wout => (prev.vals (Fin.last cnt) i).sem a) =
        evalLRN baseV (evalStep C_st0) (evalStep C_st1) evalBnd prevIdx := by
      refine decodeBits_eq_of_natBit ?_ (fun t => by
        simpa only [Fin.val_last] using hprevSem a (Fin.last cnt) t)
      cases prevIdx with
      | zero => rw [evalLRN]; exact Nat.lt_of_lt_of_le (decodeBits_lt _) (Nat.pow_le_pow_right (by omega) hWbase)
      | succ m =>
          rw [evalLRN]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
            (Nat.lt_of_lt_of_le (decodeBits_lt _) (Nat.pow_le_pow_right (by omega) hWbnd))
    rw [hbase_dec, hprev_dec]
    dsimp only; rw [Fin.val_last (cnt + 1), show x0 / 2 ^ (w - (cnt + 1)) = cur from rfl]
    cases hcur : cur with
    | zero => simp only [↓reduceIte, evalLRN]; rfl
    | succ m =>
        have hm_div : (m + 1) / 2 = prevIdx := by rw [← hcur]; exact hcur_div
        simp only [Nat.succ_ne_zero, ↓reduceIte, evalLRN, hm_div, evalStep, evalBnd, ys]; rfl
  · rw [Fin.snoc_castSucc]; simp only [SemWire.lift, Fin.val_castSucc]
    exact hprevSem a j0 r

private theorem lrnIter_succ_hasGates {k w Wbase Wst Wst0 Wst1 Wbnd Wout cnt : Nat}
    {C_base : MultiCircuit (k * w) Wbase} {hBase : C_base.WellFormed}
    {C_st0 : MultiCircuit ((k + 2) * Wst) Wst0} {C_st1 : MultiCircuit ((k + 2) * Wst) Wst1}
    {C_bnd : MultiCircuit ((k + 1) * w) Wbnd}
    (prev : LrnIterData (Wout := Wout) C_base hBase cnt)
    (hprevHg : LrnIterHgSpec C_st0 C_st1 C_bnd prev.stLays prev.vals)
    (st : LrnStageBundle C_st0 C_st1 C_bnd prev.builder (prev.vals 0) (prev.vals (Fin.last cnt)) (w - (cnt + 1))) :
    LrnIterHgSpec C_st0 C_st1 C_bnd (Fin.snoc (α := fun _ => LrnStageLayout) prev.stLays st.lay)
      (Fin.snoc (α := fun _ => Fin Wout → SemWire st.builder)
        (fun j r => (prev.vals j r).lift st.pref) st.outs) := by
  intro M hyps inF inNeg g h j
  let vals' : Fin (cnt + 2) → Fin Wout → SemWire st.builder :=
    Fin.snoc (α := fun _ => Fin Wout → SemWire st.builder)
      (fun j r => (prev.vals j r).lift st.pref) st.outs
  have hCast : ∀ (j0 : Fin (cnt + 1)) (r : Fin Wout),
      (vals' j0.castSucc r).wire = (prev.vals j0 r).wire := by
    intro j0 r; dsimp only [vals']; rw [Fin.snoc_castSucc]; rfl
  have h0' : (fun r => wireFormula inF inNeg g (prev.vals 0 r).wire) =
      (fun r => wireFormula inF inNeg g (vals' 0 r).wire) := by
    funext r; rw [show (0 : Fin (cnt + 2)) = (0 : Fin (cnt + 1)).castSucc from rfl, hCast 0 r]
  refine Fin.lastCases ?_ (fun j0 => ?_) j
  · have hCore := st.hasGates_spec h
    have hC' : (fun r => wireFormula inF inNeg g (st.outs r).wire) =
        (fun r => wireFormula inF inNeg g (vals' (Fin.last (cnt + 1)) r).wire) := by
      funext r; dsimp only [vals']; rw [Fin.snoc_last]
    rw [Fin.snoc_last, show w - ((Fin.last cnt : Fin (cnt + 1)).val + 1) = w - (cnt + 1) from rfl]
    exact lrnStageHasGates_congr C_st0 C_st1 C_bnd h0'
      (funext fun r => congrArg (wireFormula inF inNeg g) (hCast (Fin.last cnt) r).symm) hC' hCore
  · have hprev := hprevHg (h.ofPrefix st.pref) j0
    have hS' : (fun r => wireFormula inF inNeg g (prev.vals j0.succ r).wire) =
        (fun r => wireFormula inF inNeg g (vals' j0.castSucc.succ r).wire) := by
      funext r; rw [(Fin.castSucc_succ j0).symm, hCast j0.succ r]
    rw [Fin.snoc_castSucc, show w - (j0.castSucc.val + 1) = w - (j0.val + 1) from rfl]
    exact lrnStageHasGates_congr C_st0 C_st1 C_bnd h0'
      (funext fun r => congrArg (wireFormula inF inNeg g) (hCast j0.castSucc r).symm) hS' hprev

private theorem lrnIter_spec {k w Wbase Wst Wst0 Wst1 Wbnd Wout : Nat}
    (C_base : MultiCircuit (k * w) Wbase) (hBase : C_base.WellFormed)
    (C_st0 : MultiCircuit ((k + 2) * Wst) Wst0) (hSt0 : C_st0.WellFormed)
    (C_st1 : MultiCircuit ((k + 2) * Wst) Wst1) (hSt1 : C_st1.WellFormed)
    (C_bnd : MultiCircuit ((k + 1) * w) Wbnd) (hBnd : C_bnd.WellFormed)
    (hWbase : Wbase ≤ Wout) (hWbnd : Wbnd ≤ Wout) (cnt : Nat) (hcnt : cnt ≤ w) :
    let res := lrnIter (Wout := Wout) C_base hBase C_st0 hSt0 C_st1 hSt1 C_bnd hBnd hWbnd cnt
    res.builder.gates.length ≤ (lrnBaseSub C_base hBase).builder.gates.length +
      cnt * (2 * w + ((k + 2) * Wst + C_st0.gates.length) + ((k + 2) * Wst + C_st1.gates.length) +
        ((k + 1) * w + C_bnd.gates.length) + 31 * max (max Wst0 Wst1) Wout + 6) ∧
    LrnIterSemSpec C_base C_st0 C_st1 C_bnd res.vals ∧
    LrnIterHgSpec C_st0 C_st1 C_bnd res.stLays res.vals := by
  induction cnt with
  | zero =>
      dsimp only [lrnIter]
      refine ⟨by simp only [Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _, fun a j r => ?_, fun _ j => j.elim0⟩
      have hj0 : j.val = 0 := by omega
      have hdiv : decodeEnv w a ⟨0, Nat.succ_pos k⟩ / 2 ^ (w - j.val) = 0 := by
        rw [hj0, Nat.sub_zero]; exact Nat.div_eq_of_lt (decodeBits_lt _)
      dsimp only; rw [hdiv, evalLRN]; dsimp only [padSemWire]; rw [natBit_decodeBits]
      by_cases hr : r.val < Wbase
      · simp only [hr, ↓reduceDIte]; exact CSub.sem_eq _ ⟨r.val, hr⟩ a
      · simp only [hr, ↓reduceDIte, SemWire.const]
  | succ cnt ih =>
      obtain ⟨hlen, hsem, hhg⟩ := ih (by omega)
      dsimp only [lrnIter]
      let prev := lrnIter (Wout := Wout) C_base hBase C_st0 hSt0 C_st1 hSt1 C_bnd hBnd hWbnd cnt
      let sBase := lrnBaseSub C_base hBase
      let st := mkLrnStageBundle C_st0 hSt0 C_st1 hSt1 C_bnd hBnd prev.builder (pref_trans sBase.pref prev.pref)
        (prev.vals 0) (prev.vals (Fin.last cnt)) (w - (cnt + 1)) hWbnd
      refine ⟨Nat.le_trans st.len_le (Nat.le_trans (Nat.add_le_add_right hlen _) (by
          rw [Nat.add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one])),
        lrnIter_succ_sem hWbase hWbnd hcnt prev hsem st,
        lrnIter_succ_hasGates prev hhg st⟩

/-- Bounded-recursion (`lrn`) circuit compiler taking compiled subcircuits for `base`, `step0`,
`step1`, and `bound`, returning exact Boolean semantics and deterministic `LrnLayout` `HasGates`
projections for all `w` stages. -/
def lrnFuncCircuit {k w Wbase Wst Wst0 Wst1 Wbnd Wout : Nat}
    (C_base : MultiCircuit (k * w) Wbase) (hBase : C_base.WellFormed)
    (C_st0 : MultiCircuit ((k + 2) * Wst) Wst0) (hSt0 : C_st0.WellFormed)
    (C_st1 : MultiCircuit ((k + 2) * Wst) Wst1) (hSt1 : C_st1.WellFormed)
    (C_bnd : MultiCircuit ((k + 1) * w) Wbnd) (hBnd : C_bnd.WellFormed)
    (hWbase : Wbase ≤ Wout) (hWbnd : Wbnd ≤ Wout)
    (_hWstW : w ≤ Wst) (_hWstOut : Wout ≤ Wst) :
    let Wraw := max Wst0 Wst1
    Σ' (C : MultiCircuit ((k + 1) * w) Wout) (lay : LrnLayout k w Wout),
      C.WellFormed ∧
      C.gates.length ≤ (k * w + C_base.gates.length) +
        w * (2 * w + ((k + 2) * Wst + C_st0.gates.length) +
          ((k + 2) * Wst + C_st1.gates.length) + ((k + 1) * w + C_bnd.gates.length) +
          31 * max Wraw Wout + 6) ∧
      (∀ (a : Assignment ((k + 1) * w)) (r : Fin Wout),
        let x0 := decodeEnv w a ⟨0, Nat.succ_pos k⟩
        let ys := tailEnv (decodeEnv w a)
        let baseV := decodeBits (fun i : Fin Wbase => C_base.evalAssign (lrnBaseAssign a) i)
        let evalStep {Wres : Nat} (C_s : MultiCircuit ((k + 2) * Wst) Wres) (cur prev : Nat) : Nat :=
          decodeBits (fun i => C_s.evalAssign (lrnStepAssign cur prev ys) i)
        let evalBnd (cur : Nat) : Nat :=
          decodeBits (fun i : Fin Wbnd => C_bnd.evalAssign (lrnBndAssign cur ys) i)
        C.evalAssign a r = natBit (evalLRN baseV (evalStep C_st0) (evalStep C_st1) evalBnd x0) r.val) ∧
      ∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin ((k + 1) * w) → FregeFormula M}
        {g : Nat → FregeFormula M}, HasGates hyps C.gates inF inNeg g →
        let xF : Fin w → FregeFormula M := argVecF inF ⟨0, Nat.succ_pos k⟩
        let ysF : Fin k → Fin w → FregeFormula M := fun i => argVecF inF i.succ
        let baseInF : Fin (k * w) → FregeFormula M := packVecsF ysF
        let stageF (j : Fin (w + 1)) (r : Fin Wout) : FregeFormula M :=
          wireFormula inF inNeg g (lay.stageValWires j r)
        HasGates hyps C_base.gates baseInF
          (fun v => g (lay.offBase + v.val))
          (fun idx => g (lay.offBase + k * w + idx)) ∧
        (∀ r : Fin Wout,
          stageF 0 r = vecPadF (fun i : Fin Wbase =>
            wireFormula baseInF (fun v => g (lay.offBase + v.val))
              (fun idx => g (lay.offBase + k * w + idx))
              (C_base.outputs.get (i.cast C_base.outputs_len.symm))) r.val) ∧
        (∀ r : Fin Wout,
          stageF (Fin.last w) r = wireFormula inF inNeg g (C.outputs.get (r.cast C.outputs_len.symm))) ∧
        (∀ j : Fin w,
          LrnStageHasGates C_st0 C_st1 C_bnd hyps (lay.stages j) xF ysF
            (w - (j.val + 1)) (stageF 0) (stageF j.castSucc) (stageF j.succ) g) :=
  let sBase := lrnBaseSub C_base hBase
  let res := lrnIter (Wout := Wout) C_base hBase C_st0 hSt0 C_st1 hSt1 C_bnd hBnd hWbnd w
  let mc := toMultiCircuit res.builder (res.vals (Fin.last w))
  let lay : LrnLayout k w Wout :=
    ⟨(CircuitBuilder.empty ((k + 1) * w)).gates.length, res.stLays, fun j r => (res.vals j r).wire⟩
  let hs := toMultiCircuit_spec res.builder (res.vals (Fin.last w))
  ⟨mc, lay, hs.1, by
    obtain ⟨hlenF, hevF, hHgF⟩ := lrnIter_spec (Wout := Wout) C_base hBase C_st0 hSt0 C_st1 hSt1 C_bnd hBnd
      hWbase hWbnd w (Nat.le_refl w)
    refine ⟨?_, fun a r => ?_, fun {M hyps inF inNeg g} h => ?_⟩
    · have hbLen := sBase.len_eq; have hb0 : (CircuitBuilder.empty ((k + 1) * w)).gates.length = 0 := rfl
      rw [hs.2.1]; rw [hbLen, hb0, Nat.zero_add] at hlenF; exact hlenF
    · rw [hs.2.2 a r]
      have h := hevF a (Fin.last w) r
      simp only [Fin.val_last, Nat.sub_self, Nat.pow_zero, Nat.div_one] at h
      rw [h]; congr 2; congr 1; funext i; congr 1; funext idx
      dsimp only [packVecs, lrnBaseAssign]
      by_cases hw : w = 0
      · exact False.elim (by subst hw; exact Nat.not_lt_zero _ idx.isLt)
      · simp only [hw, ↓reduceDIte, argSemWire, SemWire.lit, Fin.val_succ, beq_true]
    · have ⟨hgBase, hoBase⟩ := (h.ofPrefix res.pref).ofMkSub hBase
      have hbaseIn : (fun v : Fin (k * w) => wireFormula inF inNeg g
          (packVecs (fun (i : Fin k) (r : Fin w) =>
            argSemWire (k := k + 1) (CircuitBuilder.empty ((k + 1) * w)) i.succ r) v).wire) =
          packVecsF (fun i => argVecF inF i.succ) := by rw [wireFormula_packVecs]; rfl
      rw [hbaseIn] at hgBase hoBase
      refine ⟨hgBase, fun r => ?_, fun r => ?_, fun j => hHgF h j⟩
      · dsimp only [lay]; rw [res.v0_wire r, wireFormula_padSemWire]; congr 1; funext i; exact hoBase i
      · dsimp only [lay, mc]; rw [toMultiCircuit_get_output]⟩

private def pv1FuncCompCore {m k : Nat} (g : PV1Func false m) (hsF : Fin m → PV1Func false k)
    (w : Nat)
    (subH : ∀ j : Fin m, Σ' (C : MultiCircuit (k * w) ((lenPoly (hsF j)).eval w)), C.WellFormed)
    (subG : Σ' (C : MultiCircuit (m * ((maxPolyFin (fun j => lenPoly (hsF j))).eval w))
      ((lenPoly g).eval ((maxPolyFin (fun j => lenPoly (hsF j))).eval w))), C.WellFormed) :
    Σ' (C : MultiCircuit (k * w) ((lenPoly (.comp g hsF)).eval w)), C.WellFormed :=
  let cc := mkCompCore (fun j => (subH j).1) (fun j => (subH j).2) subG.1 subG.2
  ⟨cc.mc, (toMultiCircuit_spec cc.subG.builder (fun i => padSemWire cc.subG.outs i.val)).1⟩

private def pv1FuncLrnCore {k : Nat} (base : PV1Func false k) (bound : PV1Func false (k + 1))
    (step0 step1 : PV1Func false (k + 2)) (w : Nat)
    (cBase : Σ' (C : MultiCircuit (k * w) ((lenPoly base).eval w)), C.WellFormed)
    (cSt0 : Σ' (C : MultiCircuit ((k + 2) * ((PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w))
      ((lenPoly step0).eval ((PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w))), C.WellFormed)
    (cSt1 : Σ' (C : MultiCircuit ((k + 2) * ((PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w))
      ((lenPoly step1).eval ((PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w))), C.WellFormed)
    (cBnd : Σ' (C : MultiCircuit ((k + 1) * w) ((lenPoly bound).eval w)), C.WellFormed) :
    Σ' (C : MultiCircuit ((k + 1) * w) ((lenPoly (.lrn base step0 step1 bound)).eval w)), C.WellFormed :=
  let res := lrnIter (Wout := (lenPoly (.lrn base step0 step1 bound)).eval w)
    cBase.1 cBase.2 cSt0.1 cSt0.2 cSt1.1 cSt1.2 cBnd.1 cBnd.2
    (PolyBound.le_eval_max_right (lenPoly base) (lenPoly bound) w) w
  let mc := toMultiCircuit res.builder (res.vals (Fin.last w))
  ⟨mc, (toMultiCircuit_spec res.builder (res.vals (Fin.last w))).1⟩

/-- Uniform bit-blasting circuit core for every pure Cobham `PV₁` function `f : PV1Func false k`
at input width `w`, returning a well-formed `MultiCircuit (k * w) ((lenPoly f).eval w)`. -/
def pv1FuncCore : ∀ {k : Nat} (f : PV1Func false k) (w : Nat),
    Σ' (C : MultiCircuit (k * w) ((lenPoly f).eval w)), C.WellFormed
  | k, .zero _, w =>
      let b0 := CircuitBuilder.empty (k * w)
      let mc0 := toMultiCircuit (K := 1) b0 (fun _ => SemWire.const b0 false)
      let hs0 := toMultiCircuit_spec (K := 1) b0 (fun _ => SemWire.const b0 false)
      let mc := castMultiOut (PolyBound.eval_const 0 w).symm mc0
      ⟨mc, (castMultiOut_spec (PolyBound.eval_const 0 w).symm mc0).2.1.mpr hs0.1⟩
  | k, .proj i, w =>
      let b0 := CircuitBuilder.empty (k * w)
      let outs : Fin (w + 1) → SemWire b0 := fun j => padSemWire (argSemWire b0 i) j.val
      let mc0 := toMultiCircuit b0 outs
      let hs0 := toMultiCircuit_spec b0 outs
      let mc := castMultiOut (PolyBound.eval_id w).symm mc0
      ⟨mc, (castMultiOut_spec (PolyBound.eval_id w).symm mc0).2.1.mpr hs0.1⟩
  | _, .s0, w =>
      let b0 := CircuitBuilder.empty (1 * w)
      let outs : Fin (w + 1) → SemWire b0 := fun j =>
        match j.val with
        | 0 => SemWire.const b0 false
        | r + 1 => padSemWire (argSemWire (k := 1) b0 ⟨0, Nat.one_pos⟩) r
      let mc0 := toMultiCircuit b0 outs
      let hs0 := toMultiCircuit_spec b0 outs
      let mc := castMultiOut (PolyBound.eval_id w).symm mc0
      ⟨mc, (castMultiOut_spec (PolyBound.eval_id w).symm mc0).2.1.mpr hs0.1⟩
  | _, .s1, w =>
      let b0 := CircuitBuilder.empty (1 * w)
      let outs : Fin (w + 1) → SemWire b0 := fun j =>
        match j.val with
        | 0 => SemWire.const b0 true
        | r + 1 => padSemWire (argSemWire (k := 1) b0 ⟨0, Nat.one_pos⟩) r
      let mc0 := toMultiCircuit b0 outs
      let hs0 := toMultiCircuit_spec b0 outs
      let mc := castMultiOut (PolyBound.eval_id w).symm mc0
      ⟨mc, (castMultiOut_spec (PolyBound.eval_id w).symm mc0).2.1.mpr hs0.1⟩
  | _, .half, w =>
      let b0 := CircuitBuilder.empty (1 * w)
      let outs : Fin (w + 1) → SemWire b0 := fun j =>
        padSemWire (argSemWire (k := 1) b0 ⟨0, Nat.one_pos⟩) (j.val + 1)
      let mc0 := toMultiCircuit b0 outs
      let hs0 := toMultiCircuit_spec b0 outs
      let mc := castMultiOut (PolyBound.eval_id w).symm mc0
      ⟨mc, (castMultiOut_spec (PolyBound.eval_id w).symm mc0).2.1.mpr hs0.1⟩
  | _, .smash, w =>
      let sm := smashCircuit w
      let mc := castMultiOut (Nat.one_mul ((w + 1) ^ 2)).symm sm.1
      ⟨mc, (castMultiOut_spec (Nat.one_mul ((w + 1) ^ 2)).symm sm.1).2.1.mpr sm.2.1.1⟩
  | _, .cond, w =>
      let cf := mkCondCore w
      let mc := castMultiOut (PolyBound.eval_id w).symm cf.mc
      ⟨mc, (castMultiOut_spec (PolyBound.eval_id w).symm cf.mc).2.1.mpr
        (toMultiCircuit_spec cf.sMx.builder (fun (j : Fin (w + 1)) => padSemWire cf.sMx.outs j.val)).1⟩
  | _, .eqB, w =>
      let ef := eqBFuncCircuit w
      let mc := castMultiOut (PolyBound.eval_const 1 w).symm ef.1
      ⟨mc, (castMultiOut_spec (PolyBound.eval_const 1 w).symm ef.1).2.1.mpr ef.2.1.1⟩
  | _, .leB, w =>
      let lf := leBFuncCircuit w
      let mc := castMultiOut (PolyBound.eval_const 1 w).symm lf.1
      ⟨mc, (castMultiOut_spec (PolyBound.eval_const 1 w).symm lf.1).2.1.mpr lf.2.1.1⟩
  | _, .comp g hsF, w =>
      let wMid := (maxPolyFin (fun j => lenPoly (hsF j))).eval w
      pv1FuncCompCore g hsF w (fun j => pv1FuncCore (hsF j) w) (pv1FuncCore g wMid)
  | _, .lrn base step0 step1 bound, w =>
      let wStP := PolyBound.id.max ((lenPoly base).max (lenPoly bound))
      pv1FuncLrnCore base bound step0 step1 w
        (pv1FuncCore base w) (pv1FuncCore step0 (wStP.eval w))
        (pv1FuncCore step1 (wStP.eval w)) (pv1FuncCore bound w)
  | _, .oracleF hb, _ => by cases hb
  | _, .oracleG hb, _ => by cases hb

/-- Compiled `MultiCircuit (k * w) ((lenPoly f).eval w)` for any pure `PV₁` function `f`. -/
def pv1FuncCircuit {k : Nat} (f : PV1Func false k) (w : Nat) :
    MultiCircuit (k * w) ((lenPoly f).eval w) :=
  (pv1FuncCore f w).1

private theorem natBit_eq_zero_of_bitLen_le {v bd t : Nat} (hbl : bitLen v ≤ bd) (ht : ¬(t < bd)) :
    natBit v t = false := by
  have hlt : v < 2 ^ t :=
    Nat.lt_of_lt_of_le (bitLen_le_iff_lt_two_pow.mp hbl)
      (Nat.pow_le_pow_right (by omega) (by omega))
  simp [natBit, Nat.div_eq_of_lt hlt]

private theorem mul_add_div_mod {W : Nat} (hw : W ≠ 0) (i : Nat) {j : Nat} (hj : j < W) :
    (i * W + j) / W = i ∧ (i * W + j) % W = j :=
  ⟨by rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hw), Nat.div_eq_of_lt hj, Nat.add_zero],
   by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩

private theorem mul_le_const_mul_id (k w : Nat) :
    k * w ≤ ((PolyBound.const k).mul PolyBound.id).eval w := by
  rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id]
  exact Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ w)

private theorem mul_le_const_mul_self (k w : Nat) (p : PolyBound) :
    k * p.eval w ≤ ((PolyBound.const k).mul p).eval w := by
  rw [PolyBound.eval_mul, PolyBound.eval_const]
  exact Nat.mul_le_mul_right _ (Nat.le_succ k)

private theorem decodeEnv_of_natBits {k W : Nat} (env : Fin k → Nat)
    (a : Assignment (k * W)) (ha : ∀ i : Fin k, env i < 2 ^ W)
    (hbit : ∀ (i : Fin k) (j : Fin W),
      a ⟨i.val * W + j.val, by
        have hmul : i.val * W + W ≤ k * W := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right W i.isLt
        omega⟩ = natBit (env i) j.val) :
    decodeEnv W a = env := by
  funext i; dsimp only [decodeEnv]
  rw [show (fun j : Fin W => a ⟨i.val * W + j.val, _⟩) = fun j => natBit (env i) j.val from
    funext (hbit i)]
  exact decodeBits_encodeNatBits W (env i) (ha i)

private abbrev PV1CircuitSpec {k : Nat} (f : PV1Func false k) (w : Nat)
    (C : MultiCircuit (k * w) ((lenPoly f).eval w)) : Prop :=
  C.WellFormed ∧ C.gates.length ≤ (pv1FuncSizePoly f).eval w ∧
  ∀ (a : Assignment (k * w)) (j : Fin ((lenPoly f).eval w)),
    C.evalAssign a j = natBit (evalPV1Pure f (decodeEnv w a)) j.val

private theorem pv1Func_comp_spec {k m : Nat} (g : PV1Func false m) (hsF : Fin m → PV1Func false k)
    (w : Nat)
    (ihH : ∀ j : Fin m, PV1CircuitSpec (hsF j) w (pv1FuncCircuit (hsF j) w))
    (ihG : PV1CircuitSpec g ((maxPolyFin (fun j => lenPoly (hsF j))).eval w)
      (pv1FuncCircuit g ((maxPolyFin (fun j => lenPoly (hsF j))).eval w))) :
    let wMid := (maxPolyFin (fun j => lenPoly (hsF j))).eval w
    PV1CircuitSpec (.comp g hsF) w
      (pv1FuncCompCore g hsF w (fun j => pv1FuncCore (hsF j) w) (pv1FuncCore g wMid)).1 := by
  let wMid := (maxPolyFin (fun j => lenPoly (hsF j))).eval w
  let subH := fun j => pv1FuncCore (hsF j) w
  let subG := pv1FuncCore g wMid
  let cc := compFuncCircuit (fun j => (subH j).1) (fun j => (subH j).2) subG.1 subG.2
    (fun j => le_eval_maxPolyFin (fun r => lenPoly (hsF r)) j w)
    (PolyBound.le_eval_comp (lenPoly g) (maxPolyFin (fun r => lenPoly (hsF r))) w)
  change PV1CircuitSpec (.comp g hsF) w cc.1
  refine ⟨cc.2.2.1, ?_, fun a i => ?_⟩
  · have hlen := cc.2.2.2.1
    have h1 : sumFinNat (fun j => k * w + (subH j).1.gates.length) ≤
        (sumPolyFin (fun j => ((PolyBound.const k).mul PolyBound.id).add (pv1FuncSizePoly (hsF j)))).eval w := by
      apply sumFinNat_le_sumPolyFin
      intro j
      exact Nat.le_trans (Nat.add_le_add (mul_le_const_mul_id k w) (ihH j).2.1)
        (PolyBound.le_eval_add _ _ w)
    have h23 := Nat.le_trans (Nat.add_le_add
        (mul_le_const_mul_self m w (maxPolyFin (fun j => lenPoly (hsF j))))
      (Nat.le_trans ihG.2.1 (PolyBound.le_eval_comp _ _ w))) (PolyBound.le_eval_add _ _ w)
    exact Nat.le_trans hlen (Nat.le_trans (Nat.add_assoc _ _ _ ▸ Nat.add_le_add h1 h23)
      (PolyBound.le_eval_add _ _ w))
  · dsimp only [pv1FuncCompCore, lenPoly] at i ⊢
    rw [cc.2.2.2.2.1 a i]
    let argA : Assignment (m * wMid) := fun idx =>
      padBool (fun r => (subH ⟨idx.val / wMid, Nat.div_lt_of_lt_mul
        (Nat.mul_comm m wMid ▸ idx.isLt)⟩).1.evalAssign a r) (idx.val % wMid)
    have hblJ (j : Fin m) : bitLen (evalPV1Pure (hsF j) (decodeEnv w a)) ≤ (lenPoly (hsF j)).eval w :=
      Nat.le_trans (pv1_poly_bitLen (hsF j) (decodeEnv w a))
        ((lenPoly (hsF j)).eval_mono (maxBitLen_decodeEnv_le w a))
    have hArg : decodeEnv wMid argA = fun j => evalPV1Pure (hsF j) (decodeEnv w a) := by
      funext j
      apply eq_of_natBit_eq; intro t
      dsimp only [decodeEnv]
      rw [natBit_decodeBits]
      by_cases ht : t < wMid
      · have hw : wMid ≠ 0 := by omega
        obtain ⟨hdiv, hmod⟩ := mul_add_div_mod hw j.val ht
        simp only [ht, ↓reduceDIte, argA, hmod, padBool]
        have hjEq : (⟨(j.val * wMid + t) / wMid, Nat.div_lt_of_lt_mul
            (Nat.mul_comm m wMid ▸ (show j.val * wMid + t < m * wMid by
              have hmul : j.val * wMid + wMid ≤ m * wMid := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right wMid j.isLt
              omega))⟩ : Fin m) = j := Fin.ext hdiv
        rw [hjEq]
        by_cases htH : t < (lenPoly (hsF j)).eval w
        · simp only [htH, ↓reduceDIte]; exact (ihH j).2.2 a ⟨t, htH⟩
        · simp only [htH, ↓reduceDIte]; symm; exact natBit_eq_zero_of_bitLen_le (hblJ j) htH
      · simp only [ht, ↓reduceDIte]; symm
        exact natBit_eq_zero_of_bitLen_le
          (Nat.le_trans (hblJ j) (le_eval_maxPolyFin (fun r => lenPoly (hsF r)) j w)) ht
    have hwPos : wMid ≠ 0 := Nat.ne_of_gt (PolyBound.eval_pos (maxPolyFin (fun r => lenPoly (hsF r))) w)
    by_cases hi : i.val < (lenPoly g).eval wMid
    · simp only [hi, ↓reduceDIte, hwPos]
      have hg := ihG.2.2 argA ⟨i.val, hi⟩; rwa [hArg] at hg
    · simp only [hi, ↓reduceDIte]; symm
      exact natBit_eq_zero_of_bitLen_le (Nat.le_trans (pv1_poly_bitLen g _) ((lenPoly g).eval_mono
        (maxBitLen_le fun j => Nat.le_trans (hblJ j) (le_eval_maxPolyFin (fun r => lenPoly (hsF r)) j w)))) hi

private theorem decodeBits_pv1_eq {k : Nat} (f : PV1Func false k) (W : Nat) (env : Fin k → Nat)
    (b : Assignment (k * W)) (c : MultiCircuit (k * W) ((lenPoly f).eval W))
    (hc : ∀ (b' : Assignment (k * W)) (j : Fin ((lenPoly f).eval W)),
      c.evalAssign b' j = natBit (evalPV1Pure f (decodeEnv W b')) j.val)
    (henv : decodeEnv W b = env) (hlen : maxBitLen env ≤ W) :
    decodeBits (fun i : Fin ((lenPoly f).eval W) => c.evalAssign b i) = evalPV1Pure f env := by
  apply eq_of_natBit_eq; intro t; rw [natBit_decodeBits]
  by_cases ht : t < (lenPoly f).eval W
  · have hb := hc b ⟨t, ht⟩; rw [henv] at hb; simp only [ht, ↓reduceDIte]; exact hb
  · simp only [ht, ↓reduceDIte]; symm
    exact natBit_eq_zero_of_bitLen_le (Nat.le_trans (pv1_poly_bitLen f env) ((lenPoly f).eval_mono hlen)) ht

private theorem lrnStep_decodeEnv_eq {k w Wst : Nat} (fS : PV1Func false (k + 2))
    (cS : MultiCircuit ((k + 2) * Wst) ((lenPoly fS).eval Wst))
    (hcS : ∀ (b : Assignment ((k + 2) * Wst)) (j : Fin ((lenPoly fS).eval Wst)),
      cS.evalAssign b j = natBit (evalPV1Pure fS (decodeEnv Wst b)) j.val)
    (a : Assignment ((k + 1) * w)) (cur prev : Nat) (hcur : cur < 2 ^ Wst) (hprev : prev < 2 ^ Wst)
    (hWstW : w ≤ Wst) (hWstPos : Wst ≠ 0) :
    let ys := tailEnv (decodeEnv w a)
    decodeBits (fun i : Fin ((lenPoly fS).eval Wst) => cS.evalAssign (lrnStepAssign cur prev ys) i) =
      evalPV1Pure fS (consEnv cur (consEnv prev ys)) :=
  let ys := tailEnv (decodeEnv w a)
  decodeBits_pv1_eq fS Wst (consEnv cur (consEnv prev ys)) (lrnStepAssign cur prev ys) cS hcS
    (decodeEnv_of_natBits _ _ (fun i => by
      cases i using Fin.cases with
      | zero => exact hcur
      | succ i1 => cases i1 using Fin.cases with
          | zero => exact hprev
          | succ i2 => exact Nat.lt_of_lt_of_le (decodeBits_lt _) (Nat.pow_le_pow_right (by omega) hWstW))
      (fun i j => by
        obtain ⟨hdiv, hmod⟩ := mul_add_div_mod hWstPos i.val j.isLt
        dsimp only [lrnStepAssign]; simp only [hWstPos, ↓reduceDIte, hdiv, hmod]
        cases i using Fin.cases with
        | zero => simp only [Fin.val_zero, ↓reduceDIte]; rfl
        | succ i1 => cases i1 using Fin.cases with
            | zero => simp only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.one_ne_zero, ↓reduceDIte]; rfl
            | succ i2 => simp only [Fin.val_succ, show i2.val + 1 + 1 ≠ 0 by omega,
                show i2.val + 1 + 1 ≠ 1 by omega, ↓reduceDIte, Nat.add_sub_cancel]; rfl))
    (maxBitLen_le fun i => by
      cases i using Fin.cases with
      | zero => exact bitLen_le_iff_lt_two_pow.mpr hcur
      | succ i1 => cases i1 using Fin.cases with
          | zero => exact bitLen_le_iff_lt_two_pow.mpr hprev
          | succ i2 => exact Nat.le_trans (bitLen_decodeBits_le _) hWstW)

private theorem pv1Func_lrn_spec {k : Nat} (base : PV1Func false k) (bound : PV1Func false (k + 1))
    (step0 step1 : PV1Func false (k + 2)) (w : Nat)
    (ihBase : PV1CircuitSpec base w (pv1FuncCircuit base w))
    (ihSt0 :
      let Wst := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w
      PV1CircuitSpec step0 Wst (pv1FuncCircuit step0 Wst))
    (ihSt1 :
      let Wst := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w
      PV1CircuitSpec step1 Wst (pv1FuncCircuit step1 Wst))
    (ihBnd : PV1CircuitSpec bound w (pv1FuncCircuit bound w)) :
    let Wst := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w
    PV1CircuitSpec (.lrn base step0 step1 bound) w
      (pv1FuncLrnCore base bound step0 step1 w
        (pv1FuncCore base w) (pv1FuncCore step0 Wst) (pv1FuncCore step1 Wst) (pv1FuncCore bound w)).1 := by
  let wOutP := (lenPoly base).max (lenPoly bound)
  let wStP := PolyBound.id.max wOutP
  let Wout := wOutP.eval w
  let Wst := wStP.eval w
  let cBase := pv1FuncCore base w
  let cSt0 := pv1FuncCore step0 Wst
  let cSt1 := pv1FuncCore step1 Wst
  let cBnd := pv1FuncCore bound w
  have hWstW : w ≤ Wst := Nat.le_trans (Nat.le_succ w)
    (by simpa only [PolyBound.eval_id] using PolyBound.le_eval_max_left PolyBound.id wOutP w)
  have hWstOut : Wout ≤ Wst := PolyBound.le_eval_max_right PolyBound.id wOutP w
  let lc := lrnFuncCircuit cBase.1 cBase.2 cSt0.1 cSt0.2 cSt1.1 cSt1.2 cBnd.1 cBnd.2
    (PolyBound.le_eval_max_left (lenPoly base) (lenPoly bound) w)
    (PolyBound.le_eval_max_right (lenPoly base) (lenPoly bound) w) hWstW hWstOut
  change PV1CircuitSpec (.lrn base step0 step1 bound) w lc.1
  refine ⟨lc.2.2.1, ?_, fun a r => ?_⟩
  · let wRawP := ((lenPoly step0).comp wStP).max ((lenPoly step1).comp wStP)
    let pNz : PolyBound := ⟨4, 1, by omega⟩
    let pSt0 := ((PolyBound.const (k + 2)).mul wStP).add ((pv1FuncSizePoly step0).comp wStP)
    let pSt1 := ((PolyBound.const (k + 2)).mul wStP).add ((pv1FuncSizePoly step1).comp wStP)
    let pBnd := ((PolyBound.const (k + 1)).mul PolyBound.id).add ((pv1FuncSizePoly bound).comp PolyBound.id)
    let pAux := (PolyBound.const 38).mul (wRawP.max wOutP)
    have hBaseB := Nat.le_trans (Nat.add_le_add (mul_le_const_mul_id k w) ihBase.2.1) (PolyBound.le_eval_add _ _ w)
    have hNzB : 2 * w ≤ pNz.eval w := by dsimp only [pNz, PolyBound.eval]; rw [Nat.pow_one]; omega
    have hStB (fS : PV1Func false (k + 2)) (cS : MultiCircuit ((k + 2) * Wst) ((lenPoly fS).eval Wst))
        (hcS : cS.gates.length ≤ (pv1FuncSizePoly fS).eval Wst) :
        (k + 2) * Wst + cS.gates.length ≤
          (((PolyBound.const (k + 2)).mul wStP).add ((pv1FuncSizePoly fS).comp wStP)).eval w :=
      Nat.le_trans (Nat.add_le_add (mul_le_const_mul_self (k + 2) w wStP)
        (Nat.le_trans hcS (PolyBound.le_eval_comp _ _ w))) (PolyBound.le_eval_add _ _ w)
    have hBndB : (k + 1) * w + cBnd.1.gates.length ≤ pBnd.eval w :=
      Nat.le_trans (Nat.add_le_add (mul_le_const_mul_id (k + 1) w)
        (Nat.le_trans ihBnd.2.1 (Nat.le_trans ((pv1FuncSizePoly bound).eval_mono (Nat.le_succ w))
          (by simpa only [PolyBound.eval_id] using PolyBound.le_eval_comp (pv1FuncSizePoly bound) PolyBound.id w))))
        (PolyBound.le_eval_add _ _ w)
    have hRawLe : max ((lenPoly step0).eval Wst) ((lenPoly step1).eval Wst) ≤ wRawP.eval w :=
      Nat.max_le.mpr ⟨Nat.le_trans (PolyBound.le_eval_comp _ _ w) (PolyBound.le_eval_max_left _ _ w),
        Nat.le_trans (PolyBound.le_eval_comp _ _ w) (PolyBound.le_eval_max_right _ _ w)⟩
    have hAuxB : 31 * max (max ((lenPoly step0).eval Wst) ((lenPoly step1).eval Wst)) Wout + 6 ≤ pAux.eval w := by
      dsimp only [pAux]; rw [PolyBound.eval_mul, PolyBound.eval_const]
      have hM : max (max ((lenPoly step0).eval Wst) ((lenPoly step1).eval Wst)) Wout ≤ (wRawP.max wOutP).eval w :=
        Nat.max_le.mpr
          ⟨Nat.le_trans hRawLe (PolyBound.le_eval_max_left _ _ w), PolyBound.le_eval_max_right _ _ w⟩
      have hpos : 1 ≤ (wRawP.max wOutP).eval w := PolyBound.eval_pos _ _
      have hmul := Nat.mul_le_mul_left 31 hM; omega
    let pStage := (((pNz.add pSt0).add pSt1).add pBnd).add pAux
    have ha1 := Nat.le_trans (Nat.add_le_add hNzB (hStB step0 cSt0.1 ihSt0.2.1)) (PolyBound.le_eval_add _ _ w)
    have ha2 := Nat.le_trans (Nat.add_le_add ha1 (hStB step1 cSt1.1 ihSt1.2.1)) (PolyBound.le_eval_add _ _ w)
    have ha3 := Nat.le_trans (Nat.add_le_add ha2 hBndB) (PolyBound.le_eval_add _ _ w)
    have ha4 := Nat.le_trans (Nat.add_le_add ha3 hAuxB) (PolyBound.le_eval_add _ _ w)
    exact Nat.le_trans lc.2.2.2.1 (Nat.le_trans (Nat.add_le_add hBaseB (Nat.le_trans (Nat.mul_le_mul_left w
        (by omega : 2 * w + ((k + 2) * Wst + cSt0.1.gates.length) + ((k + 2) * Wst + cSt1.1.gates.length) +
          ((k + 1) * w + cBnd.1.gates.length) +
          31 * max (max ((lenPoly step0).eval Wst) ((lenPoly step1).eval Wst)) Wout + 6 ≤ pStage.eval w))
      (by rw [PolyBound.eval_mul, PolyBound.eval_id]; exact Nat.mul_le_mul_right _ (Nat.le_succ w))))
      (PolyBound.le_eval_add _ _ w))
  · dsimp only [pv1FuncLrnCore, lenPoly] at r ⊢
    rw [lc.2.2.2.2.1 a r]
    let ys := tailEnv (decodeEnv w a)
    have hBaseEq : decodeBits (fun i : Fin ((lenPoly base).eval w) => cBase.1.evalAssign (lrnBaseAssign a) i) =
        evalPV1Pure base ys := by
      refine decodeBits_pv1_eq base w ys (lrnBaseAssign a) cBase.1 ihBase.2.2 ?_
        (maxBitLen_le fun _ => bitLen_decodeBits_le _)
      funext i; dsimp only [ys, tailEnv, decodeEnv, lrnBaseAssign]; congr 1; funext j
      have hjLt := j.isLt; have hw : w ≠ 0 := by omega
      obtain ⟨hdiv, hmod⟩ := mul_add_div_mod hw i.val hjLt
      simp only [hw, ↓reduceDIte]; congr 1; exact Fin.ext (by simp [hdiv, hmod])
    have hBndEq (cur : Nat) (hcur : cur < 2 ^ w) :
        decodeBits (fun i : Fin ((lenPoly bound).eval w) => cBnd.1.evalAssign (lrnBndAssign cur ys) i) =
          evalPV1Pure bound (consEnv cur ys) :=
      decodeBits_pv1_eq bound w (consEnv cur ys) (lrnBndAssign cur ys) cBnd.1 ihBnd.2.2
        (decodeEnv_of_natBits _ _ (fun i => by
          cases i using Fin.cases with | zero => exact hcur | succ j => exact decodeBits_lt _)
          (fun i j => by
            have hjLt := j.isLt; have hw : w ≠ 0 := by omega
            obtain ⟨hdiv, hmod⟩ := mul_add_div_mod hw i.val hjLt
            dsimp only [lrnBndAssign]; simp only [hw, ↓reduceDIte, hdiv, hmod]
            cases i using Fin.cases <;> simp [consEnv]))
        (maxBitLen_le fun i => by
          cases i using Fin.cases with
          | zero => exact bitLen_le_iff_lt_two_pow.mpr hcur
          | succ j => exact bitLen_decodeBits_le _)
    have hWstPos : Wst ≠ 0 := Nat.ne_of_gt (PolyBound.eval_pos wStP w)
    let specLrn := evalLRN (evalPV1Pure base ys)
      (fun cur prev => evalPV1Pure step0 (consEnv cur (consEnv prev ys)))
      (fun cur prev => evalPV1Pure step1 (consEnv cur (consEnv prev ys)))
      (fun cur => evalPV1Pure bound (consEnv cur ys))
    have hLRN : ∀ x : Nat, x < 2 ^ w →
        evalLRN
          (decodeBits (fun i : Fin ((lenPoly base).eval w) => cBase.1.evalAssign (lrnBaseAssign a) i))
          (fun cur prev => decodeBits (fun i => cSt0.1.evalAssign (lrnStepAssign cur prev ys) i))
          (fun cur prev => decodeBits (fun i => cSt1.1.evalAssign (lrnStepAssign cur prev ys) i))
          (fun cur => decodeBits (fun i => cBnd.1.evalAssign (lrnBndAssign cur ys) i)) x = specLrn x := by
      intro x
      induction x using Nat.strongRecOn with
      | ind x ih =>
          intro hx; cases x with
          | zero => dsimp only [specLrn]; rw [evalLRN, evalLRN, hBaseEq]
          | succ m =>
              have hprevEq := ih ((m + 1) / 2) (by omega) (by omega)
              have hprevLt : specLrn ((m + 1) / 2) < 2 ^ Wst := by
                have hbl : bitLen (specLrn ((m + 1) / 2)) ≤ Wout :=
                  Nat.le_trans (pv1_poly_bitLen (.lrn base step0 step1 bound) (consEnv ((m + 1) / 2) ys))
                    (wOutP.eval_mono (maxBitLen_le fun i => by
                      cases i using Fin.cases with
                      | zero => simp only [consEnv, Fin.cases_zero]; exact bitLen_le_iff_lt_two_pow.mpr (by omega)
                      | succ j => exact bitLen_decodeBits_le _))
                exact Nat.lt_of_lt_of_le (bitLen_le_iff_lt_two_pow.mp hbl) (Nat.pow_le_pow_right (by omega) hWstOut)
              have hcurLt : m + 1 < 2 ^ Wst := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hWstW)
              dsimp only [specLrn] at hprevEq hprevLt ⊢
              rw [evalLRN, evalLRN, hprevEq, hBndEq (m + 1) hx,
                lrnStep_decodeEnv_eq step0 cSt0.1 ihSt0.2.2 a (m + 1) _ hcurLt hprevLt hWstW hWstPos,
                lrnStep_decodeEnv_eq step1 cSt1.1 ihSt1.2.2 a (m + 1) _ hcurLt hprevLt hWstW hWstPos]
    dsimp only [evalPV1Pure, evalPV1]
    exact congrArg (fun v => natBit v r.val) (hLRN _ (decodeBits_lt _))

private theorem pv1Func_shiftBit_spec (b : Bool) (w : Nat) :
    let b0 := CircuitBuilder.empty (1 * w)
    let outs : Fin (w + 1) → SemWire b0 := fun j =>
      match j.val with
      | 0 => SemWire.const b0 b
      | r + 1 => padSemWire (argSemWire (k := 1) b0 ⟨0, Nat.one_pos⟩) r
    let mc := castMultiOut (PolyBound.eval_id w).symm (toMultiCircuit b0 outs)
    mc.WellFormed ∧ mc.gates.length ≤ (PolyBound.const 0).eval w ∧
    ∀ (a : Assignment (1 * w)) (j : Fin (PolyBound.id.eval w)),
      mc.evalAssign a j =
        natBit (if b then 2 * decodeEnv w a ⟨0, Nat.one_pos⟩ + 1 else 2 * decodeEnv w a ⟨0, Nat.one_pos⟩)
          j.val := by
  intro b0 outs mc
  have hs0 := toMultiCircuit_spec b0 outs
  have hsc := castMultiOut_spec (PolyBound.eval_id w).symm (toMultiCircuit b0 outs)
  refine ⟨hsc.2.1.mpr hs0.1, by rw [hsc.1, hs0.2.1]; exact Nat.zero_le _, fun a j => ?_⟩
  rw [hsc.2.2 a j, hs0.2.2 a _]
  dsimp only [outs, Fin.val_cast]
  have hjlt : j.val < w + 1 := PolyBound.eval_id w ▸ j.isLt
  cases b <;>
    [simp only [Bool.false_eq_true, ↓reduceIte, natBit_two_mul];
     simp only [↓reduceIte, natBit_two_mul_succ]] <;>
  · cases hj : j.val with
    | zero => rfl
    | succ r =>
        rw [padSemWire_sem]; dsimp only [padBool]
        have hr : r < w := by omega
        simp only [hr, ↓reduceDIte, argSemWire_sem]

private theorem pv1Func_wrap_spec {k w wOut : Nat} {f : PV1Func false k}
    (hOut : wOut = (lenPoly f).eval w)
    (C : MultiCircuit (k * w) wOut) (hWf : C.WellFormed)
    (hLen : C.gates.length ≤ (pv1FuncSizePoly f).eval w)
    (hSem : ∀ (a : Assignment (k * w)) (j : Fin wOut),
      C.evalAssign a j = natBit (evalPV1Pure f (decodeEnv w a)) j.val) :
    PV1CircuitSpec f w (castMultiOut hOut C) :=
  let hsc := castMultiOut_spec hOut C
  ⟨hsc.2.1.mpr hWf, by rw [hsc.1]; exact hLen, fun a j => by rw [hsc.2.2 a j, hSem a _]; rfl⟩

/-- Well-formedness, polynomial gate-count bound, and exact binary-digit semantics of
`pv1FuncCircuit f w`. -/
theorem pv1FuncCircuit_spec : ∀ {k : Nat} (f : PV1Func false k) (w : Nat),
    (pv1FuncCircuit f w).WellFormed ∧
    (pv1FuncCircuit f w).gates.length ≤ (pv1FuncSizePoly f).eval w ∧
    ∀ (a : Assignment (k * w)) (j : Fin ((lenPoly f).eval w)),
      (pv1FuncCircuit f w).evalAssign a j = natBit (evalPV1Pure f (decodeEnv w a)) j.val
  | k, .zero _, w => by
      dsimp only [pv1FuncCircuit]; rw [pv1FuncCore]; dsimp only
      let b0 := CircuitBuilder.empty (k * w)
      let mc0 := toMultiCircuit (K := 1) b0 (fun _ => SemWire.const b0 false)
      let hs0 := toMultiCircuit_spec (K := 1) b0 (fun _ => SemWire.const b0 false)
      exact pv1Func_wrap_spec (PolyBound.eval_const 0 w).symm mc0 hs0.1
        (by rw [hs0.2.1]; exact Nat.zero_le _)
        fun a j => by rw [hs0.2.2 a j]; simp [evalPV1Pure, evalPV1, natBit, SemWire.const]
  | k, .proj i, w => by
      dsimp only [pv1FuncCircuit]; rw [pv1FuncCore]; dsimp only
      let b0 := CircuitBuilder.empty (k * w)
      let outs : Fin (w + 1) → SemWire b0 := fun j => padSemWire (argSemWire b0 i) j.val
      let hs0 := toMultiCircuit_spec b0 outs
      refine pv1Func_wrap_spec (PolyBound.eval_id w).symm (toMultiCircuit b0 outs) hs0.1
        (by rw [hs0.2.1]; exact Nat.zero_le _) fun a j => ?_
      rw [hs0.2.2 a j]; dsimp only [outs]; rw [padSemWire_sem]; dsimp only [padBool, evalPV1Pure, evalPV1]
      by_cases hj : j.val < w
      · simp only [hj, ↓reduceDIte, argSemWire_sem]
      · simp only [hj, ↓reduceDIte]; symm
        have h := natBit_decodeBits (fun r : Fin w => a ⟨i.val * w + r.val, by
          have hmul : i.val * w + w ≤ k * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w i.isLt
          omega⟩) j.val
        simpa only [decodeEnv, hj, ↓reduceDIte] using h
  | _, .s0, w => by
      dsimp only [pv1FuncCircuit]; rw [pv1FuncCore]
      simpa only [lenPoly, pv1FuncSizePoly, evalPV1Pure, evalPV1, Bool.false_eq_true, ↓reduceIte, Fin.zero_eta]
        using pv1Func_shiftBit_spec false w
  | _, .s1, w => by
      dsimp only [pv1FuncCircuit]; rw [pv1FuncCore]
      simpa only [lenPoly, pv1FuncSizePoly, evalPV1Pure, evalPV1, ↓reduceIte, Fin.zero_eta]
        using pv1Func_shiftBit_spec true w
  | _, .half, w => by
      dsimp only [pv1FuncCircuit]; rw [pv1FuncCore]; dsimp only
      let b0 := CircuitBuilder.empty (1 * w)
      let outs : Fin (w + 1) → SemWire b0 := fun j =>
        padSemWire (argSemWire (k := 1) b0 ⟨0, Nat.one_pos⟩) (j.val + 1)
      let hs0 := toMultiCircuit_spec b0 outs
      refine pv1Func_wrap_spec (PolyBound.eval_id w).symm (toMultiCircuit b0 outs) hs0.1
        (by rw [hs0.2.1]; exact Nat.zero_le _) fun a j => ?_
      rw [hs0.2.2 a j]; dsimp only [outs, evalPV1Pure, evalPV1]
      rw [natBit_div_two, padSemWire_sem]; dsimp only [padBool]
      by_cases hj : j.val + 1 < w
      · simp only [hj, ↓reduceDIte, argSemWire_sem]; rfl
      · simp only [hj, ↓reduceDIte]; symm
        have h := natBit_decodeBits (fun r : Fin w => a ⟨0 * w + r.val, by omega⟩) (j.val + 1)
        simpa only [decodeEnv, Fin.val_zero, hj, ↓reduceDIte] using h
  | _, .smash, w => by
      dsimp only [pv1FuncCircuit]; rw [pv1FuncCore]; dsimp only
      exact pv1Func_wrap_spec (Nat.one_mul ((w + 1) ^ 2)).symm (smashCircuit w).1
        (smashCircuit w).2.1.1 (smashCircuit w).2.1.2.1 (smashCircuit w).2.1.2.2
  | _, .cond, w => by
      dsimp only [pv1FuncCircuit]; rw [pv1FuncCore]; dsimp only
      exact pv1Func_wrap_spec (PolyBound.eval_id w).symm (condFuncCircuit w).1 (condFuncCircuit w).2.1.1
        (by simpa [pv1FuncSizePoly, PolyBound.eval] using (condFuncCircuit w).2.1.2.1)
        (condFuncCircuit w).2.1.2.2
  | _, .eqB, w => by
      dsimp only [pv1FuncCircuit]; rw [pv1FuncCore]; dsimp only
      exact pv1Func_wrap_spec (PolyBound.eval_const 1 w).symm (eqBFuncCircuit w).1 (eqBFuncCircuit w).2.1.1
        (by simpa [pv1FuncSizePoly, PolyBound.eval] using (eqBFuncCircuit w).2.1.2.1)
        (eqBFuncCircuit w).2.1.2.2
  | _, .leB, w => by
      dsimp only [pv1FuncCircuit]; rw [pv1FuncCore]; dsimp only
      exact pv1Func_wrap_spec (PolyBound.eval_const 1 w).symm (leBFuncCircuit w).1 (leBFuncCircuit w).2.1.1
        (by simpa [pv1FuncSizePoly, PolyBound.eval] using (leBFuncCircuit w).2.1.2.1)
        (leBFuncCircuit w).2.1.2.2
  | k, .comp (m := m) g hsF, w => by
      dsimp only [pv1FuncCircuit]; rw [pv1FuncCore]
      let wMid := (maxPolyFin (fun j => lenPoly (hsF j))).eval w
      exact pv1Func_comp_spec g hsF w (fun j => pv1FuncCircuit_spec (hsF j) w)
        (pv1FuncCircuit_spec g wMid)
  | _, .lrn (k := k) base step0 step1 bound, w => by
      dsimp only [pv1FuncCircuit]; rw [pv1FuncCore]
      let Wst := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w
      exact pv1Func_lrn_spec base bound step0 step1 w
        (pv1FuncCircuit_spec base w) (pv1FuncCircuit_spec step0 Wst)
        (pv1FuncCircuit_spec step1 Wst) (pv1FuncCircuit_spec bound w)
  | _, .oracleF hb, _ => by cases hb
  | _, .oracleG hb, _ => by cases hb

/-- Uniform bit-blasting circuit for any `PV1Term false ctx` at input bit-width `n`, defined via
`PV1Term.toFunc` so term and function compilation share one verified pipeline. -/
def pv1BitCircuit {ctx : Nat} (n : Nat) (t : PV1Term false ctx) :
    MultiCircuit (ctx * n) ((lenPoly t.toFunc).eval n) :=
  pv1FuncCircuit t.toFunc n

/-- Alias for `pv1BitCircuit`. -/
abbrev pv1TermCircuit {ctx : Nat} (n : Nat) (t : PV1Term false ctx) :
    MultiCircuit (ctx * n) ((lenPoly t.toFunc).eval n) :=
  pv1BitCircuit n t

/-- Explicit polynomial gate-count upper bound for `pv1BitCircuit n t`. -/
theorem pv1TermCircuit_poly_size {ctx : Nat} (t : PV1Term false ctx) :
    ∃ p : PolyBound, ∀ n : Nat, (pv1BitCircuit n t).gates.length ≤ p.eval n :=
  ⟨pv1FuncSizePoly t.toFunc, fun n => (pv1FuncCircuit_spec t.toFunc n).2.1⟩

/-- **Exact Semantic Agreement of Compiled `EF` Circuit Extensions (`evalPV1Circuit_eq_natBits`):**
Compiling `pv1BitCircuit n t` into acyclic Extended Frege extension definitions via
`compileMultiCircuitToExt` yields wire formulas whose evaluation under `extendAssign` matches
the exact binary digits of `evalTerm defaultOracleFamily (decodeEnv n a) t` on every `n`-bit
input assignment `a`. -/
theorem evalPV1Circuit_eq_natBits {ctx : Nat} (n : Nat) (t : PV1Term false ctx)
    (a : Assignment (ctx * n)) (j : Fin ((lenPoly t.toFunc).eval n)) :
    let mc := pv1BitCircuit n t
    extDefsValid (ctx * n) mc.gates.length 0 (compileMultiCircuitToExt mc) = true ∧
    (wireToFrege mc.gates.length (mc.outputs.get (j.cast mc.outputs_len.symm))).eval
      (extendAssign a (compileMultiCircuitToExt mc)) =
      natBit (evalTerm defaultOracleFamily (decodeEnv n a) t) j.val := by
  have hsp := pv1FuncCircuit_spec t.toFunc n
  refine ⟨compileMultiCircuitToExt_valid _ hsp.1.2, ?_⟩
  have hwf : (pv1BitCircuit n t).WellFormed := hsp.1
  have hval := wireToFrege_eval_compileMultiCircuit (pv1BitCircuit n t) hwf.2 a
    (w := (pv1BitCircuit n t).outputs.get (j.cast (pv1BitCircuit n t).outputs_len.symm))
    (hwf.1 _ (List.getElem_mem _))
  rw [hval]
  have hev := hsp.2.2 a j
  dsimp only [MultiCircuit.evalAssign, pv1BitCircuit] at hev ⊢
  rw [hev, evalPV1Pure, evalPV1_termToFunc]

/-- Explicit polynomial gate-count upper bound for `qfCircuit n φ`. -/
def qfSizePoly {ctx : Nat} : PV1QFFormula false ctx → PolyBound
  | .bot | .top => PolyBound.const 0
  | .eq t₁ t₂ =>
      let w1 := lenPoly t₁.toFunc
      let w2 := lenPoly t₂.toFunc
      (((PolyBound.const ctx).mul PolyBound.id).add (pv1FuncSizePoly t₁.toFunc)).add
        ((((PolyBound.const ctx).mul PolyBound.id).add (pv1FuncSizePoly t₂.toFunc)).add
          ((PolyBound.const 10).mul (w1.max w2)))
  | .le t₁ t₂ =>
      let w1 := lenPoly t₁.toFunc
      let w2 := lenPoly t₂.toFunc
      (((PolyBound.const ctx).mul PolyBound.id).add (pv1FuncSizePoly t₁.toFunc)).add
        ((((PolyBound.const ctx).mul PolyBound.id).add (pv1FuncSizePoly t₂.toFunc)).add
          ((PolyBound.const 14).mul (w1.max w2)))
  | .neg φ =>
      (((PolyBound.const ctx).mul PolyBound.id).add (qfSizePoly φ)).add (PolyBound.const 2)
  | .conj φ ψ | .disj φ ψ | .impl φ ψ =>
      (((PolyBound.const ctx).mul PolyBound.id).add (qfSizePoly φ)).add
        ((((PolyBound.const ctx).mul PolyBound.id).add (qfSizePoly ψ)).add (PolyBound.const 4))

/-- Helper: decode padded output bits of `pv1FuncCircuit t.toFunc n` to `evalTerm`. -/
theorem decodeBits_pv1Term {ctx : Nat} (n : Nat) (t : PV1Term false ctx)
    (a : Assignment (ctx * n)) :
    decodeBits (fun i : Fin ((lenPoly t.toFunc).eval n) =>
      (pv1FuncCircuit t.toFunc n).evalAssign a i) =
      evalTerm defaultOracleFamily (decodeEnv n a) t := by
  have hsp := pv1FuncCircuit_spec t.toFunc n
  apply eq_of_natBit_eq; intro r; rw [natBit_decodeBits]
  by_cases hr : r < (lenPoly t.toFunc).eval n
  · simp only [hr, ↓reduceDIte, hsp.2.2 a ⟨r, hr⟩, evalPV1Pure, evalPV1_termToFunc]
  · simp only [hr, ↓reduceDIte]; symm
    exact natBit_eq_zero_of_bitLen_le (by
      rw [← evalPV1_termToFunc]
      exact Nat.le_trans (pv1_poly_bitLen t.toFunc _) ((lenPoly t.toFunc).eval_mono (maxBitLen_decodeEnv_le n a))) hr

private abbrev qf1 {N : Nat} (b : CircuitBuilder N) (o : SemWire b) :
    Σ' (C : MultiCircuit N 1), C.WellFormed :=
  ⟨toMultiCircuit (K := 1) b (fun _ => o), (toMultiCircuit_spec (K := 1) b (fun _ => o)).1⟩

private def qfCmpCore {ctx : Nat} (isEq : Bool) (n : Nat) (t₁ t₂ : PV1Term false ctx) :
    Σ' (C : MultiCircuit (ctx * n) 1), C.WellFormed :=
  let b0 := CircuitBuilder.empty (ctx * n)
  let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
  let c1 := pv1FuncCore t₁.toFunc n
  let c2 := pv1FuncCore t₂.toFunc n
  let s1 := mkSub b0 inW c1.1 c1.2
  let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) c2.1 c2.2
  let w1 := (lenPoly t₁.toFunc).eval n
  let w2 := (lenPoly t₂.toFunc).eval n
  let cmpIn : Fin (w1 + w2) → SemWire s2.builder := fun idx =>
    if h : idx.val < w1 then (s1.outs ⟨idx.val, h⟩).lift s2.pref
    else s2.outs ⟨idx.val - w1, by omega⟩
  let cmp := qfCmpSub isEq w1 w2
  let sCmp := mkSub s2.builder cmpIn cmp.1 cmp.2.1
  qf1 sCmp.builder (sCmp.outs ⟨0, Nat.one_pos⟩)

private def qfBinCore {ctx : Nat} (isAnd : Bool) (n : Nat)
    (c1 c2 : Σ' (C : MultiCircuit (ctx * n) 1), C.WellFormed) :
    Σ' (C : MultiCircuit (ctx * n) 1), C.WellFormed :=
  let b0 := CircuitBuilder.empty (ctx * n)
  let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
  let s1 := mkSub b0 inW c1.1 c1.2
  let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) c2.1 c2.2
  let wL := (s1.outs 0).lift s2.pref
  let wR := s2.outs 0
  match isAnd with
  | true => let sa := mkAnd s2.builder wL wR; qf1 sa.builder sa.out
  | false => let so := mkOr s2.builder wL wR; qf1 so.builder so.out

/-- Compiled circuit core for a quantifier-free `PV₁` formula `φ : PV1QFFormula false ctx` at bit
width `n`, returning a well-formed single-output `MultiCircuit (ctx * n) 1`. -/
def qfCore {ctx : Nat} (n : Nat) :
    PV1QFFormula false ctx → Σ' (C : MultiCircuit (ctx * n) 1), C.WellFormed
  | .bot => let b0 := CircuitBuilder.empty (ctx * n); qf1 b0 (SemWire.const b0 false)
  | .top => let b0 := CircuitBuilder.empty (ctx * n); qf1 b0 (SemWire.const b0 true)
  | .eq t₁ t₂ => qfCmpCore true n t₁ t₂
  | .le t₁ t₂ => qfCmpCore false n t₁ t₂
  | .neg φ =>
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let c1 := qfCore n φ
      let s1 := mkSub b0 inW c1.1 c1.2
      let sn := mkNot s1.builder (s1.outs 0)
      qf1 sn.builder sn.out
  | .conj φ ψ => qfBinCore true n (qfCore n φ) (qfCore n ψ)
  | .disj φ ψ => qfBinCore false n (qfCore n φ) (qfCore n ψ)
  | .impl φ ψ =>
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let c1 := qfCore n φ
      let c2 := qfCore n ψ
      let s1 := mkSub b0 inW c1.1 c1.2
      let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) c2.1 c2.2
      let sn := mkNot s2.builder ((s1.outs 0).lift s2.pref)
      let so := mkOr sn.builder sn.out ((s2.outs 0).lift sn.pref)
      qf1 so.builder so.out

/-- Single-output circuit `MultiCircuit (ctx * n) 1` evaluating quantifier-free `PV₁` formula `φ`. -/
def qfCircuit {ctx : Nat} (n : Nat) (φ : PV1QFFormula false ctx) : MultiCircuit (ctx * n) 1 :=
  (qfCore n φ).1

private abbrev QFCircuitSpec {ctx : Nat} (n : Nat) (φ : PV1QFFormula false ctx)
    (C : MultiCircuit (ctx * n) 1) : Prop :=
  C.WellFormed ∧ C.gates.length ≤ (qfSizePoly φ).eval n ∧
  ∀ a : Assignment (ctx * n),
    C.evalAssign a ⟨0, Nat.one_pos⟩ = evalQF defaultOracleFamily (decodeEnv n a) φ

private theorem qfCmp_spec {ctx : Nat} (isEq : Bool) (n : Nat) (t₁ t₂ : PV1Term false ctx) :
    QFCircuitSpec n (cond isEq (.eq t₁ t₂) (.le t₁ t₂)) (qfCmpCore isEq n t₁ t₂).1 := by
  let b0 := CircuitBuilder.empty (ctx * n)
  let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
  let c1 := pv1FuncCore t₁.toFunc n
  let c2 := pv1FuncCore t₂.toFunc n
  have hsp1 := pv1FuncCircuit_spec t₁.toFunc n
  have hsp2 := pv1FuncCircuit_spec t₂.toFunc n
  dsimp only [pv1FuncCircuit] at hsp1 hsp2
  let s1 := mkSub b0 inW c1.1 c1.2
  let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) c2.1 c2.2
  let w1 := (lenPoly t₁.toFunc).eval n
  let w2 := (lenPoly t₂.toFunc).eval n
  let cmpIn : Fin (w1 + w2) → SemWire s2.builder := fun idx =>
    if h : idx.val < w1 then (s1.outs ⟨idx.val, h⟩).lift s2.pref
    else s2.outs ⟨idx.val - w1, by omega⟩
  have hc1 : c1.1.gates.length ≤ (pv1FuncSizePoly t₁.toFunc).eval n := hsp1.2.1
  have hc2 : c2.1.gates.length ≤ (pv1FuncSizePoly t₂.toFunc).eval n := hsp2.2.1
  have hb1 := Nat.le_trans (Nat.add_le_add (mul_le_const_mul_id ctx n) hc1)
    (PolyBound.le_eval_add _ _ n)
  have hb2 := Nat.le_trans (Nat.add_le_add (mul_le_const_mul_id ctx n) hc2)
    (PolyBound.le_eval_add _ _ n)
  have hM : max w1 w2 ≤ ((lenPoly t₁.toFunc).max (lenPoly t₂.toFunc)).eval n :=
    Nat.max_le.mpr ⟨PolyBound.le_eval_max_left _ _ n, PolyBound.le_eval_max_right _ _ n⟩
  have hd1 : ∀ a, decodeBits (fun i : Fin w1 => (cmpIn ⟨i.val, by omega⟩).sem a) =
      evalTerm defaultOracleFamily (decodeEnv n a) t₁ := fun a => by
    rw [show (fun i : Fin w1 => (cmpIn ⟨i.val, by omega⟩).sem a) =
        fun i : Fin w1 => (pv1FuncCircuit t₁.toFunc n).evalAssign a i from
      funext fun i => by
        simp only [cmpIn, i.isLt, ↓reduceDIte, SemWire.lift, s1.sem_eq, inW, SemWire.lit, beq_true]
        rfl]
    exact decodeBits_pv1Term n t₁ a
  have hd2 : ∀ a, decodeBits (fun i : Fin w2 => (cmpIn ⟨w1 + i.val, by omega⟩).sem a) =
      evalTerm defaultOracleFamily (decodeEnv n a) t₂ := fun a => by
    rw [show (fun i : Fin w2 => (cmpIn ⟨w1 + i.val, by omega⟩).sem a) =
        fun i : Fin w2 => (pv1FuncCircuit t₂.toFunc n).evalAssign a i from
      funext fun i => by
        simp only [cmpIn, show ¬(w1 + i.val < w1) by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
          s2.sem_eq, SemWire.lift, inW, SemWire.lit, beq_true]; rfl]
    exact decodeBits_pv1Term n t₂ a
  let cmp := qfCmpSub isEq w1 w2
  let sCmp := mkSub s2.builder cmpIn cmp.1 cmp.2.1
  let hs := toMultiCircuit_spec (K := 1) sCmp.builder (fun _ => sCmp.outs ⟨0, Nat.one_pos⟩)
  dsimp only [qfCmpCore]
  refine ⟨hs.1, ?_, fun a => ?_⟩
  · have h1 := s1.len_eq
    have h2 := s2.len_eq
    have h3 := sCmp.len_eq
    have hcmp := cmp.2.2.1
    have hb0 : b0.gates.length = 0 := rfl
    have hb3 : (w1 + w2) + cmp.1.gates.length ≤
        ((PolyBound.const (cond isEq 10 14)).mul ((lenPoly t₁.toFunc).max (lenPoly t₂.toFunc))).eval n := by
      rw [PolyBound.eval_mul, PolyBound.eval_const]
      cases isEq <;> dsimp only [cond] at hcmp ⊢
      · have := Nat.mul_le_mul (by omega : 11 ≤ 15) hM; omega
      · have := Nat.mul_le_mul (by omega : 8 ≤ 11) hM; omega
    have hb23 := Nat.le_trans (Nat.add_le_add hb2 hb3) (PolyBound.le_eval_add _ _ n)
    have hb123 := Nat.le_trans (Nat.add_le_add hb1 hb23) (PolyBound.le_eval_add _ _ n)
    cases isEq <;> rw [hs.2.1] <;> dsimp only [qfSizePoly, cond] at hb123 ⊢ <;> omega
  · rw [hs.2.2 a ⟨0, Nat.one_pos⟩, sCmp.sem_eq, cmp.2.2.2.1, hd1 a, hd2 a]
    cases isEq <;> rfl

private theorem qfBin_spec {ctx : Nat} (isAnd : Bool) (n : Nat) (φ ψ : PV1QFFormula false ctx)
    (c1 c2 : Σ' (C : MultiCircuit (ctx * n) 1), C.WellFormed)
    (ih1 : QFCircuitSpec n φ c1.1) (ih2 : QFCircuitSpec n ψ c2.1) :
    QFCircuitSpec n (cond isAnd (.conj φ ψ) (.disj φ ψ)) (qfBinCore isAnd n c1 c2).1 := by
  let b0 := CircuitBuilder.empty (ctx * n)
  let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
  let s1 := mkSub b0 inW c1.1 c1.2
  let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) c2.1 c2.2
  have hb1 := Nat.le_trans (Nat.add_le_add (mul_le_const_mul_id ctx n) ih1.2.1)
    (PolyBound.le_eval_add _ _ n)
  have hb2 := Nat.le_trans (Nat.add_le_add (mul_le_const_mul_id ctx n) ih2.2.1)
    (PolyBound.le_eval_add _ _ n)
  have hb3 : 1 ≤ (PolyBound.const 4).eval n := by rw [PolyBound.eval_const]; omega
  have hb23 := Nat.le_trans (Nat.add_le_add hb2 hb3) (PolyBound.le_eval_add _ _ n)
  have hb123 := Nat.le_trans (Nat.add_le_add hb1 hb23) (PolyBound.le_eval_add _ _ n)
  have hin1 : ∀ a : Assignment (ctx * n), (fun v : Fin (ctx * n) => (inW v).sem a) = a := fun a => by
    funext v; simp [inW, SemWire.lit]
  have hin2 : ∀ a : Assignment (ctx * n), (fun v : Fin (ctx * n) => ((inW v).lift s1.pref).sem a) = a := hin1
  have h1 := s1.len_eq; have h2 := s2.len_eq; have hb0 : b0.gates.length = 0 := rfl
  cases isAnd
  · let so := mkOr s2.builder ((s1.outs 0).lift s2.pref) (s2.outs 0)
    let hs := toMultiCircuit_spec (K := 1) so.builder (fun _ => so.out)
    dsimp only [qfBinCore, cond]
    refine ⟨hs.1, ?_, fun a => ?_⟩
    · have h3 := so.len_le; rw [hs.2.1]; dsimp only [qfSizePoly]; omega
    · rw [hs.2.2 a ⟨0, Nat.one_pos⟩, so.sem_eq]; dsimp only [SemWire.lift]
      rw [s1.sem_eq 0 a, s2.sem_eq 0 a, hin1 a, hin2 a]
      exact congrArg₂ (· || ·) (ih1.2.2 a) (ih2.2.2 a)
  · let sa := mkAnd s2.builder ((s1.outs 0).lift s2.pref) (s2.outs 0)
    let hs := toMultiCircuit_spec (K := 1) sa.builder (fun _ => sa.out)
    dsimp only [qfBinCore, cond]
    refine ⟨hs.1, ?_, fun a => ?_⟩
    · have h3 := sa.len_le; rw [hs.2.1]; dsimp only [qfSizePoly]; omega
    · rw [hs.2.2 a ⟨0, Nat.one_pos⟩, sa.sem_eq]; dsimp only [SemWire.lift]
      rw [s1.sem_eq 0 a, s2.sem_eq 0 a, hin1 a, hin2 a]
      exact congrArg₂ (· && ·) (ih1.2.2 a) (ih2.2.2 a)

/-- Well-formedness, polynomial gate bound, and exact semantics of `qfCircuit n φ`. -/
theorem qfCircuit_spec {ctx : Nat} (n : Nat) : ∀ (φ : PV1QFFormula false ctx),
    (qfCircuit n φ).WellFormed ∧
    (qfCircuit n φ).gates.length ≤ (qfSizePoly φ).eval n ∧
    ∀ a : Assignment (ctx * n),
      (qfCircuit n φ).evalAssign a ⟨0, Nat.one_pos⟩ =
        evalQF defaultOracleFamily (decodeEnv n a) φ
  | .bot => by
      dsimp only [qfCircuit]; rw [qfCore]; dsimp only
      let b0 := CircuitBuilder.empty (ctx * n)
      let hs := toMultiCircuit_spec (K := 1) b0 (fun _ => SemWire.const b0 false)
      exact ⟨hs.1, by rw [hs.2.1]; exact Nat.zero_le _, fun a => by rw [hs.2.2]; rfl⟩
  | .top => by
      dsimp only [qfCircuit]; rw [qfCore]; dsimp only
      let b0 := CircuitBuilder.empty (ctx * n)
      let hs := toMultiCircuit_spec (K := 1) b0 (fun _ => SemWire.const b0 true)
      exact ⟨hs.1, by rw [hs.2.1]; exact Nat.zero_le _, fun a => by rw [hs.2.2]; rfl⟩
  | .eq t₁ t₂ => by
      dsimp only [qfCircuit]; rw [qfCore]
      exact qfCmp_spec true n t₁ t₂
  | .le t₁ t₂ => by
      dsimp only [qfCircuit]; rw [qfCore]
      exact qfCmp_spec false n t₁ t₂
  | .neg φ => by
      dsimp only [qfCircuit]; rw [qfCore]; dsimp only
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let c1 := qfCore n φ
      have ih1 := qfCircuit_spec n φ; dsimp only [qfCircuit] at ih1
      let s1 := mkSub b0 inW c1.1 c1.2
      let sn := mkNot s1.builder (s1.outs 0)
      let hs := toMultiCircuit_spec (K := 1) sn.builder (fun _ => sn.out)
      refine ⟨hs.1, ?_, fun a => ?_⟩
      · have h1 := s1.len_eq; have h2 := sn.len_le; have hb0 : b0.gates.length = 0 := rfl
        have hc1 : c1.1.gates.length ≤ (qfSizePoly φ).eval n := ih1.2.1
        have hb1 := Nat.le_trans (Nat.add_le_add (mul_le_const_mul_id ctx n) hc1)
          (PolyBound.le_eval_add _ _ n)
        have hb12 := Nat.le_trans (Nat.add_le_add hb1
          (by rw [PolyBound.eval_const]; omega : 1 ≤ (PolyBound.const 2).eval n)) (PolyBound.le_eval_add _ _ n)
        rw [hs.2.1]; dsimp only [qfSizePoly]; omega
      · rw [hs.2.2 a ⟨0, Nat.one_pos⟩, sn.sem_eq]; dsimp only
        rw [s1.sem_eq 0 a, show (fun v : Fin (ctx * n) => (inW v).sem a) = a from
          funext fun v => by simp [inW, SemWire.lit]]
        exact congrArg Bool.not (ih1.2.2 a)
  | .conj φ ψ => by
      dsimp only [qfCircuit]; rw [qfCore]
      exact qfBin_spec true n φ ψ (qfCore n φ) (qfCore n ψ) (qfCircuit_spec n φ) (qfCircuit_spec n ψ)
  | .disj φ ψ => by
      dsimp only [qfCircuit]; rw [qfCore]
      exact qfBin_spec false n φ ψ (qfCore n φ) (qfCore n ψ) (qfCircuit_spec n φ) (qfCircuit_spec n ψ)
  | .impl φ ψ => by
      dsimp only [qfCircuit]; rw [qfCore]; dsimp only
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let c1 := qfCore n φ; let c2 := qfCore n ψ
      have ih1 := qfCircuit_spec n φ; have ih2 := qfCircuit_spec n ψ
      dsimp only [qfCircuit] at ih1 ih2
      let s1 := mkSub b0 inW c1.1 c1.2
      let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) c2.1 c2.2
      let sn := mkNot s2.builder ((s1.outs 0).lift s2.pref)
      let so := mkOr sn.builder sn.out ((s2.outs 0).lift sn.pref)
      let hs := toMultiCircuit_spec (K := 1) so.builder (fun _ => so.out)
      refine ⟨hs.1, ?_, fun a => ?_⟩
      · have h1 := s1.len_eq; have h2 := s2.len_eq; have h3 := sn.len_le; have h4 := so.len_le
        have hb0 : b0.gates.length = 0 := rfl
        have hc1 : c1.1.gates.length ≤ (qfSizePoly φ).eval n := ih1.2.1
        have hc2 : c2.1.gates.length ≤ (qfSizePoly ψ).eval n := ih2.2.1
        have hb1 := Nat.le_trans (Nat.add_le_add (mul_le_const_mul_id ctx n) hc1)
          (PolyBound.le_eval_add _ _ n)
        have hb2 := Nat.le_trans (Nat.add_le_add (mul_le_const_mul_id ctx n) hc2)
          (PolyBound.le_eval_add _ _ n)
        have hb23 := Nat.le_trans (Nat.add_le_add hb2
          (by rw [PolyBound.eval_const]; omega : 2 ≤ (PolyBound.const 4).eval n)) (PolyBound.le_eval_add _ _ n)
        have hb123 := Nat.le_trans (Nat.add_le_add hb1 hb23) (PolyBound.le_eval_add _ _ n)
        rw [hs.2.1]; dsimp only [qfSizePoly]; omega
      · rw [hs.2.2 a ⟨0, Nat.one_pos⟩, so.sem_eq, sn.sem_eq]; dsimp only [SemWire.lift]
        have hin1 : (fun v : Fin (ctx * n) => (inW v).sem a) = a := funext fun v => by simp [inW, SemWire.lit]
        have hin2 : (fun v : Fin (ctx * n) => ((inW v).lift s1.pref).sem a) = a := hin1
        rw [s1.sem_eq 0 a, s2.sem_eq 0 a, hin1, hin2]
        exact congrArg₂ (fun b₁ b₂ => !b₁ || b₂) (ih1.2.2 a) (ih2.2.2 a)

/-! ## Section 2A: Constructive `EF0` Propositional Calculus & Simplification Rules -/

private def ttC {k b : Nat} (F : FregeFormula k) (h : ∀ a : Fin k → Bool, F.eval a = true)
    (hc : ttBound k F ≤ b := by decide) :
    @EF0 k [] F b :=
  (ttComplete F h).le hc

private def schNotNotI :
    @EF0 1 [] ((FregeFormula.var 0).imp (FregeFormula.var 0).neg.neg) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, FregeFormula.neg]; cases a 0 <;> rfl

private def schNotNotE :
    @EF0 1 [] ((FregeFormula.var 0).neg.neg.imp (.var 0)) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, FregeFormula.neg]; cases a 0 <;> rfl

private def schContra :
    @EF0 2 [] ((FregeFormula.var 0).imp ((FregeFormula.var 0).neg.imp (.var 1))) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, FregeFormula.neg]; cases a 0 <;> cases a 1 <;> rfl

private def schAndI :
    @EF0 2 [] ((FregeFormula.var 0).imp ((FregeFormula.var 1).imp (fregeAnd (.var 0) (.var 1)))) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, fregeAnd_eval]; cases a 0 <;> cases a 1 <;> rfl

private def schAndEL :
    @EF0 2 [] ((fregeAnd (.var 0) (.var 1)).imp (.var 0)) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, fregeAnd_eval]; cases a 0 <;> cases a 1 <;> rfl

private def schAndER :
    @EF0 2 [] ((fregeAnd (.var 0) (.var 1)).imp (.var 1)) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, fregeAnd_eval]; cases a 0 <;> cases a 1 <;> rfl

private def schOrIL :
    @EF0 2 [] ((FregeFormula.var 0).imp (fregeOr (.var 0) (.var 1))) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, fregeOr_eval]; cases a 0 <;> cases a 1 <;> rfl

private def schOrIR :
    @EF0 2 [] ((FregeFormula.var 1).imp (fregeOr (.var 0) (.var 1))) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, fregeOr_eval]; cases a 0 <;> cases a 1 <;> rfl

private def schOrE :
    @EF0 3 []
      ((fregeOr (.var 0) (.var 1)).imp
        (((FregeFormula.var 0).imp (.var 2)).imp
          (((FregeFormula.var 1).imp (.var 2)).imp (.var 2)))) (2 * coreC) :=
  ttC _ fun a => by
    simp only [FregeFormula.eval, fregeOr_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

private def schByCases :
    @EF0 2 []
      (((FregeFormula.var 0).imp (.var 1)).imp (((FregeFormula.var 0).neg.imp (.var 1)).imp (.var 1)))
      coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, FregeFormula.neg]; cases a 0 <;> cases a 1 <;> rfl

private def schImpTrans :
    @EF0 3 []
      (((FregeFormula.var 0).imp (.var 1)).imp
        (((FregeFormula.var 1).imp (.var 2)).imp ((FregeFormula.var 0).imp (.var 2))))
      (2 * coreC) :=
  ttC _ fun a => by
    simp only [FregeFormula.eval]; cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

private def schImpContra :
    @EF0 2 []
      (((FregeFormula.var 0).imp (.var 1)).imp ((FregeFormula.var 1).neg.imp (FregeFormula.var 0).neg))
      coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, FregeFormula.neg]; cases a 0 <;> cases a 1 <;> rfl

private def schIffIntro :
    @EF0 2 []
      (((FregeFormula.var 0).imp (.var 1)).imp
        (((FregeFormula.var 1).imp (.var 0)).imp (fregeIff (.var 0) (.var 1))))
      coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, fregeIff_eval]; cases a 0 <;> cases a 1 <;> rfl

private def schIffTopI :
    @EF0 1 [] ((FregeFormula.var 0).imp (fregeIff (.var 0) fregeTop)) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, fregeIff_eval, fregeTop_eval]; cases a 0 <;> rfl

private def schIffTopE :
    @EF0 1 [] ((fregeIff (.var 0) fregeTop).imp (.var 0)) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, fregeIff_eval, fregeTop_eval]; cases a 0 <;> rfl

private def schIffBotI :
    @EF0 1 [] ((FregeFormula.var 0).neg.imp (fregeIff (.var 0) .falsum)) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, FregeFormula.neg, fregeIff_eval]; cases a 0 <;> rfl

private def schIffBotE :
    @EF0 1 [] ((fregeIff (.var 0) .falsum).imp (FregeFormula.var 0).neg) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, FregeFormula.neg, fregeIff_eval]; cases a 0 <;> rfl

private def schIffNotBot :
    @EF0 0 [] (fregeIff FregeFormula.falsum.neg fregeTop) coreC :=
  ttC _ fun _ => by simp only [FregeFormula.eval, FregeFormula.neg, fregeIff_eval, fregeTop_eval]; rfl

private def schIffNotTop :
    @EF0 0 [] (fregeIff fregeTop.neg .falsum) coreC :=
  ttC _ fun _ => by simp only [FregeFormula.eval, FregeFormula.neg, fregeIff_eval, fregeTop_eval]; rfl

private def schIffBotBot :
    @EF0 0 [] (fregeIff (fregeIff .falsum .falsum) fregeTop) coreC :=
  ttC _ fun _ => by simp only [FregeFormula.eval, fregeIff_eval, fregeTop_eval]; rfl

private def schIffOrBotL :
    @EF0 1 [] (fregeIff (fregeOr .falsum (.var 0)) (.var 0)) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, fregeIff_eval, fregeOr_eval]; cases a 0 <;> rfl

private def schIffOrBotR :
    @EF0 1 [] (fregeIff (fregeOr (.var 0) .falsum) (.var 0)) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, fregeIff_eval, fregeOr_eval]; cases a 0 <;> rfl

private def schIffOrTopL :
    @EF0 1 [] (fregeIff (fregeOr fregeTop (.var 0)) fregeTop) coreC :=
  ttC _ fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeOr_eval, fregeTop_eval]; cases a 0 <;> rfl

private def schIffOrTopR :
    @EF0 1 [] (fregeIff (fregeOr (.var 0) fregeTop) fregeTop) coreC :=
  ttC _ fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeOr_eval, fregeTop_eval]; cases a 0 <;> rfl

private def schIffAndTopL :
    @EF0 1 [] (fregeIff (fregeAnd fregeTop (.var 0)) (.var 0)) coreC :=
  ttC _ fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval, fregeTop_eval]; cases a 0 <;> rfl

private def schIffAndTopR :
    @EF0 1 [] (fregeIff (fregeAnd (.var 0) fregeTop) (.var 0)) coreC :=
  ttC _ fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval, fregeTop_eval]; cases a 0 <;> rfl

private def schIffAndBotL :
    @EF0 1 [] (fregeIff (fregeAnd .falsum (.var 0)) .falsum) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval]; cases a 0 <;> rfl

private def schIffAndBotR :
    @EF0 1 [] (fregeIff (fregeAnd (.var 0) .falsum) .falsum) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval]; cases a 0 <;> rfl

private def schIffSelfTop :
    @EF0 1 [] (fregeIff (fregeIff (.var 0) (.var 0)) fregeTop) coreC :=
  ttC _ fun a => by simp only [FregeFormula.eval, fregeIff_eval, fregeTop_eval]; cases a 0 <;> rfl

private def schMuxTrue :
    @EF0 3 []
      ((FregeFormula.var 0).imp (fregeIff (muxF (.var 0) (.var 1) (.var 2)) (.var 1)))
      (4 * coreC) :=
  ttC _ fun a => by
    simp only [muxF, FregeFormula.eval, FregeFormula.neg, fregeIff_eval, fregeOr_eval, fregeAnd_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

private def schMuxFalse :
    @EF0 3 []
      ((FregeFormula.var 0).neg.imp
        (fregeIff (muxF (.var 0) (.var 1) (.var 2)) (.var 2))) (4 * coreC) :=
  ttC _ fun a => by
    simp only [muxF, FregeFormula.eval, FregeFormula.neg, fregeIff_eval, fregeOr_eval, fregeAnd_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

private def schIffSymmRaw :
    @EF0 2 [] ((fregeIff (.var 0) (.var 1)).imp (fregeIff (.var 1) (.var 0))) coreC :=
  ttC _ fun a => by
    simp only [FregeFormula.eval, fregeIff_eval]; cases a 0 <;> cases a 1 <;> rfl

private def schIffTransRaw :
    @EF0 3 []
      ((fregeIff (.var 0) (.var 1)).imp
        ((fregeIff (.var 1) (.var 2)).imp (fregeIff (.var 0) (.var 2)))) (2 * coreC) :=
  ttC _ fun a => by
    simp only [FregeFormula.eval, fregeIff_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

private def schImpAndPair :
    @EF0 4 []
      (((FregeFormula.var 0).imp (.var 1)).imp (((FregeFormula.var 2).imp (.var 3)).imp
        ((fregeAnd (.var 0) (.var 2)).imp (fregeAnd (.var 1) (.var 3))))) (20 * coreC) :=
  ttC _ fun a => by
    simp only [FregeFormula.eval, fregeAnd_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> rfl

private def schImpPost :
    @EF0 4 []
      (((FregeFormula.var 0).imp ((FregeFormula.var 1).imp (.var 2))).imp
        (((FregeFormula.var 3).imp (.var 1)).imp
          ((FregeFormula.var 0).imp ((FregeFormula.var 3).imp (.var 2))))) (20 * coreC) :=
  ttC _ fun a => by
    simp only [FregeFormula.eval]; cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> rfl

private def schPairImp2 :
    @EF0 4 []
      (((FregeFormula.var 0).imp ((FregeFormula.var 1).imp (.var 2))).imp
        (((FregeFormula.var 0).imp ((FregeFormula.var 1).imp (.var 3))).imp
          ((FregeFormula.var 0).imp ((FregeFormula.var 1).imp (fregeAnd (.var 2) (.var 3))))))
      (20 * coreC) :=
  ttC _ fun a => by
    simp only [FregeFormula.eval, fregeAnd_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> rfl

private def schK :
    @EF0 2 [] ((FregeFormula.var 0).imp ((FregeFormula.var 1).imp (.var 0))) coreC :=
  ttC _ fun a => by
    simp only [FregeFormula.eval]; cases a 0 <;> cases a 1 <;> rfl

attribute [irreducible] schNotNotI schNotNotE schContra schAndI schAndEL schAndER
  schOrIL schOrIR schOrE schByCases schImpTrans schImpContra schIffIntro
  schIffTopI schIffTopE schIffBotI schIffBotE schIffNotBot schIffNotTop schIffBotBot
  schIffOrBotL schIffOrBotR schIffOrTopL schIffOrTopR schIffAndTopL schIffAndTopR
  schIffAndBotL schIffAndBotR schIffSelfTop schMuxTrue schMuxFalse
  schIffSymmRaw schIffTransRaw schImpAndPair schImpPost schPairImp2 schK

/-- Derivation of `fregeTop` in `EF0`. -/
def EF0.top {n : Nat} (hyps : List (FregeFormula n)) : EF0 hyps fregeTop 5 :=
  EF0.id hyps .falsum

/-- Derivation of `¬⊥` in `EF0`. -/
def EF0.notBot {n : Nat} (hyps : List (FregeFormula n)) : EF0 hyps FregeFormula.falsum.neg 5 :=
  EF0.id hyps .falsum

/-- Double-negation introduction `φ → ¬¬φ` in `EF0`. -/
def EF0.notNotI {n : Nat} {hyps : List (FregeFormula n)} {φ : FregeFormula n} {b : Nat}
    (d : EF0 hyps φ b) : EF0 hyps φ.neg.neg (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps _ schNotNotI (fun _ => φ) rfl)

/-- Double-negation elimination `¬¬φ → φ` in `EF0`. -/
def EF0.notNotE {n : Nat} {hyps : List (FregeFormula n)} {φ : FregeFormula n} {b : Nat}
    (d : EF0 hyps φ.neg.neg b) : EF0 hyps φ (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps _ schNotNotE (fun _ => φ) rfl)

/-- Contradiction elimination `φ → ¬φ → ψ` in `EF0`. -/
def EF0.contra {n : Nat} {hyps : List (FregeFormula n)} {φ : FregeFormula n} (ψ : FregeFormula n)
    {b₁ b₂ : Nat} (d₁ : EF0 hyps φ b₁) (d₂ : EF0 hyps φ.neg b₂) :
    EF0 hyps ψ (b₁ + b₂ + coreC + 2) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.inst hyps _ schContra (sub2 φ ψ) rfl))).le (by omega)

/-- Conjunction introduction in `EF0`. -/
def EF0.andIntro {n : Nat} {hyps : List (FregeFormula n)} {φ ψ : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps φ b₁) (d₂ : EF0 hyps ψ b₂) :
    EF0 hyps (fregeAnd φ ψ) (b₁ + b₂ + coreC + 2) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.inst hyps _ schAndI (sub2 φ ψ) rfl))).le (by omega)

/-- Left conjunction projection in `EF0`. -/
def EF0.andElimL {n : Nat} {hyps : List (FregeFormula n)} {φ ψ : FregeFormula n} {b : Nat}
    (d : EF0 hyps (fregeAnd φ ψ) b) : EF0 hyps φ (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps _ schAndEL (sub2 φ ψ) rfl)

/-- Right conjunction projection in `EF0`. -/
def EF0.andElimR {n : Nat} {hyps : List (FregeFormula n)} {φ ψ : FregeFormula n} {b : Nat}
    (d : EF0 hyps (fregeAnd φ ψ) b) : EF0 hyps ψ (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps _ schAndER (sub2 φ ψ) rfl)

/-- Left disjunction introduction in `EF0`. -/
def EF0.orIntroL {n : Nat} {hyps : List (FregeFormula n)} {φ : FregeFormula n} (ψ : FregeFormula n)
    {b : Nat} (d : EF0 hyps φ b) : EF0 hyps (fregeOr φ ψ) (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps _ schOrIL (sub2 φ ψ) rfl)

/-- Right disjunction introduction in `EF0`. -/
def EF0.orIntroR {n : Nat} {hyps : List (FregeFormula n)} (φ : FregeFormula n) {ψ : FregeFormula n}
    {b : Nat} (d : EF0 hyps ψ b) : EF0 hyps (fregeOr φ ψ) (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps _ schOrIR (sub2 φ ψ) rfl)

/-- Disjunction elimination in `EF0`. -/
def EF0.orElim {n : Nat} {hyps : List (FregeFormula n)} {φ ψ χ : FregeFormula n}
    {b₀ b₁ b₂ : Nat} (d₀ : EF0 hyps (fregeOr φ ψ) b₀) (d₁ : EF0 hyps (φ.imp χ) b₁)
    (d₂ : EF0 hyps (ψ.imp χ) b₂) : EF0 hyps χ (b₀ + b₁ + b₂ + 2 * coreC + 3) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.mp d₀ (EF0.inst hyps _ schOrE (sub3 φ ψ χ) rfl)))).le (by omega)

/-- Classical case split `(φ → χ) → (¬φ → χ) → χ` in `EF0`. -/
def EF0.byCases {n : Nat} {hyps : List (FregeFormula n)} {φ χ : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps (φ.imp χ) b₁) (d₂ : EF0 hyps (φ.neg.imp χ) b₂) :
    EF0 hyps χ (b₁ + b₂ + coreC + 2) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.inst hyps _ schByCases (sub2 φ χ) rfl))).le (by omega)

/-- Implication transitivity in `EF0`. -/
def EF0.impTrans {n : Nat} {hyps : List (FregeFormula n)} {a b c : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps (a.imp b) b₁) (d₂ : EF0 hyps (b.imp c) b₂) :
    EF0 hyps (a.imp c) (b₁ + b₂ + 2 * coreC + 2) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.inst hyps _ schImpTrans (sub3 a b c) rfl))).le (by omega)

/-- Contrapositive `(a → b) → (¬b → ¬a)` in `EF0`. -/
def EF0.impContra {n : Nat} {hyps : List (FregeFormula n)} {a b : FregeFormula n} {b₁ : Nat}
    (d : EF0 hyps (a.imp b) b₁) : EF0 hyps (b.neg.imp a.neg) (b₁ + coreC + 1) :=
  EF0.mp d (EF0.inst hyps _ schImpContra (sub2 a b) rfl)

/-- Biconditional introduction in `EF0`. -/
def EF0.iffIntro {n : Nat} {hyps : List (FregeFormula n)} {a b : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps (a.imp b) b₁) (d₂ : EF0 hyps (b.imp a) b₂) :
    EF0 hyps (fregeIff a b) (b₁ + b₂ + coreC + 2) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.inst hyps _ schIffIntro (sub2 a b) rfl))).le (by omega)

/-- Truth-to-biconditional introduction `a → (a ↔ ⊤)` in `EF0`. -/
def EF0.iffTopI {n : Nat} {hyps : List (FregeFormula n)} {a : FregeFormula n} {b : Nat}
    (d : EF0 hyps a b) : EF0 hyps (fregeIff a fregeTop) (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps _ schIffTopI (fun _ => a) rfl)

/-- Biconditional-to-truth elimination `(a ↔ ⊤) → a` in `EF0`. -/
def EF0.iffTopE {n : Nat} {hyps : List (FregeFormula n)} {a : FregeFormula n} {b : Nat}
    (d : EF0 hyps (fregeIff a fregeTop) b) : EF0 hyps a (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps _ schIffTopE (fun _ => a) rfl)

/-- Falsity-to-biconditional introduction `¬a → (a ↔ ⊥)` in `EF0`. -/
def EF0.iffBotI {n : Nat} {hyps : List (FregeFormula n)} {a : FregeFormula n} {b : Nat}
    (d : EF0 hyps a.neg b) : EF0 hyps (fregeIff a .falsum) (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps _ schIffBotI (fun _ => a) rfl)

/-- Biconditional-to-falsity elimination `(a ↔ ⊥) → ¬a` in `EF0`. -/
def EF0.iffBotE {n : Nat} {hyps : List (FregeFormula n)} {a : FregeFormula n} {b : Nat}
    (d : EF0 hyps (fregeIff a .falsum) b) : EF0 hyps a.neg (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps _ schIffBotE (fun _ => a) rfl)

/-- Equivalence `(¬⊥) ↔ ⊤` in `EF0`. -/
def EF0.iffNotBot {n : Nat} (hyps : List (FregeFormula n)) :
    EF0 hyps (fregeIff FregeFormula.falsum.neg fregeTop) coreC :=
  EF0.inst hyps _ schIffNotBot Fin.elim0 rfl

/-- Equivalence `(¬⊤) ↔ ⊥` in `EF0`. -/
def EF0.iffNotTop {n : Nat} (hyps : List (FregeFormula n)) :
    EF0 hyps (fregeIff fregeTop.neg .falsum) coreC :=
  EF0.inst hyps _ schIffNotTop Fin.elim0 rfl

/-- Equivalence `(⊥ ↔ ⊥) ↔ ⊤` in `EF0`. -/
def EF0.iffBotBot {n : Nat} (hyps : List (FregeFormula n)) :
    EF0 hyps (fregeIff (fregeIff .falsum .falsum) fregeTop) coreC :=
  EF0.inst hyps _ schIffBotBot Fin.elim0 rfl

/-- Left `⊥` elimination in `fregeOr` in `EF0`. -/
def EF0.iffOrBotL {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeOr .falsum φ) φ) coreC :=
  EF0.inst hyps _ schIffOrBotL (fun _ => φ) rfl

/-- Right `⊥` elimination in `fregeOr` in `EF0`. -/
def EF0.iffOrBotR {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeOr φ .falsum) φ) coreC :=
  EF0.inst hyps _ schIffOrBotR (fun _ => φ) rfl

/-- Left `⊤` absorption in `fregeOr` in `EF0`. -/
def EF0.iffOrTopL {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeOr fregeTop φ) fregeTop) coreC :=
  EF0.inst hyps _ schIffOrTopL (fun _ => φ) rfl

/-- Right `⊤` absorption in `fregeOr` in `EF0`. -/
def EF0.iffOrTopR {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeOr φ fregeTop) fregeTop) coreC :=
  EF0.inst hyps _ schIffOrTopR (fun _ => φ) rfl

/-- Left `⊤` elimination in `fregeAnd` in `EF0`. -/
def EF0.iffAndTopL {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeAnd fregeTop φ) φ) coreC :=
  EF0.inst hyps _ schIffAndTopL (fun _ => φ) rfl

/-- Right `⊤` elimination in `fregeAnd` in `EF0`. -/
def EF0.iffAndTopR {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeAnd φ fregeTop) φ) coreC :=
  EF0.inst hyps _ schIffAndTopR (fun _ => φ) rfl

/-- Left `⊥` absorption in `fregeAnd` in `EF0`. -/
def EF0.iffAndBotL {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeAnd .falsum φ) .falsum) coreC :=
  EF0.inst hyps _ schIffAndBotL (fun _ => φ) rfl

/-- Right `⊥` absorption in `fregeAnd` in `EF0`. -/
def EF0.iffAndBotR {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeAnd φ .falsum) .falsum) coreC :=
  EF0.inst hyps _ schIffAndBotR (fun _ => φ) rfl

/-- Self-biconditional reduction `(φ ↔ φ) ↔ ⊤` in `EF0`. -/
def EF0.iffSelfTop {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeIff φ φ) fregeTop) coreC :=
  EF0.inst hyps _ schIffSelfTop (fun _ => φ) rfl

/-- Reduction of `muxF c t e` to `t` when `c` is derivable in `EF0`. -/
def EF0.muxTrue {n : Nat} {hyps : List (FregeFormula n)} {c : FregeFormula n}
    (t e : FregeFormula n) {b : Nat} (dc : EF0 hyps c b) :
    EF0 hyps (fregeIff (muxF c t e) t) (b + 4 * coreC + 1) :=
  (EF0.mp dc (EF0.inst hyps _ schMuxTrue (sub3 c t e) rfl)).le (by omega)

/-- Reduction of `muxF c t e` to `e` when `¬c` is derivable in `EF0`. -/
def EF0.muxFalse {n : Nat} {hyps : List (FregeFormula n)} {c : FregeFormula n}
    (t e : FregeFormula n) {b : Nat} (dnc : EF0 hyps c.neg b) :
    EF0 hyps (fregeIff (muxF c t e) e) (b + 4 * coreC + 1) :=
  (EF0.mp dnc (EF0.inst hyps _ schMuxFalse (sub3 c t e) rfl)).le (by omega)

/-- Implication conjunction introduction `(a → b) → (c → d) → ((a ∧ c) → (b ∧ d))` in `EF0`. -/
def EF0.impAnd {n : Nat} {hyps : List (FregeFormula n)} {a b c d : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps (a.imp b) b₁) (d₂ : EF0 hyps (c.imp d) b₂) :
    EF0 hyps ((fregeAnd a c).imp (fregeAnd b d)) (b₁ + b₂ + 20 * coreC + 2) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.inst hyps _ schImpAndPair (sub4 a b c d) rfl))).le (by omega)

/-- Post-composition in consequent `(a → (b → c)) → (d → b) → (a → (d → c))` in `EF0`. -/
def EF0.impPost {n : Nat} {hyps : List (FregeFormula n)} {a b c d : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps (a.imp (b.imp c)) b₁) (d₂ : EF0 hyps (d.imp b) b₂) :
    EF0 hyps (a.imp (d.imp c)) (b₁ + b₂ + 20 * coreC + 2) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.inst hyps _ schImpPost (sub4 a b c d) rfl))).le (by omega)

/-- Binary conjunction lifting `(a₁ → a₂ → a₃) → (b₁ → b₂ → b₃) → ((a₁ ∧ b₁) → (a₂ ∧ b₂) → (a₃ ∧ b₃))`. -/
def EF0.imp2And {n : Nat} {hyps : List (FregeFormula n)}
    {a₁ a₂ a₃ b₁' b₂' b₃ : FregeFormula n} {k₁ k₂ : Nat}
    (d₁ : EF0 hyps (a₁.imp (a₂.imp a₃)) k₁) (d₂ : EF0 hyps (b₁'.imp (b₂'.imp b₃)) k₂) :
    EF0 hyps ((fregeAnd a₁ b₁').imp ((fregeAnd a₂ b₂').imp (fregeAnd a₃ b₃)))
      (k₁ + k₂ + 69 * coreC) :=
  let P := fregeAnd a₁ b₁'
  let Q := fregeAnd a₂ b₂'
  let dA := EF0.impPost (EF0.impTrans (EF0.inst hyps _ schAndEL (sub2 a₁ b₁') rfl) d₁)
    (EF0.inst hyps _ schAndEL (sub2 a₂ b₂') rfl)
  let dB := EF0.impPost (EF0.impTrans (EF0.inst hyps _ schAndER (sub2 a₁ b₁') rfl) d₂)
    (EF0.inst hyps _ schAndER (sub2 a₂ b₂') rfl)
  have hcore : 100 ≤ coreC := by decide
  (EF0.mp dB (EF0.mp dA (EF0.inst hyps _ schPairImp2 (sub4 P Q a₃ b₃) rfl))).le (by omega)

/-- Full biconditional congruence of `muxF` in `EF0`. -/
def EF0.muxCongr {n : Nat} {hyps : List (FregeFormula n)}
    {c₁ c₂ t₁ t₂ e₁ e₂ : FregeFormula n} {b₁ b₂ b₃ : Nat}
    (dc : EF0 hyps (fregeIff c₁ c₂) b₁)
    (dt : EF0 hyps (fregeIff t₁ t₂) b₂)
    (de : EF0 hyps (fregeIff e₁ e₂) b₃) :
    EF0 hyps (fregeIff (muxF c₁ t₁ e₁) (muxF c₂ t₂ e₂))
      (2 * b₁ + b₂ + b₃ + 70 * coreC + 12) :=
  (EF0.iffOr (EF0.iffAnd dc dt) (EF0.iffAnd (EF0.iffNot dc) de)).le (by omega)

/-! ## Section 2B: `HasGates` Projections for `pv1FuncCircuit` and `qfCircuit` -/

/-- Symbolic `FregeFormula` vector of output wires of a `MultiCircuit N K`. -/
def outVecF {N K M : Nat} (C : MultiCircuit N K) (inF inNeg : Fin N → FregeFormula M)
    (g : Nat → FregeFormula M) : Fin K → FregeFormula M :=
  fun j => wireFormula inF inNeg g (C.outputs.get (j.cast C.outputs_len.symm))

/-- Transfer `HasGates` across `castMultiOut`. -/
theorem HasGates.ofCastMultiOut {N M K₁ K₂ : Nat} {hyps : List (FregeFormula M)}
    {h : K₁ = K₂} {C : MultiCircuit N K₁} {inF inNeg : Fin N → FregeFormula M}
    {g : Nat → FregeFormula M}
    (hg : HasGates hyps (castMultiOut h C).gates inF inNeg g) :
    HasGates hyps C.gates inF inNeg g := by
  subst h; exact hg

/-- Structural `HasGates` witness for `pv1FuncCircuit f w`, exposing both primitive `EF0` bit
characterizations and deterministic subcircuit `HasGates` decompositions for `comp` and `lrn`. -/
def PV1FuncEFSpec : ∀ {k M : Nat}, PV1Func false k → (w : Nat) → List (FregeFormula M) →
    (Fin (k * w) → FregeFormula M) → (Fin (k * w) → FregeFormula M) →
    (Nat → FregeFormula M) → Type := fun {k M} f w hyps inF inNeg g =>
  match k, f, w, inF, inNeg with
  | _, .zero k', w, inF, inNeg =>
      PLift (∀ j : Fin ((lenPoly (.zero k')).eval w),
        outVecF (pv1FuncCircuit (.zero k') w) inF inNeg g j = .falsum)
  | _, .proj i, w, inF, inNeg =>
      PLift (∀ j : Fin ((lenPoly (.proj i)).eval w),
        outVecF (pv1FuncCircuit (.proj i) w) inF inNeg g j = vecPadF (argVecF inF i) j.val)
  | _, .s0, w, inF, inNeg =>
      PLift (∀ j : Fin ((lenPoly .s0).eval w),
        outVecF (pv1FuncCircuit .s0 w) inF inNeg g j =
          match j.val with | 0 => .falsum | r + 1 => vecPadF (argVecF inF ⟨0, Nat.one_pos⟩) r)
  | _, .s1, w, inF, inNeg =>
      PLift (∀ j : Fin ((lenPoly .s1).eval w),
        outVecF (pv1FuncCircuit .s1 w) inF inNeg g j =
          match j.val with | 0 => fregeTop | r + 1 => vecPadF (argVecF inF ⟨0, Nat.one_pos⟩) r)
  | _, .half, w, inF, inNeg =>
      PLift (∀ j : Fin ((lenPoly .half).eval w),
        outVecF (pv1FuncCircuit .half w) inF inNeg g j =
          vecPadF (argVecF inF ⟨0, Nat.one_pos⟩) (j.val + 1))
  | _, .smash, w, inF, inNeg =>
      ∀ j : Fin ((lenPoly .smash).eval w),
        EF0 hyps (fregeIff (outVecF (pv1FuncCircuit .smash w) inF inNeg g j)
          (smashBitF (argVecF inF ⟨0, by omega⟩) (argVecF inF ⟨1, by omega⟩)
            ((w + 1) * (w + 1)) j.val))
          (((w + 1) * (w + 1) + 1) * ((w + 4) * (70 * coreC)))
  | _, .cond, w, inF, inNeg =>
      ∀ j : Fin ((lenPoly .cond).eval w),
        EF0 hyps (fregeIff (outVecF (pv1FuncCircuit .cond w) inF inNeg g j)
          (if h : j.val < w then
            muxF (vecDisjF (argVecF inF ⟨0, by omega⟩) w)
              (argVecF inF ⟨1, by omega⟩ ⟨j.val, h⟩) (argVecF inF ⟨2, by omega⟩ ⟨j.val, h⟩)
           else .falsum))
          ((w + 6) * (75 * coreC))
  | _, .eqB, w, inF, inNeg =>
      EF0 hyps (fregeIff
        (outVecF (pv1FuncCircuit .eqB w) inF inNeg g ⟨0, by rw [lenPoly, PolyBound.eval_const]; omega⟩)
        (vecEqFormula (argVecF inF ⟨0, by omega⟩) (argVecF inF ⟨1, by omega⟩)))
        ((w + 1) * (130 * coreC)) ×'
      (outVecF (pv1FuncCircuit .eqB w) inF inNeg g
        ⟨1, by rw [lenPoly, PolyBound.eval_const]; omega⟩ = .falsum)
  | _, .leB, w, inF, inNeg =>
      EF0 hyps (fregeIff
        (outVecF (pv1FuncCircuit .leB w) inF inNeg g ⟨0, by rw [lenPoly, PolyBound.eval_const]; omega⟩)
        (vecLeF (argVecF inF ⟨0, by omega⟩) (argVecF inF ⟨1, by omega⟩) w))
        ((w + 1) * (200 * coreC)) ×'
      (outVecF (pv1FuncCircuit .leB w) inF inNeg g
        ⟨1, by rw [lenPoly, PolyBound.eval_const]; omega⟩ = .falsum)
  | k, .comp (m := m) gF hsF, w, inF, inNeg =>
      let wMid := (maxPolyFin (fun j => lenPoly (hsF j))).eval w
      Σ' (lay : CompLayout m),
        (∀ j : Fin m,
          HasGates hyps (pv1FuncCircuit (hsF j) w).gates inF
            (fun v => g (lay.offH j + v.val)) (fun idx => g (lay.offH j + k * w + idx))) ×'
        (let hsOut : Fin m → Fin wMid → FregeFormula M := fun j r =>
           vecPadF (outVecF (pv1FuncCircuit (hsF j) w) inF
             (fun v => g (lay.offH j + v.val)) (fun idx => g (lay.offH j + k * w + idx))) r.val
         HasGates hyps (pv1FuncCircuit gF wMid).gates (packVecsF hsOut)
           (fun v => g (lay.offG + v.val)) (fun idx => g (lay.offG + m * wMid + idx)) ×'
         (∀ r : Fin ((lenPoly (.comp gF hsF)).eval w),
           outVecF (pv1FuncCircuit (.comp gF hsF) w) inF inNeg g r =
             vecPadF (outVecF (pv1FuncCircuit gF wMid) (packVecsF hsOut)
               (fun v => g (lay.offG + v.val)) (fun idx => g (lay.offG + m * wMid + idx))) r.val))
  | _, .lrn (k := k') base step0 step1 bound, w, inF, inNeg =>
      let Wout := ((lenPoly base).max (lenPoly bound)).eval w
      let Wst := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w
      let xF := argVecF inF ⟨0, Nat.succ_pos k'⟩
      let ysF : Fin k' → Fin w → FregeFormula M := fun i => argVecF inF i.succ
      Σ' (lay : LrnLayout k' w Wout),
        let stageF (j : Fin (w + 1)) (r : Fin Wout) : FregeFormula M :=
          wireFormula inF inNeg g (lay.stageValWires j r)
        HasGates hyps (pv1FuncCircuit base w).gates (packVecsF ysF)
          (fun v => g (lay.offBase + v.val)) (fun idx => g (lay.offBase + k' * w + idx)) ×'
        (∀ r : Fin Wout,
          stageF 0 r = vecPadF (outVecF (pv1FuncCircuit base w) (packVecsF ysF)
            (fun v => g (lay.offBase + v.val)) (fun idx => g (lay.offBase + k' * w + idx))) r.val) ×'
        (∀ r : Fin Wout,
          stageF (Fin.last w) r =
            outVecF (pv1FuncCircuit (.lrn base step0 step1 bound) w) inF inNeg g r) ×'
        (∀ j : Fin w,
          LrnStageHasGates (pv1FuncCircuit step0 Wst) (pv1FuncCircuit step1 Wst)
            (pv1FuncCircuit bound w) hyps (lay.stages j) xF ysF
            (w - (j.val + 1)) (stageF 0) (stageF j.castSucc) (stageF j.succ) g)
  | _, .oracleF hb, _, _, _ => by cases hb
  | _, .oracleG hb, _, _, _ => by cases hb

private theorem outVecF_cast_const_false {N K₁ K₂ M : Nat} {h : K₁ = K₂} {C : MultiCircuit N K₁}
    {inF inNeg : Fin N → FregeFormula M} {g : Nat → FregeFormula M} {j : Nat}
    {h1 : j < C.outputs.length} {h2 : j < K₂} (hc : C.outputs.get ⟨j, h1⟩ = InterpWire.const false) :
    outVecF (castMultiOut h C) inF inNeg g ⟨j, h2⟩ = .falsum := by
  dsimp only [outVecF]; erw [castMultiOut_get_output]
  exact (congrArg (fun i => wireFormula inF inNeg g (C.outputs.get i))
    (Fin.ext (by simp) : _ = (⟨j, h1⟩ : Fin C.outputs.length))).trans (by rw [hc]; rfl)

/-- Extract the structural `HasGates` witness `PV1FuncEFSpec` from `HasGates` on
`pv1FuncCircuit f w`. -/
private def pv1Func_comp_hasGates {k m M : Nat} (gF : PV1Func false m) (hsF : Fin m → PV1Func false k)
    (w : Nat) {hyps : List (FregeFormula M)} {inF inNeg : Fin (k * w) → FregeFormula M}
    {g : Nat → FregeFormula M}
    (h : HasGates hyps (pv1FuncCompCore gF hsF w (fun j => pv1FuncCore (hsF j) w)
      (pv1FuncCore gF ((maxPolyFin (fun j => lenPoly (hsF j))).eval w))).1.gates inF inNeg g) :
    PV1FuncEFSpec (.comp gF hsF) w hyps inF inNeg g := by
  dsimp only [PV1FuncEFSpec, outVecF, pv1FuncCircuit]
  let wMid := (maxPolyFin (fun j => lenPoly (hsF j))).eval w
  let ch := fun j => pv1FuncCore (hsF j) w
  let cg := pv1FuncCore gF wMid
  let cc := compFuncCircuit (fun j => (ch j).1) (fun j => (ch j).2) cg.1 cg.2
    (fun j => le_eval_maxPolyFin (fun r => lenPoly (hsF r)) j w)
    (PolyBound.le_eval_comp (lenPoly gF) (maxPolyFin (fun r => lenPoly (hsF r))) w)
  have hcc := cc.2.2.2.2.2 h
  exact ⟨cc.2.1, hcc.1, hcc.2.1, hcc.2.2⟩

private def pv1Func_lrn_hasGates {k M : Nat} (base : PV1Func false k) (bound : PV1Func false (k + 1))
    (step0 step1 : PV1Func false (k + 2)) (w : Nat)
    {hyps : List (FregeFormula M)} {inF inNeg : Fin ((k + 1) * w) → FregeFormula M}
    {g : Nat → FregeFormula M}
    (h : HasGates hyps (pv1FuncLrnCore base bound step0 step1 w (pv1FuncCore base w)
      (pv1FuncCore step0 ((PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w))
      (pv1FuncCore step1 ((PolyBound.id.max ((lenPoly base).max (lenPoly bound))).eval w))
      (pv1FuncCore bound w)).1.gates inF inNeg g) :
    PV1FuncEFSpec (.lrn base step0 step1 bound) w hyps inF inNeg g := by
  dsimp only [PV1FuncEFSpec, outVecF, pv1FuncCircuit]
  let wOutP := (lenPoly base).max (lenPoly bound)
  let wStP := PolyBound.id.max wOutP
  let cb := pv1FuncCore base w
  let cs0 := pv1FuncCore step0 (wStP.eval w)
  let cs1 := pv1FuncCore step1 (wStP.eval w)
  let cbnd := pv1FuncCore bound w
  let lc := lrnFuncCircuit cb.1 cb.2 cs0.1 cs0.2 cs1.1 cs1.2 cbnd.1 cbnd.2
    (PolyBound.le_eval_max_left (lenPoly base) (lenPoly bound) w)
    (PolyBound.le_eval_max_right (lenPoly base) (lenPoly bound) w)
    (Nat.le_trans (Nat.le_succ w)
      (by simpa only [PolyBound.eval_id] using PolyBound.le_eval_max_left PolyBound.id wOutP w))
    (PolyBound.le_eval_max_right PolyBound.id wOutP w)
  have hlc := lc.2.2.2.2.2 (show HasGates hyps lc.1.gates inF inNeg g from h)
  exact ⟨lc.2.1, hlc.1, hlc.2.1, hlc.2.2.1, hlc.2.2.2⟩

private theorem pv1_shiftBit_hg (b : Bool) (w : Nat) {M : Nat}
    {inF inNeg : Fin (1 * w) → FregeFormula M} {g : Nat → FregeFormula M} :
    ∀ j : Fin ((lenPoly (cond b .s1 .s0)).eval w),
      outVecF (pv1FuncCircuit (cond b .s1 .s0) w) inF inNeg g j =
        match j.val with
        | 0 => if b then fregeTop else .falsum
        | r + 1 => vecPadF (argVecF inF ⟨0, Nat.one_pos⟩) r := fun j => by
  cases b <;> dsimp only [cond, outVecF, pv1FuncCircuit, lenPoly] <;>
    (rw [pv1FuncCore]; dsimp only; erw [castMultiOut_get_output]; rw [toMultiCircuit_get_output]
     dsimp only [Fin.cast]; cases hj : j.val with
     | zero => simp only [hj]; rfl
     | succ r => simp only [hj]; exact wireFormula_padSemWire inF inNeg g _ r)

/-- Extract the structural `HasGates` witness `PV1FuncEFSpec` from `HasGates` on `pv1FuncCircuit f w`. -/
def pv1FuncCircuit_hasGates : ∀ {k M : Nat} (f : PV1Func false k) (w : Nat)
    {hyps : List (FregeFormula M)} {inF inNeg : Fin (k * w) → FregeFormula M}
    {g : Nat → FregeFormula M},
    HasGates hyps (pv1FuncCircuit f w).gates inF inNeg g →
    PV1FuncEFSpec f w hyps inF inNeg g
  | _, _, .zero k, w, _, inF, inNeg, g, _ => ⟨fun j => by
      dsimp only [outVecF, pv1FuncCircuit, lenPoly] at *; rw [pv1FuncCore]; dsimp only
      erw [castMultiOut_get_output]; rw [toMultiCircuit_get_output]; rfl⟩
  | _, _, .proj i, w, _, inF, inNeg, g, _ => ⟨fun j => by
      dsimp only [outVecF, pv1FuncCircuit, lenPoly] at *; rw [pv1FuncCore]; dsimp only
      erw [castMultiOut_get_output]; rw [toMultiCircuit_get_output, wireFormula_padSemWire]; rfl⟩
  | _, _, .s0, w, _, _, _, _, _ => ⟨pv1_shiftBit_hg false w⟩
  | _, _, .s1, w, _, _, _, _, _ => ⟨pv1_shiftBit_hg true w⟩
  | _, _, .half, w, _, inF, inNeg, g, _ => ⟨fun j => by
      dsimp only [outVecF, pv1FuncCircuit, lenPoly] at *; rw [pv1FuncCore]; dsimp only
      erw [castMultiOut_get_output]; rw [toMultiCircuit_get_output, wireFormula_padSemWire]; rfl⟩
  | _, _, .smash, w, hyps, inF, inNeg, g, h => fun j => by
      dsimp only [PV1FuncEFSpec, outVecF, pv1FuncCircuit] at h ⊢
      rw [pv1FuncCore] at h ⊢
      dsimp only at h ⊢
      have hj : (lenPoly (b := false) .smash).eval w = (w + 1) ^ 2 := Nat.one_mul _
      have hs := (smashCircuit w).2.2 (HasGates.ofCastMultiOut h) (j.cast hj)
      exact hs.retype _ (by
        erw [castMultiOut_get_output]
        · exact congrArg (fregeIff _) (congrArg₂ (fun a b => smashBitF a b ((w + 1) * (w + 1)) j.val)
            (funext fun i => by simp [argVecF]) (funext fun i => by simp [argVecF]))
        · rfl)
  | _, _, .cond, w, hyps, inF, inNeg, g, h => fun j => by
      dsimp only [PV1FuncEFSpec, outVecF, pv1FuncCircuit, lenPoly] at h j ⊢
      rw [pv1FuncCore] at h ⊢
      dsimp only at h ⊢
      have hc := (condFuncCircuit w).2.2 (HasGates.ofCastMultiOut h) (j.cast (by simp [lenPoly, PolyBound.eval_id]))
      refine hc.retype _ ?_
      erw [castMultiOut_get_output]; simp only [Fin.val_cast]; rfl
  | _, _, .eqB, w, _, inF, inNeg, g, h => by
      dsimp only [PV1FuncEFSpec, pv1FuncCircuit, lenPoly] at h ⊢; rw [pv1FuncCore] at h ⊢; dsimp only at h ⊢
      have hspec := (eqBFuncCircuit w).2.2 (HasGates.ofCastMultiOut h)
      refine ⟨hspec.1.retype _ ?_, outVecF_cast_const_false hspec.2⟩
      dsimp only [outVecF]; rw [castMultiOut_get_output]; dsimp only [vecEqFormula]; rw [Nat.max_self]
      exact congrArg (fun i => fregeIff (wireFormula inF inNeg g ((eqBFuncCircuit w).1.outputs.get i))
        (vecEqF (argVecF inF ⟨0, by omega⟩) (argVecF inF ⟨1, by omega⟩) w)) (Fin.ext (by simp))
  | _, _, .leB, w, _, inF, inNeg, g, h => by
      dsimp only [PV1FuncEFSpec, pv1FuncCircuit, lenPoly] at h ⊢; rw [pv1FuncCore] at h ⊢; dsimp only at h ⊢
      have hspec := (leBFuncCircuit w).2.2 (HasGates.ofCastMultiOut h)
      refine ⟨hspec.1.retype _ ?_, outVecF_cast_const_false hspec.2⟩
      dsimp only [outVecF]; rw [castMultiOut_get_output]; rfl
  | _, _, .comp gF hsF, w, hyps, inF, inNeg, g, h => by
      dsimp only [pv1FuncCircuit] at h; rw [pv1FuncCore] at h
      exact pv1Func_comp_hasGates gF hsF w h
  | _, _, .lrn base step0 step1 bound, w, hyps, inF, inNeg, g, h => by
      dsimp only [pv1FuncCircuit] at h; rw [pv1FuncCore] at h
      exact pv1Func_lrn_hasGates base bound step0 step1 w h
  | _, _, .oracleF hb, _, _, _, _, _, _ => by cases hb
  | _, _, .oracleG hb, _, _, _, _, _, _ => by cases hb

/-- Structural `HasGates` witness for `qfCircuit n φ`, decomposing its output formula into its
recursive `PV₁` term/subformula gate blocks and propositional connectives in `EF0`. -/
def QFHasGates {ctx M : Nat} (n : Nat) : PV1QFFormula false ctx → List (FregeFormula M) →
    (Fin (ctx * n) → FregeFormula M) → (Fin (ctx * n) → FregeFormula M) →
    (Nat → FregeFormula M) → Type
  | .bot, _, inF, inNeg, g =>
      PLift (outVecF (qfCircuit n .bot) inF inNeg g ⟨0, Nat.one_pos⟩ = .falsum)
  | .top, _, inF, inNeg, g =>
      PLift (outVecF (qfCircuit n .top) inF inNeg g ⟨0, Nat.one_pos⟩ = fregeTop)
  | .eq t₁ t₂, hyps, inF, inNeg, g =>
      let w1 := (lenPoly t₁.toFunc).eval n
      let w2 := (lenPoly t₂.toFunc).eval n
      Σ' (off1 off2 : Nat),
        HasGates hyps (pv1FuncCircuit t₁.toFunc n).gates inF
          (fun v => g (off1 + v.val)) (fun idx => g (off1 + ctx * n + idx)) ×'
        HasGates hyps (pv1FuncCircuit t₂.toFunc n).gates inF
          (fun v => g (off2 + v.val)) (fun idx => g (off2 + ctx * n + idx)) ×'
        EF0 hyps (fregeIff
          (outVecF (qfCircuit n (.eq t₁ t₂)) inF inNeg g ⟨0, Nat.one_pos⟩)
          (vecEqFormula
            (outVecF (pv1FuncCircuit t₁.toFunc n) inF
              (fun v => g (off1 + v.val)) (fun idx => g (off1 + ctx * n + idx)))
            (outVecF (pv1FuncCircuit t₂.toFunc n) inF
              (fun v => g (off2 + v.val)) (fun idx => g (off2 + ctx * n + idx)))))
          ((max w1 w2 + 1) * (130 * coreC))
  | .le t₁ t₂, hyps, inF, inNeg, g =>
      let w1 := (lenPoly t₁.toFunc).eval n
      let w2 := (lenPoly t₂.toFunc).eval n
      Σ' (off1 off2 : Nat),
        HasGates hyps (pv1FuncCircuit t₁.toFunc n).gates inF
          (fun v => g (off1 + v.val)) (fun idx => g (off1 + ctx * n + idx)) ×'
        HasGates hyps (pv1FuncCircuit t₂.toFunc n).gates inF
          (fun v => g (off2 + v.val)) (fun idx => g (off2 + ctx * n + idx)) ×'
        EF0 hyps (fregeIff
          (outVecF (qfCircuit n (.le t₁ t₂)) inF inNeg g ⟨0, Nat.one_pos⟩)
          (vecLeF
            (outVecF (pv1FuncCircuit t₁.toFunc n) inF
              (fun v => g (off1 + v.val)) (fun idx => g (off1 + ctx * n + idx)))
            (outVecF (pv1FuncCircuit t₂.toFunc n) inF
              (fun v => g (off2 + v.val)) (fun idx => g (off2 + ctx * n + idx)))
            (max w1 w2)))
          ((max w1 w2 + 1) * (200 * coreC))
  | .neg φ, hyps, inF, inNeg, g =>
      Σ' (off1 : Nat),
        HasGates hyps (qfCircuit n φ).gates inF
          (fun v => g (off1 + v.val)) (fun idx => g (off1 + ctx * n + idx)) ×'
        EF0 hyps (fregeIff
          (outVecF (qfCircuit n (.neg φ)) inF inNeg g ⟨0, Nat.one_pos⟩)
          (outVecF (qfCircuit n φ) inF
            (fun v => g (off1 + v.val)) (fun idx => g (off1 + ctx * n + idx)) ⟨0, Nat.one_pos⟩).neg)
          1
  | .conj φ ψ, hyps, inF, inNeg, g =>
      Σ' (off1 off2 : Nat),
        HasGates hyps (qfCircuit n φ).gates inF
          (fun v => g (off1 + v.val)) (fun idx => g (off1 + ctx * n + idx)) ×'
        HasGates hyps (qfCircuit n ψ).gates inF
          (fun v => g (off2 + v.val)) (fun idx => g (off2 + ctx * n + idx)) ×'
        EF0 hyps (fregeIff
          (outVecF (qfCircuit n (.conj φ ψ)) inF inNeg g ⟨0, Nat.one_pos⟩)
          (fregeAnd
            (outVecF (qfCircuit n φ) inF
              (fun v => g (off1 + v.val)) (fun idx => g (off1 + ctx * n + idx)) ⟨0, Nat.one_pos⟩)
            (outVecF (qfCircuit n ψ) inF
              (fun v => g (off2 + v.val)) (fun idx => g (off2 + ctx * n + idx)) ⟨0, Nat.one_pos⟩)))
          1
  | .disj φ ψ, hyps, inF, inNeg, g =>
      Σ' (off1 off2 : Nat),
        HasGates hyps (qfCircuit n φ).gates inF
          (fun v => g (off1 + v.val)) (fun idx => g (off1 + ctx * n + idx)) ×'
        HasGates hyps (qfCircuit n ψ).gates inF
          (fun v => g (off2 + v.val)) (fun idx => g (off2 + ctx * n + idx)) ×'
        EF0 hyps (fregeIff
          (outVecF (qfCircuit n (.disj φ ψ)) inF inNeg g ⟨0, Nat.one_pos⟩)
          (fregeOr
            (outVecF (qfCircuit n φ) inF
              (fun v => g (off1 + v.val)) (fun idx => g (off1 + ctx * n + idx)) ⟨0, Nat.one_pos⟩)
            (outVecF (qfCircuit n ψ) inF
              (fun v => g (off2 + v.val)) (fun idx => g (off2 + ctx * n + idx)) ⟨0, Nat.one_pos⟩)))
          1
  | .impl φ ψ, hyps, inF, inNeg, g =>
      Σ' (off1 off2 : Nat),
        HasGates hyps (qfCircuit n φ).gates inF
          (fun v => g (off1 + v.val)) (fun idx => g (off1 + ctx * n + idx)) ×'
        HasGates hyps (qfCircuit n ψ).gates inF
          (fun v => g (off2 + v.val)) (fun idx => g (off2 + ctx * n + idx)) ×'
        EF0 hyps (fregeIff
          (outVecF (qfCircuit n (.impl φ ψ)) inF inNeg g ⟨0, Nat.one_pos⟩)
          ((outVecF (qfCircuit n φ) inF
              (fun v => g (off1 + v.val)) (fun idx => g (off1 + ctx * n + idx)) ⟨0, Nat.one_pos⟩).imp
            (outVecF (qfCircuit n ψ) inF
              (fun v => g (off2 + v.val)) (fun idx => g (off2 + ctx * n + idx)) ⟨0, Nat.one_pos⟩)))
          (50 * coreC)

private def qfPairSubHasGates {N K₁ K₂ M : Nat} {b0 : CircuitBuilder N}
    (inW : Fin N → SemWire b0) (C₁ : MultiCircuit N K₁) (h₁ : C₁.WellFormed)
    (C₂ : MultiCircuit N K₂) (h₂ : C₂.WellFormed) {hyps : List (FregeFormula M)}
    {inF inNeg : Fin N → FregeFormula M} {g : Nat → FregeFormula M}
    (hin : (fun v : Fin N => wireFormula inF inNeg g (inW v).wire) = inF)
    (h : HasGates hyps (mkSub (mkSub b0 inW C₁ h₁).builder
      (fun v => (inW v).lift (mkSub b0 inW C₁ h₁).pref) C₂ h₂).builder.gates inF inNeg g) :
    let s1 := mkSub b0 inW C₁ h₁
    let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) C₂ h₂
    HasGates hyps C₁.gates inF
      (fun v => g (b0.gates.length + v.val)) (fun idx => g (b0.gates.length + N + idx)) ×'
    HasGates hyps C₂.gates inF
      (fun v => g (s1.builder.gates.length + v.val))
      (fun idx => g (s1.builder.gates.length + N + idx)) ×'
    (∀ i : Fin K₁, wireFormula inF inNeg g ((s1.outs i).lift s2.pref).wire =
      outVecF C₁ inF (fun v => g (b0.gates.length + v.val))
        (fun idx => g (b0.gates.length + N + idx)) i) ×'
    (∀ j : Fin K₂, wireFormula inF inNeg g (s2.outs j).wire =
      outVecF C₂ inF (fun v => g (s1.builder.gates.length + v.val))
        (fun idx => g (s1.builder.gates.length + N + idx)) j) := by
  let s1 := mkSub b0 inW C₁ h₁
  let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) C₂ h₂
  have hs2 := h.ofMkSub h₂
  have hs1 := (h.ofPrefix s2.pref).ofMkSub h₁
  have hin2 : (fun v : Fin N => wireFormula inF inNeg g ((inW v).lift s1.pref).wire) = inF :=
    hin
  rw [hin] at hs1; rw [hin2] at hs2
  exact ⟨hs1.1, hs2.1, hs1.2, hs2.2⟩

private def qfCmp_hasGates {ctx M : Nat} (isEq : Bool) (n : Nat) (t₁ t₂ : PV1Term false ctx)
    {hyps : List (FregeFormula M)} {inF inNeg : Fin (ctx * n) → FregeFormula M}
    {g : Nat → FregeFormula M}
    (h : HasGates hyps (qfCmpCore isEq n t₁ t₂).1.gates inF inNeg g) :
    QFHasGates n (cond isEq (.eq t₁ t₂) (.le t₁ t₂)) hyps inF inNeg g := by
  let b0 := CircuitBuilder.empty (ctx * n)
  let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
  let c1 := pv1FuncCore t₁.toFunc n
  let c2 := pv1FuncCore t₂.toFunc n
  let s1 := mkSub b0 inW c1.1 c1.2
  let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) c2.1 c2.2
  let w1 := (lenPoly t₁.toFunc).eval n; let w2 := (lenPoly t₂.toFunc).eval n
  let cmpIn : Fin (w1 + w2) → SemWire s2.builder := fun idx =>
    if h0 : idx.val < w1 then (s1.outs ⟨idx.val, h0⟩).lift s2.pref
    else s2.outs ⟨idx.val - w1, by omega⟩
  let cmp := qfCmpSub isEq w1 w2
  let sCmp := mkSub s2.builder cmpIn cmp.1 cmp.2.1
  change HasGates hyps (toMultiCircuit (K := 1) sCmp.builder
    (fun _ => sCmp.outs ⟨0, Nat.one_pos⟩)).gates inF inNeg g at h
  have hsCmp := h.ofMkSub cmp.2.1
  obtain ⟨h1, h2, ho1, ho2⟩ := qfPairSubHasGates inW c1.1 c1.2 c2.1 c2.2 rfl (h.ofPrefix sCmp.pref)
  have hL : (fun i : Fin w1 => wireFormula inF inNeg g (cmpIn ⟨i.val, by omega⟩).wire) =
      outVecF (pv1FuncCircuit t₁.toFunc n) inF
        (fun v => g (b0.gates.length + v.val)) (fun idx => g (b0.gates.length + ctx * n + idx)) :=
    funext fun i => by simpa [cmpIn, i.isLt, pv1FuncCircuit] using ho1 i
  have hR : (fun i : Fin w2 => wireFormula inF inNeg g (cmpIn ⟨w1 + i.val, by omega⟩).wire) =
      outVecF (pv1FuncCircuit t₂.toFunc n) inF
        (fun v => g (s1.builder.gates.length + v.val))
        (fun idx => g (s1.builder.gates.length + ctx * n + idx)) :=
    funext fun i => by
      simpa [cmpIn, show ¬(w1 + i.val < w1) by omega, Nat.add_sub_cancel_left, pv1FuncCircuit] using ho2 i
  have hCore := (cmp.2.2.2.2 hsCmp.1).retype _ (by rw [hL, hR])
  cases isEq <;>
    (refine ⟨b0.gates.length, s1.builder.gates.length, h1, h2, ?_⟩
     dsimp only [cond, QFHasGates, outVecF, qfCircuit] at hCore ⊢; rw [qfCore]; dsimp only [qfCmpCore]
     rw [toMultiCircuit_get_output, hsCmp.2 ⟨0, Nat.one_pos⟩]; exact hCore)

private def qfBin_hasGates {ctx M : Nat} (isAnd : Bool) (n : Nat) (φ ψ : PV1QFFormula false ctx)
    {hyps : List (FregeFormula M)} {inF inNeg : Fin (ctx * n) → FregeFormula M}
    {g : Nat → FregeFormula M}
    (h : HasGates hyps (qfBinCore isAnd n (qfCore n φ) (qfCore n ψ)).1.gates inF inNeg g) :
    QFHasGates n (cond isAnd (.conj φ ψ) (.disj φ ψ)) hyps inF inNeg g := by
  let b0 := CircuitBuilder.empty (ctx * n)
  let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
  let s1 := mkSub b0 inW (qfCore n φ).1 (qfCore n φ).2
  let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) (qfCore n ψ).1 (qfCore n ψ).2
  cases isAnd
  · let so := mkOr s2.builder ((s1.outs 0).lift s2.pref) (s2.outs 0)
    change HasGates hyps (toMultiCircuit (K := 1) so.builder (fun _ => so.out)).gates inF inNeg g at h
    have ho := h.mkOr_iff ((s1.outs 0).lift s2.pref) (s2.outs 0)
    obtain ⟨h1, h2, ho1, ho2⟩ := qfPairSubHasGates inW
      (qfCore n φ).1 (qfCore n φ).2 (qfCore n ψ).1 (qfCore n ψ).2 rfl (h.ofPrefix so.pref)
    refine ⟨b0.gates.length, s1.builder.gates.length, h1, h2, ?_⟩
    dsimp only [cond, QFHasGates, outVecF, qfCircuit]
    rw [qfCore]
    dsimp only [qfBinCore]
    rw [toMultiCircuit_get_output]
    exact ho.retype _ (by rw [ho1 0, ho2 0]; rfl)
  · let sa := mkAnd s2.builder ((s1.outs 0).lift s2.pref) (s2.outs 0)
    change HasGates hyps (toMultiCircuit (K := 1) sa.builder (fun _ => sa.out)).gates inF inNeg g at h
    have ha := h.mkAnd_iff ((s1.outs 0).lift s2.pref) (s2.outs 0)
    obtain ⟨h1, h2, ho1, ho2⟩ := qfPairSubHasGates inW
      (qfCore n φ).1 (qfCore n φ).2 (qfCore n ψ).1 (qfCore n ψ).2 rfl (h.ofPrefix sa.pref)
    refine ⟨b0.gates.length, s1.builder.gates.length, h1, h2, ?_⟩
    dsimp only [cond, QFHasGates, outVecF, qfCircuit]
    rw [qfCore]
    dsimp only [qfBinCore]
    rw [toMultiCircuit_get_output]
    exact ha.retype _ (by rw [ho1 0, ho2 0]; rfl)

/-- Extract the structural `HasGates` witness `QFHasGates` from `HasGates` on `qfCircuit n φ`. -/
def qfCircuit_hasGates {ctx M : Nat} (n : Nat) : ∀ (φ : PV1QFFormula false ctx)
    {hyps : List (FregeFormula M)} {inF inNeg : Fin (ctx * n) → FregeFormula M}
    {g : Nat → FregeFormula M},
    HasGates hyps (qfCircuit n φ).gates inF inNeg g →
    QFHasGates n φ hyps inF inNeg g
  | .bot, _, _, _, _, _ =>
      ⟨by dsimp only [outVecF, qfCircuit]; rw [qfCore]; dsimp only; rw [toMultiCircuit_get_output]; rfl⟩
  | .top, _, _, _, _, _ =>
      ⟨by dsimp only [outVecF, qfCircuit]; rw [qfCore]; dsimp only; rw [toMultiCircuit_get_output]; rfl⟩
  | .eq t₁ t₂, _, _, _, _, h => by
      dsimp only [qfCircuit] at h
      rw [qfCore] at h
      exact qfCmp_hasGates true n t₁ t₂ h
  | .le t₁ t₂, _, _, _, _, h => by
      dsimp only [qfCircuit] at h
      rw [qfCore] at h
      exact qfCmp_hasGates false n t₁ t₂ h
  | .neg φ, hyps, inF, inNeg, g, h => by
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let s1 := mkSub b0 inW (qfCircuit n φ) (qfCircuit_spec n φ).1
      let sn := mkNot s1.builder (s1.outs 0)
      change HasGates hyps (toMultiCircuit (K := 1) sn.builder (fun _ => sn.out)).gates inF inNeg g at h
      have hn := h.mkNot_iff (s1.outs 0)
      have hs1 := (h.ofPrefix sn.pref).ofMkSub (qfCircuit_spec n φ).1
      have hin1 : (fun v : Fin (ctx * n) => wireFormula inF inNeg g (inW v).wire) = inF := rfl
      rw [hin1] at hs1
      refine ⟨b0.gates.length, hs1.1, ?_⟩
      change EF0 hyps (fregeIff (outVecF (toMultiCircuit (K := 1) sn.builder (fun _ => sn.out))
        inF inNeg g 0) _) _
      dsimp only [outVecF]
      rw [toMultiCircuit_get_output]; exact hn.retype _ (by rw [hs1.2 0]; rfl)
  | .conj φ ψ, _, _, _, _, h => by
      dsimp only [qfCircuit] at h; rw [qfCore] at h
      exact qfBin_hasGates true n φ ψ h
  | .disj φ ψ, _, _, _, _, h => by
      dsimp only [qfCircuit] at h; rw [qfCore] at h
      exact qfBin_hasGates false n φ ψ h
  | .impl φ ψ, hyps, inF, inNeg, g, h => by
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let s1 := mkSub b0 inW (qfCircuit n φ) (qfCircuit_spec n φ).1
      let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref)
        (qfCircuit n ψ) (qfCircuit_spec n ψ).1
      let sn := mkNot s2.builder ((s1.outs 0).lift s2.pref)
      let so := mkOr sn.builder sn.out ((s2.outs 0).lift sn.pref)
      change HasGates hyps (toMultiCircuit (K := 1) so.builder (fun _ => so.out)).gates inF inNeg g at h
      have ho := h.mkOr_iff sn.out ((s2.outs 0).lift sn.pref)
      have hn := (h.ofPrefix so.pref).mkNot_iff ((s1.outs 0).lift s2.pref)
      obtain ⟨h1, h2, ho1, ho2⟩ := qfPairSubHasGates inW
        (qfCircuit n φ) (qfCircuit_spec n φ).1 (qfCircuit n ψ) (qfCircuit_spec n ψ).1 rfl
        ((h.ofPrefix so.pref).ofPrefix sn.pref)
      refine ⟨b0.gates.length, s1.builder.gates.length, h1, h2, ?_⟩
      let o1 := outVecF (qfCircuit n φ) inF (fun v => g (b0.gates.length + v.val))
        (fun idx => g (b0.gates.length + ctx * n + idx)) 0
      let o2 := outVecF (qfCircuit n ψ) inF (fun v => g (s1.builder.gates.length + v.val))
        (fun idx => g (s1.builder.gates.length + ctx * n + idx)) 0
      let hd1 := EF0.iffIntro (EF0.inst hyps (o1.neg.neg.imp o1) schNotNotE (fun _ => o1) rfl)
        (EF0.inst hyps (o1.imp o1.neg.neg) schNotNotI (fun _ => o1) rfl)
      have hcore : 100 ≤ coreC := by decide
      change EF0 hyps (fregeIff (outVecF (toMultiCircuit (K := 1) so.builder (fun _ => so.out))
        inF inNeg g 0) _) _
      dsimp only [outVecF]; rw [toMultiCircuit_get_output]
      have hs1_out : wireFormula inF inNeg g ((s1.outs 0).lift s2.pref).wire = o1 := ho1 0
      have hs2_out : wireFormula inF inNeg g ((s2.outs 0).lift sn.pref).wire = o2 := ho2 0
      exact (EF0.iffTrans ((EF0.iffTrans ho (EF0.iffOr hn (EF0.iffRefl hyps _))).retype _
        (by rw [hs1_out, hs2_out]; rfl))
        (EF0.iffImp hd1 (EF0.iffRefl hyps o2))).le (by omega)

end PNP.PV1ToExtendedFregeAxioms
