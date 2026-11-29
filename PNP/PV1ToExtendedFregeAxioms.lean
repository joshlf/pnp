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
            ((w + 6) * (75 * coreC))) := by
  let b0 := CircuitBuilder.empty (3 * w)
  let nz := nzCircuit w
  let mx := muxVecCircuit w
  let x0 : Fin w → SemWire b0 := fun j => argSemWire (k := 3) b0 ⟨0, by omega⟩ j
  let x1 : Fin w → SemWire b0 := fun j => argSemWire (k := 3) b0 ⟨1, by omega⟩ j
  let x2 : Fin w → SemWire b0 := fun j => argSemWire (k := 3) b0 ⟨2, by omega⟩ j
  let sNz := mkSub b0 x0 nz.1 nz.2.1.1
  let cBit := sNz.outs ⟨0, Nat.one_pos⟩
  let mxIn : Fin (1 + w + w) → SemWire sNz.builder := fun idx =>
    if h0 : idx.val = 0 then cBit
    else if h1 : idx.val < 1 + w then (x1 ⟨idx.val - 1, by omega⟩).lift sNz.pref
    else (x2 ⟨idx.val - (1 + w), by omega⟩).lift sNz.pref
  let sMx := mkSub sNz.builder mxIn mx.1 mx.2.1.1
  let outs : Fin (w + 1) → SemWire sMx.builder := fun j => padSemWire sMx.outs j.val
  let mc := toMultiCircuit sMx.builder outs
  have hs := toMultiCircuit_spec sMx.builder outs
  refine ⟨mc, ⟨hs.1, ?_, fun a j => ?_⟩, fun {M hyps inF inNeg g} h j => ?_⟩
  · have h1 := nz.2.1.2.1; have h2 := mx.2.1.2.1
    have hlen1 := sNz.len_eq; have hlen2 := sMx.len_eq
    have hb0 : b0.gates.length = 0 := rfl
    rw [hs.2.1]; omega
  · rw [hs.2.2 a j]; dsimp only [outs, padSemWire]
    by_cases hlt : j.val < w
    · simp only [hlt, ↓reduceDIte, sMx.sem_eq, mx.2.1.2.2]
      have h0 : (mxIn ⟨0, by omega⟩).sem a = decide (decodeEnv w a ⟨0, by omega⟩ ≠ 0) := by
        simp only [mxIn, ↓reduceDIte, cBit, sNz.sem_eq, nz.2.1.2.2]
        congr 2; apply eq_of_natBit_eq; intro r
        dsimp only [decodeEnv]; rw [natBit_decodeBits, natBit_decodeBits]
        by_cases hr : r < w
        · simp only [hr, ↓reduceDIte, x0, argSemWire, SemWire.lit, beq_true]
        · simp only [hr, ↓reduceDIte]
      have h1 : (mxIn ⟨1 + j.val, by omega⟩).sem a = natBit (decodeEnv w a ⟨1, by omega⟩) j.val := by
        have hne : 1 + j.val ≠ 0 := by omega
        have hl : 1 + j.val < 1 + w := by omega
        simp only [mxIn, hne, hl, ↓reduceDIte, Nat.add_sub_cancel_left, SemWire.lift, x1]
        exact argSemWire_sem (k := 3) b0 ⟨1, by omega⟩ ⟨j.val, hlt⟩ a
      have h2 : (mxIn ⟨1 + w + j.val, by omega⟩).sem a =
          natBit (decodeEnv w a ⟨2, by omega⟩) j.val := by
        have hne : 1 + w + j.val ≠ 0 := by omega
        have hnl : ¬(1 + w + j.val < 1 + w) := by omega
        simp only [mxIn, hne, hnl, ↓reduceDIte, Nat.add_sub_cancel_left, SemWire.lift, x2]
        exact argSemWire_sem (k := 3) b0 ⟨2, by omega⟩ ⟨j.val, hlt⟩ a
      rw [h0, h1, h2]
      by_cases hz : decodeEnv w a ⟨0, by omega⟩ = 0
      · simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      · simp only [hz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    · simp only [hlt, ↓reduceDIte, SemWire.const]
      symm
      by_cases hz : decodeEnv w a ⟨0, by omega⟩ = 0
      · simp only [hz, ↓reduceIte]; dsimp only [decodeEnv]; rw [natBit_decodeBits]
        simp only [hlt, ↓reduceDIte]
      · simp only [hz, ↓reduceIte]; dsimp only [decodeEnv]; rw [natBit_decodeBits]
        simp only [hlt, ↓reduceDIte]
  · rw [toMultiCircuit_get_output]; dsimp only [outs, padSemWire]
    by_cases hlt : j.val < w
    · simp only [hlt, ↓reduceDIte]
      have ⟨hsubMx, houtMx⟩ := h.ofMkSub mx.2.1.1
      have ⟨hsubNz, houtNz⟩ := (h.ofPrefix sMx.pref).ofMkSub nz.2.1.1
      let dMx := mx.2.2 hsubMx ⟨j.val, hlt⟩
      let dNz := nz.2.2 hsubNz
      have hcEq : wireFormula inF inNeg g (mxIn ⟨0, by omega⟩).wire =
          wireFormula (fun v => wireFormula inF inNeg g (x0 v).wire)
            (fun v => g (b0.gates.length + v.val))
            (fun idx => g (b0.gates.length + w + idx))
            (nz.1.outputs.get ⟨0, by rw [nz.1.outputs_len]; omega⟩) := by
        dsimp only [mxIn, cBit]; simp only [↓reduceDIte]; exact houtNz ⟨0, Nat.one_pos⟩
      have hx0 : (fun v : Fin w => wireFormula inF inNeg g (x0 v).wire) = argVecF inF ⟨0, by omega⟩ := by
        funext v; simp [x0, argSemWire, SemWire.lit, wireFormula, argVecF]
      have hx1 : wireFormula inF inNeg g (mxIn ⟨1 + j.val, by omega⟩).wire =
          argVecF inF ⟨1, by omega⟩ ⟨j.val, hlt⟩ := by
        have hne : 1 + j.val ≠ 0 := by omega
        have hl : 1 + j.val < 1 + w := by omega
        simp [mxIn, hne, hl, x1, argSemWire, SemWire.lit, SemWire.lift, wireFormula, argVecF]
      have hx2 : wireFormula inF inNeg g (mxIn ⟨1 + w + j.val, by omega⟩).wire =
          argVecF inF ⟨2, by omega⟩ ⟨j.val, hlt⟩ := by
        have hne : 1 + w + j.val ≠ 0 := by omega
        have hnl : ¬(1 + w + j.val < 1 + w) := by omega
        simp [mxIn, hne, hnl, x2, argSemWire, SemWire.lit, SemWire.lift, wireFormula, argVecF]
      let f0 := wireFormula inF inNeg g (mxIn ⟨0, by omega⟩).wire
      let f1 := argVecF inF ⟨1, by omega⟩ ⟨j.val, hlt⟩
      let f2 := argVecF inF ⟨2, by omega⟩ ⟨j.val, hlt⟩
      let fD := vecDisjF (argVecF inF ⟨0, by omega⟩) w
      let dNz' : EF0 hyps (fregeIff f0 fD) ((w + 1) * (25 * coreC)) :=
        dNz.retype _ (by dsimp only [f0, fD]; rw [hcEq, hx0])
      let dMx' : EF0 hyps (fregeIff (wireFormula inF inNeg g (sMx.outs ⟨j.val, hlt⟩).wire)
          (muxF f0 f1 f2)) (50 * coreC) :=
        dMx.retype _ (by rw [← houtMx ⟨j.val, hlt⟩, hx1, hx2])
      let dCongr : EF0 hyps (fregeIff (muxF f0 f1 f2) (muxF fD f1 f2))
          (2 * ((w + 1) * (25 * coreC)) + 70 * coreC) :=
        (EF0.iffOr (EF0.iffAnd dNz' (EF0.iffRefl hyps f1))
          (EF0.iffAnd (EF0.iffNot dNz') (EF0.iffRefl hyps f2))).le (by
            have hcore : 100 ≤ coreC := by decide
            omega)
      refine (EF0.iffTrans dMx' dCongr).le ?_
      have hcore : 100 ≤ coreC := by decide
      have h1 : 2 * ((w + 1) * (25 * coreC)) = (w + 1) * (50 * coreC) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 (w + 1), Nat.mul_assoc]
        have h25 : 2 * (25 * coreC) = 50 * coreC := by omega
        rw [h25]
      have h2 : (w + 1) * (50 * coreC) ≤ (w + 1) * (75 * coreC) := Nat.mul_le_mul_left _ (by omega)
      have h3 : (w + 6) * (75 * coreC) = (w + 1) * (75 * coreC) + 5 * (75 * coreC) := by
        rw [show w + 6 = (w + 1) + 5 from by omega, Nat.add_mul]
      omega
    · simp only [hlt, ↓reduceDIte, SemWire.const, wireFormula]
      exact (EF0.iffRefl hyps .falsum).le (by
        have hcore : 100 ≤ coreC := by decide
        have hmul : 6 * (75 * coreC) ≤ (w + 6) * (75 * coreC) :=
          Nat.mul_le_mul_right _ (by omega)
        omega)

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
        (C.outputs.get ⟨1, by rw [C.outputs_len]; omega⟩ = .const false)) := by
  let b0 := CircuitBuilder.empty (2 * w)
  let eqC := vecEqCircuit w w
  let ins : Fin (w + w) → SemWire b0 := fun idx =>
    if h : idx.val < w then argSemWire (k := 2) b0 ⟨0, by omega⟩ ⟨idx.val, h⟩
    else argSemWire (k := 2) b0 ⟨1, by omega⟩ ⟨idx.val - w, by omega⟩
  let sEq := mkSub b0 ins eqC.1 eqC.2.1.1
  let outs : Fin 2 → SemWire sEq.builder := fun j =>
    if j.val = 0 then sEq.outs ⟨0, Nat.one_pos⟩ else SemWire.const sEq.builder false
  let mc := toMultiCircuit sEq.builder outs
  have hs := toMultiCircuit_spec sEq.builder outs
  refine ⟨mc, ⟨hs.1, ?_, fun a j => ?_⟩, fun {M hyps inF inNeg g} h => ?_⟩
  · have h1 := eqC.2.1.2.1; have hlen := sEq.len_eq; have hb0 : b0.gates.length = 0 := rfl
    rw [hs.2.1]; omega
  · rw [hs.2.2 a j]; dsimp only [outs]
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte, sEq.sem_eq, eqC.2.1.2.2]
      have h0 : decodeBits (fun i : Fin w => (ins ⟨i.val, by omega⟩).sem a) =
          decodeEnv w a ⟨0, by omega⟩ := by
        apply eq_of_natBit_eq; intro r; dsimp only [decodeEnv]
        rw [natBit_decodeBits, natBit_decodeBits]
        by_cases hr : r < w
        · simp only [hr, ↓reduceDIte, ins, argSemWire, SemWire.lit, beq_true]
        · simp only [hr, ↓reduceDIte]
      have h1 : decodeBits (fun i : Fin w => (ins ⟨w + i.val, by omega⟩).sem a) =
          decodeEnv w a ⟨1, by omega⟩ := by
        apply eq_of_natBit_eq; intro r; dsimp only [decodeEnv]
        rw [natBit_decodeBits, natBit_decodeBits]
        by_cases hr : r < w
        · have hnl : ¬(w + r < w) := by omega
          simp only [hr, hnl, ↓reduceDIte, ins, Nat.add_sub_cancel_left, argSemWire, SemWire.lit,
            beq_true]
        · simp only [hr, ↓reduceDIte]
      rw [h0, h1]
      by_cases heq : decodeEnv w a ⟨0, by omega⟩ = decodeEnv w a ⟨1, by omega⟩
      · simp only [heq, decide_true, ↓reduceIte, hj, natBit]; rfl
      · simp only [heq, decide_false, ↓reduceIte, hj, natBit]; rfl
    · simp only [hj, ↓reduceIte, SemWire.const]
      have hj1 : j.val = 1 := by omega
      rw [hj1]
      by_cases heq : decodeEnv w a ⟨0, by omega⟩ = decodeEnv w a ⟨1, by omega⟩ <;>
        simp only [heq, ↓reduceIte, natBit] <;> rfl
  · have ⟨hsub, hout⟩ := h.ofMkSub eqC.2.1.1
    refine ⟨(eqC.2.2 hsub).retype _ ?_ |>.le (by simp), ?_⟩
    · have h0 : mc.outputs.get ⟨0, by rw [mc.outputs_len]; omega⟩ = (sEq.outs ⟨0, Nat.one_pos⟩).wire := by
        have ht := toMultiCircuit_get_output sEq.builder outs ⟨0, by omega⟩
        dsimp only [Fin.cast] at ht
        simpa only [mc, outs, ↓reduceIte] using ht
      rw [h0, hout ⟨0, Nat.one_pos⟩]
      congr 1
      have hL : (fun i : Fin w => wireFormula inF inNeg g (ins ⟨i.val, by omega⟩).wire) =
          argVecF inF ⟨0, by omega⟩ := by
        funext i; simp [ins, i.isLt, argSemWire, SemWire.lit, wireFormula, argVecF]
      have hR : (fun i : Fin w => wireFormula inF inNeg g (ins ⟨w + i.val, by omega⟩).wire) =
          argVecF inF ⟨1, by omega⟩ := by
        funext i
        have hnl : ¬(w + i.val < w) := by omega
        simp [ins, hnl, argSemWire, SemWire.lit, wireFormula, argVecF]
      rw [hL, hR, Nat.max_self]
    · have ht := toMultiCircuit_get_output sEq.builder outs ⟨1, by omega⟩
      dsimp only [Fin.cast] at ht
      simpa only [mc, outs, Nat.one_ne_zero, ↓reduceIte, SemWire.const] using ht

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
        (C.outputs.get ⟨1, by rw [C.outputs_len]; omega⟩ = .const false)) := by
  let b0 := CircuitBuilder.empty (2 * w)
  let leC := vecLeCircuit w w
  let ins : Fin (w + w) → SemWire b0 := fun idx =>
    if h : idx.val < w then argSemWire (k := 2) b0 ⟨0, by omega⟩ ⟨idx.val, h⟩
    else argSemWire (k := 2) b0 ⟨1, by omega⟩ ⟨idx.val - w, by omega⟩
  let sLe := mkSub b0 ins leC.1 leC.2.1.1
  let outs : Fin 2 → SemWire sLe.builder := fun j =>
    if j.val = 0 then sLe.outs ⟨0, Nat.one_pos⟩ else SemWire.const sLe.builder false
  let mc := toMultiCircuit sLe.builder outs
  have hs := toMultiCircuit_spec sLe.builder outs
  refine ⟨mc, ⟨hs.1, ?_, fun a j => ?_⟩, fun {M hyps inF inNeg g} h => ?_⟩
  · have h1 := leC.2.1.2.1; have hlen := sLe.len_eq; have hb0 : b0.gates.length = 0 := rfl
    rw [hs.2.1]; omega
  · rw [hs.2.2 a j]; dsimp only [outs]
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte, sLe.sem_eq, leC.2.1.2.2]
      have h0 : decodeBits (fun i : Fin w => (ins ⟨i.val, by omega⟩).sem a) =
          decodeEnv w a ⟨0, by omega⟩ := by
        apply eq_of_natBit_eq; intro r; dsimp only [decodeEnv]
        rw [natBit_decodeBits, natBit_decodeBits]
        by_cases hr : r < w
        · simp only [hr, ↓reduceDIte, ins, argSemWire, SemWire.lit, beq_true]
        · simp only [hr, ↓reduceDIte]
      have h1 : decodeBits (fun i : Fin w => (ins ⟨w + i.val, by omega⟩).sem a) =
          decodeEnv w a ⟨1, by omega⟩ := by
        apply eq_of_natBit_eq; intro r; dsimp only [decodeEnv]
        rw [natBit_decodeBits, natBit_decodeBits]
        by_cases hr : r < w
        · have hnl : ¬(w + r < w) := by omega
          simp only [hr, hnl, ↓reduceDIte, ins, Nat.add_sub_cancel_left, argSemWire, SemWire.lit,
            beq_true]
        · simp only [hr, ↓reduceDIte]
      rw [h0, h1]
      by_cases hle : decodeEnv w a ⟨0, by omega⟩ ≤ decodeEnv w a ⟨1, by omega⟩
      · simp only [hle, decide_true, ↓reduceIte, hj, natBit]; rfl
      · simp only [hle, decide_false, ↓reduceIte, hj, natBit]; rfl
    · simp only [hj, ↓reduceIte, SemWire.const]
      have hj1 : j.val = 1 := by omega
      rw [hj1]
      by_cases hle : decodeEnv w a ⟨0, by omega⟩ ≤ decodeEnv w a ⟨1, by omega⟩ <;>
        simp only [hle, ↓reduceIte, natBit] <;> rfl
  · have ⟨hsub, hout⟩ := h.ofMkSub leC.2.1.1
    refine ⟨(leC.2.2 hsub).retype _ ?_ |>.le (by simp), ?_⟩
    · have h0 : mc.outputs.get ⟨0, by rw [mc.outputs_len]; omega⟩ = (sLe.outs ⟨0, Nat.one_pos⟩).wire := by
        have hget := toMultiCircuit_get_output sLe.builder outs ⟨0, by omega⟩
        dsimp only [Fin.cast] at hget
        simpa only [mc, outs, ↓reduceIte] using hget
      rw [h0, hout ⟨0, Nat.one_pos⟩]
      congr 1
      have hL : (fun i : Fin w => wireFormula inF inNeg g (ins ⟨i.val, by omega⟩).wire) =
          argVecF inF ⟨0, by omega⟩ := by
        funext i; simp [ins, i.isLt, argSemWire, SemWire.lit, wireFormula, argVecF]
      have hR : (fun i : Fin w => wireFormula inF inNeg g (ins ⟨w + i.val, by omega⟩).wire) =
          argVecF inF ⟨1, by omega⟩ := by
        funext i
        have hnl : ¬(w + i.val < w) := by omega
        simp [ins, hnl, argSemWire, SemWire.lit, wireFormula, argVecF]
      rw [hL, hR, Nat.max_self]
    · have hget := toMultiCircuit_get_output sLe.builder outs ⟨1, by omega⟩
      dsimp only [Fin.cast] at hget
      simpa only [mc, outs, Nat.one_ne_zero, ↓reduceIte, SemWire.const] using hget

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
                 (C_g.outputs.get (r.cast C_g.outputs_len.symm))) i.val) := by
  let b0 := CircuitBuilder.empty (k * w)
  let inW : Fin (k * w) → SemWire b0 := fun v => SemWire.lit b0 v true
  have hSub : ∀ (r : Nat) (hr : r ≤ m),
      Σ' (b : CircuitBuilder (k * w)) (offs : Fin r → Nat)
        (outs : Fin r → Fin wMid → SemWire b),
        (∃ suf, b.gates = b0.gates ++ suf) ∧
        b.gates.length ≤ sumFinNat (fun j : Fin r => k * w + (C_h ⟨j.val, by omega⟩).gates.length) ∧
        (∀ (j : Fin r) (t : Fin wMid) (a : Assignment (k * w)),
          (outs j t).sem a = padBool (fun s => (C_h ⟨j.val, by omega⟩).evalAssign a s) t.val) ∧
        ∀ {M : Nat} {hyps : List (FregeFormula M)} {inF inNeg : Fin (k * w) → FregeFormula M}
          {g : Nat → FregeFormula M}, HasGates hyps b.gates inF inNeg g →
          ∀ j : Fin r,
            HasGates hyps (C_h ⟨j.val, by omega⟩).gates inF
              (fun v => g (offs j + v.val))
              (fun idx => g (offs j + k * w + idx)) ∧
            ∀ t : Fin wMid,
              wireFormula inF inNeg g (outs j t).wire =
                vecPadF (fun s : Fin (wH ⟨j.val, by omega⟩) =>
                  wireFormula inF (fun v => g (offs j + v.val))
                    (fun idx => g (offs j + k * w + idx))
                    ((C_h ⟨j.val, by omega⟩).outputs.get (s.cast (C_h ⟨j.val, by omega⟩).outputs_len.symm)))
                  t.val := by
    intro r
    induction r with
    | zero =>
        intro _
        exact ⟨b0, Fin.elim0, Fin.elim0, ⟨[], by simp⟩, Nat.zero_le _,
          fun j => j.elim0, fun _ j => j.elim0⟩
    | succ r ih =>
        intro hr
        obtain ⟨b, offs, outs, hpref, hlen, hev, hhg⟩ := ih (by omega)
        let jCur : Fin m := ⟨r, by omega⟩
        let sub := mkSub b (fun v => (inW v).lift hpref) (C_h jCur) (hCh jCur)
        let outs' : Fin (r + 1) → Fin wMid → SemWire sub.builder :=
          Fin.snoc (fun j t => (outs j t).lift sub.pref) (fun t => padSemWire sub.outs t.val)
        refine ⟨sub.builder, Fin.snoc offs b.gates.length, outs', pref_trans hpref sub.pref,
          ?_, ?_, ?_⟩
        · have hsnoc := sumFinNat_snoc (fun j : Fin m => k * w + (C_h j).gates.length) r hr
          have hsubLen := sub.len_eq
          dsimp only [jCur] at hsubLen
          omega
        · intro j t a
          refine Fin.lastCases ?_ (fun j0 => ?_) j
          · simp only [outs', Fin.snoc_last, padSemWire_sem, sub.sem_eq]
            congr 1; funext s; congr 1; funext v
            simp [inW, SemWire.lit, SemWire.lift]
          · simp only [outs', Fin.snoc_castSucc, SemWire.lift]; exact hev j0 t a
        · intro M hyps inF inNeg g h j
          refine Fin.lastCases ?_ (fun j0 => ?_) j
          · have ⟨hsubG, houtG⟩ := h.ofMkSub (hCh jCur)
            have hinEq : (fun v : Fin (k * w) => wireFormula inF inNeg g ((inW v).lift hpref).wire) =
                inF := by funext v; simp [inW, SemWire.lit, SemWire.lift, wireFormula]
            rw [hinEq] at hsubG houtG
            refine ⟨by simpa only [Fin.snoc_last, Fin.val_last] using hsubG, fun t => ?_⟩
            simp only [outs', Fin.snoc_last, Fin.val_last, wireFormula_padSemWire]
            congr 1; funext s; exact houtG s
          · have ⟨h0, ho0⟩ := hhg (h.ofPrefix sub.pref) j0
            refine ⟨by simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using h0, fun t => ?_⟩
            simpa only [outs', Fin.snoc_castSucc, Fin.val_castSucc, SemWire.lift] using ho0 t
  obtain ⟨bH, offsH, outsH, _, hlenH, hevH, hhgH⟩ := hSub m (Nat.le_refl m)
  let gInW := packVecs outsH
  let subG := mkSub bH gInW C_g hCg
  let finalOuts : Fin wOut → SemWire subG.builder := fun i => padSemWire subG.outs i.val
  let mc := toMultiCircuit subG.builder finalOuts
  have hs := toMultiCircuit_spec subG.builder finalOuts
  refine ⟨mc, ⟨offsH, bH.gates.length⟩, hs.1, ?_, fun a i => ?_, fun {M hyps inF inNeg g} h => ?_⟩
  · have hlenG := subG.len_eq
    have hsumEq : sumFinNat (fun j : Fin m => k * w + (C_h ⟨j.val, j.isLt⟩).gates.length) =
        sumFinNat (fun j : Fin m => k * w + (C_h j).gates.length) := rfl
    rw [hs.2.1]; omega
  · rw [hs.2.2 a i]; dsimp only [finalOuts, padSemWire]
    by_cases hlt : i.val < wG
    · simp only [hlt, ↓reduceDIte, subG.sem_eq]
      congr 1; funext idx; dsimp only [gInW, packVecs]
      by_cases hw : wMid = 0
      · exact False.elim (by subst hw; exact Nat.not_lt_zero _ idx.isLt)
      · simp only [hw, ↓reduceDIte]
        exact hevH _ _ a
    · simp only [hlt, ↓reduceDIte, SemWire.const]
  · have hH : HasGates hyps bH.gates inF inNeg g := h.ofPrefix subG.pref
    have ⟨hsubG, houtG⟩ := h.ofMkSub hCg
    have hgIn : (fun v => wireFormula inF inNeg g (gInW v).wire) =
        packVecsF (fun j r => vecPadF (fun s : Fin (wH j) =>
          wireFormula inF (fun v => g (offsH j + v.val))
            (fun idx => g (offsH j + k * w + idx))
            ((C_h j).outputs.get (s.cast (C_h j).outputs_len.symm))) r.val) := by
      rw [show gInW = packVecs outsH from rfl, wireFormula_packVecs]
      congr 1; funext j r; exact (hhgH hH j).2 r
    rw [hgIn] at hsubG houtG
    refine ⟨fun j => (hhgH hH j).1, hsubG, fun i => ?_⟩
    rw [toMultiCircuit_get_output]; dsimp only [finalOuts]
    rw [wireFormula_padSemWire]; congr 1; funext r; exact houtG r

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
  let prefF : Fin w → FregeFormula M := shiftVecF xF shift
  let stInF : Fin ((k + 2) * Wst) → FregeFormula M :=
    packVecsF (consVec (m := k + 1) (w := Wst) (fun r : Fin Wst => vecPadF prefF r.val)
      (consVec (m := k) (w := Wst) (fun r : Fin Wst => vecPadF sPrev r.val)
        (fun (i : Fin k) (r : Fin Wst) => vecPadF (ysF i) r.val)))
  let bndInF : Fin ((k + 1) * w) → FregeFormula M :=
    packVecsF (consVec (m := k) (w := w) prefF ysF)
  let nzC := nzCircuit w
  let mxRaw := muxVecCircuit Wraw
  let leC := vecLeCircuit Wraw Wbnd
  let mxMin := muxVecCircuit Wout
  let nzBit : FregeFormula M :=
    wireFormula prefF (fun v => g (st.offNz + v.val))
      (fun idx => g (st.offNz + w + idx))
      (nzC.1.outputs.get ⟨0, by rw [nzC.1.outputs_len]; omega⟩)
  let st0Out (r : Fin Wst0) : FregeFormula M :=
    wireFormula stInF (fun v => g (st.offSt0 + v.val))
      (fun idx => g (st.offSt0 + (k + 2) * Wst + idx))
      (C_st0.outputs.get (r.cast C_st0.outputs_len.symm))
  let st1Out (r : Fin Wst1) : FregeFormula M :=
    wireFormula stInF (fun v => g (st.offSt1 + v.val))
      (fun idx => g (st.offSt1 + (k + 2) * Wst + idx))
      (C_st1.outputs.get (r.cast C_st1.outputs_len.symm))
  let bndOut (r : Fin Wbnd) : FregeFormula M :=
    wireFormula bndInF (fun v => g (st.offBnd + v.val))
      (fun idx => g (st.offBnd + (k + 1) * w + idx))
      (C_bnd.outputs.get (r.cast C_bnd.outputs_len.symm))
  let mxRawIn : Fin (1 + Wraw + Wraw) → FregeFormula M := fun idx =>
    if idx.val = 0 then vecPadF prefF 0
    else if idx.val < 1 + Wraw then vecPadF st1Out (idx.val - 1)
    else vecPadF st0Out (idx.val - (1 + Wraw))
  let rawOut (r : Fin Wraw) : FregeFormula M :=
    wireFormula mxRawIn (fun v => g (st.offMuxRaw + v.val))
      (fun idx => g (st.offMuxRaw + (1 + Wraw + Wraw) + idx))
      (mxRaw.1.outputs.get (r.cast mxRaw.1.outputs_len.symm))
  let leIn : Fin (Wraw + Wbnd) → FregeFormula M := fun idx =>
    if h : idx.val < Wraw then rawOut ⟨idx.val, h⟩ else bndOut ⟨idx.val - Wraw, by omega⟩
  let leBit : FregeFormula M :=
    wireFormula leIn (fun v => g (st.offLe + v.val))
      (fun idx => g (st.offLe + (Wraw + Wbnd) + idx))
      (leC.1.outputs.get ⟨0, by rw [leC.1.outputs_len]; omega⟩)
  let mxMinIn : Fin (1 + Wout + Wout) → FregeFormula M := fun idx =>
    if idx.val = 0 then leBit
    else if idx.val < 1 + Wout then vecPadF rawOut (idx.val - 1)
    else vecPadF bndOut (idx.val - (1 + Wout))
  let minOut (r : Fin Wout) : FregeFormula M :=
    wireFormula mxMinIn (fun v => g (st.offMuxMin + v.val))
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

private structure LrnStageBundle {k w Wst Wst0 Wst1 Wbnd Wout : Nat}
    (C_st0 : MultiCircuit ((k + 2) * Wst) Wst0)
    (C_st1 : MultiCircuit ((k + 2) * Wst) Wst1)
    (C_bnd : MultiCircuit ((k + 1) * w) Wbnd)
    (b : CircuitBuilder ((k + 1) * w))
    (v0 vPrev : Fin Wout → SemWire b) (shift : Nat) where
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
    let evalBnd : Nat :=
      decodeBits (fun i : Fin Wbnd => C_bnd.evalAssign (lrnBndAssign cur ys) i)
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
  let b0 := CircuitBuilder.empty ((k + 1) * w)
  let xW : Fin w → SemWire b0 := fun r => argSemWire (k := k + 1) b0 ⟨0, Nat.succ_pos k⟩ r
  let ysW : Fin k → Fin w → SemWire b0 := fun i r => argSemWire (k := k + 1) b0 i.succ r
  let nzC := nzCircuit w
  let mxRaw := muxVecCircuit Wraw
  let leC := vecLeCircuit Wraw Wbnd
  let mxMin := muxVecCircuit Wout
  let mxNz := muxVecCircuit Wout
  let prefW : Fin w → SemWire b := shiftSemVec (fun r => (xW r).lift hpref0) shift
  let sNz := mkSub b prefW nzC.1 nzC.2.1.1
  let stInW : Fin ((k + 2) * Wst) → SemWire sNz.builder :=
    packVecs
      (consVec (m := k + 1) (w := Wst)
        (fun r : Fin Wst => padSemWire (fun i => (prefW i).lift sNz.pref) r.val)
        (consVec (m := k) (w := Wst)
          (fun r : Fin Wst => padSemWire (fun i => (vPrev i).lift sNz.pref) r.val)
          (fun (i : Fin k) (r : Fin Wst) =>
            padSemWire (fun t => (ysW i t).lift (pref_trans hpref0 sNz.pref)) r.val)))
  let sSt0 := mkSub sNz.builder stInW C_st0 hSt0
  let sSt1 := mkSub sSt0.builder (fun v => (stInW v).lift sSt0.pref) C_st1 hSt1
  let hp1 : ∃ suf, sSt1.builder.gates = b.gates ++ suf :=
    pref_trans sNz.pref (pref_trans sSt0.pref sSt1.pref)
  let bndInW : Fin ((k + 1) * w) → SemWire sSt1.builder :=
    packVecs (consVec (m := k) (w := w) (fun r => (prefW r).lift hp1)
      (fun i r => (ysW i r).lift (pref_trans hpref0 hp1)))
  let sBnd := mkSub sSt1.builder bndInW C_bnd hBnd
  let hp2 : ∃ suf, sBnd.builder.gates = b.gates ++ suf := pref_trans hp1 sBnd.pref
  let p0W : SemWire sBnd.builder := (padSemWire prefW 0).lift hp2
  let mxRawInW : Fin (1 + Wraw + Wraw) → SemWire sBnd.builder := fun idx =>
    if idx.val = 0 then p0W
    else if idx.val < 1 + Wraw then padSemWire (fun r => (sSt1.outs r).lift sBnd.pref) (idx.val - 1)
    else padSemWire (fun r => (sSt0.outs r).lift (pref_trans sSt1.pref sBnd.pref)) (idx.val - (1 + Wraw))
  let sMxRaw := mkSub sBnd.builder mxRawInW mxRaw.1 mxRaw.2.1.1
  let leInW : Fin (Wraw + Wbnd) → SemWire sMxRaw.builder := fun idx =>
    if h : idx.val < Wraw then sMxRaw.outs ⟨idx.val, h⟩
    else (sBnd.outs ⟨idx.val - Wraw, by omega⟩).lift sMxRaw.pref
  let sLe := mkSub sMxRaw.builder leInW leC.1 leC.2.1.1
  let mxMinInW : Fin (1 + Wout + Wout) → SemWire sLe.builder := fun idx =>
    if idx.val = 0 then sLe.outs ⟨0, Nat.one_pos⟩
    else if idx.val < 1 + Wout then
      padSemWire (fun r => (sMxRaw.outs r).lift sLe.pref) (idx.val - 1)
    else padSemWire (fun r => (sBnd.outs r).lift (pref_trans sMxRaw.pref sLe.pref)) (idx.val - (1 + Wout))
  let sMxMin := mkSub sLe.builder mxMinInW mxMin.1 mxMin.2.1.1
  let hpAll : ∃ suf, sMxMin.builder.gates = b.gates ++ suf :=
    pref_trans hp2 (pref_trans sMxRaw.pref (pref_trans sLe.pref sMxMin.pref))
  let hpNz : ∃ suf, sMxMin.builder.gates = sNz.builder.gates ++ suf :=
    pref_trans sSt0.pref (pref_trans sSt1.pref (pref_trans sBnd.pref
      (pref_trans sMxRaw.pref (pref_trans sLe.pref sMxMin.pref))))
  let mxNzInW : Fin (1 + Wout + Wout) → SemWire sMxMin.builder := fun idx =>
    if h0 : idx.val = 0 then (sNz.outs ⟨0, Nat.one_pos⟩).lift hpNz
    else if h1 : idx.val < 1 + Wout then sMxMin.outs ⟨idx.val - 1, by omega⟩
    else (v0 ⟨idx.val - (1 + Wout), by omega⟩).lift hpAll
  let sMxNz := mkSub sMxMin.builder mxNzInW mxNz.1 mxNz.2.1.1
  let hpStep : ∃ suf, sMxNz.builder.gates = b.gates ++ suf := pref_trans hpAll sMxNz.pref
  let curLay : LrnStageLayout :=
    { offNz := b.gates.length
      offSt0 := sNz.builder.gates.length
      offSt1 := sSt0.builder.gates.length
      offBnd := sSt1.builder.gates.length
      offMuxRaw := sBnd.builder.gates.length
      offLe := sMxRaw.builder.gates.length
      offMuxMin := sLe.builder.gates.length
      offMuxNz := sMxMin.builder.gates.length }
  refine
    { builder := sMxNz.builder
      lay := curLay
      outs := sMxNz.outs
      pref := hpStep
      len_le := ?_
      sem_eq := fun a r => ?_
      hasGates_spec := fun {M hyps inF inNeg g} h => ?_ }
  · have h1 := sNz.len_eq; have h2 := sSt0.len_eq; have h3 := sSt1.len_eq
    have h4 := sBnd.len_eq; have h5 := sMxRaw.len_eq; have h6 := sLe.len_eq
    have h7 := sMxMin.len_eq; have h8 := sMxNz.len_eq
    have c1 := nzC.2.1.2.1; have c2 := mxRaw.2.1.2.1; have c3 := leC.2.1.2.1
    have c4 := mxMin.2.1.2.1; have c5 := mxNz.2.1.2.1
    omega
  · simp only [sMxNz.sem_eq, mxNz.2.1.2.2]
    let x0 := decodeEnv w a ⟨0, Nat.succ_pos k⟩
    let ys := tailEnv (decodeEnv w a)
    let cur := x0 / 2 ^ shift
    let baseV := decodeBits (fun i : Fin Wout => (v0 i).sem a)
    let prevV := decodeBits (fun i : Fin Wout => (vPrev i).sem a)
    have hpref_dec : decodeBits (fun i : Fin w => (prefW i).sem a) = cur := by
      dsimp only [prefW, cur, x0]
      rw [decodeBits_shiftSemVec]
      congr 1; apply eq_of_natBit_eq; intro t
      dsimp only [decodeEnv]; rw [natBit_decodeBits, natBit_decodeBits]
      by_cases ht : t < w
      · simp only [ht, ↓reduceDIte, SemWire.lift, xW, argSemWire, SemWire.lit, beq_true]
      · simp only [ht, ↓reduceDIte]
    have hnz_sem : (mxNzInW ⟨0, by omega⟩).sem a = decide (cur ≠ 0) := by
      simp only [mxNzInW, ↓reduceDIte, SemWire.lift, sNz.sem_eq, nzC.2.1.2.2, hpref_dec]
    have hstIn_eq : (fun idx : Fin ((k + 2) * Wst) => (stInW idx).sem a) =
        lrnStepAssign cur prevV ys := by
      funext idx; dsimp only [stInW, packVecs, lrnStepAssign, consVec]
      by_cases hst : Wst = 0
      · exact False.elim (by subst hst; exact Nat.not_lt_zero _ idx.isLt)
      · simp only [hst, ↓reduceDIte]
        have hblkLt : idx.val / Wst < k + 2 :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (k + 2) Wst ▸ idx.isLt)
        generalize hb : (⟨idx.val / Wst, hblkLt⟩ : Fin (k + 2)) = blkF
        cases blkF using Fin.cases with
        | zero =>
            have h0 : idx.val / Wst = 0 := by
              have hval := (congrArg Fin.val hb).symm
              simp only [Fin.val_mk, Fin.val_zero] at hval; omega
            simp only [h0, ↓reduceDIte, Fin.cases_zero, padSemWire_sem, SemWire.lift,
              ← hpref_dec, natBit_decodeBits, padBool]
        | succ blk1 =>
            cases blk1 using Fin.cases with
            | zero =>
                have h1 : idx.val / Wst = 1 := by
                  have hval := (congrArg Fin.val hb).symm
                  simp only [Fin.val_mk, Fin.val_succ, Fin.val_zero] at hval; omega
                simp only [h1, Nat.one_ne_zero, ↓reduceDIte, Fin.cases_succ, Fin.cases_zero,
                  padSemWire_sem, SemWire.lift, padBool, prevV, natBit_decodeBits]
            | succ blk2 =>
                have h2 : idx.val / Wst = blk2.val + 2 := by
                  have hval := (congrArg Fin.val hb).symm
                  simp only [Fin.val_mk, Fin.val_succ] at hval; omega
                have hne0 : idx.val / Wst ≠ 0 := by omega
                have hne1 : idx.val / Wst ≠ 1 := by omega
                simp only [hne0, hne1, ↓reduceDIte, Fin.cases_succ, padSemWire_sem, SemWire.lift]
                have hsub : (⟨idx.val / Wst - 2, by omega⟩ : Fin k) = blk2 :=
                  Fin.ext (show idx.val / Wst - 2 = blk2.val by omega)
                rw [hsub]; dsimp only [padBool]
                have hys : ys blk2 = decodeEnv w a blk2.succ := rfl
                rw [hys]
                by_cases hlt : idx.val % Wst < w
                · simp only [hlt, ↓reduceDIte, ysW]
                  exact argSemWire_sem b0 blk2.succ ⟨idx.val % Wst, hlt⟩ a
                · simp only [hlt, ↓reduceDIte]
                  dsimp only [decodeEnv]; rw [natBit_decodeBits]
                  simp only [hlt, ↓reduceDIte]
    have hbndIn_eq : (fun idx : Fin ((k + 1) * w) => (bndInW idx).sem a) =
        lrnBndAssign cur ys := by
      funext idx; dsimp only [bndInW, packVecs, lrnBndAssign, consVec]
      by_cases hw : w = 0
      · exact False.elim (by subst hw; exact Nat.not_lt_zero _ idx.isLt)
      · simp only [hw, ↓reduceDIte]
        have hblkLt : idx.val / w < k + 1 :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (k + 1) w ▸ idx.isLt)
        generalize hb : (⟨idx.val / w, hblkLt⟩ : Fin (k + 1)) = blkF
        cases blkF using Fin.cases with
        | zero =>
            have h0 : idx.val / w = 0 := by
              have hval := (congrArg Fin.val hb).symm
              simp only [Fin.val_mk, Fin.val_zero] at hval; omega
            simp only [h0, ↓reduceDIte, Fin.cases_zero, SemWire.lift, ← hpref_dec,
              natBit_decodeBits, Nat.mod_lt _ (Nat.pos_of_ne_zero hw)]
        | succ blk1 =>
            have h1 : idx.val / w = blk1.val + 1 := by
              have hval := (congrArg Fin.val hb).symm
              simp only [Fin.val_mk, Fin.val_succ] at hval; omega
            have hne0 : idx.val / w ≠ 0 := by omega
            simp only [hne0, ↓reduceDIte, Fin.cases_succ, SemWire.lift]
            have hsub : (⟨idx.val / w - 1, by omega⟩ : Fin k) = blk1 :=
              Fin.ext (show idx.val / w - 1 = blk1.val by omega)
            rw [hsub]
            have hys : ys blk1 = decodeEnv w a blk1.succ := rfl
            rw [hys]; dsimp only [ysW]
            exact argSemWire_sem b0 blk1.succ ⟨idx.val % w, Nat.mod_lt _ (Nat.pos_of_ne_zero hw)⟩ a
    rw [hnz_sem]
    change _ = natBit (if cur = 0 then baseV else Nat.min
      (if cur % 2 = 0 then decodeBits (fun i => C_st0.evalAssign (lrnStepAssign cur prevV ys) i)
       else decodeBits (fun i => C_st1.evalAssign (lrnStepAssign cur prevV ys) i))
      (decodeBits (fun i => C_bnd.evalAssign (lrnBndAssign cur ys) i))) r.val
    by_cases hcz : cur = 0
    · simp only [hcz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hne0 : 1 + Wout + r.val ≠ 0 := by omega
      have hnl : ¬(1 + Wout + r.val < 1 + Wout) := by omega
      simp only [mxNzInW, hne0, hnl, ↓reduceDIte, SemWire.lift]
      rw [show (⟨1 + Wout + r.val - (1 + Wout), by omega⟩ : Fin Wout) = r from
        Fin.ext (Nat.add_sub_cancel_left (1 + Wout) r.val)]
      dsimp only [baseV]; rw [natBit_decodeBits]; simp only [r.isLt, ↓reduceDIte]
    · simp only [hcz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      have hne0 : 1 + r.val ≠ 0 := by omega
      have hl : 1 + r.val < 1 + Wout := by omega
      simp only [mxNzInW, hne0, hl, ↓reduceDIte, Nat.add_sub_cancel_left,
        sMxMin.sem_eq, mxMin.2.1.2.2]
      have hp0 : p0W.sem a = decide (cur % 2 = 1) := by
        dsimp only [p0W, SemWire.lift]; rw [padSemWire_sem, ← hpref_dec]
        have hbit := natBit_decodeBits (fun i : Fin w => (prefW i).sem a) 0
        simp only [padBool] at hbit ⊢
        simpa only [natBit, Nat.pow_zero, Nat.div_one] using hbit.symm
      have hraw_dec : decodeBits (fun i : Fin Wraw => (sMxRaw.outs i).sem a) =
          if cur % 2 = 0 then
            decodeBits (fun i => C_st0.evalAssign (fun idx => (stInW idx).sem a) i)
          else
            decodeBits (fun i => C_st1.evalAssign (fun idx => (stInW idx).sem a) i) := by
        apply eq_of_natBit_eq; intro t
        rw [natBit_decodeBits]
        by_cases ht : t < Wraw
        · simp only [ht, ↓reduceDIte, sMxRaw.sem_eq, mxRaw.2.1.2.2]
          have h0' : (mxRawInW ⟨0, by omega⟩).sem a = decide (cur % 2 = 1) := by
            simpa only [mxRawInW, ↓reduceIte] using hp0
          have h1' : (mxRawInW ⟨1 + t, by omega⟩).sem a =
              padBool (fun i => (sSt1.outs i).sem a) t := by
            have hn0 : 1 + t ≠ 0 := by omega
            have hlt1 : 1 + t < 1 + Wraw := by omega
            simp only [mxRawInW, hn0, hlt1, ↓reduceIte, Nat.add_sub_cancel_left,
              padSemWire_sem, SemWire.lift]
          have h2' : (mxRawInW ⟨1 + Wraw + t, by omega⟩).sem a =
              padBool (fun i => (sSt0.outs i).sem a) t := by
            have hn0 : 1 + Wraw + t ≠ 0 := by omega
            have hnl1 : ¬(1 + Wraw + t < 1 + Wraw) := by omega
            simp only [mxRawInW, hn0, hnl1, ↓reduceIte, Nat.add_sub_cancel_left,
              padSemWire_sem, SemWire.lift]
          rw [h0', h1', h2']
          by_cases heven : cur % 2 = 0
          · simp only [heven, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte,
              natBit_decodeBits, padBool]
            by_cases hs0 : t < Wst0
            · simp only [hs0, ↓reduceDIte]; rfl
            · simp only [hs0, ↓reduceDIte]
          · have hodd : cur % 2 = 1 := by omega
            simp only [hodd, Nat.one_ne_zero, decide_true, ↓reduceIte, natBit_decodeBits, padBool]
            by_cases hs1 : t < Wst1
            · simp only [hs1, ↓reduceDIte]; rfl
            · simp only [hs1, ↓reduceDIte]
        · simp only [ht, ↓reduceDIte]
          symm
          by_cases heven : cur % 2 = 0
          · simp only [heven, ↓reduceIte, natBit_decodeBits]
            have hnl : ¬(t < Wst0) := by omega
            simp only [hnl, ↓reduceDIte]
          · simp only [heven, ↓reduceIte, natBit_decodeBits]
            have hnl : ¬(t < Wst1) := by omega
            simp only [hnl, ↓reduceDIte]
      have hbnd_dec : decodeBits (fun i : Fin Wbnd => (sBnd.outs i).sem a) =
          decodeBits (fun i => C_bnd.evalAssign (fun idx => (bndInW idx).sem a) i) := rfl
      have hle_sem : (mxMinInW ⟨0, by omega⟩).sem a =
          decide (decodeBits (fun i : Fin Wraw => (sMxRaw.outs i).sem a) ≤
            decodeBits (fun i : Fin Wbnd => (sBnd.outs i).sem a)) := by
        simp only [mxMinInW, ↓reduceIte, sLe.sem_eq, leC.2.1.2.2]
        congr 2
        · congr 1; funext i; simp [leInW, i.isLt]
        · congr 1; funext i
          have hnl : ¬(Wraw + i.val < Wraw) := by omega
          simp [leInW, hnl, SemWire.lift]
      rw [hle_sem]
      have h1m : (mxMinInW ⟨1 + r.val, by omega⟩).sem a =
          natBit (decodeBits (fun i : Fin Wraw => (sMxRaw.outs i).sem a)) r.val := by
        have hn0 : 1 + r.val ≠ 0 := by omega
        have hlt1 : 1 + r.val < 1 + Wout := by omega
        simp only [mxMinInW, hn0, hlt1, ↓reduceIte, Nat.add_sub_cancel_left,
          padSemWire_sem, SemWire.lift, natBit_decodeBits, padBool]
      have h2m : (mxMinInW ⟨1 + Wout + r.val, by omega⟩).sem a =
          natBit (decodeBits (fun i : Fin Wbnd => (sBnd.outs i).sem a)) r.val := by
        have hn0 : 1 + Wout + r.val ≠ 0 := by omega
        have hnl1 : ¬(1 + Wout + r.val < 1 + Wout) := by omega
        simp only [mxMinInW, hn0, hnl1, ↓reduceIte, Nat.add_sub_cancel_left,
          padSemWire_sem, SemWire.lift, natBit_decodeBits, padBool]
      rw [h1m, h2m, hraw_dec, hbnd_dec, hstIn_eq, hbndIn_eq]
      by_cases hle :
          (if cur % 2 = 0 then decodeBits (fun i => C_st0.evalAssign (lrnStepAssign cur prevV ys) i)
           else decodeBits (fun i => C_st1.evalAssign (lrnStepAssign cur prevV ys) i)) ≤
          decodeBits (fun i => C_bnd.evalAssign (lrnBndAssign cur ys) i)
      · simp only [hle, decide_true, ↓reduceIte]
        exact congrArg (fun v => natBit v r.val) (Nat.min_eq_left hle).symm
      · have hgt : decodeBits (fun i => C_bnd.evalAssign (lrnBndAssign cur ys) i) ≤
            (if cur % 2 = 0 then decodeBits (fun i => C_st0.evalAssign (lrnStepAssign cur prevV ys) i)
             else decodeBits (fun i => C_st1.evalAssign (lrnStepAssign cur prevV ys) i)) :=
          Nat.le_of_not_ge hle
        simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (fun v => natBit v r.val) (Nat.min_eq_right hgt).symm
  · have hGMxMin : HasGates hyps sMxMin.builder.gates inF inNeg g := h.ofPrefix sMxNz.pref
    have hGLe : HasGates hyps sLe.builder.gates inF inNeg g := hGMxMin.ofPrefix sMxMin.pref
    have hGMxRaw : HasGates hyps sMxRaw.builder.gates inF inNeg g := hGLe.ofPrefix sLe.pref
    have hGBnd : HasGates hyps sBnd.builder.gates inF inNeg g := hGMxRaw.ofPrefix sMxRaw.pref
    have hGSt1 : HasGates hyps sSt1.builder.gates inF inNeg g := hGBnd.ofPrefix sBnd.pref
    have hGSt0 : HasGates hyps sSt0.builder.gates inF inNeg g := hGSt1.ofPrefix sSt1.pref
    have hGNz : HasGates hyps sNz.builder.gates inF inNeg g := hGSt0.ofPrefix sSt0.pref
    have ⟨hgNz, hoNz⟩ := hGNz.ofMkSub nzC.2.1.1
    have ⟨hgSt0, hoSt0⟩ := hGSt0.ofMkSub hSt0
    have ⟨hgSt1, hoSt1⟩ := hGSt1.ofMkSub hSt1
    have ⟨hgBnd, hoBnd⟩ := hGBnd.ofMkSub hBnd
    have ⟨hgMxRaw, hoMxRaw⟩ := hGMxRaw.ofMkSub mxRaw.2.1.1
    have ⟨hgLe, hoLe⟩ := hGLe.ofMkSub leC.2.1.1
    have ⟨hgMxMin, hoMxMin⟩ := hGMxMin.ofMkSub mxMin.2.1.1
    have ⟨hgMxNz, hoMxNz⟩ := h.ofMkSub mxNz.2.1.1
    let wf := mkLrnStageWires C_st0 C_st1 C_bnd curLay (argVecF inF ⟨0, Nat.succ_pos k⟩)
      (fun i => argVecF inF i.succ) shift (fun r => wireFormula inF inNeg g (v0 r).wire)
      (fun r => wireFormula inF inNeg g (vPrev r).wire) g
    have hprefEq : (fun v : Fin w => wireFormula inF inNeg g (prefW v).wire) = wf.prefF := by
      funext v; dsimp only [prefW, shiftSemVec, wf, mkLrnStageWires, shiftVecF]
      rw [wireFormula_padSemWire]; rfl
    have hstInEq : (fun v : Fin ((k + 2) * Wst) => wireFormula inF inNeg g (stInW v).wire) = wf.stInF := by
      rw [show stInW = packVecs _ from rfl, wireFormula_packVecs]
      dsimp only [wf, mkLrnStageWires]
      congr 1; funext blk r; dsimp only [consVec]
      cases blk using Fin.cases with
      | zero =>
          simp only [Fin.cases_zero, wireFormula_padSemWire, SemWire.lift]
          exact congrArg (fun f => vecPadF f r.val) hprefEq
      | succ blk1 =>
          cases blk1 using Fin.cases with
          | zero => simp only [Fin.cases_succ, Fin.cases_zero, wireFormula_padSemWire, SemWire.lift]
          | succ i => simp only [Fin.cases_succ, wireFormula_padSemWire, SemWire.lift]; rfl
    have hbndInEq : (fun v : Fin ((k + 1) * w) => wireFormula inF inNeg g (bndInW v).wire) = wf.bndInF := by
      rw [show bndInW = packVecs _ from rfl, wireFormula_packVecs]
      dsimp only [wf, mkLrnStageWires]
      congr 1; funext blk r; dsimp only [consVec]
      cases blk using Fin.cases with
      | zero => simp only [Fin.cases_zero, SemWire.lift]; exact congrFun hprefEq r
      | succ i => simp only [Fin.cases_succ, SemWire.lift]; rfl
    rw [hprefEq] at hgNz hoNz
    rw [hstInEq] at hgSt0 hoSt0
    have hst1Lift : (fun v => wireFormula inF inNeg g ((stInW v).lift sSt0.pref).wire) =
        (fun v => wireFormula inF inNeg g (stInW v).wire) := rfl
    rw [hst1Lift, hstInEq] at hgSt1 hoSt1
    rw [hbndInEq] at hgBnd hoBnd
    have hmxRawEq : (fun v : Fin (1 + Wraw + Wraw) => wireFormula inF inNeg g (mxRawInW v).wire) =
        wf.mxRawIn := by
      funext idx; dsimp only [mxRawInW, Wraw, wf, mkLrnStageWires]
      by_cases h0 : idx.val = 0
      · simp only [h0, ↓reduceIte]; dsimp only [p0W, SemWire.lift]; rw [wireFormula_padSemWire, hprefEq]; rfl
      · by_cases h1 : idx.val < 1 + max Wst0 Wst1
        · simp only [h0, h1, ↓reduceIte]; dsimp only [SemWire.lift]
          rw [wireFormula_padSemWire]; congr 1; funext r; exact hoSt1 r
        · simp only [h0, h1, ↓reduceIte]; dsimp only [SemWire.lift]
          rw [wireFormula_padSemWire]; congr 1; funext r; exact hoSt0 r
    rw [hmxRawEq] at hgMxRaw hoMxRaw
    have hleEq : (fun v : Fin (Wraw + Wbnd) => wireFormula inF inNeg g (leInW v).wire) = wf.leIn := by
      funext idx; dsimp only [leInW, Wraw, wf, mkLrnStageWires]
      by_cases h1 : idx.val < max Wst0 Wst1
      · simp only [h1, ↓reduceDIte]; exact hoMxRaw _
      · simp only [h1, ↓reduceDIte]; exact hoBnd _
    rw [hleEq] at hgLe hoLe
    have hmxMinEq : (fun v : Fin (1 + Wout + Wout) => wireFormula inF inNeg g (mxMinInW v).wire) =
        wf.mxMinIn := by
      funext idx; dsimp only [mxMinInW, wf, mkLrnStageWires]
      by_cases h0 : idx.val = 0
      · simp only [h0, ↓reduceIte]; exact hoLe ⟨0, Nat.one_pos⟩
      · by_cases h1 : idx.val < 1 + Wout
        · simp only [h0, h1, ↓reduceIte]; dsimp only [SemWire.lift]
          rw [wireFormula_padSemWire]; congr 1; funext r; exact hoMxRaw r
        · simp only [h0, h1, ↓reduceIte]; dsimp only [SemWire.lift]
          rw [wireFormula_padSemWire]; congr 1; funext r; exact hoBnd r
    rw [hmxMinEq] at hgMxMin hoMxMin
    have hmxNzEq : (fun v : Fin (1 + Wout + Wout) => wireFormula inF inNeg g (mxNzInW v).wire) =
        wf.mxNzIn := by
      funext idx; dsimp only [mxNzInW, wf, mkLrnStageWires]
      by_cases h0 : idx.val = 0
      · simp only [h0, ↓reduceDIte]; exact hoNz ⟨0, Nat.one_pos⟩
      · by_cases h1 : idx.val < 1 + Wout
        · simp only [h0, h1, ↓reduceDIte]; exact hoMxMin _
        · simp only [h0, h1, ↓reduceDIte]; rfl
    rw [hmxNzEq] at hgMxNz hoMxNz
    exact ⟨hgNz, hgSt0, hgSt1, hgBnd, hgMxRaw, hgLe, hgMxMin, hgMxNz, hoMxNz⟩

private structure LrnIterState {k w Wbase Wst Wst0 Wst1 Wbnd Wout : Nat}
    (C_base : MultiCircuit (k * w) Wbase) (hBase : C_base.WellFormed)
    (C_st0 : MultiCircuit ((k + 2) * Wst) Wst0)
    (C_st1 : MultiCircuit ((k + 2) * Wst) Wst1)
    (C_bnd : MultiCircuit ((k + 1) * w) Wbnd) (cnt : Nat) where
  builder : CircuitBuilder ((k + 1) * w)
  stLays : Fin cnt → LrnStageLayout
  vals : Fin (cnt + 1) → Fin Wout → SemWire builder
  pref : ∃ suf, builder.gates =
    (mkSub (CircuitBuilder.empty ((k + 1) * w))
      (packVecs (fun i r => argSemWire (k := k + 1) _ i.succ r)) C_base hBase).builder.gates ++ suf
  len_le : builder.gates.length ≤
    (mkSub (CircuitBuilder.empty ((k + 1) * w))
      (packVecs (fun i r => argSemWire (k := k + 1) _ i.succ r)) C_base hBase).builder.gates.length +
    cnt * (2 * w + ((k + 2) * Wst + C_st0.gates.length) + ((k + 2) * Wst + C_st1.gates.length) +
      ((k + 1) * w + C_bnd.gates.length) + 31 * max (max Wst0 Wst1) Wout + 6)
  v0_wire : ∀ r : Fin Wout, (vals 0 r).wire =
    (padSemWire (mkSub (CircuitBuilder.empty ((k + 1) * w))
      (packVecs (fun i r => argSemWire (k := k + 1) _ i.succ r)) C_base hBase).outs r.val).wire
  sem_eq : ∀ (a : Assignment ((k + 1) * w)) (j : Fin (cnt + 1)) (r : Fin Wout),
    let x0 := decodeEnv w a ⟨0, Nat.succ_pos k⟩
    let ys := tailEnv (decodeEnv w a)
    let baseV := decodeBits (fun i : Fin Wbase =>
      C_base.evalAssign (fun idx =>
        (packVecs (fun i r => argSemWire (k := k + 1) (CircuitBuilder.empty ((k + 1) * w)) i.succ r) idx).sem a) i)
    let evalStep {Wres : Nat} (C_s : MultiCircuit ((k + 2) * Wst) Wres) (cur prev : Nat) : Nat :=
      decodeBits (fun i => C_s.evalAssign (lrnStepAssign cur prev ys) i)
    let evalBnd (cur : Nat) : Nat :=
      decodeBits (fun i : Fin Wbnd => C_bnd.evalAssign (lrnBndAssign cur ys) i)
    (vals j r).sem a =
      natBit (evalLRN baseV (evalStep C_st0) (evalStep C_st1) evalBnd (x0 / 2 ^ (w - j.val))) r.val
  hasGates_spec : ∀ {M : Nat} {hyps : List (FregeFormula M)}
    {inF inNeg : Fin ((k + 1) * w) → FregeFormula M} {g : Nat → FregeFormula M},
    HasGates hyps builder.gates inF inNeg g →
    let xF : Fin w → FregeFormula M := argVecF inF ⟨0, Nat.succ_pos k⟩
    let ysF : Fin k → Fin w → FregeFormula M := fun i => argVecF inF i.succ
    let stageF (j : Fin (cnt + 1)) (r : Fin Wout) : FregeFormula M :=
      wireFormula inF inNeg g (vals j r).wire
    ∀ j : Fin cnt,
      LrnStageHasGates C_st0 C_st1 C_bnd hyps (stLays j) xF ysF
        (w - (j.val + 1)) (stageF 0) (stageF j.castSucc) (stageF j.succ) g

private def lrnIter {k w Wbase Wst Wst0 Wst1 Wbnd Wout : Nat}
    (C_base : MultiCircuit (k * w) Wbase) (hBase : C_base.WellFormed)
    (C_st0 : MultiCircuit ((k + 2) * Wst) Wst0) (hSt0 : C_st0.WellFormed)
    (C_st1 : MultiCircuit ((k + 2) * Wst) Wst1) (hSt1 : C_st1.WellFormed)
    (C_bnd : MultiCircuit ((k + 1) * w) Wbnd) (hBnd : C_bnd.WellFormed)
    (hWbase : Wbase ≤ Wout) (hWbnd : Wbnd ≤ Wout) :
    (cnt : Nat) → cnt ≤ w → LrnIterState (Wout := Wout) C_base hBase C_st0 C_st1 C_bnd cnt
  | 0, _ => by
      let b0 := CircuitBuilder.empty ((k + 1) * w)
      let ysW : Fin k → Fin w → SemWire b0 := fun i r => argSemWire (k := k + 1) b0 i.succ r
      let sBase := mkSub b0 (packVecs ysW) C_base hBase
      let v0 : Fin Wout → SemWire sBase.builder := fun r => padSemWire sBase.outs r.val
      refine
        { builder := sBase.builder
          stLays := Fin.elim0
          vals := fun _ => v0
          pref := ⟨[], by dsimp only [sBase, ysW, b0]; rw [List.append_nil]⟩
          len_le := by simp only [Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
          v0_wire := fun _ => rfl
          sem_eq := fun a j r => ?_
          hasGates_spec := fun _ j => j.elim0 }
      have hj0 : j.val = 0 := by omega
      have hdiv : decodeEnv w a ⟨0, Nat.succ_pos k⟩ / 2 ^ (w - j.val) = 0 := by
        rw [hj0, Nat.sub_zero]; exact Nat.div_eq_of_lt (decodeBits_lt _)
      dsimp only
      rw [hdiv, evalLRN]
      dsimp only [v0, padSemWire]
      rw [natBit_decodeBits]
      by_cases hr : r.val < Wbase
      · simp only [hr, ↓reduceDIte]
        exact CSub.sem_eq _ ⟨r.val, hr⟩ a
      · simp only [hr, ↓reduceDIte, SemWire.const]
  | cnt + 1, hcnt => by
      let prev := lrnIter C_base hBase C_st0 hSt0 C_st1 hSt1 C_bnd hBnd hWbase hWbnd cnt (by omega)
      let b0 := CircuitBuilder.empty ((k + 1) * w)
      let ysW : Fin k → Fin w → SemWire b0 := fun i r => argSemWire (k := k + 1) b0 i.succ r
      let sBase := mkSub b0 (packVecs ysW) C_base hBase
      let hpref0 : ∃ suf, prev.builder.gates = b0.gates ++ suf := pref_trans sBase.pref prev.pref
      let st := mkLrnStageBundle C_st0 hSt0 C_st1 hSt1 C_bnd hBnd prev.builder hpref0
        (prev.vals 0) (prev.vals (Fin.last cnt)) (w - (cnt + 1)) hWbnd
      let vals' : Fin (cnt + 2) → Fin Wout → SemWire st.builder :=
        Fin.snoc (α := fun _ => Fin Wout → SemWire st.builder)
          (fun j r => (prev.vals j r).lift st.pref) st.outs
      refine
        { builder := st.builder
          stLays := Fin.snoc prev.stLays st.lay
          vals := vals'
          pref := pref_trans prev.pref st.pref
          len_le := ?_
          v0_wire := fun r => ?_
          sem_eq := fun a j r => ?_
          hasGates_spec := fun {M hyps inF inNeg g} h j => ?_ }
      · have hlen := prev.len_le
        have hstLen := st.len_le
        have hmul := Nat.succ_mul cnt (2 * w + ((k + 2) * Wst + C_st0.gates.length) +
          ((k + 2) * Wst + C_st1.gates.length) + ((k + 1) * w + C_bnd.gates.length) +
          31 * max (max Wst0 Wst1) Wout + 6)
        rw [Nat.succ_eq_add_one] at hmul
        omega
      · have h0 : (0 : Fin (cnt + 2)) = (0 : Fin (cnt + 1)).castSucc := rfl
        rw [h0]; dsimp only [vals']; rw [Fin.snoc_castSucc]; exact prev.v0_wire r
      · refine Fin.lastCases ?_ (fun j0 => ?_) j
        · dsimp only [vals']; rw [Fin.snoc_last, st.sem_eq]
          let x0 := decodeEnv w a ⟨0, Nat.succ_pos k⟩
          let ys := tailEnv (decodeEnv w a)
          let cur := x0 / 2 ^ (w - (cnt + 1))
          let prevIdx := x0 / 2 ^ (w - cnt)
          let baseV := decodeBits (fun i : Fin Wbase =>
            C_base.evalAssign (fun idx => (packVecs ysW idx).sem a) i)
          let evalStep {Wres : Nat} (C_s : MultiCircuit ((k + 2) * Wst) Wres) (c p : Nat) : Nat :=
            decodeBits (fun i => C_s.evalAssign (lrnStepAssign c p ys) i)
          let evalB (c : Nat) : Nat :=
            decodeBits (fun i : Fin Wbnd => C_bnd.evalAssign (lrnBndAssign c ys) i)
          have hcur_div : cur / 2 = prevIdx := by
            dsimp only [cur, prevIdx]
            rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
            have hexp : w - (cnt + 1) + 1 = w - cnt := by omega
            rw [Nat.succ_eq_add_one, hexp]
          have hbase_dec : decodeBits (fun i : Fin Wout => (prev.vals 0 i).sem a) = baseV := by
            apply eq_of_natBit_eq; intro t; rw [natBit_decodeBits]
            by_cases ht : t < Wout
            · simp only [ht, ↓reduceDIte]
              have h0 := prev.sem_eq a 0 ⟨t, ht⟩
              have hdiv0 : decodeEnv w a ⟨0, Nat.succ_pos k⟩ / 2 ^ (w - (0 : Fin (cnt + 1)).val) = 0 := by
                simp only [Fin.val_zero, Nat.sub_zero]; exact Nat.div_eq_of_lt (decodeBits_lt _)
              dsimp only at h0
              rw [hdiv0, evalLRN] at h0
              exact h0
            · simp only [ht, ↓reduceDIte]
              have hlt_b : baseV < 2 ^ Wout :=
                Nat.lt_of_lt_of_le (decodeBits_lt _) (Nat.pow_le_pow_right (by omega) hWbase)
              have hdiv0 : baseV / 2 ^ t = 0 :=
                Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt_b (Nat.pow_le_pow_right (by omega) (by omega)))
              symm; simp [natBit, hdiv0]
          have hprev_dec : decodeBits (fun i : Fin Wout => (prev.vals (Fin.last cnt) i).sem a) =
              evalLRN baseV (evalStep C_st0) (evalStep C_st1) evalB prevIdx := by
            apply eq_of_natBit_eq; intro t; rw [natBit_decodeBits]
            by_cases ht : t < Wout
            · simp only [ht, ↓reduceDIte]
              simpa only [Fin.val_last] using prev.sem_eq a (Fin.last cnt) ⟨t, ht⟩
            · simp only [ht, ↓reduceDIte]
              have hlt_prev : evalLRN baseV (evalStep C_st0) (evalStep C_st1) evalB prevIdx < 2 ^ Wout := by
                cases prevIdx with
                | zero =>
                    rw [evalLRN]
                    exact Nat.lt_of_lt_of_le (decodeBits_lt _) (Nat.pow_le_pow_right (by omega) hWbase)
                | succ m =>
                    rw [evalLRN]
                    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
                      (Nat.lt_of_lt_of_le (decodeBits_lt _) (Nat.pow_le_pow_right (by omega) hWbnd))
              have hdiv0 : evalLRN baseV (evalStep C_st0) (evalStep C_st1) evalB prevIdx / 2 ^ t = 0 :=
                Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt_prev (Nat.pow_le_pow_right (by omega) (by omega)))
              symm; simp [natBit, hdiv0]
          rw [hbase_dec, hprev_dec]
          have hfl : (Fin.last (cnt + 1) : Fin (cnt + 2)).val = cnt + 1 := Fin.val_last (cnt + 1)
          dsimp only
          rw [hfl, show decodeEnv w a ⟨0, Nat.succ_pos k⟩ / 2 ^ (w - (cnt + 1)) = cur from rfl]
          cases hcur : cur with
          | zero => simp only [↓reduceIte, evalLRN]; rfl
          | succ m =>
              have hm_div : (m + 1) / 2 = prevIdx := by rw [← hcur]; exact hcur_div
              simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [evalLRN, hm_div]
        · dsimp only [vals']; rw [Fin.snoc_castSucc]; simp only [SemWire.lift, Fin.val_castSucc]
          exact prev.sem_eq a j0 r
      · refine Fin.lastCases ?_ (fun j0 => ?_) j
        · have hCore := st.hasGates_spec h
          have h0' : (fun r => wireFormula inF inNeg g (prev.vals 0 r).wire) =
              (fun r => wireFormula inF inNeg g (vals' 0 r).wire) := by
            funext r; have h0 : (0 : Fin (cnt + 2)) = (0 : Fin (cnt + 1)).castSucc := rfl
            rw [h0]; dsimp only [vals']; rw [Fin.snoc_castSucc]; rfl
          have hP' : (fun r => wireFormula inF inNeg g (prev.vals (Fin.last cnt) r).wire) =
              (fun r => wireFormula inF inNeg g (vals' (Fin.last cnt).castSucc r).wire) := by
            funext r; dsimp only [vals']; rw [Fin.snoc_castSucc]; rfl
          have hC' : (fun r => wireFormula inF inNeg g (st.outs r).wire) =
              (fun r => wireFormula inF inNeg g (vals' (Fin.last (cnt + 1)) r).wire) := by
            funext r; dsimp only [vals']; rw [Fin.snoc_last]
          have hjEq : w - ((Fin.last cnt : Fin (cnt + 1)).val + 1) = w - (cnt + 1) := rfl
          dsimp only; rw [Fin.snoc_last, hjEq]
          exact lrnStageHasGates_congr C_st0 C_st1 C_bnd h0' hP' hC' hCore
        · have hprev := prev.hasGates_spec (h.ofPrefix st.pref) j0
          have h0' : (fun r => wireFormula inF inNeg g (prev.vals 0 r).wire) =
              (fun r => wireFormula inF inNeg g (vals' 0 r).wire) := by
            funext r; have h0 : (0 : Fin (cnt + 2)) = (0 : Fin (cnt + 1)).castSucc := rfl
            rw [h0]; dsimp only [vals']; rw [Fin.snoc_castSucc]; rfl
          have hP' : (fun r => wireFormula inF inNeg g (prev.vals j0.castSucc r).wire) =
              (fun r => wireFormula inF inNeg g (vals' j0.castSucc.castSucc r).wire) := by
            funext r; dsimp only [vals']; rw [Fin.snoc_castSucc]; rfl
          have hS' : (fun r => wireFormula inF inNeg g (prev.vals j0.succ r).wire) =
              (fun r => wireFormula inF inNeg g (vals' j0.castSucc.succ r).wire) := by
            funext r; have hsc : j0.castSucc.succ = j0.succ.castSucc := (Fin.castSucc_succ j0).symm
            rw [hsc]; dsimp only [vals']; rw [Fin.snoc_castSucc]; rfl
          have hjEq : w - (j0.castSucc.val + 1) = w - (j0.val + 1) := rfl
          dsimp only; rw [Fin.snoc_castSucc, hjEq]
          exact lrnStageHasGates_congr C_st0 C_st1 C_bnd h0' hP' hS' hprev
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
  let b0 := CircuitBuilder.empty ((k + 1) * w)
  let ysW : Fin k → Fin w → SemWire b0 := fun i r => argSemWire (k := k + 1) b0 i.succ r
  let sBase := mkSub b0 (packVecs ysW) C_base hBase
  let res := lrnIter (Wout := Wout) C_base hBase C_st0 hSt0 C_st1 hSt1 C_bnd hBnd hWbase hWbnd w (Nat.le_refl w)
  let mc := toMultiCircuit res.builder (res.vals (Fin.last w))
  let lay : LrnLayout k w Wout :=
    { offBase := b0.gates.length
      stages := res.stLays
      stageValWires := fun j r => (res.vals j r).wire }
  ⟨mc, lay, (toMultiCircuit_spec res.builder (res.vals (Fin.last w))).1, by
    have hlenF := res.len_le
    have hv0F := res.v0_wire
    have hevF := res.sem_eq
    have hs := toMultiCircuit_spec res.builder (res.vals (Fin.last w))
    refine ⟨?_, fun a r => ?_, fun {M hyps inF inNeg g} h => ?_⟩
    · have hbLen := sBase.len_eq; have hb0 : b0.gates.length = 0 := rfl
      rw [hs.2.1]
      have hlen' : res.builder.gates.length ≤ sBase.builder.gates.length +
          w * (2 * w + ((k + 2) * Wst + C_st0.gates.length) +
            ((k + 2) * Wst + C_st1.gates.length) + ((k + 1) * w + C_bnd.gates.length) +
            31 * max (max Wst0 Wst1) Wout + 6) := hlenF
      rw [hbLen, hb0, Nat.zero_add] at hlen'; exact hlen'
    · rw [hs.2.2 a r]
      have h := hevF a (Fin.last w) r
      simp only [Fin.val_last, Nat.sub_self, Nat.pow_zero, Nat.div_one] at h
      rw [h]
      congr 2; congr 1; funext i; congr 1; funext idx
      dsimp only [packVecs, lrnBaseAssign]
      by_cases hw : w = 0
      · exact False.elim (by subst hw; exact Nat.not_lt_zero _ idx.isLt)
      · simp only [hw, ↓reduceDIte, ysW, argSemWire, SemWire.lit, Fin.val_succ, beq_true]
    · have hBaseG : HasGates hyps sBase.builder.gates inF inNeg g := h.ofPrefix res.pref
      have ⟨hgBase, hoBase⟩ := hBaseG.ofMkSub hBase
      have hbaseIn : (fun v : Fin (k * w) => wireFormula inF inNeg g (packVecs ysW v).wire) =
          packVecsF (fun i => argVecF inF i.succ) := by
        rw [wireFormula_packVecs]; rfl
      rw [hbaseIn] at hgBase hoBase
      refine ⟨hgBase, fun r => ?_, fun r => ?_, res.hasGates_spec h⟩
      · dsimp only [lay]; rw [hv0F r, wireFormula_padSemWire]; congr 1; funext i; exact hoBase i
      · dsimp only [lay, mc]; rw [toMultiCircuit_get_output]⟩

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
      let cf := condFuncCircuit w
      let mc := castMultiOut (PolyBound.eval_id w).symm cf.1
      ⟨mc, (castMultiOut_spec (PolyBound.eval_id w).symm cf.1).2.1.mpr cf.2.1.1⟩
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
      let subH := fun j => pv1FuncCore (hsF j) w
      let subG := pv1FuncCore g wMid
      let cc := compFuncCircuit (fun j => (subH j).1) (fun j => (subH j).2) subG.1 subG.2
        (fun j => le_eval_maxPolyFin (fun r => lenPoly (hsF r)) j w)
        (PolyBound.le_eval_comp (lenPoly g) (maxPolyFin (fun r => lenPoly (hsF r))) w)
      ⟨cc.1, cc.2.2.1⟩
  | _, .lrn base step0 step1 bound, w =>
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
        (PolyBound.le_eval_max_right (lenPoly base) (lenPoly bound) w)
        hWstW hWstOut
      ⟨lc.1, lc.2.2.1⟩
  | _, .oracleF hb, _ => by cases hb
  | _, .oracleG hb, _ => by cases hb

/-- Compiled `MultiCircuit (k * w) ((lenPoly f).eval w)` for any pure `PV₁` function `f`. -/
def pv1FuncCircuit {k : Nat} (f : PV1Func false k) (w : Nat) :
    MultiCircuit (k * w) ((lenPoly f).eval w) :=
  (pv1FuncCore f w).1

/-- Well-formedness, polynomial gate-count bound, and exact binary-digit semantics of
`pv1FuncCircuit f w`. -/
theorem pv1FuncCircuit_spec : ∀ {k : Nat} (f : PV1Func false k) (w : Nat),
    (pv1FuncCircuit f w).WellFormed ∧
    (pv1FuncCircuit f w).gates.length ≤ (pv1FuncSizePoly f).eval w ∧
    ∀ (a : Assignment (k * w)) (j : Fin ((lenPoly f).eval w)),
      (pv1FuncCircuit f w).evalAssign a j = natBit (evalPV1Pure f (decodeEnv w a)) j.val
  | k, .zero _, w => by
      dsimp only [pv1FuncCircuit, pv1FuncCore]
      let b0 := CircuitBuilder.empty (k * w)
      let mc0 := toMultiCircuit (K := 1) b0 (fun _ => SemWire.const b0 false)
      let hs0 := toMultiCircuit_spec (K := 1) b0 (fun _ => SemWire.const b0 false)
      let hsc := castMultiOut_spec (PolyBound.eval_const 0 w).symm mc0
      refine ⟨hsc.2.1.mpr hs0.1, by rw [hsc.1, hs0.2.1]; exact Nat.zero_le _, fun a j => ?_⟩
      dsimp only [lenPoly] at j ⊢
      rw [hsc.2.2 a j, hs0.2.2 a _]; simp [evalPV1Pure, evalPV1, natBit, SemWire.const]
  | k, .proj i, w => by
      dsimp only [pv1FuncCircuit, pv1FuncCore]
      let b0 := CircuitBuilder.empty (k * w)
      let outs : Fin (w + 1) → SemWire b0 := fun j => padSemWire (argSemWire b0 i) j.val
      let mc0 := toMultiCircuit b0 outs
      let hs0 := toMultiCircuit_spec b0 outs
      let hsc := castMultiOut_spec (PolyBound.eval_id w).symm mc0
      refine ⟨hsc.2.1.mpr hs0.1, by rw [hsc.1, hs0.2.1]; exact Nat.zero_le _, fun a j => ?_⟩
      dsimp only [lenPoly] at j ⊢
      rw [hsc.2.2 a j, hs0.2.2 a _]; dsimp only [outs, Fin.val_cast]
      rw [padSemWire_sem]; dsimp only [padBool, evalPV1Pure, evalPV1]
      by_cases hj : j.val < w
      · simp only [hj, ↓reduceDIte, argSemWire_sem]
      · simp only [hj, ↓reduceDIte]
        symm
        have h := natBit_decodeBits (fun r : Fin w => a ⟨i.val * w + r.val, by
          have hi : i.val + 1 ≤ k := i.isLt
          have hmul : i.val * w + w ≤ k * w := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hi
          omega⟩) j.val
        simpa only [decodeEnv, hj, ↓reduceDIte] using h
  | _, .s0, w => by
      dsimp only [pv1FuncCircuit, pv1FuncCore]
      let b0 := CircuitBuilder.empty (1 * w)
      let outs : Fin (w + 1) → SemWire b0 := fun j =>
        match j.val with
        | 0 => SemWire.const b0 false
        | r + 1 => padSemWire (argSemWire (k := 1) b0 ⟨0, Nat.one_pos⟩) r
      let mc0 := toMultiCircuit b0 outs
      let hs0 := toMultiCircuit_spec b0 outs
      let hsc := castMultiOut_spec (PolyBound.eval_id w).symm mc0
      refine ⟨hsc.2.1.mpr hs0.1, by rw [hsc.1, hs0.2.1]; exact Nat.zero_le _, fun a j => ?_⟩
      dsimp only [lenPoly] at j ⊢
      rw [hsc.2.2 a j, hs0.2.2 a _]; dsimp only [outs, Fin.val_cast, evalPV1Pure, evalPV1]
      rw [natBit_two_mul]
      have hjlt : j.val < w + 1 := PolyBound.eval_id w ▸ j.isLt
      cases hj : j.val with
      | zero => rfl
      | succ r =>
          rw [padSemWire_sem]; dsimp only [padBool]
          have hr : r < w := by omega
          simp only [hr, ↓reduceDIte, argSemWire_sem]; rfl
  | _, .s1, w => by
      dsimp only [pv1FuncCircuit, pv1FuncCore]
      let b0 := CircuitBuilder.empty (1 * w)
      let outs : Fin (w + 1) → SemWire b0 := fun j =>
        match j.val with
        | 0 => SemWire.const b0 true
        | r + 1 => padSemWire (argSemWire (k := 1) b0 ⟨0, Nat.one_pos⟩) r
      let mc0 := toMultiCircuit b0 outs
      let hs0 := toMultiCircuit_spec b0 outs
      let hsc := castMultiOut_spec (PolyBound.eval_id w).symm mc0
      refine ⟨hsc.2.1.mpr hs0.1, by rw [hsc.1, hs0.2.1]; exact Nat.zero_le _, fun a j => ?_⟩
      dsimp only [lenPoly] at j ⊢
      rw [hsc.2.2 a j, hs0.2.2 a _]; dsimp only [outs, Fin.val_cast, evalPV1Pure, evalPV1]
      rw [natBit_two_mul_succ]
      have hjlt : j.val < w + 1 := PolyBound.eval_id w ▸ j.isLt
      cases hj : j.val with
      | zero => rfl
      | succ r =>
          rw [padSemWire_sem]; dsimp only [padBool]
          have hr : r < w := by omega
          simp only [hr, ↓reduceDIte, argSemWire_sem]; rfl
  | _, .half, w => by
      dsimp only [pv1FuncCircuit, pv1FuncCore]
      let b0 := CircuitBuilder.empty (1 * w)
      let outs : Fin (w + 1) → SemWire b0 := fun j =>
        padSemWire (argSemWire (k := 1) b0 ⟨0, Nat.one_pos⟩) (j.val + 1)
      let mc0 := toMultiCircuit b0 outs
      let hs0 := toMultiCircuit_spec b0 outs
      let hsc := castMultiOut_spec (PolyBound.eval_id w).symm mc0
      refine ⟨hsc.2.1.mpr hs0.1, by rw [hsc.1, hs0.2.1]; exact Nat.zero_le _, fun a j => ?_⟩
      dsimp only [lenPoly] at j ⊢
      rw [hsc.2.2 a j, hs0.2.2 a _]; dsimp only [outs, Fin.val_cast, evalPV1Pure, evalPV1]
      rw [natBit_div_two, padSemWire_sem]; dsimp only [padBool]
      by_cases hj : j.val + 1 < w
      · simp only [hj, ↓reduceDIte, argSemWire_sem]; rfl
      · simp only [hj, ↓reduceDIte]
        symm
        have h := natBit_decodeBits (fun r : Fin w => a ⟨0 * w + r.val, by omega⟩) (j.val + 1)
        simpa only [decodeEnv, Fin.val_zero, hj, ↓reduceDIte] using h
  | _, .smash, w => by
      dsimp only [pv1FuncCircuit, pv1FuncCore]
      let sm := smashCircuit w
      let hs := castMultiOut_spec (Nat.one_mul ((w + 1) ^ 2)).symm sm.1
      refine ⟨hs.2.1.mpr sm.2.1.1, by rw [hs.1]; exact sm.2.1.2.1, fun a j => ?_⟩
      dsimp only [lenPoly, PolyBound.eval] at j ⊢
      rw [hs.2.2 a j, sm.2.1.2.2]; rfl
  | _, .cond, w => by
      dsimp only [pv1FuncCircuit, pv1FuncCore]
      let cf := condFuncCircuit w
      let hsc := castMultiOut_spec (PolyBound.eval_id w).symm cf.1
      refine ⟨hsc.2.1.mpr cf.2.1.1, by
        rw [hsc.1]; simpa [pv1FuncSizePoly, PolyBound.eval] using cf.2.1.2.1, fun a j => ?_⟩
      dsimp only [lenPoly] at j ⊢; rw [hsc.2.2 a j, cf.2.1.2.2 a _]; rfl
  | _, .eqB, w => by
      dsimp only [pv1FuncCircuit, pv1FuncCore]
      let ef := eqBFuncCircuit w
      let hsc := castMultiOut_spec (PolyBound.eval_const 1 w).symm ef.1
      refine ⟨hsc.2.1.mpr ef.2.1.1, by
        rw [hsc.1]; simpa [pv1FuncSizePoly, PolyBound.eval] using ef.2.1.2.1, fun a j => ?_⟩
      dsimp only [lenPoly] at j ⊢; rw [hsc.2.2 a j, ef.2.1.2.2 a _]; rfl
  | _, .leB, w => by
      dsimp only [pv1FuncCircuit, pv1FuncCore]
      let lf := leBFuncCircuit w
      let hsc := castMultiOut_spec (PolyBound.eval_const 1 w).symm lf.1
      refine ⟨hsc.2.1.mpr lf.2.1.1, by
        rw [hsc.1]; simpa [pv1FuncSizePoly, PolyBound.eval] using lf.2.1.2.1, fun a j => ?_⟩
      dsimp only [lenPoly] at j ⊢; rw [hsc.2.2 a j, lf.2.1.2.2 a _]; rfl
  | k, .comp (m := m) g hsF, w => by
      dsimp only [pv1FuncCircuit, pv1FuncCore]
      let wMid := (maxPolyFin (fun j => lenPoly (hsF j))).eval w
      let subH := fun j => pv1FuncCore (hsF j) w
      let subG := pv1FuncCore g wMid
      have ihH := fun j => pv1FuncCircuit_spec (hsF j) w
      have ihG := pv1FuncCircuit_spec g wMid
      dsimp only [pv1FuncCircuit] at ihH ihG
      let cc := compFuncCircuit (fun j => (subH j).1) (fun j => (subH j).2) subG.1 subG.2
        (fun j => le_eval_maxPolyFin (fun r => lenPoly (hsF r)) j w)
        (PolyBound.le_eval_comp (lenPoly g) (maxPolyFin (fun r => lenPoly (hsF r))) w)
      refine ⟨cc.2.2.1, ?_, fun a i => ?_⟩
      · have hlen := cc.2.2.2.1
        have h1 : sumFinNat (fun j => k * w + (subH j).1.gates.length) ≤
            (sumPolyFin (fun j => ((PolyBound.const k).mul PolyBound.id).add (pv1FuncSizePoly (hsF j)))).eval w := by
          apply sumFinNat_le_sumPolyFin
          intro j
          have hkw : k * w ≤ ((PolyBound.const k).mul PolyBound.id).eval w := by
            rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id]
            exact Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ w)
          exact Nat.le_trans (Nat.add_le_add hkw (ihH j).2.1) (PolyBound.le_eval_add _ _ w)
        have h2 : m * wMid ≤ ((PolyBound.const m).mul (maxPolyFin (fun j => lenPoly (hsF j)))).eval w := by
          rw [PolyBound.eval_mul, PolyBound.eval_const]
          exact Nat.mul_le_mul_right wMid (Nat.le_succ m)
        have h3 : subG.1.gates.length ≤
            ((pv1FuncSizePoly g).comp (maxPolyFin (fun j => lenPoly (hsF j)))).eval w :=
          Nat.le_trans ihG.2.1 (PolyBound.le_eval_comp _ _ w)
        have h23 := Nat.le_trans (Nat.add_le_add h2 h3) (PolyBound.le_eval_add _ _ w)
        exact Nat.le_trans hlen (Nat.le_trans (Nat.add_assoc _ _ _ ▸ Nat.add_le_add h1 h23)
          (PolyBound.le_eval_add _ _ w))
      · dsimp only [lenPoly] at i ⊢
        rw [cc.2.2.2.2.1 a i]
        have hArg : ∀ j : Fin m,
            decodeEnv wMid (fun idx =>
              padBool (fun r => (subH ⟨idx.val / wMid, Nat.div_lt_of_lt_mul
                (Nat.mul_comm m wMid ▸ idx.isLt)⟩).1.evalAssign a r) (idx.val % wMid)) j =
              evalPV1Pure (hsF j) (decodeEnv w a) := by
          intro j
          apply eq_of_natBit_eq; intro t
          dsimp only [decodeEnv]
          rw [natBit_decodeBits]
          by_cases ht : t < wMid
          · have hw : wMid ≠ 0 := by omega
            have hdiv : (j.val * wMid + t) / wMid = j.val := by
              rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hw), Nat.div_eq_of_lt ht, Nat.add_zero]
            have hmod : (j.val * wMid + t) % wMid = t := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
            simp only [ht, ↓reduceDIte, hmod, padBool]
            have hjEq : (⟨(j.val * wMid + t) / wMid, Nat.div_lt_of_lt_mul
                (Nat.mul_comm m wMid ▸ (show j.val * wMid + t < m * wMid by
                  have hj1 : j.val + 1 ≤ m := j.isLt
                  have hmul : j.val * wMid + wMid ≤ m * wMid := by
                    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right wMid hj1
                  omega))⟩ : Fin m) = j := Fin.ext hdiv
            rw [hjEq]
            by_cases htH : t < (lenPoly (hsF j)).eval w
            · have hsub := (ihH j).2.2 a ⟨t, htH⟩
              simp only [htH, ↓reduceDIte]
              exact hsub
            · simp only [htH, ↓reduceDIte]; symm
              have hbl : bitLen (evalPV1Pure (hsF j) (decodeEnv w a)) ≤ (lenPoly (hsF j)).eval w :=
                Nat.le_trans (pv1_poly_bitLen (hsF j) (decodeEnv w a))
                  ((lenPoly (hsF j)).eval_mono (maxBitLen_decodeEnv_le w a))
              have hlt : evalPV1Pure (hsF j) (decodeEnv w a) < 2 ^ t :=
                Nat.lt_of_lt_of_le (bitLen_le_iff_lt_two_pow.mp hbl)
                  (Nat.pow_le_pow_right (by omega) (by omega))
              simp [natBit, Nat.div_eq_of_lt hlt]
          · simp only [ht, ↓reduceDIte]; symm
            have hbl : bitLen (evalPV1Pure (hsF j) (decodeEnv w a)) ≤ wMid :=
              Nat.le_trans (Nat.le_trans (pv1_poly_bitLen (hsF j) (decodeEnv w a))
                ((lenPoly (hsF j)).eval_mono (maxBitLen_decodeEnv_le w a)))
                (le_eval_maxPolyFin (fun r => lenPoly (hsF r)) j w)
            have hlt : evalPV1Pure (hsF j) (decodeEnv w a) < 2 ^ t :=
              Nat.lt_of_lt_of_le (bitLen_le_iff_lt_two_pow.mp hbl)
                (Nat.pow_le_pow_right (by omega) (by omega))
            simp [natBit, Nat.div_eq_of_lt hlt]
        have hwPos : wMid ≠ 0 := Nat.ne_of_gt (PolyBound.eval_pos (maxPolyFin (fun r => lenPoly (hsF r))) w)
        by_cases hi : i.val < (lenPoly g).eval wMid
        · simp only [hi, ↓reduceDIte, hwPos]
          let argA : Assignment (m * wMid) := fun idx =>
            padBool (fun r => (subH ⟨idx.val / wMid, Nat.div_lt_of_lt_mul
              (Nat.mul_comm m wMid ▸ idx.isLt)⟩).1.evalAssign a r) (idx.val % wMid)
          have hArgA : decodeEnv wMid argA = fun j => evalPV1Pure (hsF j) (decodeEnv w a) := funext hArg
          have hg := ihG.2.2 argA ⟨i.val, hi⟩
          rw [hArgA] at hg
          exact hg
        · simp only [hi, ↓reduceDIte]; symm
          have hbl : bitLen (evalPV1Pure (.comp g hsF) (decodeEnv w a)) ≤ (lenPoly g).eval wMid := by
            change bitLen (evalPV1Pure g (fun j => evalPV1Pure (hsF j) (decodeEnv w a))) ≤ _
            have hmax : maxBitLen (fun j => evalPV1Pure (hsF j) (decodeEnv w a)) ≤ wMid :=
              maxBitLen_le (fun j => Nat.le_trans (Nat.le_trans (pv1_poly_bitLen (hsF j) (decodeEnv w a))
                ((lenPoly (hsF j)).eval_mono (maxBitLen_decodeEnv_le w a)))
                (le_eval_maxPolyFin (fun r => lenPoly (hsF r)) j w))
            exact Nat.le_trans (pv1_poly_bitLen g _) ((lenPoly g).eval_mono hmax)
          have hlt : evalPV1Pure (.comp g hsF) (decodeEnv w a) < 2 ^ i.val :=
            Nat.lt_of_lt_of_le (bitLen_le_iff_lt_two_pow.mp hbl)
              (Nat.pow_le_pow_right (by omega) (by omega))
          simp [natBit, Nat.div_eq_of_lt hlt]
  | _, .lrn (k := k) base step0 step1 bound, w => by
      dsimp only [pv1FuncCircuit, pv1FuncCore]
      let wOutP := (lenPoly base).max (lenPoly bound)
      let wStP := PolyBound.id.max wOutP
      let Wout := wOutP.eval w
      let Wst := wStP.eval w
      let cBase := pv1FuncCore base w
      let cSt0 := pv1FuncCore step0 Wst
      let cSt1 := pv1FuncCore step1 Wst
      let cBnd := pv1FuncCore bound w
      have ihBase := pv1FuncCircuit_spec base w
      have ihSt0 := pv1FuncCircuit_spec step0 Wst
      have ihSt1 := pv1FuncCircuit_spec step1 Wst
      have ihBnd := pv1FuncCircuit_spec bound w
      dsimp only [pv1FuncCircuit] at ihBase ihSt0 ihSt1 ihBnd
      have hWstW : w ≤ Wst := Nat.le_trans (Nat.le_succ w)
        (by simpa only [PolyBound.eval_id] using PolyBound.le_eval_max_left PolyBound.id wOutP w)
      have hWstOut : Wout ≤ Wst := PolyBound.le_eval_max_right PolyBound.id wOutP w
      let lc := lrnFuncCircuit cBase.1 cBase.2 cSt0.1 cSt0.2 cSt1.1 cSt1.2 cBnd.1 cBnd.2
        (PolyBound.le_eval_max_left (lenPoly base) (lenPoly bound) w)
        (PolyBound.le_eval_max_right (lenPoly base) (lenPoly bound) w)
        hWstW hWstOut
      refine ⟨lc.2.2.1, ?_, fun a r => ?_⟩
      · have hlen := lc.2.2.2.1
        let wRawP := ((lenPoly step0).comp wStP).max ((lenPoly step1).comp wStP)
        have hBaseB : k * w + cBase.1.gates.length ≤
            (((PolyBound.const k).mul PolyBound.id).add (pv1FuncSizePoly base)).eval w := by
          have hkw : k * w ≤ ((PolyBound.const k).mul PolyBound.id).eval w := by
            rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id]
            exact Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ w)
          exact Nat.le_trans (Nat.add_le_add hkw ihBase.2.1) (PolyBound.le_eval_add _ _ w)
        have hNzB : 2 * w ≤ (⟨4, 1, by omega⟩ : PolyBound).eval w := by
          dsimp only [PolyBound.eval]; rw [Nat.pow_one]; omega
        have hSt0B : (k + 2) * Wst + cSt0.1.gates.length ≤
            (((PolyBound.const (k + 2)).mul wStP).add ((pv1FuncSizePoly step0).comp wStP)).eval w := by
          have h1 : (k + 2) * Wst ≤ ((PolyBound.const (k + 2)).mul wStP).eval w := by
            rw [PolyBound.eval_mul, PolyBound.eval_const]
            exact Nat.mul_le_mul_right Wst (Nat.le_succ (k + 2))
          have h2 : cSt0.1.gates.length ≤ ((pv1FuncSizePoly step0).comp wStP).eval w :=
            Nat.le_trans ihSt0.2.1 (PolyBound.le_eval_comp _ _ w)
          exact Nat.le_trans (Nat.add_le_add h1 h2) (PolyBound.le_eval_add _ _ w)
        have hSt1B : (k + 2) * Wst + cSt1.1.gates.length ≤
            (((PolyBound.const (k + 2)).mul wStP).add ((pv1FuncSizePoly step1).comp wStP)).eval w := by
          have h1 : (k + 2) * Wst ≤ ((PolyBound.const (k + 2)).mul wStP).eval w := by
            rw [PolyBound.eval_mul, PolyBound.eval_const]
            exact Nat.mul_le_mul_right Wst (Nat.le_succ (k + 2))
          have h2 : cSt1.1.gates.length ≤ ((pv1FuncSizePoly step1).comp wStP).eval w :=
            Nat.le_trans ihSt1.2.1 (PolyBound.le_eval_comp _ _ w)
          exact Nat.le_trans (Nat.add_le_add h1 h2) (PolyBound.le_eval_add _ _ w)
        have hBndB : (k + 1) * w + cBnd.1.gates.length ≤
            (((PolyBound.const (k + 1)).mul PolyBound.id).add ((pv1FuncSizePoly bound).comp PolyBound.id)).eval w := by
          have h1 : (k + 1) * w ≤ ((PolyBound.const (k + 1)).mul PolyBound.id).eval w := by
            rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id]
            exact Nat.mul_le_mul (Nat.le_succ (k + 1)) (Nat.le_succ w)
          have h2 : cBnd.1.gates.length ≤ ((pv1FuncSizePoly bound).comp PolyBound.id).eval w :=
            Nat.le_trans ihBnd.2.1 (Nat.le_trans ((pv1FuncSizePoly bound).eval_mono (Nat.le_succ w))
              (by simpa only [PolyBound.eval_id] using PolyBound.le_eval_comp (pv1FuncSizePoly bound) PolyBound.id w))
          exact Nat.le_trans (Nat.add_le_add h1 h2) (PolyBound.le_eval_add _ _ w)
        have hRawLe : max ((lenPoly step0).eval Wst) ((lenPoly step1).eval Wst) ≤ wRawP.eval w := by
          exact Nat.max_le.mpr
            ⟨Nat.le_trans (PolyBound.le_eval_comp _ _ w) (PolyBound.le_eval_max_left _ _ w),
             Nat.le_trans (PolyBound.le_eval_comp _ _ w) (PolyBound.le_eval_max_right _ _ w)⟩
        have hAuxB : 31 * max (max ((lenPoly step0).eval Wst) ((lenPoly step1).eval Wst)) Wout + 6 ≤
            ((PolyBound.const 38).mul (wRawP.max wOutP)).eval w := by
          rw [PolyBound.eval_mul, PolyBound.eval_const]
          have hM : max (max ((lenPoly step0).eval Wst) ((lenPoly step1).eval Wst)) Wout ≤
              (wRawP.max wOutP).eval w :=
            Nat.max_le.mpr
              ⟨Nat.le_trans hRawLe (PolyBound.le_eval_max_left _ _ w),
               PolyBound.le_eval_max_right _ _ w⟩
          have hpos : 1 ≤ (wRawP.max wOutP).eval w := PolyBound.eval_pos _ _
          have hmul : 31 * max (max ((lenPoly step0).eval Wst) ((lenPoly step1).eval Wst)) Wout ≤
              31 * (wRawP.max wOutP).eval w := Nat.mul_le_mul_left 31 hM
          omega
        let pNz : PolyBound := ⟨4, 1, by omega⟩
        let pSt0 := ((PolyBound.const (k + 2)).mul wStP).add ((pv1FuncSizePoly step0).comp wStP)
        let pSt1 := ((PolyBound.const (k + 2)).mul wStP).add ((pv1FuncSizePoly step1).comp wStP)
        let pBnd := ((PolyBound.const (k + 1)).mul PolyBound.id).add ((pv1FuncSizePoly bound).comp PolyBound.id)
        let pAux := (PolyBound.const 38).mul (wRawP.max wOutP)
        let pStage := (((pNz.add pSt0).add pSt1).add pBnd).add pAux
        have hStageB : 2 * w + ((k + 2) * Wst + cSt0.1.gates.length) +
            ((k + 2) * Wst + cSt1.1.gates.length) + ((k + 1) * w + cBnd.1.gates.length) +
            31 * max (max ((lenPoly step0).eval Wst) ((lenPoly step1).eval Wst)) Wout + 6 ≤
            pStage.eval w := by
          have ha1 := Nat.le_trans (Nat.add_le_add hNzB hSt0B) (PolyBound.le_eval_add pNz pSt0 w)
          have ha2 := Nat.le_trans (Nat.add_le_add ha1 hSt1B) (PolyBound.le_eval_add _ pSt1 w)
          have ha3 := Nat.le_trans (Nat.add_le_add ha2 hBndB) (PolyBound.le_eval_add _ pBnd w)
          have ha4 := Nat.le_trans (Nat.add_le_add ha3 hAuxB) (PolyBound.le_eval_add _ pAux w)
          omega
        have hMulB : w * (2 * w + ((k + 2) * Wst + cSt0.1.gates.length) +
            ((k + 2) * Wst + cSt1.1.gates.length) + ((k + 1) * w + cBnd.1.gates.length) +
            31 * max (max ((lenPoly step0).eval Wst) ((lenPoly step1).eval Wst)) Wout + 6) ≤
            (PolyBound.id.mul pStage).eval w := by
          rw [PolyBound.eval_mul, PolyBound.eval_id]
          exact Nat.mul_le_mul (Nat.le_succ w) hStageB
        exact Nat.le_trans hlen (Nat.le_trans (Nat.add_le_add hBaseB hMulB)
          (PolyBound.le_eval_add _ _ w))
      · dsimp only [lenPoly] at r ⊢
        have hlc := lc.2.2.2.2.1 a r
        rw [hlc]
        let ys := tailEnv (decodeEnv w a)
        have hBaseEq : decodeBits (fun i : Fin ((lenPoly base).eval w) =>
            cBase.1.evalAssign (lrnBaseAssign a) i) = evalPV1Pure base ys := by
          have hEnv : decodeEnv w (lrnBaseAssign a) = ys := by
            funext i; dsimp only [ys, tailEnv, decodeEnv, lrnBaseAssign]; congr 1; funext j
            have hw : w ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)
            simp only [hw, ↓reduceDIte]
            have hdiv : (i.val * w + j.val) / w = i.val := by
              rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hw), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
            have hmod : (i.val * w + j.val) % w = j.val := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
            congr 1; exact Fin.ext (by simp [hdiv, hmod])
          apply eq_of_natBit_eq; intro t; rw [natBit_decodeBits]
          by_cases ht : t < (lenPoly base).eval w
          · have hb := ihBase.2.2 (lrnBaseAssign a) ⟨t, ht⟩
            rw [hEnv] at hb
            simp only [ht, ↓reduceDIte]
            exact hb
          · simp only [ht, ↓reduceDIte]; symm
            have hbl : bitLen (evalPV1Pure base ys) ≤ (lenPoly base).eval w :=
              Nat.le_trans (pv1_poly_bitLen base ys)
                ((lenPoly base).eval_mono (maxBitLen_le fun i => bitLen_decodeBits_le _))
            have hlt : evalPV1Pure base ys < 2 ^ t :=
              Nat.lt_of_lt_of_le (bitLen_le_iff_lt_two_pow.mp hbl)
                (Nat.pow_le_pow_right (by omega) (by omega))
            simp [natBit, Nat.div_eq_of_lt hlt]
        have hBndEq : ∀ cur : Nat, cur < 2 ^ w →
            decodeBits (fun i : Fin ((lenPoly bound).eval w) =>
              cBnd.1.evalAssign (lrnBndAssign cur ys) i) = evalPV1Pure bound (consEnv cur ys) := by
          intro cur hcur
          have hEnv : decodeEnv w (lrnBndAssign cur ys) = consEnv cur ys := by
            funext i
            cases i using Fin.cases with
            | zero =>
                dsimp only [decodeEnv, consEnv]
                have hfn : (fun j : Fin w => lrnBndAssign (w := w) cur ys ⟨0 * w + j.val, by
                    have hmul : 0 * w + w ≤ (k + 1) * w := by
                      rw [Nat.zero_mul, Nat.zero_add]; exact Nat.le_mul_of_pos_left w (Nat.succ_pos k)
                    omega⟩) = fun j : Fin w => natBit cur j.val := by
                  funext j; dsimp only [lrnBndAssign]
                  have hw : w ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)
                  simp only [hw, ↓reduceDIte, Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt j.isLt,
                    ↓reduceDIte, Nat.mod_eq_of_lt j.isLt]
                change decodeBits (fun j : Fin w => lrnBndAssign (w := w) cur ys ⟨0 * w + j.val, _⟩) = cur
                rw [hfn]; exact decodeBits_encodeNatBits w cur hcur
            | succ i0 =>
                dsimp only [decodeEnv, consEnv]
                have hfn : (fun j : Fin w => lrnBndAssign (w := w) cur ys
                    ⟨i0.succ.val * w + j.val, by
                      have hi : i0.succ.val + 1 ≤ k + 1 := i0.succ.isLt
                      have hmul : i0.succ.val * w + w ≤ (k + 1) * w := by
                        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hi
                      omega⟩) = fun j : Fin w => natBit (ys i0) j.val := by
                  funext j; dsimp only [lrnBndAssign]
                  have hw : w ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)
                  have hdiv : (i0.succ.val * w + j.val) / w = i0.val + 1 := by
                    rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hw), Nat.div_eq_of_lt j.isLt,
                      Nat.add_zero]
                    rfl
                  have hmod : (i0.succ.val * w + j.val) % w = j.val := by
                    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
                  simp only [hw, ↓reduceDIte, hdiv, hmod, Nat.succ_ne_zero, ↓reduceDIte,
                    Nat.add_sub_cancel]
                rw [hfn]; exact decodeBits_encodeNatBits w (ys i0) (decodeBits_lt _)
          apply eq_of_natBit_eq; intro t; rw [natBit_decodeBits]
          by_cases ht : t < (lenPoly bound).eval w
          · have hb := ihBnd.2.2 (lrnBndAssign cur ys) ⟨t, ht⟩
            rw [hEnv] at hb
            simp only [ht, ↓reduceDIte]
            exact hb
          · simp only [ht, ↓reduceDIte]; symm
            have hbl : bitLen (evalPV1Pure bound (consEnv cur ys)) ≤ (lenPoly bound).eval w :=
              Nat.le_trans (pv1_poly_bitLen bound (consEnv cur ys))
                ((lenPoly bound).eval_mono (maxBitLen_le fun i => by
                  cases i using Fin.cases with
                  | zero => exact bitLen_le_iff_lt_two_pow.mpr hcur
                  | succ j => exact bitLen_decodeBits_le _))
            have hlt : evalPV1Pure bound (consEnv cur ys) < 2 ^ t :=
              Nat.lt_of_lt_of_le (bitLen_le_iff_lt_two_pow.mp hbl)
                (Nat.pow_le_pow_right (by omega) (by omega))
            simp [natBit, Nat.div_eq_of_lt hlt]
        have hStEq : ∀ (fS : PV1Func false (k + 2))
            (cS : MultiCircuit ((k + 2) * Wst) ((lenPoly fS).eval Wst)),
            (∀ (b : Assignment ((k + 2) * Wst)) (j : Fin ((lenPoly fS).eval Wst)),
              cS.evalAssign b j = natBit (evalPV1Pure fS (decodeEnv Wst b)) j.val) →
            ∀ cur prev : Nat, cur < 2 ^ Wst → prev < 2 ^ Wst →
              decodeBits (fun i : Fin ((lenPoly fS).eval Wst) =>
                cS.evalAssign (lrnStepAssign cur prev ys) i) =
              evalPV1Pure fS (consEnv cur (consEnv prev ys)) := by
          intro fS cS hcS cur prev hcur hprev
          have hEnv : decodeEnv Wst (lrnStepAssign cur prev ys) = consEnv cur (consEnv prev ys) := by
            funext i
            have hWstPos : Wst ≠ 0 := Nat.ne_of_gt (PolyBound.eval_pos wStP w)
            cases i using Fin.cases with
            | zero =>
                dsimp only [decodeEnv, consEnv]
                simp only [Fin.val_zero, Fin.cases_zero]
                have hfn : (fun j : Fin Wst => lrnStepAssign (Wst := Wst) cur prev ys
                    ⟨0 * Wst + j.val, by
                      have hmul : 0 * Wst + Wst ≤ (k + 2) * Wst := by
                        rw [Nat.zero_mul, Nat.zero_add]
                        exact Nat.le_mul_of_pos_left Wst (Nat.succ_pos _)
                      omega⟩) = fun j : Fin Wst => natBit cur j.val := by
                  funext j; dsimp only [lrnStepAssign]
                  simp only [hWstPos, ↓reduceDIte, Nat.zero_mul, Nat.zero_add,
                    Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]
                rw [hfn]; exact decodeBits_encodeNatBits Wst cur hcur
            | succ i1 =>
                cases i1 using Fin.cases with
                | zero =>
                    dsimp only [decodeEnv, consEnv]
                    simp only [Fin.val_succ, Fin.val_zero, Fin.cases_succ, Fin.cases_zero]
                    have hfn : (fun j : Fin Wst =>
                        lrnStepAssign (Wst := Wst) cur prev ys ⟨1 * Wst + j.val, by
                          have hmul : 1 * Wst + Wst ≤ (k + 2) * Wst := by
                            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right Wst (by omega)
                          omega⟩) = fun j : Fin Wst => natBit prev j.val := by
                      funext j; dsimp only [lrnStepAssign]
                      have hdiv : (1 * Wst + j.val) / Wst = 1 := by
                        rw [Nat.one_mul, Nat.add_div_left _ (Nat.pos_of_ne_zero hWstPos),
                          Nat.div_eq_of_lt j.isLt]
                      have hmod : (1 * Wst + j.val) % Wst = j.val := by
                        rw [Nat.one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
                      simp only [hWstPos, ↓reduceDIte, hdiv, hmod, Nat.one_ne_zero]
                    rw [hfn]; exact decodeBits_encodeNatBits Wst prev hprev
                | succ i2 =>
                    dsimp only [decodeEnv, consEnv]
                    simp only [Fin.val_succ, Fin.cases_succ]
                    have hfn : (fun j : Fin Wst =>
                        lrnStepAssign (Wst := Wst) cur prev ys ⟨(i2.val + 1 + 1) * Wst + j.val, by
                          have hi : (i2.val + 1 + 1) + 1 ≤ k + 2 := by omega
                          have hmul : (i2.val + 1 + 1) * Wst + Wst ≤ (k + 2) * Wst := by
                            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right Wst hi
                          omega⟩) = fun j : Fin Wst => natBit (ys i2) j.val := by
                      funext j; dsimp only [lrnStepAssign]
                      have hdiv : ((i2.val + 1 + 1) * Wst + j.val) / Wst = i2.val + 2 := by
                        rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hWstPos),
                          Nat.div_eq_of_lt j.isLt, Nat.add_zero]
                      have hmod : ((i2.val + 1 + 1) * Wst + j.val) % Wst = j.val := by
                        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
                      have hne0 : i2.val + 2 ≠ 0 := by omega
                      have hne1 : i2.val + 2 ≠ 1 := by omega
                      simp only [hWstPos, ↓reduceDIte, hdiv, hmod, hne0, hne1, Nat.add_sub_cancel]
                    rw [hfn]
                    exact decodeBits_encodeNatBits Wst (ys i2)
                      (Nat.lt_of_lt_of_le (decodeBits_lt _) (Nat.pow_le_pow_right (by omega) hWstW))
          apply eq_of_natBit_eq; intro t; rw [natBit_decodeBits]
          by_cases ht : t < (lenPoly fS).eval Wst
          · simp only [ht, ↓reduceDIte, hcS, hEnv]
          · simp only [ht, ↓reduceDIte]; symm
            have hbl : bitLen (evalPV1Pure fS (consEnv cur (consEnv prev ys))) ≤ (lenPoly fS).eval Wst :=
              Nat.le_trans (pv1_poly_bitLen fS _)
                ((lenPoly fS).eval_mono (maxBitLen_le fun i => by
                  cases i using Fin.cases with
                  | zero => exact bitLen_le_iff_lt_two_pow.mpr hcur
                  | succ i1 =>
                      cases i1 using Fin.cases with
                      | zero => exact bitLen_le_iff_lt_two_pow.mpr hprev
                      | succ i2 => exact Nat.le_trans (bitLen_decodeBits_le _) hWstW))
            have hlt : evalPV1Pure fS (consEnv cur (consEnv prev ys)) < 2 ^ t :=
              Nat.lt_of_lt_of_le (bitLen_le_iff_lt_two_pow.mp hbl)
                (Nat.pow_le_pow_right (by omega) (by omega))
            simp [natBit, Nat.div_eq_of_lt hlt]
        have hLRN : ∀ x : Nat, x < 2 ^ w →
            evalLRN
              (decodeBits (fun i : Fin ((lenPoly base).eval w) =>
                cBase.1.evalAssign (lrnBaseAssign a) i))
              (fun cur prev => decodeBits (fun i => cSt0.1.evalAssign (lrnStepAssign cur prev ys) i))
              (fun cur prev => decodeBits (fun i => cSt1.1.evalAssign (lrnStepAssign cur prev ys) i))
              (fun cur => decodeBits (fun i => cBnd.1.evalAssign (lrnBndAssign cur ys) i)) x =
            evalLRN (evalPV1Pure base ys)
              (fun cur prev => evalPV1Pure step0 (consEnv cur (consEnv prev ys)))
              (fun cur prev => evalPV1Pure step1 (consEnv cur (consEnv prev ys)))
              (fun cur => evalPV1Pure bound (consEnv cur ys)) x := by
          intro x
          induction x using Nat.strongRecOn with
          | ind x ih =>
              intro hx
              cases x with
              | zero => rw [evalLRN, evalLRN, hBaseEq]
              | succ m =>
                  have hdivLt : (m + 1) / 2 < m + 1 := by omega
                  have hprevEq := ih ((m + 1) / 2) hdivLt (by omega)
                  have hprevLt : evalLRN (evalPV1Pure base ys)
                      (fun cur prev => evalPV1Pure step0 (consEnv cur (consEnv prev ys)))
                      (fun cur prev => evalPV1Pure step1 (consEnv cur (consEnv prev ys)))
                      (fun cur => evalPV1Pure bound (consEnv cur ys)) ((m + 1) / 2) < 2 ^ Wst := by
                    have hbl : bitLen (evalLRN (evalPV1Pure base ys)
                        (fun cur prev => evalPV1Pure step0 (consEnv cur (consEnv prev ys)))
                        (fun cur prev => evalPV1Pure step1 (consEnv cur (consEnv prev ys)))
                        (fun cur => evalPV1Pure bound (consEnv cur ys)) ((m + 1) / 2)) ≤ Wout := by
                      have h := pv1_poly_bitLen (.lrn base step0 step1 bound) (consEnv ((m + 1) / 2) ys)
                      have hm : maxBitLen (consEnv ((m + 1) / 2) ys) ≤ w :=
                        maxBitLen_le fun i => by
                          cases i using Fin.cases with
                          | zero =>
                              simp only [consEnv, Fin.cases_zero]
                              exact bitLen_le_iff_lt_two_pow.mpr (by omega)
                          | succ j => exact bitLen_decodeBits_le _
                      exact Nat.le_trans h (wOutP.eval_mono hm)
                    exact Nat.lt_of_lt_of_le (bitLen_le_iff_lt_two_pow.mp hbl)
                      (Nat.pow_le_pow_right (by omega) hWstOut)
                  have hcurLt : m + 1 < 2 ^ Wst :=
                    Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hWstW)
                  rw [evalLRN, evalLRN, hprevEq, hBndEq (m + 1) hx,
                    hStEq step0 cSt0.1 ihSt0.2.2 (m + 1) _ hcurLt hprevLt,
                    hStEq step1 cSt1.1 ihSt1.2.2 (m + 1) _ hcurLt hprevLt]
        exact congrArg (fun v => natBit v r.val) (hLRN _ (decodeBits_lt _))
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
    have hbl : bitLen (evalTerm defaultOracleFamily (decodeEnv n a) t) ≤ (lenPoly t.toFunc).eval n := by
      rw [← evalPV1_termToFunc]
      exact Nat.le_trans (pv1_poly_bitLen t.toFunc _)
        ((lenPoly t.toFunc).eval_mono (maxBitLen_decodeEnv_le n a))
    have hlt : evalTerm defaultOracleFamily (decodeEnv n a) t < 2 ^ r :=
      Nat.lt_of_lt_of_le (bitLen_le_iff_lt_two_pow.mp hbl)
        (Nat.pow_le_pow_right (by omega) (by omega))
    simp [natBit, Nat.div_eq_of_lt hlt]

/-- Compiled circuit core for a quantifier-free `PV₁` formula `φ : PV1QFFormula false ctx` at bit
width `n`, returning a well-formed single-output `MultiCircuit (ctx * n) 1`. -/
def qfCore {ctx : Nat} (n : Nat) :
    PV1QFFormula false ctx → Σ' (C : MultiCircuit (ctx * n) 1), C.WellFormed
  | .bot =>
      let b0 := CircuitBuilder.empty (ctx * n)
      let mc := toMultiCircuit (K := 1) b0 (fun _ => SemWire.const b0 false)
      ⟨mc, (toMultiCircuit_spec (K := 1) b0 (fun _ => SemWire.const b0 false)).1⟩
  | .top =>
      let b0 := CircuitBuilder.empty (ctx * n)
      let mc := toMultiCircuit (K := 1) b0 (fun _ => SemWire.const b0 true)
      ⟨mc, (toMultiCircuit_spec (K := 1) b0 (fun _ => SemWire.const b0 true)).1⟩
  | .eq t₁ t₂ =>
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let c1 := pv1FuncCore t₁.toFunc n
      let c2 := pv1FuncCore t₂.toFunc n
      let s1 := mkSub b0 inW c1.1 c1.2
      let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) c2.1 c2.2
      let w1 := (lenPoly t₁.toFunc).eval n
      let w2 := (lenPoly t₂.toFunc).eval n
      let eqC := vecEqCircuit w1 w2
      let eqIn : Fin (w1 + w2) → SemWire s2.builder := fun idx =>
        if h : idx.val < w1 then (s1.outs ⟨idx.val, h⟩).lift s2.pref
        else s2.outs ⟨idx.val - w1, by omega⟩
      let sEq := mkSub s2.builder eqIn eqC.1 eqC.2.1.1
      let mc := toMultiCircuit (K := 1) sEq.builder (fun _ => sEq.outs ⟨0, Nat.one_pos⟩)
      ⟨mc, (toMultiCircuit_spec (K := 1) sEq.builder (fun _ => sEq.outs ⟨0, Nat.one_pos⟩)).1⟩
  | .le t₁ t₂ =>
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let c1 := pv1FuncCore t₁.toFunc n
      let c2 := pv1FuncCore t₂.toFunc n
      let s1 := mkSub b0 inW c1.1 c1.2
      let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) c2.1 c2.2
      let w1 := (lenPoly t₁.toFunc).eval n
      let w2 := (lenPoly t₂.toFunc).eval n
      let leC := vecLeCircuit w1 w2
      let leIn : Fin (w1 + w2) → SemWire s2.builder := fun idx =>
        if h : idx.val < w1 then (s1.outs ⟨idx.val, h⟩).lift s2.pref
        else s2.outs ⟨idx.val - w1, by omega⟩
      let sLe := mkSub s2.builder leIn leC.1 leC.2.1.1
      let mc := toMultiCircuit (K := 1) sLe.builder (fun _ => sLe.outs ⟨0, Nat.one_pos⟩)
      ⟨mc, (toMultiCircuit_spec (K := 1) sLe.builder (fun _ => sLe.outs ⟨0, Nat.one_pos⟩)).1⟩
  | .neg φ =>
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let c1 := qfCore n φ
      let s1 := mkSub b0 inW c1.1 c1.2
      let sn := mkNot s1.builder (s1.outs ⟨0, Nat.one_pos⟩)
      let mc := toMultiCircuit (K := 1) sn.builder (fun _ => sn.out)
      ⟨mc, (toMultiCircuit_spec (K := 1) sn.builder (fun _ => sn.out)).1⟩
  | .conj φ ψ =>
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let c1 := qfCore n φ
      let c2 := qfCore n ψ
      let s1 := mkSub b0 inW c1.1 c1.2
      let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) c2.1 c2.2
      let sa := mkAnd s2.builder ((s1.outs ⟨0, Nat.one_pos⟩).lift s2.pref) (s2.outs ⟨0, Nat.one_pos⟩)
      let mc := toMultiCircuit (K := 1) sa.builder (fun _ => sa.out)
      ⟨mc, (toMultiCircuit_spec (K := 1) sa.builder (fun _ => sa.out)).1⟩
  | .disj φ ψ =>
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let c1 := qfCore n φ
      let c2 := qfCore n ψ
      let s1 := mkSub b0 inW c1.1 c1.2
      let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) c2.1 c2.2
      let so := mkOr s2.builder ((s1.outs ⟨0, Nat.one_pos⟩).lift s2.pref) (s2.outs ⟨0, Nat.one_pos⟩)
      let mc := toMultiCircuit (K := 1) so.builder (fun _ => so.out)
      ⟨mc, (toMultiCircuit_spec (K := 1) so.builder (fun _ => so.out)).1⟩
  | .impl φ ψ =>
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let c1 := qfCore n φ
      let c2 := qfCore n ψ
      let s1 := mkSub b0 inW c1.1 c1.2
      let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) c2.1 c2.2
      let sn := mkNot s2.builder ((s1.outs ⟨0, Nat.one_pos⟩).lift s2.pref)
      let so := mkOr sn.builder sn.out ((s2.outs ⟨0, Nat.one_pos⟩).lift sn.pref)
      let mc := toMultiCircuit (K := 1) so.builder (fun _ => so.out)
      ⟨mc, (toMultiCircuit_spec (K := 1) so.builder (fun _ => so.out)).1⟩

/-- Single-output circuit `MultiCircuit (ctx * n) 1` evaluating quantifier-free `PV₁` formula `φ`. -/
def qfCircuit {ctx : Nat} (n : Nat) (φ : PV1QFFormula false ctx) : MultiCircuit (ctx * n) 1 :=
  (qfCore n φ).1

/-- Well-formedness, polynomial gate bound, and exact semantics of `qfCircuit n φ`. -/
theorem qfCircuit_spec {ctx : Nat} (n : Nat) : ∀ (φ : PV1QFFormula false ctx),
    (qfCircuit n φ).WellFormed ∧
    (qfCircuit n φ).gates.length ≤ (qfSizePoly φ).eval n ∧
    ∀ a : Assignment (ctx * n),
      (qfCircuit n φ).evalAssign a ⟨0, Nat.one_pos⟩ =
        evalQF defaultOracleFamily (decodeEnv n a) φ
  | .bot => by
      dsimp only [qfCircuit, qfCore]
      let b0 := CircuitBuilder.empty (ctx * n)
      let hs := toMultiCircuit_spec (K := 1) b0 (fun _ => SemWire.const b0 false)
      exact ⟨hs.1, by rw [hs.2.1]; exact Nat.zero_le _, fun a => by rw [hs.2.2]; rfl⟩
  | .top => by
      dsimp only [qfCircuit, qfCore]
      let b0 := CircuitBuilder.empty (ctx * n)
      let hs := toMultiCircuit_spec (K := 1) b0 (fun _ => SemWire.const b0 true)
      exact ⟨hs.1, by rw [hs.2.1]; exact Nat.zero_le _, fun a => by rw [hs.2.2]; rfl⟩
  | .eq t₁ t₂ => by
      dsimp only [qfCircuit, qfCore]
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
      let eqC := vecEqCircuit w1 w2
      let eqIn : Fin (w1 + w2) → SemWire s2.builder := fun idx =>
        if h : idx.val < w1 then (s1.outs ⟨idx.val, h⟩).lift s2.pref
        else s2.outs ⟨idx.val - w1, by omega⟩
      let sEq := mkSub s2.builder eqIn eqC.1 eqC.2.1.1
      let hs := toMultiCircuit_spec (K := 1) sEq.builder (fun _ => sEq.outs ⟨0, Nat.one_pos⟩)
      refine ⟨hs.1, ?_, fun a => ?_⟩
      · have h1 := s1.len_eq; have h2 := s2.len_eq; have h3 := sEq.len_eq
        have heq := eqC.2.1.2.1; have hb0 : b0.gates.length = 0 := rfl
        have hc1 : c1.1.gates.length ≤ (pv1FuncSizePoly t₁.toFunc).eval n := hsp1.2.1
        have hc2 : c2.1.gates.length ≤ (pv1FuncSizePoly t₂.toFunc).eval n := hsp2.2.1
        have hcn : ctx * n ≤ ((PolyBound.const ctx).mul PolyBound.id).eval n := by
          rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id]
          exact Nat.mul_le_mul (Nat.le_succ ctx) (Nat.le_succ n)
        have hb1 := Nat.le_trans (Nat.add_le_add hcn hc1) (PolyBound.le_eval_add _ _ n)
        have hb2 := Nat.le_trans (Nat.add_le_add hcn hc2) (PolyBound.le_eval_add _ _ n)
        have hM : max w1 w2 ≤ ((lenPoly t₁.toFunc).max (lenPoly t₂.toFunc)).eval n :=
          Nat.max_le.mpr ⟨PolyBound.le_eval_max_left _ _ n, PolyBound.le_eval_max_right _ _ n⟩
        have hb3 : (w1 + w2) + eqC.1.gates.length ≤
            ((PolyBound.const 10).mul ((lenPoly t₁.toFunc).max (lenPoly t₂.toFunc))).eval n := by
          rw [PolyBound.eval_mul, PolyBound.eval_const]
          have hmul : 8 * max w1 w2 ≤ 11 * ((lenPoly t₁.toFunc).max (lenPoly t₂.toFunc)).eval n :=
            Nat.mul_le_mul (by omega) hM
          omega
        have hb23 := Nat.le_trans (Nat.add_le_add hb2 hb3) (PolyBound.le_eval_add _ _ n)
        have hb123 := Nat.le_trans (Nat.add_le_add hb1 hb23) (PolyBound.le_eval_add _ _ n)
        rw [hs.2.1]; dsimp only [qfSizePoly]; omega
      · rw [hs.2.2 a ⟨0, Nat.one_pos⟩, sEq.sem_eq, eqC.2.1.2.2]
        have hd1 : decodeBits (fun i : Fin w1 => (eqIn ⟨i.val, by omega⟩).sem a) =
            evalTerm defaultOracleFamily (decodeEnv n a) t₁ := by
          have hin : (fun v : Fin (ctx * n) => (inW v).sem a) = a := by
            funext v; simp [inW, SemWire.lit]
          have hfn : (fun i : Fin w1 => (eqIn ⟨i.val, by omega⟩).sem a) =
              fun i : Fin w1 => (pv1FuncCircuit t₁.toFunc n).evalAssign a i := by
            funext i; simp only [eqIn, i.isLt, ↓reduceDIte, SemWire.lift, s1.sem_eq, hin]; rfl
          rw [hfn]; exact decodeBits_pv1Term n t₁ a
        have hd2 : decodeBits (fun i : Fin w2 => (eqIn ⟨w1 + i.val, by omega⟩).sem a) =
            evalTerm defaultOracleFamily (decodeEnv n a) t₂ := by
          have hin : (fun v : Fin (ctx * n) => ((inW v).lift s1.pref).sem a) = a := by
            funext v; simp [inW, SemWire.lit, SemWire.lift]
          have hnl : ∀ i : Fin w2, ¬(w1 + i.val < w1) := fun _ => by omega
          have hfn : (fun i : Fin w2 => (eqIn ⟨w1 + i.val, by omega⟩).sem a) =
              fun i : Fin w2 => (pv1FuncCircuit t₂.toFunc n).evalAssign a i := by
            funext i
            simp only [eqIn, hnl i, ↓reduceDIte, Nat.add_sub_cancel_left, s2.sem_eq, hin]; rfl
          rw [hfn]; exact decodeBits_pv1Term n t₂ a
        rw [hd1, hd2]; rfl
  | .le t₁ t₂ => by
      dsimp only [qfCircuit, qfCore]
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
      let leC := vecLeCircuit w1 w2
      let leIn : Fin (w1 + w2) → SemWire s2.builder := fun idx =>
        if h : idx.val < w1 then (s1.outs ⟨idx.val, h⟩).lift s2.pref
        else s2.outs ⟨idx.val - w1, by omega⟩
      let sLe := mkSub s2.builder leIn leC.1 leC.2.1.1
      let hs := toMultiCircuit_spec (K := 1) sLe.builder (fun _ => sLe.outs ⟨0, Nat.one_pos⟩)
      refine ⟨hs.1, ?_, fun a => ?_⟩
      · have h1 := s1.len_eq; have h2 := s2.len_eq; have h3 := sLe.len_eq
        have hle := leC.2.1.2.1; have hb0 : b0.gates.length = 0 := rfl
        have hc1 : c1.1.gates.length ≤ (pv1FuncSizePoly t₁.toFunc).eval n := hsp1.2.1
        have hc2 : c2.1.gates.length ≤ (pv1FuncSizePoly t₂.toFunc).eval n := hsp2.2.1
        have hcn : ctx * n ≤ ((PolyBound.const ctx).mul PolyBound.id).eval n := by
          rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id]
          exact Nat.mul_le_mul (Nat.le_succ ctx) (Nat.le_succ n)
        have hb1 := Nat.le_trans (Nat.add_le_add hcn hc1) (PolyBound.le_eval_add _ _ n)
        have hb2 := Nat.le_trans (Nat.add_le_add hcn hc2) (PolyBound.le_eval_add _ _ n)
        have hM : max w1 w2 ≤ ((lenPoly t₁.toFunc).max (lenPoly t₂.toFunc)).eval n :=
          Nat.max_le.mpr ⟨PolyBound.le_eval_max_left _ _ n, PolyBound.le_eval_max_right _ _ n⟩
        have hb3 : (w1 + w2) + leC.1.gates.length ≤
            ((PolyBound.const 14).mul ((lenPoly t₁.toFunc).max (lenPoly t₂.toFunc))).eval n := by
          rw [PolyBound.eval_mul, PolyBound.eval_const]
          have hmul : 11 * max w1 w2 ≤ 15 * ((lenPoly t₁.toFunc).max (lenPoly t₂.toFunc)).eval n :=
            Nat.mul_le_mul (by omega) hM
          omega
        have hb23 := Nat.le_trans (Nat.add_le_add hb2 hb3) (PolyBound.le_eval_add _ _ n)
        have hb123 := Nat.le_trans (Nat.add_le_add hb1 hb23) (PolyBound.le_eval_add _ _ n)
        rw [hs.2.1]; dsimp only [qfSizePoly]; omega
      · rw [hs.2.2 a ⟨0, Nat.one_pos⟩, sLe.sem_eq, leC.2.1.2.2]
        have hd1 : decodeBits (fun i : Fin w1 => (leIn ⟨i.val, by omega⟩).sem a) =
            evalTerm defaultOracleFamily (decodeEnv n a) t₁ := by
          have hin : (fun v : Fin (ctx * n) => (inW v).sem a) = a := by
            funext v; simp [inW, SemWire.lit]
          have hfn : (fun i : Fin w1 => (leIn ⟨i.val, by omega⟩).sem a) =
              fun i : Fin w1 => (pv1FuncCircuit t₁.toFunc n).evalAssign a i := by
            funext i; simp only [leIn, i.isLt, ↓reduceDIte, SemWire.lift, s1.sem_eq, hin]; rfl
          rw [hfn]; exact decodeBits_pv1Term n t₁ a
        have hd2 : decodeBits (fun i : Fin w2 => (leIn ⟨w1 + i.val, by omega⟩).sem a) =
            evalTerm defaultOracleFamily (decodeEnv n a) t₂ := by
          have hin : (fun v : Fin (ctx * n) => ((inW v).lift s1.pref).sem a) = a := by
            funext v; simp [inW, SemWire.lit, SemWire.lift]
          have hnl : ∀ i : Fin w2, ¬(w1 + i.val < w1) := fun _ => by omega
          have hfn : (fun i : Fin w2 => (leIn ⟨w1 + i.val, by omega⟩).sem a) =
              fun i : Fin w2 => (pv1FuncCircuit t₂.toFunc n).evalAssign a i := by
            funext i
            simp only [leIn, hnl i, ↓reduceDIte, Nat.add_sub_cancel_left, s2.sem_eq, hin]; rfl
          rw [hfn]; exact decodeBits_pv1Term n t₂ a
        rw [hd1, hd2]; rfl
  | .neg φ => by
      dsimp only [qfCircuit, qfCore]
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let c1 := qfCore n φ
      have ih1 := qfCircuit_spec n φ; dsimp only [qfCircuit] at ih1
      let s1 := mkSub b0 inW c1.1 c1.2
      let sn := mkNot s1.builder (s1.outs ⟨0, Nat.one_pos⟩)
      let hs := toMultiCircuit_spec (K := 1) sn.builder (fun _ => sn.out)
      refine ⟨hs.1, ?_, fun a => ?_⟩
      · have h1 := s1.len_eq; have h2 := sn.len_le; have hb0 : b0.gates.length = 0 := rfl
        have hc1 : c1.1.gates.length ≤ (qfSizePoly φ).eval n := ih1.2.1
        have hcn : ctx * n ≤ ((PolyBound.const ctx).mul PolyBound.id).eval n := by
          rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id]
          exact Nat.mul_le_mul (Nat.le_succ ctx) (Nat.le_succ n)
        have hb1 := Nat.le_trans (Nat.add_le_add hcn hc1) (PolyBound.le_eval_add _ _ n)
        have hb2 : 1 ≤ (PolyBound.const 2).eval n := by rw [PolyBound.eval_const]; omega
        have hb12 := Nat.le_trans (Nat.add_le_add hb1 hb2) (PolyBound.le_eval_add _ _ n)
        rw [hs.2.1]; dsimp only [qfSizePoly]; omega
      · rw [hs.2.2 a ⟨0, Nat.one_pos⟩, sn.sem_eq]; dsimp only
        have hs1 := s1.sem_eq ⟨0, Nat.one_pos⟩ a
        have hin : (fun v : Fin (ctx * n) => (inW v).sem a) = a := by
          funext v; simp [inW, SemWire.lit]
        rw [hs1, hin]; exact congrArg Bool.not (ih1.2.2 a)
  | .conj φ ψ => by
      dsimp only [qfCircuit, qfCore]
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let c1 := qfCore n φ
      let c2 := qfCore n ψ
      have ih1 := qfCircuit_spec n φ; have ih2 := qfCircuit_spec n ψ
      dsimp only [qfCircuit] at ih1 ih2
      let s1 := mkSub b0 inW c1.1 c1.2
      let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) c2.1 c2.2
      let sa := mkAnd s2.builder ((s1.outs ⟨0, Nat.one_pos⟩).lift s2.pref) (s2.outs ⟨0, Nat.one_pos⟩)
      let hs := toMultiCircuit_spec (K := 1) sa.builder (fun _ => sa.out)
      refine ⟨hs.1, ?_, fun a => ?_⟩
      · have h1 := s1.len_eq; have h2 := s2.len_eq; have h3 := sa.len_le
        have hb0 : b0.gates.length = 0 := rfl
        have hc1 : c1.1.gates.length ≤ (qfSizePoly φ).eval n := ih1.2.1
        have hc2 : c2.1.gates.length ≤ (qfSizePoly ψ).eval n := ih2.2.1
        have hcn : ctx * n ≤ ((PolyBound.const ctx).mul PolyBound.id).eval n := by
          rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id]
          exact Nat.mul_le_mul (Nat.le_succ ctx) (Nat.le_succ n)
        have hb1 := Nat.le_trans (Nat.add_le_add hcn hc1) (PolyBound.le_eval_add _ _ n)
        have hb2 := Nat.le_trans (Nat.add_le_add hcn hc2) (PolyBound.le_eval_add _ _ n)
        have hb3 : 1 ≤ (PolyBound.const 4).eval n := by rw [PolyBound.eval_const]; omega
        have hb23 := Nat.le_trans (Nat.add_le_add hb2 hb3) (PolyBound.le_eval_add _ _ n)
        have hb123 := Nat.le_trans (Nat.add_le_add hb1 hb23) (PolyBound.le_eval_add _ _ n)
        rw [hs.2.1]; dsimp only [qfSizePoly]; omega
      · rw [hs.2.2 a ⟨0, Nat.one_pos⟩, sa.sem_eq]; dsimp only [SemWire.lift]
        have hs1 := s1.sem_eq ⟨0, Nat.one_pos⟩ a
        have hs2 := s2.sem_eq ⟨0, Nat.one_pos⟩ a
        have hin1 : (fun v : Fin (ctx * n) => (inW v).sem a) = a := by
          funext v; simp [inW, SemWire.lit]
        have hin2 : (fun v : Fin (ctx * n) => ((inW v).lift s1.pref).sem a) = a := hin1
        rw [hs1, hs2, hin1, hin2]; exact congrArg₂ (· && ·) (ih1.2.2 a) (ih2.2.2 a)
  | .disj φ ψ => by
      dsimp only [qfCircuit, qfCore]
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let c1 := qfCore n φ
      let c2 := qfCore n ψ
      have ih1 := qfCircuit_spec n φ; have ih2 := qfCircuit_spec n ψ
      dsimp only [qfCircuit] at ih1 ih2
      let s1 := mkSub b0 inW c1.1 c1.2
      let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) c2.1 c2.2
      let so := mkOr s2.builder ((s1.outs ⟨0, Nat.one_pos⟩).lift s2.pref) (s2.outs ⟨0, Nat.one_pos⟩)
      let hs := toMultiCircuit_spec (K := 1) so.builder (fun _ => so.out)
      refine ⟨hs.1, ?_, fun a => ?_⟩
      · have h1 := s1.len_eq; have h2 := s2.len_eq; have h3 := so.len_le
        have hb0 : b0.gates.length = 0 := rfl
        have hc1 : c1.1.gates.length ≤ (qfSizePoly φ).eval n := ih1.2.1
        have hc2 : c2.1.gates.length ≤ (qfSizePoly ψ).eval n := ih2.2.1
        have hcn : ctx * n ≤ ((PolyBound.const ctx).mul PolyBound.id).eval n := by
          rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id]
          exact Nat.mul_le_mul (Nat.le_succ ctx) (Nat.le_succ n)
        have hb1 := Nat.le_trans (Nat.add_le_add hcn hc1) (PolyBound.le_eval_add _ _ n)
        have hb2 := Nat.le_trans (Nat.add_le_add hcn hc2) (PolyBound.le_eval_add _ _ n)
        have hb3 : 1 ≤ (PolyBound.const 4).eval n := by rw [PolyBound.eval_const]; omega
        have hb23 := Nat.le_trans (Nat.add_le_add hb2 hb3) (PolyBound.le_eval_add _ _ n)
        have hb123 := Nat.le_trans (Nat.add_le_add hb1 hb23) (PolyBound.le_eval_add _ _ n)
        rw [hs.2.1]; dsimp only [qfSizePoly]; omega
      · rw [hs.2.2 a ⟨0, Nat.one_pos⟩, so.sem_eq]; dsimp only [SemWire.lift]
        have hs1 := s1.sem_eq ⟨0, Nat.one_pos⟩ a
        have hs2 := s2.sem_eq ⟨0, Nat.one_pos⟩ a
        have hin1 : (fun v : Fin (ctx * n) => (inW v).sem a) = a := by
          funext v; simp [inW, SemWire.lit]
        have hin2 : (fun v : Fin (ctx * n) => ((inW v).lift s1.pref).sem a) = a := hin1
        rw [hs1, hs2, hin1, hin2]; exact congrArg₂ (· || ·) (ih1.2.2 a) (ih2.2.2 a)
  | .impl φ ψ => by
      dsimp only [qfCircuit, qfCore]
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let c1 := qfCore n φ
      let c2 := qfCore n ψ
      have ih1 := qfCircuit_spec n φ; have ih2 := qfCircuit_spec n ψ
      dsimp only [qfCircuit] at ih1 ih2
      let s1 := mkSub b0 inW c1.1 c1.2
      let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) c2.1 c2.2
      let sn := mkNot s2.builder ((s1.outs ⟨0, Nat.one_pos⟩).lift s2.pref)
      let so := mkOr sn.builder sn.out ((s2.outs ⟨0, Nat.one_pos⟩).lift sn.pref)
      let hs := toMultiCircuit_spec (K := 1) so.builder (fun _ => so.out)
      refine ⟨hs.1, ?_, fun a => ?_⟩
      · have h1 := s1.len_eq; have h2 := s2.len_eq; have h3 := sn.len_le; have h4 := so.len_le
        have hb0 : b0.gates.length = 0 := rfl
        have hc1 : c1.1.gates.length ≤ (qfSizePoly φ).eval n := ih1.2.1
        have hc2 : c2.1.gates.length ≤ (qfSizePoly ψ).eval n := ih2.2.1
        have hcn : ctx * n ≤ ((PolyBound.const ctx).mul PolyBound.id).eval n := by
          rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id]
          exact Nat.mul_le_mul (Nat.le_succ ctx) (Nat.le_succ n)
        have hb1 := Nat.le_trans (Nat.add_le_add hcn hc1) (PolyBound.le_eval_add _ _ n)
        have hb2 := Nat.le_trans (Nat.add_le_add hcn hc2) (PolyBound.le_eval_add _ _ n)
        have hb3 : 2 ≤ (PolyBound.const 4).eval n := by rw [PolyBound.eval_const]; omega
        have hb23 := Nat.le_trans (Nat.add_le_add hb2 hb3) (PolyBound.le_eval_add _ _ n)
        have hb123 := Nat.le_trans (Nat.add_le_add hb1 hb23) (PolyBound.le_eval_add _ _ n)
        rw [hs.2.1]; dsimp only [qfSizePoly]; omega
      · rw [hs.2.2 a ⟨0, Nat.one_pos⟩, so.sem_eq]; dsimp only [SemWire.lift]
        rw [sn.sem_eq]; dsimp only [SemWire.lift]
        have hs1 := s1.sem_eq ⟨0, Nat.one_pos⟩ a
        have hs2 := s2.sem_eq ⟨0, Nat.one_pos⟩ a
        have hin1 : (fun v : Fin (ctx * n) => (inW v).sem a) = a := by
          funext v; simp [inW, SemWire.lit]
        have hin2 : (fun v : Fin (ctx * n) => ((inW v).lift s1.pref).sem a) = a := hin1
        rw [hs1, hs2, hin1, hin2]
        exact congrArg₂ (fun b₁ b₂ => !b₁ || b₂) (ih1.2.2 a) (ih2.2.2 a)

/-! ## Section 2A: Constructive `EF0` Propositional Calculus & Simplification Rules -/

private def schNotNotI :
    EF0 ([] : List (FregeFormula 1)) ((FregeFormula.var 0).imp (FregeFormula.var 0).neg.neg)
      coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, FregeFormula.neg]; cases a 0 <;> rfl)).le (by decide)

private def schNotNotE :
    EF0 ([] : List (FregeFormula 1)) ((FregeFormula.var 0).neg.neg.imp (.var 0)) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, FregeFormula.neg]; cases a 0 <;> rfl)).le (by decide)

private def schContra :
    EF0 ([] : List (FregeFormula 2))
      ((FregeFormula.var 0).imp ((FregeFormula.var 0).neg.imp (.var 1))) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, FregeFormula.neg]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schAndI :
    EF0 ([] : List (FregeFormula 2))
      ((FregeFormula.var 0).imp ((FregeFormula.var 1).imp (fregeAnd (.var 0) (.var 1)))) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeAnd_eval]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schAndEL :
    EF0 ([] : List (FregeFormula 2)) ((fregeAnd (.var 0) (.var 1)).imp (.var 0)) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeAnd_eval]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schAndER :
    EF0 ([] : List (FregeFormula 2)) ((fregeAnd (.var 0) (.var 1)).imp (.var 1)) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeAnd_eval]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schOrIL :
    EF0 ([] : List (FregeFormula 2)) ((FregeFormula.var 0).imp (fregeOr (.var 0) (.var 1))) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeOr_eval]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schOrIR :
    EF0 ([] : List (FregeFormula 2)) ((FregeFormula.var 1).imp (fregeOr (.var 0) (.var 1))) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeOr_eval]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schOrE :
    EF0 ([] : List (FregeFormula 3))
      ((fregeOr (.var 0) (.var 1)).imp
        (((FregeFormula.var 0).imp (.var 2)).imp
          (((FregeFormula.var 1).imp (.var 2)).imp (.var 2)))) (2 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeOr_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl)).le (by decide)

private def schByCases :
    EF0 ([] : List (FregeFormula 2))
      (((FregeFormula.var 0).imp (.var 1)).imp (((FregeFormula.var 0).neg.imp (.var 1)).imp (.var 1)))
      coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, FregeFormula.neg]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schImpTrans :
    EF0 ([] : List (FregeFormula 3))
      (((FregeFormula.var 0).imp (.var 1)).imp
        (((FregeFormula.var 1).imp (.var 2)).imp ((FregeFormula.var 0).imp (.var 2))))
      (2 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval]; cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl)).le (by decide)

private def schImpContra :
    EF0 ([] : List (FregeFormula 2))
      (((FregeFormula.var 0).imp (.var 1)).imp ((FregeFormula.var 1).neg.imp (FregeFormula.var 0).neg))
      coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, FregeFormula.neg]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schIffIntro :
    EF0 ([] : List (FregeFormula 2))
      (((FregeFormula.var 0).imp (.var 1)).imp
        (((FregeFormula.var 1).imp (.var 0)).imp (fregeIff (.var 0) (.var 1))))
      coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schIffTopI :
    EF0 ([] : List (FregeFormula 1)) ((FregeFormula.var 0).imp (fregeIff (.var 0) fregeTop)) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeTop_eval]; cases a 0 <;> rfl)).le (by decide)

private def schIffTopE :
    EF0 ([] : List (FregeFormula 1)) ((fregeIff (.var 0) fregeTop).imp (.var 0)) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeTop_eval]; cases a 0 <;> rfl)).le (by decide)

private def schIffBotI :
    EF0 ([] : List (FregeFormula 1))
      ((FregeFormula.var 0).neg.imp (fregeIff (.var 0) .falsum)) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, FregeFormula.neg, fregeIff_eval]; cases a 0 <;> rfl)).le (by decide)

private def schIffBotE :
    EF0 ([] : List (FregeFormula 1))
      ((fregeIff (.var 0) .falsum).imp (FregeFormula.var 0).neg) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, FregeFormula.neg, fregeIff_eval]; cases a 0 <;> rfl)).le (by decide)

private def schIffNotBot :
    EF0 ([] : List (FregeFormula 0)) (fregeIff FregeFormula.falsum.neg fregeTop) coreC :=
  (ttComplete _ (fun _ => by
    simp only [FregeFormula.eval, FregeFormula.neg, fregeIff_eval, fregeTop_eval]; rfl)).le
    (by decide)

private def schIffNotTop :
    EF0 ([] : List (FregeFormula 0)) (fregeIff fregeTop.neg .falsum) coreC :=
  (ttComplete _ (fun _ => by
    simp only [FregeFormula.eval, FregeFormula.neg, fregeIff_eval, fregeTop_eval]; rfl)).le
    (by decide)

private def schIffBotBot :
    EF0 ([] : List (FregeFormula 0)) (fregeIff (fregeIff .falsum .falsum) fregeTop) coreC :=
  (ttComplete _ (fun _ => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeTop_eval]; rfl)).le (by decide)

private def schIffOrBotL :
    EF0 ([] : List (FregeFormula 1)) (fregeIff (fregeOr .falsum (.var 0)) (.var 0)) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeOr_eval]; cases a 0 <;> rfl)).le (by decide)

private def schIffOrBotR :
    EF0 ([] : List (FregeFormula 1)) (fregeIff (fregeOr (.var 0) .falsum) (.var 0)) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeOr_eval]; cases a 0 <;> rfl)).le (by decide)

private def schIffOrTopL :
    EF0 ([] : List (FregeFormula 1)) (fregeIff (fregeOr fregeTop (.var 0)) fregeTop) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeOr_eval, fregeTop_eval]
    cases a 0 <;> rfl)).le (by decide)

private def schIffOrTopR :
    EF0 ([] : List (FregeFormula 1)) (fregeIff (fregeOr (.var 0) fregeTop) fregeTop) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeOr_eval, fregeTop_eval]
    cases a 0 <;> rfl)).le (by decide)

private def schIffAndTopL :
    EF0 ([] : List (FregeFormula 1)) (fregeIff (fregeAnd fregeTop (.var 0)) (.var 0)) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval, fregeTop_eval]
    cases a 0 <;> rfl)).le (by decide)

private def schIffAndTopR :
    EF0 ([] : List (FregeFormula 1)) (fregeIff (fregeAnd (.var 0) fregeTop) (.var 0)) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval, fregeTop_eval]
    cases a 0 <;> rfl)).le (by decide)

private def schIffAndBotL :
    EF0 ([] : List (FregeFormula 1)) (fregeIff (fregeAnd .falsum (.var 0)) .falsum) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval]; cases a 0 <;> rfl)).le (by decide)

private def schIffAndBotR :
    EF0 ([] : List (FregeFormula 1)) (fregeIff (fregeAnd (.var 0) .falsum) .falsum) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeAnd_eval]; cases a 0 <;> rfl)).le (by decide)

private def schIffSelfTop :
    EF0 ([] : List (FregeFormula 1)) (fregeIff (fregeIff (.var 0) (.var 0)) fregeTop) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval, fregeTop_eval]; cases a 0 <;> rfl)).le (by decide)

private def schMuxTrue :
    EF0 ([] : List (FregeFormula 3))
      ((FregeFormula.var 0).imp (fregeIff (muxF (.var 0) (.var 1) (.var 2)) (.var 1)))
      (4 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [muxF, FregeFormula.eval, FregeFormula.neg, fregeIff_eval, fregeOr_eval, fregeAnd_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl)).le (by decide)

private def schMuxFalse :
    EF0 ([] : List (FregeFormula 3))
      ((FregeFormula.var 0).neg.imp
        (fregeIff (muxF (.var 0) (.var 1) (.var 2)) (.var 2))) (4 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [muxF, FregeFormula.eval, FregeFormula.neg, fregeIff_eval, fregeOr_eval, fregeAnd_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl)).le (by decide)

private def schIffSymmRaw :
    EF0 ([] : List (FregeFormula 2))
      ((fregeIff (.var 0) (.var 1)).imp (fregeIff (.var 1) (.var 0))) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

private def schIffTransRaw :
    EF0 ([] : List (FregeFormula 3))
      ((fregeIff (.var 0) (.var 1)).imp
        ((fregeIff (.var 1) (.var 2)).imp (fregeIff (.var 0) (.var 2)))) (2 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeIff_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl)).le (by decide)

private def schImpAndPair :
    EF0 ([] : List (FregeFormula 4))
      (((FregeFormula.var 0).imp (.var 1)).imp (((FregeFormula.var 2).imp (.var 3)).imp
        ((fregeAnd (.var 0) (.var 2)).imp (fregeAnd (.var 1) (.var 3))))) (20 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeAnd_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> rfl)).le (by decide)

private def schImpPost :
    EF0 ([] : List (FregeFormula 4))
      (((FregeFormula.var 0).imp ((FregeFormula.var 1).imp (.var 2))).imp
        (((FregeFormula.var 3).imp (.var 1)).imp
          ((FregeFormula.var 0).imp ((FregeFormula.var 3).imp (.var 2))))) (20 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval]; cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> rfl)).le
    (by decide)

private def schPairImp2 :
    EF0 ([] : List (FregeFormula 4))
      (((FregeFormula.var 0).imp ((FregeFormula.var 1).imp (.var 2))).imp
        (((FregeFormula.var 0).imp ((FregeFormula.var 1).imp (.var 3))).imp
          ((FregeFormula.var 0).imp ((FregeFormula.var 1).imp (fregeAnd (.var 2) (.var 3))))))
      (20 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval, fregeAnd_eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> rfl)).le (by decide)

private def schK :
    EF0 ([] : List (FregeFormula 2))
      ((FregeFormula.var 0).imp ((FregeFormula.var 1).imp (.var 0))) coreC :=
  (ttComplete _ (fun a => by
    simp only [FregeFormula.eval]; cases a 0 <;> cases a 1 <;> rfl)).le (by decide)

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
  EF0.mp d (EF0.inst hyps (φ.imp φ.neg.neg) schNotNotI (fun _ => φ) rfl)

/-- Double-negation elimination `¬¬φ → φ` in `EF0`. -/
def EF0.notNotE {n : Nat} {hyps : List (FregeFormula n)} {φ : FregeFormula n} {b : Nat}
    (d : EF0 hyps φ.neg.neg b) : EF0 hyps φ (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps (φ.neg.neg.imp φ) schNotNotE (fun _ => φ) rfl)

/-- Contradiction elimination `φ → ¬φ → ψ` in `EF0`. -/
def EF0.contra {n : Nat} {hyps : List (FregeFormula n)} {φ : FregeFormula n} (ψ : FregeFormula n)
    {b₁ b₂ : Nat} (d₁ : EF0 hyps φ b₁) (d₂ : EF0 hyps φ.neg b₂) :
    EF0 hyps ψ (b₁ + b₂ + coreC + 2) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.inst hyps (φ.imp (φ.neg.imp ψ)) schContra (sub2 φ ψ) rfl))).le
    (by omega)

/-- Conjunction introduction in `EF0`. -/
def EF0.andIntro {n : Nat} {hyps : List (FregeFormula n)} {φ ψ : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps φ b₁) (d₂ : EF0 hyps ψ b₂) :
    EF0 hyps (fregeAnd φ ψ) (b₁ + b₂ + coreC + 2) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.inst hyps (φ.imp (ψ.imp (fregeAnd φ ψ)))
    schAndI (sub2 φ ψ) rfl))).le (by omega)

/-- Left conjunction projection in `EF0`. -/
def EF0.andElimL {n : Nat} {hyps : List (FregeFormula n)} {φ ψ : FregeFormula n} {b : Nat}
    (d : EF0 hyps (fregeAnd φ ψ) b) : EF0 hyps φ (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps ((fregeAnd φ ψ).imp φ) schAndEL (sub2 φ ψ) rfl)

/-- Right conjunction projection in `EF0`. -/
def EF0.andElimR {n : Nat} {hyps : List (FregeFormula n)} {φ ψ : FregeFormula n} {b : Nat}
    (d : EF0 hyps (fregeAnd φ ψ) b) : EF0 hyps ψ (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps ((fregeAnd φ ψ).imp ψ) schAndER (sub2 φ ψ) rfl)

/-- Left disjunction introduction in `EF0`. -/
def EF0.orIntroL {n : Nat} {hyps : List (FregeFormula n)} {φ : FregeFormula n} (ψ : FregeFormula n)
    {b : Nat} (d : EF0 hyps φ b) : EF0 hyps (fregeOr φ ψ) (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps (φ.imp (fregeOr φ ψ)) schOrIL (sub2 φ ψ) rfl)

/-- Right disjunction introduction in `EF0`. -/
def EF0.orIntroR {n : Nat} {hyps : List (FregeFormula n)} (φ : FregeFormula n) {ψ : FregeFormula n}
    {b : Nat} (d : EF0 hyps ψ b) : EF0 hyps (fregeOr φ ψ) (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps (ψ.imp (fregeOr φ ψ)) schOrIR (sub2 φ ψ) rfl)

/-- Disjunction elimination in `EF0`. -/
def EF0.orElim {n : Nat} {hyps : List (FregeFormula n)} {φ ψ χ : FregeFormula n}
    {b₀ b₁ b₂ : Nat} (d₀ : EF0 hyps (fregeOr φ ψ) b₀) (d₁ : EF0 hyps (φ.imp χ) b₁)
    (d₂ : EF0 hyps (ψ.imp χ) b₂) : EF0 hyps χ (b₀ + b₁ + b₂ + 2 * coreC + 3) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.mp d₀ (EF0.inst hyps
    ((fregeOr φ ψ).imp ((φ.imp χ).imp ((ψ.imp χ).imp χ)))
    schOrE (sub3 φ ψ χ) rfl)))).le (by omega)

/-- Classical case split `(φ → χ) → (¬φ → χ) → χ` in `EF0`. -/
def EF0.byCases {n : Nat} {hyps : List (FregeFormula n)} {φ χ : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps (φ.imp χ) b₁) (d₂ : EF0 hyps (φ.neg.imp χ) b₂) :
    EF0 hyps χ (b₁ + b₂ + coreC + 2) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.inst hyps ((φ.imp χ).imp ((φ.neg.imp χ).imp χ))
    schByCases (sub2 φ χ) rfl))).le (by omega)

/-- Implication transitivity in `EF0`. -/
def EF0.impTrans {n : Nat} {hyps : List (FregeFormula n)} {a b c : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps (a.imp b) b₁) (d₂ : EF0 hyps (b.imp c) b₂) :
    EF0 hyps (a.imp c) (b₁ + b₂ + 2 * coreC + 2) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.inst hyps ((a.imp b).imp ((b.imp c).imp (a.imp c)))
    schImpTrans (sub3 a b c) rfl))).le (by omega)

/-- Contrapositive `(a → b) → (¬b → ¬a)` in `EF0`. -/
def EF0.impContra {n : Nat} {hyps : List (FregeFormula n)} {a b : FregeFormula n} {b₁ : Nat}
    (d : EF0 hyps (a.imp b) b₁) : EF0 hyps (b.neg.imp a.neg) (b₁ + coreC + 1) :=
  EF0.mp d (EF0.inst hyps ((a.imp b).imp (b.neg.imp a.neg)) schImpContra (sub2 a b) rfl)

/-- Biconditional introduction in `EF0`. -/
def EF0.iffIntro {n : Nat} {hyps : List (FregeFormula n)} {a b : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps (a.imp b) b₁) (d₂ : EF0 hyps (b.imp a) b₂) :
    EF0 hyps (fregeIff a b) (b₁ + b₂ + coreC + 2) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.inst hyps ((a.imp b).imp ((b.imp a).imp (fregeIff a b)))
    schIffIntro (sub2 a b) rfl))).le (by omega)

/-- Truth-to-biconditional introduction `a → (a ↔ ⊤)` in `EF0`. -/
def EF0.iffTopI {n : Nat} {hyps : List (FregeFormula n)} {a : FregeFormula n} {b : Nat}
    (d : EF0 hyps a b) : EF0 hyps (fregeIff a fregeTop) (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps (a.imp (fregeIff a fregeTop)) schIffTopI (fun _ => a) rfl)

/-- Biconditional-to-truth elimination `(a ↔ ⊤) → a` in `EF0`. -/
def EF0.iffTopE {n : Nat} {hyps : List (FregeFormula n)} {a : FregeFormula n} {b : Nat}
    (d : EF0 hyps (fregeIff a fregeTop) b) : EF0 hyps a (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps ((fregeIff a fregeTop).imp a) schIffTopE (fun _ => a) rfl)

/-- Falsity-to-biconditional introduction `¬a → (a ↔ ⊥)` in `EF0`. -/
def EF0.iffBotI {n : Nat} {hyps : List (FregeFormula n)} {a : FregeFormula n} {b : Nat}
    (d : EF0 hyps a.neg b) : EF0 hyps (fregeIff a .falsum) (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps (a.neg.imp (fregeIff a .falsum)) schIffBotI (fun _ => a) rfl)

/-- Biconditional-to-falsity elimination `(a ↔ ⊥) → ¬a` in `EF0`. -/
def EF0.iffBotE {n : Nat} {hyps : List (FregeFormula n)} {a : FregeFormula n} {b : Nat}
    (d : EF0 hyps (fregeIff a .falsum) b) : EF0 hyps a.neg (b + coreC + 1) :=
  EF0.mp d (EF0.inst hyps ((fregeIff a .falsum).imp a.neg) schIffBotE (fun _ => a) rfl)

/-- Equivalence `(¬⊥) ↔ ⊤` in `EF0`. -/
def EF0.iffNotBot {n : Nat} (hyps : List (FregeFormula n)) :
    EF0 hyps (fregeIff FregeFormula.falsum.neg fregeTop) coreC :=
  EF0.inst hyps (fregeIff FregeFormula.falsum.neg fregeTop) schIffNotBot Fin.elim0 rfl

/-- Equivalence `(¬⊤) ↔ ⊥` in `EF0`. -/
def EF0.iffNotTop {n : Nat} (hyps : List (FregeFormula n)) :
    EF0 hyps (fregeIff fregeTop.neg .falsum) coreC :=
  EF0.inst hyps (fregeIff fregeTop.neg .falsum) schIffNotTop Fin.elim0 rfl

/-- Equivalence `(⊥ ↔ ⊥) ↔ ⊤` in `EF0`. -/
def EF0.iffBotBot {n : Nat} (hyps : List (FregeFormula n)) :
    EF0 hyps (fregeIff (fregeIff .falsum .falsum) fregeTop) coreC :=
  EF0.inst hyps (fregeIff (fregeIff .falsum .falsum) fregeTop) schIffBotBot Fin.elim0 rfl

/-- Left `⊥` elimination in `fregeOr` in `EF0`. -/
def EF0.iffOrBotL {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeOr .falsum φ) φ) coreC :=
  EF0.inst hyps (fregeIff (fregeOr .falsum φ) φ) schIffOrBotL (fun _ => φ) rfl

/-- Right `⊥` elimination in `fregeOr` in `EF0`. -/
def EF0.iffOrBotR {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeOr φ .falsum) φ) coreC :=
  EF0.inst hyps (fregeIff (fregeOr φ .falsum) φ) schIffOrBotR (fun _ => φ) rfl

/-- Left `⊤` absorption in `fregeOr` in `EF0`. -/
def EF0.iffOrTopL {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeOr fregeTop φ) fregeTop) coreC :=
  EF0.inst hyps (fregeIff (fregeOr fregeTop φ) fregeTop) schIffOrTopL (fun _ => φ) rfl

/-- Right `⊤` absorption in `fregeOr` in `EF0`. -/
def EF0.iffOrTopR {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeOr φ fregeTop) fregeTop) coreC :=
  EF0.inst hyps (fregeIff (fregeOr φ fregeTop) fregeTop) schIffOrTopR (fun _ => φ) rfl

/-- Left `⊤` elimination in `fregeAnd` in `EF0`. -/
def EF0.iffAndTopL {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeAnd fregeTop φ) φ) coreC :=
  EF0.inst hyps (fregeIff (fregeAnd fregeTop φ) φ) schIffAndTopL (fun _ => φ) rfl

/-- Right `⊤` elimination in `fregeAnd` in `EF0`. -/
def EF0.iffAndTopR {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeAnd φ fregeTop) φ) coreC :=
  EF0.inst hyps (fregeIff (fregeAnd φ fregeTop) φ) schIffAndTopR (fun _ => φ) rfl

/-- Left `⊥` absorption in `fregeAnd` in `EF0`. -/
def EF0.iffAndBotL {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeAnd .falsum φ) .falsum) coreC :=
  EF0.inst hyps (fregeIff (fregeAnd .falsum φ) .falsum) schIffAndBotL (fun _ => φ) rfl

/-- Right `⊥` absorption in `fregeAnd` in `EF0`. -/
def EF0.iffAndBotR {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeAnd φ .falsum) .falsum) coreC :=
  EF0.inst hyps (fregeIff (fregeAnd φ .falsum) .falsum) schIffAndBotR (fun _ => φ) rfl

/-- Self-biconditional reduction `(φ ↔ φ) ↔ ⊤` in `EF0`. -/
def EF0.iffSelfTop {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    EF0 hyps (fregeIff (fregeIff φ φ) fregeTop) coreC :=
  EF0.inst hyps (fregeIff (fregeIff φ φ) fregeTop) schIffSelfTop (fun _ => φ) rfl

/-- Reduction of `muxF c t e` to `t` when `c` is derivable in `EF0`. -/
def EF0.muxTrue {n : Nat} {hyps : List (FregeFormula n)} {c : FregeFormula n}
    (t e : FregeFormula n) {b : Nat} (dc : EF0 hyps c b) :
    EF0 hyps (fregeIff (muxF c t e) t) (b + 4 * coreC + 1) :=
  (EF0.mp dc (EF0.inst hyps (c.imp (fregeIff (muxF c t e) t))
    schMuxTrue (sub3 c t e) rfl)).le (by omega)

/-- Reduction of `muxF c t e` to `e` when `¬c` is derivable in `EF0`. -/
def EF0.muxFalse {n : Nat} {hyps : List (FregeFormula n)} {c : FregeFormula n}
    (t e : FregeFormula n) {b : Nat} (dnc : EF0 hyps c.neg b) :
    EF0 hyps (fregeIff (muxF c t e) e) (b + 4 * coreC + 1) :=
  (EF0.mp dnc (EF0.inst hyps (c.neg.imp (fregeIff (muxF c t e) e))
    schMuxFalse (sub3 c t e) rfl)).le (by omega)

/-- Implication conjunction introduction `(a → b) → (c → d) → ((a ∧ c) → (b ∧ d))` in `EF0`. -/
def EF0.impAnd {n : Nat} {hyps : List (FregeFormula n)} {a b c d : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps (a.imp b) b₁) (d₂ : EF0 hyps (c.imp d) b₂) :
    EF0 hyps ((fregeAnd a c).imp (fregeAnd b d)) (b₁ + b₂ + 20 * coreC + 2) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.inst hyps
    ((a.imp b).imp ((c.imp d).imp ((fregeAnd a c).imp (fregeAnd b d))))
    schImpAndPair (sub4 a b c d) rfl))).le (by omega)

/-- Post-composition in consequent `(a → (b → c)) → (d → b) → (a → (d → c))` in `EF0`. -/
def EF0.impPost {n : Nat} {hyps : List (FregeFormula n)} {a b c d : FregeFormula n} {b₁ b₂ : Nat}
    (d₁ : EF0 hyps (a.imp (b.imp c)) b₁) (d₂ : EF0 hyps (d.imp b) b₂) :
    EF0 hyps (a.imp (d.imp c)) (b₁ + b₂ + 20 * coreC + 2) :=
  (EF0.mp d₂ (EF0.mp d₁ (EF0.inst hyps
    ((a.imp (b.imp c)).imp ((d.imp b).imp (a.imp (d.imp c))))
    schImpPost (sub4 a b c d) rfl))).le (by omega)

/-- Binary conjunction lifting `(a₁ → a₂ → a₃) → (b₁ → b₂ → b₃) → ((a₁ ∧ b₁) → (a₂ ∧ b₂) → (a₃ ∧ b₃))`. -/
def EF0.imp2And {n : Nat} {hyps : List (FregeFormula n)}
    {a₁ a₂ a₃ b₁' b₂' b₃ : FregeFormula n} {k₁ k₂ : Nat}
    (d₁ : EF0 hyps (a₁.imp (a₂.imp a₃)) k₁) (d₂ : EF0 hyps (b₁'.imp (b₂'.imp b₃)) k₂) :
    EF0 hyps ((fregeAnd a₁ b₁').imp ((fregeAnd a₂ b₂').imp (fregeAnd a₃ b₃)))
      (k₁ + k₂ + 69 * coreC) :=
  let P := fregeAnd a₁ b₁'
  let Q := fregeAnd a₂ b₂'
  let pEL : EF0 hyps (P.imp a₁) coreC := EF0.inst hyps (P.imp a₁) schAndEL (sub2 a₁ b₁') rfl
  let pER : EF0 hyps (P.imp b₁') coreC := EF0.inst hyps (P.imp b₁') schAndER (sub2 a₁ b₁') rfl
  let qEL : EF0 hyps (Q.imp a₂) coreC := EF0.inst hyps (Q.imp a₂) schAndEL (sub2 a₂ b₂') rfl
  let qER : EF0 hyps (Q.imp b₂') coreC := EF0.inst hyps (Q.imp b₂') schAndER (sub2 a₂ b₂') rfl
  let dA := EF0.impPost (EF0.impTrans pEL d₁) qEL
  let dB := EF0.impPost (EF0.impTrans pER d₂) qER
  have hcore : 100 ≤ coreC := by decide
  (EF0.mp dB (EF0.mp dA (EF0.inst hyps
    ((P.imp (Q.imp a₃)).imp ((P.imp (Q.imp b₃)).imp (P.imp (Q.imp (fregeAnd a₃ b₃)))))
    schPairImp2 (sub4 P Q a₃ b₃) rfl))).le (by omega)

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
def pv1FuncCircuit_hasGates : ∀ {k M : Nat} (f : PV1Func false k) (w : Nat)
    {hyps : List (FregeFormula M)} {inF inNeg : Fin (k * w) → FregeFormula M}
    {g : Nat → FregeFormula M},
    HasGates hyps (pv1FuncCircuit f w).gates inF inNeg g →
    PV1FuncEFSpec f w hyps inF inNeg g
  | _, _, .zero k, w, _, inF, inNeg, g, _ => ⟨fun j => by
      dsimp only [outVecF, pv1FuncCircuit, pv1FuncCore]
      erw [castMultiOut_get_output]; rw [toMultiCircuit_get_output]; rfl⟩
  | _, _, .proj i, w, _, inF, inNeg, g, _ => ⟨fun j => by
      dsimp only [outVecF, pv1FuncCircuit, pv1FuncCore]
      erw [castMultiOut_get_output]; rw [toMultiCircuit_get_output, wireFormula_padSemWire]; rfl⟩
  | _, _, .s0, w, _, inF, inNeg, g, _ => ⟨fun j => by
      dsimp only [outVecF, pv1FuncCircuit, pv1FuncCore]
      erw [castMultiOut_get_output]; rw [toMultiCircuit_get_output]
      cases hj : j.val with
      | zero => simp only [Fin.val_cast, hj]; rfl
      | succ r => simp only [Fin.val_cast, hj]; exact wireFormula_padSemWire inF inNeg g _ r⟩
  | _, _, .s1, w, _, inF, inNeg, g, _ => ⟨fun j => by
      dsimp only [outVecF, pv1FuncCircuit, pv1FuncCore]
      erw [castMultiOut_get_output]; rw [toMultiCircuit_get_output]
      cases hj : j.val with
      | zero => simp only [Fin.val_cast, hj]; rfl
      | succ r => simp only [Fin.val_cast, hj]; exact wireFormula_padSemWire inF inNeg g _ r⟩
  | _, _, .half, w, _, inF, inNeg, g, _ => ⟨fun j => by
      dsimp only [outVecF, pv1FuncCircuit, pv1FuncCore]
      erw [castMultiOut_get_output]; rw [toMultiCircuit_get_output, wireFormula_padSemWire]; rfl⟩
  | _, _, .smash, w, hyps, inF, inNeg, g, h => fun j => by
      dsimp only [PV1FuncEFSpec, outVecF, pv1FuncCircuit, pv1FuncCore] at h ⊢
      have hs := (smashCircuit w).2.2 (HasGates.ofCastMultiOut h) (j.cast (by simp [lenPoly, PolyBound.eval]))
      have h0 : (fun i : Fin w => inF ⟨i.val, by omega⟩) = argVecF inF ⟨0, by omega⟩ :=
        funext fun i => by dsimp only [argVecF]; congr 1; exact Fin.ext (by simp)
      have h1 : (fun i : Fin w => inF ⟨w + i.val, by omega⟩) = argVecF inF ⟨1, by omega⟩ :=
        funext fun i => by dsimp only [argVecF]; congr 1; exact Fin.ext (by simp)
      exact hs.retype _ (by erw [castMultiOut_get_output]; simp only [Fin.val_cast, h0, h1]; rfl)
  | _, _, .cond, w, hyps, inF, inNeg, g, h => fun j => by
      dsimp only [PV1FuncEFSpec, outVecF, pv1FuncCircuit, pv1FuncCore] at h ⊢
      have hc := (condFuncCircuit w).2.2 (HasGates.ofCastMultiOut h) (j.cast (by simp [lenPoly, PolyBound.eval_id]))
      refine hc.retype _ ?_
      erw [castMultiOut_get_output]; simp only [Fin.val_cast]
  | _, _, .eqB, w, hyps, inF, inNeg, g, h => by
      dsimp only [PV1FuncEFSpec, pv1FuncCircuit, pv1FuncCore] at h ⊢
      have hspec := (eqBFuncCircuit w).2.2 (HasGates.ofCastMultiOut h)
      refine ⟨hspec.1.retype _ ?_, outVecF_cast_const_false hspec.2⟩
      dsimp only [outVecF]; erw [castMultiOut_get_output]; dsimp only [vecEqFormula]; rw [Nat.max_self]
      exact congrArg (fun i => fregeIff (wireFormula inF inNeg g ((eqBFuncCircuit w).1.outputs.get i))
        (vecEqF (argVecF inF ⟨0, by omega⟩) (argVecF inF ⟨1, by omega⟩) w)) (Fin.ext (by simp))
  | _, _, .leB, w, hyps, inF, inNeg, g, h => by
      dsimp only [PV1FuncEFSpec, pv1FuncCircuit, pv1FuncCore] at h ⊢
      have hspec := (leBFuncCircuit w).2.2 (HasGates.ofCastMultiOut h)
      refine ⟨hspec.1.retype _ ?_, outVecF_cast_const_false hspec.2⟩
      dsimp only [outVecF]; erw [castMultiOut_get_output]; rfl
  | _, _, .comp gF hsF, w, hyps, inF, inNeg, g, h => by
      dsimp only [PV1FuncEFSpec, outVecF, pv1FuncCircuit, pv1FuncCore] at h ⊢
      let wMid := (maxPolyFin (fun j => lenPoly (hsF j))).eval w
      let cc := compFuncCircuit (fun j => (pv1FuncCore (hsF j) w).1)
        (fun j => (pv1FuncCore (hsF j) w).2) (pv1FuncCore gF wMid).1 (pv1FuncCore gF wMid).2
        (fun j => le_eval_maxPolyFin (fun r => lenPoly (hsF r)) j w)
        (PolyBound.le_eval_comp (lenPoly gF) (maxPolyFin (fun r => lenPoly (hsF r))) w)
      have hcc := cc.2.2.2.2.2 h
      exact ⟨cc.2.1, hcc.1, hcc.2.1, hcc.2.2⟩
  | _, _, .lrn base step0 step1 bound, w, hyps, inF, inNeg, g, h => by
      dsimp only [PV1FuncEFSpec, outVecF, pv1FuncCircuit, pv1FuncCore] at h ⊢
      let wOutP := (lenPoly base).max (lenPoly bound)
      let wStP := PolyBound.id.max wOutP
      let lc := lrnFuncCircuit (pv1FuncCore base w).1 (pv1FuncCore base w).2
        (pv1FuncCore step0 (wStP.eval w)).1 (pv1FuncCore step0 (wStP.eval w)).2
        (pv1FuncCore step1 (wStP.eval w)).1 (pv1FuncCore step1 (wStP.eval w)).2
        (pv1FuncCore bound w).1 (pv1FuncCore bound w).2
        (PolyBound.le_eval_max_left (lenPoly base) (lenPoly bound) w)
        (PolyBound.le_eval_max_right (lenPoly base) (lenPoly bound) w)
        (Nat.le_trans (Nat.le_succ w)
          (by simpa only [PolyBound.eval_id] using PolyBound.le_eval_max_left PolyBound.id wOutP w))
        (PolyBound.le_eval_max_right PolyBound.id wOutP w)
      have hlc := lc.2.2.2.2.2 h
      exact ⟨lc.2.1, hlc.1, hlc.2.1, hlc.2.2.1, hlc.2.2.2⟩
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

/-- Extract the structural `HasGates` witness `QFHasGates` from `HasGates` on `qfCircuit n φ`. -/
def qfCircuit_hasGates {ctx M : Nat} (n : Nat) : ∀ (φ : PV1QFFormula false ctx)
    {hyps : List (FregeFormula M)} {inF inNeg : Fin (ctx * n) → FregeFormula M}
    {g : Nat → FregeFormula M},
    HasGates hyps (qfCircuit n φ).gates inF inNeg g →
    QFHasGates n φ hyps inF inNeg g
  | .bot, _, _, _, _, _ => ⟨by dsimp only [outVecF, qfCircuit, qfCore]; rw [toMultiCircuit_get_output]; rfl⟩
  | .top, _, _, _, _, _ => ⟨by dsimp only [outVecF, qfCircuit, qfCore]; rw [toMultiCircuit_get_output]; rfl⟩
  | .eq t₁ t₂, hyps, inF, inNeg, g, h => by
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let s1 := mkSub b0 inW (pv1FuncCircuit t₁.toFunc n) (pv1FuncCircuit_spec t₁.toFunc n).1
      let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref)
        (pv1FuncCircuit t₂.toFunc n) (pv1FuncCircuit_spec t₂.toFunc n).1
      let w1 := (lenPoly t₁.toFunc).eval n; let w2 := (lenPoly t₂.toFunc).eval n
      let eqC := vecEqCircuit w1 w2
      let eqIn : Fin (w1 + w2) → SemWire s2.builder := fun idx =>
        if h0 : idx.val < w1 then (s1.outs ⟨idx.val, h0⟩).lift s2.pref
        else s2.outs ⟨idx.val - w1, by omega⟩
      let sEq := mkSub s2.builder eqIn eqC.1 eqC.2.1.1
      change HasGates hyps (toMultiCircuit (K := 1) sEq.builder
        (fun _ => sEq.outs ⟨0, Nat.one_pos⟩)).gates inF inNeg g at h
      have hsEq := h.ofMkSub eqC.2.1.1
      obtain ⟨h1, h2, ho1, ho2⟩ := qfPairSubHasGates inW
        (pv1FuncCircuit t₁.toFunc n) (pv1FuncCircuit_spec t₁.toFunc n).1
        (pv1FuncCircuit t₂.toFunc n) (pv1FuncCircuit_spec t₂.toFunc n).1 rfl
        (h.ofPrefix sEq.pref)
      refine ⟨b0.gates.length, s1.builder.gates.length, h1, h2, ?_⟩
      change EF0 hyps (fregeIff (outVecF (toMultiCircuit (K := 1) sEq.builder
        (fun _ => sEq.outs ⟨0, Nat.one_pos⟩)) inF inNeg g ⟨0, Nat.one_pos⟩) _) _
      dsimp only [outVecF]
      rw [toMultiCircuit_get_output, hsEq.2 ⟨0, Nat.one_pos⟩]
      refine (eqC.2.2 hsEq.1).retype _ ?_
      have hL : (fun i : Fin w1 => wireFormula inF inNeg g (eqIn ⟨i.val, by omega⟩).wire) =
          outVecF (pv1FuncCircuit t₁.toFunc n) inF
            (fun v => g (b0.gates.length + v.val)) (fun idx => g (b0.gates.length + ctx * n + idx)) := by
        funext i; have hlt : i.val < w1 := i.isLt
        simpa [eqIn, hlt] using ho1 i
      have hR : (fun i : Fin w2 => wireFormula inF inNeg g (eqIn ⟨w1 + i.val, by omega⟩).wire) =
          outVecF (pv1FuncCircuit t₂.toFunc n) inF
            (fun v => g (s1.builder.gates.length + v.val))
            (fun idx => g (s1.builder.gates.length + ctx * n + idx)) := by
        funext i; have hnl : ¬(w1 + i.val < w1) := by omega
        simpa [eqIn, hnl] using ho2 i
      rw [hL, hR]; rfl
  | .le t₁ t₂, hyps, inF, inNeg, g, h => by
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let s1 := mkSub b0 inW (pv1FuncCircuit t₁.toFunc n) (pv1FuncCircuit_spec t₁.toFunc n).1
      let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref)
        (pv1FuncCircuit t₂.toFunc n) (pv1FuncCircuit_spec t₂.toFunc n).1
      let w1 := (lenPoly t₁.toFunc).eval n; let w2 := (lenPoly t₂.toFunc).eval n
      let leC := vecLeCircuit w1 w2
      let leIn : Fin (w1 + w2) → SemWire s2.builder := fun idx =>
        if h0 : idx.val < w1 then (s1.outs ⟨idx.val, h0⟩).lift s2.pref
        else s2.outs ⟨idx.val - w1, by omega⟩
      let sLe := mkSub s2.builder leIn leC.1 leC.2.1.1
      change HasGates hyps (toMultiCircuit (K := 1) sLe.builder
        (fun _ => sLe.outs ⟨0, Nat.one_pos⟩)).gates inF inNeg g at h
      have hsLe := h.ofMkSub leC.2.1.1
      obtain ⟨h1, h2, ho1, ho2⟩ := qfPairSubHasGates inW
        (pv1FuncCircuit t₁.toFunc n) (pv1FuncCircuit_spec t₁.toFunc n).1
        (pv1FuncCircuit t₂.toFunc n) (pv1FuncCircuit_spec t₂.toFunc n).1 rfl
        (h.ofPrefix sLe.pref)
      refine ⟨b0.gates.length, s1.builder.gates.length, h1, h2, ?_⟩
      change EF0 hyps (fregeIff (outVecF (toMultiCircuit (K := 1) sLe.builder
        (fun _ => sLe.outs ⟨0, Nat.one_pos⟩)) inF inNeg g ⟨0, Nat.one_pos⟩) _) _
      dsimp only [outVecF]
      rw [toMultiCircuit_get_output, hsLe.2 ⟨0, Nat.one_pos⟩]
      refine (leC.2.2 hsLe.1).retype _ ?_
      have hL : (fun i : Fin w1 => wireFormula inF inNeg g (leIn ⟨i.val, by omega⟩).wire) =
          outVecF (pv1FuncCircuit t₁.toFunc n) inF
            (fun v => g (b0.gates.length + v.val)) (fun idx => g (b0.gates.length + ctx * n + idx)) := by
        funext i; have hlt : i.val < w1 := i.isLt
        simpa [leIn, hlt] using ho1 i
      have hR : (fun i : Fin w2 => wireFormula inF inNeg g (leIn ⟨w1 + i.val, by omega⟩).wire) =
          outVecF (pv1FuncCircuit t₂.toFunc n) inF
            (fun v => g (s1.builder.gates.length + v.val))
            (fun idx => g (s1.builder.gates.length + ctx * n + idx)) := by
        funext i; have hnl : ¬(w1 + i.val < w1) := by omega
        simpa [leIn, hnl] using ho2 i
      rw [hL, hR]; rfl
  | .neg φ, hyps, inF, inNeg, g, h => by
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let s1 := mkSub b0 inW (qfCircuit n φ) (qfCircuit_spec n φ).1
      let sn := mkNot s1.builder (s1.outs ⟨0, Nat.one_pos⟩)
      change HasGates hyps (toMultiCircuit (K := 1) sn.builder (fun _ => sn.out)).gates inF inNeg g at h
      have hn := h.mkNot_iff (s1.outs ⟨0, Nat.one_pos⟩)
      have hs1 := (h.ofPrefix sn.pref).ofMkSub (qfCircuit_spec n φ).1
      have hin1 : (fun v : Fin (ctx * n) => wireFormula inF inNeg g (inW v).wire) = inF := rfl
      rw [hin1] at hs1
      refine ⟨b0.gates.length, hs1.1, ?_⟩
      change EF0 hyps (fregeIff (outVecF (toMultiCircuit (K := 1) sn.builder (fun _ => sn.out))
        inF inNeg g ⟨0, Nat.one_pos⟩) _) _
      dsimp only [outVecF]
      rw [toMultiCircuit_get_output]; exact hn.retype _ (by rw [hs1.2 ⟨0, Nat.one_pos⟩])
  | .conj φ ψ, hyps, inF, inNeg, g, h => by
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let s1 := mkSub b0 inW (qfCircuit n φ) (qfCircuit_spec n φ).1
      let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref)
        (qfCircuit n ψ) (qfCircuit_spec n ψ).1
      let sa := mkAnd s2.builder ((s1.outs ⟨0, Nat.one_pos⟩).lift s2.pref) (s2.outs ⟨0, Nat.one_pos⟩)
      change HasGates hyps (toMultiCircuit (K := 1) sa.builder (fun _ => sa.out)).gates inF inNeg g at h
      have ha := h.mkAnd_iff ((s1.outs ⟨0, Nat.one_pos⟩).lift s2.pref) (s2.outs ⟨0, Nat.one_pos⟩)
      obtain ⟨h1, h2, ho1, ho2⟩ := qfPairSubHasGates inW
        (qfCircuit n φ) (qfCircuit_spec n φ).1 (qfCircuit n ψ) (qfCircuit_spec n ψ).1 rfl
        (h.ofPrefix sa.pref)
      refine ⟨b0.gates.length, s1.builder.gates.length, h1, h2, ?_⟩
      change EF0 hyps (fregeIff (outVecF (toMultiCircuit (K := 1) sa.builder (fun _ => sa.out))
        inF inNeg g ⟨0, Nat.one_pos⟩) _) _
      dsimp only [outVecF] at ho1 ho2 ⊢; rw [toMultiCircuit_get_output]
      exact ha.retype _ (by rw [ho1 ⟨0, Nat.one_pos⟩, ho2 ⟨0, Nat.one_pos⟩])
  | .disj φ ψ, hyps, inF, inNeg, g, h => by
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let s1 := mkSub b0 inW (qfCircuit n φ) (qfCircuit_spec n φ).1
      let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref)
        (qfCircuit n ψ) (qfCircuit_spec n ψ).1
      let so := mkOr s2.builder ((s1.outs ⟨0, Nat.one_pos⟩).lift s2.pref) (s2.outs ⟨0, Nat.one_pos⟩)
      change HasGates hyps (toMultiCircuit (K := 1) so.builder (fun _ => so.out)).gates inF inNeg g at h
      have ho := h.mkOr_iff ((s1.outs ⟨0, Nat.one_pos⟩).lift s2.pref) (s2.outs ⟨0, Nat.one_pos⟩)
      obtain ⟨h1, h2, ho1, ho2⟩ := qfPairSubHasGates inW
        (qfCircuit n φ) (qfCircuit_spec n φ).1 (qfCircuit n ψ) (qfCircuit_spec n ψ).1 rfl
        (h.ofPrefix so.pref)
      refine ⟨b0.gates.length, s1.builder.gates.length, h1, h2, ?_⟩
      change EF0 hyps (fregeIff (outVecF (toMultiCircuit (K := 1) so.builder (fun _ => so.out))
        inF inNeg g ⟨0, Nat.one_pos⟩) _) _
      dsimp only [outVecF] at ho1 ho2 ⊢; rw [toMultiCircuit_get_output]
      exact ho.retype _ (by rw [ho1 ⟨0, Nat.one_pos⟩, ho2 ⟨0, Nat.one_pos⟩])
  | .impl φ ψ, hyps, inF, inNeg, g, h => by
      let b0 := CircuitBuilder.empty (ctx * n)
      let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 v true
      let s1 := mkSub b0 inW (qfCircuit n φ) (qfCircuit_spec n φ).1
      let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref)
        (qfCircuit n ψ) (qfCircuit_spec n ψ).1
      let sn := mkNot s2.builder ((s1.outs ⟨0, Nat.one_pos⟩).lift s2.pref)
      let so := mkOr sn.builder sn.out ((s2.outs ⟨0, Nat.one_pos⟩).lift sn.pref)
      change HasGates hyps (toMultiCircuit (K := 1) so.builder (fun _ => so.out)).gates inF inNeg g at h
      have ho := h.mkOr_iff sn.out ((s2.outs ⟨0, Nat.one_pos⟩).lift sn.pref)
      have hn := (h.ofPrefix so.pref).mkNot_iff ((s1.outs ⟨0, Nat.one_pos⟩).lift s2.pref)
      obtain ⟨h1, h2, ho1, ho2⟩ := qfPairSubHasGates inW
        (qfCircuit n φ) (qfCircuit_spec n φ).1 (qfCircuit n ψ) (qfCircuit_spec n ψ).1 rfl
        ((h.ofPrefix so.pref).ofPrefix sn.pref)
      refine ⟨b0.gates.length, s1.builder.gates.length, h1, h2, ?_⟩
      let o1 := outVecF (qfCircuit n φ) inF (fun v => g (b0.gates.length + v.val))
        (fun idx => g (b0.gates.length + ctx * n + idx)) ⟨0, Nat.one_pos⟩
      let o2 := outVecF (qfCircuit n ψ) inF (fun v => g (s1.builder.gates.length + v.val))
        (fun idx => g (s1.builder.gates.length + ctx * n + idx)) ⟨0, Nat.one_pos⟩
      let hd1 := EF0.iffIntro (EF0.inst hyps (o1.neg.neg.imp o1) schNotNotE (fun _ => o1) rfl)
        (EF0.inst hyps (o1.imp o1.neg.neg) schNotNotI (fun _ => o1) rfl)
      have hcore : 100 ≤ coreC := by decide
      change EF0 hyps (fregeIff (outVecF (toMultiCircuit (K := 1) so.builder (fun _ => so.out))
        inF inNeg g ⟨0, Nat.one_pos⟩) _) _
      dsimp only [outVecF]; rw [toMultiCircuit_get_output]
      exact (EF0.iffTrans ((EF0.iffTrans ho (EF0.iffOr hn (EF0.iffRefl hyps _))).retype _ (by
        have hso1 : wireFormula inF inNeg g ((s1.outs ⟨0, Nat.one_pos⟩).lift s2.pref).wire = o1 :=
          ho1 ⟨0, Nat.one_pos⟩
        have hso2 : wireFormula inF inNeg g ((s2.outs ⟨0, Nat.one_pos⟩).lift sn.pref).wire = o2 :=
          ho2 ⟨0, Nat.one_pos⟩
        rw [hso1, hso2]; rfl))
        (EF0.iffImp hd1 (EF0.iffRefl hyps o2))).le (by omega)

end PNP.PV1ToExtendedFregeAxioms
