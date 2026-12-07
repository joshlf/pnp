import PNP.S12ToG1StarBasicAxioms

/-!
# `PV₁` Conditional, Comparison, Composition & Shifted `compileLRN` Machinery (`S12ToG1StarBussBasic`)

This module develops the non-recurrence `PV₁` defining equations and the 10-width shifted
`compileLRNLoop` congruence infrastructure in tree-like quantified Frege `G_1^*`
(Krajíček and Pudlák 1990; Krajíček 1995, Ch. 9):

1. **Section 1 — Defining Equations for `condNz`, `eqB`, `leB`, `comp`, and `lrnBase`:**
   - Uniform polynomial-size `G_1^*` derivations of `condNz`, `eqBTrue`, `eqBFalse`, `leBTrue`,
     `leBFalse`, `compAx`, and `lrnBase`.
2. **Section 2 — Shifted `compileLRNLoop` Congruence, Parity LSB Extraction & `minTerm` Bridge:**
   - 10-width shifted `g0StarB_compileLRNStep_shift` and `g0StarB_compileLRNLoop_half_shift`,
     `g0StarB_even_lsb_bot`, `g0StarB_odd_lsb_true`, `g0StarB_extract_par_lsb`,
     `g1StarB_proveImpConjNegEqParEqR`, and `g0StarB_addBvMin_eq_minTerm`.
   (`lrnStepEven`, `lrnStepOdd`, `PV1EqAxData`, `succFunc`, `bitLenFunc`, and all 15 `BussBasicAx`
   axioms follow in `PNP.S12ToG1StarBussAxioms`.)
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

/-! ## Section 1: Remaining `PV1EqAx` Defining Equations (`condNz`, `eqB`, `leB`, `comp`, `lrn`) -/

/-- Weaken `E ++ Γ₁` to `E ++ Γ₂` with `polyCost` measured over `Γ₂` (instead of `E ++ Γ₂`). -/
def GStarBounded.weakenSubLPolyBase {r : Nat} {Γ₁ Γ₂ E Δ : List QForm} {B K Q : Nat}
    (hSub : ∀ a ∈ Γ₁, a ∈ Γ₂) (hLen : Γ₁.length ≤ Γ₂.length) (hSz : qListSize Γ₁ ≤ qListSize Γ₂)
    (hK : E.length ≤ K) (hQ : qListSize E ≤ Q)
    (d : GStarBounded r (E ++ Γ₁) Δ B) :
    GStarBounded r (E ++ Γ₂) Δ (B + polyCost (32 + K + Q) Γ₂ Δ) := by
  let d1 := d.weakenSubLPoly hSub hLen hSz
  refine d1.mono (Nat.add_le_add_left ?_ B)
  have h0 := polyCost_ext (P₁ := 32) (P₂ := 32 + K + Q) (K := K) (Q := Q) Γ₂ Δ E []
    (by simp only [List.length_nil]; omega) (by simp only [qListSize]; omega)
    (by omega) (by omega)
  simp only [List.nil_append] at h0
  exact Nat.le_trans h0 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- Shift `B + polyCost P (A :: Γ) Δ` to `B + polyCost (P + 1 + QSz) Γ Δ` when `qSize A ≤ QSz`. -/
def GStarBounded.dropConsCostL {r : Nat} {Γ Δ : List QForm} {B P QSz : Nat}
    (A : QForm) (hQ : qSize A ≤ QSz)
    (d : GStarBounded r (A :: Γ) Δ (B + polyCost P (A :: Γ) Δ)) :
    GStarBounded r (A :: Γ) Δ (B + polyCost (P + 1 + QSz) Γ Δ) := by
  refine d.mono (Nat.add_le_add_left ?_ B)
  have h0 := polyCost_ext (P₁ := P) (P₂ := P + 1 + QSz) (K := 1) (Q := QSz) Γ Δ [A] []
    (by simp) (by simp only [qListSize]; omega) (by omega) (by omega)
  simp only [List.nil_append, List.cons_append] at h0
  exact Nat.le_trans h0 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- Pull a formula `A` from behind `E` to the head of `E ++ (A :: Γ)` in `G_r^*`. -/
def GStarBounded.pullMidLPoly {r : Nat} (E : List QForm) (A : QForm) {Γ Δ : List QForm} {P : Nat}
    (d : GStarBounded r (A :: (E ++ Γ)) Δ (polyCost P (A :: (E ++ Γ)) Δ)) :
    GStarBounded r (E ++ (A :: Γ)) Δ (polyCost (P + 33) (E ++ (A :: Γ)) Δ) := by
  have hLen : (A :: (E ++ Γ)).length = (E ++ (A :: Γ)).length := by
    simp only [List.length_cons, List.length_append]; omega
  have hSeq : seqSize (A :: (E ++ Γ)) Δ = seqSize (E ++ (A :: Γ)) Δ := by
    simp only [seqSize, qListSize_append, qListSize]; omega
  have hEqCost : polyCost P (A :: (E ++ Γ)) Δ = polyCost P (E ++ (A :: Γ)) Δ := by
    dsimp only [polyCost]; rw [hLen, hSeq]
  let dSub := (d.mono (Nat.le_of_eq hEqCost)).subsetPoly (Γ₂ := E ++ (A :: Γ)) (Δ₂ := Δ)
    (K := 0) (Q := 0)
    (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | hRest
      · exact List.mem_append_right _ List.mem_cons_self
      · rcases List.mem_append.mp hRest with hE | hG
        · exact List.mem_append_left _ hE
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hG))
    (fun _ h => h)
    (by omega) (by omega)
  exact (dSub.mono (polyCost_add_self (E ++ (A :: Γ)) Δ)).mono
    (polyCost_mono (by omega) (E ++ (A :: Γ)) Δ)

/-- Polynomial `pBody` for `condNz`. -/
def condNzBodyPoly {ctx : Nat} (c t e : PV1Term false ctx) : PolyBound :=
  let wc2 := (termBitPoly c).add (PolyBound.const 2)
  let wte := ((termBitPoly t).max (termBitPoly e)).add (PolyBound.const 2)
  (((termCongrPoly c).add (termCongrPoly t)).add
    (((PolyBound.const 20000).mul (wc2.mul wc2)).add ((PolyBound.const 20000).mul wte))).add
    (PolyBound.const 80000)

/-- Pure `Nat` budget helper for `g0StarB_condNz_bvEq` (zero `PolyBound.eval` terms in `omega`). -/
theorem condNz_pure_arith (Wc Wmax Wt Pc Pt Bc Bte A0 A1 A2 Out : Nat)
    (hWc : Wc ≤ Bc) (hWmax : Wmax ≤ Bte) (hWt : Wt ≤ Wmax)
    (h0 : Pc + Pt ≤ A0)
    (h1 : (20000 + 1) * ((Bc + (2 + 1)) * (Bc + (2 + 1))) + (20000 + 1) * (Bte + (2 + 1)) ≤ A1)
    (h2 : A0 + A1 ≤ A2) (h3 : A2 + (80000 + 1) ≤ Out) :
    Pc + (((Wc + 1) * (Wc + 1) * 17000 + (Wmax + 1) * 12000 + 50000) + Pt +
      Wmax * 4320 + 24 * Wmax + 16 * Wt + 4500 + 32) + 8 * Wc ≤ Out := by
  have hmC : (Wc + 1) * (Wc + 1) * 17000 + 8 * Wc ≤
      (20000 + 1) * ((Bc + (2 + 1)) * (Bc + (2 + 1))) := by
    have hSq : Wc + 1 ≤ (Wc + 1) * (Wc + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have h8 : 8 * Wc ≤ (Wc + 1) * (Wc + 1) * 10 :=
      Nat.le_trans (by omega : 8 * Wc ≤ (Wc + 1) * 10) (Nat.mul_le_mul_right 10 hSq)
    have hA : (Wc + 1) * (Wc + 1) * 17000 + 8 * Wc ≤ (Wc + 1) * (Wc + 1) * 17010 := by
      have heq : (Wc + 1) * (Wc + 1) * 17000 + (Wc + 1) * (Wc + 1) * 10 =
          (Wc + 1) * (Wc + 1) * 17010 := by rw [← Nat.mul_add]
      rw [← heq]
      exact Nat.add_le_add_left h8 _
    have hB : (Wc + 1) * (Wc + 1) ≤ (Bc + (2 + 1)) * (Bc + (2 + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_comm ((Wc + 1) * (Wc + 1)) 17010] at hA
    exact Nat.le_trans hA (Nat.mul_le_mul (by decide) hB)
  have hmW : (Wmax + 1) * 12000 + Wmax * 4320 + 24 * Wmax + 16 * Wt ≤
      (20000 + 1) * (Bte + (2 + 1)) := by
    have h16 : 16 * Wt ≤ 16 * Wmax := Nat.mul_le_mul_left 16 hWt
    have hA : (Wmax + 1) * 12000 + Wmax * 4320 + 24 * Wmax + 16 * Wmax ≤
        (Wmax + 1) * 18000 := by
      have hL : (Wmax + 1) * 12000 + Wmax * 4320 + 24 * Wmax + 16 * Wmax =
          Wmax * (12000 + 4320 + 24 + 16) + 12000 := by
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_comm 24 Wmax, Nat.mul_comm 16 Wmax]
        ac_rfl
      have hR : (Wmax + 1) * 18000 = Wmax * 18000 + 18000 := by
        simp only [Nat.add_mul, Nat.one_mul]
      rw [hL, hR]
      exact Nat.add_le_add (Nat.mul_le_mul_left Wmax (by decide)) (by decide)
    have hA' := Nat.le_trans (Nat.add_le_add_left h16 _) hA
    rw [Nat.mul_comm (Wmax + 1) 18000] at hA'
    exact Nat.le_trans hA' (Nat.mul_le_mul (by decide : 18000 ≤ 20000 + 1) (by omega))
  have hSum := Nat.le_trans (Nat.add_le_add hmC hmW) h1
  have hEq : Pc + (((Wc + 1) * (Wc + 1) * 17000 + (Wmax + 1) * 12000 + 50000) + Pt +
      Wmax * 4320 + 24 * Wmax + 16 * Wt + 4500 + 32) + 8 * Wc =
      ((Pc + Pt) + (((Wc + 1) * (Wc + 1) * 17000 + 8 * Wc) +
        ((Wmax + 1) * 12000 + Wmax * 4320 + 24 * Wmax + 16 * Wt))) +
        (50000 + 4500 + 32) := by ac_rfl
  rw [hEq]
  exact Nat.le_trans
    (Nat.add_le_add (Nat.le_trans (Nat.add_le_add h0 hSum) h2) (by decide)) h3

/-- `G_0^*` false-branch selector rule for `compileFunc cR .cond` over opaque input wires `inW`. -/
def g0StarB_condNz_wires {cL cTotL cR cTotR : QCircuit} {Wc : Nat} {ws : Fin 3 → Nat}
    {uCL : Fin Wc → Nat} {v0 : Fin 0 → Nat}
    {huL : ∀ j, uCL j < cL.size} {hv0 : ∀ j, v0 j < cL.size}
    (inW : ∀ j, Fin (ws j) → Nat) (hin : ∀ j k, inW j k < cR.size)
    (hWc : Wc = ws 0)
    (eEqL : (addBvEqFlex cL uCL v0 huL hv0).circuit.Extends cTotL)
    (eCond : (compileFunc cR .cond inW hin).circuit.Extends cTotR)
    {bL bR : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hNotEq : .neg (.fvar (bL + (addBvEqFlex cL uCL v0 huL hv0).wire)) ∈ Γ)
    (hDefL : ∀ φ ∈ circuitDefList cTotL bL, φ ∈ Γ)
    (hDefR : ∀ φ ∈ circuitDefList cTotR bR, φ ∈ Γ)
    (hCEq : ∀ k < Nat.max Wc (ws 0),
      bvBitEq (circuitBitVec bL uCL) (circuitBitVec bR (inW 0)) k ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec bR (compileFunc cR .cond inW hin).wires)
        (circuitBitVec bR (inW 1)) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((Wc + 1) * (Wc + 1) * 17000 +
        (Nat.max (ws 1) (ws 2) + 1) * 12000 + 50000) Γ Δ) := by
  let rZ := addIsZero cR (inW 0) (hin 0)
  let hs := cR.size_le_of_extends (cR.extends_of_logicExtends rZ.ext)
  let Wmax := Nat.max (ws 1) (ws 2)
  let rI := addBvIte rZ.circuit Wmax rZ.wire (inW 2) (inW 1) rZ.lt
    (fun j => Nat.lt_of_lt_of_le (hin 2 j) hs) (fun j => Nat.lt_of_lt_of_le (hin 1 j) hs)
  have eI : rI.circuit.Extends cTotR := eCond
  have eZ : rZ.circuit.Extends cTotR :=
    rZ.circuit.extends_trans (rZ.circuit.extends_of_logicExtends rI.ext) eI
  let nzF := QForm.neg (.fvar (bR + rZ.wire))
  let dNotZ := g0StarB_notIsZero_of_notEqZero hWc eEqL eZ (Γ := Γ) (Δ := Δ)
    hDefL hDefR hNotEq hCEq
  let dW := dCont.weakenMidLPoly nzF (K := Wmax) (Q := Wmax * 7)
    (by
      simp only [bvEqList, bvEqListN, accumList_length]
      exact Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_max_left _ _⟩)
    (by
      have hq := qListSize_accumList_le
        (bvBitEq (circuitBitVec bR rI.wires) (circuitBitVec bR (inW 1))) 7
        (Nat.max Wmax (ws 1))
        (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec bR _)
          (bitVecAtom_circuitBitVec bR _) k))
      have hm : Nat.max Wmax (ws 1) ≤ Wmax :=
        Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_max_left _ _⟩
      dsimp only [bvEqList, bvEqListN]
      exact Nat.le_trans hq (Nat.mul_le_mul_right 7 hm))
  let dI := (g0StarB_addBvIte_false (Nat.le_max_left (ws 1) (ws 2)) eI _
    (fun _ h => List.mem_cons_of_mem _ (hDefR _ h)) List.mem_cons_self dW).mono
    ((Nat.add_assoc BCont _ _).le.trans
      (Nat.add_le_add_left (polyCost_add_self (nzF :: Γ) Δ) BCont))
  let dCut := g0StarB_cut_single_cont nzF 2 rfl (by dsimp only [nzF, qSize]; decide) dNotZ dI
  exact dCut.mono (Nat.add_le_add_left (polyCost_mono (by
    have hLin : ∀ Z : Nat, (Z + 30000) + ((32 + Wmax + Wmax * 7) + ((Wmax + 1) * 10500 + 10500)) +
        2 + 6 ≤ Z + (Wmax + 1) * 12000 + 50000 := by
      intro Z; omega
    exact hLin ((Wc + 1) * (Wc + 1) * 17000)) Γ Δ) BCont)

/-- `compileFunc cR .cond` extends `cR`. -/
theorem compileFunc_cond_extends {cR cTot : QCircuit} {ws : Fin 3 → Nat}
    (inW : ∀ j, Fin (ws j) → Nat) (hin : ∀ j k, inW j k < cR.size)
    (eCond : (compileFunc cR .cond inW hin).circuit.Extends cTot) :
    cR.Extends cTot := by
  let rZ := addIsZero cR (inW 0) (hin 0)
  let hs := cR.size_le_of_extends (cR.extends_of_logicExtends rZ.ext)
  let rI := addBvIte rZ.circuit (Nat.max (ws 1) (ws 2)) rZ.wire (inW 2) (inW 1) rZ.lt
    (fun j => Nat.lt_of_lt_of_le (hin 2 j) hs) (fun j => Nat.lt_of_lt_of_le (hin 1 j) hs)
  exact cR.extends_trans (cR.extends_of_logicExtends rZ.ext)
    (rZ.circuit.extends_trans (rZ.circuit.extends_of_logicExtends rI.ext) eCond)

/-- `G_0^*` bitwise equality `cond(c, t, e) = t` under `¬(c = 0)` over abstract circuits. -/
def g0StarB_condNz_bvEq {ctx : Nat} {cL cTotL c₁R c₂R cTotR : QCircuit} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (M : Nat) (hM : maxBitBound m ≤ M) (c t e : PV1Term false ctx)
    {v0 : Fin 0 → Nat} {huL : ∀ j, (compileTerm QCircuit.empty m env c).wires j < cL.size}
    {hv0 : ∀ j, v0 j < cL.size}
    (eCL : (compileTerm QCircuit.empty m env c).circuit.Extends cTotL)
    (eEqL : (addBvEqFlex cL (compileTerm QCircuit.empty m env c).wires v0 huL hv0).circuit.Extends cTotL)
    (e₁R : (compileTerm c₁R m env (condTerm c t e)).circuit.Extends cTotR)
    (e₂R : (compileTerm c₂R m env t).circuit.Extends cTotR)
    {bL bR : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hNotEq : .neg (.fvar (bL +
      (addBvEqFlex cL (compileTerm QCircuit.empty m env c).wires v0 huL hv0).wire)) ∈ Γ)
    (hDefL : ∀ φ ∈ circuitDefList cTotL bL, φ ∈ Γ)
    (hDefR : ∀ φ ∈ circuitDefList cTotR bR, φ ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec bR (compileTerm c₁R m env (condTerm c t e)).wires)
        (circuitBitVec bR (compileTerm c₂R m env t).wires) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((condNzBodyPoly c t e).eval M) Γ Δ) := by
  let step := fun (j : Fin 3) (c' : QCircuit) => compileTerm c' m env (vec3 c t e j)
  let rArgs := compileTermFam c₁R step
  have eArgs : rArgs.circuit.Extends cTotR :=
    compileFunc_cond_extends rArgs.wires rArgs.lt e₁R
  have hProj0 := compileTermFam_proj_spec c₁R step 0
  have hProj1 := compileTermFam_proj_spec c₁R step 1
  have eC₁ := (compileTerm (compileTermFam_start c₁R step 0) m env c).circuit.extends_trans hProj0.1 eArgs
  have eT₁ := (compileTerm (compileTermFam_start c₁R step 1) m env t).circuit.extends_trans hProj1.1 eArgs
  have hW0Eq : termWidth m (vec3 c t e 0) = termWidth m c := rfl
  have hW1Eq : termWidth m (vec3 c t e 1) = termWidth m t := rfl
  have hW2Eq : termWidth m (vec3 c t e 2) = termWidth m e := rfl
  have hWires0 : rArgs.wires 0 =
      (compileTerm (compileTermFam_start c₁R step 0) m env c).wires := hProj0.2
  have hWires1 : rArgs.wires 1 =
      (compileTerm (compileTermFam_start c₁R step 1) m env t).wires := hProj1.2
  let uCL := (compileTerm QCircuit.empty m env c).wires
  let Lc := bvEqList (circuitBitVec bL uCL) (circuitBitVec bR (rArgs.wires 0))
  let ΓCEq := Lc ++ Γ
  let hSubLen : Γ.length ≤ ΓCEq.length := by
    show Γ.length ≤ (Lc ++ Γ).length
    rw [List.length_append]
    exact Nat.le_add_left Γ.length Lc.length
  let hSubSz : qListSize Γ ≤ qListSize ΓCEq := by
    show qListSize Γ ≤ qListSize (Lc ++ Γ)
    rw [qListSize_append]
    exact Nat.le_add_left (qListSize Γ) (qListSize Lc)
  let Wmax := Nat.max (termWidth m (vec3 c t e 1)) (termWidth m (vec3 c t e 2))
  have hWt : termWidth m t ≤ Wmax := hW1Eq ▸ Nat.le_max_left _ _
  let dLeaf := dCont.weakenSubLPolyBase (Γ₂ := ΓCEq) (K := Wmax) (Q := Wmax * 7)
    (fun _ h => List.mem_append_right _ h) hSubLen hSubSz
    (by
      simp only [bvEqList, bvEqListN, accumList_length]
      exact Nat.max_le.mpr ⟨Nat.le_refl _, hWt⟩)
    (by
      have hq := qListSize_accumList_le
        (bvBitEq (circuitBitVec bR (compileTerm c₁R m env (condTerm c t e)).wires)
          (circuitBitVec bR (compileTerm c₂R m env t).wires)) 7
        (Nat.max Wmax (termWidth m t))
        (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec bR _)
          (bitVecAtom_circuitBitVec bR _) k))
      have hm : Nat.max Wmax (termWidth m t) ≤ Wmax := Nat.max_le.mpr ⟨Nat.le_refl _, hWt⟩
      dsimp only [bvEqList, bvEqListN]
      exact Nat.le_trans hq (Nat.mul_le_mul_right 7 hm))
  let dMid := (g0StarB_chain_bvEq
    (bitVecAtom_circuitBitVec bR (compileTerm c₁R m env (condTerm c t e)).wires)
    (bitVecAtom_circuitBitVec bR (rArgs.wires 1))
    (bitVecAtom_circuitBitVec bR (compileTerm c₂R m env t).wires)
    (fun {_} B hSub dC =>
      g0StarB_condNz_wires rArgs.wires rArgs.lt hW0Eq.symm eEqL e₁R B
        (hSub _ (List.mem_append_right _ hNotEq))
        (fun _ h => hSub _ (List.mem_append_right _ (hDefL _ h)))
        (fun _ h => hSub _ (List.mem_append_right _ (hDefR _ h)))
        (fun k hk => hSub _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
        dC)
    (fun {_} B hSub dC =>
      g0StarB_compileTerm_sameEnv_congr t env hA M hM eT₁ e₂R B
        (fun _ h => hSub _ (List.mem_append_right _ (hDefR _ h)))
        (fun _ h => hSub _ (List.mem_append_right _ (hDefR _ h)))
        (dC.castL (congrArg (fun w => bvEqList (circuitBitVec _ w) _ ++ _) hWires1)))
    dLeaf).mono ((Nat.add_assoc BCont _ _).le.trans
      (Nat.add_le_add_left (polyCost_add_self ΓCEq Δ) BCont))
  let dAll := g0StarB_seq_bvEq
    (bitVecAtom_circuitBitVec bL uCL)
    (bitVecAtom_circuitBitVec bR (rArgs.wires 0))
    (fun B dB =>
      g0StarB_compileTerm_sameEnv_congr c env hA M hM eCL eC₁ B hDefL hDefR
        (dB.castL (congrArg (fun w => bvEqList _ (circuitBitVec _ w) ++ _) hWires0)))
    dMid
  refine dAll.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ Δ) BCont)
  have hWc : termWidth m c ≤ (termBitPoly c).eval M :=
    Nat.le_trans (termWidth_le_poly m c) ((termBitPoly c).eval_mono hM)
  have hWmax : Wmax ≤ ((termBitPoly t).max (termBitPoly e)).eval M := by
    dsimp only [Wmax]; rw [hW1Eq, hW2Eq]
    exact Nat.max_le.mpr
      ⟨Nat.le_trans (termWidth_le_poly m t)
        (Nat.le_trans ((termBitPoly t).eval_mono hM) (PolyBound.le_eval_max_left _ _ M)),
       Nat.le_trans (termWidth_le_poly m e)
        (Nat.le_trans ((termBitPoly e).eval_mono hM) (PolyBound.le_eval_max_right _ _ M))⟩
  have hM1t : Nat.max Wmax (termWidth m t) = Wmax := Nat.max_eq_left hWt
  have hM1 : Nat.max Wmax (termWidth m (vec3 c t e 1)) = Wmax := Nat.max_eq_left (Nat.le_max_left _ _)
  have hM2 : Nat.max (termWidth m (vec3 c t e 1)) (termWidth m t) = termWidth m t := by
    rw [hW1Eq]; exact Nat.max_self _
  have hM0 : Nat.max (termWidth m c) (termWidth m (vec3 c t e 0)) = termWidth m c := by
    rw [hW0Eq]; exact Nat.max_self _
  have hwc := PolyBound.le_eval_add (termBitPoly c) (PolyBound.const 2) M
  have hwte := PolyBound.le_eval_add ((termBitPoly t).max (termBitPoly e)) (PolyBound.const 2) M
  have ha0 := PolyBound.le_eval_add (termCongrPoly c) (termCongrPoly t) M
  have ha1 := PolyBound.le_eval_add
    ((PolyBound.const 20000).mul (((termBitPoly c).add (PolyBound.const 2)).mul
      ((termBitPoly c).add (PolyBound.const 2))))
    ((PolyBound.const 20000).mul (((termBitPoly t).max (termBitPoly e)).add (PolyBound.const 2))) M
  have ha2 := PolyBound.le_eval_add
    ((termCongrPoly c).add (termCongrPoly t))
    (((PolyBound.const 20000).mul (((termBitPoly c).add (PolyBound.const 2)).mul
      ((termBitPoly c).add (PolyBound.const 2)))).add
      ((PolyBound.const 20000).mul (((termBitPoly t).max (termBitPoly e)).add (PolyBound.const 2)))) M
  have ha3 := PolyBound.le_eval_add
    (((termCongrPoly c).add (termCongrPoly t)).add
      (((PolyBound.const 20000).mul (((termBitPoly c).add (PolyBound.const 2)).mul
        ((termBitPoly c).add (PolyBound.const 2)))).add
        ((PolyBound.const 20000).mul (((termBitPoly t).max (termBitPoly e)).add
          (PolyBound.const 2)))))
    (PolyBound.const 80000) M
  simp only [PolyBound.eval_mul, PolyBound.eval_const] at hwc hwte ha1 ha3
  change (termCongrPoly c).eval M +
    ((32 + Wmax + Wmax * 7) + (((termWidth m c + 1) * (termWidth m c + 1) * 17000 +
      (Wmax + 1) * 12000 + 50000) +
      (termCongrPoly t).eval M +
      Nat.max Wmax (termWidth m (vec3 c t e 1)) * 4320 +
      16 * Nat.max Wmax (termWidth m t) +
      16 * Nat.max (termWidth m (vec3 c t e 1)) (termWidth m t) + 4500)) +
    8 * Nat.max (termWidth m c) (termWidth m (vec3 c t e 0)) ≤ (condNzBodyPoly c t e).eval M
  rw [hM0, hM1t, hM1, hM2]
  have hReord : (termCongrPoly c).eval M +
      ((32 + Wmax + Wmax * 7) + (((termWidth m c + 1) * (termWidth m c + 1) * 17000 +
        (Wmax + 1) * 12000 + 50000) +
        (termCongrPoly t).eval M + Wmax * 4320 + 16 * Wmax + 16 * termWidth m t + 4500)) +
      8 * termWidth m c =
      (termCongrPoly c).eval M +
      (((termWidth m c + 1) * (termWidth m c + 1) * 17000 + (Wmax + 1) * 12000 + 50000) +
        (termCongrPoly t).eval M + Wmax * 4320 + (Wmax + Wmax * 7 + 16 * Wmax) +
        16 * termWidth m t + 4500 + 32) +
      8 * termWidth m c := by ac_rfl
  have h24 : Wmax + Wmax * 7 + 16 * Wmax = 24 * Wmax := by
    rw [Nat.mul_comm Wmax 7]
    have : (1 + 7 + 16) * Wmax = 24 * Wmax := rfl
    rw [← this, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  rw [hReord, h24]
  exact condNz_pure_arith (termWidth m c) Wmax (termWidth m t)
    ((termCongrPoly c).eval M) ((termCongrPoly t).eval M)
    ((termBitPoly c).eval M) (((termBitPoly t).max (termBitPoly e)).eval M)
    _ _ _ ((condNzBodyPoly c t e).eval M)
    hWc hWmax hWt ha0
    (Nat.le_trans
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hwc hwc)) (Nat.mul_le_mul_left _ hwte))
      ha1)
    ha2 ha3

/-- `G_1^*` derivation of `PV1EqAx.condNz`. -/
def g1StarB_pv1Eq_condNz {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (c t e : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.impl (.neg (.eq c zeroTerm)) (.eq (condTerm c t e) t)) :: Δ)
      (polyCost ((impAtomEqPoly (condNzBodyPoly c t e) c zeroTerm (condTerm c t e) t).eval M)
        Γ Δ) :=
  g1StarB_proveImpNegEqEqR env hA hM c zeroTerm (condTerm c t e) t (condNzBodyPoly c t e) Γ Δ
    (fun _ _ {_ _} B' hNotL hDefL hDefR dB => by
      have ⟨eCL, _⟩ := compileEqCircuit_parts_ext m env c zeroTerm
      have eEqL : (compileEqCircuit m env c zeroTerm).1.Extends
          (compileEqCircuit m env c zeroTerm).1 := ⟨[], rfl⟩
      have ⟨e₁R, e₂R⟩ := compileEqCircuit_parts_ext m env (condTerm c t e) t
      dsimp only [compileEqCircuit] at eEqL hNotL
      exact g0StarB_condNz_bvEq env hA M hM c t e eCL eEqL e₁R e₂R B' hNotL hDefL hDefR dB)

/-- 1-bit `bvEqList` introduction for `wR = 1` (`oneW ↔ ⊤`) from `wL` and `wL ↔ wR`. -/
def g0StarB_bvEq1_true (wL wR oneW bL bR : Nat) (u0 : Fin 0 → Nat)
    {Γ Δ : List QForm} (BCont : Nat)
    (hTrue : .fvar (bL + wL) ∈ Γ)
    (hIff : qIff (.fvar (bL + wL)) (.fvar (bR + wR)) ∈ Γ)
    (hOne : qIff (.fvar (bR + oneW)) .top ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec bR (fun _ : Fin 1 => wR))
        (circuitBitVec bR (Fin.cases (motive := fun _ : Fin (0 + 1) => Nat) oneW u0)) ++ Γ)
      Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost 2850 Γ Δ) := by
  let vL := circuitBitVec bR (fun _ : Fin 1 => wR)
  let vR := circuitBitVec bR (Fin.cases (motive := fun _ : Fin (0 + 1) => Nat) oneW u0)
  have hAL := bitVecAtom_circuitBitVec bR (fun _ : Fin 1 => wR)
  have hAR := bitVecAtom_circuitBitVec bR (Fin.cases (motive := fun _ : Fin (0 + 1) => Nat) oneW u0)
  exact (g0StarBAccumCuts (bvBitEq vL vR) (isQFree_bvBitEq hAL hAR) 1400 7 BCont (Nat.max 1 1)
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hAL hAR k))
    (fun k hk => by
      have hm : Nat.max 1 1 = 1 := rfl
      rw [hm] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      let Γ0 := accumList (bvBitEq vL vR) 0 ++ Γ
      exact (g0StarBRule (k := 3) ![.fvar (bL + wL), .fvar (bR + wR), .fvar (bR + oneW)]
        (fun r => by fin_cases r <;> rfl)
        [.var 0, BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 2) .top]
        (BoolForm.iff (.var 1) (.var 2)) Γ0 Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact List.mem_append_right _ hTrue
          · exact List.mem_append_right _ hIff
          · exact List.mem_append_right _ hOne)
        1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castR rfl)
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by decide) Γ Δ) BCont)

/-- 1-bit `bvEqList` introduction for `wR = 0` (`v0 : Fin 0 → Nat`) from `¬wL` and `wL ↔ wR`. -/
def g0StarB_bvEq1_false (wL wR bL bR : Nat) (v0 : Fin 0 → Nat)
    {Γ Δ : List QForm} (BCont : Nat)
    (hFalse : .neg (.fvar (bL + wL)) ∈ Γ)
    (hIff : qIff (.fvar (bL + wL)) (.fvar (bR + wR)) ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec bR (fun _ : Fin 1 => wR))
        (circuitBitVec bR v0) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost 2850 Γ Δ) := by
  let vL := circuitBitVec bR (fun _ : Fin 1 => wR)
  let vR := circuitBitVec bR v0
  have hAL := bitVecAtom_circuitBitVec bR (fun _ : Fin 1 => wR)
  have hAR := bitVecAtom_circuitBitVec bR v0
  exact (g0StarBAccumCuts (bvBitEq vL vR) (isQFree_bvBitEq hAL hAR) 1400 7 BCont (Nat.max 1 0)
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hAL hAR k))
    (fun k hk => by
      have hm : Nat.max 1 0 = 1 := rfl
      rw [hm] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      let Γ0 := accumList (bvBitEq vL vR) 0 ++ Γ
      exact (g0StarBRule (k := 2) ![.fvar (bL + wL), .fvar (bR + wR)]
        (fun r => by fin_cases r <;> rfl)
        [.neg (.var 0), BoolForm.iff (.var 0) (.var 1)]
        (BoolForm.iff (.var 1) .bot) Γ0 Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact List.mem_append_right _ hFalse
          · exact List.mem_append_right _ hIff)
        1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> decide), by decide⟩).castR rfl)
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by decide) Γ Δ) BCont)

/-- Polynomial `pBody` for `g0StarB_eqB_iff` and `g0StarB_leB_iff`. -/
def binPredBodyPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  (((termCongrPoly t₁).add (termCongrPoly t₂)).add
    ((PolyBound.const 200000).mul
      (((termBitPoly t₁).add (termBitPoly t₂)).add (PolyBound.const 2)))).add
    (PolyBound.const 120000)

/-- Pure `Nat` budget helper for `g0StarB_eqB_iff` and `g0StarB_leB_iff`. -/
theorem binPred_pure_arith (W1 W2 P1 P2 C B1 B2 A0 A12 A1 Out : Nat)
    (hC : C ≤ 85000) (hW1 : W1 ≤ B1) (hW2 : W2 ≤ B2)
    (h0 : P1 + P2 ≤ A0) (h12 : B1 + B2 ≤ A12)
    (h1 : A0 + (200000 + 1) * (A12 + (2 + 1)) ≤ A1)
    (h2 : A1 + (120000 + 1) ≤ Out) :
    P1 + (P2 + (((W1 + W2 + W1 + W2 + 1) * C + C) + 32 + 7 + 6) + 8 * W2) + 8 * W1 ≤ Out := by
  have hS : W1 + W2 ≤ A12 := Nat.le_trans (Nat.add_le_add hW1 hW2) h12
  have hLin : (W1 + W2 + W1 + W2 + 1) * C + C + 8 * W2 + 8 * W1 ≤
      (200000 + 1) * (A12 + (2 + 1)) := by
    have hC1 : (W1 + W2 + W1 + W2 + 1) * C + C ≤ (2 * (W1 + W2) + 2) * 85000 :=
      Nat.le_trans (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_left _ hC)
        (Nat.mul_le_mul_right 85000 (by omega))
    have h8 : 8 * W2 + 8 * W1 ≤ (W1 + W2 + 1) * 10 := by omega
    have hC2 : (2 * (W1 + W2) + 2) * 85000 = (W1 + W2 + 1) * 170000 := by
      have : 2 * (W1 + W2) + 2 = (W1 + W2 + 1) * 2 := by omega
      rw [this, Nat.mul_assoc]
    have hTot : (W1 + W2 + W1 + W2 + 1) * C + C + 8 * W2 + 8 * W1 ≤
        (W1 + W2 + 1) * 170010 := by
      have heq : (W1 + W2 + 1) * 170000 + (W1 + W2 + 1) * 10 = (W1 + W2 + 1) * 170010 := by
        rw [← Nat.mul_add]
      rw [← heq, ← hC2]
      have hAssoc : (W1 + W2 + W1 + W2 + 1) * C + C + 8 * W2 + 8 * W1 =
          ((W1 + W2 + W1 + W2 + 1) * C + C) + (8 * W2 + 8 * W1) := by ac_rfl
      rw [hAssoc]
      exact Nat.add_le_add hC1 h8
    rw [Nat.mul_comm (W1 + W2 + 1)] at hTot
    exact Nat.le_trans hTot (Nat.mul_le_mul (by decide) (by omega))
  have hEq : P1 + (P2 + (((W1 + W2 + W1 + W2 + 1) * C + C) + 32 + 7 + 6) + 8 * W2) + 8 * W1 =
      ((P1 + P2) + ((W1 + W2 + W1 + W2 + 1) * C + C + 8 * W2 + 8 * W1)) + (32 + 7 + 6) := by
    ac_rfl
  rw [hEq]
  exact Nat.le_trans
    (Nat.add_le_add (Nat.le_trans (Nat.add_le_add h0 hLin) h1) (by decide)) h2

/-- Biconditional equivalence between `compileEqCircuit` wire and `PV1Func.eqB` output wire. -/
def g0StarB_eqB_iff {ctx : Nat} {cTotL c₁R cTotR : QCircuit} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (M : Nat) (hM : maxBitBound m ≤ M) (t₁ t₂ : PV1Term false ctx)
    (eEqL : (compileEqCircuit m env t₁ t₂).1.Extends cTotL)
    (e₁R : (compileTerm c₁R m env (.app .eqB (vec2 t₁ t₂))).circuit.Extends cTotR)
    {bL bR : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDefL : ∀ φ ∈ circuitDefList cTotL bL, φ ∈ Γ)
    (hDefR : ∀ φ ∈ circuitDefList cTotR bR, φ ∈ Γ)
    (dCont : GStarBounded 0
      (qIff (.fvar (bL + (compileEqCircuit m env t₁ t₂).2))
        (.fvar (bR + (compileTerm c₁R m env (.app .eqB (vec2 t₁ t₂))).wires ⟨0, Nat.zero_lt_one⟩)) ::
        Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((binPredBodyPoly t₁ t₂).eval M) Γ Δ) := by
  have ⟨e1L_raw, e2L_raw⟩ := compileEqCircuit_parts_ext m env t₁ t₂
  have e1L := (compileTerm QCircuit.empty m env t₁).circuit.extends_trans e1L_raw eEqL
  have e2L := (compileTerm (compileTerm QCircuit.empty m env t₁).circuit m env t₂).circuit.extends_trans
    e2L_raw eEqL
  let step := fun (j : Fin 2) (c' : QCircuit) => compileTerm c' m env (vec2 t₁ t₂ j)
  let rArgs := compileTermFam c₁R step
  let rEqR := addBvEqFlex rArgs.circuit (rArgs.wires 0) (rArgs.wires 1) (rArgs.lt 0) (rArgs.lt 1)
  have eEqR : rEqR.circuit.Extends cTotR := e₁R
  have eArgs : rArgs.circuit.Extends cTotR :=
    rArgs.circuit.extends_trans (rArgs.circuit.extends_of_logicExtends rEqR.ext) eEqR
  have hProj0 := compileTermFam_proj_spec c₁R step 0
  have hProj1 := compileTermFam_proj_spec c₁R step 1
  have e1R := (compileTerm (compileTermFam_start c₁R step 0) m env t₁).circuit.extends_trans hProj0.1 eArgs
  have e2R := (compileTerm (compileTermFam_start c₁R step 1) m env t₂).circuit.extends_trans hProj1.1 eArgs
  have hW0 : termWidth m (vec2 t₁ t₂ 0) = termWidth m t₁ := rfl
  have hW1 : termWidth m (vec2 t₁ t₂ 1) = termWidth m t₂ := rfl
  have hWires0 : rArgs.wires 0 =
      (compileTerm (compileTermFam_start c₁R step 0) m env t₁).wires := hProj0.2
  have hWires1 : rArgs.wires 1 =
      (compileTerm (compileTermFam_start c₁R step 1) m env t₂).wires := hProj1.2
  let u1L := (compileTerm QCircuit.empty m env t₁).wires
  let u2L := (compileTerm (compileTerm QCircuit.empty m env t₁).circuit m env t₂).wires
  let qGoal := qIff (.fvar (bL + (compileEqCircuit m env t₁ t₂).2)) (.fvar (bR + rEqR.wire))
  have hGoalEq : qIff (.fvar (bL + (compileEqCircuit m env t₁ t₂).2))
      (.fvar (bR + (compileTerm c₁R m env (.app .eqB (vec2 t₁ t₂))).wires ⟨0, Nat.zero_lt_one⟩)) =
      qGoal := rfl
  let L1 := bvEqList (circuitBitVec bL u1L) (circuitBitVec bR (rArgs.wires 0))
  let L2 := bvEqList (circuitBitVec bL u2L) (circuitBitVec bR (rArgs.wires 1))
  let Γ1 := L1 ++ Γ
  let Γ2 := L2 ++ Γ1
  let dCont' : GStarBounded 0 ([qGoal] ++ Γ) Δ BCont :=
    dCont.castL (by rw [hGoalEq]; rfl)
  let hSubLen : Γ.length ≤ Γ2.length := by
    show Γ.length ≤ (L2 ++ (L1 ++ Γ)).length
    rw [List.length_append, List.length_append]
    exact Nat.le_trans (Nat.le_add_left Γ.length L1.length) (Nat.le_add_left _ L2.length)
  let hSubSz : qListSize Γ ≤ qListSize Γ2 := by
    show qListSize Γ ≤ qListSize (L2 ++ (L1 ++ Γ))
    rw [qListSize_append, qListSize_append]
    exact Nat.le_trans (Nat.le_add_left (qListSize Γ) (qListSize L1))
      (Nat.le_add_left _ (qListSize L2))
  let dLeaf : GStarBounded 0 (qGoal :: Γ2) Δ (BCont + polyCost 32 (qGoal :: Γ2) Δ) :=
    dCont'.weakenSubLPoly (Γ₂ := Γ2)
      (fun _ h => List.mem_append_right _ (List.mem_append_right _ h))
      hSubLen hSubSz
  let dIff := g0StarB_addBvEqFlex_congr (by dsimp only [compileEqCircuit] at eEqL; exact eEqL) eEqR
    (Γ := Γ2) (Δ := Δ)
    (fun _ h => List.mem_append_right _ (List.mem_append_right _ (hDefL _ h)))
    (fun _ h => List.mem_append_right _ (List.mem_append_right _ (hDefR _ h)))
    (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
    (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
  let dCut := g0StarB_cut_single_cont qGoal 7 rfl (by dsimp only [qGoal, qIff, qSize]; decide)
    dIff dLeaf
  let dSeq2 := g0StarB_seq_bvEq
    (bitVecAtom_circuitBitVec bL u2L) (bitVecAtom_circuitBitVec bR (rArgs.wires 1))
    (fun B dB => g0StarB_compileTerm_sameEnv_congr t₂ env hA M hM e2L e2R B
      (fun _ h => List.mem_append_right _ (hDefL _ h))
      (fun _ h => List.mem_append_right _ (hDefR _ h))
      (dB.castL (congrArg (fun w => bvEqList _ (circuitBitVec _ w) ++ _) hWires1)))
    dCut
  let dSeq1 := g0StarB_seq_bvEq
    (bitVecAtom_circuitBitVec bL u1L) (bitVecAtom_circuitBitVec bR (rArgs.wires 0))
    (fun B dB => g0StarB_compileTerm_sameEnv_congr t₁ env hA M hM e1L e1R B hDefL hDefR
      (dB.castL (congrArg (fun w => bvEqList _ (circuitBitVec _ w) ++ _) hWires0)))
    dSeq2
  refine dSeq1.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ Δ) BCont)
  have hw1 : termWidth m t₁ ≤ (termBitPoly t₁).eval M :=
    Nat.le_trans (termWidth_le_poly m t₁) ((termBitPoly t₁).eval_mono hM)
  have hw2 : termWidth m t₂ ≤ (termBitPoly t₂).eval M :=
    Nat.le_trans (termWidth_le_poly m t₂) ((termBitPoly t₂).eval_mono hM)
  have hm0 : Nat.max (termWidth m t₁) (termWidth m (vec2 t₁ t₂ 0)) = termWidth m t₁ := by
    rw [hW0]; exact Nat.max_self _
  have hm1 : Nat.max (termWidth m t₂) (termWidth m (vec2 t₁ t₂ 1)) = termWidth m t₂ := by
    rw [hW1]; exact Nat.max_self _
  have ha0 := PolyBound.le_eval_add (termCongrPoly t₁) (termCongrPoly t₂) M
  have hw12a := PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M
  have hw12b := PolyBound.le_eval_add ((termBitPoly t₁).add (termBitPoly t₂)) (PolyBound.const 2) M
  have ha1 := PolyBound.le_eval_add
    ((termCongrPoly t₁).add (termCongrPoly t₂))
    ((PolyBound.const 200000).mul (((termBitPoly t₁).add (termBitPoly t₂)).add
      (PolyBound.const 2))) M
  have ha2 := PolyBound.le_eval_add
    (((termCongrPoly t₁).add (termCongrPoly t₂)).add
      ((PolyBound.const 200000).mul (((termBitPoly t₁).add (termBitPoly t₂)).add
        (PolyBound.const 2))))
    (PolyBound.const 120000) M
  simp only [PolyBound.eval_mul, PolyBound.eval_const] at hw12b ha1 ha2
  rw [hm0, hm1, hW0, hW1]
  exact binPred_pure_arith (termWidth m t₁) (termWidth m t₂)
    ((termCongrPoly t₁).eval M) ((termCongrPoly t₂).eval M) 85000
    ((termBitPoly t₁).eval M) ((termBitPoly t₂).eval M) _ _ _
    ((binPredBodyPoly t₁ t₂).eval M)
    (Nat.le_refl 85000) hw1 hw2 ha0 hw12a
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw12b) _) ha1) ha2

/-- Biconditional equivalence between `compileLeCircuit` wire and `PV1Func.leB` output wire. -/
def g0StarB_leB_iff {ctx : Nat} {cTotL c₁R cTotR : QCircuit} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (M : Nat) (hM : maxBitBound m ≤ M) (t₁ t₂ : PV1Term false ctx)
    (eLeL : (compileLeCircuit m env t₁ t₂).1.Extends cTotL)
    (e₁R : (compileTerm c₁R m env (.app .leB (vec2 t₁ t₂))).circuit.Extends cTotR)
    {bL bR : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDefL : ∀ φ ∈ circuitDefList cTotL bL, φ ∈ Γ)
    (hDefR : ∀ φ ∈ circuitDefList cTotR bR, φ ∈ Γ)
    (dCont : GStarBounded 0
      (qIff (.fvar (bL + (compileLeCircuit m env t₁ t₂).2))
        (.fvar (bR + (compileTerm c₁R m env (.app .leB (vec2 t₁ t₂))).wires ⟨0, Nat.zero_lt_one⟩)) ::
        Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((binPredBodyPoly t₁ t₂).eval M) Γ Δ) := by
  have ⟨e1L_raw, e2L_raw⟩ := compileLeCircuit_parts_ext m env t₁ t₂
  have e1L := (compileTerm QCircuit.empty m env t₁).circuit.extends_trans e1L_raw eLeL
  have e2L := (compileTerm (compileTerm QCircuit.empty m env t₁).circuit m env t₂).circuit.extends_trans
    e2L_raw eLeL
  let step := fun (j : Fin 2) (c' : QCircuit) => compileTerm c' m env (vec2 t₁ t₂ j)
  let rArgs := compileTermFam c₁R step
  let rLeR := addBvLeFlex rArgs.circuit (rArgs.wires 0) (rArgs.wires 1) (rArgs.lt 0) (rArgs.lt 1)
  have eLeR : rLeR.circuit.Extends cTotR := e₁R
  have eArgs : rArgs.circuit.Extends cTotR :=
    rArgs.circuit.extends_trans (rArgs.circuit.extends_of_logicExtends rLeR.ext) eLeR
  have hProj0 := compileTermFam_proj_spec c₁R step 0
  have hProj1 := compileTermFam_proj_spec c₁R step 1
  have e1R := (compileTerm (compileTermFam_start c₁R step 0) m env t₁).circuit.extends_trans hProj0.1 eArgs
  have e2R := (compileTerm (compileTermFam_start c₁R step 1) m env t₂).circuit.extends_trans hProj1.1 eArgs
  have hW0 : termWidth m (vec2 t₁ t₂ 0) = termWidth m t₁ := rfl
  have hW1 : termWidth m (vec2 t₁ t₂ 1) = termWidth m t₂ := rfl
  have hWires0 : rArgs.wires 0 =
      (compileTerm (compileTermFam_start c₁R step 0) m env t₁).wires := hProj0.2
  have hWires1 : rArgs.wires 1 =
      (compileTerm (compileTermFam_start c₁R step 1) m env t₂).wires := hProj1.2
  let u1L := (compileTerm QCircuit.empty m env t₁).wires
  let u2L := (compileTerm (compileTerm QCircuit.empty m env t₁).circuit m env t₂).wires
  let qGoal := qIff (.fvar (bL + (compileLeCircuit m env t₁ t₂).2)) (.fvar (bR + rLeR.wire))
  have hGoalEq : qIff (.fvar (bL + (compileLeCircuit m env t₁ t₂).2))
      (.fvar (bR + (compileTerm c₁R m env (.app .leB (vec2 t₁ t₂))).wires ⟨0, Nat.zero_lt_one⟩)) =
      qGoal := rfl
  let L1 := bvEqList (circuitBitVec bL u1L) (circuitBitVec bR (rArgs.wires 0))
  let L2 := bvEqList (circuitBitVec bL u2L) (circuitBitVec bR (rArgs.wires 1))
  let Γ1 := L1 ++ Γ
  let Γ2 := L2 ++ Γ1
  let dCont' : GStarBounded 0 ([qGoal] ++ Γ) Δ BCont :=
    dCont.castL (by rw [hGoalEq]; rfl)
  let hSubLen : Γ.length ≤ Γ2.length := by
    show Γ.length ≤ (L2 ++ (L1 ++ Γ)).length
    rw [List.length_append, List.length_append]
    exact Nat.le_trans (Nat.le_add_left Γ.length L1.length) (Nat.le_add_left _ L2.length)
  let hSubSz : qListSize Γ ≤ qListSize Γ2 := by
    show qListSize Γ ≤ qListSize (L2 ++ (L1 ++ Γ))
    rw [qListSize_append, qListSize_append]
    exact Nat.le_trans (Nat.le_add_left (qListSize Γ) (qListSize L1))
      (Nat.le_add_left _ (qListSize L2))
  let dLeaf : GStarBounded 0 (qGoal :: Γ2) Δ (BCont + polyCost 32 (qGoal :: Γ2) Δ) :=
    dCont'.weakenSubLPoly (Γ₂ := Γ2)
      (fun _ h => List.mem_append_right _ (List.mem_append_right _ h))
      hSubLen hSubSz
  let dIff := g0StarB_addBvLeFlex_congr (by dsimp only [compileLeCircuit] at eLeL; exact eLeL) eLeR
    (Γ := Γ2) (Δ := Δ)
    (fun _ h => List.mem_append_right _ (List.mem_append_right _ (hDefL _ h)))
    (fun _ h => List.mem_append_right _ (List.mem_append_right _ (hDefR _ h)))
    (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
    (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
  let dCut := g0StarB_cut_single_cont qGoal 7 rfl (by dsimp only [qGoal, qIff, qSize]; decide)
    dIff dLeaf
  let dSeq2 := g0StarB_seq_bvEq
    (bitVecAtom_circuitBitVec bL u2L) (bitVecAtom_circuitBitVec bR (rArgs.wires 1))
    (fun B dB => g0StarB_compileTerm_sameEnv_congr t₂ env hA M hM e2L e2R B
      (fun _ h => List.mem_append_right _ (hDefL _ h))
      (fun _ h => List.mem_append_right _ (hDefR _ h))
      (dB.castL (congrArg (fun w => bvEqList _ (circuitBitVec _ w) ++ _) hWires1)))
    dCut
  let dSeq1 := g0StarB_seq_bvEq
    (bitVecAtom_circuitBitVec bL u1L) (bitVecAtom_circuitBitVec bR (rArgs.wires 0))
    (fun B dB => g0StarB_compileTerm_sameEnv_congr t₁ env hA M hM e1L e1R B hDefL hDefR
      (dB.castL (congrArg (fun w => bvEqList _ (circuitBitVec _ w) ++ _) hWires0)))
    dSeq2
  refine dSeq1.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ Δ) BCont)
  have hw1 : termWidth m t₁ ≤ (termBitPoly t₁).eval M :=
    Nat.le_trans (termWidth_le_poly m t₁) ((termBitPoly t₁).eval_mono hM)
  have hw2 : termWidth m t₂ ≤ (termBitPoly t₂).eval M :=
    Nat.le_trans (termWidth_le_poly m t₂) ((termBitPoly t₂).eval_mono hM)
  have hm0 : Nat.max (termWidth m t₁) (termWidth m (vec2 t₁ t₂ 0)) = termWidth m t₁ := by
    rw [hW0]; exact Nat.max_self _
  have hm1 : Nat.max (termWidth m t₂) (termWidth m (vec2 t₁ t₂ 1)) = termWidth m t₂ := by
    rw [hW1]; exact Nat.max_self _
  have ha0 := PolyBound.le_eval_add (termCongrPoly t₁) (termCongrPoly t₂) M
  have hw12a := PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M
  have hw12b := PolyBound.le_eval_add ((termBitPoly t₁).add (termBitPoly t₂)) (PolyBound.const 2) M
  have ha1 := PolyBound.le_eval_add
    ((termCongrPoly t₁).add (termCongrPoly t₂))
    ((PolyBound.const 200000).mul (((termBitPoly t₁).add (termBitPoly t₂)).add
      (PolyBound.const 2))) M
  have ha2 := PolyBound.le_eval_add
    (((termCongrPoly t₁).add (termCongrPoly t₂)).add
      ((PolyBound.const 200000).mul (((termBitPoly t₁).add (termBitPoly t₂)).add
        (PolyBound.const 2))))
    (PolyBound.const 120000) M
  simp only [PolyBound.eval_mul, PolyBound.eval_const] at hw12b ha1 ha2
  rw [hm0, hm1, hW0, hW1]
  exact binPred_pure_arith (termWidth m t₁) (termWidth m t₂)
    ((termCongrPoly t₁).eval M) ((termCongrPoly t₂).eval M) 32000
    ((termBitPoly t₁).eval M) ((termBitPoly t₂).eval M) _ _ _
    ((binPredBodyPoly t₁ t₂).eval M)
    (by decide) hw1 hw2 ha0 hw12a
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw12b) _) ha1) ha2

/-- Polynomial `pBody` for `eqBTrue`, `eqBFalse`, `leBTrue`, and `leBFalse`. -/
def binPredAxBodyPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  (binPredBodyPoly t₁ t₂).add (PolyBound.const 4000)

/-- Pure `Nat` budget helper for `binPredAxBodyPoly`. -/
theorem binPredAx_arith (P Out : Nat) (h : P + (4000 + 1) ≤ Out) :
    ((32 + 1 + 7 + 2850) + 1 + 7) + P ≤ Out := by
  rw [Nat.add_comm _ P]
  exact Nat.le_trans
    (Nat.add_le_add_left (by decide : (32 + 1 + 7 + 2850) + 1 + 7 ≤ 4000 + 1) P) h

/-- `G_1^*` derivation of `PV1EqAx.eqBTrue`. -/
def g1StarB_pv1Eq_eqBTrue {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t₁ t₂ : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.impl (.eq t₁ t₂) (.eq (.app .eqB (vec2 t₁ t₂)) oneTerm)) :: Δ)
      (polyCost
        ((impAtomEqPoly (binPredAxBodyPoly t₁ t₂) t₁ t₂ (.app .eqB (vec2 t₁ t₂)) oneTerm).eval M)
        Γ Δ) :=
  g1StarB_proveImpEqEqR env hA hM t₁ t₂ (.app .eqB (vec2 t₁ t₂)) oneTerm
    (binPredAxBodyPoly t₁ t₂) Γ Δ
    (fun bL bR {Γ' Δ'} B' hTrue hDefL hDefR dB =>
      let eEqL : (compileEqCircuit m env t₁ t₂).1.Extends
          (compileEqCircuit m env t₁ t₂).1 := ⟨[], rfl⟩
      let ⟨e₁R, e₂R⟩ := compileEqCircuit_parts_ext m env (.app .eqB (vec2 t₁ t₂)) oneTerm
      let mOne := mem_addConstTrue e₂R hDefR
      let d1 := ((g0StarB_bvEq1_true
        (compileEqCircuit m env t₁ t₂).2
        ((compileTerm QCircuit.empty m env (.app .eqB (vec2 t₁ t₂))).wires ⟨0, Nat.zero_lt_one⟩)
        (addConstTrue
          (compileTermFam
            (compileTerm QCircuit.empty m env (.app .eqB (vec2 t₁ t₂))).circuit
            (fun _ c' => compileTerm c' m env zeroTerm)).circuit).wire
        bL bR
        ((compileTermFam
          (compileTerm QCircuit.empty m env (.app .eqB (vec2 t₁ t₂))).circuit
          (fun _ c' => compileTerm c' m env zeroTerm)).wires 0)
        _ (List.mem_cons_of_mem _ hTrue) List.mem_cons_self
        (List.mem_cons_of_mem _ mOne)
        (dB.weakenMidLPoly _ (K := 1) (Q := 7) (Nat.le_refl 1)
          (qListSize_accumList_le _ 7 _
            (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec bR _)
              (bitVecAtom_circuitBitVec bR _) k))))).mono
        ((Nat.add_assoc B' _ _).le.trans
          (Nat.add_le_add_left (polyCost_add_self _ Δ') B'))).dropConsCostL _
        (Nat.le_of_eq (qSize_qIff_fvar _ _))
      (g0StarB_eqB_iff env hA M hM t₁ t₂ eEqL e₁R _ hDefL hDefR d1).mono
        ((Nat.add_assoc B' _ _).le.trans
          (Nat.add_le_add_left ((polyCost_add_self Γ' Δ').trans
            (polyCost_mono
              (binPredAx_arith _ _ (PolyBound.le_eval_add (binPredBodyPoly t₁ t₂)
                (PolyBound.const 4000) M)) Γ' Δ')) B')))

/-- `G_1^*` derivation of `PV1EqAx.eqBFalse`. -/
def g1StarB_pv1Eq_eqBFalse {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t₁ t₂ : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.impl (.neg (.eq t₁ t₂)) (.eq (.app .eqB (vec2 t₁ t₂)) zeroTerm)) :: Δ)
      (polyCost
        ((impAtomEqPoly (binPredAxBodyPoly t₁ t₂) t₁ t₂ (.app .eqB (vec2 t₁ t₂)) zeroTerm).eval M)
        Γ Δ) :=
  g1StarB_proveImpNegEqEqR env hA hM t₁ t₂ (.app .eqB (vec2 t₁ t₂)) zeroTerm
    (binPredAxBodyPoly t₁ t₂) Γ Δ
    (fun bL bR {Γ' Δ'} B' hFalse hDefL hDefR dB =>
      let eEqL : (compileEqCircuit m env t₁ t₂).1.Extends
          (compileEqCircuit m env t₁ t₂).1 := ⟨[], rfl⟩
      let ⟨e₁R, _⟩ := compileEqCircuit_parts_ext m env (.app .eqB (vec2 t₁ t₂)) zeroTerm
      let d1 := ((g0StarB_bvEq1_false
        (compileEqCircuit m env t₁ t₂).2
        ((compileTerm QCircuit.empty m env (.app .eqB (vec2 t₁ t₂))).wires ⟨0, Nat.zero_lt_one⟩)
        bL bR Fin.elim0 _
        (List.mem_cons_of_mem _ hFalse) List.mem_cons_self
        (dB.weakenMidLPoly _ (K := 1) (Q := 7) (Nat.le_refl 1)
          (qListSize_accumList_le _ 7 _
            (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec bR _)
              (bitVecAtom_circuitBitVec bR _) k))))).mono
        ((Nat.add_assoc B' _ _).le.trans
          (Nat.add_le_add_left (polyCost_add_self _ Δ') B'))).dropConsCostL _
        (Nat.le_of_eq (qSize_qIff_fvar _ _))
      (g0StarB_eqB_iff env hA M hM t₁ t₂ eEqL e₁R _ hDefL hDefR d1).mono
        ((Nat.add_assoc B' _ _).le.trans
          (Nat.add_le_add_left ((polyCost_add_self Γ' Δ').trans
            (polyCost_mono
              (binPredAx_arith _ _ (PolyBound.le_eval_add (binPredBodyPoly t₁ t₂)
                (PolyBound.const 4000) M)) Γ' Δ')) B')))

/-- `G_1^*` derivation of `PV1EqAx.leBTrue`. -/
def g1StarB_pv1Eq_leBTrue {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t₁ t₂ : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.impl (.le t₁ t₂) (.eq (.app .leB (vec2 t₁ t₂)) oneTerm)) :: Δ)
      (polyCost
        ((impAtomEqPoly (binPredAxBodyPoly t₁ t₂) t₁ t₂ (.app .leB (vec2 t₁ t₂)) oneTerm).eval M)
        Γ Δ) :=
  g1StarB_proveImpLeEqR env hA hM t₁ t₂ (.app .leB (vec2 t₁ t₂)) oneTerm
    (binPredAxBodyPoly t₁ t₂) Γ Δ
    (fun bL bR {Γ' Δ'} B' hTrue hDefL hDefR dB =>
      let eLeL : (compileLeCircuit m env t₁ t₂).1.Extends
          (compileLeCircuit m env t₁ t₂).1 := ⟨[], rfl⟩
      let ⟨e₁R, e₂R⟩ := compileEqCircuit_parts_ext m env (.app .leB (vec2 t₁ t₂)) oneTerm
      let mOne := mem_addConstTrue e₂R hDefR
      let d1 := ((g0StarB_bvEq1_true
        (compileLeCircuit m env t₁ t₂).2
        ((compileTerm QCircuit.empty m env (.app .leB (vec2 t₁ t₂))).wires ⟨0, Nat.zero_lt_one⟩)
        (addConstTrue
          (compileTermFam
            (compileTerm QCircuit.empty m env (.app .leB (vec2 t₁ t₂))).circuit
            (fun _ c' => compileTerm c' m env zeroTerm)).circuit).wire
        bL bR
        ((compileTermFam
          (compileTerm QCircuit.empty m env (.app .leB (vec2 t₁ t₂))).circuit
          (fun _ c' => compileTerm c' m env zeroTerm)).wires 0)
        _ (List.mem_cons_of_mem _ hTrue) List.mem_cons_self
        (List.mem_cons_of_mem _ mOne)
        (dB.weakenMidLPoly _ (K := 1) (Q := 7) (Nat.le_refl 1)
          (qListSize_accumList_le _ 7 _
            (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec bR _)
              (bitVecAtom_circuitBitVec bR _) k))))).mono
        ((Nat.add_assoc B' _ _).le.trans
          (Nat.add_le_add_left (polyCost_add_self _ Δ') B'))).dropConsCostL _
        (Nat.le_of_eq (qSize_qIff_fvar _ _))
      (g0StarB_leB_iff env hA M hM t₁ t₂ eLeL e₁R _ hDefL hDefR d1).mono
        ((Nat.add_assoc B' _ _).le.trans
          (Nat.add_le_add_left ((polyCost_add_self Γ' Δ').trans
            (polyCost_mono
              (binPredAx_arith _ _ (PolyBound.le_eval_add (binPredBodyPoly t₁ t₂)
                (PolyBound.const 4000) M)) Γ' Δ')) B')))

/-- `G_1^*` derivation of `PV1EqAx.leBFalse`. -/
def g1StarB_pv1Eq_leBFalse {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t₁ t₂ : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.impl (.neg (.le t₁ t₂)) (.eq (.app .leB (vec2 t₁ t₂)) zeroTerm)) :: Δ)
      (polyCost
        ((impAtomEqPoly (binPredAxBodyPoly t₁ t₂) t₁ t₂ (.app .leB (vec2 t₁ t₂)) zeroTerm).eval M)
        Γ Δ) :=
  g1StarB_proveImpNegLeEqR env hA hM t₁ t₂ (.app .leB (vec2 t₁ t₂)) zeroTerm
    (binPredAxBodyPoly t₁ t₂) Γ Δ
    (fun bL bR {Γ' Δ'} B' hFalse hDefL hDefR dB =>
      let eLeL : (compileLeCircuit m env t₁ t₂).1.Extends
          (compileLeCircuit m env t₁ t₂).1 := ⟨[], rfl⟩
      let ⟨e₁R, _⟩ := compileEqCircuit_parts_ext m env (.app .leB (vec2 t₁ t₂)) zeroTerm
      let d1 := ((g0StarB_bvEq1_false
        (compileLeCircuit m env t₁ t₂).2
        ((compileTerm QCircuit.empty m env (.app .leB (vec2 t₁ t₂))).wires ⟨0, Nat.zero_lt_one⟩)
        bL bR Fin.elim0 _
        (List.mem_cons_of_mem _ hFalse) List.mem_cons_self
        (dB.weakenMidLPoly _ (K := 1) (Q := 7) (Nat.le_refl 1)
          (qListSize_accumList_le _ 7 _
            (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec bR _)
              (bitVecAtom_circuitBitVec bR _) k))))).mono
        ((Nat.add_assoc B' _ _).le.trans
          (Nat.add_le_add_left (polyCost_add_self _ Δ') B'))).dropConsCostL _
        (Nat.le_of_eq (qSize_qIff_fvar _ _))
      (g0StarB_leB_iff env hA M hM t₁ t₂ eLeL e₁R _ hDefL hDefR d1).mono
        ((Nat.add_assoc B' _ _).le.trans
          (Nat.add_le_add_left ((polyCost_add_self Γ' Δ').trans
            (polyCost_mono
              (binPredAx_arith _ _ (PolyBound.le_eval_add (binPredBodyPoly t₁ t₂)
                (PolyBound.const 4000) M)) Γ' Δ')) B')))

/-- Sequential mixed-width congruence pairing `compileCWireFam` against `compileTermFam`. -/
def g0StarB_compileCWireFam_termFam_congr :
    ∀ {m : Nat} {outWs₁ outWs₂ : Fin m → Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
      (s₁ : ∀ (j : Fin m) (c' : QCircuit), c₁.LogicExtends c' → CWireVec c' (outWs₁ j))
      (s₂ : ∀ (j : Fin m) (c' : QCircuit), TermCWireVec c' (outWs₂ j))
      (_e₁ : (compileCWireFam c₁ s₁).circuit.Extends cTot₁)
      (_e₂ : (compileTermFam c₂ s₂).circuit.Extends cTot₂)
      (stepPs : Fin m → Nat) {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat)
      (_hStep : ∀ (j : Fin m) (c₁' c₂' : QCircuit) (he₁ : c₁.LogicExtends c₁'),
        (s₁ j c₁' he₁).circuit.Extends cTot₁ → (s₂ j c₂').circuit.Extends cTot₂ →
        ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
          GStarBounded 0
            (bvEqList (circuitBitVec b₁ (s₁ j c₁' he₁).wires)
              (circuitBitVec b₂ (s₂ j c₂').wires) ++ Γ') Δ B' →
          GStarBounded 0 Γ' Δ (B' + polyCost (stepPs j) Γ' Δ))
      (_dCont : GStarBounded 0
        (famEqList b₁ b₂ (compileCWireFam c₁ s₁).wires (compileTermFam c₂ s₂).wires ++ Γ)
        Δ BCont),
      GStarBounded 0 Γ Δ
        (BCont + polyCost
          (sumFinVec stepPs + 8 * sumFinVec (fun j => Nat.max (outWs₁ j) (outWs₂ j))) Γ Δ)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, BCont, _, dCont =>
      dCont.mono (Nat.le_add_right BCont _)
  | k + 1, outWs₁, outWs₂, c₁, c₂, cTot₁, cTot₂, s₁, s₂, e₁, e₂, stepPs, b₁, b₂, Γ, Δ, BCont,
      hStep, dCont => by
      dsimp only [compileCWireFam, compileTermFam] at e₁ e₂ dCont
      let r0₁ := s₁ 0 c₁ c₁.logicExtends_refl
      let r0₂ := s₂ 0 c₂
      let sRest₁ : ∀ (i : Fin k) (c' : QCircuit), r0₁.circuit.LogicExtends c' →
          CWireVec c' (outWs₁ i.succ) :=
        fun i c' h => s₁ i.succ c' (c₁.logicExtends_trans r0₁.ext h)
      let sRest₂ : ∀ (i : Fin k) (c' : QCircuit), TermCWireVec c' (outWs₂ i.succ) :=
        fun i c' => s₂ i.succ c'
      let rRest₁ := compileCWireFam r0₁.circuit sRest₁
      let rRest₂ := compileTermFam r0₂.circuit sRest₂
      have e0₁ : r0₁.circuit.Extends cTot₁ :=
        r0₁.circuit.extends_trans (r0₁.circuit.extends_of_logicExtends rRest₁.ext) e₁
      have e0₂ : r0₂.circuit.Extends cTot₂ := r0₂.circuit.extends_trans rRest₂.ext e₂
      let E0 := bvEqList (circuitBitVec b₁ r0₁.wires) (circuitBitVec b₂ r0₂.wires)
      have hFamEq : famEqList b₁ b₂
            (fun j => Fin.cases (motive := fun r => Fin _ → Nat) r0₁.wires rRest₁.wires j)
            (fun j => Fin.cases (motive := fun r => Fin _ → Nat) r0₂.wires rRest₂.wires j) ++ Γ =
          famEqList b₁ b₂ rRest₁.wires rRest₂.wires ++ (E0 ++ Γ) := by
        simp only [famEqList, Fin.cases_zero, Fin.cases_succ, List.append_assoc, E0]
      let dRest := g0StarB_compileCWireFam_termFam_congr sRest₁ sRest₂ e₁ e₂
        (fun i : Fin k => stepPs i.succ) (Γ := E0 ++ Γ) (Δ := Δ) BCont
        (fun (i : Fin k) c₁' c₂' he₁ hE₁ hE₂ {Γ'} B' hSub dB =>
          hStep i.succ c₁' c₂' (c₁.logicExtends_trans r0₁.ext he₁) hE₁ hE₂ B'
            (fun a ha => hSub a (List.mem_append_right _ ha)) dB)
        (dCont.castL hFamEq)
      exact (g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ r0₁.wires)
        (bitVecAtom_circuitBitVec b₂ r0₂.wires)
        (fun B dB => hStep 0 c₁ c₂ c₁.logicExtends_refl e0₁ e0₂ B (fun _ h => h) dB)
        dRest).mono (by
          apply Nat.add_le_add_left
          dsimp only [sumFinVec]
          exact polyCost_mono (by omega) Γ Δ)

/-- Per-component `polyCost` polynomial for `compAx` on `hs j` applied to `args`. -/
def compSubStepPoly {ctx k : Nat} (h : PV1Func false k) (args : Fin k → PV1Term false ctx) :
    PolyBound :=
  let mP := maxPolyFin (fun i => termBitPoly (args i))
  let pArgs := sumPolyFin (fun i => termCongrPoly (args i))
  let wSum := sumPolyFin (fun i => termBitPoly (args i))
  let wOut := (lenPoly h).comp mP
  let pH := (funcCongrPoly h).comp mP
  (((pArgs.add pH).add ((PolyBound.const 16).mul wSum)).add
    ((PolyBound.const 8).mul wOut)).add (PolyBound.const 100)

/-- Polynomial `pBody` for `compAx`. -/
def compAxBodyPoly {ctx k₀ k : Nat} (g : PV1Func false k₀) (hs : Fin k₀ → PV1Func false k)
    (args : Fin k → PV1Term false ctx) : PolyBound :=
  let mArg := maxPolyFin (fun i => termBitPoly (args i))
  let mMid := (maxPolyFin (fun j => lenPoly (hs j))).comp mArg
  let pMid := sumPolyFin (fun j => compSubStepPoly (hs j) args)
  let wMidSum := sumPolyFin (fun j => (lenPoly (hs j)).comp mArg)
  let wOut := (lenPoly g).comp mMid
  let pG := (funcCongrPoly g).comp mMid
  (((pMid.add pG).add ((PolyBound.const 16).mul wMidSum)).add
    ((PolyBound.const 8).mul wOut)).add (PolyBound.const 200)

/-- `G_0^*` bitwise equality for `PV1EqAx.compAx` over abstract circuits `c₁, c₂, cTot`. -/
def g0StarB_compAx_bvEq {ctx k₀ k : Nat} {c₁ c₂ cTot : QCircuit} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (M : Nat) (hM : maxBitBound m ≤ M)
    (g : PV1Func false k₀) (hs : Fin k₀ → PV1Func false k) (args : Fin k → PV1Term false ctx)
    (e₁ : (compileTerm c₁ m env (.app (.comp g hs) args)).circuit.Extends cTot)
    (e₂ : (compileTerm c₂ m env (.app g (fun j => .app (hs j) args))).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b (compileTerm c₁ m env (.app (.comp g hs) args)).wires)
        (circuitBitVec b (compileTerm c₂ m env (.app g (fun j => .app (hs j) args))).wires) ++ Γ)
      Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((compAxBodyPoly g hs args).eval M) Γ Δ) := by
  dsimp only [compileTerm] at e₁ e₂ dCont
  let stepIn := fun (i : Fin k) (c' : QCircuit) => compileTerm c' m env (args i)
  let rInL := compileTermFam c₁ stepIn
  let buildL : ∀ (j : Fin k₀) (c' : QCircuit), rInL.circuit.LogicExtends c' →
      CWireVec c' (funcOutWidth (hs j) (fun i => termWidth m (args i))) :=
    fun j c' he =>
      let hSz := rInL.circuit.size_le_of_extends (rInL.circuit.extends_of_logicExtends he)
      compileFuncCore (hs j) c' rInL.wires (fun i r => Nat.lt_of_lt_of_le (rInL.lt i r) hSz)
  let rMidL := compileCWireFam rInL.circuit buildL
  let rOutL := compileFunc rMidL.circuit g rMidL.wires rMidL.lt
  let stepMidR := fun (j : Fin k₀) (c' : QCircuit) => compileTerm c' m env (.app (hs j) args)
  let rMidR := compileTermFam c₂ stepMidR
  let rOutR := compileFunc rMidR.circuit g rMidR.wires rMidR.lt
  have eOutL : rOutL.circuit.Extends cTot := e₁
  have eOutR : rOutR.circuit.Extends cTot := e₂
  have eMidL : rMidL.circuit.Extends cTot :=
    rMidL.circuit.extends_trans (rMidL.circuit.extends_of_logicExtends rOutL.ext) eOutL
  have eMidR : rMidR.circuit.Extends cTot :=
    rMidR.circuit.extends_trans (rMidR.circuit.extends_of_logicExtends rOutR.ext) eOutR
  have eInL : rInL.circuit.Extends cTot :=
    rInL.circuit.extends_trans (rInL.circuit.extends_of_logicExtends rMidL.ext) eMidL
  let MArg := (maxPolyFin (fun i => termBitPoly (args i))).eval M
  have hMArg : maxBitBound (fun i => termWidth m (args i)) ≤ MArg :=
    maxBitBound_le fun i => Nat.le_trans (termWidth_le_poly m (args i))
      (Nat.le_trans ((termBitPoly (args i)).eval_mono hM)
        (le_eval_maxPolyFin (fun r => termBitPoly (args r)) i M))
  let mMidPoly := (maxPolyFin (fun j => lenPoly (hs j))).comp
    (maxPolyFin (fun i => termBitPoly (args i)))
  let MMid := mMidPoly.eval M
  have hMMid : maxBitBound (fun j => funcOutWidth (hs j) (fun i => termWidth m (args i))) ≤ MMid :=
    maxBitBound_le fun j => Nat.le_trans (funcOutWidth_le_lenPoly (hs j) _)
      (Nat.le_trans ((lenPoly (hs j)).eval_mono hMArg)
        (Nat.le_trans (le_eval_maxPolyFin (fun r => lenPoly (hs r)) j MArg)
          (PolyBound.le_eval_comp _ _ M)))
  let KMid := sumFinVec (fun j =>
    Nat.max (funcOutWidth (hs j) (fun i => termWidth m (args i)))
      (termWidth m (.app (hs j) args)))
  let KOut := Nat.max
    (funcOutWidth g (fun j => funcOutWidth (hs j) (fun i => termWidth m (args i))))
    (funcOutWidth g (fun j => termWidth m (.app (hs j) args)))
  let dPipe := g0StarB_pipe_ctx
    (K₁ := KMid) (Q₁ := 7 * KMid) (K₂ := KOut) (Q₂ := KOut * 7)
    (Nat.le_of_eq (famEqList_length b b rMidL.wires rMidR.wires))
    (qListSize_famEqList_le b b rMidL.wires rMidR.wires)
    (Nat.le_of_eq (accumList_length _ _))
    (qListSize_accumList_le _ 7 _ (fun r _ => Nat.le_of_eq
      (qSize_bvBitEq (bitVecAtom_circuitBitVec b _) (bitVecAtom_circuitBitVec b _) r)))
    (fun B dB => g0StarB_compileCWireFam_termFam_congr buildL stepMidR eMidL eMidR
      (fun j => (compSubStepPoly (hs j) args).eval M) B
      (fun j c₁' c₂' he₁ ex₁ ex₂ {Γ'} B' hSub dB' => by
        dsimp only [stepMidR, compileTerm] at ex₂ dB'
        let rInRj := compileTermFam c₂' stepIn
        let rOutRj := compileFunc rInRj.circuit (hs j) rInRj.wires rInRj.lt
        have eOutRj : rOutRj.circuit.Extends cTot := ex₂
        have eInRj : rInRj.circuit.Extends cTot :=
          rInRj.circuit.extends_trans (rInRj.circuit.extends_of_logicExtends rOutRj.ext) eOutRj
        let KIn := sumFinVec (fun i => Nat.max (termWidth m (args i)) (termWidth m (args i)))
        let KHj := Nat.max (funcOutWidth (hs j) (fun i => termWidth m (args i)))
          (funcOutWidth (hs j) (fun i => termWidth m (args i)))
        let dSub := g0StarB_pipe_ctx
          (K₁ := KIn) (Q₁ := 7 * KIn) (K₂ := KHj) (Q₂ := KHj * 7)
          (Nat.le_of_eq (famEqList_length b b rInL.wires rInRj.wires))
          (qListSize_famEqList_le b b rInL.wires rInRj.wires)
          (Nat.le_of_eq (accumList_length _ _))
          (qListSize_accumList_le _ 7 _ (fun r _ => Nat.le_of_eq
            (qSize_bvBitEq (bitVecAtom_circuitBitVec b _) (bitVecAtom_circuitBitVec b _) r)))
          (fun B1 dB1 => g0StarB_compileTermFam_congr stepIn stepIn eInL eInRj
            (fun i => (termCongrPoly (args i)).eval M) B1
            (fun i ca cb exa exb {Γ''} B'' hSub2 dB'' =>
              g0StarB_compileTerm_sameEnv_congr (args i) env hA M hM exa exb B''
                (fun φ hφ => hSub2 φ (hSub φ (hDef φ hφ)))
                (fun φ hφ => hSub2 φ (hSub φ (hDef φ hφ))) dB'')
            dB1)
          (fun B2 dB2 => g0StarB_compileFunc_bvEq_congr (hs j) rInL.wires rInRj.wires
            (fun i r => Nat.lt_of_lt_of_le (rInL.lt i r)
              (rInL.circuit.size_le_of_extends (rInL.circuit.extends_of_logicExtends he₁)))
            rInRj.lt MArg hMArg hMArg ex₁ eOutRj B2
            (fun φ hφ => List.mem_append_right _ (hSub φ (hDef φ hφ)))
            (fun φ hφ => List.mem_append_right _ (hSub φ (hDef φ hφ)))
            (fun i r hr => List.mem_append_left _
              (mem_famEqList b b rInL.wires rInRj.wires i hr))
            dB2)
          dB'
        refine dSub.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ' Δ) B')
        have hSumA : sumFinVec (fun i => (termCongrPoly (args i)).eval M) ≤
            (sumPolyFin (fun i => termCongrPoly (args i))).eval M :=
          sumFinVec_le_sumPolyFin _ _ M (fun _ => Nat.le_refl _)
        have hSumW : KIn ≤ (sumPolyFin (fun i => termBitPoly (args i))).eval M :=
          sumFinVec_le_sumPolyFin _ _ M fun i =>
            Nat.max_le.mpr
              ⟨Nat.le_trans (termWidth_le_poly m (args i)) ((termBitPoly (args i)).eval_mono hM),
               Nat.le_trans (termWidth_le_poly m (args i)) ((termBitPoly (args i)).eval_mono hM)⟩
        have hKHjLe : KHj ≤ ((lenPoly (hs j)).comp
            (maxPolyFin (fun i => termBitPoly (args i)))).eval M :=
          Nat.max_le.mpr
            ⟨Nat.le_trans (funcOutWidth_le_lenPoly (hs j) _)
              (Nat.le_trans ((lenPoly (hs j)).eval_mono hMArg) (PolyBound.le_eval_comp _ _ M)),
             Nat.le_trans (funcOutWidth_le_lenPoly (hs j) _)
              (Nat.le_trans ((lenPoly (hs j)).eval_mono hMArg) (PolyBound.le_eval_comp _ _ M))⟩
        have hHLe : (funcCongrPoly (hs j)).eval MArg ≤
            ((funcCongrPoly (hs j)).comp (maxPolyFin (fun i => termBitPoly (args i)))).eval M :=
          PolyBound.le_eval_comp _ _ M
        simp only [compSubStepPoly]
        let mP := maxPolyFin (fun i => termBitPoly (args i))
        let pArgs := sumPolyFin (fun i => termCongrPoly (args i))
        let wSum := sumPolyFin (fun i => termBitPoly (args i))
        let wOut := (lenPoly (hs j)).comp mP
        let pH := (funcCongrPoly (hs j)).comp mP
        have ha1 := PolyBound.le_eval_add pArgs pH M
        have ha2 := PolyBound.le_eval_add (pArgs.add pH) ((PolyBound.const 16).mul wSum) M
        have ha3 := PolyBound.le_eval_add ((pArgs.add pH).add ((PolyBound.const 16).mul wSum))
          ((PolyBound.const 8).mul wOut) M
        have ha4 := PolyBound.le_eval_add
          (((pArgs.add pH).add ((PolyBound.const 16).mul wSum)).add ((PolyBound.const 8).mul wOut))
          (PolyBound.const 100) M
        dsimp only [mP, pArgs, wSum, wOut, pH] at ha1 ha2 ha3 ha4
        simp only [PolyBound.eval_mul, PolyBound.eval_const] at ha2 ha3 ha4 ⊢
        dsimp only [KIn, KHj, MArg] at hSumW hKHjLe hHLe ⊢
        clear dSub dB' dB eInRj eOutRj rOutRj rInRj ex₁ ex₂ he₁ mP pArgs wSum wOut pH KIn KHj
          hMArg MArg eInL eMidR eMidL eOutR eOutL rOutR rMidR stepMidR rOutL rMidL buildL rInL
          stepIn KMid KOut MMid hMMid mMidPoly hDef hSub
        omega)
      dB)
    (fun B dB => g0StarB_compileFunc_bvEq_congr g rMidL.wires rMidR.wires rMidL.lt rMidR.lt
      MMid hMMid hMMid eOutL eOutR B
      (fun φ hφ => List.mem_append_right _ (hDef φ hφ))
      (fun φ hφ => List.mem_append_right _ (hDef φ hφ))
      (fun j r hr => List.mem_append_left _ (mem_famEqList b b rMidL.wires rMidR.wires j hr))
      dB)
    dCont
  refine dPipe.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ Δ) BCont)
  have hSumMid : sumFinVec (fun j => (compSubStepPoly (hs j) args).eval M) ≤
      (sumPolyFin (fun j => compSubStepPoly (hs j) args)).eval M :=
    sumFinVec_le_sumPolyFin _ _ M (fun _ => Nat.le_refl _)
  have hSumWMid : KMid ≤
      (sumPolyFin (fun j => (lenPoly (hs j)).comp
        (maxPolyFin (fun i => termBitPoly (args i))))).eval M :=
    sumFinVec_le_sumPolyFin _ _ M fun j =>
      Nat.max_le.mpr
        ⟨Nat.le_trans (funcOutWidth_le_lenPoly (hs j) _)
          (Nat.le_trans ((lenPoly (hs j)).eval_mono hMArg) (PolyBound.le_eval_comp _ _ M)),
         Nat.le_trans (funcOutWidth_le_lenPoly (hs j) _)
          (Nat.le_trans ((lenPoly (hs j)).eval_mono hMArg) (PolyBound.le_eval_comp _ _ M))⟩
  have hKOutLe : KOut ≤ ((lenPoly g).comp mMidPoly).eval M :=
    Nat.max_le.mpr
      ⟨Nat.le_trans (funcOutWidth_le_lenPoly g _)
        (Nat.le_trans ((lenPoly g).eval_mono hMMid) (PolyBound.le_eval_comp _ _ M)),
       Nat.le_trans (funcOutWidth_le_lenPoly g _)
        (Nat.le_trans ((lenPoly g).eval_mono hMMid) (PolyBound.le_eval_comp _ _ M))⟩
  have hGLe : (funcCongrPoly g).eval MMid ≤ ((funcCongrPoly g).comp mMidPoly).eval M :=
    PolyBound.le_eval_comp _ _ M
  simp only [compAxBodyPoly]
  let mArgP := maxPolyFin (fun i => termBitPoly (args i))
  let pMid := sumPolyFin (fun j => compSubStepPoly (hs j) args)
  let wMidSum := sumPolyFin (fun j => (lenPoly (hs j)).comp mArgP)
  let wOut := (lenPoly g).comp mMidPoly
  let pG := (funcCongrPoly g).comp mMidPoly
  have ha1 := PolyBound.le_eval_add pMid pG M
  have ha2 := PolyBound.le_eval_add (pMid.add pG) ((PolyBound.const 16).mul wMidSum) M
  have ha3 := PolyBound.le_eval_add ((pMid.add pG).add ((PolyBound.const 16).mul wMidSum))
    ((PolyBound.const 8).mul wOut) M
  have ha4 := PolyBound.le_eval_add
    (((pMid.add pG).add ((PolyBound.const 16).mul wMidSum)).add ((PolyBound.const 8).mul wOut))
    (PolyBound.const 200) M
  dsimp only [mArgP, pMid, wMidSum, wOut, pG, mMidPoly] at ha1 ha2 ha3 ha4 hKOutLe hGLe
  simp only [PolyBound.eval_mul, PolyBound.eval_const] at ha2 ha3 ha4 ⊢
  dsimp only [KMid, KOut, MMid, mMidPoly] at hSumWMid hKOutLe hGLe ⊢
  clear dPipe dCont eInL eMidR eMidL eOutR eOutL rOutR rMidR stepMidR rOutL rMidL buildL rInL
    stepIn mArgP pMid wMidSum wOut pG KMid KOut hMMid MMid mMidPoly hMArg MArg hDef
  omega

/-- `G_1^*` derivation of `PV1EqAx.compAx`. -/
def g1StarB_pv1Eq_compAx {ctx k₀ k : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (g : PV1Func false k₀) (hs : Fin k₀ → PV1Func false k) (args : Fin k → PV1Term false ctx)
    (Γ Δ : List QForm) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.eq (.app (.comp g hs) args) (.app g (fun j => .app (hs j) args))) :: Δ)
      (polyCost
        ((proveEqPoly (compAxBodyPoly g hs args) (.app (.comp g hs) args)
          (.app g (fun j => .app (hs j) args))).eval M) Γ Δ) :=
  g1StarB_proveEqR env hA hM (.app (.comp g hs) args) (.app g (fun j => .app (hs j) args))
    (compAxBodyPoly g hs args) Γ Δ
    (fun _ {_ _} B' _ hDef dB =>
      let ⟨e₁, e₂⟩ := compileEqCircuit_parts_ext m env
        (.app (.comp g hs) args) (.app g (fun j => .app (hs j) args))
      g0StarB_compAx_bvEq env hA M hM g hs args e₁ e₂ B' hDef dB)

/-- `G_0^*` base-case identity for `compileFunc c₁ (.lrn ...)` when `wsL 0 = 0` over opaque wires. -/
def g0StarB_lrnBase_wires {k : Nat} {c₁ c₂ cTot : QCircuit}
    {wsL : Fin (k + 1) → Nat} {wsR : Fin k → Nat}
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1))
    (inL : ∀ i, Fin (wsL i) → Nat) (hinL : ∀ i j, inL i j < c₁.size)
    (inR : ∀ j, Fin (wsR j) → Nat) (hinR : ∀ j r, inR j r < c₂.size)
    (h0 : wsL 0 = 0)
    (M : Nat) (hML : maxBitBound (fun j => wsL j.succ) ≤ M) (hMR : maxBitBound wsR ≤ M)
    (eL : (compileFunc c₁ (.lrn base step0 step1 bound) inL hinL).circuit.Extends cTot)
    (eR : (compileFunc c₂ base inR hinR).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hRestEq : ∀ (j : Fin k) (r : Nat), r < Nat.max (wsL j.succ) (wsR j) →
      bvBitEq (circuitBitVec b (inL j.succ)) (circuitBitVec b (inR j)) r ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b (compileFunc c₁ (.lrn base step0 step1 bound) inL hinL).wires)
        (circuitBitVec b (compileFunc c₂ base inR hinR).wires) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost
        ((funcCongrPoly base).eval M +
          (funcOutWidth (.lrn base step0 step1 bound) wsL +
            funcOutWidth base wsR + 2) * 45000 + 70000) Γ Δ) := by
  have hWsEq : consBounds (wsL 0) (fun i => wsL i.succ) = wsL := by
    funext i; cases i using Fin.cases <;> rfl
  have WbdEq : funcOutWidth bound (consBounds (wsL 0) (fun i => wsL i.succ)) =
      funcOutWidth bound wsL := by rw [hWsEq]
  let W0 := wsL 0
  let Wba := funcOutWidth base (fun i => wsL i.succ)
  let Wbb := funcOutWidth base wsR
  let Wbd := funcOutWidth bound wsL
  let Wout := Nat.max Wba Wbd
  let rBaseL := compileFuncCore base c₁ (fun i => inL i.succ) (fun i => hinL i.succ)
  let h1 := c₁.size_le_of_extends (c₁.extends_of_logicExtends rBaseL.ext)
  let rZ := addConstFalse rBaseL.circuit
  let h2 := rBaseL.circuit.size_le_of_extends (rBaseL.circuit.extends_of_logicExtends rZ.ext)
  let eZ := c₁.logicExtends_trans rBaseL.ext rZ.ext
  let basePad := padWireVec Wout rBaseL.wires rZ.wire
  let hBasePad : ∀ j, basePad j < rZ.circuit.size :=
    padWireVec_lt Wout (fun j => Nat.lt_of_lt_of_le (rBaseL.lt j) h2) rZ.lt
  let hxZ : ∀ j, inL 0 j < rZ.circuit.size := fun j =>
    Nat.lt_of_lt_of_le (hinL 0 j) (Nat.le_trans h1 h2)
  let step0Fn := fun (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat)
      (he : rZ.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
      (hp : ∀ j, prevW j < c'.size) =>
    let hSz := c₁.size_le_of_extends (c₁.extends_of_logicExtends (c₁.logicExtends_trans eZ he))
    compileFuncCore step0 c' (consWires curW (consWires prevW (fun i => inL i.succ)))
      (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (hinL i.succ j) hSz)))
  let step1Fn := fun (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat)
      (he : rZ.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
      (hp : ∀ j, prevW j < c'.size) =>
    let hSz := c₁.size_le_of_extends (c₁.extends_of_logicExtends (c₁.logicExtends_trans eZ he))
    compileFuncCore step1 c' (consWires curW (consWires prevW (fun i => inL i.succ)))
      (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (hinL i.succ j) hSz)))
  let boundFn := fun (c' : QCircuit) (curW : Fin W0 → Nat)
      (he : rZ.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size) =>
    let hSz := c₁.size_le_of_extends (c₁.extends_of_logicExtends (c₁.logicExtends_trans eZ he))
    let rB := compileFuncCore bound c' (consWires curW (fun i => inL i.succ))
      (consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (hinL i.succ j) hSz))
    (⟨rB.circuit, fun j => rB.wires ⟨j.val, by rw [WbdEq]; exact j.isLt⟩,
      rB.ext, fun j => rB.lt _⟩ : CWireVec c' Wbd)
  let rEndL := compileLRNLoop rZ.circuit (inL 0) rZ.wire hxZ rZ.lt
    step0Fn step1Fn boundFn (Nat.le_max_right Wba Wbd) basePad hBasePad W0 (Nat.le_refl _)
  have eEndL : rEndL.circuit.Extends cTot := eL
  have eZTot : rZ.circuit.Extends cTot :=
    rZ.circuit.extends_trans (rZ.circuit.extends_of_logicExtends rEndL.ext) eEndL
  have eBaseL : rBaseL.circuit.Extends cTot :=
    rBaseL.circuit.extends_trans (rBaseL.circuit.extends_of_logicExtends rZ.ext) eZTot
  have mZ : qIff (.fvar (b + rZ.wire)) .bot ∈ Γ := mem_addConstFalse eZTot hDef
  let hPadEq : ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 (bvEqList (circuitBitVec b basePad) (circuitBitVec b rBaseL.wires) ++ Γ') Δ B' →
      GStarBounded 0 Γ' Δ (B' + polyCost (Wout * 1450 + 1450) Γ' Δ) := by
    intro Γ' B' hSub dB'
    have hMaxP : Nat.max Wout Wba = Wout := Nat.max_eq_left (Nat.le_max_left Wba Wbd)
    exact (g0StarBAccumCuts
      (bvBitEq (circuitBitVec b basePad) (circuitBitVec b rBaseL.wires))
      (isQFree_bvBitEq (bitVecAtom_circuitBitVec b _) (bitVecAtom_circuitBitVec b _))
      1400 7 B' (Nat.max Wout Wba)
      (fun r _ => Nat.le_of_eq
        (qSize_bvBitEq (bitVecAtom_circuitBitVec b _) (bitVecAtom_circuitBitVec b _) r))
      (fun r _ => g0StarB_padWireVec_bit (Nat.le_max_left Wba Wbd) rBaseL.wires rZ.wire b
        (List.mem_append_right _ (hSub _ mZ)) r)
      dB').mono (Nat.add_le_add_left (polyCost_mono (by rw [hMaxP]; omega) Γ' Δ) B')
  let d1 := g0StarB_chain_bvEq
    (bitVecAtom_circuitBitVec b rEndL.wires)
    (bitVecAtom_circuitBitVec b basePad)
    (bitVecAtom_circuitBitVec b (compileFunc c₂ base inR hinR).wires)
    (fun {Γ'} B' hSub dC =>
      g0StarB_symm_bvEq (bitVecAtom_circuitBitVec b rEndL.wires) (bitVecAtom_circuitBitVec b basePad)
        (fun B'' dC'' =>
          g0StarB_compileLRNLoop_zero_prefix 0 W0 (Nat.le_refl _) (Nat.le_of_eq (Nat.sub_zero W0).symm)
            eEndL B'' (fun φ hφ => hSub φ (hDef φ hφ)) (hSub _ mZ)
            (fun r hr _ => absurd (h0 ▸ hr) (Nat.not_lt_zero r)) dC'')
        dC)
    (fun {Γ'} B' hSub dC =>
      g0StarB_chain_bvEq
        (bitVecAtom_circuitBitVec b basePad)
        (bitVecAtom_circuitBitVec b rBaseL.wires)
        (bitVecAtom_circuitBitVec b (compileFunc c₂ base inR hinR).wires)
        (fun {_} B'' hSub2 dC'' => hPadEq B'' (fun a ha => hSub2 a (hSub a ha)) dC'')
        (fun {_} B'' hSub2 dC'' =>
          g0StarB_compileFunc_bvEq_congr base (fun i => inL i.succ) inR
            (fun i => hinL i.succ) hinR M hML hMR eBaseL eR B''
            (fun φ hφ => hSub2 φ (hSub φ (hDef φ hφ)))
            (fun φ hφ => hSub2 φ (hSub φ (hDef φ hφ)))
            (fun j r hr => hSub2 _ (hSub _ (hRestEq j r hr))) dC'')
        dC)
    dCont
  refine d1.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ Δ) BCont)
  have hW0z : W0 = 0 := h0
  have hMax1 : Nat.max Wout Wout = Wout := Nat.max_self Wout
  have hMax2 : Nat.max Wout Wba = Wout := Nat.max_eq_left (Nat.le_max_left Wba Wbd)
  have hMax3 : Nat.max Wout Wbb ≤ Wout + Wbb :=
    Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  have hMax4 : Nat.max Wba Wbb ≤ Wout + Wbb :=
    Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left Wba Wbd) (Nat.le_add_right _ _),
      Nat.le_add_left _ _⟩
  have hOutDef : funcOutWidth (.lrn base step0 step1 bound) wsL = Wout := rfl
  rw [hOutDef]
  dsimp only [W0, Wout, Wba, Wbb, Wbd] at hW0z hMax1 hMax2 hMax3 hMax4 ⊢
  clear hOutDef d1 dCont hPadEq mZ eBaseL eZTot eEndL rEndL boundFn step1Fn step0Fn hxZ hBasePad
    basePad eZ h2 rZ h1 rBaseL WbdEq hWsEq hDef hRestEq W0 Wout Wba Wbb Wbd
  simp only [hW0z, Nat.zero_add, Nat.one_mul, hMax1, hMax2]
  omega

/-- `compileFunc c₁ (.lrn ...)` extends `c₁`. -/
theorem compileFunc_lrn_extends {k : Nat} {c₁ cTot : QCircuit} {ws : Fin (k + 1) → Nat}
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1))
    (inW : ∀ i, Fin (ws i) → Nat) (hin : ∀ i j, inW i j < c₁.size)
    (eL : (compileFunc c₁ (.lrn base step0 step1 bound) inW hin).circuit.Extends cTot) :
    c₁.Extends cTot :=
  c₁.extends_trans
    (c₁.extends_of_logicExtends (compileFunc c₁ (.lrn base step0 step1 bound) inW hin).ext) eL

/-- Polynomial `pBody` for `lrnBase`. -/
def lrnBaseBodyPoly {ctx k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (ys : Fin k → PV1Term false ctx) : PolyBound :=
  let mArg := maxPolyFin (fun j => termBitPoly (ys j))
  let pArgs := sumPolyFin (fun j => termCongrPoly (ys j))
  let wArgs := sumPolyFin (fun j => termBitPoly (ys j))
  let pBase := (funcCongrPoly base).comp mArg
  let wLrn := termBitPoly (.app (.lrn base step0 step1 bound) (Fin.cases zeroTerm ys))
  let wBase := termBitPoly (.app base ys)
  (((pArgs.add pBase).add ((PolyBound.const 16).mul wArgs)).add
    ((PolyBound.const 50000).mul ((wLrn.add wBase).add (PolyBound.const 4)))).add
    (PolyBound.const 100000)

/-- `G_1^*` derivation of `PV1EqAx.lrnBase`. -/
def g1StarB_pv1Eq_lrnBase {ctx k : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (ys : Fin k → PV1Term false ctx)
    (Γ Δ : List QForm) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.eq (.app (.lrn base step0 step1 bound) (Fin.cases zeroTerm ys)) (.app base ys)) :: Δ)
      (polyCost
        ((proveEqPoly (lrnBaseBodyPoly base step0 step1 bound ys)
          (.app (.lrn base step0 step1 bound) (Fin.cases zeroTerm ys)) (.app base ys)).eval M)
        Γ Δ) :=
  g1StarB_proveEqR env hA hM
    (.app (.lrn base step0 step1 bound) (Fin.cases zeroTerm ys)) (.app base ys)
    (lrnBaseBodyPoly base step0 step1 bound ys) Γ Δ
    (fun b {Γ' Δ'} B' _ hDef dB => by
      let tL := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases zeroTerm ys)
      let tR := PV1Term.app base ys
      have ⟨e₁, e₂⟩ := compileEqCircuit_parts_ext m env tL tR
      let stepL := fun (i : Fin (k + 1)) (c' : QCircuit) =>
        compileTerm c' m env (Fin.cases zeroTerm ys i)
      let stepR := fun (j : Fin k) (c' : QCircuit) => compileTerm c' m env (ys j)
      let rArgsL := compileTermFam QCircuit.empty stepL
      let rArgsR := compileTermFam (compileTerm QCircuit.empty m env tL).circuit stepR
      have eArgsL : rArgsL.circuit.Extends (compileEqCircuit m env tL tR).1 :=
        compileFunc_lrn_extends base step0 step1 bound rArgsL.wires rArgsL.lt e₁
      have eArgsR : rArgsR.circuit.Extends (compileEqCircuit m env tL tR).1 :=
        rArgsR.circuit.extends_trans
          (rArgsR.circuit.extends_of_logicExtends
            (compileFunc rArgsR.circuit base rArgsR.wires rArgsR.lt).ext) e₂
      let stepLTail := fun (j : Fin k) (c' : QCircuit) => compileTerm c' m env (ys j)
      let rArgsLTail := compileTermFam (stepL 0 QCircuit.empty).circuit stepLTail
      have eArgsLTail : rArgsLTail.circuit.Extends (compileEqCircuit m env tL tR).1 := eArgsL
      let MArg := (maxPolyFin (fun j => termBitPoly (ys j))).eval M
      have hMArg : maxBitBound (fun j => termWidth m (ys j)) ≤ MArg :=
        maxBitBound_le fun j => Nat.le_trans (termWidth_le_poly m (ys j))
          (Nat.le_trans ((termBitPoly (ys j)).eval_mono hM)
            (le_eval_maxPolyFin (fun r => termBitPoly (ys r)) j M))
      have hML : maxBitBound (fun j => termWidth m (Fin.cases zeroTerm ys j.succ)) ≤ MArg := hMArg
      let KFam := sumFinVec (fun j => Nat.max (termWidth m (ys j)) (termWidth m (ys j)))
      let KOut := Nat.max (termWidth m tL) (termWidth m tR)
      let dPipe := g0StarB_pipe_ctx
        (K₁ := KFam) (Q₁ := 7 * KFam) (K₂ := KOut) (Q₂ := KOut * 7)
        (Nat.le_of_eq (famEqList_length b b rArgsLTail.wires rArgsR.wires))
        (qListSize_famEqList_le b b rArgsLTail.wires rArgsR.wires)
        (Nat.le_of_eq (accumList_length _ _))
        (qListSize_accumList_le _ 7 _ (fun r _ => Nat.le_of_eq
          (qSize_bvBitEq (bitVecAtom_circuitBitVec b _) (bitVecAtom_circuitBitVec b _) r)))
        (fun B1 dB1 => g0StarB_compileTermFam_congr stepLTail stepR eArgsLTail eArgsR
          (fun j => (termCongrPoly (ys j)).eval M) B1
          (fun j c₁' c₂' ex₁ ex₂ {Γ''} B'' hSub dB'' =>
            g0StarB_compileTerm_sameEnv_congr (ys j) env hA M hM ex₁ ex₂ B''
              (fun φ hφ => hSub φ (hDef φ hφ)) (fun φ hφ => hSub φ (hDef φ hφ)) dB'')
          dB1)
        (fun B2 dB2 =>
          g0StarB_lrnBase_wires base step0 step1 bound rArgsL.wires rArgsL.lt
            rArgsR.wires rArgsR.lt rfl MArg hML hMArg e₁ e₂ B2
            (fun φ hφ => List.mem_append_right _ (hDef φ hφ))
            (fun j r hr => List.mem_append_left _
              (mem_famEqList b b rArgsLTail.wires rArgsR.wires j hr))
            dB2)
        dB
      refine dPipe.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ' Δ') B')
      have hSumA : sumFinVec (fun j => (termCongrPoly (ys j)).eval M) ≤
          (sumPolyFin (fun j => termCongrPoly (ys j))).eval M :=
        sumFinVec_le_sumPolyFin _ _ M (fun _ => Nat.le_refl _)
      have hSumW : KFam ≤ (sumPolyFin (fun j => termBitPoly (ys j))).eval M :=
        sumFinVec_le_sumPolyFin _ _ M fun j =>
          Nat.max_le.mpr
            ⟨Nat.le_trans (termWidth_le_poly m (ys j)) ((termBitPoly (ys j)).eval_mono hM),
             Nat.le_trans (termWidth_le_poly m (ys j)) ((termBitPoly (ys j)).eval_mono hM)⟩
      have hBLe : (funcCongrPoly base).eval MArg ≤
          ((funcCongrPoly base).comp (maxPolyFin (fun j => termBitPoly (ys j)))).eval M :=
        PolyBound.le_eval_comp _ _ M
      have hWL : termWidth m tL ≤ (termBitPoly tL).eval M :=
        Nat.le_trans (termWidth_le_poly m tL) ((termBitPoly tL).eval_mono hM)
      have hWR : termWidth m tR ≤ (termBitPoly tR).eval M :=
        Nat.le_trans (termWidth_le_poly m tR) ((termBitPoly tR).eval_mono hM)
      have hKOut : KOut ≤ termWidth m tL + termWidth m tR :=
        Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
      let mArgP := maxPolyFin (fun j => termBitPoly (ys j))
      let pArgs := sumPolyFin (fun j => termCongrPoly (ys j))
      let wArgs := sumPolyFin (fun j => termBitPoly (ys j))
      let pBase := (funcCongrPoly base).comp mArgP
      let wLrn := termBitPoly tL
      let wBase := termBitPoly tR
      have hw1 := PolyBound.le_eval_add wLrn wBase M
      have hw2 := PolyBound.le_eval_add (wLrn.add wBase) (PolyBound.const 4) M
      have ha1 := PolyBound.le_eval_add pArgs pBase M
      have ha2 := PolyBound.le_eval_add (pArgs.add pBase) ((PolyBound.const 16).mul wArgs) M
      have ha3 := PolyBound.le_eval_add
        ((pArgs.add pBase).add ((PolyBound.const 16).mul wArgs))
        ((PolyBound.const 50000).mul ((wLrn.add wBase).add (PolyBound.const 4))) M
      have ha4 := PolyBound.le_eval_add
        (((pArgs.add pBase).add ((PolyBound.const 16).mul wArgs)).add
          ((PolyBound.const 50000).mul ((wLrn.add wBase).add (PolyBound.const 4))))
        (PolyBound.const 100000) M
      simp only [lrnBaseBodyPoly]
      dsimp only [mArgP, pArgs, wArgs, pBase, wLrn, wBase, tL, tR]
        at hw1 hw2 ha1 ha2 ha3 ha4 hWL hWR hKOut ⊢
      simp only [PolyBound.eval_mul, PolyBound.eval_const] at hw2 ha2 ha3 ha4
      have hOutTermL : funcOutWidth (.lrn base step0 step1 bound)
          (fun i => termWidth m (Fin.cases zeroTerm ys i)) =
          termWidth m (.app (.lrn base step0 step1 bound) (Fin.cases zeroTerm ys)) := rfl
      have hOutTermR : funcOutWidth base (fun j => termWidth m (ys j)) =
          termWidth m (.app base ys) := rfl
      rw [hOutTermL, hOutTermR]
      dsimp only [KFam, KOut, MArg, tL, tR] at hSumW hBLe hKOut ⊢
      clear dPipe dB eArgsLTail eArgsR eArgsL rArgsLTail rArgsR rArgsL stepLTail stepR stepL
        e₁ e₂ hDef hML hMArg mArgP pArgs wArgs pBase wLrn wBase
      have hPure : ∀ (KF SA SB WA WL WR KO Out1 Out2 Out3 Out4 WSum : Nat),
          KF ≤ WA → KO ≤ WL + WR → WL + WR ≤ WSum →
          SA + SB ≤ Out1 → Out1 + 17 * WA ≤ Out2 →
          Out2 + 50001 * (WSum + 5) ≤ Out3 → Out3 + 100001 ≤ Out4 →
          SA + 8 * KF + (SB + (WL + WR + 2) * 45000 + 70000) + KF + 7 * KF + KO + KO * 7 + 32 ≤
            Out4 := by
        intro KF SA SB WA WL WR KO Out1 Out2 Out3 Out4 WSum _ _ _ _ _ _ _
        clear hSumA hBLe hw1 hw2 ha1 ha2 ha3 ha4 hWL hWR hSumW KFam
        have hL : (WL + WR + 2) * 45000 + KO + KO * 7 ≤ 50001 * (WSum + 5) := by
          have h1 : (WL + WR + 2) * 45000 + KO + KO * 7 ≤ (WSum + 5) * 46000 := by omega
          rw [Nat.mul_comm (WSum + 5)] at h1
          exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (by decide))
        omega
      exact hPure _ _ _ _ _ _ _ _ _ _ _ _ hSumW
        hKOut (Nat.le_trans (Nat.add_le_add hWL hWR) hw1)
        (Nat.le_trans (Nat.add_le_add hSumA hBLe) ha1) ha2
        (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw2) _) ha3) ha4)

/-- Ex-falso in `G_0^*` from `.neg (.fvar (b + (addBvEqFlex c u v hu hv).wire)) ∈ Γ` when
both bit-vectors have width `0` (`hW : W = 0`). -/
def g0StarB_exFalso_notBvEq_width0 {W : Nat} {c cTot : QCircuit}
    {u : Fin W → Nat} {v : Fin 0 → Nat} {hu : ∀ j, u j < c.size} {hv : ∀ j, v j < c.size}
    (hW : W = 0) (hExt : (addBvEqFlex c u v hu hv).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hNotEq : .neg (.fvar (b + (addBvEqFlex c u v hu hv).wire)) ∈ Γ) :
    GStarBounded 0 Γ Δ (polyCost 25000 Γ Δ) := by
  let eqF := QForm.fvar (b + (addBvEqFlex c u v hu hv).wire)
  let dEq := g0StarB_addBvEqFlex_intro hExt (b := b) (Γ := Γ) (Δ := Δ) hDef
    (fun k hk => absurd (by simpa only [hW, Nat.max_self] using hk) (Nat.not_lt_zero k))
  let pRaw : GStarProof 0 (eqF :: Γ) Δ :=
    .cut (.neg eqF) (isSigmaQ_of_isQFree 0 rfl)
      (.ax (.neg eqF) (List.mem_cons_of_mem _ hNotEq) List.mem_cons_self)
      (.negL eqF (.ax eqF List.mem_cons_self List.mem_cons_self))
  let dContr : GStarBounded 0 (eqF :: Γ) Δ (polyCost 20 (eqF :: Γ) Δ) :=
    ⟨pRaw, by
      let A := ((eqF :: Γ).length + Δ.length + 20 + 20) ^ 2
      let M := seqSize (eqF :: Γ) Δ + 20 + 20
      have hA1 : 1 ≤ A := one_le_sq_add20 ((eqF :: Γ).length + Δ.length + 20)
      have hRaw : gStarSize pRaw ≤ 10 * M := by
        dsimp only [pRaw, M, gStarSize, seqSize, qListSize, qSize, eqF]
        omega
      exact Nat.le_trans hRaw
        (Nat.mul_le_mul_right M (Nat.le_trans (by decide : 10 ≤ 20)
          (Nat.le_mul_of_pos_right 20 hA1)))⟩
  exact (g0StarBCut eqF 1 rfl (Nat.le_refl 1) dEq dContr).mono
    (polyCost_mono (by
      have hm : Nat.max W 0 = 0 := by simp only [hW, Nat.max_self]
      rw [hm]; decide) Γ Δ)

/-! ## Section 2: Shifted `compileLRNLoop` Recurrence (`lrnStepEven`, `lrnStepOdd`) & `PV1EqAxData` -/

/-- Shifted bit-vector congruence between `shiftRightWires (s + 1) x₁ z₁` and
`shiftRightWires s x₂ z₂` when `W0a = d' + 1`, `W0b = d' + 1`, `x₂[d'] ↔ ⊥`, and
`x₁[j + 1] ↔ x₂[j]` for all `j < d'`. -/
def g0StarB_shiftRightWires_succ_shift {W0a W0b : Nat} (d' : Nat)
    (hW0a : W0a = d' + 1) (hW0b : W0b = d' + 1) (s : Nat)
    (x₁ : Fin W0a → Nat) (x₂ : Fin W0b → Nat) (z₁ z₂ b₁ b₂ : Nat) {Γ Δ : List QForm} (BCont : Nat)
    (hZ₁ : qIff (.fvar (b₁ + z₁)) .bot ∈ Γ) (hZ₂ : qIff (.fvar (b₂ + z₂)) .bot ∈ Γ)
    (hTop₂ : qIff (.fvar (b₂ + x₂ ⟨d', by omega⟩)) .bot ∈ Γ)
    (hShiftX : ∀ j (hj : j < d'),
      qIff (.fvar (b₁ + x₁ ⟨j + 1, by omega⟩)) (.fvar (b₂ + x₂ ⟨j, by omega⟩)) ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b₁ (shiftRightWires (s + 1) x₁ z₁))
        (circuitBitVec b₂ (shiftRightWires s x₂ z₂)) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost (Nat.max W0a W0b * 5800 + 5800) Γ Δ) := by
  subst hW0a
  subst hW0b
  let cur₁ := circuitBitVec b₁ (shiftRightWires (s + 1) x₁ z₁)
  let cur₂ := circuitBitVec b₂ (shiftRightWires s x₂ z₂)
  have hc₁ := bitVecAtom_circuitBitVec b₁ (shiftRightWires (s + 1) x₁ z₁)
  have hc₂ := bitVecAtom_circuitBitVec b₂ (shiftRightWires s x₂ z₂)
  exact (g0StarBAccumCuts (bvBitEq cur₁ cur₂) (isQFree_bvBitEq hc₁ hc₂) 5700 7 BCont
    (Nat.max (d' + 1) (d' + 1))
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hc₁ hc₂ k))
    (fun k hk => by
      let Γk := accumList (bvBitEq cur₁ cur₂) k ++ Γ
      have hkW : k < d' + 1 := by simpa only [Nat.max_self] using hk
      if h1 : k + s < d' then
        have h1a : k + (s + 1) < d' + 1 := by omega
        have h1b : k + s < d' + 1 := by omega
        have hIdx : (⟨k + (s + 1), h1a⟩ : Fin (d' + 1)) =
            ⟨(k + s) + 1, Nat.succ_lt_succ h1⟩ :=
          Fin.ext (Nat.add_assoc k s 1).symm
        have hGoal : bvBitEq cur₁ cur₂ k =
            qIff (.fvar (b₁ + x₁ ⟨(k + s) + 1, Nat.succ_lt_succ h1⟩))
              (.fvar (b₂ + x₂ ⟨k + s, Nat.lt_succ_of_lt h1⟩)) := by
          simp only [bvBitEq, cur₁, cur₂, bitAt, circuitBitVec, shiftRightWires,
            hkW, h1a, h1b, ↓reduceDIte, hIdx]
        exact (GStarBounded.ax (Δ := bvBitEq cur₁ cur₂ k :: Δ) _
          (List.mem_append_right _ (hShiftX (k + s) h1))
          (by rw [hGoal]; exact List.mem_cons_self)).mono (by
            have hs := seqSize_le_polyCost Γk (bvBitEq cur₁ cur₂ k :: Δ)
            have hE := polyCost_ext (P₁ := 1) (P₂ := 5700) (K := 1) (Q := 7) Γk Δ []
              [bvBitEq cur₁ cur₂ k]
              (by simp) (by
                have hq := qSize_bvBitEq hc₁ hc₂ k
                dsimp only [qListSize]
                rw [hq])
              (by decide) (by decide)
            simp only [List.nil_append, List.cons_append] at hE
            exact Nat.le_trans hs (Nat.le_trans hE
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))))
      else if h2 : k + s = d' then
        have h2a : ¬(k + (s + 1) < d' + 1) := by omega
        have h2b : k + s < d' + 1 := by omega
        have hIdx : (⟨k + s, h2b⟩ : Fin (d' + 1)) = ⟨d', Nat.lt_succ_self d'⟩ := by
          ext; exact h2
        have hGoal : bvBitEq cur₁ cur₂ k =
            qIff (.fvar (b₁ + z₁)) (.fvar (b₂ + x₂ ⟨d', Nat.lt_succ_self d'⟩)) := by
          simp only [bvBitEq, cur₁, cur₂, bitAt, circuitBitVec, shiftRightWires,
            hkW, h2a, h2b, ↓reduceDIte, hIdx]
        exact ((g0StarBRule (k := 2)
          ![.fvar (b₁ + z₁), .fvar (b₂ + x₂ ⟨d', Nat.lt_succ_self d'⟩)]
          (fun r => by fin_cases r <;> rfl)
          [BoolForm.iff (.var 0) .bot, BoolForm.iff (.var 1) .bot]
          (BoolForm.iff (.var 0) (.var 1)) Γk Δ (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact List.mem_append_right _ hZ₁
            · exact List.mem_append_right _ hTop₂)
          1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> decide), by decide⟩).castR
          (by rw [hGoal]; rfl)).mono (polyCost_mono (by decide) Γk Δ)
      else
        have h3a : ¬(k + (s + 1) < d' + 1) := by omega
        have h3b : ¬(k + s < d' + 1) := by omega
        have hGoal : bvBitEq cur₁ cur₂ k = qIff (.fvar (b₁ + z₁)) (.fvar (b₂ + z₂)) := by
          simp only [bvBitEq, cur₁, cur₂, bitAt, circuitBitVec, shiftRightWires,
            hkW, h3a, h3b, ↓reduceDIte]
        exact ((g0StarBRule (k := 2) ![.fvar (b₁ + z₁), .fvar (b₂ + z₂)]
          (fun r => by fin_cases r <;> rfl)
          [BoolForm.iff (.var 0) .bot, BoolForm.iff (.var 1) .bot]
          (BoolForm.iff (.var 0) (.var 1)) Γk Δ (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact List.mem_append_right _ hZ₁
            · exact List.mem_append_right _ hZ₂)
          1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> decide), by decide⟩).castR
          (by rw [hGoal]; rfl)).mono (polyCost_mono (by decide) Γk Δ))
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by omega) Γ Δ) BCont)

/-- Single-step 10-width shifted congruence for `compileLRNStep` comparing shift `s + 1` on `x₁`
against shift `s` on `x₂ = half(x₁)` (`W0a = d' + 1`, `W0b = d' + 1`, `s < d'`). -/
def g0StarB_compileLRNStep_shift {W0a Wouta Ws0a Ws1a Wbda W0b Woutb Ws0b Ws1b Wbdb : Nat}
    (d' : Nat) (hW0a : W0a = d' + 1) (hW0b : W0b = d' + 1)
    {c₁ c₂ cTot₁ cTot₂ : QCircuit} {x₁ : Fin W0a → Nat} {x₂ : Fin W0b → Nat} {z₁ z₂ : Nat}
    {hx₁ : ∀ j, x₁ j < c₁.size} {hz₁ : z₁ < c₁.size}
    {hx₂ : ∀ j, x₂ j < c₂.size} {hz₂ : z₂ < c₂.size}
    {step0a : ∀ (c' : QCircuit) (curW : Fin W0a → Nat) (prevW : Fin Wouta → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0a}
    {step0b : ∀ (c' : QCircuit) (curW : Fin W0b → Nat) (prevW : Fin Woutb → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0b}
    {step1a : ∀ (c' : QCircuit) (curW : Fin W0a → Nat) (prevW : Fin Wouta → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1a}
    {step1b : ∀ (c' : QCircuit) (curW : Fin W0b → Nat) (prevW : Fin Woutb → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1b}
    {bounda : ∀ (c' : QCircuit) (curW : Fin W0a → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbda}
    {boundb : ∀ (c' : QCircuit) (curW : Fin W0b → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbdb}
    (hWbda : Wbda ≤ Wouta) (hWbdb : Wbdb ≤ Woutb)
    (rPrev₁ : CWireVec c₁ Wouta) (rPrev₂ : CWireVec c₂ Woutb)
    (s : Nat) (hs : s < d') (hsa : s + 1 < W0a) (hsb : s < W0b)
    (e₁ : (compileLRNStep c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda rPrev₁ (s + 1) hsa).circuit.Extends cTot₁)
    (e₂ : (compileLRNStep c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb rPrev₂ s hsb).circuit.Extends cTot₂)
    (P0 P1 Pbd : Nat) {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hZ₁ : qIff (.fvar (b₁ + z₁)) .bot ∈ Γ) (hZ₂ : qIff (.fvar (b₂ + z₂)) .bot ∈ Γ)
    (hTop₂ : qIff (.fvar (b₂ + x₂ ⟨d', by omega⟩)) .bot ∈ Γ)
    (hShiftX : ∀ j (hj : j < d'),
      qIff (.fvar (b₁ + x₁ ⟨j + 1, by omega⟩)) (.fvar (b₂ + x₂ ⟨j, by omega⟩)) ∈ Γ)
    (hPrevEq : ∀ k < Nat.max Wouta Woutb,
      bvBitEq (circuitBitVec b₁ rPrev₁.wires) (circuitBitVec b₂ rPrev₂.wires) k ∈ Γ)
    (hS0 : ∀ {c₁' c₂' cur₁ cur₂ prev₁ prev₂ he₁ he₂ hc₁ hp₁ hc₂ hp₂},
      (step0a c₁' cur₁ prev₁ he₁ hc₁ hp₁).circuit.Extends cTot₁ →
      (step0b c₂' cur₂ prev₂ he₂ hc₂ hp₂).circuit.Extends cTot₂ →
      ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
        (∀ k < Nat.max W0a W0b, bvBitEq (circuitBitVec b₁ cur₁) (circuitBitVec b₂ cur₂) k ∈ Γ') →
        (∀ k < Nat.max Wouta Woutb, bvBitEq (circuitBitVec b₁ prev₁) (circuitBitVec b₂ prev₂) k ∈ Γ') →
        GStarBounded 0
          (bvEqList (circuitBitVec b₁ (step0a c₁' cur₁ prev₁ he₁ hc₁ hp₁).wires)
            (circuitBitVec b₂ (step0b c₂' cur₂ prev₂ he₂ hc₂ hp₂).wires) ++ Γ') Δ B' →
        GStarBounded 0 Γ' Δ (B' + polyCost P0 Γ' Δ))
    (hS1 : ∀ {c₁' c₂' cur₁ cur₂ prev₁ prev₂ he₁ he₂ hc₁ hp₁ hc₂ hp₂},
      (step1a c₁' cur₁ prev₁ he₁ hc₁ hp₁).circuit.Extends cTot₁ →
      (step1b c₂' cur₂ prev₂ he₂ hc₂ hp₂).circuit.Extends cTot₂ →
      ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
        (∀ k < Nat.max W0a W0b, bvBitEq (circuitBitVec b₁ cur₁) (circuitBitVec b₂ cur₂) k ∈ Γ') →
        (∀ k < Nat.max Wouta Woutb, bvBitEq (circuitBitVec b₁ prev₁) (circuitBitVec b₂ prev₂) k ∈ Γ') →
        GStarBounded 0
          (bvEqList (circuitBitVec b₁ (step1a c₁' cur₁ prev₁ he₁ hc₁ hp₁).wires)
            (circuitBitVec b₂ (step1b c₂' cur₂ prev₂ he₂ hc₂ hp₂).wires) ++ Γ') Δ B' →
        GStarBounded 0 Γ' Δ (B' + polyCost P1 Γ' Δ))
    (hBd : ∀ {c₁' c₂' cur₁ cur₂ he₁ he₂ hc₁ hc₂},
      (bounda c₁' cur₁ he₁ hc₁).circuit.Extends cTot₁ →
      (boundb c₂' cur₂ he₂ hc₂).circuit.Extends cTot₂ →
      ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
        (∀ k < Nat.max W0a W0b, bvBitEq (circuitBitVec b₁ cur₁) (circuitBitVec b₂ cur₂) k ∈ Γ') →
        GStarBounded 0
          (bvEqList (circuitBitVec b₁ (bounda c₁' cur₁ he₁ hc₁).wires)
            (circuitBitVec b₂ (boundb c₂' cur₂ he₂ hc₂).wires) ++ Γ') Δ B' →
        GStarBounded 0 Γ' Δ (B' + polyCost Pbd Γ' Δ))
    (dCont : GStarBounded 0
      (bvEqList
        (circuitBitVec b₁ (compileLRNStep c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda rPrev₁ (s + 1) hsa).wires)
        (circuitBitVec b₂ (compileLRNStep c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb rPrev₂ s hsb).wires) ++ Γ)
      Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost (P0 + P1 + Pbd +
        (W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2) *
          (W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2) * 400000)
        Γ Δ) :=
  let cur₁ := shiftRightWires (s + 1) x₁ z₁
  let cur₂ := shiftRightWires s x₂ z₂
  let h1a := c₁.size_le_of_extends (c₁.extends_of_logicExtends rPrev₁.ext)
  let h1b := c₂.size_le_of_extends (c₂.extends_of_logicExtends rPrev₂.ext)
  let hcur₁ : ∀ j, cur₁ j < rPrev₁.circuit.size := fun j =>
    Nat.lt_of_lt_of_le (shiftRightWires_lt (s + 1) hx₁ hz₁ j) h1a
  let hcur₂ : ∀ j, cur₂ j < rPrev₂.circuit.size := fun j =>
    Nat.lt_of_lt_of_le (shiftRightWires_lt s hx₂ hz₂ j) h1b
  let rZero₁ := addIsZero rPrev₁.circuit cur₁ hcur₁
  let rZero₂ := addIsZero rPrev₂.circuit cur₂ hcur₂
  let h2a := rPrev₁.circuit.size_le_of_extends (rPrev₁.circuit.extends_of_logicExtends rZero₁.ext)
  let h2b := rPrev₂.circuit.size_le_of_extends (rPrev₂.circuit.extends_of_logicExtends rZero₂.ext)
  let eZa := c₁.logicExtends_trans rPrev₁.ext rZero₁.ext
  let eZb := c₂.logicExtends_trans rPrev₂.ext rZero₂.ext
  let rS0₁ := step0a rZero₁.circuit cur₁ rPrev₁.wires eZa
    (fun j => Nat.lt_of_lt_of_le (hcur₁ j) h2a) (fun j => Nat.lt_of_lt_of_le (rPrev₁.lt j) h2a)
  let rS0₂ := step0b rZero₂.circuit cur₂ rPrev₂.wires eZb
    (fun j => Nat.lt_of_lt_of_le (hcur₂ j) h2b) (fun j => Nat.lt_of_lt_of_le (rPrev₂.lt j) h2b)
  let h3a := rZero₁.circuit.size_le_of_extends (rZero₁.circuit.extends_of_logicExtends rS0₁.ext)
  let h3b := rZero₂.circuit.size_le_of_extends (rZero₂.circuit.extends_of_logicExtends rS0₂.ext)
  let eS0a := c₁.logicExtends_trans eZa rS0₁.ext
  let eS0b := c₂.logicExtends_trans eZb rS0₂.ext
  let rS1₁ := step1a rS0₁.circuit cur₁ rPrev₁.wires eS0a
    (fun j => Nat.lt_of_lt_of_le (hcur₁ j) (Nat.le_trans h2a h3a))
    (fun j => Nat.lt_of_lt_of_le (rPrev₁.lt j) (Nat.le_trans h2a h3a))
  let rS1₂ := step1b rS0₂.circuit cur₂ rPrev₂.wires eS0b
    (fun j => Nat.lt_of_lt_of_le (hcur₂ j) (Nat.le_trans h2b h3b))
    (fun j => Nat.lt_of_lt_of_le (rPrev₂.lt j) (Nat.le_trans h2b h3b))
  let h4a := rS0₁.circuit.size_le_of_extends (rS0₁.circuit.extends_of_logicExtends rS1₁.ext)
  let h4b := rS0₂.circuit.size_le_of_extends (rS0₂.circuit.extends_of_logicExtends rS1₂.ext)
  let eS1a := c₁.logicExtends_trans eS0a rS1₁.ext
  let eS1b := c₂.logicExtends_trans eS0b rS1₂.ext
  let hBit0a : x₁ ⟨s + 1, hsa⟩ < rS1₁.circuit.size :=
    Nat.lt_of_lt_of_le (hx₁ ⟨s + 1, hsa⟩) (Nat.le_trans h1a (Nat.le_trans h2a (Nat.le_trans h3a h4a)))
  let hBit0b : x₂ ⟨s, hsb⟩ < rS1₂.circuit.size :=
    Nat.lt_of_lt_of_le (hx₂ ⟨s, hsb⟩) (Nat.le_trans h1b (Nat.le_trans h2b (Nat.le_trans h3b h4b)))
  let rRaw₁ := addBvIte rS1₁.circuit (Nat.max Ws0a Ws1a) (x₁ ⟨s + 1, hsa⟩) rS1₁.wires rS0₁.wires
    hBit0a rS1₁.lt (fun j => Nat.lt_of_lt_of_le (rS0₁.lt j) h4a)
  let rRaw₂ := addBvIte rS1₂.circuit (Nat.max Ws0b Ws1b) (x₂ ⟨s, hsb⟩) rS1₂.wires rS0₂.wires
    hBit0b rS1₂.lt (fun j => Nat.lt_of_lt_of_le (rS0₂.lt j) h4b)
  let h5a := rS1₁.circuit.size_le_of_extends (rS1₁.circuit.extends_of_logicExtends rRaw₁.ext)
  let h5b := rS1₂.circuit.size_le_of_extends (rS1₂.circuit.extends_of_logicExtends rRaw₂.ext)
  let eRawa := c₁.logicExtends_trans eS1a rRaw₁.ext
  let eRawb := c₂.logicExtends_trans eS1b rRaw₂.ext
  let rBd₁ := bounda rRaw₁.circuit cur₁ eRawa
    (fun j => Nat.lt_of_lt_of_le (hcur₁ j) (Nat.le_trans h2a (Nat.le_trans h3a (Nat.le_trans h4a h5a))))
  let rBd₂ := boundb rRaw₂.circuit cur₂ eRawb
    (fun j => Nat.lt_of_lt_of_le (hcur₂ j) (Nat.le_trans h2b (Nat.le_trans h3b (Nat.le_trans h4b h5b))))
  let h6a := rRaw₁.circuit.size_le_of_extends (rRaw₁.circuit.extends_of_logicExtends rBd₁.ext)
  let h6b := rRaw₂.circuit.size_le_of_extends (rRaw₂.circuit.extends_of_logicExtends rBd₂.ext)
  let rMin₁ := addBvMin rBd₁.circuit Wouta rRaw₁.wires rBd₁.wires
    (fun j => Nat.lt_of_lt_of_le (rRaw₁.lt j) h6a) rBd₁.lt
  let rMin₂ := addBvMin rBd₂.circuit Woutb rRaw₂.wires rBd₂.wires
    (fun j => Nat.lt_of_lt_of_le (rRaw₂.lt j) h6b) rBd₂.lt
  let h7a := rBd₁.circuit.size_le_of_extends (rBd₁.circuit.extends_of_logicExtends rMin₁.ext)
  let h7b := rBd₂.circuit.size_le_of_extends (rBd₂.circuit.extends_of_logicExtends rMin₂.ext)
  let rNext₁ := addBvIte rMin₁.circuit Wouta rZero₁.wire rPrev₁.wires rMin₁.wires
    (Nat.lt_of_lt_of_le rZero₁.lt
      (Nat.le_trans h3a (Nat.le_trans h4a (Nat.le_trans h5a (Nat.le_trans h6a h7a)))))
    (fun j => Nat.lt_of_lt_of_le (rPrev₁.lt j)
      (Nat.le_trans h2a (Nat.le_trans h3a (Nat.le_trans h4a (Nat.le_trans h5a (Nat.le_trans h6a h7a))))))
    rMin₁.lt
  let rNext₂ := addBvIte rMin₂.circuit Woutb rZero₂.wire rPrev₂.wires rMin₂.wires
    (Nat.lt_of_lt_of_le rZero₂.lt
      (Nat.le_trans h3b (Nat.le_trans h4b (Nat.le_trans h5b (Nat.le_trans h6b h7b)))))
    (fun j => Nat.lt_of_lt_of_le (rPrev₂.lt j)
      (Nat.le_trans h2b (Nat.le_trans h3b (Nat.le_trans h4b (Nat.le_trans h5b (Nat.le_trans h6b h7b))))))
    rMin₂.lt
  have exNext₁ : rNext₁.circuit.Extends cTot₁ := e₁
  have exNext₂ : rNext₂.circuit.Extends cTot₂ := e₂
  have exMin₁ : rMin₁.circuit.Extends cTot₁ :=
    rMin₁.circuit.extends_trans (rMin₁.circuit.extends_of_logicExtends rNext₁.ext) exNext₁
  have exMin₂ : rMin₂.circuit.Extends cTot₂ :=
    rMin₂.circuit.extends_trans (rMin₂.circuit.extends_of_logicExtends rNext₂.ext) exNext₂
  have exBd₁ : rBd₁.circuit.Extends cTot₁ :=
    rBd₁.circuit.extends_trans (rBd₁.circuit.extends_of_logicExtends rMin₁.ext) exMin₁
  have exBd₂ : rBd₂.circuit.Extends cTot₂ :=
    rBd₂.circuit.extends_trans (rBd₂.circuit.extends_of_logicExtends rMin₂.ext) exMin₂
  have exRaw₁ : rRaw₁.circuit.Extends cTot₁ :=
    rRaw₁.circuit.extends_trans (rRaw₁.circuit.extends_of_logicExtends rBd₁.ext) exBd₁
  have exRaw₂ : rRaw₂.circuit.Extends cTot₂ :=
    rRaw₂.circuit.extends_trans (rRaw₂.circuit.extends_of_logicExtends rBd₂.ext) exBd₂
  have exS1₁ : rS1₁.circuit.Extends cTot₁ :=
    rS1₁.circuit.extends_trans (rS1₁.circuit.extends_of_logicExtends rRaw₁.ext) exRaw₁
  have exS1₂ : rS1₂.circuit.Extends cTot₂ :=
    rS1₂.circuit.extends_trans (rS1₂.circuit.extends_of_logicExtends rRaw₂.ext) exRaw₂
  have exS0₁ : rS0₁.circuit.Extends cTot₁ :=
    rS0₁.circuit.extends_trans (rS0₁.circuit.extends_of_logicExtends rS1₁.ext) exS1₁
  have exS0₂ : rS0₂.circuit.Extends cTot₂ :=
    rS0₂.circuit.extends_trans (rS0₂.circuit.extends_of_logicExtends rS1₂.ext) exS1₂
  have exZ₁ : rZero₁.circuit.Extends cTot₁ :=
    rZero₁.circuit.extends_trans (rZero₁.circuit.extends_of_logicExtends rS0₁.ext) exS0₁
  have exZ₂ : rZero₂.circuit.Extends cTot₂ :=
    rZero₂.circuit.extends_trans (rZero₂.circuit.extends_of_logicExtends rS0₂.ext) exS0₂
  have hBitMem : qIff (.fvar (b₁ + x₁ ⟨s + 1, hsa⟩)) (.fvar (b₂ + x₂ ⟨s, hsb⟩)) ∈ Γ :=
    hShiftX s hs
  let qZ := qIff (.fvar (b₁ + rZero₁.wire)) (.fvar (b₂ + rZero₂.wire))
  let Γ1 := bvEqList (circuitBitVec b₁ cur₁) (circuitBitVec b₂ cur₂) ++ Γ
  let Γ2 := qZ :: Γ1
  let Γ3 := bvEqList (circuitBitVec b₁ rS0₁.wires) (circuitBitVec b₂ rS0₂.wires) ++ Γ2
  let Γ4 := bvEqList (circuitBitVec b₁ rS1₁.wires) (circuitBitVec b₂ rS1₂.wires) ++ Γ3
  let Γ5 := bvEqList (circuitBitVec b₁ rRaw₁.wires) (circuitBitVec b₂ rRaw₂.wires) ++ Γ4
  let Γ6 := bvEqList (circuitBitVec b₁ rBd₁.wires) (circuitBitVec b₂ rBd₂.wires) ++ Γ5
  let Γ7 := bvEqList (circuitBitVec b₁ rMin₁.wires) (circuitBitVec b₂ rMin₂.wires) ++ Γ6
  let subΓ2 : ∀ a ∈ Γ, a ∈ Γ2 := fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  let subΓ3 : ∀ a ∈ Γ, a ∈ Γ3 := fun _ h => List.mem_append_right _ (subΓ2 _ h)
  let subΓ4 : ∀ a ∈ Γ, a ∈ Γ4 := fun _ h => List.mem_append_right _ (subΓ3 _ h)
  let subΓ5 : ∀ a ∈ Γ, a ∈ Γ5 := fun _ h => List.mem_append_right _ (subΓ4 _ h)
  let subΓ6 : ∀ a ∈ Γ, a ∈ Γ6 := fun _ h => List.mem_append_right _ (subΓ5 _ h)
  let subΓ7 : ∀ a ∈ Γ, a ∈ Γ7 := fun _ h => List.mem_append_right _ (subΓ6 _ h)
  let hCtx7 := lrn_ctx7_len_sz
    (bvEqList (circuitBitVec b₁ cur₁) (circuitBitVec b₂ cur₂))
    (bvEqList (circuitBitVec b₁ rS0₁.wires) (circuitBitVec b₂ rS0₂.wires))
    (bvEqList (circuitBitVec b₁ rS1₁.wires) (circuitBitVec b₂ rS1₂.wires))
    (bvEqList (circuitBitVec b₁ rRaw₁.wires) (circuitBitVec b₂ rRaw₂.wires))
    (bvEqList (circuitBitVec b₁ rBd₁.wires) (circuitBitVec b₂ rBd₂.wires))
    (bvEqList (circuitBitVec b₁ rMin₁.wires) (circuitBitVec b₂ rMin₂.wires)) Γ qZ
  let dLeaf := dCont.weakenSubLPoly subΓ7 hCtx7.1 hCtx7.2
  let d7 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ rNext₁.wires)
    (bitVecAtom_circuitBitVec b₂ rNext₂.wires)
    (fun B dB => g0StarB_addBvIte_congr (Nat.le_refl Wouta) (Nat.le_refl Wouta)
      (Nat.le_refl Woutb) (Nat.le_refl Woutb) exNext₁ exNext₂ (Γ := Γ7) (Δ := Δ) B
      (fun φ hφ => subΓ7 φ (hDef₁ φ hφ)) (fun φ hφ => subΓ7 φ (hDef₂ φ hφ))
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)))))
      (fun k hk => subΓ7 _ (hPrevEq k hk))
      (fun _ hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) dB)
    dLeaf
  let d6 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ rMin₁.wires)
    (bitVecAtom_circuitBitVec b₂ rMin₂.wires)
    (fun B dB => g0StarB_addBvMin_congr hWbda hWbdb exMin₁ exMin₂ (Γ := Γ6) (Δ := Δ) B
      (fun φ hφ => subΓ6 φ (hDef₁ φ hφ)) (fun φ hφ => subΓ6 φ (hDef₂ φ hφ))
      (fun _ hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      (fun _ hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) dB)
    d7
  let d5 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ rBd₁.wires)
    (bitVecAtom_circuitBitVec b₂ rBd₂.wires)
    (fun B dB => hBd exBd₁ exBd₂ (Γ' := Γ5) B subΓ5
      (fun _ hk => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))))) dB)
    d6
  let d4 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ rRaw₁.wires)
    (bitVecAtom_circuitBitVec b₂ rRaw₂.wires)
    (fun B dB => g0StarB_addBvIte_congr (Nat.le_max_right Ws0a Ws1a) (Nat.le_max_left Ws0a Ws1a)
      (Nat.le_max_right Ws0b Ws1b) (Nat.le_max_left Ws0b Ws1b) exRaw₁ exRaw₂ (Γ := Γ4) (Δ := Δ) B
      (fun φ hφ => subΓ4 φ (hDef₁ φ hφ)) (fun φ hφ => subΓ4 φ (hDef₂ φ hφ)) (subΓ4 _ hBitMem)
      (fun _ hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
      (fun _ hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk))) dB)
    d5
  let d3 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ rS1₁.wires)
    (bitVecAtom_circuitBitVec b₂ rS1₂.wires)
    (fun B dB => hS1 exS1₁ exS1₂ (Γ' := Γ3) B subΓ3
      (fun _ hk => List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (mem_accumList_of_lt _ hk))))
      (fun k hk => subΓ3 _ (hPrevEq k hk)) dB)
    d4
  let d2 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ rS0₁.wires)
    (bitVecAtom_circuitBitVec b₂ rS0₂.wires)
    (fun B dB => hS0 exS0₁ exS0₂ (Γ' := Γ2) B subΓ2
      (fun _ hk => List.mem_cons_of_mem _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      (fun k hk => subΓ2 _ (hPrevEq k hk)) dB)
    d3
  let d1 := g0StarB_cut_single_cont qZ 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _))
    (g0StarB_addIsZero_congr exZ₁ exZ₂ (Γ := Γ1) (Δ := Δ)
      (fun φ hφ => List.mem_append_right _ (hDef₁ φ hφ))
      (fun φ hφ => List.mem_append_right _ (hDef₂ φ hφ))
      (fun _ hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)))
    d2
  let d0 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ cur₁) (bitVecAtom_circuitBitVec b₂ cur₂)
    (fun B dB => g0StarB_shiftRightWires_succ_shift d' hW0a hW0b s x₁ x₂ z₁ z₂ b₁ b₂ B
      hZ₁ hZ₂ hTop₂ hShiftX dB)
    d1
  d0.mono (Nat.add_le_add_left
    (polyCost_mono (compileLRNStep_congr_arith W0a Wouta Ws0a Ws1a Wbda W0b Woutb Ws0b Ws1b Wbdb
      P0 P1 Pbd _ _ rfl rfl) Γ Δ) BCont)

/-- Shifted 10-width `t`-iteration congruence (`t ≤ d'`) between `compileLRNLoop ... x₁ ... t` and
`compileLRNLoop ... x₂ ... (1 + t)` when `W0a = d' + 1`, `W0b = d' + 1`, `x₂[d'] ↔ ⊥`, and
`x₁[j + 1] ↔ x₂[j]` for `j < d'`. -/
def g0StarB_compileLRNLoop_half_shift {W0a Wouta Ws0a Ws1a Wbda W0b Woutb Ws0b Ws1b Wbdb : Nat}
    (d' : Nat) (hW0a : W0a = d' + 1) (hW0b : W0b = d' + 1)
    {c₁ c₂ cTot₁ cTot₂ : QCircuit} {x₁ : Fin W0a → Nat} {x₂ : Fin W0b → Nat} {z₁ z₂ : Nat}
    {hx₁ : ∀ j, x₁ j < c₁.size} {hz₁ : z₁ < c₁.size}
    {hx₂ : ∀ j, x₂ j < c₂.size} {hz₂ : z₂ < c₂.size}
    {step0a : ∀ (c' : QCircuit) (curW : Fin W0a → Nat) (prevW : Fin Wouta → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0a}
    {step0b : ∀ (c' : QCircuit) (curW : Fin W0b → Nat) (prevW : Fin Woutb → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0b}
    {step1a : ∀ (c' : QCircuit) (curW : Fin W0a → Nat) (prevW : Fin Wouta → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1a}
    {step1b : ∀ (c' : QCircuit) (curW : Fin W0b → Nat) (prevW : Fin Woutb → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1b}
    {bounda : ∀ (c' : QCircuit) (curW : Fin W0a → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbda}
    {boundb : ∀ (c' : QCircuit) (curW : Fin W0b → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbdb}
    (hWbda : Wbda ≤ Wouta) (hWbdb : Wbdb ≤ Woutb)
    {base₁ : Fin Wouta → Nat} {hb₁ : ∀ j, base₁ j < c₁.size}
    {base₂ : Fin Woutb → Nat} {hb₂ : ∀ j, base₂ j < c₂.size}
    (h1b : 1 ≤ W0b)
    (PInit P0 P1 Pbd : Nat) {b₁ b₂ : Nat}
    {Γ Δ : List QForm} (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ)
    (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hZ₁ : qIff (.fvar (b₁ + z₁)) .bot ∈ Γ) (hZ₂ : qIff (.fvar (b₂ + z₂)) .bot ∈ Γ)
    (hTop₂ : qIff (.fvar (b₂ + x₂ ⟨d', by omega⟩)) .bot ∈ Γ)
    (hShiftX : ∀ j (hj : j < d'),
      qIff (.fvar (b₁ + x₁ ⟨j + 1, by omega⟩)) (.fvar (b₂ + x₂ ⟨j, by omega⟩)) ∈ Γ)
    (hInit : ∀ (B' : Nat),
      GStarBounded 0
        (bvEqList
          (circuitBitVec b₁ base₁)
          (circuitBitVec b₂ (compileLRNLoop c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb hWbdb base₂ hb₂
            1 h1b).wires) ++ Γ) Δ B' →
      GStarBounded 0 Γ Δ (B' + polyCost PInit Γ Δ))
    (hS0 : ∀ {c₁' c₂' cur₁ cur₂ prev₁ prev₂ he₁ he₂ hc₁ hp₁ hc₂ hp₂},
      (step0a c₁' cur₁ prev₁ he₁ hc₁ hp₁).circuit.Extends cTot₁ →
      (step0b c₂' cur₂ prev₂ he₂ hc₂ hp₂).circuit.Extends cTot₂ →
      ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
        (∀ k < Nat.max W0a W0b, bvBitEq (circuitBitVec b₁ cur₁) (circuitBitVec b₂ cur₂) k ∈ Γ') →
        (∀ k < Nat.max Wouta Woutb, bvBitEq (circuitBitVec b₁ prev₁) (circuitBitVec b₂ prev₂) k ∈ Γ') →
        GStarBounded 0
          (bvEqList (circuitBitVec b₁ (step0a c₁' cur₁ prev₁ he₁ hc₁ hp₁).wires)
            (circuitBitVec b₂ (step0b c₂' cur₂ prev₂ he₂ hc₂ hp₂).wires) ++ Γ') Δ B' →
        GStarBounded 0 Γ' Δ (B' + polyCost P0 Γ' Δ))
    (hS1 : ∀ {c₁' c₂' cur₁ cur₂ prev₁ prev₂ he₁ he₂ hc₁ hp₁ hc₂ hp₂},
      (step1a c₁' cur₁ prev₁ he₁ hc₁ hp₁).circuit.Extends cTot₁ →
      (step1b c₂' cur₂ prev₂ he₂ hc₂ hp₂).circuit.Extends cTot₂ →
      ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
        (∀ k < Nat.max W0a W0b, bvBitEq (circuitBitVec b₁ cur₁) (circuitBitVec b₂ cur₂) k ∈ Γ') →
        (∀ k < Nat.max Wouta Woutb, bvBitEq (circuitBitVec b₁ prev₁) (circuitBitVec b₂ prev₂) k ∈ Γ') →
        GStarBounded 0
          (bvEqList (circuitBitVec b₁ (step1a c₁' cur₁ prev₁ he₁ hc₁ hp₁).wires)
            (circuitBitVec b₂ (step1b c₂' cur₂ prev₂ he₂ hc₂ hp₂).wires) ++ Γ') Δ B' →
        GStarBounded 0 Γ' Δ (B' + polyCost P1 Γ' Δ))
    (hBd : ∀ {c₁' c₂' cur₁ cur₂ he₁ he₂ hc₁ hc₂},
      (bounda c₁' cur₁ he₁ hc₁).circuit.Extends cTot₁ →
      (boundb c₂' cur₂ he₂ hc₂).circuit.Extends cTot₂ →
      ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
        (∀ k < Nat.max W0a W0b, bvBitEq (circuitBitVec b₁ cur₁) (circuitBitVec b₂ cur₂) k ∈ Γ') →
        GStarBounded 0
          (bvEqList (circuitBitVec b₁ (bounda c₁' cur₁ he₁ hc₁).wires)
            (circuitBitVec b₂ (boundb c₂' cur₂ he₂ hc₂).wires) ++ Γ') Δ B' →
        GStarBounded 0 Γ' Δ (B' + polyCost Pbd Γ' Δ)) :
    ∀ (t : Nat) (_ht : t ≤ d') (hda : t ≤ W0a) (hdb : 1 + t ≤ W0b),
      (compileLRNLoop c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda hWbda base₁ hb₁ t hda).circuit.Extends cTot₁ →
      (compileLRNLoop c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb hWbdb base₂ hb₂ (1 + t) hdb).circuit.Extends cTot₂ →
      ∀ (BCont : Nat),
        GStarBounded 0
          (bvEqList
            (circuitBitVec b₁
              (compileLRNLoop c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda hWbda base₁ hb₁ t hda).wires)
            (circuitBitVec b₂
              (compileLRNLoop c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb hWbdb base₂ hb₂ (1 + t) hdb).wires)
            ++ Γ) Δ BCont →
        GStarBounded 0 Γ Δ
          (BCont + polyCost (PInit + t * (P0 + P1 + Pbd +
            (W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2) *
              (W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2) * 410000))
            Γ Δ)
  | 0, _, _, _, _, _, BCont, dCont =>
      (hInit BCont dCont).mono (Nat.add_le_add_left (polyCost_mono (by
        simp only [Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _) Γ Δ) BCont)
  | t + 1, ht, hda, hdb, e₁, e₂, BCont, dCont => by
      have hAddB : 1 + (t + 1) = (1 + t) + 1 := (Nat.add_assoc 1 t 1).symm
      have hda' : t ≤ W0a := by omega
      have hdb' : 1 + t ≤ W0b := by omega
      let rPrev₁ := compileLRNLoop c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda hWbda base₁ hb₁ t hda'
      let rPrev₂ := compileLRNLoop c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb hWbdb base₂ hb₂ (1 + t) hdb'
      let s := W0b - ((1 + t) + 1)
      have hs : s < d' := by omega
      have hsa : s + 1 < W0a := by omega
      have hsb : s < W0b := by omega
      have hs1Eq : W0a - (t + 1) = s + 1 := by omega
      let rStep₁ := compileLRNStep c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda rPrev₁ (s + 1) hsa
      let rStep₂ := compileLRNStep c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb rPrev₂ s hsb
      have hEq1 : compileLRNLoop c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda hWbda base₁ hb₁
          (t + 1) hda = rStep₁ := by
        have hSub : ∀ (u₁ u₂ : Nat) (h₁ : u₁ < W0a) (h₂ : u₂ < W0a), u₁ = u₂ →
            compileLRNStep c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda rPrev₁ u₁ h₁ =
              compileLRNStep c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda rPrev₁ u₂ h₂
          | _, _, _, _, rfl => rfl
        exact hSub (W0a - (t + 1)) (s + 1) _ hsa hs1Eq
      have hEq2 : compileLRNLoop c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb hWbdb base₂ hb₂
          (1 + (t + 1)) hdb = rStep₂ := by
        cases hAddB
        rfl
      have eStep₁ : rStep₁.circuit.Extends cTot₁ := hEq1 ▸ e₁
      have eStep₂ : rStep₂.circuit.Extends cTot₂ := hEq2 ▸ e₂
      have ePrev₁ : rPrev₁.circuit.Extends cTot₁ :=
        rPrev₁.circuit.extends_trans (rPrev₁.circuit.extends_of_logicExtends
          (compileLRNStep_extends_prev c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda rPrev₁ (s + 1) hsa)) eStep₁
      have ePrev₂ : rPrev₂.circuit.Extends cTot₂ :=
        rPrev₂.circuit.extends_trans (rPrev₂.circuit.extends_of_logicExtends
          (compileLRNStep_extends_prev c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb rPrev₂ s hsb)) eStep₂
      let dCont' : GStarBounded 0
          (bvEqList (circuitBitVec b₁ rStep₁.wires) (circuitBitVec b₂ rStep₂.wires) ++ Γ) Δ BCont :=
        dCont.castL (by rw [hEq1, hEq2])
      exact (g0StarB_pipe_bvEq (bitVecAtom_circuitBitVec b₁ rPrev₁.wires)
        (bitVecAtom_circuitBitVec b₂ rPrev₂.wires) (bitVecAtom_circuitBitVec b₁ rStep₁.wires)
        (bitVecAtom_circuitBitVec b₂ rStep₂.wires)
        (fun B1 dB1 => g0StarB_compileLRNLoop_half_shift d' hW0a hW0b hWbda hWbdb h1b
          PInit P0 P1 Pbd hDef₁ hDef₂ hZ₁ hZ₂ hTop₂ hShiftX hInit hS0 hS1 hBd
          t (by omega) hda' hdb' ePrev₁ ePrev₂ B1 dB1)
        (fun B2 dB2 => g0StarB_compileLRNStep_shift d' hW0a hW0b hWbda hWbdb rPrev₁ rPrev₂
          s hs hsa hsb eStep₁ eStep₂ P0 P1 Pbd B2
          (fun φ hφ => List.mem_append_right _ (hDef₁ φ hφ))
          (fun φ hφ => List.mem_append_right _ (hDef₂ φ hφ))
          (List.mem_append_right _ hZ₁) (List.mem_append_right _ hZ₂)
          (List.mem_append_right _ hTop₂)
          (fun j hj => List.mem_append_right _ (hShiftX j hj))
          (fun _ hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
          (fun {_ _ _ _ _ _ _ _ _ _ _ _} ex0a ex0b {_} B' hSub hcEq hpEq dB =>
            hS0 ex0a ex0b B' (fun a ha => hSub a (List.mem_append_right _ ha)) hcEq hpEq dB)
          (fun {_ _ _ _ _ _ _ _ _ _ _ _} ex1a ex1b {_} B' hSub hcEq hpEq dB =>
            hS1 ex1a ex1b B' (fun a ha => hSub a (List.mem_append_right _ ha)) hcEq hpEq dB)
          (fun {_ _ _ _ _ _ _ _} exba exbb {_} B' hSub hcEq dB =>
            hBd exba exbb B' (fun a ha => hSub a (List.mem_append_right _ ha)) hcEq dB) dB2)
        dCont').mono (Nat.add_le_add_left (polyCost_mono (by
          let S := W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2
          have hSS : S ≤ S * S := Nat.le_mul_of_pos_left S (by dsimp only [S]; omega)
          have hm : Nat.max Wouta Woutb ≤ S :=
            Nat.max_le.mpr ⟨by dsimp only [S]; omega, by dsimp only [S]; omega⟩
          have hMul : (t + 1) * (P0 + P1 + Pbd + S * S * 410000) =
              t * (P0 + P1 + Pbd + S * S * 410000) + (P0 + P1 + Pbd + S * S * 410000) := by
            rw [Nat.add_mul, Nat.one_mul]
          have hLin : ∀ Q : Nat, S ≤ Q → (P0 + P1 + Pbd + Q * 400000) + 8 * Nat.max Wouta Woutb +
              8 * Nat.max Wouta Woutb + 32 ≤ P0 + P1 + Pbd + Q * 410000 := by
            intro Q _; omega
          have hStepLe := hLin (S * S) hSS
          change (PInit + t * (P0 + P1 + Pbd + S * S * 410000)) +
            (P0 + P1 + Pbd + S * S * 400000) + 8 * Nat.max Wouta Woutb +
            8 * Nat.max Wouta Woutb + 32 ≤ PInit + (t + 1) * (P0 + P1 + Pbd + S * S * 410000)
          rw [hMul]
          omega) Γ Δ) BCont)

/-- Extract `qIff (.fvar (bR + xR ⟨0, _⟩)) .bot` from `uXP = Fin.cases zS0 (shiftRightWires 1 uX2 zH)`
(`x = s0(half(x))`) and `uXP = xR` when `W = d' + 1` and `WR = d' + 1`. -/
def g0StarB_even_lsb_bot {d' W WR : Nat} {cP cTotP : QCircuit}
    {uXP : Fin W → Nat} {zS0 : Nat} {uX2 : Fin W → Nat} {zH : Nat}
    {huXP : ∀ j, uXP j < cP.size}
    {hs0 : ∀ j, (Fin.cases zS0 (shiftRightWires 1 uX2 zH) : Fin (W + 1) → Nat) j < cP.size}
    (xR : Fin WR → Nat) (hW : W = d' + 1) (hWR : WR = d' + 1)
    (eEqP : (addBvEqFlex cP uXP (Fin.cases zS0 (shiftRightWires 1 uX2 zH)) huXP hs0).circuit.Extends cTotP)
    {bP bR : Nat} {Γ Δ : List QForm}
    (hDefP : ∀ φ ∈ circuitDefList cTotP bP, φ ∈ Γ)
    (hS0Z : qIff (.fvar (bP + zS0)) .bot ∈ Γ)
    (hEqP : .fvar (bP +
      (addBvEqFlex cP uXP (Fin.cases zS0 (shiftRightWires 1 uX2 zH)) huXP hs0).wire) ∈ Γ)
    (hXEq : ∀ k < Nat.max W WR,
      bvBitEq (circuitBitVec bP uXP) (circuitBitVec bR xR) k ∈ Γ) :
    GStarBounded 0 Γ (qIff (.fvar (bR + xR ⟨0, by omega⟩)) .bot :: Δ)
      (polyCost ((d' + 2) * 23000 + 90000) Γ Δ) := by
  subst hWR
  let s0W : Fin (W + 1) → Nat := Fin.cases zS0 (shiftRightWires 1 uX2 zH)
  let goal := qIff (.fvar (bR + xR ⟨0, Nat.succ_pos d'⟩)) .bot
  let ΓE := bvEqList (circuitBitVec bP uXP) (circuitBitVec bP s0W) ++ Γ
  have h0W : 0 < W := by omega
  have h0W1 : 0 < W + 1 := by omega
  have h0MaxP : 0 < Nat.max W (W + 1) := Nat.lt_of_lt_of_le h0W1 (Nat.le_max_right W (W + 1))
  have h0MaxX : 0 < Nat.max W (d' + 1) := Nat.lt_of_lt_of_le h0W (Nat.le_max_left W (d' + 1))
  have hm0P : qIff (.fvar (bP + uXP ⟨0, h0W⟩)) (.fvar (bP + zS0)) ∈ ΓE := by
    have hm := mem_accumList_of_lt
      (bvBitEq (circuitBitVec bP uXP) (circuitBitVec bP s0W)) h0MaxP
    have hEqF : bvBitEq (circuitBitVec bP uXP) (circuitBitVec bP s0W) 0 =
        qIff (.fvar (bP + uXP ⟨0, h0W⟩)) (.fvar (bP + zS0)) := by
      have hZ0 : (⟨0, h0W1⟩ : Fin (W + 1)) = 0 := rfl
      simp only [bvBitEq, s0W, bitAt, circuitBitVec, h0W, h0W1, ↓reduceDIte, hZ0, Fin.cases_zero]
    rw [← hEqF]; exact List.mem_append_left _ hm
  have hm0X : qIff (.fvar (bP + uXP ⟨0, h0W⟩)) (.fvar (bR + xR ⟨0, Nat.succ_pos d'⟩)) ∈ ΓE := by
    have hm := hXEq 0 h0MaxX
    have hEqF : bvBitEq (circuitBitVec bP uXP) (circuitBitVec bR xR) 0 =
        qIff (.fvar (bP + uXP ⟨0, h0W⟩)) (.fvar (bR + xR ⟨0, Nat.succ_pos d'⟩)) := by
      simp only [bvBitEq, bitAt, circuitBitVec, h0W, Nat.succ_pos d', ↓reduceDIte]
    rw [← hEqF]; exact List.mem_append_right _ hm
  let dLeaf : GStarBounded 0 ΓE (goal :: Δ)
      (polyCost ((d' + 2) * 10 + 1450) Γ (goal :: Δ)) :=
    ((g0StarBRule (k := 3)
      ![.fvar (bP + uXP ⟨0, h0W⟩), .fvar (bP + zS0), .fvar (bR + xR ⟨0, Nat.succ_pos d'⟩)]
      (fun r => by fin_cases r <;> rfl)
      [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) .bot]
      (BoolForm.iff (.var 2) .bot) ΓE Δ (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact hm0P
        · exact hm0X
        · exact List.mem_append_right _ hS0Z)
      1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).mono
      (polyCost_mono_consR _ _ Δ goal)).dropAppendLPoly
        (K := W + 1) (Q := (W + 1) * 7)
        (by
          simp only [bvEqList, bvEqListN, accumList_length]
          exact Nat.max_le.mpr ⟨Nat.le_succ W, Nat.le_refl _⟩)
        (by
          have hq := qListSize_accumList_le
            (bvBitEq (circuitBitVec bP uXP) (circuitBitVec bP s0W)) 7 (Nat.max W (W + 1))
            (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec bP _)
              (bitVecAtom_circuitBitVec bP _) k))
          have hm : Nat.max W (W + 1) ≤ W + 1 := Nat.max_le.mpr ⟨Nat.le_succ W, Nat.le_refl _⟩
          exact Nat.le_trans hq (Nat.mul_le_mul_right 7 hm))
      |>.mono (polyCost_mono (by
        subst hW; clear hm0P hm0X h0MaxP h0MaxX eEqP hEqP hXEq
        omega) Γ (goal :: Δ))
  let dEl := ((g0StarB_addBvEqFlex_elim eEqP (Γ := Γ) (Δ := goal :: Δ) _ hDefP hEqP dLeaf).mono
    (polyCost_add_self Γ (goal :: Δ))).dropRPoly
      (Rsz := 7) (by dsimp only [goal, qIff, qSize]; decide)
  exact dEl.mono (polyCost_mono (by
    subst hW
    have hm : Nat.max (d' + 1) (d' + 1 + 1) ≤ d' + 2 := Nat.max_le.mpr ⟨by omega, by omega⟩
    clear dEl dLeaf hm0P hm0X h0MaxP h0MaxX eEqP hEqP hXEq
    omega) Γ Δ)

/-- Extract `.fvar (bR + xR ⟨0, _⟩)` from `¬(uXP = Fin.cases zS0 (shiftRightWires 1 uX2 zH))`
(`¬(x = s0(half(x)))`), `uXP = uX2`, and `uXP = xR` when `W = d' + 1` and `WR = d' + 1`. -/
def g0StarB_odd_lsb_true {d' W WR : Nat} {cP cTotP : QCircuit}
    {uXP : Fin W → Nat} {zS0 : Nat} {uX2 : Fin W → Nat} {zH : Nat}
    {huXP : ∀ j, uXP j < cP.size}
    {hs0 : ∀ j, (Fin.cases zS0 (shiftRightWires 1 uX2 zH) : Fin (W + 1) → Nat) j < cP.size}
    (xR : Fin WR → Nat) (hW : W = d' + 1) (hWR : WR = d' + 1)
    (eEqP : (addBvEqFlex cP uXP (Fin.cases zS0 (shiftRightWires 1 uX2 zH)) huXP hs0).circuit.Extends cTotP)
    {bP bR : Nat} {Γ Δ : List QForm}
    (hDefP : ∀ φ ∈ circuitDefList cTotP bP, φ ∈ Γ)
    (hS0Z : qIff (.fvar (bP + zS0)) .bot ∈ Γ)
    (hHZ : qIff (.fvar (bP + zH)) .bot ∈ Γ)
    (hNotEqP : .neg (.fvar (bP +
      (addBvEqFlex cP uXP (Fin.cases zS0 (shiftRightWires 1 uX2 zH)) huXP hs0).wire)) ∈ Γ)
    (hX12 : ∀ k < Nat.max W W,
      bvBitEq (circuitBitVec bP uXP) (circuitBitVec bP uX2) k ∈ Γ)
    (hXEq : ∀ k < Nat.max W WR,
      bvBitEq (circuitBitVec bP uXP) (circuitBitVec bR xR) k ∈ Γ) :
    GStarBounded 0 Γ (.fvar (bR + xR ⟨0, by omega⟩) :: Δ)
      (polyCost ((d' + 2) * 15000 + 30000) Γ Δ) := by
  subst hWR
  let s0W : Fin (W + 1) → Nat := Fin.cases zS0 (shiftRightWires 1 uX2 zH)
  let lsb := QForm.fvar (bR + xR ⟨0, Nat.succ_pos d'⟩)
  let eqP := QForm.fvar (bP + (addBvEqFlex cP uXP s0W huXP hs0).wire)
  have h0W : 0 < W := by omega
  have h0W1 : 0 < W + 1 := by omega
  let dPos : GStarBounded 0 (lsb :: Γ) (lsb :: Δ) (polyCost 1400 (lsb :: Γ) (lsb :: Δ)) :=
    (GStarBounded.ax lsb List.mem_cons_self List.mem_cons_self).mono
      (Nat.le_trans (seqSize_le_polyCost _ _) (polyCost_mono (by omega) _ _))
  let ΓF := QForm.neg lsb :: Γ
  let F : Nat → QForm := bvBitEq (circuitBitVec bP uXP) (circuitBitVec bP s0W)
  have hA1 := bitVecAtom_circuitBitVec bP uXP
  have hA2 := bitVecAtom_circuitBitVec bP s0W
  let ΓLeaf := accumList F (Nat.max W (W + 1)) ++ ΓF
  let dEqIntro := g0StarB_addBvEqFlex_intro eEqP (b := bP) (Γ := ΓLeaf) (Δ := lsb :: Δ)
    (fun φ hφ => List.mem_append_right _ (List.mem_cons_of_mem _ (hDefP φ hφ)))
    (fun k hk => List.mem_append_left _ (mem_accumList_of_lt F hk))
  let dContr := g0StarBRuleR (k := 2) ![eqP, lsb] (fun r => by fin_cases r <;> rfl)
    [.var 0, .neg (.var 0)] (.var 1) (eqP :: ΓLeaf) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ hNotEqP)))
    1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide), by decide⟩
  let dLeaf := (g0StarBCut eqP 1 rfl (Nat.le_refl 1) dEqIntro dContr).dropAppendLPoly
    (K := W + 1) (Q := (W + 1) * 7)
    (by
      simp only [accumList_length]
      exact Nat.max_le.mpr ⟨Nat.le_succ W, Nat.le_refl _⟩)
    (by
      have hq := qListSize_accumList_le F 7 (Nat.max W (W + 1))
        (fun k _ => Nat.le_of_eq (qSize_bvBitEq hA1 hA2 k))
      have hm : Nat.max W (W + 1) ≤ W + 1 := Nat.max_le.mpr ⟨Nat.le_succ W, Nat.le_refl _⟩
      exact Nat.le_trans hq (Nat.mul_le_mul_right 7 hm))
  let dNegRaw := g0StarBAccumCuts F (isQFree_bvBitEq hA1 hA2) 1500 7 _ (Nat.max W (W + 1))
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hA1 hA2 k))
    (fun k hk => by
      let Γk := accumList F k ++ ΓF
      cases k with
      | zero =>
          have hm0X : qIff (.fvar (bP + uXP ⟨0, h0W⟩)) lsb ∈ Γk := by
            have hm := hXEq 0 (Nat.lt_of_lt_of_le h0W (Nat.le_max_left W (d' + 1)))
            have hEqF : bvBitEq (circuitBitVec bP uXP) (circuitBitVec bR xR) 0 =
                qIff (.fvar (bP + uXP ⟨0, h0W⟩)) lsb := by
              simp only [bvBitEq, lsb, bitAt, circuitBitVec, h0W, Nat.succ_pos d', ↓reduceDIte]
            rw [← hEqF]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
          have hGoal0 : F 0 = qIff (.fvar (bP + uXP ⟨0, h0W⟩)) (.fvar (bP + zS0)) := by
            have hZ0 : (⟨0, h0W1⟩ : Fin (W + 1)) = 0 := rfl
            simp only [F, bvBitEq, s0W, bitAt, circuitBitVec, h0W, h0W1, ↓reduceDIte,
              hZ0, Fin.cases_zero]
          exact (((g0StarBRuleR (k := 3)
            ![.fvar (bP + uXP ⟨0, h0W⟩), lsb, .fvar (bP + zS0)]
            (fun r => by fin_cases r <;> rfl)
            [BoolForm.iff (.var 0) (.var 1), .neg (.var 1), BoolForm.iff (.var 2) .bot]
            (BoolForm.iff (.var 0) (.var 2)) Γk (lsb :: Δ) (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl
              · exact hm0X
              · exact List.mem_append_right _ List.mem_cons_self
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hS0Z))
            1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castRPoly
            (Δ₂ := F 0 :: lsb :: Δ) (by rw [hGoal0]; rfl)).dropRPoly
            (R := F 0) (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq hA1 hA2 0))).mono
            (polyCost_mono (by omega) Γk (lsb :: Δ))
      | succ j =>
          have hj1 : j + 1 < W + 1 := by
            have hm : Nat.max W (W + 1) = W + 1 := Nat.max_eq_right (Nat.le_succ W)
            omega
          have hjW : j < W := by omega
          if hj1W : j + 1 < W then
            have hm12 : qIff (.fvar (bP + uXP ⟨j + 1, hj1W⟩)) (.fvar (bP + uX2 ⟨j + 1, hj1W⟩)) ∈ Γk := by
              have hm := hX12 (j + 1) (Nat.lt_of_lt_of_le hj1W (Nat.le_max_left W W))
              have hEqF : bvBitEq (circuitBitVec bP uXP) (circuitBitVec bP uX2) (j + 1) =
                  qIff (.fvar (bP + uXP ⟨j + 1, hj1W⟩)) (.fvar (bP + uX2 ⟨j + 1, hj1W⟩)) := by
                simp only [bvBitEq, bitAt, circuitBitVec, hj1W, ↓reduceDIte]
              rw [← hEqF]
              exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
            have hSuccF : (⟨j + 1, hj1⟩ : Fin (W + 1)) = (⟨j, hjW⟩ : Fin W).succ := rfl
            have hGoalS : F (j + 1) =
                qIff (.fvar (bP + uXP ⟨j + 1, hj1W⟩)) (.fvar (bP + uX2 ⟨j + 1, hj1W⟩)) := by
              simp only [F, bvBitEq, s0W, bitAt, circuitBitVec, hj1W, hj1, ↓reduceDIte,
                hSuccF, Fin.cases_succ, shiftRightWires]
            exact (GStarBounded.ax (Δ := F (j + 1) :: lsb :: Δ) _ hm12
              (by rw [hGoalS]; exact List.mem_cons_self)).mono (by
                have hs := seqSize_le_polyCost Γk (F (j + 1) :: lsb :: Δ)
                have hE := polyCost_ext (P₁ := 1) (P₂ := 1500) (K := 1) (Q := 7) Γk (lsb :: Δ) []
                  [F (j + 1)]
                  (by simp) (by
                    have hq := qSize_bvBitEq hA1 hA2 (j + 1)
                    dsimp only [qListSize, F]; rw [hq])
                  (by omega) (by omega)
                simp only [List.nil_append, List.cons_append] at hE
                exact Nat.le_trans hs (Nat.le_trans hE
                  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))))
          else
            have hSuccF : (⟨j + 1, hj1⟩ : Fin (W + 1)) = (⟨j, hjW⟩ : Fin W).succ := rfl
            have hGoalTop : F (j + 1) = qIff .bot (.fvar (bP + zH)) := by
              simp only [F, bvBitEq, s0W, bitAt, circuitBitVec, hj1W, hj1, ↓reduceDIte,
                hSuccF, Fin.cases_succ, shiftRightWires]
            exact (((g0StarBRuleR (k := 1) ![.fvar (bP + zH)] (fun r => by fin_cases r; rfl)
              [BoolForm.iff (.var 0) .bot] (BoolForm.iff .bot (.var 0)) Γk (lsb :: Δ) (by decide)
              (fun g hg => by
                rcases List.mem_singleton.mp hg with rfl
                exact List.mem_append_right _ (List.mem_cons_of_mem _ hHZ))
              1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
              ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castRPoly
              (Δ₂ := F (j + 1) :: lsb :: Δ) (by rw [hGoalTop]; rfl)).dropRPoly
              (R := F (j + 1)) (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq hA1 hA2 (j + 1)))).mono
              (polyCost_mono (by omega) Γk (lsb :: Δ)))
    dLeaf
  let dNeg := (dNegRaw.mono (polyCost_add_self ΓF (lsb :: Δ))).mono
    (polyCost_mono (P₂ := (d' + 2) * 14000 + 25000) (by
      have hm : Nat.max W (W + 1) = W + 1 := Nat.max_eq_right (Nat.le_succ W)
      rw [hm]; subst hW
      clear dNegRaw dLeaf dContr dEqIntro dPos eEqP hNotEqP hX12 hXEq
      omega) ΓF (lsb :: Δ))
  exact ((g0StarB_caseSplit lsb 1 rfl (Nat.le_refl 1) dPos dNeg).dropRPoly
    (R := lsb) (Rsz := 1) (Nat.le_refl 1)).mono (polyCost_mono (by omega) Γ Δ)

/-- Pure `Nat` budget bound for `g0StarB_addBvMin_eq_condLeB_wires` (zero circuits in scope). -/
theorem addBvMin_eq_condLeB_arith (W W₁ W₂ W₁' W₂' WC1 WC2 WmaxC Pstep : Nat)
    (hWm : WmaxC = Nat.max WC1 WC2)
    (hPs : Pstep = (W₁ + W₂ + 1) * 24500 + 46000) :
    ((W₁ + W₂ + W₁' + W₂' + 1) * 32000 + 32000) +
      (15000 + ((32 + Nat.max W WmaxC + Nat.max W WmaxC * 7) +
        (Nat.max W WmaxC * (Pstep + 7 + 2) + Pstep + 1)) + 9 + 6) + 7 + 6 ≤
      (W + W₁ + W₂ + W₁' + W₂' + WC1 + WC2 + 2) *
        (W + W₁ + W₂ + W₁' + W₂' + WC1 + WC2 + 2) * 150000 := by
  let S := W + W₁ + W₂ + W₁' + W₂' + WC1 + WC2 + 2
  have hS2 : 2 ≤ S := by omega
  have hmC : WmaxC ≤ WC1 + WC2 := by rw [hWm]; exact Nat.max_le.mpr ⟨by omega, by omega⟩
  have hmW : Nat.max W WmaxC ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hPS : Pstep + 7 + 2 ≤ S * 50000 := by omega
  have hMul' : Nat.max W WmaxC * (Pstep + 7 + 2) ≤ S * S * 50000 := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul hmW hPS
  have h2S : 2 * S ≤ S * S := Nat.mul_le_mul_right S hS2
  have hSub : W₁ + W₂ + W₁' + W₂' + 1 ≤ S := by omega
  have hP : Pstep ≤ S * 50000 := by omega
  have hLin : ∀ (X MW SQ : Nat), 2 * S ≤ SQ → MW ≤ S → X ≤ SQ * 50000 →
      ((W₁ + W₂ + W₁' + W₂' + 1) * 32000 + 32000) +
        (15000 + ((32 + MW + MW * 7) + (X + Pstep + 1)) + 9 + 6) + 7 + 6 ≤ SQ * 150000 := by
    intro X MW SQ _ _ _
    clear hMul' hmW hPS h2S hPs hWm hmC
    omega
  exact hLin _ (Nat.max W WmaxC) (S * S) h2S hmW hMul'

/-- Opaque wire-level bridge proving bitwise equality between `addBvMin cL W uL vL` (`W₂ ≤ W`)
and `compileFunc cCond .cond inCond` when `inCond 0` is the single wire of `addBvLeFlex cLe u0 v0`
and `(uL, vL)` agree bitwise with `(u0, v0)` and `(inCond 1, inCond 2)`. -/
def g0StarB_addBvMin_eq_condLeB_wires {W W₁ W₂ W₁' W₂' : Nat} {wsC : Fin 3 → Nat}
    {cL cLe cCond cTot : QCircuit}
    {uL : Fin W₁ → Nat} {vL : Fin W₂ → Nat} {huL : ∀ j, uL j < cL.size} {hvL : ∀ j, vL j < cL.size}
    {u0 : Fin W₁' → Nat} {v0 : Fin W₂' → Nat} {hu0 : ∀ j, u0 j < cLe.size} {hv0 : ∀ j, v0 j < cLe.size}
    (inCond : ∀ j : Fin 3, Fin (wsC j) → Nat) (hinC : ∀ j r, inCond j r < cCond.size)
    (hW₂ : W₂ ≤ W) (hWs0 : wsC 0 = 1)
    (hWire0 : inCond 0 ⟨0, hWs0 ▸ Nat.zero_lt_one⟩ = (addBvLeFlex cLe u0 v0 hu0 hv0).wire)
    (eMinL : (addBvMin cL W uL vL huL hvL).circuit.Extends cTot)
    (eLe0 : (addBvLeFlex cLe u0 v0 hu0 hv0).circuit.Extends cTot)
    (eCondR : (compileFunc cCond .cond inCond hinC).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hU0 : ∀ k < Nat.max W₁ W₁', bvBitEq (circuitBitVec b uL) (circuitBitVec b u0) k ∈ Γ)
    (hV0 : ∀ k < Nat.max W₂ W₂', bvBitEq (circuitBitVec b vL) (circuitBitVec b v0) k ∈ Γ)
    (hU1 : ∀ k < Nat.max W₁ (wsC 1), bvBitEq (circuitBitVec b uL) (circuitBitVec b (inCond 1)) k ∈ Γ)
    (hV1 : ∀ k < Nat.max W₂ (wsC 2), bvBitEq (circuitBitVec b vL) (circuitBitVec b (inCond 2)) k ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b (addBvMin cL W uL vL huL hvL).wires)
        (circuitBitVec b (compileFunc cCond .cond inCond hinC).wires) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((W + W₁ + W₂ + W₁' + W₂' + wsC 1 + wsC 2 + 2) *
        (W + W₁ + W₂ + W₁' + W₂' + wsC 1 + wsC 2 + 2) * 150000) Γ Δ) := by
  let rLeL := addBvLeFlex cL uL vL huL hvL
  let rLe0 := addBvLeFlex cLe u0 v0 hu0 hv0
  have eLeL : rLeL.circuit.Extends cTot := by
    dsimp only [addBvMin] at eMinL
    let h1 := cL.size_le_of_extends (cL.extends_of_logicExtends rLeL.ext)
    let rI := addBvIte rLeL.circuit W rLeL.wire uL vL rLeL.lt
      (fun j => Nat.lt_of_lt_of_le (huL j) h1) (fun j => Nat.lt_of_lt_of_le (hvL j) h1)
    exact rLeL.circuit.extends_trans (rLeL.circuit.extends_of_logicExtends rI.ext) eMinL
  dsimp only [compileFunc, compileFuncCore] at eCondR ⊢
  let rZC := addIsZero cCond (inCond 0) (hinC 0)
  let hsC := cCond.size_le_of_extends (cCond.extends_of_logicExtends rZC.ext)
  let WmaxC := Nat.max (wsC 1) (wsC 2)
  let rIC := addBvIte rZC.circuit WmaxC rZC.wire (inCond 2) (inCond 1) rZC.lt
    (fun j => Nat.lt_of_lt_of_le (hinC 2 j) hsC) (fun j => Nat.lt_of_lt_of_le (hinC 1 j) hsC)
  have eIC : rIC.circuit.Extends cTot := eCondR
  have eZC : rZC.circuit.Extends cTot :=
    rZC.circuit.extends_trans (rZC.circuit.extends_of_logicExtends rIC.ext) eIC
  let qCond := qIff (.fvar (b + rLeL.wire)) (.fvar (b + rLe0.wire))
  let qZC := qIff (.fvar (b + rZC.wire)) (.neg (.fvar (b + rLeL.wire)))
  let dCond := g0StarB_addBvLeFlex_congr eLeL eLe0 (Γ := Γ) (Δ := Δ) hDef hDef hU0 hV0
  let dZC : GStarBounded 0 (qCond :: Γ) (qZC :: Δ) (polyCost 15000 (qCond :: Γ) Δ) := by
    let zF := QForm.fvar (b + rZC.wire)
    let nLe0 := QForm.neg (.fvar (b + rLe0.wire))
    let imp1 := QForm.imp zF nLe0
    let imp2 := QForm.imp nLe0 zF
    let dFwd : GStarBounded 0 (zF :: qCond :: Γ) (nLe0 :: qZC :: Δ)
        (polyCost 4600 (zF :: qCond :: Γ) (qZC :: Δ)) := by
      let idx0 : Fin (wsC 0) := ⟨0, hWs0 ▸ Nat.zero_lt_one⟩
      let qEl := qIff (.fvar (b + inCond 0 idx0)) .bot
      have dEl := g0StarB_addIsZero_elim_bit (inCond 0) (hinC 0) eZC
        (Γ := zF :: qCond :: Γ) (Δ := nLe0 :: qZC :: Δ)
        (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hDef φ hφ)))
        List.mem_cons_self idx0
      have dStep := g0StarBRuleR (k := 1) ![.fvar (b + rLe0.wire)] (fun r => by fin_cases r; rfl)
        [BoolForm.iff (.var 0) .bot] (.neg (.var 0)) (qEl :: zF :: qCond :: Γ) (qZC :: Δ) (by decide)
        (fun g hg => by
          rcases List.mem_singleton.mp hg with rfl
          change qIff (.fvar (b + rLe0.wire)) .bot ∈ qEl :: zF :: qCond :: Γ
          dsimp only [qEl, idx0]
          rw [hWire0]
          exact List.mem_cons_self)
        1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
      exact ((g0StarBCut qEl 7 rfl (by dsimp only [qEl, qIff, qSize]; decide) dEl dStep).dropRPoly
        (R := nLe0) (Rsz := 2) (by dsimp only [nLe0, qSize]; decide)).mono
        (polyCost_mono (by rw [hWs0]; omega) _ _)
    let dImp1 := gStarB_impR_poly zF nLe0 1 2 (Nat.le_refl 1) (by dsimp only [nLe0, qSize]; decide) dFwd
    let dBwd : GStarBounded 0 (nLe0 :: imp1 :: qCond :: Γ) (zF :: qZC :: Δ)
        (polyCost 4600 (nLe0 :: imp1 :: qCond :: Γ) (qZC :: Δ)) := by
      let qBot := qIff (.fvar (b + rLe0.wire)) .bot
      have dBot := g0StarBRule (k := 1) ![.fvar (b + rLe0.wire)] (fun r => by fin_cases r; rfl)
        [.neg (.var 0)] (BoolForm.iff (.var 0) .bot)
        (nLe0 :: imp1 :: qCond :: Γ) (zF :: qZC :: Δ) (by decide)
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
        1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
      have dIn := g0StarB_addIsZero_intro (inCond 0) (hinC 0) eZC
        (Γ := qBot :: nLe0 :: imp1 :: qCond :: Γ) (Δ := qZC :: Δ)
        (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hDef φ hφ)))))
        (fun j => by
          have hj0 : j = ⟨0, hWs0 ▸ Nat.zero_lt_one⟩ := by
            ext; dsimp only; omega
          rw [hj0, hWire0]; exact List.mem_cons_self)
      exact ((g0StarBCut qBot 7 rfl (by dsimp only [qBot, qIff, qSize]; decide)
        dBot (dIn.mono (polyCost_mono_consR _ _ (qZC :: Δ) zF))).dropRPoly
        (R := zF) (Rsz := 1) (Nat.le_refl 1)).mono
        (polyCost_mono (by rw [hWs0]; omega) _ _)
    let dImp2 := gStarB_impR_poly nLe0 zF 2 1 (by dsimp only [nLe0, qSize]; decide) (Nat.le_refl 1) dBwd
    let dBridge := g0StarBRuleR (k := 3)
      ![.fvar (b + rLeL.wire), .fvar (b + rLe0.wire), zF]
      (fun r => by fin_cases r <;> rfl)
      [BoolForm.iff (.var 0) (.var 1), .imp (.var 2) (.neg (.var 1)), .imp (.neg (.var 1)) (.var 2)]
      (BoolForm.iff (.var 2) (.neg (.var 0)))
      (imp2 :: imp1 :: qCond :: Γ) Δ (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self)
      1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
    exact ((g0StarBCut imp1 4 rfl (by dsimp only [imp1, zF, nLe0, qSize]; decide) dImp1
      (g0StarBCut imp2 4 rfl (by dsimp only [imp2, zF, nLe0, qSize]; decide) dImp2 dBridge)).dropRPoly
      (R := qZC) (Rsz := 9) (by dsimp only [qZC, qIff, qSize]; decide)).mono
      (polyCost_mono (by omega) _ _)
  let outA := circuitBitVec b (addBvMin cL W uL vL huL hvL).wires
  let outB := circuitBitVec b rIC.wires
  let uLA := circuitBitVec b uL; let vLA := circuitBitVec b vL
  let u1B := circuitBitVec b (inCond 1); let v1B := circuitBitVec b (inCond 2)
  have hOutA := bitVecAtom_circuitBitVec b (addBvMin cL W uL vL huL hvL).wires
  have hOutB := bitVecAtom_circuitBitVec b rIC.wires
  have hULA := bitVecAtom_circuitBitVec b uL; have hVLA := bitVecAtom_circuitBitVec b vL
  have hU1B := bitVecAtom_circuitBitVec b (inCond 1)
  have hV1B := bitVecAtom_circuitBitVec b (inCond 2)
  let Γ2 := qZC :: qCond :: Γ
  let Pstep := (W₁ + W₂ + 1) * 24500 + 46000
  let dLoop := g0StarBAccumCuts (bvBitEq outA outB) (isQFree_bvBitEq hOutA hOutB) Pstep 7 _
    (Nat.max W WmaxC) (fun k _ => Nat.le_of_eq (qSize_bvBitEq hOutA hOutB k))
    (fun k _ => by
      let Γk := accumList (bvBitEq outA outB) k ++ Γ2
      let goal := bvBitEq outA outB k
      let iteA := qIte (.fvar (b + rLeL.wire)) (bitAt uLA k) (bitAt vLA k)
      let iteB := qIte (.fvar (b + rZC.wire)) (bitAt v1B k) (bitAt u1B k)
      let qSA := qIff (bitAt outA k) iteA
      let qSB := qIff (bitAt outB k) iteB
      let qU := bvBitEq uLA u1B k; let qV := bvBitEq vLA v1B k
      let qMid := qIff iteA iteB
      have dSA := g0StarB_addBvMin_bit hW₂ eMinL (Γ := Γk) (Δ := goal :: Δ)
        (fun φ hφ => List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hDef φ hφ)))) k
      have dSB : GStarBounded 0 (qSA :: Γk) (qSB :: goal :: Δ)
          (polyCost 9000 (qSA :: Γk) (goal :: Δ)) := by
        if hkC : k < WmaxC then
          exact ((g0StarB_addBvIte_wire eIC (Γ := qSA :: Γk) (Δ := goal :: Δ)
            (fun φ hφ => List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hDef φ hφ)))))
            ⟨k, hkC⟩).castR (by
              simp only [qSB, outB, iteB, v1B, u1B, bitAt, circuitBitVec, hkC, ↓reduceDIte]
              rfl)).mono (polyCost_mono (by omega) _ _)
        else
          have hk1 : ¬(k < wsC 1) :=
            Nat.not_lt.mpr (Nat.le_trans (Nat.le_max_left _ _) (Nat.not_lt.mp hkC))
          have hk2 : ¬(k < wsC 2) :=
            Nat.not_lt.mpr (Nat.le_trans (Nat.le_max_right _ _) (Nat.not_lt.mp hkC))
          exact ((g0StarBRule (k := 1) ![.fvar (b + rZC.wire)] (fun r => by fin_cases r; rfl)
            [] (BoolForm.iff .bot (qIteBF (.var 0) .bot .bot)) (qSA :: Γk) (goal :: Δ)
            (by decide) (fun _ h => nomatch h) 1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl)
            (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).castR (by
              simp only [BoolForm.inst, inst_qIteBF, qSB, outB, iteB, v1B, u1B, bitAt,
                hkC, hk1, hk2, ↓reduceDIte]; rfl)).mono (polyCost_mono (by omega) _ _)
      have dU := g0StarB_bvBitEq_any hULA hU1B (qSB :: qSA :: Γk) (goal :: Δ)
        (fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hU1 j hj)))))) k
      have dV := g0StarB_bvBitEq_any hVLA hV1B (qU :: qSB :: qSA :: Γk) (goal :: Δ)
        (fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hV1 j hj))))))) k
      have dMid := g0StarBRuleR (k := 6)
        ![.fvar (b + rLeL.wire), .fvar (b + rZC.wire),
          bitAt uLA k, bitAt u1B k, bitAt vLA k, bitAt v1B k]
        (fun r => by
          fin_cases r <;> (first
            | rfl | exact isQFree_bitAt hULA k | exact isQFree_bitAt hU1B k
            | exact isQFree_bitAt hVLA k | exact isQFree_bitAt hV1B k))
        [BoolForm.iff (.var 1) (.neg (.var 0)),
         BoolForm.iff (.var 2) (.var 3), BoolForm.iff (.var 4) (.var 5)]
        (BoolForm.iff (qIteBF (.var 0) (.var 2) (.var 4)) (qIteBF (.var 1) (.var 5) (.var 3)))
        (qV :: qU :: qSB :: qSA :: Γk) (goal :: Δ) (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_self)
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r <;> (first
            | rfl | exact Nat.le_of_eq (qSize_bitAt hULA k)
            | exact Nat.le_of_eq (qSize_bitAt hU1B k)
            | exact Nat.le_of_eq (qSize_bitAt hVLA k)
            | exact Nat.le_of_eq (qSize_bitAt hV1B k)))
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
      have hIAQF : IsQFree iteA = true := isQFree_qIte rfl (isQFree_bitAt hULA k) (isQFree_bitAt hVLA k)
      have hIBQF : IsQFree iteB = true := isQFree_qIte rfl (isQFree_bitAt hV1B k) (isQFree_bitAt hU1B k)
      have hIASz : qSize iteA ≤ 8 := by
        dsimp only [iteA, uLA, vLA]; simp only [qIte, qSize, qSize_bitAt hULA k, qSize_bitAt hVLA k]; omega
      have hIBSz : qSize iteB ≤ 8 := by
        dsimp only [iteB, u1B, v1B]; simp only [qIte, qSize, qSize_bitAt hV1B k, qSize_bitAt hU1B k]; omega
      have dFin := g0StarBRuleR (k := 4) ![bitAt outA k, bitAt outB k, iteA, iteB]
        (fun r => by
          fin_cases r; exact isQFree_bitAt hOutA k; exact isQFree_bitAt hOutB k; exact hIAQF; exact hIBQF)
        [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3), BoolForm.iff (.var 2) (.var 3)]
        (BoolForm.iff (.var 0) (.var 1)) (qMid :: qV :: qU :: qSB :: qSA :: Γk) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · exact List.mem_cons_self)
        8 (by omega)
        (fun r => by
          fin_cases r
          · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hOutA k)) (by omega)
          · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hOutB k)) (by omega)
          · exact hIASz
          · exact hIBSz)
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
      have hMidSz : qSize qMid ≤ 38 := by dsimp only [qMid]; simp only [qIff, qSize]; omega
      have dAll := g0StarBCut qSA 25 (isQFree_qIff (isQFree_bitAt hOutA k) hIAQF)
        (by dsimp only [qSA, outA]; simp only [qIff, qSize, qSize_bitAt hOutA k]; omega) dSA
        (g0StarBCut qSB 25 (isQFree_qIff (isQFree_bitAt hOutB k) hIBQF)
          (by dsimp only [qSB, outB]; simp only [qIff, qSize, qSize_bitAt hOutB k]; omega) dSB
          (g0StarBCut qU 7 (isQFree_bvBitEq hULA hU1B k) (Nat.le_of_eq (qSize_bvBitEq hULA hU1B k)) dU
            (g0StarBCut qV 7 (isQFree_bvBitEq hVLA hV1B k) (Nat.le_of_eq (qSize_bvBitEq hVLA hV1B k)) dV
              (g0StarBCut qMid 38 (isQFree_qIff hIAQF hIBQF) hMidSz
                (dMid.dropRPoly (Rsz := 38) hMidSz) dFin))))
      exact (dAll.dropRPoly (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq hOutA hOutB k))).mono
        (polyCost_mono (P₂ := Pstep) (by dsimp only [Pstep]; omega) Γk Δ))
    (dCont.weakenSubLPolyBase (Γ₂ := Γ2)
      (K := Nat.max W WmaxC) (Q := Nat.max W WmaxC * 7)
      (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      (by simp only [Γ2, List.length_cons]; omega)
      (by simp only [Γ2, qListSize]; omega)
      (Nat.le_of_eq (accumList_length _ _))
      (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq (qSize_bvBitEq hOutA hOutB k))))
  let dLoop1 := g0StarB_cut_single_cont qZC 9 rfl (Nat.le_refl 9)
    dZC (dLoop.mono ((Nat.add_assoc BCont _ _).le.trans
      (Nat.add_le_add_left (polyCost_add_self Γ2 Δ) BCont)))
  let dLoop0 := g0StarB_cut_single_cont qCond 7 rfl (Nat.le_refl 7)
    dCond dLoop1
  exact dLoop0.mono (Nat.add_le_add_left
    (polyCost_mono
      (addBvMin_eq_condLeB_arith W W₁ W₂ W₁' W₂' (wsC 1) (wsC 2) WmaxC Pstep rfl rfl) Γ Δ) BCont)

/-- Zero-bit right shift `shiftRightWires 0 u z` is extensionally identical to `u`. -/
theorem shiftRightWires_zero {W : Nat} (u : Fin W → Nat) (z : Nat) :
    shiftRightWires 0 u z = u := by
  funext ⟨k, hk⟩
  simp only [shiftRightWires, Nat.add_zero, hk, ↓reduceDIte]

/-- Polynomial `polyCost` envelope for `g0StarB_extract_par_lsb`. -/
def extractParPoly {ctx : Nat} (x : PV1Term false ctx) : PolyBound :=
  let wx := (termBitPoly x).add (PolyBound.const 4)
  (((PolyBound.const 2).mul (termCongrPoly x)).add ((PolyBound.const 30000).mul wx)).add
    (PolyBound.const 120000)

/-- Lower bound on `(extractParPoly x).eval M` (zero circuits in scope). -/
theorem extractParPoly_eval_ge {ctx : Nat} (x : PV1Term false ctx) (M : Nat) :
    2 * (termCongrPoly x).eval M + 30000 * ((termBitPoly x).eval M + 4) + 120000 ≤
      (extractParPoly x).eval M := by
  have hw := PolyBound.le_eval_add (termBitPoly x) (PolyBound.const 4) M
  have hc2 := PolyBound.le_eval_add
    ((PolyBound.const 2).mul (termCongrPoly x))
    ((PolyBound.const 30000).mul ((termBitPoly x).add (PolyBound.const 4))) M
  have hc3 := PolyBound.le_eval_add
    (((PolyBound.const 2).mul (termCongrPoly x)).add
      ((PolyBound.const 30000).mul ((termBitPoly x).add (PolyBound.const 4))))
    (PolyBound.const 120000) M
  simp only [extractParPoly]
  simp only [PolyBound.eval_mul, PolyBound.eval_const] at hw hc2 hc3
  have hm : 30000 * ((termBitPoly x).eval M + 4) ≤
      30001 * (((termBitPoly x).add (PolyBound.const 4)).eval M) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Pure `Nat` budget bounds for `g0StarB_extract_par_lsb` (zero circuits in scope). -/
theorem extract_par_lsb_arith (d' Px Wx Out : Nat)
    (hd : d' + 1 ≤ Wx)
    (hOut : 2 * Px + 30000 * (Wx + 4) + 120000 ≤ Out) :
    (Px + ((d' + 2) * 23000 + 90000 + (400 * 1 + 1000) + 7 + 5 + 2 + 2) + 8 * (d' + 1)) + 2 + 2 ≤ Out ∧
    (Px + (Px + ((d' + 2) * 15000 + 30000) + 8 * (d' + 1)) + 8 * (d' + 1)) + 1 + 2 ≤ Out := by
  have hm1 : (d' + 2) * 24000 ≤ 30000 * (Wx + 4) := by
    rw [Nat.mul_comm (d' + 2)]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hGen : ∀ Z : Nat, (d' + 2) * 24000 ≤ Z → 2 * Px + Z + 120000 ≤ Out →
      (Px + ((d' + 2) * 23000 + 90000 + (400 * 1 + 1000) + 7 + 5 + 2 + 2) + 8 * (d' + 1)) + 2 + 2 ≤ Out ∧
      (Px + (Px + ((d' + 2) * 15000 + 30000) + 8 * (d' + 1)) + 8 * (d' + 1)) + 1 + 2 ≤ Out := by
    intro Z _ _
    clear hm1 hOut hd
    exact ⟨by omega, by omega⟩
  exact hGen (30000 * (Wx + 4)) hm1 hOut

/-- Propositional unfolding of `compileEqCircuit m env x (s0Term (halfTerm x))` into `addBvEqFlex`
without forcing kernel `whnf` in `Type`-valued proof constructors. -/
theorem compileEqCircuit_par_eq {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (x : PV1Term false ctx)
    (hu : ∀ j, (compileTerm QCircuit.empty m env x).wires j <
      (addConstFalse (addConstFalse
        (compileTerm (compileTerm QCircuit.empty m env x).circuit m env x).circuit).circuit).circuit.size)
    (hs0 : ∀ j, (Fin.cases
      (addConstFalse (addConstFalse
        (compileTerm (compileTerm QCircuit.empty m env x).circuit m env x).circuit).circuit).wire
      (shiftRightWires 1
        (compileTerm (compileTerm QCircuit.empty m env x).circuit m env x).wires
        (addConstFalse
          (compileTerm (compileTerm QCircuit.empty m env x).circuit m env x).circuit).wire) :
      Fin (termWidth m x + 1) → Nat) j <
      (addConstFalse (addConstFalse
        (compileTerm (compileTerm QCircuit.empty m env x).circuit m env x).circuit).circuit).circuit.size) :
    compileEqCircuit m env x (s0Term (halfTerm x)) =
      ((addBvEqFlex _ _ _ hu hs0).circuit, (addBvEqFlex _ _ _ hu hs0).wire) := by
  simp only [compileEqCircuit, s0Term, halfTerm, compileTerm, compileTermFam, compileFunc,
    compileFuncCore, Fin.cases_zero]
  rfl

/-- Extract the LSB literal (`x[0]` when `par = true`, `¬x[0]` when `par = false`) of any
compilation `compileTerm cX m env x` inside `cTotR` from the unpacked parity circuit
`compileEqCircuit m env x (s0Term (halfTerm x))` when `termWidth m x = d' + 1`. -/
def g0StarB_extract_par_lsb (par : Bool) {ctx d' : Nat} {cX cTotR : QCircuit} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (M : Nat) (hM : maxBitBound m ≤ M) (x : PV1Term false ctx)
    (hWx : termWidth m x = d' + 1) (h0x : 0 < termWidth m x)
    (eXR : (compileTerm cX m env x).circuit.Extends cTotR)
    {bP bR : Nat} {Γ Δ : List QForm}
    (hDefP : ∀ φ ∈ circuitDefList (compileEqCircuit m env x (s0Term (halfTerm x))).1 bP, φ ∈ Γ)
    (hDefR : ∀ φ ∈ circuitDefList cTotR bR, φ ∈ Γ)
    (hLitP : (if par then .neg (.fvar (bP + (compileEqCircuit m env x (s0Term (halfTerm x))).2))
      else .fvar (bP + (compileEqCircuit m env x (s0Term (halfTerm x))).2)) ∈ Γ) :
    GStarBounded 0 Γ
      ((if par then .fvar (bR + (compileTerm cX m env x).wires ⟨0, h0x⟩)
        else .neg (.fvar (bR + (compileTerm cX m env x).wires ⟨0, h0x⟩))) :: Δ)
      (polyCost ((extractParPoly x).eval M) Γ Δ) := by
  let rXP := compileTerm QCircuit.empty m env x
  let rX2 := compileTerm rXP.circuit m env x
  let rHZ := addConstFalse rX2.circuit
  let rS0Z := addConstFalse rHZ.circuit
  let hs1 := rXP.circuit.size_le_of_extends rX2.ext
  let hs2 := rX2.circuit.size_le_of_extends (rX2.circuit.extends_of_logicExtends rHZ.ext)
  let hs3 := rHZ.circuit.size_le_of_extends (rHZ.circuit.extends_of_logicExtends rS0Z.ext)
  let s0W : Fin (termWidth m x + 1) → Nat := Fin.cases rS0Z.wire (shiftRightWires 1 rX2.wires rHZ.wire)
  let hu : ∀ j, rXP.wires j < rS0Z.circuit.size :=
    fun j => Nat.lt_of_lt_of_le (rXP.lt j) (Nat.le_trans hs1 (Nat.le_trans hs2 hs3))
  let hs0 : ∀ j, s0W j < rS0Z.circuit.size := by
    intro j
    cases j using Fin.cases with
    | zero => exact rS0Z.lt
    | succ i =>
        exact Nat.lt_of_lt_of_le
          (shiftRightWires_lt 1 (fun r => Nat.lt_of_lt_of_le (rX2.lt r) hs2) rHZ.lt i) hs3
  let rEqP := addBvEqFlex rS0Z.circuit rXP.wires s0W hu hs0
  have hPEq := compileEqCircuit_par_eq m env x hu hs0
  have hPCirc : (compileEqCircuit m env x (s0Term (halfTerm x))).1 = rEqP.circuit :=
    congrArg Prod.fst hPEq
  have hOutEq : (compileEqCircuit m env x (s0Term (halfTerm x))).2 = rEqP.wire :=
    congrArg Prod.snd hPEq
  have eEqP : rEqP.circuit.Extends (compileEqCircuit m env x (s0Term (halfTerm x))).1 :=
    hPCirc ▸ rEqP.circuit.extends_refl
  have eS0Z : rS0Z.circuit.Extends (compileEqCircuit m env x (s0Term (halfTerm x))).1 :=
    rS0Z.circuit.extends_trans (rS0Z.circuit.extends_of_logicExtends rEqP.ext) eEqP
  have eHZ : rHZ.circuit.Extends (compileEqCircuit m env x (s0Term (halfTerm x))).1 :=
    rHZ.circuit.extends_trans (rHZ.circuit.extends_of_logicExtends rS0Z.ext) eS0Z
  have eX2 : rX2.circuit.Extends (compileEqCircuit m env x (s0Term (halfTerm x))).1 :=
    rX2.circuit.extends_trans (rX2.circuit.extends_of_logicExtends rHZ.ext) eHZ
  have eXP : rXP.circuit.Extends (compileEqCircuit m env x (s0Term (halfTerm x))).1 :=
    rXP.circuit.extends_trans rX2.ext eX2
  let rXR := compileTerm cX m env x
  have mS0Z : qIff (.fvar (bP + rS0Z.wire)) .bot ∈ Γ := mem_addConstFalse eS0Z hDefP
  have mHZ : qIff (.fvar (bP + rHZ.wire)) .bot ∈ Γ := mem_addConstFalse eHZ hDefP
  have hWxLe : d' + 1 ≤ (termBitPoly x).eval M :=
    hWx ▸ Nat.le_trans (termWidth_le_poly m x) ((termBitPoly x).eval_mono hM)
  have hAr := extract_par_lsb_arith d' ((termCongrPoly x).eval M) ((termBitPoly x).eval M)
    ((extractParPoly x).eval M) hWxLe (extractParPoly_eval_ge x M)
  cases par with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hLitP ⊢
      rw [hOutEq] at hLitP
      let w0 := bR + rXR.wires ⟨0, h0x⟩
      let goal := QForm.neg (.fvar w0)
      let qBot := qIff (.fvar w0) .bot
      let ΓE := bvEqList (circuitBitVec bP rXP.wires) (circuitBitVec bR rXR.wires) ++ Γ
      let dEv := g0StarB_even_lsb_bot rXR.wires hWx hWx eEqP
        (Γ := ΓE) (Δ := goal :: Δ)
        (fun φ hφ => List.mem_append_right _ (hDefP φ hφ))
        (List.mem_append_right _ mS0Z)
        (List.mem_append_right _ hLitP)
        (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
      let dNeg := g0StarBRuleR (k := 1) ![.fvar w0] (fun r => by fin_cases r; rfl)
        [BoolForm.iff (.var 0) .bot] (.neg (.var 0)) (qBot :: ΓE) Δ (by decide)
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
        1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
      let dBody := (((g0StarBCut qBot 7 rfl (Nat.le_refl 7) dEv dNeg).dropRPoly
        (R := goal) (Rsz := 2) (Nat.le_refl 2)).mono
        (polyCost_mono_consR _ ΓE Δ goal)).mono (Nat.le_add_left _ 0)
      let dAll := ((g0StarB_seq_bvEq
        (bitVecAtom_circuitBitVec bP rXP.wires) (bitVecAtom_circuitBitVec bR rXR.wires)
        (fun B dB => g0StarB_compileTerm_sameEnv_congr x env hA M hM eXP eXR B hDefP hDefR dB)
        dBody).mono (by rw [Nat.zero_add])).dropRPoly
        (R := goal) (Rsz := 2) (Nat.le_refl 2)
      exact dAll.mono (polyCost_mono (by
        have hm : (termWidth m x).max (termWidth m x) = d' + 1 := by
          rw [hWx]; exact Nat.max_self (d' + 1)
        rw [hm]; exact hAr.1) Γ Δ)
  | true =>
      simp only [↓reduceIte] at hLitP ⊢
      rw [hOutEq] at hLitP
      let w0 := bR + rXR.wires ⟨0, h0x⟩
      let goal := QForm.fvar w0
      let E1 := bvEqList (circuitBitVec bP rXP.wires) (circuitBitVec bR rXR.wires)
      let E2 := bvEqList (circuitBitVec bP rXP.wires) (circuitBitVec bP rX2.wires)
      let dOdd := ((g0StarB_odd_lsb_true rXR.wires hWx hWx eEqP
        (Γ := E2 ++ (E1 ++ Γ)) (Δ := Δ)
        (fun φ hφ => List.mem_append_right _ (List.mem_append_right _ (hDefP φ hφ)))
        (List.mem_append_right _ (List.mem_append_right _ mS0Z))
        (List.mem_append_right _ (List.mem_append_right _ mHZ))
        (List.mem_append_right _ (List.mem_append_right _ hLitP))
        (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
        (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))).mono
        (polyCost_mono_consR _ (E2 ++ (E1 ++ Γ)) Δ goal)).mono (Nat.le_add_left _ 0)
      let dStep2 := g0StarB_seq_bvEq
        (bitVecAtom_circuitBitVec bP rXP.wires) (bitVecAtom_circuitBitVec bP rX2.wires)
        (fun B dB => g0StarB_compileTerm_sameEnv_congr x env hA M hM eXP eX2 B
          (fun φ hφ => List.mem_append_right _ (hDefP φ hφ))
          (fun φ hφ => List.mem_append_right _ (hDefP φ hφ)) dB)
        dOdd
      let dStep1 := ((g0StarB_seq_bvEq
        (bitVecAtom_circuitBitVec bP rXP.wires) (bitVecAtom_circuitBitVec bR rXR.wires)
        (fun B dB => g0StarB_compileTerm_sameEnv_congr x env hA M hM eXP eXR B hDefP hDefR dB)
        dStep2).mono (by rw [Nat.zero_add])).dropRPoly
        (R := goal) (Rsz := 1) (Nat.le_refl 1)
      exact dStep1.mono (polyCost_mono (by
        have hm : (termWidth m x).max (termWidth m x) = d' + 1 := by
          rw [hWx]; exact Nat.max_self (d' + 1)
        rw [hm]; exact hAr.2) Γ Δ)

/-- Parity premise formula `x = s0(half(x))` (`par = false`) or `¬(x = s0(half(x)))` (`par = true`). -/
def parForm {ctx : Nat} (par : Bool) (x : PV1Term false ctx) : BussForm ctx :=
  if par then .neg (.eq x (s0Term (halfTerm x))) else .eq x (s0Term (halfTerm x))

/-- Polynomial `polyCost` envelope for `g1StarB_proveImpConjNegEqParEqR`. -/
def impConjParEqPoly {ctx : Nat} (pBody : PolyBound) (x r₁ r₂ : PV1Term false ctx) : PolyBound :=
  let pInner := proveEqPoly (pBody.add (PolyBound.const 25000)) r₁ r₂
  let pUnP := (unpackAtomPoly pInner x (s0Term (halfTerm x))).add (PolyBound.const 40)
  let pUnZ := unpackAtomPoly pUnP x zeroTerm
  let aZ := atomDualPoly x zeroTerm
  let aP := atomDualPoly x (s0Term (halfTerm x))
  let aR := atomDualPoly r₁ r₂
  ((pUnZ.add ((PolyBound.const 2).mul (aZ.add aP))).add ((PolyBound.const 2).mul aR)).add
    (PolyBound.const 60)

/-- Pure `Nat` budget collapse helper for `g1StarB_proveImpConjNegEqParEqR` (zero circuits in scope). -/
theorem impConjParEqPoly_arith (M ASz1 ASz2 BSz : Nat) (pUnZ aZ aP aR : PolyBound)
    (h1 : ASz1 ≤ aZ.eval M + 1) (h2 : ASz2 ≤ aP.eval M + 1) (hB : BSz ≤ aR.eval M)
    {Γ Δ : List QForm} :
    polyCost ((pUnZ.eval M + ASz1 + ASz2 + 10) + (ASz1 + ASz2 + 1) + 2 * BSz + 12) Γ Δ ≤
      polyCost
        ((((pUnZ.add ((PolyBound.const 2).mul (aZ.add aP))).add
          ((PolyBound.const 2).mul aR)).add (PolyBound.const 60)).eval M) Γ Δ := by
  apply polyCost_mono
  have hz := PolyBound.le_eval_add aZ aP M
  have ha1 := PolyBound.le_eval_add pUnZ ((PolyBound.const 2).mul (aZ.add aP)) M
  have ha2 := PolyBound.le_eval_add (pUnZ.add ((PolyBound.const 2).mul (aZ.add aP)))
    ((PolyBound.const 2).mul aR) M
  have ha3 := PolyBound.le_eval_add
    ((pUnZ.add ((PolyBound.const 2).mul (aZ.add aP))).add ((PolyBound.const 2).mul aR))
    (PolyBound.const 60) M
  simp only [PolyBound.eval_mul, PolyBound.eval_const] at ha1 ha2 ha3 ⊢
  omega

/-- High-level `G_1^*` combinator for `(¬(x = 0) ∧ parForm par x) → (r₁ = r₂)` that automatically
discharges `termWidth m x = 0` via `g0StarB_exFalso_notBvEq_width0` and exposes `d' + 1` in `hBv`. -/
def g1StarB_proveImpConjNegEqParEqR (par : Bool) {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (x r₁ r₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBv : ∀ (d' : Nat) (_hWx : termWidth m x = d' + 1) (bZ bP bR : Nat)
      {Γ' Δ' : List QForm} (B' : Nat),
      .neg (.fvar (bZ + (compileEqCircuit m env x zeroTerm).2)) ∈ Γ' →
      (if par then .neg (.fvar (bP + (compileEqCircuit m env x (s0Term (halfTerm x))).2))
        else .fvar (bP + (compileEqCircuit m env x (s0Term (halfTerm x))).2)) ∈ Γ' →
      (∀ φ ∈ circuitDefList (compileEqCircuit m env x zeroTerm).1 bZ, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileEqCircuit m env x (s0Term (halfTerm x))).1 bP, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileEqCircuit m env r₁ r₂).1 bR, φ ∈ Γ') →
      GStarBounded 0
        (bvEqList (circuitBitVec bR (compileTerm QCircuit.empty m env r₁).wires)
          (circuitBitVec bR
            (compileTerm (compileTerm QCircuit.empty m env r₁).circuit m env r₂).wires) ++ Γ')
        Δ' B' →
      GStarBounded 0 Γ' Δ' (B' + polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.impl (.conj (.neg (.eq x zeroTerm)) (parForm par x)) (.eq r₁ r₂)) :: Δ)
      (polyCost ((impConjParEqPoly pBody x r₁ r₂).eval M) Γ Δ) := by
  let A₁ := translateBussFormPol false m env (.neg (.eq x zeroTerm))
  let A₂ := translateBussFormPol false m env (parForm par x)
  let GoalEq := translateBussFormPol true m env (.eq r₁ r₂)
  let cZ := (compileEqCircuit m env x zeroTerm).1
  let outZ := (compileEqCircuit m env x zeroTerm).2
  let cP := (compileEqCircuit m env x (s0Term (halfTerm x))).1
  let outP := (compileEqCircuit m env x (s0Term (halfTerm x))).2
  let bZ := freshBase cZ (A₂ :: Γ) (GoalEq :: Δ)
  let litZ := QForm.neg (.fvar (bZ + outZ))
  let EZ := litZ :: circuitDefList cZ bZ
  let ΓZ := EZ ++ Γ
  let bP := freshBase cP ΓZ (GoalEq :: Δ)
  let litP := if par then QForm.neg (.fvar (bP + outP)) else QForm.fvar (bP + outP)
  let ΓZP := litP :: (circuitDefList cP bP ++ ΓZ)
  let pBodyPad := pBody.add (PolyBound.const 25000)
  let pInner := proveEqPoly pBodyPad r₁ r₂
  let dEq : GStarBounded 1 ΓZP (GoalEq :: Δ)
      (polyCost (pInner.eval M) ΓZP (GoalEq :: Δ)) :=
    (g1StarB_proveEqR env hA hM r₁ r₂ pBodyPad ΓZP Δ
      (fun bR {Γ' Δ'} B' hSubZP hDefR dB => by
        have hLitPMem : litP ∈ Γ' := hSubZP _ List.mem_cons_self
        have hDefP : ∀ φ ∈ circuitDefList cP bP, φ ∈ Γ' :=
          fun φ hφ => hSubZP φ (List.mem_cons_of_mem _ (List.mem_append_left _ hφ))
        have hLitZMem : litZ ∈ Γ' :=
          hSubZP _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
        have hDefZ : ∀ φ ∈ circuitDefList cZ bZ, φ ∈ Γ' :=
          fun φ hφ => hSubZP φ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hφ))))
        cases hWx : termWidth m x with
        | zero =>
            let rXZ := compileTerm QCircuit.empty m env x
            let rZZ := compileTerm rXZ.circuit m env zeroTerm
            let hsZ := rXZ.circuit.size_le_of_extends rZZ.ext
            have eEqZ : (addBvEqFlex rZZ.circuit rXZ.wires rZZ.wires
                (fun j => Nat.lt_of_lt_of_le (rXZ.lt j) hsZ) rZZ.lt).circuit.Extends cZ :=
              cZ.extends_refl
            let dEx := g0StarB_exFalso_notBvEq_width0 hWx eEqZ hDefZ hLitZMem (Δ := Δ')
            exact dEx.mono (Nat.le_trans
              (polyCost_mono (by
                have ha := PolyBound.le_eval_add pBody (PolyBound.const 25000) M
                dsimp only [pBodyPad]
                simp only [PolyBound.eval_const] at ha
                omega) Γ' Δ')
              (Nat.le_add_left _ B'))
        | succ d' =>
            let dMain := hBv d' hWx bZ bP bR B' hLitZMem hLitPMem hDefZ hDefP hDefR dB
            exact dMain.mono (Nat.add_le_add_left (polyCost_mono (by
              have ha := PolyBound.le_eval_add pBody (PolyBound.const 25000) M
              dsimp only [pBodyPad]
              simp only [PolyBound.eval_const] at ha
              omega) Γ' Δ') B'))).mono
      (polyCost_mono_consR _ ΓZP Δ GoalEq)
  let dUnP : GStarBounded 1 (A₂ :: ΓZ) (GoalEq :: Δ)
      (polyCost ((unpackAtomPoly pInner x (s0Term (halfTerm x))).eval M) (A₂ :: ΓZ) (GoalEq :: Δ)) := by
    cases par with
    | false =>
        exact g1StarB_unpackEqFalseL env hA hM x (s0Term (halfTerm x)) pInner ΓZ (GoalEq :: Δ) dEq
    | true =>
        exact g1StarB_unpackNegEqFalseL env hA hM x (s0Term (halfTerm x)) pInner ΓZ (GoalEq :: Δ) dEq
  let pUnP := (unpackAtomPoly pInner x (s0Term (halfTerm x))).add (PolyBound.const 40)
  let dPulled : GStarBounded 1 (EZ ++ (A₂ :: Γ)) (GoalEq :: Δ)
      (polyCost (pUnP.eval M) (EZ ++ (A₂ :: Γ)) (GoalEq :: Δ)) :=
    (dUnP.pullMidLPoly EZ A₂).mono (polyCost_mono (by
      have ha := PolyBound.le_eval_add (unpackAtomPoly pInner x (s0Term (halfTerm x)))
        (PolyBound.const 40) M
      dsimp only [pUnP]
      simp only [PolyBound.eval_const] at ha
      omega) (EZ ++ (A₂ :: Γ)) (GoalEq :: Δ))
  let dUnZ := g1StarB_unpackNegEqFalseL env hA hM x zeroTerm pUnP (A₂ :: Γ) (GoalEq :: Δ) dPulled
  have hSz1 : qSize A₁ ≤ (atomDualPoly x zeroTerm).eval M + 1 :=
    Nat.add_le_add_right (qSize_atomPol_le_dualPoly hA hM true x zeroTerm).1 1
  have hSz2 : qSize A₂ ≤ (atomDualPoly x (s0Term (halfTerm x))).eval M + 1 := by
    dsimp only [A₂, parForm]
    cases par with
    | false =>
        exact Nat.le_trans (qSize_atomPol_le_dualPoly hA hM false x (s0Term (halfTerm x))).1
          (Nat.le_succ _)
    | true =>
        exact Nat.add_le_add_right
          (qSize_atomPol_le_dualPoly hA hM true x (s0Term (halfTerm x))).1 1
  have hSzR : qSize GoalEq ≤ (atomDualPoly r₁ r₂).eval M :=
    (qSize_atomPol_le_dualPoly hA hM true r₁ r₂).1
  let dAnd := gStarB_andL_poly A₁ A₂
    ((atomDualPoly x zeroTerm).eval M + 1) ((atomDualPoly x (s0Term (halfTerm x))).eval M + 1)
    hSz1 hSz2 dUnZ
  have hSzAnd : qSize (.and A₁ A₂) ≤
      (atomDualPoly x zeroTerm).eval M + 1 + ((atomDualPoly x (s0Term (halfTerm x))).eval M + 1) + 1 := by
    simp only [qSize]; omega
  exact (gStarB_impR_polyR (.and A₁ A₂) GoalEq _ ((atomDualPoly r₁ r₂).eval M)
    hSzAnd hSzR dAnd).mono
    (impConjParEqPoly_arith M _ _ _
      (unpackAtomPoly pUnP x zeroTerm)
      (atomDualPoly x zeroTerm) (atomDualPoly x (s0Term (halfTerm x))) (atomDualPoly r₁ r₂)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))

/-- Polynomial `polyCost` overhead for `g0StarB_addBvMin_eq_minTerm`. -/
def minTermBridgePoly {ctx : Nat} (uTerm vTerm : PV1Term false ctx) (wCap : PolyBound) :
    PolyBound :=
  let wSum := (((wCap.add ((PolyBound.const 3).mul (termBitPoly uTerm))).add
    ((PolyBound.const 3).mul (termBitPoly vTerm))).add (PolyBound.const 6))
  (((termCongrPoly uTerm).add (termCongrPoly vTerm)).add
    ((PolyBound.const 200000).mul (wSum.mul wSum))).add (PolyBound.const 100000)

/-- Lower bounds on `minTermBridgePoly` (zero circuits in scope). -/
theorem minTermBridgePoly_eval_ge {ctx : Nat} {m : Fin ctx → Nat}
    (uTerm vTerm : PV1Term false ctx) (wCap : PolyBound) {M W W₁ W₂ : Nat}
    (hM : maxBitBound m ≤ M) (hWCap : W + W₁ + W₂ ≤ wCap.eval M) :
    let wSum := (((wCap.add ((PolyBound.const 3).mul (termBitPoly uTerm))).add
      ((PolyBound.const 3).mul (termBitPoly vTerm))).add (PolyBound.const 6))
    W + W₁ + W₂ + termWidth m uTerm + termWidth m vTerm +
        termWidth m uTerm + termWidth m vTerm + 4 ≤ wSum.eval M ∧
      (termCongrPoly uTerm).eval M + (termCongrPoly vTerm).eval M +
        200000 * (wSum.eval M * wSum.eval M) + 100000 ≤
        (minTermBridgePoly uTerm vTerm wCap).eval M := by
  have hWu : termWidth m uTerm ≤ (termBitPoly uTerm).eval M :=
    Nat.le_trans (termWidth_le_poly m uTerm) ((termBitPoly uTerm).eval_mono hM)
  have hWv : termWidth m vTerm ≤ (termBitPoly vTerm).eval M :=
    Nat.le_trans (termWidth_le_poly m vTerm) ((termBitPoly vTerm).eval_mono hM)
  let wSum := (((wCap.add ((PolyBound.const 3).mul (termBitPoly uTerm))).add
    ((PolyBound.const 3).mul (termBitPoly vTerm))).add (PolyBound.const 6))
  have hs1 := PolyBound.le_eval_add wCap ((PolyBound.const 3).mul (termBitPoly uTerm)) M
  have hs2 := PolyBound.le_eval_add (wCap.add ((PolyBound.const 3).mul (termBitPoly uTerm)))
    ((PolyBound.const 3).mul (termBitPoly vTerm)) M
  have hs3 := PolyBound.le_eval_add
    ((wCap.add ((PolyBound.const 3).mul (termBitPoly uTerm))).add
      ((PolyBound.const 3).mul (termBitPoly vTerm))) (PolyBound.const 6) M
  have ha1 := PolyBound.le_eval_add (termCongrPoly uTerm) (termCongrPoly vTerm) M
  have ha2 := PolyBound.le_eval_add ((termCongrPoly uTerm).add (termCongrPoly vTerm))
    ((PolyBound.const 200000).mul (wSum.mul wSum)) M
  have ha3 := PolyBound.le_eval_add
    (((termCongrPoly uTerm).add (termCongrPoly vTerm)).add
      ((PolyBound.const 200000).mul (wSum.mul wSum))) (PolyBound.const 100000) M
  simp only [minTermBridgePoly]
  dsimp only [wSum] at ha2 ha3
  simp only [PolyBound.eval_mul, PolyBound.eval_const] at hs1 hs2 hs3 ha2 ha3
  have hm200 : 200000 * (wSum.eval M * wSum.eval M) ≤ 200001 * (wSum.eval M * wSum.eval M) :=
    Nat.mul_le_mul (by omega) (Nat.le_refl _)
  exact ⟨by omega, by omega⟩

/-- Pure `Nat` budget bound for `g0StarB_addBvMin_eq_minTerm` (zero circuits in scope). -/
theorem minTermBridge_arith (Pu Pv W W₁ W₂ Wu Wv Cu Cv WSum Out WOut S : Nat)
    (hWO : WOut = Nat.max W (Nat.max Wu Wv))
    (hSEq : S = W + W₁ + W₂ + Wu + Wv + Wu + Wv + 2)
    (hSLe : W + W₁ + W₂ + Wu + Wv + Wu + Wv + 4 ≤ WSum)
    (hOut : Cu + Cv + 200000 * (WSum * WSum) + 100000 ≤ Out) :
    Pu + (Pv + (((8 * Nat.max W₁ Wu + 32) + Cu +
        Nat.max W₁ Wu * 4320 + 16 * Nat.max W₁ Wu + 16 * Nat.max Wu Wu + 4500) +
      (((8 * Nat.max W₂ Wv + 32) + Cv +
        Nat.max W₂ Wv * 4320 + 16 * Nat.max W₂ Wv + 16 * Nat.max Wv Wv + 4500) +
        ((32 + WOut + WOut * 7) + S * S * 150000) + 8 * Nat.max W₂ Wv) +
      8 * Nat.max W₁ Wu) + 8 * Nat.max W₂ Wv) + 8 * Nat.max W₁ Wu ≤
      Pu + Pv + Out := by
  let R := S + 2
  have hR4 : 4 ≤ R := by omega
  have h4R : 4 * R ≤ R * R := Nat.mul_le_mul_right R hR4
  have hSSLe : S * S ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
  have hRLe : R ≤ WSum := by omega
  have hRR : R * R ≤ WSum * WSum := Nat.mul_le_mul hRLe hRLe
  have hm1 : Nat.max W₁ Wu ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm2 : Nat.max W₂ Wv ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm3 : Nat.max Wu Wu = Wu := Nat.max_self Wu
  have hm4 : Nat.max Wv Wv = Wv := Nat.max_self Wv
  have hmOut : WOut ≤ S := by
    rw [hWO]
    exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  rw [hm3, hm4]
  have hMid :
      ((8 * Nat.max W₁ Wu + 32) +
        Nat.max W₁ Wu * 4320 + 16 * Nat.max W₁ Wu + 16 * Wu + 4500) +
      ((8 * Nat.max W₂ Wv + 32) +
        Nat.max W₂ Wv * 4320 + 16 * Nat.max W₂ Wv + 16 * Wv + 4500) +
      (32 + WOut + WOut * 7) + 16 * Nat.max W₂ Wv + 16 * Nat.max W₁ Wu ≤
        R * 9000 + 20000 := by
    clear hRR hRLe hSSLe h4R hR4 hOut hSLe hWO
    omega
  have hRMul : R * 9000 ≤ (R * R) * 10000 := by
    have h1 : R * 9000 ≤ (4 * R) * 9000 := Nat.mul_le_mul_right 9000 (by omega)
    have h2 : (4 * R) * 9000 ≤ (R * R) * 10000 := Nat.mul_le_mul h4R (by omega)
    exact Nat.le_trans h1 h2
  have hSq160 : (R * R) * 160000 ≤ 200000 * (WSum * WSum) := by
    rw [Nat.mul_comm (R * R)]
    exact Nat.mul_le_mul (by omega) hRR
  have hLin : ∀ (M1 RR WW : Nat),
      M1 ≤ R * 9000 + 20000 → R * 9000 ≤ RR * 10000 → S * S ≤ RR →
      RR * 160000 ≤ WW → Cu + Cv + WW + 100000 ≤ Out →
      Pu + (Pv + (Cu + (Cv + (S * S * 150000) + M1))) ≤ Pu + Pv + Out := by
    intro M1 RR WW _ _ hSS _ _
    have h15 : S * S * 150000 ≤ RR * 150000 := Nat.mul_le_mul_right 150000 hSS
    clear hMid hRMul hSq160 hm1 hm2 hmOut hRR hRLe hSSLe h4R hSEq hWO hSLe
    omega
  have hGoalEq :
      Pu + (Pv + (((8 * Nat.max W₁ Wu + 32) + Cu +
          Nat.max W₁ Wu * 4320 + 16 * Nat.max W₁ Wu + 16 * Wu + 4500) +
        (((8 * Nat.max W₂ Wv + 32) + Cv +
          Nat.max W₂ Wv * 4320 + 16 * Nat.max W₂ Wv + 16 * Wv + 4500) +
          ((32 + WOut + WOut * 7) + S * S * 150000) + 8 * Nat.max W₂ Wv) +
        8 * Nat.max W₁ Wu) + 8 * Nat.max W₂ Wv) + 8 * Nat.max W₁ Wu =
      Pu + (Pv + (Cu + (Cv + (S * S * 150000) +
        (((8 * Nat.max W₁ Wu + 32) +
            Nat.max W₁ Wu * 4320 + 16 * Nat.max W₁ Wu + 16 * Wu + 4500) +
          ((8 * Nat.max W₂ Wv + 32) +
            Nat.max W₂ Wv * 4320 + 16 * Nat.max W₂ Wv + 16 * Wv + 4500) +
          (32 + WOut + WOut * 7) + 16 * Nat.max W₂ Wv + 16 * Nat.max W₁ Wu)))) := by
    clear hMid hRMul hSq160 hm1 hm2 hmOut hRR hRLe hSSLe h4R hOut hSLe hSEq hWO
    omega
  rw [hGoalEq]
  exact hLin _ (R * R) (200000 * (WSum * WSum)) hMid hRMul hSSLe hSq160 hOut

/-- Generic `G_0^*` bridge proving bitwise equality between `addBvMin cL W uL vL` (`W₂ ≤ W`) and
`compileTerm cStartR m env (minTerm uTerm vTerm)` while invoking `hU` and `hV` only once each. -/
def g0StarB_addBvMin_eq_minTerm {ctx W W₁ W₂ : Nat} {cL cStartR cTot : QCircuit}
    {m : Fin ctx → Nat} (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (M : Nat) (hM : maxBitBound m ≤ M)
    {uL : Fin W₁ → Nat} {vL : Fin W₂ → Nat} {huL : ∀ j, uL j < cL.size} {hvL : ∀ j, vL j < cL.size}
    (uTerm vTerm : PV1Term false ctx) (wCap : PolyBound)
    (hW₂ : W₂ ≤ W) (hWCap : W + W₁ + W₂ ≤ wCap.eval M)
    (eMinL : (addBvMin cL W uL vL huL hvL).circuit.Extends cTot)
    (eMinR : (compileTerm cStartR m env (minTerm uTerm vTerm)).circuit.Extends cTot)
    (Pu Pv : Nat) {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hU : ∀ (cU : QCircuit), (compileTerm cU m env uTerm).circuit.Extends cTot →
      ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0
        (bvEqList (circuitBitVec b uL) (circuitBitVec b (compileTerm cU m env uTerm).wires) ++ Γ')
        Δ B' →
      GStarBounded 0 Γ' Δ (B' + polyCost Pu Γ' Δ))
    (hV : ∀ (cV : QCircuit), (compileTerm cV m env vTerm).circuit.Extends cTot →
      ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0
        (bvEqList (circuitBitVec b vL) (circuitBitVec b (compileTerm cV m env vTerm).wires) ++ Γ')
        Δ B' →
      GStarBounded 0 Γ' Δ (B' + polyCost Pv Γ' Δ))
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b (addBvMin cL W uL vL huL hvL).wires)
        (circuitBitVec b (compileTerm cStartR m env (minTerm uTerm vTerm)).wires) ++ Γ)
      Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost (Pu + Pv + (minTermBridgePoly uTerm vTerm wCap).eval M) Γ Δ) := by
  let stepCond := fun (j : Fin 3) (c' : QCircuit) =>
    compileTerm c' m env (vec3 (.app .leB (vec2 uTerm vTerm)) uTerm vTerm j)
  let rArgsCond := compileTermFam cStartR stepCond
  have eArgsCond : rArgsCond.circuit.Extends cTot :=
    compileFunc_cond_extends rArgsCond.wires rArgsCond.lt eMinR
  have hProj0 := compileTermFam_proj_spec cStartR stepCond 0
  have hProj1 := compileTermFam_proj_spec cStartR stepCond 1
  have hProj2 := compileTermFam_proj_spec cStartR stepCond 2
  let c0 := compileTermFam_start cStartR stepCond 0
  let stepLe := fun (j : Fin 2) (c' : QCircuit) => compileTerm c' m env (vec2 uTerm vTerm j)
  let rArgsLe := compileTermFam c0 stepLe
  let rLe0 := addBvLeFlex rArgsLe.circuit (rArgsLe.wires 0) (rArgsLe.wires 1)
    (rArgsLe.lt 0) (rArgsLe.lt 1)
  have eLe0 : rLe0.circuit.Extends cTot := rLe0.circuit.extends_trans hProj0.1 eArgsCond
  have eArgsLe : rArgsLe.circuit.Extends cTot :=
    rArgsLe.circuit.extends_trans (rArgsLe.circuit.extends_of_logicExtends rLe0.ext) eLe0
  have hLe0 := compileTermFam_proj_spec c0 stepLe 0
  have hLe1 := compileTermFam_proj_spec c0 stepLe 1
  let cU0 := compileTermFam_start c0 stepLe 0
  let cV0 := compileTermFam_start c0 stepLe 1
  let cU1 := compileTermFam_start cStartR stepCond 1
  let cV1 := compileTermFam_start cStartR stepCond 2
  let rU0 := compileTerm cU0 m env uTerm
  let rV0 := compileTerm cV0 m env vTerm
  let rU1 := compileTerm cU1 m env uTerm
  let rV1 := compileTerm cV1 m env vTerm
  have eU0 : rU0.circuit.Extends cTot := rU0.circuit.extends_trans hLe0.1 eArgsLe
  have eV0 : rV0.circuit.Extends cTot := rV0.circuit.extends_trans hLe1.1 eArgsLe
  have eU1 : rU1.circuit.Extends cTot := rU1.circuit.extends_trans hProj1.1 eArgsCond
  have eV1 : rV1.circuit.Extends cTot := rV1.circuit.extends_trans hProj2.1 eArgsCond
  have hWire0 : rArgsCond.wires 0 ⟨0, Nat.zero_lt_one⟩ = rLe0.wire :=
    congrFun hProj0.2 ⟨0, Nat.zero_lt_one⟩
  have hU0Eq : rArgsLe.wires 0 = rU0.wires := hLe0.2
  have hV0Eq : rArgsLe.wires 1 = rV0.wires := hLe1.2
  have hU1Eq : rArgsCond.wires 1 = rU1.wires := hProj1.2
  have hV1Eq : rArgsCond.wires 2 = rV1.wires := hProj2.2
  let EU1 := bvEqList (circuitBitVec b uL) (circuitBitVec b (rArgsCond.wires 1))
  let EV1 := bvEqList (circuitBitVec b vL) (circuitBitVec b (rArgsCond.wires 2))
  let EU0 := bvEqList (circuitBitVec b uL) (circuitBitVec b (rArgsLe.wires 0))
  let EV0 := bvEqList (circuitBitVec b vL) (circuitBitVec b (rArgsLe.wires 1))
  let Γ1 := EU1 ++ Γ
  let Γ2 := EV1 ++ Γ1
  let Γ3 := EU0 ++ Γ2
  let Γ4 := EV0 ++ Γ3
  have subΓ4 : ∀ a ∈ Γ, a ∈ Γ4 := fun _ h =>
    List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ h)))
  let WOut := Nat.max W (Nat.max (termWidth m uTerm) (termWidth m vTerm))
  let dLeaf := dCont.weakenSubLPolyBase (Γ₂ := Γ4) (K := WOut) (Q := WOut * 7)
    subΓ4
    (by simp only [Γ4, Γ3, Γ2, Γ1, List.length_append]; omega)
    (by simp only [Γ4, Γ3, Γ2, Γ1, qListSize_append]; omega)
    (Nat.le_of_eq (accumList_length _ _))
    (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq
      (qSize_bvBitEq (bitVecAtom_circuitBitVec b _) (bitVecAtom_circuitBitVec b _) k)))
  let dMin := g0StarB_addBvMin_eq_condLeB_wires rArgsCond.wires rArgsCond.lt
    hW₂ rfl hWire0 eMinL eLe0 eMinR (Γ := Γ4) (Δ := Δ) _
    (fun φ hφ => subΓ4 φ (hDef φ hφ))
    (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
    (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
    (fun k hk => List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))))
    (fun k hk => List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (mem_accumList_of_lt _ hk))))
    dLeaf
  let dMin' := dMin.mono ((Nat.add_assoc BCont _ _).le.trans
    (Nat.add_le_add_left (polyCost_add_self Γ4 Δ) BCont))
  let d4 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b vL)
    (bitVecAtom_circuitBitVec b (rArgsLe.wires 1))
    (fun B dB => g0StarB_chain_bvEq
      (bitVecAtom_circuitBitVec b vL)
      (bitVecAtom_circuitBitVec b rV1.wires)
      (bitVecAtom_circuitBitVec b rV0.wires)
      (fun {Γ'} B1 hSub1 dB1 =>
        (g0StarB_bvEq_from_mem (bitVecAtom_circuitBitVec b vL)
          (bitVecAtom_circuitBitVec b rV1.wires) (Γ := Γ') (Δ := Δ) B1
          (fun k hk => by
            have hm : bvBitEq (circuitBitVec b vL) (circuitBitVec b (rArgsCond.wires 2)) k ∈
                EU0 ++ (EV1 ++ Γ1) :=
              List.mem_append_right EU0
                (List.mem_append_left Γ1
                  (mem_accumList_of_lt
                    (bvBitEq (circuitBitVec b vL) (circuitBitVec b (rArgsCond.wires 2))) hk))
            rw [hV1Eq] at hm
            exact hSub1 _ hm) dB1))
      (fun {Γ'} B2 hSub2 dB2 =>
        g0StarB_compileTerm_sameEnv_congr vTerm env hA M hM eV1 eV0 B2
          (fun φ hφ => hSub2 φ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (hDef φ hφ)))))
          (fun φ hφ => hSub2 φ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (hDef φ hφ))))) dB2)
      (dB.castL (by rw [hV0Eq]; rfl)))
    dMin'
  let d3 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b uL)
    (bitVecAtom_circuitBitVec b (rArgsLe.wires 0))
    (fun B dB => g0StarB_chain_bvEq
      (bitVecAtom_circuitBitVec b uL)
      (bitVecAtom_circuitBitVec b rU1.wires)
      (bitVecAtom_circuitBitVec b rU0.wires)
      (fun {Γ'} B1 hSub1 dB1 =>
        (g0StarB_bvEq_from_mem (bitVecAtom_circuitBitVec b uL)
          (bitVecAtom_circuitBitVec b rU1.wires) (Γ := Γ') (Δ := Δ) B1
          (fun k hk => by
            have hm : bvBitEq (circuitBitVec b uL) (circuitBitVec b (rArgsCond.wires 1)) k ∈
                EV1 ++ (EU1 ++ Γ) :=
              List.mem_append_right EV1
                (List.mem_append_left Γ
                  (mem_accumList_of_lt
                    (bvBitEq (circuitBitVec b uL) (circuitBitVec b (rArgsCond.wires 1))) hk))
            rw [hU1Eq] at hm
            exact hSub1 _ hm) dB1))
      (fun {Γ'} B2 hSub2 dB2 =>
        g0StarB_compileTerm_sameEnv_congr uTerm env hA M hM eU1 eU0 B2
          (fun φ hφ => hSub2 φ (List.mem_append_right _ (List.mem_append_right _ (hDef φ hφ))))
          (fun φ hφ => hSub2 φ (List.mem_append_right _ (List.mem_append_right _ (hDef φ hφ)))) dB2)
      (dB.castL (by rw [hU0Eq]; rfl)))
    d4
  let d2 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b vL)
    (bitVecAtom_circuitBitVec b (rArgsCond.wires 2))
    (fun B dB => hV cV1 eV1 (Γ' := Γ1) B (fun _ h => List.mem_append_right _ h)
      (dB.castL (by rw [hV1Eq]; rfl)))
    d3
  let d1 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b uL)
    (bitVecAtom_circuitBitVec b (rArgsCond.wires 1))
    (fun B dB => hU cU1 eU1 (Γ' := Γ) B (fun _ h => h)
      (dB.castL (by rw [hU1Eq]; rfl)))
    d2
  have ⟨hSLe, hOutLe⟩ := minTermBridgePoly_eval_ge uTerm vTerm wCap hM hWCap
  exact d1.mono (Nat.add_le_add_left (polyCost_mono
    (minTermBridge_arith Pu Pv W W₁ W₂ (termWidth m uTerm) (termWidth m vTerm)
      ((termCongrPoly uTerm).eval M) ((termCongrPoly vTerm).eval M) _
      ((minTermBridgePoly uTerm vTerm wCap).eval M) WOut _ rfl rfl hSLe hOutLe) Γ Δ) BCont)


end PNP.S12ToG1Star
