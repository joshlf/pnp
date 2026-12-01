import PNP.S12ToG1StarPV1Axioms

/-!
# `PV₁` Term Congruence, Automatic `G_1^*` Circuit Bridges & Core `PV1EqAx` Axioms

This module establishes the mixed-width term congruence, simultaneous term substitution, and
automatic `G_1^*` circuit bridge layer for translating Cook's `PV₁` and Buss's `S¹₂` into
quantified Frege `G_1^*` (Krajíček and Pudlák 1990; Krajíček 1995, Ch. 9):

1. **Section 1 — Mixed-Width `compileFunc` & `compileTerm` Congruence and Term Substitution:**
   - `g0StarB_compileFunc_bvEq_congr` across all 11 pure `PV1Func` constructors.
   - `g0StarB_compileTerm_bvEq_congr` and `g0StarB_compileTerm_subst_bvEq`.
2. **Section 2 — Automatic `G_1^*` Circuit Bridges & Core `PV1EqAx` Defining Equations:**
   - Freshness-automatic `G_1^*` circuit pack/unpack combinators (`freshBase`, `proveEqPoly`,
     `unpackAtomPoly`, `impAtomEqPoly`).
   - Uniform polynomial-size `G_1^*` derivations of `zeroAx`, `projAx`, `halfS0`, `halfS1`, and
     `condZero`, plus mixed-width `notIsZero` and conditional equality bridges.
   (`condNz`, Boolean comparison equations, composition, `lrn` equations, and all 15 `BussBasicAx`
   axioms follow in `PNP.S12ToG1StarBussBasic`.)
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

/-! ## Section 1: Mixed-Width `compileFunc` & `compileTerm` Congruence and Term Substitution -/

/-- Concatenated `bvEqList` hypotheses for an `m`-tuple of mixed-width wire vectors. -/
def famEqList : ∀ {m : Nat} {ws₁ ws₂ : Fin m → Nat} (_b₁ _b₂ : Nat),
    (∀ j : Fin m, Fin (ws₁ j) → Nat) → (∀ j : Fin m, Fin (ws₂ j) → Nat) → List QForm
  | 0, _, _, _, _, _, _ => []
  | _ + 1, _, _, b₁, b₂, w₁, w₂ =>
      famEqList b₁ b₂ (fun i => w₁ i.succ) (fun i => w₂ i.succ) ++
        bvEqList (circuitBitVec b₁ (w₁ 0)) (circuitBitVec b₂ (w₂ 0))

/-- Exact length of `famEqList`. -/
theorem famEqList_length : ∀ {m : Nat} {ws₁ ws₂ : Fin m → Nat} (b₁ b₂ : Nat)
    (w₁ : ∀ j : Fin m, Fin (ws₁ j) → Nat) (w₂ : ∀ j : Fin m, Fin (ws₂ j) → Nat),
    (famEqList b₁ b₂ w₁ w₂).length = sumFinVec (fun j => Nat.max (ws₁ j) (ws₂ j))
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, b₁, b₂, w₁, w₂ => by
      simp only [famEqList, sumFinVec, List.length_append, famEqList_length, bvEqList, bvEqListN,
        accumList_length]
      exact Nat.add_comm _ _

/-- Total formula size of `famEqList` is at most `7 * sumFinVec`. -/
theorem qListSize_famEqList_le : ∀ {m : Nat} {ws₁ ws₂ : Fin m → Nat} (b₁ b₂ : Nat)
    (w₁ : ∀ j : Fin m, Fin (ws₁ j) → Nat) (w₂ : ∀ j : Fin m, Fin (ws₂ j) → Nat),
    qListSize (famEqList b₁ b₂ w₁ w₂) ≤ 7 * sumFinVec (fun j => Nat.max (ws₁ j) (ws₂ j))
  | 0, _, _, _, _, _, _ => Nat.zero_le _
  | _ + 1, ws₁, ws₂, b₁, b₂, w₁, w₂ => by
      simp only [famEqList, sumFinVec, qListSize_append]
      have hRest := qListSize_famEqList_le b₁ b₂ (fun i => w₁ i.succ) (fun i => w₂ i.succ)
      have h0 := qListSize_accumList_le
        (bvBitEq (circuitBitVec b₁ (w₁ 0)) (circuitBitVec b₂ (w₂ 0))) 7 (Nat.max (ws₁ 0) (ws₂ 0))
        (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec b₁ _)
          (bitVecAtom_circuitBitVec b₂ _) k))
      dsimp only [bvEqList, bvEqListN]
      omega

/-- Every component bit-equality `bvBitEq (w₁ j) (w₂ j) k` (`k < max`) lies in `famEqList`. -/
theorem mem_famEqList : ∀ {m : Nat} {ws₁ ws₂ : Fin m → Nat} (b₁ b₂ : Nat)
    (w₁ : ∀ j : Fin m, Fin (ws₁ j) → Nat) (w₂ : ∀ j : Fin m, Fin (ws₂ j) → Nat)
    (j : Fin m) {k : Nat}, k < Nat.max (ws₁ j) (ws₂ j) →
    bvBitEq (circuitBitVec b₁ (w₁ j)) (circuitBitVec b₂ (w₂ j)) k ∈ famEqList b₁ b₂ w₁ w₂
  | 0, _, _, _, _, _, _, j, _, _ => Fin.elim0 j
  | _ + 1, _, _, b₁, b₂, w₁, w₂, j, _, hk => by
      cases j using Fin.cases with
      | zero => exact List.mem_append_right _ (mem_accumList_of_lt _ hk)
      | succ i => exact List.mem_append_left _ (mem_famEqList b₁ b₂ _ _ i hk)

/-- Sequential mixed-width congruence for `compileCWireFam` in continuation style. -/
def g0StarB_compileCWireFam_congr :
    ∀ {m : Nat} {outWs₁ outWs₂ : Fin m → Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
      (s₁ : ∀ (j : Fin m) (c' : QCircuit), c₁.LogicExtends c' → CWireVec c' (outWs₁ j))
      (s₂ : ∀ (j : Fin m) (c' : QCircuit), c₂.LogicExtends c' → CWireVec c' (outWs₂ j))
      (_e₁ : (compileCWireFam c₁ s₁).circuit.Extends cTot₁)
      (_e₂ : (compileCWireFam c₂ s₂).circuit.Extends cTot₂)
      (stepPs : Fin m → Nat) {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat)
      (_hStep : ∀ (j : Fin m) (c₁' c₂' : QCircuit) (he₁ : c₁.LogicExtends c₁')
        (he₂ : c₂.LogicExtends c₂'),
        (s₁ j c₁' he₁).circuit.Extends cTot₁ → (s₂ j c₂' he₂).circuit.Extends cTot₂ →
        ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
          GStarBounded 0
            (bvEqList (circuitBitVec b₁ (s₁ j c₁' he₁).wires)
              (circuitBitVec b₂ (s₂ j c₂' he₂).wires) ++ Γ') Δ B' →
          GStarBounded 0 Γ' Δ (B' + polyCost (stepPs j) Γ' Δ))
      (_dCont : GStarBounded 0
        (famEqList b₁ b₂ (compileCWireFam c₁ s₁).wires (compileCWireFam c₂ s₂).wires ++ Γ)
        Δ BCont),
      GStarBounded 0 Γ Δ
        (BCont + polyCost
          (sumFinVec stepPs + 8 * sumFinVec (fun j => Nat.max (outWs₁ j) (outWs₂ j))) Γ Δ)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, BCont, _, dCont =>
      dCont.mono (Nat.le_add_right BCont _)
  | k + 1, outWs₁, outWs₂, c₁, c₂, cTot₁, cTot₂, s₁, s₂, e₁, e₂, stepPs, b₁, b₂, Γ, Δ, BCont,
      hStep, dCont => by
      dsimp only [compileCWireFam] at e₁ e₂ dCont
      let r0₁ := s₁ 0 c₁ c₁.logicExtends_refl
      let r0₂ := s₂ 0 c₂ c₂.logicExtends_refl
      let sRest₁ : ∀ (i : Fin k) (c' : QCircuit), r0₁.circuit.LogicExtends c' →
          CWireVec c' (outWs₁ i.succ) :=
        fun i c' h => s₁ i.succ c' (c₁.logicExtends_trans r0₁.ext h)
      let sRest₂ : ∀ (i : Fin k) (c' : QCircuit), r0₂.circuit.LogicExtends c' →
          CWireVec c' (outWs₂ i.succ) :=
        fun i c' h => s₂ i.succ c' (c₂.logicExtends_trans r0₂.ext h)
      let rRest₁ := compileCWireFam r0₁.circuit sRest₁
      let rRest₂ := compileCWireFam r0₂.circuit sRest₂
      have e0₁ : r0₁.circuit.Extends cTot₁ :=
        r0₁.circuit.extends_trans (r0₁.circuit.extends_of_logicExtends rRest₁.ext) e₁
      have e0₂ : r0₂.circuit.Extends cTot₂ :=
        r0₂.circuit.extends_trans (r0₂.circuit.extends_of_logicExtends rRest₂.ext) e₂
      let E0 := bvEqList (circuitBitVec b₁ r0₁.wires) (circuitBitVec b₂ r0₂.wires)
      have hFamEq : famEqList b₁ b₂
            (fun j => Fin.cases (motive := fun r => Fin _ → Nat) r0₁.wires rRest₁.wires j)
            (fun j => Fin.cases (motive := fun r => Fin _ → Nat) r0₂.wires rRest₂.wires j) ++ Γ =
          famEqList b₁ b₂ rRest₁.wires rRest₂.wires ++ (E0 ++ Γ) := by
        simp only [famEqList, Fin.cases_zero, Fin.cases_succ, List.append_assoc, E0]
      let dRest := g0StarB_compileCWireFam_congr sRest₁ sRest₂ e₁ e₂ (fun i : Fin k => stepPs i.succ)
        (Γ := E0 ++ Γ) (Δ := Δ) BCont
        (fun (i : Fin k) c₁' c₂' he₁ he₂ hE₁ hE₂ {Γ'} B' hSub dB =>
          hStep i.succ c₁' c₂' (c₁.logicExtends_trans r0₁.ext he₁)
            (c₂.logicExtends_trans r0₂.ext he₂) hE₁ hE₂ B'
            (fun a ha => hSub a (List.mem_append_right _ ha)) dB)
        (dCont.castL hFamEq)
      exact (g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ r0₁.wires)
        (bitVecAtom_circuitBitVec b₂ r0₂.wires)
        (fun B dB => hStep 0 c₁ c₂ c₁.logicExtends_refl c₂.logicExtends_refl e0₁ e0₂ B
          (fun _ h => h) dB)
        dRest).mono (by
          apply Nat.add_le_add_left
          dsimp only [sumFinVec]
          exact polyCost_mono (by omega) Γ Δ)

/-- `bvEqList` is invariant under reindexing a wire vector across a propositional width equality. -/
theorem bvEqList_castWidth_eq {Wa₁ Wa₂ Wb₁ Wb₂ : Nat} (ha : Wa₁ = Wa₂) (hb : Wb₁ = Wb₂)
    (b₁ b₂ : Nat) (u : Fin Wa₂ → Nat) (v : Fin Wb₂ → Nat) :
    bvEqList (circuitBitVec b₁ (fun j : Fin Wa₁ => u ⟨j.val, ha ▸ j.isLt⟩))
      (circuitBitVec b₂ (fun j : Fin Wb₁ => v ⟨j.val, hb ▸ j.isLt⟩)) =
    bvEqList (circuitBitVec b₁ u) (circuitBitVec b₂ v) := by
  subst ha
  subst hb
  rfl

/-- Polynomial `polyCost` coefficient envelope for mixed-width `compileFunc` congruence in `G_0^*`. -/
def funcCongrPoly : ∀ {k : Nat}, PV1Func false k → PolyBound
  | _, .zero _ => PolyBound.const 100
  | _, .proj _ => ⟨40, 1, by decide⟩
  | _, .s0 | _, .s1 => ⟨3200, 1, by decide⟩
  | _, .half => ⟨6000, 1, by decide⟩
  | _, .smash => (PolyBound.mk 256 4 (by decide)).mul (PolyBound.const 200000)
  | _, .cond => (PolyBound.mk 16 2 (by decide)).mul (PolyBound.const 10000)
  | _, .eqB => ⟨550000, 1, by omega⟩
  | _, .leB => ⟨200000, 1, by omega⟩
  | _, .comp g hs =>
      let mPoly := maxPolyFin (fun j => lenPoly (hs j))
      let pArgs := sumPolyFin (fun j => funcCongrPoly (hs j))
      let wSum := sumPolyFin (fun j => lenPoly (hs j))
      let wOut := (lenPoly g).comp mPoly
      let pG := (funcCongrPoly g).comp mPoly
      (((pArgs.add pG).add ((PolyBound.const 16).mul wSum)).add
        ((PolyBound.const 8).mul wOut)).add (PolyBound.const 100)
  | _, .lrn base step0 step1 bound =>
      let lOut := (lenPoly base).max (lenPoly bound)
      let lIn := PolyBound.id.max lOut
      let lStep := ((lenPoly step0).max (lenPoly step1)).comp lIn
      let pBase := funcCongrPoly base
      let pS0 := (funcCongrPoly step0).comp lIn
      let pS1 := (funcCongrPoly step1).comp lIn
      let pBd := funcCongrPoly bound
      let wSum := ((PolyBound.id.add lOut).add lStep).add (PolyBound.const 4)
      let sqCoeff := (PolyBound.const 700).mul (PolyBound.const 10000)
      let sqCost := ((wSum.mul wSum).mul sqCoeff).mul (PolyBound.const 10)
      let perStep := ((pS0.add pS1).add pBd).add sqCost
      let initCost := (pBase.add sqCost).add (PolyBound.const 300000)
      initCost.add (PolyBound.id.mul perStep)
  | _, .oracleF hb => nomatch hb
  | _, .oracleG hb => nomatch hb

/-- Zero-prefix invariance for `compileLRNLoop` when high bits satisfy `.bot ↔ fvar (b + x[k])`
(flipped polarity from `bvBitEq u₁ u₂` when `W₁ ≤ k < W₂`). -/
def g0StarB_compileLRNLoop_zero_prefix_flip {W0 Wout Ws0 Ws1 Wbd : Nat}
    {c cTot : QCircuit} {x : Fin W0 → Nat} {z : Nat}
    {hx : ∀ j, x j < c.size} {hz : z < c.size}
    {step0Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0}
    {step1Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1}
    {boundFn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd}
    {hWbd : Wbd ≤ Wout} {base : Fin Wout → Nat} {hbase : ∀ j, base j < c.size}
    (K d : Nat) (hd : d ≤ W0) (hdK : d ≤ W0 - K)
    (hExt : (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase d hd).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hZ : qIff (.fvar (b + z)) .bot ∈ Γ)
    (hHiFlip : ∀ k (hk : k < W0), K ≤ k → qIff .bot (.fvar (b + x ⟨k, hk⟩)) ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b base)
        (circuitBitVec b (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn
          hWbd base hbase d hd).wires) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((d + 1) * ((W0 + Wout + 1) * 20000) + (W0 + Wout + 1) * 25000 + 25000) Γ Δ) := by
  let hiForm : Nat → QForm := fun k =>
    if hk : k < W0 then
      if K ≤ k then qIff (.fvar (b + x ⟨k, hk⟩)) .bot else .top
    else .top
  have hQF : ∀ k, IsQFree (hiForm k) = true := fun k => by
    dsimp only [hiForm]
    split_ifs <;> rfl
  have hSz : ∀ k < W0, qSize (hiForm k) ≤ 7 := fun k hk => by
    dsimp only [hiForm]
    simp only [hk, ↓reduceDIte]
    split_ifs
    · rw [qSize_qIff_fvar_bot]
    · decide
  let ΓHi := accumList hiForm W0 ++ Γ
  let dInner := g0StarB_compileLRNLoop_zero_prefix K d hd hdK hExt (Γ := ΓHi) (Δ := Δ)
    (BCont + polyCost 32
      (bvEqList (circuitBitVec b base)
        (circuitBitVec b (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn
          hWbd base hbase d hd).wires) ++ ΓHi) Δ)
    (fun φ hφ => List.mem_append_right _ (hDef φ hφ))
    (List.mem_append_right _ hZ)
    (fun k hk hKk => by
      have hm := mem_accumList_of_lt hiForm hk
      simpa only [hiForm, hk, hKk, ↓reduceDIte, ↓reduceIte] using List.mem_append_left _ hm)
    (dCont.weakenSubLPoly (fun _ h => List.mem_append_right _ h)
      (by simp only [ΓHi, List.length_append]; omega)
      (by simp only [ΓHi, qListSize_append]; omega))
  let dCut := g0StarBAccumCuts hiForm hQF 1500 7
    (BCont + polyCost 32
      (bvEqList (circuitBitVec b base)
        (circuitBitVec b (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn
          hWbd base hbase d hd).wires) ++ ΓHi) Δ +
      polyCost ((d + 1) * ((W0 + Wout + 1) * 20000) + 20000) ΓHi Δ)
    W0 hSz
    (fun k hk => by
      let Γk := accumList hiForm k ++ Γ
      if hKk : K ≤ k then
        have hEqF : hiForm k = qIff (.fvar (b + x ⟨k, hk⟩)) .bot := by
          simp only [hiForm, hk, hKk, ↓reduceDIte, ↓reduceIte]
        have hm := List.mem_append_right (accumList hiForm k) (hHiFlip k hk hKk)
        exact ((g0StarBRule (k := 1) ![.fvar (b + x ⟨k, hk⟩)] (fun r => by fin_cases r; rfl)
          [BoolForm.iff .bot (.var 0)] (BoolForm.iff (.var 0) .bot) Γk Δ (by decide)
          (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hm)
          1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
          ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castR
          (by rw [hEqF]; rfl)).mono (polyCost_mono (by decide) Γk Δ)
      else
        have hEqF : hiForm k = .top := by simp only [hiForm, hk, hKk, ↓reduceDIte, ↓reduceIte]
        exact ((g0StarBRule (k := 0) Fin.elim0 (fun r => Fin.elim0 r)
          [] .top Γk Δ (by decide) (fun _ h => nomatch h)
          1 (Nat.le_refl 1) (fun r => Fin.elim0 r) (by decide) (by decide)
          ⟨(fun _ h => nomatch h), by decide⟩).castR
          (by rw [hEqF]; rfl)).mono (polyCost_mono (by decide) Γk Δ))
    dInner
  refine dCut.mono ?_
  let P := (d + 1) * ((W0 + Wout + 1) * 20000) + (W0 + Wout + 1) * 25000 + 25000
  let A := (Γ.length + Δ.length + P + 20) ^ 2
  let M := seqSize Γ Δ + P + 20
  let E := bvEqList (circuitBitVec b base)
    (circuitBitVec b (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase d hd).wires)
  let C1 := 32
  let C2 := (d + 1) * ((W0 + Wout + 1) * 20000) + 20000
  let C3 := W0 * (1500 + 7 + 2) + 1500 + 1
  have hEL : E.length = Wout := by
    simp only [E, bvEqList, bvEqListN, accumList_length, Nat.max_self]
  have hEQ : qListSize E ≤ Wout * 7 := by
    dsimp only [E, bvEqList, bvEqListN]
    simp only [Nat.max_self]
    exact qListSize_accumList_le _ 7 Wout
      (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec b _)
        (bitVecAtom_circuitBitVec b _) k))
  have hHiL : (accumList hiForm W0).length = W0 := accumList_length _ _
  have hHiQ : qListSize (accumList hiForm W0) ≤ W0 * 7 := by
    have hq := qListSize_accumList_le hiForm 7 W0 hSz
    omega
  have hP1 : polyCost C1 (E ++ ΓHi) Δ ≤ C1 * A * M := by
    have hApp : E ++ ΓHi = (E ++ accumList hiForm W0) ++ Γ := (List.append_assoc _ _ _).symm
    rw [hApp]
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C1) (P₂ := P) (K := Wout + W0) (Q := Wout * 7 + W0 * 7)
        Γ Δ (E ++ accumList hiForm W0) []
        (by simp only [List.length_append, List.length_nil, hEL, hHiL]; omega)
        (by simp only [qListSize_append, qListSize]; omega)
        (by dsimp only [C1, P]; omega) (by dsimp only [C1, P]; omega)
  have hP2 : polyCost C2 ΓHi Δ ≤ C2 * A * M := by
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C2) (P₂ := P) (K := W0) (Q := W0 * 7) Γ Δ (accumList hiForm W0) []
        (by simp only [List.length_nil, hHiL]; omega)
        (by simp only [qListSize]; omega)
        (by dsimp only [C2, P]; omega) (by dsimp only [C2, P]; omega)
  have hP3 : polyCost C3 Γ Δ ≤ C3 * A * M := by
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C3) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] []
        (by simp) (by simp [qListSize])
        (by dsimp only [C3, P]; omega) (by dsimp only [C3, P]; omega)
  have hSum : C1 * A * M + C2 * A * M + C3 * A * M ≤ P * A * M := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right A (by dsimp only [C1, C2, C3, P]; omega))
  change (BCont + polyCost C1 (E ++ ΓHi) Δ + polyCost C2 ΓHi Δ) + polyCost C3 Γ Δ ≤ BCont + P * A * M
  have hRe : ∀ b x y z : Nat, (b + x + y) + z = b + ((x + y) + z) := by omega
  rw [hRe]
  exact Nat.add_le_add_left
    (Nat.le_trans (Nat.add_le_add (Nat.add_le_add hP1 hP2) hP3) hSum)
    BCont

/-- Pure arithmetic envelope bound for the `smash` case of `g0StarB_compileFunc_bvEq_congr`. -/
theorem smash_congr_poly_arith (W₁a W₂a W₁b W₂b M : Nat)
    (h1a : W₁a ≤ M) (h2a : W₂a ≤ M) (h1b : W₁b ≤ M) (h2b : W₂b ≤ M) :
    ((W₁a + W₂a + W₁b + W₂b + 3) * (W₁a + W₂a + W₁b + W₂b + 3)) *
      ((W₁a + W₂a + W₁b + W₂b + 3) * (W₁a + W₂a + W₁b + W₂b + 3)) * 200000 ≤
      ((PolyBound.mk 256 4 (by decide)).mul (PolyBound.const 200000)).eval M := by
  rw [PolyBound.eval_mul, PolyBound.eval_const]
  have hs : W₁a + W₂a + W₁b + W₂b + 3 ≤ 4 * (M + 1) := by omega
  have hsq : (W₁a + W₂a + W₁b + W₂b + 3) * (W₁a + W₂a + W₁b + W₂b + 3) ≤
      16 * ((M + 1) * (M + 1)) := by
    have hm := Nat.mul_le_mul hs hs
    rw [Nat.mul_mul_mul_comm 4 (M + 1) 4 (M + 1)] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right _ (by decide : 4 * 4 ≤ 16))
  have h4 : ((W₁a + W₂a + W₁b + W₂b + 3) * (W₁a + W₂a + W₁b + W₂b + 3)) *
      ((W₁a + W₂a + W₁b + W₂b + 3) * (W₁a + W₂a + W₁b + W₂b + 3)) ≤
      256 * (M + 1) ^ 4 := by
    have hm := Nat.mul_le_mul hsq hsq
    rw [Nat.mul_mul_mul_comm 16 ((M + 1) * (M + 1)) 16 ((M + 1) * (M + 1))] at hm
    have hp : (M + 1) ^ 4 = ((M + 1) * (M + 1)) * ((M + 1) * (M + 1)) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [Nat.mul_assoc ((M + 1) * (M + 1))]
    rw [hp]
    exact Nat.le_trans hm (Nat.mul_le_mul_right _ (by decide : 16 * 16 ≤ 256))
  exact Nat.mul_le_mul h4 (by omega)

/-- Pure arithmetic envelope bound for the `cond` case of `g0StarB_compileFunc_bvEq_congr`. -/
theorem cond_congr_poly_arith (W0a W1a W2a W0b W1b W2b M : Nat)
    (h0a : W0a ≤ M) (h1a : W1a ≤ M) (h2a : W2a ≤ M)
    (h0b : W0b ≤ M) (h1b : W1b ≤ M) (h2b : W2b ≤ M) :
    (W0a + W0b + 1) * (W0a + W0b + 1) * 18000 +
      ((Nat.max (Nat.max W1a W2a) (Nat.max W1b W2b) + 1) * 26200 + 26200) + 7 + 6 ≤
      ((PolyBound.mk 16 2 (by decide)).mul (PolyBound.const 10000)).eval M := by
  rw [PolyBound.eval_mul, PolyBound.eval_const]
  have hs0 : W0a + W0b + 1 ≤ 2 * (M + 1) := by omega
  have hsq : (W0a + W0b + 1) * (W0a + W0b + 1) ≤ 4 * (M + 1) ^ 2 := by
    rw [Nat.pow_two]
    have hm := Nat.mul_le_mul hs0 hs0
    rw [Nat.mul_mul_mul_comm] at hm
    exact hm
  have hm1 : Nat.max (Nat.max W1a W2a) (Nat.max W1b W2b) + 1 ≤ (M + 1) ^ 2 := by
    have hle : Nat.max (Nat.max W1a W2a) (Nat.max W1b W2b) ≤ M :=
      Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h1a, h2a⟩, Nat.max_le.mpr ⟨h1b, h2b⟩⟩
    rw [Nat.pow_two]
    exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (M + 1) (Nat.succ_pos M))
  have hpos : 1 ≤ (M + 1) ^ 2 := Nat.one_le_pow 2 (M + 1) (Nat.succ_pos M)
  have hLin : ∀ (Q1 Q2 SQ : Nat), 1 ≤ SQ → Q1 ≤ 4 * SQ → Q2 ≤ SQ →
      Q1 * 18000 + (Q2 * 26200 + 26200) + 7 + 6 ≤ (16 * SQ) * 10001 := by
    intro Q1 Q2 SQ _ _ _
    have hR : (16 * SQ) * 10001 = SQ * 160016 := by rw [Nat.mul_comm 16 SQ, Nat.mul_assoc]
    rw [hR]
    omega
  exact hLin _ _ ((M + 1) ^ 2) hpos hsq hm1

/-- Transitive continuation combinator: compose `u = v` (`P₁`) and `v = w` (`P₂`) into `u = w`
dropping both intermediate `bvEqList` blocks. -/
def g0StarB_chain_bvEq {W₁ W₂ W₃ : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {w : BitVecQ W₃}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (hw : BitVecAtom w)
    {Γ Δ : List QForm} {BCont P₁ P₂ : Nat}
    (step₁ : ∀ {Γ' : List QForm} (B : Nat), (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 (bvEqList u v ++ Γ') Δ B → GStarBounded 0 Γ' Δ (B + polyCost P₁ Γ' Δ))
    (step₂ : ∀ {Γ' : List QForm} (B : Nat), (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 (bvEqList v w ++ Γ') Δ B → GStarBounded 0 Γ' Δ (B + polyCost P₂ Γ' Δ))
    (dCont : GStarBounded 0 (bvEqList u w ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost (P₁ + P₂ + Nat.max W₁ W₃ * 4320 +
        16 * Nat.max W₁ W₂ + 16 * Nat.max W₂ W₃ + 4500) Γ Δ) :=
  (g0StarB_pipe_bvEq hu hv hu hw
    (fun B dB => step₁ B (fun _ h => h) dB)
    (fun B dB => g0StarB_pipe_bvEq hv hw hu hw
      (fun B1 dB1 => step₂ B1 (fun a ha => List.mem_append_right _ ha) dB1)
      (fun B2 dB2 => g0StarB_bvEq_trans hu hv hw _ Δ B2
        (fun j hj => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hj)))
        (fun j hj => List.mem_append_left _ (mem_accumList_of_lt _ hj)) dB2)
      dB)
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by omega) Γ Δ) BCont)

/-- Symmetric continuation adapter turning `step : v = u` into `u = v`. -/
def g0StarB_symm_bvEq {W₁ W₂ : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v)
    {Γ Δ : List QForm} {BCont P : Nat}
    (step : ∀ B, GStarBounded 0 (bvEqList v u ++ Γ) Δ B → GStarBounded 0 Γ Δ (B + polyCost P Γ Δ))
    (dCont : GStarBounded 0 (bvEqList u v ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (P + Nat.max W₁ W₂ * 1430 + 1500) Γ Δ) :=
  (g0StarB_pipe_bvEq hv hu hu hv step
    (fun B dB => g0StarB_bvEq_symm hv hu _ Δ B
      (fun j hj => List.mem_append_left _ (mem_accumList_of_lt _ hj)) dB)
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by
      have hc : Nat.max W₂ W₁ = Nat.max W₁ W₂ := Nat.max_comm W₂ W₁
      rw [hc]
      omega) Γ Δ) BCont)

/-- Combined `hInit` derivation for mixed-width `compileLRN`: connects `rLoop₁ (W0a - K)` to
`rLoop₂ (W0b - K)` (`K = min W0a W0b`) through `basePad₁` and `basePad₂`. -/
def g0StarB_lrnInit_congr {W0a Wba Ws0a Ws1a Wbda W0b Wbb Ws0b Ws1b Wbdb : Nat}
    {cZ₁ cZ₂ cTot₁ cTot₂ : QCircuit}
    {x₁ : Fin W0a → Nat} {x₂ : Fin W0b → Nat} {z₁ z₂ : Nat}
    {hx₁ : ∀ j, x₁ j < cZ₁.size} {hz₁ : z₁ < cZ₁.size}
    {hx₂ : ∀ j, x₂ j < cZ₂.size} {hz₂ : z₂ < cZ₂.size}
    {step0a : ∀ (c' : QCircuit) (curW : Fin W0a → Nat) (prevW : Fin (Nat.max Wba Wbda) → Nat),
      cZ₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0a}
    {step0b : ∀ (c' : QCircuit) (curW : Fin W0b → Nat) (prevW : Fin (Nat.max Wbb Wbdb) → Nat),
      cZ₂.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0b}
    {step1a : ∀ (c' : QCircuit) (curW : Fin W0a → Nat) (prevW : Fin (Nat.max Wba Wbda) → Nat),
      cZ₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1a}
    {step1b : ∀ (c' : QCircuit) (curW : Fin W0b → Nat) (prevW : Fin (Nat.max Wbb Wbdb) → Nat),
      cZ₂.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1b}
    {bounda : ∀ (c' : QCircuit) (curW : Fin W0a → Nat),
      cZ₁.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbda}
    {boundb : ∀ (c' : QCircuit) (curW : Fin W0b → Nat),
      cZ₂.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbdb}
    {rawBase₁ : Fin Wba → Nat} {rawBase₂ : Fin Wbb → Nat}
    {hb₁ : ∀ j, padWireVec (Nat.max Wba Wbda) rawBase₁ z₁ j < cZ₁.size}
    {hb₂ : ∀ j, padWireVec (Nat.max Wbb Wbdb) rawBase₂ z₂ j < cZ₂.size}
    (eZ₁ : (compileLRNLoop cZ₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda (Nat.le_max_right Wba Wbda)
      (padWireVec (Nat.max Wba Wbda) rawBase₁ z₁) hb₁ (W0a - Nat.min W0a W0b)
      (Nat.sub_le _ _)).circuit.Extends cTot₁)
    (eZ₂ : (compileLRNLoop cZ₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb (Nat.le_max_right Wbb Wbdb)
      (padWireVec (Nat.max Wbb Wbdb) rawBase₂ z₂) hb₂ (W0b - Nat.min W0a W0b)
      (Nat.sub_le _ _)).circuit.Extends cTot₂)
    (Pbase : Nat) {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hZ₁ : qIff (.fvar (b₁ + z₁)) .bot ∈ Γ) (hZ₂ : qIff (.fvar (b₂ + z₂)) .bot ∈ Γ)
    (hXEq : ∀ k < Nat.max W0a W0b, bvBitEq (circuitBitVec b₁ x₁) (circuitBitVec b₂ x₂) k ∈ Γ)
    (hBase : ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 (bvEqList (circuitBitVec b₁ rawBase₁) (circuitBitVec b₂ rawBase₂) ++ Γ') Δ B' →
      GStarBounded 0 Γ' Δ (B' + polyCost Pbase Γ' Δ))
    (dCont : GStarBounded 0
      (bvEqList
        (circuitBitVec b₁ (compileLRNLoop cZ₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda
          (Nat.le_max_right Wba Wbda) (padWireVec (Nat.max Wba Wbda) rawBase₁ z₁) hb₁
          (W0a - Nat.min W0a W0b) (Nat.sub_le _ _)).wires)
        (circuitBitVec b₂ (compileLRNLoop cZ₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb
          (Nat.le_max_right Wbb Wbdb) (padWireVec (Nat.max Wbb Wbdb) rawBase₂ z₂) hb₂
          (W0b - Nat.min W0a W0b) (Nat.sub_le _ _)).wires) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost (Pbase +
        (W0a + Nat.max Wba Wbda + W0b + Nat.max Wbb Wbdb + 4) *
          (W0a + Nat.max Wba Wbda + W0b + Nat.max Wbb Wbdb + 4) * 180000 + 180000) Γ Δ) := by
  let Wouta := Nat.max Wba Wbda
  let Woutb := Nat.max Wbb Wbdb
  let K := Nat.min W0a W0b
  let basePad₁ := padWireVec Wouta rawBase₁ z₁
  let basePad₂ := padWireVec Woutb rawBase₂ z₂
  let rInit₁ := compileLRNLoop cZ₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda
    (Nat.le_max_right Wba Wbda) basePad₁ hb₁ (W0a - K) (Nat.sub_le _ _)
  let rInit₂ := compileLRNLoop cZ₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb
    (Nat.le_max_right Wbb Wbdb) basePad₂ hb₂ (W0b - K) (Nat.sub_le _ _)
  have hHi₁ : ∀ k (hk : k < W0a), K ≤ k → qIff (.fvar (b₁ + x₁ ⟨k, hk⟩)) .bot ∈ Γ := by
    intro k hk hKk
    have hnot : ¬(k < W0b) := not_lt_right_of_min_le hKk hk
    have hkMax : k < Nat.max W0a W0b := Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _)
    simpa only [bvBitEq, bitAt, circuitBitVec, hk, hnot, ↓reduceDIte] using hXEq k hkMax
  have hHi₂ : ∀ k (hk : k < W0b), K ≤ k → qIff .bot (.fvar (b₂ + x₂ ⟨k, hk⟩)) ∈ Γ := by
    intro k hk hKk
    have hnot : ¬(k < W0a) := not_lt_left_of_min_le hKk hk
    have hkMax : k < Nat.max W0a W0b := Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _)
    simpa only [bvBitEq, bitAt, circuitBitVec, hnot, hk, ↓reduceDIte] using hXEq k hkMax
  let dAll := g0StarB_chain_bvEq
    (bitVecAtom_circuitBitVec b₁ rInit₁.wires)
    (bitVecAtom_circuitBitVec b₂ basePad₂)
    (bitVecAtom_circuitBitVec b₂ rInit₂.wires)
    (fun {Γ'} B hSub dB =>
      g0StarB_chain_bvEq
        (bitVecAtom_circuitBitVec b₁ rInit₁.wires)
        (bitVecAtom_circuitBitVec b₁ basePad₁)
        (bitVecAtom_circuitBitVec b₂ basePad₂)
        (fun {Γ''} B1 hSub1 dB1 =>
          g0StarB_symm_bvEq
            (bitVecAtom_circuitBitVec b₁ rInit₁.wires)
            (bitVecAtom_circuitBitVec b₁ basePad₁)
            (fun B1' dB1' =>
              g0StarB_compileLRNLoop_zero_prefix K (W0a - K) (Nat.sub_le _ _) (Nat.le_refl _) eZ₁
                B1' (fun φ hφ => hSub1 φ (hSub φ (hDef₁ φ hφ)))
                (hSub1 _ (hSub _ hZ₁))
                (fun k hk hKk => hSub1 _ (hSub _ (hHi₁ k hk hKk))) dB1')
            dB1)
        (fun {Γ''} B2 hSub2 dB2 =>
          g0StarB_pipe_bvEq
            (bitVecAtom_circuitBitVec b₁ rawBase₁)
            (bitVecAtom_circuitBitVec b₂ rawBase₂)
            (bitVecAtom_circuitBitVec b₁ basePad₁)
            (bitVecAtom_circuitBitVec b₂ basePad₂)
            (fun B2' dB2' => hBase B2' (fun a ha => hSub2 a (hSub a ha)) dB2')
            (fun B2'' dB2'' =>
              g0StarB_padWireVec_congr (Nat.le_max_left Wba Wbda) (Nat.le_max_left Wbb Wbdb)
                rawBase₁ rawBase₂ z₁ z₂ b₁ b₂ B2''
                (List.mem_append_right _ (hSub2 _ (hSub _ hZ₁)))
                (List.mem_append_right _ (hSub2 _ (hSub _ hZ₂)))
                (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) dB2'')
            dB2)
        dB)
    (fun {Γ'} B hSub dB =>
      g0StarB_compileLRNLoop_zero_prefix_flip K (W0b - K) (Nat.sub_le _ _) (Nat.le_refl _) eZ₂
        B (fun φ hφ => hSub φ (hDef₂ φ hφ)) (hSub _ hZ₂)
        (fun k hk hKk => hSub _ (hHi₂ k hk hKk)) dB)
    dCont
  refine dAll.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ Δ) BCont)
  let U := W0a + Wouta + W0b + Woutb + 4
  have hU4 : 4 * U ≤ U * U := Nat.mul_le_mul_right U (by dsimp only [U]; omega)
  have hmOut : Nat.max Wouta Woutb ≤ U := Nat.max_le.mpr ⟨by dsimp only [U]; omega, by dsimp only [U]; omega⟩
  have hmRaw : Nat.max Wba Wbb ≤ U := by
    have h1 : Wba ≤ Wouta := Nat.le_max_left _ _
    have h2 : Wbb ≤ Woutb := Nat.le_max_left _ _
    exact Nat.max_le.mpr ⟨by dsimp only [U]; omega, by dsimp only [U]; omega⟩
  have hZa : (W0a - K + 1) * ((W0a + Wouta + 1) * 20000) ≤ (U * U) * 20000 := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right 20000 (Nat.mul_le_mul (by dsimp only [U]; omega) (by dsimp only [U]; omega))
  have hZb : (W0b - K + 1) * ((W0b + Woutb + 1) * 20000) ≤ (U * U) * 20000 := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right 20000 (Nat.mul_le_mul (by dsimp only [U]; omega) (by dsimp only [U]; omega))
  have hLin : ∀ (ZA ZB UU : Nat), 4 * U ≤ UU → ZA ≤ UU * 20000 → ZB ≤ UU * 20000 →
      ((((ZA + 20000 + Nat.max Wouta Wouta * 1430 + 1500) +
        (Pbase + (Nat.max Wouta Woutb * 5800 + 5800) +
          8 * Nat.max Wba Wbb + 8 * Nat.max Wouta Woutb + 32) +
        Nat.max Wouta Woutb * 4320 + 16 * Nat.max Wouta Wouta +
          16 * Nat.max Wouta Woutb + 4500) +
        (ZB + (W0b + Woutb + 1) * 25000 + 25000) +
        Nat.max Wouta Woutb * 4320 + 16 * Nat.max Wouta Woutb +
          16 * Nat.max Woutb Woutb + 4500)) ≤
      Pbase + UU * 180000 + 180000 := by
    intro ZA ZB UU hUU _ _
    simp only [Nat.max_self]
    dsimp only [U] at hmOut hmRaw hUU ⊢
    clear dAll dCont hZa hZb hU4 hHi₁ hHi₂ U
    omega
  exact hLin _ _ (U * U) hU4 hZa hZb

/-- Pure arithmetic envelope bound for the `lrn` case of `g0StarB_compileFunc_bvEq_congr`. -/
theorem lrn_congr_poly_arith (W0a Wouta Ws0a Ws1a Wbda W0b Woutb Ws0b Ws1b Wbdb K
    Pbase P0 P1 Pbd Wsum IdVal SqCost C701 C10001 C11 : Nat)
    (hKId : K ≤ IdVal)
    (h0a : W0a ≤ Wsum) (h0b : W0b ≤ Wsum)
    (hOuta : Wouta ≤ Wsum) (hOutb : Woutb ≤ Wsum)
    (hS0a : Ws0a ≤ Wsum) (hS0b : Ws0b ≤ Wsum)
    (hS1a : Ws1a ≤ Wsum) (hS1b : Ws1b ≤ Wsum)
    (hBda : Wbda ≤ Wouta) (hBdb : Wbdb ≤ Woutb)
    (hWpos : 4 ≤ Wsum)
    (h701 : 700 ≤ C701) (h10001 : 10000 ≤ C10001) (h11 : 10 ≤ C11)
    (hSq : ((Wsum * Wsum) * (C701 * C10001)) * C11 ≤ SqCost) :
    (Pbase + (W0a + Wouta + W0b + Woutb + 4) * (W0a + Wouta + W0b + Woutb + 4) * 180000 + 180000) +
      K * (P0 + P1 + Pbd +
        (W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2) *
          (W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2) * 410000) ≤
      (Pbase + SqCost + 300001) + IdVal * (P0 + P1 + Pbd + SqCost) := by
  have hU : W0a + Wouta + W0b + Woutb + 4 ≤ 5 * Wsum := by clear hSq; omega
  have hUSq : (W0a + Wouta + W0b + Woutb + 4) * (W0a + Wouta + W0b + Woutb + 4) * 180000 ≤
      SqCost := by
    have hm := Nat.mul_le_mul hU hU
    rw [Nat.mul_mul_mul_comm 5 Wsum 5 Wsum] at hm
    have h18 : 180000 = 18 * 10000 := by clear hSq hm; omega
    rw [h18, ← Nat.mul_assoc]
    have hm2 := Nat.mul_le_mul_right 18 hm
    have h450 : ((5 * 5) * (Wsum * Wsum)) * 18 ≤ (Wsum * Wsum) * C701 := by
      rw [Nat.mul_comm (5 * 5) (Wsum * Wsum), Nat.mul_assoc]
      exact Nat.mul_le_mul_left (Wsum * Wsum) (Nat.le_trans (by decide : (5 * 5) * 18 ≤ 700) h701)
    have hm4 := Nat.mul_le_mul (Nat.le_trans hm2 h450) h10001
    rw [Nat.mul_assoc (Wsum * Wsum)] at hm4
    have hpos11 : 0 < C11 := Nat.lt_of_lt_of_le (by decide : 0 < 10) h11
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ hpos11)
      (Nat.le_trans (Nat.mul_le_mul_right C11 hm4) hSq)
  have hS : W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2 ≤ 11 * Wsum := by
    clear hSq hUSq; omega
  have hSSq : (W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2) *
      (W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2) * 410000 ≤
      SqCost := by
    have hm := Nat.mul_le_mul hS hS
    rw [Nat.mul_mul_mul_comm 11 Wsum 11 Wsum] at hm
    have h41 : 410000 ≤ (5 * C10001) * C11 := by
      have h1 : 41 ≤ 5 * C11 := Nat.le_trans (by decide : 41 ≤ 5 * 10) (Nat.mul_le_mul_left 5 h11)
      have h2 := Nat.mul_le_mul h1 h10001
      have h3 : 410000 = 41 * 10000 := by clear hSq hUSq hm h1 h2; omega
      rw [h3]
      simpa only [Nat.mul_right_comm 5 C11 C10001] using h2
    have hm2 := Nat.mul_le_mul hm h41
    have hRe : ((11 * 11) * (Wsum * Wsum)) * ((5 * C10001) * C11) =
        ((Wsum * Wsum) * (((11 * 11) * 5) * C10001)) * C11 := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hRe] at hm2
    have hm3 : ((Wsum * Wsum) * (((11 * 11) * 5) * C10001)) * C11 ≤
        ((Wsum * Wsum) * (C701 * C10001)) * C11 :=
      Nat.mul_le_mul_right C11
        (Nat.mul_le_mul_left (Wsum * Wsum)
          (Nat.mul_le_mul_right C10001 (Nat.le_trans (by decide : (11 * 11) * 5 ≤ 700) h701)))
    exact Nat.le_trans hm2 (Nat.le_trans hm3 hSq)
  have hMul : K * (P0 + P1 + Pbd +
      (W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2) *
        (W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2) * 410000) ≤
      IdVal * (P0 + P1 + Pbd + SqCost) :=
    Nat.mul_le_mul hKId (Nat.add_le_add_left hSSq (P0 + P1 + Pbd))
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left hUSq Pbase) (by clear hSq hUSq hSSq hMul; omega)) hMul

/-- Componentwise bit-equality helper for `consWires`: combines head `bvBitEq` and tail family `bvBitEq`. -/
theorem bvBitEq_consWires {k w0a w0b : Nat} {wsa wsb : Fin k → Nat} {b₁ b₂ : Nat}
    {v0a : Fin w0a → Nat} {v0b : Fin w0b → Nat}
    {va : ∀ i : Fin k, Fin (wsa i) → Nat} {vb : ∀ i : Fin k, Fin (wsb i) → Nat} {Γ : List QForm}
    (h0 : ∀ r < Nat.max w0a w0b, bvBitEq (circuitBitVec b₁ v0a) (circuitBitVec b₂ v0b) r ∈ Γ)
    (hRest : ∀ (i : Fin k) (r : Nat), r < Nat.max (wsa i) (wsb i) →
      bvBitEq (circuitBitVec b₁ (va i)) (circuitBitVec b₂ (vb i)) r ∈ Γ) :
    ∀ (i : Fin (k + 1)) (r : Nat),
      r < Nat.max (consBounds w0a wsa i) (consBounds w0b wsb i) →
      bvBitEq (circuitBitVec b₁ (consWires v0a va i)) (circuitBitVec b₂ (consWires v0b vb i)) r ∈ Γ := by
  intro i r hr
  cases i using Fin.cases with
  | zero => exact h0 r hr
  | succ j => exact hRest j r hr

/-- **Mixed-Width Congruence of `compileFunc` in `G_0^*` (`g0StarB_compileFunc_bvEq_congr`):**
For every pure Cobham `PV₁` function `f : PV1Func false k`, any two input-width tuples `ws₁, ws₂ ≤ M`,
and any two circuits `c₁, c₂` extending to `cTot₁, cTot₂`, bitwise equality of the input wire vectors
in `Γ` discharges `bvEqList (compileFunc c₁ f in₁) (compileFunc c₂ f in₂)` in polynomial size
`polyCost ((funcCongrPoly f).eval M)`. -/
def g0StarB_compileFunc_bvEq_congr :
    ∀ {k : Nat} (f : PV1Func false k) {c₁ c₂ cTot₁ cTot₂ : QCircuit} {ws₁ ws₂ : Fin k → Nat}
      (in₁ : ∀ i : Fin k, Fin (ws₁ i) → Nat) (in₂ : ∀ i : Fin k, Fin (ws₂ i) → Nat)
      (h1 : ∀ i j, in₁ i j < c₁.size) (h2 : ∀ i j, in₂ i j < c₂.size)
      (M : Nat), maxBitBound ws₁ ≤ M → maxBitBound ws₂ ≤ M →
      (compileFunc c₁ f in₁ h1).circuit.Extends cTot₁ →
      (compileFunc c₂ f in₂ h2).circuit.Extends cTot₂ →
      ∀ {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat),
        (∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) →
        (∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ) →
        (∀ (i : Fin k) (r : Nat), r < Nat.max (ws₁ i) (ws₂ i) →
          bvBitEq (circuitBitVec b₁ (in₁ i)) (circuitBitVec b₂ (in₂ i)) r ∈ Γ) →
        GStarBounded 0
          (bvEqList (circuitBitVec b₁ (compileFunc c₁ f in₁ h1).wires)
            (circuitBitVec b₂ (compileFunc c₂ f in₂ h2).wires) ++ Γ) Δ BCont →
        GStarBounded 0 Γ Δ (BCont + polyCost ((funcCongrPoly f).eval M) Γ Δ)
  | _, .zero _, _, _, _, _, _, _ => by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ BCont _ _ _ dCont
      exact dCont.mono (Nat.le_add_right BCont _)
  | _, .proj i, _, _, _, _, ws₁, ws₂ => by
      intro in₁ in₂ _ _ M hM₁ hM₂ _ _ b₁ b₂ Γ Δ BCont _ _ hEq dCont
      have hw1 : ws₁ i ≤ M := Nat.le_trans (le_maxBitBound ws₁ i) hM₁
      have hw2 : ws₂ i ≤ M := Nat.le_trans (le_maxBitBound ws₂ i) hM₂
      exact (g0StarB_bvEq_from_mem (bitVecAtom_circuitBitVec b₁ (in₁ i))
        (bitVecAtom_circuitBitVec b₂ (in₂ i)) BCont (hEq i) dCont).mono
        (Nat.add_le_add_left (polyCost_mono (by
          simp only [funcCongrPoly, PolyBound.eval, Nat.pow_one]
          have hm : Nat.max (ws₁ i) (ws₂ i) ≤ M := Nat.max_le.mpr ⟨hw1, hw2⟩
          omega) Γ Δ) BCont)
  | _, .s0, c₁, c₂, _, _, ws₁, ws₂ => by
      intro in₁ in₂ _ _ M hM₁ hM₂ e₁ e₂ b₁ b₂ Γ Δ BCont hDef₁ hDef₂ hEq dCont
      have hw1 : ws₁ 0 ≤ M := Nat.le_trans (le_maxBitBound ws₁ 0) hM₁
      have hw2 : ws₂ 0 ≤ M := Nat.le_trans (le_maxBitBound ws₂ 0) hM₂
      have mF₁ := mem_addConstFalse e₁ hDef₁
      have mF₂ := mem_addConstFalse e₂ hDef₂
      have d0 := (g0StarBRule (k := 2)
        ![.fvar (b₁ + (addConstFalse c₁).wire), .fvar (b₂ + (addConstFalse c₂).wire)]
        (fun r => by fin_cases r <;> rfl)
        [BoolForm.iff (.var 0) .bot, BoolForm.iff (.var 1) .bot]
        (BoolForm.iff (.var 0) (.var 1)) Γ Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact mF₁
          · exact mF₂)
        1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> decide), by decide⟩).mono
        (polyCost_mono (by decide : 400 * 1 + 1000 ≤ 1500) Γ Δ)
      exact (g0StarB_consWire_congr (addConstFalse c₁).wire (addConstFalse c₂).wire
        (in₁ 0) (in₂ 0) b₁ b₂ BCont d0 (hEq 0) dCont).mono
        (Nat.add_le_add_left (polyCost_mono (by
          simp only [funcCongrPoly, PolyBound.eval, Nat.pow_one]
          have hm : Nat.max (ws₁ 0) (ws₂ 0) ≤ M := Nat.max_le.mpr ⟨hw1, hw2⟩
          omega) Γ Δ) BCont)
  | _, .s1, c₁, c₂, _, _, ws₁, ws₂ => by
      intro in₁ in₂ _ _ M hM₁ hM₂ e₁ e₂ b₁ b₂ Γ Δ BCont hDef₁ hDef₂ hEq dCont
      have hw1 : ws₁ 0 ≤ M := Nat.le_trans (le_maxBitBound ws₁ 0) hM₁
      have hw2 : ws₂ 0 ≤ M := Nat.le_trans (le_maxBitBound ws₂ 0) hM₂
      have mT₁ := mem_addConstTrue e₁ hDef₁
      have mT₂ := mem_addConstTrue e₂ hDef₂
      have d0 := (g0StarBRule (k := 2)
        ![.fvar (b₁ + (addConstTrue c₁).wire), .fvar (b₂ + (addConstTrue c₂).wire)]
        (fun r => by fin_cases r <;> rfl)
        [BoolForm.iff (.var 0) .top, BoolForm.iff (.var 1) .top]
        (BoolForm.iff (.var 0) (.var 1)) Γ Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact mT₁
          · exact mT₂)
        1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> decide), by decide⟩).mono
        (polyCost_mono (by decide : 400 * 1 + 1000 ≤ 1500) Γ Δ)
      exact (g0StarB_consWire_congr (addConstTrue c₁).wire (addConstTrue c₂).wire
        (in₁ 0) (in₂ 0) b₁ b₂ BCont d0 (hEq 0) dCont).mono
        (Nat.add_le_add_left (polyCost_mono (by
          simp only [funcCongrPoly, PolyBound.eval, Nat.pow_one]
          have hm : Nat.max (ws₁ 0) (ws₂ 0) ≤ M := Nat.max_le.mpr ⟨hw1, hw2⟩
          omega) Γ Δ) BCont)
  | _, .half, c₁, c₂, _, _, ws₁, ws₂ => by
      intro in₁ in₂ _ _ M hM₁ hM₂ e₁ e₂ b₁ b₂ Γ Δ BCont hDef₁ hDef₂ hEq dCont
      have hw1 : ws₁ 0 ≤ M := Nat.le_trans (le_maxBitBound ws₁ 0) hM₁
      have hw2 : ws₂ 0 ≤ M := Nat.le_trans (le_maxBitBound ws₂ 0) hM₂
      exact (g0StarB_shiftRightWires_congr 1 (in₁ 0) (in₂ 0)
        (addConstFalse c₁).wire (addConstFalse c₂).wire b₁ b₂ BCont
        (mem_addConstFalse e₁ hDef₁) (mem_addConstFalse e₂ hDef₂) (hEq 0) dCont).mono
        (Nat.add_le_add_left (polyCost_mono (by
          simp only [funcCongrPoly, PolyBound.eval, Nat.pow_one]
          have hm : Nat.max (ws₁ 0) (ws₂ 0) ≤ M := Nat.max_le.mpr ⟨hw1, hw2⟩
          omega) Γ Δ) BCont)
  | _, .smash, _, _, _, _, ws₁, ws₂ => by
      intro in₁ in₂ h1 h2 M hM₁ hM₂ e₁ e₂ _ _ Γ Δ BCont hDef₁ hDef₂ hEq dCont
      have h0a : ws₁ 0 ≤ M := Nat.le_trans (le_maxBitBound ws₁ 0) hM₁
      have h1a : ws₁ 1 ≤ M := Nat.le_trans (le_maxBitBound ws₁ 1) hM₁
      have h0b : ws₂ 0 ≤ M := Nat.le_trans (le_maxBitBound ws₂ 0) hM₂
      have h1b : ws₂ 1 ≤ M := Nat.le_trans (le_maxBitBound ws₂ 1) hM₂
      exact (g0StarB_addSmash_congr (hu₁ := h1 0) (hv₁ := h1 1) (hu₂ := h2 0) (hv₂ := h2 1)
        e₁ e₂ BCont hDef₁ hDef₂ (hEq 0) (hEq 1) dCont).mono
        (Nat.add_le_add_left (polyCost_mono
          (smash_congr_poly_arith _ _ _ _ M h0a h1a h0b h1b) Γ Δ) BCont)
  | _, .cond, c₁, c₂, cTot₁, cTot₂, ws₁, ws₂ => by
      intro in₁ in₂ h1 h2 M hM₁ hM₂ e₁ e₂ b₁ b₂ Γ Δ BCont hDef₁ hDef₂ hEq dCont
      let rZ₁ := addIsZero c₁ (in₁ 0) (h1 0)
      let rZ₂ := addIsZero c₂ (in₂ 0) (h2 0)
      let hs₁ := c₁.size_le_of_extends (c₁.extends_of_logicExtends rZ₁.ext)
      let hs₂ := c₂.size_le_of_extends (c₂.extends_of_logicExtends rZ₂.ext)
      let rI₁ := addBvIte rZ₁.circuit (Nat.max (ws₁ 1) (ws₁ 2)) rZ₁.wire (in₁ 2) (in₁ 1) rZ₁.lt
        (fun j => Nat.lt_of_lt_of_le (h1 2 j) hs₁) (fun j => Nat.lt_of_lt_of_le (h1 1 j) hs₁)
      let rI₂ := addBvIte rZ₂.circuit (Nat.max (ws₂ 1) (ws₂ 2)) rZ₂.wire (in₂ 2) (in₂ 1) rZ₂.lt
        (fun j => Nat.lt_of_lt_of_le (h2 2 j) hs₂) (fun j => Nat.lt_of_lt_of_le (h2 1 j) hs₂)
      have eI₁ : rI₁.circuit.Extends cTot₁ := e₁
      have eI₂ : rI₂.circuit.Extends cTot₂ := e₂
      have eZ₁ : rZ₁.circuit.Extends cTot₁ :=
        rZ₁.circuit.extends_trans (rZ₁.circuit.extends_of_logicExtends rI₁.ext) eI₁
      have eZ₂ : rZ₂.circuit.Extends cTot₂ :=
        rZ₂.circuit.extends_trans (rZ₂.circuit.extends_of_logicExtends rI₂.ext) eI₂
      let qZ := qIff (.fvar (b₁ + rZ₁.wire)) (.fvar (b₂ + rZ₂.wire))
      let Wmax := Nat.max (Nat.max (ws₁ 1) (ws₁ 2)) (Nat.max (ws₂ 1) (ws₂ 2))
      let dI := g0StarB_addBvIte_congr (Nat.le_max_right (ws₁ 1) (ws₁ 2))
        (Nat.le_max_left (ws₁ 1) (ws₁ 2)) (Nat.le_max_right (ws₂ 1) (ws₂ 2))
        (Nat.le_max_left (ws₂ 1) (ws₂ 2)) eI₁ eI₂ (Γ := qZ :: Γ) (Δ := Δ)
        (BCont + polyCost (32 + Wmax + Wmax * 7) (qZ :: Γ) Δ)
        (fun φ hφ => List.mem_cons_of_mem _ (hDef₁ φ hφ))
        (fun φ hφ => List.mem_cons_of_mem _ (hDef₂ φ hφ)) List.mem_cons_self
        (fun k hk => List.mem_cons_of_mem _ (hEq 2 k hk))
        (fun k hk => List.mem_cons_of_mem _ (hEq 1 k hk))
        (dCont.weakenMidLPoly qZ (Nat.le_of_eq (accumList_length _ _))
          (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq
            (qSize_bvBitEq (bitVecAtom_circuitBitVec b₁ _) (bitVecAtom_circuitBitVec b₂ _) k))))
      let dI' : GStarBounded 0 (qZ :: Γ) Δ
          (BCont + polyCost ((32 + Wmax + Wmax * 7) + ((Wmax + 1) * 26200 + 26200)) (qZ :: Γ) Δ) :=
        dI.mono (by
          rw [Nat.add_assoc]
          exact Nat.add_le_add_left (polyCost_add (qZ :: Γ) Δ (Nat.le_refl _)) BCont)
      let dCut := g0StarB_cut_single_cont qZ 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _))
        (g0StarB_addIsZero_congr eZ₁ eZ₂ hDef₁ hDef₂ (hEq 0)) dI'
      exact dCut.mono (Nat.add_le_add_left (polyCost_mono (by
        have h0a : ws₁ 0 ≤ M := Nat.le_trans (le_maxBitBound ws₁ 0) hM₁
        have h1a : ws₁ 1 ≤ M := Nat.le_trans (le_maxBitBound ws₁ 1) hM₁
        have h2a : ws₁ 2 ≤ M := Nat.le_trans (le_maxBitBound ws₁ 2) hM₁
        have h0b : ws₂ 0 ≤ M := Nat.le_trans (le_maxBitBound ws₂ 0) hM₂
        have h1b : ws₂ 1 ≤ M := Nat.le_trans (le_maxBitBound ws₂ 1) hM₂
        have h2b : ws₂ 2 ≤ M := Nat.le_trans (le_maxBitBound ws₂ 2) hM₂
        simp only [funcCongrPoly, PolyBound.eval_mul]
        have hs0 : ws₁ 0 + ws₂ 0 + 1 ≤ 2 * (M + 1) := by omega
        have hsq : (ws₁ 0 + ws₂ 0 + 1) * (ws₁ 0 + ws₂ 0 + 1) ≤ 4 * ((M + 1) * (M + 1)) := by
          have hm := Nat.mul_le_mul hs0 hs0
          rw [Nat.mul_mul_mul_comm 2 (M + 1) 2 (M + 1)] at hm
          exact Nat.le_trans hm (Nat.mul_le_mul_right _ (by decide : 2 * 2 ≤ 4))
        have hm1 : Wmax ≤ M :=
          Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h1a, h2a⟩, Nat.max_le.mpr ⟨h1b, h2b⟩⟩
        have hMsq : M + 1 ≤ (M + 1) * (M + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos M)
        have hPow : (PolyBound.mk 16 2 (by decide)).eval M = 16 * ((M + 1) * (M + 1)) := by
          simp only [PolyBound.eval, Nat.pow_two]
        rw [hPow]
        have hC10 : 10000 ≤ (PolyBound.const 10000).eval M := by
          simp only [PolyBound.eval_const]; omega
        have hLin : ∀ (Q SQ C : Nat), 1 ≤ SQ → M + 1 ≤ SQ → Q ≤ 4 * SQ → 10000 ≤ C →
            Q * 18000 + ((32 + Wmax + Wmax * 7) + ((Wmax + 1) * 26200 + 26200)) + 7 + 6 ≤
              (16 * SQ) * C := by
          intro Q SQ C h1 h2 h3 h4
          have hL : Q * 18000 + ((32 + Wmax + Wmax * 7) + ((Wmax + 1) * 26200 + 26200)) + 7 + 6 ≤
              (16 * SQ) * 10000 := by
            rw [Nat.mul_assoc, Nat.mul_comm 16 (SQ * 10000), Nat.mul_assoc]
            clear dCut dI' dI dCont eI₁ eI₂ eZ₁ eZ₂ hPow hMsq hsq hs0 hC10 h4
            omega
          exact Nat.le_trans hL (Nat.mul_le_mul_left (16 * SQ) h4)
        exact hLin _ ((M + 1) * (M + 1)) _ (Nat.mul_pos (Nat.succ_pos M) (Nat.succ_pos M))
          hMsq hsq hC10) Γ Δ) BCont)
  | _, .eqB, c₁, c₂, _, _, ws₁, ws₂ => by
      intro in₁ in₂ h1 h2 M hM₁ hM₂ e₁ e₂ b₁ b₂ Γ Δ BCont hDef₁ hDef₂ hEq dCont
      have h0a : ws₁ 0 ≤ M := Nat.le_trans (le_maxBitBound ws₁ 0) hM₁
      have h1a : ws₁ 1 ≤ M := Nat.le_trans (le_maxBitBound ws₁ 1) hM₁
      have h0b : ws₂ 0 ≤ M := Nat.le_trans (le_maxBitBound ws₂ 0) hM₂
      have h1b : ws₂ 1 ≤ M := Nat.le_trans (le_maxBitBound ws₂ 1) hM₂
      exact (g0StarB_unitWire_congr (addBvEqFlex c₁ (in₁ 0) (in₁ 1) (h1 0) (h1 1)).wire
        (addBvEqFlex c₂ (in₂ 0) (in₂ 1) (h2 0) (h2 1)).wire b₁ b₂
        (g0StarB_addBvEqFlex_congr (hu₁ := h1 0) (hv₁ := h1 1) (hu₂ := h2 0) (hv₂ := h2 1)
          e₁ e₂ hDef₁ hDef₂ (hEq 0) (hEq 1)) dCont).mono
        (Nat.add_le_add_left (polyCost_mono (by
          simp only [funcCongrPoly, PolyBound.eval, Nat.pow_one]
          omega) Γ Δ) BCont)
  | _, .leB, c₁, c₂, _, _, ws₁, ws₂ => by
      intro in₁ in₂ h1 h2 M hM₁ hM₂ e₁ e₂ b₁ b₂ Γ Δ BCont hDef₁ hDef₂ hEq dCont
      have h0a : ws₁ 0 ≤ M := Nat.le_trans (le_maxBitBound ws₁ 0) hM₁
      have h1a : ws₁ 1 ≤ M := Nat.le_trans (le_maxBitBound ws₁ 1) hM₁
      have h0b : ws₂ 0 ≤ M := Nat.le_trans (le_maxBitBound ws₂ 0) hM₂
      have h1b : ws₂ 1 ≤ M := Nat.le_trans (le_maxBitBound ws₂ 1) hM₂
      exact (g0StarB_unitWire_congr (addBvLeFlex c₁ (in₁ 0) (in₁ 1) (h1 0) (h1 1)).wire
        (addBvLeFlex c₂ (in₂ 0) (in₂ 1) (h2 0) (h2 1)).wire b₁ b₂
        (g0StarB_addBvLeFlex_congr (hu₁ := h1 0) (hv₁ := h1 1) (hu₂ := h2 0) (hv₂ := h2 1)
          e₁ e₂ hDef₁ hDef₂ (hEq 0) (hEq 1)) dCont).mono
        (Nat.add_le_add_left (polyCost_mono (by
          simp only [funcCongrPoly, PolyBound.eval, Nat.pow_one]
          omega) Γ Δ) BCont)
  | _, .comp g hs, c₁, c₂, cTot₁, cTot₂, ws₁, ws₂ => by
      intro in₁ in₂ h1 h2 M hM₁ hM₂ e₁ e₂ b₁ b₂ Γ Δ BCont hDef₁ hDef₂ hEq dCont
      let build₁ : ∀ (j : Fin _) (c' : QCircuit), c₁.LogicExtends c' →
          CWireVec c' (funcOutWidth (hs j) ws₁) :=
        fun j c' he =>
          let hSz := c₁.size_le_of_extends (c₁.extends_of_logicExtends he)
          compileFuncCore (hs j) c' in₁ (fun i r => Nat.lt_of_lt_of_le (h1 i r) hSz)
      let build₂ : ∀ (j : Fin _) (c' : QCircuit), c₂.LogicExtends c' →
          CWireVec c' (funcOutWidth (hs j) ws₂) :=
        fun j c' he =>
          let hSz := c₂.size_le_of_extends (c₂.extends_of_logicExtends he)
          compileFuncCore (hs j) c' in₂ (fun i r => Nat.lt_of_lt_of_le (h2 i r) hSz)
      let rArgs₁ := compileCWireFam c₁ build₁
      let rArgs₂ := compileCWireFam c₂ build₂
      let rOut₁ := compileFunc rArgs₁.circuit g rArgs₁.wires rArgs₁.lt
      let rOut₂ := compileFunc rArgs₂.circuit g rArgs₂.wires rArgs₂.lt
      have eOut₁ : rOut₁.circuit.Extends cTot₁ := e₁
      have eOut₂ : rOut₂.circuit.Extends cTot₂ := e₂
      have eArgs₁ : rArgs₁.circuit.Extends cTot₁ :=
        rArgs₁.circuit.extends_trans (rArgs₁.circuit.extends_of_logicExtends rOut₁.ext) eOut₁
      have eArgs₂ : rArgs₂.circuit.Extends cTot₂ :=
        rArgs₂.circuit.extends_trans (rArgs₂.circuit.extends_of_logicExtends rOut₂.ext) eOut₂
      let M' := (maxPolyFin (fun j => lenPoly (hs j))).eval M
      have hM'₁ : maxBitBound (fun j => funcOutWidth (hs j) ws₁) ≤ M' :=
        maxBitBound_le fun j => Nat.le_trans (funcOutWidth_le_lenPoly (hs j) ws₁)
          (Nat.le_trans ((lenPoly (hs j)).eval_mono hM₁)
            (le_eval_maxPolyFin (fun r => lenPoly (hs r)) j M))
      have hM'₂ : maxBitBound (fun j => funcOutWidth (hs j) ws₂) ≤ M' :=
        maxBitBound_le fun j => Nat.le_trans (funcOutWidth_le_lenPoly (hs j) ws₂)
          (Nat.le_trans ((lenPoly (hs j)).eval_mono hM₂)
            (le_eval_maxPolyFin (fun r => lenPoly (hs r)) j M))
      let KFam := sumFinVec (fun j => Nat.max (funcOutWidth (hs j) ws₁) (funcOutWidth (hs j) ws₂))
      let KOut := Nat.max (funcOutWidth g (fun j => funcOutWidth (hs j) ws₁))
        (funcOutWidth g (fun j => funcOutWidth (hs j) ws₂))
      let dPipe := g0StarB_pipe_ctx
        (K₁ := KFam) (Q₁ := 7 * KFam) (K₂ := KOut) (Q₂ := KOut * 7)
        (Nat.le_of_eq (famEqList_length b₁ b₂ rArgs₁.wires rArgs₂.wires))
        (qListSize_famEqList_le b₁ b₂ rArgs₁.wires rArgs₂.wires)
        (Nat.le_of_eq (accumList_length _ _))
        (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq
          (qSize_bvBitEq (bitVecAtom_circuitBitVec b₁ _) (bitVecAtom_circuitBitVec b₂ _) k)))
        (fun B dB => g0StarB_compileCWireFam_congr build₁ build₂ eArgs₁ eArgs₂
          (fun j => (funcCongrPoly (hs j)).eval M) B
          (fun j c₁' c₂' he₁ he₂ ex₁ ex₂ {Γ'} B' hSub dB' =>
            g0StarB_compileFunc_bvEq_congr (hs j) in₁ in₂ _ _ M hM₁ hM₂ ex₁ ex₂ B'
              (fun φ hφ => hSub φ (hDef₁ φ hφ)) (fun φ hφ => hSub φ (hDef₂ φ hφ))
              (fun i r hr => hSub _ (hEq i r hr)) dB')
          dB)
        (fun B dB => g0StarB_compileFunc_bvEq_congr g rArgs₁.wires rArgs₂.wires rArgs₁.lt rArgs₂.lt
          M' hM'₁ hM'₂ eOut₁ eOut₂ B
          (fun φ hφ => List.mem_append_right _ (hDef₁ φ hφ))
          (fun φ hφ => List.mem_append_right _ (hDef₂ φ hφ))
          (fun j r hr => List.mem_append_left _ (mem_famEqList b₁ b₂ rArgs₁.wires rArgs₂.wires j hr))
          dB)
        dCont
      exact dPipe.mono (Nat.add_le_add_left (polyCost_mono (by
        have hSumA : sumFinVec (fun j => (funcCongrPoly (hs j)).eval M) ≤
            (sumPolyFin (fun j => funcCongrPoly (hs j))).eval M :=
          sumFinVec_le_sumPolyFin _ _ M (fun _ => Nat.le_refl _)
        have hSumW : KFam ≤ (sumPolyFin (fun j => lenPoly (hs j))).eval M :=
          sumFinVec_le_sumPolyFin _ _ M fun j =>
            Nat.max_le.mpr
              ⟨Nat.le_trans (funcOutWidth_le_lenPoly (hs j) ws₁) ((lenPoly (hs j)).eval_mono hM₁),
               Nat.le_trans (funcOutWidth_le_lenPoly (hs j) ws₂) ((lenPoly (hs j)).eval_mono hM₂)⟩
        have hKOutLe : KOut ≤ ((lenPoly g).comp (maxPolyFin (fun j => lenPoly (hs j)))).eval M :=
          Nat.max_le.mpr
            ⟨Nat.le_trans (funcOutWidth_le_lenPoly g _)
              (Nat.le_trans ((lenPoly g).eval_mono hM'₁) (PolyBound.le_eval_comp _ _ M)),
             Nat.le_trans (funcOutWidth_le_lenPoly g _)
              (Nat.le_trans ((lenPoly g).eval_mono hM'₂) (PolyBound.le_eval_comp _ _ M))⟩
        have hGLe : (funcCongrPoly g).eval M' ≤
            ((funcCongrPoly g).comp (maxPolyFin (fun j => lenPoly (hs j)))).eval M :=
          PolyBound.le_eval_comp _ _ M
        simp only [funcCongrPoly]
        let mP := maxPolyFin (fun j => lenPoly (hs j))
        let pArgs := sumPolyFin (fun j => funcCongrPoly (hs j))
        let wSum := sumPolyFin (fun j => lenPoly (hs j))
        let wOut := (lenPoly g).comp mP
        let pG := (funcCongrPoly g).comp mP
        have ha1 := PolyBound.le_eval_add pArgs pG M
        have ha2 := PolyBound.le_eval_add (pArgs.add pG) ((PolyBound.const 16).mul wSum) M
        have ha3 := PolyBound.le_eval_add ((pArgs.add pG).add ((PolyBound.const 16).mul wSum))
          ((PolyBound.const 8).mul wOut) M
        have ha4 := PolyBound.le_eval_add
          (((pArgs.add pG).add ((PolyBound.const 16).mul wSum)).add ((PolyBound.const 8).mul wOut))
          (PolyBound.const 100) M
        dsimp only [mP, pArgs, wSum, wOut, pG] at ha1 ha2 ha3 ha4
        simp only [PolyBound.eval_mul, PolyBound.eval_const] at ha2 ha3 ha4 ⊢
        dsimp only [KFam, KOut, M'] at hSumW hKOutLe hGLe ⊢
        clear dPipe dCont eOut₁ eOut₂ eArgs₁ eArgs₂ mP pArgs wSum wOut pG KFam KOut hM'₁ hM'₂ M'
        omega) Γ Δ) BCont)
  | _, .lrn base step0 step1 bound, c₁, c₂, cTot₁, cTot₂, ws₁, ws₂ => by
      intro in₁ in₂ h1 h2 M hM₁ hM₂ e₁ e₂ b₁ b₂ Γ Δ BCont hDef₁ hDef₂ hEq dCont
      have hWsEq₁ : consBounds (ws₁ 0) (fun i => ws₁ i.succ) = ws₁ := by
        funext i; cases i using Fin.cases <;> rfl
      have hWsEq₂ : consBounds (ws₂ 0) (fun i => ws₂ i.succ) = ws₂ := by
        funext i; cases i using Fin.cases <;> rfl
      have WbdEq₁ : funcOutWidth bound (consBounds (ws₁ 0) (fun i => ws₁ i.succ)) =
          funcOutWidth bound ws₁ := by rw [hWsEq₁]
      have WbdEq₂ : funcOutWidth bound (consBounds (ws₂ 0) (fun i => ws₂ i.succ)) =
          funcOutWidth bound ws₂ := by rw [hWsEq₂]
      let W0a := ws₁ 0
      let W0b := ws₂ 0
      let Wba := funcOutWidth base (fun i => ws₁ i.succ)
      let Wbb := funcOutWidth base (fun i => ws₂ i.succ)
      let Wbda := funcOutWidth bound ws₁
      let Wbdb := funcOutWidth bound ws₂
      let Wouta := Nat.max Wba Wbda
      let Woutb := Nat.max Wbb Wbdb
      let rBase₁ := compileFuncCore base c₁ (fun i => in₁ i.succ) (fun i => h1 i.succ)
      let rBase₂ := compileFuncCore base c₂ (fun i => in₂ i.succ) (fun i => h2 i.succ)
      let h1a := c₁.size_le_of_extends (c₁.extends_of_logicExtends rBase₁.ext)
      let h1b := c₂.size_le_of_extends (c₂.extends_of_logicExtends rBase₂.ext)
      let rZ₁ := addConstFalse rBase₁.circuit
      let rZ₂ := addConstFalse rBase₂.circuit
      let h2a := rBase₁.circuit.size_le_of_extends (rBase₁.circuit.extends_of_logicExtends rZ₁.ext)
      let h2b := rBase₂.circuit.size_le_of_extends (rBase₂.circuit.extends_of_logicExtends rZ₂.ext)
      let eZa := c₁.logicExtends_trans rBase₁.ext rZ₁.ext
      let eZb := c₂.logicExtends_trans rBase₂.ext rZ₂.ext
      let basePad₁ := padWireVec Wouta rBase₁.wires rZ₁.wire
      let basePad₂ := padWireVec Woutb rBase₂.wires rZ₂.wire
      let hBasePad₁ : ∀ j, basePad₁ j < rZ₁.circuit.size :=
        padWireVec_lt Wouta (fun j => Nat.lt_of_lt_of_le (rBase₁.lt j) h2a) rZ₁.lt
      let hBasePad₂ : ∀ j, basePad₂ j < rZ₂.circuit.size :=
        padWireVec_lt Woutb (fun j => Nat.lt_of_lt_of_le (rBase₂.lt j) h2b) rZ₂.lt
      let hxZ₁ : ∀ j, in₁ 0 j < rZ₁.circuit.size := fun j =>
        Nat.lt_of_lt_of_le (h1 0 j) (Nat.le_trans h1a h2a)
      let hxZ₂ : ∀ j, in₂ 0 j < rZ₂.circuit.size := fun j =>
        Nat.lt_of_lt_of_le (h2 0 j) (Nat.le_trans h1b h2b)
      let step0a := fun (c' : QCircuit) (curW : Fin W0a → Nat) (prevW : Fin Wouta → Nat)
          (he : rZ₁.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
          (hp : ∀ j, prevW j < c'.size) =>
        let hSz := c₁.size_le_of_extends (c₁.extends_of_logicExtends (c₁.logicExtends_trans eZa he))
        compileFuncCore step0 c' (consWires curW (consWires prevW (fun i => in₁ i.succ)))
          (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (h1 i.succ j) hSz)))
      let step0b := fun (c' : QCircuit) (curW : Fin W0b → Nat) (prevW : Fin Woutb → Nat)
          (he : rZ₂.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
          (hp : ∀ j, prevW j < c'.size) =>
        let hSz := c₂.size_le_of_extends (c₂.extends_of_logicExtends (c₂.logicExtends_trans eZb he))
        compileFuncCore step0 c' (consWires curW (consWires prevW (fun i => in₂ i.succ)))
          (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (h2 i.succ j) hSz)))
      let step1a := fun (c' : QCircuit) (curW : Fin W0a → Nat) (prevW : Fin Wouta → Nat)
          (he : rZ₁.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
          (hp : ∀ j, prevW j < c'.size) =>
        let hSz := c₁.size_le_of_extends (c₁.extends_of_logicExtends (c₁.logicExtends_trans eZa he))
        compileFuncCore step1 c' (consWires curW (consWires prevW (fun i => in₁ i.succ)))
          (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (h1 i.succ j) hSz)))
      let step1b := fun (c' : QCircuit) (curW : Fin W0b → Nat) (prevW : Fin Woutb → Nat)
          (he : rZ₂.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
          (hp : ∀ j, prevW j < c'.size) =>
        let hSz := c₂.size_le_of_extends (c₂.extends_of_logicExtends (c₂.logicExtends_trans eZb he))
        compileFuncCore step1 c' (consWires curW (consWires prevW (fun i => in₂ i.succ)))
          (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (h2 i.succ j) hSz)))
      let bounda := fun (c' : QCircuit) (curW : Fin W0a → Nat)
          (he : rZ₁.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size) =>
        let hSz := c₁.size_le_of_extends (c₁.extends_of_logicExtends (c₁.logicExtends_trans eZa he))
        let rB := compileFuncCore bound c' (consWires curW (fun i => in₁ i.succ))
          (consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (h1 i.succ j) hSz))
        (⟨rB.circuit, fun j => rB.wires ⟨j.val, by rw [WbdEq₁]; exact j.isLt⟩,
          rB.ext, fun j => rB.lt _⟩ : CWireVec c' Wbda)
      let boundb := fun (c' : QCircuit) (curW : Fin W0b → Nat)
          (he : rZ₂.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size) =>
        let hSz := c₂.size_le_of_extends (c₂.extends_of_logicExtends (c₂.logicExtends_trans eZb he))
        let rB := compileFuncCore bound c' (consWires curW (fun i => in₂ i.succ))
          (consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (h2 i.succ j) hSz))
        (⟨rB.circuit, fun j => rB.wires ⟨j.val, by rw [WbdEq₂]; exact j.isLt⟩,
          rB.ext, fun j => rB.lt _⟩ : CWireVec c' Wbdb)
      let K := Nat.min W0a W0b
      have hKa : K ≤ W0a := Nat.min_le_left W0a W0b
      have hKb : K ≤ W0b := Nat.min_le_right W0a W0b
      have hSubA : W0a - K + K = W0a := Nat.sub_add_cancel hKa
      have hSubB : W0b - K + K = W0b := Nat.sub_add_cancel hKb
      let rEnd₁ := compileLRNLoop rZ₁.circuit (in₁ 0) rZ₁.wire hxZ₁ rZ₁.lt
        step0a step1a bounda (Nat.le_max_right Wba Wbda) basePad₁ hBasePad₁ W0a (Nat.le_refl _)
      let rEnd₂ := compileLRNLoop rZ₂.circuit (in₂ 0) rZ₂.wire hxZ₂ rZ₂.lt
        step0b step1b boundb (Nat.le_max_right Wbb Wbdb) basePad₂ hBasePad₂ W0b (Nat.le_refl _)
      have eEnd₁ : rEnd₁.circuit.Extends cTot₁ := e₁
      have eEnd₂ : rEnd₂.circuit.Extends cTot₂ := e₂
      have hLoopCongr : ∀ {W0 Wout Ws0 Ws1 Wbd : Nat} (c : QCircuit) (xw : Fin W0 → Nat) (zw : Nat)
          (hx : ∀ j, xw j < c.size) (hz : zw < c.size)
          (s0 : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
            c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0)
          (s1 : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
            c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1)
          (bd : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
            c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd)
          (hw : Wbd ≤ Wout) (bs : Fin Wout → Nat) (hbs : ∀ j, bs j < c.size)
          (d₁ d₂ : Nat) (hd₁ : d₁ ≤ W0) (hd₂ : d₂ ≤ W0), d₁ = d₂ →
          compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d₁ hd₁ =
            compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d₂ hd₂ := by
        intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d₁ d₂ _ _ h
        subst h
        rfl
      have hLoopEq₁ : compileLRNLoop rZ₁.circuit (in₁ 0) rZ₁.wire hxZ₁ rZ₁.lt
          step0a step1a bounda (Nat.le_max_right Wba Wbda) basePad₁ hBasePad₁
          (W0a - K + K) (by omega) = rEnd₁ :=
        hLoopCongr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSubA
      have hLoopEq₂ : compileLRNLoop rZ₂.circuit (in₂ 0) rZ₂.wire hxZ₂ rZ₂.lt
          step0b step1b boundb (Nat.le_max_right Wbb Wbdb) basePad₂ hBasePad₂
          (W0b - K + K) (by omega) = rEnd₂ :=
        hLoopCongr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSubB
      have hLoopExt : ∀ {W0 Wout Ws0 Ws1 Wbd : Nat} (c : QCircuit) (xw : Fin W0 → Nat) (zw : Nat)
          (hx : ∀ j, xw j < c.size) (hz : zw < c.size)
          (s0 : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
            c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0)
          (s1 : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
            c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1)
          (bd : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
            c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd)
          (hw : Wbd ≤ Wout) (bs : Fin Wout → Nat) (hbs : ∀ j, bs j < c.size)
          (d₀ : Nat) (hd₀ : d₀ ≤ W0) (d : Nat) (hd : d ≤ W0), d₀ ≤ d →
          (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d₀ hd₀).circuit.Extends
            (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d hd).circuit := by
        intro W0 Wout Ws0 Ws1 Wbd c xw zw hx hz s0 s1 bd hw bs hbs d₀ hd₀ d
        induction d with
        | zero =>
            intro hd hle
            have h0 : d₀ = 0 := by omega
            subst h0
            exact c.extends_refl
        | succ d' ih =>
            intro hd hle
            if hlt : d₀ < d' + 1 then
              let rP := compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d' (by omega)
              exact (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d₀ hd₀).circuit.extends_trans
                (ih (by omega) (by omega))
                (rP.circuit.extends_of_logicExtends
                  (compileLRNStep_extends_prev c xw zw hx hz s0 s1 bd rP (W0 - (d' + 1)) (by omega)))
            else
              have heq : d₀ = d' + 1 := by omega
              subst heq
              exact (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs (d' + 1) hd).circuit.extends_refl
      have eInit₁ : (compileLRNLoop rZ₁.circuit (in₁ 0) rZ₁.wire hxZ₁ rZ₁.lt
          step0a step1a bounda (Nat.le_max_right Wba Wbda) basePad₁ hBasePad₁
          (W0a - K) (Nat.sub_le _ _)).circuit.Extends cTot₁ :=
        (compileLRNLoop rZ₁.circuit (in₁ 0) rZ₁.wire hxZ₁ rZ₁.lt
          step0a step1a bounda (Nat.le_max_right Wba Wbda) basePad₁ hBasePad₁
          (W0a - K) (Nat.sub_le _ _)).circuit.extends_trans
          (hLoopExt _ _ _ _ _ _ _ _ _ _ _ (W0a - K) _ W0a _ (Nat.sub_le _ _)) eEnd₁
      have eInit₂ : (compileLRNLoop rZ₂.circuit (in₂ 0) rZ₂.wire hxZ₂ rZ₂.lt
          step0b step1b boundb (Nat.le_max_right Wbb Wbdb) basePad₂ hBasePad₂
          (W0b - K) (Nat.sub_le _ _)).circuit.Extends cTot₂ :=
        (compileLRNLoop rZ₂.circuit (in₂ 0) rZ₂.wire hxZ₂ rZ₂.lt
          step0b step1b boundb (Nat.le_max_right Wbb Wbdb) basePad₂ hBasePad₂
          (W0b - K) (Nat.sub_le _ _)).circuit.extends_trans
          (hLoopExt _ _ _ _ _ _ _ _ _ _ _ (W0b - K) _ W0b _ (Nat.sub_le _ _)) eEnd₂
      have eZTot₁ : rZ₁.circuit.Extends cTot₁ :=
        rZ₁.circuit.extends_trans (rZ₁.circuit.extends_of_logicExtends rEnd₁.ext) eEnd₁
      have eZTot₂ : rZ₂.circuit.Extends cTot₂ :=
        rZ₂.circuit.extends_trans (rZ₂.circuit.extends_of_logicExtends rEnd₂.ext) eEnd₂
      have eBase₁ : rBase₁.circuit.Extends cTot₁ :=
        rBase₁.circuit.extends_trans (rBase₁.circuit.extends_of_logicExtends rZ₁.ext) eZTot₁
      have eBase₂ : rBase₂.circuit.Extends cTot₂ :=
        rBase₂.circuit.extends_trans (rBase₂.circuit.extends_of_logicExtends rZ₂.ext) eZTot₂
      let lOut := (lenPoly base).max (lenPoly bound)
      let lIn := PolyBound.id.max lOut
      let MStep := lIn.eval M
      have hMRest₁ : maxBitBound (fun i => ws₁ i.succ) ≤ M :=
        maxBitBound_le fun i => Nat.le_trans (le_maxBitBound ws₁ i.succ) hM₁
      have hMRest₂ : maxBitBound (fun i => ws₂ i.succ) ≤ M :=
        maxBitBound_le fun i => Nat.le_trans (le_maxBitBound ws₂ i.succ) hM₂
      have hMBd₁ : maxBitBound (consBounds W0a (fun i => ws₁ i.succ)) ≤ M := by
        rw [hWsEq₁]; exact hM₁
      have hMBd₂ : maxBitBound (consBounds W0b (fun i => ws₂ i.succ)) ≤ M := by
        rw [hWsEq₂]; exact hM₂
      have hWbaLe : Wba ≤ lOut.eval M :=
        Nat.le_trans (funcOutWidth_le_lenPoly base _)
          (Nat.le_trans ((lenPoly base).eval_mono hMRest₁) (PolyBound.le_eval_max_left _ _ M))
      have hWbbLe : Wbb ≤ lOut.eval M :=
        Nat.le_trans (funcOutWidth_le_lenPoly base _)
          (Nat.le_trans ((lenPoly base).eval_mono hMRest₂) (PolyBound.le_eval_max_left _ _ M))
      have hWbdaLe : Wbda ≤ lOut.eval M :=
        Nat.le_trans (funcOutWidth_le_lenPoly bound _)
          (Nat.le_trans ((lenPoly bound).eval_mono hM₁) (PolyBound.le_eval_max_right _ _ M))
      have hWbdbLe : Wbdb ≤ lOut.eval M :=
        Nat.le_trans (funcOutWidth_le_lenPoly bound _)
          (Nat.le_trans ((lenPoly bound).eval_mono hM₂) (PolyBound.le_eval_max_right _ _ M))
      have hWoutaLe : Wouta ≤ lOut.eval M := Nat.max_le.mpr ⟨hWbaLe, hWbdaLe⟩
      have hWoutbLe : Woutb ≤ lOut.eval M := Nat.max_le.mpr ⟨hWbbLe, hWbdbLe⟩
      have hMleIn : M ≤ MStep := by
        have hIdL : M + 1 ≤ MStep := by
          rw [← PolyBound.eval_id M]
          exact PolyBound.le_eval_max_left PolyBound.id lOut M
        omega
      have hOutLeIn : lOut.eval M ≤ MStep := PolyBound.le_eval_max_right PolyBound.id lOut M
      have hMStep₁ : maxBitBound (consBounds W0a (consBounds Wouta (fun i => ws₁ i.succ))) ≤ MStep := by
        rw [maxBitBound_consBounds, maxBitBound_consBounds]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans (Nat.le_trans (le_maxBitBound ws₁ 0) hM₁) hMleIn,
           Nat.max_le.mpr ⟨Nat.le_trans hWoutaLe hOutLeIn, Nat.le_trans hMRest₁ hMleIn⟩⟩
      have hMStep₂ : maxBitBound (consBounds W0b (consBounds Woutb (fun i => ws₂ i.succ))) ≤ MStep := by
        rw [maxBitBound_consBounds, maxBitBound_consBounds]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans (Nat.le_trans (le_maxBitBound ws₂ 0) hM₂) hMleIn,
           Nat.max_le.mpr ⟨Nat.le_trans hWoutbLe hOutLeIn, Nat.le_trans hMRest₂ hMleIn⟩⟩
      let dLock := g0StarB_compileLRNLoop_lockstep
        (Nat.le_max_right Wba Wbda) (Nat.le_max_right Wbb Wbdb) K hKa hKb
        ((funcCongrPoly base).eval M +
          (W0a + Wouta + W0b + Woutb + 4) * (W0a + Wouta + W0b + Woutb + 4) * 180000 + 180000)
        ((funcCongrPoly step0).eval MStep)
        ((funcCongrPoly step1).eval MStep)
        ((funcCongrPoly bound).eval M)
        hDef₁ hDef₂
        (mem_addConstFalse eZTot₁ hDef₁) (mem_addConstFalse eZTot₂ hDef₂) (hEq 0)
        (fun B' dB' => g0StarB_lrnInit_congr eInit₁ eInit₂ ((funcCongrPoly base).eval M) B'
          hDef₁ hDef₂ (mem_addConstFalse eZTot₁ hDef₁) (mem_addConstFalse eZTot₂ hDef₂) (hEq 0)
          (fun {Γ'} B'' hSub dB'' =>
            g0StarB_compileFunc_bvEq_congr base (fun i => in₁ i.succ) (fun i => in₂ i.succ)
              (fun i => h1 i.succ) (fun i => h2 i.succ) M hMRest₁ hMRest₂ eBase₁ eBase₂ B''
              (fun φ hφ => hSub φ (hDef₁ φ hφ)) (fun φ hφ => hSub φ (hDef₂ φ hφ))
              (fun i r hr => hSub _ (hEq i.succ r hr)) dB'')
          dB')
        (fun {_ _ cur₁ cur₂ prev₁ prev₂ _ _ _ _ _ _} ex0a ex0b {_} B' hSub hcEq hpEq dB' =>
          g0StarB_compileFunc_bvEq_congr step0
            (consWires cur₁ (consWires prev₁ (fun i => in₁ i.succ)))
            (consWires cur₂ (consWires prev₂ (fun i => in₂ i.succ))) _ _
            MStep hMStep₁ hMStep₂ ex0a ex0b B'
            (fun φ hφ => hSub φ (hDef₁ φ hφ)) (fun φ hφ => hSub φ (hDef₂ φ hφ))
            (bvBitEq_consWires hcEq (bvBitEq_consWires hpEq
              (fun i r hr => hSub _ (hEq i.succ r hr))))
            dB')
        (fun {_ _ cur₁ cur₂ prev₁ prev₂ _ _ _ _ _ _} ex1a ex1b {_} B' hSub hcEq hpEq dB' =>
          g0StarB_compileFunc_bvEq_congr step1
            (consWires cur₁ (consWires prev₁ (fun i => in₁ i.succ)))
            (consWires cur₂ (consWires prev₂ (fun i => in₂ i.succ))) _ _
            MStep hMStep₁ hMStep₂ ex1a ex1b B'
            (fun φ hφ => hSub φ (hDef₁ φ hφ)) (fun φ hφ => hSub φ (hDef₂ φ hφ))
            (bvBitEq_consWires hcEq (bvBitEq_consWires hpEq
              (fun i r hr => hSub _ (hEq i.succ r hr))))
            dB')
        (fun {_ _ cur₁ cur₂ _ _ _ _} exba exbb {_} B' hSub hcEq dB' =>
          g0StarB_compileFunc_bvEq_congr bound
            (consWires cur₁ (fun i => in₁ i.succ))
            (consWires cur₂ (fun i => in₂ i.succ)) _ _
            M hMBd₁ hMBd₂ exba exbb B'
            (fun φ hφ => hSub φ (hDef₁ φ hφ)) (fun φ hφ => hSub φ (hDef₂ φ hφ))
            (bvBitEq_consWires hcEq (fun i r hr => hSub _ (hEq i.succ r hr)))
            (dB'.castL (by
              dsimp only [bounda, boundb, compileFunc]
              rw [bvEqList_castWidth_eq WbdEq₁.symm WbdEq₂.symm])))
        K (Nat.le_refl K) (by omega) (by omega)
        (hLoopEq₁.symm ▸ eEnd₁) (hLoopEq₂.symm ▸ eEnd₂)
        BCont (dCont.castL (by
          rw [hLoopEq₁, hLoopEq₂]
          rfl))
      refine dLock.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ Δ) BCont)
      let lStep := ((lenPoly step0).max (lenPoly step1)).comp lIn
      let wSum := ((PolyBound.id.add lOut).add lStep).add (PolyBound.const 4)
      let sqCoeff := (PolyBound.const 700).mul (PolyBound.const 10000)
      let sqCost := ((wSum.mul wSum).mul sqCoeff).mul (PolyBound.const 10)
      let pS0 := (funcCongrPoly step0).comp lIn
      let pS1 := (funcCongrPoly step1).comp lIn
      let pBd := funcCongrPoly bound
      let perStep := ((pS0.add pS1).add pBd).add sqCost
      let initCost := ((funcCongrPoly base).add sqCost).add (PolyBound.const 300000)
      have hKId : K ≤ PolyBound.id.eval M := by
        rw [PolyBound.eval_id]
        exact Nat.le_trans hKa (Nat.le_trans (Nat.le_trans (le_maxBitBound ws₁ 0) hM₁) (Nat.le_succ M))
      have hwSumParts : PolyBound.id.eval M + lOut.eval M + lStep.eval M + 5 ≤ wSum.eval M := by
        have h1 := PolyBound.le_eval_add PolyBound.id lOut M
        have h2 := PolyBound.le_eval_add (PolyBound.id.add lOut) lStep M
        have h3 := PolyBound.le_eval_add ((PolyBound.id.add lOut).add lStep) (PolyBound.const 4) M
        simp only [PolyBound.eval_const] at h3
        exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)
          (Nat.le_trans (Nat.add_le_add_right h2 _) h3)
      have h0aW : W0a ≤ wSum.eval M := by
        have h : W0a ≤ PolyBound.id.eval M := by
          rw [PolyBound.eval_id]
          exact Nat.le_trans (Nat.le_trans (le_maxBitBound ws₁ 0) hM₁) (Nat.le_succ M)
        omega
      have h0bW : W0b ≤ wSum.eval M := by
        have h : W0b ≤ PolyBound.id.eval M := by
          rw [PolyBound.eval_id]
          exact Nat.le_trans (Nat.le_trans (le_maxBitBound ws₂ 0) hM₂) (Nat.le_succ M)
        omega
      have hOutaW : Wouta ≤ wSum.eval M := by omega
      have hOutbW : Woutb ≤ wSum.eval M := by omega
      have hS0aLe : funcOutWidth step0 (consBounds W0a (consBounds Wouta (fun i => ws₁ i.succ))) ≤
          lStep.eval M :=
        Nat.le_trans (funcOutWidth_le_lenPoly step0 _)
          (Nat.le_trans ((lenPoly step0).eval_mono hMStep₁)
            (Nat.le_trans (PolyBound.le_eval_max_left _ _ MStep) (PolyBound.le_eval_comp _ _ M)))
      have hS0bLe : funcOutWidth step0 (consBounds W0b (consBounds Woutb (fun i => ws₂ i.succ))) ≤
          lStep.eval M :=
        Nat.le_trans (funcOutWidth_le_lenPoly step0 _)
          (Nat.le_trans ((lenPoly step0).eval_mono hMStep₂)
            (Nat.le_trans (PolyBound.le_eval_max_left _ _ MStep) (PolyBound.le_eval_comp _ _ M)))
      have hS1aLe : funcOutWidth step1 (consBounds W0a (consBounds Wouta (fun i => ws₁ i.succ))) ≤
          lStep.eval M :=
        Nat.le_trans (funcOutWidth_le_lenPoly step1 _)
          (Nat.le_trans ((lenPoly step1).eval_mono hMStep₁)
            (Nat.le_trans (PolyBound.le_eval_max_right _ _ MStep) (PolyBound.le_eval_comp _ _ M)))
      have hS1bLe : funcOutWidth step1 (consBounds W0b (consBounds Woutb (fun i => ws₂ i.succ))) ≤
          lStep.eval M :=
        Nat.le_trans (funcOutWidth_le_lenPoly step1 _)
          (Nat.le_trans ((lenPoly step1).eval_mono hMStep₂)
            (Nat.le_trans (PolyBound.le_eval_max_right _ _ MStep) (PolyBound.le_eval_comp _ _ M)))
      have hSqEq : sqCost.eval M =
          ((wSum.eval M * wSum.eval M) * ((PolyBound.const 700).eval M *
            (PolyBound.const 10000).eval M)) * (PolyBound.const 10).eval M := by
        simp only [sqCost, sqCoeff, PolyBound.eval_mul]
      have hStep1 :
          ((funcCongrPoly base).eval M +
            (W0a + Wouta + W0b + Woutb + 4) * (W0a + Wouta + W0b + Woutb + 4) * 180000 + 180000) +
          K * ((funcCongrPoly step0).eval MStep + (funcCongrPoly step1).eval MStep +
            (funcCongrPoly bound).eval M +
            (W0a + Wouta + funcOutWidth step0 (consBounds W0a (consBounds Wouta (fun i => ws₁ i.succ))) +
              funcOutWidth step1 (consBounds W0a (consBounds Wouta (fun i => ws₁ i.succ))) + Wbda +
              W0b + Woutb + funcOutWidth step0 (consBounds W0b (consBounds Woutb (fun i => ws₂ i.succ))) +
              funcOutWidth step1 (consBounds W0b (consBounds Woutb (fun i => ws₂ i.succ))) + Wbdb + 2) *
            (W0a + Wouta + funcOutWidth step0 (consBounds W0a (consBounds Wouta (fun i => ws₁ i.succ))) +
              funcOutWidth step1 (consBounds W0a (consBounds Wouta (fun i => ws₁ i.succ))) + Wbda +
              W0b + Woutb + funcOutWidth step0 (consBounds W0b (consBounds Woutb (fun i => ws₂ i.succ))) +
              funcOutWidth step1 (consBounds W0b (consBounds Woutb (fun i => ws₂ i.succ))) + Wbdb + 2) *
              410000) ≤
          ((funcCongrPoly base).eval M + sqCost.eval M + 300001) +
            PolyBound.id.eval M * ((funcCongrPoly step0).eval MStep +
              (funcCongrPoly step1).eval MStep + (funcCongrPoly bound).eval M + sqCost.eval M) :=
        lrn_congr_poly_arith W0a Wouta _ _ Wbda W0b Woutb _ _ Wbdb K
          ((funcCongrPoly base).eval M) ((funcCongrPoly step0).eval MStep)
          ((funcCongrPoly step1).eval MStep) ((funcCongrPoly bound).eval M)
          (wSum.eval M) (PolyBound.id.eval M) (sqCost.eval M)
          ((PolyBound.const 700).eval M) ((PolyBound.const 10000).eval M)
          ((PolyBound.const 10).eval M)
          hKId h0aW h0bW hOutaW hOutbW
          (by omega) (by omega) (by omega) (by omega)
          (Nat.le_max_right Wba Wbda) (Nat.le_max_right Wbb Wbdb)
          (by omega)
          (by simp only [PolyBound.eval_const]; omega)
          (by simp only [PolyBound.eval_const]; omega)
          (by simp only [PolyBound.eval_const]; omega)
          (Nat.le_of_eq hSqEq.symm)
      have hS0Comp : (funcCongrPoly step0).eval MStep ≤ pS0.eval M := PolyBound.le_eval_comp _ _ M
      have hS1Comp : (funcCongrPoly step1).eval MStep ≤ pS1.eval M := PolyBound.le_eval_comp _ _ M
      have hInitPoly : (funcCongrPoly base).eval M + sqCost.eval M + 300001 ≤ initCost.eval M := by
        have h1 := PolyBound.le_eval_add (funcCongrPoly base) sqCost M
        have h2 := PolyBound.le_eval_add ((funcCongrPoly base).add sqCost) (PolyBound.const 300000) M
        simp only [PolyBound.eval_const] at h2
        exact Nat.le_trans (Nat.add_le_add_right h1 300001) h2
      have hPerPoly : (funcCongrPoly step0).eval MStep + (funcCongrPoly step1).eval MStep +
          (funcCongrPoly bound).eval M + sqCost.eval M ≤ perStep.eval M := by
        have h1 := PolyBound.le_eval_add pS0 pS1 M
        have h2 := PolyBound.le_eval_add (pS0.add pS1) pBd M
        have h3 := PolyBound.le_eval_add ((pS0.add pS1).add pBd) sqCost M
        exact Nat.le_trans
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hS0Comp hS1Comp) _) _)
          (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)
            (Nat.le_trans (Nat.add_le_add_right h2 _) h3))
      have hTop : initCost.eval M + PolyBound.id.eval M * perStep.eval M ≤
          (initCost.add (PolyBound.id.mul perStep)).eval M := by
        rw [← PolyBound.eval_mul]
        exact PolyBound.le_eval_add initCost (PolyBound.id.mul perStep) M
      exact Nat.le_trans hStep1
        (Nat.le_trans (Nat.add_le_add hInitPoly (Nat.mul_le_mul_left _ hPerPoly)) hTop)
  | _, .oracleF hb, _, _, _, _, _, _ => nomatch hb
  | _, .oracleG hb, _, _, _, _, _, _ => nomatch hb

/-- Every wire of `addInputVec c v` satisfies `bvBitEq (circuitBitVec b w) v k ∈ Γ` for `k < max W W`. -/
theorem mem_bvBitEq_addInputVec {W : Nat} {c cTot : QCircuit} (v : BitVecQ W)
    (hExt : (addInputVec c v).circuit.Extends cTot) {b : Nat} {Γ : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) :
    ∀ k < Nat.max W W, bvBitEq (circuitBitVec b (addInputVec c v).wires) v k ∈ Γ := by
  intro k hk
  have hkW : k < W := by simpa only [Nat.max_self] using hk
  have hm := mem_addInputVec v hExt hDef ⟨k, hkW⟩
  simpa only [bvBitEq, bitAt, hkW, ↓reduceDIte, circuitBitVec] using hm

/-- Mixed-width bit-vector congruence for `addInputVec` in continuation style. -/
def g0StarB_addInputVec_congr {W₁ W₂ : Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
    {v₁ : BitVecQ W₁} {v₂ : BitVecQ W₂}
    (hv₁ : BitVecAtom v₁) (hv₂ : BitVecAtom v₂)
    (e₁ : (addInputVec c₁ v₁).circuit.Extends cTot₁)
    (e₂ : (addInputVec c₂ v₂).circuit.Extends cTot₂)
    {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ)
    (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hEq : ∀ k < Nat.max W₁ W₂, bvBitEq v₁ v₂ k ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b₁ (addInputVec c₁ v₁).wires)
        (circuitBitVec b₂ (addInputVec c₂ v₂).wires) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (Nat.max W₁ W₂ * 5800 + 5800) Γ Δ) := by
  let w₁ := circuitBitVec b₁ (addInputVec c₁ v₁).wires
  let w₂ := circuitBitVec b₂ (addInputVec c₂ v₂).wires
  have hw₁ : BitVecAtom w₁ := bitVecAtom_circuitBitVec b₁ _
  have hw₂ : BitVecAtom w₂ := bitVecAtom_circuitBitVec b₂ _
  have hm₁ := mem_bvBitEq_addInputVec v₁ e₁ hDef₁
  have hm₂ := mem_bvBitEq_addInputVec v₂ e₂ hDef₂
  exact (g0StarBAccumCuts (bvBitEq w₁ w₂) (isQFree_bvBitEq hw₁ hw₂) 5750 7 BCont (Nat.max W₁ W₂)
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hw₁ hw₂ k))
    (fun k _ => by
      let Γk := accumList (bvBitEq w₁ w₂) k ++ Γ
      let goal := bvBitEq w₁ w₂ k
      have d1 := g0StarB_bvBitEq_any hw₁ hv₁ Γk (goal :: Δ)
        (fun j hj => List.mem_append_right _ (hm₁ j hj)) k
      have d2 := g0StarB_bvBitEq_any hv₁ hv₂ (bvBitEq w₁ v₁ k :: Γk) (goal :: Δ)
        (fun j hj => List.mem_cons_of_mem _ (List.mem_append_right _ (hEq j hj))) k
      have d3 := g0StarB_bvBitEq_any hw₂ hv₂
        (bvBitEq v₁ v₂ k :: bvBitEq w₁ v₁ k :: Γk) (goal :: Δ)
        (fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (hm₂ j hj)))) k
      have d4 := g0StarBRuleR (k := 4) ![bitAt w₁ k, bitAt v₁ k, bitAt v₂ k, bitAt w₂ k]
        (fun r => by
          fin_cases r
          · exact isQFree_bitAt hw₁ k
          · exact isQFree_bitAt hv₁ k
          · exact isQFree_bitAt hv₂ k
          · exact isQFree_bitAt hw₂ k)
        [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 1) (.var 2),
         BoolForm.iff (.var 3) (.var 2)]
        (BoolForm.iff (.var 0) (.var 3))
        (bvBitEq w₂ v₂ k :: bvBitEq v₁ v₂ k :: bvBitEq w₁ v₁ k :: Γk) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_self)
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r
          · exact Nat.le_of_eq (qSize_bitAt hw₁ k)
          · exact Nat.le_of_eq (qSize_bitAt hv₁ k)
          · exact Nat.le_of_eq (qSize_bitAt hv₂ k)
          · exact Nat.le_of_eq (qSize_bitAt hw₂ k))
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
      have c3 := g0StarBCut (bvBitEq w₂ v₂ k) 7 (isQFree_bvBitEq hw₂ hv₂ k)
        (Nat.le_of_eq (qSize_bvBitEq hw₂ hv₂ k)) d3 (d4.castRPoly rfl)
      have c2 := g0StarBCut (bvBitEq v₁ v₂ k) 7 (isQFree_bvBitEq hv₁ hv₂ k)
        (Nat.le_of_eq (qSize_bvBitEq hv₁ hv₂ k)) d2 c3
      have c1 := g0StarBCut (bvBitEq w₁ v₁ k) 7 (isQFree_bvBitEq hw₁ hv₁ k)
        (Nat.le_of_eq (qSize_bvBitEq hw₁ hv₁ k)) d1 c2
      exact (c1.dropRPoly (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq hw₁ hw₂ k))).mono
        (polyCost_mono (by decide) Γk Δ))
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by omega) Γ Δ) BCont)

/-- Sequential mixed-width congruence for `compileTermFam` in continuation style. -/
def g0StarB_compileTermFam_congr :
    ∀ {m : Nat} {outWs₁ outWs₂ : Fin m → Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
      (s₁ : ∀ (j : Fin m) (c' : QCircuit), TermCWireVec c' (outWs₁ j))
      (s₂ : ∀ (j : Fin m) (c' : QCircuit), TermCWireVec c' (outWs₂ j))
      (_e₁ : (compileTermFam c₁ s₁).circuit.Extends cTot₁)
      (_e₂ : (compileTermFam c₂ s₂).circuit.Extends cTot₂)
      (stepPs : Fin m → Nat) {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat)
      (_hStep : ∀ (j : Fin m) (c₁' c₂' : QCircuit),
        (s₁ j c₁').circuit.Extends cTot₁ → (s₂ j c₂').circuit.Extends cTot₂ →
        ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
          GStarBounded 0
            (bvEqList (circuitBitVec b₁ (s₁ j c₁').wires)
              (circuitBitVec b₂ (s₂ j c₂').wires) ++ Γ') Δ B' →
          GStarBounded 0 Γ' Δ (B' + polyCost (stepPs j) Γ' Δ))
      (_dCont : GStarBounded 0
        (famEqList b₁ b₂ (compileTermFam c₁ s₁).wires (compileTermFam c₂ s₂).wires ++ Γ)
        Δ BCont),
      GStarBounded 0 Γ Δ
        (BCont + polyCost
          (sumFinVec stepPs + 8 * sumFinVec (fun j => Nat.max (outWs₁ j) (outWs₂ j))) Γ Δ)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, BCont, _, dCont =>
      dCont.mono (Nat.le_add_right BCont _)
  | k + 1, outWs₁, outWs₂, c₁, c₂, cTot₁, cTot₂, s₁, s₂, e₁, e₂, stepPs, b₁, b₂, Γ, Δ, BCont,
      hStep, dCont => by
      dsimp only [compileTermFam] at e₁ e₂ dCont
      let r0₁ := s₁ 0 c₁
      let r0₂ := s₂ 0 c₂
      let sRest₁ : ∀ (i : Fin k) (c' : QCircuit), TermCWireVec c' (outWs₁ i.succ) :=
        fun i c' => s₁ i.succ c'
      let sRest₂ : ∀ (i : Fin k) (c' : QCircuit), TermCWireVec c' (outWs₂ i.succ) :=
        fun i c' => s₂ i.succ c'
      let rRest₁ := compileTermFam r0₁.circuit sRest₁
      let rRest₂ := compileTermFam r0₂.circuit sRest₂
      have e0₁ : r0₁.circuit.Extends cTot₁ := r0₁.circuit.extends_trans rRest₁.ext e₁
      have e0₂ : r0₂.circuit.Extends cTot₂ := r0₂.circuit.extends_trans rRest₂.ext e₂
      let E0 := bvEqList (circuitBitVec b₁ r0₁.wires) (circuitBitVec b₂ r0₂.wires)
      have hFamEq : famEqList b₁ b₂
            (fun j => Fin.cases (motive := fun r => Fin _ → Nat) r0₁.wires rRest₁.wires j)
            (fun j => Fin.cases (motive := fun r => Fin _ → Nat) r0₂.wires rRest₂.wires j) ++ Γ =
          famEqList b₁ b₂ rRest₁.wires rRest₂.wires ++ (E0 ++ Γ) := by
        simp only [famEqList, Fin.cases_zero, Fin.cases_succ, List.append_assoc, E0]
      let dRest := g0StarB_compileTermFam_congr sRest₁ sRest₂ e₁ e₂ (fun i : Fin k => stepPs i.succ)
        (Γ := E0 ++ Γ) (Δ := Δ) BCont
        (fun (i : Fin k) c₁' c₂' hE₁ hE₂ {Γ'} B' hSub dB =>
          hStep i.succ c₁' c₂' hE₁ hE₂ B'
            (fun a ha => hSub a (List.mem_append_right _ ha)) dB)
        (dCont.castL hFamEq)
      exact (g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ r0₁.wires)
        (bitVecAtom_circuitBitVec b₂ r0₂.wires)
        (fun B dB => hStep 0 c₁ c₂ e0₁ e0₂ B (fun _ h => h) dB)
        dRest).mono (by
          apply Nat.add_le_add_left
          dsimp only [sumFinVec]
          exact polyCost_mono (by omega) Γ Δ)

/-- Constructive polynomial `polyCost` envelope for mixed-width `compileTerm` congruence. -/
def termCongrPoly {ctx : Nat} : PV1Term false ctx → PolyBound
  | .var _ => ⟨5800, 1, by decide⟩
  | .app f args =>
      let mP := maxPolyFin (fun j => termBitPoly (args j))
      let pArgs := sumPolyFin (fun j => termCongrPoly (args j))
      let wSum := sumPolyFin (fun j => termBitPoly (args j))
      let wOut := (lenPoly f).comp mP
      let pF := (funcCongrPoly f).comp mP
      (((pArgs.add pF).add ((PolyBound.const 16).mul wSum)).add
        ((PolyBound.const 8).mul wOut)).add (PolyBound.const 100)

/-- **Mixed-Width `compileTerm` Congruence (`g0StarB_compileTerm_bvEq_congr`):**
For any pure `PV₁` term `t : PV1Term false ctx` and atomic bit-vector environments `env₁, env₂`
whose bit-widths are bounded by `M`, bitwise equality `bvBitEq (env₁ i) (env₂ i)` in `Γ` yields
`bvEqList` of `(compileTerm c₁ m₁ env₁ t).wires` and `(compileTerm c₂ m₂ env₂ t).wires` in `G_0^*`. -/
def g0StarB_compileTerm_bvEq_congr {ctx : Nat} (t : PV1Term false ctx) :
    ∀ {c₁ c₂ cTot₁ cTot₂ : QCircuit}
      {m₁ m₂ : Fin ctx → Nat}
      (env₁ : ∀ i : Fin ctx, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx, BitVecQ (m₂ i))
      (_hA₁ : ∀ i, BitVecAtom (env₁ i)) (_hA₂ : ∀ i, BitVecAtom (env₂ i))
      (M : Nat) (_hM₁ : maxBitBound m₁ ≤ M) (_hM₂ : maxBitBound m₂ ≤ M)
      (_e₁ : (compileTerm c₁ m₁ env₁ t).circuit.Extends cTot₁)
      (_e₂ : (compileTerm c₂ m₂ env₂ t).circuit.Extends cTot₂)
      {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat)
      (_hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ)
      (_hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
      (_hEq : ∀ (i : Fin ctx) (k : Nat), k < Nat.max (m₁ i) (m₂ i) →
        bvBitEq (env₁ i) (env₂ i) k ∈ Γ)
      (_dCont : GStarBounded 0
        (bvEqList (circuitBitVec b₁ (compileTerm c₁ m₁ env₁ t).wires)
          (circuitBitVec b₂ (compileTerm c₂ m₂ env₂ t).wires) ++ Γ) Δ BCont),
      GStarBounded 0 Γ Δ (BCont + polyCost ((termCongrPoly t).eval M) Γ Δ) :=
  fun {c₁ c₂ cTot₁ cTot₂ m₁ m₂} => match t with
  | .var i => by
      intro env₁ env₂ hA₁ hA₂ M hM₁ hM₂ e₁ e₂ b₁ b₂ Γ Δ BCont hDef₁ hDef₂ hEq dCont
      have hw₁ : m₁ i ≤ M := Nat.le_trans (le_maxBitBound m₁ i) hM₁
      have hw₂ : m₂ i ≤ M := Nat.le_trans (le_maxBitBound m₂ i) hM₂
      exact (g0StarB_addInputVec_congr (hA₁ i) (hA₂ i) e₁ e₂ BCont hDef₁ hDef₂ (hEq i) dCont).mono
        (Nat.add_le_add_left (polyCost_mono (by
          simp only [termCongrPoly, PolyBound.eval, Nat.pow_one]
          have hm : Nat.max (m₁ i) (m₂ i) ≤ M := Nat.max_le.mpr ⟨hw₁, hw₂⟩
          omega) Γ Δ) BCont)
  | .app f args => by
      intro env₁ env₂ hA₁ hA₂ M hM₁ hM₂ e₁ e₂ b₁ b₂ Γ Δ BCont hDef₁ hDef₂ hEq dCont
      dsimp only [compileTerm] at e₁ e₂ dCont
      let rArgs₁ := compileTermFam c₁ (fun j c' => compileTerm c' m₁ env₁ (args j))
      let rArgs₂ := compileTermFam c₂ (fun j c' => compileTerm c' m₂ env₂ (args j))
      let rOut₁ := compileFunc rArgs₁.circuit f rArgs₁.wires rArgs₁.lt
      let rOut₂ := compileFunc rArgs₂.circuit f rArgs₂.wires rArgs₂.lt
      have eOut₁ : rOut₁.circuit.Extends cTot₁ := e₁
      have eOut₂ : rOut₂.circuit.Extends cTot₂ := e₂
      have eArgs₁ : rArgs₁.circuit.Extends cTot₁ :=
        rArgs₁.circuit.extends_trans (rArgs₁.circuit.extends_of_logicExtends rOut₁.ext) eOut₁
      have eArgs₂ : rArgs₂.circuit.Extends cTot₂ :=
        rArgs₂.circuit.extends_trans (rArgs₂.circuit.extends_of_logicExtends rOut₂.ext) eOut₂
      let M' := (maxPolyFin (fun j => termBitPoly (args j))).eval M
      have hM'₁ : maxBitBound (fun j => termWidth m₁ (args j)) ≤ M' :=
        maxBitBound_le fun j => Nat.le_trans (termWidth_le_poly m₁ (args j))
          (Nat.le_trans ((termBitPoly (args j)).eval_mono hM₁)
            (le_eval_maxPolyFin (fun r => termBitPoly (args r)) j M))
      have hM'₂ : maxBitBound (fun j => termWidth m₂ (args j)) ≤ M' :=
        maxBitBound_le fun j => Nat.le_trans (termWidth_le_poly m₂ (args j))
          (Nat.le_trans ((termBitPoly (args j)).eval_mono hM₂)
            (le_eval_maxPolyFin (fun r => termBitPoly (args r)) j M))
      let KFam := sumFinVec (fun j => Nat.max (termWidth m₁ (args j)) (termWidth m₂ (args j)))
      let KOut := Nat.max (funcOutWidth f (fun j => termWidth m₁ (args j)))
        (funcOutWidth f (fun j => termWidth m₂ (args j)))
      let dPipe := g0StarB_pipe_ctx
        (K₁ := KFam) (Q₁ := 7 * KFam) (K₂ := KOut) (Q₂ := KOut * 7)
        (Nat.le_of_eq (famEqList_length b₁ b₂ rArgs₁.wires rArgs₂.wires))
        (qListSize_famEqList_le b₁ b₂ rArgs₁.wires rArgs₂.wires)
        (Nat.le_of_eq (accumList_length _ _))
        (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq
          (qSize_bvBitEq (bitVecAtom_circuitBitVec b₁ _) (bitVecAtom_circuitBitVec b₂ _) k)))
        (fun B dB => g0StarB_compileTermFam_congr
          (fun j c' => compileTerm c' m₁ env₁ (args j))
          (fun j c' => compileTerm c' m₂ env₂ (args j))
          eArgs₁ eArgs₂ (fun j => (termCongrPoly (args j)).eval M) B
          (fun j c₁' c₂' ex₁ ex₂ {Γ'} B' hSub dB' =>
            g0StarB_compileTerm_bvEq_congr (args j) env₁ env₂ hA₁ hA₂ M hM₁ hM₂ ex₁ ex₂ B'
              (fun φ hφ => hSub φ (hDef₁ φ hφ)) (fun φ hφ => hSub φ (hDef₂ φ hφ))
              (fun i r hr => hSub _ (hEq i r hr)) dB')
          dB)
        (fun B dB => g0StarB_compileFunc_bvEq_congr f rArgs₁.wires rArgs₂.wires rArgs₁.lt rArgs₂.lt
          M' hM'₁ hM'₂ eOut₁ eOut₂ B
          (fun φ hφ => List.mem_append_right _ (hDef₁ φ hφ))
          (fun φ hφ => List.mem_append_right _ (hDef₂ φ hφ))
          (fun j r hr => List.mem_append_left _ (mem_famEqList b₁ b₂ rArgs₁.wires rArgs₂.wires j hr))
          dB)
        dCont
      exact dPipe.mono (Nat.add_le_add_left (polyCost_mono (by
        have hSumA : sumFinVec (fun j => (termCongrPoly (args j)).eval M) ≤
            (sumPolyFin (fun j => termCongrPoly (args j))).eval M :=
          sumFinVec_le_sumPolyFin _ _ M (fun _ => Nat.le_refl _)
        have hSumW : KFam ≤ (sumPolyFin (fun j => termBitPoly (args j))).eval M :=
          sumFinVec_le_sumPolyFin _ _ M fun j =>
            Nat.max_le.mpr
              ⟨Nat.le_trans (termWidth_le_poly m₁ (args j)) ((termBitPoly (args j)).eval_mono hM₁),
               Nat.le_trans (termWidth_le_poly m₂ (args j)) ((termBitPoly (args j)).eval_mono hM₂)⟩
        have hKOutLe : KOut ≤ ((lenPoly f).comp (maxPolyFin (fun j => termBitPoly (args j)))).eval M :=
          Nat.max_le.mpr
            ⟨Nat.le_trans (funcOutWidth_le_lenPoly f _)
              (Nat.le_trans ((lenPoly f).eval_mono hM'₁) (PolyBound.le_eval_comp _ _ M)),
             Nat.le_trans (funcOutWidth_le_lenPoly f _)
              (Nat.le_trans ((lenPoly f).eval_mono hM'₂) (PolyBound.le_eval_comp _ _ M))⟩
        have hFLe : (funcCongrPoly f).eval M' ≤
            ((funcCongrPoly f).comp (maxPolyFin (fun j => termBitPoly (args j)))).eval M :=
          PolyBound.le_eval_comp _ _ M
        simp only [termCongrPoly]
        let mP := maxPolyFin (fun j => termBitPoly (args j))
        let pArgs := sumPolyFin (fun j => termCongrPoly (args j))
        let wSum := sumPolyFin (fun j => termBitPoly (args j))
        let wOut := (lenPoly f).comp mP
        let pF := (funcCongrPoly f).comp mP
        have ha1 := PolyBound.le_eval_add pArgs pF M
        have ha2 := PolyBound.le_eval_add (pArgs.add pF) ((PolyBound.const 16).mul wSum) M
        have ha3 := PolyBound.le_eval_add ((pArgs.add pF).add ((PolyBound.const 16).mul wSum))
          ((PolyBound.const 8).mul wOut) M
        have ha4 := PolyBound.le_eval_add
          (((pArgs.add pF).add ((PolyBound.const 16).mul wSum)).add ((PolyBound.const 8).mul wOut))
          (PolyBound.const 100) M
        dsimp only [mP, pArgs, wSum, wOut, pF] at ha1 ha2 ha3 ha4
        simp only [PolyBound.eval_mul, PolyBound.eval_const] at ha2 ha3 ha4 ⊢
        dsimp only [KFam, KOut, M'] at hSumW hKOutLe hFLe ⊢
        clear dPipe dCont eOut₁ eOut₂ eArgs₁ eArgs₂ rOut₁ rOut₂ rArgs₁ rArgs₂
          mP pArgs wSum wOut pF KFam KOut hM'₁ hM'₂ M'
        omega) Γ Δ) BCont)

/-- Exact commutation of `termWidth` with simultaneous term substitution `PV1Term.subst`. -/
@[simp] theorem termWidth_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (m₂ : Fin ctx₂ → Nat) :
    ∀ t : PV1Term false ctx₁,
      termWidth m₂ (t.subst σ) = termWidth (fun i => termWidth m₂ (σ i)) t
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.subst, termWidth]
      congr 1; funext j; exact termWidth_subst σ m₂ (args j)

/-- Constructive polynomial `polyCost` envelope for `g0StarB_compileTerm_subst_bvEq`. -/
def termSubstPoly {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound) :
    PV1Term false ctx₁ → PolyBound
  | .var i =>
      (pσ.add ((PolyBound.const 8000).mul ((termBitPoly (σ i)).add PolyBound.id))).add
        (PolyBound.const 8000)
  | .app f args =>
      let argBit : Fin _ → PolyBound :=
        fun j => (termBitPoly ((args j).subst σ)).max (termBitPoly (args j))
      let mP := maxPolyFin argBit
      let pArgs := sumPolyFin (fun j => termSubstPoly σ pσ (args j))
      let wSum := sumPolyFin argBit
      let wOut := (lenPoly f).comp mP
      let pF := (funcCongrPoly f).comp mP
      (((pArgs.add pF).add ((PolyBound.const 16).mul wSum)).add
        ((PolyBound.const 8).mul wOut)).add (PolyBound.const 100)

/-- **Simultaneous Term Substitution Equivalence (`g0StarB_compileTerm_subst_bvEq`):**
Compiles `t.subst σ` over `(m₂, env₂)` and `t` over `(m₁, env₁)` and proves their wire vectors
bitwise equal in `G_0^*` whenever each `σ i` agrees bitwise with `env₁ i`. -/
def g0StarB_compileTerm_subst_bvEq {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound) (t : PV1Term false ctx₁) :
    ∀ {c₁ c₂ cTot₁ cTot₂ : QCircuit}
      {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
      (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
      (_hA₁ : ∀ i, BitVecAtom (env₁ i)) (_hA₂ : ∀ i, BitVecAtom (env₂ i))
      (M : Nat) (_hM₁ : maxBitBound m₁ ≤ M) (_hM₂ : maxBitBound m₂ ≤ M)
      (_e₁ : (compileTerm c₁ m₂ env₂ (t.subst σ)).circuit.Extends cTot₁)
      (_e₂ : (compileTerm c₂ m₁ env₁ t).circuit.Extends cTot₂)
      {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat)
      (_hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ)
      (_hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
      (_hσ : ∀ (i : Fin ctx₁) (c₁' : QCircuit)
        (_ex₁ : (compileTerm c₁' m₂ env₂ (σ i)).circuit.Extends cTot₁)
        {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
          GStarBounded 0
            (bvEqList (circuitBitVec b₁ (compileTerm c₁' m₂ env₂ (σ i)).wires) (env₁ i) ++ Γ') Δ B' →
          GStarBounded 0 Γ' Δ (B' + polyCost (pσ.eval M) Γ' Δ))
      (_dCont : GStarBounded 0
        (bvEqList (circuitBitVec b₁ (compileTerm c₁ m₂ env₂ (t.subst σ)).wires)
          (circuitBitVec b₂ (compileTerm c₂ m₁ env₁ t).wires) ++ Γ) Δ BCont),
      GStarBounded 0 Γ Δ (BCont + polyCost ((termSubstPoly σ pσ t).eval M) Γ Δ) :=
  fun {c₁ c₂ cTot₁ cTot₂ m₁ m₂} => match t with
  | .var i => by
      intro env₁ env₂ hA₁ _ M hM₁ hM₂ e₁ e₂ b₁ b₂ Γ Δ BCont _ hDef₂ hσ dCont
      let w₁ := circuitBitVec b₁ (compileTerm c₁ m₂ env₂ (σ i)).wires
      let w₂ := circuitBitVec b₂ (addInputVec c₂ (env₁ i)).wires
      have hw₁ : BitVecAtom w₁ := bitVecAtom_circuitBitVec b₁ _
      have hw₂ : BitVecAtom w₂ := bitVecAtom_circuitBitVec b₂ _
      have hm₂ := mem_bvBitEq_addInputVec (env₁ i) e₂ hDef₂
      let dChain := g0StarB_chain_bvEq hw₁ (hA₁ i) hw₂
        (fun {_} B hSub dB => hσ i c₁ e₁ B hSub dB)
        (fun {Γ'} B hSub dB =>
          g0StarB_bvEq_symm hw₂ (hA₁ i) Γ' Δ B (fun k hk => hSub _ (hm₂ k hk)) dB)
        dCont
      exact dChain.mono (Nat.add_le_add_left (polyCost_mono (by
        have hW₁ : termWidth m₂ (σ i) ≤ (termBitPoly (σ i)).eval M :=
          Nat.le_trans (termWidth_le_poly m₂ (σ i)) ((termBitPoly (σ i)).eval_mono hM₂)
        have hW₂ : m₁ i ≤ PolyBound.id.eval M := by
          rw [PolyBound.eval_id]
          exact Nat.le_trans (Nat.le_trans (le_maxBitBound m₁ i) hM₁) (Nat.le_succ M)
        have hSelf : Nat.max (m₁ i) (m₁ i) = m₁ i := Nat.max_self _
        have hMax : Nat.max (termWidth m₂ (σ i)) (m₁ i) ≤
            (termBitPoly (σ i)).eval M + PolyBound.id.eval M :=
          Nat.max_le.mpr ⟨by omega, by omega⟩
        simp only [termSubstPoly]
        let tB := (termBitPoly (σ i)).add PolyBound.id
        have ha0 := PolyBound.le_eval_add (termBitPoly (σ i)) PolyBound.id M
        have ha1 := PolyBound.le_eval_add pσ ((PolyBound.const 8000).mul tB) M
        have ha2 := PolyBound.le_eval_add (pσ.add ((PolyBound.const 8000).mul tB))
          (PolyBound.const 8000) M
        dsimp only [tB] at ha0 ha1 ha2
        simp only [PolyBound.eval_mul, PolyBound.eval_const] at ha1 ha2
        clear dChain dCont hσ hm₂ e₁ e₂ hw₁ hw₂ w₁ w₂
        omega) Γ Δ) BCont)
  | .app f args => by
      intro env₁ env₂ hA₁ hA₂ M hM₁ hM₂ e₁ e₂ b₁ b₂ Γ Δ BCont hDef₁ hDef₂ hσ dCont
      dsimp only [PV1Term.subst, compileTerm] at e₁ e₂ dCont
      let rArgs₁ := compileTermFam c₁ (fun j c' => compileTerm c' m₂ env₂ ((args j).subst σ))
      let rArgs₂ := compileTermFam c₂ (fun j c' => compileTerm c' m₁ env₁ (args j))
      let rOut₁ := compileFunc rArgs₁.circuit f rArgs₁.wires rArgs₁.lt
      let rOut₂ := compileFunc rArgs₂.circuit f rArgs₂.wires rArgs₂.lt
      have eOut₁ : rOut₁.circuit.Extends cTot₁ := e₁
      have eOut₂ : rOut₂.circuit.Extends cTot₂ := e₂
      have eArgs₁ : rArgs₁.circuit.Extends cTot₁ :=
        rArgs₁.circuit.extends_trans (rArgs₁.circuit.extends_of_logicExtends rOut₁.ext) eOut₁
      have eArgs₂ : rArgs₂.circuit.Extends cTot₂ :=
        rArgs₂.circuit.extends_trans (rArgs₂.circuit.extends_of_logicExtends rOut₂.ext) eOut₂
      let argBit : Fin _ → PolyBound :=
        fun j => (termBitPoly ((args j).subst σ)).max (termBitPoly (args j))
      let M' := (maxPolyFin argBit).eval M
      have hM'₁ : maxBitBound (fun j => termWidth m₂ ((args j).subst σ)) ≤ M' :=
        maxBitBound_le fun j => Nat.le_trans (termWidth_le_poly m₂ ((args j).subst σ))
          (Nat.le_trans ((termBitPoly ((args j).subst σ)).eval_mono hM₂)
            (Nat.le_trans (PolyBound.le_eval_max_left _ _ M) (le_eval_maxPolyFin argBit j M)))
      have hM'₂ : maxBitBound (fun j => termWidth m₁ (args j)) ≤ M' :=
        maxBitBound_le fun j => Nat.le_trans (termWidth_le_poly m₁ (args j))
          (Nat.le_trans ((termBitPoly (args j)).eval_mono hM₁)
            (Nat.le_trans (PolyBound.le_eval_max_right _ _ M) (le_eval_maxPolyFin argBit j M)))
      let KFam := sumFinVec (fun j => Nat.max (termWidth m₂ ((args j).subst σ)) (termWidth m₁ (args j)))
      let KOut := Nat.max (funcOutWidth f (fun j => termWidth m₂ ((args j).subst σ)))
        (funcOutWidth f (fun j => termWidth m₁ (args j)))
      let dPipe := g0StarB_pipe_ctx
        (K₁ := KFam) (Q₁ := 7 * KFam) (K₂ := KOut) (Q₂ := KOut * 7)
        (Nat.le_of_eq (famEqList_length b₁ b₂ rArgs₁.wires rArgs₂.wires))
        (qListSize_famEqList_le b₁ b₂ rArgs₁.wires rArgs₂.wires)
        (Nat.le_of_eq (accumList_length _ _))
        (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq
          (qSize_bvBitEq (bitVecAtom_circuitBitVec b₁ _) (bitVecAtom_circuitBitVec b₂ _) k)))
        (fun B dB => g0StarB_compileTermFam_congr
          (fun j c' => compileTerm c' m₂ env₂ ((args j).subst σ))
          (fun j c' => compileTerm c' m₁ env₁ (args j))
          eArgs₁ eArgs₂ (fun j => (termSubstPoly σ pσ (args j)).eval M) B
          (fun j c₁' c₂' ex₁ ex₂ {Γ'} B' hSub dB' =>
            g0StarB_compileTerm_subst_bvEq σ pσ (args j) env₁ env₂ hA₁ hA₂ M hM₁ hM₂ ex₁ ex₂ B'
              (fun φ hφ => hSub φ (hDef₁ φ hφ)) (fun φ hφ => hSub φ (hDef₂ φ hφ))
              (fun i c₁'' ex₁'' {Γ''} B'' hSub'' dB'' =>
                hσ i c₁'' ex₁'' B'' (fun a ha => hSub'' a (hSub a ha)) dB'')
              dB')
          dB)
        (fun B dB => g0StarB_compileFunc_bvEq_congr f rArgs₁.wires rArgs₂.wires rArgs₁.lt rArgs₂.lt
          M' hM'₁ hM'₂ eOut₁ eOut₂ B
          (fun φ hφ => List.mem_append_right _ (hDef₁ φ hφ))
          (fun φ hφ => List.mem_append_right _ (hDef₂ φ hφ))
          (fun j r hr => List.mem_append_left _ (mem_famEqList b₁ b₂ rArgs₁.wires rArgs₂.wires j hr))
          dB)
        dCont
      exact dPipe.mono (Nat.add_le_add_left (polyCost_mono (by
        have hSumA : sumFinVec (fun j => (termSubstPoly σ pσ (args j)).eval M) ≤
            (sumPolyFin (fun j => termSubstPoly σ pσ (args j))).eval M :=
          sumFinVec_le_sumPolyFin _ _ M (fun _ => Nat.le_refl _)
        have hSumW : KFam ≤ (sumPolyFin argBit).eval M :=
          sumFinVec_le_sumPolyFin _ _ M fun j =>
            Nat.max_le.mpr
              ⟨Nat.le_trans (termWidth_le_poly m₂ ((args j).subst σ))
                (Nat.le_trans ((termBitPoly ((args j).subst σ)).eval_mono hM₂)
                  (PolyBound.le_eval_max_left _ _ M)),
               Nat.le_trans (termWidth_le_poly m₁ (args j))
                (Nat.le_trans ((termBitPoly (args j)).eval_mono hM₁)
                  (PolyBound.le_eval_max_right _ _ M))⟩
        have hKOutLe : KOut ≤ ((lenPoly f).comp (maxPolyFin argBit)).eval M :=
          Nat.max_le.mpr
            ⟨Nat.le_trans (funcOutWidth_le_lenPoly f _)
              (Nat.le_trans ((lenPoly f).eval_mono hM'₁) (PolyBound.le_eval_comp _ _ M)),
             Nat.le_trans (funcOutWidth_le_lenPoly f _)
              (Nat.le_trans ((lenPoly f).eval_mono hM'₂) (PolyBound.le_eval_comp _ _ M))⟩
        have hFLe : (funcCongrPoly f).eval M' ≤
            ((funcCongrPoly f).comp (maxPolyFin argBit)).eval M :=
          PolyBound.le_eval_comp _ _ M
        simp only [termSubstPoly]
        let mP := maxPolyFin argBit
        let pArgs := sumPolyFin (fun j => termSubstPoly σ pσ (args j))
        let wSum := sumPolyFin argBit
        let wOut := (lenPoly f).comp mP
        let pF := (funcCongrPoly f).comp mP
        have ha1 := PolyBound.le_eval_add pArgs pF M
        have ha2 := PolyBound.le_eval_add (pArgs.add pF) ((PolyBound.const 16).mul wSum) M
        have ha3 := PolyBound.le_eval_add ((pArgs.add pF).add ((PolyBound.const 16).mul wSum))
          ((PolyBound.const 8).mul wOut) M
        have ha4 := PolyBound.le_eval_add
          (((pArgs.add pF).add ((PolyBound.const 16).mul wSum)).add ((PolyBound.const 8).mul wOut))
          (PolyBound.const 100) M
        dsimp only [mP, pArgs, wSum, wOut, pF, argBit] at ha1 ha2 ha3 ha4
        simp only [PolyBound.eval_mul, PolyBound.eval_const] at ha2 ha3 ha4 ⊢
        dsimp only [KFam, KOut, M', argBit] at hSumW hKOutLe hFLe ⊢
        clear dPipe dCont eOut₁ eOut₂ eArgs₁ eArgs₂ rOut₁ rOut₂ rArgs₁ rArgs₂ hσ
          mP pArgs wOut wSum pF argBit KFam KOut hM'₁ hM'₂ M'
        omega) Γ Δ) BCont)

/-! ## Section 2: Automatic `G_1^*` Circuit Bridges & All 14 Pure `PV1EqAx` Axioms -/

/-- Strict upper bound on all free variable indices occurring in a list of `QForm`s. -/
def listMaxFVar : List QForm → Nat
  | [] => 0
  | φ :: rest => Nat.max (maxFVarQ φ) (listMaxFVar rest)

/-- Every formula in `fs` has `maxFVarQ` bounded by `listMaxFVar fs`. -/
theorem maxFVarQ_le_listMaxFVar : ∀ {fs : List QForm} {φ : QForm},
    φ ∈ fs → maxFVarQ φ ≤ listMaxFVar fs
  | [], _, h => nomatch h
  | _ :: _, _, h => by
      rcases List.mem_cons.mp h with rfl | htail
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (maxFVarQ_le_listMaxFVar htail) (Nat.le_max_right _ _)

/-- No free variable `u ≥ listMaxFVar fs` occurs in any formula of `fs`. -/
theorem usesVarQ_false_of_listMaxFVar_le {fs : List QForm} {b : Nat}
    (hb : listMaxFVar fs ≤ b) :
    ∀ g ∈ fs, ∀ u, b ≤ u → usesVarQ u g = false :=
  fun _ hg _ hu =>
    usesVarQ_false_of_ge_maxFVarQ (Nat.le_trans (maxFVarQ_le_listMaxFVar hg) (Nat.le_trans hb hu))

/-- Canonical fresh wire-block base strictly above `c`, `Γ`, and `Δ`. -/
def freshBase (c : QCircuit) (Γ Δ : List QForm) : Nat :=
  Nat.max c.maxFVar (Nat.max (listMaxFVar Γ) (listMaxFVar Δ))

/-- Automatic freshness-discharging wrapper around `g1StarB_packCircuitR`. -/
def g1StarB_packSigmaR_auto (c : QCircuit) (outWire : Nat) (Γ Δ : List QForm) (BBody : Nat)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true)
    (dBody : GStarBounded 1
      (circuitDefList c (freshBase c Γ Δ) ++ Γ)
      (.fvar (freshBase c Γ Δ + outWire) :: Δ) BBody) :
    GStarBounded 1 Γ (circuitSigma c outWire :: Δ)
      (BBody + polyCost (circuitPackBudget c) Γ Δ) :=
  g1StarB_packCircuitR c outWire (freshBase c Γ Δ) Γ Δ BBody hout hqf
    (Nat.le_max_left _ _)
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    dBody

/-- Automatic freshness-discharging wrapper around `g1StarB_packCircuitPiR`. -/
def g1StarB_packPiR_auto (c : QCircuit) (outWire : Nat) (Γ Δ : List QForm) (BBody : Nat)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true)
    (dBody : GStarBounded 1
      (circuitDefList c (freshBase c Γ Δ) ++ Γ)
      (.fvar (freshBase c Γ Δ + outWire) :: Δ) BBody) :
    GStarBounded 1 Γ (circuitPi c outWire :: Δ)
      (BBody + polyCost (circuitDualBudget c) Γ Δ) :=
  g1StarB_packCircuitPiR c outWire (freshBase c Γ Δ) Γ Δ BBody hout hqf
    (Nat.le_max_left _ _)
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    dBody

/-- Automatic freshness-discharging wrapper around `g1StarB_unpackCircuitL`. -/
def g1StarB_unpackSigmaL_auto (c : QCircuit) (outWire : Nat) (Γ Δ : List QForm) (BCont : Nat)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true)
    (dCont : GStarBounded 1
      (.fvar (freshBase c Γ Δ + outWire) :: (circuitDefList c (freshBase c Γ Δ) ++ Γ)) Δ BCont) :
    GStarBounded 1 (circuitSigma c outWire :: Γ) Δ
      (BCont + polyCost (circuitPackBudget c) Γ Δ) :=
  g1StarB_unpackCircuitL c outWire (freshBase c Γ Δ) Γ Δ BCont hout hqf
    (Nat.le_max_left _ _)
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    dCont

/-- Automatic freshness-discharging wrapper around `g1StarB_unpackCircuitPiL`. -/
def g1StarB_unpackPiL_auto (c : QCircuit) (outWire : Nat) (Γ Δ : List QForm) (BCont : Nat)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true)
    (dCont : GStarBounded 1
      (.fvar (freshBase c Γ Δ + outWire) :: (circuitDefList c (freshBase c Γ Δ) ++ Γ)) Δ BCont) :
    GStarBounded 1 (circuitPi c outWire :: Γ) Δ
      (BCont + polyCost (circuitDualBudget c) Γ Δ) :=
  g1StarB_unpackCircuitPiL c outWire (freshBase c Γ Δ) Γ Δ BCont hout hqf
    (Nat.le_max_left _ _)
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    dCont

/-- Automatic freshness-discharging wrapper around `g1StarB_unpackNegCircuitSigmaL`. -/
def g1StarB_unpackNegSigmaL_auto (c : QCircuit) (outWire : Nat) (Γ Δ : List QForm) (BBody : Nat)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true)
    (dBody : GStarBounded 1
      (.neg (.fvar (freshBase c Γ Δ + outWire)) :: (circuitDefList c (freshBase c Γ Δ) ++ Γ))
      Δ BBody) :
    GStarBounded 1 (.neg (circuitSigma c outWire) :: Γ) Δ
      (BBody + polyCost (circuitPackBudget c + 40) Γ Δ) :=
  g1StarB_unpackNegCircuitSigmaL c outWire (freshBase c Γ Δ) Γ Δ BBody hout hqf
    (Nat.le_max_left _ _)
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    dBody

/-- Pure size-bound arithmetic helper for `g1StarB_unpackNegCircuitPiL`. -/
theorem unpackNegCircuitPiL_arith
    (cs gl dl qg qd qdef qpi BBody pc0 P0 P A M : Nat)
    (hQPi : qdef + qpi + 10 ≤ P0) (hP : P0 + 60 ≤ P)
    (hCs : cs ≤ P0) (hA1 : 1 ≤ A) (hM : (qg + qd + 1) + P + 20 ≤ M)
    (hG : gl ≤ qg) (hD : dl ≤ qd) (hpc0 : pc0 ≤ P0 * A * M) :
    (qpi + 1 + qg + qd + 1) +
      (BBody + 4 * (cs + gl) + 4 * dl + 6 * (qdef + qg + (1 + qd) + 1) + 20 + pc0) ≤
      BBody + P * A * M := by
  have hLin : (qpi + 1 + qg + qd + 1) +
      (4 * (cs + gl) + 4 * dl + 6 * (qdef + qg + (1 + qd) + 1) + 20) ≤
      25 * M := by
    clear hA1 hpc0; omega
  have hExtra : (qpi + 1 + qg + qd + 1) +
      (4 * (cs + gl) + 4 * dl + 6 * (qdef + qg + (1 + qd) + 1) + 20) ≤
      25 * A * M := by
    refine Nat.le_trans hLin ?_
    exact Nat.mul_le_mul_right M (Nat.le_mul_of_pos_right 25 hA1)
  have hSum : 25 * A * M + P0 * A * M ≤ P * A * M := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right A (by clear hLin hExtra hpc0; omega))
  have hEK := Nat.le_trans (Nat.add_le_add hExtra hpc0) hSum
  clear hLin hExtra hSum hpc0 hA1
  omega

/-- Unpack a negated `circuitPi c outWire` hypothesis on the left in `G_1^*` into
`.neg (.fvar (b + outWire)) :: (circuitDefList c b ++ Γ) ⊢ Δ`. -/
def g1StarB_unpackNegCircuitPiL (c : QCircuit) (outWire b : Nat) (Γ Δ : List QForm) (BBody : Nat)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) (hb : c.maxFVar ≤ b)
    (hΓ : ∀ g ∈ Γ, ∀ u, b ≤ u → usesVarQ u g = false)
    (hΔ : ∀ d ∈ Δ, ∀ u, b ≤ u → usesVarQ u d = false)
    (dBody : GStarBounded 1 (.neg (.fvar (b + outWire)) :: (circuitDefList c b ++ Γ)) Δ BBody) :
    GStarBounded 1 (.neg (circuitPi c outWire) :: Γ) Δ
      (BBody + polyCost (circuitDualBudget c + 60) Γ Δ) := by
  let dPos : GStarBounded 1 (circuitDefList c b ++ Γ) (.fvar (b + outWire) :: Δ)
      (BBody + 4 * (circuitDefList c b ++ Γ).length + 4 * Δ.length +
        6 * seqSize (circuitDefList c b ++ Γ) (.fvar (b + outWire) :: Δ) + 20) := by
    let dAx : GStarProof 1 (.fvar (b + outWire) :: (circuitDefList c b ++ Γ))
        (.fvar (b + outWire) :: Δ) :=
      .ax (.fvar (b + outWire)) List.mem_cons_self List.mem_cons_self
    let dWeak : GStarProof 1 (.neg (.fvar (b + outWire)) :: (circuitDefList c b ++ Γ))
        (.fvar (b + outWire) :: Δ) :=
      .weakenR (.fvar (b + outWire)) dBody.proof
    let dNR : GStarProof 1 (circuitDefList c b ++ Γ)
        (.neg (.fvar (b + outWire)) :: .fvar (b + outWire) :: Δ) :=
      .negR (.fvar (b + outWire)) dAx
    refine ⟨.cut (.neg (.fvar (b + outWire))) (isSigmaQ_of_isQFree 1 rfl) dNR dWeak, ?_⟩
    have hB := dBody.size_le
    simp only [dNR, dAx, dWeak, gStarSize, seqSize, qListSize, qSize]
    omega
  let dPi := g1StarB_packCircuitPiR c outWire b Γ Δ _ hout hqf hb hΓ hΔ dPos
  refine ⟨.negL (circuitPi c outWire) dPi.proof, ?_⟩
  have hS := dPi.size_le
  let P0 := circuitDualBudget c
  let P := P0 + 60
  let A := (Γ.length + Δ.length + P + 20) ^ 2
  let M := seqSize Γ Δ + P + 20
  have hQ0 : qListSize (circuitDefList c b) ≤ c.size * (2 * c.maxLeafSize + 9) :=
    qListSize_circuitDefListAux_le b c.gatesRev
  have hPi0 : qSize (circuitPi c outWire) ≤ c.size * (2 * c.maxLeafSize + 11) + 3 :=
    qSize_circuitPiAt_le c outWire c.maxFVar
  have ⟨hQPi, _, _, _, _, _, _⟩ := circuitDualBudget_pack_bounds c.size c.maxLeafSize
    Γ.length Δ.length (qListSize Γ) (qListSize Δ)
    (qListSize (circuitDefList c b)) (qSize (circuitPi c outWire))
    (circuitPackBudget c) P0 ((Γ.length + Δ.length + P0 + 20) ^ 2) (seqSize Γ Δ + P0 + 20)
    rfl rfl rfl rfl hQ0 hPi0
  have hCs : c.size ≤ P0 := by
    dsimp only [P0, circuitDualBudget]
    have h1 : 1 ≤ 8000 * c.maxLeafSize + 8000 := by omega
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h1)
  have hA1 : 1 ≤ A := one_le_sq_add20 (Γ.length + Δ.length + P)
  have hpc0 : polyCost P0 Γ Δ ≤ P0 * A * M := by
    dsimp only [A, M]
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := P0) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] []
        (by simp) (by simp [qListSize]) (by dsimp only [P]; omega) (by dsimp only [P]; omega)
  have hBound := unpackNegCircuitPiL_arith c.size Γ.length Δ.length
    (qListSize Γ) (qListSize Δ) (qListSize (circuitDefList c b)) (qSize (circuitPi c outWire))
    BBody (polyCost P0 Γ Δ) P0 P A M
    hQPi (Nat.le_refl _) hCs hA1 (by dsimp only [M, seqSize]; exact Nat.le_refl _)
    (length_le_qListSize Γ) (length_le_qListSize Δ) hpc0
  have hStep : gStarSize (.negL (circuitPi c outWire) dPi.proof) ≤
      (qSize (circuitPi c outWire) + 1 + qListSize Γ + qListSize Δ + 1) +
        (BBody + 4 * (c.size + Γ.length) + 4 * Δ.length +
          6 * (qListSize (circuitDefList c b) + qListSize Γ + (1 + qListSize Δ) + 1) + 20 +
          polyCost P0 Γ Δ) := by
    dsimp only [gStarSize, seqSize, qListSize, qSize]
    refine Nat.le_trans (Nat.add_le_add_left hS _) ?_
    dsimp only [P0, seqSize, qListSize, qSize]
    rw [List.length_append, show (circuitDefList c b).length = c.size from
      circuitDefListAux_length b c.gatesRev, qListSize_append]
  change gStarSize (.negL (circuitPi c outWire) dPi.proof) ≤ BBody + P * A * M
  exact Nat.le_trans hStep hBound

/-- Automatic freshness-discharging wrapper around `g1StarB_unpackNegCircuitPiL`. -/
def g1StarB_unpackNegPiL_auto (c : QCircuit) (outWire : Nat) (Γ Δ : List QForm) (BBody : Nat)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true)
    (dBody : GStarBounded 1
      (.neg (.fvar (freshBase c Γ Δ + outWire)) :: (circuitDefList c (freshBase c Γ Δ) ++ Γ))
      Δ BBody) :
    GStarBounded 1 (.neg (circuitPi c outWire) :: Γ) Δ
      (BBody + polyCost (circuitDualBudget c + 60) Γ Δ) :=
  g1StarB_unpackNegCircuitPiL c outWire (freshBase c Γ Δ) Γ Δ BBody hout hqf
    (Nat.le_max_left _ _)
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    dBody

/-- Every atomic bit-vector environment has `envMaxQSize ≤ 1`. -/
theorem envMaxQSize_of_atom :
    ∀ {ctx : Nat} (m : Fin ctx → Nat) (env : ∀ i : Fin ctx, BitVecQ (m i)),
      (∀ i, BitVecAtom (env i)) → envMaxQSize m env ≤ 1
  | 0, _, _, _ => Nat.le_refl 1
  | _ + 1, m, env, hA =>
      Nat.max_le.mpr
        ⟨maxQSizeBitVec_of_atom (hA 0),
         envMaxQSize_of_atom (fun i => m i.succ) (fun i => env i.succ) (fun i => hA i.succ)⟩

/-- Polynomial `polyCost` budget dominating `circuitDualBudget + 100` for an atomic `=` / `≤` circuit. -/
def atomDualPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  (((atomCircuitPoly t₁ t₂).add (PolyBound.const 1)).mul (PolyBound.const 16000)).add
    (PolyBound.const 200)

/-- Pure `Nat` envelope bounds for `circuitPackBudget`, `circuitDualBudget`, and `qSize` against
`(((ac.add (const 1)).mul (const 16000)).add (const 200)).eval M`. -/
theorem atomDualPoly_bounds (cs ml : Nat) (ac : PolyBound) (M : Nat)
    (hSz : cs ≤ ac.eval M) (hLf : ml ≤ 1) :
    let out := (((ac.add (PolyBound.const 1)).mul (PolyBound.const 16000)).add
      (PolyBound.const 200)).eval M
    (cs + 1) * (12 * ml + 80) + 120 + 60 ≤ out ∧
    (cs + 1) * (8000 * ml + 8000) + 60 ≤ out ∧
    cs * (2 * ml + 11) + 3 ≤ out ∧
    cs ≤ out := by
  have h1 := PolyBound.le_eval_add ac (PolyBound.const 1) M
  have h2 := PolyBound.le_eval_add
    ((ac.add (PolyBound.const 1)).mul (PolyBound.const 16000)) (PolyBound.const 200) M
  have hc1 : cs + 1 ≤ (ac.add (PolyBound.const 1)).eval M := by
    simp only [PolyBound.eval_const] at h1
    omega
  have hmDual : (cs + 1) * (8000 * ml + 8000) ≤
      ((ac.add (PolyBound.const 1)).mul (PolyBound.const 16000)).eval M := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]
    exact Nat.mul_le_mul hc1 (by omega)
  have hPackDual : (cs + 1) * (12 * ml + 80) + 120 ≤ (cs + 1) * (8000 * ml + 8000) := by
    have hm := Nat.mul_le_mul_left (cs + 1) (by omega : 12 * ml + 80 + 120 ≤ 8000 * ml + 8000)
    rw [Nat.mul_add] at hm
    have h120 : 120 ≤ (cs + 1) * 120 := Nat.le_mul_of_pos_left 120 (Nat.succ_pos _)
    omega
  have hQDual : cs * (2 * ml + 11) + 3 ≤ (cs + 1) * (8000 * ml + 8000) := by
    have hm := Nat.mul_le_mul (Nat.le_add_right cs 1) (by omega : 2 * ml + 11 ≤ 7990 * ml + 7990)
    have h3 : 3 ≤ (cs + 1) * 10 := Nat.le_trans (by decide : 3 ≤ 10)
      (Nat.le_mul_of_pos_left 10 (Nat.succ_pos _))
    have hAdd : (cs + 1) * (7990 * ml + 7990) + (cs + 1) * 10 ≤ (cs + 1) * (8000 * ml + 8000) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left (cs + 1) (by omega)
    omega
  have hCsDual : cs ≤ (cs + 1) * (8000 * ml + 8000) :=
    Nat.le_trans (Nat.le_add_right cs 1) (Nat.le_mul_of_pos_right (cs + 1) (by omega))
  have h200 : 200 ≤ (PolyBound.const 200).eval M := by
    simp only [PolyBound.eval_const]; omega
  dsimp only
  exact ⟨Nat.le_trans (Nat.add_le_add hPackDual (by decide : 60 ≤ 200))
      (Nat.le_trans (Nat.add_le_add hmDual h200) h2),
    Nat.le_trans (Nat.add_le_add hmDual (Nat.le_trans (by decide : 60 ≤ 200) h200)) h2,
    Nat.le_trans hQDual (Nat.le_trans hmDual
      (Nat.le_trans (Nat.le_add_right _ _) h2)),
    Nat.le_trans hCsDual (Nat.le_trans hmDual
      (Nat.le_trans (Nat.le_add_right _ _) h2))⟩

/-- `circuitPackBudget c + 60 ≤ circuitDualBudget c + 60 ≤ (atomDualPoly t₁ t₂).eval M` for
`compileEqCircuit` over atomic `env` when `maxBitBound m ≤ M`. -/
theorem compileEqCircuit_dualBudget_le {ctx : Nat} {m : Fin ctx → Nat}
    {env : ∀ i : Fin ctx, BitVecQ (m i)} (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t₁ t₂ : PV1Term false ctx) :
    circuitPackBudget (compileEqCircuit m env t₁ t₂).1 + 60 ≤ (atomDualPoly t₁ t₂).eval M ∧
    circuitDualBudget (compileEqCircuit m env t₁ t₂).1 + 60 ≤ (atomDualPoly t₁ t₂).eval M := by
  have hSpec := compileEqCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  have hb := atomDualPoly_bounds (compileEqCircuit m env t₁ t₂).1.size
    (compileEqCircuit m env t₁ t₂).1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hSpec.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM))
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  exact ⟨hb.1, hb.2.1⟩

/-- `circuitPackBudget c + 60 ≤ circuitDualBudget c + 60 ≤ (atomDualPoly t₁ t₂).eval M` for
`compileLeCircuit` over atomic `env` when `maxBitBound m ≤ M`. -/
theorem compileLeCircuit_dualBudget_le {ctx : Nat} {m : Fin ctx → Nat}
    {env : ∀ i : Fin ctx, BitVecQ (m i)} (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t₁ t₂ : PV1Term false ctx) :
    circuitPackBudget (compileLeCircuit m env t₁ t₂).1 + 60 ≤ (atomDualPoly t₁ t₂).eval M ∧
    circuitDualBudget (compileLeCircuit m env t₁ t₂).1 + 60 ≤ (atomDualPoly t₁ t₂).eval M := by
  have hSpec := compileLeCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  have hb := atomDualPoly_bounds (compileLeCircuit m env t₁ t₂).1.size
    (compileLeCircuit m env t₁ t₂).1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hSpec.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM))
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  exact ⟨hb.1, hb.2.1⟩

/-- `qSize` upper bound for positive/negative `translateBussFormPol` on `.eq` and `.le` over atomic `env`. -/
theorem qSize_atomPol_le_dualPoly {ctx : Nat} {m : Fin ctx → Nat}
    {env : ∀ i : Fin ctx, BitVecQ (m i)} (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (pol : Bool) (t₁ t₂ : PV1Term false ctx) :
    qSize (translateBussFormPol pol m env (.eq t₁ t₂)) ≤ (atomDualPoly t₁ t₂).eval M ∧
    qSize (translateBussFormPol pol m env (.le t₁ t₂)) ≤ (atomDualPoly t₁ t₂).eval M := by
  have hESpec := compileEqCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  have hLSpec := compileLeCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  have hbE := atomDualPoly_bounds (compileEqCircuit m env t₁ t₂).1.size
    (compileEqCircuit m env t₁ t₂).1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hESpec.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM))
    (Nat.le_trans hESpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  have hbL := atomDualPoly_bounds (compileLeCircuit m env t₁ t₂).1.size
    (compileLeCircuit m env t₁ t₂).1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hLSpec.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM))
    (Nat.le_trans hLSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  refine ⟨?_, ?_⟩
  · dsimp only [translateBussFormPol]
    cases pol
    · exact Nat.le_trans (qSize_circuitPiAt_le _ _ _) hbE.2.2.1
    · exact Nat.le_trans (qSize_circuitSigmaAt_le _ _ _) hbE.2.2.1
  · dsimp only [translateBussFormPol, translateLePol]
    cases pol
    · exact Nat.le_trans (qSize_circuitPiAt_le _ _ _) hbL.2.2.1
    · exact Nat.le_trans (qSize_circuitSigmaAt_le _ _ _) hbL.2.2.1

/-- Collapse `polyCost P₁ (E ++ Γ) (R ++ Δ) + polyCost P₂ Γ Δ` into a single `polyCost` on `Γ, Δ`. -/
theorem polyCost_collapse_ext (P₁ P₂ K Q : Nat) (Γ Δ E R : List QForm)
    (hLen : E.length + R.length ≤ K) (hQ : qListSize E + qListSize R ≤ Q) :
    polyCost P₁ (E ++ Γ) (R ++ Δ) + polyCost P₂ Γ Δ ≤
      polyCost (P₁ + P₂ + K + Q + 1) Γ Δ :=
  polyCost_add_ext (P₁ := P₁) (P₂ := P₂) (P := P₁ + P₂ + K + Q + 1)
    (K₁ := K) (Q₁ := Q) (K₂ := 0) (Q₂ := 0)
    Γ Δ E R [] [] hLen hQ (by simp) (by simp [qListSize])
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- High-level `G_1^*` equality prover: reduces `Γ ⊢ translateBussFormPol true m env (.eq t₁ t₂) :: Δ`
to a `G_0^*` wire-level continuation proving `bvEqList r₁.wires r₂.wires`. -/
def proveEqPoly {ctx : Nat} (pBody : PolyBound) (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  ((pBody.add ((PolyBound.const 12000).mul (((termBitPoly t₁).max (termBitPoly t₂)).add
    (PolyBound.const 2)))).add ((PolyBound.const 16).mul (atomDualPoly t₁ t₂))).add
    (PolyBound.const 500)

/-- Pure `Nat` budget collapse helper for `g1StarB_proveEqR` (zero circuits in context). -/
theorem proveEqPoly_arith (W cs ml P2 qd M : Nat) (pBody wM aD : PolyBound)
    (hW : W ≤ wM.eval M) (hSz : cs ≤ aD.eval M) (hLf : ml ≤ 1)
    (hQd : qd ≤ cs * (2 * ml + 9)) (hP2 : P2 + 60 ≤ aD.eval M)
    (Γ Δ E : List QForm) (w : QForm) (hEL : E.length = cs) (hEQ : qListSize E ≤ qd)
    (hwSz : qSize w = 1) :
    (0 + polyCost (pBody.eval M + ((W + 1) * 10550 + 10550) + 8 * W) (E ++ Γ) (w :: Δ)) +
      polyCost P2 Γ Δ ≤
      polyCost
        ((((pBody.add ((PolyBound.const 12000).mul (wM.add (PolyBound.const 2)))).add
          ((PolyBound.const 16).mul aD)).add (PolyBound.const 500)).eval M) Γ Δ := by
  rw [Nat.zero_add]
  have hQdLe : qd ≤ 11 * aD.eval M := by
    have hm := Nat.mul_le_mul hSz (by omega : 2 * ml + 9 ≤ 11)
    rw [Nat.mul_comm (aD.eval M) 11] at hm
    exact Nat.le_trans hQd hm
  have hCol := polyCost_collapse_ext
    (pBody.eval M + ((W + 1) * 10550 + 10550) + 8 * W) P2
    (aD.eval M + 1) (11 * aD.eval M + 1) Γ Δ E [w]
    (by simp only [List.length_singleton, hEL]; omega)
    (by simp only [qListSize, hwSz]; omega)
  refine Nat.le_trans hCol (polyCost_mono ?_ Γ Δ)
  let tW := (PolyBound.const 12000).mul (wM.add (PolyBound.const 2))
  let tD := (PolyBound.const 16).mul aD
  have hw1 := PolyBound.le_eval_add wM (PolyBound.const 2) M
  have ha1 := PolyBound.le_eval_add pBody tW M
  have ha2 := PolyBound.le_eval_add (pBody.add tW) tD M
  have ha3 := PolyBound.le_eval_add ((pBody.add tW).add tD) (PolyBound.const 500) M
  have hmW : (W + 2) * 10560 ≤ tW.eval M := by
    dsimp only [tW]
    rw [PolyBound.eval_mul, PolyBound.eval_const, Nat.mul_comm]
    simp only [PolyBound.eval_const] at hw1
    exact Nat.mul_le_mul (by omega) (by omega)
  have hmD : 16 * aD.eval M ≤ tD.eval M := by
    dsimp only [tD]
    rw [PolyBound.eval_mul, PolyBound.eval_const]
    omega
  simp only [PolyBound.eval_const] at ha3
  dsimp only [tW, tD] at ha1 ha2 ha3 hmW hmD
  omega

/-- Execute `proveEqPoly`: packs `compileEqCircuit` via `g1StarB_packSigmaR_auto` and closes the
output wire via `g0StarB_addBvEqFlex_intro` from the `G_0^*` bit-equality continuation `hBv`. -/
def g1StarB_proveEqR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t₁ t₂ : PV1Term false ctx) (pBody : PolyBound)
    (Γ Δ : List QForm)
    (hBv : ∀ (b : Nat) {Γ' Δ' : List QForm} (B' : Nat),
      (∀ a ∈ Γ, a ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileEqCircuit m env t₁ t₂).1 b, φ ∈ Γ') →
      GStarBounded 0
        (bvEqList
          (circuitBitVec b (compileTerm QCircuit.empty m env t₁).wires)
          (circuitBitVec b (compileTerm (compileTerm QCircuit.empty m env t₁).circuit m env t₂).wires)
          ++ Γ') Δ' B' →
      GStarBounded 0 Γ' Δ' (B' + polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.eq t₁ t₂) :: Δ)
      (polyCost ((proveEqPoly pBody t₁ t₂).eval M) Γ Δ) :=
  let hSpec := compileEqCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  let r₁ := compileTerm QCircuit.empty m env t₁
  let r₂ := compileTerm r₁.circuit m env t₂
  let hSz := r₁.circuit.size_le_of_extends r₂.ext
  let b := freshBase (compileEqCircuit m env t₁ t₂).1 Γ Δ
  let hExtEq : (addBvEqFlex r₂.circuit r₁.wires r₂.wires
      (fun j => Nat.lt_of_lt_of_le (r₁.lt j) hSz) r₂.lt).circuit.Extends
      (compileEqCircuit m env t₁ t₂).1 := ⟨[], rfl⟩
  let dIntro : GStarBounded 0
      (bvEqList (circuitBitVec b r₁.wires) (circuitBitVec b r₂.wires) ++
        (circuitDefList (compileEqCircuit m env t₁ t₂).1 b ++ Γ))
      (.fvar (b + (compileEqCircuit m env t₁ t₂).2) :: Δ)
      (0 + polyCost ((Nat.max (termWidth m t₁) (termWidth m t₂) + 1) * 10550 + 10550)
        (bvEqList (circuitBitVec b r₁.wires) (circuitBitVec b r₂.wires) ++
          (circuitDefList (compileEqCircuit m env t₁ t₂).1 b ++ Γ))
        (.fvar (b + (compileEqCircuit m env t₁ t₂).2) :: Δ)) :=
    (g0StarB_addBvEqFlex_intro hExtEq
      (b := b)
      (Γ := bvEqList (circuitBitVec b r₁.wires) (circuitBitVec b r₂.wires) ++
        (circuitDefList (compileEqCircuit m env t₁ t₂).1 b ++ Γ))
      (Δ := Δ)
      (fun _ hφ => List.mem_append_right _ (List.mem_append_left _ hφ))
      (fun _ hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))).mono
      (Nat.le_trans (polyCost_mono_consR _ _ Δ _) (Nat.le_add_left _ 0))
  let dG0 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b r₁.wires)
    (bitVecAtom_circuitBitVec b r₂.wires)
    (fun B' dB' => hBv b B'
      (fun _ ha => List.mem_append_right _ ha)
      (fun _ hφ => List.mem_append_left _ hφ) dB')
    dIntro
  let dPack := g1StarB_packSigmaR_auto
    (compileEqCircuit m env t₁ t₂).1 (compileEqCircuit m env t₁ t₂).2 Γ Δ _ hSpec.1 hSpec.2.2.1
    (dG0.monoRank (Nat.zero_le 1))
  let hb := atomDualPoly_bounds (compileEqCircuit m env t₁ t₂).1.size
    (compileEqCircuit m env t₁ t₂).1.maxLeafSize
    (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hSpec.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM))
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  dPack.mono (proveEqPoly_arith
    (Nat.max (termWidth m t₁) (termWidth m t₂))
    (compileEqCircuit m env t₁ t₂).1.size (compileEqCircuit m env t₁ t₂).1.maxLeafSize
    (circuitPackBudget (compileEqCircuit m env t₁ t₂).1)
    (qListSize (circuitDefList (compileEqCircuit m env t₁ t₂).1 b)) M
    pBody ((termBitPoly t₁).max (termBitPoly t₂)) (atomDualPoly t₁ t₂)
    (Nat.max_le.mpr
      ⟨Nat.le_trans (termWidth_le_poly m t₁)
        (Nat.le_trans ((termBitPoly t₁).eval_mono hM) (PolyBound.le_eval_max_left _ _ M)),
       Nat.le_trans (termWidth_le_poly m t₂)
        (Nat.le_trans ((termBitPoly t₂).eval_mono hM) (PolyBound.le_eval_max_right _ _ M))⟩)
    hb.2.2.2
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
    (qListSize_circuitDefListAux_le b (compileEqCircuit m env t₁ t₂).1.gatesRev)
    hb.1
    Γ Δ (circuitDefList (compileEqCircuit m env t₁ t₂).1 b)
    (.fvar (b + (compileEqCircuit m env t₁ t₂).2))
    (circuitDefListAux_length b (compileEqCircuit m env t₁ t₂).1.gatesRev)
    (Nat.le_refl _) rfl)

/-- Right implication introduction `.impR` in `G_r^*` with `polyCost` accounting. -/
def gStarB_impR_poly {r : Nat} {Γ Δ : List QForm} (A B : QForm) {P : Nat} (ASz BSz : Nat)
    (hA : qSize A ≤ ASz) (hB : qSize B ≤ BSz)
    (d : GStarBounded r (A :: Γ) (B :: Δ) (polyCost P (A :: Γ) Δ)) :
    GStarBounded r Γ (.imp A B :: Δ) (polyCost (P + ASz + BSz + 10) Γ Δ) :=
  ⟨.impR A B d.proof, by
    have hd := d.size_le
    let P' := P + ASz + BSz + 10
    have hSeq : seqSize Γ (.imp A B :: Δ) ≤ polyCost (ASz + BSz + 4) Γ Δ := by
      have hs := seqSize_le_polyCost Γ (.imp A B :: Δ)
      have he := polyCost_ext (P₁ := 1) (P₂ := ASz + BSz + 4) (K := 1) (Q := ASz + BSz + 1)
        Γ Δ [] [.imp A B]
        (by simp) (by simp only [qListSize, qSize]; omega) (by omega) (by omega)
      simp only [List.nil_append, List.cons_append] at he
      exact Nat.le_trans hs (Nat.le_trans he (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
    have hSub := polyCost_add_ext (P₁ := ASz + BSz + 4) (P₂ := P) (P := P')
      (K₁ := 0) (Q₁ := 0) (K₂ := 1) (Q₂ := ASz) Γ Δ [] [] [A] []
      (by simp) (by simp [qListSize]) (by simp) (by simp only [qListSize]; omega)
      (by dsimp only [P']; omega) (by dsimp only [P']; omega)
      (by dsimp only [P']; omega) (by dsimp only [P']; omega) (by dsimp only [P']; omega)
    simp only [List.nil_append, List.cons_append] at hSub
    dsimp only [gStarSize]
    exact Nat.le_trans (Nat.add_le_add hSeq hd) hSub⟩

/-- Left conjunction elimination `.andL` in `G_r^*` with `polyCost` accounting. -/
def gStarB_andL_poly {r : Nat} {Γ Δ : List QForm} (A B : QForm) {P : Nat} (ASz BSz : Nat)
    (hA : qSize A ≤ ASz) (hB : qSize B ≤ BSz)
    (d : GStarBounded r (A :: B :: Γ) Δ (polyCost P (A :: B :: Γ) Δ)) :
    GStarBounded r (.and A B :: Γ) Δ (polyCost (P + ASz + BSz + 10) (.and A B :: Γ) Δ) :=
  ⟨.andL A B d.proof, by
    have hd := d.size_le
    let P' := P + ASz + BSz + 10
    have hSeq : seqSize (.and A B :: Γ) Δ ≤ polyCost 1 (.and A B :: Γ) Δ :=
      seqSize_le_polyCost _ _
    have hBody : polyCost P (A :: B :: Γ) Δ ≤
        P * ((.and A B :: Γ).length + Δ.length + P' + 20) ^ 2 *
          (seqSize (.and A B :: Γ) Δ + P' + 20) := by
      dsimp only [polyCost]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by
          simp only [List.length_cons]; dsimp only [P']; omega) 2))
        (by simp only [seqSize, qListSize, qSize]; dsimp only [P']; omega)
    have hSeq' : polyCost 1 (.and A B :: Γ) Δ ≤
        1 * ((.and A B :: Γ).length + Δ.length + P' + 20) ^ 2 *
          (seqSize (.and A B :: Γ) Δ + P' + 20) := by
      simpa only [List.nil_append] using
        polyCost_ext (P₁ := 1) (P₂ := P') (K := 0) (Q := 0) (.and A B :: Γ) Δ [] []
          (by simp) (by simp [qListSize]) (by dsimp only [P']; omega) (by dsimp only [P']; omega)
    have hSum : (1 + P) * ((.and A B :: Γ).length + Δ.length + P' + 20) ^ 2 *
        (seqSize (.and A B :: Γ) Δ + P' + 20) ≤ polyCost P' (.and A B :: Γ) Δ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [P']; omega))
    dsimp only [gStarSize]
    rw [Nat.add_mul, Nat.add_mul] at hSum
    exact Nat.le_trans (Nat.add_le_add (Nat.le_trans hSeq hSeq') (Nat.le_trans hd hBody)) hSum⟩

/-- Pure `Nat` budget collapse helper for `unpack*FalseL` wrappers (zero circuits in context). -/
theorem unpackAtomFalseL_arith (cs ml P1 P2 qd M : Nat) (pBody aD : PolyBound)
    (hP1 : P1 ≤ pBody.eval M) (hSz : cs ≤ aD.eval M) (hLf : ml ≤ 1)
    (hQd : qd ≤ cs * (2 * ml + 9)) (hP2 : P2 ≤ aD.eval M)
    {Γ Δ E : List QForm} {w φAtom : QForm} (hEL : E.length = cs) (hEQ : qListSize E ≤ qd)
    (hwSz : qSize w ≤ 2) :
    polyCost P1 (w :: (E ++ Γ)) Δ + polyCost P2 Γ Δ ≤
      polyCost
        (((pBody.add ((PolyBound.const 16).mul aD)).add (PolyBound.const 500)).eval M)
        (φAtom :: Γ) Δ := by
  have hQdLe : qd ≤ 11 * aD.eval M := by
    have hm := Nat.mul_le_mul hSz (by omega : 2 * ml + 9 ≤ 11)
    rw [Nat.mul_comm (aD.eval M) 11] at hm
    exact Nat.le_trans hQd hm
  have hCol : polyCost P1 (w :: (E ++ Γ)) Δ + polyCost P2 Γ Δ ≤
      polyCost (P1 + P2 + (aD.eval M + 2) + (11 * aD.eval M + 2) + 1) Γ Δ :=
    polyCost_collapse_ext P1 P2
      (aD.eval M + 2) (11 * aD.eval M + 2) Γ Δ (w :: E) []
      (by simp only [List.length_cons, List.length_nil, hEL]; omega)
      (by simp only [qListSize]; omega)
  have hMono : polyCost (P1 + P2 + (aD.eval M + 2) + (11 * aD.eval M + 2) + 1) Γ Δ ≤
      polyCost
        (((pBody.add ((PolyBound.const 16).mul aD)).add (PolyBound.const 500)).eval M) Γ Δ := by
    apply polyCost_mono
    have ha1 := PolyBound.le_eval_add pBody ((PolyBound.const 16).mul aD) M
    have ha2 := PolyBound.le_eval_add (pBody.add ((PolyBound.const 16).mul aD))
      (PolyBound.const 500) M
    have hmD : 16 * aD.eval M ≤ ((PolyBound.const 16).mul aD).eval M := by
      rw [PolyBound.eval_mul, PolyBound.eval_const]; omega
    simp only [PolyBound.eval_const] at ha2
    omega
  exact Nat.le_trans hCol (Nat.le_trans hMono (polyCost_mono_consL _ Γ Δ φAtom))

/-- Polynomial `polyCost` envelope for unpacking one left-hand atomic formula. -/
def unpackAtomPoly {ctx : Nat} (pBody : PolyBound) (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  (pBody.add ((PolyBound.const 16).mul (atomDualPoly t₁ t₂))).add (PolyBound.const 500)

/-- Unpack `translateBussFormPol false m env (.eq t₁ t₂)` on the left in `G_1^*`. -/
def g1StarB_unpackEqFalseL {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t₁ t₂ : PV1Term false ctx) (pBody : PolyBound)
    (Γ Δ : List QForm)
    (dCont : GStarBounded 1
      (.fvar (freshBase (compileEqCircuit m env t₁ t₂).1 Γ Δ + (compileEqCircuit m env t₁ t₂).2) ::
        (circuitDefList (compileEqCircuit m env t₁ t₂).1
          (freshBase (compileEqCircuit m env t₁ t₂).1 Γ Δ) ++ Γ))
      Δ (polyCost (pBody.eval M)
        (.fvar (freshBase (compileEqCircuit m env t₁ t₂).1 Γ Δ + (compileEqCircuit m env t₁ t₂).2) ::
          (circuitDefList (compileEqCircuit m env t₁ t₂).1
            (freshBase (compileEqCircuit m env t₁ t₂).1 Γ Δ) ++ Γ)) Δ)) :
    GStarBounded 1 (translateBussFormPol false m env (.eq t₁ t₂) :: Γ) Δ
      (polyCost ((unpackAtomPoly pBody t₁ t₂).eval M)
        (translateBussFormPol false m env (.eq t₁ t₂) :: Γ) Δ) :=
  let hSpec := compileEqCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  let dU := g1StarB_unpackPiL_auto
    (compileEqCircuit m env t₁ t₂).1 (compileEqCircuit m env t₁ t₂).2 Γ Δ _
    hSpec.1 hSpec.2.2.1 dCont
  let hb := atomDualPoly_bounds (compileEqCircuit m env t₁ t₂).1.size
    (compileEqCircuit m env t₁ t₂).1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hSpec.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM))
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  dU.mono (unpackAtomFalseL_arith
    (compileEqCircuit m env t₁ t₂).1.size (compileEqCircuit m env t₁ t₂).1.maxLeafSize
    (pBody.eval M) (circuitDualBudget (compileEqCircuit m env t₁ t₂).1)
    (qListSize (circuitDefList (compileEqCircuit m env t₁ t₂).1
      (freshBase (compileEqCircuit m env t₁ t₂).1 Γ Δ))) M
    pBody (atomDualPoly t₁ t₂)
    (Nat.le_refl _) hb.2.2.2
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
    (qListSize_circuitDefListAux_le _ (compileEqCircuit m env t₁ t₂).1.gatesRev)
    (Nat.le_trans (Nat.le_add_right _ 60) hb.2.1)
    (circuitDefListAux_length _ (compileEqCircuit m env t₁ t₂).1.gatesRev)
    (Nat.le_refl _) (Nat.le_succ 1))

/-- Unpack `translateBussFormPol false m env (.le t₁ t₂)` on the left in `G_1^*`. -/
def g1StarB_unpackLeFalseL {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t₁ t₂ : PV1Term false ctx) (pBody : PolyBound)
    (Γ Δ : List QForm)
    (dCont : GStarBounded 1
      (.fvar (freshBase (compileLeCircuit m env t₁ t₂).1 Γ Δ + (compileLeCircuit m env t₁ t₂).2) ::
        (circuitDefList (compileLeCircuit m env t₁ t₂).1
          (freshBase (compileLeCircuit m env t₁ t₂).1 Γ Δ) ++ Γ))
      Δ (polyCost (pBody.eval M)
        (.fvar (freshBase (compileLeCircuit m env t₁ t₂).1 Γ Δ + (compileLeCircuit m env t₁ t₂).2) ::
          (circuitDefList (compileLeCircuit m env t₁ t₂).1
            (freshBase (compileLeCircuit m env t₁ t₂).1 Γ Δ) ++ Γ)) Δ)) :
    GStarBounded 1 (translateBussFormPol false m env (.le t₁ t₂) :: Γ) Δ
      (polyCost ((unpackAtomPoly pBody t₁ t₂).eval M)
        (translateBussFormPol false m env (.le t₁ t₂) :: Γ) Δ) :=
  let hSpec := compileLeCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  let dU := g1StarB_unpackPiL_auto
    (compileLeCircuit m env t₁ t₂).1 (compileLeCircuit m env t₁ t₂).2 Γ Δ _
    hSpec.1 hSpec.2.2.1 dCont
  let hb := atomDualPoly_bounds (compileLeCircuit m env t₁ t₂).1.size
    (compileLeCircuit m env t₁ t₂).1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hSpec.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM))
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  dU.mono (unpackAtomFalseL_arith
    (compileLeCircuit m env t₁ t₂).1.size (compileLeCircuit m env t₁ t₂).1.maxLeafSize
    (pBody.eval M) (circuitDualBudget (compileLeCircuit m env t₁ t₂).1)
    (qListSize (circuitDefList (compileLeCircuit m env t₁ t₂).1
      (freshBase (compileLeCircuit m env t₁ t₂).1 Γ Δ))) M
    pBody (atomDualPoly t₁ t₂)
    (Nat.le_refl _) hb.2.2.2
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
    (qListSize_circuitDefListAux_le _ (compileLeCircuit m env t₁ t₂).1.gatesRev)
    (Nat.le_trans (Nat.le_add_right _ 60) hb.2.1)
    (circuitDefListAux_length _ (compileLeCircuit m env t₁ t₂).1.gatesRev)
    (Nat.le_refl _) (Nat.le_succ 1))

/-- Unpack `translateBussFormPol false m env (.neg (.eq t₁ t₂))` on the left in `G_1^*`. -/
def g1StarB_unpackNegEqFalseL {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t₁ t₂ : PV1Term false ctx) (pBody : PolyBound)
    (Γ Δ : List QForm)
    (dCont : GStarBounded 1
      (.neg (.fvar (freshBase (compileEqCircuit m env t₁ t₂).1 Γ Δ +
          (compileEqCircuit m env t₁ t₂).2)) ::
        (circuitDefList (compileEqCircuit m env t₁ t₂).1
          (freshBase (compileEqCircuit m env t₁ t₂).1 Γ Δ) ++ Γ))
      Δ (polyCost (pBody.eval M)
        (.neg (.fvar (freshBase (compileEqCircuit m env t₁ t₂).1 Γ Δ +
            (compileEqCircuit m env t₁ t₂).2)) ::
          (circuitDefList (compileEqCircuit m env t₁ t₂).1
            (freshBase (compileEqCircuit m env t₁ t₂).1 Γ Δ) ++ Γ)) Δ)) :
    GStarBounded 1 (translateBussFormPol false m env (.neg (.eq t₁ t₂)) :: Γ) Δ
      (polyCost ((unpackAtomPoly pBody t₁ t₂).eval M)
        (translateBussFormPol false m env (.neg (.eq t₁ t₂)) :: Γ) Δ) :=
  let hSpec := compileEqCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  let dU := g1StarB_unpackNegSigmaL_auto
    (compileEqCircuit m env t₁ t₂).1 (compileEqCircuit m env t₁ t₂).2 Γ Δ _
    hSpec.1 hSpec.2.2.1 dCont
  let hb := atomDualPoly_bounds (compileEqCircuit m env t₁ t₂).1.size
    (compileEqCircuit m env t₁ t₂).1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hSpec.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM))
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  dU.mono (unpackAtomFalseL_arith
    (compileEqCircuit m env t₁ t₂).1.size (compileEqCircuit m env t₁ t₂).1.maxLeafSize
    (pBody.eval M) (circuitPackBudget (compileEqCircuit m env t₁ t₂).1 + 40)
    (qListSize (circuitDefList (compileEqCircuit m env t₁ t₂).1
      (freshBase (compileEqCircuit m env t₁ t₂).1 Γ Δ))) M
    pBody (atomDualPoly t₁ t₂)
    (Nat.le_refl _) hb.2.2.2
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
    (qListSize_circuitDefListAux_le _ (compileEqCircuit m env t₁ t₂).1.gatesRev)
    (Nat.le_trans (Nat.add_le_add_left (by decide : 40 ≤ 60) _) hb.1)
    (circuitDefListAux_length _ (compileEqCircuit m env t₁ t₂).1.gatesRev)
    (Nat.le_refl _) (Nat.le_refl 2))

/-- Unpack `translateBussFormPol false m env (.neg (.le t₁ t₂))` on the left in `G_1^*`. -/
def g1StarB_unpackNegLeFalseL {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t₁ t₂ : PV1Term false ctx) (pBody : PolyBound)
    (Γ Δ : List QForm)
    (dCont : GStarBounded 1
      (.neg (.fvar (freshBase (compileLeCircuit m env t₁ t₂).1 Γ Δ +
          (compileLeCircuit m env t₁ t₂).2)) ::
        (circuitDefList (compileLeCircuit m env t₁ t₂).1
          (freshBase (compileLeCircuit m env t₁ t₂).1 Γ Δ) ++ Γ))
      Δ (polyCost (pBody.eval M)
        (.neg (.fvar (freshBase (compileLeCircuit m env t₁ t₂).1 Γ Δ +
            (compileLeCircuit m env t₁ t₂).2)) ::
          (circuitDefList (compileLeCircuit m env t₁ t₂).1
            (freshBase (compileLeCircuit m env t₁ t₂).1 Γ Δ) ++ Γ)) Δ)) :
    GStarBounded 1 (translateBussFormPol false m env (.neg (.le t₁ t₂)) :: Γ) Δ
      (polyCost ((unpackAtomPoly pBody t₁ t₂).eval M)
        (translateBussFormPol false m env (.neg (.le t₁ t₂)) :: Γ) Δ) :=
  let hSpec := compileLeCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  let dU := g1StarB_unpackNegSigmaL_auto
    (compileLeCircuit m env t₁ t₂).1 (compileLeCircuit m env t₁ t₂).2 Γ Δ _
    hSpec.1 hSpec.2.2.1 dCont
  let hb := atomDualPoly_bounds (compileLeCircuit m env t₁ t₂).1.size
    (compileLeCircuit m env t₁ t₂).1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hSpec.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM))
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  dU.mono (unpackAtomFalseL_arith
    (compileLeCircuit m env t₁ t₂).1.size (compileLeCircuit m env t₁ t₂).1.maxLeafSize
    (pBody.eval M) (circuitPackBudget (compileLeCircuit m env t₁ t₂).1 + 40)
    (qListSize (circuitDefList (compileLeCircuit m env t₁ t₂).1
      (freshBase (compileLeCircuit m env t₁ t₂).1 Γ Δ))) M
    pBody (atomDualPoly t₁ t₂)
    (Nat.le_refl _) hb.2.2.2
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
    (qListSize_circuitDefListAux_le _ (compileLeCircuit m env t₁ t₂).1.gatesRev)
    (Nat.le_trans (Nat.add_le_add_left (by decide : 40 ≤ 60) _) hb.1)
    (circuitDefListAux_length _ (compileLeCircuit m env t₁ t₂).1.gatesRev)
    (Nat.le_refl _) (Nat.le_refl 2))

/-- Reflexive bit-vector congruence for two `addInputVec` instances of the same atomic `v`. -/
def g0StarB_addInputVec_same_congr {W : Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
    {v : BitVecQ W} (hv : BitVecAtom v)
    (e₁ : (addInputVec c₁ v).circuit.Extends cTot₁)
    (e₂ : (addInputVec c₂ v).circuit.Extends cTot₂)
    {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ)
    (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b₁ (addInputVec c₁ v).wires)
        (circuitBitVec b₂ (addInputVec c₂ v).wires) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (W * 4400 + 4400) Γ Δ) := by
  let w₁ := circuitBitVec b₁ (addInputVec c₁ v).wires
  let w₂ := circuitBitVec b₂ (addInputVec c₂ v).wires
  have hw₁ : BitVecAtom w₁ := bitVecAtom_circuitBitVec b₁ _
  have hw₂ : BitVecAtom w₂ := bitVecAtom_circuitBitVec b₂ _
  have hm₁ := mem_bvBitEq_addInputVec v e₁ hDef₁
  have hm₂ := mem_bvBitEq_addInputVec v e₂ hDef₂
  have hSelf : Nat.max W W = W := Nat.max_self W
  exact (g0StarBAccumCuts (bvBitEq w₁ w₂) (isQFree_bvBitEq hw₁ hw₂) 4350 7 BCont (Nat.max W W)
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hw₁ hw₂ k))
    (fun k hk => by
      let Γk := accumList (bvBitEq w₁ w₂) k ++ Γ
      have m1 : bvBitEq w₁ v k ∈ Γk := List.mem_append_right _ (hm₁ k hk)
      have m2 : bvBitEq w₂ v k ∈ Γk := List.mem_append_right _ (hm₂ k hk)
      exact (g0StarBRule (k := 3) ![bitAt w₁ k, bitAt v k, bitAt w₂ k]
        (fun r => by
          fin_cases r
          · exact isQFree_bitAt hw₁ k
          · exact isQFree_bitAt hv k
          · exact isQFree_bitAt hw₂ k)
        [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 2) (.var 1)]
        (BoolForm.iff (.var 0) (.var 2)) Γk Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact m1
          · exact m2)
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r
          · exact Nat.le_of_eq (qSize_bitAt hw₁ k)
          · exact Nat.le_of_eq (qSize_bitAt hv k)
          · exact Nat.le_of_eq (qSize_bitAt hw₂ k))
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> decide), by decide⟩).mono
        (polyCost_mono (by decide) Γk Δ))
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by rw [hSelf]; omega) Γ Δ) BCont)

/-- Any two compilations of the same pure `PV₁` term `t` over the same atomic environment `env`
agree bitwise in `G_0^*` with zero extra context hypotheses. -/
def g0StarB_compileTerm_sameEnv_congr {ctx : Nat} (t : PV1Term false ctx) :
    ∀ {c₁ c₂ cTot₁ cTot₂ : QCircuit} {m : Fin ctx → Nat}
      (env : ∀ i : Fin ctx, BitVecQ (m i)) (_hA : ∀ i, BitVecAtom (env i))
      (M : Nat) (_hM : maxBitBound m ≤ M)
      (_e₁ : (compileTerm c₁ m env t).circuit.Extends cTot₁)
      (_e₂ : (compileTerm c₂ m env t).circuit.Extends cTot₂)
      {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat)
      (_hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ)
      (_hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
      (_dCont : GStarBounded 0
        (bvEqList (circuitBitVec b₁ (compileTerm c₁ m env t).wires)
          (circuitBitVec b₂ (compileTerm c₂ m env t).wires) ++ Γ) Δ BCont),
      GStarBounded 0 Γ Δ (BCont + polyCost ((termCongrPoly t).eval M) Γ Δ) :=
  fun {c₁ c₂ cTot₁ cTot₂ m} => match t with
  | .var i => by
      intro env hA M hM e₁ e₂ b₁ b₂ Γ Δ BCont hDef₁ hDef₂ dCont
      have hw : m i ≤ M := Nat.le_trans (le_maxBitBound m i) hM
      exact (g0StarB_addInputVec_same_congr (hA i) e₁ e₂ BCont hDef₁ hDef₂ dCont).mono
        (Nat.add_le_add_left (polyCost_mono (by
          simp only [termCongrPoly, PolyBound.eval, Nat.pow_one]
          omega) Γ Δ) BCont)
  | .app f args => by
      intro env hA M hM e₁ e₂ b₁ b₂ Γ Δ BCont hDef₁ hDef₂ dCont
      dsimp only [compileTerm] at e₁ e₂ dCont
      let rArgs₁ := compileTermFam c₁ (fun j c' => compileTerm c' m env (args j))
      let rArgs₂ := compileTermFam c₂ (fun j c' => compileTerm c' m env (args j))
      let rOut₁ := compileFunc rArgs₁.circuit f rArgs₁.wires rArgs₁.lt
      let rOut₂ := compileFunc rArgs₂.circuit f rArgs₂.wires rArgs₂.lt
      have eOut₁ : rOut₁.circuit.Extends cTot₁ := e₁
      have eOut₂ : rOut₂.circuit.Extends cTot₂ := e₂
      have eArgs₁ : rArgs₁.circuit.Extends cTot₁ :=
        rArgs₁.circuit.extends_trans (rArgs₁.circuit.extends_of_logicExtends rOut₁.ext) eOut₁
      have eArgs₂ : rArgs₂.circuit.Extends cTot₂ :=
        rArgs₂.circuit.extends_trans (rArgs₂.circuit.extends_of_logicExtends rOut₂.ext) eOut₂
      let M' := (maxPolyFin (fun j => termBitPoly (args j))).eval M
      have hM' : maxBitBound (fun j => termWidth m (args j)) ≤ M' :=
        maxBitBound_le fun j => Nat.le_trans (termWidth_le_poly m (args j))
          (Nat.le_trans ((termBitPoly (args j)).eval_mono hM)
            (le_eval_maxPolyFin (fun r => termBitPoly (args r)) j M))
      let KFam := sumFinVec (fun j => Nat.max (termWidth m (args j)) (termWidth m (args j)))
      let KOut := Nat.max (funcOutWidth f (fun j => termWidth m (args j)))
        (funcOutWidth f (fun j => termWidth m (args j)))
      let dPipe := g0StarB_pipe_ctx
        (K₁ := KFam) (Q₁ := 7 * KFam) (K₂ := KOut) (Q₂ := KOut * 7)
        (Nat.le_of_eq (famEqList_length b₁ b₂ rArgs₁.wires rArgs₂.wires))
        (qListSize_famEqList_le b₁ b₂ rArgs₁.wires rArgs₂.wires)
        (Nat.le_of_eq (accumList_length _ _))
        (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq
          (qSize_bvBitEq (bitVecAtom_circuitBitVec b₁ _) (bitVecAtom_circuitBitVec b₂ _) k)))
        (fun B dB => g0StarB_compileTermFam_congr
          (fun j c' => compileTerm c' m env (args j))
          (fun j c' => compileTerm c' m env (args j))
          eArgs₁ eArgs₂ (fun j => (termCongrPoly (args j)).eval M) B
          (fun j c₁' c₂' ex₁ ex₂ {Γ'} B' hSub dB' =>
            g0StarB_compileTerm_sameEnv_congr (args j) env hA M hM ex₁ ex₂ B'
              (fun φ hφ => hSub φ (hDef₁ φ hφ)) (fun φ hφ => hSub φ (hDef₂ φ hφ)) dB')
          dB)
        (fun B dB => g0StarB_compileFunc_bvEq_congr f rArgs₁.wires rArgs₂.wires rArgs₁.lt rArgs₂.lt
          M' hM' hM' eOut₁ eOut₂ B
          (fun φ hφ => List.mem_append_right _ (hDef₁ φ hφ))
          (fun φ hφ => List.mem_append_right _ (hDef₂ φ hφ))
          (fun j r hr => List.mem_append_left _ (mem_famEqList b₁ b₂ rArgs₁.wires rArgs₂.wires j hr))
          dB)
        dCont
      exact dPipe.mono (Nat.add_le_add_left (polyCost_mono (by
        have hSumA : sumFinVec (fun j => (termCongrPoly (args j)).eval M) ≤
            (sumPolyFin (fun j => termCongrPoly (args j))).eval M :=
          sumFinVec_le_sumPolyFin _ _ M (fun _ => Nat.le_refl _)
        have hSumW : KFam ≤ (sumPolyFin (fun j => termBitPoly (args j))).eval M :=
          sumFinVec_le_sumPolyFin _ _ M fun j =>
            Nat.max_le.mpr
              ⟨Nat.le_trans (termWidth_le_poly m (args j)) ((termBitPoly (args j)).eval_mono hM),
               Nat.le_trans (termWidth_le_poly m (args j)) ((termBitPoly (args j)).eval_mono hM)⟩
        have hKOutLe : KOut ≤ ((lenPoly f).comp (maxPolyFin (fun j => termBitPoly (args j)))).eval M :=
          Nat.max_le.mpr
            ⟨Nat.le_trans (funcOutWidth_le_lenPoly f _)
              (Nat.le_trans ((lenPoly f).eval_mono hM') (PolyBound.le_eval_comp _ _ M)),
             Nat.le_trans (funcOutWidth_le_lenPoly f _)
              (Nat.le_trans ((lenPoly f).eval_mono hM') (PolyBound.le_eval_comp _ _ M))⟩
        have hFLe : (funcCongrPoly f).eval M' ≤
            ((funcCongrPoly f).comp (maxPolyFin (fun j => termBitPoly (args j)))).eval M :=
          PolyBound.le_eval_comp _ _ M
        simp only [termCongrPoly]
        let mP := maxPolyFin (fun j => termBitPoly (args j))
        let pArgs := sumPolyFin (fun j => termCongrPoly (args j))
        let wSum := sumPolyFin (fun j => termBitPoly (args j))
        let wOut := (lenPoly f).comp mP
        let pF := (funcCongrPoly f).comp mP
        have ha1 := PolyBound.le_eval_add pArgs pF M
        have ha2 := PolyBound.le_eval_add (pArgs.add pF) ((PolyBound.const 16).mul wSum) M
        have ha3 := PolyBound.le_eval_add ((pArgs.add pF).add ((PolyBound.const 16).mul wSum))
          ((PolyBound.const 8).mul wOut) M
        have ha4 := PolyBound.le_eval_add
          (((pArgs.add pF).add ((PolyBound.const 16).mul wSum)).add ((PolyBound.const 8).mul wOut))
          (PolyBound.const 100) M
        dsimp only [mP, pArgs, wSum, wOut, pF] at ha1 ha2 ha3 ha4
        simp only [PolyBound.eval_mul, PolyBound.eval_const] at ha2 ha3 ha4 ⊢
        dsimp only [KFam, KOut, M'] at hSumW hKOutLe hFLe ⊢
        clear dPipe dCont eOut₁ eOut₂ eArgs₁ eArgs₂ rOut₁ rOut₂ rArgs₁ rArgs₂
          mP pArgs wSum wOut pF KFam KOut hM' M'
        omega) Γ Δ) BCont)

/-- Starting circuit before component `j` inside `compileTermFam c step`. -/
def compileTermFam_start : ∀ {m : Nat} {outWs : Fin m → Nat} (_c : QCircuit)
    (_step : ∀ (j : Fin m) (c' : QCircuit), TermCWireVec c' (outWs j)), Fin m → QCircuit
  | 0, _, _, _, j => Fin.elim0 j
  | _ + 1, _, c, step, j =>
      Fin.cases c (fun i => compileTermFam_start (step 0 c).circuit (fun r c' => step r.succ c') i) j

/-- Component `j` of `compileTermFam c step` extends into `(compileTermFam c step).circuit` with
identical output wires. -/
theorem compileTermFam_proj_spec : ∀ {m : Nat} {outWs : Fin m → Nat} (c : QCircuit)
    (step : ∀ (j : Fin m) (c' : QCircuit), TermCWireVec c' (outWs j)) (j : Fin m),
    (step j (compileTermFam_start c step j)).circuit.Extends (compileTermFam c step).circuit ∧
    (compileTermFam c step).wires j = (step j (compileTermFam_start c step j)).wires
  | 0, _, _, _, j => Fin.elim0 j
  | _ + 1, _, c, step, j => by
      cases j using Fin.cases with
      | zero =>
          exact ⟨(compileTermFam (step 0 c).circuit (fun i c' => step i.succ c')).ext, rfl⟩
      | succ i =>
          exact compileTermFam_proj_spec (step 0 c).circuit (fun r c' => step r.succ c') i

/-- Both `t₁` and `t₂` subcircuits inside `compileEqCircuit m env t₁ t₂` extend into `.1`. -/
theorem compileEqCircuit_parts_ext {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (t₁ t₂ : PV1Term false ctx) :
    (compileTerm QCircuit.empty m env t₁).circuit.Extends (compileEqCircuit m env t₁ t₂).1 ∧
    (compileTerm (compileTerm QCircuit.empty m env t₁).circuit m env t₂).circuit.Extends
      (compileEqCircuit m env t₁ t₂).1 := by
  dsimp only [compileEqCircuit]
  let r₁ := compileTerm QCircuit.empty m env t₁
  let r₂ := compileTerm r₁.circuit m env t₂
  let h1 := r₁.circuit.size_le_of_extends r₂.ext
  let rEq := addBvEqFlex r₂.circuit r₁.wires r₂.wires
    (fun j => Nat.lt_of_lt_of_le (r₁.lt j) h1) r₂.lt
  have e₂ : r₂.circuit.Extends rEq.circuit := r₂.circuit.extends_of_logicExtends rEq.ext
  exact ⟨r₁.circuit.extends_trans r₂.ext e₂, e₂⟩

/-- Bitwise identity `shiftRightWires 1 (Fin.cases w₀ u) zHalf = u` in `G_0^*` whenever `zHalf ↔ ⊥`
(`half(s0(t)) = t` and `half(s1(t)) = t`). -/
def g0StarB_shift1_cons_eq {W : Nat} (w₀ : Nat) (u : Fin W → Nat) (zHalf b : Nat)
    {Γ Δ : List QForm} (BCont : Nat) (hZ : qIff (.fvar (b + zHalf)) .bot ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b (shiftRightWires 1 (Fin.cases w₀ u) zHalf))
        (circuitBitVec b u) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((W + 1) * 1450 + 1450) Γ Δ) := by
  let sV := circuitBitVec b (shiftRightWires 1 (Fin.cases w₀ u) zHalf)
  let uV := circuitBitVec b u
  have hsA : BitVecAtom sV := bitVecAtom_circuitBitVec b _
  have huA : BitVecAtom uV := bitVecAtom_circuitBitVec b _
  have hMax : Nat.max (W + 1) W = W + 1 := Nat.max_eq_left (Nat.le_succ W)
  exact (g0StarBAccumCuts (bvBitEq sV uV) (isQFree_bvBitEq hsA huA) 1400 7 BCont
    (Nat.max (W + 1) W) (fun k _ => Nat.le_of_eq (qSize_bvBitEq hsA huA k))
    (fun k hk => by
      let Γk := accumList (bvBitEq sV uV) k ++ Γ
      if hkW : k < W then
        have hkLt : k < W + 1 := Nat.lt_succ_of_lt hkW
        have hk1 : k + 1 < W + 1 := by omega
        have hEqF : (⟨k + 1, hk1⟩ : Fin (W + 1)) = (⟨k, hkW⟩ : Fin W).succ := rfl
        have hGoal : bvBitEq sV uV k = qIff (.fvar (b + u ⟨k, hkW⟩)) (.fvar (b + u ⟨k, hkW⟩)) := by
          simp only [bvBitEq, sV, uV, shiftRightWires, bitAt, circuitBitVec, hkW, hkLt, hk1,
            ↓reduceDIte, hEqF, Fin.cases_succ]
        exact (g0StarBRule (k := 1) ![.fvar (b + u ⟨k, hkW⟩)] (fun r => by fin_cases r; rfl)
          [] (BoolForm.iff (.var 0) (.var 0)) Γk Δ (by decide) (fun _ h => nomatch h)
          1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
          ⟨(fun _ h => nomatch h), by decide⟩).castR (by rw [hGoal]; rfl)
      else
        have hkEq : k = W := by omega
        subst hkEq
        have hk1 : k < k + 1 := Nat.lt_succ_self k
        have hn1 : ¬(k + 1 < k + 1) := Nat.lt_irrefl (k + 1)
        have hn0 : ¬(k < k) := Nat.lt_irrefl k
        have hGoal : bvBitEq sV uV k = qIff (.fvar (b + zHalf)) .bot := by
          simp only [bvBitEq, sV, uV, shiftRightWires, bitAt, circuitBitVec, hk1, hn1, hn0,
            ↓reduceDIte]
        exact (GStarBounded.ax (Δ := bvBitEq sV uV k :: Δ)
          (qIff (.fvar (b + zHalf)) .bot) (List.mem_append_right _ hZ)
          (by rw [hGoal]; exact List.mem_cons_self)).mono (by
            have hs := seqSize_le_polyCost Γk (bvBitEq sV uV k :: Δ)
            have hE := polyCost_ext (P₁ := 1) (P₂ := 1400) (K := 1) (Q := 7) Γk Δ []
              [bvBitEq sV uV k]
              (by simp) (by rw [hGoal]; simp only [qListSize, qSize_qIff_fvar_bot]; decide)
              (by decide) (by decide)
            simp only [List.nil_append, List.cons_append] at hE
            exact Nat.le_trans hs (Nat.le_trans hE
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))))
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by rw [hMax]; omega) Γ Δ) BCont)

/-- `G_1^*` derivation of `PV1EqAx.zeroAx`. -/
def g1StarB_pv1Eq_zeroAx {ctx k : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (args : Fin k → PV1Term false ctx)
    (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.eq (.app (.zero k) args) zeroTerm) :: Δ)
      (polyCost ((proveEqPoly (PolyBound.const 0) (.app (.zero k) args) zeroTerm).eval M) Γ Δ) :=
  g1StarB_proveEqR env hA hM (.app (.zero k) args) zeroTerm (PolyBound.const 0) Γ Δ
    (fun _ {_ _} _ _ _ dB => dB.mono (Nat.le_add_right _ _))

/-- `G_1^*` derivation of `PV1EqAx.projAx`. -/
def g1StarB_pv1Eq_projAx {ctx k : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (i : Fin k) (args : Fin k → PV1Term false ctx)
    (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.eq (.app (.proj i) args) (args i)) :: Δ)
      (polyCost ((proveEqPoly (termCongrPoly (args i)) (.app (.proj i) args) (args i)).eval M) Γ Δ) :=
  g1StarB_proveEqR env hA hM (.app (.proj i) args) (args i) (termCongrPoly (args i)) Γ Δ
    (fun _ {_ _} B' _ hDef dB => by
      let step := fun (j : Fin k) (c' : QCircuit) => compileTerm c' m env (args j)
      let cStart := compileTermFam_start QCircuit.empty step i
      have hProj := compileTermFam_proj_spec QCircuit.empty step i
      have ⟨e₁, e₂⟩ := compileEqCircuit_parts_ext m env (.app (.proj i) args) (args i)
      have hExt₁ : (compileTerm cStart m env (args i)).circuit.Extends
          (compileEqCircuit m env (.app (.proj i) args) (args i)).1 :=
        (compileTerm cStart m env (args i)).circuit.extends_trans hProj.1 e₁
      have hWires : (compileTerm QCircuit.empty m env (.app (.proj i) args)).wires =
          (compileTerm cStart m env (args i)).wires := hProj.2
      exact g0StarB_compileTerm_sameEnv_congr (args i) env hA M hM hExt₁ e₂ B'
        hDef hDef (dB.castL (congrArg (fun w => bvEqList (circuitBitVec _ w) _ ++ _) hWires)))

/-- Polynomial `pBody` for `halfS0` and `halfS1`. -/
def halfSuccBodyPoly {ctx : Nat} (t : PV1Term false ctx) : PolyBound :=
  ((termCongrPoly t).add ((PolyBound.const 6000).mul ((termBitPoly t).add (PolyBound.const 2)))).add
    (PolyBound.const 8000)

/-- `G_1^*` derivation of `PV1EqAx.halfS0`. -/
def g1StarB_pv1Eq_halfS0 {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.eq (halfTerm (s0Term t)) t) :: Δ)
      (polyCost ((proveEqPoly (halfSuccBodyPoly t) (halfTerm (s0Term t)) t).eval M) Γ Δ) :=
  g1StarB_proveEqR env hA hM (halfTerm (s0Term t)) t (halfSuccBodyPoly t) Γ Δ
    (fun b {Γ' Δ'} B' _ hDef dB => by
      let cTot := (compileEqCircuit m env (halfTerm (s0Term t)) t).1
      let r₁ := compileTerm QCircuit.empty m env (halfTerm (s0Term t))
      let r₂ := compileTerm r₁.circuit m env t
      have ⟨e₁, e₂⟩ := compileEqCircuit_parts_ext m env (halfTerm (s0Term t)) t
      let rT := compileTerm QCircuit.empty m env t
      let rS0Z := addConstFalse rT.circuit
      let s0Wires : Fin (termWidth m t + 1) → Nat := Fin.cases rS0Z.wire rT.wires
      let rHalfZ := addConstFalse rS0Z.circuit
      have eHalfZ : rHalfZ.circuit.Extends cTot := e₁
      have eS0Z : rS0Z.circuit.Extends cTot :=
        rS0Z.circuit.extends_trans (rS0Z.circuit.extends_of_logicExtends rHalfZ.ext) eHalfZ
      have eT : rT.circuit.Extends cTot :=
        rT.circuit.extends_trans (rT.circuit.extends_of_logicExtends rS0Z.ext) eS0Z
      have mZ : qIff (.fvar (b + rHalfZ.wire)) .bot ∈ Γ' := mem_addConstFalse eHalfZ hDef
      let dChain := g0StarB_chain_bvEq
        (bitVecAtom_circuitBitVec b (shiftRightWires 1 s0Wires rHalfZ.wire))
        (bitVecAtom_circuitBitVec b rT.wires)
        (bitVecAtom_circuitBitVec b r₂.wires)
        (fun {_} B hSub dC =>
          g0StarB_shift1_cons_eq rS0Z.wire rT.wires rHalfZ.wire b B (hSub _ mZ) dC)
        (fun {_} B hSub dC =>
          g0StarB_compileTerm_sameEnv_congr t env hA M hM eT e₂ B
            (fun _ h => hSub _ (hDef _ h)) (fun _ h => hSub _ (hDef _ h)) dC)
        dB
      refine dChain.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ' Δ') B')
      have hWt : termWidth m t ≤ (termBitPoly t).eval M :=
        Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
      have hMax1 : Nat.max (termWidth m t + 1) (termWidth m t) = termWidth m t + 1 :=
        Nat.max_eq_left (Nat.le_succ _)
      have hMax2 : Nat.max (termWidth m t) (termWidth m t) = termWidth m t := Nat.max_self _
      simp only [halfSuccBodyPoly]
      let w2 := (termBitPoly t).add (PolyBound.const 2)
      let tW := (PolyBound.const 6000).mul w2
      have hw := PolyBound.le_eval_add (termBitPoly t) (PolyBound.const 2) M
      have ha1 := PolyBound.le_eval_add (termCongrPoly t) tW M
      have ha2 := PolyBound.le_eval_add ((termCongrPoly t).add tW) (PolyBound.const 8000) M
      dsimp only [tW, w2] at hw ha1 ha2
      simp only [PolyBound.eval_mul, PolyBound.eval_const] at hw ha1 ha2 ⊢
      rw [hMax1, hMax2]
      clear dChain dB mZ eT eS0Z eHalfZ rHalfZ s0Wires rS0Z rT e₁ e₂ r₂ r₁ cTot hDef
      omega)

/-- `G_1^*` derivation of `PV1EqAx.halfS1`. -/
def g1StarB_pv1Eq_halfS1 {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.eq (halfTerm (s1Term t)) t) :: Δ)
      (polyCost ((proveEqPoly (halfSuccBodyPoly t) (halfTerm (s1Term t)) t).eval M) Γ Δ) :=
  g1StarB_proveEqR env hA hM (halfTerm (s1Term t)) t (halfSuccBodyPoly t) Γ Δ
    (fun b {Γ' Δ'} B' _ hDef dB => by
      let cTot := (compileEqCircuit m env (halfTerm (s1Term t)) t).1
      let r₁ := compileTerm QCircuit.empty m env (halfTerm (s1Term t))
      let r₂ := compileTerm r₁.circuit m env t
      have ⟨e₁, e₂⟩ := compileEqCircuit_parts_ext m env (halfTerm (s1Term t)) t
      let rT := compileTerm QCircuit.empty m env t
      let rS1O := addConstTrue rT.circuit
      let s1Wires : Fin (termWidth m t + 1) → Nat := Fin.cases rS1O.wire rT.wires
      let rHalfZ := addConstFalse rS1O.circuit
      have eHalfZ : rHalfZ.circuit.Extends cTot := e₁
      have eS1O : rS1O.circuit.Extends cTot :=
        rS1O.circuit.extends_trans (rS1O.circuit.extends_of_logicExtends rHalfZ.ext) eHalfZ
      have eT : rT.circuit.Extends cTot :=
        rT.circuit.extends_trans (rT.circuit.extends_of_logicExtends rS1O.ext) eS1O
      have mZ : qIff (.fvar (b + rHalfZ.wire)) .bot ∈ Γ' := mem_addConstFalse eHalfZ hDef
      let dChain := g0StarB_chain_bvEq
        (bitVecAtom_circuitBitVec b (shiftRightWires 1 s1Wires rHalfZ.wire))
        (bitVecAtom_circuitBitVec b rT.wires)
        (bitVecAtom_circuitBitVec b r₂.wires)
        (fun {_} B hSub dC =>
          g0StarB_shift1_cons_eq rS1O.wire rT.wires rHalfZ.wire b B (hSub _ mZ) dC)
        (fun {_} B hSub dC =>
          g0StarB_compileTerm_sameEnv_congr t env hA M hM eT e₂ B
            (fun _ h => hSub _ (hDef _ h)) (fun _ h => hSub _ (hDef _ h)) dC)
        dB
      refine dChain.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ' Δ') B')
      have hWt : termWidth m t ≤ (termBitPoly t).eval M :=
        Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
      have hMax1 : Nat.max (termWidth m t + 1) (termWidth m t) = termWidth m t + 1 :=
        Nat.max_eq_left (Nat.le_succ _)
      have hMax2 : Nat.max (termWidth m t) (termWidth m t) = termWidth m t := Nat.max_self _
      simp only [halfSuccBodyPoly]
      let w2 := (termBitPoly t).add (PolyBound.const 2)
      let tW := (PolyBound.const 6000).mul w2
      have hw := PolyBound.le_eval_add (termBitPoly t) (PolyBound.const 2) M
      have ha1 := PolyBound.le_eval_add (termCongrPoly t) tW M
      have ha2 := PolyBound.le_eval_add ((termCongrPoly t).add tW) (PolyBound.const 8000) M
      dsimp only [tW, w2] at hw ha1 ha2
      simp only [PolyBound.eval_mul, PolyBound.eval_const] at hw ha1 ha2 ⊢
      rw [hMax1, hMax2]
      clear dChain dB mZ eT eS1O eHalfZ rHalfZ s1Wires rS1O rT e₁ e₂ r₂ r₁ cTot hDef
      omega)

/-- Polynomial `pBody` for `condZero`. -/
def condZeroBodyPoly {ctx : Nat} (t e : PV1Term false ctx) : PolyBound :=
  ((termCongrPoly e).add ((PolyBound.const 16000).mul
    (((termBitPoly t).max (termBitPoly e)).add (PolyBound.const 2)))).add (PolyBound.const 10000)

/-- `G_0^*` bitwise equality `cond(0, t, e) = e` over abstract ambient circuit `cTot`. -/
def g0StarB_condZero_bvEq {ctx : Nat} {c₁ c₂ cTot : QCircuit} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (M : Nat) (hM : maxBitBound m ≤ M) (t e : PV1Term false ctx)
    (e₁ : (compileTerm c₁ m env (condTerm zeroTerm t e)).circuit.Extends cTot)
    (e₂ : (compileTerm c₂ m env e).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b (compileTerm c₁ m env (condTerm zeroTerm t e)).wires)
        (circuitBitVec b (compileTerm c₂ m env e).wires) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((condZeroBodyPoly t e).eval M) Γ Δ) := by
  let step := fun (j : Fin 3) (c' : QCircuit) => compileTerm c' m env (vec3 zeroTerm t e j)
  let rArgs := compileTermFam c₁ step
  let rZ := addIsZero rArgs.circuit (rArgs.wires 0) (rArgs.lt 0)
  let hs := rArgs.circuit.size_le_of_extends (rArgs.circuit.extends_of_logicExtends rZ.ext)
  let W1 := termWidth m (vec3 zeroTerm t e 1)
  let W2 := termWidth m (vec3 zeroTerm t e 2)
  let Wmax := Nat.max W1 W2
  let rI := addBvIte rZ.circuit Wmax rZ.wire (rArgs.wires 2) (rArgs.wires 1) rZ.lt
    (fun j => Nat.lt_of_lt_of_le (rArgs.lt 2 j) hs)
    (fun j => Nat.lt_of_lt_of_le (rArgs.lt 1 j) hs)
  have eI : rI.circuit.Extends cTot := e₁
  have eZ : rZ.circuit.Extends cTot :=
    rZ.circuit.extends_trans (rZ.circuit.extends_of_logicExtends rI.ext) eI
  have eArgs : rArgs.circuit.Extends cTot :=
    rArgs.circuit.extends_trans (rArgs.circuit.extends_of_logicExtends rZ.ext) eZ
  have hProj2 := compileTermFam_proj_spec c₁ step 2
  have eE₁ : (compileTerm (compileTermFam_start c₁ step 2) m env e).circuit.Extends cTot :=
    (compileTerm (compileTermFam_start c₁ step 2) m env e).circuit.extends_trans hProj2.1 eArgs
  have hW2Eq : W2 = termWidth m e := rfl
  have hW1Eq : W1 = termWidth m t := rfl
  have hW0 : termWidth m (vec3 zeroTerm t e 0) = 0 := rfl
  have hWires2 : rArgs.wires 2 =
      (compileTerm (compileTermFam_start c₁ step 2) m env e).wires := hProj2.2
  let dZ := (g0StarB_addIsZero_intro (rArgs.wires 0) (rArgs.lt 0) eZ (Δ := Δ) hDef
    (fun j => Fin.elim0 (hW0 ▸ j))).mono
    (polyCost_mono (P₂ := 1500) (by rw [hW0, Nat.zero_mul, Nat.zero_add]) Γ Δ)
  let r₂ := compileTerm c₂ m env e
  let dIte := g0StarB_chain_bvEq
    (bitVecAtom_circuitBitVec b rI.wires)
    (bitVecAtom_circuitBitVec b (rArgs.wires 2))
    (bitVecAtom_circuitBitVec b r₂.wires)
    (fun {_} B hSub dC =>
      g0StarB_addBvIte_true (Nat.le_max_right W1 W2) eI B
        (fun _ h => hSub _ (List.mem_cons_of_mem _ (hDef _ h)))
        (hSub _ List.mem_cons_self) dC)
    (fun {_} B hSub dC =>
      g0StarB_compileTerm_sameEnv_congr e env hA M hM eE₁ e₂ B
        (fun _ h => hSub _ (List.mem_cons_of_mem _ (hDef _ h)))
        (fun _ h => hSub _ (List.mem_cons_of_mem _ (hDef _ h)))
        (dC.castL (congrArg (fun w => bvEqList (circuitBitVec _ w) _ ++ _) hWires2)))
    (dCont.weakenMidLPoly (.fvar (b + rZ.wire))
      (K := Wmax) (Q := 7 * Wmax)
      (by
        simp only [bvEqList, bvEqListN, accumList_length]
        exact Nat.max_le.mpr ⟨Nat.le_refl _, hW2Eq ▸ Nat.le_max_right W1 W2⟩)
      (by
        have hq := qListSize_accumList_le
          (bvBitEq (circuitBitVec b rI.wires) (circuitBitVec b r₂.wires)) 7
          (Nat.max Wmax (termWidth m e))
          (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec b _)
            (bitVecAtom_circuitBitVec b _) k))
        have hm : Nat.max Wmax (termWidth m e) ≤ Wmax :=
          Nat.max_le.mpr ⟨Nat.le_refl _, hW2Eq ▸ Nat.le_max_right W1 W2⟩
        dsimp only [bvEqList, bvEqListN]; omega))
  let dIte' := dIte.mono ((Nat.add_assoc BCont _ _).le.trans
    (Nat.add_le_add_left (polyCost_add_self (.fvar (b + rZ.wire) :: Γ) Δ) BCont))
  let dCut := g0StarB_cut_single_cont (.fvar (b + rZ.wire)) 1 rfl (Nat.le_refl 1) dZ dIte'
  refine dCut.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ Δ) BCont)
  have hWmax : Wmax ≤ ((termBitPoly t).max (termBitPoly e)).eval M := by
    dsimp only [Wmax]; rw [hW1Eq, hW2Eq]
    exact Nat.max_le.mpr
      ⟨Nat.le_trans (termWidth_le_poly m t)
        (Nat.le_trans ((termBitPoly t).eval_mono hM) (PolyBound.le_eval_max_left _ _ M)),
       Nat.le_trans (termWidth_le_poly m e)
        (Nat.le_trans ((termBitPoly e).eval_mono hM) (PolyBound.le_eval_max_right _ _ M))⟩
  have hWe : termWidth m e ≤ Wmax := hW2Eq ▸ Nat.le_max_right W1 W2
  have hM1e : Nat.max Wmax (termWidth m e) = Wmax := Nat.max_eq_left hWe
  have hM1 : Nat.max Wmax W2 = Wmax := Nat.max_eq_left (Nat.le_max_right W1 W2)
  have hM2 : Nat.max W2 (termWidth m e) = termWidth m e := by rw [hW2Eq]; exact Nat.max_self _
  have hw := PolyBound.le_eval_add ((termBitPoly t).max (termBitPoly e)) (PolyBound.const 2) M
  have ha1 := PolyBound.le_eval_add (termCongrPoly e)
    ((PolyBound.const 16000).mul (((termBitPoly t).max (termBitPoly e)).add (PolyBound.const 2))) M
  have ha2 := PolyBound.le_eval_add
    ((termCongrPoly e).add
      ((PolyBound.const 16000).mul (((termBitPoly t).max (termBitPoly e)).add (PolyBound.const 2))))
    (PolyBound.const 10000) M
  simp only [PolyBound.eval_mul, PolyBound.eval_const] at hw ha1 ha2
  rw [hM1e, hM1, hM2]
  have hPure : ∀ (W We Pe Bw A1 Out : Nat),
      We ≤ W → W ≤ Bw → Pe + (16000 + 1) * (Bw + (2 + 1)) ≤ A1 → A1 + (10000 + 1) ≤ Out →
      1500 + (32 + W + 7 * W +
        ((W + 1) * 10500 + 10500 + Pe + W * 4320 + 16 * W + 16 * We + 4500)) + 1 + 6 ≤ Out := by
    intro W We Pe Bw A1 Out h1 h2 h3 h4
    clear dCut dIte' dIte dZ dCont hWires2 eE₁ hProj2 eArgs eZ eI rI hs rZ rArgs step r₂ e₁ e₂
      hDef hw ha1 ha2 hM1e hM1 hM2 hWe hWmax hW1Eq hW2Eq hW0
    have hmW : (W + 2) * 15000 ≤ (16000 + 1) * (Bw + (2 + 1)) := by
      rw [Nat.mul_comm (W + 2)]
      exact Nat.mul_le_mul (by decide) (by omega)
    have hSub : (W + 1) * 10500 + 10500 + W * 4320 + 16 * W + 16 * We + 7 * W + W ≤
        (W + 2) * 15000 := by
      clear hmW h3 h4 h2; omega
    have hY := Nat.le_trans hSub hmW
    have hEq : 1500 + (32 + W + 7 * W +
        ((W + 1) * 10500 + 10500 + Pe + W * 4320 + 16 * W + 16 * We + 4500)) + 1 + 6 =
        (Pe + ((W + 1) * 10500 + 10500 + W * 4320 + 16 * W + 16 * We + 7 * W + W)) +
          (1500 + 32 + 4500 + 1 + 6) := by ac_rfl
    rw [hEq]
    exact Nat.le_trans
      (Nat.add_le_add (Nat.le_trans (Nat.add_le_add_left hY Pe) h3) (by decide)) h4
  exact hPure Wmax (termWidth m e) ((termCongrPoly e).eval M)
    (((termBitPoly t).max (termBitPoly e)).eval M) _ ((condZeroBodyPoly t e).eval M)
    hWe hWmax
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _) ha1)
    ha2

/-- `G_1^*` derivation of `PV1EqAx.condZero`. -/
def g1StarB_pv1Eq_condZero {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t e : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.eq (condTerm zeroTerm t e) e) :: Δ)
      (polyCost ((proveEqPoly (condZeroBodyPoly t e) (condTerm zeroTerm t e) e).eval M) Γ Δ) :=
  g1StarB_proveEqR env hA hM (condTerm zeroTerm t e) e (condZeroBodyPoly t e) Γ Δ
    (fun _ {_ _} B' _ hDef dB =>
      let ⟨e₁, e₂⟩ := compileEqCircuit_parts_ext m env (condTerm zeroTerm t e) e
      g0StarB_condZero_bvEq env hA M hM t e e₁ e₂ B' hDef dB)

/-- Both `t₁` and `t₂` subcircuits inside `compileLeCircuit m env t₁ t₂` extend into `.1`. -/
theorem compileLeCircuit_parts_ext {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (t₁ t₂ : PV1Term false ctx) :
    (compileTerm QCircuit.empty m env t₁).circuit.Extends (compileLeCircuit m env t₁ t₂).1 ∧
    (compileTerm (compileTerm QCircuit.empty m env t₁).circuit m env t₂).circuit.Extends
      (compileLeCircuit m env t₁ t₂).1 := by
  dsimp only [compileLeCircuit]
  let r₁ := compileTerm QCircuit.empty m env t₁
  let r₂ := compileTerm r₁.circuit m env t₂
  let h1 := r₁.circuit.size_le_of_extends r₂.ext
  let rLe := addBvLeFlex r₂.circuit r₁.wires r₂.wires
    (fun j => Nat.lt_of_lt_of_le (r₁.lt j) h1) r₂.lt
  have e₂ : r₂.circuit.Extends rLe.circuit := r₂.circuit.extends_of_logicExtends rLe.ext
  exact ⟨r₁.circuit.extends_trans r₂.ext e₂, e₂⟩

/-- Right implication introduction `.impR` when `d` measures `polyCost` over `(A :: Γ)` and `(B :: Δ)`. -/
def gStarB_impR_polyR {r : Nat} {Γ Δ : List QForm} (A B : QForm) {P : Nat} (ASz BSz : Nat)
    (hA : qSize A ≤ ASz) (hB : qSize B ≤ BSz)
    (d : GStarBounded r (A :: Γ) (B :: Δ) (polyCost P (A :: Γ) (B :: Δ))) :
    GStarBounded r Γ (.imp A B :: Δ) (polyCost (P + ASz + 2 * BSz + 12) Γ Δ) :=
  (gStarB_impR_poly A B ASz BSz hA hB (d.dropRPoly hB)).mono
    (polyCost_mono (by omega) Γ Δ)

/-- Polynomial `polyCost` envelope for conditional atomic implications `L → (r₁ = r₂)`. -/
def impAtomEqPoly {ctx : Nat} (pBody : PolyBound) (l₁ l₂ r₁ r₂ : PV1Term false ctx) : PolyBound :=
  ((unpackAtomPoly (proveEqPoly pBody r₁ r₂) l₁ l₂).add
    ((atomDualPoly l₁ l₂).add ((PolyBound.const 2).mul (atomDualPoly r₁ r₂)))).add
    (PolyBound.const 20)

/-- Pure `Nat` budget collapse helper for `impAtomEqPoly` (zero circuits in context). -/
theorem impAtomEqPoly_arith (M ASz BSz : Nat) (pU aL aR : PolyBound)
    (hA : ASz ≤ aL.eval M + 1) (hB : BSz ≤ aR.eval M) {Γ Δ : List QForm} :
    polyCost (pU.eval M + ASz + 2 * BSz + 12) Γ Δ ≤
      polyCost
        (((pU.add (aL.add ((PolyBound.const 2).mul aR))).add (PolyBound.const 20)).eval M) Γ Δ := by
  apply polyCost_mono
  have ha1 := PolyBound.le_eval_add aL ((PolyBound.const 2).mul aR) M
  have ha2 := PolyBound.le_eval_add pU (aL.add ((PolyBound.const 2).mul aR)) M
  have ha3 := PolyBound.le_eval_add (pU.add (aL.add ((PolyBound.const 2).mul aR)))
    (PolyBound.const 20) M
  simp only [PolyBound.eval_mul, PolyBound.eval_const] at ha1 ha3 ⊢
  omega

/-- High-level `G_1^*` combinator for `(l₁ = l₂) → (r₁ = r₂)`. -/
def g1StarB_proveImpEqEqR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (l₁ l₂ r₁ r₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBv : ∀ (bL bR : Nat) {Γ' Δ' : List QForm} (B' : Nat),
      .fvar (bL + (compileEqCircuit m env l₁ l₂).2) ∈ Γ' →
      (∀ φ ∈ circuitDefList (compileEqCircuit m env l₁ l₂).1 bL, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileEqCircuit m env r₁ r₂).1 bR, φ ∈ Γ') →
      GStarBounded 0
        (bvEqList (circuitBitVec bR (compileTerm QCircuit.empty m env r₁).wires)
          (circuitBitVec bR
            (compileTerm (compileTerm QCircuit.empty m env r₁).circuit m env r₂).wires) ++ Γ')
        Δ' B' →
      GStarBounded 0 Γ' Δ' (B' + polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env (.impl (.eq l₁ l₂) (.eq r₁ r₂)) :: Δ)
      (polyCost ((impAtomEqPoly pBody l₁ l₂ r₁ r₂).eval M) Γ Δ) :=
  let hSzL := (qSize_atomPol_le_dualPoly hA hM false l₁ l₂).1
  let hSzR := (qSize_atomPol_le_dualPoly hA hM true r₁ r₂).1
  let dEq := (g1StarB_proveEqR env hA hM r₁ r₂ pBody
    (.fvar (freshBase (compileEqCircuit m env l₁ l₂).1 Γ
        (translateBussFormPol true m env (.eq r₁ r₂) :: Δ) +
        (compileEqCircuit m env l₁ l₂).2) ::
      (circuitDefList (compileEqCircuit m env l₁ l₂).1
        (freshBase (compileEqCircuit m env l₁ l₂).1 Γ
          (translateBussFormPol true m env (.eq r₁ r₂) :: Δ)) ++ Γ))
    Δ
    (fun bR {_ _} B' hSubL hDefR dB =>
      hBv _ bR B' (hSubL _ List.mem_cons_self)
        (fun _ hφ => hSubL _ (List.mem_cons_of_mem _ (List.mem_append_left _ hφ)))
        hDefR dB)).mono (polyCost_mono_consR _ _ Δ (translateBussFormPol true m env (.eq r₁ r₂)))
  let dUn := g1StarB_unpackEqFalseL env hA hM l₁ l₂ (proveEqPoly pBody r₁ r₂) Γ
    (translateBussFormPol true m env (.eq r₁ r₂) :: Δ) dEq
  (gStarB_impR_polyR
    (translateBussFormPol false m env (.eq l₁ l₂))
    (translateBussFormPol true m env (.eq r₁ r₂))
    ((atomDualPoly l₁ l₂).eval M + 1) ((atomDualPoly r₁ r₂).eval M)
    (Nat.le_trans hSzL (Nat.le_succ _)) hSzR dUn).mono
    (impAtomEqPoly_arith M _ _ (unpackAtomPoly (proveEqPoly pBody r₁ r₂) l₁ l₂)
      (atomDualPoly l₁ l₂) (atomDualPoly r₁ r₂) (Nat.le_refl _) (Nat.le_refl _))

/-- High-level `G_1^*` combinator for `¬(l₁ = l₂) → (r₁ = r₂)`. -/
def g1StarB_proveImpNegEqEqR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (l₁ l₂ r₁ r₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBv : ∀ (bL bR : Nat) {Γ' Δ' : List QForm} (B' : Nat),
      .neg (.fvar (bL + (compileEqCircuit m env l₁ l₂).2)) ∈ Γ' →
      (∀ φ ∈ circuitDefList (compileEqCircuit m env l₁ l₂).1 bL, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileEqCircuit m env r₁ r₂).1 bR, φ ∈ Γ') →
      GStarBounded 0
        (bvEqList (circuitBitVec bR (compileTerm QCircuit.empty m env r₁).wires)
          (circuitBitVec bR
            (compileTerm (compileTerm QCircuit.empty m env r₁).circuit m env r₂).wires) ++ Γ')
        Δ' B' →
      GStarBounded 0 Γ' Δ' (B' + polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env (.impl (.neg (.eq l₁ l₂)) (.eq r₁ r₂)) :: Δ)
      (polyCost ((impAtomEqPoly pBody l₁ l₂ r₁ r₂).eval M) Γ Δ) :=
  let hSzL := (qSize_atomPol_le_dualPoly hA hM true l₁ l₂).1
  let hSzR := (qSize_atomPol_le_dualPoly hA hM true r₁ r₂).1
  let dEq := (g1StarB_proveEqR env hA hM r₁ r₂ pBody
    (.neg (.fvar (freshBase (compileEqCircuit m env l₁ l₂).1 Γ
        (translateBussFormPol true m env (.eq r₁ r₂) :: Δ) +
        (compileEqCircuit m env l₁ l₂).2)) ::
      (circuitDefList (compileEqCircuit m env l₁ l₂).1
        (freshBase (compileEqCircuit m env l₁ l₂).1 Γ
          (translateBussFormPol true m env (.eq r₁ r₂) :: Δ)) ++ Γ))
    Δ
    (fun bR {_ _} B' hSubL hDefR dB =>
      hBv _ bR B' (hSubL _ List.mem_cons_self)
        (fun _ hφ => hSubL _ (List.mem_cons_of_mem _ (List.mem_append_left _ hφ)))
        hDefR dB)).mono (polyCost_mono_consR _ _ Δ (translateBussFormPol true m env (.eq r₁ r₂)))
  let dUn := g1StarB_unpackNegEqFalseL env hA hM l₁ l₂ (proveEqPoly pBody r₁ r₂) Γ
    (translateBussFormPol true m env (.eq r₁ r₂) :: Δ) dEq
  (gStarB_impR_polyR
    (translateBussFormPol false m env (.neg (.eq l₁ l₂)))
    (translateBussFormPol true m env (.eq r₁ r₂))
    ((atomDualPoly l₁ l₂).eval M + 1) ((atomDualPoly r₁ r₂).eval M)
    (Nat.add_le_add_right hSzL 1) hSzR dUn).mono
    (impAtomEqPoly_arith M _ _ (unpackAtomPoly (proveEqPoly pBody r₁ r₂) l₁ l₂)
      (atomDualPoly l₁ l₂) (atomDualPoly r₁ r₂) (Nat.le_refl _) (Nat.le_refl _))

/-- High-level `G_1^*` combinator for `(l₁ ≤ l₂) → (r₁ = r₂)`. -/
def g1StarB_proveImpLeEqR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (l₁ l₂ r₁ r₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBv : ∀ (bL bR : Nat) {Γ' Δ' : List QForm} (B' : Nat),
      .fvar (bL + (compileLeCircuit m env l₁ l₂).2) ∈ Γ' →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env l₁ l₂).1 bL, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileEqCircuit m env r₁ r₂).1 bR, φ ∈ Γ') →
      GStarBounded 0
        (bvEqList (circuitBitVec bR (compileTerm QCircuit.empty m env r₁).wires)
          (circuitBitVec bR
            (compileTerm (compileTerm QCircuit.empty m env r₁).circuit m env r₂).wires) ++ Γ')
        Δ' B' →
      GStarBounded 0 Γ' Δ' (B' + polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env (.impl (.le l₁ l₂) (.eq r₁ r₂)) :: Δ)
      (polyCost ((impAtomEqPoly pBody l₁ l₂ r₁ r₂).eval M) Γ Δ) :=
  let hSzL := (qSize_atomPol_le_dualPoly hA hM false l₁ l₂).2
  let hSzR := (qSize_atomPol_le_dualPoly hA hM true r₁ r₂).1
  let dEq := (g1StarB_proveEqR env hA hM r₁ r₂ pBody
    (.fvar (freshBase (compileLeCircuit m env l₁ l₂).1 Γ
        (translateBussFormPol true m env (.eq r₁ r₂) :: Δ) +
        (compileLeCircuit m env l₁ l₂).2) ::
      (circuitDefList (compileLeCircuit m env l₁ l₂).1
        (freshBase (compileLeCircuit m env l₁ l₂).1 Γ
          (translateBussFormPol true m env (.eq r₁ r₂) :: Δ)) ++ Γ))
    Δ
    (fun bR {_ _} B' hSubL hDefR dB =>
      hBv _ bR B' (hSubL _ List.mem_cons_self)
        (fun _ hφ => hSubL _ (List.mem_cons_of_mem _ (List.mem_append_left _ hφ)))
        hDefR dB)).mono (polyCost_mono_consR _ _ Δ (translateBussFormPol true m env (.eq r₁ r₂)))
  let dUn := g1StarB_unpackLeFalseL env hA hM l₁ l₂ (proveEqPoly pBody r₁ r₂) Γ
    (translateBussFormPol true m env (.eq r₁ r₂) :: Δ) dEq
  (gStarB_impR_polyR
    (translateBussFormPol false m env (.le l₁ l₂))
    (translateBussFormPol true m env (.eq r₁ r₂))
    ((atomDualPoly l₁ l₂).eval M + 1) ((atomDualPoly r₁ r₂).eval M)
    (Nat.le_trans hSzL (Nat.le_succ _)) hSzR dUn).mono
    (impAtomEqPoly_arith M _ _ (unpackAtomPoly (proveEqPoly pBody r₁ r₂) l₁ l₂)
      (atomDualPoly l₁ l₂) (atomDualPoly r₁ r₂) (Nat.le_refl _) (Nat.le_refl _))

/-- High-level `G_1^*` combinator for `¬(l₁ ≤ l₂) → (r₁ = r₂)`. -/
def g1StarB_proveImpNegLeEqR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (l₁ l₂ r₁ r₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBv : ∀ (bL bR : Nat) {Γ' Δ' : List QForm} (B' : Nat),
      .neg (.fvar (bL + (compileLeCircuit m env l₁ l₂).2)) ∈ Γ' →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env l₁ l₂).1 bL, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileEqCircuit m env r₁ r₂).1 bR, φ ∈ Γ') →
      GStarBounded 0
        (bvEqList (circuitBitVec bR (compileTerm QCircuit.empty m env r₁).wires)
          (circuitBitVec bR
            (compileTerm (compileTerm QCircuit.empty m env r₁).circuit m env r₂).wires) ++ Γ')
        Δ' B' →
      GStarBounded 0 Γ' Δ' (B' + polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env (.impl (.neg (.le l₁ l₂)) (.eq r₁ r₂)) :: Δ)
      (polyCost ((impAtomEqPoly pBody l₁ l₂ r₁ r₂).eval M) Γ Δ) :=
  let hSzL := (qSize_atomPol_le_dualPoly hA hM true l₁ l₂).2
  let hSzR := (qSize_atomPol_le_dualPoly hA hM true r₁ r₂).1
  let dEq := (g1StarB_proveEqR env hA hM r₁ r₂ pBody
    (.neg (.fvar (freshBase (compileLeCircuit m env l₁ l₂).1 Γ
        (translateBussFormPol true m env (.eq r₁ r₂) :: Δ) +
        (compileLeCircuit m env l₁ l₂).2)) ::
      (circuitDefList (compileLeCircuit m env l₁ l₂).1
        (freshBase (compileLeCircuit m env l₁ l₂).1 Γ
          (translateBussFormPol true m env (.eq r₁ r₂) :: Δ)) ++ Γ))
    Δ
    (fun bR {_ _} B' hSubL hDefR dB =>
      hBv _ bR B' (hSubL _ List.mem_cons_self)
        (fun _ hφ => hSubL _ (List.mem_cons_of_mem _ (List.mem_append_left _ hφ)))
        hDefR dB)).mono (polyCost_mono_consR _ _ Δ (translateBussFormPol true m env (.eq r₁ r₂)))
  let dUn := g1StarB_unpackNegLeFalseL env hA hM l₁ l₂ (proveEqPoly pBody r₁ r₂) Γ
    (translateBussFormPol true m env (.eq r₁ r₂) :: Δ) dEq
  (gStarB_impR_polyR
    (translateBussFormPol false m env (.neg (.le l₁ l₂)))
    (translateBussFormPol true m env (.eq r₁ r₂))
    ((atomDualPoly l₁ l₂).eval M + 1) ((atomDualPoly r₁ r₂).eval M)
    (Nat.add_le_add_right hSzL 1) hSzR dUn).mono
    (impAtomEqPoly_arith M _ _ (unpackAtomPoly (proveEqPoly pBody r₁ r₂) l₁ l₂)
      (atomDualPoly l₁ l₂) (atomDualPoly r₁ r₂) (Nat.le_refl _) (Nat.le_refl _))

/-- Pure `Nat` budget helper for `g0StarB_notIsZero_of_notEqZero`. -/
theorem notIsZero_true_arith (W : Nat) :
    (((W + 1) * 10550 + 10550 + 1400 + 1 + 5 + W + W * 7) +
      (W * (W * 1500 + 3000 + 7 + 2) + (W * 1500 + 3000) + 1)) ≤
      (W + 1) * (W + 1) * 16000 + 25000 := by
  have hSq : W + 1 ≤ (W + 1) * (W + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hM : W * (W * 1500 + 3000 + 7 + 2) ≤ (W + 1) * ((W + 1) * 3010) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hM' : W * (W * 1500 + 3000 + 7 + 2) ≤ (W + 1) * (W + 1) * 3010 := by
    simpa only [Nat.mul_assoc] using hM
  have hLin : ∀ (X Z : Nat), W + 1 ≤ Z → X ≤ Z * 3010 →
      (((W + 1) * 10550 + 10550 + 1400 + 1 + 5 + W + W * 7) +
        (X + (W * 1500 + 3000) + 1)) ≤ Z * 16000 + 25000 := by
    intro X Z _ _; clear hSq hM hM'; omega
  exact hLin _ _ hSq hM'

/-- From `¬(uL = 0)` (`addBvEqFlex uL v0` negated in `Γ`) and bitwise agreement `uL = uR`
(`hW : W₁ = W₂`), derive `¬(addIsZero uR)` in `G_0^*`. -/
def g0StarB_notIsZero_of_notEqZero {W₁ W₂ : Nat} {cL cTotL cR cTotR : QCircuit}
    {uL : Fin W₁ → Nat} {v0 : Fin 0 → Nat} {huL : ∀ j, uL j < cL.size} {hv0 : ∀ j, v0 j < cL.size}
    {uR : Fin W₂ → Nat} {huR : ∀ j, uR j < cR.size}
    (hW : W₁ = W₂)
    (eEqL : (addBvEqFlex cL uL v0 huL hv0).circuit.Extends cTotL)
    (eZR : (addIsZero cR uR huR).circuit.Extends cTotR)
    {bL bR : Nat} {Γ Δ : List QForm}
    (hDefL : ∀ φ ∈ circuitDefList cTotL bL, φ ∈ Γ)
    (hDefR : ∀ φ ∈ circuitDefList cTotR bR, φ ∈ Γ)
    (hNotEq : .neg (.fvar (bL + (addBvEqFlex cL uL v0 huL hv0).wire)) ∈ Γ)
    (hBitEq : ∀ k < Nat.max W₁ W₂, bvBitEq (circuitBitVec bL uL) (circuitBitVec bR uR) k ∈ Γ) :
    GStarBounded 0 Γ (.neg (.fvar (bR + (addIsZero cR uR huR).wire)) :: Δ)
      (polyCost ((W₁ + 1) * (W₁ + 1) * 17000 + 30000) Γ Δ) := by
  let eqW := bL + (addBvEqFlex cL uL v0 huL hv0).wire
  let zW := bR + (addIsZero cR uR huR).wire
  let goal := QForm.neg (.fvar zW)
  let ΓT := QForm.fvar zW :: Γ
  let F : Nat → QForm := fun k => bvBitEq (circuitBitVec bL uL) (circuitBitVec bL v0) k
  have hUL := bitVecAtom_circuitBitVec bL uL
  have hV0 := bitVecAtom_circuitBitVec bL v0
  have hMW0 : Nat.max W₁ 0 = W₁ := Nat.max_eq_left (Nat.zero_le W₁)
  let ΓLeaf := accumList F (Nat.max W₁ 0) ++ ΓT
  let dEq := g0StarB_addBvEqFlex_intro eEqL (Γ := ΓLeaf) (Δ := goal :: Δ)
    (fun φ hφ => List.mem_append_right _ (List.mem_cons_of_mem _ (hDefL φ hφ)))
    (fun k hk => List.mem_append_left _ (mem_accumList_of_lt F hk))
  let dContr := g0StarBRuleR (k := 2) ![.fvar eqW, .fvar zW]
    (fun r => by fin_cases r <;> rfl)
    [.var 0, .neg (.var 0)] (.neg (.var 1)) (.fvar eqW :: ΓLeaf) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hNotEq)))
    1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide), by decide⟩
  let dLeaf := (g0StarBCut (.fvar eqW) 1 rfl (Nat.le_refl 1) dEq dContr).dropAppendLPoly
    (K := W₁) (Q := W₁ * 7)
    (by rw [accumList_length, hMW0])
    (Nat.le_trans
      (qListSize_accumList_le F 7 (Nat.max W₁ 0)
        (fun k _ => Nat.le_of_eq (qSize_bvBitEq hUL hV0 k)))
      (by rw [hMW0]))
  let Pstep := W₂ * 1500 + 3000
  let dTrueRaw := g0StarBAccumCuts F (isQFree_bvBitEq hUL hV0) Pstep 7 _ (Nat.max W₁ 0)
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hUL hV0 k))
    (fun k hk => by
      have hkW₁ : k < W₁ := by omega
      have hkW₂ : k < W₂ := by omega
      let Γk := accumList F k ++ ΓT
      let qR := qIff (.fvar (bR + uR ⟨k, hkW₂⟩)) .bot
      have dEl := g0StarB_addIsZero_elim_bit uR huR eZR (Γ := Γk) (Δ := F k :: goal :: Δ)
        (fun φ hφ => List.mem_append_right _ (List.mem_cons_of_mem _ (hDefR φ hφ)))
        (List.mem_append_right _ List.mem_cons_self) ⟨k, hkW₂⟩
      have hEqMem : qIff (.fvar (bL + uL ⟨k, hkW₁⟩)) (.fvar (bR + uR ⟨k, hkW₂⟩)) ∈ Γk := by
        have hm := hBitEq k (Nat.lt_of_lt_of_le hkW₁ (Nat.le_max_left W₁ W₂))
        simpa only [bvBitEq, bitAt, circuitBitVec, hkW₁, hkW₂, ↓reduceDIte] using
          List.mem_append_right _ (List.mem_cons_of_mem _ hm)
      have dStep := g0StarBRuleR (k := 2) ![.fvar (bL + uL ⟨k, hkW₁⟩), .fvar (bR + uR ⟨k, hkW₂⟩)]
        (fun r => by fin_cases r <;> rfl)
        [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 1) .bot]
        (BoolForm.iff (.var 0) .bot) (qR :: Γk) (goal :: Δ) (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact List.mem_cons_of_mem _ hEqMem
          · exact List.mem_cons_self)
        1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> decide), by decide⟩
      have hFEq : F k = qIff (.fvar (bL + uL ⟨k, hkW₁⟩)) .bot := by
        have h0 : ¬(k < 0) := Nat.not_lt_zero k
        simp only [F, bvBitEq, bitAt, circuitBitVec, hkW₁, h0, ↓reduceDIte]
      exact ((g0StarBCut qR 7 rfl (by simp only [qR, qIff, qSize]; decide) dEl
        (dStep.castRPoly (by rw [hFEq]; rfl))).dropRPoly
        (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq hUL hV0 k))).mono
        (polyCost_mono (P₂ := Pstep) (by dsimp only [Pstep]; omega) Γk (goal :: Δ)))
    dLeaf
  let dTrue := (dTrueRaw.mono (polyCost_add_self ΓT (goal :: Δ))).mono
    (polyCost_mono (P₂ := (W₁ + 1) * (W₁ + 1) * 16000 + 25000)
      (by dsimp only [Pstep]; rw [hMW0, ← hW]; exact notIsZero_true_arith W₁) ΓT (goal :: Δ))
  let dFalse := g0StarBRuleR (k := 1) ![.fvar zW] (fun r => by fin_cases r; rfl)
    [.neg (.var 0)] (.neg (.var 0)) (goal :: Γ) Δ (by decide)
    (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
    1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
    ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
  exact ((g0StarB_caseSplit (.fvar zW) 1 rfl (Nat.le_refl 1) dTrue dFalse).dropRPoly
    (Rsz := 2) (by dsimp only [goal, qSize]; decide)).mono
    (polyCost_mono (by
      have hLin : ∀ Z : Nat, (Z * 16000 + 25000 + 1400 + 1 + 10) + 2 + 2 ≤ Z * 17000 + 30000 := by
        intro Z; omega
      exact hLin ((W₁ + 1) * (W₁ + 1))) Γ Δ)

end PNP.S12ToG1Star
