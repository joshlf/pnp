import PNP.S12ToG1StarCircuitCore

/-!
# Cobham `PV₁` Function & Term Circuit Compiler (`S12ToG1StarTermTrans`)

This module compiles unrelativized Cobham `PV₁` functions (`PV1Func false k`) and pure `PV₁`
terms (`PV1Term false ctx`) into polynomial-size acyclic Boolean circuits (`QCircuit`) over
quantifier-free bit-vector environments, together with exact syntactic commutation under
variable renaming (`PV1Term.rename`) and leaf free-variable substitution (`QCircuit.mapLeaves`,
`substFVar_circuitSigma`, `substFVar_circuitPi`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.S12ToG1Star

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.QuantifiedFregeG
open PNP.S12FreeCutElimination
open PNP.KPTStudentTeacherAndT12PLS hiding evalTermPure

/-! ## Section 1: Leaf-Mapping & Quantifier-Free Substitution on `QCircuit` -/

/-- Apply a formula transformation `f` to every `.input q` leaf of a circuit, keeping all logic
gates and wire indices unchanged. -/
def QCircuit.mapLeaves (f : QForm → QForm) (c : QCircuit) : QCircuit :=
  ⟨c.gatesRev.map (GateOp.mapQForm f), by
    have hgen : ∀ gs : List GateOp, gatesWf gs = true →
        gatesWf (gs.map (GateOp.mapQForm f)) = true := by
      intro gs
      induction gs with
      | nil => intro _; rfl
      | cons op prev ih =>
          intro hwf
          simp only [gatesWf, Bool.and_eq_true, List.map_cons, List.length_map] at hwf ⊢
          refine ⟨?_, ih hwf.2⟩
          cases op <;> exact hwf.1
    exact hgen c.gatesRev c.wf⟩

/-- `QCircuit.mapLeaves` preserves circuit size identically. -/
@[simp] theorem QCircuit.size_mapLeaves (f : QForm → QForm) (c : QCircuit) :
    (c.mapLeaves f).size = c.size :=
  List.length_map _

/-- `QCircuit.mapLeaves` preserves `LogicExtends` (and leaves newly added pure logic gates
unchanged). -/
theorem QCircuit.mapLeaves_append_logic (f : QForm → QForm) {extra prev : List GateOp}
    (ho : onlyLogicGates extra = true) :
    (extra ++ prev).map (GateOp.mapQForm f) = extra ++ prev.map (GateOp.mapQForm f) := by
  rw [List.map_append]
  congr 1
  induction extra with
  | nil => rfl
  | cons op rest ih =>
      cases op with
      | input _ => exact Bool.noConfusion ho
      | constFalse | constTrue | copy _ | neg _ | and _ _ | or _ _ =>
          exact congrArg (List.cons _) (ih ho)

/-- `QCircuit.mapLeaves` commutes with `addGate` on pure logic gates. -/
theorem QCircuit.addGate_mapLeaves_logic (f : QForm → QForm) (c : QCircuit) (op : GateOp)
    (hwf : op.wf c.size = true) (hlog : onlyLogicGates [op] = true) :
    ((c.mapLeaves f).addGate op (by simpa only [QCircuit.size_mapLeaves] using hwf)).1 =
      (c.addGate op hwf).1.mapLeaves f := by
  cases c with
  | mk gs wf =>
      cases op with
      | input _ => exact Bool.noConfusion hlog
      | constFalse | constTrue | copy _ | neg _ | and _ _ | or _ _ => rfl

/-- `substFVar σ` distributes over `GateOp.toQForm` when `σ` acts as identity on `[base, base + limit)`. -/
theorem substFVar_gateOp_toQForm (σ : Nat → QForm) (base limit : Nat) {op : GateOp}
    (hwf : op.wf limit = true)
    (hFix : ∀ w < limit, σ (base + w) = .fvar (base + w)) :
    substFVar σ (op.toQForm base) = (op.mapQForm (substFVar σ)).toQForm base := by
  cases op with
  | constFalse | constTrue | input _ => rfl
  | copy a =>
      have ha : a < limit := of_decide_eq_true hwf
      exact hFix a ha
  | neg a =>
      have ha : a < limit := of_decide_eq_true hwf
      exact congrArg QForm.neg (hFix a ha)
  | and a b =>
      simp only [GateOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
      exact congrArg₂ QForm.and (hFix a hwf.1) (hFix b hwf.2)
  | or a b =>
      simp only [GateOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
      exact congrArg₂ QForm.or (hFix a hwf.1) (hFix b hwf.2)

/-- `substFVar σ` distributes over `circuitDef` when `σ` acts as identity on `[base, base + c.size)`. -/
theorem substFVar_circuitDef (σ : Nat → QForm) (base : Nat) (c : QCircuit)
    (hFix : ∀ w < c.size, σ (base + w) = .fvar (base + w)) :
    substFVar σ (circuitDef c base) = circuitDef (c.mapLeaves (substFVar σ)) base := by
  have hgen : ∀ gs : List GateOp, gatesWf gs = true →
      (∀ w < gs.length, σ (base + w) = .fvar (base + w)) →
      substFVar σ (qConj (circuitDefListAux base gs)) =
        qConj (circuitDefListAux base (gs.map (GateOp.mapQForm (substFVar σ)))) := by
    intro gs
    induction gs with
    | nil => intro _ _; rfl
    | cons op prev ih =>
        intro hwf hF
        simp only [gatesWf, Bool.and_eq_true] at hwf
        have hFprev : ∀ w < prev.length, σ (base + w) = .fvar (base + w) :=
          fun w hw => hF w (Nat.lt_succ_of_lt hw)
        have hFtop : σ (base + prev.length) = .fvar (base + prev.length) :=
          hF prev.length (Nat.lt_succ_self _)
        have hop := substFVar_gateOp_toQForm σ base prev.length hwf.1 hFprev
        have hih := ih hwf.2 hFprev
        simp only [List.map_cons, circuitDefListAux, List.length_map, qConj, qIff, substFVar]
        rw [hFtop, hop, hih]
  exact hgen c.gatesRev c.wf hFix

/-- Congruence of `substFVar`: if `σ₁` and `σ₂` agree on every free variable occurring in `φ`,
then `substFVar σ₁ φ = substFVar σ₂ φ`. -/
theorem substFVar_congr {σ₁ σ₂ : Nat → QForm} :
    ∀ {φ : QForm}, (∀ u, usesVarQ u φ = true → σ₁ u = σ₂ u) →
      substFVar σ₁ φ = substFVar σ₂ φ
  | .bot, _ | .top, _ | .bvar _, _ => rfl
  | .fvar u, h => h u (decide_eq_true rfl)
  | .neg φ, h => congrArg QForm.neg (substFVar_congr (φ := φ) h)
  | .and φ ψ, h =>
      congrArg₂ QForm.and
        (substFVar_congr (φ := φ) fun u hu => h u (Bool.or_eq_true_iff.mpr (Or.inl hu)))
        (substFVar_congr (φ := ψ) fun u hu => h u (Bool.or_eq_true_iff.mpr (Or.inr hu)))
  | .or φ ψ, h =>
      congrArg₂ QForm.or
        (substFVar_congr (φ := φ) fun u hu => h u (Bool.or_eq_true_iff.mpr (Or.inl hu)))
        (substFVar_congr (φ := ψ) fun u hu => h u (Bool.or_eq_true_iff.mpr (Or.inr hu)))
  | .imp φ ψ, h =>
      congrArg₂ QForm.imp
        (substFVar_congr (φ := φ) fun u hu => h u (Bool.or_eq_true_iff.mpr (Or.inl hu)))
        (substFVar_congr (φ := ψ) fun u hu => h u (Bool.or_eq_true_iff.mpr (Or.inr hu)))
  | .ex φ, h => congrArg QForm.ex (substFVar_congr (φ := φ) h)
  | .all φ, h => congrArg QForm.all (substFVar_congr (φ := φ) h)

/-- `closeOne k v` is a no-op when `usesVarQ v φ = false`. -/
theorem closeOne_of_usesVarQ_false (v : Nat) :
    ∀ (k : Nat) {φ : QForm}, usesVarQ v φ = false → closeOne k v φ = φ
  | _, .bot, _ | _, .top, _ | _, .bvar _, _ => rfl
  | _, .fvar u, hu => by
      have hne : u ≠ v := of_decide_eq_false hu
      simp only [closeOne, hne, ↓reduceIte]
  | k, .neg φ, h => congrArg QForm.neg (closeOne_of_usesVarQ_false v k h)
  | k, .and φ ψ, h => by
      have h' := Bool.or_eq_false_iff.mp h
      exact congrArg₂ QForm.and (closeOne_of_usesVarQ_false v k h'.1)
        (closeOne_of_usesVarQ_false v k h'.2)
  | k, .or φ ψ, h => by
      have h' := Bool.or_eq_false_iff.mp h
      exact congrArg₂ QForm.or (closeOne_of_usesVarQ_false v k h'.1)
        (closeOne_of_usesVarQ_false v k h'.2)
  | k, .imp φ ψ, h => by
      have h' := Bool.or_eq_false_iff.mp h
      exact congrArg₂ QForm.imp (closeOne_of_usesVarQ_false v k h'.1)
        (closeOne_of_usesVarQ_false v k h'.2)
  | k, .ex φ, h => congrArg QForm.ex (closeOne_of_usesVarQ_false v (k + 1) h)
  | k, .all φ, h => congrArg QForm.all (closeOne_of_usesVarQ_false v (k + 1) h)

/-- `substFVar σ` commutes with `closeOne k v` whenever `σ v = .fvar v` and `v` does not occur
free in `σ u` for any free variable `u ≠ v` occurring in `φ`. -/
theorem substFVar_closeOne_fresh (σ : Nat → QForm) (v : Nat) (hFix : σ v = .fvar v) :
    ∀ (k : Nat) {φ : QForm},
      (∀ u, u ≠ v → usesVarQ u φ = true → usesVarQ v (σ u) = false) →
      substFVar σ (closeOne k v φ) = closeOne k v (substFVar σ φ)
  | _, .bot, _ | _, .top, _ | _, .bvar _, _ => rfl
  | k, .fvar u, hfr => by
      if h : u = v then
        subst h
        simp only [closeOne, ↓reduceIte, substFVar, hFix]
      else
        simp only [closeOne, h, ↓reduceIte, substFVar]
        exact (closeOne_of_usesVarQ_false v k (hfr u h (decide_eq_true rfl))).symm
  | k, .neg φ, hfr => congrArg QForm.neg (substFVar_closeOne_fresh σ v hFix k hfr)
  | k, .and φ ψ, hfr =>
      congrArg₂ QForm.and
        (substFVar_closeOne_fresh σ v hFix k fun u hn hu =>
          hfr u hn (Bool.or_eq_true_iff.mpr (Or.inl hu)))
        (substFVar_closeOne_fresh σ v hFix k fun u hn hu =>
          hfr u hn (Bool.or_eq_true_iff.mpr (Or.inr hu)))
  | k, .or φ ψ, hfr =>
      congrArg₂ QForm.or
        (substFVar_closeOne_fresh σ v hFix k fun u hn hu =>
          hfr u hn (Bool.or_eq_true_iff.mpr (Or.inl hu)))
        (substFVar_closeOne_fresh σ v hFix k fun u hn hu =>
          hfr u hn (Bool.or_eq_true_iff.mpr (Or.inr hu)))
  | k, .imp φ ψ, hfr =>
      congrArg₂ QForm.imp
        (substFVar_closeOne_fresh σ v hFix k fun u hn hu =>
          hfr u hn (Bool.or_eq_true_iff.mpr (Or.inl hu)))
        (substFVar_closeOne_fresh σ v hFix k fun u hn hu =>
          hfr u hn (Bool.or_eq_true_iff.mpr (Or.inr hu)))
  | k, .ex φ, hfr => congrArg QForm.ex (substFVar_closeOne_fresh σ v hFix (k + 1) hfr)
  | k, .all φ, hfr => congrArg QForm.all (substFVar_closeOne_fresh σ v hFix (k + 1) hfr)

/-- `substFVar σ` commutes with `closeExVars vs` when `σ` fixes `vs` and introduces no `v ∈ vs`
from any other free variable of `φ`. -/
theorem substFVar_closeExVars_fresh (σ : Nat → QForm) :
    ∀ (vs : List Nat) {φ : QForm},
      (∀ v ∈ vs, σ v = .fvar v) →
      (∀ v ∈ vs, ∀ u, u ≠ v → usesVarQ u φ = true → usesVarQ v (σ u) = false) →
      substFVar σ (closeExVars vs φ) = closeExVars vs (substFVar σ φ)
  | [], _, _, _ => rfl
  | v :: vs, φ, hFix, hfr => by
      have hvFix : σ v = .fvar v := hFix v (List.mem_cons_self ..)
      have hvsFix : ∀ w ∈ vs, σ w = .fvar w := fun w hw => hFix w (List.mem_cons_of_mem _ hw)
      have hvsFr : ∀ w ∈ vs, ∀ u, u ≠ w → usesVarQ u φ = true → usesVarQ w (σ u) = false :=
        fun w hw => hfr w (List.mem_cons_of_mem _ hw)
      simp only [closeExVars, substFVar]
      congr 1
      rw [substFVar_closeOne_fresh σ v hvFix 0]
      · exact congrArg (closeOne 0 v) (substFVar_closeExVars_fresh σ vs hvsFix hvsFr)
      · intro u hne hu
        if hm : u ∈ vs then
          rw [usesVarQ_closeExVars_of_mem hm] at hu
          exact Bool.noConfusion hu
        else
          rw [usesVarQ_closeExVars_of_not_mem hm] at hu
          exact hfr v (List.mem_cons_self ..) u hne hu

/-- `substFVar σ` commutes with `closeVars vs` when `σ` fixes `vs` and introduces no `v ∈ vs`
from any other free variable of `φ`. -/
theorem substFVar_closeVars_fresh (σ : Nat → QForm) :
    ∀ (vs : List Nat) {φ : QForm},
      (∀ v ∈ vs, σ v = .fvar v) →
      (∀ v ∈ vs, ∀ u, u ≠ v → usesVarQ u φ = true → usesVarQ v (σ u) = false) →
      substFVar σ (closeVars vs φ) = closeVars vs (substFVar σ φ)
  | [], _, _, _ => rfl
  | v :: vs, φ, hFix, hfr => by
      have hvFix : σ v = .fvar v := hFix v (List.mem_cons_self ..)
      have hvsFix : ∀ w ∈ vs, σ w = .fvar w := fun w hw => hFix w (List.mem_cons_of_mem _ hw)
      have hvsFr : ∀ w ∈ vs, ∀ u, u ≠ w → usesVarQ u φ = true → usesVarQ w (σ u) = false :=
        fun w hw => hfr w (List.mem_cons_of_mem _ hw)
      simp only [closeVars, substFVar]
      congr 1
      rw [substFVar_closeOne_fresh σ v hvFix 0]
      · exact congrArg (closeOne 0 v) (substFVar_closeVars_fresh σ vs hvsFix hvsFr)
      · intro u hne hu
        if hm : u ∈ vs then
          rw [usesVarQ_closeVars_of_mem hm] at hu
          exact Bool.noConfusion hu
        else
          rw [usesVarQ_closeVars_of_not_mem hm] at hu
          exact hfr v (List.mem_cons_self ..) u hne hu

/-- Maximum `maxFVarQ (σ u)` over all `u < N`. -/
def maxSubstFVar (σ : Nat → QForm) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.max (maxFVarQ (σ n)) (maxSubstFVar σ n)

/-- Every `u < N` satisfies `maxFVarQ (σ u) ≤ maxSubstFVar σ N`. -/
theorem maxFVarQ_le_maxSubstFVar (σ : Nat → QForm) :
    ∀ {N u : Nat}, u < N → maxFVarQ (σ u) ≤ maxSubstFVar σ N
  | 0, _, hu => absurd hu (Nat.not_lt_zero _)
  | n + 1, u, hu => by
      rcases Nat.lt_or_ge u n with hlt | hge
      · exact Nat.le_trans (maxFVarQ_le_maxSubstFVar σ hlt) (Nat.le_max_right _ _)
      · have heq : u = n := by omega
        subst heq
        exact Nat.le_max_left _ _

/-- Free variables of `substFVar σ φ` are strictly below `maxSubstFVar σ (maxFVarQ φ)`. -/
theorem usesVarQ_substFVar_lt (σ : Nat → QForm) :
    ∀ {φ : QForm} {q : Nat}, usesVarQ q (substFVar σ φ) = true →
      q < maxSubstFVar σ (maxFVarQ φ)
  | .bot, _, h | .top, _, h | .bvar _, _, h => Bool.noConfusion h
  | .fvar u, q, h =>
      Nat.lt_of_lt_of_le (lt_maxFVarQ_of_usesVarQ (σ u) h)
        (maxFVarQ_le_maxSubstFVar σ (Nat.lt_succ_self u))
  | .neg φ, q, h => usesVarQ_substFVar_lt σ (φ := φ) h
  | .and φ ψ, q, h | .or φ ψ, q, h | .imp φ ψ, q, h => by
      have hmono : ∀ {a b : Nat}, a ≤ b → maxSubstFVar σ a ≤ maxSubstFVar σ b := by
        intro a b hab
        induction hab with
        | refl => exact Nat.le_refl _
        | step _ ih => exact Nat.le_trans ih (Nat.le_max_right _ _)
      rcases Bool.or_eq_true_iff.mp h with h1 | h2
      · exact Nat.lt_of_lt_of_le (usesVarQ_substFVar_lt σ h1) (hmono (Nat.le_max_left _ _))
      · exact Nat.lt_of_lt_of_le (usesVarQ_substFVar_lt σ h2) (hmono (Nat.le_max_right _ _))
  | .ex φ, q, h | .all φ, q, h => usesVarQ_substFVar_lt σ (φ := φ) h

/-- Exact commutation of free-variable substitution `substFVar σ` with `circuitSigma`. -/
theorem substFVar_circuitSigma (σ : Nat → QForm) (c : QCircuit) {outWire : Nat}
    (hout : outWire < c.size) :
    substFVar σ (circuitSigma c outWire) =
      circuitSigma (c.mapLeaves (substFVar σ)) outWire := by
  let c' := c.mapLeaves (substFVar σ)
  have hout' : outWire < c'.size := by simpa only [c', QCircuit.size_mapLeaves] using hout
  let B := Nat.max (Nat.max c.maxFVar c'.maxFVar) (maxSubstFVar σ c.maxFVar)
  have hBc : c.maxFVar ≤ B := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hBc' : c'.maxFVar ≤ B := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hBs : maxSubstFVar σ c.maxFVar ≤ B := Nat.le_max_right _ _
  rw [← circuitSigmaAt_eq_circuitSigma c hout hBc, ← circuitSigmaAt_eq_circuitSigma c' hout' hBc']
  let σB : Nat → QForm := fun u => if B ≤ u ∧ u < B + c.size then .fvar u else σ u
  have hcongr : substFVar σ (circuitSigmaAt c outWire B) =
      substFVar σB (circuitSigmaAt c outWire B) := by
    apply substFVar_congr
    intro u hu
    have hlt : u < c.maxFVar := usesVarQ_circuitSigmaAt_lt c hout hu
    have hnc : ¬(B ≤ u ∧ u < B + c.size) := by omega
    simp only [σB, hnc, ↓reduceIte]
  rw [hcongr]
  dsimp only [circuitSigmaAt]
  have hFix : ∀ v ∈ varRange B c.size, σB v = .fvar v := by
    intro v hv
    have hmem := mem_varRange_iff.mp hv
    simp only [σB, hmem, and_self, ↓reduceIte]
  have hFr : ∀ v ∈ varRange B c.size, ∀ u, u ≠ v →
      usesVarQ u (.and (circuitDef c B) (.fvar (B + outWire))) = true →
      usesVarQ v (σB u) = false := by
    intro v hv u hne hu
    have hvR := mem_varRange_iff.mp hv
    rcases Bool.or_eq_true_iff.mp hu with hdef | houtU
    · rcases usesVarQ_circuitDef_aux B c.wf hdef with hlt | hR
      · have hlt' : u < c.maxFVar := hlt
        have hnc : ¬(B ≤ u ∧ u < B + c.size) := by omega
        simp only [σB, hnc, ↓reduceIte]
        apply usesVarQ_false_of_ge_maxFVarQ
        exact Nat.le_trans (maxFVarQ_le_maxSubstFVar σ hlt') (by omega)
      · have hR1 : B ≤ u := hR.1
        have hR2 : u < B + c.size := hR.2
        simp only [σB, hR1, hR2, and_self, ↓reduceIte]
        exact decide_eq_false hne
    · have heq : B + outWire = u := of_decide_eq_true houtU
      have hR1 : B ≤ u := by omega
      have hR2 : u < B + c.size := by omega
      simp only [σB, hR1, hR2, and_self, ↓reduceIte]
      exact decide_eq_false hne
  rw [substFVar_closeExVars_fresh σB (varRange B c.size) hFix hFr]
  have hFixW : ∀ w < c.size, σB (B + w) = .fvar (B + w) := fun w hw =>
    hFix (B + w) (mem_varRange_iff.mpr ⟨Nat.le_add_right _ _, by omega⟩)
  have hdefEq : substFVar σB (circuitDef c B) = circuitDef (c.mapLeaves (substFVar σ)) B := by
    rw [substFVar_circuitDef σB B c hFixW]
    have hmap : c.mapLeaves (substFVar σB) = c.mapLeaves (substFVar σ) := by
      have hgen : ∀ l : List GateOp, gatesMaxFVar l ≤ B →
          l.map (GateOp.mapQForm (substFVar σB)) = l.map (GateOp.mapQForm (substFVar σ)) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons op prev ih =>
            intro hgm
            simp only [gatesMaxFVar] at hgm
            simp only [List.map_cons]
            refine congrArg₂ List.cons ?_ (ih (Nat.le_trans (Nat.le_max_right _ _) hgm))
            cases op with
            | constFalse | constTrue | copy _ | neg _ | and _ _ | or _ _ => rfl
            | input q =>
                simp only [GateOp.mapQForm]
                congr 1
                apply substFVar_congr
                intro u hu
                have hlt : u < B := Nat.lt_of_lt_of_le (lt_maxFVarQ_of_usesVarQ q hu)
                  (Nat.le_trans (Nat.le_max_left _ _) hgm)
                have hnc : ¬(B ≤ u ∧ u < B + c.size) := by omega
                simp only [σB, hnc, ↓reduceIte]
      have hEq := hgen c.gatesRev hBc
      cases c with
      | mk gs wf => simp only [QCircuit.mapLeaves, hEq]
    rw [hmap]
  simp only [substFVar, hFixW outWire hout, hdefEq, c', QCircuit.size_mapLeaves]

/-- Exact commutation of free-variable substitution `substFVar σ` with `circuitPi`. -/
theorem substFVar_circuitPi (σ : Nat → QForm) (c : QCircuit) {outWire : Nat}
    (hout : outWire < c.size) :
    substFVar σ (circuitPi c outWire) =
      circuitPi (c.mapLeaves (substFVar σ)) outWire := by
  let c' := c.mapLeaves (substFVar σ)
  have hout' : outWire < c'.size := by simpa only [c', QCircuit.size_mapLeaves] using hout
  let B := Nat.max (Nat.max c.maxFVar c'.maxFVar) (maxSubstFVar σ c.maxFVar)
  have hBc : c.maxFVar ≤ B := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hBc' : c'.maxFVar ≤ B := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hBs : maxSubstFVar σ c.maxFVar ≤ B := Nat.le_max_right _ _
  rw [← circuitPiAt_eq_circuitPi c hout hBc, ← circuitPiAt_eq_circuitPi c' hout' hBc']
  let σB : Nat → QForm := fun u => if B ≤ u ∧ u < B + c.size then .fvar u else σ u
  have hcongr : substFVar σ (circuitPiAt c outWire B) =
      substFVar σB (circuitPiAt c outWire B) := by
    apply substFVar_congr
    intro u hu
    have hlt : u < c.maxFVar := usesVarQ_circuitPiAt_lt c hout hu
    have hnc : ¬(B ≤ u ∧ u < B + c.size) := by omega
    simp only [σB, hnc, ↓reduceIte]
  rw [hcongr]
  dsimp only [circuitPiAt]
  have hFix : ∀ v ∈ varRange B c.size, σB v = .fvar v := by
    intro v hv
    have hmem := mem_varRange_iff.mp hv
    simp only [σB, hmem, and_self, ↓reduceIte]
  have hFr : ∀ v ∈ varRange B c.size, ∀ u, u ≠ v →
      usesVarQ u (.imp (circuitDef c B) (.fvar (B + outWire))) = true →
      usesVarQ v (σB u) = false := by
    intro v hv u hne hu
    have hvR := mem_varRange_iff.mp hv
    rcases Bool.or_eq_true_iff.mp hu with hdef | houtU
    · rcases usesVarQ_circuitDef_aux B c.wf hdef with hlt | hR
      · have hlt' : u < c.maxFVar := hlt
        have hnc : ¬(B ≤ u ∧ u < B + c.size) := by omega
        simp only [σB, hnc, ↓reduceIte]
        apply usesVarQ_false_of_ge_maxFVarQ
        exact Nat.le_trans (maxFVarQ_le_maxSubstFVar σ hlt') (by omega)
      · have hR1 : B ≤ u := hR.1
        have hR2 : u < B + c.size := hR.2
        simp only [σB, hR1, hR2, and_self, ↓reduceIte]
        exact decide_eq_false hne
    · have heq : B + outWire = u := of_decide_eq_true houtU
      have hR1 : B ≤ u := by omega
      have hR2 : u < B + c.size := by omega
      simp only [σB, hR1, hR2, and_self, ↓reduceIte]
      exact decide_eq_false hne
  rw [substFVar_closeVars_fresh σB (varRange B c.size) hFix hFr]
  have hFixW : ∀ w < c.size, σB (B + w) = .fvar (B + w) := fun w hw =>
    hFix (B + w) (mem_varRange_iff.mpr ⟨Nat.le_add_right _ _, by omega⟩)
  have hdefEq : substFVar σB (circuitDef c B) = circuitDef (c.mapLeaves (substFVar σ)) B := by
    rw [substFVar_circuitDef σB B c hFixW]
    have hmap : c.mapLeaves (substFVar σB) = c.mapLeaves (substFVar σ) := by
      have hgen : ∀ l : List GateOp, gatesMaxFVar l ≤ B →
          l.map (GateOp.mapQForm (substFVar σB)) = l.map (GateOp.mapQForm (substFVar σ)) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons op prev ih =>
            intro hgm
            simp only [gatesMaxFVar] at hgm
            simp only [List.map_cons]
            refine congrArg₂ List.cons ?_ (ih (Nat.le_trans (Nat.le_max_right _ _) hgm))
            cases op with
            | constFalse | constTrue | copy _ | neg _ | and _ _ | or _ _ => rfl
            | input q =>
                simp only [GateOp.mapQForm]
                congr 1
                apply substFVar_congr
                intro u hu
                have hlt : u < B := Nat.lt_of_lt_of_le (lt_maxFVarQ_of_usesVarQ q hu)
                  (Nat.le_trans (Nat.le_max_left _ _) hgm)
                have hnc : ¬(B ≤ u ∧ u < B + c.size) := by omega
                simp only [σB, hnc, ↓reduceIte]
      have hEq := hgen c.gatesRev hBc
      cases c with
      | mk gs wf => simp only [QCircuit.mapLeaves, hEq]
    rw [hmap]
  simp only [substFVar, hFixW outWire hout, hdefEq, c', QCircuit.size_mapLeaves]

/-! ## Section 2: Polynomial-Size Circuit Compiler for Cobham `PV₁` Functions (`compileFunc`) -/

/-- Pad a wire vector `ws : Fin W₀ → Nat` to width `W` using `zWire` for high indices `≥ W₀`. -/
def padWireVec (W : Nat) {W₀ : Nat} (ws : Fin W₀ → Nat) (zWire : Nat) : Fin W → Nat :=
  fun j => if h : j.val < W₀ then ws ⟨j.val, h⟩ else zWire

/-- `padWireVec` preserves wire index bounds `< c.size`. -/
theorem padWireVec_lt {c : QCircuit} (W : Nat) {W₀ : Nat} {ws : Fin W₀ → Nat} {zWire : Nat}
    (hws : ∀ j, ws j < c.size) (hz : zWire < c.size) (j : Fin W) :
    padWireVec W ws zWire j < c.size := by
  dsimp only [padWireVec]
  split
  · exact hws _
  · exact hz

/-- Evaluating `padWireVec W ws zWire` equals `bvEvalWires c ρ ws` whenever `W₀ ≤ W` and `zWire`
evaluates to `false`. -/
theorem bvEvalWires_padWireVec (c : QCircuit) (ρ : Nat → Bool) {W W₀ : Nat} (hW : W₀ ≤ W)
    (ws : Fin W₀ → Nat) (zWire : Nat) (hzF : c.evalWire ρ zWire = false) :
    bvEvalWires c ρ (padWireVec W ws zWire) = bvEvalWires c ρ ws := by
  apply bvEvalWires_eq_of_testBit
  intro j
  rcases Nat.lt_or_ge j W₀ with hj0 | hge0
  · have hjW : j < W := Nat.lt_of_lt_of_le hj0 hW
    simp only [hjW, hj0, ↓reduceDIte, padWireVec]
  · rcases Nat.lt_or_ge j W with hjW | hgeW
    · have hnot : ¬(j < W₀) := Nat.not_lt.mpr hge0
      simp only [hjW, hnot, ↓reduceDIte, padWireVec]
      exact hzF
    · have hnot0 : ¬(j < W₀) := Nat.not_lt.mpr hge0
      have hnotW : ¬(j < W) := Nat.not_lt.mpr hgeW
      simp only [hnotW, hnot0, ↓reduceDIte]

/-- Prepend a wire vector `v : Fin W₀ → Nat` onto a dependent wire-vector family. -/
def consWires {k W₀ : Nat} {ws : Fin k → Nat} (v : Fin W₀ → Nat)
    (rest : ∀ i : Fin k, Fin (ws i) → Nat) :
    ∀ i : Fin (k + 1), Fin (consBounds W₀ ws i) → Nat :=
  fun i => Fin.cases (motive := fun r => Fin (consBounds W₀ ws r) → Nat) v rest i

/-- Wire bounds are preserved by `consWires`. -/
theorem consWires_lt {c : QCircuit} {k W₀ : Nat} {ws : Fin k → Nat}
    {v : Fin W₀ → Nat} {rest : ∀ i : Fin k, Fin (ws i) → Nat}
    (hv : ∀ j, v j < c.size) (hrest : ∀ i j, rest i j < c.size) :
    ∀ (i : Fin (k + 1)) (j : Fin (consBounds W₀ ws i)), consWires v rest i j < c.size := by
  intro i
  cases i using Fin.cases with
  | zero => exact hv
  | succ i' => exact hrest i'

/-- Sum of a `Fin m → Nat` vector. -/
def sumFinVec : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFinVec (fun i => f i.succ)

/-- `sumFinVec` is bounded by `sumPolyFin`. -/
theorem sumFinVec_le_sumPolyFin :
    ∀ {m : Nat} (f : Fin m → Nat) (ps : Fin m → PolyBound) (M : Nat),
      (∀ j : Fin m, f j ≤ (ps j).eval M) →
      sumFinVec f ≤ (sumPolyFin ps).eval M
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, f, ps, M, hf =>
      Nat.le_trans
        (Nat.add_le_add (hf 0)
          (sumFinVec_le_sumPolyFin (fun i => f i.succ) (fun i => ps i.succ) M
            (fun i => hf i.succ)))
        (PolyBound.le_eval_add (ps 0) (sumPolyFin (fun i => ps i.succ)) M)

/-- Exact output bit-width of `compileFunc` for a pure `PV₁` function `f` given input widths `ws`. -/
def funcOutWidth : ∀ {k : Nat}, PV1Func false k → (Fin k → Nat) → Nat
  | _, .zero _, _ => 0
  | _, .proj i, ws => ws i
  | _, .s0, ws => ws 0 + 1
  | _, .s1, ws => ws 0 + 1
  | _, .half, ws => ws 0
  | _, .smash, ws => ws 0 * ws 1 + 1
  | _, .cond, ws => Nat.max (ws 1) (ws 2)
  | _, .eqB, _ => 1
  | _, .leB, _ => 1
  | _, .comp g hs, ws => funcOutWidth g (fun j => funcOutWidth (hs j) ws)
  | _, .lrn base _ _ bound, ws =>
      Nat.max (funcOutWidth base (fun i => ws i.succ)) (funcOutWidth bound ws)
  | _, .oracleF hb, _ => nomatch hb
  | _, .oracleG hb, _ => nomatch hb

/-- `funcOutWidth` is monotone in the input bit-width vector `ws`. -/
theorem funcOutWidth_mono :
    ∀ {k : Nat} (f : PV1Func false k) {ws₁ ws₂ : Fin k → Nat},
      (∀ i, ws₁ i ≤ ws₂ i) → funcOutWidth f ws₁ ≤ funcOutWidth f ws₂
  | _, .zero _, _, _, _ => Nat.le_refl 0
  | _, .proj i, _, _, h => h i
  | _, .s0, _, _, h => Nat.add_le_add_right (h 0) 1
  | _, .s1, _, _, h => Nat.add_le_add_right (h 0) 1
  | _, .half, _, _, h => h 0
  | _, .smash, _, _, h => Nat.add_le_add_right (Nat.mul_le_mul (h 0) (h 1)) 1
  | _, .cond, _, _, h =>
      Nat.max_le.mpr ⟨Nat.le_trans (h 1) (Nat.le_max_left _ _),
        Nat.le_trans (h 2) (Nat.le_max_right _ _)⟩
  | _, .eqB, _, _, _ => Nat.le_refl 1
  | _, .leB, _, _, _ => Nat.le_refl 1
  | _, .comp g hs, _, _, h =>
      funcOutWidth_mono g (fun j => funcOutWidth_mono (hs j) h)
  | _, .lrn base _ _ bound, _, _, h =>
      Nat.max_le.mpr
        ⟨Nat.le_trans (funcOutWidth_mono base (fun i => h i.succ)) (Nat.le_max_left _ _),
         Nat.le_trans (funcOutWidth_mono bound h) (Nat.le_max_right _ _)⟩
  | _, .oracleF hb, _, _, _ => nomatch hb
  | _, .oracleG hb, _, _, _ => nomatch hb

private theorem mul_succ_le_sq_succ (a b M : Nat) (ha : a ≤ M) (hb : b ≤ M) :
    a * b + 1 ≤ (M + 1) ^ 2 := by
  have h1 : a * b ≤ M * M := Nat.mul_le_mul ha hb
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- `funcOutWidth f ws` is dominated by `(lenPoly f).eval (maxBitBound ws)`. -/
theorem funcOutWidth_le_lenPoly :
    ∀ {k : Nat} (f : PV1Func false k) (ws : Fin k → Nat),
      funcOutWidth f ws ≤ (lenPoly f).eval (maxBitBound ws)
  | _, .zero _, _ => Nat.zero_le _
  | _, .proj i, ws => by
      simp only [funcOutWidth, lenPoly, PolyBound.eval_id]
      exact Nat.le_trans (le_maxBitBound ws i) (Nat.le_succ _)
  | _, .s0, ws => by
      simp only [funcOutWidth, lenPoly, PolyBound.eval_id]
      exact Nat.add_le_add_right (le_maxBitBound ws 0) 1
  | _, .s1, ws => by
      simp only [funcOutWidth, lenPoly, PolyBound.eval_id]
      exact Nat.add_le_add_right (le_maxBitBound ws 0) 1
  | _, .half, ws => by
      simp only [funcOutWidth, lenPoly, PolyBound.eval_id]
      exact Nat.le_trans (le_maxBitBound ws 0) (Nat.le_succ _)
  | _, .smash, ws => by
      simp only [funcOutWidth, lenPoly, PolyBound.eval, Nat.one_mul]
      exact mul_succ_le_sq_succ (ws 0) (ws 1) (maxBitBound ws)
        (le_maxBitBound ws 0) (le_maxBitBound ws 1)
  | _, .cond, ws => by
      simp only [funcOutWidth, lenPoly, PolyBound.eval_id]
      exact Nat.le_trans (Nat.max_le.mpr ⟨le_maxBitBound ws 1, le_maxBitBound ws 2⟩) (Nat.le_succ _)
  | _, .eqB, _ => by simp only [funcOutWidth, lenPoly, PolyBound.eval_const]; omega
  | _, .leB, _ => by simp only [funcOutWidth, lenPoly, PolyBound.eval_const]; omega
  | _, .comp g hs, ws => by
      simp only [funcOutWidth, lenPoly]
      have harg : maxBitBound (fun j => funcOutWidth (hs j) ws) ≤
          (maxPolyFin (fun j => lenPoly (hs j))).eval (maxBitBound ws) :=
        maxBitBound_le fun j => Nat.le_trans (funcOutWidth_le_lenPoly (hs j) ws)
          (le_eval_maxPolyFin (fun r => lenPoly (hs r)) j _)
      exact Nat.le_trans (funcOutWidth_le_lenPoly g _)
        (Nat.le_trans ((lenPoly g).eval_mono harg) (PolyBound.le_eval_comp _ _ _))
  | _, .lrn base _ _ bound, ws => by
      simp only [funcOutWidth, lenPoly]
      have hrest : maxBitBound (fun i => ws i.succ) ≤ maxBitBound ws :=
        maxBitBound_le fun i => le_maxBitBound ws i.succ
      exact Nat.max_le.mpr
        ⟨Nat.le_trans (funcOutWidth_le_lenPoly base _)
          (Nat.le_trans ((lenPoly base).eval_mono hrest) (PolyBound.le_eval_max_left _ _ _)),
         Nat.le_trans (funcOutWidth_le_lenPoly bound ws) (PolyBound.le_eval_max_right _ _ _)⟩
  | _, .oracleF hb, _ => nomatch hb
  | _, .oracleG hb, _ => nomatch hb

/-- Bundled family of `m` wire vectors produced by a pure-logic extension of circuit `c0`. -/
structure CWireFam (c0 : QCircuit) {m : Nat} (ws : Fin m → Nat) : Type where
  circuit : QCircuit
  wires : ∀ j : Fin m, Fin (ws j) → Nat
  ext : c0.LogicExtends circuit
  lt : ∀ (j : Fin m) (r : Fin (ws j)), wires j r < circuit.size

/-- Compile a `Fin m`-indexed family of pure-logic circuit builders sequentially into one circuit. -/
def compileCWireFam : ∀ {m : Nat} {outWs : Fin m → Nat} (c : QCircuit),
    (∀ (j : Fin m) (c' : QCircuit), c.LogicExtends c' → CWireVec c' (outWs j)) →
    CWireFam c outWs
  | 0, _, c, _ => ⟨c, fun j => Fin.elim0 j, c.logicExtends_refl, fun j => Fin.elim0 j⟩
  | _ + 1, _, c, step =>
      let r0 := step 0 c c.logicExtends_refl
      let rRest := compileCWireFam r0.circuit
        (fun i c' h => step i.succ c' (c.logicExtends_trans r0.ext h))
      let h1 := r0.circuit.size_le_of_extends (r0.circuit.extends_of_logicExtends rRest.ext)
      ⟨rRest.circuit,
        fun j => Fin.cases (motive := fun r => Fin _ → Nat) r0.wires rRest.wires j,
        c.logicExtends_trans r0.ext rRest.ext,
        fun j r => by
          cases j using Fin.cases with
          | zero => exact Nat.lt_of_lt_of_le (r0.lt r) h1
          | succ i => exact rRest.lt i r⟩

/-- Semantic and additive-size specification of `compileCWireFam`. -/
theorem compileCWireFam_spec (ρ : Nat → Bool) :
    ∀ {m : Nat} {outWs : Fin m → Nat} (c : QCircuit)
      (step : ∀ (j : Fin m) (c' : QCircuit), c.LogicExtends c' → CWireVec c' (outWs j))
      (bounds : Fin m → Nat) (vals : Fin m → Nat)
      (_hspec : ∀ (j : Fin m) (c' : QCircuit) (he : c.LogicExtends c'),
        (step j c' he).circuit.size ≤ c'.size + bounds j ∧
        bvEvalWires (step j c' he).circuit ρ (step j c' he).wires = vals j),
      (compileCWireFam c step).circuit.size ≤ c.size + sumFinVec bounds ∧
      ∀ j : Fin m, bvEvalWires (compileCWireFam c step).circuit ρ
        ((compileCWireFam c step).wires j) = vals j
  | 0, _, c, _, _, _, _ => ⟨Nat.le_refl _, fun j => Fin.elim0 j⟩
  | _ + 1, _, c, step, bounds, vals, hspec => by
      dsimp only [compileCWireFam, sumFinVec]
      let r0 := step 0 c c.logicExtends_refl
      have h0 := hspec 0 c c.logicExtends_refl
      let rRest := compileCWireFam r0.circuit
        (fun i c' h => step i.succ c' (c.logicExtends_trans r0.ext h))
      have hRest := compileCWireFam_spec ρ r0.circuit
        (fun i c' h => step i.succ c' (c.logicExtends_trans r0.ext h))
        (fun i => bounds i.succ) (fun i => vals i.succ)
        (fun i c' h => hspec i.succ c' (c.logicExtends_trans r0.ext h))
      refine ⟨Nat.le_trans hRest.1
        (Nat.le_trans (Nat.add_le_add_right h0.1 _) (Nat.le_of_eq (Nat.add_assoc _ _ _))), fun j => ?_⟩
      cases j using Fin.cases with
      | zero =>
          change bvEvalWires rRest.circuit ρ r0.wires = vals 0
          rw [bvEvalWires_of_extends (r0.circuit.extends_of_logicExtends rRest.ext) ρ r0.wires r0.lt]
          exact h0.2
      | succ i => exact hRest.2 i

/-- One non-recursive top-down iteration step of Cobham `lrn`, advancing `rPrev` from
`x / 2^(s + 1)` to `x / 2^s`. -/
def compileLRNStep {W0 Wout Ws0 Ws1 Wbd : Nat} (c : QCircuit)
    (xWires : Fin W0 → Nat) (zWire : Nat)
    (hx : ∀ j, xWires j < c.size) (hz : zWire < c.size)
    (step0Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0)
    (step1Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1)
    (boundFn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd)
    (rPrev : CWireVec c Wout) (s : Nat) (hs : s < W0) : CWireVec c Wout :=
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
  let curW : Fin W0 → Nat := shiftRightWires s xWires zWire
  let hcur1 : ∀ j, curW j < rPrev.circuit.size := fun j =>
    Nat.lt_of_lt_of_le (shiftRightWires_lt s hx hz j) h1
  let rZero := addIsZero rPrev.circuit curW hcur1
  let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rZero.ext)
  let eZ := c.logicExtends_trans rPrev.ext rZero.ext
  let rS0 := step0Fn rZero.circuit curW rPrev.wires eZ
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) h2) (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) h2)
  let h3 := rZero.circuit.size_le_of_extends (rZero.circuit.extends_of_logicExtends rS0.ext)
  let eS0 := c.logicExtends_trans eZ rS0.ext
  let rS1 := step1Fn rS0.circuit curW rPrev.wires eS0
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2 h3))
    (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) (Nat.le_trans h2 h3))
  let h4 := rS0.circuit.size_le_of_extends (rS0.circuit.extends_of_logicExtends rS1.ext)
  let eS1 := c.logicExtends_trans eS0 rS1.ext
  let curBit0 : Nat := xWires ⟨s, hs⟩
  let hBit0 : curBit0 < rS1.circuit.size :=
    Nat.lt_of_lt_of_le (hx ⟨s, hs⟩)
      (Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4)))
  let rRaw := addBvIte rS1.circuit (Nat.max Ws0 Ws1) curBit0 rS1.wires rS0.wires hBit0
    rS1.lt (fun j => Nat.lt_of_lt_of_le (rS0.lt j) h4)
  let h5 := rS1.circuit.size_le_of_extends (rS1.circuit.extends_of_logicExtends rRaw.ext)
  let eRaw := c.logicExtends_trans eS1 rRaw.ext
  let rBd := boundFn rRaw.circuit curW eRaw
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 h5))))
  let h6 := rRaw.circuit.size_le_of_extends (rRaw.circuit.extends_of_logicExtends rBd.ext)
  let rMin := addBvMin rBd.circuit Wout rRaw.wires rBd.wires
    (fun j => Nat.lt_of_lt_of_le (rRaw.lt j) h6) rBd.lt
  let h7 := rBd.circuit.size_le_of_extends (rBd.circuit.extends_of_logicExtends rMin.ext)
  let rNext := addBvIte rMin.circuit Wout rZero.wire rPrev.wires rMin.wires
    (Nat.lt_of_lt_of_le rZero.lt
      (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 h7)))))
    (fun j => Nat.lt_of_lt_of_le (rPrev.lt j)
      (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 h7))))))
    rMin.lt
  ⟨rNext.circuit, rNext.wires,
    c.logicExtends_trans eRaw
      (rRaw.circuit.logicExtends_trans rBd.ext
        (rBd.circuit.logicExtends_trans rMin.ext rNext.ext)),
    rNext.lt⟩

/-- Size and single-step `evalLRN` specification of `compileLRNStep`. -/
theorem compileLRNStep_spec (ρ : Nat → Bool) {W0 Wout Ws0 Ws1 Wbd : Nat} (c : QCircuit)
    (xWires : Fin W0 → Nat) (zWire : Nat)
    (hx : ∀ j, xWires j < c.size) (hz : zWire < c.size) (hzF : c.evalWire ρ zWire = false)
    (step0Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0)
    (step1Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1)
    (boundFn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd)
    (hWbd : Wbd ≤ Wout)
    (baseVal : Nat) (s0Val s1Val : Nat → Nat → Nat) (bdVal : Nat → Nat)
    (B0 B1 Bbd : Nat)
    (hS0 : ∀ c' curW prevW he hc hp,
      (step0Fn c' curW prevW he hc hp).circuit.size ≤ c'.size + B0 ∧
      bvEvalWires (step0Fn c' curW prevW he hc hp).circuit ρ
        (step0Fn c' curW prevW he hc hp).wires =
        s0Val (bvEvalWires c' ρ curW) (bvEvalWires c' ρ prevW))
    (hS1 : ∀ c' curW prevW he hc hp,
      (step1Fn c' curW prevW he hc hp).circuit.size ≤ c'.size + B1 ∧
      bvEvalWires (step1Fn c' curW prevW he hc hp).circuit ρ
        (step1Fn c' curW prevW he hc hp).wires =
        s1Val (bvEvalWires c' ρ curW) (bvEvalWires c' ρ prevW))
    (hBd : ∀ c' curW he hc,
      (boundFn c' curW he hc).circuit.size ≤ c'.size + Bbd ∧
      bvEvalWires (boundFn c' curW he hc).circuit ρ (boundFn c' curW he hc).wires =
        bdVal (bvEvalWires c' ρ curW))
    (rPrev : CWireVec c Wout) (s : Nat) (hs : s < W0)
    (hPrevVal : bvEvalWires rPrev.circuit ρ rPrev.wires =
      evalLRN baseVal s0Val s1Val bdVal (bvEvalWires c ρ xWires / 2 ^ (s + 1))) :
    (compileLRNStep c xWires zWire hx hz step0Fn step1Fn boundFn rPrev s hs).circuit.size ≤
      rPrev.circuit.size + (2 * W0 + B0 + B1 + Bbd + 4 * Nat.max Ws0 Ws1 +
        5 * Nat.max (Nat.max Ws0 Ws1) Wbd + 8 * Wout + 6) ∧
    bvEvalWires
      (compileLRNStep c xWires zWire hx hz step0Fn step1Fn boundFn rPrev s hs).circuit ρ
      (compileLRNStep c xWires zWire hx hz step0Fn step1Fn boundFn rPrev s hs).wires =
      evalLRN baseVal s0Val s1Val bdVal (bvEvalWires c ρ xWires / 2 ^ s) := by
  dsimp only [compileLRNStep]
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
  let curW : Fin W0 → Nat := shiftRightWires s xWires zWire
  let hcur1 : ∀ j, curW j < rPrev.circuit.size := fun j =>
    Nat.lt_of_lt_of_le (shiftRightWires_lt s hx hz j) h1
  let rZero := addIsZero rPrev.circuit curW hcur1
  have eZero := addIsZero_spec rPrev.circuit ρ curW hcur1
  let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rZero.ext)
  let eZ := c.logicExtends_trans rPrev.ext rZero.ext
  let rS0 := step0Fn rZero.circuit curW rPrev.wires eZ
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) h2) (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) h2)
  have eS0Spec := hS0 rZero.circuit curW rPrev.wires eZ
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) h2) (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) h2)
  let h3 := rZero.circuit.size_le_of_extends (rZero.circuit.extends_of_logicExtends rS0.ext)
  let eS0 := c.logicExtends_trans eZ rS0.ext
  let rS1 := step1Fn rS0.circuit curW rPrev.wires eS0
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2 h3))
    (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) (Nat.le_trans h2 h3))
  have eS1Spec := hS1 rS0.circuit curW rPrev.wires eS0
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2 h3))
    (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) (Nat.le_trans h2 h3))
  let h4 := rS0.circuit.size_le_of_extends (rS0.circuit.extends_of_logicExtends rS1.ext)
  let eS1 := c.logicExtends_trans eS0 rS1.ext
  let curBit0 : Nat := xWires ⟨s, hs⟩
  let hBit0 : curBit0 < rS1.circuit.size :=
    Nat.lt_of_lt_of_le (hx ⟨s, hs⟩)
      (Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4)))
  let rRaw := addBvIte rS1.circuit (Nat.max Ws0 Ws1) curBit0 rS1.wires rS0.wires hBit0
    rS1.lt (fun j => Nat.lt_of_lt_of_le (rS0.lt j) h4)
  have hFitRaw : (if rS1.circuit.evalWire ρ curBit0 then bvEvalWires rS1.circuit ρ rS1.wires
      else bvEvalWires rS1.circuit ρ rS0.wires) < 2 ^ Nat.max Ws0 Ws1 := by
    cases rS1.circuit.evalWire ρ curBit0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.lt_of_lt_of_le (bvEvalWires_lt_two_pow _ _ _)
        (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_max_left _ _))
    · simp only [↓reduceIte]
      exact Nat.lt_of_lt_of_le (bvEvalWires_lt_two_pow _ _ _)
        (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_max_right _ _))
  have eRawSpec := addBvIte_spec rS1.circuit ρ (Nat.max Ws0 Ws1) curBit0 rS1.wires rS0.wires
    hBit0 rS1.lt (fun j => Nat.lt_of_lt_of_le (rS0.lt j) h4) hFitRaw
  let h5 := rS1.circuit.size_le_of_extends (rS1.circuit.extends_of_logicExtends rRaw.ext)
  let eRaw := c.logicExtends_trans eS1 rRaw.ext
  let rBd := boundFn rRaw.circuit curW eRaw
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 h5))))
  have eBdSpec := hBd rRaw.circuit curW eRaw
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 h5))))
  let h6 := rRaw.circuit.size_le_of_extends (rRaw.circuit.extends_of_logicExtends rBd.ext)
  let rMin := addBvMin rBd.circuit Wout rRaw.wires rBd.wires
    (fun j => Nat.lt_of_lt_of_le (rRaw.lt j) h6) rBd.lt
  have eMinSpec := addBvMin_spec rBd.circuit ρ Wout hWbd rRaw.wires rBd.wires
    (fun j => Nat.lt_of_lt_of_le (rRaw.lt j) h6) rBd.lt
  let h7 := rBd.circuit.size_le_of_extends (rBd.circuit.extends_of_logicExtends rMin.ext)
  let hZeroLt : rZero.wire < rMin.circuit.size :=
    Nat.lt_of_lt_of_le rZero.lt
      (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 h7))))
  let hPrevLt : ∀ j, rPrev.wires j < rMin.circuit.size := fun j =>
    Nat.lt_of_lt_of_le (rPrev.lt j)
      (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 h7)))))
  let rNext := addBvIte rMin.circuit Wout rZero.wire rPrev.wires rMin.wires hZeroLt hPrevLt rMin.lt
  have hFitNext : (if rMin.circuit.evalWire ρ rZero.wire then bvEvalWires rMin.circuit ρ rPrev.wires
      else bvEvalWires rMin.circuit ρ rMin.wires) < 2 ^ Wout := by
    cases rMin.circuit.evalWire ρ rZero.wire <;> exact bvEvalWires_lt_two_pow _ _ _
  have eNextSpec := addBvIte_spec rMin.circuit ρ Wout rZero.wire rPrev.wires rMin.wires
    hZeroLt hPrevLt rMin.lt hFitNext
  change rNext.circuit.size ≤ _ ∧ bvEvalWires rNext.circuit ρ rNext.wires = _
  have hSzZ : rZero.circuit.size = rPrev.circuit.size + 2 * W0 + 1 := eZero.1
  have hSz0 : rS0.circuit.size ≤ rZero.circuit.size + B0 := eS0Spec.1
  have hSz1 : rS1.circuit.size ≤ rS0.circuit.size + B1 := eS1Spec.1
  have hSzR : rRaw.circuit.size = rS1.circuit.size + 4 * Nat.max Ws0 Ws1 + 1 := eRawSpec.1
  have hSzB : rBd.circuit.size ≤ rRaw.circuit.size + Bbd := eBdSpec.1
  have hSzM : rMin.circuit.size = rBd.circuit.size +
      5 * Nat.max (Nat.max Ws0 Ws1) Wbd + 4 * Wout + 3 := eMinSpec.1
  have hSzN : rNext.circuit.size = rMin.circuit.size + 4 * Wout + 1 := eNextSpec.1
  refine ⟨by omega, ?_⟩
  let curVal := bvEvalWires c ρ xWires / 2 ^ s
  let prevVal := evalLRN baseVal s0Val s1Val bdVal (bvEvalWires c ρ xWires / 2 ^ (s + 1))
  have hCurC : bvEvalWires c ρ curW = curVal :=
    bvEvalWires_shiftRightWires c ρ s xWires zWire hzF
  have hCurPrev : bvEvalWires rPrev.circuit ρ curW = curVal := by
    rw [bvEvalWires_of_extends (c.extends_of_logicExtends rPrev.ext) ρ curW
      (shiftRightWires_lt s hx hz), hCurC]
  have hCurZero : bvEvalWires rZero.circuit ρ curW = curVal := by
    rw [bvEvalWires_of_extends (c.extends_of_logicExtends eZ) ρ curW
      (shiftRightWires_lt s hx hz), hCurC]
  have hCurS0 : bvEvalWires rS0.circuit ρ curW = curVal := by
    rw [bvEvalWires_of_extends (c.extends_of_logicExtends eS0) ρ curW
      (shiftRightWires_lt s hx hz), hCurC]
  have hCurRaw : bvEvalWires rRaw.circuit ρ curW = curVal := by
    rw [bvEvalWires_of_extends (c.extends_of_logicExtends eRaw) ρ curW
      (shiftRightWires_lt s hx hz), hCurC]
  have hPrevZero : bvEvalWires rZero.circuit ρ rPrev.wires = prevVal := by
    rw [bvEvalWires_of_extends (rPrev.circuit.extends_of_logicExtends rZero.ext) ρ
      rPrev.wires rPrev.lt, hPrevVal]
  have hPrevS0 : bvEvalWires rS0.circuit ρ rPrev.wires = prevVal := by
    rw [bvEvalWires_of_extends (rPrev.circuit.extends_of_logicExtends
      (rPrev.circuit.logicExtends_trans rZero.ext rS0.ext)) ρ rPrev.wires rPrev.lt, hPrevVal]
  have hPrevMin : bvEvalWires rMin.circuit ρ rPrev.wires = prevVal := by
    have ePM := rPrev.circuit.extends_of_logicExtends
      (rPrev.circuit.logicExtends_trans rZero.ext
        (rZero.circuit.logicExtends_trans rS0.ext
          (rS0.circuit.logicExtends_trans rS1.ext
            (rS1.circuit.logicExtends_trans rRaw.ext
              (rRaw.circuit.logicExtends_trans rBd.ext rMin.ext)))))
    rw [bvEvalWires_of_extends ePM ρ rPrev.wires rPrev.lt, hPrevVal]
  have hZeroMin : rMin.circuit.evalWire ρ rZero.wire = decide (curVal = 0) := by
    have eZM := rZero.circuit.extends_of_logicExtends
      (rZero.circuit.logicExtends_trans rS0.ext
        (rS0.circuit.logicExtends_trans rS1.ext
          (rS1.circuit.logicExtends_trans rRaw.ext
            (rRaw.circuit.logicExtends_trans rBd.ext rMin.ext))))
    rw [rZero.circuit.evalWire_of_extends eZM ρ rZero.lt, eZero.2, hCurPrev]
  have hBit0Val : rS1.circuit.evalWire ρ curBit0 = decide (curVal % 2 = 1) := by
    rw [c.evalWire_of_extends (c.extends_of_logicExtends eS1) ρ (hx ⟨s, hs⟩)]
    have ht := testBit_bvEvalWires c ρ xWires s
    simp only [hs, ↓reduceDIte] at ht
    rw [← ht, Nat.testBit_eq_decide_div_mod_eq]
  have hRawVal : bvEvalWires rRaw.circuit ρ rRaw.wires =
      if curVal % 2 = 0 then s0Val curVal prevVal else s1Val curVal prevVal := by
    rw [eRawSpec.2, hBit0Val, eS1Spec.2,
      bvEvalWires_of_extends (rS0.circuit.extends_of_logicExtends rS1.ext) ρ rS0.wires rS0.lt,
      eS0Spec.2, hCurZero, hPrevZero, hCurS0, hPrevS0]
    if hmod0 : curVal % 2 = 0 then
      simp only [hmod0, ↓reduceIte]; rfl
    else
      have heq1 : curVal % 2 = 1 := by omega
      simp only [heq1, ↓reduceIte]; rfl
  have hMinVal : bvEvalWires rMin.circuit ρ rMin.wires =
      Nat.min (if curVal % 2 = 0 then s0Val curVal prevVal else s1Val curVal prevVal)
        (bdVal curVal) := by
    rw [eMinSpec.2,
      bvEvalWires_of_extends (rRaw.circuit.extends_of_logicExtends rBd.ext) ρ rRaw.wires rRaw.lt,
      hRawVal, eBdSpec.2, hCurRaw]
  rw [eNextSpec.2, hZeroMin, hPrevMin, hMinVal]
  have hDivStep : curVal / 2 = bvEvalWires c ρ xWires / 2 ^ (s + 1) := by
    dsimp only [curVal]
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  cases hcur : curVal with
  | zero =>
      simp only [decide_true, ↓reduceIte]
      dsimp only [prevVal]
      rw [← hDivStep, hcur, Nat.zero_div]
      exact congrArg (evalLRN baseVal s0Val s1Val bdVal) hcur.symm
  | succ m =>
      simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hPrevEq : prevVal = evalLRN baseVal s0Val s1Val bdVal ((m + 1) / 2) := by
        dsimp only [prevVal]
        rw [← hDivStep, hcur]
      rw [hPrevEq, show bvEvalWires c ρ xWires / 2 ^ s = m + 1 from hcur]
      conv_rhs => rw [evalLRN]

/-- Top-down `d`-step iteration for Cobham `lrn`: starting from `baseWires` holding
`evalLRN ... (x / 2^W0) = base`, iterates `d ≤ W0` times to compute `evalLRN ... (x / 2^(W0 - d))`. -/
def compileLRNLoop {W0 Wout Ws0 Ws1 Wbd : Nat} (c : QCircuit)
    (xWires : Fin W0 → Nat) (zWire : Nat)
    (hx : ∀ j, xWires j < c.size) (hz : zWire < c.size)
    (step0Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0)
    (step1Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1)
    (boundFn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd)
    (hWbd : Wbd ≤ Wout)
    (baseWires : Fin Wout → Nat) (hbase : ∀ j, baseWires j < c.size) :
    (d : Nat) → d ≤ W0 → CWireVec c Wout
  | 0, _ => ⟨c, baseWires, c.logicExtends_refl, hbase⟩
  | d + 1, hd =>
      compileLRNStep c xWires zWire hx hz step0Fn step1Fn boundFn
        (compileLRNLoop c xWires zWire hx hz step0Fn step1Fn boundFn hWbd
          baseWires hbase d (by omega))
        (W0 - (d + 1)) (by omega)

/-- Size and exact `evalLRN` specification of `compileLRNLoop`. -/
theorem compileLRNLoop_spec (ρ : Nat → Bool) {W0 Wout Ws0 Ws1 Wbd : Nat} (c : QCircuit)
    (xWires : Fin W0 → Nat) (zWire : Nat)
    (hx : ∀ j, xWires j < c.size) (hz : zWire < c.size) (hzF : c.evalWire ρ zWire = false)
    (step0Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0)
    (step1Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1)
    (boundFn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd)
    (hWbd : Wbd ≤ Wout)
    (baseWires : Fin Wout → Nat) (hbase : ∀ j, baseWires j < c.size)
    (baseVal : Nat) (s0Val s1Val : Nat → Nat → Nat) (bdVal : Nat → Nat)
    (B0 B1 Bbd : Nat)
    (hBaseVal : bvEvalWires c ρ baseWires = baseVal)
    (hS0 : ∀ c' curW prevW he hc hp,
      (step0Fn c' curW prevW he hc hp).circuit.size ≤ c'.size + B0 ∧
      bvEvalWires (step0Fn c' curW prevW he hc hp).circuit ρ
        (step0Fn c' curW prevW he hc hp).wires =
        s0Val (bvEvalWires c' ρ curW) (bvEvalWires c' ρ prevW))
    (hS1 : ∀ c' curW prevW he hc hp,
      (step1Fn c' curW prevW he hc hp).circuit.size ≤ c'.size + B1 ∧
      bvEvalWires (step1Fn c' curW prevW he hc hp).circuit ρ
        (step1Fn c' curW prevW he hc hp).wires =
        s1Val (bvEvalWires c' ρ curW) (bvEvalWires c' ρ prevW))
    (hBd : ∀ c' curW he hc,
      (boundFn c' curW he hc).circuit.size ≤ c'.size + Bbd ∧
      bvEvalWires (boundFn c' curW he hc).circuit ρ (boundFn c' curW he hc).wires =
        bdVal (bvEvalWires c' ρ curW)) :
    ∀ (d : Nat) (hd : d ≤ W0),
      (compileLRNLoop c xWires zWire hx hz step0Fn step1Fn boundFn hWbd baseWires hbase d hd).circuit.size ≤
        c.size + d * (2 * W0 + B0 + B1 + Bbd + 4 * Nat.max Ws0 Ws1 +
          5 * Nat.max (Nat.max Ws0 Ws1) Wbd + 8 * Wout + 6) ∧
      bvEvalWires
        (compileLRNLoop c xWires zWire hx hz step0Fn step1Fn boundFn hWbd baseWires hbase d hd).circuit ρ
        (compileLRNLoop c xWires zWire hx hz step0Fn step1Fn boundFn hWbd baseWires hbase d hd).wires =
        evalLRN baseVal s0Val s1Val bdVal (bvEvalWires c ρ xWires / 2 ^ (W0 - d))
  | 0, _ => by
      dsimp only [compileLRNLoop]
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_zero, Nat.div_eq_of_lt (bvEvalWires_lt_two_pow c ρ xWires), evalLRN]
      exact hBaseVal
  | d + 1, hd => by
      dsimp only [compileLRNLoop]
      have ih := compileLRNLoop_spec ρ c xWires zWire hx hz hzF step0Fn step1Fn boundFn hWbd
        baseWires hbase baseVal s0Val s1Val bdVal B0 B1 Bbd hBaseVal hS0 hS1 hBd d (by omega)
      have hsEq : W0 - (d + 1) + 1 = W0 - d := by omega
      have hStep := compileLRNStep_spec ρ c xWires zWire hx hz hzF step0Fn step1Fn boundFn hWbd
        baseVal s0Val s1Val bdVal B0 B1 Bbd hS0 hS1 hBd
        (compileLRNLoop c xWires zWire hx hz step0Fn step1Fn boundFn hWbd baseWires hbase d (by omega))
        (W0 - (d + 1)) (by omega) (by rw [hsEq]; exact ih.2)
      refine ⟨?_, hStep.2⟩
      have hMul : (d + 1) * (2 * W0 + B0 + B1 + Bbd + 4 * Nat.max Ws0 Ws1 +
            5 * Nat.max (Nat.max Ws0 Ws1) Wbd + 8 * Wout + 6) =
          d * (2 * W0 + B0 + B1 + Bbd + 4 * Nat.max Ws0 Ws1 +
            5 * Nat.max (Nat.max Ws0 Ws1) Wbd + 8 * Wout + 6) +
          (2 * W0 + B0 + B1 + Bbd + 4 * Nat.max Ws0 Ws1 +
            5 * Nat.max (Nat.max Ws0 Ws1) Wbd + 8 * Wout + 6) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Standalone helper compiling `PV1Func.s0` (`x ↦ 2 * x`). -/
private def compileS0 (c : QCircuit) {W : Nat} (u : Fin W → Nat) (hu : ∀ j, u j < c.size) :
    CWireVec c (W + 1) :=
  let r0 := addConstFalse c
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends r0.ext)
  ⟨r0.circuit, Fin.cases r0.wire u, r0.ext, fun j => by
    cases j using Fin.cases with
    | zero => exact r0.lt
    | succ i => exact Nat.lt_of_lt_of_le (hu i) h1⟩

/-- Standalone helper compiling `PV1Func.s1` (`x ↦ 2 * x + 1`). -/
private def compileS1 (c : QCircuit) {W : Nat} (u : Fin W → Nat) (hu : ∀ j, u j < c.size) :
    CWireVec c (W + 1) :=
  let r1 := addConstTrue c
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends r1.ext)
  ⟨r1.circuit, Fin.cases r1.wire u, r1.ext, fun j => by
    cases j using Fin.cases with
    | zero => exact r1.lt
    | succ i => exact Nat.lt_of_lt_of_le (hu i) h1⟩

/-- Standalone helper compiling `PV1Func.half` (`x ↦ x / 2`). -/
private def compileHalf (c : QCircuit) {W : Nat} (u : Fin W → Nat) (hu : ∀ j, u j < c.size) :
    CWireVec c W :=
  let r0 := addConstFalse c
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends r0.ext)
  ⟨r0.circuit, shiftRightWires 1 u r0.wire, r0.ext,
    shiftRightWires_lt 1 (fun j => Nat.lt_of_lt_of_le (hu j) h1) r0.lt⟩

/-- Standalone helper compiling `PV1Func.cond` (`if x = 0 then z else y`). -/
private def compileCond (c : QCircuit) {W0 W1 W2 : Nat}
    (u0 : Fin W0 → Nat) (u1 : Fin W1 → Nat) (u2 : Fin W2 → Nat)
    (h0 : ∀ j, u0 j < c.size) (h1 : ∀ j, u1 j < c.size) (h2 : ∀ j, u2 j < c.size) :
    CWireVec c (Nat.max W1 W2) :=
  let rZ := addIsZero c u0 h0
  let hs := c.size_le_of_extends (c.extends_of_logicExtends rZ.ext)
  let rI := addBvIte rZ.circuit (Nat.max W1 W2) rZ.wire u2 u1 rZ.lt
    (fun j => Nat.lt_of_lt_of_le (h2 j) hs) (fun j => Nat.lt_of_lt_of_le (h1 j) hs)
  ⟨rI.circuit, rI.wires, c.logicExtends_trans rZ.ext rI.ext, rI.lt⟩

/-- Standalone helper compiling `PV1Func.eqB` (`if x = y then 1 else 0`). -/
private def compileEqB (c : QCircuit) {W0 W1 : Nat} (u0 : Fin W0 → Nat) (u1 : Fin W1 → Nat)
    (h0 : ∀ j, u0 j < c.size) (h1 : ∀ j, u1 j < c.size) : CWireVec c 1 :=
  let rEq := addBvEqFlex c u0 u1 h0 h1
  ⟨rEq.circuit, fun _ => rEq.wire, rEq.ext, fun _ => rEq.lt⟩

/-- Standalone helper compiling `PV1Func.leB` (`if x ≤ y then 1 else 0`). -/
private def compileLeB (c : QCircuit) {W0 W1 : Nat} (u0 : Fin W0 → Nat) (u1 : Fin W1 → Nat)
    (h0 : ∀ j, u0 j < c.size) (h1 : ∀ j, u1 j < c.size) : CWireVec c 1 :=
  let rLe := addBvLeFlex c u0 u1 h0 h1
  ⟨rLe.circuit, fun _ => rLe.wire, rLe.ext, fun _ => rLe.lt⟩

/-- Standalone helper compiling `PV1Func.comp g hs`. -/
private def compileComp (c : QCircuit) {m Wg : Nat} {outWs : Fin m → Nat}
    (buildArgs : ∀ (j : Fin m) (c' : QCircuit), c.LogicExtends c' → CWireVec c' (outWs j))
    (buildG : ∀ (c' : QCircuit) (ws' : ∀ j : Fin m, Fin (outWs j) → Nat),
      (∀ j r, ws' j r < c'.size) → CWireVec c' Wg) : CWireVec c Wg :=
  let rArgs := compileCWireFam c buildArgs
  let rOut := buildG rArgs.circuit rArgs.wires rArgs.lt
  ⟨rOut.circuit, rOut.wires, c.logicExtends_trans rArgs.ext rOut.ext, rOut.lt⟩

/-- Standalone helper compiling `PV1Func.lrn base step0 step1 bound`. -/
private def compileLRN (c : QCircuit) {k Wb Ws0 Ws1 Wbd : Nat} {ws : Fin (k + 1) → Nat}
    (inWires : ∀ i : Fin (k + 1), Fin (ws i) → Nat) (hin : ∀ i j, inWires i j < c.size)
    (buildBase : ∀ (c' : QCircuit) (rw : ∀ i : Fin k, Fin (ws i.succ) → Nat),
      (∀ i j, rw i j < c'.size) → CWireVec c' Wb)
    (buildS0 : ∀ (c' : QCircuit) (iw : ∀ i : Fin (k + 2),
      Fin (consBounds (ws 0) (consBounds (Nat.max Wb Wbd) (fun r => ws r.succ)) i) → Nat),
      (∀ i j, iw i j < c'.size) → CWireVec c' Ws0)
    (buildS1 : ∀ (c' : QCircuit) (iw : ∀ i : Fin (k + 2),
      Fin (consBounds (ws 0) (consBounds (Nat.max Wb Wbd) (fun r => ws r.succ)) i) → Nat),
      (∀ i j, iw i j < c'.size) → CWireVec c' Ws1)
    (buildBd : ∀ (c' : QCircuit) (iw : ∀ i : Fin (k + 1),
      Fin (consBounds (ws 0) (fun r => ws r.succ) i) → Nat),
      (∀ i j, iw i j < c'.size) → CWireVec c' Wbd) :
    CWireVec c (Nat.max Wb Wbd) :=
  let restWires := fun i : Fin k => inWires i.succ
  let Wout := Nat.max Wb Wbd
  let rBase := buildBase c restWires (fun i => hin i.succ)
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends rBase.ext)
  let rZ := addConstFalse rBase.circuit
  let h2 := rBase.circuit.size_le_of_extends (rBase.circuit.extends_of_logicExtends rZ.ext)
  let eZ := c.logicExtends_trans rBase.ext rZ.ext
  let basePad := padWireVec Wout rBase.wires rZ.wire
  let hBasePad : ∀ j, basePad j < rZ.circuit.size :=
    padWireVec_lt Wout (fun j => Nat.lt_of_lt_of_le (rBase.lt j) h2) rZ.lt
  let hxZ : ∀ j, inWires 0 j < rZ.circuit.size := fun j =>
    Nat.lt_of_lt_of_le (hin 0 j) (Nat.le_trans h1 h2)
  let rLoop := compileLRNLoop rZ.circuit (inWires 0) rZ.wire hxZ rZ.lt
    (fun c' curW prevW he hc hp =>
      let hSz := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZ he))
      buildS0 c' (consWires curW (consWires prevW restWires))
        (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz))))
    (fun c' curW prevW he hc hp =>
      let hSz := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZ he))
      buildS1 c' (consWires curW (consWires prevW restWires))
        (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz))))
    (fun c' curW he hc =>
      let hSz := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZ he))
      buildBd c' (consWires curW restWires)
        (consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz)))
    (Nat.le_max_right Wb Wbd) basePad hBasePad (ws 0) (Nat.le_refl _)
  ⟨rLoop.circuit, rLoop.wires, c.logicExtends_trans eZ rLoop.ext, rLoop.lt⟩

/-- Structural core compiler from any pure Cobham `PV₁` function `f : PV1Func false k` to a
pure-logic `QCircuit` extension computing `evalPV1Pure f` at width `funcOutWidth f ws`. -/
def compileFuncCore : ∀ {k : Nat} (f : PV1Func false k) (c : QCircuit) {ws : Fin k → Nat}
    (inWires : ∀ i : Fin k, Fin (ws i) → Nat),
    (∀ i j, inWires i j < c.size) → CWireVec c (funcOutWidth f ws)
  | _, .zero _, c, _, _, _ => ⟨c, Fin.elim0, c.logicExtends_refl, fun j => Fin.elim0 j⟩
  | _, .proj i, c, _, inWires, hin => ⟨c, inWires i, c.logicExtends_refl, hin i⟩
  | _, .s0, c, _, inWires, hin => compileS0 c (inWires 0) (hin 0)
  | _, .s1, c, _, inWires, hin => compileS1 c (inWires 0) (hin 0)
  | _, .half, c, _, inWires, hin => compileHalf c (inWires 0) (hin 0)
  | _, .smash, c, _, inWires, hin => addSmash c (inWires 0) (inWires 1) (hin 0) (hin 1)
  | _, .cond, c, _, inWires, hin =>
      compileCond c (inWires 0) (inWires 1) (inWires 2) (hin 0) (hin 1) (hin 2)
  | _, .eqB, c, _, inWires, hin => compileEqB c (inWires 0) (inWires 1) (hin 0) (hin 1)
  | _, .leB, c, _, inWires, hin => compileLeB c (inWires 0) (inWires 1) (hin 0) (hin 1)
  | _, .comp g hs, c, _, inWires, hin =>
      compileComp c
        (fun j c' he =>
          let hSz := c.size_le_of_extends (c.extends_of_logicExtends he)
          compileFuncCore (hs j) c' inWires (fun i r => Nat.lt_of_lt_of_le (hin i r) hSz))
        (fun c' ws' h' => compileFuncCore g c' ws' h')
  | _, .lrn base step0 step1 bound, c, ws, inWires, hin =>
      have hWsEq : consBounds (ws 0) (fun i => ws i.succ) = ws := by
        funext i; cases i using Fin.cases <;> rfl
      let WbdEq : funcOutWidth bound (consBounds (ws 0) (fun i => ws i.succ)) = funcOutWidth bound ws := by
        rw [hWsEq]
      let r := compileLRN c inWires hin
        (fun c' rw hrw => compileFuncCore base c' rw hrw)
        (fun c' iw hiw => compileFuncCore step0 c' iw hiw)
        (fun c' iw hiw => compileFuncCore step1 c' iw hiw)
        (fun c' iw hiw =>
          let rB := compileFuncCore bound c' iw hiw
          ⟨rB.circuit, fun j => rB.wires ⟨j.val, by rw [WbdEq]; exact j.isLt⟩,
            rB.ext, fun j => rB.lt _⟩)
      r
  | _, .oracleF hb, _, _, _, _ => nomatch hb
  | _, .oracleG hb, _, _, _, _ => nomatch hb

/-- Structural compiler from any pure Cobham `PV₁` function `f : PV1Func false k` to a pure-logic
`QCircuit` extension computing `evalPV1Pure f` at width `funcOutWidth f ws`. -/
def compileFunc (c : QCircuit) {k : Nat} (f : PV1Func false k) {ws : Fin k → Nat}
    (inWires : ∀ i : Fin k, Fin (ws i) → Nat) (hin : ∀ i j, inWires i j < c.size) :
    CWireVec c (funcOutWidth f ws) :=
  compileFuncCore f c inWires hin

/-- Constructive polynomial gate-count envelope `funcSizePoly f` dominating the number of gates
added by `compileFunc c f`. -/
def funcSizePoly : ∀ {k : Nat}, PV1Func false k → PolyBound
  | _, .zero _ | _, .proj _ => PolyBound.const 0
  | _, .s0 | _, .s1 | _, .half => PolyBound.const 1
  | _, .smash => ⟨15, 4, by omega⟩
  | _, .cond => ⟨8, 1, by omega⟩
  | _, .eqB => ⟨8, 1, by omega⟩
  | _, .leB => ⟨7, 1, by omega⟩
  | _, .comp g hs =>
      (sumPolyFin (fun j => funcSizePoly (hs j))).add
        ((funcSizePoly g).comp (maxPolyFin (fun j => lenPoly (hs j))))
  | _, .lrn base step0 step1 bound =>
      let lOut := (lenPoly base).max (lenPoly bound)
      let lIn := PolyBound.id.max lOut
      let lStep := ((lenPoly step0).max (lenPoly step1)).comp lIn
      let pS0 := (funcSizePoly step0).comp lIn
      let pS1 := (funcSizePoly step1).comp lIn
      let pBd := funcSizePoly bound
      let pPer := (((PolyBound.const 10).mul PolyBound.id).add (pS0.add (pS1.add pBd))).add
        (((PolyBound.const 10).mul lStep).add ((PolyBound.const 15).mul lOut))
      ((funcSizePoly base).add (PolyBound.const 1)).add (PolyBound.id.mul pPer)
  | _, .oracleF hb => nomatch hb
  | _, .oracleG hb => nomatch hb

private theorem smash_gates_le_poly (W₁ W₂ M : Nat) (h1 : W₁ ≤ M) (h2 : W₂ ≤ M) :
    3 * W₁ + 3 * W₂ + 4 + (W₁ * W₂ + 1) * ((W₁ + 1) * (2 * W₂ + 4) + 1) ≤
      15 * (M + 1) ^ 4 := by
  let N := M + 1
  have hN : 1 ≤ N := Nat.succ_pos M
  have hN2 : 1 ≤ N * N := by
    have := Nat.mul_le_mul hN hN; simpa only [Nat.one_mul] using this
  have hN3 : 1 ≤ N * N * N := by
    have := Nat.mul_le_mul hN2 hN; simpa only [Nat.one_mul] using this
  have hN4 : 1 ≤ N * N * N * N := by
    have := Nat.mul_le_mul hN3 hN; simpa only [Nat.one_mul] using this
  have hPow : (M + 1) ^ 4 = N * N * N * N := by
    show N ^ 4 = N * N * N * N
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
  have hA : W₁ * W₂ + 1 ≤ N * N := by
    have := Nat.mul_le_mul h1 h2
    have hsq : M * M + 1 ≤ N * N := by
      dsimp only [N]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega
  have hB : (W₁ + 1) * (2 * W₂ + 4) + 1 ≤ 5 * (N * N) := by
    have hW1 : W₁ + 1 ≤ N := by omega
    have hW2 : 2 * W₂ + 4 ≤ 4 * N := by omega
    have hmul : (W₁ + 1) * (2 * W₂ + 4) ≤ N * (4 * N) := Nat.mul_le_mul hW1 hW2
    have hre : N * (4 * N) = 4 * (N * N) := by
      rw [Nat.mul_left_comm]
    omega
  have hProd : (W₁ * W₂ + 1) * ((W₁ + 1) * (2 * W₂ + 4) + 1) ≤ 5 * (N * N * N * N) := by
    have hmul := Nat.mul_le_mul hA hB
    have hre : N * N * (5 * (N * N)) = 5 * (N * N * N * N) := by
      rw [Nat.mul_left_comm (N * N) 5 (N * N), ← Nat.mul_assoc (N * N) N N]
    omega
  have hLin : 3 * W₁ + 3 * W₂ + 4 ≤ 10 * (N * N * N * N) := by
    have hN_le : N ≤ N * N * N * N := by
      have h12 : N ≤ N * N := Nat.le_mul_of_pos_right N hN
      have h23 : N * N ≤ N * N * N := Nat.le_mul_of_pos_right _ hN
      have h34 : N * N * N ≤ N * N * N * N := Nat.le_mul_of_pos_right _ hN
      omega
    omega
  rw [hPow]
  omega


private theorem compileS0_spec (c : QCircuit) (ρ : Nat → Bool) {W : Nat} (u : Fin W → Nat)
    (hu : ∀ j, u j < c.size) :
    (compileS0 c u hu).circuit.size = c.size + 1 ∧
    bvEvalWires (compileS0 c u hu).circuit ρ (compileS0 c u hu).wires = 2 * bvEvalWires c ρ u := by
  dsimp only [compileS0]
  have hF := addConstFalse_spec c ρ
  refine ⟨hF.1, ?_⟩
  simp only [bvEvalWires, Fin.cases_zero, Fin.cases_succ, hF.2, Bool.false_eq_true, ↓reduceIte,
    Nat.zero_add]
  rw [bvEvalWires_of_extends (c.extends_of_logicExtends (addConstFalse c).ext) ρ u hu]

private theorem compileS1_spec (c : QCircuit) (ρ : Nat → Bool) {W : Nat} (u : Fin W → Nat)
    (hu : ∀ j, u j < c.size) :
    (compileS1 c u hu).circuit.size = c.size + 1 ∧
    bvEvalWires (compileS1 c u hu).circuit ρ (compileS1 c u hu).wires = 2 * bvEvalWires c ρ u + 1 := by
  dsimp only [compileS1]
  have hT := addConstTrue_spec c ρ
  refine ⟨hT.1, ?_⟩
  simp only [bvEvalWires, Fin.cases_zero, Fin.cases_succ, hT.2, ↓reduceIte]
  rw [bvEvalWires_of_extends (c.extends_of_logicExtends (addConstTrue c).ext) ρ u hu]
  omega

private theorem compileHalf_spec (c : QCircuit) (ρ : Nat → Bool) {W : Nat} (u : Fin W → Nat)
    (hu : ∀ j, u j < c.size) :
    (compileHalf c u hu).circuit.size = c.size + 1 ∧
    bvEvalWires (compileHalf c u hu).circuit ρ (compileHalf c u hu).wires = bvEvalWires c ρ u / 2 := by
  dsimp only [compileHalf]
  have hF := addConstFalse_spec c ρ
  refine ⟨hF.1, ?_⟩
  rw [bvEvalWires_shiftRightWires _ ρ 1 u _ hF.2,
    bvEvalWires_of_extends (c.extends_of_logicExtends (addConstFalse c).ext) ρ u hu, Nat.pow_one]

private theorem compileCond_spec (c : QCircuit) (ρ : Nat → Bool) {W0 W1 W2 : Nat}
    (u0 : Fin W0 → Nat) (u1 : Fin W1 → Nat) (u2 : Fin W2 → Nat)
    (h0 : ∀ j, u0 j < c.size) (h1 : ∀ j, u1 j < c.size) (h2 : ∀ j, u2 j < c.size) :
    (compileCond c u0 u1 u2 h0 h1 h2).circuit.size = c.size + 2 * W0 + 4 * Nat.max W1 W2 + 2 ∧
    bvEvalWires (compileCond c u0 u1 u2 h0 h1 h2).circuit ρ (compileCond c u0 u1 u2 h0 h1 h2).wires =
      if bvEvalWires c ρ u0 = 0 then bvEvalWires c ρ u2 else bvEvalWires c ρ u1 := by
  dsimp only [compileCond]
  let rZ := addIsZero c u0 h0
  have eZ := addIsZero_spec c ρ u0 h0
  let hs := c.size_le_of_extends (c.extends_of_logicExtends rZ.ext)
  have hFit : (if rZ.circuit.evalWire ρ rZ.wire then bvEvalWires rZ.circuit ρ u2
      else bvEvalWires rZ.circuit ρ u1) < 2 ^ Nat.max W1 W2 := by
    cases rZ.circuit.evalWire ρ rZ.wire
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.lt_of_lt_of_le (bvEvalWires_lt_two_pow _ _ _)
        (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_max_left _ _))
    · simp only [↓reduceIte]
      exact Nat.lt_of_lt_of_le (bvEvalWires_lt_two_pow _ _ _)
        (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_max_right _ _))
  have eI := addBvIte_spec rZ.circuit ρ (Nat.max W1 W2) rZ.wire u2 u1 rZ.lt
    (fun j => Nat.lt_of_lt_of_le (h2 j) hs) (fun j => Nat.lt_of_lt_of_le (h1 j) hs) hFit
  refine ⟨by rw [show (addBvIte (addIsZero c u0 h0).circuit (Nat.max W1 W2)
      (addIsZero c u0 h0).wire u2 u1 _ _ _).circuit.size = _ from eI.1, eZ.1]; omega, ?_⟩
  rw [eI.2, eZ.2,
    bvEvalWires_of_extends (c.extends_of_logicExtends rZ.ext) ρ u2 h2,
    bvEvalWires_of_extends (c.extends_of_logicExtends rZ.ext) ρ u1 h1]
  if hz : bvEvalWires c ρ u0 = 0 then
    simp only [hz, decide_true, ↓reduceIte]
  else
    simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem compileEqB_spec (c : QCircuit) (ρ : Nat → Bool) {W0 W1 : Nat}
    (u0 : Fin W0 → Nat) (u1 : Fin W1 → Nat) (h0 : ∀ j, u0 j < c.size) (h1 : ∀ j, u1 j < c.size) :
    (compileEqB c u0 u1 h0 h1).circuit.size = c.size + 6 * Nat.max W0 W1 + 2 ∧
    bvEvalWires (compileEqB c u0 u1 h0 h1).circuit ρ (compileEqB c u0 u1 h0 h1).wires =
      if bvEvalWires c ρ u0 = bvEvalWires c ρ u1 then 1 else 0 := by
  dsimp only [compileEqB]
  have eEq := addBvEqFlex_spec c ρ u0 u1 h0 h1
  refine ⟨eEq.1, ?_⟩
  simp only [bvEvalWires, Nat.mul_zero, Nat.add_zero, eEq.2]
  if h : bvEvalWires c ρ u0 = bvEvalWires c ρ u1 then
    simp only [h, decide_true, ↓reduceIte]
  else
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem compileLeB_spec (c : QCircuit) (ρ : Nat → Bool) {W0 W1 : Nat}
    (u0 : Fin W0 → Nat) (u1 : Fin W1 → Nat) (h0 : ∀ j, u0 j < c.size) (h1 : ∀ j, u1 j < c.size) :
    (compileLeB c u0 u1 h0 h1).circuit.size = c.size + 5 * Nat.max W0 W1 + 2 ∧
    bvEvalWires (compileLeB c u0 u1 h0 h1).circuit ρ (compileLeB c u0 u1 h0 h1).wires =
      if bvEvalWires c ρ u0 ≤ bvEvalWires c ρ u1 then 1 else 0 := by
  dsimp only [compileLeB]
  have eLe := addBvLeFlex_spec c ρ u0 u1 h0 h1
  refine ⟨eLe.1, ?_⟩
  simp only [bvEvalWires, Nat.mul_zero, Nat.add_zero, eLe.2]
  if h : bvEvalWires c ρ u0 ≤ bvEvalWires c ρ u1 then
    simp only [h, decide_true, ↓reduceIte]
  else
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem compileComp_spec (c : QCircuit) (ρ : Nat → Bool) {m Wg : Nat} {outWs : Fin m → Nat}
    (buildArgs : ∀ (j : Fin m) (c' : QCircuit), c.LogicExtends c' → CWireVec c' (outWs j))
    (buildG : ∀ (c' : QCircuit) (ws' : ∀ j : Fin m, Fin (outWs j) → Nat),
      (∀ j r, ws' j r < c'.size) → CWireVec c' Wg)
    (argBounds : Fin m → Nat) (gBound : Nat) (argVals : Fin m → Nat) (gVal : (Fin m → Nat) → Nat)
    (hArgs : ∀ (j : Fin m) (c' : QCircuit) (he : c.LogicExtends c'),
      (buildArgs j c' he).circuit.size ≤ c'.size + argBounds j ∧
      bvEvalWires (buildArgs j c' he).circuit ρ (buildArgs j c' he).wires = argVals j)
    (hG : ∀ (c' : QCircuit) (ws' : ∀ j : Fin m, Fin (outWs j) → Nat) (hw' : ∀ j r, ws' j r < c'.size),
      (buildG c' ws' hw').circuit.size ≤ c'.size + gBound ∧
      bvEvalWires (buildG c' ws' hw').circuit ρ (buildG c' ws' hw').wires =
        gVal (fun j => bvEvalWires c' ρ (ws' j))) :
    (compileComp c buildArgs buildG).circuit.size ≤ c.size + sumFinVec argBounds + gBound ∧
    bvEvalWires (compileComp c buildArgs buildG).circuit ρ (compileComp c buildArgs buildG).wires =
      gVal argVals := by
  dsimp only [compileComp]
  have hF := compileCWireFam_spec ρ c buildArgs argBounds argVals hArgs
  have hO := hG (compileCWireFam c buildArgs).circuit (compileCWireFam c buildArgs).wires
    (compileCWireFam c buildArgs).lt
  refine ⟨by omega, ?_⟩
  rw [hO.2]
  exact congrArg gVal (funext hF.2)

private theorem compileLRN_spec (c : QCircuit) (ρ : Nat → Bool) {k Wb Ws0 Ws1 Wbd : Nat}
    {ws : Fin (k + 1) → Nat} (inWires : ∀ i : Fin (k + 1), Fin (ws i) → Nat)
    (hin : ∀ i j, inWires i j < c.size)
    (buildBase : ∀ (c' : QCircuit) (rw : ∀ i : Fin k, Fin (ws i.succ) → Nat),
      (∀ i j, rw i j < c'.size) → CWireVec c' Wb)
    (buildS0 : ∀ (c' : QCircuit) (iw : ∀ i : Fin (k + 2),
      Fin (consBounds (ws 0) (consBounds (Nat.max Wb Wbd) (fun r => ws r.succ)) i) → Nat),
      (∀ i j, iw i j < c'.size) → CWireVec c' Ws0)
    (buildS1 : ∀ (c' : QCircuit) (iw : ∀ i : Fin (k + 2),
      Fin (consBounds (ws 0) (consBounds (Nat.max Wb Wbd) (fun r => ws r.succ)) i) → Nat),
      (∀ i j, iw i j < c'.size) → CWireVec c' Ws1)
    (buildBd : ∀ (c' : QCircuit) (iw : ∀ i : Fin (k + 1),
      Fin (consBounds (ws 0) (fun r => ws r.succ) i) → Nat),
      (∀ i j, iw i j < c'.size) → CWireVec c' Wbd)
    (Bbase B0 B1 Bbd : Nat) (baseVal : Nat) (s0Val s1Val : Nat → Nat → Nat) (bdVal : Nat → Nat)
    (hBase : (buildBase c (fun i => inWires i.succ) (fun i => hin i.succ)).circuit.size ≤ c.size + Bbase ∧
      bvEvalWires (buildBase c (fun i => inWires i.succ) (fun i => hin i.succ)).circuit ρ
        (buildBase c (fun i => inWires i.succ) (fun i => hin i.succ)).wires = baseVal)
    (hS0 : ∀ (c' : QCircuit) curW prevW (he : c.LogicExtends c') hc hp,
      let iw := consWires curW (consWires prevW (fun i => inWires i.succ))
      let hSz := c.size_le_of_extends (c.extends_of_logicExtends he)
      let hiw := consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz))
      (buildS0 c' iw hiw).circuit.size ≤ c'.size + B0 ∧
      bvEvalWires (buildS0 c' iw hiw).circuit ρ (buildS0 c' iw hiw).wires =
        s0Val (bvEvalWires c' ρ curW) (bvEvalWires c' ρ prevW))
    (hS1 : ∀ (c' : QCircuit) curW prevW (he : c.LogicExtends c') hc hp,
      let iw := consWires curW (consWires prevW (fun i => inWires i.succ))
      let hSz := c.size_le_of_extends (c.extends_of_logicExtends he)
      let hiw := consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz))
      (buildS1 c' iw hiw).circuit.size ≤ c'.size + B1 ∧
      bvEvalWires (buildS1 c' iw hiw).circuit ρ (buildS1 c' iw hiw).wires =
        s1Val (bvEvalWires c' ρ curW) (bvEvalWires c' ρ prevW))
    (hBd : ∀ (c' : QCircuit) curW (he : c.LogicExtends c') hc,
      let iw := consWires curW (fun i => inWires i.succ)
      let hSz := c.size_le_of_extends (c.extends_of_logicExtends he)
      let hiw := consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz)
      (buildBd c' iw hiw).circuit.size ≤ c'.size + Bbd ∧
      bvEvalWires (buildBd c' iw hiw).circuit ρ (buildBd c' iw hiw).wires =
        bdVal (bvEvalWires c' ρ curW)) :
    (compileLRN c inWires hin buildBase buildS0 buildS1 buildBd).circuit.size ≤
      c.size + Bbase + 1 + ws 0 * (2 * ws 0 + B0 + B1 + Bbd + 4 * Nat.max Ws0 Ws1 +
        5 * Nat.max (Nat.max Ws0 Ws1) Wbd + 8 * Nat.max Wb Wbd + 6) ∧
    bvEvalWires (compileLRN c inWires hin buildBase buildS0 buildS1 buildBd).circuit ρ
      (compileLRN c inWires hin buildBase buildS0 buildS1 buildBd).wires =
      evalLRN baseVal s0Val s1Val bdVal (bvEvalWires c ρ (inWires 0)) := by
  dsimp only [compileLRN]
  let rBase := buildBase c (fun i => inWires i.succ) (fun i => hin i.succ)
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends rBase.ext)
  let rZ := addConstFalse rBase.circuit
  have eZ := addConstFalse_spec rBase.circuit ρ
  let h2 := rBase.circuit.size_le_of_extends (rBase.circuit.extends_of_logicExtends rZ.ext)
  let eZExt := c.logicExtends_trans rBase.ext rZ.ext
  let basePad := padWireVec (Nat.max Wb Wbd) rBase.wires rZ.wire
  have hBasePadVal : bvEvalWires rZ.circuit ρ basePad = baseVal := by
    rw [bvEvalWires_padWireVec rZ.circuit ρ (Nat.le_max_left Wb Wbd) rBase.wires rZ.wire eZ.2,
      bvEvalWires_of_extends (rBase.circuit.extends_of_logicExtends rZ.ext) ρ rBase.wires rBase.lt,
      hBase.2]
  let rLoop := compileLRNLoop rZ.circuit (inWires 0) rZ.wire
    (fun j => Nat.lt_of_lt_of_le (hin 0 j) (Nat.le_trans h1 h2)) rZ.lt
    (fun c' curW prevW he hc hp =>
      let hSz := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZExt he))
      buildS0 c' (consWires curW (consWires prevW (fun i => inWires i.succ)))
        (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz))))
    (fun c' curW prevW he hc hp =>
      let hSz := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZExt he))
      buildS1 c' (consWires curW (consWires prevW (fun i => inWires i.succ)))
        (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz))))
    (fun c' curW he hc =>
      let hSz := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZExt he))
      buildBd c' (consWires curW (fun i => inWires i.succ))
        (consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz)))
    (Nat.le_max_right Wb Wbd) basePad
    (padWireVec_lt (Nat.max Wb Wbd) (fun j => Nat.lt_of_lt_of_le (rBase.lt j) h2) rZ.lt)
    (ws 0) (Nat.le_refl _)
  have hLoop : rLoop.circuit.size ≤ rZ.circuit.size + ws 0 * (2 * ws 0 + B0 + B1 + Bbd +
      4 * Nat.max Ws0 Ws1 + 5 * Nat.max (Nat.max Ws0 Ws1) Wbd + 8 * Nat.max Wb Wbd + 6) ∧
      bvEvalWires rLoop.circuit ρ rLoop.wires =
        evalLRN baseVal s0Val s1Val bdVal (bvEvalWires rZ.circuit ρ (inWires 0) / 2 ^ (ws 0 - ws 0)) :=
    compileLRNLoop_spec ρ rZ.circuit (inWires 0) rZ.wire
      (fun j => Nat.lt_of_lt_of_le (hin 0 j) (Nat.le_trans h1 h2)) rZ.lt eZ.2
      (fun c' curW prevW he hc hp =>
        let hSz := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZExt he))
        buildS0 c' (consWires curW (consWires prevW (fun i => inWires i.succ)))
          (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz))))
      (fun c' curW prevW he hc hp =>
        let hSz := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZExt he))
        buildS1 c' (consWires curW (consWires prevW (fun i => inWires i.succ)))
          (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz))))
      (fun c' curW he hc =>
        let hSz := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZExt he))
        buildBd c' (consWires curW (fun i => inWires i.succ))
          (consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz)))
      (Nat.le_max_right Wb Wbd) basePad
      (padWireVec_lt (Nat.max Wb Wbd) (fun j => Nat.lt_of_lt_of_le (rBase.lt j) h2) rZ.lt)
      baseVal s0Val s1Val bdVal B0 B1 Bbd hBasePadVal
      (fun c' curW prevW he hc hp => hS0 c' curW prevW (c.logicExtends_trans eZExt he) hc hp)
      (fun c' curW prevW he hc hp => hS1 c' curW prevW (c.logicExtends_trans eZExt he) hc hp)
      (fun c' curW he hc => hBd c' curW (c.logicExtends_trans eZExt he) hc)
      (ws 0) (Nat.le_refl _)
  change rLoop.circuit.size ≤ _ ∧ bvEvalWires rLoop.circuit ρ rLoop.wires = _
  have hSz1 : rBase.circuit.size ≤ c.size + Bbase := hBase.1
  have hSz2 : rZ.circuit.size = rBase.circuit.size + 1 := eZ.1
  have hSz3 := hLoop.1
  refine ⟨by omega, ?_⟩
  rw [hLoop.2, Nat.sub_self, Nat.pow_zero, Nat.div_one,
    bvEvalWires_of_extends (c.extends_of_logicExtends eZExt) ρ (inWires 0) (hin 0)]

/-- **Exact Semantics and Polynomial Gate Count of `compileFunc` (`compileFunc_spec`):**
For every pure `PV₁` function `f`, `compileFunc c f inWires hin` adds at most
`(funcSizePoly f).eval (maxBitBound ws)` logic gates and evaluates identically to `evalPV1Pure f`. -/
theorem compileFunc_spec (ρ : Nat → Bool) :
    ∀ {k : Nat} (f : PV1Func false k) (c : QCircuit) {ws : Fin k → Nat}
      (inWires : ∀ i : Fin k, Fin (ws i) → Nat) (hin : ∀ i j, inWires i j < c.size),
      (compileFunc c f inWires hin).circuit.size ≤ c.size + (funcSizePoly f).eval (maxBitBound ws) ∧
      bvEvalWires (compileFunc c f inWires hin).circuit ρ (compileFunc c f inWires hin).wires =
        evalPV1Pure f (fun i => bvEvalWires c ρ (inWires i))
  | _, .zero _, _, _, _, _ => ⟨Nat.le_add_right _ _, rfl⟩
  | _, .proj _, _, _, _, _ => ⟨Nat.le_add_right _ _, rfl⟩
  | _, .s0, c, _, inWires, hin => by
      have h := compileS0_spec c ρ (inWires 0) (hin 0)
      change (compileS0 c (inWires 0) (hin 0)).circuit.size ≤ _ ∧ _
      exact ⟨by simp only [funcSizePoly, PolyBound.eval_const]; omega, h.2⟩
  | _, .s1, c, _, inWires, hin => by
      have h := compileS1_spec c ρ (inWires 0) (hin 0)
      change (compileS1 c (inWires 0) (hin 0)).circuit.size ≤ _ ∧ _
      exact ⟨by simp only [funcSizePoly, PolyBound.eval_const]; omega, h.2⟩
  | _, .half, c, _, inWires, hin => by
      have h := compileHalf_spec c ρ (inWires 0) (hin 0)
      change (compileHalf c (inWires 0) (hin 0)).circuit.size ≤ _ ∧ _
      exact ⟨by simp only [funcSizePoly, PolyBound.eval_const]; omega, h.2⟩
  | _, .smash, c, ws, inWires, hin => by
      have h := addSmash_spec c ρ (inWires 0) (inWires 1) (hin 0) (hin 1)
      have hb := smash_gates_le_poly (ws 0) (ws 1) (maxBitBound ws)
        (le_maxBitBound ws 0) (le_maxBitBound ws 1)
      change (addSmash c (inWires 0) (inWires 1) (hin 0) (hin 1)).circuit.size ≤ _ ∧ _
      exact ⟨by simp only [funcSizePoly, PolyBound.eval]; omega, h.2⟩
  | _, .cond, c, ws, inWires, hin => by
      have h := compileCond_spec c ρ (inWires 0) (inWires 1) (inWires 2) (hin 0) (hin 1) (hin 2)
      have hW0 := le_maxBitBound ws 0
      have hMax : Nat.max (ws 1) (ws 2) ≤ maxBitBound ws :=
        Nat.max_le.mpr ⟨le_maxBitBound ws 1, le_maxBitBound ws 2⟩
      change (compileCond c (inWires 0) (inWires 1) (inWires 2) (hin 0) (hin 1) (hin 2)).circuit.size ≤ _ ∧ _
      exact ⟨by simp only [funcSizePoly, PolyBound.eval, Nat.pow_one]; omega, h.2⟩
  | _, .eqB, c, ws, inWires, hin => by
      have h := compileEqB_spec c ρ (inWires 0) (inWires 1) (hin 0) (hin 1)
      have hMax : Nat.max (ws 0) (ws 1) ≤ maxBitBound ws :=
        Nat.max_le.mpr ⟨le_maxBitBound ws 0, le_maxBitBound ws 1⟩
      change (compileEqB c (inWires 0) (inWires 1) (hin 0) (hin 1)).circuit.size ≤ _ ∧ _
      exact ⟨by simp only [funcSizePoly, PolyBound.eval, Nat.pow_one]; omega, h.2⟩
  | _, .leB, c, ws, inWires, hin => by
      have h := compileLeB_spec c ρ (inWires 0) (inWires 1) (hin 0) (hin 1)
      have hMax : Nat.max (ws 0) (ws 1) ≤ maxBitBound ws :=
        Nat.max_le.mpr ⟨le_maxBitBound ws 0, le_maxBitBound ws 1⟩
      change (compileLeB c (inWires 0) (inWires 1) (hin 0) (hin 1)).circuit.size ≤ _ ∧ _
      exact ⟨by simp only [funcSizePoly, PolyBound.eval, Nat.pow_one]; omega, h.2⟩
  | _, .comp g hs, c, ws, inWires, hin => by
      have hC := compileComp_spec c ρ
        (fun j c' he => compileFuncCore (hs j) c' inWires
          (fun i r => Nat.lt_of_lt_of_le (hin i r) (c.size_le_of_extends (c.extends_of_logicExtends he))))
        (fun c' ws' h' => compileFuncCore g c' ws' h')
        (fun j => (funcSizePoly (hs j)).eval (maxBitBound ws))
        ((funcSizePoly g).eval (maxBitBound (fun j => funcOutWidth (hs j) ws)))
        (fun j => evalPV1Pure (hs j) (fun i => bvEvalWires c ρ (inWires i)))
        (evalPV1Pure g)
        (fun j c' he => by
          have hsj := compileFunc_spec ρ (hs j) c' inWires
            (fun i r => Nat.lt_of_lt_of_le (hin i r) (c.size_le_of_extends (c.extends_of_logicExtends he)))
          refine ⟨hsj.1, ?_⟩
          change bvEvalWires (compileFunc c' (hs j) inWires _).circuit ρ
            (compileFunc c' (hs j) inWires _).wires = _
          rw [hsj.2]
          congr 1; funext i
          exact bvEvalWires_of_extends (c.extends_of_logicExtends he) ρ (inWires i) (hin i))
        (fun c' ws' hw' => compileFunc_spec ρ g c' ws' hw')
      have hSumLe : sumFinVec (fun j => (funcSizePoly (hs j)).eval (maxBitBound ws)) ≤
          (sumPolyFin (fun j => funcSizePoly (hs j))).eval (maxBitBound ws) :=
        sumFinVec_le_sumPolyFin _ _ _ (fun _ => Nat.le_refl _)
      have hArgW : maxBitBound (fun j => funcOutWidth (hs j) ws) ≤
          (maxPolyFin (fun j => lenPoly (hs j))).eval (maxBitBound ws) :=
        maxBitBound_le fun j => Nat.le_trans (funcOutWidth_le_lenPoly (hs j) ws)
          (le_eval_maxPolyFin (fun r => lenPoly (hs r)) j _)
      have hGLe : (funcSizePoly g).eval (maxBitBound (fun j => funcOutWidth (hs j) ws)) ≤
          ((funcSizePoly g).comp (maxPolyFin (fun j => lenPoly (hs j)))).eval (maxBitBound ws) :=
        Nat.le_trans ((funcSizePoly g).eval_mono hArgW) (PolyBound.le_eval_comp _ _ _)
      have hAddLe := PolyBound.le_eval_add (sumPolyFin (fun j => funcSizePoly (hs j)))
        ((funcSizePoly g).comp (maxPolyFin (fun j => lenPoly (hs j)))) (maxBitBound ws)
      exact ⟨by simp only [funcSizePoly]; exact Nat.le_trans hC.1 (by omega), hC.2⟩
  | k + 1, .lrn base step0 step1 bound, c, ws, inWires, hin => by
      let M := maxBitBound ws
      let restWs : Fin k → Nat := fun i => ws i.succ
      let Wout := Nat.max (funcOutWidth base restWs) (funcOutWidth bound ws)
      let lOut := (lenPoly base).max (lenPoly bound)
      let lIn := PolyBound.id.max lOut
      let lStep := ((lenPoly step0).max (lenPoly step1)).comp lIn
      let pS0 := (funcSizePoly step0).comp lIn
      let pS1 := (funcSizePoly step1).comp lIn
      let pBd := funcSizePoly bound
      let pPer := (((PolyBound.const 10).mul PolyBound.id).add (pS0.add (pS1.add pBd))).add
        (((PolyBound.const 10).mul lStep).add ((PolyBound.const 15).mul lOut))
      have hRestM : maxBitBound restWs ≤ M := maxBitBound_le fun i => le_maxBitBound ws i.succ
      have hW0Le : ws 0 ≤ M := le_maxBitBound ws 0
      have hWoutLe : Wout ≤ lOut.eval M :=
        Nat.max_le.mpr
          ⟨Nat.le_trans (funcOutWidth_le_lenPoly base restWs)
            (Nat.le_trans ((lenPoly base).eval_mono hRestM) (PolyBound.le_eval_max_left _ _ M)),
           Nat.le_trans (funcOutWidth_le_lenPoly bound ws) (PolyBound.le_eval_max_right _ _ M)⟩
      have hStepWsM : maxBitBound (consBounds (ws 0) (consBounds Wout restWs)) ≤ lIn.eval M := by
        simp only [maxBitBound_consBounds]
        have hIdL : M + 1 ≤ lIn.eval M := by
          rw [← PolyBound.eval_id M]; exact PolyBound.le_eval_max_left PolyBound.id lOut M
        exact Nat.max_le.mpr
          ⟨Nat.le_trans (Nat.le_trans hW0Le (Nat.le_succ M)) hIdL,
           Nat.max_le.mpr
             ⟨Nat.le_trans hWoutLe (PolyBound.le_eval_max_right PolyBound.id lOut M),
              Nat.le_trans (Nat.le_trans hRestM (Nat.le_succ M)) hIdL⟩⟩
      have hBdWsM : maxBitBound (consBounds (ws 0) restWs) ≤ M :=
        Nat.max_le.mpr ⟨hW0Le, hRestM⟩
      have hWs0Le : funcOutWidth step0 (consBounds (ws 0) (consBounds Wout restWs)) ≤ lStep.eval M :=
        Nat.le_trans (funcOutWidth_le_lenPoly step0 _)
          (Nat.le_trans ((lenPoly step0).eval_mono hStepWsM)
            (Nat.le_trans (PolyBound.le_eval_max_left (lenPoly step0) (lenPoly step1) (lIn.eval M))
              (PolyBound.le_eval_comp ((lenPoly step0).max (lenPoly step1)) lIn M)))
      have hWs1Le : funcOutWidth step1 (consBounds (ws 0) (consBounds Wout restWs)) ≤ lStep.eval M :=
        Nat.le_trans (funcOutWidth_le_lenPoly step1 _)
          (Nat.le_trans ((lenPoly step1).eval_mono hStepWsM)
            (Nat.le_trans (PolyBound.le_eval_max_right (lenPoly step0) (lenPoly step1) (lIn.eval M))
              (PolyBound.le_eval_comp ((lenPoly step0).max (lenPoly step1)) lIn M)))
      have hWsEq : consBounds (ws 0) restWs = ws := by
        funext i; cases i using Fin.cases <;> rfl
      have hWbdEq : funcOutWidth bound (consBounds (ws 0) restWs) = funcOutWidth bound ws := by
        rw [hWsEq]
      let restVals : Fin k → Nat := fun i => bvEvalWires c ρ (inWires i.succ)
      have hLRN := compileLRN_spec c ρ inWires hin
        (fun c' rw hrw => compileFuncCore base c' rw hrw)
        (fun c' iw hiw => compileFuncCore step0 c' iw hiw)
        (fun c' iw hiw => compileFuncCore step1 c' iw hiw)
        (fun c' iw hiw =>
          let rB := compileFuncCore bound c' iw hiw
          ⟨rB.circuit, fun j => rB.wires ⟨j.val, by rw [hWbdEq]; exact j.isLt⟩,
            rB.ext, fun j => rB.lt _⟩)
        ((funcSizePoly base).eval M) (pS0.eval M) (pS1.eval M) (pBd.eval M)
        (evalPV1Pure base restVals)
        (fun cur prev => evalPV1Pure step0 (consEnv cur (consEnv prev restVals)))
        (fun cur prev => evalPV1Pure step1 (consEnv cur (consEnv prev restVals)))
        (fun cur => evalPV1Pure bound (consEnv cur restVals))
        (by
          have hB := compileFunc_spec ρ base c (fun i => inWires i.succ) (fun i => hin i.succ)
          exact ⟨Nat.le_trans hB.1 (Nat.add_le_add_left ((funcSizePoly base).eval_mono hRestM) c.size), hB.2⟩)
        (fun c' curW prevW he hc hp => by
          dsimp only
          let hSz := c.size_le_of_extends (c.extends_of_logicExtends he)
          let hiw := consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz))
          have hs := compileFunc_spec ρ step0 c' (consWires curW (consWires prevW (fun i => inWires i.succ))) hiw
          have hsz := Nat.le_trans ((funcSizePoly step0).eval_mono hStepWsM)
            (PolyBound.le_eval_comp (funcSizePoly step0) lIn M)
          refine ⟨Nat.le_trans hs.1 (Nat.add_le_add_left hsz c'.size), ?_⟩
          change bvEvalWires (compileFunc c' step0 _ hiw).circuit ρ (compileFunc c' step0 _ hiw).wires = _
          rw [hs.2]; congr 1; funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i' =>
              cases i' using Fin.cases with
              | zero => rfl
              | succ i'' =>
                  exact bvEvalWires_of_extends (c.extends_of_logicExtends he) ρ
                    (inWires i''.succ) (hin i''.succ))
        (fun c' curW prevW he hc hp => by
          dsimp only
          let hSz := c.size_le_of_extends (c.extends_of_logicExtends he)
          let hiw := consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz))
          have hs := compileFunc_spec ρ step1 c' (consWires curW (consWires prevW (fun i => inWires i.succ))) hiw
          have hsz := Nat.le_trans ((funcSizePoly step1).eval_mono hStepWsM)
            (PolyBound.le_eval_comp (funcSizePoly step1) lIn M)
          refine ⟨Nat.le_trans hs.1 (Nat.add_le_add_left hsz c'.size), ?_⟩
          change bvEvalWires (compileFunc c' step1 _ hiw).circuit ρ (compileFunc c' step1 _ hiw).wires = _
          rw [hs.2]; congr 1; funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i' =>
              cases i' using Fin.cases with
              | zero => rfl
              | succ i'' =>
                  exact bvEvalWires_of_extends (c.extends_of_logicExtends he) ρ
                    (inWires i''.succ) (hin i''.succ))
        (fun c' curW he hc => by
          dsimp only
          let hSz := c.size_le_of_extends (c.extends_of_logicExtends he)
          let hiw := consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz)
          have hs := compileFunc_spec ρ bound c' (consWires curW (fun i => inWires i.succ)) hiw
          have hsz := (funcSizePoly bound).eval_mono hBdWsM
          refine ⟨Nat.le_trans hs.1 (Nat.add_le_add_left hsz c'.size), ?_⟩
          have hValCast :
              bvEvalWires (compileFuncCore bound c' (consWires curW (fun i => inWires i.succ)) hiw).circuit ρ
                (fun j : Fin (funcOutWidth bound ws) =>
                  (compileFuncCore bound c' (consWires curW (fun i => inWires i.succ)) hiw).wires
                    ⟨j.val, by rw [hWbdEq]; exact j.isLt⟩) =
              bvEvalWires (compileFunc c' bound (consWires curW (fun i => inWires i.succ)) hiw).circuit ρ
                (compileFunc c' bound (consWires curW (fun i => inWires i.succ)) hiw).wires := by
            have hCast : ∀ {W₁ W₂ : Nat} (hW : W₁ = W₂) (c0 : QCircuit) (w0 : Fin W₁ → Nat),
                bvEvalWires c0 ρ (fun j : Fin W₂ => w0 ⟨j.val, by rw [hW]; exact j.isLt⟩) =
                  bvEvalWires c0 ρ w0 := by
              intro _ _ hW _ _; subst hW; rfl
            exact hCast hWbdEq _ _
          rw [hValCast, hs.2]; congr 1; funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i' =>
              exact bvEvalWires_of_extends (c.extends_of_logicExtends he) ρ
                (inWires i'.succ) (hin i'.succ))
      have hMaxStep : Nat.max (funcOutWidth step0 (consBounds (ws 0) (consBounds Wout restWs)))
          (funcOutWidth step1 (consBounds (ws 0) (consBounds Wout restWs))) ≤ lStep.eval M :=
        Nat.max_le.mpr ⟨hWs0Le, hWs1Le⟩
      have hWbdLe : funcOutWidth bound ws ≤ lOut.eval M := Nat.le_trans (Nat.le_max_right _ _) hWoutLe
      have hMaxSB : Nat.max
          (Nat.max (funcOutWidth step0 (consBounds (ws 0) (consBounds Wout restWs)))
            (funcOutWidth step1 (consBounds (ws 0) (consBounds Wout restWs))))
          (funcOutWidth bound ws) ≤ lStep.eval M + lOut.eval M :=
        Nat.max_le.mpr ⟨Nat.le_trans hMaxStep (Nat.le_add_right _ _),
          Nat.le_trans hWbdLe (Nat.le_add_left _ _)⟩
      have hPerBound : 2 * ws 0 + pS0.eval M + pS1.eval M + pBd.eval M +
          4 * Nat.max (funcOutWidth step0 (consBounds (ws 0) (consBounds Wout restWs)))
            (funcOutWidth step1 (consBounds (ws 0) (consBounds Wout restWs))) +
          5 * Nat.max
            (Nat.max (funcOutWidth step0 (consBounds (ws 0) (consBounds Wout restWs)))
              (funcOutWidth step1 (consBounds (ws 0) (consBounds Wout restWs))))
            (funcOutWidth bound ws) +
          8 * Wout + 6 ≤ pPer.eval M := by
        have h10id : 2 * ws 0 + 6 ≤ ((PolyBound.const 10).mul PolyBound.id).eval M := by
          rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id]; omega
        have hS01B : pS0.eval M + pS1.eval M + pBd.eval M ≤ (pS0.add (pS1.add pBd)).eval M := by
          have := PolyBound.le_eval_add pS1 pBd M
          have := PolyBound.le_eval_add pS0 (pS1.add pBd) M
          omega
        have h10St : 9 * lStep.eval M ≤ ((PolyBound.const 10).mul lStep).eval M := by
          rw [PolyBound.eval_mul, PolyBound.eval_const]; omega
        have h15Out : 13 * lOut.eval M ≤ ((PolyBound.const 15).mul lOut).eval M := by
          rw [PolyBound.eval_mul, PolyBound.eval_const]; omega
        have hL := PolyBound.le_eval_add ((PolyBound.const 10).mul PolyBound.id)
          (pS0.add (pS1.add pBd)) M
        have hR := PolyBound.le_eval_add ((PolyBound.const 10).mul lStep)
          ((PolyBound.const 15).mul lOut) M
        have hAll := PolyBound.le_eval_add
          (((PolyBound.const 10).mul PolyBound.id).add (pS0.add (pS1.add pBd)))
          (((PolyBound.const 10).mul lStep).add ((PolyBound.const 15).mul lOut)) M
        dsimp only [pPer]
        omega
      have hMulLe : ws 0 * (2 * ws 0 + pS0.eval M + pS1.eval M + pBd.eval M +
          4 * Nat.max (funcOutWidth step0 (consBounds (ws 0) (consBounds Wout restWs)))
            (funcOutWidth step1 (consBounds (ws 0) (consBounds Wout restWs))) +
          5 * Nat.max
            (Nat.max (funcOutWidth step0 (consBounds (ws 0) (consBounds Wout restWs)))
              (funcOutWidth step1 (consBounds (ws 0) (consBounds Wout restWs))))
            (funcOutWidth bound ws) +
          8 * Wout + 6) ≤ (PolyBound.id.mul pPer).eval M := by
        rw [PolyBound.eval_mul, PolyBound.eval_id]
        exact Nat.mul_le_mul (Nat.le_trans hW0Le (Nat.le_succ M)) hPerBound
      have hB1 := PolyBound.le_eval_add (funcSizePoly base) (PolyBound.const 1) M
      have hB2 := PolyBound.le_eval_add ((funcSizePoly base).add (PolyBound.const 1))
        (PolyBound.id.mul pPer) M
      simp only [PolyBound.eval_const] at hB1
      have hB1' : (funcSizePoly base).eval M + 1 ≤
          ((funcSizePoly base).add (PolyBound.const 1)).eval M := by omega
      have hTot : (funcSizePoly base).eval M + 1 +
          ws 0 * (2 * ws 0 + pS0.eval M + pS1.eval M + pBd.eval M +
            4 * Nat.max (funcOutWidth step0 (consBounds (ws 0) (consBounds Wout restWs)))
              (funcOutWidth step1 (consBounds (ws 0) (consBounds Wout restWs))) +
            5 * Nat.max
              (Nat.max (funcOutWidth step0 (consBounds (ws 0) (consBounds Wout restWs)))
                (funcOutWidth step1 (consBounds (ws 0) (consBounds Wout restWs))))
              (funcOutWidth bound ws) +
            8 * Wout + 6) ≤ (funcSizePoly (.lrn base step0 step1 bound)).eval M :=
        Nat.le_trans (Nat.add_le_add hB1' hMulLe) hB2
      refine ⟨?_, hLRN.2⟩
      change (compileLRN c inWires hin _ _ _ _).circuit.size ≤ _
      have hS := hLRN.1
      have hAssoc : c.size + (funcSizePoly base).eval M + 1 +
          ws 0 * (2 * ws 0 + pS0.eval M + pS1.eval M + pBd.eval M +
            4 * Nat.max (funcOutWidth step0 (consBounds (ws 0) (consBounds Wout restWs)))
              (funcOutWidth step1 (consBounds (ws 0) (consBounds Wout restWs))) +
            5 * Nat.max
              (Nat.max (funcOutWidth step0 (consBounds (ws 0) (consBounds Wout restWs)))
                (funcOutWidth step1 (consBounds (ws 0) (consBounds Wout restWs))))
              (funcOutWidth bound ws) +
            8 * Wout + 6) =
          c.size + ((funcSizePoly base).eval M + 1 +
            ws 0 * (2 * ws 0 + pS0.eval M + pS1.eval M + pBd.eval M +
              4 * Nat.max (funcOutWidth step0 (consBounds (ws 0) (consBounds Wout restWs)))
                (funcOutWidth step1 (consBounds (ws 0) (consBounds Wout restWs))) +
              5 * Nat.max
                (Nat.max (funcOutWidth step0 (consBounds (ws 0) (consBounds Wout restWs)))
                  (funcOutWidth step1 (consBounds (ws 0) (consBounds Wout restWs))))
                (funcOutWidth bound ws) +
              8 * Wout + 6)) := by
        omega
      exact Nat.le_trans hS (hAssoc ▸ Nat.add_le_add_left hTot c.size)
  | _, .oracleF hb, _, _, _, _ => nomatch hb
  | _, .oracleG hb, _, _, _, _ => nomatch hb

/-- Pure-logic builders commute with `QCircuit.mapLeaves f` identically on `gatesRev` and `wire`. -/
private theorem addLogicGate_mapLeaves (f : QForm → QForm) (c : QCircuit) (op : GateOp)
    (hwf : op.wf c.size = true) (hlog : onlyLogicGates [op] = true) :
    (addLogicGate (c.mapLeaves f) op (by simpa only [QCircuit.size_mapLeaves] using hwf) hlog).circuit =
      (addLogicGate c op hwf hlog).circuit.mapLeaves f ∧
    (addLogicGate (c.mapLeaves f) op (by simpa only [QCircuit.size_mapLeaves] using hwf) hlog).wire =
      (addLogicGate c op hwf hlog).wire :=
  ⟨c.addGate_mapLeaves_logic f op hwf hlog, QCircuit.size_mapLeaves f c⟩

private theorem addConstFalse_mapLeaves (f : QForm → QForm) {c₁ c₂ : QCircuit}
    (hc : c₁ = c₂.mapLeaves f) :
    (addConstFalse c₁).circuit = (addConstFalse c₂).circuit.mapLeaves f ∧
    (addConstFalse c₁).wire = (addConstFalse c₂).wire := by
  subst hc; exact addLogicGate_mapLeaves f c₂ .constFalse rfl rfl

private theorem addConstTrue_mapLeaves (f : QForm → QForm) {c₁ c₂ : QCircuit}
    (hc : c₁ = c₂.mapLeaves f) :
    (addConstTrue c₁).circuit = (addConstTrue c₂).circuit.mapLeaves f ∧
    (addConstTrue c₁).wire = (addConstTrue c₂).wire := by
  subst hc; exact addLogicGate_mapLeaves f c₂ .constTrue rfl rfl

private theorem lt_ext {c c' : QCircuit} {w : Nat} (hw : w < c.size) (he : c.LogicExtends c') :
    w < c'.size :=
  Nat.lt_of_lt_of_le hw (c.size_le_of_extends (c.extends_of_logicExtends he))

private theorem addCopy_mapLeaves (f : QForm → QForm) {c₁ c₂ : QCircuit} (hc : c₁ = c₂.mapLeaves f)
    {a₁ a₂ : Nat} (ha : a₁ = a₂) {h1 : a₁ < c₁.size} {h2 : a₂ < c₂.size} :
    (addCopy c₁ a₁ h1).circuit = (addCopy c₂ a₂ h2).circuit.mapLeaves f ∧
    (addCopy c₁ a₁ h1).wire = (addCopy c₂ a₂ h2).wire := by
  subst hc; subst ha; exact addLogicGate_mapLeaves f c₂ (.copy a₁) (decide_eq_true h2) rfl

private theorem addNeg_mapLeaves (f : QForm → QForm) {c₁ c₂ : QCircuit} (hc : c₁ = c₂.mapLeaves f)
    {a₁ a₂ : Nat} (ha : a₁ = a₂) {h1 : a₁ < c₁.size} {h2 : a₂ < c₂.size} :
    (addNeg c₁ a₁ h1).circuit = (addNeg c₂ a₂ h2).circuit.mapLeaves f ∧
    (addNeg c₁ a₁ h1).wire = (addNeg c₂ a₂ h2).wire := by
  subst hc; subst ha; exact addLogicGate_mapLeaves f c₂ (.neg a₁) (decide_eq_true h2) rfl

private theorem addAnd_mapLeaves (f : QForm → QForm) {c₁ c₂ : QCircuit} (hc : c₁ = c₂.mapLeaves f)
    {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {h1a : a₁ < c₁.size} {h1b : b₁ < c₁.size} {h2a : a₂ < c₂.size} {h2b : b₂ < c₂.size} :
    (addAnd c₁ a₁ b₁ h1a h1b).circuit = (addAnd c₂ a₂ b₂ h2a h2b).circuit.mapLeaves f ∧
    (addAnd c₁ a₁ b₁ h1a h1b).wire = (addAnd c₂ a₂ b₂ h2a h2b).wire := by
  subst hc; subst ha; subst hb
  exact addLogicGate_mapLeaves f c₂ (.and a₁ b₁)
    (Bool.and_eq_true_iff.mpr ⟨decide_eq_true h2a, decide_eq_true h2b⟩) rfl

private theorem addOr_mapLeaves (f : QForm → QForm) {c₁ c₂ : QCircuit} (hc : c₁ = c₂.mapLeaves f)
    {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {h1a : a₁ < c₁.size} {h1b : b₁ < c₁.size} {h2a : a₂ < c₂.size} {h2b : b₂ < c₂.size} :
    (addOr c₁ a₁ b₁ h1a h1b).circuit = (addOr c₂ a₂ b₂ h2a h2b).circuit.mapLeaves f ∧
    (addOr c₁ a₁ b₁ h1a h1b).wire = (addOr c₂ a₂ b₂ h2a h2b).wire := by
  subst hc; subst ha; subst hb
  exact addLogicGate_mapLeaves f c₂ (.or a₁ b₁)
    (Bool.and_eq_true_iff.mpr ⟨decide_eq_true h2a, decide_eq_true h2b⟩) rfl

private theorem addIff_mapLeaves (f : QForm → QForm) {c₁ c₂ : QCircuit} (hc : c₁ = c₂.mapLeaves f)
    {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {h1a : a₁ < c₁.size} {h1b : b₁ < c₁.size} {h2a : a₂ < c₂.size} {h2b : b₂ < c₂.size} :
    (addIff c₁ a₁ b₁ h1a h1b).circuit = (addIff c₂ a₂ b₂ h2a h2b).circuit.mapLeaves f ∧
    (addIff c₁ a₁ b₁ h1a h1b).wire = (addIff c₂ a₂ b₂ h2a h2b).wire := by
  dsimp only [addIff]
  let r1a := addNeg c₁ a₁ h1a
  let r1b := addNeg c₂ a₂ h2a
  have h1 : r1a.circuit = r1b.circuit.mapLeaves f ∧ r1a.wire = r1b.wire :=
    addNeg_mapLeaves f hc ha
  let r2a := addNeg r1a.circuit b₁ (lt_ext h1b r1a.ext)
  let r2b := addNeg r1b.circuit b₂ (lt_ext h2b r1b.ext)
  have h2 : r2a.circuit = r2b.circuit.mapLeaves f ∧ r2a.wire = r2b.wire :=
    addNeg_mapLeaves f h1.1 hb
  let r3a := addAnd r2a.circuit a₁ b₁
    (lt_ext (lt_ext h1a r1a.ext) r2a.ext) (lt_ext (lt_ext h1b r1a.ext) r2a.ext)
  let r3b := addAnd r2b.circuit a₂ b₂
    (lt_ext (lt_ext h2a r1b.ext) r2b.ext) (lt_ext (lt_ext h2b r1b.ext) r2b.ext)
  have h3 : r3a.circuit = r3b.circuit.mapLeaves f ∧ r3a.wire = r3b.wire :=
    addAnd_mapLeaves f h2.1 ha hb
  let r4a := addAnd r3a.circuit r1a.wire r2a.wire
    (lt_ext (lt_ext r1a.lt r2a.ext) r3a.ext) (lt_ext r2a.lt r3a.ext)
  let r4b := addAnd r3b.circuit r1b.wire r2b.wire
    (lt_ext (lt_ext r1b.lt r2b.ext) r3b.ext) (lt_ext r2b.lt r3b.ext)
  have h4 : r4a.circuit = r4b.circuit.mapLeaves f ∧ r4a.wire = r4b.wire :=
    addAnd_mapLeaves f h3.1 h1.2 h2.2
  exact addOr_mapLeaves f h4.1 h3.2 h4.2

private theorem addIte_mapLeaves (f : QForm → QForm) {c₁ c₂ : QCircuit} (hc : c₁ = c₂.mapLeaves f)
    {k₁ k₂ t₁ t₂ e₁ e₂ : Nat} (hk : k₁ = k₂) (ht : t₁ = t₂) (he : e₁ = e₂)
    {h1k : k₁ < c₁.size} {h1t : t₁ < c₁.size} {h1e : e₁ < c₁.size}
    {h2k : k₂ < c₂.size} {h2t : t₂ < c₂.size} {h2e : e₂ < c₂.size} :
    (addIte c₁ k₁ t₁ e₁ h1k h1t h1e).circuit = (addIte c₂ k₂ t₂ e₂ h2k h2t h2e).circuit.mapLeaves f ∧
    (addIte c₁ k₁ t₁ e₁ h1k h1t h1e).wire = (addIte c₂ k₂ t₂ e₂ h2k h2t h2e).wire := by
  dsimp only [addIte]
  let r1a := addNeg c₁ k₁ h1k
  let r1b := addNeg c₂ k₂ h2k
  have h1 : r1a.circuit = r1b.circuit.mapLeaves f ∧ r1a.wire = r1b.wire :=
    addNeg_mapLeaves f hc hk
  let r2a := addAnd r1a.circuit k₁ t₁ (lt_ext h1k r1a.ext) (lt_ext h1t r1a.ext)
  let r2b := addAnd r1b.circuit k₂ t₂ (lt_ext h2k r1b.ext) (lt_ext h2t r1b.ext)
  have h2 : r2a.circuit = r2b.circuit.mapLeaves f ∧ r2a.wire = r2b.wire :=
    addAnd_mapLeaves f h1.1 hk ht
  let r3a := addAnd r2a.circuit r1a.wire e₁ (lt_ext r1a.lt r2a.ext) (lt_ext (lt_ext h1e r1a.ext) r2a.ext)
  let r3b := addAnd r2b.circuit r1b.wire e₂ (lt_ext r1b.lt r2b.ext) (lt_ext (lt_ext h2e r1b.ext) r2b.ext)
  have h3 : r3a.circuit = r3b.circuit.mapLeaves f ∧ r3a.wire = r3b.wire :=
    addAnd_mapLeaves f h2.1 h1.2 he
  exact addOr_mapLeaves f h3.1 h2.2 h3.2

private theorem addIsZero_mapLeaves (f : QForm → QForm) :
    ∀ {W : Nat} {c₁ c₂ : QCircuit} (_hc : c₁ = c₂.mapLeaves f)
      {ws₁ ws₂ : Fin W → Nat} (_hws : ws₁ = ws₂)
      {h1 : ∀ j, ws₁ j < c₁.size} {h2 : ∀ j, ws₂ j < c₂.size},
      (addIsZero c₁ ws₁ h1).circuit = (addIsZero c₂ ws₂ h2).circuit.mapLeaves f ∧
      (addIsZero c₁ ws₁ h1).wire = (addIsZero c₂ ws₂ h2).wire
  | 0, _, _, hc, _, _, _, _, _ => addConstTrue_mapLeaves f hc
  | _ + 1, c₁, c₂, hc, ws₁, _, hws, h1, h2 => by
      subst hws
      dsimp only [addIsZero]
      let r1 := addIsZero c₁ (fun j => ws₁ j.succ) (fun j => h1 j.succ)
      let r2 := addIsZero c₂ (fun j => ws₁ j.succ) (fun j => h2 j.succ)
      have hR : r1.circuit = r2.circuit.mapLeaves f ∧ r1.wire = r2.wire :=
        addIsZero_mapLeaves f hc rfl
      let rN1 := addNeg r1.circuit (ws₁ 0) (lt_ext (h1 0) r1.ext)
      let rN2 := addNeg r2.circuit (ws₁ 0) (lt_ext (h2 0) r2.ext)
      have hN : rN1.circuit = rN2.circuit.mapLeaves f ∧ rN1.wire = rN2.wire :=
        addNeg_mapLeaves f hR.1 rfl
      exact addAnd_mapLeaves f hN.1 hN.2 hR.2

private theorem addBvEqAux_step_mapLeaves (f : QForm → QForm) {c₁ c₂ : QCircuit}
    (hc : c₁ = c₂.mapLeaves f) {p₁ p₂ uk₁ uk₂ vk₁ vk₂ : Nat}
    (hp : p₁ = p₂) (huk : uk₁ = uk₂) (hvk : vk₁ = vk₂)
    {hu1 : uk₁ < c₁.size} {hv1 : vk₁ < c₁.size}
    {hu2 : uk₂ < c₂.size} {hv2 : vk₂ < c₂.size}
    {hA1 : (addIff c₁ uk₁ vk₁ hu1 hv1).wire < (addIff c₁ uk₁ vk₁ hu1 hv1).circuit.size}
    {hP1 : p₁ < (addIff c₁ uk₁ vk₁ hu1 hv1).circuit.size}
    {hA2 : (addIff c₂ uk₂ vk₂ hu2 hv2).wire < (addIff c₂ uk₂ vk₂ hu2 hv2).circuit.size}
    {hP2 : p₂ < (addIff c₂ uk₂ vk₂ hu2 hv2).circuit.size} :
    (addAnd (addIff c₁ uk₁ vk₁ hu1 hv1).circuit (addIff c₁ uk₁ vk₁ hu1 hv1).wire p₁ hA1 hP1).circuit =
      (addAnd (addIff c₂ uk₂ vk₂ hu2 hv2).circuit (addIff c₂ uk₂ vk₂ hu2 hv2).wire p₂ hA2 hP2).circuit.mapLeaves f ∧
    (addAnd (addIff c₁ uk₁ vk₁ hu1 hv1).circuit (addIff c₁ uk₁ vk₁ hu1 hv1).wire p₁ hA1 hP1).wire =
      (addAnd (addIff c₂ uk₂ vk₂ hu2 hv2).circuit (addIff c₂ uk₂ vk₂ hu2 hv2).wire p₂ hA2 hP2).wire := by
  have hE := addIff_mapLeaves f hc huk hvk (h1a := hu1) (h1b := hv1) (h2a := hu2) (h2b := hv2)
  exact addAnd_mapLeaves f hE.1 hE.2 hp

private theorem addBvEqAux_mapLeaves (f : QForm → QForm) {W₁ W₂ : Nat}
    {u₁ u₂ : Fin W₁ → Nat} {v₁ v₂ : Fin W₂ → Nat} (hu : u₁ = u₂) (hv : v₁ = v₂) :
    ∀ (n : Nat) {c₁ c₂ : QCircuit} (_hc : c₁ = c₂.mapLeaves f) {z₁ z₂ : Nat} (_hz : z₁ = z₂)
      {hu1 : ∀ j, u₁ j < c₁.size} {hv1 : ∀ j, v₁ j < c₁.size} {hz1 : z₁ < c₁.size}
      {hu2 : ∀ j, u₂ j < c₂.size} {hv2 : ∀ j, v₂ j < c₂.size} {hz2 : z₂ < c₂.size},
      (addBvEqAux c₁ u₁ v₁ z₁ hu1 hv1 hz1 n).circuit =
        (addBvEqAux c₂ u₂ v₂ z₂ hu2 hv2 hz2 n).circuit.mapLeaves f ∧
      (addBvEqAux c₁ u₁ v₁ z₁ hu1 hv1 hz1 n).wire =
        (addBvEqAux c₂ u₂ v₂ z₂ hu2 hv2 hz2 n).wire := by
  subst hu; subst hv
  intro n
  induction n with
  | zero =>
      intro c₁ c₂ hc _ _ _ _ _ _ _ _ _
      exact addConstTrue_mapLeaves f hc
  | succ k ih =>
      intro c₁ c₂ hc z₁ z₂ hz hu1 hv1 hz1 hu2 hv2 hz2
      subst hz
      dsimp only [addBvEqAux]
      have hP := ih hc rfl (hu1 := hu1) (hv1 := hv1) (hz1 := hz1)
        (hu2 := hu2) (hv2 := hv2) (hz2 := hz2)
      exact addBvEqAux_step_mapLeaves f hP.1 hP.2 rfl rfl

private theorem addBvEqFlex_mapLeaves (f : QForm → QForm) {W₁ W₂ : Nat}
    {c₁ c₂ : QCircuit} (hc : c₁ = c₂.mapLeaves f)
    {u₁ u₂ : Fin W₁ → Nat} {v₁ v₂ : Fin W₂ → Nat} (hu : u₁ = u₂) (hv : v₁ = v₂)
    {hu1 : ∀ j, u₁ j < c₁.size} {hv1 : ∀ j, v₁ j < c₁.size}
    {hu2 : ∀ j, u₂ j < c₂.size} {hv2 : ∀ j, v₂ j < c₂.size} :
    (addBvEqFlex c₁ u₁ v₁ hu1 hv1).circuit = (addBvEqFlex c₂ u₂ v₂ hu2 hv2).circuit.mapLeaves f ∧
    (addBvEqFlex c₁ u₁ v₁ hu1 hv1).wire = (addBvEqFlex c₂ u₂ v₂ hu2 hv2).wire := by
  dsimp only [addBvEqFlex]
  have hZ := addConstFalse_mapLeaves f hc
  exact addBvEqAux_mapLeaves f hu hv (Nat.max W₁ W₂) hZ.1 hZ.2

private theorem addBvLeAux_step_mapLeaves (f : QForm → QForm) {c₁ c₂ : QCircuit}
    (hc : c₁ = c₂.mapLeaves f) {p₁ p₂ uk₁ uk₂ vk₁ vk₂ : Nat}
    (hp : p₁ = p₂) (huk : uk₁ = uk₂) (hvk : vk₁ = vk₂)
    {hu1 : uk₁ < c₁.size} {hu2 : uk₂ < c₂.size}
    {hLt1a hLt1b hLt2a hLt2b hImp1a hImp1b hImp2a hImp2b hEq1a hEq1b hEq2a hEq2b hR1a hR1b hR2a hR2b} :
    let rNu1 := addNeg c₁ uk₁ hu1
    let rNu2 := addNeg c₂ uk₂ hu2
    let rLt1 := addAnd rNu1.circuit rNu1.wire vk₁ hLt1a hLt1b
    let rLt2 := addAnd rNu2.circuit rNu2.wire vk₂ hLt2a hLt2b
    let rImp1 := addOr rLt1.circuit rNu1.wire vk₁ hImp1a hImp1b
    let rImp2 := addOr rLt2.circuit rNu2.wire vk₂ hImp2a hImp2b
    let rEqLe1 := addAnd rImp1.circuit rImp1.wire p₁ hEq1a hEq1b
    let rEqLe2 := addAnd rImp2.circuit rImp2.wire p₂ hEq2a hEq2b
    (addOr rEqLe1.circuit rLt1.wire rEqLe1.wire hR1a hR1b).circuit =
      (addOr rEqLe2.circuit rLt2.wire rEqLe2.wire hR2a hR2b).circuit.mapLeaves f ∧
    (addOr rEqLe1.circuit rLt1.wire rEqLe1.wire hR1a hR1b).wire =
      (addOr rEqLe2.circuit rLt2.wire rEqLe2.wire hR2a hR2b).wire := by
  have h1 := addNeg_mapLeaves f hc huk (h1 := hu1) (h2 := hu2)
  have h2 := addAnd_mapLeaves f h1.1 h1.2 hvk (h1a := hLt1a) (h1b := hLt1b) (h2a := hLt2a) (h2b := hLt2b)
  have h3 := addOr_mapLeaves f h2.1 h1.2 hvk (h1a := hImp1a) (h1b := hImp1b) (h2a := hImp2a) (h2b := hImp2b)
  have h4 := addAnd_mapLeaves f h3.1 h3.2 hp (h1a := hEq1a) (h1b := hEq1b) (h2a := hEq2a) (h2b := hEq2b)
  exact addOr_mapLeaves f h4.1 h2.2 h4.2

private theorem addBvLeAux_mapLeaves (f : QForm → QForm) {W₁ W₂ : Nat}
    {u₁ u₂ : Fin W₁ → Nat} {v₁ v₂ : Fin W₂ → Nat} (hu : u₁ = u₂) (hv : v₁ = v₂) :
    ∀ (n : Nat) {c₁ c₂ : QCircuit} (_hc : c₁ = c₂.mapLeaves f) {z₁ z₂ : Nat} (_hz : z₁ = z₂)
      {hu1 : ∀ j, u₁ j < c₁.size} {hv1 : ∀ j, v₁ j < c₁.size} {hz1 : z₁ < c₁.size}
      {hu2 : ∀ j, u₂ j < c₂.size} {hv2 : ∀ j, v₂ j < c₂.size} {hz2 : z₂ < c₂.size},
      (addBvLeAux c₁ u₁ v₁ z₁ hu1 hv1 hz1 n).circuit =
        (addBvLeAux c₂ u₂ v₂ z₂ hu2 hv2 hz2 n).circuit.mapLeaves f ∧
      (addBvLeAux c₁ u₁ v₁ z₁ hu1 hv1 hz1 n).wire =
        (addBvLeAux c₂ u₂ v₂ z₂ hu2 hv2 hz2 n).wire := by
  subst hu; subst hv
  intro n
  induction n with
  | zero =>
      intro c₁ c₂ hc _ _ _ _ _ _ _ _ _
      exact addConstTrue_mapLeaves f hc
  | succ k ih =>
      intro c₁ c₂ hc z₁ z₂ hz hu1 hv1 hz1 hu2 hv2 hz2
      subst hz
      dsimp only [addBvLeAux]
      have hP := ih hc rfl (hu1 := hu1) (hv1 := hv1) (hz1 := hz1)
        (hu2 := hu2) (hv2 := hv2) (hz2 := hz2)
      exact addBvLeAux_step_mapLeaves f hP.1 hP.2 rfl rfl

private theorem addBvLeFlex_mapLeaves (f : QForm → QForm) {W₁ W₂ : Nat}
    {c₁ c₂ : QCircuit} (hc : c₁ = c₂.mapLeaves f)
    {u₁ u₂ : Fin W₁ → Nat} {v₁ v₂ : Fin W₂ → Nat} (hu : u₁ = u₂) (hv : v₁ = v₂)
    {hu1 : ∀ j, u₁ j < c₁.size} {hv1 : ∀ j, v₁ j < c₁.size}
    {hu2 : ∀ j, u₂ j < c₂.size} {hv2 : ∀ j, v₂ j < c₂.size} :
    (addBvLeFlex c₁ u₁ v₁ hu1 hv1).circuit = (addBvLeFlex c₂ u₂ v₂ hu2 hv2).circuit.mapLeaves f ∧
    (addBvLeFlex c₁ u₁ v₁ hu1 hv1).wire = (addBvLeFlex c₂ u₂ v₂ hu2 hv2).wire := by
  dsimp only [addBvLeFlex]
  have hZ := addConstFalse_mapLeaves f hc
  exact addBvLeAux_mapLeaves f hu hv (Nat.max W₁ W₂) hZ.1 hZ.2

private theorem addBvIteAux_mapLeaves (f : QForm → QForm) {W₁ W₂ : Nat}
    {k₁ k₂ : Nat} (hk : k₁ = k₂)
    {t₁ t₂ : Fin W₁ → Nat} {e₁ e₂ : Fin W₂ → Nat} (ht : t₁ = t₂) (he : e₁ = e₂) :
    ∀ (W : Nat) {c₁ c₂ : QCircuit} (_hc : c₁ = c₂.mapLeaves f) {z₁ z₂ : Nat} (_hz : z₁ = z₂)
      {hk1 : k₁ < c₁.size} {ht1 : ∀ j, t₁ j < c₁.size} {he1 : ∀ j, e₁ j < c₁.size} {hz1 : z₁ < c₁.size}
      {hk2 : k₂ < c₂.size} {ht2 : ∀ j, t₂ j < c₂.size} {he2 : ∀ j, e₂ j < c₂.size} {hz2 : z₂ < c₂.size},
      (addBvIteAux c₁ k₁ t₁ e₁ z₁ hk1 ht1 he1 hz1 W).circuit =
        (addBvIteAux c₂ k₂ t₂ e₂ z₂ hk2 ht2 he2 hz2 W).circuit.mapLeaves f ∧
      (addBvIteAux c₁ k₁ t₁ e₁ z₁ hk1 ht1 he1 hz1 W).wires =
        (addBvIteAux c₂ k₂ t₂ e₂ z₂ hk2 ht2 he2 hz2 W).wires := by
  subst hk; subst ht; subst he
  intro W
  induction W with
  | zero =>
      intro c₁ c₂ hc _ _ _ _ _ _ _ _ _ _ _
      exact ⟨hc, rfl⟩
  | succ n ih =>
      intro c₁ c₂ hc z₁ z₂ hz hk1 ht1 he1 hz1 hk2 ht2 he2 hz2
      subst hz
      dsimp only [addBvIteAux]
      have hP := ih hc rfl (hk1 := hk1) (ht1 := ht1) (he1 := he1) (hz1 := hz1)
        (hk2 := hk2) (ht2 := ht2) (he2 := he2) (hz2 := hz2)
      refine ⟨(addIte_mapLeaves f hP.1 rfl rfl rfl).1, funext fun j => ?_⟩
      if hj : j.val < n then
        simp only [hj, ↓reduceDIte]
        exact congrFun hP.2 ⟨j.val, hj⟩
      else
        simp only [hj, ↓reduceDIte]
        exact (addIte_mapLeaves f hP.1 rfl rfl rfl).2

private theorem addBvIte_mapLeaves (f : QForm → QForm) (W : Nat) {W₁ W₂ : Nat}
    {c₁ c₂ : QCircuit} (hc : c₁ = c₂.mapLeaves f) {k₁ k₂ : Nat} (hk : k₁ = k₂)
    {t₁ t₂ : Fin W₁ → Nat} {e₁ e₂ : Fin W₂ → Nat} (ht : t₁ = t₂) (he : e₁ = e₂)
    {hk1 : k₁ < c₁.size} {ht1 : ∀ j, t₁ j < c₁.size} {he1 : ∀ j, e₁ j < c₁.size}
    {hk2 : k₂ < c₂.size} {ht2 : ∀ j, t₂ j < c₂.size} {he2 : ∀ j, e₂ j < c₂.size} :
    (addBvIte c₁ W k₁ t₁ e₁ hk1 ht1 he1).circuit =
      (addBvIte c₂ W k₂ t₂ e₂ hk2 ht2 he2).circuit.mapLeaves f ∧
    (addBvIte c₁ W k₁ t₁ e₁ hk1 ht1 he1).wires =
      (addBvIte c₂ W k₂ t₂ e₂ hk2 ht2 he2).wires := by
  dsimp only [addBvIte]
  have hZ := addConstFalse_mapLeaves f hc
  exact addBvIteAux_mapLeaves f hk ht he W hZ.1 hZ.2

private theorem addBvMin_mapLeaves (f : QForm → QForm) (W : Nat) {W₁ W₂ : Nat}
    {c₁ c₂ : QCircuit} (hc : c₁ = c₂.mapLeaves f)
    {u₁ u₂ : Fin W₁ → Nat} {v₁ v₂ : Fin W₂ → Nat} (hu : u₁ = u₂) (hv : v₁ = v₂)
    {hu1 : ∀ j, u₁ j < c₁.size} {hv1 : ∀ j, v₁ j < c₁.size}
    {hu2 : ∀ j, u₂ j < c₂.size} {hv2 : ∀ j, v₂ j < c₂.size} :
    (addBvMin c₁ W u₁ v₁ hu1 hv1).circuit = (addBvMin c₂ W u₂ v₂ hu2 hv2).circuit.mapLeaves f ∧
    (addBvMin c₁ W u₁ v₁ hu1 hv1).wires = (addBvMin c₂ W u₂ v₂ hu2 hv2).wires := by
  dsimp only [addBvMin]
  have hL := addBvLeFlex_mapLeaves f hc hu hv (hu1 := hu1) (hv1 := hv1) (hu2 := hu2) (hv2 := hv2)
  exact addBvIte_mapLeaves f W hL.1 hL.2 hu hv

private theorem addSuffixOr_mapLeaves (f : QForm → QForm) :
    ∀ {W : Nat} {c₁ c₂ : QCircuit} (_hc : c₁ = c₂.mapLeaves f)
      {ws₁ ws₂ : Fin W → Nat} (_hws : ws₁ = ws₂)
      {h1 : ∀ j, ws₁ j < c₁.size} {h2 : ∀ j, ws₂ j < c₂.size},
      (addSuffixOr c₁ ws₁ h1).circuit = (addSuffixOr c₂ ws₂ h2).circuit.mapLeaves f ∧
      (addSuffixOr c₁ ws₁ h1).wires = (addSuffixOr c₂ ws₂ h2).wires
  | 0, _, _, hc, _, _, _, _, _ => ⟨hc, rfl⟩
  | 1, _, _, hc, _, _, hws, _, _ => ⟨hc, hws⟩
  | _ + 2, c₁, c₂, hc, ws₁, _, hws, h1, h2 => by
      subst hws
      dsimp only [addSuffixOr]
      let r1 := addSuffixOr c₁ (fun j => ws₁ j.succ) (fun j => h1 j.succ)
      let r2 := addSuffixOr c₂ (fun j => ws₁ j.succ) (fun j => h2 j.succ)
      have hHi : r1.circuit = r2.circuit.mapLeaves f ∧ r1.wires = r2.wires :=
        addSuffixOr_mapLeaves f hc rfl
      let r01 := addOr r1.circuit (ws₁ 0) (r1.wires 0) (lt_ext (h1 0) r1.ext) (r1.lt 0)
      let r02 := addOr r2.circuit (ws₁ 0) (r2.wires 0) (lt_ext (h2 0) r2.ext) (r2.lt 0)
      have h0 : r01.circuit = r02.circuit.mapLeaves f ∧ r01.wire = r02.wire :=
        addOr_mapLeaves f hHi.1 rfl (congrFun hHi.2 0)
      exact ⟨h0.1, by rw [h0.2, hHi.2]⟩

private theorem addIsBitLenAux_mapLeaves (f : QForm → QForm) {W : Nat}
    {s₁ s₂ : Fin W → Nat} (hs : s₁ = s₂) :
    ∀ (m : Nat) (hm : m ≤ W + 1) {c₁ c₂ : QCircuit} (_hc : c₁ = c₂.mapLeaves f)
      {h1 : ∀ j, s₁ j < c₁.size} {h2 : ∀ j, s₂ j < c₂.size},
      (addIsBitLenAux c₁ s₁ h1 m hm).circuit = (addIsBitLenAux c₂ s₂ h2 m hm).circuit.mapLeaves f ∧
      (addIsBitLenAux c₁ s₁ h1 m hm).wires = (addIsBitLenAux c₂ s₂ h2 m hm).wires := by
  subst hs
  intro m
  induction m with
  | zero =>
      intro _ _ _ hc _ _
      exact ⟨hc, rfl⟩
  | succ k ih =>
      intro hk c₁ c₂ hc h1 h2
      dsimp only [addIsBitLenAux]
      let r1 := addIsBitLenAux c₁ s₁ h1 k (by omega)
      let r2 := addIsBitLenAux c₂ s₁ h2 k (by omega)
      have hP : r1.circuit = r2.circuit.mapLeaves f ∧ r1.wires = r2.wires :=
        ih (by omega) hc
      if h0 : k = 0 then
        subst h0
        simp only [↓reduceDIte]
        if hW : 0 < W then
          simp only [hW, ↓reduceDIte]
          let rB1 := addNeg r1.circuit (s₁ ⟨0, hW⟩) (lt_ext (h1 ⟨0, hW⟩) r1.ext)
          let rB2 := addNeg r2.circuit (s₁ ⟨0, hW⟩) (lt_ext (h2 ⟨0, hW⟩) r2.ext)
          have hB : rB1.circuit = rB2.circuit.mapLeaves f ∧ rB1.wire = rB2.wire :=
            addNeg_mapLeaves f hP.1 rfl
          refine ⟨hB.1, funext fun j => ?_⟩
          simp only [Nat.not_lt_zero, ↓reduceDIte]
          exact hB.2
        else
          simp only [hW, ↓reduceDIte]
          have hB := addConstTrue_mapLeaves f hP.1
          refine ⟨hB.1, funext fun j => ?_⟩
          simp only [Nat.not_lt_zero, ↓reduceDIte]
          exact hB.2
      else if hltW : k < W then
        simp only [h0, hltW, ↓reduceDIte]
        let rN1 := addNeg r1.circuit (s₁ ⟨k, hltW⟩) (lt_ext (h1 ⟨k, hltW⟩) r1.ext)
        let rN2 := addNeg r2.circuit (s₁ ⟨k, hltW⟩) (lt_ext (h2 ⟨k, hltW⟩) r2.ext)
        have hN : rN1.circuit = rN2.circuit.mapLeaves f ∧ rN1.wire = rN2.wire :=
          addNeg_mapLeaves f hP.1 rfl
        let rA1 := addAnd rN1.circuit (s₁ ⟨k - 1, by omega⟩) rN1.wire
          (lt_ext (lt_ext (h1 ⟨k - 1, by omega⟩) r1.ext) rN1.ext) rN1.lt
        let rA2 := addAnd rN2.circuit (s₁ ⟨k - 1, by omega⟩) rN2.wire
          (lt_ext (lt_ext (h2 ⟨k - 1, by omega⟩) r2.ext) rN2.ext) rN2.lt
        have hB : rA1.circuit = rA2.circuit.mapLeaves f ∧ rA1.wire = rA2.wire :=
          addAnd_mapLeaves f hN.1 rfl hN.2
        refine ⟨hB.1, funext fun j => ?_⟩
        if hj : j.val < k then
          simp only [hj, ↓reduceDIte]
          exact congrFun hP.2 ⟨j.val, hj⟩
        else
          simp only [hj, ↓reduceDIte]
          exact hB.2
      else
        simp only [h0, hltW, ↓reduceDIte]
        let rB1 := addCopy r1.circuit (s₁ ⟨k - 1, by omega⟩) (lt_ext (h1 ⟨k - 1, by omega⟩) r1.ext)
        let rB2 := addCopy r2.circuit (s₁ ⟨k - 1, by omega⟩) (lt_ext (h2 ⟨k - 1, by omega⟩) r2.ext)
        have hB : rB1.circuit = rB2.circuit.mapLeaves f ∧ rB1.wire = rB2.wire :=
          addCopy_mapLeaves f hP.1 rfl
        refine ⟨hB.1, funext fun j => ?_⟩
        if hj : j.val < k then
          simp only [hj, ↓reduceDIte]
          exact congrFun hP.2 ⟨j.val, hj⟩
        else
          simp only [hj, ↓reduceDIte]
          exact hB.2

private theorem addIsBitLenVec_mapLeaves (f : QForm → QForm) {W : Nat}
    {c₁ c₂ : QCircuit} (hc : c₁ = c₂.mapLeaves f)
    {ws₁ ws₂ : Fin W → Nat} (hws : ws₁ = ws₂)
    {h1 : ∀ j, ws₁ j < c₁.size} {h2 : ∀ j, ws₂ j < c₂.size} :
    (addIsBitLenVec c₁ ws₁ h1).circuit = (addIsBitLenVec c₂ ws₂ h2).circuit.mapLeaves f ∧
    (addIsBitLenVec c₁ ws₁ h1).wires = (addIsBitLenVec c₂ ws₂ h2).wires := by
  dsimp only [addIsBitLenVec]
  have hS := addSuffixOr_mapLeaves f hc hws (h1 := h1) (h2 := h2)
  exact addIsBitLenAux_mapLeaves f hS.2 (W + 1) (Nat.le_refl _) hS.1

private theorem addSmashBitInner_mapLeaves (f : QForm → QForm) {W₁ W₂ : Nat}
    {u₁ u₂ : Fin (W₁ + 1) → Nat} {v₁ v₂ : Fin (W₂ + 1) → Nat} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (r a : Nat) (ha : a ≤ W₁) :
    ∀ (m : Nat) (hm : m ≤ W₂ + 1) {c₁ c₂ : QCircuit} (_hc : c₁ = c₂.mapLeaves f)
      {hu1 : ∀ i, u₁ i < c₁.size} {hv1 : ∀ j, v₁ j < c₁.size}
      {hu2 : ∀ i, u₂ i < c₂.size} {hv2 : ∀ j, v₂ j < c₂.size},
      (addSmashBitInner c₁ u₁ v₁ hu1 hv1 r a ha m hm).circuit =
        (addSmashBitInner c₂ u₂ v₂ hu2 hv2 r a ha m hm).circuit.mapLeaves f ∧
      (addSmashBitInner c₁ u₁ v₁ hu1 hv1 r a ha m hm).wire =
        (addSmashBitInner c₂ u₂ v₂ hu2 hv2 r a ha m hm).wire := by
  subst hu; subst hv
  intro m
  induction m with
  | zero =>
      intro _ _ _ hc _ _ _ _
      exact addConstFalse_mapLeaves f hc
  | succ b ih =>
      intro hb c₁ c₂ hc hu1 hv1 hu2 hv2
      dsimp only [addSmashBitInner]
      let r1 := addSmashBitInner c₁ u₁ v₁ hu1 hv1 r a ha b (by omega)
      let r2 := addSmashBitInner c₂ u₁ v₁ hu2 hv2 r a ha b (by omega)
      have hP : r1.circuit = r2.circuit.mapLeaves f ∧ r1.wire = r2.wire :=
        ih (by omega) hc
      if hmul : a * b = r then
        simp only [hmul, ↓reduceDIte, ↓reduceIte]
        let rA1 := addAnd r1.circuit (u₁ ⟨a, Nat.lt_succ_of_le ha⟩) (v₁ ⟨b, by omega⟩)
          (lt_ext (hu1 ⟨a, Nat.lt_succ_of_le ha⟩) r1.ext) (lt_ext (hv1 ⟨b, by omega⟩) r1.ext)
        let rA2 := addAnd r2.circuit (u₁ ⟨a, Nat.lt_succ_of_le ha⟩) (v₁ ⟨b, by omega⟩)
          (lt_ext (hu2 ⟨a, Nat.lt_succ_of_le ha⟩) r2.ext) (lt_ext (hv2 ⟨b, by omega⟩) r2.ext)
        have hA : rA1.circuit = rA2.circuit.mapLeaves f ∧ rA1.wire = rA2.wire :=
          addAnd_mapLeaves f hP.1 rfl rfl
        exact addOr_mapLeaves f hA.1 hP.2 hA.2
      else
        simp only [hmul, ↓reduceDIte, ↓reduceIte]
        exact hP

private theorem addSmashBitOuter_mapLeaves (f : QForm → QForm) {W₁ W₂ : Nat}
    {u₁ u₂ : Fin (W₁ + 1) → Nat} {v₁ v₂ : Fin (W₂ + 1) → Nat} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (r : Nat) :
    ∀ (m : Nat) (hm : m ≤ W₁ + 1) {c₁ c₂ : QCircuit} (_hc : c₁ = c₂.mapLeaves f)
      {hu1 : ∀ i, u₁ i < c₁.size} {hv1 : ∀ j, v₁ j < c₁.size}
      {hu2 : ∀ i, u₂ i < c₂.size} {hv2 : ∀ j, v₂ j < c₂.size},
      (addSmashBitOuter c₁ u₁ v₁ hu1 hv1 r m hm).circuit =
        (addSmashBitOuter c₂ u₂ v₂ hu2 hv2 r m hm).circuit.mapLeaves f ∧
      (addSmashBitOuter c₁ u₁ v₁ hu1 hv1 r m hm).wire =
        (addSmashBitOuter c₂ u₂ v₂ hu2 hv2 r m hm).wire := by
  subst hu; subst hv
  intro m
  induction m with
  | zero =>
      intro _ _ _ hc _ _ _ _
      exact addConstFalse_mapLeaves f hc
  | succ a ih =>
      intro ha c₁ c₂ hc hu1 hv1 hu2 hv2
      dsimp only [addSmashBitOuter]
      let r1 := addSmashBitOuter c₁ u₁ v₁ hu1 hv1 r a (by omega)
      let r2 := addSmashBitOuter c₂ u₁ v₁ hu2 hv2 r a (by omega)
      have hP : r1.circuit = r2.circuit.mapLeaves f ∧ r1.wire = r2.wire :=
        ih (by omega) hc
      let rIn1 := addSmashBitInner r1.circuit u₁ v₁ (fun i => lt_ext (hu1 i) r1.ext)
        (fun j => lt_ext (hv1 j) r1.ext) r a (by omega) (W₂ + 1) (Nat.le_refl _)
      let rIn2 := addSmashBitInner r2.circuit u₁ v₁ (fun i => lt_ext (hu2 i) r2.ext)
        (fun j => lt_ext (hv2 j) r2.ext) r a (by omega) (W₂ + 1) (Nat.le_refl _)
      have hIn : rIn1.circuit = rIn2.circuit.mapLeaves f ∧ rIn1.wire = rIn2.wire :=
        addSmashBitInner_mapLeaves f rfl rfl r a (by omega) (W₂ + 1) (Nat.le_refl _) hP.1
      exact addOr_mapLeaves f hIn.1 hP.2 hIn.2

private theorem addSmashVecAux_mapLeaves (f : QForm → QForm) {W₁ W₂ : Nat}
    {u₁ u₂ : Fin (W₁ + 1) → Nat} {v₁ v₂ : Fin (W₂ + 1) → Nat} (hu : u₁ = u₂) (hv : v₁ = v₂) :
    ∀ (n : Nat) {c₁ c₂ : QCircuit} (_hc : c₁ = c₂.mapLeaves f)
      {hu1 : ∀ i, u₁ i < c₁.size} {hv1 : ∀ j, v₁ j < c₁.size}
      {hu2 : ∀ i, u₂ i < c₂.size} {hv2 : ∀ j, v₂ j < c₂.size},
      (addSmashVecAux c₁ u₁ v₁ hu1 hv1 n).circuit =
        (addSmashVecAux c₂ u₂ v₂ hu2 hv2 n).circuit.mapLeaves f ∧
      (addSmashVecAux c₁ u₁ v₁ hu1 hv1 n).wires =
        (addSmashVecAux c₂ u₂ v₂ hu2 hv2 n).wires := by
  subst hu; subst hv
  intro n
  induction n with
  | zero =>
      intro _ _ hc _ _ _ _
      exact ⟨hc, rfl⟩
  | succ r ih =>
      intro c₁ c₂ hc hu1 hv1 hu2 hv2
      dsimp only [addSmashVecAux]
      let r1 := addSmashVecAux c₁ u₁ v₁ hu1 hv1 r
      let r2 := addSmashVecAux c₂ u₁ v₁ hu2 hv2 r
      have hP : r1.circuit = r2.circuit.mapLeaves f ∧ r1.wires = r2.wires :=
        ih hc
      let rB1 := addSmashBitOuter r1.circuit u₁ v₁ (fun i => lt_ext (hu1 i) r1.ext)
        (fun j => lt_ext (hv1 j) r1.ext) r (W₁ + 1) (Nat.le_refl _)
      let rB2 := addSmashBitOuter r2.circuit u₁ v₁ (fun i => lt_ext (hu2 i) r2.ext)
        (fun j => lt_ext (hv2 j) r2.ext) r (W₁ + 1) (Nat.le_refl _)
      have hB : rB1.circuit = rB2.circuit.mapLeaves f ∧ rB1.wire = rB2.wire :=
        addSmashBitOuter_mapLeaves f rfl rfl r (W₁ + 1) (Nat.le_refl _) hP.1
      refine ⟨hB.1, funext fun j => ?_⟩
      if hj : j.val < r then
        simp only [hj, ↓reduceDIte]
        exact congrFun hP.2 ⟨j.val, hj⟩
      else
        simp only [hj, ↓reduceDIte]
        exact hB.2

private theorem addSmash_mapLeaves (f : QForm → QForm) {W₁ W₂ : Nat}
    {c₁ c₂ : QCircuit} (hc : c₁ = c₂.mapLeaves f)
    {u₁ u₂ : Fin W₁ → Nat} {v₁ v₂ : Fin W₂ → Nat} (hu : u₁ = u₂) (hv : v₁ = v₂)
    {hu1 : ∀ j, u₁ j < c₁.size} {hv1 : ∀ j, v₁ j < c₁.size}
    {hu2 : ∀ j, u₂ j < c₂.size} {hv2 : ∀ j, v₂ j < c₂.size} :
    (addSmash c₁ u₁ v₁ hu1 hv1).circuit = (addSmash c₂ u₂ v₂ hu2 hv2).circuit.mapLeaves f ∧
    (addSmash c₁ u₁ v₁ hu1 hv1).wires = (addSmash c₂ u₂ v₂ hu2 hv2).wires := by
  dsimp only [addSmash]
  let rU1 := addIsBitLenVec c₁ u₁ hu1
  let rU2 := addIsBitLenVec c₂ u₂ hu2
  have hU : rU1.circuit = rU2.circuit.mapLeaves f ∧ rU1.wires = rU2.wires :=
    addIsBitLenVec_mapLeaves f hc hu
  let rV1 := addIsBitLenVec rU1.circuit v₁ (fun j => lt_ext (hv1 j) rU1.ext)
  let rV2 := addIsBitLenVec rU2.circuit v₂ (fun j => lt_ext (hv2 j) rU2.ext)
  have hV : rV1.circuit = rV2.circuit.mapLeaves f ∧ rV1.wires = rV2.wires :=
    addIsBitLenVec_mapLeaves f hU.1 hv
  exact addSmashVecAux_mapLeaves f hU.2 hV.2 (W₁ * W₂ + 1) hV.1

private theorem compileCWireFam_mapLeaves (f : QForm → QForm) :
    ∀ {m : Nat} {outWs : Fin m → Nat} {c₁ c₂ : QCircuit} (_hc : c₁ = c₂.mapLeaves f)
      {s1 : ∀ (j : Fin m) (c' : QCircuit), c₁.LogicExtends c' → CWireVec c' (outWs j)}
      {s2 : ∀ (j : Fin m) (c' : QCircuit), c₂.LogicExtends c' → CWireVec c' (outWs j)},
      (∀ j {c1' c2' he1 he2}, c1' = c2'.mapLeaves f →
        (s1 j c1' he1).circuit = (s2 j c2' he2).circuit.mapLeaves f ∧
        (s1 j c1' he1).wires = (s2 j c2' he2).wires) →
      (compileCWireFam c₁ s1).circuit = (compileCWireFam c₂ s2).circuit.mapLeaves f ∧
      (compileCWireFam c₁ s1).wires = (compileCWireFam c₂ s2).wires
  | 0, _, _, _, hc, _, _, _ => ⟨hc, rfl⟩
  | _ + 1, _, c₁, c₂, hc, s1, s2, hstep => by
      dsimp only [compileCWireFam]
      have h0 := hstep 0 (he1 := c₁.logicExtends_refl) (he2 := c₂.logicExtends_refl) hc
      have hR := compileCWireFam_mapLeaves f h0.1
        (s1 := fun i c' he => s1 i.succ c' (c₁.logicExtends_trans (s1 0 c₁ c₁.logicExtends_refl).ext he))
        (s2 := fun i c' he => s2 i.succ c' (c₂.logicExtends_trans (s2 0 c₂ c₂.logicExtends_refl).ext he))
        (fun i {c1' c2' he1 he2} hEq =>
          hstep i.succ (he1 := c₁.logicExtends_trans (s1 0 c₁ c₁.logicExtends_refl).ext he1)
            (he2 := c₂.logicExtends_trans (s2 0 c₂ c₂.logicExtends_refl).ext he2) hEq)
      refine ⟨hR.1, ?_⟩
      funext j
      cases j using Fin.cases with
      | zero => exact h0.2
      | succ i => exact congrFun hR.2 i

private theorem compileLRNStep_mapLeaves (f : QForm → QForm) {W0 Wout Ws0 Ws1 Wbd : Nat}
    {c₁ c₂ : QCircuit} {x₁ x₂ : Fin W0 → Nat} (hx : x₁ = x₂) {z₁ z₂ : Nat} (hz : z₁ = z₂)
    {hx1 : ∀ j, x₁ j < c₁.size} {hz1 : z₁ < c₁.size}
    {hx2 : ∀ j, x₂ j < c₂.size} {hz2 : z₂ < c₂.size}
    {s0a : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0}
    {s0b : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0}
    {s1a : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1}
    {s1b : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1}
    {bda : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd}
    {bdb : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd}
    (hS0 : ∀ {c1' c2' cur1 cur2 prev1 prev2 he1 he2 hc1 hp1 hc2 hp2},
      c1' = c2'.mapLeaves f → cur1 = cur2 → prev1 = prev2 →
      (s0a c1' cur1 prev1 he1 hc1 hp1).circuit = (s0b c2' cur2 prev2 he2 hc2 hp2).circuit.mapLeaves f ∧
      (s0a c1' cur1 prev1 he1 hc1 hp1).wires = (s0b c2' cur2 prev2 he2 hc2 hp2).wires)
    (hS1 : ∀ {c1' c2' cur1 cur2 prev1 prev2 he1 he2 hc1 hp1 hc2 hp2},
      c1' = c2'.mapLeaves f → cur1 = cur2 → prev1 = prev2 →
      (s1a c1' cur1 prev1 he1 hc1 hp1).circuit = (s1b c2' cur2 prev2 he2 hc2 hp2).circuit.mapLeaves f ∧
      (s1a c1' cur1 prev1 he1 hc1 hp1).wires = (s1b c2' cur2 prev2 he2 hc2 hp2).wires)
    (hBd : ∀ {c1' c2' cur1 cur2 he1 he2 hc1 hc2},
      c1' = c2'.mapLeaves f → cur1 = cur2 →
      (bda c1' cur1 he1 hc1).circuit = (bdb c2' cur2 he2 hc2).circuit.mapLeaves f ∧
      (bda c1' cur1 he1 hc1).wires = (bdb c2' cur2 he2 hc2).wires)
    {r1 : CWireVec c₁ Wout} {r2 : CWireVec c₂ Wout}
    (hP : r1.circuit = r2.circuit.mapLeaves f ∧ r1.wires = r2.wires)
    (s : Nat) (hs : s < W0) :
    (compileLRNStep c₁ x₁ z₁ hx1 hz1 s0a s1a bda r1 s hs).circuit =
      (compileLRNStep c₂ x₂ z₂ hx2 hz2 s0b s1b bdb r2 s hs).circuit.mapLeaves f ∧
    (compileLRNStep c₁ x₁ z₁ hx1 hz1 s0a s1a bda r1 s hs).wires =
      (compileLRNStep c₂ x₂ z₂ hx2 hz2 s0b s1b bdb r2 s hs).wires := by
  dsimp only [compileLRNStep]
  have hCurEq : shiftRightWires s x₁ z₁ = shiftRightWires s x₂ z₂ := by rw [hx, hz]
  let cur1 := shiftRightWires s x₁ z₁
  let cur2 := shiftRightWires s x₂ z₂
  let hcur1 : ∀ j, cur1 j < r1.circuit.size := fun j => lt_ext (shiftRightWires_lt s hx1 hz1 j) r1.ext
  let hcur2 : ∀ j, cur2 j < r2.circuit.size := fun j => lt_ext (shiftRightWires_lt s hx2 hz2 j) r2.ext
  let rZ1 := addIsZero r1.circuit cur1 hcur1
  let rZ2 := addIsZero r2.circuit cur2 hcur2
  have hZ : rZ1.circuit = rZ2.circuit.mapLeaves f ∧ rZ1.wire = rZ2.wire :=
    addIsZero_mapLeaves f hP.1 hCurEq
  let eZ1 := c₁.logicExtends_trans r1.ext rZ1.ext
  let eZ2 := c₂.logicExtends_trans r2.ext rZ2.ext
  let r01 := s0a rZ1.circuit cur1 r1.wires eZ1 (fun j => lt_ext (hcur1 j) rZ1.ext) (fun j => lt_ext (r1.lt j) rZ1.ext)
  let r02 := s0b rZ2.circuit cur2 r2.wires eZ2 (fun j => lt_ext (hcur2 j) rZ2.ext) (fun j => lt_ext (r2.lt j) rZ2.ext)
  have h0 : r01.circuit = r02.circuit.mapLeaves f ∧ r01.wires = r02.wires := hS0 hZ.1 hCurEq hP.2
  let eS01 := c₁.logicExtends_trans eZ1 r01.ext
  let eS02 := c₂.logicExtends_trans eZ2 r02.ext
  let r11 := s1a r01.circuit cur1 r1.wires eS01 (fun j => lt_ext (lt_ext (hcur1 j) rZ1.ext) r01.ext)
    (fun j => lt_ext (lt_ext (r1.lt j) rZ1.ext) r01.ext)
  let r12 := s1b r02.circuit cur2 r2.wires eS02 (fun j => lt_ext (lt_ext (hcur2 j) rZ2.ext) r02.ext)
    (fun j => lt_ext (lt_ext (r2.lt j) rZ2.ext) r02.ext)
  have h1 : r11.circuit = r12.circuit.mapLeaves f ∧ r11.wires = r12.wires := hS1 h0.1 hCurEq hP.2
  have hBitEq : x₁ ⟨s, hs⟩ = x₂ ⟨s, hs⟩ := by rw [hx]
  let eS11 := c₁.logicExtends_trans eS01 r11.ext
  let eS12 := c₂.logicExtends_trans eS02 r12.ext
  let rRaw1 := addBvIte r11.circuit (Nat.max Ws0 Ws1) (x₁ ⟨s, hs⟩) r11.wires r01.wires
    (lt_ext (hx1 ⟨s, hs⟩) eS11) r11.lt (fun j => lt_ext (r01.lt j) r11.ext)
  let rRaw2 := addBvIte r12.circuit (Nat.max Ws0 Ws1) (x₂ ⟨s, hs⟩) r12.wires r02.wires
    (lt_ext (hx2 ⟨s, hs⟩) eS12) r12.lt (fun j => lt_ext (r02.lt j) r12.ext)
  have hRaw : rRaw1.circuit = rRaw2.circuit.mapLeaves f ∧ rRaw1.wires = rRaw2.wires :=
    addBvIte_mapLeaves f (Nat.max Ws0 Ws1) h1.1 hBitEq h1.2 h0.2
  let eRaw1 := c₁.logicExtends_trans eS11 rRaw1.ext
  let eRaw2 := c₂.logicExtends_trans eS12 rRaw2.ext
  let rBd1 := bda rRaw1.circuit cur1 eRaw1 (fun j => lt_ext (shiftRightWires_lt s hx1 hz1 j) eRaw1)
  let rBd2 := bdb rRaw2.circuit cur2 eRaw2 (fun j => lt_ext (shiftRightWires_lt s hx2 hz2 j) eRaw2)
  have hB : rBd1.circuit = rBd2.circuit.mapLeaves f ∧ rBd1.wires = rBd2.wires := hBd hRaw.1 hCurEq
  let rMin1 := addBvMin rBd1.circuit Wout rRaw1.wires rBd1.wires (fun j => lt_ext (rRaw1.lt j) rBd1.ext) rBd1.lt
  let rMin2 := addBvMin rBd2.circuit Wout rRaw2.wires rBd2.wires (fun j => lt_ext (rRaw2.lt j) rBd2.ext) rBd2.lt
  have hMin : rMin1.circuit = rMin2.circuit.mapLeaves f ∧ rMin1.wires = rMin2.wires :=
    addBvMin_mapLeaves f Wout hB.1 hRaw.2 hB.2
  exact addBvIte_mapLeaves f Wout hMin.1 hZ.2 hP.2 hMin.2

private theorem compileLRNLoop_mapLeaves (f : QForm → QForm) {W0 Wout Ws0 Ws1 Wbd : Nat}
    {c₁ c₂ : QCircuit} (hc : c₁ = c₂.mapLeaves f)
    {x₁ x₂ : Fin W0 → Nat} (hx : x₁ = x₂) {z₁ z₂ : Nat} (hz : z₁ = z₂)
    {hx1 : ∀ j, x₁ j < c₁.size} {hz1 : z₁ < c₁.size}
    {hx2 : ∀ j, x₂ j < c₂.size} {hz2 : z₂ < c₂.size}
    {s0a : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0}
    {s0b : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0}
    {s1a : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1}
    {s1b : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1}
    {bda : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd}
    {bdb : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd}
    {hWbd : Wbd ≤ Wout}
    {b₁ b₂ : Fin Wout → Nat} (hb : b₁ = b₂)
    {hb1 : ∀ j, b₁ j < c₁.size} {hb2 : ∀ j, b₂ j < c₂.size}
    (hS0 : ∀ {c1' c2' cur1 cur2 prev1 prev2 he1 he2 hc1 hp1 hc2 hp2},
      c1' = c2'.mapLeaves f → cur1 = cur2 → prev1 = prev2 →
      (s0a c1' cur1 prev1 he1 hc1 hp1).circuit = (s0b c2' cur2 prev2 he2 hc2 hp2).circuit.mapLeaves f ∧
      (s0a c1' cur1 prev1 he1 hc1 hp1).wires = (s0b c2' cur2 prev2 he2 hc2 hp2).wires)
    (hS1 : ∀ {c1' c2' cur1 cur2 prev1 prev2 he1 he2 hc1 hp1 hc2 hp2},
      c1' = c2'.mapLeaves f → cur1 = cur2 → prev1 = prev2 →
      (s1a c1' cur1 prev1 he1 hc1 hp1).circuit = (s1b c2' cur2 prev2 he2 hc2 hp2).circuit.mapLeaves f ∧
      (s1a c1' cur1 prev1 he1 hc1 hp1).wires = (s1b c2' cur2 prev2 he2 hc2 hp2).wires)
    (hBd : ∀ {c1' c2' cur1 cur2 he1 he2 hc1 hc2},
      c1' = c2'.mapLeaves f → cur1 = cur2 →
      (bda c1' cur1 he1 hc1).circuit = (bdb c2' cur2 he2 hc2).circuit.mapLeaves f ∧
      (bda c1' cur1 he1 hc1).wires = (bdb c2' cur2 he2 hc2).wires) :
    ∀ (d : Nat) (hd : d ≤ W0),
      (compileLRNLoop c₁ x₁ z₁ hx1 hz1 s0a s1a bda hWbd b₁ hb1 d hd).circuit =
        (compileLRNLoop c₂ x₂ z₂ hx2 hz2 s0b s1b bdb hWbd b₂ hb2 d hd).circuit.mapLeaves f ∧
      (compileLRNLoop c₁ x₁ z₁ hx1 hz1 s0a s1a bda hWbd b₁ hb1 d hd).wires =
        (compileLRNLoop c₂ x₂ z₂ hx2 hz2 s0b s1b bdb hWbd b₂ hb2 d hd).wires := by
  intro d
  induction d with
  | zero => intro _; exact ⟨hc, hb⟩
  | succ d ih =>
      intro hd
      dsimp only [compileLRNLoop]
      have hP := ih (by omega)
      exact compileLRNStep_mapLeaves f hx hz hS0 hS1 hBd hP (W0 - (d + 1)) (by omega)


private theorem compileS0_mapLeaves (f : QForm → QForm) {W : Nat} {c₁ c₂ : QCircuit}
    (hc : c₁ = c₂.mapLeaves f) {u₁ u₂ : Fin W → Nat} (hu : u₁ = u₂)
    {h1 : ∀ j, u₁ j < c₁.size} {h2 : ∀ j, u₂ j < c₂.size} :
    (compileS0 c₁ u₁ h1).circuit = (compileS0 c₂ u₂ h2).circuit.mapLeaves f ∧
    (compileS0 c₁ u₁ h1).wires = (compileS0 c₂ u₂ h2).wires := by
  subst hu; dsimp only [compileS0]
  have hZ := addConstFalse_mapLeaves f hc
  exact ⟨hZ.1, by rw [hZ.2]⟩

private theorem compileS1_mapLeaves (f : QForm → QForm) {W : Nat} {c₁ c₂ : QCircuit}
    (hc : c₁ = c₂.mapLeaves f) {u₁ u₂ : Fin W → Nat} (hu : u₁ = u₂)
    {h1 : ∀ j, u₁ j < c₁.size} {h2 : ∀ j, u₂ j < c₂.size} :
    (compileS1 c₁ u₁ h1).circuit = (compileS1 c₂ u₂ h2).circuit.mapLeaves f ∧
    (compileS1 c₁ u₁ h1).wires = (compileS1 c₂ u₂ h2).wires := by
  subst hu; dsimp only [compileS1]
  have hT := addConstTrue_mapLeaves f hc
  exact ⟨hT.1, by rw [hT.2]⟩

private theorem compileHalf_mapLeaves (f : QForm → QForm) {W : Nat} {c₁ c₂ : QCircuit}
    (hc : c₁ = c₂.mapLeaves f) {u₁ u₂ : Fin W → Nat} (hu : u₁ = u₂)
    {h1 : ∀ j, u₁ j < c₁.size} {h2 : ∀ j, u₂ j < c₂.size} :
    (compileHalf c₁ u₁ h1).circuit = (compileHalf c₂ u₂ h2).circuit.mapLeaves f ∧
    (compileHalf c₁ u₁ h1).wires = (compileHalf c₂ u₂ h2).wires := by
  subst hu; dsimp only [compileHalf]
  have hZ := addConstFalse_mapLeaves f hc
  exact ⟨hZ.1, by rw [hZ.2]⟩

private theorem compileCond_mapLeaves (f : QForm → QForm) {W0 W1 W2 : Nat} {c₁ c₂ : QCircuit}
    (hc : c₁ = c₂.mapLeaves f)
    {u0a u0b : Fin W0 → Nat} {u1a u1b : Fin W1 → Nat} {u2a u2b : Fin W2 → Nat}
    (h0e : u0a = u0b) (h1e : u1a = u1b) (h2e : u2a = u2b)
    {h0a : ∀ j, u0a j < c₁.size} {h1a : ∀ j, u1a j < c₁.size} {h2a : ∀ j, u2a j < c₁.size}
    {h0b : ∀ j, u0b j < c₂.size} {h1b : ∀ j, u1b j < c₂.size} {h2b : ∀ j, u2b j < c₂.size} :
    (compileCond c₁ u0a u1a u2a h0a h1a h2a).circuit =
      (compileCond c₂ u0b u1b u2b h0b h1b h2b).circuit.mapLeaves f ∧
    (compileCond c₁ u0a u1a u2a h0a h1a h2a).wires =
      (compileCond c₂ u0b u1b u2b h0b h1b h2b).wires := by
  subst h0e; subst h1e; subst h2e; dsimp only [compileCond]
  have hZ := addIsZero_mapLeaves f hc rfl (h1 := h0a) (h2 := h0b)
  exact addBvIte_mapLeaves f (Nat.max W1 W2) hZ.1 hZ.2 rfl rfl

private theorem compileEqB_mapLeaves (f : QForm → QForm) {W0 W1 : Nat} {c₁ c₂ : QCircuit}
    (hc : c₁ = c₂.mapLeaves f) {u0a u0b : Fin W0 → Nat} {u1a u1b : Fin W1 → Nat}
    (h0e : u0a = u0b) (h1e : u1a = u1b)
    {h0a : ∀ j, u0a j < c₁.size} {h1a : ∀ j, u1a j < c₁.size}
    {h0b : ∀ j, u0b j < c₂.size} {h1b : ∀ j, u1b j < c₂.size} :
    (compileEqB c₁ u0a u1a h0a h1a).circuit = (compileEqB c₂ u0b u1b h0b h1b).circuit.mapLeaves f ∧
    (compileEqB c₁ u0a u1a h0a h1a).wires = (compileEqB c₂ u0b u1b h0b h1b).wires := by
  subst h0e; subst h1e; dsimp only [compileEqB]
  have hE := addBvEqFlex_mapLeaves f hc rfl rfl (hu1 := h0a) (hv1 := h1a) (hu2 := h0b) (hv2 := h1b)
  exact ⟨hE.1, by rw [hE.2]⟩

private theorem compileLeB_mapLeaves (f : QForm → QForm) {W0 W1 : Nat} {c₁ c₂ : QCircuit}
    (hc : c₁ = c₂.mapLeaves f) {u0a u0b : Fin W0 → Nat} {u1a u1b : Fin W1 → Nat}
    (h0e : u0a = u0b) (h1e : u1a = u1b)
    {h0a : ∀ j, u0a j < c₁.size} {h1a : ∀ j, u1a j < c₁.size}
    {h0b : ∀ j, u0b j < c₂.size} {h1b : ∀ j, u1b j < c₂.size} :
    (compileLeB c₁ u0a u1a h0a h1a).circuit = (compileLeB c₂ u0b u1b h0b h1b).circuit.mapLeaves f ∧
    (compileLeB c₁ u0a u1a h0a h1a).wires = (compileLeB c₂ u0b u1b h0b h1b).wires := by
  subst h0e; subst h1e; dsimp only [compileLeB]
  have hL := addBvLeFlex_mapLeaves f hc rfl rfl (hu1 := h0a) (hv1 := h1a) (hu2 := h0b) (hv2 := h1b)
  exact ⟨hL.1, by rw [hL.2]⟩

private theorem compileComp_mapLeaves (f : QForm → QForm) {m Wg : Nat} {outWs : Fin m → Nat}
    {c₁ c₂ : QCircuit} (hc : c₁ = c₂.mapLeaves f)
    {ba1 : ∀ (j : Fin m) (c' : QCircuit), c₁.LogicExtends c' → CWireVec c' (outWs j)}
    {ba2 : ∀ (j : Fin m) (c' : QCircuit), c₂.LogicExtends c' → CWireVec c' (outWs j)}
    {bg1 bg2 : ∀ (c' : QCircuit) (ws' : ∀ j : Fin m, Fin (outWs j) → Nat),
      (∀ j r, ws' j r < c'.size) → CWireVec c' Wg}
    (hArgs : ∀ j {c1' c2' he1 he2}, c1' = c2'.mapLeaves f →
      (ba1 j c1' he1).circuit = (ba2 j c2' he2).circuit.mapLeaves f ∧
      (ba1 j c1' he1).wires = (ba2 j c2' he2).wires)
    (hG : ∀ {c1' c2' w1' w2' hw1 hw2}, c1' = c2'.mapLeaves f → w1' = w2' →
      (bg1 c1' w1' hw1).circuit = (bg2 c2' w2' hw2).circuit.mapLeaves f ∧
      (bg1 c1' w1' hw1).wires = (bg2 c2' w2' hw2).wires) :
    (compileComp c₁ ba1 bg1).circuit = (compileComp c₂ ba2 bg2).circuit.mapLeaves f ∧
    (compileComp c₁ ba1 bg1).wires = (compileComp c₂ ba2 bg2).wires := by
  dsimp only [compileComp]
  have hF := compileCWireFam_mapLeaves f hc hArgs
  exact hG hF.1 hF.2

private theorem compileLRN_mapLeaves (f : QForm → QForm) {k Wb Ws0 Ws1 Wbd : Nat}
    {ws : Fin (k + 1) → Nat} {c₁ c₂ : QCircuit} (hc : c₁ = c₂.mapLeaves f)
    {in₁ in₂ : ∀ i : Fin (k + 1), Fin (ws i) → Nat} (hinEq : in₁ = in₂)
    {h1 : ∀ i j, in₁ i j < c₁.size} {h2 : ∀ i j, in₂ i j < c₂.size}
    {bB1 bB2 : ∀ (c' : QCircuit) (rw : ∀ i : Fin k, Fin (ws i.succ) → Nat),
      (∀ i j, rw i j < c'.size) → CWireVec c' Wb}
    {b01 b02 : ∀ (c' : QCircuit) (iw : ∀ i : Fin (k + 2),
      Fin (consBounds (ws 0) (consBounds (Nat.max Wb Wbd) (fun r => ws r.succ)) i) → Nat),
      (∀ i j, iw i j < c'.size) → CWireVec c' Ws0}
    {b11 b12 : ∀ (c' : QCircuit) (iw : ∀ i : Fin (k + 2),
      Fin (consBounds (ws 0) (consBounds (Nat.max Wb Wbd) (fun r => ws r.succ)) i) → Nat),
      (∀ i j, iw i j < c'.size) → CWireVec c' Ws1}
    {bD1 bD2 : ∀ (c' : QCircuit) (iw : ∀ i : Fin (k + 1),
      Fin (consBounds (ws 0) (fun r => ws r.succ) i) → Nat),
      (∀ i j, iw i j < c'.size) → CWireVec c' Wbd}
    (hBase : ∀ {c1' c2' w1' w2' hw1 hw2}, c1' = c2'.mapLeaves f → w1' = w2' →
      (bB1 c1' w1' hw1).circuit = (bB2 c2' w2' hw2).circuit.mapLeaves f ∧
      (bB1 c1' w1' hw1).wires = (bB2 c2' w2' hw2).wires)
    (hS0 : ∀ {c1' c2' w1' w2' hw1 hw2}, c1' = c2'.mapLeaves f → w1' = w2' →
      (b01 c1' w1' hw1).circuit = (b02 c2' w2' hw2).circuit.mapLeaves f ∧
      (b01 c1' w1' hw1).wires = (b02 c2' w2' hw2).wires)
    (hS1 : ∀ {c1' c2' w1' w2' hw1 hw2}, c1' = c2'.mapLeaves f → w1' = w2' →
      (b11 c1' w1' hw1).circuit = (b12 c2' w2' hw2).circuit.mapLeaves f ∧
      (b11 c1' w1' hw1).wires = (b12 c2' w2' hw2).wires)
    (hBd : ∀ {c1' c2' w1' w2' hw1 hw2}, c1' = c2'.mapLeaves f → w1' = w2' →
      (bD1 c1' w1' hw1).circuit = (bD2 c2' w2' hw2).circuit.mapLeaves f ∧
      (bD1 c1' w1' hw1).wires = (bD2 c2' w2' hw2).wires) :
    (compileLRN c₁ in₁ h1 bB1 b01 b11 bD1).circuit =
      (compileLRN c₂ in₂ h2 bB2 b02 b12 bD2).circuit.mapLeaves f ∧
    (compileLRN c₁ in₁ h1 bB1 b01 b11 bD1).wires =
      (compileLRN c₂ in₂ h2 bB2 b02 b12 bD2).wires := by
  subst hinEq
  dsimp only [compileLRN]
  have hB := hBase (hw1 := fun i => h1 i.succ) (hw2 := fun i => h2 i.succ) hc rfl
  have hZ := addConstFalse_mapLeaves f hB.1
  have hPad : padWireVec (Nat.max Wb Wbd)
      (bB1 c₁ (fun i => in₁ i.succ) (fun i => h1 i.succ)).wires
      (addConstFalse (bB1 c₁ (fun i => in₁ i.succ) (fun i => h1 i.succ)).circuit).wire =
      padWireVec (Nat.max Wb Wbd)
        (bB2 c₂ (fun i => in₁ i.succ) (fun i => h2 i.succ)).wires
        (addConstFalse (bB2 c₂ (fun i => in₁ i.succ) (fun i => h2 i.succ)).circuit).wire := by
    rw [hB.2, hZ.2]
  exact compileLRNLoop_mapLeaves f hZ.1 rfl hZ.2 hPad
    (fun hEq hCur hPrev => hS0 hEq (by rw [hCur, hPrev]))
    (fun hEq hCur hPrev => hS1 hEq (by rw [hCur, hPrev]))
    (fun hEq hCur => hBd hEq (by rw [hCur]))
    (ws 0) (Nat.le_refl _)

/-- General decoupled leaf-mapping commutation for `compileFunc`. -/
theorem compileFunc_mapLeaves_gen (f : QForm → QForm) :
    ∀ {k : Nat} (fn : PV1Func false k) {c₁ c₂ : QCircuit} (_hc : c₁ = c₂.mapLeaves f)
      {ws : Fin k → Nat} {in₁ in₂ : ∀ i : Fin k, Fin (ws i) → Nat} (_hinEq : in₁ = in₂)
      (h1 : ∀ i j, in₁ i j < c₁.size) (h2 : ∀ i j, in₂ i j < c₂.size),
      (compileFunc c₁ fn in₁ h1).circuit = (compileFunc c₂ fn in₂ h2).circuit.mapLeaves f ∧
      (compileFunc c₁ fn in₁ h1).wires = (compileFunc c₂ fn in₂ h2).wires
  | _, .zero _, _, _, hc, _, _, _, _, _, _ => ⟨hc, rfl⟩
  | _, .proj _, _, _, hc, _, _, _, hinEq, _, _ =>
      ⟨hc, by dsimp only [compileFunc, compileFuncCore]; exact congrFun hinEq _⟩
  | _, .s0, _, _, hc, _, _, _, hinEq, h1, h2 =>
      compileS0_mapLeaves f hc (by rw [hinEq]) (h1 := h1 0) (h2 := h2 0)
  | _, .s1, _, _, hc, _, _, _, hinEq, h1, h2 =>
      compileS1_mapLeaves f hc (by rw [hinEq]) (h1 := h1 0) (h2 := h2 0)
  | _, .half, _, _, hc, _, _, _, hinEq, h1, h2 =>
      compileHalf_mapLeaves f hc (by rw [hinEq]) (h1 := h1 0) (h2 := h2 0)
  | _, .smash, _, _, hc, _, _, _, hinEq, h1, h2 =>
      addSmash_mapLeaves f hc (by rw [hinEq]) (by rw [hinEq])
        (hu1 := h1 0) (hv1 := h1 1) (hu2 := h2 0) (hv2 := h2 1)
  | _, .cond, _, _, hc, _, _, _, hinEq, h1, h2 =>
      compileCond_mapLeaves f hc (by rw [hinEq]) (by rw [hinEq]) (by rw [hinEq])
        (h0a := h1 0) (h1a := h1 1) (h2a := h1 2) (h0b := h2 0) (h1b := h2 1) (h2b := h2 2)
  | _, .eqB, _, _, hc, _, _, _, hinEq, h1, h2 =>
      compileEqB_mapLeaves f hc (by rw [hinEq]) (by rw [hinEq])
        (h0a := h1 0) (h1a := h1 1) (h0b := h2 0) (h1b := h2 1)
  | _, .leB, _, _, hc, _, _, _, hinEq, h1, h2 =>
      compileLeB_mapLeaves f hc (by rw [hinEq]) (by rw [hinEq])
        (h0a := h1 0) (h1a := h1 1) (h0b := h2 0) (h1b := h2 1)
  | _, .comp g hs, _, _, hc, _, _, _, hinEq, _, _ =>
      compileComp_mapLeaves f hc
        (fun j {_ _ _ _} hEq => compileFunc_mapLeaves_gen f (hs j) hEq hinEq _ _)
        (fun {_ _ _ _ hw1 hw2} hEq hW => compileFunc_mapLeaves_gen f g hEq hW hw1 hw2)
  | _, .lrn base step0 step1 bound, _, _, hc, _, _, _, hinEq, _, _ =>
      compileLRN_mapLeaves f hc hinEq
        (fun {_ _ _ _ hw1 hw2} hEq hW => compileFunc_mapLeaves_gen f base hEq hW hw1 hw2)
        (fun {_ _ _ _ hw1 hw2} hEq hW => compileFunc_mapLeaves_gen f step0 hEq hW hw1 hw2)
        (fun {_ _ _ _ hw1 hw2} hEq hW => compileFunc_mapLeaves_gen f step1 hEq hW hw1 hw2)
        (fun {_ _ _ _ hw1 hw2} hEq hW => by
          have hB := compileFunc_mapLeaves_gen f bound hEq hW hw1 hw2
          exact ⟨hB.1, funext fun j => congrFun hB.2 _⟩)
  | _, .oracleF hb, _, _, _, _, _, _, _, _, _ => nomatch hb
  | _, .oracleG hb, _, _, _, _, _, _, _, _, _ => nomatch hb

/-- Every pure-logic circuit extension produced by `compileFunc` commutes identically with
`QCircuit.mapLeaves f` (same added pure logic gates, same output wires). -/
theorem compileFunc_mapLeaves (f : QForm → QForm) {k : Nat} (fn : PV1Func false k) (c : QCircuit)
    {ws : Fin k → Nat} (inWires : ∀ i : Fin k, Fin (ws i) → Nat) (hin : ∀ i j, inWires i j < c.size) :
    (compileFunc (c.mapLeaves f) fn inWires
      (fun i j => by simpa only [QCircuit.size_mapLeaves] using hin i j)).circuit =
      (compileFunc c fn inWires hin).circuit.mapLeaves f ∧
    (compileFunc (c.mapLeaves f) fn inWires
      (fun i j => by simpa only [QCircuit.size_mapLeaves] using hin i j)).wires =
      (compileFunc c fn inWires hin).wires :=
  compileFunc_mapLeaves_gen f fn rfl rfl _ hin

/-! ## Section 3: Term Circuit Compiler (`compileTerm`) & Renaming / Substitution Invariance -/

/-- Bundled `W`-wire circuit extension (allowing `.input` leaves) extending `c0`. -/
structure TermCWireVec (c0 : QCircuit) (W : Nat) : Type where
  circuit : QCircuit
  wires : Fin W → Nat
  ext : c0.Extends circuit
  lt : ∀ j : Fin W, wires j < circuit.size

/-- Append `W` leaf input gates from `v : BitVecQ W` onto `c`. -/
def addInputVec (c : QCircuit) : ∀ {W : Nat}, BitVecQ W → TermCWireVec c W
  | 0, _ => ⟨c, Fin.elim0, c.extends_refl, fun j => Fin.elim0 j⟩
  | k + 1, v =>
      let res := c.addGate (.input (v 0)) rfl
      let rRest := addInputVec res.1 (fun j : Fin k => v j.succ)
      let h1 := res.1.size_le_of_extends rRest.ext
      ⟨rRest.circuit, Fin.cases res.2 rRest.wires,
        c.extends_trans (c.extends_addGate (.input (v 0)) rfl) rRest.ext,
        fun j => by
          cases j using Fin.cases with
          | zero =>
              have hlt : res.2 < res.1.size := by
                simp only [res, QCircuit.addGate, QCircuit.size, List.length_cons]; omega
              exact Nat.lt_of_lt_of_le hlt h1
          | succ i => exact rRest.lt i⟩

/-- Exact size, semantics, quantifier-freeness, free-variable bound, and leaf-size bound of
`addInputVec`. -/
theorem addInputVec_spec (c : QCircuit) (ρ : Nat → Bool) :
    ∀ {W : Nat} (v : BitVecQ W),
      (addInputVec c v).circuit.size = c.size + W ∧
      bvEvalWires (addInputVec c v).circuit ρ (addInputVec c v).wires = bvEval ρ v ∧
      (c.inputsQFree = true → BitVecQFree v → (addInputVec c v).circuit.inputsQFree = true) ∧
      (addInputVec c v).circuit.maxFVar ≤ Nat.max c.maxFVar (maxFVarBitVec v) ∧
      (addInputVec c v).circuit.maxLeafSize ≤ Nat.max c.maxLeafSize (maxQSizeBitVec v)
  | 0, _ =>
      ⟨rfl, rfl, fun hc _ => hc, Nat.le_max_left _ _, Nat.le_max_left _ _⟩
  | k + 1, v => by
      dsimp only [addInputVec]
      let res := c.addGate (.input (v 0)) rfl
      have hresSz : res.1.size = c.size + 1 := rfl
      have hresW : res.2 = c.size := rfl
      have hresQF : c.inputsQFree = true → IsQFree (v 0) = true → res.1.inputsQFree = true := by
        intro hc hv0
        simp only [res, QCircuit.addGate, QCircuit.inputsQFree, gatesInputsQFree, GateOp.inputQFree,
          hv0, Bool.true_and]
        exact hc
      have hresFVar : res.1.maxFVar = Nat.max (maxFVarQ (v 0)) c.maxFVar := rfl
      have hresLeaf : res.1.maxLeafSize = Nat.max (qSize (v 0)) c.maxLeafSize := rfl
      have hNew : res.1.evalWire ρ c.size = qEval ρ (v 0) :=
        c.evalWire_addGate_new (.input (v 0)) rfl ρ
      have ih := addInputVec_spec res.1 ρ (fun j : Fin k => v j.succ)
      refine ⟨by change (addInputVec res.1 _).circuit.size = _; rw [ih.1, hresSz]; omega, ?_, ?_, ?_, ?_⟩
      · simp only [bvEvalWires, bvEval, Fin.cases_zero, Fin.cases_succ]
        change (if (addInputVec res.1 (fun j : Fin k => v j.succ)).circuit.evalWire ρ res.2 = true
            then 1 else 0) +
          2 * bvEvalWires (addInputVec res.1 (fun j : Fin k => v j.succ)).circuit ρ
            (addInputVec res.1 (fun j : Fin k => v j.succ)).wires = _
        have hlt : res.2 < res.1.size := by omega
        rw [res.1.evalWire_of_extends (addInputVec res.1 (fun j => v j.succ)).ext ρ hlt,
          hresW, hNew, ih.2.1]
      · intro hc hqf
        exact ih.2.2.1 (hresQF hc (hqf 0)) (fun j => hqf j.succ)
      · have h1 := ih.2.2.2.1
        rw [hresFVar] at h1
        simp only [maxFVarBitVec]
        exact Nat.le_trans h1
          (Nat.max_le.mpr
            ⟨Nat.max_le.mpr
              ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
               Nat.le_max_left _ _⟩,
             Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩)
      · have h1 := ih.2.2.2.2
        rw [hresLeaf] at h1
        simp only [maxQSizeBitVec]
        exact Nat.le_trans h1
          (Nat.max_le.mpr
            ⟨Nat.max_le.mpr
              ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
               Nat.le_max_left _ _⟩,
             Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩)

/-- `addInputVec` commutes identically with `QCircuit.mapLeaves f`. -/
theorem addInputVec_mapLeaves (f : QForm → QForm) :
    ∀ {W : Nat} (c : QCircuit) (v : BitVecQ W),
      (addInputVec (c.mapLeaves f) (fun j => f (v j))).circuit =
        (addInputVec c v).circuit.mapLeaves f ∧
      (addInputVec (c.mapLeaves f) (fun j => f (v j))).wires =
        (addInputVec c v).wires
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, c, v => by
      dsimp only [addInputVec]
      have hGate : ((c.mapLeaves f).addGate (.input (f (v 0))) rfl).1 =
          (c.addGate (.input (v 0)) rfl).1.mapLeaves f := rfl
      have hWire : ((c.mapLeaves f).addGate (.input (f (v 0))) rfl).2 =
          (c.addGate (.input (v 0)) rfl).2 := QCircuit.size_mapLeaves f c
      have ih := addInputVec_mapLeaves f (c.addGate (.input (v 0)) rfl).1 (fun j : Fin k => v j.succ)
      rw [hGate, hWire]
      refine ⟨ih.1, funext fun j => ?_⟩
      cases j using Fin.cases with
      | zero => rfl
      | succ i => exact congrFun ih.2 i

/-- Exact output bit-width of `compileTerm` for a `PV1Term false ctx` under bounds `m`. -/
def termWidth {ctx : Nat} (m : Fin ctx → Nat) : PV1Term false ctx → Nat
  | .var i => m i
  | .app f args => funcOutWidth f (fun j => termWidth m (args j))

/-- `termWidth` is monotone in the bit-bound vector `m`. -/
theorem termWidth_mono {ctx : Nat} {m₁ m₂ : Fin ctx → Nat} (h : ∀ i, m₁ i ≤ m₂ i) :
    ∀ t : PV1Term false ctx, termWidth m₁ t ≤ termWidth m₂ t
  | .var i => h i
  | .app f args => funcOutWidth_mono f (fun j => termWidth_mono h (args j))

/-- `termWidth` commutes identically with variable renaming `PV1Term.rename`. -/
@[simp] theorem termWidth_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (m : Fin ctx₂ → Nat) :
    ∀ t : PV1Term false ctx₁, termWidth m (t.rename r) = termWidth (fun i => m (r i)) t
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename, termWidth]
      congr 1; funext j; exact termWidth_rename r m (args j)

/-- Constructive polynomial bit-width envelope `termBitPoly t` dominating `termWidth m t`. -/
def termBitPoly {ctx : Nat} : PV1Term false ctx → PolyBound
  | .var _ => PolyBound.id
  | .app f args => (lenPoly f).comp (maxPolyFin (fun j => termBitPoly (args j)))

/-- `termWidth m t` is dominated by `(termBitPoly t).eval (maxBitBound m)`. -/
theorem termWidth_le_poly {ctx : Nat} (m : Fin ctx → Nat) :
    ∀ t : PV1Term false ctx, termWidth m t ≤ (termBitPoly t).eval (maxBitBound m)
  | .var i => by
      simp only [termWidth, termBitPoly, PolyBound.eval_id]
      exact Nat.le_trans (le_maxBitBound m i) (Nat.le_succ _)
  | .app f args => by
      simp only [termWidth, termBitPoly]
      have harg : maxBitBound (fun j => termWidth m (args j)) ≤
          (maxPolyFin (fun j => termBitPoly (args j))).eval (maxBitBound m) :=
        maxBitBound_le fun j => Nat.le_trans (termWidth_le_poly m (args j))
          (le_eval_maxPolyFin (fun r => termBitPoly (args r)) j _)
      exact Nat.le_trans (funcOutWidth_le_lenPoly f _)
        (Nat.le_trans ((lenPoly f).eval_mono harg) (PolyBound.le_eval_comp _ _ _))

/-- Bundled family of `m` wire vectors produced by a general circuit extension of `c0`. -/
structure TermCWireFam (c0 : QCircuit) {m : Nat} (ws : Fin m → Nat) : Type where
  circuit : QCircuit
  wires : ∀ j : Fin m, Fin (ws j) → Nat
  ext : c0.Extends circuit
  lt : ∀ (j : Fin m) (r : Fin (ws j)), wires j r < circuit.size

/-- Compile a `Fin m`-indexed family of term circuit builders sequentially into one circuit. -/
def compileTermFam : ∀ {m : Nat} {outWs : Fin m → Nat} (c : QCircuit),
    (∀ (j : Fin m) (c' : QCircuit), TermCWireVec c' (outWs j)) →
    TermCWireFam c outWs
  | 0, _, c, _ => ⟨c, fun j => Fin.elim0 j, c.extends_refl, fun j => Fin.elim0 j⟩
  | _ + 1, _, c, step =>
      let r0 := step 0 c
      let rRest := compileTermFam r0.circuit (fun i c' => step i.succ c')
      let h1 := r0.circuit.size_le_of_extends rRest.ext
      ⟨rRest.circuit,
        fun j => Fin.cases (motive := fun r => Fin _ → Nat) r0.wires rRest.wires j,
        c.extends_trans r0.ext rRest.ext,
        fun j r => by
          cases j using Fin.cases with
          | zero => exact Nat.lt_of_lt_of_le (r0.lt r) h1
          | succ i => exact rRest.lt i r⟩

/-- Combined specification of `compileTermFam`: additive size, exact evaluation, `inputsQFree`,
`maxFVar`, and `maxLeafSize`. -/
theorem compileTermFam_spec (ρ : Nat → Bool) (Mfvar Mleaf : Nat) :
    ∀ {m : Nat} {outWs : Fin m → Nat} (c : QCircuit)
      (step : ∀ (j : Fin m) (c' : QCircuit), TermCWireVec c' (outWs j))
      (bounds : Fin m → Nat) (vals : Fin m → Nat)
      (_hspec : ∀ (j : Fin m) (c' : QCircuit),
        (step j c').circuit.size ≤ c'.size + bounds j ∧
        bvEvalWires (step j c').circuit ρ (step j c').wires = vals j ∧
        (c'.inputsQFree = true → (step j c').circuit.inputsQFree = true) ∧
        (step j c').circuit.maxFVar ≤ Nat.max c'.maxFVar Mfvar ∧
        (step j c').circuit.maxLeafSize ≤ Nat.max c'.maxLeafSize Mleaf),
      (compileTermFam c step).circuit.size ≤ c.size + sumFinVec bounds ∧
      (∀ j : Fin m, bvEvalWires (compileTermFam c step).circuit ρ
        ((compileTermFam c step).wires j) = vals j) ∧
      (c.inputsQFree = true → (compileTermFam c step).circuit.inputsQFree = true) ∧
      (compileTermFam c step).circuit.maxFVar ≤ Nat.max c.maxFVar Mfvar ∧
      (compileTermFam c step).circuit.maxLeafSize ≤ Nat.max c.maxLeafSize Mleaf
  | 0, _, c, _, _, _, _ =>
      ⟨Nat.le_refl _, fun j => Fin.elim0 j, fun hc => hc,
       Nat.le_max_left _ _, Nat.le_max_left _ _⟩
  | _ + 1, _, c, step, bounds, vals, hspec => by
      dsimp only [compileTermFam, sumFinVec]
      let r0 := step 0 c
      have h0 := hspec 0 c
      let rRest := compileTermFam r0.circuit (fun i c' => step i.succ c')
      have hRest := compileTermFam_spec ρ Mfvar Mleaf r0.circuit
        (fun i c' => step i.succ c') (fun i => bounds i.succ) (fun i => vals i.succ)
        (fun i c' => hspec i.succ c')
      refine ⟨Nat.le_trans hRest.1
        (Nat.le_trans (Nat.add_le_add_right h0.1 _) (Nat.le_of_eq (Nat.add_assoc _ _ _))),
        fun j => ?_, fun hc => hRest.2.2.1 (h0.2.2.1 hc), ?_, ?_⟩
      · cases j using Fin.cases with
        | zero =>
            change bvEvalWires rRest.circuit ρ r0.wires = vals 0
            rw [bvEvalWires_of_extends rRest.ext ρ r0.wires r0.lt]
            exact h0.2.1
        | succ i => exact hRest.2.1 i
      · change rRest.circuit.maxFVar ≤ _
        exact Nat.le_trans hRest.2.2.2.1 (Nat.max_le.mpr ⟨h0.2.2.2.1, Nat.le_max_right _ _⟩)
      · change rRest.circuit.maxLeafSize ≤ _
        exact Nat.le_trans hRest.2.2.2.2 (Nat.max_le.mpr ⟨h0.2.2.2.2, Nat.le_max_right _ _⟩)

/-- Structural compiler from any pure `PV₁` term `t : PV1Term false ctx` into a `QCircuit`
extension over bit-vector environment `env`. -/
def compileTerm (c : QCircuit) {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) :
    (t : PV1Term false ctx) → TermCWireVec c (termWidth m t)
  | .var i => addInputVec c (env i)
  | .app f args =>
      let rArgs := compileTermFam c (fun j c' => compileTerm c' m env (args j))
      let rOut := compileFunc rArgs.circuit f rArgs.wires rArgs.lt
      ⟨rOut.circuit, rOut.wires,
        c.extends_trans rArgs.ext (rArgs.circuit.extends_of_logicExtends rOut.ext),
        rOut.lt⟩

/-- Constructive polynomial gate-count envelope `termSizePoly t` dominating the gates added by
`compileTerm c m env t`. -/
def termSizePoly {ctx : Nat} : PV1Term false ctx → PolyBound
  | .var _ => PolyBound.id
  | .app f args =>
      (sumPolyFin (fun j => termSizePoly (args j))).add
        ((funcSizePoly f).comp (maxPolyFin (fun j => termBitPoly (args j))))

/-- **Complete Specification of `compileTerm` (`compileTerm_spec`):**
Bounds circuit size by `(termSizePoly t).eval (maxBitBound m)`, establishes exact evaluation
`evalTermPure`, and tracks `inputsQFree`, `maxFVar`, and `maxLeafSize`. -/
theorem compileTerm_spec (ρ : Nat → Bool) {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hQF : ∀ i, BitVecQFree (env i)) :
    ∀ (t : PV1Term false ctx) (c : QCircuit),
      (compileTerm c m env t).circuit.size ≤ c.size + (termSizePoly t).eval (maxBitBound m) ∧
      bvEvalWires (compileTerm c m env t).circuit ρ (compileTerm c m env t).wires =
        evalTermPure (fun i => bvEval ρ (env i)) t ∧
      (c.inputsQFree = true → (compileTerm c m env t).circuit.inputsQFree = true) ∧
      (compileTerm c m env t).circuit.maxFVar ≤ Nat.max c.maxFVar (envMaxFVar m env) ∧
      (compileTerm c m env t).circuit.maxLeafSize ≤ Nat.max c.maxLeafSize (envMaxQSize m env)
  | .var i, c => by
      dsimp only [compileTerm, termSizePoly]
      have hIn := addInputVec_spec c ρ (env i)
      have hMi : m i ≤ PolyBound.id.eval (maxBitBound m) := by
        simp only [PolyBound.eval_id]
        exact Nat.le_trans (le_maxBitBound m i) (Nat.le_succ _)
      have hFVar : maxFVarBitVec (env i) ≤ envMaxFVar m env := by
        have hgen : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ r : Fin k, BitVecQ (m' r)) (r : Fin k),
            maxFVarBitVec (e r) ≤ envMaxFVar m' e := by
          intro k
          induction k with
          | zero => intro _ _ r; exact Fin.elim0 r
          | succ k' ih =>
              intro m' e r
              cases r using Fin.cases with
              | zero => exact Nat.le_max_left _ _
              | succ r' =>
                  exact Nat.le_trans (ih (fun x => m' x.succ) (fun x => e x.succ) r')
                    (Nat.le_max_right _ _)
        exact hgen m env i
      have hLeaf : maxQSizeBitVec (env i) ≤ envMaxQSize m env := by
        have hgen : ∀ {k : Nat} (m' : Fin k → Nat) (e : ∀ r : Fin k, BitVecQ (m' r)) (r : Fin k),
            maxQSizeBitVec (e r) ≤ envMaxQSize m' e := by
          intro k
          induction k with
          | zero => intro _ _ r; exact Fin.elim0 r
          | succ k' ih =>
              intro m' e r
              cases r using Fin.cases with
              | zero => exact Nat.le_max_left _ _
              | succ r' =>
                  exact Nat.le_trans (ih (fun x => m' x.succ) (fun x => e x.succ) r')
                    (Nat.le_max_right _ _)
        exact hgen m env i
      refine ⟨Nat.le_trans (Nat.le_of_eq hIn.1) (Nat.add_le_add_left hMi c.size), hIn.2.1,
        fun hc => hIn.2.2.1 hc (hQF i),
        Nat.le_trans hIn.2.2.2.1 (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hFVar (Nat.le_max_right _ _)⟩),
        Nat.le_trans hIn.2.2.2.2 (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hLeaf (Nat.le_max_right _ _)⟩)⟩
  | .app f args, c => by
      dsimp only [compileTerm, termSizePoly]
      let rArgs := compileTermFam c (fun j c' => compileTerm c' m env (args j))
      have hArgs := compileTermFam_spec ρ (envMaxFVar m env) (envMaxQSize m env) c
        (fun j c' => compileTerm c' m env (args j))
        (fun j => (termSizePoly (args j)).eval (maxBitBound m))
        (fun j => evalTermPure (fun i => bvEval ρ (env i)) (args j))
        (fun j c' => compileTerm_spec ρ m env hQF (args j) c')
      let rOut := compileFunc rArgs.circuit f rArgs.wires rArgs.lt
      have hOut := compileFunc_spec ρ f rArgs.circuit rArgs.wires rArgs.lt
      have hPres := rArgs.circuit.logicExtends_preserves rOut.ext
      have hSumLe : sumFinVec (fun j => (termSizePoly (args j)).eval (maxBitBound m)) ≤
          (sumPolyFin (fun j => termSizePoly (args j))).eval (maxBitBound m) :=
        sumFinVec_le_sumPolyFin _ _ _ (fun _ => Nat.le_refl _)
      have hArgW : maxBitBound (fun j => termWidth m (args j)) ≤
          (maxPolyFin (fun j => termBitPoly (args j))).eval (maxBitBound m) :=
        maxBitBound_le fun j => Nat.le_trans (termWidth_le_poly m (args j))
          (le_eval_maxPolyFin (fun r => termBitPoly (args r)) j _)
      have hFLe : (funcSizePoly f).eval (maxBitBound (fun j => termWidth m (args j))) ≤
          ((funcSizePoly f).comp (maxPolyFin (fun j => termBitPoly (args j)))).eval (maxBitBound m) :=
        Nat.le_trans ((funcSizePoly f).eval_mono hArgW) (PolyBound.le_eval_comp _ _ _)
      have hAddLe := PolyBound.le_eval_add (sumPolyFin (fun j => termSizePoly (args j)))
        ((funcSizePoly f).comp (maxPolyFin (fun j => termBitPoly (args j)))) (maxBitBound m)
      have hSzArgs : rArgs.circuit.size ≤ c.size + sumFinVec (fun j => (termSizePoly (args j)).eval (maxBitBound m)) :=
        hArgs.1
      have hSzOut : rOut.circuit.size ≤
          rArgs.circuit.size + (funcSizePoly f).eval (maxBitBound (fun j => termWidth m (args j))) :=
        hOut.1
      refine ⟨by change rOut.circuit.size ≤ _; omega, ?_, ?_, ?_, ?_⟩
      · change bvEvalWires rOut.circuit ρ rOut.wires = _
        rw [hOut.2]
        have hEq : (fun j => bvEvalWires rArgs.circuit ρ (rArgs.wires j)) =
            (fun j => evalTermPure (fun i => bvEval ρ (env i)) (args j)) :=
          funext hArgs.2.1
        rw [hEq]
        rfl
      · intro hc
        rw [hPres.1]
        exact hArgs.2.2.1 hc
      · rw [hPres.2.1]; exact hArgs.2.2.2.1
      · rw [hPres.2.2]; exact hArgs.2.2.2.2

/-- Exact syntactic invariance of `compileTerm` under variable renaming `PV1Term.rename`. -/
theorem compileTerm_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (m : Fin ctx₂ → Nat) (env : ∀ i : Fin ctx₂, BitVecQ (m i)) :
    ∀ (t : PV1Term false ctx₁) (c : QCircuit),
      (compileTerm c m env (t.rename r)).circuit =
        (compileTerm c (fun i => m (r i)) (fun i => env (r i)) t).circuit ∧
      ∀ (j : Nat) (h1 : j < termWidth m (t.rename r))
        (h2 : j < termWidth (fun i => m (r i)) t),
        (compileTerm c m env (t.rename r)).wires ⟨j, h1⟩ =
          (compileTerm c (fun i => m (r i)) (fun i => env (r i)) t).wires ⟨j, h2⟩
  | .var _, _ => ⟨rfl, fun _ _ _ => rfl⟩
  | .app f args, c => by
      have hFam : ∀ (k : Nat) (w1 w2 : Fin k → Nat) (hw : w1 = w2) (c0 : QCircuit)
          (s1 : ∀ (j : Fin k) (c' : QCircuit), TermCWireVec c' (w1 j))
          (s2 : ∀ (j : Fin k) (c' : QCircuit), TermCWireVec c' (w2 j)),
          (∀ j c', (s1 j c').circuit = (s2 j c').circuit ∧
            ∀ (b : Nat) (hb1 : b < w1 j) (hb2 : b < w2 j),
              (s1 j c').wires ⟨b, hb1⟩ = (s2 j c').wires ⟨b, hb2⟩) →
          (compileTermFam c0 s1).circuit = (compileTermFam c0 s2).circuit ∧
          ∀ (j : Fin k) (b : Nat) (hb1 : b < w1 j) (hb2 : b < w2 j),
            (compileTermFam c0 s1).wires j ⟨b, hb1⟩ = (compileTermFam c0 s2).wires j ⟨b, hb2⟩ := by
        intro k
        induction k with
        | zero => intro _ _ _ _ _ _ _; exact ⟨rfl, fun j => Fin.elim0 j⟩
        | succ k' ih =>
            intro w1 w2 hw c0 s1 s2 hs
            subst hw
            dsimp only [compileTermFam]
            have h0 := hs 0 c0
            have hRest := ih (fun i => w1 i.succ) (fun i => w1 i.succ) rfl (s1 0 c0).circuit
              (fun i c' => s1 i.succ c') (fun i c' => s2 i.succ c')
              (fun i c' => hs i.succ c')
            rw [← h0.1]
            refine ⟨hRest.1, fun j b hb1 hb2 => ?_⟩
            cases j using Fin.cases with
            | zero => exact h0.2 b hb1 hb2
            | succ i => exact hRest.2 i b hb1 hb2
      dsimp only [PV1Term.rename, compileTerm]
      have hw : (fun j => termWidth m ((args j).rename r)) =
          (fun j => termWidth (fun i => m (r i)) (args j)) :=
        funext fun j => termWidth_rename r m (args j)
      have hF := hFam _ (fun j => termWidth m ((args j).rename r))
        (fun j => termWidth (fun i => m (r i)) (args j)) hw c
        (fun j c' => compileTerm c' m env ((args j).rename r))
        (fun j c' => compileTerm c' (fun i => m (r i)) (fun i => env (r i)) (args j))
        (fun j c' => compileTerm_rename r m env (args j) c')
      let a1 := compileTermFam c (fun j c' => compileTerm c' m env ((args j).rename r))
      let a2 := compileTermFam c (fun j c' => compileTerm c' (fun i => m (r i)) (fun i => env (r i)) (args j))
      have hA1 : a1.circuit = a2.circuit := hF.1
      have hA2 : ∀ (j : Fin _) (b : Nat) (hb1 : b < termWidth m ((args j).rename r))
          (hb2 : b < termWidth (fun i => m (r i)) (args j)),
          a1.wires j ⟨b, hb1⟩ = a2.wires j ⟨b, hb2⟩ := hF.2
      have hGen : ∀ (w1 w2 : Fin _ → Nat) (hw' : w1 = w2) (c1 c2 : QCircuit) (hc : c1 = c2)
          (ws1 : ∀ j, Fin (w1 j) → Nat) (ws2 : ∀ j, Fin (w2 j) → Nat)
          (hws : ∀ j b hb1 hb2, ws1 j ⟨b, hb1⟩ = ws2 j ⟨b, hb2⟩)
          (h1 : ∀ j b, ws1 j b < c1.size) (h2 : ∀ j b, ws2 j b < c2.size),
          (compileFunc c1 f ws1 h1).circuit = (compileFunc c2 f ws2 h2).circuit ∧
          ∀ (b : Nat) (hb1 : b < funcOutWidth f w1) (hb2 : b < funcOutWidth f w2),
            (compileFunc c1 f ws1 h1).wires ⟨b, hb1⟩ = (compileFunc c2 f ws2 h2).wires ⟨b, hb2⟩ := by
        intro w1 w2 hw' c1 c2 hc ws1 ws2 hws h1 h2
        subst hw'; subst hc
        have hwsEq : ws1 = ws2 := by
          funext j ⟨b, hb⟩; exact hws j b hb hb
        subst hwsEq
        exact ⟨rfl, fun _ _ _ => rfl⟩
      exact hGen _ _ hw a1.circuit a2.circuit hA1 a1.wires a2.wires hA2 a1.lt a2.lt

/-- Exact commutation of `compileTerm` with `QCircuit.mapLeaves f`. -/
theorem compileTerm_mapLeaves (f : QForm → QForm) {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) :
    ∀ (t : PV1Term false ctx) (c : QCircuit),
      (compileTerm (c.mapLeaves f) m (fun i j => f (env i j)) t).circuit =
        (compileTerm c m env t).circuit.mapLeaves f ∧
      (compileTerm (c.mapLeaves f) m (fun i j => f (env i j)) t).wires =
        (compileTerm c m env t).wires
  | .var i, c => addInputVec_mapLeaves f c (env i)
  | .app fn args, c => by
      have hFam : ∀ (k : Nat) (outWs : Fin k → Nat) (c0 : QCircuit)
          (s1 s2 : ∀ (j : Fin k) (c' : QCircuit), TermCWireVec c' (outWs j)),
          (∀ j c', (s2 j (c'.mapLeaves f)).circuit = (s1 j c').circuit.mapLeaves f ∧
            (s2 j (c'.mapLeaves f)).wires = (s1 j c').wires) →
          (compileTermFam (c0.mapLeaves f) s2).circuit = (compileTermFam c0 s1).circuit.mapLeaves f ∧
          (compileTermFam (c0.mapLeaves f) s2).wires = (compileTermFam c0 s1).wires := by
        intro k
        induction k with
        | zero => intro _ _ _ _ _; exact ⟨rfl, rfl⟩
        | succ k' ih =>
            intro outWs c0 s1 s2 hs
            dsimp only [compileTermFam]
            have h0 := hs 0 c0
            have hRest := ih (fun i => outWs i.succ) (s1 0 c0).circuit
              (fun i c' => s1 i.succ c') (fun i c' => s2 i.succ c') (fun i c' => hs i.succ c')
            rw [h0.1]
            refine ⟨hRest.1, ?_⟩
            funext j
            cases j using Fin.cases with
            | zero => exact h0.2
            | succ i => exact congrFun hRest.2 i
      dsimp only [compileTerm]
      have hA := hFam _ (fun j => termWidth m (args j)) c
        (fun j c' => compileTerm c' m env (args j))
        (fun j c' => compileTerm c' m (fun i r => f (env i r)) (args j))
        (fun j c' => compileTerm_mapLeaves f m env (args j) c')
      exact compileFunc_mapLeaves_gen f fn hA.1 hA.2 _ _

end PNP.S12ToG1Star
